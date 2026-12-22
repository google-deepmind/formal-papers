module

public import PaperLib.Probability.MarkovChain.PolyaUrn.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Hurwitz Lyapunov Quadratic Forms, Discrete Transition Products, and Mahmoud's Covariance Equation

This module establishes the continuous-time operator-semigroup and Lyapunov theory underlying
strong laws and Gaussian central limit theorems for balanced multicolor Pólya urns:

1. **Hurwitz continuous Lyapunov operator** (`ProbabilityTheory.hurwitzLyapunovCLM`,
   `ProbabilityTheory.hurwitzLyapunovCLM_bounds_and_lyapunov`): for a continuous linear operator
   `B` on a finite-dimensional real inner product space `W` whose characteristic polynomial has all
   complex roots in `{z : ℂ | z.re < 0}`, the improper Bochner integral
   `∫ t in Set.Ioi 0, (exp (t • B)).adjoint ∘L exp (t • B)` converges to a self-adjoint coercive
   operator `P_B` satisfying `B.adjoint ∘L P_B + P_B ∘L B = -id` and `2 * ⟪P_B u, B u⟫ = -‖u‖ ^ 2`.
2. **Sub-square-root polynomial growth of inhomogeneous discrete transition products**
   (`ProbabilityTheory.urnTransitionProduct`,
   `ProbabilityTheory.exists_norm_urnTransitionProduct_le`): when every complex root `z` of
   `A_W.toLinearMap.charpoly` satisfies `z.re < θ / 2` (`θ > 0`, `T₀ > 0`), there exist `C_Ψ > 0`
   and `β ∈ (0, 1 / 2)` such that
   `‖urnTransitionProduct A_W T₀ θ k n‖ ≤ C_Ψ * ((n + 1) / (k + 1)) ^ β` for all `k ≤ n`.
3. **Step covariance matrix and existence and uniqueness of Mahmoud's asymptotic covariance**
   (`ProbabilityTheory.urnStepCovMatrix`, `ProbabilityTheory.urnAsymptoticCov`,
   `ProbabilityTheory.posSemidef_urnAsymptoticCov`, `ProbabilityTheory.urnAsymptoticCov_lyapunov`,
   `ProbabilityTheory.eq_urnAsymptoticCov_of_lyapunov`): positive semidefiniteness and zero
   row/column sums of `Aᵀ * (diag(v₁) - v₁ ⊗ v₁) * A`, construction of the asymptotic covariance
   matrix `Σ_∞` via the zero-sum hyperplane semigroup integral, Mahmoud's Lyapunov identity
   `θ • Σ_∞ = Aᵀ * Σ_∞ + Σ_∞ * A + θ • M`, and uniqueness among matrices with zero row and column
   sums.

## Main declarations

* `ProbabilityTheory.hurwitzLyapunovCLM`, `ProbabilityTheory.hurwitzLyapunovCLM_def`,
  `ProbabilityTheory.hurwitzLyapunovCLM_adjoint`,
  `ProbabilityTheory.inner_hurwitzLyapunovCLM_eq_integral`,
  `ProbabilityTheory.hurwitzLyapunovCLM_bounds_and_lyapunov`.
* `ProbabilityTheory.urnTransitionProduct`, `ProbabilityTheory.urnTransitionProduct_self`,
  `ProbabilityTheory.urnTransitionProduct_succ_of_le`,
  `ProbabilityTheory.urnTransitionProduct_comp`,
  `ProbabilityTheory.exists_norm_urnTransitionProduct_le`.
* `ProbabilityTheory.urnStepCovMatrix`, `ProbabilityTheory.urnStepCovMatrix_def`,
  `ProbabilityTheory.posSemidef_urnStepCovMatrix`, `ProbabilityTheory.urnStepCovMatrix_row_sum`,
  `ProbabilityTheory.urnStepCovMatrix_col_sum`, `ProbabilityTheory.urnAsymptoticCov`,
  `ProbabilityTheory.posSemidef_urnAsymptoticCov`, `ProbabilityTheory.urnAsymptoticCov_row_sum`,
  `ProbabilityTheory.urnAsymptoticCov_col_sum`, `ProbabilityTheory.urnAsymptoticCov_lyapunov`,
  `ProbabilityTheory.eq_urnAsymptoticCov_of_lyapunov`.

## References

* Kiran R. Bhutani, Ravi Kalpathy, Hosam Mahmoud, *Degrees in random $m$-ary hooking networks*,
  arXiv:2308.03857 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private lemma aeval_self_charpoly_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (B : W →L[ℝ] W) :
    aeval B B.toLinearMap.charpoly = 0 := by
  rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_aeval,
    LinearMap.aeval_self_charpoly, ContinuousLinearMap.toLinearMap_zero]

/-! ### 1. Hurwitz Operator Integral and Strict Quadratic Lyapunov Identity -/

section HurwitzLyapunov

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [CompleteSpace W]

private noncomputable def clmAdjointCLM : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) :=
  ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap

omit [FiniteDimensional ℝ W] in
private lemma clmAdjointCLM_apply (T : W →L[ℝ] W) :
    clmAdjointCLM T = T.adjoint :=
  rfl

omit [CompleteSpace W] in
private lemma exists_exp_decay_of_charpoly_roots_neg (B : W →L[ℝ] W)
    (hroots : ∀ z : ℂ, aeval z B.toLinearMap.charpoly = 0 → z.re < 0) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • B)‖ ≤ K * Real.exp (-α * t) :=
  B.exists_norm_exp_smul_le_of_aeval_eq_zero (aeval_self_charpoly_clm B) hroots

private lemma integrableOn_conj_exp_Ioi (B M : W →L[ℝ] W) {K α : ℝ} (_hK : 0 < K) (hα : 0 < α)
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • B)‖ ≤ K * Real.exp (-α * t)) :
    IntegrableOn
      (fun t : ℝ ↦
        NormedSpace.exp (t • B) ∘L M ∘L (NormedSpace.exp (t • B)).adjoint)
      (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn
      (fun t : ℝ ↦ (NormedSpace.exp (t • B)).adjoint ∘L NormedSpace.exp (t • B))
      (Set.Ioi (0 : ℝ)) := by
  have hcont_exp : Continuous fun t : ℝ ↦ NormedSpace.exp (t • B) :=
    (differentiable_exp_smul_const ℝ B).continuous
  have hcont_adj : Continuous fun t : ℝ ↦ (NormedSpace.exp (t • B)).adjoint :=
    (clmAdjointCLM (W := W)).continuous.comp hcont_exp
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp ((-2 * α) * t)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine ⟨?_, ?_⟩
  · have hcont1 : Continuous fun t : ℝ ↦
        (NormedSpace.exp (t • B) * M) * (NormedSpace.exp (t • B)).adjoint :=
      (hcont_exp.mul continuous_const).mul hcont_adj
    have hdom1 : IntegrableOn (fun t : ℝ ↦ (K ^ 2 * ‖M‖) * Real.exp ((-2 * α) * t))
        (Set.Ioi (0 : ℝ)) := hdom.const_mul _
    refine hdom1.mono' hcont1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hnormB : ‖NormedSpace.exp (t • B)‖ ≤ K * Real.exp (-α * t) := hexp t ht0
    have hnormAdj : ‖(NormedSpace.exp (t • B)).adjoint‖ = ‖NormedSpace.exp (t • B)‖ :=
      ContinuousLinearMap.adjoint.norm_map _
    calc ‖NormedSpace.exp (t • B) ∘L M ∘L (NormedSpace.exp (t • B)).adjoint‖
        ≤ ‖NormedSpace.exp (t • B)‖ * (‖M‖ * ‖(NormedSpace.exp (t • B)).adjoint‖) :=
          (NormedSpace.exp (t • B)).opNorm_comp_le _ |>.trans
            (mul_le_mul_of_nonneg_left (M.opNorm_comp_le _) (norm_nonneg _))
      _ = ‖M‖ * ‖NormedSpace.exp (t • B)‖ ^ 2 := by rw [hnormAdj]; ring
      _ ≤ ‖M‖ * (K * Real.exp (-α * t)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnormB 2) (norm_nonneg _)
      _ = (K ^ 2 * ‖M‖) * Real.exp ((-2 * α) * t) := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          ring_nf
  · have hcont2 : Continuous fun t : ℝ ↦
        (NormedSpace.exp (t • B)).adjoint * NormedSpace.exp (t • B) :=
      hcont_adj.mul hcont_exp
    have hdom2 : IntegrableOn (fun t : ℝ ↦ K ^ 2 * Real.exp ((-2 * α) * t))
        (Set.Ioi (0 : ℝ)) := hdom.const_mul _
    refine hdom2.mono' hcont2.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnormB : ‖NormedSpace.exp (t • B)‖ ≤ K * Real.exp (-α * t) := hexp t (le_of_lt ht)
    have hnormAdj : ‖(NormedSpace.exp (t • B)).adjoint‖ = ‖NormedSpace.exp (t • B)‖ :=
      ContinuousLinearMap.adjoint.norm_map _
    calc ‖(NormedSpace.exp (t • B)).adjoint ∘L NormedSpace.exp (t • B)‖
        ≤ ‖(NormedSpace.exp (t • B)).adjoint‖ * ‖NormedSpace.exp (t • B)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖NormedSpace.exp (t • B)‖ ^ 2 := by rw [hnormAdj, sq]
      _ ≤ (K * Real.exp (-α * t)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnormB 2
      _ = K ^ 2 * Real.exp ((-2 * α) * t) := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          ring_nf

/-- Continuous-time Hurwitz Lyapunov operator
`P_B = ∫ t in Set.Ioi 0, (exp (t • B)).adjoint ∘L exp (t • B)` on a finite-dimensional real inner
product space `W`. -/
noncomputable def hurwitzLyapunovCLM (B : W →L[ℝ] W) : W →L[ℝ] W :=
  ∫ t in Set.Ioi (0 : ℝ), (NormedSpace.exp (t • B)).adjoint ∘L NormedSpace.exp (t • B)

omit [FiniteDimensional ℝ W] in
/-- Definitional unfolding of `ProbabilityTheory.hurwitzLyapunovCLM`. -/
theorem hurwitzLyapunovCLM_def (B : W →L[ℝ] W) :
    hurwitzLyapunovCLM B =
      ∫ t in Set.Ioi (0 : ℝ), (NormedSpace.exp (t • B)).adjoint ∘L NormedSpace.exp (t • B) := by
  rfl

private lemma hurwitzLyapunovCLM_props_of_exp_le (B : W →L[ℝ] W) {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α)
    (hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • B)‖ ≤ K * Real.exp (-α * t)) :
    (hurwitzLyapunovCLM B).adjoint = hurwitzLyapunovCLM B ∧
      (∀ u v : W,
        ⟪u, hurwitzLyapunovCLM B v⟫ =
          ∫ t in Set.Ioi (0 : ℝ),
            ⟪NormedSpace.exp (t • B) u, NormedSpace.exp (t • B) v⟫) ∧
      (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
        ∀ u : W, c₁ * ‖u‖ ^ 2 ≤ ⟪u, hurwitzLyapunovCLM B u⟫ ∧
          ⟪u, hurwitzLyapunovCLM B u⟫ ≤ C₁ * ‖u‖ ^ 2) ∧
      B.adjoint ∘L hurwitzLyapunovCLM B + hurwitzLyapunovCLM B ∘L B =
        -ContinuousLinearMap.id ℝ W ∧
      ∀ u : W, 2 * ⟪hurwitzLyapunovCLM B u, B u⟫ = -‖u‖ ^ 2 := by
  let H : ℝ → (W →L[ℝ] W) := fun t ↦
    (NormedSpace.exp (t • B)).adjoint ∘L NormedSpace.exp (t • B)
  have hH_int : IntegrableOn H (Set.Ioi (0 : ℝ)) :=
    (integrableOn_conj_exp_Ioi B (ContinuousLinearMap.id ℝ W) hK hα hexp).2
  have hadj : (hurwitzLyapunovCLM B).adjoint = hurwitzLyapunovCLM B := by
    rw [hurwitzLyapunovCLM_def, ← clmAdjointCLM_apply,
      ← (clmAdjointCLM (W := W)).integral_comp_comm hH_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [H, clmAdjointCLM_apply, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hinner : ∀ u v : W,
      ⟪u, hurwitzLyapunovCLM B v⟫ =
        ∫ t in Set.Ioi (0 : ℝ), ⟪NormedSpace.exp (t • B) u, NormedSpace.exp (t • B) v⟫ := by
    intro u v
    let eval_uv : (W →L[ℝ] W) →L[ℝ] ℝ :=
      (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ W v)
    have hcomm := eval_uv.integral_comp_comm hH_int
    rw [hurwitzLyapunovCLM_def]
    refine hcomm.symm.trans (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
    change ⟪u, ((NormedSpace.exp (t • B)).adjoint (NormedSpace.exp (t • B) v))⟫ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
  have hbounds : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
      ∀ u : W, c₁ * ‖u‖ ^ 2 ≤ ⟪u, hurwitzLyapunovCLM B u⟫ ∧
        ⟪u, hurwitzLyapunovCLM B u⟫ ≤ C₁ * ‖u‖ ^ 2 := by
    let c₁ : ℝ := 1 / (2 * ‖B‖ + 1)
    let C₁ : ℝ := max c₁ (K ^ 2 / (2 * α))
    have hc₁_pos : 0 < c₁ := by positivity
    refine ⟨c₁, C₁, hc₁_pos, le_max_left _ _, fun u ↦ ?_⟩
    rw [hinner u u]
    have hf_int : IntegrableOn (fun t : ℝ ↦ ⟪NormedSpace.exp (t • B) u, NormedSpace.exp (t • B) u⟫)
        (Set.Ioi (0 : ℝ)) := by
      let eval_uu : (W →L[ℝ] W) →L[ℝ] ℝ :=
        (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ W u)
      exact MeasureTheory.IntegrableOn.congr_fun (eval_uu.integrable_comp hH_int)
        (fun t _ ↦ ContinuousLinearMap.adjoint_inner_right _ _ _) measurableSet_Ioi
    refine ⟨?_, ?_⟩
    · have hlow_int : IntegrableOn
          (fun t : ℝ ↦ Real.exp (-(2 * ‖B‖ + 1) * t) * ‖u‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by linarith [norm_nonneg B] : -(2 * ‖B‖ + 1) < 0) 0).mul_const _
      have hle_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
          Real.exp (-(2 * ‖B‖ + 1) * t) * ‖u‖ ^ 2 ≤
            ⟪NormedSpace.exp (t • B) u, NormedSpace.exp (t • B) u⟫ := by
        intro t ht
        have ht0 : 0 ≤ t := le_of_lt ht
        rw [real_inner_self_eq_norm_sq]
        have hu_eq : u = NormedSpace.exp ((-t) • B) (NormedSpace.exp (t • B) u) := by
          rw [← ContinuousLinearMap.exp_add_smul_apply, neg_add_cancel, zero_smul,
            NormedSpace.exp_zero, one_apply_eq_self]
        have hnorm_inv : ‖NormedSpace.exp ((-t) • B)‖ ≤ Real.exp (‖B‖ * t) := by
          by_cases h1 : ‖(1 : W →L[ℝ] W)‖ ≤ 1
          · simpa [abs_of_nonneg ht0] using TauCeti.norm_exp_smul_le h1 B (-t)
          · have hsub : Subsingleton W := by
              by_contra hns
              rw [not_subsingleton_iff_nontrivial] at hns
              exact h1 norm_one.le
            rw [Subsingleton.elim (NormedSpace.exp ((-t) • B)) 0, norm_zero]
            exact (Real.exp_pos _).le
        have hu_norm : ‖u‖ ≤ Real.exp (‖B‖ * t) * ‖NormedSpace.exp (t • B) u‖ := by
          calc ‖u‖ = ‖NormedSpace.exp ((-t) • B) (NormedSpace.exp (t • B) u)‖ :=
                congrArg norm hu_eq
            _ ≤ ‖NormedSpace.exp ((-t) • B)‖ * ‖NormedSpace.exp (t • B) u‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ Real.exp (‖B‖ * t) * ‖NormedSpace.exp (t • B) u‖ :=
                mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg _)
        have hsq : ‖u‖ ^ 2 ≤ Real.exp (2 * ‖B‖ * t) * ‖NormedSpace.exp (t • B) u‖ ^ 2 := by
          calc ‖u‖ ^ 2 ≤ (Real.exp (‖B‖ * t) * ‖NormedSpace.exp (t • B) u‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hu_norm 2
            _ = Real.exp (2 * ‖B‖ * t) * ‖NormedSpace.exp (t • B) u‖ ^ 2 := by
                rw [mul_pow, ← Real.exp_natCast_mul]
                ring_nf
        calc Real.exp (-(2 * ‖B‖ + 1) * t) * ‖u‖ ^ 2
            ≤ Real.exp (-(2 * ‖B‖ + 1) * t) *
                (Real.exp (2 * ‖B‖ * t) * ‖NormedSpace.exp (t • B) u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
          _ = Real.exp (-t) * ‖NormedSpace.exp (t • B) u‖ ^ 2 := by
              rw [← mul_assoc, ← Real.exp_add]
              ring_nf
          _ ≤ 1 * ‖NormedSpace.exp (t • B) u‖ ^ 2 := by
              gcongr
              exact Real.exp_le_one_iff.mpr (by linarith)
          _ = ‖NormedSpace.exp (t • B) u‖ ^ 2 := one_mul _
      have hint_le := MeasureTheory.setIntegral_mono_on hlow_int hf_int measurableSet_Ioi hle_pt
      have heval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * ‖B‖ + 1) * t) * ‖u‖ ^ 2 =
          c₁ * ‖u‖ ^ 2 := by
        rw [MeasureTheory.integral_mul_const,
          integral_exp_mul_Ioi (by linarith [norm_nonneg B] : -(2 * ‖B‖ + 1) < 0) 0]
        simp only [mul_zero, Real.exp_zero, c₁]
        congr 1
        have hpos : 2 * ‖B‖ + 1 ≠ 0 := by positivity
        field_simp [hpos]
      rwa [heval] at hint_le
    · have hhi_int : IntegrableOn
          (fun t : ℝ ↦ K ^ 2 * ‖u‖ ^ 2 * Real.exp ((-2 * α) * t)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by linarith : -2 * α < 0) 0).const_mul _
      have hle_pt : ∀ t ∈ Set.Ioi (0 : ℝ),
          ⟪NormedSpace.exp (t • B) u, NormedSpace.exp (t • B) u⟫ ≤
            K ^ 2 * ‖u‖ ^ 2 * Real.exp ((-2 * α) * t) := by
        intro t ht
        rw [real_inner_self_eq_norm_sq]
        have h1 : ‖NormedSpace.exp (t • B) u‖ ≤ K * Real.exp (-α * t) * ‖u‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hexp t (le_of_lt ht)) (norm_nonneg _))
        calc ‖NormedSpace.exp (t • B) u‖ ^ 2
            ≤ (K * Real.exp (-α * t) * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = K ^ 2 * ‖u‖ ^ 2 * Real.exp ((-2 * α) * t) := by
              rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
              ring_nf
      have hint_le := MeasureTheory.setIntegral_mono_on hf_int hhi_int measurableSet_Ioi hle_pt
      have heval : ∫ t in Set.Ioi (0 : ℝ), K ^ 2 * ‖u‖ ^ 2 * Real.exp ((-2 * α) * t) =
          (K ^ 2 / (2 * α)) * ‖u‖ ^ 2 := by
        rw [MeasureTheory.integral_const_mul,
          integral_exp_mul_Ioi (by linarith : -2 * α < 0) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp [hα.ne']
      exact hint_le.trans (heval.trans_le
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  have hlyap : B.adjoint ∘L hurwitzLyapunovCLM B + hurwitzLyapunovCLM B ∘L B =
      -ContinuousLinearMap.id ℝ W := by
    let H' : ℝ → (W →L[ℝ] W) := fun t ↦ B.adjoint ∘L H t + H t ∘L B
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt H (H' t) t := by
      intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B))
          (NormedSpace.exp (t • B) ∘L B) t := by
        simpa only [ContinuousLinearMap.mul_def] using hasDerivAt_exp_smul_const B t
      have hd_adj : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • B)).adjoint)
          (B.adjoint ∘L (NormedSpace.exp (t • B)).adjoint) t := by
        have hcomp := (clmAdjointCLM (W := W)).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_exp_smul_const B t)
        simpa only [Function.comp_def, clmAdjointCLM_apply, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.adjoint_comp] using hcomp
      simpa only [H, H', ContinuousLinearMap.comp_assoc] using hd_adj.clm_comp hd1
    let leftB : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) := ContinuousLinearMap.compL ℝ W W W B.adjoint
    let rightB : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ W W W).flip B
    have hH'_int : IntegrableOn H' (Set.Ioi (0 : ℝ)) :=
      (leftB.integrable_comp hH_int).add (rightB.integrable_comp hH_int)
    have hH_tendsto : Tendsto H atTop (𝓝 0) := by
      refine squeeze_zero_norm' (f := H)
        (a := fun t : ℝ ↦ K ^ 2 * Real.exp ((-2 * α) * t)) ?_ ?_
      · filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
        have hnormB : ‖NormedSpace.exp (t • B)‖ ≤ K * Real.exp (-α * t) := hexp t ht
        have hnormAdj : ‖(NormedSpace.exp (t • B)).adjoint‖ = ‖NormedSpace.exp (t • B)‖ :=
          ContinuousLinearMap.adjoint.norm_map _
        calc ‖H t‖ ≤ ‖(NormedSpace.exp (t • B)).adjoint‖ * ‖NormedSpace.exp (t • B)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (K * Real.exp (-α * t)) ^ 2 := by
              rw [hnormAdj, ← sq]
              exact pow_le_pow_left₀ (norm_nonneg _) hnormB 2
          _ = K ^ 2 * Real.exp ((-2 * α) * t) := by
              rw [mul_pow, ← Real.exp_natCast_mul]
              ring_nf
      · have hlin : Tendsto (fun t : ℝ ↦ (-2 * α) * t) atTop atBot :=
          Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (K ^ 2)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hH'_int hH_tendsto
    have hH0 : H 0 = ContinuousLinearMap.id ℝ W := by
      simp [H, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
    rw [hH0, zero_sub] at hftc
    have hpull : ∫ t in Set.Ioi (0 : ℝ), H' t =
        B.adjoint ∘L hurwitzLyapunovCLM B + hurwitzLyapunovCLM B ∘L B := by
      change ∫ t in Set.Ioi (0 : ℝ), (leftB (H t) + rightB (H t)) = _
      rw [MeasureTheory.integral_add (leftB.integrable_comp hH_int)
        (rightB.integrable_comp hH_int), leftB.integral_comp_comm hH_int,
        rightB.integral_comp_comm hH_int, ← hurwitzLyapunovCLM_def]
      rfl
    exact hpull.symm.trans hftc
  refine ⟨hadj, hinner, hbounds, hlyap, fun u ↦ ?_⟩
  have happ := congrArg (fun T : W →L[ℝ] W ↦ ⟪u, T u⟫) hlyap
  simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq] at happ
  have h1 : ⟪u, B.adjoint (hurwitzLyapunovCLM B u)⟫ = ⟪hurwitzLyapunovCLM B u, B u⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have h2 : ⟪u, hurwitzLyapunovCLM B (B u)⟫ = ⟪hurwitzLyapunovCLM B u, B u⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  linarith

/-- Self-adjointness `(hurwitzLyapunovCLM B).adjoint = hurwitzLyapunovCLM B` for any Hurwitz
operator `B`. -/
theorem hurwitzLyapunovCLM_adjoint (B : W →L[ℝ] W)
    (hroots : ∀ z : ℂ, aeval z B.toLinearMap.charpoly = 0 → z.re < 0) :
    (hurwitzLyapunovCLM B).adjoint = hurwitzLyapunovCLM B := by
  obtain ⟨K, α, hK, hα, hexp⟩ := exists_exp_decay_of_charpoly_roots_neg B hroots
  exact (hurwitzLyapunovCLM_props_of_exp_le B hK hα hexp).1

/-- Inner-product integral representation of `hurwitzLyapunovCLM B`. -/
theorem inner_hurwitzLyapunovCLM_eq_integral (B : W →L[ℝ] W)
    (hroots : ∀ z : ℂ, aeval z B.toLinearMap.charpoly = 0 → z.re < 0) (u v : W) :
    ⟪u, hurwitzLyapunovCLM B v⟫ =
      ∫ t in Set.Ioi (0 : ℝ),
        ⟪NormedSpace.exp (t • B) u, NormedSpace.exp (t • B) v⟫ := by
  obtain ⟨K, α, hK, hα, hexp⟩ := exists_exp_decay_of_charpoly_roots_neg B hroots
  exact (hurwitzLyapunovCLM_props_of_exp_le B hK hα hexp).2.1 u v

/-- **Hurwitz continuous Lyapunov theorem**: if every complex root `z` of `B.toLinearMap.charpoly`
satisfies `z.re < 0`, then `P_B = hurwitzLyapunovCLM B` is coercive and bounded on `W`, solves the
operator Lyapunov equation `B.adjoint ∘L P_B + P_B ∘L B = -id`, and satisfies
`2 * ⟪P_B u, B u⟫ = -‖u‖ ^ 2` for all `u : W`. -/
theorem hurwitzLyapunovCLM_bounds_and_lyapunov (B : W →L[ℝ] W)
    (hroots : ∀ z : ℂ, aeval z B.toLinearMap.charpoly = 0 → z.re < 0) :
    (∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧
      ∀ u : W, c₁ * ‖u‖ ^ 2 ≤ ⟪u, hurwitzLyapunovCLM B u⟫ ∧
        ⟪u, hurwitzLyapunovCLM B u⟫ ≤ C₁ * ‖u‖ ^ 2) ∧
    B.adjoint ∘L hurwitzLyapunovCLM B + hurwitzLyapunovCLM B ∘L B =
      -ContinuousLinearMap.id ℝ W ∧
    ∀ u : W, 2 * ⟪hurwitzLyapunovCLM B u, B u⟫ = -‖u‖ ^ 2 := by
  obtain ⟨K, α, hK, hα, hexp⟩ := exists_exp_decay_of_charpoly_roots_neg B hroots
  exact (hurwitzLyapunovCLM_props_of_exp_le B hK hα hexp).2.2

end HurwitzLyapunov

/-! ### 2. Sub-Square-Root Polynomial Growth of Discrete Urn Transition Products -/

/-- Inhomogeneous discrete transition product `Ψ_{k,n} = ∏_{j=k}^{n-1} (id + T_j⁻¹ • A_W)` for a
balanced urn operator `A_W`, equal to `id` for `n ≤ k`. -/
noncomputable def urnTransitionProduct {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A_W : W →L[ℝ] W) (T₀ θ : ℝ) (k : ℕ) : ℕ → (W →L[ℝ] W)
  | 0 => ContinuousLinearMap.id ℝ W
  | n + 1 =>
    if n < k then ContinuousLinearMap.id ℝ W
    else
      (ContinuousLinearMap.id ℝ W + (1 / urnTotalWeight T₀ θ n) • A_W) ∘L
        urnTransitionProduct A_W T₀ θ k n

@[simp, grind =]
theorem urnTransitionProduct_self {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A_W : W →L[ℝ] W) (T₀ θ : ℝ) (n : ℕ) :
    urnTransitionProduct A_W T₀ θ n n = ContinuousLinearMap.id ℝ W := by
  cases n with
  | zero => rfl
  | succ m => simp [urnTransitionProduct]

/-- One-step forward recurrence of `urnTransitionProduct` when `k ≤ n`. -/
theorem urnTransitionProduct_succ_of_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A_W : W →L[ℝ] W) (T₀ θ : ℝ) {k n : ℕ} (hkn : k ≤ n) :
    urnTransitionProduct A_W T₀ θ k (n + 1) =
      (ContinuousLinearMap.id ℝ W + (1 / urnTotalWeight T₀ θ n) • A_W) ∘L
        urnTransitionProduct A_W T₀ θ k n := by
  simp [urnTransitionProduct, not_lt.mpr hkn]

/-- Semigroup cocycle identity `Ψ_{m,n} ∘L Ψ_{k,m} = Ψ_{k,n}` for `k ≤ m ≤ n`. -/
theorem urnTransitionProduct_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A_W : W →L[ℝ] W) (T₀ θ : ℝ) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    urnTransitionProduct A_W T₀ θ m n ∘L urnTransitionProduct A_W T₀ θ k m =
      urnTransitionProduct A_W T₀ θ k n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [urnTransitionProduct_succ_of_le A_W T₀ θ hmn,
      urnTransitionProduct_succ_of_le A_W T₀ θ (hkm.trans hmn),
      ContinuousLinearMap.comp_assoc, ih]

private lemma exists_exp_decay_shifted_urn_clm {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A_W : W →L[ℝ] W) {θ : ℝ} (hθ : 0 < θ)
    (hroots : ∀ z : ℂ, aeval z A_W.toLinearMap.charpoly = 0 → z.re < θ / 2) :
    let B₂ : W →L[ℝ] W := (1 / θ) • A_W - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ W
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • B₂)‖ ≤ K * Real.exp (-α * t) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let B₂ : W →L[ℝ] W := (1 / θ) • A_W - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ W
  let p : ℝ[X] :=
    A_W.toLinearMap.charpoly.comp (Polynomial.C θ * Polynomial.X + Polynomial.C (θ / 2))
  have hp : aeval B₂ p = 0 := by
    rw [aeval_comp]
    have harg : aeval B₂ (Polynomial.C θ * Polynomial.X + Polynomial.C (θ / 2)) = A_W := by
      simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, B₂]
      ext u
      simp only [add_apply, mul_apply_eq_comp, smul_apply, sub_apply, one_apply_eq_self,
        ContinuousLinearMap.id_apply, smul_sub, smul_smul]
      have h1 : θ * (1 / θ) = 1 := mul_one_div_cancel hθ.ne'
      have h2 : θ * (1 / 2 : ℝ) = θ / 2 := by ring
      rw [h1, one_smul, h2, sub_add_cancel]
    rw [harg, aeval_self_charpoly_clm A_W]
  have hp_roots : ∀ z : ℂ, aeval z p = 0 → z.re < 0 := by
    intro z hz
    rw [aeval_comp] at hz
    have hval : aeval z (Polynomial.C θ * Polynomial.X + Polynomial.C (θ / 2)) =
        (θ : ℂ) * z + (θ / 2 : ℝ) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hval] at hz
    have hlt := hroots _ hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hlt
    nlinarith
  exact B₂.exists_norm_exp_smul_le_of_aeval_eq_zero hp hp_roots

private lemma sum_Ico_inv_sub_inv_le (k n : ℕ) (hkn : k ≤ n) :
    ∑ j ∈ Finset.Ico k n, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) ≤ 1 := by
  have htel : ∑ j ∈ Finset.Ico k n, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) =
      1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
    induction n, hkn using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      rw [Finset.sum_Ico_succ_top hkm, ih]
      push_cast
      ring
  rw [htel]
  have hk1 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
  linarith

private lemma exp_sum_Ico_inv_le_rpow {γ : ℝ} (hγ : 0 ≤ γ) {k n : ℕ} (hkn : k ≤ n) :
    Real.exp (∑ j ∈ Finset.Ico k n, γ * (1 / ((j : ℝ) + 2))) ≤
      (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ γ := by
  induction n, hkn using Nat.le_induction with
  | base =>
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    simp [div_self hk_ne]
  | succ m hkm ih =>
    rw [Finset.sum_Ico_succ_top hkm, Real.exp_add]
    have hstep_base : Real.exp (1 / ((m : ℝ) + 2)) ≤ ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      have hm2 : 0 < (m : ℝ) + 2 := by positivity
      have h1 : ((m : ℝ) + 1) / ((m : ℝ) + 2) ≤ Real.exp (-1 / ((m : ℝ) + 2)) := by
        have heq : -1 / ((m : ℝ) + 2) + 1 = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
          field_simp [hm2.ne']
          ring
        linarith [Real.add_one_le_exp (-1 / ((m : ℝ) + 2))]
      have hexp_inv : Real.exp (-1 / ((m : ℝ) + 2)) = (Real.exp (1 / ((m : ℝ) + 2)))⁻¹ := by
        rw [neg_div, Real.exp_neg]
      rw [hexp_inv] at h1
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / ((m : ℝ) + 2))).le)
        (div_nonneg hm2.le hm1.le)
      have hlhs : Real.exp (1 / ((m : ℝ) + 2)) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
          (((m : ℝ) + 2) / ((m : ℝ) + 1)) = Real.exp (1 / ((m : ℝ) + 2)) := by
        field_simp [hm1.ne', hm2.ne']
      have hrhs : Real.exp (1 / ((m : ℝ) + 2)) * (Real.exp (1 / ((m : ℝ) + 2)))⁻¹ *
          (((m : ℝ) + 2) / ((m : ℝ) + 1)) = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
        rw [mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
      linarith
    have hstep : Real.exp (γ * (1 / ((m : ℝ) + 2))) ≤
        (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ γ := by
      rw [mul_comm, Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le hstep_base hγ
    calc Real.exp (∑ j ∈ Finset.Ico k m, γ * (1 / ((j : ℝ) + 2))) *
            Real.exp (γ * (1 / ((m : ℝ) + 2)))
        ≤ (((m : ℝ) + 1) / ((k : ℝ) + 1)) ^ γ * (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ γ :=
          mul_le_mul ih hstep (Real.exp_pos _).le (by positivity)
      _ = ((((m : ℝ) + 1) / ((k : ℝ) + 1)) * (((m : ℝ) + 2) / ((m : ℝ) + 1))) ^ γ :=
          (Real.mul_rpow (by positivity) (by positivity)).symm
      _ = (((m + 1 : ℕ) : ℝ) + 1) ^ γ / ((k : ℝ) + 1) ^ γ := by
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hk1 : 0 < (k : ℝ) + 1 := by positivity
          have hprod : (((m : ℝ) + 1) / ((k : ℝ) + 1)) * (((m : ℝ) + 2) / ((m : ℝ) + 1)) =
              (((m + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) := by
            push_cast
            field_simp [hm1, hk1.ne']
            ring
          rw [hprod]
          exact Real.div_rpow (by positivity) hk1.le γ
      _ = ((((m + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) ^ γ :=
          (Real.div_rpow (by positivity) (by positivity) γ).symm

/-- **Sub-square-root polynomial growth of discrete urn transition products**: if `0 < θ`,
`0 < T₀`, and every complex root `z` of `A_W.toLinearMap.charpoly` satisfies `z.re < θ / 2`, then
there exist `C_Ψ > 0` and `β ∈ (0, 1 / 2)` such that
`‖urnTransitionProduct A_W T₀ θ k n‖ ≤ C_Ψ * ((n + 1) / (k + 1)) ^ β` for all `k ≤ n`. -/
theorem exists_norm_urnTransitionProduct_le {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A_W : W →L[ℝ] W) {T₀ θ : ℝ} (hT₀ : 0 < T₀) (hθ : 0 < θ)
    (hroots : ∀ z : ℂ, aeval z A_W.toLinearMap.charpoly = 0 → z.re < θ / 2) :
    ∃ C_Ψ : ℝ, 0 < C_Ψ ∧ ∃ β : ℝ, 0 < β ∧ β < 1 / 2 ∧
      ∀ {k n : ℕ}, k ≤ n →
        ‖urnTransitionProduct A_W T₀ θ k n‖ ≤ C_Ψ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ β := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let B₂ : W →L[ℝ] W := (1 / θ) • A_W - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ W
  obtain ⟨K, α, hK, hα, hexp₂⟩ := exists_exp_decay_shifted_urn_clm A_W hθ hroots
  let β : ℝ := max (1 / 4 : ℝ) (1 / 2 - α / 2)
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hβ_lt : β < 1 / 2 := max_lt (by norm_num) (by linarith)
  have hshift_le : 1 / 2 - β ≤ α / 2 := by linarith [le_max_right (1 / 4 : ℝ) (1 / 2 - α / 2)]
  let B_β : W →L[ℝ] W := (1 / θ) • A_W - β • ContinuousLinearMap.id ℝ W
  have hexp_β : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • B_β)‖ ≤ K * Real.exp (-(α / 2) * t) := by
    intro t ht
    let +nondep : NormedAlgebra ℚ (W →L[ℝ] W) := .restrictScalars ℚ ℝ _
    have hsplit : t • B_β = t • B₂ + (t * (1 / 2 - β)) • (1 : W →L[ℝ] W) := by
      ext u
      simp only [B_β, B₂, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        one_apply_eq_self, smul_sub, smul_smul]
      match_scalars <;> ring
    have hcomm : Commute (t • B₂) ((t * (1 / 2 - β)) • (1 : W →L[ℝ] W)) :=
      (Commute.one_right (t • B₂)).smul_right _
    rw [hsplit, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one, mul_smul_comm,
      mul_one, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (t * (1 / 2 - β)) * ‖NormedSpace.exp (t • B₂)‖
        ≤ Real.exp (t * (α / 2)) * (K * Real.exp (-α * t)) :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hshift_le ht))
            (hexp₂ t ht) (norm_nonneg _) (Real.exp_pos _).le
      _ = K * (Real.exp (t * (α / 2)) * Real.exp (-α * t)) := by ring
      _ = K * Real.exp (-(α / 2) * t) := by
          rw [← Real.exp_add]
          ring_nf
  obtain ⟨hadj, _, ⟨c₁, C₁, hc₁, hc₁C₁, hcoerc⟩, _, hlyap_u⟩ :=
    hurwitzLyapunovCLM_props_of_exp_le B_β hK (half_pos hα) hexp_β
  let P : W →L[ℝ] W := hurwitzLyapunovCLM B_β
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le hc₁ hc₁C₁
  let M : ℝ := C₁ * ‖B_β‖ ^ 2 / c₁
  have hM_nn : 0 ≤ M := by positivity
  let s : ℕ → ℝ := fun j ↦ θ / urnTotalWeight T₀ θ j
  have hs_pos : ∀ j : ℕ, 0 < s j := fun j ↦ div_pos hθ (urnTotalWeight_pos hT₀ hθ j)
  have hV_step : ∀ (j : ℕ) (w : W),
      ⟪(ContinuousLinearMap.id ℝ W + (1 / urnTotalWeight T₀ θ j) • A_W) w,
        P ((ContinuousLinearMap.id ℝ W + (1 / urnTotalWeight T₀ θ j) • A_W) w)⟫ ≤
        Real.exp (2 * β * s j + (β ^ 2 + M) * s j ^ 2) * ⟪w, P w⟫ := by
    intro j w
    have hw_eq : (ContinuousLinearMap.id ℝ W + (1 / urnTotalWeight T₀ θ j) • A_W) w =
        (1 + β * s j) • w + s j • B_β w := by
      simp only [B_β, s, add_apply, ContinuousLinearMap.id_apply, smul_apply, sub_apply, smul_sub,
        smul_smul, add_smul, one_smul]
      have hsc : s j * (1 / θ) = 1 / urnTotalWeight T₀ θ j := by
        dsimp [s]
        field_simp [hθ.ne']
      rw [hsc]
      module
    rw [hw_eq]
    have hsymm_w : ⟪B_β w, P w⟫ = ⟪P w, B_β w⟫ := real_inner_comm _ _
    have hexpand : ⟪(1 + β * s j) • w + s j • B_β w,
        P ((1 + β * s j) • w + s j • B_β w)⟫ =
        (1 + β * s j) ^ 2 * ⟪w, P w⟫ +
          (1 + β * s j) * s j * (2 * ⟪P w, B_β w⟫) + s j ^ 2 * ⟪B_β w, P (B_β w)⟫ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      have hcomm1 : ⟪w, P (B_β w)⟫ = ⟪P w, B_β w⟫ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
      rw [hsymm_w, hcomm1]
      ring
    rw [hexpand, hlyap_u w]
    have hmid_le : (1 + β * s j) * s j * (-‖w‖ ^ 2) ≤ 0 := by
      have h1 : 0 ≤ (1 + β * s j) * s j :=
        mul_nonneg (add_nonneg zero_le_one (mul_nonneg hβ_pos.le (hs_pos j).le)) (hs_pos j).le
      nlinarith [sq_nonneg ‖w‖]
    have hBw_le : ⟪B_β w, P (B_β w)⟫ ≤ M * ⟪w, P w⟫ := by
      calc ⟪B_β w, P (B_β w)⟫ ≤ C₁ * ‖B_β w‖ ^ 2 := (hcoerc (B_β w)).2
        _ ≤ C₁ * (‖B_β‖ * ‖w‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (B_β.le_opNorm w) 2) hC₁_pos.le
        _ = M * (c₁ * ‖w‖ ^ 2) := by
            dsimp [M]
            field_simp [hc₁.ne']
        _ ≤ M * ⟪w, P w⟫ := mul_le_mul_of_nonneg_left (hcoerc w).1 hM_nn
    have hVw_nn : 0 ≤ ⟪w, P w⟫ := le_trans (by positivity) (hcoerc w).1
    have hquad : (1 + β * s j) ^ 2 * ⟪w, P w⟫ +
        (1 + β * s j) * s j * (-‖w‖ ^ 2) + s j ^ 2 * ⟪B_β w, P (B_β w)⟫ ≤
        (1 + (2 * β * s j + (β ^ 2 + M) * s j ^ 2)) * ⟪w, P w⟫ := by
      have h3 : s j ^ 2 * ⟪B_β w, P (B_β w)⟫ ≤ s j ^ 2 * (M * ⟪w, P w⟫) :=
        mul_le_mul_of_nonneg_left hBw_le (sq_nonneg _)
      linarith [show (1 + β * s j) ^ 2 * ⟪w, P w⟫ + s j ^ 2 * (M * ⟪w, P w⟫) =
        (1 + (2 * β * s j + (β ^ 2 + M) * s j ^ 2)) * ⟪w, P w⟫ by ring]
    exact hquad.trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (2 * β * s j + (β ^ 2 + M) * s j ^ 2)]) hVw_nn)
  let c₀ : ℝ := min T₀ θ
  have hc₀_pos : 0 < c₀ := lt_min hT₀ hθ
  let K_rem : ℝ := 2 * β * (|2 * θ - T₀| / c₀) + (β ^ 2 + M) * (2 * (θ / c₀) ^ 2)
  have hK_rem_nn : 0 ≤ K_rem := by positivity
  have hterm_bound : ∀ j : ℕ,
      2 * β * s j + (β ^ 2 + M) * s j ^ 2 ≤
        2 * β * (1 / ((j : ℝ) + 2)) + K_rem * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
    intro j
    have hj1 : 0 < (j : ℝ) + 1 := by positivity
    have hj2 : 0 < (j : ℝ) + 2 := by positivity
    have hTj_ge : c₀ * ((j : ℝ) + 1) ≤ urnTotalWeight T₀ θ j := by
      rw [urnTotalWeight_def]
      have h1 : c₀ ≤ T₀ := min_le_left _ _
      have h2 : c₀ ≤ θ := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hTj_pos : 0 < urnTotalWeight T₀ θ j := urnTotalWeight_pos hT₀ hθ j
    have htel_id : 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) =
        1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
      field_simp [hj1.ne', hj2.ne']
      ring
    have hs_diff : s j - 1 / ((j : ℝ) + 2) ≤
        (|2 * θ - T₀| / c₀) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
      have hid : s j - 1 / ((j : ℝ) + 2) =
          (2 * θ - T₀) / (urnTotalWeight T₀ θ j * ((j : ℝ) + 2)) := by
        dsimp [s]
        rw [urnTotalWeight_def]
        field_simp [hTj_pos.ne', hj2.ne']
        ring
      rw [hid, ← htel_id]
      calc (2 * θ - T₀) / (urnTotalWeight T₀ θ j * ((j : ℝ) + 2))
          ≤ |2 * θ - T₀| / (urnTotalWeight T₀ θ j * ((j : ℝ) + 2)) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |2 * θ - T₀| / ((c₀ * ((j : ℝ) + 1)) * ((j : ℝ) + 2)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_right hTj_ge hj2.le)
        _ = (|2 * θ - T₀| / c₀) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by
            simp only [div_eq_mul_inv, mul_inv]
            ring
    have hs_sq : s j ^ 2 ≤
        (2 * (θ / c₀) ^ 2) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
      have hs_le : s j ≤ (θ / c₀) / ((j : ℝ) + 1) := by
        calc s j ≤ θ / (c₀ * ((j : ℝ) + 1)) :=
              div_le_div_of_nonneg_left hθ.le (by positivity) hTj_ge
          _ = (θ / c₀) / ((j : ℝ) + 1) := (div_div _ _ _).symm
      rw [← htel_id]
      have hj_prod : ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ 2 * ((j : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hinv_sq : 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc s j ^ 2 ≤ ((θ / c₀) / ((j : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (hs_pos j).le hs_le 2
        _ = (θ / c₀) ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
            rw [div_pow, one_div, div_eq_mul_inv]
        _ ≤ (θ / c₀) ^ 2 * (2 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hinv_sq (sq_nonneg _)
        _ = (2 * (θ / c₀) ^ 2) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by ring
    have h1 := mul_le_mul_of_nonneg_left hs_diff (by positivity : 0 ≤ 2 * β)
    have h2 := mul_le_mul_of_nonneg_left hs_sq (by positivity : 0 ≤ β ^ 2 + M)
    dsimp [K_rem]
    linarith
  let C_Ψ : ℝ := Real.sqrt ((C₁ / c₁) * Real.exp K_rem)
  have hC_Ψ_pos : 0 < C_Ψ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C_Ψ, hC_Ψ_pos, β, hβ_pos, hβ_lt, fun {k n} hkn ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hV_iter : ⟪urnTransitionProduct A_W T₀ θ k n u,
      P (urnTransitionProduct A_W T₀ θ k n u)⟫ ≤
      Real.exp (∑ j ∈ Finset.Ico k n, (2 * β * s j + (β ^ 2 + M) * s j ^ 2)) * ⟪u, P u⟫ := by
    induction n, hkn using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      rw [urnTransitionProduct_succ_of_le A_W T₀ θ hkm, ContinuousLinearMap.comp_apply,
        Finset.sum_Ico_succ_top hkm, Real.exp_add]
      calc ⟪(ContinuousLinearMap.id ℝ W + (1 / urnTotalWeight T₀ θ m) • A_W)
              (urnTransitionProduct A_W T₀ θ k m u),
            P ((ContinuousLinearMap.id ℝ W + (1 / urnTotalWeight T₀ θ m) • A_W)
              (urnTransitionProduct A_W T₀ θ k m u))⟫
          ≤ Real.exp (2 * β * s m + (β ^ 2 + M) * s m ^ 2) *
              ⟪urnTransitionProduct A_W T₀ θ k m u, P (urnTransitionProduct A_W T₀ θ k m u)⟫ :=
            hV_step m _
        _ ≤ Real.exp (2 * β * s m + (β ^ 2 + M) * s m ^ 2) *
              (Real.exp (∑ j ∈ Finset.Ico k m, (2 * β * s j + (β ^ 2 + M) * s j ^ 2)) *
                ⟪u, P u⟫) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by ring
  have hsum_le : ∑ j ∈ Finset.Ico k n, (2 * β * s j + (β ^ 2 + M) * s j ^ 2) ≤
      (∑ j ∈ Finset.Ico k n, (2 * β) * (1 / ((j : ℝ) + 2))) + K_rem := by
    calc ∑ j ∈ Finset.Ico k n, (2 * β * s j + (β ^ 2 + M) * s j ^ 2)
        ≤ ∑ j ∈ Finset.Ico k n,
            (2 * β * (1 / ((j : ℝ) + 2)) + K_rem * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2))) :=
          Finset.sum_le_sum fun j _ ↦ hterm_bound j
      _ = (∑ j ∈ Finset.Ico k n, (2 * β) * (1 / ((j : ℝ) + 2))) +
            K_rem * ∑ j ∈ Finset.Ico k n, (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ j ∈ Finset.Ico k n, (2 * β) * (1 / ((j : ℝ) + 2))) + K_rem * 1 :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (sum_Ico_inv_sub_inv_le k n hkn) hK_rem_nn)
      _ = _ := by ring
  have hexp_le : Real.exp (∑ j ∈ Finset.Ico k n, (2 * β * s j + (β ^ 2 + M) * s j ^ 2)) ≤
      Real.exp K_rem * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 * β) := by
    calc Real.exp (∑ j ∈ Finset.Ico k n, (2 * β * s j + (β ^ 2 + M) * s j ^ 2))
        ≤ Real.exp ((∑ j ∈ Finset.Ico k n, (2 * β) * (1 / ((j : ℝ) + 2))) + K_rem) :=
          Real.exp_le_exp.mpr hsum_le
      _ = Real.exp K_rem * Real.exp (∑ j ∈ Finset.Ico k n, (2 * β) * (1 / ((j : ℝ) + 2))) := by
          rw [Real.exp_add, mul_comm]
      _ ≤ Real.exp K_rem * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 * β) :=
          mul_le_mul_of_nonneg_left (exp_sum_Ico_inv_le_rpow (by positivity) hkn)
            (Real.exp_pos _).le
  have hnorm_sq : ‖urnTransitionProduct A_W T₀ θ k n u‖ ^ 2 ≤
      (C_Ψ * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ β * ‖u‖) ^ 2 := by
    have hVu_nn : 0 ≤ ⟪u, P u⟫ := le_trans (by positivity) (hcoerc u).1
    have h1 : c₁ * ‖urnTransitionProduct A_W T₀ θ k n u‖ ^ 2 ≤
        Real.exp K_rem * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 * β) * (C₁ * ‖u‖ ^ 2) := by
      calc c₁ * ‖urnTransitionProduct A_W T₀ θ k n u‖ ^ 2
          ≤ ⟪urnTransitionProduct A_W T₀ θ k n u, P (urnTransitionProduct A_W T₀ θ k n u)⟫ :=
            (hcoerc _).1
        _ ≤ Real.exp (∑ j ∈ Finset.Ico k n, (2 * β * s j + (β ^ 2 + M) * s j ^ 2)) * ⟪u, P u⟫ :=
            hV_iter
        _ ≤ Real.exp K_rem * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 * β) * (C₁ * ‖u‖ ^ 2) :=
            mul_le_mul hexp_le (hcoerc u).2 hVu_nn (by positivity)
    have hrpow_sq : ((((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ β) ^ 2 =
        (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 * β) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      ring_nf
    have hC_sq : C_Ψ ^ 2 = (C₁ / c₁) * Real.exp K_rem :=
      Real.sq_sqrt (by positivity)
    have hdiv_rew : C₁ / c₁ * Real.exp K_rem *
        (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 * β) * ‖u‖ ^ 2 =
        (C₁ * Real.exp K_rem * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 * β) * ‖u‖ ^ 2) / c₁ := by
      ring
    rw [mul_pow, mul_pow, hC_sq, hrpow_sq, hdiv_rew]
    exact (le_div_iff₀' hc₁).mpr (by
      calc c₁ * ‖urnTransitionProduct A_W T₀ θ k n u‖ ^ 2
          ≤ Real.exp K_rem * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 * β) * (C₁ * ‖u‖ ^ 2) := h1
        _ = C₁ * Real.exp K_rem * (((n : ℝ) + 1) / ((k : ℝ) + 1)) ^ (2 * β) * ‖u‖ ^ 2 := by ring)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq

/-! ### 3. Step Covariance Matrix and Existence and Uniqueness of Mahmoud's Covariance -/

section AsymptoticCovariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-step asymptotic conditional covariance matrix
`M = Aᵀ * (diag(v₁) - v₁ ⊗ v₁) * A` associated with a replacement matrix `A` and probability
vector `v₁`. -/
def urnStepCovMatrix (A : Matrix ι ι ℝ) (v₁ : ι → ℝ) : Matrix ι ι ℝ :=
  Aᵀ * (Matrix.diagonal v₁ - Matrix.vecMulVec v₁ v₁) * A

/-- Definitional unfolding of `ProbabilityTheory.urnStepCovMatrix`. -/
theorem urnStepCovMatrix_def (A : Matrix ι ι ℝ) (v₁ : ι → ℝ) :
    urnStepCovMatrix A v₁ = Aᵀ * (Matrix.diagonal v₁ - Matrix.vecMulVec v₁ v₁) * A := by
  rfl

/-- `urnStepCovMatrix A v₁` is symmetric positive semidefinite whenever `v₁ ≥ 0` and
`∑ i, v₁ i = 1`. -/
theorem posSemidef_urnStepCovMatrix (A : Matrix ι ι ℝ) {v₁ : ι → ℝ}
    (hv₁_nn : ∀ i : ι, 0 ≤ v₁ i) (hv₁_sum : ∑ i : ι, v₁ i = 1) :
    (urnStepCovMatrix A v₁).PosSemidef := by
  have hHerm : (urnStepCovMatrix A v₁).IsHermitian := by
    rw [urnStepCovMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sub,
      Matrix.diagonal_transpose]
    have hv : (Matrix.vecMulVec v₁ v₁)ᵀ = Matrix.vecMulVec v₁ v₁ := by
      ext i j
      simp [Matrix.vecMulVec_apply, mul_comm]
    rw [hv, Matrix.mul_assoc]
  refine ⟨hHerm, fun x ↦ ?_⟩
  simp only [star_trivial]
  have hfsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * urnStepCovMatrix A v₁ i j * xj) =
      ∑ i : ι, ∑ j : ι, x i * urnStepCovMatrix A v₁ i j * x j := by
    rw [Finsupp.sum_fintype x _ (fun i ↦ by simp [Finsupp.sum])]
    exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype x _ (fun _ ↦ mul_zero _)
  rw [hfsum]
  let y : ι → ℝ := A *ᵥ ⇑x
  let ybar : ℝ := ∑ c : ι, v₁ c * y c
  have hquad : (∑ i : ι, ∑ j : ι, x i * urnStepCovMatrix A v₁ i j * x j) =
      ∑ c : ι, v₁ c * (y c - ybar) ^ 2 := by
    have hlhs : (∑ i : ι, ∑ j : ι, x i * urnStepCovMatrix A v₁ i j * x j) =
        (∑ c : ι, v₁ c * y c ^ 2) - ybar ^ 2 := by
      have hexp1 : ∀ i j : ι, urnStepCovMatrix A v₁ i j =
          (∑ c : ι, v₁ c * A c i * A c j) -
            (∑ c : ι, v₁ c * A c i) * (∑ d : ι, v₁ d * A d j) := by
        intro i j
        rw [urnStepCovMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
        congr 1
        · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
      simp_rw [hexp1, mul_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · calc ∑ i : ι, ∑ j : ι, x i * (∑ c : ι, v₁ c * A c i * A c j) * x j
            = ∑ i : ι, ∑ j : ι, ∑ c : ι, x i * (v₁ c * A c i * A c j) * x j := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ i : ι, ∑ c : ι, ∑ j : ι, x i * (v₁ c * A c i * A c j) * x j :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ c : ι, ∑ i : ι, ∑ j : ι, x i * (v₁ c * A c i * A c j) * x j := Finset.sum_comm
          _ = ∑ c : ι, v₁ c * ((∑ i : ι, A c i * x i) * (∑ j : ι, A c j * x j)) := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ c : ι, v₁ c * y c ^ 2 := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              have hyc : y c = ∑ i : ι, A c i * x i := rfl
              rw [hyc, sq]
      · have hybar : ∑ i : ι, x i * (∑ c : ι, v₁ c * A c i) = ybar := by
          dsimp [ybar, y, Matrix.mulVec, dotProduct]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        calc ∑ i : ι, ∑ j : ι,
                x i * ((∑ c : ι, v₁ c * A c i) * (∑ d : ι, v₁ d * A d j)) * x j
            = (∑ i : ι, x i * (∑ c : ι, v₁ c * A c i)) *
                (∑ j : ι, x j * (∑ d : ι, v₁ d * A d j)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ybar ^ 2 := by rw [hybar, sq]
    have hrhs : (∑ c : ι, v₁ c * (y c - ybar) ^ 2) =
        (∑ c : ι, v₁ c * y c ^ 2) - ybar ^ 2 := by
      have h1 : ∀ c : ι, v₁ c * (y c - ybar) ^ 2 =
          v₁ c * y c ^ 2 - 2 * ybar * (v₁ c * y c) + ybar ^ 2 * v₁ c := fun c ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv₁_sum,
        mul_one]
      dsimp [ybar]
      ring
    exact hlhs.trans hrhs.symm
  rw [hquad]
  exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hv₁_nn c) (sq_nonneg _)

/-- When `A` has constant row sum `θ` and `∑ j, v₁ j = 1`, `urnStepCovMatrix A v₁` has zero row
sums. -/
theorem urnStepCovMatrix_row_sum (A : Matrix ι ι ℝ) {θ : ℝ} {v₁ : ι → ℝ}
    (hrow : ∀ c, ∑ j : ι, A c j = θ) (hv₁_sum : ∑ j : ι, v₁ j = 1) (i : ι) :
    ∑ j : ι, urnStepCovMatrix A v₁ i j = 0 := by
  have hmul : ∑ j : ι, urnStepCovMatrix A v₁ i j =
      (urnStepCovMatrix A v₁ *ᵥ fun _ ↦ 1) i := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmul, urnStepCovMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hA1 : A *ᵥ (fun _ : ι ↦ (1 : ℝ)) = fun _ ↦ θ := by
    ext c; simp [Matrix.mulVec, dotProduct, hrow c]
  have hmid : (Matrix.diagonal v₁ - Matrix.vecMulVec v₁ v₁) *ᵥ (fun _ : ι ↦ θ) = 0 := by
    ext c
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
    have hsum : (∑ i : ι, v₁ c * v₁ i * θ) = (v₁ c * θ) * ∑ i : ι, v₁ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hv₁_sum, mul_one, sub_self]
  rw [hA1, hmid, Matrix.mulVec_zero, Pi.zero_apply]

/-- When `A` has constant row sum `θ` and `∑ j, v₁ j = 1`, `urnStepCovMatrix A v₁` has zero column
sums. -/
theorem urnStepCovMatrix_col_sum (A : Matrix ι ι ℝ) {θ : ℝ} {v₁ : ι → ℝ}
    (hrow : ∀ c, ∑ j : ι, A c j = θ) (hv₁_sum : ∑ j : ι, v₁ j = 1) (j : ι) :
    ∑ i : ι, urnStepCovMatrix A v₁ i j = 0 := by
  have hsymm : ∀ i : ι, urnStepCovMatrix A v₁ i j = urnStepCovMatrix A v₁ j i := fun i ↦ by
    have htr : (urnStepCovMatrix A v₁)ᵀ = urnStepCovMatrix A v₁ := by
      rw [urnStepCovMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.diagonal_transpose]
      have hv : (Matrix.vecMulVec v₁ v₁)ᵀ = Matrix.vecMulVec v₁ v₁ := by
        ext r s; simp [Matrix.vecMulVec_apply, mul_comm]
      rw [hv, Matrix.mul_assoc]
    exact congrFun (congrFun htr j) i
  simp_rw [hsymm]
  exact urnStepCovMatrix_row_sum A hrow hv₁_sum j

/-- Mahmoud's asymptotic covariance matrix `Σ_∞` for a small-index balanced multicolor Pólya urn,
defined by lifting the continuous-time semigroup integral
`∫ t in Set.Ioi 0, exp (t • B₂) ∘L M_W ∘L (exp (t • B₂)).adjoint` from `zeroSumSubmodule ι` to
`Matrix ι ι ℝ`, where `B₂ = θ⁻¹ • A_W - (1 / 2) • id`. -/
noncomputable def urnAsymptoticCov (A : Matrix ι ι ℝ) (θ : ℝ) (v₁ : ι → ℝ)
    (hrow : ∀ c, ∑ j : ι, A c j = θ) : Matrix ι ι ℝ :=
  let A_W := urnZeroSumCLM A θ hrow
  let B₂ := (1 / θ) • A_W - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (zeroSumSubmodule ι)
  let M_W := zeroSumRestrictCLM (urnStepCovMatrix A v₁)
  zeroSumLiftMatrix
    (∫ t in Set.Ioi (0 : ℝ),
      NormedSpace.exp (t • B₂) ∘L M_W ∘L (NormedSpace.exp (t • B₂)).adjoint)

/-- Zero row sums of `urnAsymptoticCov`. -/
theorem urnAsymptoticCov_row_sum (A : Matrix ι ι ℝ) (θ : ℝ) (v₁ : ι → ℝ)
    (hrow : ∀ c, ∑ j : ι, A c j = θ) (i : ι) :
    ∑ j : ι, urnAsymptoticCov A θ v₁ hrow i j = 0 :=
  zeroSumLiftMatrix_row_sum _ i

/-- Zero column sums of `urnAsymptoticCov`. -/
theorem urnAsymptoticCov_col_sum (A : Matrix ι ι ℝ) (θ : ℝ) (v₁ : ι → ℝ)
    (hrow : ∀ c, ∑ j : ι, A c j = θ) (j : ι) :
    ∑ i : ι, urnAsymptoticCov A θ v₁ hrow i j = 0 :=
  zeroSumLiftMatrix_col_sum _ j

omit [DecidableEq ι] in
private lemma zeroSumRestrictCLM_self_adjoint_and_nonneg {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) :
    (zeroSumRestrictCLM M).adjoint = zeroSumRestrictCLM M ∧
      ∀ w : zeroSumSubmodule ι, 0 ≤ ⟪w, zeroSumRestrictCLM M w⟫ := by
  have htr : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.isHermitian.eq]
  refine ⟨?_, fun w ↦ ?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, zeroSumRestrictCLM_apply,
      zeroSumRestrictCLM_apply, inner_zeroSumProj_right, inner_zeroSumProj_left]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Matrix.mulVec]
    calc ∑ i : ι, (u : EuclideanSpace ℝ ι) i * ∑ j : ι, M i j * (v : EuclideanSpace ℝ ι) j
        = ∑ j : ι, ∑ i : ι, (v : EuclideanSpace ℝ ι) j * M i j * (u : EuclideanSpace ℝ ι) i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : ι, (v : EuclideanSpace ℝ ι) j * ∑ i : ι, M j i * (u : EuclideanSpace ℝ ι) i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hij : M i j = M j i := congrFun (congrFun htr j) i
          rw [hij]
          ring
      _ = ∑ j : ι, (∑ i : ι, M j i * (u : EuclideanSpace ℝ ι) i) * (v : EuclideanSpace ℝ ι) j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · rw [zeroSumRestrictCLM_apply, inner_zeroSumProj_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    have hdot := hM.dotProduct_mulVec_nonneg (w : EuclideanSpace ℝ ι).ofLp
    simpa only [star_trivial, dotProduct_comm] using hdot

/-- `urnAsymptoticCov A θ v₁ hrow` is symmetric positive semidefinite under `0 < θ`, `v₁ ≥ 0`,
`∑ i, v₁ i = 1`, and the small-index spectral gap `z.re < θ / 2`. -/
theorem posSemidef_urnAsymptoticCov (A : Matrix ι ι ℝ) {θ : ℝ} {v₁ : ι → ℝ}
    (hrow : ∀ c, ∑ j : ι, A c j = θ) (hθ : 0 < θ)
    (hv₁_nn : ∀ i : ι, 0 ≤ v₁ i) (hv₁_sum : ∑ i : ι, v₁ i = 1)
    (hroots : ∀ z : ℂ, aeval z (urnZeroSumCLM A θ hrow).toLinearMap.charpoly = 0 → z.re < θ / 2) :
    (urnAsymptoticCov A θ v₁ hrow).PosSemidef := by
  let A_W := urnZeroSumCLM A θ hrow
  let B₂ := (1 / θ) • A_W - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (zeroSumSubmodule ι)
  let M_W := zeroSumRestrictCLM (urnStepCovMatrix A v₁)
  obtain ⟨hM_adj, hM_nn⟩ := zeroSumRestrictCLM_self_adjoint_and_nonneg
    (posSemidef_urnStepCovMatrix A hv₁_nn hv₁_sum)
  obtain ⟨K, α, hK, hα, hexp⟩ := exists_exp_decay_shifted_urn_clm A_W hθ hroots
  let F : ℝ → (zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) := fun t ↦
    NormedSpace.exp (t • B₂) ∘L M_W ∘L (NormedSpace.exp (t • B₂)).adjoint
  have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    (integrableOn_conj_exp_Ioi B₂ M_W hK hα hexp).1
  have hdef : urnAsymptoticCov A θ v₁ hrow =
      zeroSumLiftMatrix (∫ t in Set.Ioi (0 : ℝ), F t) := rfl
  rw [hdef]
  refine posSemidef_zeroSumLiftMatrix ?_ fun w ↦ ?_
  · rw [← clmAdjointCLM_apply,
      ← (clmAdjointCLM (W := zeroSumSubmodule ι)).integral_comp_comm hF_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hM_adj' : M_W.adjoint = M_W := hM_adj
    simp only [F, clmAdjointCLM_apply, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
    rw [hM_adj']
  · let eval_ww : (zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) →L[ℝ] ℝ :=
      (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ (zeroSumSubmodule ι) w)
    have heval : ∀ T : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι, ⟪w, T w⟫ = eval_ww T :=
      fun _ ↦ rfl
    rw [heval, ← eval_ww.integral_comp_comm hF_int]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t _ ↦ ?_
    change 0 ≤ ⟪w, NormedSpace.exp (t • B₂) (M_W ((NormedSpace.exp (t • B₂)).adjoint w))⟫
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact hM_nn _

/-- **Mahmoud's continuous Lyapunov covariance equation**: under `0 < θ`, `∑ i, v₁ i = 1`, and the
small-index spectral gap `z.re < θ / 2` on `zeroSumSubmodule ι`, `Σ_∞ = urnAsymptoticCov ...`
solves `θ • Σ_∞ = Aᵀ * Σ_∞ + Σ_∞ * A + θ • urnStepCovMatrix A v₁`. -/
theorem urnAsymptoticCov_lyapunov (A : Matrix ι ι ℝ) {θ : ℝ} {v₁ : ι → ℝ}
    (hrow : ∀ c, ∑ j : ι, A c j = θ) (hθ : 0 < θ) (hv₁_sum : ∑ i : ι, v₁ i = 1)
    (hroots : ∀ z : ℂ, aeval z (urnZeroSumCLM A θ hrow).toLinearMap.charpoly = 0 → z.re < θ / 2) :
    θ • urnAsymptoticCov A θ v₁ hrow =
      Aᵀ * urnAsymptoticCov A θ v₁ hrow + urnAsymptoticCov A θ v₁ hrow * A +
        θ • urnStepCovMatrix A v₁ := by
  let A_W := urnZeroSumCLM A θ hrow
  let B₂ := (1 / θ) • A_W - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (zeroSumSubmodule ι)
  let M_W := zeroSumRestrictCLM (urnStepCovMatrix A v₁)
  obtain ⟨K, α, hK, hα, hexp⟩ := exists_exp_decay_shifted_urn_clm A_W hθ hroots
  let F : ℝ → (zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) := fun t ↦
    NormedSpace.exp (t • B₂) ∘L M_W ∘L (NormedSpace.exp (t • B₂)).adjoint
  let F' : ℝ → (zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) := fun t ↦
    B₂ ∘L F t + F t ∘L B₂.adjoint
  have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    (integrableOn_conj_exp_Ioi B₂ M_W hK hα hexp).1
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B₂))
        (B₂ ∘L NormedSpace.exp (t • B₂)) t := by
      simpa only [ContinuousLinearMap.mul_def] using hasDerivAt_exp_smul_const' B₂ t
    have hd_left : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B₂) ∘L M_W)
        ((B₂ ∘L NormedSpace.exp (t • B₂)) ∘L M_W) t :=
      (hd1.clm_comp (hasDerivAt_const t M_W)).congr_deriv (by simp)
    have hd_adj : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • B₂)).adjoint)
        ((NormedSpace.exp (t • B₂)).adjoint ∘L B₂.adjoint) t := by
      have hcomp := (clmAdjointCLM (W := zeroSumSubmodule ι)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const' B₂ t)
      simpa only [Function.comp_def, clmAdjointCLM_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.adjoint_comp] using hcomp
    simpa only [F, F', ContinuousLinearMap.comp_assoc] using hd_left.clm_comp hd_adj
  let leftB : (zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) →L[ℝ]
      (zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) :=
    ContinuousLinearMap.compL ℝ (zeroSumSubmodule ι) (zeroSumSubmodule ι) (zeroSumSubmodule ι) B₂
  let rightB : (zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) →L[ℝ]
      (zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) :=
    (ContinuousLinearMap.compL ℝ (zeroSumSubmodule ι) (zeroSumSubmodule ι)
      (zeroSumSubmodule ι)).flip B₂.adjoint
  have hF'_int : IntegrableOn F' (Set.Ioi (0 : ℝ)) :=
    (leftB.integrable_comp hF_int).add (rightB.integrable_comp hF_int)
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (f := F)
      (a := fun t : ℝ ↦ (K ^ 2 * ‖M_W‖) * Real.exp ((-2 * α) * t)) ?_ ?_
    · filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
      have hnormB : ‖NormedSpace.exp (t • B₂)‖ ≤ K * Real.exp (-α * t) := hexp t ht
      have hnormAdj : ‖(NormedSpace.exp (t • B₂)).adjoint‖ = ‖NormedSpace.exp (t • B₂)‖ :=
        ContinuousLinearMap.adjoint.norm_map _
      calc ‖F t‖ ≤ ‖NormedSpace.exp (t • B₂)‖ * (‖M_W‖ * ‖(NormedSpace.exp (t • B₂)).adjoint‖) :=
            (NormedSpace.exp (t • B₂)).opNorm_comp_le _ |>.trans
              (mul_le_mul_of_nonneg_left (M_W.opNorm_comp_le _) (norm_nonneg _))
        _ ≤ ‖M_W‖ * (K * Real.exp (-α * t)) ^ 2 := by
            rw [hnormAdj]
            have hsq : ‖NormedSpace.exp (t • B₂)‖ * (‖M_W‖ * ‖NormedSpace.exp (t • B₂)‖) =
                ‖M_W‖ * ‖NormedSpace.exp (t • B₂)‖ ^ 2 := by ring
            rw [hsq]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnormB 2)
              (norm_nonneg _)
        _ = (K ^ 2 * ‖M_W‖) * Real.exp ((-2 * α) * t) := by
            rw [mul_pow, ← Real.exp_natCast_mul]
            ring_nf
    · have hlin : Tendsto (fun t : ℝ ↦ (-2 * α) * t) atTop atBot :=
        Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (K ^ 2 * ‖M_W‖)
  let Q_W : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι := ∫ t in Set.Ioi (0 : ℝ), F t
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int hF_tendsto
  have hF0 : F 0 = M_W := by
    simp [F, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  rw [hF0, zero_sub] at hftc
  have hB₂_lyap : B₂ ∘L Q_W + Q_W ∘L B₂.adjoint = -M_W := by
    have hpull : ∫ t in Set.Ioi (0 : ℝ), F' t = B₂ ∘L Q_W + Q_W ∘L B₂.adjoint := by
      change ∫ t in Set.Ioi (0 : ℝ), (leftB (F t) + rightB (F t)) = _
      rw [MeasureTheory.integral_add (leftB.integrable_comp hF_int)
        (rightB.integrable_comp hF_int), leftB.integral_comp_comm hF_int,
        rightB.integral_comp_comm hF_int]
      rfl
    exact hpull.symm.trans hftc
  have hAW_lyap : θ • Q_W = A_W ∘L Q_W + Q_W ∘L A_W.adjoint + θ • M_W := by
    have hsmul := congrArg (fun T : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι ↦ θ • T) hB₂_lyap
    have hexp_B₂ : θ • (B₂ ∘L Q_W + Q_W ∘L B₂.adjoint) =
        A_W ∘L Q_W + Q_W ∘L A_W.adjoint - θ • Q_W := by
      ext w j
      have hB₂_adj : B₂.adjoint =
          (1 / θ) • A_W.adjoint - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (zeroSumSubmodule ι) := by
        simp [B₂, map_sub, map_smul, ContinuousLinearMap.adjoint_id]
      simp only [B₂, hB₂_adj, smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_sub, map_smul, AddSubgroupClass.coe_sub,
        Submodule.coe_add, SetLike.val_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      field_simp [hθ.ne']
      ring
    rw [hexp_B₂, smul_neg] at hsmul
    calc θ • Q_W
        = (A_W ∘L Q_W + Q_W ∘L A_W.adjoint) -
            (A_W ∘L Q_W + Q_W ∘L A_W.adjoint - θ • Q_W) := by abel
      _ = (A_W ∘L Q_W + Q_W ∘L A_W.adjoint) - (-(θ • M_W)) := by rw [hsmul]
      _ = A_W ∘L Q_W + Q_W ∘L A_W.adjoint + θ • M_W := by abel
  have hlift_lin : ∀ (S T : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) (c : ℝ),
      zeroSumLiftMatrix (S + T) = zeroSumLiftMatrix S + zeroSumLiftMatrix T ∧
        zeroSumLiftMatrix (c • S) = c • zeroSumLiftMatrix S := by
    intro S T c
    refine ⟨?_, ?_⟩
    · apply Matrix.ext_of_mulVec_single
      intro j; ext i
      rw [zeroSumLiftMatrix_mulVec, Matrix.add_mulVec, Pi.add_apply, zeroSumLiftMatrix_mulVec,
        zeroSumLiftMatrix_mulVec]
      rfl
    · apply Matrix.ext_of_mulVec_single
      intro j; ext i
      rw [zeroSumLiftMatrix_mulVec, Matrix.smul_mulVec, Pi.smul_apply, zeroSumLiftMatrix_mulVec]
      rfl
  have hM_lift : zeroSumLiftMatrix M_W = urnStepCovMatrix A v₁ :=
    zeroSumLiftMatrix_zeroSumRestrictCLM _ (urnStepCovMatrix_row_sum A hrow hv₁_sum)
      (urnStepCovMatrix_col_sum A hrow hv₁_sum)
  change θ • zeroSumLiftMatrix Q_W =
    Aᵀ * zeroSumLiftMatrix Q_W + zeroSumLiftMatrix Q_W * A + θ • urnStepCovMatrix A v₁
  rw [← (hlift_lin Q_W 0 θ).2, hAW_lyap, (hlift_lin _ (θ • M_W) 1).1,
    zeroSumLiftMatrix_lyapunov, (hlift_lin M_W 0 θ).2, hM_lift]

/-- **Uniqueness of Mahmoud's asymptotic covariance**: any matrix `Q` with zero row sums and zero
column sums solving `θ • Q = Aᵀ * Q + Q * A + θ • urnStepCovMatrix A v₁` equals
`urnAsymptoticCov A θ v₁ hrow`. -/
theorem eq_urnAsymptoticCov_of_lyapunov (A Q : Matrix ι ι ℝ) {θ : ℝ} {v₁ : ι → ℝ}
    (hrow : ∀ c, ∑ j : ι, A c j = θ) (hθ : 0 < θ) (hv₁_sum : ∑ i : ι, v₁ i = 1)
    (hroots : ∀ z : ℂ, aeval z (urnZeroSumCLM A θ hrow).toLinearMap.charpoly = 0 → z.re < θ / 2)
    (hQ_row : ∀ i, ∑ j : ι, Q i j = 0) (hQ_col : ∀ j, ∑ i : ι, Q i j = 0)
    (hQ_lyap : θ • Q = Aᵀ * Q + Q * A + θ • urnStepCovMatrix A v₁) :
    Q = urnAsymptoticCov A θ v₁ hrow := by
  let covInf := urnAsymptoticCov A θ v₁ hrow
  have hcovInf_lyap := urnAsymptoticCov_lyapunov A hrow hθ hv₁_sum hroots
  let Δ : Matrix ι ι ℝ := Q - covInf
  have hΔ_row : ∀ i, ∑ j : ι, Δ i j = 0 := fun i ↦ by
    simp [Δ, covInf, Finset.sum_sub_distrib, hQ_row i, urnAsymptoticCov_row_sum A θ v₁ hrow i]
  have hΔ_col : ∀ j, ∑ i : ι, Δ i j = 0 := fun j ↦ by
    simp [Δ, covInf, Finset.sum_sub_distrib, hQ_col j, urnAsymptoticCov_col_sum A θ v₁ hrow j]
  have hΔ_eq : Aᵀ * Δ + Δ * A = θ • Δ := by
    dsimp [Δ]
    rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    ext i j
    have h1 := congrFun (congrFun hQ_lyap i) j
    have h2 := congrFun (congrFun hcovInf_lyap i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linarith
  let A_W := urnZeroSumCLM A θ hrow
  let Δ_W := zeroSumRestrictCLM Δ
  have hΔW_lyap : A_W ∘L Δ_W + Δ_W ∘L A_W.adjoint = θ • Δ_W := by
    have hbr := (zeroSumRestrictCLM_lyapunov A Δ θ hrow hΔ_row hΔ_col).2.2
    rw [hΔ_eq] at hbr
    have hsmul : zeroSumRestrictCLM (θ • Δ) = θ • Δ_W := by
      ext w k
      simp [zeroSumRestrictCLM_apply, Δ_W, Matrix.smul_mulVec, map_smul]
    exact hbr.symm.trans hsmul
  let B₂ := (1 / θ) • A_W - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (zeroSumSubmodule ι)
  have hB₂_comm : B₂ ∘L Δ_W + Δ_W ∘L B₂.adjoint = 0 := by
    have hB₂_adj : B₂.adjoint =
        (1 / θ) • A_W.adjoint - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (zeroSumSubmodule ι) := by
      simp [B₂, map_sub, map_smul, ContinuousLinearMap.adjoint_id]
    ext w k
    have happ := congrArg (fun T : zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι ↦
      (T w : EuclideanSpace ℝ ι) k) hΔW_lyap
    simp only [B₂, hB₂_adj, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, zero_apply, map_sub, map_smul,
      Submodule.coe_add, AddSubgroupClass.coe_sub, SetLike.val_smul, ZeroMemClass.coe_zero,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at happ ⊢
    calc 1 / θ * (A_W (Δ_W w) : EuclideanSpace ℝ ι) k - 1 / 2 * (Δ_W w : EuclideanSpace ℝ ι) k +
            (1 / θ * (Δ_W (A_W.adjoint w) : EuclideanSpace ℝ ι) k -
              1 / 2 * (Δ_W w : EuclideanSpace ℝ ι) k)
        = (1 / θ) * ((A_W (Δ_W w) : EuclideanSpace ℝ ι) k +
            (Δ_W (A_W.adjoint w) : EuclideanSpace ℝ ι) k) - (Δ_W w : EuclideanSpace ℝ ι) k := by
          ring
      _ = (1 / θ) * (θ * (Δ_W w : EuclideanSpace ℝ ι) k) - (Δ_W w : EuclideanSpace ℝ ι) k := by
          rw [happ]
      _ = 0 := by
          field_simp [hθ.ne']
          ring
  obtain ⟨K, α, _, hα, hexp⟩ := exists_exp_decay_shifted_urn_clm A_W hθ hroots
  let G : ℝ → (zeroSumSubmodule ι →L[ℝ] zeroSumSubmodule ι) := fun t ↦
    NormedSpace.exp (t • B₂) ∘L Δ_W ∘L (NormedSpace.exp (t • B₂)).adjoint
  have hG_deriv : ∀ t : ℝ, HasDerivAt G 0 t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B₂))
        (NormedSpace.exp (t • B₂) ∘L B₂) t := by
      simpa only [ContinuousLinearMap.mul_def] using hasDerivAt_exp_smul_const B₂ t
    have hd_left : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B₂) ∘L Δ_W)
        ((NormedSpace.exp (t • B₂) ∘L B₂) ∘L Δ_W) t :=
      (hd1.clm_comp (hasDerivAt_const t Δ_W)).congr_deriv (by simp)
    have hd_adj : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • B₂)).adjoint)
        (B₂.adjoint ∘L (NormedSpace.exp (t • B₂)).adjoint) t := by
      have hcomp := (clmAdjointCLM (W := zeroSumSubmodule ι)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_const B₂ t)
      simpa only [Function.comp_def, clmAdjointCLM_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.adjoint_comp] using hcomp
    refine (hd_left.clm_comp hd_adj).congr_deriv ?_
    change ((NormedSpace.exp (t • B₂) ∘L B₂) ∘L Δ_W) ∘L (NormedSpace.exp (t • B₂)).adjoint +
        (NormedSpace.exp (t • B₂) ∘L Δ_W) ∘L (B₂.adjoint ∘L (NormedSpace.exp (t • B₂)).adjoint) =
      0
    calc ((NormedSpace.exp (t • B₂) ∘L B₂) ∘L Δ_W) ∘L (NormedSpace.exp (t • B₂)).adjoint +
            (NormedSpace.exp (t • B₂) ∘L Δ_W) ∘L
              (B₂.adjoint ∘L (NormedSpace.exp (t • B₂)).adjoint)
        = NormedSpace.exp (t • B₂) ∘L (B₂ ∘L Δ_W + Δ_W ∘L B₂.adjoint) ∘L
            (NormedSpace.exp (t • B₂)).adjoint := by
          simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
            ContinuousLinearMap.comp_assoc]
      _ = 0 := by
          rw [hB₂_comm, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  have hG_const : ∀ t : ℝ, G t = Δ_W := by
    intro t
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hG_deriv u) (intervalIntegrable_const (c := 0)) (a := 0) (b := t)
    have hG0 : G 0 = Δ_W := by
      simp [G, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
    rw [intervalIntegral.integral_zero, hG0] at hint
    exact sub_eq_zero.mp hint.symm
  have hΔW_norm_zero : ‖Δ_W‖ = 0 := by
    have hlim : Tendsto (fun _ : ℝ ↦ ‖Δ_W‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (g := fun t : ℝ ↦ (K ^ 2 * ‖Δ_W‖) * Real.exp ((-2 * α) * t)) ?_ ?_
      · filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with t ht
        have hGt : ‖G t‖ ≤ (K ^ 2 * ‖Δ_W‖) * Real.exp ((-2 * α) * t) := by
          have hnormB : ‖NormedSpace.exp (t • B₂)‖ ≤ K * Real.exp (-α * t) := hexp t ht
          have hnormAdj : ‖(NormedSpace.exp (t • B₂)).adjoint‖ = ‖NormedSpace.exp (t • B₂)‖ :=
            ContinuousLinearMap.adjoint.norm_map _
          calc ‖G t‖
              ≤ ‖NormedSpace.exp (t • B₂)‖ *
                  (‖Δ_W‖ * ‖(NormedSpace.exp (t • B₂)).adjoint‖) :=
                (NormedSpace.exp (t • B₂)).opNorm_comp_le _ |>.trans
                  (mul_le_mul_of_nonneg_left (Δ_W.opNorm_comp_le _) (norm_nonneg _))
            _ = ‖Δ_W‖ * ‖NormedSpace.exp (t • B₂)‖ ^ 2 := by
                rw [hnormAdj]
                ring
            _ ≤ ‖Δ_W‖ * (K * Real.exp (-α * t)) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnormB 2)
                  (norm_nonneg _)
            _ = (K ^ 2 * ‖Δ_W‖) * Real.exp ((-2 * α) * t) := by
                rw [mul_pow, ← Real.exp_natCast_mul]
                ring_nf
        simpa only [hG_const t] using hGt
      · have hlin : Tendsto (fun t : ℝ ↦ (-2 * α) * t) atTop atBot :=
          Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (K ^ 2 * ‖Δ_W‖)
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hΔW_zero : Δ_W = 0 := norm_eq_zero.mp hΔW_norm_zero
  have hΔ_zero : Δ = 0 := by
    rw [← zeroSumLiftMatrix_zeroSumRestrictCLM Δ hΔ_row hΔ_col]
    change zeroSumLiftMatrix Δ_W = 0
    rw [hΔW_zero]
    apply Matrix.ext_of_mulVec_single
    intro j; ext i
    rw [zeroSumLiftMatrix_mulVec, Matrix.zero_mulVec, Pi.zero_apply]
    rfl
  exact sub_eq_zero.mp hΔ_zero

end AsymptoticCovariance

end ProbabilityTheory
