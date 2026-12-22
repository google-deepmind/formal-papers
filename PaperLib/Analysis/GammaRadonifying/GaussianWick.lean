/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.GaussianKahane
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Circular Complex Gaussian Integration by Parts and Spectral Young Inequalities

This module develops the operator-order, spectral, and Gaussian integration-by-parts tools
underlying the noncommutative Khintchine inequalities for Schatten classes:

1. **Loewner monotonicity and square-function norms**: Loewner monotonicity of Schatten gauges on
   positive operators (`TauCeti.gauge_schatten_mono_of_nonneg`) and the `S^{p/2}` quadratic norm
   identities for `colSquare` and `rowSquare` (`TauCeti.gauge_schatten_colSquare_sq`,
   `TauCeti.gauge_schatten_rowSquare_sq`).
2. **Finite-rank spectral Young inequalities**: diagonal convexity of positive Schatten operators
   and the pointwise trace bound `TauCeti.re_operatorTrace_pow_middle_le` for alternating powers
   `(T† T)^{m - 1 - r}` and `(T T†)^r`.
3. **Circular complex Gaussian monomial integration by parts**:
   `TauCeti.integral_conj_circGauss_mul_prod` and `TauCeti.memLp_finset_prod_circGauss_factors`.

## Main declarations

* `TauCeti.gauge_schatten_mono_of_nonneg`: Loewner monotonicity of Schatten `p`-gauges (`1 ≤ p`).
* `TauCeti.gauge_schatten_colSquare_sq`, `TauCeti.gauge_schatten_rowSquare_sq`: `S^{p/2}` Gram
  representation of `‖colSquare A‖_{S^p}^2` and `‖rowSquare A‖_{S^p}^2` (`2 ≤ p`).
* `TauCeti.exists_pos_eigenbasis_of_finite_range`: finite-support positive eigenbasis and integer
  Schatten-moment / trace identities for finite-rank positive operators.
* `TauCeti.re_operatorTrace_pow_middle_le`: spectral Young bound for
  `tr((T† T)^{m - 1 - r} ∑_j x_j† (T T†)^r x_j)`.
* `TauCeti.integral_conj_circGauss_mul_prod`: circular complex Gaussian monomial integration by
  parts (`∂ / ∂γ_j`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Section 1: Loewner Monotonicity and Square-Function Norm Identities -/

section LoewnerAndSquareNorms

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Loewner monotonicity of Schatten gauges:** if `0 ≤ S ≤ T` in the Loewner operator order, then
`‖S‖_{S^p} ≤ ‖T‖_{S^p}` for every `p ≥ 1`. -/
theorem gauge_schatten_mono_of_nonneg {p : ℝ} (hp : 1 ≤ p) {S T : K →L[ℂ] K}
    (hS : 0 ≤ S) (hST : S ≤ T) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge S ≤
      (OperatorIdealFamily.schatten ℂ p hp).gauge T := by
  rw [OperatorIdealFamily.schatten_def, SymmetricGauge.operatorIdealFamily_gauge,
    SymmetricGauge.operatorIdealFamily_gauge]
  exact (SymmetricGauge.lpGauge p hp).opGauge_le_of_forall_kyFanGauge_le fun k ↦
    (nonneg_iff_isPositive.1 hS).kyFanGauge_mono hST k

private lemma gauge_schatten_congr_eq {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : p = q)
    (A : K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge A =
      (OperatorIdealFamily.schatten ℂ q hq).gauge A := by
  subst h; rfl

/-- **Schatten `p` norm of `colSquare A` via `S^{p/2}` (`p ≥ 2`):**
`‖colSquare A‖_{S^p}^2 = ‖∑ i, (A i)† (A i)‖_{S^{p/2}}`. -/
theorem gauge_schatten_colSquare_sq {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p)
    (A : ι → K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p (by linarith)).gauge (colSquare A) ^ 2 =
      (OperatorIdealFamily.schatten ℂ (p / 2) (by linarith)).gauge
        (∑ i, (adjoint (A i)).comp (A i)) := by
  have h := gauge_schatten_adjoint_comp_self (𝕜 := ℂ) (p / 2) (by linarith) (colSquare A)
  rw [adjoint_colSquare, colSquare_comp_colSquare] at h
  rw [h, gauge_schatten_congr_eq (by linarith) (by linarith) (show p = 2 * (p / 2) by ring)]

/-- **Schatten `p` norm of `rowSquare A` via `S^{p/2}` (`p ≥ 2`):**
`‖rowSquare A‖_{S^p}^2 = ‖∑ i, (A i) (A i)†‖_{S^{p/2}}`. -/
theorem gauge_schatten_rowSquare_sq {ι : Type*} [Fintype ι] {p : ℝ} (hp : 2 ≤ p)
    (A : ι → K →L[ℂ] K) :
    (OperatorIdealFamily.schatten ℂ p (by linarith)).gauge (rowSquare A) ^ 2 =
      (OperatorIdealFamily.schatten ℂ (p / 2) (by linarith)).gauge
        (∑ i, (A i).comp (adjoint (A i))) := by
  simpa [rowSquare_eq_colSquare_adjoint] using
    gauge_schatten_colSquare_sq hp (fun i ↦ adjoint (A i))

end LoewnerAndSquareNorms

/-! ### Section 2: Finite-Rank Spectral Young Inequalities and Diagonal Convexity -/

section SpectralYoung

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma finite_range_adjoint_clm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] F} (hT : Module.Finite ℂ (LinearMap.range (T : E →ₗ[ℂ] F))) :
    Module.Finite ℂ (LinearMap.range ((adjoint T : F →L[ℂ] E) : F →ₗ[ℂ] E)) :=
  Module.rank_lt_aleph0_iff.1 (((ContinuousLinearMap.rank_adjoint_le_iff T).2
    (le_of_eq (Module.finrank_eq_rank ℂ (LinearMap.range (T : E →ₗ[ℂ] F))).symm)).trans_lt
      Cardinal.natCast_lt_aleph0)

private lemma finite_range_finset_sum_clm {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (s : Finset ι) (f : ι → E →L[ℂ] F)
    (hf : ∀ i ∈ s, Module.Finite ℂ (LinearMap.range (f i : E →ₗ[ℂ] F))) :
    Module.Finite ℂ (LinearMap.range ((∑ i ∈ s, f i : E →L[ℂ] F) : E →ₗ[ℂ] F)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show LinearMap.range ((0 : E →L[ℂ] F) : E →ₗ[ℂ] F) = ⊥ by simp]
    infer_instance
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have : FiniteDimensional ℂ (LinearMap.range (f a : E →ₗ[ℂ] F)) := hf a (mem_insert_self a t)
    have : FiniteDimensional ℂ (LinearMap.range ((∑ i ∈ t, f i : E →L[ℂ] F) : E →ₗ[ℂ] F)) :=
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    exact Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (f a : E →ₗ[ℂ] F) ⊔
        LinearMap.range ((∑ i ∈ t, f i : E →L[ℂ] F) : E →ₗ[ℂ] F))
      (by rintro _ ⟨v, rfl⟩; exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩)

/-- Every finite-rank positive operator `P` on `K` admits a Hilbert eigenbasis with finitely
supported nonnegative eigenvalues whose `m`-th power sums compute both `‖P‖_{S^m}^m` and
`re (tr (P^m))` for every `m ≥ 1`. -/
theorem exists_pos_eigenbasis_of_finite_range {P : K →L[ℂ] K} (hP : P.IsPositive)
    (hfin : Module.Finite ℂ (LinearMap.range (P : K →ₗ[ℂ] K))) :
    ∃ (s : Set K) (b : HilbertBasis s ℂ K) (lam : s → ℝ) (J : Finset s),
      (∀ α : s, 0 ≤ lam α) ∧ (∀ α : s, α ∉ J → lam α = 0) ∧
      (∀ α : s, P (b α) = (lam α : ℂ) • b α) ∧
      ∀ (m : ℕ) (hm : 1 ≤ m),
        ((OperatorIdealFamily.schatten ℂ m (by exact_mod_cast hm)).gauge P).toReal ^ m =
          ∑ α ∈ J, lam α ^ m ∧
        ((P ^ m).operatorTrace).re = ∑ α ∈ J, lam α ^ m := by
  classical
  have hcomp : IsCompactOperator P :=
    LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)
  obtain ⟨s, b, ν, hb, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hcomp hP.isSymmetric
  have hPb (α : s) : P (b α) = ν α • b α := by
    rw [hb]; exact Module.End.mem_eigenspace_iff.mp (hev α).1
  let lam : s → ℝ := fun α ↦ (⟪b α, P (b α)⟫_ℂ).re
  have hlam_nn (α : s) : 0 ≤ lam α := by
    simpa [lam, RCLike.re_eq_complex_re] using hP.re_inner_nonneg_right (b α)
  have hν_eq (α : s) : ν α = (lam α : ℂ) := by
    have h1 : ⟪b α, P (b α)⟫_ℂ = ν α := by
      rw [hPb α, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 α]; simp
    have h2 : (⟪b α, P (b α)⟫_ℂ).im = 0 := by
      have hs : ⟪P (b α), b α⟫_ℂ = ⟪b α, P (b α)⟫_ℂ := hP.isSymmetric (b α) (b α)
      have hc : conj ⟪b α, P (b α)⟫_ℂ = ⟪b α, P (b α)⟫_ℂ := by rw [inner_conj_symm, hs]
      exact Complex.conj_eq_iff_im.1 hc
    rw [← h1]; exact (Complex.ext (by simp [lam]) (by simp [h2])).symm
  have hPb' (α : s) : P (b α) = (lam α : ℂ) • b α := by rw [hPb α, hν_eq α]
  have hsupp_fin : {α : s | ν α ≠ 0}.Finite := by
    let g : {α : s | ν α ≠ 0} → LinearMap.range (P : K →ₗ[ℂ] K) := fun α ↦
      ⟨b α.val, ⟨(ν α.val)⁻¹ • b α.val, by
        change P ((ν α.val)⁻¹ • b α.val) = b α.val
        rw [map_smul, hPb α.val, smul_smul, inv_mul_cancel₀ α.property, one_smul]⟩⟩
    exact Set.finite_coe_iff.mp (LinearIndependent.of_comp (v := g)
      (LinearMap.range (P : K →ₗ[ℂ] K)).subtype
      (b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective)).finite
  let J : Finset s := hsupp_fin.toFinset
  have hzero (α : s) (hα : α ∉ J) : lam α = 0 := by
    have hν0 : ν α = 0 := not_not.1 (mt hsupp_fin.mem_toFinset.2 hα)
    rw [hν_eq α, Complex.ofReal_eq_zero] at hν0; exact hν0
  refine ⟨s, b, lam, J, hlam_nn, hzero, hPb', fun m hm ↦ ?_⟩
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by positivity
  have hm_ne : m ≠ 0 := by omega
  have hpow_b (k : ℕ) (α : s) : (P ^ k) (b α) = ((lam α ^ k : ℝ) : ℂ) • b α := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih, map_smul, hPb' α, smul_smul,
        ← Complex.ofReal_mul, mul_comm, pow_succ']
  refine ⟨?_, ?_⟩
  · have hnull : Tendsto (fun α : s ↦ ‖P (b α)‖) cofinite (𝓝 0) :=
      tendsto_nhds_of_eventually_eq (Filter.eventually_cofinite.2
        (J.finite_toSet.subset fun α hα ↦ by
          by_contra hnot
          have hnot' : α ∉ J := by simpa using hnot
          exact hα (by simp [hPb' α, hzero α hnot'])))
    have hgauge := gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero (m : ℝ) hmR b
      (fun α β hne ↦ by
        dsimp only; rw [hPb' α, hPb' β, inner_smul_left, inner_smul_right,
          b.orthonormal.2 hne, mul_zero, mul_zero]) hnull
    have hsum_enn : (∑' α : s, ‖P (b α)‖ₑ ^ (m : ℝ)) =
        ENNReal.ofReal (∑ α ∈ J, lam α ^ m) := by
      rw [tsum_eq_sum (s := J) fun α hα ↦ by
        rw [hPb' α, hzero α hα, Complex.ofReal_zero, zero_smul, eNorm_zero,
          ENNReal.zero_rpow_of_pos hm0]]
      rw [ENNReal.ofReal_sum_of_nonneg fun α _ ↦ pow_nonneg (hlam_nn α) m]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← ofReal_norm, hPb' α, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hlam_nn α),
        b.orthonormal.1 α, mul_one, ENNReal.rpow_natCast, ENNReal.ofReal_pow (hlam_nn α)]
    have hnn : 0 ≤ ∑ α ∈ J, lam α ^ m := Finset.sum_nonneg fun α _ ↦ pow_nonneg (hlam_nn α) m
    rw [hgauge, hsum_enn, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
      ← Real.rpow_mul hnn, one_div_mul_cancel hm0.ne', Real.rpow_one]
  · have hPm_fin : Module.Finite ℂ (LinearMap.range ((P ^ m : K →L[ℂ] K) : K →ₗ[ℂ] K)) := by
      rw [show P ^ m = P.comp (P ^ (m - 1)) by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ', ContinuousLinearMap.mul_def]]
      have : FiniteDimensional ℂ (LinearMap.range (P : K →ₗ[ℂ] K)) := hfin
      exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
    have hPm_tc : (P ^ m) ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
      rw [← OperatorIdealFamily.schatten_one]
      exact mem_schatten_of_finiteRank 1 le_rfl hPm_fin
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hPm_tc b]
    rw [tsum_eq_sum (s := J) fun α hα ↦ by
      rw [hpow_b m α, hzero α hα, zero_pow hm_ne, Complex.ofReal_zero, zero_smul, inner_zero_right]]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hpow_b m α, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 α]
    simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_re]

private lemma sum_re_inner_pow_le_gauge_pow {P : K →L[ℂ] K} (hP : P.IsPositive)
    (hfin : Module.Finite ℂ (LinearMap.range (P : K →ₗ[ℂ] K)))
    {κ : Type*} (I : Finset κ) {u : κ → K} (hu : Orthonormal ℂ u) (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ I, (⟪u i, P (u i)⟫_ℂ).re ^ m ≤
      ((OperatorIdealFamily.schatten ℂ m (by exact_mod_cast hm)).gauge P).toReal ^ m := by
  obtain ⟨s, b, lam, J, hlam_nn, hzero, hPb, hspec⟩ :=
    exists_pos_eigenbasis_of_finite_range hP hfin
  rw [(hspec m hm).1]
  have hdiag (i : κ) : (⟪u i, P (u i)⟫_ℂ).re = ∑ α ∈ J, ‖⟪b α, u i⟫_ℂ‖ ^ 2 * lam α := by
    have hparseval := b.tsum_inner_mul_inner (u i) (P (u i))
    have hterm (α : s) : ⟪u i, b α⟫_ℂ * ⟪b α, P (u i)⟫_ℂ =
        ((‖⟪b α, u i⟫_ℂ‖ ^ 2 * lam α : ℝ) : ℂ) := by
      have hs : ⟪b α, P (u i)⟫_ℂ = ⟪P (b α), u i⟫_ℂ := (hP.isSymmetric (b α) (u i)).symm
      have hc : ⟪u i, b α⟫_ℂ = conj ⟪b α, u i⟫_ℂ := (inner_conj_symm (u i) (b α)).symm
      rw [hs, hPb α, inner_smul_left, hc]
      have hsq : ⟪b α, u i⟫_ℂ * conj ⟪b α, u i⟫_ℂ = ((‖⟪b α, u i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      calc (starRingEnd ℂ) ⟪b α, u i⟫_ℂ * ((starRingEnd ℂ) (lam α : ℂ) * ⟪b α, u i⟫_ℂ)
          = (⟪b α, u i⟫_ℂ * conj ⟪b α, u i⟫_ℂ) * (lam α : ℂ) := by
            rw [Complex.conj_ofReal]; ring
        _ = ((‖⟪b α, u i⟫_ℂ‖ ^ 2 * lam α : ℝ) : ℂ) := by rw [hsq, Complex.ofReal_mul]
    simp_rw [hterm] at hparseval
    rw [tsum_eq_sum (s := J) fun α hα ↦ by
      rw [hzero α hα, mul_zero, Complex.ofReal_zero]] at hparseval
    rw [← Complex.ofReal_sum] at hparseval
    exact (congrArg Complex.re hparseval).symm.trans (Complex.ofReal_re _)
  have hw_sum (i : κ) : ∑ α ∈ J, ‖⟪b α, u i⟫_ℂ‖ ^ 2 ≤ 1 := by
    have hbessel := b.orthonormal.sum_inner_products_le (s := J) (u i)
    simpa [hu.1 i] using hbessel
  have hjensen (i : κ) : (⟪u i, P (u i)⟫_ℂ).re ^ m ≤
      ∑ α ∈ J, ‖⟪b α, u i⟫_ℂ‖ ^ 2 * lam α ^ m := by
    set w : s → ℝ := fun α ↦ ‖⟪b α, u i⟫_ℂ‖ ^ 2
    set r : ℝ := 1 - ∑ α ∈ J, w α
    have hr_nn : 0 ≤ r := sub_nonneg.2 (hw_sum i)
    let w' : Option s → ℝ := Option.elim' r w
    let z' : Option s → ℝ := Option.elim' 0 lam
    let J' : Finset (Option s) := J.map ⟨Option.some, Option.some_injective s⟩ |>.cons none
      (by simp)
    have hw'_nn : ∀ x ∈ J', 0 ≤ w' x := by
      intro x _; rcases x with _ | α
      · exact hr_nn
      · exact sq_nonneg _
    have hw'_sum : ∑ x ∈ J', w' x = 1 := by rw [Finset.sum_cons, Finset.sum_map]; simp [w', r]
    have hz'_mem : ∀ x ∈ J', z' x ∈ Ici (0 : ℝ) := by
      intro x _; rcases x with _ | α
      · exact le_rfl
      · exact hlam_nn α
    have hj := (convexOn_pow m).map_sum_le hw'_nn hw'_sum hz'_mem
    have hsum_wz : ∑ x ∈ J', w' x • z' x = (⟪u i, P (u i)⟫_ℂ).re := by
      rw [Finset.sum_cons, Finset.sum_map, hdiag i]; simp [w', z', w]
    have hsum_pow : ∑ x ∈ J', w' x • (z' x ^ m) = ∑ α ∈ J, w α * lam α ^ m := by
      rw [Finset.sum_cons, Finset.sum_map]
      have hm_ne : m ≠ 0 := by omega
      simp [w', z', zero_pow hm_ne]
    rwa [hsum_wz, hsum_pow] at hj
  calc ∑ i ∈ I, (⟪u i, P (u i)⟫_ℂ).re ^ m
      ≤ ∑ i ∈ I, ∑ α ∈ J, ‖⟪b α, u i⟫_ℂ‖ ^ 2 * lam α ^ m :=
        Finset.sum_le_sum fun i _ ↦ hjensen i
    _ = ∑ α ∈ J, (∑ i ∈ I, ‖⟪b α, u i⟫_ℂ‖ ^ 2) * lam α ^ m := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ α ∈ J, 1 * lam α ^ m := by
        refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hlam_nn α) m)
        have hbessel := hu.sum_inner_products_le (s := I) (b α)
        rw [b.orthonormal.1 α, one_pow] at hbessel
        exact (Finset.sum_congr rfl fun i _ ↦ by rw [norm_inner_symm]).le.trans hbessel
    _ = ∑ α ∈ J, lam α ^ m := by simp

private lemma adjoint_pow_of_isPositive {P : K →L[ℂ] K} (hP : P.IsPositive) (k : ℕ) :
    adjoint (P ^ k) = P ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.adjoint_id
  | succ k ih =>
    have hcomm : (P ^ k).comp P = P.comp (P ^ k) := by
      rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, Commute.pow_self P k]
    rw [pow_succ', ContinuousLinearMap.mul_def, adjoint_comp, ih, hP.isSelfAdjoint.adjoint_eq,
      hcomm]

/-- **Spectral Young inequality for alternating operator powers:** for finite-rank operators
`x : ι → K →L[ℂ] K` and `T : K →L[ℂ] K`, every `m ≥ 1` and `r < m` satisfies
`re tr((T† T)^{m - 1 - r} ∑_j x_j† (T T†)^r x_j) ≤
  ‖T‖_{S^{2m}}^{2m - 2} * max(‖colSquare x‖_{S^{2m}}, ‖rowSquare x‖_{S^{2m}})^2`. -/
theorem re_operatorTrace_pow_middle_le {ι : Type*} [Fintype ι]
    (x : ι → K →L[ℂ] K) (hx : ∀ j, Module.Finite ℂ (LinearMap.range (x j : K →ₗ[ℂ] K)))
    (T : K →L[ℂ] K) (hT : Module.Finite ℂ (LinearMap.range (T : K →ₗ[ℂ] K)))
    (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : r < m) :
    let hm2 : (1 : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    let M : ℝ := max ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (colSquare x)).toReal
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge (rowSquare x)).toReal
    ((((adjoint T).comp T) ^ (m - 1 - r)).comp
      (∑ j : ι, ((adjoint (x j)).comp ((T.comp (adjoint T)) ^ r)).comp (x j))).operatorTrace.re ≤
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) * M ^ 2 := by
  classical
  intro hm2 M
  have hhm : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m_eq : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  set A : K →L[ℂ] K := (adjoint T).comp T
  set B : K →L[ℂ] K := T.comp (adjoint T)
  set C2 : K →L[ℂ] K := ∑ j : ι, (adjoint (x j)).comp (x j)
  set R2 : K →L[ℂ] K := ∑ j : ι, (x j).comp (adjoint (x j))
  have hA_pos : A.IsPositive := isPositive_adjoint_comp_self T
  have hB_pos : B.IsPositive := by
    simp [B]
  have hC2_pos : C2.IsPositive :=
    nonneg_iff_isPositive.1 (Finset.sum_nonneg fun j _ ↦
      nonneg_iff_isPositive.2 (isPositive_adjoint_comp_self (x j)))
  have hR2_pos : R2.IsPositive :=
    nonneg_iff_isPositive.1 (Finset.sum_nonneg fun j _ ↦
      nonneg_iff_isPositive.2 (by simp))
  have hA_fin : Module.Finite ℂ (LinearMap.range (A : K →ₗ[ℂ] K)) := by
    have : FiniteDimensional ℂ (LinearMap.range ((adjoint T : K →L[ℂ] K) : K →ₗ[ℂ] K)) :=
      finite_range_adjoint_clm hT
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  have hB_fin : Module.Finite ℂ (LinearMap.range (B : K →ₗ[ℂ] K)) := by
    have : FiniteDimensional ℂ (LinearMap.range (T : K →ₗ[ℂ] K)) := hT
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  have hC2_fin : Module.Finite ℂ (LinearMap.range (C2 : K →ₗ[ℂ] K)) :=
    finite_range_finset_sum_clm Finset.univ _ fun j _ ↦ by
      have : FiniteDimensional ℂ (LinearMap.range ((adjoint (x j) : K →L[ℂ] K) : K →ₗ[ℂ] K)) :=
        finite_range_adjoint_clm (hx j)
      exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  have hR2_fin : Module.Finite ℂ (LinearMap.range (R2 : K →ₗ[ℂ] K)) :=
    finite_range_finset_sum_clm Finset.univ _ fun j _ ↦ by
      have : FiniteDimensional ℂ (LinearMap.range (x j : K →ₗ[ℂ] K)) := hx j
      exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  have hA_gauge : ((OperatorIdealFamily.schatten ℂ m hhm).gauge A).toReal =
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ 2 := by
    rw [gauge_schatten_adjoint_comp_self (m : ℝ) hhm T,
      gauge_schatten_congr_eq (by linarith) hm2 h2m_eq.symm, ENNReal.toReal_pow]
  have hB_gauge : ((OperatorIdealFamily.schatten ℂ m hhm).gauge B).toReal =
      ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ 2 := by
    have h := gauge_schatten_adjoint_comp_self (m : ℝ) hhm (adjoint T)
    rw [adjoint_adjoint] at h
    rw [h, gauge_schatten_congr_eq (by linarith) hm2 h2m_eq.symm, gauge_schatten_adjoint,
      ENNReal.toReal_pow]
  have hC2_gauge : ((OperatorIdealFamily.schatten ℂ m hhm).gauge C2).toReal ≤ M ^ 2 := by
    have hc := gauge_schatten_adjoint_comp_self (m : ℝ) hhm (colSquare x)
    rw [adjoint_colSquare, colSquare_comp_colSquare] at hc
    rw [hc, gauge_schatten_congr_eq (by linarith) hm2 h2m_eq.symm, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_left _ _) 2
  have hR2_gauge : ((OperatorIdealFamily.schatten ℂ m hhm).gauge R2).toReal ≤ M ^ 2 := by
    have hr' := gauge_schatten_adjoint_comp_self (m : ℝ) hhm (rowSquare x)
    rw [adjoint_rowSquare, rowSquare_comp_rowSquare] at hr'
    rw [hr', gauge_schatten_congr_eq (by linarith) hm2 h2m_eq.symm, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_right _ _) 2
  set Q : K →L[ℂ] K := ∑ j : ι, ((adjoint (x j)).comp (B ^ r)).comp (x j)
  have hQ_fin : Module.Finite ℂ (LinearMap.range (Q : K →ₗ[ℂ] K)) :=
    finite_range_finset_sum_clm Finset.univ _ fun j _ ↦ by
      rw [comp_assoc]
      have : FiniteDimensional ℂ (LinearMap.range ((adjoint (x j) : K →L[ℂ] K) : K →ₗ[ℂ] K)) :=
        finite_range_adjoint_clm (hx j)
      exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  have hAQ_tc : ((A ^ (m - 1 - r)).comp Q) ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
    rw [← OperatorIdealFamily.schatten_one]
    refine mem_schatten_of_finiteRank 1 le_rfl ?_
    have : Module.Finite ℂ (LinearMap.range (Q : K →ₗ[ℂ] K)) := hQ_fin
    rw [show LinearMap.range (((A ^ (m - 1 - r)).comp Q : K →L[ℂ] K) : K →ₗ[ℂ] K) =
      (LinearMap.range (Q : K →ₗ[ℂ] K)).map ((A ^ (m - 1 - r) : K →L[ℂ] K) : K →ₗ[ℂ] K) from
        LinearMap.range_comp _ _]
    exact Module.Finite.map _ _
  rcases eq_or_lt_of_le hm with rfl | hm2_lt
  · have hr0 : r = 0 := by omega
    subst hr0
    have hQ_eq : Q = C2 := by simp [Q, C2, ContinuousLinearMap.one_def]
    simp only [Nat.sub_self, pow_zero, ContinuousLinearMap.one_def, id_comp, hQ_eq, one_mul]
    obtain ⟨_, _, _, _, _, _, _, hspecC⟩ := exists_pos_eigenbasis_of_finite_range hC2_pos hC2_fin
    have hspec1 := hspecC 1 le_rfl
    simp only [pow_one] at hspec1
    rw [hspec1.2, ← hspec1.1]
    exact hC2_gauge
  obtain ⟨sA, bA, lamA, JA, hlamA_nn, hzeroA, hAb, hspecA⟩ :=
    exists_pos_eigenbasis_of_finite_range hA_pos hA_fin
  obtain ⟨sB, bB, lamB, JB, hlamB_nn, hzeroB, hBb, hspecB⟩ :=
    exists_pos_eigenbasis_of_finite_range hB_pos hB_fin
  have hApow_adj (k : ℕ) : adjoint (A ^ k) = A ^ k := adjoint_pow_of_isPositive hA_pos k
  have hBpow_adj (k : ℕ) : adjoint (B ^ k) = B ^ k := adjoint_pow_of_isPositive hB_pos k
  have hApow_b (k : ℕ) (α : sA) : (A ^ k) (bA α) = ((lamA α ^ k : ℝ) : ℂ) • bA α := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih, map_smul, hAb α, smul_smul,
        ← Complex.ofReal_mul, mul_comm, pow_succ']
  have hBpow_b (k : ℕ) (β : sB) : (B ^ k) (bB β) = ((lamB β ^ k : ℝ) : ℂ) • bB β := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih, map_smul, hBb β, smul_smul,
        ← Complex.ofReal_mul, mul_comm, pow_succ']
  have hQu (u : K) : (⟪u, Q u⟫_ℂ).re =
      if r = 0 then (⟪u, C2 u⟫_ℂ).re
      else ∑ β ∈ JB, lamB β ^ r * ∑ j : ι, ‖⟪bB β, x j u⟫_ℂ‖ ^ 2 := by
    by_cases hr0 : r = 0
    · subst hr0
      have hQ0 : Q = C2 := by simp [Q, C2, ContinuousLinearMap.one_def]
      simp [hQ0]
    · rw [ite_eq_right hr0]
      simp only [Q, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
      trans ∑ j : ι, ∑ β ∈ JB, lamB β ^ r * ‖⟪bB β, x j u⟫_ℂ‖ ^ 2
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [comp_apply, comp_apply, adjoint_inner_right]
        have hp := bB.tsum_inner_mul_inner (x j u) ((B ^ r) (x j u))
        have hterm (β : sB) : ⟪x j u, bB β⟫_ℂ * ⟪bB β, (B ^ r) (x j u)⟫_ℂ =
            ((lamB β ^ r * ‖⟪bB β, x j u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          have hc : ⟪x j u, bB β⟫_ℂ = conj ⟪bB β, x j u⟫_ℂ := (inner_conj_symm (x j u) (bB β)).symm
          rw [← adjoint_inner_left, hBpow_adj r, hBpow_b r β, inner_smul_left, hc,
            Complex.conj_ofReal]
          have hsq : ⟪bB β, x j u⟫_ℂ * conj ⟪bB β, x j u⟫_ℂ =
              ((‖⟪bB β, x j u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
          calc (starRingEnd ℂ) ⟪bB β, x j u⟫_ℂ * (((lamB β ^ r : ℝ) : ℂ) * ⟪bB β, x j u⟫_ℂ)
              = ((lamB β ^ r : ℝ) : ℂ) * (⟪bB β, x j u⟫_ℂ * conj ⟪bB β, x j u⟫_ℂ) := by ring
            _ = ((lamB β ^ r * ‖⟪bB β, x j u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
                rw [hsq, Complex.ofReal_mul]
        simp_rw [hterm] at hp
        rw [tsum_eq_sum (s := JB) fun β hβ ↦ by
          rw [hzeroB β hβ, zero_pow hr0, zero_mul, Complex.ofReal_zero]] at hp
        rw [← Complex.ofReal_sum] at hp
        exact (congrArg Complex.re hp).symm.trans (Complex.ofReal_re _)
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ ↦ (Finset.mul_sum _ _ _).symm
  have hcol_sum_le :
      ∑ α ∈ JA, lamA α ^ (m - 1) * (⟪bA α, C2 (bA α)⟫_ℂ).re ≤
        ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) *
          M ^ 2 := by
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm2_lt
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < m - 1 := by linarith
    have hpq : ((m : ℝ) / ((m : ℝ) - 1)).HolderConjugate (m : ℝ) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hm1_pos).2 (by linarith), ?_⟩
      field_simp [hm_pos.ne', hm1_pos.ne']; ring
    have hJA_ortho : Orthonormal ℂ (fun α : JA ↦ bA α.val) :=
      bA.orthonormal.comp Subtype.val Subtype.val_injective
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg JA hpq
      (fun α _ ↦ pow_nonneg (hlamA_nn α) (m - 1))
      (fun α _ ↦ by simpa [RCLike.re_eq_complex_re] using hC2_pos.re_inner_nonneg_right (bA α))
    have htermA : (∑ α ∈ JA, (lamA α ^ (m - 1)) ^ ((m : ℝ) / ((m : ℝ) - 1))) ^
        (1 / ((m : ℝ) / ((m : ℝ) - 1))) =
        ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) := by
      have hexp (α : sA) : (lamA α ^ (m - 1)) ^ ((m : ℝ) / ((m : ℝ) - 1)) = lamA α ^ m := by
        rw [← Real.rpow_natCast (lamA α) (m - 1), ← Real.rpow_mul (hlamA_nn α),
          Nat.cast_sub hm, Nat.cast_one, mul_div_cancel₀ _ hm1_pos.ne', Real.rpow_natCast]
      simp_rw [hexp]
      rw [← (hspecA m hm).1, hA_gauge, ← Real.rpow_natCast _ m, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg,
        ← Real.rpow_natCast _ (2 * m - 2)]
      congr 1
      have hsub : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; ring
      rw [hsub]; field_simp [hm_pos.ne', hm1_pos.ne']; ring
    have htermC : (∑ α ∈ JA, (⟪bA α, C2 (bA α)⟫_ℂ).re ^ (m : ℝ)) ^ (1 / (m : ℝ)) ≤ M ^ 2 := by
      simp_rw [Real.rpow_natCast]
      have hconv := sum_re_inner_pow_le_gauge_pow hC2_pos hC2_fin (Finset.univ : Finset JA)
        hJA_ortho m hm
      rw [Finset.sum_coe_sort JA (fun α ↦ (⟪bA α, C2 (bA α)⟫_ℂ).re ^ m)] at hconv
      have hrp := Real.rpow_le_rpow
        (Finset.sum_nonneg fun α _ ↦ pow_nonneg
          (by simpa [RCLike.re_eq_complex_re] using hC2_pos.re_inner_nonneg_right (bA α)) m)
        hconv (by positivity : (0 : ℝ) ≤ 1 / m)
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul ENNReal.toReal_nonneg,
        mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hrp
      exact hrp.trans hC2_gauge
    calc ∑ α ∈ JA, lamA α ^ (m - 1) * (⟪bA α, C2 (bA α)⟫_ℂ).re
        ≤ ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) *
            (∑ α ∈ JA, (⟪bA α, C2 (bA α)⟫_ℂ).re ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by
          rwa [htermA] at hholder
      _ ≤ ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) *
            M ^ 2 :=
          mul_le_mul_of_nonneg_left htermC (pow_nonneg ENNReal.toReal_nonneg _)
  have hrow_sum_le :
      ∑ β ∈ JB, lamB β ^ (m - 1) * (⟪bB β, R2 (bB β)⟫_ℂ).re ≤
        ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) *
          M ^ 2 := by
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm2_lt
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_pos : (0 : ℝ) < m - 1 := by linarith
    have hpq : ((m : ℝ) / ((m : ℝ) - 1)).HolderConjugate (m : ℝ) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hm1_pos).2 (by linarith), ?_⟩
      field_simp [hm_pos.ne', hm1_pos.ne']; ring
    have hJB_ortho : Orthonormal ℂ (fun β : JB ↦ bB β.val) :=
      bB.orthonormal.comp Subtype.val Subtype.val_injective
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg JB hpq
      (fun β _ ↦ pow_nonneg (hlamB_nn β) (m - 1))
      (fun β _ ↦ by simpa [RCLike.re_eq_complex_re] using hR2_pos.re_inner_nonneg_right (bB β))
    have htermB : (∑ β ∈ JB, (lamB β ^ (m - 1)) ^ ((m : ℝ) / ((m : ℝ) - 1))) ^
        (1 / ((m : ℝ) / ((m : ℝ) - 1))) =
        ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) := by
      have hexp (β : sB) : (lamB β ^ (m - 1)) ^ ((m : ℝ) / ((m : ℝ) - 1)) = lamB β ^ m := by
        rw [← Real.rpow_natCast (lamB β) (m - 1), ← Real.rpow_mul (hlamB_nn β),
          Nat.cast_sub hm, Nat.cast_one, mul_div_cancel₀ _ hm1_pos.ne', Real.rpow_natCast]
      simp_rw [hexp]
      rw [← (hspecB m hm).1, hB_gauge, ← Real.rpow_natCast _ m, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul ENNReal.toReal_nonneg,
        ← Real.rpow_natCast _ (2 * m - 2)]
      congr 1
      have hsub : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; ring
      rw [hsub]; field_simp [hm_pos.ne', hm1_pos.ne']; ring
    have htermR : (∑ β ∈ JB, (⟪bB β, R2 (bB β)⟫_ℂ).re ^ (m : ℝ)) ^ (1 / (m : ℝ)) ≤ M ^ 2 := by
      simp_rw [Real.rpow_natCast]
      have hconv := sum_re_inner_pow_le_gauge_pow hR2_pos hR2_fin (Finset.univ : Finset JB)
        hJB_ortho m hm
      rw [Finset.sum_coe_sort JB (fun β ↦ (⟪bB β, R2 (bB β)⟫_ℂ).re ^ m)] at hconv
      have hrp := Real.rpow_le_rpow
        (Finset.sum_nonneg fun β _ ↦ pow_nonneg
          (by simpa [RCLike.re_eq_complex_re] using hR2_pos.re_inner_nonneg_right (bB β)) m)
        hconv (by positivity : (0 : ℝ) ≤ 1 / m)
      rw [← Real.rpow_natCast _ m, ← Real.rpow_mul ENNReal.toReal_nonneg,
        mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hrp
      exact hrp.trans hR2_gauge
    calc ∑ β ∈ JB, lamB β ^ (m - 1) * (⟪bB β, R2 (bB β)⟫_ℂ).re
        ≤ ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) *
            (∑ β ∈ JB, (⟪bB β, R2 (bB β)⟫_ℂ).re ^ (m : ℝ)) ^ (1 / (m : ℝ)) := by
          rwa [htermB] at hholder
      _ ≤ ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) *
            M ^ 2 :=
          mul_le_mul_of_nonneg_left htermR (pow_nonneg ENNReal.toReal_nonneg _)
  by_cases hr_top : r = m - 1
  · subst hr_top
    simp only [Nat.sub_self, pow_zero, ContinuousLinearMap.one_def, id_comp]
    have hr_pos : 0 < m - 1 := by omega
    have hBpow_fin : Module.Finite ℂ
        (LinearMap.range ((B ^ (m - 1) : K →L[ℂ] K) : K →ₗ[ℂ] K)) := by
      rw [show B ^ (m - 1) = B.comp (B ^ (m - 1 - 1)) by
        conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ', ContinuousLinearMap.mul_def]]
      have : FiniteDimensional ℂ (LinearMap.range (B : K →ₗ[ℂ] K)) := hB_fin
      exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
    have hBR_tc : ((B ^ (m - 1)).comp R2) ∈
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
      rw [← OperatorIdealFamily.schatten_one]
      refine mem_schatten_of_finiteRank 1 le_rfl ?_
      have : Module.Finite ℂ (LinearMap.range (R2 : K →ₗ[ℂ] K)) := hR2_fin
      rw [show LinearMap.range (((B ^ (m - 1)).comp R2 : K →L[ℂ] K) : K →ₗ[ℂ] K) =
        (LinearMap.range (R2 : K →ₗ[ℂ] K)).map ((B ^ (m - 1) : K →L[ℂ] K) : K →ₗ[ℂ] K) from
          LinearMap.range_comp _ _]
      exact Module.Finite.map _ _
    have hQ_tr_eq : Q.operatorTrace = ((B ^ (m - 1)).comp R2).operatorTrace := by
      have hterm_tc (j : ι) : (((adjoint (x j)).comp (B ^ (m - 1))).comp (x j)) ∈
          ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
        rw [← OperatorIdealFamily.schatten_one, comp_assoc]
        refine mem_schatten_of_finiteRank 1 le_rfl ?_
        have : FiniteDimensional ℂ (LinearMap.range ((adjoint (x j) : K →L[ℂ] K) : K →ₗ[ℂ] K)) :=
          finite_range_adjoint_clm (hx j)
        exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
      have hterm_tc2 (j : ι) : ((B ^ (m - 1)).comp ((x j).comp (adjoint (x j)))) ∈
          ((OperatorIdealFamily.traceClass ℂ).operatorGauge K K).finiteSubmodule := by
        rw [← OperatorIdealFamily.schatten_one]
        refine mem_schatten_of_finiteRank 1 le_rfl ?_
        have : FiniteDimensional ℂ (LinearMap.range ((B ^ (m - 1) : K →L[ℂ] K) : K →ₗ[ℂ] K)) :=
          hBpow_fin
        exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
      have hR2_sum : (B ^ (m - 1)).comp R2 =
          ∑ j : ι, (B ^ (m - 1)).comp ((x j).comp (adjoint (x j))) := by ext v; simp [R2]
      rw [hR2_sum, operatorTrace_finset_sum, operatorTrace_finset_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : IsSchatten 2 one_le_two (adjoint (x j)) :=
          mem_schatten_of_finiteRank 2 one_le_two (finite_range_adjoint_clm (hx j))
        have h2 : IsSchatten 2 one_le_two ((B ^ (m - 1)).comp (x j)) := by
          refine mem_schatten_of_finiteRank 2 one_le_two ?_
          have : FiniteDimensional ℂ (LinearMap.range ((B ^ (m - 1) : K →L[ℂ] K) : K →ₗ[ℂ] K)) :=
            hBpow_fin
          exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
        rw [comp_assoc, operatorTrace_comp_comm_of_holder one_le_two one_le_two (by norm_num) h1 h2,
          comp_assoc]
      · intro j _; exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
          (hterm_tc2 j) _
      · intro j _; exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
          (hterm_tc j) _
    rw [hQ_tr_eq,
      ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hBR_tc bB]
    have htermB (β : sB) : ⟪bB β, ((B ^ (m - 1)).comp R2) (bB β)⟫_ℂ =
        ((lamB β ^ (m - 1) : ℝ) : ℂ) * ⟪bB β, R2 (bB β)⟫_ℂ := by
      rw [comp_apply, ← adjoint_inner_left, hBpow_adj, hBpow_b _ β, inner_smul_left,
        Complex.conj_ofReal]
    simp_rw [htermB]
    rw [tsum_eq_sum (s := JB) fun β hβ ↦ by
      rw [hzeroB β hβ, zero_pow hr_pos.ne', Complex.ofReal_zero, zero_mul]]
    rw [Complex.re_sum]
    have hre_term (β : sB) : (((lamB β ^ (m - 1) : ℝ) : ℂ) * ⟪bB β, R2 (bB β)⟫_ℂ).re =
        lamB β ^ (m - 1) * (⟪bB β, R2 (bB β)⟫_ℂ).re := Complex.re_ofReal_mul _ _
    simp_rw [hre_term]
    exact hrow_sum_le
  · have hmr_pos : 0 < m - 1 - r := by omega
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hAQ_tc bA]
    have htermA (α : sA) : ⟪bA α, ((A ^ (m - 1 - r)).comp Q) (bA α)⟫_ℂ =
        ((lamA α ^ (m - 1 - r) : ℝ) : ℂ) * ⟪bA α, Q (bA α)⟫_ℂ := by
      rw [comp_apply, ← adjoint_inner_left, hApow_adj, hApow_b _ α, inner_smul_left,
        Complex.conj_ofReal]
    simp_rw [htermA]
    rw [tsum_eq_sum (s := JA) fun α hα ↦ by
      rw [hzeroA α hα, zero_pow hmr_pos.ne', Complex.ofReal_zero, zero_mul]]
    rw [Complex.re_sum]
    have hre_term (α : sA) : (((lamA α ^ (m - 1 - r) : ℝ) : ℂ) * ⟪bA α, Q (bA α)⟫_ℂ).re =
        lamA α ^ (m - 1 - r) * (⟪bA α, Q (bA α)⟫_ℂ).re := Complex.re_ofReal_mul _ _
    simp_rw [hre_term]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.sub_zero]
      have hQ0 (α : sA) : (⟪bA α, Q (bA α)⟫_ℂ).re = (⟪bA α, C2 (bA α)⟫_ℂ).re := by
        rw [hQu]; simp
      simp_rw [hQ0]
      exact hcol_sum_le
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hQr (α : sA) : (⟪bA α, Q (bA α)⟫_ℂ).re =
          ∑ β ∈ JB, lamB β ^ r * ∑ j : ι, ‖⟪bB β, x j (bA α)⟫_ℂ‖ ^ 2 := by
        rw [hQu, ite_eq_right hr0]
      simp_rw [hQr]
      have hmr_R : (0 : ℝ) < ((m - 1 - r : ℕ) : ℝ) := Nat.cast_pos.2 hmr_pos
      have hr_R : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr_pos
      set pY : ℝ := ((m - 1 : ℕ) : ℝ) / ((m - 1 - r : ℕ) : ℝ)
      set qY : ℝ := ((m - 1 : ℕ) : ℝ) / (r : ℝ)
      have hpqY : pY.HolderConjugate qY := by
        rw [Real.holderConjugate_iff]
        have hsum_nat : ((m - 1 - r : ℕ) : ℝ) + (r : ℝ) = ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : r ≤ m - 1)
        refine ⟨by dsimp [pY]; rw [one_lt_div hmr_R]; linarith, ?_⟩
        dsimp [pY, qY]
        have hne1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
        field_simp [hne1, hmr_R.ne', hr_R.ne']
        linarith
      set θ₁ : ℝ := ((m - 1 - r : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)
      set θ₂ : ℝ := (r : ℝ) / ((m - 1 : ℕ) : ℝ)
      have hθ₁_nn : 0 ≤ θ₁ := by positivity
      have hθ₂_nn : 0 ≤ θ₂ := by positivity
      have hθ_sum : θ₁ + θ₂ = 1 := by
        dsimp [θ₁, θ₂]
        rw [← add_div, show ((m - 1 - r : ℕ) : ℝ) + (r : ℝ) = ((m - 1 : ℕ) : ℝ) by
          exact_mod_cast Nat.sub_add_cancel (by omega : r ≤ m - 1)]
        exact div_self (by exact_mod_cast (by omega : m - 1 ≠ 0))
      have hyoung (α : sA) (β : sB) :
          lamA α ^ (m - 1 - r) * lamB β ^ r ≤
            θ₁ * lamA α ^ (m - 1) + θ₂ * lamB β ^ (m - 1) := by
        have hy := Real.young_inequality_of_nonneg
          (pow_nonneg (hlamA_nn α) (m - 1 - r)) (pow_nonneg (hlamB_nn β) r) hpqY
        have hne1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
        have h1 : (lamA α ^ (m - 1 - r)) ^ pY / pY = θ₁ * lamA α ^ (m - 1) := by
          dsimp [pY, θ₁]
          rw [← Real.rpow_natCast (lamA α) (m - 1 - r), ← Real.rpow_mul (hlamA_nn α),
            mul_div_cancel₀ _ hmr_R.ne', Real.rpow_natCast]
          field_simp [hne1, hmr_R.ne']
        have h2 : (lamB β ^ r) ^ qY / qY = θ₂ * lamB β ^ (m - 1) := by
          dsimp [qY, θ₂]
          rw [← Real.rpow_natCast (lamB β) r, ← Real.rpow_mul (hlamB_nn β),
            mul_div_cancel₀ _ hr_R.ne', Real.rpow_natCast]
          field_simp [hne1, hr_R.ne']
        linarith
      have hbessel_B (α : sA) :
          ∑ β ∈ JB, ∑ j : ι, ‖⟪bB β, x j (bA α)⟫_ℂ‖ ^ 2 ≤ (⟪bA α, C2 (bA α)⟫_ℂ).re := by
        rw [Finset.sum_comm]
        have hc2_diag : (⟪bA α, C2 (bA α)⟫_ℂ).re = ∑ j : ι, ‖x j (bA α)‖ ^ 2 := by
          simp only [C2, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
          simp [← Complex.ofReal_pow]
        rw [hc2_diag]
        exact Finset.sum_le_sum fun j _ ↦ bB.orthonormal.sum_inner_products_le (s := JB) _
      have hbessel_A (β : sB) :
          ∑ α ∈ JA, ∑ j : ι, ‖⟪bB β, x j (bA α)⟫_ℂ‖ ^ 2 ≤ (⟪bB β, R2 (bB β)⟫_ℂ).re := by
        rw [Finset.sum_comm]
        have hr2_diag : (⟪bB β, R2 (bB β)⟫_ℂ).re = ∑ j : ι, ‖adjoint (x j) (bB β)‖ ^ 2 := by
          simp only [R2, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [comp_apply, ← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
          simp [← Complex.ofReal_pow]
        rw [hr2_diag]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hb := bA.orthonormal.sum_inner_products_le (s := JA) (adjoint (x j) (bB β))
        exact (Finset.sum_congr rfl fun α _ ↦ by
          rw [adjoint_inner_right, norm_inner_symm]).le.trans hb
      calc ∑ α ∈ JA, lamA α ^ (m - 1 - r) *
              ∑ β ∈ JB, lamB β ^ r * ∑ j : ι, ‖⟪bB β, x j (bA α)⟫_ℂ‖ ^ 2
          = ∑ α ∈ JA, ∑ β ∈ JB, (lamA α ^ (m - 1 - r) * lamB β ^ r) *
              (∑ j : ι, ‖⟪bB β, x j (bA α)⟫_ℂ‖ ^ 2) :=
            Finset.sum_congr rfl fun α _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun β _ ↦ by ring
        _ ≤ ∑ α ∈ JA, ∑ β ∈ JB, (θ₁ * lamA α ^ (m - 1) + θ₂ * lamB β ^ (m - 1)) *
              (∑ j : ι, ‖⟪bB β, x j (bA α)⟫_ℂ‖ ^ 2) :=
            Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦
              mul_le_mul_of_nonneg_right (hyoung α β) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = θ₁ * (∑ α ∈ JA, lamA α ^ (m - 1) * ∑ β ∈ JB, ∑ j : ι, ‖⟪bB β, x j (bA α)⟫_ℂ‖ ^ 2) +
            θ₂ * (∑ β ∈ JB, lamB β ^ (m - 1) * ∑ α ∈ JA, ∑ j : ι, ‖⟪bB β, x j (bA α)⟫_ℂ‖ ^ 2) := by
            simp_rw [add_mul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun β _ ↦ by ring
            · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun α _ ↦ by ring
        _ ≤ θ₁ * (∑ α ∈ JA, lamA α ^ (m - 1) * (⟪bA α, C2 (bA α)⟫_ℂ).re) +
            θ₂ * (∑ β ∈ JB, lamB β ^ (m - 1) * (⟪bB β, R2 (bB β)⟫_ℂ).re) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun α _ ↦
                  mul_le_mul_of_nonneg_left (hbessel_B α) (pow_nonneg (hlamA_nn α) _)) hθ₁_nn)
              (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun β _ ↦
                  mul_le_mul_of_nonneg_left (hbessel_A β) (pow_nonneg (hlamB_nn β) _)) hθ₂_nn)
        _ ≤ θ₁ * (((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) *
              M ^ 2) +
            θ₂ * (((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) *
              M ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hcol_sum_le hθ₁_nn)
              (mul_le_mul_of_nonneg_left hrow_sum_le hθ₂_nn)
        _ = ((OperatorIdealFamily.schatten ℂ (2 * m : ℕ) hm2).gauge T).toReal ^ (2 * m - 2) *
              M ^ 2 := by
            rw [← add_mul, hθ_sum, one_mul]

end SpectralYoung

/-! ### Section 3: Circular Complex Gaussian Integration by Parts -/

section CircularGaussianIBP

private lemma holderTriple_two_mul (r : ℝ≥0∞) :
    ENNReal.HolderTriple (2 * r) (2 * r) r := by
  refine ⟨?_⟩
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- Every finite product of complex random variables with all finite moments on a probability space
belongs to `L^r` for every `0 < r < ∞`. -/
theorem memLp_finset_prod_complex {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset α) (f : α → Ω → ℂ)
    (hf : ∀ a ∈ s, ∀ r : ℝ≥0∞, r ≠ ∞ → MemLp (f a) r μ) :
    ∀ r : ℝ≥0∞, r ≠ 0 → r ≠ ∞ → MemLp (fun ω ↦ ∏ a ∈ s, f a ω) r μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r _ _
    simpa using memLp_const (1 : ℂ)
  | insert a t ha ih =>
    intro r hr0 hr
    have h2r0 : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr0
    have h2r : 2 * r ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hr
    have : ENNReal.HolderTriple (2 * r) (2 * r) r := holderTriple_two_mul r
    have hfa := hf a (Finset.mem_insert_self a t) (2 * r) h2r
    have hft := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) (2 * r) h2r0 h2r
    have hmul : MemLp (fun ω ↦ f a ω * ∏ b ∈ t, f b ω) r μ := hfa.mul hft
    exact hmul.ae_eq (Eventually.of_forall fun ω ↦ by simp [Finset.prod_insert ha])

/-- **Circular complex Gaussian monomial integration by parts:**
for `γ_j(g) = (g_{(j,0)} + i g_{(j,1)}) / √2` under `stdGaussian (EuclideanSpace ℝ (ι × Fin 2))`,
multiplying by `conj (γ_j)` acts as `∂ / ∂γ_j`, contracting against `γ` factors and annihilating
`conj γ` factors. -/
theorem integral_conj_circGauss_mul_prod {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (s : Finset α) (t : Finset β) (j : ι) (u : α → ι) (v : β → ι) :
    let μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
    ∫ g, conj (circGauss g j) *
          ((∏ a ∈ s, circGauss g (u a)) * (∏ b ∈ t, conj (circGauss g (v b)))) ∂μ =
      ∑ a ∈ s, if j = u a then
        ∫ g, (∏ a' ∈ s.erase a, circGauss g (u a')) * (∏ b ∈ t, conj (circGauss g (v b))) ∂μ
      else 0 := by
  classical
  intro μ
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h4 : (4 : ℝ≥0∞) = (4 : ℝ≥0) := rfl
    have h2 : (2 : ℝ≥0∞) = (2 : ℝ≥0) := rfl
    rw [h4, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_add]; congr 1; norm_num⟩
  set ν : Measure ((ι × Fin 2) → ℝ) := Measure.pi fun _ : ι × Fin 2 ↦ gaussianReal 0 1
  have hmap : ν.map (WithLp.toLp 2) = μ := map_pi_eq_stdGaussian
  have hmeas_toLp :
      AEMeasurable (WithLp.toLp 2 : ((ι × Fin 2) → ℝ) → EuclideanSpace ℝ (ι × Fin 2)) ν :=
    (PiLp.continuous_toLp 2 _).aemeasurable
  let cG (x : (ι × Fin 2) → ℝ) (i : ι) : ℂ :=
    ((x (i, 0) : ℂ) + Complex.I * (x (i, 1) : ℂ)) / √2
  have hcG_eq (x : (ι × Fin 2) → ℝ) (i : ι) : circGauss (WithLp.toLp 2 x) i = cG x i := by
    simp [circGauss_def, cG]
  let P (x : (ι × Fin 2) → ℝ) : ℂ :=
    (∏ a ∈ s, cG x (u a)) * (∏ b ∈ t, conj (cG x (v b)))
  let Pa (a : α) (x : (ι × Fin 2) → ℝ) : ℂ :=
    (∏ a' ∈ s.erase a, cG x (u a')) * (∏ b ∈ t, conj (cG x (v b)))
  let Pb (b : β) (x : (ι × Fin 2) → ℝ) : ℂ :=
    (∏ a ∈ s, cG x (u a)) * (∏ b' ∈ t.erase b, conj (cG x (v b')))
  have hm_P_μ : MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
      (∏ a ∈ s, circGauss g (u a)) * (∏ b ∈ t, conj (circGauss g (v b)))) 2 μ := by
    have hs := memLp_finset_prod_complex s (fun a g ↦ circGauss g (u a))
      (fun a _ r hr ↦ memLp_circGauss (u a) r hr) 4 (by simp) (by simp)
    have ht := memLp_finset_prod_complex t (fun b g ↦ conj (circGauss g (v b)))
      (fun b _ r hr ↦ Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_circGauss (v b) r hr)) 4 (by simp) (by simp)
    exact hs.mul ht
  have hint_Pa_μ (a : α) : Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
      (∏ a' ∈ s.erase a, circGauss g (u a')) * (∏ b ∈ t, conj (circGauss g (v b)))) μ := by
    have hs := memLp_finset_prod_complex (s.erase a) (fun a' g ↦ circGauss g (u a'))
      (fun a' _ r hr ↦ memLp_circGauss (u a') r hr) 2 (by simp) (by simp)
    have ht := memLp_finset_prod_complex t (fun b g ↦ conj (circGauss g (v b)))
      (fun b _ r hr ↦ Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_circGauss (v b) r hr)) 2 (by simp) (by simp)
    exact hs.integrable_mul ht
  have hint_Pb_μ (b : β) : Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
      (∏ a ∈ s, circGauss g (u a)) * (∏ b' ∈ t.erase b, conj (circGauss g (v b')))) μ := by
    have hs := memLp_finset_prod_complex s (fun a g ↦ circGauss g (u a))
      (fun a _ r hr ↦ memLp_circGauss (u a) r hr) 2 (by simp) (by simp)
    have ht := memLp_finset_prod_complex (t.erase b) (fun b' g ↦ conj (circGauss g (v b')))
      (fun b' _ r hr ↦ Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_circGauss (v b') r hr)) 2 (by simp) (by simp)
    exact hs.integrable_mul ht
  have hint_Pa_ν (a : α) : Integrable (Pa a) ν := by
    have hm : AEStronglyMeasurable
        (fun g ↦ (∏ a' ∈ s.erase a, circGauss g (u a')) * (∏ b ∈ t, conj (circGauss g (v b))))
        (ν.map (WithLp.toLp 2)) := by rw [hmap]; exact (hint_Pa_μ a).aestronglyMeasurable
    have h1 := (integrable_map_measure hm hmeas_toLp).1 (hmap ▸ hint_Pa_μ a)
    exact h1.congr (Eventually.of_forall fun x ↦ by simp [Pa, hcG_eq])
  have hint_Pb_ν (b : β) : Integrable (Pb b) ν := by
    have hm : AEStronglyMeasurable
        (fun g ↦ (∏ a ∈ s, circGauss g (u a)) * (∏ b' ∈ t.erase b, conj (circGauss g (v b'))))
        (ν.map (WithLp.toLp 2)) := by rw [hmap]; exact (hint_Pb_μ b).aestronglyMeasurable
    have h1 := (integrable_map_measure hm hmeas_toLp).1 (hmap ▸ hint_Pb_μ b)
    exact h1.congr (Eventually.of_forall fun x ↦ by simp [Pb, hcG_eq])
  have hLHS_map :
      ∫ g, conj (circGauss g j) *
          ((∏ a ∈ s, circGauss g (u a)) * (∏ b ∈ t, conj (circGauss g (v b)))) ∂μ =
        ∫ x, conj (cG x j) * P x ∂ν := by
    have hm1 : MemLp (fun g ↦ conj (circGauss g j)) 2 μ :=
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_circGauss j 2 (by simp))
    have hm : AEStronglyMeasurable
        (fun g ↦ conj (circGauss g j) *
          ((∏ a ∈ s, circGauss g (u a)) * (∏ b ∈ t, conj (circGauss g (v b)))))
        (ν.map (WithLp.toLp 2)) := by
      rw [hmap]; exact (hm1.integrable_mul hm_P_μ).aestronglyMeasurable
    rw [← hmap, integral_map hmeas_toLp hm]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [P, hcG_eq])
  have hRHS_map (a : α) :
      ∫ g, (∏ a' ∈ s.erase a, circGauss g (u a')) * (∏ b ∈ t, conj (circGauss g (v b))) ∂μ =
        ∫ x, Pa a x ∂ν := by
    have hm : AEStronglyMeasurable
        (fun g ↦ (∏ a' ∈ s.erase a, circGauss g (u a')) * (∏ b ∈ t, conj (circGauss g (v b))))
        (ν.map (WithLp.toLp 2)) := by rw [hmap]; exact (hint_Pa_μ a).aestronglyMeasurable
    rw [← hmap, integral_map hmeas_toLp hm]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Pa, hcG_eq])
  rw [hLHS_map]; simp_rw [hRHS_map]
  let d_cG (q : ι × Fin 2) (i : ι) : ℂ :=
    if q = (i, 0) then (1 / √2 : ℂ) else if q = (i, 1) then Complex.I / √2 else 0
  let d_ccG (q : ι × Fin 2) (i : ι) : ℂ :=
    if q = (i, 0) then (1 / √2 : ℂ) else if q = (i, 1) then -(Complex.I / √2) else 0
  let D_P (q : ι × Fin 2) (x : (ι × Fin 2) → ℝ) : ℂ :=
    (∑ a ∈ s, d_cG q (u a) * Pa a x) + (∑ b ∈ t, d_ccG q (v b) * Pb b x)
  have hderiv_P (q : ι × Fin 2) (x : (ι × Fin 2) → ℝ) :
      HasDerivAt (fun r : ℝ ↦ P (Function.update x q r)) (D_P q x) (x q) := by
    have hd_cG (i : ι) :
        HasDerivAt (fun r : ℝ ↦ cG (Function.update x q r) i) (d_cG q i) (x q) := by
      dsimp only [cG, d_cG]
      by_cases h0 : q = (i, 0)
      · subst h0
        have hfn : (fun r : ℝ ↦
            (((Function.update x (i, 0) r (i, 0) : ℝ) : ℂ) +
              Complex.I * (Function.update x (i, 0) r (i, 1) : ℂ)) / √2) =
            fun r : ℝ ↦ ((r : ℂ) + Complex.I * (x (i, 1) : ℂ)) / √2 := by
          ext r; simp
        rw [ite_eq_left rfl, hfn]
        simpa [div_eq_mul_inv] using
          ((Complex.ofRealCLM.hasDerivAt).add_const (Complex.I * (x (i, 1) : ℂ))).div_const (√2 : ℂ)
      · rw [ite_eq_right h0]
        by_cases h1 : q = (i, 1)
        · subst h1
          have hfn : (fun r : ℝ ↦
              (((Function.update x (i, 1) r (i, 0) : ℝ) : ℂ) +
                Complex.I * (Function.update x (i, 1) r (i, 1) : ℂ)) / √2) =
              fun r : ℝ ↦ ((x (i, 0) : ℂ) + Complex.I * (r : ℂ)) / √2 := by
            ext r; simp
          rw [ite_eq_left rfl, hfn]
          simpa [div_eq_mul_inv, mul_one] using
            (((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I).const_add
              (x (i, 0) : ℂ)).div_const (√2 : ℂ)
        · rw [ite_eq_right h1]
          have hne0 : (i, (0 : Fin 2)) ≠ q := Ne.symm h0
          have hne1 : (i, (1 : Fin 2)) ≠ q := Ne.symm h1
          have hfn : (fun r : ℝ ↦
              (((Function.update x q r (i, 0) : ℝ) : ℂ) +
                Complex.I * (Function.update x q r (i, 1) : ℂ)) / √2) =
              fun _ : ℝ ↦ cG x i := by
            ext r; simp [cG, Function.update_of_ne hne0, Function.update_of_ne hne1]
          rw [hfn]; exact hasDerivAt_const (x q) (cG x i)
    have hd_ccG (i : ι) :
        HasDerivAt (fun r : ℝ ↦ conj (cG (Function.update x q r) i)) (d_ccG q i) (x q) := by
      dsimp only [cG, d_ccG]
      by_cases h0 : q = (i, 0)
      · subst h0
        have hfn : (fun r : ℝ ↦
            conj ((((Function.update x (i, 0) r (i, 0) : ℝ) : ℂ) +
              Complex.I * (Function.update x (i, 0) r (i, 1) : ℂ)) / √2)) =
            fun r : ℝ ↦ ((r : ℂ) - Complex.I * (x (i, 1) : ℂ)) / √2 := by
          ext r
          simp [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
        rw [ite_eq_left rfl, hfn]
        simpa [div_eq_mul_inv] using
          ((Complex.ofRealCLM.hasDerivAt).sub_const (Complex.I * (x (i, 1) : ℂ))).div_const (√2 : ℂ)
      · rw [ite_eq_right h0]
        by_cases h1 : q = (i, 1)
        · subst h1
          have hfn : (fun r : ℝ ↦
              conj ((((Function.update x (i, 1) r (i, 0) : ℝ) : ℂ) +
                Complex.I * (Function.update x (i, 1) r (i, 1) : ℂ)) / √2)) =
              fun r : ℝ ↦ ((x (i, 0) : ℂ) - Complex.I * (r : ℂ)) / √2 := by
            ext r
            simp [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
          rw [ite_eq_left rfl, hfn]
          have hsub := ((Complex.ofRealCLM.hasDerivAt (x := x (i, 1))).const_mul
            Complex.I).const_sub (x (i, 0) : ℂ)
          simpa [div_eq_mul_inv, mul_one, neg_mul] using hsub.div_const (√2 : ℂ)
        · rw [ite_eq_right h1]
          have hne0 : (i, (0 : Fin 2)) ≠ q := Ne.symm h0
          have hne1 : (i, (1 : Fin 2)) ≠ q := Ne.symm h1
          have hfn : (fun r : ℝ ↦
              conj ((((Function.update x q r (i, 0) : ℝ) : ℂ) +
                Complex.I * (Function.update x q r (i, 1) : ℂ)) / √2)) =
              fun _ : ℝ ↦ conj (cG x i) := by
            ext r; simp [cG, Function.update_of_ne hne0, Function.update_of_ne hne1]
          rw [hfn]; exact hasDerivAt_const (x q) (conj (cG x i))
    have hprod_s := HasDerivAt.fun_finsetProd (u := s)
      (f := fun a r ↦ cG (Function.update x q r) (u a))
      (f' := fun a ↦ d_cG q (u a)) (x := x q) (fun a _ ↦ hd_cG (u a))
    have hprod_t := HasDerivAt.fun_finsetProd (u := t)
      (f := fun b r ↦ conj (cG (Function.update x q r) (v b)))
      (f' := fun b ↦ d_ccG q (v b)) (x := x q) (fun b _ ↦ hd_ccG (v b))
    have hmul := hprod_s.mul hprod_t
    have hupd : Function.update x q (x q) = x := Function.update_eq_self q x
    simp only [hupd] at hmul
    refine hmul.congr_deriv ?_
    dsimp only [D_P, Pa, Pb]
    rw [Finset.sum_mul, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [smul_eq_mul]; ring
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [smul_eq_mul]; ring
  have hint_q_ν (q : ι × Fin 2) : Integrable (fun x : (ι × Fin 2) → ℝ ↦ (x q : ℂ) * P x) ν := by
    have hm_xq : MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ (g q : ℂ)) 2 μ :=
      Complex.ofRealCLM.comp_memLp'
        ((EuclideanSpace.proj (𝕜 := ℝ) q).comp_memLp' (IsGaussian.memLp_id μ 2 (by simp)))
    have hint_μ := hm_xq.integrable_mul hm_P_μ
    have hm : AEStronglyMeasurable
        (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
          (g q : ℂ) * ((∏ a ∈ s, circGauss g (u a)) * (∏ b ∈ t, conj (circGauss g (v b)))))
        (ν.map (WithLp.toLp 2)) := by rw [hmap]; exact hint_μ.aestronglyMeasurable
    have h1 := (integrable_map_measure hm hmeas_toLp).1 (hmap ▸ hint_μ)
    exact h1.congr (Eventually.of_forall fun x ↦ by simp [P, hcG_eq])
  have hcoord_ibp (q : ι × Fin 2) :
      ∫ x, (x q : ℂ) * P x ∂ν = ∫ x, D_P q x ∂ν := by
    let p_pred : ι × Fin 2 → Prop := (· = q)
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι × Fin 2 ↦ ℝ) p_pred
    have hmp := measurePreserving_piEquivPiSubtypeProd
      (fun _ : ι × Fin 2 ↦ (gaussianReal 0 1 : Measure ℝ)) p_pred
    let _ : Unique (Subtype p_pred) :=
      { default := ⟨q, rfl⟩, uniq := fun ⟨_, h⟩ ↦ Subtype.ext h }
    let e1 : (Subtype p_pred → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Subtype p_pred) ℝ
    have hmp1 := measurePreserving_funUnique (gaussianReal 0 1 : Measure ℝ) (Subtype p_pred)
    have hpi_eq : @Measure.pi (Subtype p_pred) (fun _ ↦ ℝ) (Subtype.fintype p_pred) _
        (fun _ ↦ (gaussianReal 0 1 : Measure ℝ)) =
        @Measure.pi (Subtype p_pred) (fun _ ↦ ℝ) _ _
          (fun _ ↦ (gaussianReal 0 1 : Measure ℝ)) := by
      congr 1; exact Subsingleton.elim _ _
    rw [hpi_eq] at hmp
    set μ_rest : Measure ({q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) :=
      Measure.pi fun _ ↦ (gaussianReal 0 1 : Measure ℝ)
    let E_full : ((ι × Fin 2) → ℝ) ≃ᵐ ℝ × ({q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) :=
      e.trans (e1.prodCongr (MeasurableEquiv.refl _))
    have hmp_full : MeasurePreserving E_full ν ((gaussianReal 0 1).prod μ_rest) :=
      (hmp1.prod (MeasurePreserving.id μ_rest)).comp hmp
    have hmp_symm : MeasurePreserving E_full.symm ((gaussianReal 0 1).prod μ_rest) ν :=
      hmp_full.symm E_full
    have hsymm_at_q (r : ℝ) (y : {q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) :
        E_full.symm (r, y) q = r := by
      change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι × Fin 2 ↦ ℝ) p_pred).symm
        ((MeasurableEquiv.funUnique (Subtype p_pred) ℝ).symm r, y) q = r
      simp [p_pred]
    have hsymm_update (r : ℝ) (y : {q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) (r' : ℝ) :
        Function.update (E_full.symm (r, y)) q r' = E_full.symm (r', y) := by
      ext q'
      by_cases hq' : q' = q
      · subst hq'
        rw [Function.update_self, hsymm_at_q]
      · rw [Function.update_of_ne hq']
        change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι × Fin 2 ↦ ℝ) p_pred).symm
          ((MeasurableEquiv.funUnique (Subtype p_pred) ℝ).symm r, y) q' =
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι × Fin 2 ↦ ℝ) p_pred).symm
            ((MeasurableEquiv.funUnique (Subtype p_pred) ℝ).symm r', y) q'
        simp [p_pred, hq']
    have hint_xP : Integrable (fun x : (ι × Fin 2) → ℝ ↦ (x q : ℂ) * P x) ν := hint_q_ν q
    have hint_DP : Integrable (D_P q) ν :=
      (integrable_finsetSum s fun a _ ↦ (hint_Pa_ν a).const_mul _).add
        (integrable_finsetSum t fun b _ ↦ (hint_Pb_ν b).const_mul _)
    have hint_xP_prod : Integrable
        (fun p : ℝ × ({q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) ↦
          p.1 • P (E_full.symm p)) ((gaussianReal 0 1).prod μ_rest) := by
      have h := hmp_symm.integrable_comp_of_integrable hint_xP
      exact h.congr (Eventually.of_forall fun ⟨r, y⟩ ↦ by
        dsimp only [Function.comp_def]; rw [hsymm_at_q, Complex.real_smul])
    have hint_DP_prod : Integrable
        (fun p : ℝ × ({q' : ι × Fin 2 // ¬ p_pred q'} → ℝ) ↦
          D_P q (E_full.symm p)) ((gaussianReal 0 1).prod μ_rest) :=
      hmp_symm.integrable_comp_of_integrable hint_DP
    rw [← hmp_symm.integral_comp', ← hmp_symm.integral_comp']
    have hL_eq : (∫ p, ((E_full.symm p) q : ℂ) * P (E_full.symm p)
        ∂(gaussianReal 0 1).prod μ_rest) =
        ∫ y, (∫ r, r • P (E_full.symm (r, y)) ∂gaussianReal 0 1) ∂μ_rest := by
      have hcongr : (fun p : ℝ × _ ↦ ((E_full.symm p) q : ℂ) * P (E_full.symm p)) =
          (fun p ↦ p.1 • P (E_full.symm p)) := by
        ext ⟨r, y⟩; rw [hsymm_at_q, Complex.real_smul]
      rw [hcongr, integral_prod_symm _ hint_xP_prod]
    have hR_eq : (∫ p, D_P q (E_full.symm p) ∂(gaussianReal 0 1).prod μ_rest) =
        ∫ y, (∫ r, D_P q (E_full.symm (r, y)) ∂gaussianReal 0 1) ∂μ_rest :=
      integral_prod_symm _ hint_DP_prod
    rw [hL_eq, hR_eq]
    have hae_xP : ∀ᵐ y ∂μ_rest,
        Integrable (fun r : ℝ ↦ (r - 0) • P (E_full.symm (r, y))) (gaussianReal 0 1) :=
      (Integrable.prod_left_ae hint_xP_prod).mono fun y hy ↦ by simpa only [sub_zero] using hy
    have hae_DP : ∀ᵐ y ∂μ_rest,
        Integrable (fun r : ℝ ↦ D_P q (E_full.symm (r, y))) (gaussianReal 0 1) :=
      Integrable.prod_left_ae hint_DP_prod
    refine integral_congr_ae ((hae_xP.and hae_DP).mono fun y ⟨hy_xP, hy_DP⟩ ↦ ?_)
    have hdiff_y : Differentiable ℝ (fun r : ℝ ↦ P (E_full.symm (r, y))) := fun r ↦ by
      have hd := hderiv_P q (E_full.symm (r, y))
      rw [hsymm_at_q] at hd
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun r' ↦ by
        dsimp only; rw [hsymm_update])).differentiableAt
    have hder_eq : deriv (fun r : ℝ ↦ P (E_full.symm (r, y))) =
        fun r ↦ D_P q (E_full.symm (r, y)) := by
      ext r
      have hd := hderiv_P q (E_full.symm (r, y))
      rw [hsymm_at_q] at hd
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun r' ↦ by
        dsimp only; rw [hsymm_update])).deriv
    have hibp := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
      0 1 (fun r : ℝ ↦ P (E_full.symm (r, y))) hdiff_y hy_xP (hder_eq ▸ hy_DP)
    simpa [hder_eq] using hibp
  have hcomb_lhs :
      ∫ x, conj (cG x j) * P x ∂ν =
        (1 / √2 : ℂ) * (∫ x, (x (j, 0) : ℂ) * P x ∂ν) -
          (Complex.I / √2) * (∫ x, (x (j, 1) : ℂ) * P x ∂ν) := by
    have hpt (x : (ι × Fin 2) → ℝ) :
        conj (cG x j) * P x =
          (1 / √2 : ℂ) * ((x (j, 0) : ℂ) * P x) - (Complex.I / √2) * ((x (j, 1) : ℂ) * P x) := by
      simp only [cG, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    simp_rw [hpt]
    rw [integral_sub ((hint_q_ν (j, 0)).const_mul _) ((hint_q_ν (j, 1)).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hcomb_lhs, hcoord_ibp (j, 0), hcoord_ibp (j, 1)]
  have hDP_int (s0 : Fin 2) :
      ∫ x, D_P (j, s0) x ∂ν =
        (∑ a ∈ s, d_cG (j, s0) (u a) * ∫ x, Pa a x ∂ν) +
          (∑ b ∈ t, d_ccG (j, s0) (v b) * ∫ x, Pb b x ∂ν) := by
    dsimp only [D_P]
    rw [integral_add
      (integrable_finsetSum s fun a _ ↦ (hint_Pa_ν a).const_mul _)
      (integrable_finsetSum t fun b _ ↦ (hint_Pb_ν b).const_mul _),
      integral_finsetSum s (fun a _ ↦ (hint_Pa_ν a).const_mul _),
      integral_finsetSum t (fun b _ ↦ (hint_Pb_ν b).const_mul _)]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
    · exact Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
  rw [hDP_int 0, hDP_int 1]
  have hsqrt2_sq : (√2 : ℂ) * (√2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqrt2_ne : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hcoeff_a (i : ι) :
      (1 / √2 : ℂ) * d_cG (j, 0) i - (Complex.I / √2) * d_cG (j, 1) i =
        if j = i then 1 else 0 := by
    dsimp only [d_cG]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Prod.mk.injEq, true_and, OfNat.ofNat_ne_one, Fin.one_eq_zero_iff]
      field_simp [hsqrt2_ne]
      rw [show (√2 : ℂ) ^ 2 = 2 by rw [sq, hsqrt2_sq]]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [Prod.mk.injEq, hji]
  have hcoeff_b (i : ι) :
      (1 / √2 : ℂ) * d_ccG (j, 0) i - (Complex.I / √2) * d_ccG (j, 1) i = 0 := by
    dsimp only [d_ccG]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Prod.mk.injEq, true_and, OfNat.ofNat_ne_one, Fin.one_eq_zero_iff]
      field_simp [hsqrt2_ne]
      rw [show (√2 : ℂ) ^ 2 = 2 by rw [sq, hsqrt2_sq]]
      ring_nf; rw [Complex.I_sq]; ring
    · simp [Prod.mk.injEq, hji]
  calc (1 / √2 : ℂ) * ((∑ a ∈ s, d_cG (j, 0) (u a) * ∫ x, Pa a x ∂ν) +
          (∑ b ∈ t, d_ccG (j, 0) (v b) * ∫ x, Pb b x ∂ν)) -
        (Complex.I / √2) * ((∑ a ∈ s, d_cG (j, 1) (u a) * ∫ x, Pa a x ∂ν) +
          (∑ b ∈ t, d_ccG (j, 1) (v b) * ∫ x, Pb b x ∂ν))
      = (∑ a ∈ s, ((1 / √2 : ℂ) * d_cG (j, 0) (u a) - (Complex.I / √2) * d_cG (j, 1) (u a)) *
            ∫ x, Pa a x ∂ν) +
        (∑ b ∈ t, ((1 / √2 : ℂ) * d_ccG (j, 0) (v b) - (Complex.I / √2) * d_ccG (j, 1) (v b)) *
            ∫ x, Pb b x ∂ν) := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          have hsub1 : (∑ a ∈ s, (1 / √2 : ℂ) * (d_cG (j, 0) (u a) * ∫ x, Pa a x ∂ν)) -
              (∑ a ∈ s, (Complex.I / √2) * (d_cG (j, 1) (u a) * ∫ x, Pa a x ∂ν)) =
              ∑ a ∈ s,
                ((1 / √2 : ℂ) * d_cG (j, 0) (u a) - (Complex.I / √2) * d_cG (j, 1) (u a)) *
                  ∫ x, Pa a x ∂ν := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
          have hsub2 : (∑ b ∈ t, (1 / √2 : ℂ) * (d_ccG (j, 0) (v b) * ∫ x, Pb b x ∂ν)) -
              (∑ b ∈ t, (Complex.I / √2) * (d_ccG (j, 1) (v b) * ∫ x, Pb b x ∂ν)) =
              ∑ b ∈ t,
                ((1 / √2 : ℂ) * d_ccG (j, 0) (v b) - (Complex.I / √2) * d_ccG (j, 1) (v b)) *
                  ∫ x, Pb b x ∂ν := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
          rw [← hsub1, ← hsub2]; ring
    _ = ∑ a ∈ s, if j = u a then ∫ x, Pa a x ∂ν else 0 := by
          simp_rw [hcoeff_a, hcoeff_b, zero_mul, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs <;> simp

end CircularGaussianIBP

end TauCeti
