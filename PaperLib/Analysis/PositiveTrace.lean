module

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Positive Trace-Class Monotonicity, Monotone SOT Convergence, and Spectral Expansion

Reusable positive-operator trace-class theory on real and complex Hilbert spaces (`[RCLike 𝕜]`,
`[CompleteSpace H]`), building on `ContinuousLinearMap.nuclearENorm`,
`TauCeti.OperatorIdealFamily.traceClass`, `ContinuousLinearMap.operatorTrace`, and
`ContinuousLinearMap.posSqrt`:

1. **Loewner monotonicity of nuclear gauge and trace class**: `0 ≤ S ≤ T` implies
   `S.nuclearENorm ≤ T.nuclearENorm`, closure downwards in the trace-class ideal, and compactness of
   positive operators dominated by a trace-class operator.
2. **Positivity, reality, definiteness, and monotone SOT convergence of `operatorTrace`**:
   unconditional reality and nonnegativity of `T.operatorTrace` for positive `T`; equivalence of
   diagonal `re ⟪b i, T (b i)⟫` summability with trace-class membership; basis independence of the
   real diagonal trace sum; identification `re T.operatorTrace = T.nuclearENorm.toReal` and
   faithfulness (`T.operatorTrace = 0 → T = 0`) for positive trace-class `T`; Loewner monotonicity
   of `re T.operatorTrace`; strong operator limit continuity `R n → R_inf` along antitone
   trace-class sequences via Tannery's dominated convergence theorem; and Hilbert–Schmidt
   square-root trace lower bounds `α * re tr(T) ≤ re tr(√T A √T)` from quadratic form bounds on
   `overline{ran √T}`.
3. **Compact positive operator spectral rank-one expansion**: countable orthonormal family of
   positive-eigenvalue eigenvectors `(u r)` in `range T` with `ev r → 0` along `cofinite`,
   operator-norm `HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T`, quadratic-form and
   vector expansions in terms of `√(ev r) • u r`, and exact trace equality
   `∑' r, ev r = RCLike.re T.operatorTrace`.
4. **Non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℂ)`**: explicit trace-class geometric diagonal
   operator (`n ↦ 2⁻ⁿ`) with `operatorTrace = 2`, strict Loewner monotonicity against a rank-one
   projection (`operatorTrace = 1`), and atomic spectral rank-one sum, together with the sharpness
   witness `(1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)).nuclearENorm = ⊤`.

## Main declarations

- `ContinuousLinearMap.IsPositive.nuclearENorm_le_of_le`,
  `ContinuousLinearMap.nuclearENorm_le_of_nonneg_of_le`,
  `ContinuousLinearMap.mem_traceClass_of_nonneg_of_le`,
  `ContinuousLinearMap.isCompactOperator_of_nonneg_of_le_traceClass`: Loewner monotonicity of
  nuclear gauge, trace-class membership, and compactness.
- `ContinuousLinearMap.IsPositive.re_inner_self_nonneg`,
  `ContinuousLinearMap.IsPositive.operatorTrace_eq_ofReal_re`,
  `ContinuousLinearMap.IsPositive.re_operatorTrace_nonneg`,
  `ContinuousLinearMap.summable_re_inner_of_mem_traceClass`,
  `ContinuousLinearMap.tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass`,
  `ContinuousLinearMap.IsPositive.summable_re_inner_iff_mem_traceClass`,
  `ContinuousLinearMap.IsPositive.tsum_re_inner_eq_re_operatorTrace`,
  `ContinuousLinearMap.IsPositive.re_operatorTrace_eq_nuclearENorm_toReal`,
  `ContinuousLinearMap.IsPositive.re_operatorTrace_eq_zero_iff`,
  `ContinuousLinearMap.IsPositive.eq_zero_of_operatorTrace_eq_zero`,
  `ContinuousLinearMap.IsPositive.operatorTrace_eq_zero_iff`,
  `ContinuousLinearMap.IsPositive.re_operatorTrace_pos_iff`,
  `ContinuousLinearMap.IsPositive.re_operatorTrace_le_of_le`: positivity, reality, basis
  independence, trace-norm evaluation, definiteness, and Loewner monotonicity of `operatorTrace`.
- `ContinuousLinearMap.tendsto_re_operatorTrace_of_antitone_sot`,
  `ContinuousLinearMap.tendsto_operatorTrace_of_antitone_sot`: monotone SOT convergence of the
  canonical trace along antitone positive trace-class sequences.
- `ContinuousLinearMap.IsPositive.isHilbertSchmidt_posSqrt`,
  `ContinuousLinearMap.IsPositive.hilbertSchmidtNorm_posSqrt_sq`,
  `ContinuousLinearMap.posSqrt_comp_comp_posSqrt_mem_traceClass`,
  `ContinuousLinearMap.re_operatorTrace_conj_posSqrt_ge`,
  `ContinuousLinearMap.re_operatorTrace_conj_posSqrt_sum_ge`,
  `ContinuousLinearMap.re_operatorTrace_conj_posSqrt_proj_sum_ge`,
  `ContinuousLinearMap.posSqrt_comp_isStarProjection_comp_posSqrt_nonneg`: Hilbert–Schmidt
  square-root trace bounds under conjugation.
- `ContinuousLinearMap.exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg`,
  `ContinuousLinearMap.summable_eigenvalues_of_hasSum_rankOne`,
  `ContinuousLinearMap.summable_eigenvalues_iff_mem_traceClass_of_hasSum_rankOne`,
  `ContinuousLinearMap.tsum_eigenvalues_eq_re_operatorTrace_of_hasSum_rankOne`: spectral rank-one
  expansion of compact positive operators and eigenvalue trace sum.
- `ContinuousLinearMap.exists_pos_traceClass_diagonal_witness`,
  `ContinuousLinearMap.nuclearENorm_one_lp_nat_eq_top`: concrete `ℓ²(ℕ, ℂ)` non-vacuity and
  sharpness witnesses.

## References

* James Tian, *Random Frame Decompositions from Weighted Residual Flows*, arXiv:2601.00349
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### 1. Loewner monotonicity of nuclear gauge and trace-class ideal -/

section LoewnerNuclear

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Loewner monotonicity of the nuclear gauge.** If `S` is positive and `S ≤ T`, then
`S.nuclearENorm ≤ T.nuclearENorm`. -/
theorem IsPositive.nuclearENorm_le_of_le {S T : H →L[𝕜] H}
    (hS : S.IsPositive) (hST : S ≤ T) :
    S.nuclearENorm ≤ T.nuclearENorm :=
  nuclearENorm_le_of_forall_kyFanGauge_le (hS.kyFanGauge_mono hST)

/-- Order-relation form of Loewner monotonicity of `nuclearENorm`: `0 ≤ S ≤ T` implies
`S.nuclearENorm ≤ T.nuclearENorm`. -/
theorem nuclearENorm_le_of_nonneg_of_le {S T : H →L[𝕜] H}
    (hS : 0 ≤ S) (hST : S ≤ T) :
    S.nuclearENorm ≤ T.nuclearENorm :=
  (nonneg_iff_isPositive.mp hS).nuclearENorm_le_of_le hST

/-- **Trace-class ideal heredity under Loewner domination.** If `0 ≤ S ≤ T` and `T` is trace class,
then `S` is trace class. -/
theorem mem_traceClass_of_nonneg_of_le {S T : H →L[𝕜] H}
    (hS : 0 ≤ S) (hST : S ≤ T)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    S ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hT ⊢
  exact (nuclearENorm_le_of_nonneg_of_le hS hST).trans_lt hT

/-- **Compactness under trace-class Loewner domination.** If `0 ≤ S ≤ T` and `T` is trace class,
then `S` is a compact operator. -/
theorem isCompactOperator_of_nonneg_of_le_traceClass {S T : H →L[𝕜] H}
    (hS : 0 ≤ S) (hST : S ≤ T)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    IsCompactOperator S := by
  have hS_mem := mem_traceClass_of_nonneg_of_le hS hST hT
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] at hS_mem
  exact S.isCompactOperator_of_nuclearENorm_ne_top hS_mem

end LoewnerNuclear

/-! ### 2. Positivity, reality, definiteness, and monotone SOT convergence of `operatorTrace` -/

section PositiveInner

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For a positive operator `T`, the real part of `⟪x, T x⟫_𝕜` is nonnegative for every `x`. -/
theorem IsPositive.re_inner_self_nonneg {T : H →L[𝕜] H} (hT : T.IsPositive) (x : H) :
    0 ≤ RCLike.re ⟪x, T x⟫_𝕜 :=
  hT.re_inner_nonneg_right x

end PositiveInner

section PositiveTraceCore

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Reality of the canonical trace of a positive operator.** For every positive operator `T`
(even without trace-class membership, where `operatorTrace` defaults to `0`),
`T.operatorTrace = (RCLike.re T.operatorTrace : 𝕜)`. -/
theorem IsPositive.operatorTrace_eq_ofReal_re {T : H →L[𝕜] H} (hT : T.IsPositive) :
    T.operatorTrace = (RCLike.re T.operatorTrace : 𝕜) := by
  have hstar : star T.operatorTrace = T.operatorTrace := by
    rw [← operatorTrace_adjoint, hT.isSelfAdjoint.adjoint_eq]
  exact (RCLike.conj_eq_iff_re.mp hstar).symm

/-- **Nonnegativity of the canonical trace of a positive operator.** For every positive
operator `T`, `0 ≤ RCLike.re T.operatorTrace`. -/
theorem IsPositive.re_operatorTrace_nonneg {T : H →L[𝕜] H} (hT : T.IsPositive) :
    0 ≤ RCLike.re T.operatorTrace := by
  classical
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  rw [operatorTrace_def]
  by_cases hsum : Summable fun i ↦ ⟪b₀ i, T (b₀ i)⟫_𝕜
  · change 0 ≤ RCLike.reCLM (∑' i, ⟪b₀ i, T (b₀ i)⟫_𝕜)
    rw [RCLike.reCLM.map_tsum hsum]
    exact tsum_nonneg fun i ↦ hT.re_inner_self_nonneg (b₀ i)
  · rw [tsum_eq_zero_of_not_summable hsum, map_zero]

/-- For every trace-class operator `T` and any Hilbert basis `b`, the real parts of the diagonal
entries `i ↦ RCLike.re ⟪b i, T (b i)⟫_𝕜` are summable in `ℝ`. -/
theorem summable_re_inner_of_mem_traceClass {ι : Type*} {T : H →L[𝕜] H}
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 H) :
    Summable fun i ↦ RCLike.re ⟪b i, T (b i)⟫_𝕜 :=
  RCLike.reCLM.summable (hasSummableDiagonalTrace_of_mem_traceClass hTm b)

/-- For every trace-class operator `T` and any Hilbert basis `b`,
`∑' i, RCLike.re ⟪b i, T (b i)⟫_𝕜 = RCLike.re T.operatorTrace`. -/
theorem tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass {ι : Type*} {T : H →L[𝕜] H}
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 H) :
    (∑' i, RCLike.re ⟪b i, T (b i)⟫_𝕜) = RCLike.re T.operatorTrace := by
  have hsum := hasSummableDiagonalTrace_of_mem_traceClass hTm b
  change (∑' i, RCLike.reCLM ⟪b i, T (b i)⟫_𝕜) = RCLike.reCLM T.operatorTrace
  rw [← RCLike.reCLM.map_tsum hsum, tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hTm b]

/-- **Hilbert–Schmidt square-root criterion for positive operators.** If `T` is positive and the
diagonal real parts `i ↦ RCLike.re ⟪b i, T (b i)⟫_𝕜` are summable in some Hilbert basis `b`, then
`T` is trace class; conversely, every positive trace-class operator has summable diagonal real parts
in every Hilbert basis. -/
theorem IsPositive.summable_re_inner_iff_mem_traceClass {ι : Type*} {T : H →L[𝕜] H}
    (hT : T.IsPositive) (b : HilbertBasis ι 𝕜 H) :
    (Summable fun i ↦ RCLike.re ⟪b i, T (b i)⟫_𝕜) ↔
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  refine ⟨fun hsum ↦ ?_, fun hTm ↦ summable_re_inner_of_mem_traceClass hTm b⟩
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  have hsq : Summable fun i ↦ ‖T.posSqrt (b i)‖ ^ 2 := by
    refine hsum.congr fun i ↦ ?_
    rw [norm_posSqrt_apply_sq hT0, inner_re_symm]
  have henergy : T.posSqrt.hilbertSchmidtEnergy b ≠ ∞ :=
    (T.posSqrt.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr hsq
  have hHS : T.posSqrt.IsHilbertSchmidt :=
    (T.posSqrt.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr henergy
  simpa only [posSqrt_comp_posSqrt hT0] using hHS.comp_mem_traceClass hHS

/-- **Basis independence of the diagonal trace sum for all positive operators.** For any positive
operator `T` and any Hilbert basis `b`,
`(∑' i, RCLike.re ⟪b i, T (b i)⟫_𝕜) = RCLike.re T.operatorTrace`
(when `T` is not trace class, both sides vanish). -/
theorem IsPositive.tsum_re_inner_eq_re_operatorTrace {ι : Type*} {T : H →L[𝕜] H}
    (hT : T.IsPositive) (b : HilbertBasis ι 𝕜 H) :
    (∑' i, RCLike.re ⟪b i, T (b i)⟫_𝕜) = RCLike.re T.operatorTrace := by
  classical
  by_cases hTm :
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule
  · exact tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass hTm b
  · have hb : ¬ Summable fun i ↦ RCLike.re ⟪b i, T (b i)⟫_𝕜 := by
      rwa [hT.summable_re_inner_iff_mem_traceClass b]
    let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
    have hb₀_re : ¬ Summable fun i ↦ RCLike.re ⟪b₀ i, T (b₀ i)⟫_𝕜 := by
      rwa [hT.summable_re_inner_iff_mem_traceClass b₀]
    have hb₀ : ¬ Summable fun i ↦ ⟪b₀ i, T (b₀ i)⟫_𝕜 :=
      fun h ↦ hb₀_re (RCLike.reCLM.summable h)
    rw [tsum_eq_zero_of_not_summable hb, operatorTrace_def, tsum_eq_zero_of_not_summable hb₀,
      map_zero]

/-- **Trace-norm equality for positive trace-class operators.** For any positive trace-class
endomorphism `T`, `RCLike.re T.operatorTrace = T.nuclearENorm.toReal`. -/
theorem IsPositive.re_operatorTrace_eq_nuclearENorm_toReal {T : H →L[𝕜] H}
    (hT : T.IsPositive)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    RCLike.re T.operatorTrace = T.nuclearENorm.toReal := by
  have hfin : T.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hTm
  have hcomp : IsCompactOperator T := T.isCompactOperator_of_nuclearENorm_ne_top hfin
  obtain ⟨s, b, nu, hb, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hcomp hT.isSymmetric
  have hTb (i : s) : T (b i) = nu i • b i := by
    rw [hb]
    exact (hev i).apply_eq_smul
  have hpair : Pairwise fun i j : s ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0 := by
    intro i j hij
    rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hdiag (i : s) : ⟪b i, T (b i)⟫_𝕜 = nu i := by
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hnu_re_nonneg (i : s) : 0 ≤ RCLike.re (nu i) := by
    rw [← hdiag i]
    exact hT.re_inner_self_nonneg (b i)
  have hnu_eq_re (i : s) : ((RCLike.re (nu i) : ℝ) : 𝕜) = nu i :=
    RCLike.conj_eq_iff_re.mp
      (hT.isSymmetric.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev i)))
  have hnorm_Tb (i : s) : ‖T (b i)‖ = RCLike.re (nu i) := by
    rw [hTb i, norm_smul, b.orthonormal.1 i, mul_one, ← hnu_eq_re i, RCLike.norm_ofReal,
      abs_of_nonneg (hnu_re_nonneg i), RCLike.ofReal_re]
  have hnull : Tendsto (fun i : s ↦ ‖T (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hcomp
  have hre_tr : RCLike.re T.operatorTrace = ∑' i : s, ‖T (b i)‖ := by
    rw [← hT.tsum_re_inner_eq_re_operatorTrace b]
    exact tsum_congr fun i ↦ by rw [hdiag i, hnorm_Tb i]
  have hsing_coe (n : ℕ) :
      (T.singularValue n : ℝ) = TauCeti.decreasingRearrangement (fun i : s ↦ ‖T (b i)‖) n :=
    b.singularValue_eq_decreasingRearrangement hpair n
  rw [hre_tr, ← TauCeti.tsum_decreasingRearrangement (fun _ ↦ norm_nonneg _) hnull]
  simp_rw [← hsing_coe]
  rw [ContinuousLinearMap.nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
  rfl

/-- **Definiteness of the canonical trace on positive trace-class operators (real part).** -/
theorem IsPositive.re_operatorTrace_eq_zero_iff {T : H →L[𝕜] H}
    (hT : T.IsPositive)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    RCLike.re T.operatorTrace = 0 ↔ T = 0 := by
  have hfin : T.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hTm
  rw [hT.re_operatorTrace_eq_nuclearENorm_toReal hTm, ENNReal.toReal_eq_zero_iff,
    or_iff_left hfin, nuclearENorm_eq_zero]

/-- **Definiteness of the canonical trace on positive trace-class operators.** A positive
trace-class operator with `T.operatorTrace = 0` must be `0`. -/
theorem IsPositive.eq_zero_of_operatorTrace_eq_zero {T : H →L[𝕜] H}
    (hT : T.IsPositive)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (h0 : T.operatorTrace = 0) : T = 0 :=
  (hT.re_operatorTrace_eq_zero_iff hTm).mp (by rw [h0, map_zero])

/-- A positive trace-class operator has zero canonical trace if and only if it is zero. -/
theorem IsPositive.operatorTrace_eq_zero_iff {T : H →L[𝕜] H}
    (hT : T.IsPositive)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    T.operatorTrace = 0 ↔ T = 0 :=
  ⟨hT.eq_zero_of_operatorTrace_eq_zero hTm, fun h ↦ by simp [h]⟩

/-- A positive trace-class operator has strictly positive trace if and only if it is nonzero. -/
theorem IsPositive.re_operatorTrace_pos_iff {T : H →L[𝕜] H}
    (hT : T.IsPositive)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    0 < RCLike.re T.operatorTrace ↔ T ≠ 0 := by
  rw [lt_iff_le_and_ne', ne_eq, hT.re_operatorTrace_eq_zero_iff hTm,
    and_iff_right hT.re_operatorTrace_nonneg]

/-- **Loewner monotonicity of the canonical trace.** If `0 ≤ S ≤ T` and `T` is trace class, then
`RCLike.re S.operatorTrace ≤ RCLike.re T.operatorTrace`. -/
theorem IsPositive.re_operatorTrace_le_of_le {S T : H →L[𝕜] H}
    (hS : S.IsPositive) (hST : S ≤ T)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    RCLike.re S.operatorTrace ≤ RCLike.re T.operatorTrace := by
  have hS0 : 0 ≤ S := nonneg_iff_isPositive.mpr hS
  have hSm := mem_traceClass_of_nonneg_of_le hS0 hST hTm
  have hsub_pos : (T - S).IsPositive := le_def.mp hST
  have hsub_mem :
      T - S ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule :=
    Submodule.sub_mem _ hTm hSm
  have hadd : T.operatorTrace = S.operatorTrace + (T - S).operatorTrace := by
    have h := operatorTrace_add_of_mem_traceClass hSm hsub_mem
    simpa only [add_sub_cancel] using h
  have hnonneg : 0 ≤ RCLike.re (T - S).operatorTrace := hsub_pos.re_operatorTrace_nonneg
  rw [hadd, map_add]
  linarith

/-- **Monotone SOT convergence of the real part of the canonical trace.** If `(R n)` is an antitone
sequence of positive operators converging pointwise (in SOT) to `R_inf` with `R 0` trace class,
then `RCLike.re (R n).operatorTrace → RCLike.re R_inf.operatorTrace`. -/
theorem tendsto_re_operatorTrace_of_antitone_sot
    {R : ℕ → H →L[𝕜] H} {R_inf : H →L[𝕜] H}
    (hanti : Antitone R) (hpos : ∀ n, 0 ≤ R n)
    (hR0 : R 0 ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hsot : ∀ x, Tendsto (fun n ↦ R n x) atTop (𝓝 (R_inf x))) :
    Tendsto (fun n ↦ RCLike.re (R n).operatorTrace) atTop (𝓝 (RCLike.re R_inf.operatorTrace)) := by
  have hR_inf_pos : R_inf.IsPositive :=
    isPositive_of_tendsto_pointwise
      (Eventually.of_forall fun n ↦ nonneg_iff_isPositive.mp (hpos n)) hsot
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  have hsum0 : Summable fun i ↦ RCLike.re ⟪b₀ i, R 0 (b₀ i)⟫_𝕜 :=
    summable_re_inner_of_mem_traceClass hR0 b₀
  have hlim_diag (i : (exists_hilbertBasis 𝕜 H).choose) :
      Tendsto (fun n ↦ RCLike.re ⟪b₀ i, R n (b₀ i)⟫_𝕜) atTop
        (𝓝 (RCLike.re ⟪b₀ i, R_inf (b₀ i)⟫_𝕜)) :=
    (RCLike.reCLM.continuous.tendsto _).comp (tendsto_const_nhds.inner (hsot (b₀ i)))
  have hbound : ∀ᶠ n in atTop, ∀ i,
      ‖RCLike.re ⟪b₀ i, R n (b₀ i)⟫_𝕜‖ ≤ RCLike.re ⟪b₀ i, R 0 (b₀ i)⟫_𝕜 := by
    refine Eventually.of_forall fun n i ↦ ?_
    have hnn : 0 ≤ RCLike.re ⟪b₀ i, R n (b₀ i)⟫_𝕜 :=
      (nonneg_iff_isPositive.mp (hpos n)).re_inner_self_nonneg (b₀ i)
    have hsub : 0 ≤ RCLike.re ⟪b₀ i, (R 0 - R n) (b₀ i)⟫_𝕜 :=
      (le_def.mp (hanti (Nat.zero_le n))).re_inner_self_nonneg (b₀ i)
    simp only [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hsub
    rw [Real.norm_of_nonneg hnn]
    exact hsub
  have htsum_lim := tendsto_tsum_of_dominated_convergence hsum0 hlim_diag hbound
  rw [← hR_inf_pos.tsum_re_inner_eq_re_operatorTrace b₀]
  exact htsum_lim.congr fun n ↦
    (nonneg_iff_isPositive.mp (hpos n)).tsum_re_inner_eq_re_operatorTrace b₀

/-- **Monotone SOT convergence of the canonical trace.** If `(R n)` is an antitone sequence of
positive operators converging pointwise (in SOT) to `R_inf` with `R 0` trace class, then
`(R n).operatorTrace → R_inf.operatorTrace`. -/
theorem tendsto_operatorTrace_of_antitone_sot
    {R : ℕ → H →L[𝕜] H} {R_inf : H →L[𝕜] H}
    (hanti : Antitone R) (hpos : ∀ n, 0 ≤ R n)
    (hR0 : R 0 ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hsot : ∀ x, Tendsto (fun n ↦ R n x) atTop (𝓝 (R_inf x))) :
    Tendsto (fun n ↦ (R n).operatorTrace) atTop (𝓝 R_inf.operatorTrace) := by
  have hR_inf_pos : R_inf.IsPositive :=
    isPositive_of_tendsto_pointwise
      (Eventually.of_forall fun n ↦ nonneg_iff_isPositive.mp (hpos n)) hsot
  have hre := tendsto_re_operatorTrace_of_antitone_sot hanti hpos hR0 hsot
  have hk := (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hre
  rw [hR_inf_pos.operatorTrace_eq_ofReal_re]
  exact hk.congr fun n ↦ ((nonneg_iff_isPositive.mp (hpos n)).operatorTrace_eq_ofReal_re).symm

end PositiveTraceCore

section PosSqrtTrace

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Hilbert–Schmidt property of the positive square root.** If `T` is positive and trace class,
then `T.posSqrt` is a Hilbert–Schmidt operator. -/
theorem IsPositive.isHilbertSchmidt_posSqrt {T : H →L[𝕜] H}
    (hT : T.IsPositive)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    T.posSqrt.IsHilbertSchmidt := by
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  have hsum : Summable fun i ↦ RCLike.re ⟪b₀ i, T (b₀ i)⟫_𝕜 :=
    (hT.summable_re_inner_iff_mem_traceClass b₀).mpr hTm
  have hsq : Summable fun i ↦ ‖T.posSqrt (b₀ i)‖ ^ 2 := by
    refine hsum.congr fun i ↦ ?_
    rw [norm_posSqrt_apply_sq hT0, inner_re_symm]
  exact (T.posSqrt.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b₀).mpr
    ((T.posSqrt.hilbertSchmidtEnergy_ne_top_iff_summable b₀).mpr hsq)

/-- For a positive trace-class operator `T`, the squared Hilbert–Schmidt norm of `T.posSqrt`
equals `RCLike.re T.operatorTrace`. -/
theorem IsPositive.hilbertSchmidtNorm_posSqrt_sq {T : H →L[𝕜] H}
    (hT : T.IsPositive)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    T.posSqrt.hilbertSchmidtNorm ^ 2 = RCLike.re T.operatorTrace := by
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  rw [← (hT.isHilbertSchmidt_posSqrt hTm).tsum_norm_sq_apply b₀,
    ← hT.tsum_re_inner_eq_re_operatorTrace b₀]
  exact tsum_congr fun i ↦ by rw [norm_posSqrt_apply_sq hT0, inner_re_symm]

/-- For a positive trace-class operator `T` and any bounded operator `A : H →L[𝕜] H` (not
necessarily self-adjoint), `T.posSqrt ∘L A ∘L T.posSqrt` is trace class. -/
theorem posSqrt_comp_comp_posSqrt_mem_traceClass {T : H →L[𝕜] H}
    (hT : 0 ≤ T)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (A : H →L[𝕜] H) :
    T.posSqrt ∘L A ∘L T.posSqrt ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  have hHS : T.posSqrt.IsHilbertSchmidt :=
    (nonneg_iff_isPositive.mp hT).isHilbertSchmidt_posSqrt hTm
  simpa only [comp_assoc] using hHS.comp_mem_traceClass (hHS.comp_left A)

/-- **Trace lower bound under square-root conjugation.** If `0 ≤ T` is trace class and `A`
satisfies the quadratic-form lower bound `α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A v⟫_𝕜` on the closure of
the range of `T.posSqrt`, then
`α * RCLike.re T.operatorTrace ≤ RCLike.re (T.posSqrt ∘L A ∘L T.posSqrt).operatorTrace`. -/
theorem re_operatorTrace_conj_posSqrt_ge {T : H →L[𝕜] H}
    (hT : 0 ≤ T)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (A : H →L[𝕜] H) {α : ℝ}
    (hA : ∀ v ∈ T.posSqrt.range.topologicalClosure, α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A v⟫_𝕜) :
    α * RCLike.re T.operatorTrace ≤ RCLike.re (T.posSqrt ∘L A ∘L T.posSqrt).operatorTrace := by
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  have hTpos : T.IsPositive := nonneg_iff_isPositive.mp hT
  have hM_mem := posSqrt_comp_comp_posSqrt_mem_traceClass hT hTm A
  have hsumT : Summable fun i ↦ α * RCLike.re ⟪b₀ i, T (b₀ i)⟫_𝕜 :=
    (summable_re_inner_of_mem_traceClass hTm b₀).mul_left α
  have hsumM : Summable fun i ↦ RCLike.re ⟪b₀ i, (T.posSqrt ∘L A ∘L T.posSqrt) (b₀ i)⟫_𝕜 :=
    summable_re_inner_of_mem_traceClass hM_mem b₀
  have hpt (i : (exists_hilbertBasis 𝕜 H).choose) :
      α * RCLike.re ⟪b₀ i, T (b₀ i)⟫_𝕜 ≤
        RCLike.re ⟪b₀ i, (T.posSqrt ∘L A ∘L T.posSqrt) (b₀ i)⟫_𝕜 := by
    have hv : T.posSqrt (b₀ i) ∈ T.posSqrt.range.topologicalClosure :=
      Submodule.le_topologicalClosure _ ⟨b₀ i, rfl⟩
    have h1 := hA (T.posSqrt (b₀ i)) hv
    rw [norm_posSqrt_apply_sq hT, inner_re_symm] at h1
    have h2 : ⟪b₀ i, (T.posSqrt ∘L A ∘L T.posSqrt) (b₀ i)⟫_𝕜 =
        ⟪T.posSqrt (b₀ i), A (T.posSqrt (b₀ i))⟫_𝕜 := by
      rw [comp_apply, comp_apply, ← adjoint_inner_left T.posSqrt, adjoint_posSqrt]
    rwa [h2]
  rw [← hTpos.tsum_re_inner_eq_re_operatorTrace b₀,
    ← tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass hM_mem b₀, ← tsum_mul_left]
  exact hsumT.tsum_le_tsum hpt hsumM

/-- **Finite-sum trace lower bound under square-root conjugation.** Generalizes
`re_operatorTrace_conj_posSqrt_ge` to any finite sum of bounded operators `∑ j ∈ s, A j`. -/
theorem re_operatorTrace_conj_posSqrt_sum_ge {ι : Type*} (s : Finset ι) (A : ι → H →L[𝕜] H)
    {T : H →L[𝕜] H} (hT : 0 ≤ T)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    {α : ℝ}
    (hA : ∀ v ∈ T.posSqrt.range.topologicalClosure,
      α * ‖v‖ ^ 2 ≤ ∑ j ∈ s, RCLike.re ⟪v, A j v⟫_𝕜) :
    α * RCLike.re T.operatorTrace ≤
      ∑ j ∈ s, RCLike.re (T.posSqrt ∘L A j ∘L T.posSqrt).operatorTrace := by
  have hsingle := re_operatorTrace_conj_posSqrt_ge hT hTm (∑ j ∈ s, A j) (α := α) fun v hv ↦ by
    simpa [sum_apply, inner_sum, map_sum] using hA v hv
  have hdecomp : T.posSqrt ∘L (∑ j ∈ s, A j) ∘L T.posSqrt =
      ∑ j ∈ s, (T.posSqrt ∘L A j ∘L T.posSqrt) := by
    ext x
    simp
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  have hdiag (j : ι) :
      (T.posSqrt ∘L A j ∘L T.posSqrt).HasSummableDiagonalTrace b₀ :=
    hasSummableDiagonalTrace_of_mem_traceClass
      (posSqrt_comp_comp_posSqrt_mem_traceClass hT hTm (A j)) b₀
  rw [hdecomp, operatorTrace_finset_sum fun j _ ↦ hdiag j, map_sum] at hsingle
  exact hsingle

/-- **`Fin m` specialization of `re_operatorTrace_conj_posSqrt_sum_ge`** (typically applied to a
finite family of orthogonal projections `P : Fin m → H →L[𝕜] H`). -/
theorem re_operatorTrace_conj_posSqrt_proj_sum_ge {m : ℕ} (P : Fin m → H →L[𝕜] H)
    {T : H →L[𝕜] H} (hT : 0 ≤ T)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    {α : ℝ}
    (hP : ∀ v ∈ T.posSqrt.range.topologicalClosure,
      α * ‖v‖ ^ 2 ≤ ∑ j, RCLike.re ⟪v, P j v⟫_𝕜) :
    α * RCLike.re T.operatorTrace ≤
      ∑ j, RCLike.re (T.posSqrt ∘L P j ∘L T.posSqrt).operatorTrace :=
  re_operatorTrace_conj_posSqrt_sum_ge Finset.univ P hT hTm hP

/-- Conjugating an orthogonal projection `P` by `T.posSqrt` preserves positivity in the Loewner
order. -/
theorem posSqrt_comp_isStarProjection_comp_posSqrt_nonneg {P T : H →L[𝕜] H}
    (hP : IsStarProjection P) :
    0 ≤ T.posSqrt ∘L P ∘L T.posSqrt := by
  rw [nonneg_iff_isPositive]
  have h1 := (IsPositive.of_isStarProjection hP).adjoint_conj T.posSqrt
  rwa [adjoint_posSqrt] at h1

end PosSqrtTrace

/-! ### 3. Compact positive operator spectral rank-one expansion -/

section CompactPositiveSpectral

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Spectral rank-one expansion for compact positive operators.** Every compact positive operator
`T : H →L[𝕜] H` admits a countable orthonormal family `(u r)` of eigenvectors in `range T` with
strictly positive eigenvalues `ev r → 0` along `Filter.cofinite` such that
`T = ∑' r, (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)` in operator norm, and for every `x : H` both
`‖⟪x, (√(ev r) : 𝕜) • u r⟫_𝕜‖ ^ 2` sums to `RCLike.re ⟪x, T x⟫_𝕜` and
`⟪(√(ev r) : 𝕜) • u r, x⟫_𝕜 • ((√(ev r) : 𝕜) • u r)` sums to `T x`. -/
theorem exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg
    {T : H →L[𝕜] H} (hT : 0 ≤ T) (hTc : IsCompactOperator T) :
    ∃ (ι : Type v) (u : ι → H) (ev : ι → ℝ),
      Countable ι ∧
      Orthonormal 𝕜 u ∧
      (∀ r, 0 < ev r) ∧
      Tendsto ev cofinite (𝓝 0) ∧
      (∀ r, T (u r) = (ev r : 𝕜) • u r) ∧
      (∀ r, u r ∈ LinearMap.range (T : H →ₗ[𝕜] H)) ∧
      HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T ∧
      (∀ x, HasSum (fun r ↦ ‖⟪x, (√(ev r) : 𝕜) • u r⟫_𝕜‖ ^ 2)
        (RCLike.re ⟪x, T x⟫_𝕜)) ∧
      (∀ x, HasSum (fun r ↦ ⟪(√(ev r) : 𝕜) • u r, x⟫_𝕜 • ((√(ev r) : 𝕜) • u r)) (T x)) := by
  have hTpos : T.IsPositive := nonneg_iff_isPositive.mp hT
  obtain ⟨s, b, nu, hb, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hTc hTpos.isSymmetric
  have hTb (i : s) : T (b i) = nu i • b i := by
    rw [hb]
    exact (hev i).apply_eq_smul
  have hdiag (i : s) : ⟪b i, T (b i)⟫_𝕜 = nu i := by
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hnu_re_nonneg (i : s) : 0 ≤ RCLike.re (nu i) := by
    rw [← hdiag i]
    exact hTpos.re_inner_self_nonneg (b i)
  have hnu_eq_re (i : s) : ((RCLike.re (nu i) : ℝ) : 𝕜) = nu i :=
    RCLike.conj_eq_iff_re.mp (hTpos.isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector (hev i)))
  have hnorm_Tb (i : s) : ‖T (b i)‖ = RCLike.re (nu i) := by
    rw [hTb i, norm_smul, b.orthonormal.1 i, mul_one, ← hnu_eq_re i, RCLike.norm_ofReal,
      abs_of_nonneg (hnu_re_nonneg i), RCLike.ofReal_re]
  have hnull : Tendsto (fun i : s ↦ ‖T (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hTc
  set J : Set s := {i | 0 < RCLike.re (nu i)}
  have hJ_count : J.Countable := by
    have h := hnull.countable_compl_preimage_ker
    rw [ker_nhds] at h
    refine h.mono fun i hi ↦ ?_
    change 0 < RCLike.re (nu i) at hi
    simpa [hnorm_Tb i] using hi.ne'
  have hpair : Pairwise fun i j : s ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0 := by
    intro i j hij
    rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hhasSum_full : HasSum (fun i : s ↦ (RCLike.re (nu i) : 𝕜) • rankOne 𝕜 (b i) (b i)) T := by
    refine (b.hasSum_rankOne hTc hpair).congr_fun fun i ↦ ?_
    ext x
    simp [hTb i, hnu_eq_re i, rankOne_apply, smul_smul]
  have hsupp :
      Function.support (fun i : s ↦ (RCLike.re (nu i) : 𝕜) • rankOne 𝕜 (b i) (b i)) ⊆ J := by
    intro i hi
    rw [Function.mem_support] at hi
    by_contra hnot
    have h0 : RCLike.re (nu i) = 0 := le_antisymm (not_lt.mp hnot) (hnu_re_nonneg i)
    exact hi (by simp [h0])
  have hhasSum_J :
      HasSum (fun r : J ↦ (RCLike.re (nu r.val) : 𝕜) • rankOne 𝕜 (b r.val) (b r.val)) T :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr hhasSum_full
  refine ⟨J, fun r ↦ b r.val, fun r ↦ RCLike.re (nu r.val), hJ_count.to_subtype,
    b.orthonormal.comp _ Subtype.val_injective, fun r ↦ r.property, ?_, ?_, ?_, hhasSum_J, ?_, ?_⟩
  · have hnull' : Tendsto (fun i : s ↦ RCLike.re (nu i)) cofinite (𝓝 0) := by
      simpa only [hnorm_Tb] using hnull
    exact hnull'.comp Subtype.val_injective.tendsto_cofinite
  · intro r
    rw [hTb r.val, hnu_eq_re r.val]
  · intro r
    refine ⟨(RCLike.re (nu r.val) : 𝕜)⁻¹ • b r.val, ?_⟩
    have hr_ne : (RCLike.re (nu r.val) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (r.property).ne'
    calc T ((RCLike.re (nu r.val) : 𝕜)⁻¹ • b r.val)
        = (RCLike.re (nu r.val) : 𝕜)⁻¹ • T (b r.val) := map_smul T _ _
      _ = (RCLike.re (nu r.val) : 𝕜)⁻¹ • (RCLike.re (nu r.val) : 𝕜) • b r.val := by
            rw [hTb r.val]
            exact congrArg (fun c : 𝕜 ↦ (RCLike.re (nu r.val) : 𝕜)⁻¹ • c • b r.val)
              (hnu_eq_re r.val).symm
      _ = b r.val := by rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
  · intro x
    have hx_inner :
        HasSum (fun r : J ↦ ((RCLike.re (nu r.val) * ‖⟪x, b r.val⟫_𝕜‖ ^ 2 : ℝ) : 𝕜))
          ⟪x, T x⟫_𝕜 := by
      have h1 := ((hhasSum_J.mapL (ContinuousLinearMap.apply 𝕜 H x)).mapL (innerSL 𝕜 x))
      refine h1.congr_fun fun r ↦ ?_
      change ((RCLike.re (nu r.val) * ‖⟪x, b r.val⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) =
        ⟪x, ((RCLike.re (nu r.val) : 𝕜) • rankOne 𝕜 (b r.val) (b r.val)) x⟫_𝕜
      rw [smul_apply, rankOne_apply, inner_smul_right, inner_smul_right,
        ← inner_conj_symm x (b r.val), RCLike.mul_conj, RCLike.norm_conj]
      push_cast
      ring
    have hre := hx_inner.mapL (RCLike.reCLM (K := 𝕜))
    refine hre.congr_fun fun r ↦ ?_
    change ‖⟪x, (√(RCLike.re (nu r.val)) : 𝕜) • b r.val⟫_𝕜‖ ^ 2 =
      RCLike.re ((RCLike.re (nu r.val) * ‖⟪x, b r.val⟫_𝕜‖ ^ 2 : ℝ) : 𝕜)
    rw [RCLike.ofReal_re, inner_smul_right, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (r.property).le]
  · intro x
    refine (hhasSum_J.mapL (ContinuousLinearMap.apply 𝕜 H x)).congr_fun fun r ↦ ?_
    change ⟪(√(RCLike.re (nu r.val)) : 𝕜) • b r.val, x⟫_𝕜 •
        ((√(RCLike.re (nu r.val)) : 𝕜) • b r.val) =
      ((RCLike.re (nu r.val) : 𝕜) • rankOne 𝕜 (b r.val) (b r.val)) x
    have hsq : (√(RCLike.re (nu r.val)) : 𝕜) * (√(RCLike.re (nu r.val)) : 𝕜) =
        (RCLike.re (nu r.val) : 𝕜) := by
      norm_cast
      exact Real.mul_self_sqrt (r.property).le
    rw [inner_smul_left, RCLike.conj_ofReal, smul_smul, smul_apply, rankOne_apply, smul_smul,
      mul_right_comm, hsq]

private lemma tsum_inner_of_orthonormal_hasSum_rankOne
    {ι : Type*} {T : H →L[𝕜] H} {u : ι → H} {ev : ι → ℝ}
    (hu : Orthonormal 𝕜 u)
    (hsum : HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    Summable ev ∧ (∑' r, ev r) = RCLike.re T.operatorTrace := by
  classical
  have hu_inj : Function.Injective u := hu.linearIndependent.injective
  have hrange : Orthonormal 𝕜 ((↑) : Set.range u → H) :=
    ⟨by rintro ⟨_, r, rfl⟩; exact hu.1 r,
      by
        rintro ⟨_, r, rfl⟩ ⟨_, r', rfl⟩ hne
        exact hu.2 fun hrr' ↦ hne (Subtype.ext (congrArg u hrr'))⟩
  obtain ⟨B, b, hB_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : ι → B := fun r ↦ ⟨u r, hB_sub ⟨r, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ hu_inj (congrArg Subtype.val h)
  have hb_emb (r : ι) : b (emb r) = u r := by rw [hb_coe]
  have heval_emb (r : ι) : RCLike.re ⟪b (emb r), T (b (emb r))⟫_𝕜 = ev r := by
    have h1 := (hsum.mapL (ContinuousLinearMap.apply 𝕜 H (u r))).mapL (innerSL 𝕜 (u r))
    have h2 : HasSum (fun r' ↦ if r' = r then (ev r : 𝕜) else 0) (ev r : 𝕜) := by
      simpa [eq_comm] using hasSum_ite_eq r (ev r : 𝕜)
    have h3 : HasSum (fun r' ↦ if r' = r then (ev r : 𝕜) else 0) ⟪u r, T (u r)⟫_𝕜 := by
      refine h1.congr_fun fun r' ↦ ?_
      change (if r' = r then (ev r : 𝕜) else 0) =
        ⟪u r, ((ev r' : 𝕜) • rankOne 𝕜 (u r') (u r')) (u r)⟫_𝕜
      rw [smul_apply, rankOne_apply, inner_smul_right, inner_smul_right]
      by_cases hrr' : r' = r
      · subst hrr'
        simp [hu.1 r']
      · simp [hrr', hu.2 hrr']
    rw [hb_emb, h3.unique h2, RCLike.ofReal_re]
  have hsum_B : Summable fun β : B ↦ RCLike.re ⟪b β, T (b β)⟫_𝕜 :=
    summable_re_inner_of_mem_traceClass hTm b
  have hsum_ev : Summable ev :=
    (hsum_B.comp_injective hemb_inj).congr fun r ↦ heval_emb r
  have hsupp : Function.support (fun β : B ↦ RCLike.re ⟪b β, T (b β)⟫_𝕜) ⊆ Set.range emb := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_contra hnot
    have hzero : HasSum (fun _ : ι ↦ (0 : H)) (T (b β)) := by
      refine (hsum.mapL (ContinuousLinearMap.apply 𝕜 H (b β))).congr_fun fun r ↦ ?_
      have hne : emb r ≠ β := fun h ↦ hnot ⟨r, h⟩
      have horth : ⟪u r, b β⟫_𝕜 = 0 := by
        rw [← hb_emb r]
        exact b.orthonormal.2 hne
      simp [rankOne_apply, horth]
    rw [hzero.unique hasSum_zero, inner_zero_right, map_zero] at hβ
    exact hβ rfl
  let e_range : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  have htsum_eq : (∑' r, ev r) = RCLike.re T.operatorTrace := by
    rw [← tsum_re_inner_eq_re_operatorTrace_of_mem_traceClass hTm b,
      ← tsum_subtype_eq_of_support_subset hsupp, ← e_range.tsum_eq]
    refine tsum_congr fun r ↦ ?_
    exact (heval_emb r).symm
  exact ⟨hsum_ev, htsum_eq⟩

/-- **Summability of eigenvalues in an orthonormal rank-one expansion of a trace-class operator.**
-/
theorem summable_eigenvalues_of_hasSum_rankOne
    {ι : Type*} {T : H →L[𝕜] H} {u : ι → H} {ev : ι → ℝ}
    (hu : Orthonormal 𝕜 u)
    (hsum : HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    Summable ev :=
  (tsum_inner_of_orthonormal_hasSum_rankOne hu hsum hTm).1

/-- For a nonnegative family `ev` in an orthonormal rank-one expansion
`T = ∑' r, ev r • |u r⟩⟨u r|`, `Summable ev` holds if and only if `T` is trace class. -/
theorem summable_eigenvalues_iff_mem_traceClass_of_hasSum_rankOne
    {ι : Type*} {T : H →L[𝕜] H} {u : ι → H} {ev : ι → ℝ}
    (hu : Orthonormal 𝕜 u) (hev : ∀ r, 0 ≤ ev r)
    (hsum : HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T) :
    Summable ev ↔
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  refine ⟨fun hs ↦ ?_, fun hTm ↦ summable_eigenvalues_of_hasSum_rankOne hu hsum hTm⟩
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hterm (r : ι) :
      ((ev r : 𝕜) • rankOne 𝕜 (u r) (u r)).nuclearENorm = ENNReal.ofReal (ev r) := by
    simp only [nuclearENorm_smul, nuclearENorm_rankOne, ← ofReal_norm, hu.1 r, RCLike.norm_ofReal,
      abs_of_nonneg (hev r), ENNReal.ofReal_one, mul_one]
  calc
    T.nuclearENorm ≤ ∑' r, ((ev r : 𝕜) • rankOne 𝕜 (u r) (u r)).nuclearENorm :=
      nuclearENorm_le_tsum_of_hasSum hsum
    _ = ∑' r, ENNReal.ofReal (ev r) := by simp_rw [hterm]
    _ < ∞ := hs.tsum_ofReal_lt_top

/-- **Eigenvalue sum equals canonical trace.** For any trace-class operator `T` given by an
orthonormal rank-one expansion `HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T`,
`∑' r, ev r = RCLike.re T.operatorTrace`. -/
theorem tsum_eigenvalues_eq_re_operatorTrace_of_hasSum_rankOne
    {ι : Type*} {T : H →L[𝕜] H} {u : ι → H} {ev : ι → ℝ}
    (hu : Orthonormal 𝕜 u)
    (hsum : HasSum (fun r ↦ (ev r : 𝕜) • rankOne 𝕜 (u r) (u r)) T)
    (hTm : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (∑' r, ev r) = RCLike.re T.operatorTrace :=
  (tsum_inner_of_orthonormal_hasSum_rankOne hu hsum hTm).2

end CompactPositiveSpectral

/-! ### 4. Non-vacuity and sharpness witnesses on `ℓ²(ℕ, ℂ)` -/

section Witnesses

private theorem geomHalfNNSeq_antitone : Antitone (fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ n) :=
  fun _ _ h ↦ _root_.pow_le_pow_of_le_one (by positivity) (by norm_num) h

/-- **Non-vacuity witness on `ℓ²(ℕ, ℂ)`:** the geometric diagonal operator `D` with eigenvalues
`2⁻ⁿ` is positive and trace class with `D.operatorTrace = 2` (`D.nuclearENorm = 2`), strictly
dominates the rank-one projection `S = |e₀⟩⟨e₀|` (`0 ≤ S ≤ D`, `S ≠ D`,
`re S.operatorTrace = 1 < 2 = re D.operatorTrace`), and expands in operator norm as
`∑' n, 2⁻ⁿ • rankOne ℂ (e n) (e n)`. -/
theorem exists_pos_traceClass_diagonal_witness :
    ∃ (D S : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) (u : ℕ → ℓ^2(ℕ, ℂ)),
      0 ≤ D ∧
      D ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℓ^2(ℕ, ℂ)
        ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      D.operatorTrace = 2 ∧
      D.nuclearENorm = 2 ∧
      0 ≤ S ∧ S ≤ D ∧ S ≠ D ∧
      S.operatorTrace = 1 ∧
      RCLike.re S.operatorTrace < RCLike.re D.operatorTrace ∧
      Orthonormal ℂ u ∧
      (∀ n : ℕ, D (u n) = ((2⁻¹ : ℝ) ^ n : ℂ) • u n) ∧
      HasSum (fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ n : ℂ) • rankOne ℂ (u n) (u n)) D := by
  let d : ℓ^∞(ℕ, ℂ) := lp.ofAntitone ℂ geomHalfNNSeq_antitone
  let D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := lp.diagonalCLM (p := 2) d
  let u : ℕ → ℓ^2(ℕ, ℂ) := fun n ↦ lp.single 2 n (1 : ℂ)
  let S : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := rankOne ℂ (u 0) (u 0)
  let b : HilbertBasis ℕ ℂ ℓ^2(ℕ, ℂ) := default
  have hb_eq (n : ℕ) : b n = u n := by
    dsimp only [b, u]
    rw [← HilbertBasis.repr_self b n]
    rfl
  have hu_ortho : Orthonormal ℂ u := by
    have hb_fun : (b : ℕ → ℓ^2(ℕ, ℂ)) = u := funext hb_eq
    simpa only [hb_fun] using b.orthonormal
  have hD_pos : 0 ≤ D :=
    nonneg_iff_isPositive.mpr (lp.isPositive_diagonalCLM_ofAntitone geomHalfNNSeq_antitone)
  have hsing (n : ℕ) : D.singularValue n = (2⁻¹ : ℝ≥0) ^ n :=
    lp.singularValue_diagonalCLM_ofAntitone geomHalfNNSeq_antitone n
  have hgeom_nn : Summable fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ n :=
    NNReal.summable_coe.mp (by
      push_cast
      exact summable_geometric_of_lt_one (by positivity) (by norm_num))
  have hD_tc :
      D ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℓ^2(ℕ, ℂ)
        ℓ^2(ℕ, ℂ)).finiteSubmodule := by
    rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff]
    exact hgeom_nn.congr fun n ↦ (hsing n).symm
  have hDu (n : ℕ) : D (u n) = ((2⁻¹ : ℝ) ^ n : ℂ) • u n := by
    dsimp only [D, u]
    rw [lp.diagonalCLM_single]
    simp [d, ← lp.single_smul]
  have hD_tr : D.operatorTrace = 2 := by
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hD_tc b]
    have hdiag (n : ℕ) : ⟪b n, D (b n)⟫_ℂ = ((2⁻¹ : ℝ) ^ n : ℂ) := by
      rw [hb_eq n, hDu n, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_ortho.1 n]
      simp
    simp_rw [hdiag]
    push_cast
    rw [tsum_geometric_of_norm_lt_one (by norm_num)]
    norm_num
  have hD_nuc : D.nuclearENorm = 2 := by
    have hfin : D.nuclearENorm ≠ ∞ := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hD_tc
    have htoReal : D.nuclearENorm.toReal = 2 := by
      rw [← (nonneg_iff_isPositive.mp hD_pos).re_operatorTrace_eq_nuclearENorm_toReal hD_tc, hD_tr]
      simp
    rw [← ENNReal.ofReal_toReal hfin, htoReal]
    norm_num
  have hS_eq_diag : S = lp.diagonalCLM (p := 2) (lp.single ∞ 0 (1 : ℂ)) := by
    ext x n
    simp only [S, u, rankOne_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      lp.inner_single_left, lp.single_apply, Pi.single_apply,
      lp.diagonalCLM_apply, lp.coeFn_single]
    split_ifs with hn
    · subst hn; simp
    · simp
  have hS_pos : 0 ≤ S :=
    nonneg_iff_isPositive.mpr (isPositive_rankOne_self (u 0))
  have hS_le_D : S ≤ D := by
    rw [hS_eq_diag]
    refine (lp.diagonalCLM_le_diagonalCLM_iff (lp.single ∞ 0 (1 : ℂ)) d).2 fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [d]
    · rw [lp.coeFn_single, Pi.single_eq_of_ne hn]
      exact lp.ofAntitone_apply_nonneg ℂ geomHalfNNSeq_antitone n
  have hS_tr : S.operatorTrace = 1 := by
    rw [operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, hu_ortho.1 0]
    simp
  have hS_ne_D : S ≠ D := fun h ↦ by
    have htr := congrArg operatorTrace h
    rw [hS_tr, hD_tr] at htr
    norm_num at htr
  have htr_lt : RCLike.re S.operatorTrace < RCLike.re D.operatorTrace := by
    rw [hS_tr, hD_tr]
    norm_num
  have htrunc_eq (s : Finset ℕ) :
      lp.diagonalTruncation (p := 2) d s =
        ∑ n ∈ s, ((2⁻¹ : ℝ) ^ n : ℂ) • rankOne ℂ (u n) (u n) := by
    ext x k
    rw [lp.diagonalTruncation_apply_eq_sum_single]
    simp only [sum_apply, smul_apply, rankOne_apply, u, lp.inner_single_left,
      smul_eq_mul, lp.single_apply, Pi.single_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [d]
  have hd_null : Tendsto (fun n : ℕ ↦ ‖d n‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hnorm (n : ℕ) : ‖d n‖ = (2⁻¹ : ℝ) ^ n := by
      simp [d]
    simp_rw [hnorm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hhasSum : HasSum (fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ n : ℂ) • rankOne ℂ (u n) (u n)) D := by
    rw [HasSum, SummationFilter.unconditional_filter]
    exact (lp.tendsto_diagonalTruncation d hd_null).congr fun s ↦ htrunc_eq s
  exact ⟨D, S, u, hD_pos, hD_tc, hD_tr, hD_nuc, hS_pos, hS_le_D, hS_ne_D, hS_tr, htr_lt,
    hu_ortho, hDu, hhasSum⟩

/-- **Sharpness counterexample on `ℓ²(ℕ, ℂ)`:** the identity operator `1 : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)`
is positive yet has infinite nuclear gauge (`1.nuclearENorm = ⊤`), while its totalized
`operatorTrace` vanishes (`1.operatorTrace = 0`). -/
theorem nuclearENorm_one_lp_nat_eq_top :
    (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)).nuclearENorm = ⊤ ∧
      0 ≤ (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) ∧
      (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)).operatorTrace = 0 := by
  have hinf : ¬ FiniteDimensional ℂ ℓ^2(ℕ, ℂ) := fun hfin ↦ by
    have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : ℂ)) :=
      lp.linearIndependent_single_one (p := 2) (𝕜 := ℂ)
    have hle : Cardinal.aleph0 ≤ Module.rank ℂ ℓ^2(ℕ, ℂ) := by
      simpa [Cardinal.mk_nat] using hli.cardinal_le_rank
    exact hle.not_gt (Module.rank_lt_aleph0_iff.mpr hfin)
  have htop : (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)).nuclearENorm = ⊤ :=
    nuclearENorm_id_eq_top hinf
  have hpos : 0 ≤ (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) :=
    nonneg_iff_isPositive.mpr isPositive_one
  have htr : (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)).operatorTrace = 0 := by
    let b₀ := (exists_hilbertBasis ℂ ℓ^2(ℕ, ℂ)).choose_spec.choose
    have hinf_idx : Infinite (exists_hilbertBasis ℂ ℓ^2(ℕ, ℂ)).choose := by
      by_contra hfin_idx
      rw [not_infinite_iff_finite] at hfin_idx
      cases nonempty_fintype (exists_hilbertBasis ℂ ℓ^2(ℕ, ℂ)).choose
      exact hinf (Module.Finite.of_basis b₀.toOrthonormalBasis.toBasis)
    have hns : ¬ (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)).HasSummableDiagonalTrace b₀ :=
      not_hasSummableDiagonalTrace_id_of_infinite b₀
    rw [operatorTrace_def]
    exact tsum_eq_zero_of_not_summable hns
  exact ⟨htop, hpos, htr⟩

end Witnesses

end ContinuousLinearMap
