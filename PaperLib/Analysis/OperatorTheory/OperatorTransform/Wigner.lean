/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorTheory.OperatorTransform.MeanTransform
public import PaperLib.Analysis.OperatorTheory.OperatorTransform.Uhlhorn
public import TauCeti.Topology.ComplexProjectiveSpace.Basic

import Mathlib.Analysis.Complex.Circle

/-!
# Wigner's Unitary-Antiunitary Theorem and Geometry of Rank-One Projections

Metric, trace, and topological structure of the space of rank-one orthogonal projections
`{P : H →L[𝕜] H // IsRankOneProjection P}` on a Hilbert space, homeomorphism with complex
projective space in finite dimensions, and Wigner's theorem characterizing surjective isometries of
rank-one projections in all dimensions (including dimensions `0`, `1`, and `2`, extending Uhlhorn's
theorem for `3 ≤ Module.rank ℂ H`).

## Main declarations

- `PaperLib.ContinuousLinearMap.rankOne_mul_rankOne_mem_traceClass`,
  `PaperLib.ContinuousLinearMap.operatorTrace_rankOne_mul_rankOne`,
  `PaperLib.ContinuousLinearMap.norm_rankOne_sub_rankOne`.
- `PaperLib.ContinuousLinearMap.IsRankOneProjection.norm_sub_le_one`,
  `PaperLib.ContinuousLinearMap.IsRankOneProjection.norm_sub_eq_one_iff_mul_eq_zero`,
  `PaperLib.ContinuousLinearMap.IsRankOneProjection.re_operatorTrace_mul_nonneg`,
  `PaperLib.ContinuousLinearMap.IsRankOneProjection.operatorTrace_mul_im_eq_zero`,
  `PaperLib.ContinuousLinearMap.IsRankOneProjection.norm_sub_sq_eq`,
  `PaperLib.ContinuousLinearMap.IsRankOneProjection.norm_sub_eq_sqrt`,
  `PaperLib.ContinuousLinearMap.IsRankOneProjection.norm_sub_le_iff`,
  `PaperLib.ContinuousLinearMap.IsRankOneProjection.unitaryConj`,
  `PaperLib.ContinuousLinearMap.IsRankOneProjection.antiunitaryConj`.
- `PaperLib.ContinuousLinearMap.rankOneProjectionHomeomorphComplexProjectiveSpace`,
  `PaperLib.ContinuousLinearMap.rankOneProjectionHomeomorphComplexProjectiveSpace_apply`,
  `PaperLib.ContinuousLinearMap.compactSpace_isRankOneProjection`,
  `PaperLib.ContinuousLinearMap.pathConnectedSpace_isRankOneProjection`.
- `PaperLib.ContinuousLinearMap.exists_unitary_or_antiunitary_of_rankOneProjection_isometry`.

## References

- E. P. Wigner, *Gruppentheorie und ihre Anwendung auf die Quantenmechanik der Atomspektren*
  (1931; English translation *Group Theory and Its Application to the Quantum Mechanics of Atomic
  Spectra*, Academic Press, 1959).
- V. Bargmann, *Note on Wigner's Theorem on Symmetry Operations*, J. Math. Phys. **5** (1964),
  no. 7, 862–868, `doi:10.1063/1.1704188`.
- L. Molnár, *An algebraic approach to Wigner's unitary-antiunitary theorem*, J. Austral. Math.
  Soc. Ser. A **65** (1998), no. 3, 354–369, `doi:10.1017/s144678870003593x`.
- M. Pankov, *Geometric version of Wigner's theorem for Hilbert Grassmannians*, J. Math. Anal.
  Appl. **459** (2018), no. 1, 135–144, `doi:10.1016/j.jmaa.2017.10.065`.
- G. J. Murphy, *C*-Algebras and Operator Theory*, Academic Press, 1990,
  `doi:10.1016/c2009-0-22289-6`.
* Michiya Mori, Peter Šemrl, *Nonexpansive and noncontractive mappings on the set of quantum
  pure states*, arXiv:2305.05123 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace (rankOne rankOne_apply rankOne_comp_rankOne)

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap
open PaperLib.LinearIsometryEquiv (unitaryConj antiunitaryConj unitaryConj_apply
  unitaryConj_rankOne antiunitaryConj_rankOne symm_unitaryConj unitaryConj_sub)

/-! ### Trace and Operator-Norm Distance of Rank-One Projections -/

section TraceAndDistance

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

private lemma ne_zero_of_norm_eq_one {E : Type*} [SeminormedAddCommGroup E] {x : E}
    (hx : ‖x‖ = 1) : x ≠ 0 := by
  intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx

private lemma inner_self_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {x : E} (hx : ‖x‖ = 1) : ⟪x, x⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hx]; norm_num

private lemma mul_conj_eq_norm_sq (z : 𝕜) : z * conj z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
  simpa using (RCLike.mul_conj z)

/-- The product `rankOne 𝕜 v v * rankOne 𝕜 w w` belongs to the trace-class ideal. -/
theorem rankOne_mul_rankOne_mem_traceClass [CompleteSpace H] (v w : H) :
    rankOne 𝕜 v v * rankOne 𝕜 w w ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  change (rankOne 𝕜 v v).comp (rankOne 𝕜 w w) ∈ _
  rw [rankOne_comp_rankOne]
  exact Submodule.smul_mem _ _ (rankOne_mem_traceClass v w)

/-- The trace of the product of two rank-one operators `rankOne 𝕜 v v` and `rankOne 𝕜 w w` is
`‖⟪v, w⟫_𝕜‖ ^ 2`. -/
theorem operatorTrace_rankOne_mul_rankOne [CompleteSpace H] (v w : H) :
    (rankOne 𝕜 v v * rankOne 𝕜 w w).operatorTrace = ((‖⟪v, w⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  change ((rankOne 𝕜 v v).comp (rankOne 𝕜 w w)).operatorTrace = _
  rw [rankOne_comp_rankOne, operatorTrace_smul, operatorTrace_rankOne, ← inner_conj_symm w v,
    mul_conj_eq_norm_sq]

private lemma norm_rankOne_sub_rankOne_aux {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hs : 0 < 1 - ‖⟪v, w⟫_𝕜‖ ^ 2) :
    ‖rankOne 𝕜 v v - rankOne 𝕜 w w‖ = √(1 - ‖⟪v, w⟫_𝕜‖ ^ 2) := by
  set c : 𝕜 := ⟪v, w⟫_𝕜
  set s : ℝ := 1 - ‖c‖ ^ 2
  set r : ℝ := √s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs
  have hr_sq : r ^ 2 = s := Real.sq_sqrt hs.le
  set z : H := w - c • v
  have hvz : ⟪v, z⟫_𝕜 = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_of_norm_eq_one (𝕜 := 𝕜) hv, mul_one,
      sub_self]
  have hw_sq : ‖w‖ ^ 2 = ‖c‖ ^ 2 + ‖z‖ ^ 2 := by
    have hsplit : w = c • v + z := by simp [z]
    have horth : ⟪c • v, z⟫_𝕜 = 0 := by rw [inner_smul_left, hvz, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • v) z horth
    rw [← hsplit, norm_smul, hv, mul_one] at h
    linarith [sq ‖w‖, sq ‖c‖, sq ‖z‖]
  have hz_sq : ‖z‖ ^ 2 = s := by rw [hw, one_pow] at hw_sq; linarith
  have hz_norm : ‖z‖ = r := by
    rw [← Real.sqrt_sq (norm_nonneg z), hz_sq]
  set u : H := ((r⁻¹ : ℝ) : 𝕜) • z
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_of_pos hr_pos, hz_norm,
      inv_mul_cancel₀ hr_pos.ne']
  have hvu : ⟪v, u⟫_𝕜 = 0 := by rw [inner_smul_right, hvz, mul_zero]
  have hw_rep : w = c • v + (r : 𝕜) • u := by
    have hru : (r : 𝕜) • u = z := by
      dsimp only [u]
      rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', RCLike.ofReal_one, one_smul]
    rw [hru]; simp [z]
  have hbound : ∀ x : H, ‖(rankOne 𝕜 v v - rankOne 𝕜 w w) x‖ ≤ r * ‖x‖ := fun x ↦ by
    set α : 𝕜 := ⟪v, x⟫_𝕜
    set β : 𝕜 := ⟪u, x⟫_𝕜
    set x₀ : H := x - α • v - β • u
    have hvx₀ : ⟪v, x₀⟫_𝕜 = 0 := by
      simp only [x₀, inner_sub_right, inner_smul_right]
      rw [inner_self_of_norm_eq_one (𝕜 := 𝕜) hv, hvu, mul_one, mul_zero, sub_zero, sub_self]
    have hux₀ : ⟪u, x₀⟫_𝕜 = 0 := by
      simp only [x₀, inner_sub_right, inner_smul_right]
      rw [inner_self_of_norm_eq_one (𝕜 := 𝕜) hu, inner_eq_zero_symm.mp hvu, mul_zero, mul_one,
        sub_zero, sub_self]
    have hx_decomp : x = α • v + β • u + x₀ := by simp [x₀]
    have hx_sq : ‖x‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 + ‖x₀‖ ^ 2 := by
      have horth1 : ⟪α • v + β • u, x₀⟫_𝕜 = 0 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, hvx₀, hux₀, mul_zero,
          mul_zero, add_zero]
      have horth2 : ⟪α • v, β • u⟫_𝕜 = 0 := by
        rw [inner_smul_left, inner_smul_right, hvu, mul_zero, mul_zero]
      have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • v + β • u) x₀ horth1
      have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • v) (β • u) horth2
      rw [← hx_decomp] at h1
      rw [norm_smul, hv, mul_one, norm_smul, hu, mul_one] at h2
      linarith [sq ‖x‖, sq ‖α‖, sq ‖β‖, sq ‖x₀‖, sq ‖α • v + β • u‖]
    have hwx : ⟪w, x⟫_𝕜 = conj c * α + (r : 𝕜) * β := by
      rw [hw_rep, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_ofReal]
    set a : 𝕜 := (r : 𝕜) * α - c * β
    set b : 𝕜 := -(conj c * α + (r : 𝕜) * β)
    have hT_rep : (rankOne 𝕜 v v - rankOne 𝕜 w w) x = (r : 𝕜) • (a • v + b • u) := by
      rw [sub_apply, rankOne_apply, rankOne_apply, hwx, hw_rep, smul_add, smul_smul, smul_smul]
      have h1 : (1 : 𝕜) - conj c * c = (r : 𝕜) * (r : 𝕜) := by
        rw [mul_comm (conj c) c, mul_conj_eq_norm_sq, ← RCLike.ofReal_mul, ← sq, hr_sq]
        push_cast [s]; ring
      calc α • v - (((conj c * α + (r : 𝕜) * β) * c) • v +
            ((conj c * α + (r : 𝕜) * β) * (r : 𝕜)) • u)
          = (α - (conj c * α + (r : 𝕜) * β) * c) • v +
              (-((conj c * α + (r : 𝕜) * β) * (r : 𝕜))) • u := by
            rw [sub_add_eq_sub_sub, sub_smul, sub_eq_add_neg, neg_smul]
        _ = ((1 - conj c * c) * α - (r : 𝕜) * c * β) • v +
              (-((r : 𝕜) * (conj c * α + (r : 𝕜) * β))) • u := by
            congr 1; · congr 1; ring
            · congr 1; ring
        _ = ((r : 𝕜) * ((r : 𝕜) * α - c * β)) • v +
              ((r : 𝕜) * (-(conj c * α + (r : 𝕜) * β))) • u := by
            rw [h1]; congr 1; · congr 1; ring
            · congr 1; ring
        _ = (r : 𝕜) • (a • v + b • u) := by simp only [a, b]; module
    have h_ab_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      have hK : a * conj a + b * conj b =
          ((r : 𝕜) ^ 2 + c * conj c) * (α * conj α + β * conj β) := by
        simp only [a, b, map_sub, map_neg, map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_conj]
        ring
      have hcoef : (r : 𝕜) ^ 2 + c * conj c = 1 := by
        rw [mul_conj_eq_norm_sq, ← RCLike.ofReal_pow, hr_sq]
        push_cast [s]; ring
      rw [hcoef, one_mul] at hK
      have hre := congrArg RCLike.re hK
      simp only [map_add, mul_conj_eq_norm_sq, RCLike.ofReal_re] at hre
      exact hre
    have hT_sq : ‖(rankOne 𝕜 v v - rankOne 𝕜 w w) x‖ ^ 2 = r ^ 2 * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
      rw [hT_rep, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos, mul_pow, ← h_ab_sq]
      have horth : ⟪a • v, b • u⟫_𝕜 = 0 := by
        rw [inner_smul_left, inner_smul_right, hvu, mul_zero, mul_zero]
      have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • v) (b • u) horth
      rw [norm_smul, hv, mul_one, norm_smul, hu, mul_one] at hnorm
      have hnorm_sq : ‖a • v + b • u‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        linarith [sq ‖a • v + b • u‖, sq ‖a‖, sq ‖b‖]
      rw [hnorm_sq]
    have hle_sq : ‖(rankOne 𝕜 v v - rankOne 𝕜 w w) x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
      rw [hT_sq, mul_pow, hx_sq]
      nlinarith [sq_nonneg r, sq_nonneg ‖x₀‖]
    nlinarith [norm_nonneg ((rankOne 𝕜 v v - rankOne 𝕜 w w) x),
      mul_nonneg hr_pos.le (norm_nonneg x)]
  have hle : ‖rankOne 𝕜 v v - rankOne 𝕜 w w‖ ≤ r := opNorm_le_bound _ hr_pos.le hbound
  have hge : r ≤ ‖rankOne 𝕜 v v - rankOne 𝕜 w w‖ := by
    have hv_val : (rankOne 𝕜 v v - rankOne 𝕜 w w) v = v - conj c • w := by
      simp only [sub_apply, rankOne_apply, inner_self_of_norm_eq_one (𝕜 := 𝕜) hv, one_smul,
        inner_conj_symm w v, c]
    have hv_sq : ‖(rankOne 𝕜 v v - rankOne 𝕜 w w) v‖ ^ 2 = r ^ 2 := by
      rw [hv_val]
      have hsub := norm_sub_sq (𝕜 := 𝕜) v (conj c • w)
      rw [hv, one_pow, norm_smul, RCLike.norm_conj, hw, mul_one, inner_smul_right,
        show ⟪v, w⟫_𝕜 = c from rfl, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hsub
      nlinarith [sq ‖v - conj c • w‖, sq ‖c‖, hr_sq]
    have hle_op := le_opNorm (rankOne 𝕜 v v - rankOne 𝕜 w w) v
    rw [hv, mul_one] at hle_op
    have hsq_le : r ^ 2 ≤ ‖rankOne 𝕜 v v - rankOne 𝕜 w w‖ ^ 2 := by
      rw [← hv_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hle_op 2
    nlinarith [norm_nonneg (rankOne 𝕜 v v - rankOne 𝕜 w w)]
  exact le_antisymm hle hge

/-- For any two unit vectors `v, w : H`, the operator-norm distance between the rank-one projections
`rankOne 𝕜 v v` and `rankOne 𝕜 w w` equals `√(1 - ‖⟪v, w⟫_𝕜‖ ^ 2)`. -/
theorem norm_rankOne_sub_rankOne {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖rankOne 𝕜 v v - rankOne 𝕜 w w‖ = √(1 - ‖⟪v, w⟫_𝕜‖ ^ 2) := by
  have hcs : ‖⟪v, w⟫_𝕜‖ ≤ 1 := by
    simpa [hv, hw] using norm_inner_le_norm v w
  have hs_nonneg : 0 ≤ 1 - ‖⟪v, w⟫_𝕜‖ ^ 2 := by nlinarith [norm_nonneg ⟪v, w⟫_𝕜]
  rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
  · rw [← hs0, Real.sqrt_zero]
    set c : 𝕜 := ⟪v, w⟫_𝕜
    set z : H := w - c • v
    have hvz : ⟪v, z⟫_𝕜 = 0 := by
      rw [inner_sub_right, inner_smul_right, inner_self_of_norm_eq_one (𝕜 := 𝕜) hv, mul_one,
        sub_self]
    have hw_sq : ‖w‖ ^ 2 = ‖c‖ ^ 2 + ‖z‖ ^ 2 := by
      have hsplit : w = c • v + z := by simp [z]
      have horth : ⟪c • v, z⟫_𝕜 = 0 := by rw [inner_smul_left, hvz, mul_zero]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • v) z horth
      rw [← hsplit, norm_smul, hv, mul_one] at h
      linarith [sq ‖w‖, sq ‖c‖, sq ‖z‖]
    have hz0 : z = 0 := by
      have hz_sq : ‖z‖ ^ 2 = 0 := by rw [hw, one_pow] at hw_sq; linarith
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    have hw_eq : w = c • v := by simpa [z, sub_eq_zero] using hz0
    have hc_norm : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
    have heq : rankOne 𝕜 v v = rankOne 𝕜 w w :=
      (rankOne_self_eq_rankOne_self_iff hv hw).mpr ⟨c, hc_norm, hw_eq⟩
    rw [heq, sub_self, norm_zero]
  · exact norm_rankOne_sub_rankOne_aux hv hw hs_pos

/-- The operator-norm distance between any two rank-one projections is at most `1`. -/
theorem IsRankOneProjection.norm_sub_le_one {P Q : H →L[𝕜] H}
    (hP : IsRankOneProjection P) (hQ : IsRankOneProjection Q) : ‖P - Q‖ ≤ 1 := by
  rcases (isRankOneProjection_iff P).mp hP with ⟨v, hv, rfl⟩
  rcases (isRankOneProjection_iff Q).mp hQ with ⟨w, hw, rfl⟩
  rw [norm_rankOne_sub_rankOne hv hw]
  exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖⟪v, w⟫_𝕜‖])

/-- Two rank-one projections satisfy `‖P - Q‖ = 1` if and only if they are orthogonal
(`P * Q = 0`). -/
theorem IsRankOneProjection.norm_sub_eq_one_iff_mul_eq_zero {P Q : H →L[𝕜] H}
    (hP : IsRankOneProjection P) (hQ : IsRankOneProjection Q) : ‖P - Q‖ = 1 ↔ P * Q = 0 := by
  rcases (isRankOneProjection_iff P).mp hP with ⟨v, hv, rfl⟩
  rcases (isRankOneProjection_iff Q).mp hQ with ⟨w, hw, rfl⟩
  rw [norm_rankOne_sub_rankOne hv hw,
    rankOne_self_mul_rankOne_self_eq_zero_iff (ne_zero_of_norm_eq_one hv)
      (ne_zero_of_norm_eq_one hw)]
  have hcs : ‖⟪v, w⟫_𝕜‖ ≤ 1 := by simpa [hv, hw] using norm_inner_le_norm v w
  have hs0 : 0 ≤ 1 - ‖⟪v, w⟫_𝕜‖ ^ 2 := by nlinarith [norm_nonneg ⟪v, w⟫_𝕜]
  constructor
  · intro hsqrt
    have hsq : 1 - ‖⟪v, w⟫_𝕜‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hsqrt
      rw [Real.sq_sqrt hs0, one_pow] at h
      exact h
    have hn0 : ‖⟪v, w⟫_𝕜‖ = 0 := by nlinarith [norm_nonneg ⟪v, w⟫_𝕜]
    exact norm_eq_zero.mp hn0
  · intro h0
    simp [h0]

/-- The real part of the trace of the product of two rank-one projections is nonnegative. -/
theorem IsRankOneProjection.re_operatorTrace_mul_nonneg [CompleteSpace H] {P Q : H →L[𝕜] H}
    (hP : IsRankOneProjection P) (hQ : IsRankOneProjection Q) :
    0 ≤ RCLike.re (P * Q).operatorTrace := by
  rcases (isRankOneProjection_iff P).mp hP with ⟨v, _, rfl⟩
  rcases (isRankOneProjection_iff Q).mp hQ with ⟨w, _, rfl⟩
  rw [operatorTrace_rankOne_mul_rankOne, RCLike.ofReal_re]
  positivity

/-- The trace of the product of two rank-one projections has zero imaginary part. -/
theorem IsRankOneProjection.operatorTrace_mul_im_eq_zero [CompleteSpace H] {P Q : H →L[𝕜] H}
    (hP : IsRankOneProjection P) (hQ : IsRankOneProjection Q) :
    RCLike.im (P * Q).operatorTrace = 0 := by
  rcases (isRankOneProjection_iff P).mp hP with ⟨v, _, rfl⟩
  rcases (isRankOneProjection_iff Q).mp hQ with ⟨w, _, rfl⟩
  rw [operatorTrace_rankOne_mul_rankOne, RCLike.ofReal_im]

/-- Squared distance formula for two rank-one projections: `‖P - Q‖ ^ 2 = 1 - re tr (P * Q)`. -/
theorem IsRankOneProjection.norm_sub_sq_eq [CompleteSpace H] {P Q : H →L[𝕜] H}
    (hP : IsRankOneProjection P) (hQ : IsRankOneProjection Q) :
    ‖P - Q‖ ^ 2 = 1 - RCLike.re (P * Q).operatorTrace := by
  rcases (isRankOneProjection_iff P).mp hP with ⟨v, hv, rfl⟩
  rcases (isRankOneProjection_iff Q).mp hQ with ⟨w, hw, rfl⟩
  rw [norm_rankOne_sub_rankOne hv hw, operatorTrace_rankOne_mul_rankOne, RCLike.ofReal_re]
  have hcs : ‖⟪v, w⟫_𝕜‖ ≤ 1 := by simpa [hv, hw] using norm_inner_le_norm v w
  exact Real.sq_sqrt (by nlinarith [norm_nonneg ⟪v, w⟫_𝕜])

/-- Distance-trace formula for rank-one projections: `‖P - Q‖ = √(1 - re tr (P * Q))`. -/
theorem IsRankOneProjection.norm_sub_eq_sqrt [CompleteSpace H] {P Q : H →L[𝕜] H}
    (hP : IsRankOneProjection P) (hQ : IsRankOneProjection Q) :
    ‖P - Q‖ = √(1 - RCLike.re (P * Q).operatorTrace) := by
  rw [← hP.norm_sub_sq_eq hQ, Real.sqrt_sq (norm_nonneg _)]

/-- Distance comparison between two pairs of rank-one projections is equivalent to the reversed
comparison of transition probabilities `re tr (P * Q)`. -/
theorem IsRankOneProjection.norm_sub_le_iff [CompleteSpace H] [CompleteSpace K]
    {P₁ Q₁ : H →L[𝕜] H} {P₂ Q₂ : K →L[𝕜] K}
    (hP₁ : IsRankOneProjection P₁) (hQ₁ : IsRankOneProjection Q₁)
    (hP₂ : IsRankOneProjection P₂) (hQ₂ : IsRankOneProjection Q₂) :
    ‖P₁ - Q₁‖ ≤ ‖P₂ - Q₂‖ ↔
      RCLike.re (P₂ * Q₂).operatorTrace ≤ RCLike.re (P₁ * Q₁).operatorTrace := by
  have h1 := hP₁.norm_sub_sq_eq hQ₁
  have h2 := hP₂.norm_sub_sq_eq hQ₂
  constructor
  · intro hle
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  · intro htr
    have hsq : ‖P₁ - Q₁‖ ^ 2 ≤ ‖P₂ - Q₂‖ ^ 2 := by linarith
    nlinarith [hsq, norm_nonneg (P₁ - Q₁), norm_nonneg (P₂ - Q₂)]

/-- Unitary conjugation preserves the property of being a rank-one orthogonal projection. -/
theorem IsRankOneProjection.unitaryConj (U : H ≃ₗᵢ[𝕜] K) {P : H →L[𝕜] H}
    (hP : IsRankOneProjection P) : IsRankOneProjection (unitaryConj U P) := by
  rcases (isRankOneProjection_iff P).mp hP with ⟨x, hx, rfl⟩
  rw [unitaryConj_rankOne]
  exact isRankOneProjection_rankOne_self ((U.norm_map x).trans hx)

/-- Antiunitary conjugation preserves the property of being a rank-one orthogonal projection. -/
theorem IsRankOneProjection.antiunitaryConj (U : H ≃ₗᵢ⋆[𝕜] K) {P : H →L[𝕜] H}
    (hP : IsRankOneProjection P) : IsRankOneProjection (antiunitaryConj U P) := by
  rcases (isRankOneProjection_iff P).mp hP with ⟨x, hx, rfl⟩
  rw [antiunitaryConj_rankOne]
  exact isRankOneProjection_rankOne_self ((U.norm_map x).trans hx)

end TraceAndDistance

/-! ### Homeomorphism with Complex Projective Space -/

section ProjectiveTopology

private lemma norm_rankOne_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (u v : E) : ‖rankOne 𝕜 u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [rankOne_apply, norm_smul]
  exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm v z) (norm_nonneg u)).trans_eq (by ring)

private lemma continuous_rankOne_self {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] : Continuous (fun x : E ↦ rankOne 𝕜 x x) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨min 1 (ε / (2 * (2 * ‖y‖ + 1))), by positivity, fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hx1 : ‖x - y‖ < 1 := hx.trans_le (min_le_left _ _)
  have hxe : ‖x - y‖ < ε / (2 * (2 * ‖y‖ + 1)) := hx.trans_le (min_le_right _ _)
  have hxnorm : ‖x‖ ≤ ‖y‖ + 1 := by
    calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ 1 + ‖y‖ := by linarith
      _ = ‖y‖ + 1 := add_comm _ _
  have hdiff : rankOne 𝕜 x x - rankOne 𝕜 y y = rankOne 𝕜 (x - y) x + rankOne 𝕜 y (x - y) := by
    ext z
    simp only [sub_apply, add_apply, rankOne_apply, inner_sub_left]
    module
  calc ‖rankOne 𝕜 x x - rankOne 𝕜 y y‖
      = ‖rankOne 𝕜 (x - y) x + rankOne 𝕜 y (x - y)‖ := by rw [hdiff]
    _ ≤ ‖rankOne 𝕜 (x - y) x‖ + ‖rankOne 𝕜 y (x - y)‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ * ‖x‖ + ‖y‖ * ‖x - y‖ := add_le_add (norm_rankOne_le _ _) (norm_rankOne_le _ _)
    _ ≤ ‖x - y‖ * (‖y‖ + 1) + ‖y‖ * ‖x - y‖ := by gcongr
    _ = (2 * ‖y‖ + 1) * ‖x - y‖ := by ring
    _ < (2 * ‖y‖ + 1) * (ε / (2 * (2 * ‖y‖ + 1))) := by gcongr
    _ = ε / 2 := by
        have hp : (2 * ‖y‖ + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hp]
    _ < ε := half_lt_self hε

private noncomputable def unitaryConjProjHomeomorph {𝕜 H K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    (U : H ≃ₗᵢ[𝕜] K) :
    {P : H →L[𝕜] H // IsRankOneProjection P} ≃ₜ {Q : K →L[𝕜] K // IsRankOneProjection Q} where
  toFun P := ⟨unitaryConj U P.val, P.property.unitaryConj U⟩
  invFun Q := ⟨unitaryConj U.symm Q.val, Q.property.unitaryConj U.symm⟩
  left_inv P := Subtype.ext (symm_unitaryConj U P.val)
  right_inv Q := Subtype.ext (by simpa using symm_unitaryConj U.symm Q.val)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.comp (g := fun A : H →L[𝕜] H ↦ unitaryConj U A) ?_
      (continuous_subtypeVal (p := fun P : H →L[𝕜] H ↦ IsRankOneProjection P))
    refine Metric.continuous_iff.mpr fun P ε hε ↦ ⟨ε, hε, fun P' hP' ↦ ?_⟩
    rw [dist_eq_norm] at hP' ⊢
    rw [← unitaryConj_sub]
    have hle : ‖unitaryConj U (P' - P)‖ ≤ ‖P' - P‖ := by
      refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      rw [unitaryConj_apply, U.norm_map]
      exact (le_opNorm (P' - P) (U.symm y)).trans_eq (by rw [U.symm.norm_map])
    exact hle.trans_lt hP'
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.comp (g := fun B : K →L[𝕜] K ↦ unitaryConj U.symm B) ?_
      (continuous_subtypeVal (p := fun Q : K →L[𝕜] K ↦ IsRankOneProjection Q))
    refine Metric.continuous_iff.mpr fun Q ε hε ↦ ⟨ε, hε, fun Q' hQ' ↦ ?_⟩
    rw [dist_eq_norm] at hQ' ⊢
    rw [← unitaryConj_sub]
    have hle : ‖unitaryConj U.symm (Q' - Q)‖ ≤ ‖Q' - Q‖ := by
      refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      rw [unitaryConj_apply, U.symm.norm_map]
      exact (le_opNorm (Q' - Q) (U.symm.symm x)).trans_eq (by simp)
    exact hle.trans_lt hQ'

private noncomputable def isRankOneProjectionCPEucFun (d : ℕ) :
    TauCeti.ComplexProjectiveSpace d →
      {P : EuclideanSpace ℂ (Fin (d + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d + 1)) //
        IsRankOneProjection P} :=
  TauCeti.ComplexProjectiveSpace.lift d
    (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↦
      ⟨rankOne ℂ x.val x.val, isRankOneProjection_rankOne_self (by simp)⟩)
    (fun c x ↦ by
      refine Subtype.ext ?_
      have hc : ‖(c : ℂ)‖ = 1 := by simp
      have hx : ‖x.val‖ = 1 := by simp
      have hcx : ‖(c : ℂ) • x.val‖ = 1 := by rw [norm_smul, hc, hx, mul_one]
      exact ((rankOne_self_eq_rankOne_self_iff hx hcx).mpr ⟨(c : ℂ), hc, rfl⟩).symm)

private lemma isRankOneProjectionCPEucFun_mk (d : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) :
    (isRankOneProjectionCPEucFun d (TauCeti.ComplexProjectiveSpace.mk d x)).val =
      rankOne ℂ x.val x.val := by
  simp [isRankOneProjectionCPEucFun]

private noncomputable def isRankOneProjectionHomeoCPEuc (d : ℕ) :
    TauCeti.ComplexProjectiveSpace d ≃ₜ
      {P : EuclideanSpace ℂ (Fin (d + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (d + 1)) //
        IsRankOneProjection P} :=
  let E := EuclideanSpace ℂ (Fin (d + 1))
  let S := Metric.sphere (0 : E) 1
  let f : S → {P : E →L[ℂ] E // IsRankOneProjection P} := fun x ↦
    ⟨rankOne ℂ x.val x.val, isRankOneProjection_rankOne_self (by simp)⟩
  have hf_inv : ∀ (c : Metric.sphere (0 : ℂ) 1) (x : S), f (c • x) = f x := fun c x ↦ by
    refine Subtype.ext ?_
    have hc : ‖(c : ℂ)‖ = 1 := by simp
    have hx : ‖x.val‖ = 1 := by simp
    have hcx : ‖(c : ℂ) • x.val‖ = 1 := by rw [norm_smul, hc, hx, mul_one]
    exact ((rankOne_self_eq_rankOne_self_iff hx hcx).mpr ⟨(c : ℂ), hc, rfl⟩).symm
  have hf_cont : Continuous f :=
    (continuous_rankOne_self.comp continuous_subtypeVal).subtype_mk _
  have hF_cont : Continuous (isRankOneProjectionCPEucFun d) := by
    rw [continuous_iff_continuousAt]
    intro p
    induction p using TauCeti.ComplexProjectiveSpace.inductionOn with
    | h x => exact TauCeti.ComplexProjectiveSpace.continuousAt_lift d hf_inv hf_cont.continuousAt
  have hF_bij : Function.Bijective (isRankOneProjectionCPEucFun d) := by
    constructor
    · intro p q hpq
      induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h x =>
      induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h y =>
      simp only [isRankOneProjectionCPEucFun, TauCeti.ComplexProjectiveSpace.lift_mk] at hpq
      have hro : rankOne ℂ x.val x.val = rankOne ℂ y.val y.val := congrArg Subtype.val hpq
      have hx : ‖x.val‖ = 1 := by simp
      have hy : ‖y.val‖ = 1 := by simp
      obtain ⟨c, hc, hcy⟩ := (rankOne_self_eq_rankOne_self_iff hx hy).mp hro
      exact ((TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff d y x).mpr
        ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc⟩, Subtype.ext hcy.symm⟩).symm
    · rintro ⟨P, hP⟩
      rcases (isRankOneProjection_iff P).mp hP with ⟨x, hx, rfl⟩
      refine ⟨TauCeti.ComplexProjectiveSpace.mk d ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩, ?_⟩
      simp [isRankOneProjectionCPEucFun]
  hF_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (isRankOneProjectionCPEucFun d) hF_bij)

private lemma isRankOneProjectionHomeoCPEuc_apply_val (d : ℕ)
    (p : TauCeti.ComplexProjectiveSpace d) :
    (isRankOneProjectionHomeoCPEuc d p).val = (isRankOneProjectionCPEucFun d p).val := rfl

/-- For a complex Hilbert space `H` of dimension `d + 1`, the space of rank-one orthogonal
projections `{P : H →L[ℂ] H // IsRankOneProjection P}` is homeomorphic to complex projective
space `TauCeti.ComplexProjectiveSpace d`. -/
noncomputable def rankOneProjectionHomeomorphComplexProjectiveSpace
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (hdim : Module.finrank ℂ H = d + 1) :
    {P : H →L[ℂ] H // IsRankOneProjection P} ≃ₜ TauCeti.ComplexProjectiveSpace d :=
  have : FiniteDimensional ℂ H := .of_finrank_pos (by omega)
  let U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
    ((stdOrthonormalBasis ℂ H).reindex (finCongr hdim)).repr
  (unitaryConjProjHomeomorph U).trans (isRankOneProjectionHomeoCPEuc d).symm

/-- Explicit characterization of `rankOneProjectionHomeomorphComplexProjectiveSpace`: for every
unit vector `x : H`, it maps `rankOne ℂ x x` to `[U x]`, where `U` is the canonical
orthonormal-basis isometry `H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + 1))`. -/
theorem rankOneProjectionHomeomorphComplexProjectiveSpace_apply
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (hdim : Module.finrank ℂ H = d + 1) {x : H} (hx : ‖x‖ = 1) :
    have : FiniteDimensional ℂ H := .of_finrank_pos (by omega)
    let U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
      ((stdOrthonormalBasis ℂ H).reindex (finCongr hdim)).repr
    rankOneProjectionHomeomorphComplexProjectiveSpace H hdim
        ⟨rankOne ℂ x x, isRankOneProjection_rankOne_self hx⟩ =
      TauCeti.ComplexProjectiveSpace.mk d ⟨U x, mem_sphere_zero_iff_norm.mpr (by simp [hx])⟩ := by
  have : FiniteDimensional ℂ H := .of_finrank_pos (by omega)
  let U : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
    ((stdOrthonormalBasis ℂ H).reindex (finCongr hdim)).repr
  rw [rankOneProjectionHomeomorphComplexProjectiveSpace]
  dsimp only [Homeomorph.trans_apply]
  apply (isRankOneProjectionHomeoCPEuc d).symm_apply_eq.mpr
  refine Subtype.ext ?_
  rw [isRankOneProjectionHomeoCPEuc_apply_val, isRankOneProjectionCPEucFun_mk]
  change unitaryConj U (rankOne ℂ x x) = rankOne ℂ (U x) (U x)
  exact unitaryConj_rankOne U x x

/-- For any finite-dimensional complex Hilbert space `H`,
`{P : H →L[ℂ] H // IsRankOneProjection P}` is compact. -/
theorem compactSpace_isRankOneProjection (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] :
    CompactSpace {P : H →L[ℂ] H // IsRankOneProjection P} := by
  by_cases h0 : Module.finrank ℂ H = 0
  · have : Subsingleton H := Module.finrank_zero_iff.mp h0
    have : IsEmpty {P : H →L[ℂ] H // IsRankOneProjection P} :=
      ⟨fun ⟨P, hP⟩ ↦ by
        rcases (isRankOneProjection_iff P).mp hP with ⟨x, hx, _⟩
        exact ne_zero_of_norm_eq_one hx (Subsingleton.elim x 0)⟩
    exact Finite.compactSpace
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
    exact (rankOneProjectionHomeomorphComplexProjectiveSpace H hd).symm.compactSpace

/-- For any nontrivial finite-dimensional complex Hilbert space `H`,
`{P : H →L[ℂ] H // IsRankOneProjection P}` is path-connected. -/
theorem pathConnectedSpace_isRankOneProjection (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H] :
    PathConnectedSpace {P : H →L[ℂ] H // IsRankOneProjection P} := by
  have hpos : 0 < Module.finrank ℂ H := Module.finrank_pos
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  exact (rankOneProjectionHomeomorphComplexProjectiveSpace H hd).symm.pathConnectedSpace

end ProjectiveTopology

/-! ### Wigner's Theorem for Surjective Isometries Across All Dimensions -/

section WignerAllDims

private lemma norm_unitaryConj_op {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (W : A ≃ₗᵢ[ℂ] B) (T : A →L[ℂ] A) :
    ‖unitaryConj W T‖ = ‖T‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
    rw [unitaryConj_apply, W.norm_map]
    exact (le_opNorm T _).trans_eq (by rw [W.symm.norm_map]))
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      have := le_opNorm (unitaryConj W T) (W x)
      simpa [unitaryConj_apply, W.norm_map] using this)

private lemma isometry_unitaryConj_comp {H₁ H₂ K₁ K₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (U : H₂ ≃ₗᵢ[ℂ] H₁) (V : K₁ ≃ₗᵢ[ℂ] K₂)
    {Φ : {P : H₁ →L[ℂ] H₁ // IsRankOneProjection P} →
      {Q : K₁ →L[ℂ] K₁ // IsRankOneProjection Q}}
    (hisom : Isometry Φ) :
    Isometry (fun P : {P : H₂ →L[ℂ] H₂ // IsRankOneProjection P} ↦
      (⟨unitaryConj V (Φ ⟨unitaryConj U P.val, P.property.unitaryConj U⟩).val,
        (Φ ⟨unitaryConj U P.val, P.property.unitaryConj U⟩).property.unitaryConj V⟩ :
        {Q : K₂ →L[ℂ] K₂ // IsRankOneProjection Q})) := by
  rw [isometry_iff_dist_eq]
  intro P Q
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    ← unitaryConj_sub, norm_unitaryConj_op]
  have hd := hisom.dist_eq ⟨unitaryConj U P.val, P.property.unitaryConj U⟩
    ⟨unitaryConj U Q.val, Q.property.unitaryConj U⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    ← unitaryConj_sub, norm_unitaryConj_op] at hd
  exact hd

private lemma norm_inner_eq_of_rankOne_isometry {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Φ : {P : H →L[ℂ] H // IsRankOneProjection P} →
      {Q : K →L[ℂ] K // IsRankOneProjection Q}}
    (hisom : Isometry Φ) {v w : H} {v' w' : K} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hv' : ‖v'‖ = 1) (hw' : ‖w'‖ = 1)
    (hPv : (Φ ⟨rankOne ℂ v v, isRankOneProjection_rankOne_self hv⟩).val = rankOne ℂ v' v')
    (hPw : (Φ ⟨rankOne ℂ w w, isRankOneProjection_rankOne_self hw⟩).val = rankOne ℂ w' w') :
    ‖⟪v', w'⟫_ℂ‖ = ‖⟪v, w⟫_ℂ‖ := by
  have hd : ‖(Φ ⟨rankOne ℂ v v, isRankOneProjection_rankOne_self hv⟩).val -
      (Φ ⟨rankOne ℂ w w, isRankOneProjection_rankOne_self hw⟩).val‖ =
      ‖rankOne ℂ v v - rankOne ℂ w w‖ := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hisom.dist_eq
      ⟨rankOne ℂ v v, isRankOneProjection_rankOne_self hv⟩
      ⟨rankOne ℂ w w, isRankOneProjection_rankOne_self hw⟩
  rw [hPv, hPw, norm_rankOne_sub_rankOne hv' hw', norm_rankOne_sub_rankOne hv hw] at hd
  have hsq := congrArg (· ^ 2) hd
  have hcs1 : 0 ≤ 1 - ‖⟪v', w'⟫_ℂ‖ ^ 2 := by
    have : ‖⟪v', w'⟫_ℂ‖ ≤ 1 := by simpa [hv', hw'] using norm_inner_le_norm v' w'
    nlinarith [norm_nonneg ⟪v', w'⟫_ℂ]
  have hcs2 : 0 ≤ 1 - ‖⟪v, w⟫_ℂ‖ ^ 2 := by
    have : ‖⟪v, w⟫_ℂ‖ ≤ 1 := by simpa [hv, hw] using norm_inner_le_norm v w
    nlinarith [norm_nonneg ⟪v, w⟫_ℂ]
  rw [Real.sq_sqrt hcs1, Real.sq_sqrt hcs2] at hsq
  nlinarith [norm_nonneg ⟪v', w'⟫_ℂ, norm_nonneg ⟪v, w⟫_ℂ]

private lemma norm_euclideanSingle_one (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
  rw [PiLp.norm_single, norm_one]

private lemma inner_euclideanSingle_zero_one :
    ⟪(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
      (EuclideanSpace.single 1 (1 : ℂ) : EuclideanSpace ℂ (Fin 2))⟫_ℂ = 0 := by
  simpa using (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2
    (by decide : (0 : Fin 2) ≠ 1)

private lemma fin2_coord_norm_sq (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma fin2_inner_eq (x y : EuclideanSpace ℂ (Fin 2)) :
    ⟪x, y⟫_ℂ = conj (x.ofLp 0) * y.ofLp 0 + conj (x.ofLp 1) * y.ofLp 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private noncomputable def fin2InvRt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private lemma fin2InvRt2_ne_zero : fin2InvRt2 ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))

private lemma fin2InvRt2_norm_sq : ‖fin2InvRt2‖ ^ 2 = (1 / 2 : ℝ) := by
  rw [fin2InvRt2, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt (by norm_num), one_div]

private lemma conj_fin2InvRt2_mul_self : conj fin2InvRt2 * fin2InvRt2 = ((1 / 2 : ℝ) : ℂ) := by
  have hr : conj fin2InvRt2 = fin2InvRt2 := Complex.conj_ofReal _
  rw [hr, ← sq]
  dsimp only [fin2InvRt2]
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num), one_div]

private noncomputable def fin2VecT (z : Circle) : EuclideanSpace ℂ (Fin 2) :=
  fin2InvRt2 • EuclideanSpace.single 0 1 + ((z : ℂ) * fin2InvRt2) • EuclideanSpace.single 1 1

private lemma fin2VecT_ofLp_zero (z : Circle) : (fin2VecT z).ofLp 0 = fin2InvRt2 := by
  simp [fin2VecT, PiLp.add_apply, PiLp.smul_apply]

private lemma fin2VecT_ofLp_one (z : Circle) :
    (fin2VecT z).ofLp 1 = (z : ℂ) * fin2InvRt2 := by
  simp [fin2VecT, PiLp.add_apply, PiLp.smul_apply]

private lemma norm_fin2VecT (z : Circle) : ‖fin2VecT z‖ = 1 := by
  have hsq : ‖fin2VecT z‖ ^ 2 = 1 := by
    rw [fin2_coord_norm_sq, fin2VecT_ofLp_zero, fin2VecT_ofLp_one, norm_mul, Circle.norm_coe,
      one_mul, fin2InvRt2_norm_sq]
    norm_num
  nlinarith [norm_nonneg (fin2VecT z)]

private lemma norm_inner_fin2VecT_vecT_sq (a b : Circle) :
    ‖⟪fin2VecT a, fin2VecT b⟫_ℂ‖ ^ 2 = (1 + ((a : ℂ) * conj (b : ℂ)).re) / 2 := by
  have hin : ⟪fin2VecT a, fin2VecT b⟫_ℂ =
      ((1 / 2 : ℝ) : ℂ) * (1 + conj (a : ℂ) * (b : ℂ)) := by
    rw [fin2_inner_eq, fin2VecT_ofLp_zero, fin2VecT_ofLp_zero, fin2VecT_ofLp_one,
      fin2VecT_ofLp_one]
    calc conj fin2InvRt2 * fin2InvRt2 +
          conj ((a : ℂ) * fin2InvRt2) * ((b : ℂ) * fin2InvRt2)
        = (conj fin2InvRt2 * fin2InvRt2) * (1 + conj (a : ℂ) * (b : ℂ)) := by
          simp [map_mul]; ring
      _ = ((1 / 2 : ℝ) : ℂ) * (1 + conj (a : ℂ) * (b : ℂ)) := by rw [conj_fin2InvRt2_mul_self]
  rw [hin, norm_mul, mul_pow]
  have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
  have hcplx : ‖1 + conj (a : ℂ) * (b : ℂ)‖ ^ 2 = 2 + 2 * ((a : ℂ) * conj (b : ℂ)).re := by
    have haa : (a : ℂ) * conj (a : ℂ) = 1 := by simp [mul_conj_eq_norm_sq, Circle.norm_coe]
    have hbb : (b : ℂ) * conj (b : ℂ) = 1 := by simp [mul_conj_eq_norm_sq, Circle.norm_coe]
    have hmc : ‖1 + conj (a : ℂ) * (b : ℂ)‖ ^ 2 =
        ((1 + conj (a : ℂ) * (b : ℂ)) * conj (1 + conj (a : ℂ) * (b : ℂ))).re := by
      have h := congrArg RCLike.re (mul_conj_eq_norm_sq (1 + conj (a : ℂ) * (b : ℂ)))
      rw [RCLike.ofReal_re] at h
      exact h.symm
    calc ‖1 + conj (a : ℂ) * (b : ℂ)‖ ^ 2
        = ((1 + conj (a : ℂ) * (b : ℂ)) * conj (1 + conj (a : ℂ) * (b : ℂ))).re := hmc
      _ = (1 + (a : ℂ) * conj (b : ℂ) + conj ((a : ℂ) * conj (b : ℂ)) +
            ((a : ℂ) * conj (a : ℂ)) * ((b : ℂ) * conj (b : ℂ))).re := by
          congr 1; simp [map_add, map_mul]; ring
      _ = 2 + 2 * ((a : ℂ) * conj (b : ℂ)).re := by
          rw [haa, hbb, mul_one]; simp [Complex.add_re, Complex.conj_re]; ring
  rw [hhalf, hcplx]; ring

private lemma norm_inner_vec_fin2VecT_sq (x : EuclideanSpace ℂ (Fin 2)) (ζ : Circle) :
    ‖⟪x, fin2VecT ζ⟫_ℂ‖ ^ 2 = (1 / 2 : ℝ) * (‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 +
      2 * (conj (x.ofLp 0) * x.ofLp 1 * conj (ζ : ℂ)).re) := by
  have hin : ⟪x, fin2VecT ζ⟫_ℂ = fin2InvRt2 * (conj (x.ofLp 0) + conj (x.ofLp 1) * (ζ : ℂ)) := by
    rw [fin2_inner_eq, fin2VecT_ofLp_zero, fin2VecT_ofLp_one]; ring
  rw [hin, norm_mul, mul_pow, fin2InvRt2_norm_sq]
  have hre_sq : ‖conj (x.ofLp 0) + conj (x.ofLp 1) * (ζ : ℂ)‖ ^ 2 =
      ((conj (x.ofLp 0) + conj (x.ofLp 1) * (ζ : ℂ)) *
        conj (conj (x.ofLp 0) + conj (x.ofLp 1) * (ζ : ℂ))).re := by
    have h := congrArg RCLike.re
      (mul_conj_eq_norm_sq (conj (x.ofLp 0) + conj (x.ofLp 1) * (ζ : ℂ)))
    rw [RCLike.ofReal_re] at h
    exact h.symm
  have hζ : (ζ : ℂ) * conj (ζ : ℂ) = 1 := by simp [mul_conj_eq_norm_sq, Circle.norm_coe]
  have hexp : (conj (x.ofLp 0) + conj (x.ofLp 1) * (ζ : ℂ)) *
      conj (conj (x.ofLp 0) + conj (x.ofLp 1) * (ζ : ℂ)) =
      conj (x.ofLp 0) * x.ofLp 0 +
        (conj (x.ofLp 1) * x.ofLp 1) * ((ζ : ℂ) * conj (ζ : ℂ)) +
        (conj (x.ofLp 0) * x.ofLp 1 * conj (ζ : ℂ) +
          conj (conj (x.ofLp 0) * x.ofLp 1 * conj (ζ : ℂ))) := by
    simp [map_add, map_mul]; ring
  have hc0 : (x.ofLp 0 * conj (x.ofLp 0)).re = ‖x.ofLp 0‖ ^ 2 := by
    have h := congrArg RCLike.re (mul_conj_eq_norm_sq (x.ofLp 0))
    rwa [RCLike.ofReal_re] at h
  have hc1 : (x.ofLp 1 * conj (x.ofLp 1)).re = ‖x.ofLp 1‖ ^ 2 := by
    have h := congrArg RCLike.re (mul_conj_eq_norm_sq (x.ofLp 1))
    rwa [RCLike.ofReal_re] at h
  rw [hre_sq, hexp, hζ, mul_one, mul_comm (conj (x.ofLp 0)) (x.ofLp 0),
    mul_comm (conj (x.ofLp 1)) (x.ofLp 1)]
  simp only [Complex.add_re, Complex.conj_re, hc0, hc1]
  ring

private noncomputable def fin2DiagUnitary (μ : Circle) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i ↦ (![1, (μ : ℂ)] : Fin 2 → ℂ) i * x.ofLp i)
  invFun x := WithLp.toLp 2 (fun i ↦ (![1, (μ⁻¹ : ℂ)] : Fin 2 → ℂ) i * x.ofLp i)
  map_add' x y := by ext i; simp only [PiLp.add_apply]; ring
  map_smul' c x := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ (![1, (μ : ℂ)] : Fin 2 → ℂ) i * x.ofLp i)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [fin2_coord_norm_sq, fin2_coord_norm_sq]
      simp [Circle.norm_coe]
    change ‖WithLp.toLp 2 (fun i ↦ (![1, (μ : ℂ)] : Fin 2 → ℂ) i * x.ofLp i)‖ = ‖x‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ (![1, (μ : ℂ)] : Fin 2 → ℂ) i * x.ofLp i)),
      norm_nonneg x]

private lemma fin2DiagUnitary_vecT (μ z : Circle) :
    fin2DiagUnitary μ (fin2VecT z) = fin2VecT (μ * z) := by
  ext i; fin_cases i
  · change (![1, (μ : ℂ)] : Fin 2 → ℂ) 0 * (fin2VecT z).ofLp 0 = (fin2VecT (μ * z)).ofLp 0
    rw [fin2VecT_ofLp_zero, fin2VecT_ofLp_zero]; simp
  · change (![1, (μ : ℂ)] : Fin 2 → ℂ) 1 * (fin2VecT z).ofLp 1 = (fin2VecT (μ * z)).ofLp 1
    rw [fin2VecT_ofLp_one, fin2VecT_ofLp_one]; simp [Circle.coe_mul, mul_assoc]

private lemma fin2DiagUnitary_single_zero (μ : Circle) :
    fin2DiagUnitary μ (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [fin2DiagUnitary]

private lemma fin2DiagUnitary_single_one (μ : Circle) :
    fin2DiagUnitary μ (EuclideanSpace.single 1 1) = (μ : ℂ) • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [fin2DiagUnitary, PiLp.smul_apply]

private def fin2Conj : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  invFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  map_add' x y := by ext i; simp [PiLp.add_apply]
  map_smul' c x := by ext i; simp [PiLp.smul_apply, smul_eq_mul]
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [fin2_coord_norm_sq, fin2_coord_norm_sq]; simp
    change ‖WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))‖ = ‖x‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))), norm_nonneg x]

private lemma fin2_circle_isom_cases (g' : Circle → Circle) (hg1 : g' 1 = 1)
    (hg_re : ∀ z₁ z₂ : Circle, ((g' z₁ : ℂ) * conj (g' z₂ : ℂ)).re =
      ((z₁ : ℂ) * conj (z₂ : ℂ)).re) :
    (∀ z : Circle, g' z = z) ∨ (∀ z : Circle, g' z = z⁻¹) := by
  let ci : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hci_re : (g' ci : ℂ).re = 0 := by simpa [hg1, ci] using hg_re ci 1
  have hci_im_sq : (g' ci : ℂ).im ^ 2 = 1 := by
    have hsq : ‖(g' ci : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply, hci_re, zero_mul, zero_add, ← sq] at hsq
    exact hsq
  have hre : ∀ z : Circle, (g' z : ℂ).re = (z : ℂ).re := fun z ↦ by
    simpa [hg1] using hg_re z 1
  have him_eq : ∀ z : Circle, (g' z : ℂ).im * (g' ci : ℂ).im = (z : ℂ).im := fun z ↦ by
    have h := hg_re z ci
    have hleft : ((g' z : ℂ) * conj (g' ci : ℂ)).re = (g' z : ℂ).im * (g' ci : ℂ).im := by
      simp [Complex.mul_re, hci_re]
    have hright : ((z : ℂ) * conj (ci : ℂ)).re = (z : ℂ).im := by simp [ci, Complex.mul_re]
    rw [hleft, hright] at h
    exact h
  rcases sq_eq_one_iff.mp hci_im_sq with hi_pos | hi_neg
  · left; intro z; apply Subtype.ext; apply Complex.ext (hre z)
    simpa [hi_pos] using him_eq z
  · right; intro z; apply Subtype.ext; apply Complex.ext
    · rw [Circle.coe_inv_eq_conj, Complex.conj_re]; exact hre z
    · rw [Circle.coe_inv_eq_conj, Complex.conj_im]
      have := him_eq z
      rw [hi_neg] at this
      linarith

private lemma fin2_match_rankOne_vecT (Tfun : ℂ → ℂ) (hT : ∀ c : ℂ, ‖Tfun c‖ = ‖c‖)
    (hT_conj : ∀ c : ℂ, Tfun (conj c) = conj (Tfun c))
    (hT_mul : ∀ c d : ℂ, Tfun (c * d) = Tfun c * Tfun d)
    (hT_re : ∀ c : ℂ, (Tfun c).re = c.re)
    (g'_eq : Circle → Circle) (hg_T : ∀ z : Circle, (g'_eq z : ℂ) = Tfun z)
    {v b : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) (hb : ‖b‖ = 1)
    (hb0 : ‖b.ofLp 0‖ = ‖v.ofLp 0‖) (hb1 : ‖b.ofLp 1‖ = ‖v.ofLp 1‖)
    (hbz : ∀ z : Circle, ‖⟪b, fin2VecT (g'_eq z)⟫_ℂ‖ = ‖⟪v, fin2VecT z⟫_ℂ‖) :
    rankOne ℂ b b = rankOne ℂ (WithLp.toLp 2 (fun i ↦ Tfun (v.ofLp i)))
      (WithLp.toLp 2 (fun i ↦ Tfun (v.ofLp i))) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := norm_euclideanSingle_one 0
  have he₁ : ‖e₁‖ = 1 := norm_euclideanSingle_one 1
  let Mv : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun i ↦ Tfun (v.ofLp i))
  have hMv : ‖Mv‖ = 1 := by
    have hsq : ‖Mv‖ ^ 2 = 1 := by
      rw [fin2_coord_norm_sq]
      change ‖Tfun (v.ofLp 0)‖ ^ 2 + ‖Tfun (v.ofLp 1)‖ ^ 2 = 1
      rw [hT, hT, ← fin2_coord_norm_sq, hv, one_pow]
    nlinarith [norm_nonneg Mv]
  by_cases hv0 : v.ofLp 0 = 0
  · have hb0' : b.ofLp 0 = 0 := norm_eq_zero.mp (by rw [hb0, hv0, norm_zero])
    have hT0 : Tfun (v.ofLp 0) = 0 := norm_eq_zero.mp (by rw [hT, hv0, norm_zero])
    have hMv0 : Mv.ofLp 0 = 0 := by simp [Mv, hT0]
    have hb1_norm : ‖b.ofLp 1‖ = 1 := by
      have hsq := fin2_coord_norm_sq b
      rw [hb, hb0', norm_zero, zero_pow two_ne_zero, zero_add, one_pow] at hsq
      nlinarith [norm_nonneg (b.ofLp 1)]
    have hMv1_norm : ‖Mv.ofLp 1‖ = 1 := by
      have hsq := fin2_coord_norm_sq Mv
      rw [hMv, hMv0, norm_zero, zero_pow two_ne_zero, zero_add, one_pow] at hsq
      nlinarith [norm_nonneg (Mv.ofLp 1)]
    have hb_eq : b = b.ofLp 1 • e₁ := by
      ext i; fin_cases i <;> simp [hb0', e₁, PiLp.smul_apply]
    have hMv_eq : Mv = Mv.ofLp 1 • e₁ := by
      ext i; fin_cases i <;> simp [hMv0, e₁, PiLp.smul_apply]
    exact ((rankOne_self_eq_rankOne_self_iff he₁ hb).mpr ⟨b.ofLp 1, hb1_norm, hb_eq⟩).symm.trans
      ((rankOne_self_eq_rankOne_self_iff he₁ hMv).mpr ⟨Mv.ofLp 1, hMv1_norm, hMv_eq⟩)
  · by_cases hv1 : v.ofLp 1 = 0
    · have hb1' : b.ofLp 1 = 0 := norm_eq_zero.mp (by rw [hb1, hv1, norm_zero])
      have hT1 : Tfun (v.ofLp 1) = 0 := norm_eq_zero.mp (by rw [hT, hv1, norm_zero])
      have hMv1 : Mv.ofLp 1 = 0 := by simp [Mv, hT1]
      have hb0_norm : ‖b.ofLp 0‖ = 1 := by
        have hsq := fin2_coord_norm_sq b
        rw [hb, hb1', norm_zero, zero_pow two_ne_zero, add_zero, one_pow] at hsq
        nlinarith [norm_nonneg (b.ofLp 0)]
      have hMv0_norm : ‖Mv.ofLp 0‖ = 1 := by
        have hsq := fin2_coord_norm_sq Mv
        rw [hMv, hMv1, norm_zero, zero_pow two_ne_zero, add_zero, one_pow] at hsq
        nlinarith [norm_nonneg (Mv.ofLp 0)]
      have hb_eq : b = b.ofLp 0 • e₀ := by
        ext i; fin_cases i <;> simp [hb1', e₀, PiLp.smul_apply]
      have hMv_eq : Mv = Mv.ofLp 0 • e₀ := by
        ext i; fin_cases i <;> simp [hMv1, e₀, PiLp.smul_apply]
      exact ((rankOne_self_eq_rankOne_self_iff he₀ hb).mpr ⟨b.ofLp 0, hb0_norm, hb_eq⟩).symm.trans
        ((rankOne_self_eq_rankOne_self_iff he₀ hMv).mpr ⟨Mv.ofLp 0, hMv0_norm, hMv_eq⟩)
    · have hb0_ne : b.ofLp 0 ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hb0]; exact norm_ne_zero_iff.mpr hv0)
      have hb1_ne : b.ofLp 1 ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hb1]; exact norm_ne_zero_iff.mpr hv1)
      have hv0n : (‖v.ofLp 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0)
      have hv1n : (‖v.ofLp 1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv1)
      let u₀ : ℂ := v.ofLp 0 / (‖v.ofLp 0‖ : ℂ)
      let u₁ : ℂ := v.ofLp 1 / (‖v.ofLp 1‖ : ℂ)
      let w₀ : ℂ := b.ofLp 0 / (‖b.ofLp 0‖ : ℂ)
      let w₁ : ℂ := b.ofLp 1 / (‖b.ofLp 1‖ : ℂ)
      have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_ne_zero_iff.mpr hv0]
      have hu₁ : ‖u₁‖ = 1 := by simp [u₁, norm_ne_zero_iff.mpr hv1]
      have hw₀ : ‖w₀‖ = 1 := by simp [w₀, norm_ne_zero_iff.mpr hb0_ne]
      have hw₁ : ‖w₁‖ = 1 := by simp [w₁, norm_ne_zero_iff.mpr hb1_ne]
      have hv0_eq : v.ofLp 0 = (‖v.ofLp 0‖ : ℂ) * u₀ := by
        dsimp only [u₀]; exact (mul_div_cancel₀ _ hv0n).symm
      have hv1_eq : v.ofLp 1 = (‖v.ofLp 1‖ : ℂ) * u₁ := by
        dsimp only [u₁]; exact (mul_div_cancel₀ _ hv1n).symm
      have hb0_eq : b.ofLp 0 = (‖v.ofLp 0‖ : ℂ) * w₀ := by
        dsimp only [w₀]; rw [hb0]; exact (mul_div_cancel₀ _ hv0n).symm
      have hb1_eq : b.ofLp 1 = (‖v.ofLp 1‖ : ℂ) * w₁ := by
        dsimp only [w₁]; rw [hb1]; exact (mul_div_cancel₀ _ hv1n).symm
      let z : Circle := ⟨u₁ / u₀, mem_sphere_zero_iff_norm.mpr (by simp [hu₀, hu₁])⟩
      have hsq := congrArg (· ^ 2) (hbz z)
      rw [norm_inner_vec_fin2VecT_sq b (g'_eq z), norm_inner_vec_fin2VecT_sq v z, hb0, hb1] at hsq
      have hre_eq : (conj (b.ofLp 0) * b.ofLp 1 * conj (g'_eq z : ℂ)).re =
          (conj (v.ofLp 0) * v.ofLp 1 * conj (z : ℂ)).re := by linarith
      have hu₀_conj : conj u₀ = u₀⁻¹ := by
        have h := mul_conj_eq_norm_sq u₀
        rw [hu₀, one_pow, RCLike.ofReal_one] at h
        exact eq_inv_of_mul_eq_one_right h
      have h_rhs : conj (v.ofLp 0) * v.ofLp 1 * conj (z : ℂ) =
          ((‖v.ofLp 0‖ * ‖v.ofLp 1‖ : ℝ) : ℂ) := by
        have hz_val : conj (z : ℂ) = conj u₁ * u₀ := by
          simp only [z, map_div₀]; rw [hu₀_conj, div_inv_eq_mul]
        conv_lhs => rw [hv0_eq, hv1_eq, hz_val, map_mul, Complex.conj_ofReal]
        have hu₁_sq : u₁ * conj u₁ = 1 := by simp [mul_conj_eq_norm_sq, hu₁]
        have hu₀_sq : conj u₀ * u₀ = 1 := by rw [mul_comm]; simp [mul_conj_eq_norm_sq, hu₀]
        calc ((‖v.ofLp 0‖ : ℂ) * conj u₀) * ((‖v.ofLp 1‖ : ℂ) * u₁) * (conj u₁ * u₀)
            = (‖v.ofLp 0‖ * ‖v.ofLp 1‖ : ℝ) * ((conj u₀ * u₀) * (u₁ * conj u₁)) := by
              push_cast; ring
          _ = ((‖v.ofLp 0‖ * ‖v.ofLp 1‖ : ℝ) : ℂ) := by rw [hu₀_sq, hu₁_sq, mul_one, mul_one]
      have h_lhs_eq : conj (b.ofLp 0) * b.ofLp 1 * conj (g'_eq z : ℂ) =
          ((‖v.ofLp 0‖ * ‖v.ofLp 1‖ : ℝ) : ℂ) * (conj w₀ * w₁ * conj (g'_eq z : ℂ)) := by
        conv_lhs => rw [hb0_eq, hb1_eq, map_mul, Complex.conj_ofReal]
        push_cast; ring
      let ω : ℂ := conj w₀ * w₁ * conj (g'_eq z : ℂ)
      have hω_norm : ‖ω‖ = 1 := by simp [ω, hw₀, hw₁, Circle.norm_coe]
      have hω_re : ω.re = 1 := by
        rw [h_lhs_eq, h_rhs, Complex.ofReal_re] at hre_eq
        have hpos : 0 < ‖v.ofLp 0‖ * ‖v.ofLp 1‖ :=
          mul_pos (norm_pos_iff.mpr hv0) (norm_pos_iff.mpr hv1)
        have hre_mul : (((‖v.ofLp 0‖ * ‖v.ofLp 1‖ : ℝ) : ℂ) * ω).re =
            (‖v.ofLp 0‖ * ‖v.ofLp 1‖) * ω.re := by simp
        rw [hre_mul] at hre_eq
        nlinarith
      have hω1 : ω = 1 := by
        apply Complex.ext hω_re
        have hsq_ω : ‖ω‖ ^ 2 = 1 := by rw [hω_norm, one_pow]
        rw [Complex.sq_norm, Complex.normSq_apply, hω_re, one_mul, ← sq] at hsq_ω
        have him : ω.im = 0 := by nlinarith
        exact him.trans Complex.one_im.symm
      have hw_rel : w₁ = w₀ * (g'_eq z : ℂ) := by
        have hg_conj : (g'_eq z : ℂ) * conj (g'_eq z : ℂ) = 1 := by
          simp [mul_conj_eq_norm_sq, Circle.norm_coe]
        have hw₀_sq : w₀ * conj w₀ = 1 := by simp [mul_conj_eq_norm_sq, hw₀]
        calc w₁ = (w₀ * conj w₀) * w₁ * ((g'_eq z : ℂ) * conj (g'_eq z : ℂ)) := by
              rw [hw₀_sq, hg_conj, one_mul, mul_one]
          _ = w₀ * (g'_eq z : ℂ) * ω := by simp [ω]; ring
          _ = w₀ * (g'_eq z : ℂ) := by rw [hω1, mul_one]
      have hT_z : (g'_eq z : ℂ) =
          Tfun (v.ofLp 1) * conj (Tfun (v.ofLp 0)) / ((‖v.ofLp 0‖ : ℂ) * (‖v.ofLp 1‖ : ℂ)) := by
        rw [hg_T z]
        have hz_c : (z : ℂ) = (v.ofLp 1 * conj (v.ofLp 0)) /
            ((‖v.ofLp 0‖ : ℂ) * (‖v.ofLp 1‖ : ℂ)) := by
          have : conj (v.ofLp 0) = (‖v.ofLp 0‖ : ℂ) * conj u₀ := by
            conv_lhs => rw [hv0_eq]
            simp [map_mul]
          rw [this]
          calc (v.ofLp 1 / (‖v.ofLp 1‖ : ℂ)) / (v.ofLp 0 / (‖v.ofLp 0‖ : ℂ))
              = (v.ofLp 1 / (‖v.ofLp 1‖ : ℂ)) * u₀⁻¹ := by
                simp [u₀, mul_comm, div_eq_mul_inv]
            _ = (v.ofLp 1 / (‖v.ofLp 1‖ : ℂ)) * conj u₀ := by rw [hu₀_conj]
            _ = (v.ofLp 1 * ((‖v.ofLp 0‖ : ℂ) * conj u₀)) /
                  ((‖v.ofLp 0‖ : ℂ) * (‖v.ofLp 1‖ : ℂ)) := by field_simp [hv0n, hv1n]
        have hT_real : ∀ r : ℝ, Tfun (r : ℂ) = (r : ℂ) := fun r ↦ by
          apply Complex.ext (by simpa using hT_re r)
          have hsq : (Tfun (r : ℂ)).re ^ 2 + (Tfun (r : ℂ)).im ^ 2 = r ^ 2 := by
            have h1 := congrArg (· ^ 2) (hT r)
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
              Complex.normSq_apply] at h1
            linarith
          rw [hT_re r, Complex.ofReal_re] at hsq
          have him : (Tfun (r : ℂ)).im = 0 := by nlinarith
          exact him.trans (Complex.ofReal_im r).symm
        have hprod : (z : ℂ) * (((‖v.ofLp 0‖ * ‖v.ofLp 1‖ : ℝ) : ℂ)) =
            v.ofLp 1 * conj (v.ofLp 0) := by
          rw [hz_c, Complex.ofReal_mul, div_mul_cancel₀ _ (mul_ne_zero hv0n hv1n)]
        have hTp := congrArg Tfun hprod
        rw [hT_mul, hT_real, hT_mul, hT_conj, Complex.ofReal_mul] at hTp
        exact eq_div_of_mul_eq (mul_ne_zero hv0n hv1n) hTp
      have hT0_ne : Tfun (v.ofLp 0) ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [hT]; exact norm_ne_zero_iff.mpr hv0)
      let μ0 : ℂ := w₀ * ((‖v.ofLp 0‖ : ℂ) / Tfun (v.ofLp 0))
      have hμ0_norm : ‖μ0‖ = 1 := by simp [μ0, hw₀, hT, norm_ne_zero_iff.mpr hv0]
      have hb_eq_Mv : b = μ0 • Mv := by
        ext i; fin_cases i
        · simp only [Mv, μ0, PiLp.smul_apply, smul_eq_mul]
          calc b.ofLp 0 = (‖v.ofLp 0‖ : ℂ) * w₀ := hb0_eq
            _ = w₀ * ((‖v.ofLp 0‖ : ℂ) / Tfun (v.ofLp 0)) * Tfun (v.ofLp 0) := by
                rw [mul_assoc, div_mul_cancel₀ _ hT0_ne, mul_comm]
        · simp only [Mv, μ0, PiLp.smul_apply, smul_eq_mul]
          have hT0_conj : Tfun (v.ofLp 0) * conj (Tfun (v.ofLp 0)) =
              ((‖v.ofLp 0‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_conj_eq_norm_sq, hT]; rfl
          calc b.ofLp 1 = (‖v.ofLp 1‖ : ℂ) * w₁ := hb1_eq
            _ = (‖v.ofLp 1‖ : ℂ) * (w₀ * (g'_eq z : ℂ)) := by rw [hw_rel]
            _ = (‖v.ofLp 1‖ : ℂ) * (w₀ * (Tfun (v.ofLp 1) * conj (Tfun (v.ofLp 0)) /
                  ((‖v.ofLp 0‖ : ℂ) * (‖v.ofLp 1‖ : ℂ)))) := by rw [hT_z]
            _ = w₀ * ((‖v.ofLp 0‖ : ℂ) / Tfun (v.ofLp 0)) * Tfun (v.ofLp 1) := by
                field_simp [hv0n, hv1n, hT0_ne]
                calc w₀ * Tfun (v.ofLp 1) * conj (Tfun (v.ofLp 0)) * Tfun (v.ofLp 0)
                    = w₀ * Tfun (v.ofLp 1) * (Tfun (v.ofLp 0) * conj (Tfun (v.ofLp 0))) := by ring
                  _ = w₀ * Tfun (v.ofLp 1) * ((‖v.ofLp 0‖ ^ 2 : ℝ) : ℂ) := by rw [hT0_conj]
                  _ = w₀ * Tfun (v.ofLp 1) * (‖v.ofLp 0‖ : ℂ) ^ 2 := by rw [Complex.ofReal_pow]
      exact ((rankOne_self_eq_rankOne_self_iff hMv hb).mpr ⟨μ0, hμ0_norm, hb_eq_Mv⟩).symm

private lemma exists_unitary_or_antiunitary_dim_two_std
    (Φ : {P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) // IsRankOneProjection P} →
      {Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) // IsRankOneProjection Q})
    (hisom : Isometry Φ)
    (h0 : (Φ ⟨rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1),
      isRankOneProjection_rankOne_self (norm_euclideanSingle_one 0)⟩).val =
        rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
    (h1 : (Φ ⟨rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1),
      isRankOneProjection_rankOne_self (norm_euclideanSingle_one 1)⟩).val =
        rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)) :
    (∃ U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2),
      ∀ P, (Φ P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        unitaryConj U (P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∨
    (∃ U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2),
      ∀ P, (Φ P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
        antiunitaryConj U (P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := norm_euclideanSingle_one 0
  have he₁ : ‖e₁‖ = 1 := norm_euclideanSingle_one 1
  have hex_g : ∀ z : Circle, ∃ w : Circle,
      (Φ ⟨rankOne ℂ (fin2VecT z) (fin2VecT z),
        isRankOneProjection_rankOne_self (norm_fin2VecT z)⟩).val =
        rankOne ℂ (fin2VecT w) (fin2VecT w) := fun z ↦ by
    have hP := (Φ ⟨rankOne ℂ (fin2VecT z) (fin2VecT z),
      isRankOneProjection_rankOne_self (norm_fin2VecT z)⟩).property
    rcases (isRankOneProjection_iff _).mp hP with ⟨y, hy, hΦz⟩
    have hn0 := norm_inner_eq_of_rankOne_isometry hisom (norm_fin2VecT z) he₀ hy he₀ hΦz h0
    have hn1 := norm_inner_eq_of_rankOne_isometry hisom (norm_fin2VecT z) he₁ hy he₁ hΦz h1
    have hy0_norm : ‖y.ofLp 0‖ = ‖fin2InvRt2‖ := by
      rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right] at hn0
      simpa [fin2VecT_ofLp_zero] using hn0
    have hy1_norm : ‖y.ofLp 1‖ = ‖fin2InvRt2‖ := by
      rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right] at hn1
      have hz1 : ‖(z : ℂ) * fin2InvRt2‖ = ‖fin2InvRt2‖ := by
        rw [norm_mul, Circle.norm_coe, one_mul]
      simpa [fin2VecT_ofLp_one, hz1] using hn1
    have hy0_ne : y.ofLp 0 ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hy0_norm]; exact norm_ne_zero_iff.mpr fin2InvRt2_ne_zero)
    let c₀ : ℂ := fin2InvRt2 / y.ofLp 0
    have hc₀ : ‖c₀‖ = 1 := by simp [c₀, hy0_norm, norm_ne_zero_iff.mpr fin2InvRt2_ne_zero]
    let y' : E := c₀ • y
    have hy' : ‖y'‖ = 1 := by rw [norm_smul, hc₀, hy, mul_one]
    have hy'0 : y'.ofLp 0 = fin2InvRt2 := by
      simp [y', c₀, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hy0_ne]
    have hy'1_norm : ‖y'.ofLp 1 / fin2InvRt2‖ = 1 := by
      simp [y', PiLp.smul_apply, smul_eq_mul, hy1_norm, hc₀,
        norm_ne_zero_iff.mpr fin2InvRt2_ne_zero]
    let w : Circle := ⟨y'.ofLp 1 / fin2InvRt2, mem_sphere_zero_iff_norm.mpr hy'1_norm⟩
    have hy'_eq : y' = fin2VecT w := by
      ext i; fin_cases i
      · exact hy'0.trans (fin2VecT_ofLp_zero w).symm
      · change y'.ofLp 1 = (fin2VecT w).ofLp 1
        rw [fin2VecT_ofLp_one]; simp [w, div_mul_cancel₀ _ fin2InvRt2_ne_zero]
    refine ⟨w, hΦz.trans ?_⟩
    exact ((rankOne_self_eq_rankOne_self_iff hy hy').mpr ⟨c₀, hc₀, rfl⟩).trans (by rw [hy'_eq])
  let g : Circle → Circle := fun z ↦ Classical.choose (hex_g z)
  have hg_spec : ∀ z : Circle,
      (Φ ⟨rankOne ℂ (fin2VecT z) (fin2VecT z),
        isRankOneProjection_rankOne_self (norm_fin2VecT z)⟩).val =
        rankOne ℂ (fin2VecT (g z)) (fin2VecT (g z)) := fun z ↦ Classical.choose_spec (hex_g z)
  have hg_re : ∀ z₁ z₂ : Circle,
      ((g z₁ : ℂ) * conj (g z₂ : ℂ)).re = ((z₁ : ℂ) * conj (z₂ : ℂ)).re := fun z₁ z₂ ↦ by
    have hn := norm_inner_eq_of_rankOne_isometry hisom (norm_fin2VecT z₁) (norm_fin2VecT z₂)
      (norm_fin2VecT (g z₁)) (norm_fin2VecT (g z₂)) (hg_spec z₁) (hg_spec z₂)
    have hsq := congrArg (· ^ 2) hn
    rw [norm_inner_fin2VecT_vecT_sq (g z₁) (g z₂), norm_inner_fin2VecT_vecT_sq z₁ z₂] at hsq
    linarith
  let μ : Circle := (g 1)⁻¹
  let D := fin2DiagUnitary μ
  let g' : Circle → Circle := fun z ↦ μ * g z
  have hg'1 : g' 1 = 1 := by simp [g', μ]
  have hg'_re : ∀ z₁ z₂ : Circle,
      ((g' z₁ : ℂ) * conj (g' z₂ : ℂ)).re = ((z₁ : ℂ) * conj (z₂ : ℂ)).re := fun z₁ z₂ ↦ by
    have hμμ : (μ : ℂ) * conj (μ : ℂ) = 1 := by simp [mul_conj_eq_norm_sq, Circle.norm_coe]
    have hmul : (g' z₁ : ℂ) * conj (g' z₂ : ℂ) = (g z₁ : ℂ) * conj (g z₂ : ℂ) := by
      simp only [g', Circle.coe_mul, map_mul]
      calc ((μ : ℂ) * (g z₁ : ℂ)) * (conj (μ : ℂ) * conj (g z₂ : ℂ))
          = ((μ : ℂ) * conj (μ : ℂ)) * ((g z₁ : ℂ) * conj (g z₂ : ℂ)) := by ring
        _ = (g z₁ : ℂ) * conj (g z₂ : ℂ) := by rw [hμμ, one_mul]
    rw [hmul, hg_re z₁ z₂]
  let φ' : {P : E →L[ℂ] E // IsRankOneProjection P} → {Q : E →L[ℂ] E // IsRankOneProjection Q} :=
    fun P ↦ ⟨unitaryConj D (Φ P).val, (Φ P).property.unitaryConj D⟩
  have hφ'_isom : Isometry φ' := isometry_unitaryConj_comp (LinearIsometryEquiv.refl ℂ E) D hisom
  have hφ'_spec : ∀ z : Circle,
      (φ' ⟨rankOne ℂ (fin2VecT z) (fin2VecT z),
        isRankOneProjection_rankOne_self (norm_fin2VecT z)⟩).val =
        rankOne ℂ (fin2VecT (g' z)) (fin2VecT (g' z)) := fun z ↦ by
    change unitaryConj D (Φ ⟨rankOne ℂ (fin2VecT z) (fin2VecT z), _⟩).val = _
    rw [hg_spec z, unitaryConj_rankOne, fin2DiagUnitary_vecT]
  have hφ'0 : (φ' ⟨rankOne ℂ e₀ e₀, isRankOneProjection_rankOne_self he₀⟩).val =
      rankOne ℂ e₀ e₀ := by
    change unitaryConj D (Φ ⟨rankOne ℂ e₀ e₀, _⟩).val = rankOne ℂ e₀ e₀
    rw [h0, unitaryConj_rankOne]; exact congrArg (fun u ↦ rankOne ℂ u u)
      (fin2DiagUnitary_single_zero μ)
  have hφ'1 : (φ' ⟨rankOne ℂ e₁ e₁, isRankOneProjection_rankOne_self he₁⟩).val =
      rankOne ℂ e₁ e₁ := by
    change unitaryConj D (Φ ⟨rankOne ℂ e₁ e₁, _⟩).val = rankOne ℂ e₁ e₁
    rw [h1, unitaryConj_rankOne, fin2DiagUnitary_single_one μ]
    exact ((rankOne_self_eq_rankOne_self_iff he₁ (by rw [norm_smul, Circle.norm_coe, he₁,
      mul_one])).mpr ⟨(μ : ℂ), Circle.norm_coe μ, rfl⟩).symm
  have hcoords : ∀ {P : {P : E →L[ℂ] E // IsRankOneProjection P}},
      ∃ v b : E, ‖v‖ = 1 ∧ ‖b‖ = 1 ∧ P.val = rankOne ℂ v v ∧ (φ' P).val = rankOne ℂ b b ∧
        ‖b.ofLp 0‖ = ‖v.ofLp 0‖ ∧ ‖b.ofLp 1‖ = ‖v.ofLp 1‖ ∧
        ∀ z : Circle, ‖⟪b, fin2VecT (g' z)⟫_ℂ‖ = ‖⟪v, fin2VecT z⟫_ℂ‖ := by
    rintro ⟨P, hP⟩
    rcases (isRankOneProjection_iff P).mp hP with ⟨v, hv, rfl⟩
    rcases (isRankOneProjection_iff _).mp
      (φ' ⟨rankOne ℂ v v, isRankOneProjection_rankOne_self hv⟩).property with ⟨b, hb, hPb⟩
    have hb0 : ‖b.ofLp 0‖ = ‖v.ofLp 0‖ := by
      have hn := norm_inner_eq_of_rankOne_isometry hφ'_isom hv he₀ hb he₀ hPb hφ'0
      dsimp only [e₀] at hn
      rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right] at hn
      simpa using hn
    have hb1 : ‖b.ofLp 1‖ = ‖v.ofLp 1‖ := by
      have hn := norm_inner_eq_of_rankOne_isometry hφ'_isom hv he₁ hb he₁ hPb hφ'1
      dsimp only [e₁] at hn
      rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right] at hn
      simpa using hn
    refine ⟨v, b, hv, hb, rfl, hPb, hb0, hb1, fun z ↦ ?_⟩
    exact norm_inner_eq_of_rankOne_isometry hφ'_isom hv (norm_fin2VecT z) hb
      (norm_fin2VecT (g' z)) hPb (hφ'_spec z)
  rcases fin2_circle_isom_cases g' hg'1 hg'_re with h_id | h_inv
  · refine Or.inl ⟨D.symm, fun P ↦ ?_⟩
    rcases hcoords (P := P) with ⟨v, b, hv, hb, hP, hPb, hb0, hb1, hbz⟩
    have hmatch := fin2_match_rankOne_vecT id (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) id (fun _ ↦ rfl) hv hb hb0 hb1 (fun z ↦ by simpa [h_id z] using hbz z)
    have hφP : (φ' P).val = P.val := by
        simpa [WithLp.toLp_ofLp] using hPb.trans hmatch |>.trans hP.symm
    have h1 := congrArg (unitaryConj D.symm ·) hφP
    change unitaryConj D.symm (unitaryConj D (Φ P).val) = unitaryConj D.symm P.val at h1
    rwa [symm_unitaryConj] at h1
  · let V : E ≃ₗᵢ⋆[ℂ] E := fin2Conj.trans D.symm
    refine Or.inr ⟨V, fun P ↦ ?_⟩
    rcases hcoords (P := P) with ⟨v, b, hv, hb, hP, hPb, hb0, hb1, hbz⟩
    have hmatch := fin2_match_rankOne_vecT (starRingEnd ℂ) Complex.norm_conj (fun _ ↦ rfl)
      (fun c d ↦ map_mul (starRingEnd ℂ) c d) Complex.conj_re (·⁻¹)
      (fun z ↦ Circle.coe_inv_eq_conj z) hv hb hb0 hb1 (fun z ↦ by simpa [h_inv z] using hbz z)
    have hφP : (φ' P).val = antiunitaryConj fin2Conj P.val := by
      rw [hP, antiunitaryConj_rankOne]
      exact hPb.trans hmatch
    have h1 := congrArg (unitaryConj D.symm ·) hφP
    change unitaryConj D.symm (unitaryConj D (Φ P).val) =
      unitaryConj D.symm (antiunitaryConj fin2Conj P.val) at h1
    rw [symm_unitaryConj] at h1
    rcases P with ⟨P, hP_ro⟩
    rcases (isRankOneProjection_iff P).mp hP_ro with ⟨x, _, rfl⟩
    rw [h1, antiunitaryConj_rankOne, unitaryConj_rankOne, antiunitaryConj_rankOne]
    rfl

private lemma exists_unitary_or_antiunitary_dim_two
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (hdim : Module.finrank ℂ H = 2)
    (Φ : {P : H →L[ℂ] H // IsRankOneProjection P} →
      {Q : K →L[ℂ] K // IsRankOneProjection Q})
    (hisom : Isometry Φ) (hsurj : Function.Surjective Φ) :
    (∃ U : H ≃ₗᵢ[ℂ] K, ∀ P, (Φ P : K →L[ℂ] K) = unitaryConj U (P : H →L[ℂ] H)) ∨
    (∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ P, (Φ P : K →L[ℂ] K) = antiunitaryConj U (P : H →L[ℂ] H)) := by
  have : FiniteDimensional ℂ H := .of_finrank_pos (by omega)
  let b : OrthonormalBasis (Fin 2) ℂ H := (stdOrthonormalBasis ℂ H).reindex (finCongr hdim)
  let U₀ : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) := b.repr
  let E := EuclideanSpace ℂ (Fin 2)
  let δ₀ : E := EuclideanSpace.single 0 1
  let δ₁ : E := EuclideanSpace.single 1 1
  have hδ₀ : ‖δ₀‖ = 1 := norm_euclideanSingle_one 0
  have hδ₁ : ‖δ₁‖ = 1 := norm_euclideanSingle_one 1
  let e₀ : H := U₀.symm δ₀
  let e₁ : H := U₀.symm δ₁
  have he₀ : ‖e₀‖ = 1 := by rw [U₀.symm.norm_map, hδ₀]
  have he₁ : ‖e₁‖ = 1 := by rw [U₀.symm.norm_map, hδ₁]
  rcases (isRankOneProjection_iff _).mp
    (Φ ⟨rankOne ℂ e₀ e₀, isRankOneProjection_rankOne_self he₀⟩).property with ⟨f₀, hf₀, hΦ₀⟩
  rcases (isRankOneProjection_iff _).mp
    (Φ ⟨rankOne ℂ e₁ e₁, isRankOneProjection_rankOne_self he₁⟩).property with ⟨f₁, hf₁, hΦ₁⟩
  have hf₀₁ : ⟪f₀, f₁⟫_ℂ = 0 := by
    have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
      rw [U₀.symm.inner_map_map]; exact inner_euclideanSingle_zero_one
    have hd : ‖rankOne ℂ f₀ f₀ - rankOne ℂ f₁ f₁‖ = ‖rankOne ℂ e₀ e₀ - rankOne ℂ e₁ e₁‖ := by
      rw [← hΦ₀, ← hΦ₁]
      simpa [Subtype.dist_eq, dist_eq_norm] using hisom.dist_eq
        ⟨rankOne ℂ e₀ e₀, isRankOneProjection_rankOne_self he₀⟩
        ⟨rankOne ℂ e₁ e₁, isRankOneProjection_rankOne_self he₁⟩
    have h1 : ‖rankOne ℂ e₀ e₀ - rankOne ℂ e₁ e₁‖ = 1 := by
      rw [norm_rankOne_sub_rankOne he₀ he₁, he₀₁]; norm_num
    rw [h1] at hd
    exact (rankOne_self_mul_rankOne_self_eq_zero_iff (ne_zero_of_norm_eq_one hf₀)
      (ne_zero_of_norm_eq_one hf₁)).mp
      (((isRankOneProjection_rankOne_self hf₀).norm_sub_eq_one_iff_mul_eq_zero
        (isRankOneProjection_rankOne_self hf₁)).mp hd)
  let V₀Fun : E → K := fun x ↦ x.ofLp 0 • f₀ + x.ofLp 1 • f₁
  have hV₀_norm : ∀ x : E, ‖V₀Fun x‖ = ‖x‖ := fun x ↦ by
    have horth : ⟪x.ofLp 0 • f₀, x.ofLp 1 • f₁⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hf₀₁, mul_zero, mul_zero]
    have hsq1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (x.ofLp 0 • f₀) (x.ofLp 1 • f₁) horth
    rw [norm_smul, hf₀, mul_one, norm_smul, hf₁, mul_one] at hsq1
    have hsq2 : ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := fin2_coord_norm_sq x
    have hsq : ‖V₀Fun x‖ ^ 2 = ‖x‖ ^ 2 := by
      change ‖x.ofLp 0 • f₀ + x.ofLp 1 • f₁‖ ^ 2 = _
      linarith [sq ‖x.ofLp 0 • f₀ + x.ofLp 1 • f₁‖, sq ‖x.ofLp 0‖, sq ‖x.ofLp 1‖]
    nlinarith [hsq, norm_nonneg (V₀Fun x), norm_nonneg x]
  have hV₀_surj : Function.Surjective V₀Fun := fun y ↦ by
    let c₀ : ℂ := ⟪f₀, y⟫_ℂ
    let c₁ : ℂ := ⟪f₁, y⟫_ℂ
    let w : K := y - c₀ • f₀ - c₁ • f₁
    have hw0 : ⟪f₀, w⟫_ℂ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right]
      rw [inner_self_of_norm_eq_one hf₀, hf₀₁, mul_one, mul_zero, sub_self, zero_sub, neg_zero]
    have hw1 : ⟪f₁, w⟫_ℂ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right]
      rw [inner_self_of_norm_eq_one hf₁, inner_eq_zero_symm.mp hf₀₁, mul_one, mul_zero, sub_zero,
        sub_self]
    by_cases hw : w = 0
    · refine ⟨WithLp.toLp 2 ![c₀, c₁], ?_⟩
      dsimp only [V₀Fun]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hy : y = w + c₀ • f₀ + c₁ • f₁ := by dsimp only [w]; abel
      rw [hw, zero_add] at hy
      exact hy.symm
    · exfalso
      let u : K := ((‖w‖⁻¹ : ℝ) : ℂ) • w
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hfu0 : ⟪f₀, u⟫_ℂ = 0 := by rw [inner_smul_right, hw0, mul_zero]
      have hfu1 : ⟪f₁, u⟫_ℂ = 0 := by rw [inner_smul_right, hw1, mul_zero]
      obtain ⟨P, hΦP⟩ := hsurj ⟨rankOne ℂ u u, isRankOneProjection_rankOne_self hu⟩
      rcases P with ⟨P, hP⟩
      rcases (isRankOneProjection_iff P).mp hP with ⟨x, hx, rfl⟩
      have hxe : ∀ {ei : H} {fi : K} (hei : ‖ei‖ = 1), ‖fi‖ = 1 →
          (Φ ⟨rankOne ℂ ei ei, isRankOneProjection_rankOne_self hei⟩).val = rankOne ℂ fi fi →
          ⟪fi, u⟫_ℂ = 0 → ⟪ei, x⟫_ℂ = 0 := fun {ei fi} hei hfi hΦi hfiu ↦ by
        have hd : ‖rankOne ℂ ei ei - rankOne ℂ x x‖ = 1 := by
          have := hisom.dist_eq ⟨rankOne ℂ ei ei, isRankOneProjection_rankOne_self hei⟩
            ⟨rankOne ℂ x x, isRankOneProjection_rankOne_self hx⟩
          rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm,
            congrArg Subtype.val hΦP, hΦi] at this
          rw [← this, norm_rankOne_sub_rankOne hfi hu, hfiu]; norm_num
        exact (rankOne_self_mul_rankOne_self_eq_zero_iff (ne_zero_of_norm_eq_one hei)
          (ne_zero_of_norm_eq_one hx)).mp
          (((isRankOneProjection_rankOne_self hei).norm_sub_eq_one_iff_mul_eq_zero
            (isRankOneProjection_rankOne_self hx)).mp hd)
      have hxe0 := hxe he₀ hf₀ hΦ₀ hfu0
      have hxe1 := hxe he₁ hf₁ hΦ₁ hfu1
      have hx0 : (U₀ x).ofLp 0 = 0 := by
        have h : ⟪δ₀, U₀ x⟫_ℂ = 0 := by rw [← U₀.symm.inner_map_map]; simpa [U₀, e₀] using hxe0
        dsimp only [δ₀] at h
        rw [EuclideanSpace.inner_single_left] at h
        simpa using h
      have hx1 : (U₀ x).ofLp 1 = 0 := by
        have h : ⟪δ₁, U₀ x⟫_ℂ = 0 := by rw [← U₀.symm.inner_map_map]; simpa [U₀, e₁] using hxe1
        dsimp only [δ₁] at h
        rw [EuclideanSpace.inner_single_left] at h
        simpa using h
      have hUx0 : U₀ x = 0 := by ext i; fin_cases i <;> simp [hx0, hx1]
      exact ne_zero_of_norm_eq_one hx (U₀.injective (by simpa using hUx0))
  let V₀ : E ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective
    { toFun := V₀Fun
      map_add' := fun (x y : EuclideanSpace ℂ (Fin 2)) ↦ by
        dsimp only [V₀Fun]
        rw [WithLp.ofLp_add 2 x y, Pi.add_apply, Pi.add_apply]
        module
      map_smul' := fun c (x : EuclideanSpace ℂ (Fin 2)) ↦ by
        dsimp only [V₀Fun]
        rw [WithLp.ofLp_smul 2 c x, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          RingHom.id_apply]
        module
      norm_map' := hV₀_norm } hV₀_surj
  have hV₀0 : V₀ δ₀ = f₀ := by simp [V₀, V₀Fun, δ₀]
  have hV₀1 : V₀ δ₁ = f₁ := by simp [V₀, V₀Fun, δ₁]
  let Ψ : {P : E →L[ℂ] E // IsRankOneProjection P} → {Q : E →L[ℂ] E // IsRankOneProjection Q} :=
    fun P ↦ ⟨unitaryConj V₀.symm
        (Φ ⟨unitaryConj U₀.symm P.val, P.property.unitaryConj U₀.symm⟩).val,
      (Φ ⟨unitaryConj U₀.symm P.val, P.property.unitaryConj U₀.symm⟩).property.unitaryConj V₀.symm⟩
  have hΨ_isom : Isometry Ψ := isometry_unitaryConj_comp U₀.symm V₀.symm hisom
  have hΨ0 : (Ψ ⟨rankOne ℂ δ₀ δ₀, isRankOneProjection_rankOne_self hδ₀⟩).val = rankOne ℂ δ₀ δ₀ := by
    simp only [Ψ, unitaryConj_rankOne]
    change unitaryConj V₀.symm (Φ ⟨rankOne ℂ e₀ e₀, _⟩).val = rankOne ℂ δ₀ δ₀
    rw [hΦ₀, unitaryConj_rankOne, ← hV₀0, V₀.symm_apply_apply]
  have hΨ1 : (Ψ ⟨rankOne ℂ δ₁ δ₁, isRankOneProjection_rankOne_self hδ₁⟩).val = rankOne ℂ δ₁ δ₁ := by
    simp only [Ψ, unitaryConj_rankOne]
    change unitaryConj V₀.symm (Φ ⟨rankOne ℂ e₁ e₁, _⟩).val = rankOne ℂ δ₁ δ₁
    rw [hΦ₁, unitaryConj_rankOne, ← hV₀1, V₀.symm_apply_apply]
  have hcancel : ∀ (P : H →L[ℂ] H) (hP : IsRankOneProjection P),
      unitaryConj V₀ (Ψ ⟨unitaryConj U₀ P, hP.unitaryConj U₀⟩).val =
        (Φ ⟨P, hP⟩).val := fun P hP ↦ by
    have hU0 : (⟨unitaryConj U₀.symm (unitaryConj U₀ P),
        (hP.unitaryConj U₀).unitaryConj U₀.symm⟩ : {P : H →L[ℂ] H // IsRankOneProjection P}) =
        ⟨P, hP⟩ := Subtype.ext (symm_unitaryConj U₀ P)
    change unitaryConj V₀ (unitaryConj V₀.symm (Φ ⟨unitaryConj U₀.symm (unitaryConj U₀ P),
      _⟩).val) = (Φ ⟨P, hP⟩).val
    rw [hU0]
    simpa using symm_unitaryConj V₀.symm (Φ ⟨P, hP⟩).val
  rcases exists_unitary_or_antiunitary_dim_two_std Ψ hΨ_isom hΨ0 hΨ1 with
      ⟨W, hW⟩ | ⟨W, hW⟩
  · refine Or.inl ⟨(U₀.trans W).trans V₀, fun ⟨P, hP⟩ ↦ ?_⟩
    rcases (isRankOneProjection_iff P).mp hP with ⟨v, hv, rfl⟩
    have h1 := congrArg (unitaryConj V₀ ·)
      (hW ⟨unitaryConj U₀ (rankOne ℂ v v), (isRankOneProjection_rankOne_self hv).unitaryConj U₀⟩)
    rw [hcancel _ (isRankOneProjection_rankOne_self hv)] at h1
    change (Φ ⟨rankOne ℂ v v, isRankOneProjection_rankOne_self hv⟩).val =
      unitaryConj V₀ (unitaryConj W (unitaryConj U₀ (rankOne ℂ v v))) at h1
    rw [unitaryConj_rankOne, unitaryConj_rankOne, unitaryConj_rankOne] at h1
    rw [h1, unitaryConj_rankOne]; rfl
  · refine Or.inr ⟨(U₀.trans W).trans V₀, fun ⟨P, hP⟩ ↦ ?_⟩
    rcases (isRankOneProjection_iff P).mp hP with ⟨v, hv, rfl⟩
    have h1 := congrArg (unitaryConj V₀ ·)
      (hW ⟨unitaryConj U₀ (rankOne ℂ v v), (isRankOneProjection_rankOne_self hv).unitaryConj U₀⟩)
    rw [hcancel _ (isRankOneProjection_rankOne_self hv)] at h1
    change (Φ ⟨rankOne ℂ v v, isRankOneProjection_rankOne_self hv⟩).val =
      unitaryConj V₀ (antiunitaryConj W (unitaryConj U₀ (rankOne ℂ v v))) at h1
    rw [unitaryConj_rankOne, antiunitaryConj_rankOne, unitaryConj_rankOne] at h1
    rw [h1, antiunitaryConj_rankOne]; rfl

/-- **Wigner's unitary-antiunitary theorem**: every surjective isometry between the spaces of
rank-one orthogonal projections on complex inner product spaces `H` and `K` (in any dimension) is
induced by either a unitary operator `U : H ≃ₗᵢ[ℂ] K` or an antiunitary operator
`U : H ≃ₗᵢ⋆[ℂ] K`. -/
theorem exists_unitary_or_antiunitary_of_rankOneProjection_isometry
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Φ : {P : H →L[ℂ] H // IsRankOneProjection P} →
      {Q : K →L[ℂ] K // IsRankOneProjection Q})
    (hisom : Isometry Φ) (hsurj : Function.Surjective Φ) :
    (∃ U : H ≃ₗᵢ[ℂ] K, ∀ P, (Φ P : K →L[ℂ] K) = unitaryConj U (P : H →L[ℂ] H)) ∨
    (∃ U : H ≃ₗᵢ⋆[ℂ] K, ∀ P, (Φ P : K →L[ℂ] K) = antiunitaryConj U (P : H →L[ℂ] H)) := by
  rcases lt_or_ge (Module.rank ℂ H) 3 with hlt | hge
  · have hrank_fin : Module.rank ℂ H < Cardinal.aleph0 :=
      hlt.trans (by norm_cast; exact Cardinal.natCast_lt_aleph0)
    have : FiniteDimensional ℂ H := Module.rank_lt_aleph0_iff.mp hrank_fin
    have hfin_lt : Module.finrank ℂ H < 3 := by
      rw [← Module.finrank_eq_rank'] at hlt
      exact_mod_cast hlt
    interval_cases hdim : Module.finrank ℂ H
    · have : Subsingleton H := Module.finrank_zero_iff.mp hdim
      have hEmptyH : IsEmpty {P : H →L[ℂ] H // IsRankOneProjection P} :=
        ⟨fun ⟨P, hP⟩ ↦ by
          rcases (isRankOneProjection_iff P).mp hP with ⟨x, hx, _⟩
          exact ne_zero_of_norm_eq_one hx (Subsingleton.elim x 0)⟩
      have hEmptyK : IsEmpty {Q : K →L[ℂ] K // IsRankOneProjection Q} :=
        ⟨fun Q ↦ let ⟨P, _⟩ := hsurj Q; hEmptyH.false P⟩
      have : Subsingleton K := ⟨fun x y ↦ by
        suffices h0 : ∀ z : K, z = 0 from (h0 x).trans (h0 y).symm
        intro z; by_contra hz
        let u : K := ((‖z‖⁻¹ : ℝ) : ℂ) • z
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
        exact hEmptyK.false ⟨rankOne ℂ u u, isRankOneProjection_rankOne_self hu⟩⟩
      left
      refine ⟨LinearIsometryEquiv.ofSurjective
        { toFun := fun _ ↦ 0, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp,
          norm_map' := fun x ↦ by simp [Subsingleton.elim x 0] }
        (fun y ↦ ⟨0, Subsingleton.elim _ y⟩), fun P ↦ (hEmptyH.false P).elim⟩
    · have : FiniteDimensional ℂ H := .of_finrank_pos (by omega)
      let b : OrthonormalBasis (Fin 1) ℂ H := (stdOrthonormalBasis ℂ H).reindex (finCongr hdim)
      let e₀ : H := b 0
      have he₀ : ‖e₀‖ = 1 := b.orthonormal.1 0
      rcases (isRankOneProjection_iff _).mp
        (Φ ⟨rankOne ℂ e₀ e₀, isRankOneProjection_rankOne_self he₀⟩).property with ⟨f₀, hf₀, hΦ₀⟩
      have hH_span : ∀ x : H, x = ⟪e₀, x⟫_ℂ • e₀ := fun x ↦ by
        have hs := (b.sum_repr' x).symm
        rwa [Fintype.sum_unique] at hs
      have hK_span : ∀ y : K, y = ⟪f₀, y⟫_ℂ • f₀ := fun y ↦ by
        let w : K := y - ⟪f₀, y⟫_ℂ • f₀
        have hw0 : ⟪f₀, w⟫_ℂ = 0 := by
          rw [inner_sub_right, inner_smul_right, inner_self_of_norm_eq_one hf₀, mul_one, sub_self]
        by_contra hne
        have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
        let u : K := ((‖w‖⁻¹ : ℝ) : ℂ) • w
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
        have hfu : ⟪f₀, u⟫_ℂ = 0 := by rw [inner_smul_right, hw0, mul_zero]
        obtain ⟨P, hΦP⟩ := hsurj ⟨rankOne ℂ u u, isRankOneProjection_rankOne_self hu⟩
        rcases P with ⟨P, hP⟩
        rcases (isRankOneProjection_iff P).mp hP with ⟨x, hx, rfl⟩
        have hd : ‖rankOne ℂ e₀ e₀ - rankOne ℂ x x‖ = 1 := by
          have := hisom.dist_eq ⟨rankOne ℂ e₀ e₀, isRankOneProjection_rankOne_self he₀⟩
            ⟨rankOne ℂ x x, isRankOneProjection_rankOne_self hx⟩
          rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm,
            congrArg Subtype.val hΦP, hΦ₀] at this
          rw [← this, norm_rankOne_sub_rankOne hf₀ hu, hfu]; norm_num
        have hxe : ⟪e₀, x⟫_ℂ = 0 :=
          (rankOne_self_mul_rankOne_self_eq_zero_iff (ne_zero_of_norm_eq_one he₀)
            (ne_zero_of_norm_eq_one hx)).mp
            (((isRankOneProjection_rankOne_self he₀).norm_sub_eq_one_iff_mul_eq_zero
              (isRankOneProjection_rankOne_self hx)).mp hd)
        have hx0 : x = 0 := by rw [hH_span x, hxe, zero_smul]
        exact ne_zero_of_norm_eq_one hx hx0
      let U : H ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective
        { toFun := fun x ↦ ⟪e₀, x⟫_ℂ • f₀
          map_add' := fun x y ↦ by rw [inner_add_right, add_smul]
          map_smul' := fun c x ↦ by rw [inner_smul_right, smul_smul]; rfl
          norm_map' := fun x ↦ by
            calc ‖⟪e₀, x⟫_ℂ • f₀‖ = ‖⟪e₀, x⟫_ℂ‖ * ‖f₀‖ := norm_smul _ _
              _ = ‖⟪e₀, x⟫_ℂ‖ * ‖e₀‖ := by rw [hf₀, he₀]
              _ = ‖⟪e₀, x⟫_ℂ • e₀‖ := (norm_smul _ _).symm
              _ = ‖x‖ := by rw [← hH_span x] }
        (fun y ↦ ⟨⟪f₀, y⟫_ℂ • e₀, by
          change ⟪e₀, ⟪f₀, y⟫_ℂ • e₀⟫_ℂ • f₀ = y
          rw [inner_smul_right, inner_self_of_norm_eq_one he₀, mul_one, ← hK_span y]⟩)
      have hUe₀ : U e₀ = f₀ := by
        change ⟪e₀, e₀⟫_ℂ • f₀ = f₀
        rw [inner_self_of_norm_eq_one he₀, one_smul]
      left; refine ⟨U, fun ⟨P, hP⟩ ↦ ?_⟩
      rcases (isRankOneProjection_iff P).mp hP with ⟨x, hx, rfl⟩
      have hx_norm : ‖⟪e₀, x⟫_ℂ‖ = 1 := by
        have h := (congrArg norm (hH_span x)).symm
        simpa [norm_smul, he₀, mul_one, hx] using h
      have hP_eq : rankOne ℂ x x = rankOne ℂ e₀ e₀ :=
        ((rankOne_self_eq_rankOne_self_iff he₀ hx).mpr ⟨⟪e₀, x⟫_ℂ, hx_norm, hH_span x⟩).symm
      have hP_sub : (⟨rankOne ℂ x x, isRankOneProjection_rankOne_self hx⟩ :
          {Q : H →L[ℂ] H // IsRankOneProjection Q}) =
          ⟨rankOne ℂ e₀ e₀, isRankOneProjection_rankOne_self he₀⟩ := Subtype.ext hP_eq
      have hΦ_eq : (Φ ⟨rankOne ℂ x x, isRankOneProjection_rankOne_self hx⟩).val =
          rankOne ℂ f₀ f₀ := by
        rw [hP_sub, hΦ₀]
      change (Φ ⟨rankOne ℂ x x, isRankOneProjection_rankOne_self hx⟩).val =
        unitaryConj U (rankOne ℂ x x)
      rw [hΦ_eq, hP_eq, unitaryConj_rankOne, hUe₀]
    · exact exists_unitary_or_antiunitary_dim_two hdim Φ hisom hsurj
  · let e : {P : H →L[ℂ] H // IsRankOneProjection P} ≃
        {Q : K →L[ℂ] K // IsRankOneProjection Q} := Equiv.ofBijective Φ ⟨hisom.injective, hsurj⟩
    have horth : ∀ P Q : {P : H →L[ℂ] H // IsRankOneProjection P},
        (P : H →L[ℂ] H) * (Q : H →L[ℂ] H) = 0 ↔ (e P : K →L[ℂ] K) * (e Q : K →L[ℂ] K) = 0 := by
      intro P Q
      rw [← P.property.norm_sub_eq_one_iff_mul_eq_zero Q.property,
        ← (e P).property.norm_sub_eq_one_iff_mul_eq_zero (e Q).property]
      have hd : ‖(e P : K →L[ℂ] K) - (e Q : K →L[ℂ] K)‖ =
          ‖(P : H →L[ℂ] H) - (Q : H →L[ℂ] H)‖ := by
        change ‖(Φ P : K →L[ℂ] K) - (Φ Q : K →L[ℂ] K)‖ = _
        simpa [Subtype.dist_eq, dist_eq_norm] using hisom.dist_eq P Q
      rw [hd]
    rcases exists_unitary_or_antiunitary_of_rankOneProjection_equiv hge e horth with
        ⟨U, hU⟩ | ⟨U, hU⟩
    · exact Or.inl ⟨U, fun P ↦ hU P⟩
    · exact Or.inr ⟨U, fun P ↦ hU P⟩

end WignerAllDims

end PaperLib.ContinuousLinearMap

end
