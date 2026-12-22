module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# Fredholm Index of Trace-Class Projection Pairs

This module develops the Fredholm theory and odd-power trace index formula for pairs of
orthogonal projections `(P, Q)` on a complex Hilbert space `E` whose difference has a trace-class
odd power `(P - Q) ^ (2 * m + 1)`, together with the conjugated-projection specialization
`P U P` for a unitary operator `U` and a concrete index `-1` witness on `ℓ²(ℤ, ℂ)`.

## Main declarations

- `ContinuousLinearMap.isCompactOperator_of_isCompactOperator_pow`,
  `ContinuousLinearMap.isCompactOperator_of_isCompactOperator_pow_odd`: compactness extraction
  for a self-adjoint operator from compactness of a power `A ^ n` (in particular an odd power).
- `ContinuousLinearMap.projPairMap`, `ContinuousLinearMap.projPairMap_def`,
  `ContinuousLinearMap.projPairMap_apply`, `ContinuousLinearMap.coe_projPairMap_apply`,
  `IsStarProjection.isClosed_range`, `ContinuousLinearMap.adjoint_projPairMap`: the restricted
  operator `P : ran Q →L[ℂ] ran P`, closedness of orthogonal-projection ranges, and adjoint
  duality `(projPairMap P Q)† = projPairMap Q P`.
- `IsStarProjection.isFredholm_projPairMap_of_isCompactOperator`,
  `IsStarProjection.isFredholm_projPairMap_of_isCompactOperator_pow_odd`,
  `IsStarProjection.isFredholm_projPairMap`: Atkinson Fredholmness of `projPairMap P Q` whenever
  `(P - Q)` or an odd power `(P - Q) ^ (2 * m + 1)` is compact or trace-class.
- `IsStarProjection.index_projPairMap_eq_neg_operatorTrace_pow_odd`: the odd-power trace formula
  `((projPairMap P Q).index : ℂ) = -((P - Q) ^ (2 * m + 1)).operatorTrace`.
- `ContinuousLinearMap.projConjMap`, `ContinuousLinearMap.projConjMap_def`,
  `ContinuousLinearMap.projConjMap_apply`, `ContinuousLinearMap.coe_projConjMap_apply`,
  `IsStarProjection.isFredholm_projConjMap`,
  `IsStarProjection.index_projConjMap_eq_operatorTrace_pow_odd`: Fredholmness and trace formula
  `((projConjMap P U).index : ℂ) = ((U.conjStarAlgEquiv P - P) ^ (2 * m + 1)).operatorTrace`
  for `P U P : ran P →L[ℂ] ran P`.
- `IsStarProjection.exists_l2Int_projPair_projConj_index_eq_neg_one`: bilateral shift witness
  on `ℓ²(ℤ, ℂ)` achieving Fredholm index `-1`.

## References

* Alexis Drouot, Xiaowen Zhu, *Topological Edge Spectrum Along Curved Interfaces*,
  arXiv:2311.00918 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology InnerProductSpace
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace ContinuousLinearMap

section CompactPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma abs_sub_cutoff_div_max_mul_pow_odd_le {m : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |t - (min 1 (max 0 (2 * |t| / ε - 1)) / max (t ^ (2 * m)) ((ε / 2) ^ (2 * m))) *
      t ^ (2 * m + 1)| ≤ ε := by
  have hhalf : 0 < ε / 2 := half_pos hε
  have hpow_even : t ^ (2 * m) = |t| ^ (2 * m) := by
    rw [pow_mul, pow_mul, sq_abs]
  have hden_pos : 0 < max (t ^ (2 * m)) ((ε / 2) ^ (2 * m)) :=
    lt_max_of_lt_right (pow_pos hhalf (2 * m))
  rcases le_or_gt |t| (ε / 2) with ht1 | ht1
  · have hcut : max 0 (2 * |t| / ε - 1) = 0 := by
      refine max_eq_left ?_
      rw [sub_nonpos, div_le_one hε]
      linarith
    simpa [hcut] using ht1.trans (half_le_self hε.le)
  · have hpow_ge : (ε / 2) ^ (2 * m) ≤ t ^ (2 * m) := by
      rw [hpow_even]
      exact pow_le_pow_left₀ hhalf.le ht1.le (2 * m)
    have hmax_eq : max (t ^ (2 * m)) ((ε / 2) ^ (2 * m)) = t ^ (2 * m) :=
      max_eq_left hpow_ge
    have ht_pow_pos : 0 < t ^ (2 * m) := (pow_pos hhalf (2 * m)).trans_le hpow_ge
    have hmul : (min 1 (max 0 (2 * |t| / ε - 1)) / max (t ^ (2 * m)) ((ε / 2) ^ (2 * m))) *
        t ^ (2 * m + 1) = min 1 (max 0 (2 * |t| / ε - 1)) * t := by
      rw [hmax_eq, pow_succ, ← mul_assoc, div_mul_cancel₀ _ ht_pow_pos.ne']
    rw [hmul, show t - min 1 (max 0 (2 * |t| / ε - 1)) * t =
      (1 - min 1 (max 0 (2 * |t| / ε - 1))) * t by ring, abs_mul]
    rcases le_or_gt |t| ε with ht2 | ht2
    · have h0 : 0 ≤ min 1 (max 0 (2 * |t| / ε - 1)) := le_min zero_le_one (le_max_left _ _)
      have h1 : min 1 (max 0 (2 * |t| / ε - 1)) ≤ 1 := min_le_left _ _
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      calc (1 - min 1 (max 0 (2 * |t| / ε - 1))) * |t|
          ≤ 1 * |t| := by gcongr; linarith
        _ = |t| := one_mul _
        _ ≤ ε := ht2
    · have hge1 : 1 ≤ 2 * |t| / ε - 1 := by
        rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hε]
        linarith
      have hmin1 : min 1 (max 0 (2 * |t| / ε - 1)) = 1 :=
        min_eq_left (hge1.trans (le_max_right _ _))
      simp [hmin1, hε.le]

/-- **Compactness extraction from a power.** If a self-adjoint bounded operator `A` on a
complex Hilbert space has a compact power `A ^ n`, then `A` itself is compact. -/
theorem isCompactOperator_of_isCompactOperator_pow {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {n : ℕ} (hpow : IsCompactOperator (A ^ n)) : IsCompactOperator A := by
  have hodd : IsCompactOperator (A ^ (2 * n + 1)) := by
    rw [show 2 * n + 1 = n + 1 + n by omega, pow_add]
    exact hpow.mul_left (A ^ (n + 1))
  have h_approx : ∀ ε : ℝ, 0 < ε →
      ∃ B : E →L[ℂ] E, ‖A - B * A ^ (2 * n + 1)‖ ≤ ε := fun ε hε ↦ by
    let g : ℝ → ℝ := fun t ↦
      min 1 (max 0 (2 * |t| / ε - 1)) / max (t ^ (2 * n)) ((ε / 2) ^ (2 * n))
    have hg_cont : Continuous g := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun t ↦ ?_
      exact (lt_max_of_lt_right (pow_pos (half_pos hε) (2 * n))).ne'
    have hcfc_eq : cfc (fun t : ℝ ↦ t - g t * t ^ (2 * n + 1)) A =
        A - cfc g A * A ^ (2 * n + 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ t) (spectrum ℝ A) := continuous_id.continuousOn
      have h2 : ContinuousOn (fun t : ℝ ↦ g t * t ^ (2 * n + 1)) (spectrum ℝ A) :=
        (hg_cont.mul (continuous_pow (2 * n + 1))).continuousOn
      rw [cfc_sub (fun t : ℝ ↦ t) (fun t : ℝ ↦ g t * t ^ (2 * n + 1)) A h1 h2,
        cfc_id' ℝ (a := A) hA, cfc_mul g (fun t : ℝ ↦ t ^ (2 * n + 1)) A hg_cont.continuousOn
          (continuous_pow (2 * n + 1)).continuousOn, cfc_pow_id A (2 * n + 1) hA]
    refine ⟨cfc g A, ?_⟩
    rw [← hcfc_eq]
    refine norm_cfc_le hε.le fun t _ ↦ ?_
    simpa only [Real.norm_eq_abs] using abs_sub_cutoff_div_max_mul_pow_odd_le hε t
  choose B hB using fun k : ℕ ↦ h_approx (1 / ((k : ℝ) + 1)) (by positivity)
  have htend : Tendsto (fun k : ℕ ↦ B k * A ^ (2 * n + 1)) atTop (𝓝 A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa [norm_sub_rev] using hB k
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall fun k ↦ hodd.mul_left (B k))

/-- **Compactness extraction from an odd power.** If a self-adjoint bounded operator `A` on a
complex Hilbert space has a compact odd power `A ^ (2 * m + 1)`, then `A` itself is compact. -/
theorem isCompactOperator_of_isCompactOperator_pow_odd {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {m : ℕ} (hpow : IsCompactOperator (A ^ (2 * m + 1))) : IsCompactOperator A :=
  isCompactOperator_of_isCompactOperator_pow hA hpow

end CompactPower

section ProjectionPairMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Restriction of a bounded operator `P : E →L[ℂ] E` from the range of `Q` to the range of `P`.
-/
def projPairMap (P Q : E →L[ℂ] E) :
    LinearMap.range (Q : E →ₗ[ℂ] E) →L[ℂ] LinearMap.range (P : E →ₗ[ℂ] E) :=
  (P.comp (LinearMap.range (Q : E →ₗ[ℂ] E)).subtypeL).codRestrict
    (LinearMap.range (P : E →ₗ[ℂ] E)) fun y ↦ ⟨(y : E), rfl⟩

/-- Definitional formula for `ContinuousLinearMap.projPairMap`. -/
theorem projPairMap_def (P Q : E →L[ℂ] E) :
    projPairMap P Q =
      (P.comp (LinearMap.range (Q : E →ₗ[ℂ] E)).subtypeL).codRestrict
        (LinearMap.range (P : E →ₗ[ℂ] E)) fun y ↦ ⟨(y : E), rfl⟩ :=
  (rfl)

/-- Pointwise evaluation formula for `ContinuousLinearMap.projPairMap`. -/
theorem projPairMap_apply (P Q : E →L[ℂ] E) (y : LinearMap.range (Q : E →ₗ[ℂ] E)) :
    projPairMap P Q y = ⟨P y, ⟨(y : E), rfl⟩⟩ :=
  (rfl)

/-- Coercion to the ambient space of `ContinuousLinearMap.projPairMap` applies `P`. -/
@[simp]
theorem coe_projPairMap_apply (P Q : E →L[ℂ] E) (y : LinearMap.range (Q : E →ₗ[ℂ] E)) :
    ((projPairMap P Q y : LinearMap.range (P : E →ₗ[ℂ] E)) : E) = P y :=
  (rfl)

/-- Restriction of `P U P` to the range of `P` for an isometric automorphism `U` of `E`. -/
def projConjMap (P : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) :
    LinearMap.range (P : E →ₗ[ℂ] E) →L[ℂ] LinearMap.range (P : E →ₗ[ℂ] E) :=
  ((P.comp (U : E →L[ℂ] E)).comp (LinearMap.range (P : E →ₗ[ℂ] E)).subtypeL).codRestrict
    (LinearMap.range (P : E →ₗ[ℂ] E)) fun x ↦ ⟨U x.val, rfl⟩

/-- Definitional formula for `ContinuousLinearMap.projConjMap`. -/
theorem projConjMap_def (P : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) :
    projConjMap P U =
      ((P.comp (U : E →L[ℂ] E)).comp (LinearMap.range (P : E →ₗ[ℂ] E)).subtypeL).codRestrict
        (LinearMap.range (P : E →ₗ[ℂ] E)) fun x ↦ ⟨U x.val, rfl⟩ :=
  (rfl)

/-- Pointwise evaluation formula for `ContinuousLinearMap.projConjMap`. -/
theorem projConjMap_apply (P : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E)
    (x : LinearMap.range (P : E →ₗ[ℂ] E)) :
    projConjMap P U x = ⟨P (U x.val), ⟨U x.val, rfl⟩⟩ :=
  (rfl)

/-- Coercion to the ambient space of `ContinuousLinearMap.projConjMap` applies `P (U ·)`. -/
@[simp]
theorem coe_projConjMap_apply (P : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E)
    (x : LinearMap.range (P : E →ₗ[ℂ] E)) :
    ((projConjMap P U x : LinearMap.range (P : E →ₗ[ℂ] E)) : E) = P (U x.val) :=
  (rfl)

end ProjectionPairMap

end ContinuousLinearMap

namespace IsStarProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The range of a star projection on a complex Hilbert space is closed. -/
theorem isClosed_range {P : E →L[ℂ] E} (hP : IsStarProjection P) :
    IsClosed (LinearMap.range (P : E →ₗ[ℂ] E) : Set E) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range hP.isIdempotentElem

end IsStarProjection

namespace ContinuousLinearMap

section AdjointProjPairMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For star projections `P` and `Q`, the Hilbert-space adjoint of `projPairMap P Q` is
`projPairMap Q P`. -/
theorem adjoint_projPairMap {P Q : E →L[ℂ] E} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    [CompleteSpace (LinearMap.range (P : E →ₗ[ℂ] E))]
    [CompleteSpace (LinearMap.range (Q : E →ₗ[ℂ] E))] :
    adjoint (projPairMap P Q) = projPairMap Q P := by
  refine ((eq_adjoint_iff (projPairMap Q P) (projPairMap P Q)).2 fun x y ↦ ?_).symm
  simp only [Submodule.coe_inner, coe_projPairMap_apply]
  have hPx : P (x : E) = x := IsIdempotentElem.apply_coe_range hP.isIdempotentElem x
  have hQy : Q (y : E) = y := IsIdempotentElem.apply_coe_range hQ.isIdempotentElem y
  calc ⟪Q (x : E), (y : E)⟫_ℂ
      = ⟪(x : E), adjoint Q (y : E)⟫_ℂ := (Q.adjoint_inner_right (x : E) (y : E)).symm
    _ = ⟪(x : E), Q (y : E)⟫_ℂ := by rw [← star_eq_adjoint, hQ.isSelfAdjoint.star_eq]
    _ = ⟪(x : E), (y : E)⟫_ℂ := by rw [hQy]
    _ = ⟪P (x : E), (y : E)⟫_ℂ := by rw [hPx]
    _ = ⟪adjoint P (x : E), (y : E)⟫_ℂ := by rw [← star_eq_adjoint, hP.isSelfAdjoint.star_eq]
    _ = ⟪(x : E), P (y : E)⟫_ℂ := P.adjoint_inner_left (y : E) (x : E)

end AdjointProjPairMap

end ContinuousLinearMap

namespace IsStarProjection

section Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma projPairMap_comp_sub_one_eq {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (y : LinearMap.range (Q : E →ₗ[ℂ] E)) :
    (((ContinuousLinearMap.projPairMap Q P).comp (ContinuousLinearMap.projPairMap P Q) - 1) y :
        E) =
      -((P - Q) ^ 2 : E →L[ℂ] E) (y : E) := by
  have hQy : Q (y : E) = y :=
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range hQ.isIdempotentElem y
  have hP2_apply (z : E) : P (P z) = P z :=
    DFunLike.congr_fun hP.isIdempotentElem z
  simp only [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, Submodule.coe_sub,
    ContinuousLinearMap.coe_projPairMap_apply, sq, mul_apply_eq_comp,
    ContinuousLinearMap.map_sub, hQy, hP2_apply]
  abel

private lemma isCompactOperator_projPairMap_comp_sub_one {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hcomp : IsCompactOperator (P - Q)) :
    IsCompactOperator
      ((ContinuousLinearMap.projPairMap Q P).comp (ContinuousLinearMap.projPairMap P Q) -
        (1 : LinearMap.range (Q : E →ₗ[ℂ] E) →L[ℂ] LinearMap.range (Q : E →ₗ[ℂ] E))) := by
  let V := LinearMap.range (Q : E →ₗ[ℂ] E)
  let K : E →L[ℂ] E := -((P - Q) ^ 2)
  have hK : IsCompactOperator K := by
    have hsq : IsCompactOperator ⇑((P - Q) ^ 2) := by
      rw [sq]
      exact hcomp.mul_left (P - Q)
    simpa [K] using hsq.neg
  have hKV : ∀ y : V, K (y : E) ∈ V := fun y ↦ by
    have heq := projPairMap_comp_sub_one_eq hP hQ y
    change (-((P - Q) ^ 2 : E →L[ℂ] E) (y : E)) ∈ V at *
    rw [← heq]
    exact Submodule.coe_mem _
  have hfun : (((ContinuousLinearMap.projPairMap Q P).comp
      (ContinuousLinearMap.projPairMap P Q) - 1 : V →L[ℂ] V) : V → V) =
      Set.codRestrict (K ∘ V.subtypeL) V hKV := by
    ext y
    simpa [K] using projPairMap_comp_sub_one_eq hP hQ y
  rw [hfun]
  exact (hK.comp_clm V.subtypeL).codRestrict hKV hQ.isClosed_range

/-- If `P` and `Q` are star projections on a complex Hilbert space and `P - Q` is compact, then
`projPairMap P Q` is a Fredholm operator. -/
theorem isFredholm_projPairMap_of_isCompactOperator {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hcomp : IsCompactOperator (P - Q)) :
    ContinuousLinearMap.IsFredholm (ContinuousLinearMap.projPairMap P Q) := by
  have : CompleteSpace (LinearMap.range (P : E →ₗ[ℂ] E)) := hP.isClosed_range.completeSpace_coe
  have : CompleteSpace (LinearMap.range (Q : E →ₗ[ℂ] E)) := hQ.isClosed_range.completeSpace_coe
  have hcomp' : IsCompactOperator (Q - P) := by
    simpa [neg_sub] using hcomp.neg
  exact ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one
    (isCompactOperator_projPairMap_comp_sub_one hP hQ hcomp)
    (isCompactOperator_projPairMap_comp_sub_one hQ hP hcomp')

/-- If `P` and `Q` are star projections on a complex Hilbert space and `(P - Q) ^ (2 * m + 1)`
is compact, then `projPairMap P Q` is a Fredholm operator. -/
theorem isFredholm_projPairMap_of_isCompactOperator_pow_odd {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) {m : ℕ}
    (hcomp : IsCompactOperator ((P - Q) ^ (2 * m + 1))) :
    ContinuousLinearMap.IsFredholm (ContinuousLinearMap.projPairMap P Q) :=
  hP.isFredholm_projPairMap_of_isCompactOperator hQ
    (ContinuousLinearMap.isCompactOperator_of_isCompactOperator_pow_odd
      (hP.isSelfAdjoint.sub hQ.isSelfAdjoint) hcomp)

/-- If `P` and `Q` are star projections on a complex Hilbert space and `(P - Q) ^ (2 * m + 1)`
is trace-class, then `projPairMap P Q` is a Fredholm operator. -/
theorem isFredholm_projPairMap {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) {m : ℕ}
    (htrace : (P - Q) ^ (2 * m + 1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule) :
    ContinuousLinearMap.IsFredholm (ContinuousLinearMap.projPairMap P Q) := by
  have hfin : ((P - Q) ^ (2 * m + 1)).nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using htrace
  exact hP.isFredholm_projPairMap_of_isCompactOperator_pow_odd hQ
    (ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top hfin)

end Fredholm

section IndexFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma sq_sub_add_sq_add_sub_one {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (P - Q) ^ 2 + (P + Q - 1) ^ 2 = 1 := by
  have hP2 : P * P = P := hP.isIdempotentElem
  have hQ2 : Q * Q = Q := hQ.isIdempotentElem
  rw [sq, sq]
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hP2, hQ2]
  abel

private lemma sub_mul_add_sub_one_add {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    (P - Q) * (P + Q - 1) + (P + Q - 1) * (P - Q) = 0 := by
  have hP2 : P * P = P := hP.isIdempotentElem
  have hQ2 : Q * Q = Q := hQ.isIdempotentElem
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hP2, hQ2]
  abel

private lemma norm_sq_sub_add_norm_sq_add_sub_one {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (x : E) :
    ‖(P - Q) x‖ ^ 2 + ‖(P + Q - 1) x‖ ^ 2 = ‖x‖ ^ 2 := by
  let A : E →L[ℂ] E := P - Q
  let B : E →L[ℂ] E := P + Q - 1
  have hA : IsSelfAdjoint A := hP.isSelfAdjoint.sub hQ.isSelfAdjoint
  have hB : IsSelfAdjoint B := (hP.isSelfAdjoint.add hQ.isSelfAdjoint).sub (.one _)
  have hAsym : (A : E →ₗ[ℂ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA
  have hBsym : (B : E →ₗ[ℂ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hB
  have hsum : A (A x) + B (B x) = x := by
    have h1 := DFunLike.congr_fun (sq_sub_add_sq_add_sub_one hP hQ) x
    simpa [A, B, sq, mul_apply_eq_comp] using h1
  have hc : ⟪A x, A x⟫_ℂ + ⟪B x, B x⟫_ℂ = ⟪x, x⟫_ℂ := by
    have hAA : ⟪A (A x), x⟫_ℂ = ⟪A x, A x⟫_ℂ := hAsym (A x) x
    have hBB : ⟪B (B x), x⟫_ℂ = ⟪B x, B x⟫_ℂ := hBsym (B x) x
    rw [← hAA, ← hBB, ← inner_add_left, hsum]
  simp only [inner_self_eq_norm_sq_to_K] at hc
  exact_mod_cast hc

private lemma mem_eigenspace_sub_one_iff {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (v : E) :
    v ∈ Module.End.eigenspace ((P - Q : E →L[ℂ] E) : Module.End ℂ E) 1 ↔
      P v = v ∧ Q v = 0 := by
  rw [Module.End.mem_eigenspace_iff, one_smul]
  constructor
  · intro hv
    have hnorm := norm_sq_sub_add_norm_sq_add_sub_one hP hQ v
    have hv' : (P - Q) v = v := hv
    rw [hv'] at hnorm
    have hB0 : ‖(P + Q - 1) v‖ ^ 2 = 0 := by linarith
    have hB : (P + Q - 1) v = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hB0)
    simp only [sub_apply, add_apply, one_apply_eq_self] at hv' hB
    have h2Q : (2 : ℂ) • Q v = 0 := by
      calc (2 : ℂ) • Q v = (P v + Q v - v) - (P v - Q v - v) := by
            rw [two_smul]; abel
        _ = 0 - 0 := by rw [hB, sub_eq_zero.2 hv']
        _ = 0 := sub_zero 0
    have hQv : Q v = 0 := (smul_eq_zero.1 h2Q).resolve_left two_ne_zero
    have hPv : P v = v := by simpa [hQv] using hv'
    exact ⟨hPv, hQv⟩
  · rintro ⟨hPv, hQv⟩
    simp [hPv, hQv]

private noncomputable def eigenspaceOneEquivKer {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    Module.End.eigenspace ((P - Q : E →L[ℂ] E) : Module.End ℂ E) 1 ≃ₗ[ℂ]
      LinearMap.ker ((ContinuousLinearMap.projPairMap Q P :
        LinearMap.range (P : E →ₗ[ℂ] E) →L[ℂ] LinearMap.range (Q : E →ₗ[ℂ] E)) :
        LinearMap.range (P : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range (Q : E →ₗ[ℂ] E)) where
  toFun v := ⟨⟨v.val, ⟨v.val, ((mem_eigenspace_sub_one_iff hP hQ v.val).1 v.property).1⟩⟩, by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    ext
    simp [((mem_eigenspace_sub_one_iff hP hQ v.val).1 v.property).2]⟩
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Subtype.ext rfl)
  invFun w := ⟨(w.val : E), (mem_eigenspace_sub_one_iff hP hQ (w.val : E)).2
    ⟨ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP.isIdempotentElem w.val, by
      have hw : ContinuousLinearMap.projPairMap Q P w.val = 0 := w.property
      have hw' := congrArg (fun z : LinearMap.range (Q : E →ₗ[ℂ] E) ↦ (z : E)) hw
      rwa [ContinuousLinearMap.coe_projPairMap_apply, ZeroMemClass.coe_zero] at hw'⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private noncomputable def eigenspaceNegOneEquivEigenspaceOne (P Q : E →L[ℂ] E) :
    Module.End.eigenspace ((P - Q : E →L[ℂ] E) : Module.End ℂ E) (-1) ≃ₗ[ℂ]
      Module.End.eigenspace ((Q - P : E →L[ℂ] E) : Module.End ℂ E) 1 where
  toFun v := ⟨v.val, by
    have hv := Module.End.mem_eigenspace_iff.1 v.property
    rw [Module.End.mem_eigenspace_iff, one_smul]
    change (Q - P) v.val = v.val
    change (P - Q) v.val = (-1 : ℂ) • v.val at hv
    rw [← neg_sub, neg_apply, hv, neg_one_smul, neg_neg]⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun w := ⟨w.val, by
    have hw := Module.End.mem_eigenspace_iff.1 w.property
    rw [Module.End.mem_eigenspace_iff, neg_one_smul]
    change (P - Q) w.val = -w.val
    change (Q - P) w.val = (1 : ℂ) • w.val at hw
    rw [one_smul] at hw
    rw [← neg_sub, neg_apply, hw]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def eigenspaceEquivNegOfIoo {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Module.End.eigenspace ((P - Q : E →L[ℂ] E) : Module.End ℂ E) (r : ℂ) ≃ₗ[ℂ]
      Module.End.eigenspace ((P - Q : E →L[ℂ] E) : Module.End ℂ E) (-(r : ℂ)) where
  toFun v := ⟨(P + Q - 1) v.val, by
    rw [Module.End.mem_eigenspace_iff]
    have hv : (P - Q) v.val = (r : ℂ) • v.val := Module.End.mem_eigenspace_iff.1 v.property
    have hAB := DFunLike.congr_fun (sub_mul_add_sub_one_add hP hQ) v.val
    simp only [add_apply, mul_apply_eq_comp, zero_apply] at hAB
    have hAB' : (P - Q) ((P + Q - 1) v.val) = -((P + Q - 1) ((P - Q) v.val)) :=
      eq_neg_of_add_eq_zero_left hAB
    change (P - Q) ((P + Q - 1) v.val) = -(r : ℂ) • (P + Q - 1) v.val
    rw [hAB', hv, map_smul, ← neg_smul]⟩
  map_add' x y := Subtype.ext ((P + Q - 1).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((P + Q - 1).map_smul c x.val)
  invFun w := ⟨(1 - (r : ℂ) ^ 2)⁻¹ • (P + Q - 1) w.val, by
    rw [Module.End.mem_eigenspace_iff]
    have hw : (P - Q) w.val = -(r : ℂ) • w.val := Module.End.mem_eigenspace_iff.1 w.property
    have hAB := DFunLike.congr_fun (sub_mul_add_sub_one_add hP hQ) w.val
    simp only [add_apply, mul_apply_eq_comp, zero_apply] at hAB
    have hAB' : (P - Q) ((P + Q - 1) w.val) = -((P + Q - 1) ((P - Q) w.val)) :=
      eq_neg_of_add_eq_zero_left hAB
    change (P - Q) ((1 - (r : ℂ) ^ 2)⁻¹ • (P + Q - 1) w.val) =
      (r : ℂ) • ((1 - (r : ℂ) ^ 2)⁻¹ • (P + Q - 1) w.val)
    rw [map_smul, hAB', hw, map_smul, ← neg_smul, neg_neg, smul_comm]⟩
  left_inv v := Subtype.ext <| by
    have hv : (P - Q) v.val = (r : ℂ) • v.val := Module.End.mem_eigenspace_iff.1 v.property
    have hsq := DFunLike.congr_fun (sq_sub_add_sq_add_sub_one hP hQ) v.val
    simp only [add_apply, sq, mul_apply_eq_comp, one_apply_eq_self] at hsq
    have hBB : (P + Q - 1) ((P + Q - 1) v.val) = (1 - (r : ℂ) ^ 2) • v.val := by
      have hAA : (P - Q) ((P - Q) v.val) = ((r : ℂ) ^ 2) • v.val := by
        rw [hv, map_smul, hv, smul_smul, sq]
      calc (P + Q - 1) ((P + Q - 1) v.val)
          = v.val - (P - Q) ((P - Q) v.val) := eq_sub_of_add_eq' hsq
        _ = (1 : ℂ) • v.val - ((r : ℂ) ^ 2) • v.val := by rw [hAA, one_smul]
        _ = (1 - (r : ℂ) ^ 2) • v.val := (sub_smul 1 ((r : ℂ) ^ 2) v.val).symm
    have hc : (1 - (r : ℂ) ^ 2) ≠ 0 := by
      have hr' : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
      exact_mod_cast hr'
    dsimp
    rw [hBB, inv_smul_smul₀ hc]
  right_inv w := Subtype.ext <| by
    have hw : (P - Q) w.val = -(r : ℂ) • w.val := Module.End.mem_eigenspace_iff.1 w.property
    have hsq := DFunLike.congr_fun (sq_sub_add_sq_add_sub_one hP hQ) w.val
    simp only [add_apply, sq, mul_apply_eq_comp, one_apply_eq_self] at hsq
    have hBB : (P + Q - 1) ((P + Q - 1) w.val) = (1 - (r : ℂ) ^ 2) • w.val := by
      have hAA : (P - Q) ((P - Q) w.val) = ((r : ℂ) ^ 2) • w.val := by
        rw [hw, map_smul, hw, smul_smul, neg_mul_neg, sq]
      calc (P + Q - 1) ((P + Q - 1) w.val)
          = w.val - (P - Q) ((P - Q) w.val) := eq_sub_of_add_eq' hsq
        _ = (1 : ℂ) • w.val - ((r : ℂ) ^ 2) • w.val := by rw [hAA, one_smul]
        _ = (1 - (r : ℂ) ^ 2) • w.val := (sub_smul 1 ((r : ℂ) ^ 2) w.val).symm
    have hc : (1 - (r : ℂ) ^ 2) ≠ 0 := by
      have hr' : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
      exact_mod_cast hr'
    dsimp
    rw [map_smul, hBB, inv_smul_smul₀ hc]

private lemma finite_eigenFiber {s : Type*} (nu : s → ℂ) {m : ℕ}
    (hs_summ : Summable fun x : s ↦ ‖(nu x) ^ (2 * m + 1)‖) {μ : ℂ} (hμ : μ ≠ 0) :
    {x : s | nu x = μ}.Finite := by
  have hpos : 0 < ‖μ ^ (2 * m + 1)‖ := norm_pos_iff.2 (pow_ne_zero _ hμ)
  have hlt := hs_summ.tendsto_cofinite_zero.eventually_lt_const hpos
  refine (hlt : {x : s | ¬ ‖(nu x) ^ (2 * m + 1)‖ < ‖μ ^ (2 * m + 1)‖}.Finite).subset ?_
  intro x hx
  rw [Set.mem_ofPred_eq] at hx
  simp [hx]

omit [CompleteSpace E] in
private lemma finrank_eigenspace_eq_card {A : E →L[ℂ] E} (hA_symm : (A : E →ₗ[ℂ] E).IsSymmetric)
    {s : Set E} (b : HilbertBasis s ℂ E) (hb_coe : ⇑b = ((↑) : s → E)) (nu : s → ℂ)
    (hev : ∀ x : s, Module.End.HasEigenvector (A : Module.End ℂ E) (nu x) (x : E)) {m : ℕ}
    (hs_summ : Summable fun x : s ↦ ‖(nu x) ^ (2 * m + 1)‖) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace (A : Module.End ℂ E) μ) =
      Nat.card {x : s // nu x = μ} := by
  have hfin : {x : s | nu x = μ}.Finite := finite_eigenFiber nu hs_summ hμ
  let _ : Fintype {x : s // nu x = μ} := hfin.fintype
  let v : {x : s // nu x = μ} → Module.End.eigenspace (A : Module.End ℂ E) μ :=
    fun x ↦ ⟨(x.val : E), by
      have hx := Module.End.mem_eigenspace_iff.1 (hev x.val).1
      exact Module.End.mem_eigenspace_iff.2 (hx.trans (congrArg (· • (x.val : E)) x.property))⟩
  have hv_orth : Orthonormal ℂ v := by
    refine ⟨fun x ↦ ?_, fun _ _ hxy ↦ ?_⟩
    · dsimp [v]
      rw [← hb_coe]
      exact b.orthonormal.1 x.val
    · simp only [Submodule.coe_inner, v]
      rw [← hb_coe]
      exact b.orthonormal.2 (fun h ↦ hxy (Subtype.ext h))
  have hli : LinearIndependent ℂ v := hv_orth.linearIndependent
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro y _
    have hcoeff : ∀ i : s, nu i ≠ μ → b.repr (y : E) i = 0 := by
      intro i hi
      have hbi : (A : E →ₗ[ℂ] E) (b i) = nu i • b i := by
        rw [hb_coe]
        exact Module.End.mem_eigenspace_iff.1 (hev i).1
      have hy : (A : E →ₗ[ℂ] E) (y : E) = μ • (y : E) := Module.End.mem_eigenspace_iff.1 y.property
      have hinner := hA_symm.inner_sub_apply_of_apply_eq_smul_of_apply_eq_smul hbi hy
      simp only [sub_self, LinearMap.zero_apply, inner_zero_right] at hinner
      have hzero : ⟪b i, (y : E)⟫_ℂ = 0 :=
        (mul_eq_zero.1 hinner.symm).resolve_left (sub_ne_zero.2 hi.symm)
      rwa [b.repr_apply_apply]
    have hy_repr : (y : E) = ∑' i : s, b.repr (y : E) i • b i :=
      (b.hasSum_repr (y : E)).tsum_eq.symm
    have hy_sum : (y : E) = ∑ i ∈ hfin.toFinset, b.repr (y : E) i • b i := by
      conv_lhs => rw [hy_repr]
      refine tsum_eq_sum fun i hi ↦ ?_
      have hi' : nu i ≠ μ := by simpa [hfin.mem_toFinset] using hi
      simp [hcoeff i hi']
    let e : {x : s // nu x = μ} ≃ ↥hfin.toFinset :=
      Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset.symm
    have hy_eq : y = ∑ x : {x : s // nu x = μ}, b.repr (y : E) x.val • v x := by
      apply Subtype.ext
      have hy_coe : (y : E) = ∑ x : {x : s // nu x = μ}, b.repr (y : E) x.val • (v x : E) := by
        conv_lhs => rw [hy_sum]
        rw [← Finset.sum_coe_sort hfin.toFinset (fun i ↦ b.repr (y : E) i • b i),
          ← e.sum_comp]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [v, hb_coe, e]
      rw [Submodule.coe_sum]
      simpa using hy_coe
    rw [hy_eq]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Nat.card_eq_fintype_card]

private lemma tsum_fiber_abs_eq {s : Type*} (lam : s → ℝ) (m : ℕ) {r : ℝ} (hr : 0 < r)
    (hfin_pos : {x : s | lam x = r}.Finite) (hfin_neg : {x : s | lam x = -r}.Finite) :
    (∑' b : (fun x ↦ |lam x|) ⁻¹' {r}, (lam b.val) ^ (2 * m + 1)) =
      ((Nat.card {x : s // lam x = r} : ℝ) - (Nat.card {x : s // lam x = -r} : ℝ)) *
        r ^ (2 * m + 1) := by
  classical
  let _ : Fintype {x : s // lam x = r} := hfin_pos.fintype
  let _ : Fintype {x : s // lam x = -r} := hfin_neg.fintype
  let e : ({x : s // lam x = r} ⊕ {x : s // lam x = -r}) ≃ (fun x ↦ |lam x|) ⁻¹' {r} :=
    { toFun := Sum.elim
        (fun x ↦ ⟨x.val, by simp [Set.mem_preimage, x.property, abs_of_pos hr]⟩)
        (fun x ↦ ⟨x.val, by simp [Set.mem_preimage, x.property, abs_neg, abs_of_pos hr]⟩)
      invFun := fun b ↦
        if h : lam b.val = r then Sum.inl ⟨b.val, h⟩
        else Sum.inr ⟨b.val, (eq_or_eq_neg_of_abs_eq b.property).resolve_left h⟩
      left_inv := by
        rintro (x | x)
        · simp [x.property]
        · have hne : lam x.val ≠ r := by rw [x.property]; linarith
          simp [hne]
      right_inv := fun b ↦ Subtype.ext (by dsimp only; split_ifs <;> rfl) }
  rw [← e.tsum_eq, tsum_fintype, Fintype.sum_sum_type]
  have h1 : (∑ x : {x : s // lam x = r}, (lam x.val) ^ (2 * m + 1)) =
      (Nat.card {x : s // lam x = r} : ℝ) * r ^ (2 * m + 1) := by
    have hval : ∑ x : {x : s // lam x = r}, (lam x.val) ^ (2 * m + 1) =
        ∑ _x : {x : s // lam x = r}, r ^ (2 * m + 1) :=
      Finset.sum_congr rfl fun x _ ↦ congrArg (· ^ (2 * m + 1)) x.property
    rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have h2 : (∑ x : {x : s // lam x = -r}, (lam x.val) ^ (2 * m + 1)) =
      -((Nat.card {x : s // lam x = -r} : ℝ) * r ^ (2 * m + 1)) := by
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hval : ∑ x : {x : s // lam x = -r}, (lam x.val) ^ (2 * m + 1) =
        ∑ _x : {x : s // lam x = -r}, -(r ^ (2 * m + 1)) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [congrArg (· ^ (2 * m + 1)) x.property, hodd.neg_pow]
    rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg,
      Nat.card_eq_fintype_card]
  dsimp [e]
  rw [h1, h2]
  ring

/-- **Odd-power trace formula for the Fredholm index of a pair of star projections.**
If `P` and `Q` are star projections on a complex Hilbert space `E` such that
`(P - Q) ^ (2 * m + 1)` is trace-class, then
`((projPairMap P Q).index : ℂ) = -((P - Q) ^ (2 * m + 1)).operatorTrace`. -/
theorem index_projPairMap_eq_neg_operatorTrace_pow_odd {P Q : E →L[ℂ] E}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) {m : ℕ}
    (htrace : (P - Q) ^ (2 * m + 1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule) :
    ((ContinuousLinearMap.projPairMap P Q).index : ℂ) =
      -((P - Q) ^ (2 * m + 1)).operatorTrace := by
  let A : E →L[ℂ] E := P - Q
  have hA_sa : IsSelfAdjoint A := hP.isSelfAdjoint.sub hQ.isSelfAdjoint
  have hA_symm : (A : E →ₗ[ℂ] E).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hA_sa
  have hfin_pow : (A ^ (2 * m + 1)).nuclearENorm ≠ ∞ := by
    simpa [A, TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using htrace
  have hA_comp : IsCompactOperator A :=
    ContinuousLinearMap.isCompactOperator_of_isCompactOperator_pow_odd hA_sa
      (ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top hfin_pow)
  obtain ⟨s, b, nu, hb_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hA_comp hA_symm
  let lam : s → ℝ := fun x ↦ (nu x).re
  have hnu_re : ∀ x : s, ((lam x : ℝ) : ℂ) = nu x := fun x ↦
    Complex.conj_eq_iff_re.1
      (hA_symm.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev x)))
  have habs : ∀ x : s, |lam x| ≤ 1 := fun x ↦ by
    have hx_ne : (x : E) ≠ 0 := (hev x).2
    have hAx : A (x : E) = (lam x : ℂ) • (x : E) := by
      rw [hnu_re x]
      exact Module.End.mem_eigenspace_iff.1 (hev x).1
    have hnorm := norm_sq_sub_add_norm_sq_add_sub_one hP hQ (x : E)
    have hle : ‖A (x : E)‖ ^ 2 ≤ ‖(x : E)‖ ^ 2 := by
      change ‖A (x : E)‖ ^ 2 + ‖(P + Q - 1) (x : E)‖ ^ 2 = ‖(x : E)‖ ^ 2 at hnorm
      linarith [sq_nonneg ‖(P + Q - 1) (x : E)‖]
    rw [hAx, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hle
    have hpos : 0 < ‖(x : E)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx_ne)
    exact (sq_le_one_iff_abs_le_one (lam x)).1 (le_of_mul_le_mul_right (by simpa using hle) hpos)
  have hpow_eig : ∀ (k : ℕ) (x : s), (A ^ k) (b x) = (nu x) ^ k • b x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hb_coe]
      have h1 : A (x : E) = nu x • (x : E) := Module.End.mem_eigenspace_iff.1 (hev x).1
      rw [h1, smul_smul, ← pow_succ]
  have hdiag : ∀ x : s, ⟪b x, (A ^ (2 * m + 1)) (b x)⟫_ℂ = (nu x) ^ (2 * m + 1) := fun x ↦ by
    rw [hpow_eig (2 * m + 1) x, inner_smul_right]
    have hbb : ⟪b x, b x⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 x]
      simp
    rw [hbb, mul_one]
  have htr_tsum : (A ^ (2 * m + 1)).operatorTrace = ∑' x : s, (nu x) ^ (2 * m + 1) := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htrace b]
    exact tsum_congr hdiag
  have hs_norm : Summable fun x : s ↦ ‖(nu x) ^ (2 * m + 1)‖ := by
    have hsm := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass htrace b
    simpa only [A, hdiag] using hsm
  have hf_real : Summable fun x : s ↦ (lam x) ^ (2 * m + 1) := by
    refine .of_norm ?_
    refine hs_norm.congr fun x ↦ ?_
    rw [← hnu_re x, ← Complex.ofReal_pow, Complex.norm_real]
  have htr_real : (A ^ (2 * m + 1)).operatorTrace =
      ((∑' x : s, (lam x) ^ (2 * m + 1) : ℝ) : ℂ) := by
    rw [htr_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [← hnu_re x, ← Complex.ofReal_pow]
  have hfib_zero : ∀ r : ℝ, r ≠ 1 →
      (∑' b : (fun x ↦ |lam x|) ⁻¹' {r}, (lam b.val) ^ (2 * m + 1)) = 0 := by
    intro r hr_ne
    rcases le_or_gt r 0 with hr0 | hr0
    · rcases eq_or_lt_of_le hr0 with rfl | hr_neg
      · have h0 : ∀ y : (fun x ↦ |lam x|) ⁻¹' {0}, (lam y.val) ^ (2 * m + 1) = 0 := fun y ↦ by
          have hlam0 : lam y.val = 0 := abs_eq_zero.1 y.property
          simp [hlam0]
        simp_rw [h0]
        exact tsum_zero
      · have : IsEmpty ((fun x ↦ |lam x|) ⁻¹' {r}) :=
          ⟨fun y ↦ absurd (y.property ▸ abs_nonneg (lam y.val)) (not_le_of_gt hr_neg)⟩
        exact tsum_empty
    · rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
      · have hIoo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, hr_lt⟩
        have hfin_pos : {x : s | lam x = r}.Finite := by
          have : {x : s | lam x = r} = {x : s | nu x = (r : ℂ)} := by
            ext x
            simp only [Set.mem_ofPred_eq]
            rw [← hnu_re x]
            exact_mod_cast Iff.rfl
          rw [this]
          exact finite_eigenFiber nu hs_norm (Complex.ofReal_ne_zero.2 hr0.ne')
        have hfin_neg : {x : s | lam x = -r}.Finite := by
          have : {x : s | lam x = -r} = {x : s | nu x = -(r : ℂ)} := by
            ext x
            simp only [Set.mem_ofPred_eq]
            rw [← hnu_re x, ← Complex.ofReal_neg]
            exact_mod_cast Iff.rfl
          rw [this]
          exact finite_eigenFiber nu hs_norm
            (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hr0.ne'))
        rw [tsum_fiber_abs_eq lam m hr0 hfin_pos hfin_neg]
        have hcard_eq : Nat.card {x : s // lam x = r} = Nat.card {x : s // lam x = -r} := by
          have h1 : Nat.card {x : s // lam x = r} = Nat.card {x : s // nu x = (r : ℂ)} :=
            Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
              rw [← hnu_re x]; exact_mod_cast Iff.rfl)
          have h2 : Nat.card {x : s // lam x = -r} =
              Nat.card {x : s // nu x = -(r : ℂ)} :=
            Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
              rw [← hnu_re x, ← Complex.ofReal_neg]; exact_mod_cast Iff.rfl)
          rw [h1, h2,
            ← finrank_eigenspace_eq_card hA_symm b hb_coe nu hev hs_norm
              (Complex.ofReal_ne_zero.2 hr0.ne'),
            ← finrank_eigenspace_eq_card hA_symm b hb_coe nu hev hs_norm
              (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hr0.ne'))]
          exact (eigenspaceEquivNegOfIoo hP hQ hIoo).finrank_eq
        rw [hcard_eq, sub_self, zero_mul]
      · have : IsEmpty ((fun x ↦ |lam x|) ⁻¹' {r}) :=
          ⟨fun y ↦ absurd (y.property ▸ habs y.val) (not_le_of_gt hr_gt)⟩
        exact tsum_empty
  have hfin_one : {x : s | lam x = 1}.Finite := by
    have : {x : s | lam x = 1} = {x : s | nu x = (1 : ℂ)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [← hnu_re x, ← Complex.ofReal_one]
      exact_mod_cast Iff.rfl
    rw [this]
    exact finite_eigenFiber nu hs_norm one_ne_zero
  have hfin_neg_one : {x : s | lam x = -1}.Finite := by
    have : {x : s | lam x = -1} = {x : s | nu x = (-1 : ℂ)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [← hnu_re x, ← Complex.ofReal_one, ← Complex.ofReal_neg]
      exact_mod_cast Iff.rfl
    rw [this]
    exact finite_eigenFiber nu hs_norm (neg_ne_zero.2 one_ne_zero)
  have hsum_eq : (∑' x : s, (lam x) ^ (2 * m + 1)) =
      (Nat.card {x : s // lam x = 1} : ℝ) - (Nat.card {x : s // lam x = -1} : ℝ) := by
    rw [← (hf_real.hasSum.tsum_fiberwise (fun x ↦ |lam x|)).tsum_eq,
      tsum_eq_single (1 : ℝ) hfib_zero,
      tsum_fiber_abs_eq lam m one_pos hfin_one hfin_neg_one, one_pow, mul_one]
  have hdim1 : Nat.card {x : s // lam x = 1} =
      Module.finrank ℂ (LinearMap.ker ((ContinuousLinearMap.projPairMap Q P :
        LinearMap.range (P : E →ₗ[ℂ] E) →L[ℂ] LinearMap.range (Q : E →ₗ[ℂ] E)) :
        LinearMap.range (P : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range (Q : E →ₗ[ℂ] E))) := by
    have h1 : Nat.card {x : s // lam x = 1} = Nat.card {x : s // nu x = (1 : ℂ)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
        rw [← hnu_re x, ← Complex.ofReal_one]; exact_mod_cast Iff.rfl)
    rw [h1, ← finrank_eigenspace_eq_card hA_symm b hb_coe nu hev hs_norm one_ne_zero]
    exact (eigenspaceOneEquivKer hP hQ).finrank_eq
  have hdim_neg1 : Nat.card {x : s // lam x = -1} =
      Module.finrank ℂ (LinearMap.ker ((ContinuousLinearMap.projPairMap P Q :
        LinearMap.range (Q : E →ₗ[ℂ] E) →L[ℂ] LinearMap.range (P : E →ₗ[ℂ] E)) :
        LinearMap.range (Q : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range (P : E →ₗ[ℂ] E))) := by
    have h1 : Nat.card {x : s // lam x = -1} = Nat.card {x : s // nu x = (-1 : ℂ)} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
        rw [← hnu_re x, ← Complex.ofReal_one, ← Complex.ofReal_neg]
        exact_mod_cast Iff.rfl)
    rw [h1, ← finrank_eigenspace_eq_card hA_symm b hb_coe nu hev hs_norm
      (neg_ne_zero.2 one_ne_zero)]
    exact ((eigenspaceNegOneEquivEigenspaceOne P Q).trans
      (eigenspaceOneEquivKer hQ hP)).finrank_eq
  have : CompleteSpace (LinearMap.range (P : E →ₗ[ℂ] E)) := hP.isClosed_range.completeSpace_coe
  have : CompleteSpace (LinearMap.range (Q : E →ₗ[ℂ] E)) := hQ.isClosed_range.completeSpace_coe
  have hfred := hP.isFredholm_projPairMap hQ htrace
  have hcoker_eq : Module.finrank ℂ
      (LinearMap.range (P : E →ₗ[ℂ] E) ⧸
        LinearMap.range ((ContinuousLinearMap.projPairMap P Q :
          LinearMap.range (Q : E →ₗ[ℂ] E) →L[ℂ] LinearMap.range (P : E →ₗ[ℂ] E)) :
          LinearMap.range (Q : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range (P : E →ₗ[ℂ] E))) =
      Module.finrank ℂ (LinearMap.ker ((ContinuousLinearMap.projPairMap Q P :
        LinearMap.range (P : E →ₗ[ℂ] E) →L[ℂ] LinearMap.range (Q : E →ₗ[ℂ] E)) :
        LinearMap.range (P : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range (Q : E →ₗ[ℂ] E))) := by
    have he := ContinuousLinearMap.cokerEquivKerAdjoint
      (ContinuousLinearMap.projPairMap P Q) hfred.isClosed_range
    rw [ContinuousLinearMap.adjoint_projPairMap hP hQ] at he
    exact he.toLinearEquiv.finrank_eq
  rw [ContinuousLinearMap.index_eq_finrank_sub, hcoker_eq]
  push_cast
  rw [htr_real, hsum_eq, hdim1, hdim_neg1]
  push_cast
  ring

end IndexFormula

section ProjConj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private noncomputable def rangeConjEquiv (P : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) :
    LinearMap.range (P : E →ₗ[ℂ] E) ≃L[ℂ]
      LinearMap.range ((U.conjStarAlgEquiv P : E →L[ℂ] E) : E →ₗ[ℂ] E) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (((U : E →L[ℂ] E).comp (LinearMap.range (P : E →ₗ[ℂ] E)).subtypeL).codRestrict _
      fun x ↦ by
        obtain ⟨z, hz⟩ := x.property
        refine ⟨U z, ?_⟩
        change U (P (U.symm (U z))) = U x.val
        rw [U.symm_apply_apply]
        exact congrArg U hz)
    ((((U.symm : E →L[ℂ] E)).comp
      (LinearMap.range ((U.conjStarAlgEquiv P : E →L[ℂ] E) : E →ₗ[ℂ] E)).subtypeL).codRestrict _
      fun y ↦ by
        obtain ⟨w, hw⟩ := y.property
        refine ⟨U.symm w, ?_⟩
        have hw' : U (P (U.symm w)) = y.val := hw
        simpa using congrArg U.symm hw')
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext (U.apply_symm_apply y.val))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext (U.symm_apply_apply x.val))

private lemma projConjMap_eq_projPairMap_comp (P : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) :
    ContinuousLinearMap.projConjMap P U =
      (ContinuousLinearMap.projPairMap P (U.conjStarAlgEquiv P)).comp
        (rangeConjEquiv P U : LinearMap.range (P : E →ₗ[ℂ] E) →L[ℂ]
          LinearMap.range ((U.conjStarAlgEquiv P : E →L[ℂ] E) : E →ₗ[ℂ] E)) := by
  ext x
  rfl

/-- If `P` is a star projection on a complex Hilbert space `E`, `U` is a unitary automorphism
of `E`, and `(U.conjStarAlgEquiv P - P) ^ (2 * m + 1)` is trace-class, then `projConjMap P U`
is Fredholm. -/
theorem isFredholm_projConjMap {P : E →L[ℂ] E} (hP : IsStarProjection P)
    (U : E ≃ₗᵢ[ℂ] E) {m : ℕ}
    (htrace : (U.conjStarAlgEquiv P - P) ^ (2 * m + 1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule) :
    ContinuousLinearMap.IsFredholm (ContinuousLinearMap.projConjMap P U) := by
  have hQ : IsStarProjection (U.conjStarAlgEquiv P) := hP.map U.conjStarAlgEquiv
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have htrace' : (P - U.conjStarAlgEquiv P) ^ (2 * m + 1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule := by
    rw [← neg_sub (U.conjStarAlgEquiv P) P, hodd.neg_pow]
    exact Submodule.neg_mem _ htrace
  rw [projConjMap_eq_projPairMap_comp P U]
  exact (hP.isFredholm_projPairMap hQ htrace').comp_equiv (rangeConjEquiv P U)

/-- **Odd-power trace formula for `projConjMap P U`.** Under the trace-class hypothesis on an odd
power of `U.conjStarAlgEquiv P - P`,
`((projConjMap P U).index : ℂ) = ((U.conjStarAlgEquiv P - P) ^ (2 * m + 1)).operatorTrace`. -/
theorem index_projConjMap_eq_operatorTrace_pow_odd {P : E →L[ℂ] E} (hP : IsStarProjection P)
    (U : E ≃ₗᵢ[ℂ] E) {m : ℕ}
    (htrace : (U.conjStarAlgEquiv P - P) ^ (2 * m + 1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule) :
    ((ContinuousLinearMap.projConjMap P U).index : ℂ) =
      ((U.conjStarAlgEquiv P - P) ^ (2 * m + 1)).operatorTrace := by
  have hQ : IsStarProjection (U.conjStarAlgEquiv P) := hP.map U.conjStarAlgEquiv
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  have hpow_neg : (P - U.conjStarAlgEquiv P) ^ (2 * m + 1) =
      -((U.conjStarAlgEquiv P - P) ^ (2 * m + 1)) := by
    rw [← neg_sub (U.conjStarAlgEquiv P) P, hodd.neg_pow]
  have htrace' : (P - U.conjStarAlgEquiv P) ^ (2 * m + 1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge E E).finiteSubmodule := by
    rw [hpow_neg]
    exact Submodule.neg_mem _ htrace
  rw [projConjMap_eq_projPairMap_comp P U, ContinuousLinearMap.index_comp_equiv,
    hP.index_projPairMap_eq_neg_operatorTrace_pow_odd hQ htrace', hpow_neg,
    ContinuousLinearMap.operatorTrace_neg, neg_neg]

end ProjConj

section L2ShiftWitness

private noncomputable def l2IntIciProj : ℓ^2(ℤ, ℂ) →L[ℂ] ℓ^2(ℤ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨(Set.Ici (0 : ℤ)).indicator x, (lp.memℓp x).indicator_comp (Set.injOn_id _)⟩
      map_add' := fun x y ↦ by
        ext k
        simp only [lp.coe_mk, FunLike.coe_add, Pi.add_apply, Set.indicator_apply, Set.mem_Ici]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext k
        simp only [lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
          Set.mem_Ici, RingHom.id_apply]
        split_ifs <;> simp }
    1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp (Set.injOn_id _) fun _ ↦ rfl

private lemma l2IntIciProj_apply (x : ℓ^2(ℤ, ℂ)) (k : ℤ) :
    l2IntIciProj x k = if 0 ≤ k then x k else 0 := by
  simp [l2IntIciProj, Set.indicator_apply]

private lemma isStarProjection_l2IntIciProj : IsStarProjection l2IntIciProj where
  isIdempotentElem := by
    ext x k
    simp only [mul_apply_eq_comp, l2IntIciProj_apply]
    split_ifs <;> simp
  isSelfAdjoint := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [ContinuousLinearMap.coe_coe, lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [l2IntIciProj_apply]
    split_ifs <;> simp

private lemma memℓp_sub_one (x : ℓ^2(ℤ, ℂ)) :
    Memℓp (fun k : ℤ ↦ x (k - 1)) 2 :=
  memℓp_gen ((Equiv.subRight (1 : ℤ)).summable_iff.2
    ((lp.memℓp x).summable (by norm_num)))

private lemma memℓp_add_one (x : ℓ^2(ℤ, ℂ)) :
    Memℓp (fun k : ℤ ↦ x (k + 1)) 2 :=
  memℓp_gen ((Equiv.addRight (1 : ℤ)).summable_iff.2
    ((lp.memℓp x).summable (by norm_num)))

private noncomputable def l2IntRightShift : ℓ^2(ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ^2(ℤ, ℂ) where
  toFun := fun x ↦ ⟨fun k ↦ x (k - 1), memℓp_sub_one x⟩
  invFun := fun x ↦ ⟨fun k ↦ x (k + 1), memℓp_add_one x⟩
  map_add' := fun _ _ ↦ by ext; rfl
  map_smul' := fun _ _ ↦ by ext; rfl
  left_inv := fun _ ↦ by ext k; simp
  right_inv := fun _ ↦ by ext k; simp
  norm_map' := fun x ↦ by
    refine le_antisymm ?_ ?_
    · exact lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
        (g := fun k : ℤ ↦ k - 1) (fun _ _ _ _ h ↦ by simpa using h) fun _ ↦ by simp
    · exact lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
        (f := ⟨fun k ↦ x (k - 1), memℓp_sub_one x⟩)
        (g := fun k : ℤ ↦ k + 1) (fun _ _ _ _ h ↦ by simpa using h) fun k ↦ by simp

/-- **Bilateral shift witness on `ℓ²(ℤ, ℂ)`.** For the orthogonal projection `P` onto `ℓ²(ℕ)` and
the bilateral right shift `U`, `U P U† - P` is rank-one trace-class and both
`projPairMap P (U P U†)` and `projConjMap P U` are Fredholm of index `-1`. -/
theorem exists_l2Int_projPair_projConj_index_eq_neg_one :
    ∃ (P : ℓ^2(ℤ, ℂ) →L[ℂ] ℓ^2(ℤ, ℂ)) (U : ℓ^2(ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ^2(ℤ, ℂ)),
      IsStarProjection P ∧
      (U.conjStarAlgEquiv P - P) ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          ℓ^2(ℤ, ℂ) ℓ^2(ℤ, ℂ)).finiteSubmodule ∧
      ContinuousLinearMap.IsFredholm
        (ContinuousLinearMap.projPairMap P (U.conjStarAlgEquiv P)) ∧
      ContinuousLinearMap.IsFredholm (ContinuousLinearMap.projConjMap P U) ∧
      (ContinuousLinearMap.projPairMap P (U.conjStarAlgEquiv P)).index = -1 ∧
      (ContinuousLinearMap.projConjMap P U).index = -1 := by
  let P := l2IntIciProj
  let U := l2IntRightShift
  let Q := U.conjStarAlgEquiv P
  let e0 : ℓ^2(ℤ, ℂ) := lp.single 2 (0 : ℤ) (1 : ℂ)
  have he0_norm : ‖e0‖ = 1 := by
    simp [e0, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hP : IsStarProjection P := isStarProjection_l2IntIciProj
  have hQ : IsStarProjection Q := hP.map U.conjStarAlgEquiv
  have hdiff : P - Q = rankOne ℂ e0 e0 := by
    ext x k
    have hQx : Q x k = if 1 ≤ k then x k else 0 := by
      change l2IntIciProj (U.symm x) (k - 1) = _
      rw [l2IntIciProj_apply]
      have hsym : (U.symm x) (k - 1) = x k := by
        change x (k - 1 + 1) = x k
        simp
      rw [hsym]
      congr 1
      exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    have hrk : rankOne ℂ e0 e0 x k = if k = 0 then x 0 else 0 := by
      dsimp only [e0]
      rw [rankOne_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        lp.inner_single_left, lp.single_apply, Pi.single_apply]
      simp
    rw [sub_apply, FunLike.coe_sub, Pi.sub_apply, l2IntIciProj_apply, hQx, hrk]
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hiff : (0 ≤ k) ↔ (1 ≤ k) := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      simp [hk0, hiff]
  have hQP_eq : Q - P = -(rankOne ℂ e0 e0) := by
    rw [← hdiff, neg_sub]
  have htrace_neg : (Q - P) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        ℓ^2(ℤ, ℂ) ℓ^2(ℤ, ℂ)).finiteSubmodule := by
    rw [hQP_eq]
    exact Submodule.neg_mem _ (ContinuousLinearMap.rankOne_mem_traceClass e0 e0)
  have htrace_pos : (P - Q) ^ (2 * 0 + 1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        ℓ^2(ℤ, ℂ) ℓ^2(ℤ, ℂ)).finiteSubmodule := by
    rw [Nat.mul_zero, zero_add, pow_one, hdiff]
    exact ContinuousLinearMap.rankOne_mem_traceClass (𝕜 := ℂ) e0 e0
  have htrace_pow : (Q - P) ^ (2 * 0 + 1) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        ℓ^2(ℤ, ℂ) ℓ^2(ℤ, ℂ)).finiteSubmodule := by
    simpa using htrace_neg
  have hfred_pair := hP.isFredholm_projPairMap hQ htrace_pos
  have hfred_conj := hP.isFredholm_projConjMap U htrace_pow
  have htr_rank : (rankOne ℂ e0 e0).operatorTrace = 1 := by
    simp [ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, he0_norm]
  have hidx_pair : (ContinuousLinearMap.projPairMap P Q).index = -1 := by
    have hc := hP.index_projPairMap_eq_neg_operatorTrace_pow_odd hQ htrace_pos
    simp only [Nat.mul_zero, zero_add, pow_one, hdiff, htr_rank] at hc
    exact Int.cast_inj.1 (by simpa using hc)
  have hidx_conj : (ContinuousLinearMap.projConjMap P U).index = -1 := by
    have hc := hP.index_projConjMap_eq_operatorTrace_pow_odd U htrace_pow
    change ((ContinuousLinearMap.projConjMap P U).index : ℂ) =
      ((Q - P) ^ (2 * 0 + 1)).operatorTrace at hc
    simp only [Nat.mul_zero, zero_add, pow_one, hQP_eq, ContinuousLinearMap.operatorTrace_neg,
      htr_rank] at hc
    exact Int.cast_inj.1 (by simpa using hc)
  exact ⟨P, U, hP, htrace_neg, hfred_pair, hfred_conj, hidx_pair, hidx_conj⟩

end L2ShiftWitness

end IsStarProjection
