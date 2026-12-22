/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.RangeFunction.Basic

import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Helson Projection, Bilateral Shift Commutant, Bownik–Ross, and Bownik–Iverson

Establishes Helson's projection formula (`RangeFunction.rangeFunctionProjection`,
`RangeFunction.rangeFunctionProjection_eq_starProjection`,
`RangeFunction.starProjection_rangeFunctionSubmodule_ae`), Radjavi–Rosenthal's characterization of
self-adjoint, normal, projection, isometric, and unitary operator-valued multipliers and of the
commutant of the bilateral shift on $L^2(\mathbb{T}; K)$
(`RangeFunction.commute_bilateralShift_iff_exists_opValuedMul`,
`RangeFunction.exists_isOperatorValuedSymbol_opValuedMul_eq_and_norm_le`), Helson's and
Bownik–Ross's classification of bilateral-shift reducing subspaces
(`RangeFunction.isReducing_bilateralShift_iff_exists_measurableRangeFunction`,
`RangeFunction.rangeFunctionSubmodule_eq_iff_ae`,
`RangeFunction.rangeFunctionSubmodule_span_closure_eq_of_bilateralShift_span`,
`RangeFunction.rangeFunctionSubmodule_orthogonal`), the Bownik–Iverson fiberwise restriction lemma
(`RangeFunction.ae_apply_eq_zero_of_eqOn_rangeFunctionSubmodule`,
`RangeFunction.ae_exists_continuousLinearEquiv_of_opValuedMul_equiv`), and concrete positive and
negative benchmark witnesses.

## Main declarations

* Helson's projection formula: `RangeFunction.rangeFunctionProjection`,
  `RangeFunction.rangeFunctionProjection_def`, `RangeFunction.rangeFunctionProjection_ae`,
  `RangeFunction.rangeFunctionProjection_eq_starProjection`,
  `RangeFunction.starProjection_rangeFunctionSubmodule_ae`.
* Radjavi–Rosenthal operator algebra equivalences:
  `RangeFunction.isSelfAdjoint_opValuedMul_iff`, `RangeFunction.isStarNormal_opValuedMul_iff`,
  `RangeFunction.isStarProjection_opValuedMul_iff`, `RangeFunction.isometry_opValuedMul_iff`,
  `RangeFunction.mem_unitary_opValuedMul_iff`.
* Radjavi–Rosenthal bilateral shift commutant:
  `RangeFunction.exists_isOperatorValuedSymbol_opValuedMul_eq_and_norm_le`,
  `RangeFunction.commute_bilateralShift_iff_exists_opValuedMul`.
* Helson and Bownik–Ross reducing subspace theory:
  `RangeFunction.isReducing_bilateralShift_iff_exists_measurableRangeFunction`,
  `RangeFunction.rangeFunctionSubmodule_eq_iff_ae`,
  `RangeFunction.rangeFunctionSubmodule_span_closure_eq_of_bilateralShift_span`,
  `RangeFunction.rangeFunctionSubmodule_orthogonal`.
* Bownik–Iverson lemma:
  `RangeFunction.ae_apply_eq_zero_of_eqOn_rangeFunctionSubmodule`,
  `RangeFunction.ae_exists_continuousLinearEquiv_of_opValuedMul_equiv`.
* Positive and negative benchmark witnesses:
  `RangeFunction.isMeasurableRangeFunction_const`, `RangeFunction.rangeFunctionSubmodule_const_top`,
  `RangeFunction.rangeFunctionSubmodule_const_bot`, `RangeFunction.halfCircleSplit`,
  `RangeFunction.isMeasurableRangeFunction_halfCircleSplit`,
  `RangeFunction.not_exists_const_rangeFunctionSubmodule_halfCircleSplit`,
  `RangeFunction.rangeFunctionSubmodule_halfCircleSplit_ne_bot`,
  `RangeFunction.rangeFunctionSubmodule_halfCircleSplit_ne_top`,
  `RangeFunction.not_isReducing_bilateralShift_hardySubmodule`,
  `RangeFunction.not_exists_rangeFunctionSubmodule_hardySubmodule`,
  `RangeFunction.not_commute_hardySubmodule_starProjection_bilateralShift`,
  `RangeFunction.not_exists_opValuedMul_hardySubmodule_starProjection`.

## Formalization Notes

None.

## References

* A. Aguilera, C. Cabrelli, D. Carbajal, V. Paternostro, *Frames by orbits of two operators that
  commute*, arXiv:2206.11660 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Submodule TopologicalSpace TauCeti
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace RangeFunction

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private lemma commute_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T U : E →L[ℂ] E} (h : Commute T U) (x : E) : T (U x) = U (T x) := by
  simpa only [mul_apply_eq_comp] using congrArg (fun A : E →L[ℂ] E ↦ A x) h.eq

/-! ### 1. Helson's Projection Formula and Algebraic Multiplier Equivalences -/

section HelsonAndRadjaviRosenthal

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [SeparableSpace K]

omit [SeparableSpace K] in
/-- The multiplication operator on `L²(𝕋; K)` induced by the pointwise orthogonal projections of a
measurable range function `J`. -/
def rangeFunctionProjection (J : UnitAddCircle → ClosedSubmodule ℂ K)
    (_ : IsMeasurableRangeFunction J) :
    Lp K 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
      Lp K 2 (AddCircle.haarAddCircle (T := 1)) :=
  opValuedMul fun t ↦ (J t).toSubmodule.starProjection

omit [SeparableSpace K] in
/-- Definitional unfolding of `RangeFunction.rangeFunctionProjection`. -/
theorem rangeFunctionProjection_def (J : UnitAddCircle → ClosedSubmodule ℂ K)
    (hJ : IsMeasurableRangeFunction J) :
    rangeFunctionProjection J hJ = opValuedMul fun t ↦ (J t).toSubmodule.starProjection :=
  (rfl)

/-- Almost-everywhere evaluation formula for `rangeFunctionProjection`. -/
theorem rangeFunctionProjection_ae (J : UnitAddCircle → ClosedSubmodule ℂ K)
    (hJ : IsMeasurableRangeFunction J) (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    (rangeFunctionProjection J hJ f : UnitAddCircle → K) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ (J t).toSubmodule.starProjection (f t) :=
  opValuedMul_ae (IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection hJ) f

/-- **Helson's projection formula (operator form)**: for a measurable range function `J`, the
pointwise projection multiplier `rangeFunctionProjection J hJ` equals the orthogonal projection onto
`rangeFunctionSubmodule J`. -/
theorem rangeFunctionProjection_eq_starProjection (J : UnitAddCircle → ClosedSubmodule ℂ K)
    (hJ : IsMeasurableRangeFunction J) :
    rangeFunctionProjection J hJ = (rangeFunctionSubmodule J).starProjection := by
  have hproj : (rangeFunctionSubmodule J).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  apply ContinuousLinearMap.ext fun f ↦ Eq.symm ?_
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun g hg ↦ ?_
  · rw [mem_rangeFunctionSubmodule_iff]
    filter_upwards [rangeFunctionProjection_ae J hJ f] with t ht
    rw [ht]; exact Submodule.starProjection_apply_mem _ _
  · rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_sub f (rangeFunctionProjection J hJ f),
      rangeFunctionProjection_ae J hJ f,
      (mem_rangeFunctionSubmodule_iff J g).mp hg] with t hsub ht hgt
    rw [hsub, Pi.sub_apply, ht]
    exact (J t).toSubmodule.starProjection_inner_eq_zero (f t) (g t) hgt

/-- **Helson's projection formula (almost-everywhere form)**: for a measurable range function `J`
and `f ∈ L²(𝕋; K)`, `((rangeFunctionSubmodule J).starProjection f) t = P_{J(t)} (f t)` almost
everywhere. -/
theorem starProjection_rangeFunctionSubmodule_ae {J : UnitAddCircle → ClosedSubmodule ℂ K}
    (hJ : IsMeasurableRangeFunction J) (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((rangeFunctionSubmodule J).starProjection f) t = (J t).toSubmodule.starProjection (f t) := by
  rw [← rangeFunctionProjection_eq_starProjection J hJ]
  exact rangeFunctionProjection_ae J hJ f

/-- **Radjavi–Rosenthal self-adjointness criterion**: `opValuedMul F` is self-adjoint if
and only if `F t` is self-adjoint almost everywhere. -/
theorem isSelfAdjoint_opValuedMul_iff {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) :
    IsSelfAdjoint (opValuedMul F) ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), IsSelfAdjoint (F t) := by
  simp only [ContinuousLinearMap.isSelfAdjoint_iff']
  rw [opValuedMul_adjoint hF, opValuedMul_eq_iff_ae hF.adjoint hF]

/-- **Radjavi–Rosenthal normality criterion**: `opValuedMul F` is normal if and only if
`F t` is normal almost everywhere. -/
theorem isStarNormal_opValuedMul_iff {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) :
    IsStarNormal (opValuedMul F) ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), IsStarNormal (F t) := by
  have heq_iff : IsStarNormal (opValuedMul F) ↔
      opValuedMul (fun t ↦ (F t).adjoint ∘L F t) = opValuedMul (fun t ↦ F t ∘L (F t).adjoint) := by
    rw [isStarNormal_iff, Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint,
      opValuedMul_adjoint hF, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← opValuedMul_comp hF.adjoint hF, ← opValuedMul_comp hF hF.adjoint]
  rw [heq_iff, opValuedMul_eq_iff_ae (hF.adjoint.comp hF) (hF.comp hF.adjoint)]
  refine ⟨fun h ↦ h.mono fun t ht ↦ ?_, fun h ↦ h.mono fun t ht ↦ ?_⟩
  · rw [isStarNormal_iff, Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]; exact ht
  · have hstar := ht.star_comm_self.eq
    rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def] at hstar

/-- **Radjavi–Rosenthal orthogonal-projection criterion**: `opValuedMul F` is a star
projection if and only if `F t` is a star projection almost everywhere. -/
theorem isStarProjection_opValuedMul_iff {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) :
    IsStarProjection (opValuedMul F) ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), IsStarProjection (F t) := by
  have hidem : IsIdempotentElem (opValuedMul F) ↔ ∀ᵐ t ∂μT, IsIdempotentElem (F t) := by
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def, ← opValuedMul_comp hF hF,
      opValuedMul_eq_iff_ae (hF.comp hF) hF]; rfl
  rw [isStarProjection_iff, hidem, isSelfAdjoint_opValuedMul_iff hF, ← eventually_and]
  exact ⟨fun h ↦ h.mono fun t ht ↦ ⟨ht.1, ht.2⟩, fun h ↦ h.mono fun t ht ↦ ⟨ht.isIdempotentElem,
      ht.isSelfAdjoint⟩⟩

/-- **Radjavi–Rosenthal isometry criterion**: `opValuedMul F` is an isometry if and
only if `F t` is an isometry almost everywhere. -/
theorem isometry_opValuedMul_iff {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) :
    Isometry (opValuedMul F) ↔ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), Isometry (F t) := by
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self, opValuedMul_adjoint hF,
    ← opValuedMul_comp hF.adjoint hF, ← opValuedMul_one (K := K),
    opValuedMul_eq_iff_ae (hF.adjoint.comp hF) (isOperatorValuedSymbol_one (K := K))]
  refine ⟨fun h ↦ h.mono fun t ht ↦ (ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mpr ht,
    fun h ↦ h.mono fun t ht ↦ (ContinuousLinearMap.isometry_iff_adjoint_comp_self _).mp ht⟩

/-- **Radjavi–Rosenthal unitarity criterion**: `opValuedMul F` is unitary if and only if
`F t` is unitary almost everywhere. -/
theorem mem_unitary_opValuedMul_iff {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) :
    opValuedMul F ∈ unitary (Lp K 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
      Lp K 2 (AddCircle.haarAddCircle (T := 1))) ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), F t ∈ unitary (K →L[ℂ] K) := by
  simp only [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
  rw [opValuedMul_adjoint hF, ← opValuedMul_comp hF.adjoint hF, ← opValuedMul_comp hF hF.adjoint,
    ← opValuedMul_one (K := K),
    opValuedMul_eq_iff_ae (hF.adjoint.comp hF) (isOperatorValuedSymbol_one (K := K)),
    opValuedMul_eq_iff_ae (hF.comp hF.adjoint) (isOperatorValuedSymbol_one (K := K)),
    ← eventually_and]; rfl

end HelsonAndRadjaviRosenthal

/-! ### 2. Bilateral Shift Commutant Theorem -/

section BilateralShiftCommutant

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma commute_bilateralShiftPow_of_commute {W : Lp K 2 μT →L[ℂ] Lp K 2 μT}
    (hW : Commute W (bilateralShift (K := K))) (k : ℤ) :
    Commute W (bilateralShiftPow (K := K) k) := by
  induction k using Int.induction_on with
  | zero => rw [bilateralShiftPow_zero]; exact Commute.one_right W
  | succ m ih =>
      rw [← bilateralShiftPow_comp_bilateralShiftPow m 1, bilateralShiftPow_one,
        ← ContinuousLinearMap.mul_def]
      exact ih.mul_right hW
  | pred m ih =>
      have hadj : Commute W (bilateralShift (K := K)).adjoint := by
        rw [Commute, SemiconjBy]
        apply ContinuousLinearMap.ext fun f ↦ ?_
        calc (W * (bilateralShift (K := K)).adjoint) f
            = ((bilateralShift (K := K)).adjoint ∘L bilateralShift (K := K))
                (W ((bilateralShift (K := K)).adjoint f)) := by
                rw [mul_apply_eq_comp, adjoint_comp_bilateralShift, one_apply_eq_self]
          _ = (bilateralShift (K := K)).adjoint
                (W ((bilateralShift (K := K) ∘L (bilateralShift (K := K)).adjoint) f)) := by
                rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
                  ← commute_apply hW ((bilateralShift (K := K)).adjoint f)]
          _ = ((bilateralShift (K := K)).adjoint * W) f := by
                rw [bilateralShift_comp_adjoint, one_apply_eq_self]; rfl
      rw [sub_eq_add_neg, ← bilateralShiftPow_comp_bilateralShiftPow (-↑m) (-1),
        ← adjoint_bilateralShift, ← ContinuousLinearMap.mul_def]
      exact ih.mul_right hadj

private def scalarIncl (v : K) : Lp ℂ 2 μT →L[ℂ] Lp K 2 μT :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight v).compLpL 2 μT

omit [CompleteSpace K] in
private lemma coeFn_scalarIncl (v : K) (ψ : Lp ℂ 2 μT) :
    (scalarIncl v ψ : UnitAddCircle → K) =ᵐ[μT] fun t ↦ ψ t • v := by
  filter_upwards [((ContinuousLinearMap.id ℂ ℂ).smulRight v).coeFn_compLpL ψ] with t ht
  rw [scalarIncl, ht, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]

omit [CompleteSpace K] in
private lemma scalarIncl_fourierLp (v : K) (k : ℤ) :
    scalarIncl v (AddCircle.fourierLp (T := 1) 2 k) = bilateralShiftPow k (constCircleLp v) := by
  apply Lp.ext
  filter_upwards [coeFn_scalarIncl v (AddCircle.fourierLp (T :=
      1) 2 k), AddCircle.coeFn_fourierLp (T := 1) 2 k,
    bilateralShiftPow_ae (K := K) k (constCircleLp v), coeFn_constCircleLp v] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4]

private lemma apply_scalarIncl_ae_of_commute {W : Lp K 2 μT →L[ℂ] Lp K 2 μT}
    (hW : Commute W (bilateralShift (K := K))) (v : K) (ψ : Lp ℂ 2 μT) :
    (W (scalarIncl v ψ) : UnitAddCircle → K) =ᵐ[μT] fun t ↦ ψ t • W (constCircleLp v) t := by
  have hspan : ∀ q ∈ Submodule.span ℂ (Set.range (AddCircle.fourierLp (T := 1) 2)),
      (W (scalarIncl v q) : UnitAddCircle → K) =ᵐ[μT] fun t ↦ q t • W (constCircleLp v) t := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem _ hx =>
        obtain ⟨k, rfl⟩ := hx
        rw [scalarIncl_fourierLp, commute_apply (commute_bilateralShiftPow_of_commute hW k)]
        filter_upwards [bilateralShiftPow_ae k (W (constCircleLp v)),
          AddCircle.coeFn_fourierLp (T := 1) 2 k] with t ht hk
        rw [ht, hk]
    | zero =>
        rw [map_zero, map_zero]
        filter_upwards [Lp.coeFn_zero K 2 μT, Lp.coeFn_zero ℂ 2 μT] with t h1 h2
        rw [h1, h2, Pi.zero_apply, Pi.zero_apply, zero_smul]
    | add f g _ _ hf hg =>
        rw [map_add, map_add]
        filter_upwards [Lp.coeFn_add (W (scalarIncl v f)) (W (scalarIncl v g)),
          Lp.coeFn_add f g, hf, hg] with t h1 h2 h3 h4
        rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, add_smul]
    | smul c f _ hf =>
        rw [map_smul, map_smul]
        filter_upwards [Lp.coeFn_smul c (W (scalarIncl v f)), Lp.coeFn_smul c f, hf]
          with t h1 h2 h3
        rw [h1, Pi.smul_apply, h2, Pi.smul_apply, h3, smul_assoc]
  have hdense : Dense (Submodule.span ℂ (Set.range (AddCircle.fourierLp (T :=
      1) 2)) : Set (Lp ℂ 2 μT)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (AddCircle.span_fourierLp_closure_eq_top
        (by simp))
  have hseq : ∀ n : ℕ, ∃ q ∈ Submodule.span ℂ (Set.range (AddCircle.fourierLp (T := 1) 2)),
      dist (q : Lp ℂ 2 μT) ψ < 1 / ((n : ℝ) + 1) := fun n ↦
    Metric.mem_closure_iff.mp (hdense ψ) (1 / ((n : ℝ) + 1)) (by positivity) |>.imp
      fun _ h ↦ ⟨h.1, dist_comm ψ _ ▸ h.2⟩
  choose q hq_mem hq_dist using hseq
  have hq_lim : Tendsto q atTop (𝓝 ψ) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (hq_dist n).trans_le
      ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)⟩
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' q ψ).mp hq_lim)).exists_seq_tendsto_ae
  have hW_lim : Tendsto (fun k ↦ W (scalarIncl v (q (ns k)))) atTop (𝓝 (W (scalarIncl v ψ))) :=
    ((W.comp (scalarIncl v)).continuous.tendsto ψ).comp (hq_lim.comp hns_mono.tendsto_atTop)
  obtain ⟨ms, hms_mono, hms_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hW_lim)).exists_seq_tendsto_ae
  have hq_sub : ∀ᵐ t ∂μT, Tendsto (fun m ↦ q (ns (ms m)) t) atTop (𝓝 (ψ t)) :=
    hns_ae.mono fun t ht ↦ ht.comp hms_mono.tendsto_atTop
  have hspan_all : ∀ᵐ t ∂μT, ∀ m : ℕ,
      W (scalarIncl v (q (ns (ms m)))) t = q (ns (ms m)) t • W (constCircleLp v) t :=
    ae_all_iff.mpr fun m ↦ hspan _ (hq_mem (ns (ms m)))
  filter_upwards [hms_ae, hq_sub, hspan_all] with t hWt hqt heq
  exact tendsto_nhds_unique (hWt.congr fun m ↦ heq m) (hqt.smul_const _)

private lemma ae_norm_apply_constCircleLp_le {W : Lp K 2 μT →L[ℂ] Lp K 2 μT}
    (hW : Commute W (bilateralShift (K := K))) (v : K) :
    ∀ᵐ t ∂μT, ‖W (constCircleLp v) t‖ ≤ ‖W‖ * ‖v‖ := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  by_contra hnot
  let S : Set UnitAddCircle := {t | ‖W‖ * ‖v‖ < ‖W (constCircleLp v) t‖}
  have hS_pos : μT S ≠ 0 := fun h0 ↦ hnot (ae_iff.mpr (by simpa [S, not_le] using h0))
  let En (n : ℕ) : Set UnitAddCircle :=
    {t | ‖W‖ * ‖v‖ + 1 / ((n : ℝ) + 1) ≤ ‖W (constCircleLp v) t‖}
  have hS_eq : S = ⋃ n : ℕ, En n := by
    ext t; simp only [S, En, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ht ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht); exact ⟨n, by linarith⟩
    · exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hn
  obtain ⟨n, hn_pos⟩ : ∃ n : ℕ, μT (En n) ≠ 0 := by
    by_contra hall; push Not at hall; exact hS_pos (hS_eq ▸ measure_iUnion_null hall)
  have hEn_meas : MeasurableSet (En n) :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable (W (constCircleLp v))).norm.measurable
  have hEn_top : μT (En n) ≠ ∞ := measure_ne_top μT _
  let c : ℝ := ‖W‖ * ‖v‖ + 1 / ((n : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  let ψ : Lp ℂ 2 μT := indicatorConstLp 2 hEn_meas hEn_top (1 : ℂ)
  let g : Lp ℝ 2 μT := indicatorConstLp 2 hEn_meas hEn_top c
  have hnorm_g : ‖g‖ = c * (μT.real (En n)) ^ (1 / (2 : ℝ)) := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
      Real.norm_of_nonneg hc_pos.le]; norm_num
  have hnorm_ψ : ‖ψ‖ = (μT.real (En n)) ^ (1 / (2 : ℝ)) := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]; norm_num
  have hnorm_incl : ‖scalarIncl v ψ‖ ≤ ‖v‖ * ‖ψ‖ := Lp.norm_le_mul_norm_of_ae_le_mul <| by
    filter_upwards [coeFn_scalarIncl v ψ] with t ht; rw [ht, norm_smul, mul_comm]
  have hgw : ‖g‖ ≤ ‖W (scalarIncl v ψ)‖ := Lp.norm_le_norm_of_ae_le <| by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEn_meas) (hμs := hEn_top) (c := c),
      apply_scalarIncl_ae_of_commute hW v ψ,
      indicatorConstLp_coeFn (p := 2) (hs := hEn_meas) (hμs := hEn_top) (c := (1 : ℂ))]
      with t hgt hWt hψt
    rw [hgt, hWt, hψt]
    by_cases ht : t ∈ En n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, one_smul,
        Real.norm_of_nonneg hc_pos.le]; exact ht
    · simp [Set.indicator_of_notMem ht]
  have hbound : ‖g‖ ≤ ‖W‖ * ‖v‖ * ‖ψ‖ := hgw.trans ((ContinuousLinearMap.le_opNorm W _).trans
    ((mul_le_mul_of_nonneg_left hnorm_incl (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm))
  rw [hnorm_g, hnorm_ψ] at hbound
  have hc_le := le_of_mul_le_mul_right hbound
    (Real.rpow_pos_of_pos (ENNReal.toReal_pos hn_pos hEn_top) _)
  have hgap : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private def qratC (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

private lemma denseRange_qratC : DenseRange qratC := by
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun z ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨_, ⟨a, rfl⟩, hqa⟩ := Metric.mem_closure_iff.mp
    ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ z.re) (ε / 2) (half_pos hε)
  obtain ⟨_, ⟨b, rfl⟩, hqb⟩ := Metric.mem_closure_iff.mp
    ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ z.im) (ε / 2) (half_pos hε)
  refine ⟨qratC (a, b), ⟨(a, b), rfl⟩, ?_⟩
  have hsub : z - qratC (a, b) =
      ((z.re - (a : ℝ) : ℝ) : ℂ) + ((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [qratC]
  rw [dist_eq_norm, hsub]
  calc ‖((z.re - (a : ℝ) : ℝ) : ℂ) + ((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((z.re - (a : ℝ) : ℝ) : ℂ)‖ + ‖((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = dist z.re (a : ℝ) + dist z.im (b : ℝ) := by
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hqa hqb
    _ = ε := add_halves ε

private lemma qratC_mul (q₁ q₂ : ℚ × ℚ) :
    qratC (q₁.1 * q₂.1 - q₁.2 * q₂.2, q₁.1 * q₂.2 + q₁.2 * q₂.1) = qratC q₁ * qratC q₂ := by
  simp only [qratC]; push_cast; ring_nf; simp only [Complex.I_sq]; ring

private def toKOfList {D₀ : Set K} (xs : List (D₀ × (ℚ × ℚ))) : K :=
  (xs.map fun p ↦ qratC p.2 • (p.1 : K)).sum

private def qSmulList {D₀ : Set K} (q : ℚ × ℚ) (xs : List (D₀ × (ℚ × ℚ))) :
    List (D₀ × (ℚ × ℚ)) :=
  xs.map fun p ↦ (p.1, (q.1 * p.2.1 - q.2 * p.2.2, q.1 * p.2.2 + q.2 * p.2.1))

omit [CompleteSpace K] in
private lemma toKOfList_append {D₀ : Set K} (xs ys : List (D₀ × (ℚ × ℚ))) :
    toKOfList (xs ++ ys) = toKOfList xs + toKOfList ys := by
  simp [toKOfList, List.map_append, List.sum_append]

omit [CompleteSpace K] in
private lemma toKOfList_qSmul {D₀ : Set K} (q : ℚ × ℚ) (xs : List (D₀ × (ℚ × ℚ))) :
    toKOfList (qSmulList q xs) = qratC q • toKOfList xs := by
  induction xs with
  | nil => simp [toKOfList, qSmulList]
  | cons p xs ih =>
      simp only [toKOfList, qSmulList, List.map_cons, List.sum_cons, smul_add] at ih ⊢
      rw [ih, qratC_mul, mul_smul]

omit [CompleteSpace K] in
private def commRep (W : Lp K 2 μT →L[ℂ] Lp K 2 μT) {D₀ : Set K}
    (a : List (D₀ × (ℚ × ℚ))) : UnitAddCircle → K :=
  (Lp.aestronglyMeasurable (W (constCircleLp (toKOfList a)))).mk _

omit [CompleteSpace K] in
private lemma stronglyMeasurable_commRep (W : Lp K 2 μT →L[ℂ] Lp K 2 μT) {D₀ : Set K}
    (a : List (D₀ × (ℚ × ℚ))) : StronglyMeasurable (commRep W a) :=
  (Lp.aestronglyMeasurable (W (constCircleLp (toKOfList a)))).stronglyMeasurable_mk

omit [CompleteSpace K] in
private lemma ae_eq_commRep (W : Lp K 2 μT →L[ℂ] Lp K 2 μT) {D₀ : Set K}
    (a : List (D₀ × (ℚ × ℚ))) :
    (W (constCircleLp (toKOfList a)) : UnitAddCircle → K) =ᵐ[μT] commRep W a :=
  (Lp.aestronglyMeasurable (W (constCircleLp (toKOfList a)))).ae_eq_mk

omit [CompleteSpace K] in
private def commGoodSet (W : Lp K 2 μT →L[ℂ] Lp K 2 μT) (D₀ : Set K) : Set UnitAddCircle :=
  (⋂ a : List (D₀ × (ℚ × ℚ)), {t | ‖commRep W a t‖ ≤ ‖W‖ * ‖toKOfList a‖}) ∩
  (⋂ p : List (D₀ × (ℚ × ℚ)) × List (D₀ × (ℚ × ℚ)),
    {t | commRep W (p.1 ++ p.2) t = commRep W p.1 t + commRep W p.2 t}) ∩
  (⋂ p : (ℚ × ℚ) × List (D₀ × (ℚ × ℚ)),
    {t | commRep W (qSmulList p.1 p.2) t = qratC p.1 • commRep W p.2 t})

omit [CompleteSpace K] in
private lemma measurableSet_commGoodSet (W : Lp K 2 μT →L[ℂ] Lp K 2 μT) {D₀ : Set K}
    (hD₀_count : D₀.Countable) : MeasurableSet (commGoodSet W D₀) := by
  have _ : Countable D₀ := hD₀_count.to_subtype
  dsimp only [commGoodSet]
  refine (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_)
  · exact MeasurableSet.iInter fun a ↦
      measurableSet_le (stronglyMeasurable_commRep W a).norm.measurable measurable_const
  · refine MeasurableSet.iInter fun p ↦ ?_
    exact (stronglyMeasurable_commRep W (p.1 ++ p.2)).measurableSet_eq_fun
      ((stronglyMeasurable_commRep W p.1).add (stronglyMeasurable_commRep W p.2))
  · refine MeasurableSet.iInter fun p ↦ ?_
    exact (stronglyMeasurable_commRep W (qSmulList p.1 p.2)).measurableSet_eq_fun
      ((stronglyMeasurable_commRep W p.2).const_smul _)

private lemma ae_mem_commGoodSet {W : Lp K 2 μT →L[ℂ] Lp K 2 μT}
    (hW : Commute W (bilateralShift (K := K))) {D₀ : Set K} (hD₀_count : D₀.Countable) :
    ∀ᵐ t ∂μT, t ∈ commGoodSet W D₀ := by
  have _ : Countable D₀ := hD₀_count.to_subtype
  have h1 : ∀ a : List (D₀ × (ℚ × ℚ)), ∀ᵐ t ∂μT, ‖commRep W a t‖ ≤ ‖W‖ * ‖toKOfList a‖ :=
    fun a ↦ by
      filter_upwards [ae_eq_commRep W a, ae_norm_apply_constCircleLp_le hW (toKOfList a)]
        with t h1 h2
      rwa [← h1]
  have h2 : ∀ p : List (D₀ × (ℚ × ℚ)) × List (D₀ × (ℚ × ℚ)),
      ∀ᵐ t ∂μT, commRep W (p.1 ++ p.2) t = commRep W p.1 t + commRep W p.2 t := fun ⟨a, b⟩ ↦ by
    have heq : W (constCircleLp (toKOfList (a ++ b))) =
        W (constCircleLp (toKOfList a)) + W (constCircleLp (toKOfList b)) := by
      rw [toKOfList_append, map_add, map_add]
    filter_upwards [ae_eq_commRep W (a ++ b), ae_eq_commRep W a, ae_eq_commRep W b,
      Lp.coeFn_add (W (constCircleLp (toKOfList a))) (W (constCircleLp (toKOfList b)))]
      with t hab ha hb hadd
    rw [← hab, heq, hadd, Pi.add_apply, ha, hb]
  have h3 : ∀ p : (ℚ × ℚ) × List (D₀ × (ℚ × ℚ)),
      ∀ᵐ t ∂μT, commRep W (qSmulList p.1 p.2) t = qratC p.1 • commRep W p.2 t :=
    fun ⟨q, a⟩ ↦ by
      have heq : W (constCircleLp (toKOfList (qSmulList q a))) =
          qratC q • W (constCircleLp (toKOfList a)) := by
        rw [toKOfList_qSmul, map_smul, map_smul]
      filter_upwards [ae_eq_commRep W (qSmulList q a), ae_eq_commRep W a,
        Lp.coeFn_smul (qratC q) (W (constCircleLp (toKOfList a)))] with t hqa ha hsm
      rw [← hqa, heq, hsm, Pi.smul_apply, ha]
  filter_upwards [ae_all_iff.mpr h1, ae_all_iff.mpr h2, ae_all_iff.mpr h3] with t ht1 ht2 ht3
  exact ⟨⟨Set.mem_iInter.mpr ht1, Set.mem_iInter.mpr ht2⟩, Set.mem_iInter.mpr ht3⟩

omit [CompleteSpace K] in
private lemma commGoodSet_lip {W : Lp K 2 μT →L[ℂ] Lp K 2 μT} {D₀ : Set K} {t : UnitAddCircle}
    (ht : t ∈ commGoodSet W D₀) (a b : List (D₀ × (ℚ × ℚ))) :
    ‖commRep W a t - commRep W b t‖ ≤ ‖W‖ * ‖toKOfList a - toKOfList b‖ := by
  have hneg : commRep W (qSmulList (-1, 0) b) t = -commRep W b t := by
    have h := Set.mem_iInter.mp ht.2 ((-1, 0), b); simpa [qratC] using h
  have hsub : commRep W (a ++ qSmulList (-1, 0) b) t = commRep W a t - commRep W b t := by
    have h := Set.mem_iInter.mp ht.1.2 (a, qSmulList (-1, 0) b)
    simp only [Set.mem_ofPred_eq] at h; rw [h, hneg, sub_eq_add_neg]
  have hKsub : toKOfList (a ++ qSmulList (-1, 0) b) = toKOfList a - toKOfList b := by
    rw [toKOfList_append, toKOfList_qSmul]; simp [qratC, sub_eq_add_neg]
  rw [← hsub, ← hKsub]; exact Set.mem_iInter.mp ht.1.1 (a ++ qSmulList (-1, 0) b)

private lemma exists_commutantCLM
    (W : Lp K 2 μT →L[ℂ] Lp K 2 μT) {D₀ : Set K}
    (hdense : Dense (Set.range (toKOfList (D₀ := D₀))))
    (w : List (D₀ × (ℚ × ℚ)) → UnitAddCircle → K) (G : Set UnitAddCircle)
    (hG_lip : ∀ t ∈ G, ∀ a b : List (D₀ × (ℚ × ℚ)),
      ‖w a t - w b t‖ ≤ ‖W‖ * ‖toKOfList a - toKOfList b‖)
    (hG_add : ∀ t ∈ G, ∀ a b : List (D₀ × (ℚ × ℚ)), w (a ++ b) t = w a t + w b t)
    (hG_smul : ∀ t ∈ G, ∀ q : ℚ × ℚ, ∀ a : List (D₀ × (ℚ × ℚ)),
      w (qSmulList q a) t = qratC q • w a t)
    (hG_norm : ∀ t ∈ G, ∀ a : List (D₀ × (ℚ × ℚ)), ‖w a t‖ ≤ ‖W‖ * ‖toKOfList a‖) :
    ∃ F : UnitAddCircle → (K →L[ℂ] K),
      (∀ t, ‖F t‖ ≤ ‖W‖) ∧
        (∀ t ∈ G, ∀ a, F t (toKOfList a) = w a t) ∧
        (∀ t ∉ G, F t = 0) := by
  classical
  let f₀ : UnitAddCircle → Set.range (toKOfList (D₀ := D₀)) → K := fun t y ↦ w y.property.choose t
  have hf₀_eq : ∀ t ∈ G, ∀ a, f₀ t ⟨toKOfList a, ⟨a, rfl⟩⟩ = w a t := fun t ht a ↦ by
    let b := (⟨toKOfList a, ⟨a, rfl⟩⟩ : Set.range (toKOfList (D₀ := D₀))).property.choose
    have hb : toKOfList b = toKOfList a :=
      (⟨toKOfList a, ⟨a, rfl⟩⟩ : Set.range (toKOfList (D₀ := D₀))).property.choose_spec
    have hle := hG_lip t ht b a
    rw [hb, sub_self, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hf₀_lip : ∀ t ∈ G, LipschitzWith ‖W‖₊ (f₀ t) := fun t ht ↦
    LipschitzWith.of_dist_le_mul fun ⟨y₁, a₁, ha₁⟩ ⟨y₂, a₂, ha₂⟩ ↦ by
      have hy₁ : (⟨y₁, ⟨a₁, ha₁⟩⟩ : Set.range (toKOfList (D₀ := D₀))) =
          ⟨toKOfList a₁, ⟨a₁, rfl⟩⟩ := Subtype.ext ha₁.symm
      have hy₂ : (⟨y₂, ⟨a₂, ha₂⟩⟩ : Set.range (toKOfList (D₀ := D₀))) =
          ⟨toKOfList a₂, ⟨a₂, rfl⟩⟩ := Subtype.ext ha₂.symm
      rw [hy₁, hy₂, hf₀_eq t ht a₁, hf₀_eq t ht a₂, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      exact hG_lip t ht a₁ a₂
  let ext₀ : UnitAddCircle → K → K := fun t ↦ hdense.extend (f₀ t)
  have hext₀_cont : ∀ t ∈ G, Continuous (ext₀ t) := fun t ht ↦
    (Dense.uniformContinuous_extend hdense ((hf₀_lip t ht).uniformContinuous)).continuous
  have hext₀_eq : ∀ t ∈ G, ∀ a, ext₀ t (toKOfList a) = w a t := fun t ht a ↦
    (Dense.extend_of_ind hdense ((hf₀_lip t ht).uniformContinuous)
      ⟨toKOfList a, ⟨a, rfl⟩⟩).trans (hf₀_eq t ht a)
  let F₀ : UnitAddCircle → (K →L[ℂ] K) := fun t ↦
    if ht : t ∈ G then
      LinearMap.mkContinuous
        { toFun := ext₀ t
          map_add' := fun x y ↦ by
            have hcl : IsClosed {p : K × K | ext₀ t (p.1 + p.2) = ext₀ t p.1 + ext₀ t p.2} :=
              isClosed_eq ((hext₀_cont t ht).comp continuous_add)
                (((hext₀_cont t ht).comp continuous_fst).add
                  ((hext₀_cont t ht).comp continuous_snd))
            refine hcl.closure_subset_iff.mpr ?_
              ((hdense.prod hdense).closure_eq ▸ Set.mem_univ (x, y))
            rintro ⟨_, _⟩ ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
            change ext₀ t (toKOfList a + toKOfList b) = ext₀ t (toKOfList a) + ext₀ t (toKOfList b)
            rw [← toKOfList_append, hext₀_eq t ht, hext₀_eq t ht, hext₀_eq t ht, hG_add t ht]
          map_smul' := fun c x ↦ by
            have hstep : ∀ a, ext₀ t (c • toKOfList a) = c • ext₀ t (toKOfList a) := fun a ↦ by
              have hcl : IsClosed {z : ℂ | ext₀ t (z • toKOfList a) = z • ext₀ t (toKOfList a)} :=
                isClosed_eq ((hext₀_cont t ht).comp (continuous_id.smul continuous_const))
                  (continuous_id.smul continuous_const)
              refine hcl.closure_subset_iff.mpr ?_ (denseRange_qratC.closure_eq ▸ Set.mem_univ c)
              rintro _ ⟨q, rfl⟩
              change ext₀ t (qratC q • toKOfList a) = qratC q • ext₀ t (toKOfList a)
              rw [← toKOfList_qSmul, hext₀_eq t ht, hext₀_eq t ht, hG_smul t ht]
            have hcl : IsClosed {y : K | ext₀ t (c • y) = c • ext₀ t y} :=
              isClosed_eq ((hext₀_cont t ht).comp (continuous_const_smul c))
                ((continuous_const_smul c).comp (hext₀_cont t ht))
            refine hcl.closure_subset_iff.mpr ?_ (hdense.closure_eq ▸ Set.mem_univ x)
            rintro _ ⟨a, rfl⟩; exact hstep a }
        ‖W‖ fun x ↦ by
          have hcl : IsClosed {y : K | ‖ext₀ t y‖ ≤ ‖W‖ * ‖y‖} :=
            isClosed_le (continuous_norm.comp (hext₀_cont t ht))
              (continuous_const.mul continuous_norm)
          refine hcl.closure_subset_iff.mpr ?_ (hdense.closure_eq ▸ Set.mem_univ x)
          rintro _ ⟨a, rfl⟩
          change ‖ext₀ t (toKOfList a)‖ ≤ ‖W‖ * ‖toKOfList a‖
          rw [hext₀_eq t ht]; exact hG_norm t ht a
    else 0
  refine ⟨F₀, fun t ↦ ?_, fun t ht a ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [F₀]; split_ifs with ht
    · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg W) _
    · simp [norm_nonneg W]
  · simp only [F₀, dite_eq_left_of_eq_true (eq_true ht), LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact hext₀_eq t ht a
  · simp only [F₀, dite_eq_right_of_eq_false (eq_false ht)]

omit [CompleteSpace K] in
private lemma measurable_of_commutantCLM {W : Lp K 2 μT →L[ℂ] Lp K 2 μT} {D₀ : Set K}
    (hdense : Dense (Set.range (toKOfList (D₀ := D₀))))
    {w : List (D₀ × (ℚ × ℚ)) → UnitAddCircle → K} {G : Set UnitAddCircle}
    (hG_meas : MeasurableSet G) (hw_sm : ∀ a, StronglyMeasurable (w a))
    {F₀ : UnitAddCircle → (K →L[ℂ] K)} (hF₀_norm : ∀ t, ‖F₀ t‖ ≤ ‖W‖)
    (hF₀_eq : ∀ t ∈ G, ∀ a, F₀ t (toKOfList a) = w a t) (hF₀_out : ∀ t ∉ G, F₀ t = 0) (x : K) :
    @Measurable UnitAddCircle K _ (borel K) (fun t ↦ F₀ t x) := by
  classical
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hex_seq : ∀ n : ℕ, ∃ a : List (D₀ × (ℚ × ℚ)), dist (toKOfList a) x < 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      obtain ⟨y, ⟨a, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ x)
        (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨a, by simpa only [dist_comm] using hy⟩
  choose seq hseq using hex_seq
  refine measurable_of_tendsto_metrizable (f := fun n t ↦ if t ∈ G then w (seq n) t else (0 : K))
    (fun n ↦ ((hw_sm (seq n)).ite hG_meas (stronglyMeasurable_const (b := (0 : K)))).measurable)
    (tendsto_pi_nhds.mpr fun t ↦ ?_)
  by_cases ht : t ∈ G
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (by linarith [norm_nonneg W] : 0 < ‖W‖ + 1))
    refine ⟨N, fun n hn ↦ ?_⟩
    simp only [ht, ↓reduceIte, ← hF₀_eq t ht (seq n), dist_eq_norm, ← map_sub]
    calc ‖(F₀ t) (toKOfList (seq n) - x)‖ ≤ ‖F₀ t‖ * ‖toKOfList (seq n) - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖W‖ + 1) * dist (toKOfList (seq n)) x := by
          rw [dist_eq_norm]
          exact mul_le_mul (by linarith [hF₀_norm t]) le_rfl (norm_nonneg _) (by positivity)
      _ < (‖W‖ + 1) * (1 / ((N : ℝ) + 1)) := mul_lt_mul_of_pos_left ((hseq n).trans_le
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)))
          (by positivity)
      _ < ε := (mul_lt_mul_of_pos_left hN (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by linarith [norm_nonneg W]))
  · simp only [ht, ↓reduceIte, hF₀_out t ht, zero_apply]; exact tendsto_const_nhds

/-- **Radjavi–Rosenthal commutant theorem (norm-controlled form)**: when `K` is separable, any
bounded operator `W` on `L²(𝕋; K)` commuting with `bilateralShift` is given by `opValuedMul F`
for an operator-valued symbol `F` satisfying `‖F t‖ ≤ ‖W‖` for every `t : UnitAddCircle`. -/
theorem exists_isOperatorValuedSymbol_opValuedMul_eq_and_norm_le [SeparableSpace K]
    {W : Lp K 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
      Lp K 2 (AddCircle.haarAddCircle (T := 1))}
    (hW : Commute W (bilateralShift (K := K))) :
    ∃ F : UnitAddCircle → (K →L[ℂ] K),
      IsOperatorValuedSymbol F ∧ (∀ t : UnitAddCircle, ‖F t‖ ≤ ‖W‖) ∧ W = opValuedMul F := by
  obtain ⟨D₀, hD₀_count, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense K
  have hdense : Dense (Set.range (toKOfList (D₀ := D₀))) :=
    hD₀_dense.mono fun d hd ↦ ⟨[(⟨d, hd⟩, (1, 0))], by simp [toKOfList, qratC]⟩
  have hG_meas := measurableSet_commGoodSet W hD₀_count
  have hG_ae := ae_mem_commGoodSet hW hD₀_count
  obtain ⟨F₀, hF₀_norm, hF₀_eq, hF₀_out⟩ :=
    exists_commutantCLM W hdense (commRep W) (commGoodSet W D₀)
      (fun _ ht a b ↦ commGoodSet_lip ht a b)
      (fun _ ht a b ↦ Set.mem_iInter.mp ht.1.2 (a, b))
      (fun _ ht q a ↦ Set.mem_iInter.mp ht.2 (q, a))
      (fun _ ht a ↦ Set.mem_iInter.mp ht.1.1 a)
  have hF₀_sym : IsOperatorValuedSymbol F₀ :=
    (isOperatorValuedSymbol_iff F₀).mpr
      ⟨measurable_of_commutantCLM hdense hG_meas (stronglyMeasurable_commRep W)
          hF₀_norm hF₀_eq hF₀_out,
        ‖W‖, norm_nonneg W, Eventually.of_forall hF₀_norm⟩
  refine ⟨F₀, hF₀_sym, hF₀_norm, ?_⟩
  have hconst_eq : ∀ v : K, W (constCircleLp v) = opValuedMul F₀ (constCircleLp v) := fun v ↦
    congrFun (hdense.denseRange_subtypeVal.equalizer (W.continuous.comp constCircleLp.continuous)
      ((opValuedMul F₀).continuous.comp constCircleLp.continuous) (funext fun ⟨_, ⟨a, ha⟩⟩ ↦ by
        subst ha; dsimp only [Function.comp_def]; apply Lp.ext
        filter_upwards [ae_eq_commRep W a, opValuedMul_ae hF₀_sym (constCircleLp (toKOfList a)),
          coeFn_constCircleLp (toKOfList a), hG_ae] with t hwt hmul hct ht
        rw [hwt, hmul, hct]; exact (hF₀_eq t ht a).symm)) v
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ K
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (bilateralShiftHilbertBasis b).dense_span) ?_
  rintro _ ⟨⟨k, i⟩, rfl⟩
  rw [bilateralShiftHilbertBasis_apply,
    commute_apply (commute_bilateralShiftPow_of_commute hW k),
    commute_apply (commute_bilateralShiftPow_of_commute (commute_bilateralShift_opValuedMul F₀) k),
    hconst_eq (b i)]

/-- **Radjavi–Rosenthal commutant theorem**: when `K` is separable, a bounded operator on
`L²(𝕋; K)` commutes with `bilateralShift` if and only if it is an operator-valued
multiplication operator `opValuedMul F` for some `IsOperatorValuedSymbol F`. -/
theorem commute_bilateralShift_iff_exists_opValuedMul [SeparableSpace K]
    (W : Lp K 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
      Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    Commute W (bilateralShift (K := K)) ↔
      ∃ F : UnitAddCircle → (K →L[ℂ] K), IsOperatorValuedSymbol F ∧ W = opValuedMul F := by
  refine ⟨fun hW ↦ ?_, fun ⟨F, _, hF⟩ ↦ hF ▸ commute_bilateralShift_opValuedMul F⟩
  obtain ⟨F, hF, -, hW_eq⟩ := exists_isOperatorValuedSymbol_opValuedMul_eq_and_norm_le hW
  exact ⟨F, hF, hW_eq⟩

end BilateralShiftCommutant

/-! ### 3. Helson and Bownik–Ross Characterization of Reducing Subspaces -/

section HelsonBownikRoss

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma measurableSet_isStarProjection [SeparableSpace K]
    {F : UnitAddCircle → (K →L[ℂ] K)} (hF : IsOperatorValuedSymbol F) :
    MeasurableSet {t : UnitAddCircle | IsStarProjection (F t)} := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have _ : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
  have heq : {t : UnitAddCircle | IsStarProjection (F t)} =
      (⋂ x : D, {t | F t (F t x) = F t x}) ∩
        (⋂ p : D × D, {t | ⟪F t p.1, p.2⟫_ℂ = ⟪(p.1 : K), F t p.2⟫_ℂ}) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection,
      LinearMap.isSymmetricProjection_iff]
    constructor
    · rintro ⟨hidem, hsym⟩
      exact ⟨fun x ↦ DFunLike.congr_fun hidem (x : K), fun ⟨x, y⟩ ↦ hsym x y⟩
    · rintro ⟨hidem, hsym⟩
      refine ⟨?_, fun x y ↦ ?_⟩
      · apply LinearMap.ext; intro x; change F t (F t x) = F t x
        have hcl : IsClosed {x : K | F t (F t x) = F t x} :=
          isClosed_eq ((F t).continuous.comp (F t).continuous) (F t).continuous
        exact hcl.closure_subset_iff.mpr (fun y hy ↦ hidem ⟨y, hy⟩) (hD_dense x)
      · have hcl1 : ∀ y : D, IsClosed {x : K | ⟪F t x, (y : K)⟫_ℂ = ⟪x, F t y⟫_ℂ} := fun y ↦
          isClosed_eq (continuous_inner.comp ((F t).continuous.prodMk continuous_const))
            (continuous_inner.comp (continuous_id.prodMk continuous_const))
        have hx : ∀ x : K, ∀ y : D, ⟪F t x, (y : K)⟫_ℂ = ⟪x, F t y⟫_ℂ := fun x y ↦
          (hcl1 y).closure_subset_iff.mpr (fun z hz ↦ hsym (⟨z, hz⟩, y)) (hD_dense x)
        have hcl2 : IsClosed {y : K | ⟪F t x, y⟫_ℂ = ⟪x, F t y⟫_ℂ} :=
          isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id))
            (continuous_inner.comp (continuous_const.prodMk (F t).continuous))
        exact hcl2.closure_subset_iff.mpr (fun z hz ↦ hx x ⟨z, hz⟩) (hD_dense y)
  rw [heq]
  have _ : Countable D := hD_count.to_subtype
  have hFm := (isOperatorValuedSymbol_iff_measurable F).mp hF
  have hFFm := (isOperatorValuedSymbol_iff_measurable (fun t ↦ F t ∘L F t)).mp (hF.comp hF)
  refine (MeasurableSet.iInter fun x : D ↦
    (hFFm.1 (x : K)).stronglyMeasurable.measurableSet_eq_fun
      (hFm.1 (x : K)).stronglyMeasurable).inter
    (MeasurableSet.iInter fun p : D × D ↦ measurableSet_eq_fun
      (by
        have h : (fun t ↦ ⟪F t (p.1 : K), (p.2 : K)⟫_ℂ) =
            fun t ↦ conj ⟪(p.2 : K), F t (p.1 : K)⟫_ℂ := by
          ext t; exact (inner_conj_symm _ _).symm
        rw [h]
        exact Complex.continuous_conj.measurable.comp
          ((innerSL ℂ (p.2 : K)).continuous.measurable.comp (hFm.1 (p.1 : K))))
      (by
        change Measurable fun t ↦ (innerSL ℂ (p.1 : K)) (F t (p.2 : K))
        exact (innerSL ℂ (p.1 : K)).continuous.measurable.comp (hFm.1 (p.2 : K))))

/-- **Helson / Bownik–Ross reducing subspace theorem**: when `K` is separable, a closed subspace
`M` of `L²(𝕋; K)` reduces `bilateralShift` if and only if `M.toSubmodule = rangeFunctionSubmodule J`
for some measurable range function `J`. -/
theorem isReducing_bilateralShift_iff_exists_measurableRangeFunction [SeparableSpace K]
    (M : ClosedSubmodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1)))) :
    M.toSubmodule.IsReducing (bilateralShift (K := K) : Module.End ℂ _) ↔
      ∃ J : UnitAddCircle → ClosedSubmodule ℂ K,
        IsMeasurableRangeFunction J ∧ M.toSubmodule = rangeFunctionSubmodule J := by
  constructor
  · intro hM
    have hcomm : Commute M.toSubmodule.starProjection (bilateralShift (K := K)) :=
      (Submodule.isReducing_coe_iff_commute_starProjection (U := M.toSubmodule)).mp hM
    obtain ⟨F, hF, hPF⟩ := (commute_bilateralShift_iff_exists_opValuedMul
      M.toSubmodule.starProjection).mp hcomm
    have hae_proj : ∀ᵐ t ∂μT, IsStarProjection (F t) :=
      (isStarProjection_opValuedMul_iff hF).mp (hPF ▸ isStarProjection_starProjection)
    have hS_meas : MeasurableSet {t : UnitAddCircle | IsStarProjection (F t)} :=
      measurableSet_isStarProjection hF
    let _ : MeasurableSpace K := borel K
    have _ : BorelSpace K := ⟨rfl⟩
    classical
    let J : UnitAddCircle → ClosedSubmodule ℂ K := fun t ↦
      if ht : IsStarProjection (F t) then
        ⟨(F t).range, ContinuousLinearMap.IsIdempotentElem.isClosed_range ht.isIdempotentElem⟩
      else ⊥
    have hJ_proj : ∀ (t : UnitAddCircle) (x : K),
        (J t).toSubmodule.starProjection x = if IsStarProjection (F t) then F t x else 0 := by
      intro t x; dsimp only [J]; split_ifs with ht
      · obtain ⟨_, hFt⟩ := (isStarProjection_iff_eq_starProjection_range (p := F t)).mp ht
        have hcongr : (F t).range.starProjection x =
            (LinearMap.range (F t : K →ₗ[ℂ] K)).starProjection x := rfl
        rw [← hcongr, ← hFt]
      · simp
    have hJ_meas : IsMeasurableRangeFunction J := (isMeasurableRangeFunction_iff J).mpr fun x y ↦ by
      have hvec : Measurable fun t ↦ (J t).toSubmodule.starProjection x := by
        simp_rw [hJ_proj]
        exact (((isOperatorValuedSymbol_iff_measurable F).mp hF).1 x).ite hS_meas measurable_const
      have hconj : (fun t ↦ ⟪(J t).toSubmodule.starProjection x, y⟫_ℂ) =
          fun t ↦ conj ⟪y, (J t).toSubmodule.starProjection x⟫_ℂ := by
        ext t; exact (inner_conj_symm _ _).symm
      rw [hconj]
      exact Complex.continuous_conj.measurable.comp ((innerSL ℂ y).continuous.measurable.comp hvec)
    refine ⟨J, hJ_meas, ?_⟩
    have hproj_eq : M.toSubmodule.starProjection = (rangeFunctionSubmodule J).starProjection := by
      rw [hPF, ← rangeFunctionProjection_eq_starProjection J hJ_meas, rangeFunctionProjection_def]
      refine (opValuedMul_eq_iff_ae hF
        (IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection hJ_meas)).mpr ?_
      filter_upwards [hae_proj] with t ht; ext x; simp only [hJ_proj t x, ht, ↓reduceIte]
    ext f
    have hMproj : (rangeFunctionSubmodule J).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    rw [← M.toSubmodule.starProjection_eq_self_iff,
      ← (rangeFunctionSubmodule J).starProjection_eq_self_iff, hproj_eq]
  · rintro ⟨J, _, hM⟩
    rw [hM]; exact isReducing_bilateralShift_rangeFunctionSubmodule J

/-- Uniqueness of measurable range functions: two measurable range functions generate the same
subspace of `L²(𝕋; K)` if and only if they agree almost everywhere. -/
theorem rangeFunctionSubmodule_eq_iff_ae [SeparableSpace K]
    {J₁ J₂ : UnitAddCircle → ClosedSubmodule ℂ K}
    (hJ₁ : IsMeasurableRangeFunction J₁) (hJ₂ : IsMeasurableRangeFunction J₂) :
    rangeFunctionSubmodule J₁ = rangeFunctionSubmodule J₂ ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), J₁ t = J₂ t := by
  refine ⟨fun heq ↦ ?_, rangeFunctionSubmodule_eq_of_ae⟩
  have h1 : (rangeFunctionSubmodule J₁).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have h2 : (rangeFunctionSubmodule J₂).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  have hproj : rangeFunctionProjection J₁ hJ₁ = rangeFunctionProjection J₂ hJ₂ := by
    rw [rangeFunctionProjection_eq_starProjection,
      rangeFunctionProjection_eq_starProjection]
    congr 1
  rw [rangeFunctionProjection_def, rangeFunctionProjection_def,
    opValuedMul_eq_iff_ae (IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection hJ₁)
      (IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection hJ₂)] at hproj
  filter_upwards [hproj] with t ht
  ext x
  change x ∈ (J₁ t).toSubmodule ↔ x ∈ (J₂ t).toSubmodule
  rw [← (J₁ t).toSubmodule.starProjection_eq_self_iff,
    ← (J₂ t).toSubmodule.starProjection_eq_self_iff, ht]

/-- Orthogonal complement of a range-function subspace corresponds to the pointwise orthogonal
complement range function. -/
theorem rangeFunctionSubmodule_orthogonal [SeparableSpace K]
    {J : UnitAddCircle → ClosedSubmodule ℂ K} (hJ : IsMeasurableRangeFunction J) :
    (rangeFunctionSubmodule J)ᗮ = rangeFunctionSubmodule (fun t ↦ (J t)ᗮ) := by
  apply le_antisymm
  · intro g hg
    rw [mem_rangeFunctionSubmodule_iff]
    have hproj : (rangeFunctionSubmodule J).HasOrthogonalProjection :=
      Submodule.HasOrthogonalProjection.ofCompleteSpace _
    have h0 : (rangeFunctionSubmodule J).starProjection g = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr hg
    filter_upwards [starProjection_rangeFunctionSubmodule_ae hJ g,
      show (((rangeFunctionSubmodule J).starProjection g : Lp K 2 μT) : UnitAddCircle → K) =ᵐ[μT]
          0 from h0 ▸ Lp.coeFn_zero K 2 μT] with t ht1 ht2
    rw [ClosedSubmodule.mem_orthogonal]
    have hst : (J t).toSubmodule.starProjection (g t) = 0 := by rw [← ht1, ht2, Pi.zero_apply]
    exact (Submodule.starProjection_apply_eq_zero_iff _).mp hst
  · intro g hg
    rw [Submodule.mem_orthogonal]
    intro f hf
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(mem_rangeFunctionSubmodule_iff J f).mp hf,
      (mem_rangeFunctionSubmodule_iff _ g).mp hg] with t hft hgt
    exact hgt (f t) hft

/-- **Bownik–Ross range-function formula**: if `M` is the closed linear span of the bilateral shift
orbits `{U^k A_i : k ∈ ℤ, i ∈ ι}` of a countable family `A : ι → L²(𝕋; K)`, then
`J(t) = \overline{\mathrm{span}}\{A_i(t) : i ∈ ι\}` is a measurable range function and
`M.toSubmodule = rangeFunctionSubmodule J`. -/
theorem rangeFunctionSubmodule_span_closure_eq_of_bilateralShift_span {ι : Type*} [Countable ι]
    {M : ClosedSubmodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1)))}
    (A : ι → Lp K 2 (AddCircle.haarAddCircle (T := 1)))
    (hM : M.toSubmodule = (Submodule.span ℂ (Set.range fun p : ℤ × ι ↦
      bilateralShiftPow p.1 (A p.2))).topologicalClosure) :
    IsMeasurableRangeFunction (fun t ↦ (Submodule.span ℂ (Set.range fun i ↦ A i t)).closure) ∧
      M.toSubmodule = rangeFunctionSubmodule
        (fun t ↦ (Submodule.span ℂ (Set.range fun i ↦ A i t)).closure) := by
  let J : UnitAddCircle → ClosedSubmodule ℂ K :=
    fun t ↦ (Submodule.span ℂ (Set.range fun i ↦ A i t)).closure
  have hJ : IsMeasurableRangeFunction J := isMeasurableRangeFunction_span_closure A
  refine ⟨hJ, ?_⟩
  have hle : M.toSubmodule ≤ rangeFunctionSubmodule J := by
    rw [hM]
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_rangeFunctionSubmodule J)
    rw [Submodule.span_le]
    rintro _ ⟨⟨k, i⟩, rfl⟩
    rw [SetLike.mem_coe, mem_rangeFunctionSubmodule_iff]
    filter_upwards [bilateralShiftPow_ae (K := K) k (A i)] with t ht
    rw [ht]
    exact Submodule.smul_mem _ _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))
  refine le_antisymm hle fun f hf ↦ ?_
  have _ : CompleteSpace M.toSubmodule := M.isClosed.completeSpace_coe
  have hproj : M.toSubmodule.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [← M.toSubmodule.orthogonal_orthogonal]
  refine (Submodule.mem_orthogonal _ _).mpr fun g hg ↦ ?_
  have hinner_zero : ∀ i : ι, ∀ k : ℤ, ⟪bilateralShiftPow k (A i), g⟫_ℂ = 0 := fun i k ↦ by
    have hmem : bilateralShiftPow k (A i) ∈ M.toSubmodule := by
      rw [hM]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(k, i), rfl⟩)
    exact (Submodule.mem_orthogonal _ _).mp hg _ hmem
  have hae_orth_i : ∀ i : ι, ∀ᵐ t ∂μT, ⟪A i t, g t⟫_ℂ = 0 := fun i ↦ by
    have hint : Integrable (fun t ↦ ⟪A i t, g t⟫_ℂ) μT := L2.integrable_inner (A i) g
    refine hint.ae_eq_zero_of_forall_fourierCoeff_eq_zero fun k ↦ ?_
    have hcoeff : AddCircle.fourierCoeff (fun t ↦ ⟪A i t, g t⟫_ℂ) k =
        ⟪bilateralShiftPow k (A i), g⟫_ℂ := by
      rw [L2.inner_def, AddCircle.fourierCoeff]
      refine integral_congr_ae ?_
      filter_upwards [bilateralShiftPow_ae (K := K) k (A i)] with t ht
      rw [ht, inner_smul_left, smul_eq_mul, AddCircle.fourier_neg]
    rw [hcoeff, hinner_zero i k]
  have hae_orth : ∀ᵐ t ∂μT, ∀ i : ι, ⟪A i t, g t⟫_ℂ = 0 := ae_all_iff.mpr hae_orth_i
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_orth, (mem_rangeFunctionSubmodule_iff J f).mp hf] with t ht hft
  have hker : (J t).toSubmodule ≤ ((innerSL ℂ (g t)).toLinearMap).ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℂ (g t)).isClosed_ker
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      ← inner_conj_symm, ht i, map_zero]
  have hf_ker := hker ((ClosedSubmodule.mem_toSubmodule_iff (f t) (J t)).mpr hft)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hf_ker
  exact hf_ker

end HelsonBownikRoss

/-! ### 4. Bownik–Iverson Lemma -/

section BownikIverson

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [SeparableSpace K]

/-- **Bownik–Iverson Lemma (part i)**: if `M` has measurable range function `J_M` and the
operator-valued multiplier `opValuedMul F` vanishes on `M`, then `F t` vanishes on `J_M t` for
almost every `t`. -/
theorem ae_apply_eq_zero_of_eqOn_rangeFunctionSubmodule
    {M : ClosedSubmodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1)))}
    {J_M : UnitAddCircle → ClosedSubmodule ℂ K}
    (hM : M.toSubmodule = rangeFunctionSubmodule J_M) (hJ_M : IsMeasurableRangeFunction J_M)
    {F : UnitAddCircle → (K →L[ℂ] K)} (hF : IsOperatorValuedSymbol F)
    (hFM : ∀ f ∈ M, opValuedMul F f = 0) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ∀ x ∈ J_M t, F t x = 0 := by
  let P_M : UnitAddCircle → (K →L[ℂ] K) := fun t ↦ (J_M t).toSubmodule.starProjection
  have hPM : IsOperatorValuedSymbol P_M :=
    IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection hJ_M
  have hcomp_zero : opValuedMul (fun t ↦ F t ∘L P_M t) = 0 := by
    rw [opValuedMul_comp hF hPM]
    apply ContinuousLinearMap.ext fun f ↦ ?_
    rw [ContinuousLinearMap.comp_apply, zero_apply]
    change opValuedMul F (rangeFunctionProjection J_M hJ_M f) = 0
    rw [rangeFunctionProjection_eq_starProjection J_M hJ_M]
    have hmem : (rangeFunctionSubmodule J_M).starProjection f ∈ M.toSubmodule := by
      rw [hM]; exact Submodule.starProjection_apply_mem _ _
    exact hFM _ ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp hmem)
  rw [opValuedMul_eq_zero_iff_ae (hF.comp hPM)] at hcomp_zero
  filter_upwards [hcomp_zero] with t ht x hx
  have hpx : P_M t x = x := (J_M t).toSubmodule.starProjection_eq_self_iff.mpr hx
  calc F t x = (F t ∘L P_M t) x := by rw [ContinuousLinearMap.comp_apply, hpx]
    _ = 0 := by rw [ht, zero_apply]

private lemma ae_mem_range_of_opValuedMul_mapsTo
    {M N : ClosedSubmodule ℂ (Lp K 2 μT)}
    {J_M J_N : UnitAddCircle → ClosedSubmodule ℂ K}
    (hM : M.toSubmodule = rangeFunctionSubmodule J_M) (hJ_M : IsMeasurableRangeFunction J_M)
    (hN : N.toSubmodule = rangeFunctionSubmodule J_N) (hJ_N : IsMeasurableRangeFunction J_N)
    {F : UnitAddCircle → (K →L[ℂ] K)} (hF : IsOperatorValuedSymbol F)
    (hmaps : ∀ f ∈ M, opValuedMul F f ∈ N) :
    ∀ᵐ t ∂μT, ∀ x ∈ J_M t, F t x ∈ J_N t := by
  let Q : UnitAddCircle → (K →L[ℂ] K) := fun t ↦ ((J_N t)ᗮ).toSubmodule.starProjection ∘L F t
  have hQ : IsOperatorValuedSymbol Q :=
    (IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection hJ_N.orthogonal).comp hF
  have hQM : ∀ f ∈ M, opValuedMul Q f = 0 := fun f hf ↦ by
    rw [opValuedMul_comp
      (IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection hJ_N.orthogonal) hF,
      ContinuousLinearMap.comp_apply]
    change rangeFunctionProjection (fun t ↦ (J_N t)ᗮ) hJ_N.orthogonal (opValuedMul F f) = 0
    rw [rangeFunctionProjection_eq_starProjection]
    refine (Submodule.starProjection_apply_eq_zero_iff _).mpr ?_
    rw [← rangeFunctionSubmodule_orthogonal hJ_N, Submodule.orthogonal_orthogonal]
    have hmem : opValuedMul F f ∈ N.toSubmodule :=
      (ClosedSubmodule.mem_toSubmodule_iff _ _).mpr (hmaps f hf)
    rwa [← hN]
  filter_upwards [ae_apply_eq_zero_of_eqOn_rangeFunctionSubmodule hM hJ_M hQ hQM] with t ht x hx
  have hzero : ((J_N t)ᗮ).toSubmodule.starProjection (F t x) = 0 := ht x hx
  rw [← ClosedSubmodule.mem_toSubmodule_iff, ← (J_N t).toSubmodule.orthogonal_orthogonal]
  exact (Submodule.starProjection_apply_eq_zero_iff _).mp hzero

/-- **Bownik–Iverson Lemma (part ii)**: if `Ψ : M ≃L[ℂ] N` is a bounded isomorphism between
bilateral-shift reducing subspaces realized by `opValuedMul F`, then for almost every `t`,
restricting `F t` to `J_M t` gives a bounded linear isomorphism `J_M t ≃L[ℂ] J_N t`. -/
theorem ae_exists_continuousLinearEquiv_of_opValuedMul_equiv
    {M N : ClosedSubmodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1)))}
    {J_M J_N : UnitAddCircle → ClosedSubmodule ℂ K}
    (hM : M.toSubmodule = rangeFunctionSubmodule J_M) (hJ_M : IsMeasurableRangeFunction J_M)
    (hN : N.toSubmodule = rangeFunctionSubmodule J_N) (hJ_N : IsMeasurableRangeFunction J_N)
    {F : UnitAddCircle → (K →L[ℂ] K)} (hF : IsOperatorValuedSymbol F)
    (Ψ : M ≃L[ℂ] N)
    (hΨ : ∀ f : M, (Ψ f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) = opValuedMul F f) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ∃ e : J_M t ≃L[ℂ] J_N t, ∀ x : J_M t, (e x : K) = F t (x : K) := by
  let W : Lp K 2 μT →L[ℂ] Lp K 2 μT :=
    M.toSubmodule.subtypeL ∘L Ψ.symm.toContinuousLinearMap ∘L N.toSubmodule.orthogonalProjectionOnto
  have hM_red : M.toSubmodule.IsReducing (bilateralShift (K := K) : Module.End ℂ _) := by
    rw [hM]; exact isReducing_bilateralShift_rangeFunctionSubmodule J_M
  have hN_red : N.toSubmodule.IsReducing (bilateralShift (K := K) : Module.End ℂ _) := by
    rw [hN]; exact isReducing_bilateralShift_rangeFunctionSubmodule J_N
  have hW_comm : Commute W (bilateralShift (K := K)) := by
    rw [Commute, SemiconjBy]; apply ContinuousLinearMap.ext fun g ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    let p := N.toSubmodule.orthogonalProjectionOnto g
    let q := Ψ.symm p
    have hMq : bilateralShift (q : Lp K 2 μT) ∈ M := hM_red.mem_invtSubmodule q.property
    have hNp : bilateralShift (p : Lp K 2 μT) ∈ N := hN_red.mem_invtSubmodule p.property
    have hN_comm : Commute N.toSubmodule.starProjection (bilateralShift (K := K)) :=
      (Submodule.isReducing_coe_iff_commute_starProjection (U := N.toSubmodule)).mp hN_red
    have hproj_b : N.toSubmodule.orthogonalProjectionOnto (bilateralShift g) =
        ⟨bilateralShift (p : Lp K 2 μT), hNp⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_orthogonalProjectionOnto_apply, commute_apply hN_comm g,
        ← Submodule.coe_orthogonalProjectionOnto_apply]
    have hΨ_shift : Ψ ⟨bilateralShift (q : Lp K 2 μT), hMq⟩ =
        N.toSubmodule.orthogonalProjectionOnto (bilateralShift g) := by
      apply Subtype.ext
      rw [hΨ, hproj_b, commute_apply (commute_bilateralShift_opValuedMul F) (q : Lp K 2 μT),
        ← hΨ q]
      simp [q]
    have hq_shift := congrArg Ψ.symm hΨ_shift
    rw [Ψ.symm_apply_apply] at hq_shift
    change (M.toSubmodule.subtypeL (Ψ.symm (N.toSubmodule.orthogonalProjectionOnto
      (bilateralShift g)))) = bilateralShift (M.toSubmodule.subtypeL q)
    rw [← hq_shift]; rfl
  obtain ⟨G, hG, hWG⟩ := (commute_bilateralShift_iff_exists_opValuedMul W).mp hW_comm
  have h1 : ∀ᵐ t ∂μT, ∀ x ∈ J_M t, F t x ∈ J_N t :=
    ae_mem_range_of_opValuedMul_mapsTo hM hJ_M hN hJ_N hF fun f hf ↦ by
      rw [← hΨ ⟨f, hf⟩]; exact (Ψ ⟨f, hf⟩).property
  have h2 : ∀ᵐ t ∂μT, ∀ y ∈ J_N t, G t y ∈ J_M t :=
    ae_mem_range_of_opValuedMul_mapsTo hN hJ_N hM hJ_M hG fun g hg ↦ by
      rw [← hWG]; exact (Ψ.symm _).property
  have hGF : ∀ f ∈ M, opValuedMul (fun t ↦ G t ∘L F t - 1) f = 0 := fun f hf ↦ by
    change opValuedMul ((fun t ↦ G t ∘L F t) - (1 : UnitAddCircle → (K →L[ℂ] K))) f = 0
    rw [opValuedMul_sub (hG.comp hF) isOperatorValuedSymbol_one, opValuedMul_comp hG hF,
      opValuedMul_one, sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, ← hWG,
      ← hΨ ⟨f, hf⟩]
    have hW_mem : W (Ψ ⟨f, hf⟩ : Lp K 2 μT) = f := by
      change (Ψ.symm (N.toSubmodule.orthogonalProjectionOnto
        (Ψ ⟨f, hf⟩ : Lp K 2 μT)) : Lp K 2 μT) = f
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (Ψ ⟨f, hf⟩), Ψ.symm_apply_apply]
    rw [hW_mem, sub_self]
  have hFG : ∀ g ∈ N, opValuedMul (fun t ↦ F t ∘L G t - 1) g = 0 := fun g hg ↦ by
    change opValuedMul ((fun t ↦ F t ∘L G t) - (1 : UnitAddCircle → (K →L[ℂ] K))) g = 0
    rw [opValuedMul_sub (hF.comp hG) isOperatorValuedSymbol_one, opValuedMul_comp hF hG,
      opValuedMul_one, sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, ← hWG]
    have hWg : W g = (Ψ.symm ⟨g, hg⟩ : Lp K 2 μT) := by
      change (Ψ.symm (N.toSubmodule.orthogonalProjectionOnto g) : Lp K 2 μT) = _
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨g, hg⟩ : N)]
    rw [hWg, ← hΨ (Ψ.symm ⟨g, hg⟩), Ψ.apply_symm_apply, sub_self]
  have h3 := ae_apply_eq_zero_of_eqOn_rangeFunctionSubmodule hM hJ_M ((hG.comp hF).sub
    isOperatorValuedSymbol_one) hGF
  have h4 := ae_apply_eq_zero_of_eqOn_rangeFunctionSubmodule hN hJ_N ((hF.comp hG).sub
    isOperatorValuedSymbol_one) hFG
  filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
  let toCLM : J_M t →L[ℂ] J_N t :=
    (F t ∘L (J_M t).toSubmodule.subtypeL).codRestrict
        (J_N t).toSubmodule fun x ↦ ht1 x.val x.property
  let invCLM : J_N t →L[ℂ] J_M t :=
    (G t ∘L (J_N t).toSubmodule.subtypeL).codRestrict
        (J_M t).toSubmodule fun y ↦ ht2 y.val y.property
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap toCLM invCLM
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext (sub_eq_zero.mp (ht4 y.val y.property)))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext (sub_eq_zero.mp (ht3 x.val x.property))),
    fun _ ↦ rfl⟩

end BownikIverson

/-! ### 5. Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- Every constant range function `t ↦ V` is measurable. -/
theorem isMeasurableRangeFunction_const {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (V : ClosedSubmodule ℂ K) :
    IsMeasurableRangeFunction (fun _ : UnitAddCircle ↦ V) :=
  (isMeasurableRangeFunction_iff _).mpr fun _ _ ↦ measurable_const

/-- The constant full-space range function generates all of `L²(𝕋; K)`. -/
@[simp]
theorem rangeFunctionSubmodule_const_top {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] :
    rangeFunctionSubmodule (fun _ : UnitAddCircle ↦ (⊤ : ClosedSubmodule ℂ K)) = ⊤ := by
  ext f; simp [mem_rangeFunctionSubmodule_iff]

/-- The constant zero-subspace range function generates `{0}` in `L²(𝕋; K)`. -/
@[simp]
theorem rangeFunctionSubmodule_const_bot {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] :
    rangeFunctionSubmodule (fun _ : UnitAddCircle ↦ (⊥ : ClosedSubmodule ℂ K)) = ⊥ := by
  ext f
  rw [mem_rangeFunctionSubmodule_iff, Submodule.mem_bot]
  refine ⟨fun h ↦ Lp.ext ?_, fun hf ↦ ?_⟩
  · filter_upwards [h, Lp.coeFn_zero K 2 μT] with t h1 h2
    rw [h2, Pi.zero_apply]; exact ClosedSubmodule.mem_bot.mp h1
  · subst hf
    exact (Lp.coeFn_zero K 2 μT).mono fun _ h ↦ by rw [h, Pi.zero_apply]; exact zero_mem _

private def halfCircleSet : Set UnitAddCircle :=
  {t | 0 < (AddCircle.fourier (T := (1 : ℝ)) 1 t).re}

private lemma measurableSet_halfCircleSet : MeasurableSet halfCircleSet :=
  (isOpen_lt continuous_const
    (Complex.continuous_re.comp (AddCircle.fourier (T := (1 : ℝ)) 1).continuous)).measurableSet

/-- Concrete two-valued range function on `EuclideanSpace ℂ (Fin 2)` selecting the first
coordinate line on the right half-circle and the second coordinate line elsewhere. -/
def halfCircleSplit : UnitAddCircle → ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) := by
  classical
  let line₀ : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (Submodule.span ℂ {EuclideanSpace.single 0 (1 : ℂ)}).closure
  let line₁ : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (Submodule.span ℂ {EuclideanSpace.single 1 (1 : ℂ)}).closure
  exact fun t ↦ if t ∈ halfCircleSet then line₀ else line₁

/-- The two-valued range function `halfCircleSplit` is measurable. -/
theorem isMeasurableRangeFunction_halfCircleSplit :
    IsMeasurableRangeFunction halfCircleSplit := by
  classical
  refine (isMeasurableRangeFunction_iff _).mpr fun x y ↦ ?_
  have heq : (fun t ↦ ⟪(halfCircleSplit t).toSubmodule.starProjection x, y⟫_ℂ) =
      fun t ↦ if t ∈ halfCircleSet then
        ⟪((Submodule.span ℂ {EuclideanSpace.single 0 (1 : ℂ)}).closure :
          ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))).toSubmodule.starProjection x, y⟫_ℂ
      else
        ⟪((Submodule.span ℂ {EuclideanSpace.single 1 (1 : ℂ)}).closure :
          ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))).toSubmodule.starProjection x, y⟫_ℂ := by
    ext t; dsimp only [halfCircleSplit]; split_ifs <;> rfl
  rw [heq]; exact measurable_const.ite measurableSet_halfCircleSet measurable_const

/-- `rangeFunctionSubmodule halfCircleSplit` is genuinely non-constant: it equals no
`rangeFunctionSubmodule (fun _ ↦ V)`. -/
theorem not_exists_const_rangeFunctionSubmodule_halfCircleSplit :
    ¬ ∃ V : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)),
      rangeFunctionSubmodule halfCircleSplit = rangeFunctionSubmodule (fun _ ↦ V) := by
  classical
  rintro ⟨V, hV⟩
  rw [rangeFunctionSubmodule_eq_iff_ae isMeasurableRangeFunction_halfCircleSplit
    (isMeasurableRangeFunction_const V)] at hV
  have hpos1 : 0 < μT halfCircleSet := by
    refine IsOpen.measure_pos μT (isOpen_lt continuous_const
      (Complex.continuous_re.comp (AddCircle.fourier (T := (1 : ℝ)) 1).continuous)) ⟨0, ?_⟩
    simp [halfCircleSet]
  let oppSet : Set UnitAddCircle := {t | (AddCircle.fourier (T := (1 : ℝ)) 1 t).re < 0}
  have hpos2 : 0 < μT oppSet := by
    refine IsOpen.measure_pos μT (isOpen_lt
      (Complex.continuous_re.comp (AddCircle.fourier (T := (1 : ℝ)) 1).continuous) continuous_const)
      ⟨((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
    change (AddCircle.fourier (T := (1 : ℝ)) 1 ((1 / 2 : ℝ) : UnitAddCircle)).re < 0
    rw [AddCircle.fourier_coe_apply,
      show (2 * Real.pi * Complex.I * (1 : ℤ) * (1 / 2 : ℝ) / (1 : ℝ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring]
    simp
  obtain ⟨t₁, ht₁, hV₁⟩ : ∃ t ∈ halfCircleSet, halfCircleSplit t = V := by
    by_contra hnone; push Not at hnone
    have hsub : halfCircleSet ⊆ {t | ¬ halfCircleSplit t = V} := fun t ht hmem ↦ hnone t ht hmem
    exact hpos1.ne' (measure_mono_null hsub (ae_iff.mp hV))
  obtain ⟨t₂, ht₂, hV₂⟩ : ∃ t ∈ oppSet, halfCircleSplit t = V := by
    by_contra hnone; push Not at hnone
    have hsub : oppSet ⊆ {t | ¬ halfCircleSplit t = V} := fun t ht hmem ↦ hnone t ht hmem
    exact hpos2.ne' (measure_mono_null hsub (ae_iff.mp hV))
  have hnot : t₂ ∉ halfCircleSet := fun h ↦ by
    have h1 : (0 : ℝ) < (AddCircle.fourier (T := (1 : ℝ)) 1 t₂).re := h
    have h2 : (AddCircle.fourier (T := (1 : ℝ)) 1 t₂).re < 0 := ht₂
    linarith
  have hlines : (Submodule.span ℂ {EuclideanSpace.single (0 : Fin 2) (1 : ℂ)}).closure =
      (Submodule.span ℂ {EuclideanSpace.single (1 : Fin 2) (1 : ℂ)}).closure := by
    calc (Submodule.span ℂ {EuclideanSpace.single (0 : Fin 2) (1 : ℂ)}).closure
        = halfCircleSplit t₁ := by simp [halfCircleSplit, ht₁]
      _ = V := hV₁
      _ = halfCircleSplit t₂ := hV₂.symm
      _ = (Submodule.span ℂ {EuclideanSpace.single (1 : Fin 2) (1 : ℂ)}).closure := by
          simp [halfCircleSplit, hnot]
  have he0_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈
      (Submodule.span ℂ {EuclideanSpace.single (1 : Fin 2) (1 : ℂ)}).topologicalClosure := by
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈
        (Submodule.span ℂ {EuclideanSpace.single (1 : Fin 2) (1 : ℂ)}).closure := by
      rw [← hlines]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_singleton _))
    exact hmem
  have he0_orth : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈
      (Submodule.span ℂ {EuclideanSpace.single (1 : Fin 2) (1 : ℂ)}).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_smul_left, EuclideanSpace.inner_single_right]
    simp
  have hself : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℂ)⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp he0_orth _ he0_mem
  simp at hself

/-- `rangeFunctionSubmodule halfCircleSplit` is nonzero. -/
theorem rangeFunctionSubmodule_halfCircleSplit_ne_bot :
    rangeFunctionSubmodule halfCircleSplit ≠ ⊥ := fun h ↦
  not_exists_const_rangeFunctionSubmodule_halfCircleSplit
    ⟨⊥, h.trans rangeFunctionSubmodule_const_bot.symm⟩

/-- `rangeFunctionSubmodule halfCircleSplit` is a proper subspace of `L²(𝕋; ℂ²)`. -/
theorem rangeFunctionSubmodule_halfCircleSplit_ne_top :
    rangeFunctionSubmodule halfCircleSplit ≠ ⊤ := fun h ↦
  not_exists_const_rangeFunctionSubmodule_halfCircleSplit
    ⟨⊤, h.trans rangeFunctionSubmodule_const_top.symm⟩

/-- Negative witness: `TauCeti.hardySubmodule` does not reduce `bilateralShift` on `L²(𝕋; ℂ)`. -/
theorem not_isReducing_bilateralShift_hardySubmodule :
    ¬ hardySubmodule.IsReducing (bilateralShift (K := ℂ) : Module.End ℂ _) := by
  intro hred
  have hinv : (bilateralShift (K := ℂ)).adjoint (AddCircle.fourierBasis (T :=
      1) 0) ∈ hardySubmodule := by
    rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint] at hred
    exact hred.2 (fourierBasis_mem_hardySubmodule 0)
  rw [adjoint_bilateralShift, mem_hardySubmodule_iff] at hinv
  have hneg1 := hinv (-1) (by omega)
  have hbf : bilateralShiftPow (K := ℂ) (-1) (AddCircle.fourierBasis (T := 1) 0) =
      AddCircle.fourierBasis (T := 1) (-1) := by
    apply Lp.ext
    filter_upwards [bilateralShiftPow_ae (K := ℂ) (-1) (AddCircle.fourierBasis (T := 1) 0),
      AddCircle.coeFn_fourierLp (T := 1) 2 0, AddCircle.coeFn_fourierLp (T :=
          1) 2 (-1)] with t h1 h0 hm1
    rw [← AddCircle.coe_fourierBasis] at h0 hm1
    rw [h1, h0, AddCircle.fourier_zero, smul_eq_mul, mul_one, hm1]
  rw [hbf, AddCircle.coe_fourierBasis, fourierCoeff_fourierLp] at hneg1
  simp at hneg1

/-- Negative witness: `TauCeti.hardySubmodule` is not a range-function subspace. -/
theorem not_exists_rangeFunctionSubmodule_hardySubmodule :
    ¬ ∃ J : UnitAddCircle → ClosedSubmodule ℂ ℂ, hardySubmodule = rangeFunctionSubmodule J := by
  rintro ⟨J, hJ⟩
  apply not_isReducing_bilateralShift_hardySubmodule
  rw [hJ]
  exact isReducing_bilateralShift_rangeFunctionSubmodule J

/-- Negative witness: `hardySubmodule.starProjection` does not commute with `bilateralShift`. -/
theorem not_commute_hardySubmodule_starProjection_bilateralShift :
    ¬ Commute hardySubmodule.starProjection (bilateralShift (K := ℂ)) := by
  rw [← Submodule.isReducing_coe_iff_commute_starProjection]
  exact not_isReducing_bilateralShift_hardySubmodule

/-- Negative witness: `hardySubmodule.starProjection` is not `opValuedMul F` for any symbol `F`. -/
theorem not_exists_opValuedMul_hardySubmodule_starProjection :
    ¬ ∃ F : UnitAddCircle → (ℂ →L[ℂ] ℂ),
      IsOperatorValuedSymbol F ∧ hardySubmodule.starProjection = opValuedMul F := by
  rintro ⟨F, _, hF⟩
  apply not_commute_hardySubmodule_starProjection_bilateralShift
  rw [hF]
  exact commute_bilateralShift_opValuedMul F

end Witnesses

end RangeFunction
