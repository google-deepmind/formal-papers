/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.VectorHardyShift

/-!
# Measurable Range Functions and Operator-Valued Multipliers on $L^2(\mathbb{T}; K)$

Develops measurable range functions `J : UnitAddCircle → ClosedSubmodule ℂ K` and their associated
closed reducing subspaces `RangeFunction.rangeFunctionSubmodule J ⊆ L²(𝕋; K)` and bounded
weakly-measurable operator-valued symbols `RangeFunction.IsOperatorValuedSymbol` with induced
multiplication operators `RangeFunction.opValuedMul`.

## Main declarations

* Measurable range functions: `RangeFunction.IsMeasurableRangeFunction`,
  `RangeFunction.isMeasurableRangeFunction_def`, `RangeFunction.isMeasurableRangeFunction_iff`,
  `RangeFunction.IsMeasurableRangeFunction.orthogonal`,
  `RangeFunction.IsMeasurableRangeFunction.stronglyMeasurable_starProjection`,
  `RangeFunction.IsMeasurableRangeFunction.measurable_starProjection`,
  `RangeFunction.isMeasurableRangeFunction_span_closure`.
* Range function submodules: `RangeFunction.rangeFunctionSubmodule`,
  `RangeFunction.mem_rangeFunctionSubmodule_iff`,
  `RangeFunction.isClosed_rangeFunctionSubmodule`,
  `RangeFunction.instCompleteSpaceRangeFunctionSubmodule`,
  `RangeFunction.rangeFunctionSubmodule_eq_of_ae`,
  `RangeFunction.isReducing_bilateralShift_rangeFunctionSubmodule`.
* Operator-valued symbols and multipliers: `RangeFunction.IsOperatorValuedSymbol`,
  `RangeFunction.isOperatorValuedSymbol_def`, `RangeFunction.isOperatorValuedSymbol_iff`,
  `RangeFunction.isOperatorValuedSymbol_iff_measurable`,
  `RangeFunction.isOperatorValuedSymbol_iff_stronglyMeasurable`,
  `RangeFunction.isOperatorValuedSymbol_const`, `RangeFunction.isOperatorValuedSymbol_one`,
  `RangeFunction.IsOperatorValuedSymbol.add`, `RangeFunction.IsOperatorValuedSymbol.sub`,
  `RangeFunction.IsOperatorValuedSymbol.neg`, `RangeFunction.IsOperatorValuedSymbol.smul`,
  `RangeFunction.IsOperatorValuedSymbol.comp`, `RangeFunction.IsOperatorValuedSymbol.adjoint`,
  `RangeFunction.IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection`,
  `RangeFunction.opValuedMul`, `RangeFunction.opValuedMul_ae`,
  `RangeFunction.norm_opValuedMul_le`, `RangeFunction.ae_norm_le_norm_opValuedMul`,
  `RangeFunction.commute_bilateralShift_opValuedMul`, `RangeFunction.opValuedMul_const`,
  `RangeFunction.opValuedMul_one`, `RangeFunction.opValuedMul_add`,
  `RangeFunction.opValuedMul_sub`, `RangeFunction.opValuedMul_neg`,
  `RangeFunction.opValuedMul_smul`, `RangeFunction.opValuedMul_comp`,
  `RangeFunction.opValuedMul_adjoint`, `RangeFunction.opValuedMul_eq_zero_iff_ae`,
  `RangeFunction.opValuedMul_eq_iff_ae`.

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
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace RangeFunction

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

/-! ### 1. Measurable Range Functions -/

section MeasurableRangeFunction

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A range function `J : UnitAddCircle → ClosedSubmodule ℂ K` is measurable if every matrix
entry `t ↦ ⟪P_{J(t)} x, y⟫` of its pointwise orthogonal projection is Borel measurable. -/
def IsMeasurableRangeFunction (J : UnitAddCircle → ClosedSubmodule ℂ K) : Prop :=
  ∀ x y : K, Measurable fun t ↦ ⟪(J t).toSubmodule.starProjection x, y⟫_ℂ

/-- Definitional unfolding of `RangeFunction.IsMeasurableRangeFunction`. -/
theorem isMeasurableRangeFunction_def (J : UnitAddCircle → ClosedSubmodule ℂ K) :
    IsMeasurableRangeFunction J =
      (∀ x y : K, Measurable fun t ↦ ⟪(J t).toSubmodule.starProjection x, y⟫_ℂ) :=
  (rfl)

/-- Characterization of `RangeFunction.IsMeasurableRangeFunction`. -/
@[simp, grind =]
theorem isMeasurableRangeFunction_iff (J : UnitAddCircle → ClosedSubmodule ℂ K) :
    IsMeasurableRangeFunction J ↔
      ∀ x y : K, Measurable fun t ↦ ⟪(J t).toSubmodule.starProjection x, y⟫_ℂ :=
  Iff.rfl

/-- Passing to the pointwise orthogonal complement preserves measurability of a range
function. -/
theorem IsMeasurableRangeFunction.orthogonal {J : UnitAddCircle → ClosedSubmodule ℂ K}
    (hJ : IsMeasurableRangeFunction J) :
    IsMeasurableRangeFunction (fun t ↦ (J t)ᗮ) := by
  intro x y
  have heq : (fun t ↦ ⟪((J t)ᗮ).toSubmodule.starProjection x, y⟫_ℂ) =
      fun t ↦ ⟪x, y⟫_ℂ - ⟪(J t).toSubmodule.starProjection x, y⟫_ℂ := by
    ext t
    change ⟪(J t).toSubmoduleᗮ.starProjection x, y⟫_ℂ = _
    rw [Submodule.starProjection_orthogonal_val, inner_sub_left]
  rw [heq]
  exact measurable_const.sub (hJ x y)

private lemma countable_of_orthonormal {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SeparableSpace H] {v : ι → H} (hv : Orthonormal ℂ v) :
    Countable ι := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ Metric.ball (v i) (1 / 2)) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hdist : dist (v i) (v j) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq (𝕜 := ℂ),
        hv.1 i, hv.1 j, hv.2 hij, map_zero]
      norm_num
    have hgt : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

/-- For a separable Hilbert space `K`, measurability of a range function `J` implies strong
measurability of `t ↦ P_{J(t)} x` for every `x : K`. -/
theorem IsMeasurableRangeFunction.stronglyMeasurable_starProjection [SeparableSpace K]
    {J : UnitAddCircle → ClosedSubmodule ℂ K} (hJ : IsMeasurableRangeFunction J) (x : K) :
    StronglyMeasurable fun t ↦ (J t).toSubmodule.starProjection x := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  have hw : Countable w := countable_of_orthonormal b.orthonormal
  refine StronglyMeasurable.hasSum (L := SummationFilter.unconditional w)
    (f := fun i t ↦ ⟪b i, (J t).toSubmodule.starProjection x⟫_ℂ • b i) ?_ ?_
  · intro i
    have hinner : (fun t ↦ ⟪b i, (J t).toSubmodule.starProjection x⟫_ℂ) =
        fun t ↦ conj ⟪(J t).toSubmodule.starProjection x, b i⟫_ℂ := by
      ext t
      exact (inner_conj_symm _ _).symm
    have hm : StronglyMeasurable fun t ↦ ⟪b i, (J t).toSubmodule.starProjection x⟫_ℂ := by
      rw [hinner]
      exact (Complex.continuous_conj.measurable.comp (hJ x (b i))).stronglyMeasurable
    exact hm.smul_const (b i)
  · intro t
    simpa only [b.repr_apply_apply] using b.hasSum_repr ((J t).toSubmodule.starProjection x)

/-- For a separable Hilbert space `K`, measurability of a range function `J` implies Borel
measurability of `t ↦ P_{J(t)} x` for every `x : K`. -/
theorem IsMeasurableRangeFunction.measurable_starProjection [SeparableSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {J : UnitAddCircle → ClosedSubmodule ℂ K} (hJ : IsMeasurableRangeFunction J) (x : K) :
    Measurable fun t ↦ (J t).toSubmodule.starProjection x :=
  (hJ.stronglyMeasurable_starProjection x).measurable

private def qratComplex (q : ℚ × ℚ) : ℂ :=
  (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

private lemma denseRange_qratComplex : DenseRange qratComplex := by
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun z ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x₁, hx₁, hqa⟩ := Metric.mem_closure_iff.mp
    ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ z.re) (ε / 2) (half_pos hε)
  obtain ⟨x₂, hx₂, hqb⟩ := Metric.mem_closure_iff.mp
    ((Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ Set.mem_univ z.im) (ε / 2) (half_pos hε)
  rcases hx₁ with ⟨a, rfl⟩
  rcases hx₂ with ⟨b, rfl⟩
  refine ⟨qratComplex (a, b), ⟨(a, b), rfl⟩, ?_⟩
  have hsub : z - qratComplex (a, b) =
      ((z.re - (a : ℝ) : ℝ) : ℂ) + ((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [qratComplex]
  rw [dist_eq_norm, hsub]
  calc ‖((z.re - (a : ℝ) : ℝ) : ℂ) + ((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((z.re - (a : ℝ) : ℝ) : ℂ)‖ + ‖((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = dist z.re (a : ℝ) + dist z.im (b : ℝ) := by
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.dist_eq]
    _ < ε / 2 + ε / 2 := add_lt_add hqa hqb
    _ = ε := add_halves ε

private def qratSum {ι : Type*} (f : ι → UnitAddCircle → K)
    (xs : List (ι × (ℚ × ℚ))) (t : UnitAddCircle) : K :=
  (xs.map fun p ↦ qratComplex p.2 • f p.1 t).sum

omit [CompleteSpace K] in
private lemma stronglyMeasurable_qratSum {ι : Type*} (f : ι → Lp K 2 μT)
    (xs : List (ι × (ℚ × ℚ))) :
    StronglyMeasurable (qratSum (fun i ↦ (f i : UnitAddCircle → K)) xs) := by
  induction xs with
  | nil =>
      change StronglyMeasurable (fun _ : UnitAddCircle ↦ (0 : K))
      exact stronglyMeasurable_const
  | cons p xs ih =>
      have hcons : qratSum (fun i ↦ (f i : UnitAddCircle → K)) (p :: xs) =
          fun t ↦ qratComplex p.2 • (f p.1 : UnitAddCircle → K) t +
            qratSum (fun i ↦ (f i : UnitAddCircle → K)) xs t := by
        ext t
        simp only [qratSum, List.map_cons, List.sum_cons]
      rw [hcons]
      exact ((Lp.stronglyMeasurable (f p.1)).const_smul _).add ih

private lemma qratComplex_mul (q₁ q₂ : ℚ × ℚ) :
    qratComplex (q₁.1 * q₂.1 - q₁.2 * q₂.2, q₁.1 * q₂.2 + q₁.2 * q₂.1) =
      qratComplex q₁ * qratComplex q₂ := by
  simp only [qratComplex]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

private def qratSmul (q : ℚ × ℚ) {ι : Type*} (xs : List (ι × (ℚ × ℚ))) : List (ι × (ℚ × ℚ)) :=
  xs.map fun p ↦ (p.1, (q.1 * p.2.1 - q.2 * p.2.2, q.1 * p.2.2 + q.2 * p.2.1))

omit [CompleteSpace K] in
private lemma qratSum_qratSmul {ι : Type*} (g : ι → K) (q : ℚ × ℚ)
    (xs : List (ι × (ℚ × ℚ))) :
    ((qratSmul q xs).map fun p ↦ qratComplex p.2 • g p.1).sum =
      qratComplex q • (xs.map fun p ↦ qratComplex p.2 • g p.1).sum := by
  induction xs with
  | nil => simp [qratSmul]
  | cons p xs ih =>
      simp only [qratSmul, List.map_cons, List.sum_cons, smul_add] at ih ⊢
      rw [ih, qratComplex_mul, mul_smul]

private def qratSpanSubmodule {ι : Type*} (g : ι → K) : Submodule ℂ K where
  carrier := closure (Set.range (fun xs : List (ι × (ℚ × ℚ)) ↦
    (xs.map fun p ↦ qratComplex p.2 • g p.1).sum))
  zero_mem' := subset_closure ⟨[], by simp⟩
  add_mem' {x y} hx hy := by
    rw [Metric.mem_closure_iff] at hx hy ⊢
    intro ε hε
    obtain ⟨_, ⟨xs, rfl⟩, hxa⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨_, ⟨ys, rfl⟩, hyb⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨((xs ++ ys).map fun p ↦ qratComplex p.2 • g p.1).sum, ⟨xs ++ ys, rfl⟩, ?_⟩
    rw [List.map_append, List.sum_append]
    exact (dist_add_add_le _ _ _ _).trans_lt ((add_lt_add hxa hyb).trans_eq (add_halves ε))
  smul_mem' c {x} hx := by
    rw [Metric.mem_closure_iff] at hx ⊢
    intro ε hε
    have hx_pos : 0 < ‖x‖ + 1 := by positivity
    obtain ⟨_, ⟨q, rfl⟩, hcq⟩ := Metric.mem_closure_iff.mp
      (denseRange_qratComplex.closure_eq ▸ Set.mem_univ c)
      (min (ε / (2 * (‖x‖ + 1))) 1) (lt_min (by positivity) one_pos)
    have hq_le : ‖qratComplex q‖ ≤ ‖c‖ + 1 := by
      have h1 : ‖c - qratComplex q‖ < 1 :=
        (dist_eq_norm c (qratComplex q) ▸ hcq).trans_le (min_le_right _ _)
      have h2 := norm_sub_norm_le (qratComplex q) c
      rw [norm_sub_rev] at h2
      linarith
    obtain ⟨_, ⟨xs, rfl⟩, hxa⟩ := hx (ε / (2 * (‖c‖ + 1))) (by positivity)
    refine ⟨((qratSmul q xs).map fun p ↦ qratComplex p.2 • g p.1).sum, ⟨qratSmul q xs, rfl⟩, ?_⟩
    rw [qratSum_qratSmul]
    rw [dist_eq_norm] at hcq hxa ⊢
    have h1 : ‖(c - qratComplex q) • x‖ < ε / 2 := by
      rw [norm_smul]
      calc ‖c - qratComplex q‖ * ‖x‖
          ≤ ‖c - qratComplex q‖ * (‖x‖ + 1) := by gcongr; linarith
        _ < (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) := by
            gcongr; exact hcq.trans_le (min_le_left _ _)
        _ = ε / 2 := by field_simp
    have h2 : ‖qratComplex q • (x - (xs.map fun p ↦ qratComplex p.2 • g p.1).sum)‖ < ε / 2 := by
      rw [norm_smul]
      calc ‖qratComplex q‖ * ‖x - (xs.map fun p ↦ qratComplex p.2 • g p.1).sum‖
          ≤ (‖c‖ + 1) * ‖x - (xs.map fun p ↦ qratComplex p.2 • g p.1).sum‖ := by gcongr
        _ < (‖c‖ + 1) * (ε / (2 * (‖c‖ + 1))) := by gcongr
        _ = ε / 2 := by field_simp
    calc ‖c • x - qratComplex q • (xs.map fun p ↦ qratComplex p.2 • g p.1).sum‖
        = ‖(c - qratComplex q) • x +
            qratComplex q • (x - (xs.map fun p ↦ qratComplex p.2 • g p.1).sum)‖ := by
          rw [sub_smul, smul_sub]
          abel_nf
      _ ≤ ‖(c - qratComplex q) • x‖ +
            ‖qratComplex q • (x - (xs.map fun p ↦ qratComplex p.2 • g p.1).sum)‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

omit [CompleteSpace K] in
private lemma closure_qratSum_eq_closure_span {ι : Type*} (g : ι → K) :
    closure (Set.range (fun xs : List (ι × (ℚ × ℚ)) ↦
      (xs.map fun p ↦ qratComplex p.2 • g p.1).sum)) =
      closure (Submodule.span ℂ (Set.range g) : Set K) := by
  have hsub : Set.range (fun xs : List (ι × (ℚ × ℚ)) ↦
      (xs.map fun p ↦ qratComplex p.2 • g p.1).sum) ⊆
      (Submodule.span ℂ (Set.range g) : Set K) := by
    rintro _ ⟨xs, rfl⟩
    induction xs with
    | nil => exact Submodule.zero_mem _
    | cons p xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.1, rfl⟩)) ih
  refine le_antisymm (closure_mono hsub) ?_
  have hspan : Submodule.span ℂ (Set.range g) ≤ qratSpanSubmodule g := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact subset_closure ⟨[(i, (1, 0))], by simp [qratComplex]⟩
  exact closure_minimal hspan isClosed_closure

/-- For any countable family `f : ι → L²(𝕋; K)`, the closure of the pointwise span
`t ↦ (Submodule.span ℂ (Set.range fun i ↦ f i t)).closure` is a measurable range function. -/
theorem isMeasurableRangeFunction_span_closure {ι : Type*} [Countable ι]
    (f : ι → Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    IsMeasurableRangeFunction (fun t ↦ (Submodule.span ℂ (Set.range fun i ↦ f i t)).closure) := by
  let g : List (ι × (ℚ × ℚ)) → UnitAddCircle → K :=
    qratSum (fun i ↦ (f i : UnitAddCircle → K))
  have hg_sm : ∀ xs, StronglyMeasurable (g xs) := stronglyMeasurable_qratSum f
  have hnorm_meas : ∀ x : K,
      Measurable fun t ↦ ‖((Submodule.span ℂ (Set.range fun i ↦ f i t)).closure :
        ClosedSubmodule ℂ K).toSubmodule.starProjection x‖ ^ 2 := by
    intro x
    have h_eq : (fun t ↦ ‖((Submodule.span ℂ (Set.range fun i ↦ f i t)).closure :
        ClosedSubmodule ℂ K).toSubmodule.starProjection x‖ ^ 2) =
        fun t ↦ ‖x‖ ^ 2 - (⨅ xs : List (ι × (ℚ × ℚ)), ‖x - g xs t‖) ^ 2 := by
      ext t
      let Jt := (Submodule.span ℂ (Set.range fun i ↦ f i t)).closure
      have hpyth := Jt.toSubmodule.norm_sq_eq_add_norm_sq_starProjection x
      have horth : Jt.toSubmoduleᗮ.starProjection x = x - Jt.toSubmodule.starProjection x :=
        Submodule.starProjection_orthogonal_val _
      rw [horth] at hpyth
      have hdist : ‖x - Jt.toSubmodule.starProjection x‖ =
          ⨅ xs : List (ι × (ℚ × ℚ)), ‖x - g xs t‖ := by
        rw [← dist_eq_norm, Jt.toSubmodule.dist_starProjection_eq_infDist]
        change Metric.infDist x (closure (Submodule.span ℂ (Set.range fun i ↦ f i t) : Set K)) = _
        rw [← closure_qratSum_eq_closure_span (fun i ↦ f i t), Metric.infDist_closure,
          Metric.infDist_eq_iInf]
        refine le_antisymm ?_ ?_
        · refine le_ciInf fun xs ↦ ?_
          exact (ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact dist_nonneg⟩ ⟨g xs t, ⟨xs, rfl⟩⟩).trans_eq
            (dist_eq_norm _ _)
        · refine le_ciInf fun y ↦ ?_
          rcases y with ⟨y, xs, hxs⟩
          refine ciInf_le_of_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ xs ?_
          change ‖x - g xs t‖ ≤ dist x y
          rw [← hxs, dist_eq_norm]
          exact le_rfl
      rw [← hdist]
      linarith
    rw [h_eq]
    refine measurable_const.sub ((Measurable.iInf fun xs ↦ ?_).pow_const 2)
    exact (stronglyMeasurable_const.sub (hg_sm xs)).norm.measurable
  intro x y
  have hself : ∀ (U : ClosedSubmodule ℂ K) (z : K),
      ⟪U.toSubmodule.starProjection z, z⟫_ℂ = ((‖U.toSubmodule.starProjection z‖ ^ 2 : ℝ) : ℂ) := by
    intro U z
    calc ⟪U.toSubmodule.starProjection z, z⟫_ℂ
        = ⟪U.toSubmodule.starProjection z,
            U.toSubmodule.starProjection z + (z - U.toSubmodule.starProjection z)⟫_ℂ := by
          rw [add_sub_cancel]
      _ = ⟪U.toSubmodule.starProjection z, U.toSubmodule.starProjection z⟫_ℂ +
            ⟪U.toSubmodule.starProjection z, z - U.toSubmodule.starProjection z⟫_ℂ :=
          inner_add_right _ _ _
      _ = ((‖U.toSubmodule.starProjection z‖ ^ 2 : ℝ) : ℂ) + 0 := by
          rw [inner_self_eq_norm_sq_to_K]
          push_cast
          congr 1
          rw [← inner_conj_symm,
            U.toSubmodule.starProjection_inner_eq_zero z _ (Submodule.starProjection_apply_mem _ _),
            map_zero]
      _ = ((‖U.toSubmodule.starProjection z‖ ^ 2 : ℝ) : ℂ) := add_zero _
  have hpol_t : ∀ t : UnitAddCircle,
      ⟪((Submodule.span ℂ (Set.range fun i ↦ f i t)).closure :
          ClosedSubmodule ℂ K).toSubmodule.starProjection x, y⟫_ℂ =
        ((‖((Submodule.span ℂ (Set.range fun i ↦ f i t)).closure :
            ClosedSubmodule ℂ K).toSubmodule.starProjection (x + y)‖ ^ 2 : ℝ) -
         (‖((Submodule.span ℂ (Set.range fun i ↦ f i t)).closure :
            ClosedSubmodule ℂ K).toSubmodule.starProjection (x - y)‖ ^ 2 : ℝ) -
         Complex.I * (‖((Submodule.span ℂ (Set.range fun i ↦ f i t)).closure :
            ClosedSubmodule ℂ K).toSubmodule.starProjection (x + Complex.I • y)‖ ^ 2 : ℝ) +
         Complex.I * (‖((Submodule.span ℂ (Set.range fun i ↦ f i t)).closure :
            ClosedSubmodule ℂ K).toSubmodule.starProjection (x - Complex.I • y)‖ ^ 2 : ℝ)) / 4 := by
    intro t
    let U := (Submodule.span ℂ (Set.range fun i ↦ f i t)).closure
    have h := inner_map_polarization' U.toSubmodule.starProjection.toLinearMap x y
    simpa only [LinearMap.coe_ofClass, ContinuousLinearMap.coe_coe, hself U] using h
  rw [funext hpol_t]
  refine ((((Complex.continuous_ofReal.measurable.comp (hnorm_meas (x + y))).sub
    (Complex.continuous_ofReal.measurable.comp (hnorm_meas (x - y)))).sub
    ((Complex.continuous_ofReal.measurable.comp
      (hnorm_meas (x + Complex.I • y))).const_mul _)).add
    ((Complex.continuous_ofReal.measurable.comp
      (hnorm_meas (x - Complex.I • y))).const_mul _)).div_const _

end MeasurableRangeFunction

/-! ### 2. Range Function Submodules -/

section RangeFunctionSubmodule

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The submodule `M_J = {f ∈ L²(𝕋; K) : f(t) ∈ J(t) a.e.}` associated to a range function
`J : UnitAddCircle → ClosedSubmodule ℂ K`. -/
def rangeFunctionSubmodule (J : UnitAddCircle → ClosedSubmodule ℂ K) :
    Submodule ℂ (Lp K 2 (AddCircle.haarAddCircle (T := 1))) where
  carrier := {f | ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), f t ∈ J t}
  zero_mem' := by
    change ∀ᵐ t ∂μT, (0 : Lp K 2 μT) t ∈ J t
    filter_upwards [Lp.coeFn_zero K 2 μT] with t ht
    rw [ht, Pi.zero_apply]
    exact zero_mem _
  add_mem' {f g} hf hg := by
    change ∀ᵐ t ∂μT, (f + g) t ∈ J t
    filter_upwards [Lp.coeFn_add f g, hf, hg] with t hadd hft hgt
    rw [hadd, Pi.add_apply]
    exact add_mem hft hgt
  smul_mem' c {f} hf := by
    change ∀ᵐ t ∂μT, (c • f) t ∈ J t
    filter_upwards [Lp.coeFn_smul c f, hf] with t hsm hft
    rw [hsm, Pi.smul_apply]
    exact Submodule.smul_mem _ c hft

/-- Membership characterization for `RangeFunction.rangeFunctionSubmodule`. -/
@[simp, grind =]
theorem mem_rangeFunctionSubmodule_iff (J : UnitAddCircle → ClosedSubmodule ℂ K)
    (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    f ∈ rangeFunctionSubmodule J ↔ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), f t ∈ J t :=
  Iff.rfl

/-- `rangeFunctionSubmodule J` is closed in `L²(𝕋; K)` for every `J`. -/
theorem isClosed_rangeFunctionSubmodule (J : UnitAddCircle → ClosedSubmodule ℂ K) :
    IsClosed (rangeFunctionSubmodule J :
      Set (Lp K 2 (AddCircle.haarAddCircle (T := 1)))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro f x hf hfx
  rw [SetLike.mem_coe, mem_rangeFunctionSubmodule_iff]
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' f x).mp hfx)).exists_seq_tendsto_ae
  have hfn : ∀ᵐ t ∂μT, ∀ k : ℕ, f (ns k) t ∈ J t :=
    ae_all_iff.mpr fun k ↦ (mem_rangeFunctionSubmodule_iff J _).mp (hf (ns k))
  filter_upwards [hae, hfn] with t hlim hmem
  exact (J t).isClosed.mem_of_tendsto hlim (Eventually.of_forall hmem)

/-- `rangeFunctionSubmodule J` is complete as a closed submodule of `L²(𝕋; K)`. -/
instance instCompleteSpaceRangeFunctionSubmodule [CompleteSpace K]
    (J : UnitAddCircle → ClosedSubmodule ℂ K) :
    CompleteSpace (rangeFunctionSubmodule J) :=
  (isClosed_rangeFunctionSubmodule J).completeSpace_coe

/-- Range functions agreeing almost everywhere define the same submodule of `L²(𝕋; K)`. -/
theorem rangeFunctionSubmodule_eq_of_ae {J₁ J₂ : UnitAddCircle → ClosedSubmodule ℂ K}
    (h : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), J₁ t = J₂ t) :
    rangeFunctionSubmodule J₁ = rangeFunctionSubmodule J₂ := by
  ext f
  rw [mem_rangeFunctionSubmodule_iff, mem_rangeFunctionSubmodule_iff]
  exact ⟨fun hf ↦ h.mp (hf.mono fun t hft heq ↦ heq ▸ hft),
    fun hf ↦ h.mp (hf.mono fun t hft heq ↦ heq.symm ▸ hft)⟩

/-- Every `rangeFunctionSubmodule J` reduces the bilateral shift `bilateralShift` on `L²(𝕋; K)`. -/
theorem isReducing_bilateralShift_rangeFunctionSubmodule [CompleteSpace K]
    (J : UnitAddCircle → ClosedSubmodule ℂ K) :
    (rangeFunctionSubmodule J).IsReducing (bilateralShift (K := K) : Module.End ℂ _) := by
  have hproj : (rangeFunctionSubmodule J).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
  refine ⟨(Module.End.mem_invtSubmodule _).mpr fun f hf ↦ ?_,
    (Module.End.mem_invtSubmodule _).mpr fun f hf ↦ ?_⟩
  · change bilateralShift (K := K) f ∈ rangeFunctionSubmodule J
    rw [mem_rangeFunctionSubmodule_iff] at hf ⊢
    filter_upwards [bilateralShift_ae (K := K) f, hf] with t ht hft
    rw [ht]
    exact Submodule.smul_mem _ _ hft
  · change (bilateralShift (K := K)).adjoint f ∈ rangeFunctionSubmodule J
    rw [adjoint_bilateralShift, mem_rangeFunctionSubmodule_iff]
    rw [mem_rangeFunctionSubmodule_iff] at hf
    filter_upwards [bilateralShiftPow_ae (K := K) (-1) f, hf] with t ht hft
    rw [ht]
    exact Submodule.smul_mem _ _ hft

end RangeFunctionSubmodule

/-! ### 3. Operator-Valued Symbols and Multipliers -/

section OperatorValuedSymbol

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- An operator-valued function `F : UnitAddCircle → (K →L[ℂ] K)` is a bounded measurable
symbol if `t ↦ F t x` is Borel measurable for every `x : K` and `‖F t‖` is essentially
bounded. -/
def IsOperatorValuedSymbol (F : UnitAddCircle → (K →L[ℂ] K)) : Prop :=
  let _ : MeasurableSpace K := borel K
  (∀ x : K, Measurable fun t ↦ F t x) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖F t‖ ≤ C

/-- Definitional unfolding of `RangeFunction.IsOperatorValuedSymbol`. -/
theorem isOperatorValuedSymbol_def (F : UnitAddCircle → (K →L[ℂ] K)) :
    IsOperatorValuedSymbol F =
      ((∀ x : K, @Measurable UnitAddCircle K _ (borel K) fun t ↦ F t x) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖F t‖ ≤ C) :=
  (rfl)

/-- Characterization of `RangeFunction.IsOperatorValuedSymbol`. -/
@[simp, grind =]
theorem isOperatorValuedSymbol_iff (F : UnitAddCircle → (K →L[ℂ] K)) :
    IsOperatorValuedSymbol F ↔
      (∀ x : K, @Measurable UnitAddCircle K _ (borel K) fun t ↦ F t x) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖F t‖ ≤ C :=
  Iff.rfl

/-- Characterization of `RangeFunction.IsOperatorValuedSymbol` using an ambient Borel measurable
space on `K`. -/
theorem isOperatorValuedSymbol_iff_measurable [MeasurableSpace K] [BorelSpace K]
    (F : UnitAddCircle → (K →L[ℂ] K)) :
    IsOperatorValuedSymbol F ↔
      (∀ x : K, Measurable fun t ↦ F t x) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖F t‖ ≤ C := by
  rw [isOperatorValuedSymbol_iff, BorelSpace.measurable_eq (α := K)]

/-- Characterization of `RangeFunction.IsOperatorValuedSymbol` via strong measurability when `K` is
separable. -/
theorem isOperatorValuedSymbol_iff_stronglyMeasurable [SeparableSpace K]
    (F : UnitAddCircle → (K →L[ℂ] K)) :
    IsOperatorValuedSymbol F ↔
      (∀ x : K, StronglyMeasurable fun t ↦ F t x) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖F t‖ ≤ C := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have _ : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  simp only [isOperatorValuedSymbol_iff, stronglyMeasurable_iff_measurable]

/-- Every constant operator `T : K →L[ℂ] K` defines an operator-valued symbol. -/
theorem isOperatorValuedSymbol_const (T : K →L[ℂ] K) :
    IsOperatorValuedSymbol (fun _ : UnitAddCircle ↦ T) := by
  let _ : MeasurableSpace K := borel K
  exact ⟨fun _ ↦ measurable_const, ‖T‖, norm_nonneg T, Eventually.of_forall fun _ ↦ le_rfl⟩

/-- The constant identity operator `1 : UnitAddCircle → (K →L[ℂ] K)` is an operator-valued
symbol. -/
theorem isOperatorValuedSymbol_one :
    IsOperatorValuedSymbol (1 : UnitAddCircle → (K →L[ℂ] K)) :=
  isOperatorValuedSymbol_const (1 : K →L[ℂ] K)

/-- Pointwise sum of two operator-valued symbols is an operator-valued symbol when `K` is
separable. -/
theorem IsOperatorValuedSymbol.add [SeparableSpace K] {F G : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) (hG : IsOperatorValuedSymbol G) :
    IsOperatorValuedSymbol (F + G) := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have _ : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  obtain ⟨CF, hCF₀, hCF⟩ := hF.2
  obtain ⟨CG, hCG₀, hCG⟩ := hG.2
  refine ⟨fun x ↦ (hF.1 x).add (hG.1 x), CF + CG, add_nonneg hCF₀ hCG₀, ?_⟩
  filter_upwards [hCF, hCG] with t htF htG
  exact (norm_add_le (F t) (G t)).trans (add_le_add htF htG)

/-- Pointwise negation of an operator-valued symbol is an operator-valued symbol. -/
theorem IsOperatorValuedSymbol.neg {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) : IsOperatorValuedSymbol (-F) := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  obtain ⟨CF, hCF₀, hCF⟩ := hF.2
  refine ⟨fun x ↦ (hF.1 x).neg, CF, hCF₀, ?_⟩
  filter_upwards [hCF] with t htF
  simpa only [Pi.neg_apply, norm_neg] using htF

/-- Pointwise difference of two operator-valued symbols is an operator-valued symbol when `K` is
separable. -/
theorem IsOperatorValuedSymbol.sub [SeparableSpace K] {F G : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) (hG : IsOperatorValuedSymbol G) :
    IsOperatorValuedSymbol (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

/-- Scalar multiple of an operator-valued symbol is an operator-valued symbol. -/
theorem IsOperatorValuedSymbol.smul {F : UnitAddCircle → (K →L[ℂ] K)} (c : ℂ)
    (hF : IsOperatorValuedSymbol F) : IsOperatorValuedSymbol (c • F) := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  obtain ⟨CF, hCF₀, hCF⟩ := hF.2
  refine ⟨fun x ↦ (hF.1 x).const_smul c, ‖c‖ * CF, mul_nonneg (norm_nonneg c) hCF₀, ?_⟩
  filter_upwards [hCF] with t htF
  calc ‖c • F t‖ = ‖c‖ * ‖F t‖ := norm_smul c (F t)
    _ ≤ ‖c‖ * CF := mul_le_mul_of_nonneg_left htF (norm_nonneg c)

private lemma measurable_comp_of_stronglyMeasurable {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : ∀ x : K, @Measurable UnitAddCircle K _ (borel K) fun t ↦ F t x)
    {g : UnitAddCircle → K} (hg : StronglyMeasurable g) :
    @Measurable UnitAddCircle K _ (borel K) fun t ↦ F t (g t) := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have happrox : ∀ n : ℕ, Measurable fun t ↦ F t (hg.approx n t) := by
    intro n U hU
    have hpre : (fun t ↦ F t (hg.approx n t)) ⁻¹' U =
        ⋃ y ∈ (hg.approx n).range,
          ((hg.approx n) ⁻¹' {y}) ∩ ((fun t ↦ F t y) ⁻¹' U) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        SimpleFunc.mem_range, Set.mem_range]
      constructor
      · intro ht
        exact ⟨hg.approx n t, ⟨t, rfl⟩, rfl, ht⟩
      · rintro ⟨y, -, hy, ht⟩
        rwa [hy]
    rw [hpre]
    refine Finset.measurableSet_biUnion _ fun y _ ↦ ?_
    exact ((hg.approx n).measurableSet_fiber y).inter ((hF y) hU)
  refine measurable_of_tendsto_metrizable happrox (tendsto_pi_nhds.mpr fun t ↦ ?_)
  exact ((F t).continuous.tendsto (g t)).comp (hg.tendsto_approx t)

/-- Pointwise composition of two operator-valued symbols is an operator-valued symbol when `K`
is separable. -/
theorem IsOperatorValuedSymbol.comp [SeparableSpace K] {F G : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) (hG : IsOperatorValuedSymbol G) :
    IsOperatorValuedSymbol (fun t ↦ F t ∘L G t) := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have _ : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  obtain ⟨CF, hCF₀, hCF⟩ := hF.2
  obtain ⟨CG, hCG₀, hCG⟩ := hG.2
  refine ⟨fun x ↦ ?_, CF * CG, mul_nonneg hCF₀ hCG₀, ?_⟩
  · exact measurable_comp_of_stronglyMeasurable hF.1 (hG.1 x).stronglyMeasurable
  · filter_upwards [hCF, hCG] with t htF htG
    exact (ContinuousLinearMap.opNorm_comp_le (F t) (G t)).trans
      (mul_le_mul htF htG (norm_nonneg _) hCF₀)

end OperatorValuedSymbol

section HilbertSymbol

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [SeparableSpace K]

/-- Pointwise adjoint of an operator-valued symbol on a separable Hilbert space is an
operator-valued symbol. -/
theorem IsOperatorValuedSymbol.adjoint {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) :
    IsOperatorValuedSymbol (fun t ↦ (F t).adjoint) := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  obtain ⟨CF, hCF₀, hCF⟩ := hF.2
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
  have hw : Countable w := countable_of_orthonormal b.orthonormal
  refine ⟨fun x ↦ ?_, CF, hCF₀, ?_⟩
  · refine (StronglyMeasurable.hasSum (L := SummationFilter.unconditional w)
      (f := fun i t ↦ ⟪b i, (F t).adjoint x⟫_ℂ • b i) (fun i ↦ ?_) (fun t ↦ ?_)).measurable
    · have hinner : (fun t ↦ ⟪b i, (F t).adjoint x⟫_ℂ) = fun t ↦ ⟪F t (b i), x⟫_ℂ := by
        ext t
        exact ContinuousLinearMap.adjoint_inner_right (F t) (b i) x
      have hm : StronglyMeasurable fun t ↦ ⟪b i, (F t).adjoint x⟫_ℂ := by
        rw [hinner]
        have h1 : Measurable fun t ↦ ⟪x, F t (b i)⟫_ℂ :=
          (innerSL ℂ x).continuous.measurable.comp (hF.1 (b i))
        have h2 : (fun t ↦ ⟪F t (b i), x⟫_ℂ) = fun t ↦ conj ⟪x, F t (b i)⟫_ℂ := by
          ext t
          exact (inner_conj_symm _ _).symm
        rw [h2]
        exact (Complex.continuous_conj.measurable.comp h1).stronglyMeasurable
      exact hm.smul_const (b i)
    · simpa only [b.repr_apply_apply] using b.hasSum_repr ((F t).adjoint x)
  · filter_upwards [hCF] with t htF
    simpa only [LinearIsometryEquiv.norm_map] using htF

/-- Pointwise orthogonal projections of a measurable range function on a separable Hilbert space
form an operator-valued symbol. -/
theorem IsOperatorValuedSymbol.of_isMeasurableRangeFunction_starProjection
    {J : UnitAddCircle → ClosedSubmodule ℂ K} (hJ : IsMeasurableRangeFunction J) :
    IsOperatorValuedSymbol (fun t ↦ (J t).toSubmodule.starProjection) := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  refine ⟨fun x ↦ hJ.measurable_starProjection x, 1, zero_le_one, ?_⟩
  exact Eventually.of_forall fun t ↦ (J t).toSubmodule.starProjection_norm_le

end HilbertSymbol

/-! ### 4. Operator-Valued Multiplication Operators on `L²(𝕋; K)` -/

section OpValuedMul

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

private def opValuedMulCondition (F : UnitAddCircle → (K →L[ℂ] K)) : Prop :=
  (∀ f : Lp K 2 μT, AEStronglyMeasurable (fun t ↦ F t (f t)) μT) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂μT, ‖F t‖ ≤ C

private lemma memLp_opValuedMul {F : UnitAddCircle → (K →L[ℂ] K)}
    (h : opValuedMulCondition F) (f : Lp K 2 μT) :
    MemLp (fun t ↦ F t (f t)) 2 μT :=
  (Lp.memLp f).of_le_mul (h.1 f)
    (h.2.choose_spec.2.mono fun t ht ↦ (F t).le_of_opNorm_le ht _)

private lemma opValuedMulCondition_of_isOperatorValuedSymbol [SeparableSpace K]
    {F : UnitAddCircle → (K →L[ℂ] K)} (hF : IsOperatorValuedSymbol F) :
    opValuedMulCondition F := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have _ : SecondCountableTopology K := UniformSpace.secondCountable_of_separable K
  refine ⟨fun f ↦ ?_, hF.2⟩
  exact (measurable_comp_of_stronglyMeasurable hF.1
    (Lp.stronglyMeasurable f)).stronglyMeasurable.aestronglyMeasurable

/-- The bounded multiplication operator `f ↦ (t ↦ F t (f t))` on `L²(𝕋; K)` associated to an
operator-valued symbol `F : UnitAddCircle → (K →L[ℂ] K)`. Outside symbols satisfying the
measurability and essential-boundedness conditions, it defaults to `0`. -/
def opValuedMul (F : UnitAddCircle → (K →L[ℂ] K)) :
    Lp K 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
      Lp K 2 (AddCircle.haarAddCircle (T := 1)) := by
  classical
  exact if h : opValuedMulCondition F then
    LinearMap.mkContinuous
      { toFun := fun f ↦ (memLp_opValuedMul h f).toLp
        map_add' := fun f g ↦ by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_add f g] with t ht
          rw [ht, Pi.add_apply, map_add]
          rfl
        map_smul' := fun c f ↦ by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_smul c f] with t ht
          rw [ht, Pi.smul_apply, map_smul]
          rfl }
      h.2.choose fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
        filter_upwards [(memLp_opValuedMul h f).coeFn_toLp, h.2.choose_spec.2] with t ht hFt
        rw [LinearMap.coe_mk, AddHom.coe_mk, ht]
        exact (F t).le_of_opNorm_le hFt _
  else 0

private lemma opValuedMul_ae_of_condition {F : UnitAddCircle → (K →L[ℂ] K)}
    (h : opValuedMulCondition F) (f : Lp K 2 μT) :
    (opValuedMul F f : UnitAddCircle → K) =ᵐ[μT] fun t ↦ F t (f t) := by
  classical
  have hdef : opValuedMul F f = (memLp_opValuedMul h f).toLp := by
    rw [opValuedMul, dite_eq_left_of_eq_true (eq_true h)]
    rfl
  rw [hdef]
  exact (memLp_opValuedMul h f).coeFn_toLp

/-- Almost-everywhere evaluation formula for `opValuedMul F` when `K` is separable and `F` is an
operator-valued symbol. -/
theorem opValuedMul_ae [SeparableSpace K] {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) (f : Lp K 2 (AddCircle.haarAddCircle (T := 1))) :
    (opValuedMul F f : UnitAddCircle → K) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun t ↦ F t (f t) :=
  opValuedMul_ae_of_condition (opValuedMulCondition_of_isOperatorValuedSymbol hF) f

/-- Operator norm bound for `opValuedMul F` from an essential pointwise bound `‖F t‖ ≤ C`. -/
theorem norm_opValuedMul_le {F : UnitAddCircle → (K →L[ℂ] K)} {C : ℝ} (hC : 0 ≤ C)
    (hFC : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖F t‖ ≤ C) :
    ‖opValuedMul F‖ ≤ C := by
  classical
  by_cases h : opValuedMulCondition F
  · refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [opValuedMul_ae_of_condition h f, hFC] with t ht hFt
    rw [ht]
    exact (F t).le_of_opNorm_le hFt _
  · have hzero : opValuedMul F = 0 := by rw [opValuedMul, dite_eq_right_of_eq_false (eq_false h)]
    rw [hzero, norm_zero]
    exact hC

/-- Every operator-valued multiplier `opValuedMul F` commutes with `bilateralShift`. -/
theorem commute_bilateralShift_opValuedMul (F : UnitAddCircle → (K →L[ℂ] K)) :
    Commute (opValuedMul F) (bilateralShift (K := K)) := by
  classical
  by_cases h : opValuedMulCondition F
  · rw [Commute, SemiconjBy]
    apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    filter_upwards [opValuedMul_ae_of_condition h (bilateralShift f),
      bilateralShift_ae (K := K) f,
      bilateralShift_ae (K := K) (opValuedMul F f),
      opValuedMul_ae_of_condition h f] with t h1 h2 h3 h4
    rw [h1, h2, h3, h4, map_smul]
  · have hzero : opValuedMul F = 0 := by rw [opValuedMul, dite_eq_right_of_eq_false (eq_false h)]
    rw [hzero]
    exact Commute.zero_left _

/-- Multiplying by a constant operator `t ↦ T` coincides with `T.compLpL 2 μT`. -/
@[simp]
theorem opValuedMul_const (T : K →L[ℂ] K) :
    opValuedMul (fun _ : UnitAddCircle ↦ T) = T.compLpL 2 (AddCircle.haarAddCircle (T := 1)) := by
  have hcond : opValuedMulCondition (fun _ : UnitAddCircle ↦ T) :=
    ⟨fun f ↦ T.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f),
      ‖T‖, norm_nonneg T, Eventually.of_forall fun _ ↦ le_rfl⟩
  apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [opValuedMul_ae_of_condition hcond f, T.coeFn_compLpL f] with t h1 h2
  rw [h1, h2]

/-- Multiplying by the constant identity symbol `1` is the identity operator on `L²(𝕋; K)`. -/
@[simp]
theorem opValuedMul_one :
    opValuedMul (1 : UnitAddCircle → (K →L[ℂ] K)) = 1 := by
  change opValuedMul (fun _ : UnitAddCircle ↦ (1 : K →L[ℂ] K)) = 1
  rw [opValuedMul_const]
  apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [(1 : K →L[ℂ] K).coeFn_compLpL f] with t ht
  rw [ht, one_apply_eq_self, one_apply_eq_self]

section SeparableOpValuedMul

variable [SeparableSpace K]

/-- Pointwise essential norm bound: `‖F t‖ ≤ ‖opValuedMul F‖` almost everywhere when `K` is
separable and `F` is an operator-valued symbol. -/
theorem ae_norm_le_norm_opValuedMul {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖F t‖ ≤ ‖opValuedMul F‖ := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hvec : ∀ x : K, ∀ᵐ t ∂μT, ‖F t x‖ ≤ ‖opValuedMul F‖ * ‖x‖ := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      exact Eventually.of_forall fun t ↦ by simp
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    by_contra hnot
    let S : Set UnitAddCircle := {t | ‖opValuedMul F‖ * ‖x‖ < ‖F t x‖}
    have hS_pos : μT S ≠ 0 := by
      intro h0
      exact hnot (ae_iff.mpr (by simpa [S, not_le] using h0))
    let En (n : ℕ) : Set UnitAddCircle :=
      {t | ‖opValuedMul F‖ * ‖x‖ + 1 / ((n : ℝ) + 1) ≤ ‖F t x‖}
    have hS_eq : S = ⋃ n : ℕ, En n := by
      ext t
      simp only [S, En, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hex_n : ∃ n : ℕ, μT (En n) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hS_pos (hS_eq ▸ measure_iUnion_null hall)
    obtain ⟨n, hn_pos⟩ := hex_n
    have hEn_meas : MeasurableSet (En n) :=
      measurableSet_le measurable_const (hF.1 x).norm
    have hEn_top : μT (En n) ≠ ∞ := measure_ne_top μT _
    let c : ℝ := ‖opValuedMul F‖ * ‖x‖ + 1 / ((n : ℝ) + 1)
    have hc_pos : 0 < c := by positivity
    let u : K := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hx_pos.ne']
    let f : Lp K 2 μT := indicatorConstLp 2 hEn_meas hEn_top x
    let g : Lp K 2 μT := indicatorConstLp 2 hEn_meas hEn_top ((c : ℂ) • u)
    have hnorm_g : ‖g‖ = c * (μT.real (En n)) ^ (1 / (2 : ℝ)) := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le, hu_norm, mul_one]
      norm_num
    have hnorm_f : ‖f‖ = ‖x‖ * (μT.real (En n)) ^ (1 / (2 : ℝ)) := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      norm_num
    have hgf : ‖g‖ ≤ ‖opValuedMul F f‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEn_meas) (hμs := hEn_top)
          (c := (c : ℂ) • u),
        opValuedMul_ae hF f,
        indicatorConstLp_coeFn (p := 2) (hs := hEn_meas) (hμs := hEn_top) (c := x)]
        with t hgt hFt hft
      rw [hgt, hFt, hft]
      by_cases ht : t ∈ En n
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le, hu_norm, mul_one]
        exact ht
      · simp [Set.indicator_of_notMem ht]
    have hbound : ‖g‖ ≤ ‖opValuedMul F‖ * ‖f‖ :=
      hgf.trans (ContinuousLinearMap.le_opNorm _ _)
    rw [hnorm_g, hnorm_f, ← mul_assoc] at hbound
    have hμ_pos : 0 < (μT.real (En n)) ^ (1 / (2 : ℝ)) :=
      Real.rpow_pos_of_pos (ENNReal.toReal_pos hn_pos hEn_top) _
    have hc_le : c ≤ ‖opValuedMul F‖ * ‖x‖ := le_of_mul_le_mul_right hbound hμ_pos
    have hgap : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
  have hD_ae : ∀ᵐ t ∂μT, ∀ x ∈ D, ‖F t x‖ ≤ ‖opValuedMul F‖ * ‖x‖ :=
    (ae_ball_iff hD_count).mpr fun x _ ↦ hvec x
  filter_upwards [hD_ae] with t ht
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hclosed : IsClosed {y : K | ‖F t y‖ ≤ ‖opValuedMul F‖ * ‖y‖} :=
    isClosed_le (continuous_norm.comp (F t).continuous)
      (continuous_const.mul continuous_norm)
  exact hclosed.closure_subset_iff.mpr (fun y hy ↦ ht y hy) (hD_dense x)

/-- Additivity of `opValuedMul` in the operator-valued symbol. -/
theorem opValuedMul_add {F G : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) (hG : IsOperatorValuedSymbol G) :
    opValuedMul (F + G) = opValuedMul F + opValuedMul G := by
  apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [opValuedMul_ae (hF.add hG) f, Lp.coeFn_add (opValuedMul F f) (opValuedMul G f),
    opValuedMul_ae hF f, opValuedMul_ae hG f] with t hFG hadd hFt hGt
  simp only [add_apply, hFG, hadd, Pi.add_apply, hFt, hGt]

/-- Negation of `opValuedMul` in the operator-valued symbol. -/
theorem opValuedMul_neg {F : UnitAddCircle → (K →L[ℂ] K)} (hF : IsOperatorValuedSymbol F) :
    opValuedMul (-F) = -opValuedMul F := by
  apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [opValuedMul_ae hF.neg f, Lp.coeFn_neg (opValuedMul F f),
    opValuedMul_ae hF f] with t hneg hcoe hFt
  simp only [neg_apply, hneg, hcoe, Pi.neg_apply, hFt]

/-- Subtractivity of `opValuedMul` in the operator-valued symbol. -/
theorem opValuedMul_sub {F G : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) (hG : IsOperatorValuedSymbol G) :
    opValuedMul (F - G) = opValuedMul F - opValuedMul G := by
  rw [sub_eq_add_neg, opValuedMul_add hF hG.neg, opValuedMul_neg hG, sub_eq_add_neg]

/-- Scalar homogeneity of `opValuedMul` in the operator-valued symbol. -/
theorem opValuedMul_smul (c : ℂ) {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) :
    opValuedMul (c • F) = c • opValuedMul F := by
  apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  filter_upwards [opValuedMul_ae (hF.smul c) f, Lp.coeFn_smul c (opValuedMul F f),
    opValuedMul_ae hF f] with t hc hsm hFt
  simp only [smul_apply, hc, hsm, Pi.smul_apply, hFt]

/-- Multiplicativity of `opValuedMul` with respect to pointwise operator composition. -/
theorem opValuedMul_comp {F G : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) (hG : IsOperatorValuedSymbol G) :
    opValuedMul (fun t ↦ F t ∘L G t) = opValuedMul F ∘L opValuedMul G := by
  apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [opValuedMul_ae (hF.comp hG) f, opValuedMul_ae hF (opValuedMul G f),
    opValuedMul_ae hG f] with t hFG hF1 hG1
  rw [hFG, hF1, hG1, ContinuousLinearMap.comp_apply]

/-- An operator-valued multiplier `opValuedMul F` vanishes if and only if its symbol `F` vanishes
almost everywhere. -/
theorem opValuedMul_eq_zero_iff_ae {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) :
    opValuedMul F = 0 ↔ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), F t = 0 := by
  constructor
  · intro hzero
    filter_upwards [ae_norm_le_norm_opValuedMul hF] with t ht
    rw [hzero, norm_zero] at ht
    exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
  · intro hae
    apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
    rw [zero_apply]
    filter_upwards [opValuedMul_ae hF f, hae, Lp.coeFn_zero K 2 μT] with t h1 h2 h3
    rw [h1, h2, zero_apply, h3, Pi.zero_apply]

/-- Two operator-valued multipliers agree if and only if their symbols agree almost
everywhere. -/
theorem opValuedMul_eq_iff_ae {F G : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) (hG : IsOperatorValuedSymbol G) :
    opValuedMul F = opValuedMul G ↔
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), F t = G t := by
  rw [← sub_eq_zero, ← opValuedMul_sub hF hG, opValuedMul_eq_zero_iff_ae (hF.sub hG)]
  refine ⟨fun h ↦ h.mono fun _ ht ↦ sub_eq_zero.mp ht,
    fun h ↦ h.mono fun _ ht ↦ sub_eq_zero.mpr ht⟩

end SeparableOpValuedMul

end OpValuedMul

section HilbertOpValuedMul

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [SeparableSpace K]

/-- Adjoint compatibility: the Hilbert-space adjoint of `opValuedMul F` is multiplication by the
pointwise adjoint symbol `t ↦ (F t).adjoint`. -/
theorem opValuedMul_adjoint {F : UnitAddCircle → (K →L[ℂ] K)}
    (hF : IsOperatorValuedSymbol F) :
    ContinuousLinearMap.adjoint (opValuedMul F) = opValuedMul (fun t ↦ (F t).adjoint) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [opValuedMul_ae hF.adjoint f, opValuedMul_ae hF g] with t h1 h2
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_left]

end HilbertOpValuedMul

end RangeFunction
