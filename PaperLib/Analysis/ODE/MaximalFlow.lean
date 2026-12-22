module

public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Geometry.Manifold.Flow.NormedSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Maximal Flow Domains, Preimage Semigroup Laws, Escape Sets, and Jacobian Positivity

This module extends `TauCeti.flowDomain` and `TauCeti.flowOf` with the domain-safe time slices
`flowSlice`, flow preimages `flowPreimage`, finite-time forward escape predicates, normed-space
differentiability and completeness criteria, Jacobian determinant positivity, and nonsingularity and
change-of-variables formulas for Haar measures on finite-dimensional real normed spaces.

Because `TauCeti.flowOf v t x` defaults to `x` outside `TauCeti.flowDomain v`, defining
`flowPreimage v t A := {x | (t, x) ∈ flowDomain v ∧ flowOf v t x ∈ A}` guards against spurious
membership outside the maximal domain of existence and ensures
`flowPreimage v t A = flowOf v (-t) '' (A ∩ flowSlice v (-t))`. With this guard,
`flowPreimage v (t + τ) A` always contains `flowPreimage v τ (flowPreimage v t A)` and equals it
when `t` and `τ` have the same sign or the vector field is complete, while opposite-sign times can
differ strictly in the presence of finite-time blowup (witnessed on `v(x) = x ^ 2`).

## Main declarations

- **Manifold flow slices and preimages (`namespace ODE`)**:
  `flowSlice`, `flowPreimage`, set-algebraic `@[simp]` laws, `isOpen_flowSlice`, `injOn_flowOf`,
  `flowPreimage_eq_image_inter`, `flowPreimage_comp_subset`, `flowPreimage_add_eq_of_mul_nonneg`,
  `flowPreimage_add_eq_of_isCompleteVectorField`.
- **Banach-space regularity, completeness, and escape characterizations**:
  `contDiffOn_flowSlice`, `continuousOn_fderiv_flowOf`, `hasFDerivAt_flowOf`,
  `fderiv_flowOf_zero`, `isCompleteVectorField_of_lipschitzWith`,
  `isCompleteVectorField_of_bounded_fderiv`, `bddAbove_flowInterval_iff_not_Ici_subset`,
  `exists_isLUB_flowInterval_lt_iff`, `measurableSet_exists_isLUB_flowInterval_lt`,
  `measurableSet_bddAbove_flowInterval`.
- **Jacobian positivity, nonsingularity, and change of variables**:
  `det_fderiv_flowOf_ne_zero`, `det_fderiv_flowOf_pos`, `continuousOn_det_fderiv_flowOf`,
  `measurableSet_flowPreimage`, `nullMeasurableSet_flowPreimage`, `measure_flowPreimage_eq_zero`,
  `lintegral_flowPreimage_eq_lintegral_det_mul`, `integral_flowPreimage_eq_integral_det_smul`,
  `integrableOn_flowPreimage_iff`.
- **Active and sharpness witnesses**:
  damped linear completeness (`flowOf_neg_id`), quadratic finite-time escape
  (`sq_flowPreimage_opposite_sign_strict`), and opposite-sign non-commutativity of `flowPreimage`.

## References

* Pietro Lorenzetti, George Weiss, *The strong stability of the Perron-Frobenius semigroup and
  almost global attractivity*, arXiv:2607.07331 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Manifold MeasureTheory Set Filter TauCeti
open scoped ContDiff Manifold Topology ENNReal NNReal

namespace ODE

/-! ### 1. Flow slices and domain-guarded preimages on manifolds -/

section ManifoldFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The domain slice `D_t = {x | (t, x) ∈ flowDomain v}` of points whose maximal integral curve
of `v` exists at time `t`. -/
def flowSlice (v : (x : M) → TangentSpace I x) (t : ℝ) : Set M :=
  {x | (t, x) ∈ flowDomain v}

/-- Unfolding equation for `ODE.flowSlice`. -/
theorem flowSlice_def (v : (x : M) → TangentSpace I x) (t : ℝ) :
    flowSlice v t = {x | (t, x) ∈ flowDomain v} :=
  rfl

@[simp, grind =]
theorem mem_flowSlice {v : (x : M) → TangentSpace I x} {t : ℝ} {x : M} :
    x ∈ flowSlice v t ↔ (t, x) ∈ flowDomain v :=
  Iff.rfl

/-- Domain-guarded preimage `φ_t⁻¹(A) = {x | (t, x) ∈ flowDomain v ∧ flowOf v t x ∈ A}` of `A`
under the time-`t` map of `v`. Guarding with `(t, x) ∈ flowDomain v` prevents the totalized default
`flowOf v t x = x` outside the domain from leaking points into `flowPreimage`. -/
def flowPreimage (v : (x : M) → TangentSpace I x) (t : ℝ) (A : Set M) : Set M :=
  {x | (t, x) ∈ flowDomain v ∧ flowOf v t x ∈ A}

/-- Unfolding equation for `ODE.flowPreimage`. -/
theorem flowPreimage_def (v : (x : M) → TangentSpace I x) (t : ℝ) (A : Set M) :
    flowPreimage v t A = {x | (t, x) ∈ flowDomain v ∧ flowOf v t x ∈ A} :=
  rfl

@[simp, grind =]
theorem mem_flowPreimage {v : (x : M) → TangentSpace I x} {t : ℝ} {A : Set M} {x : M} :
    x ∈ flowPreimage v t A ↔ (t, x) ∈ flowDomain v ∧ flowOf v t x ∈ A :=
  Iff.rfl

@[simp]
theorem flowPreimage_empty (v : (x : M) → TangentSpace I x) (t : ℝ) :
    flowPreimage v t ∅ = ∅ := by
  ext x
  simp

@[simp]
theorem flowPreimage_univ (v : (x : M) → TangentSpace I x) (t : ℝ) :
    flowPreimage v t univ = flowSlice v t := by
  ext x
  simp

/-- Every guarded flow preimage is contained in the domain slice `flowSlice v t`. -/
theorem flowPreimage_subset_flowSlice (v : (x : M) → TangentSpace I x) (t : ℝ) (A : Set M) :
    flowPreimage v t A ⊆ flowSlice v t := fun _ hx ↦ hx.1

/-- Monotonicity of `flowPreimage v t` in the target set. -/
@[gcongr]
theorem flowPreimage_mono (v : (x : M) → TangentSpace I x) (t : ℝ) {A B : Set M} (hAB : A ⊆ B) :
    flowPreimage v t A ⊆ flowPreimage v t B := fun _ hx ↦ ⟨hx.1, hAB hx.2⟩

@[simp]
theorem flowPreimage_inter (v : (x : M) → TangentSpace I x) (t : ℝ) (A B : Set M) :
    flowPreimage v t (A ∩ B) = flowPreimage v t A ∩ flowPreimage v t B := by
  ext x
  simp only [mem_flowPreimage, mem_inter_iff]
  tauto

@[simp]
theorem flowPreimage_union (v : (x : M) → TangentSpace I x) (t : ℝ) (A B : Set M) :
    flowPreimage v t (A ∪ B) = flowPreimage v t A ∪ flowPreimage v t B := by
  ext x
  simp only [mem_flowPreimage, mem_union]
  tauto

/-- Complementation inside `flowPreimage v t` restricts to the domain slice `flowSlice v t`. -/
theorem flowPreimage_compl (v : (x : M) → TangentSpace I x) (t : ℝ) (A : Set M) :
    flowPreimage v t Aᶜ = flowSlice v t \ flowPreimage v t A := by
  ext x
  simp only [mem_flowPreimage, mem_compl_iff, Set.mem_sdiff]
  tauto

/-- Guarded flow preimages preserve set differences. -/
theorem flowPreimage_diff (v : (x : M) → TangentSpace I x) (t : ℝ) (A B : Set M) :
    flowPreimage v t (A \ B) = flowPreimage v t A \ flowPreimage v t B := by
  ext x
  simp only [mem_flowPreimage, Set.mem_sdiff]
  tauto

/-- Guarded flow preimages distribute over indexed unions. -/
theorem flowPreimage_iUnion {ι : Type*} (v : (x : M) → TangentSpace I x) (t : ℝ)
    (A : ι → Set M) :
    flowPreimage v t (⋃ i, A i) = ⋃ i, flowPreimage v t (A i) := by
  ext x
  simp

/-- For nonnegative times `0 ≤ s ≤ t`, the domain slice shrinks: `D_t ⊆ D_s`. -/
theorem flowSlice_subset_of_nonneg {v : (x : M) → TangentSpace I x} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : flowSlice v t ⊆ flowSlice v s := by
  intro x hx
  rw [mem_flowSlice, mem_flowDomain] at hx ⊢
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval v x :=
    zero_mem_maximalIntegralCurveInterval_of_nonempty ⟨t, hx⟩
  exact ordConnected_maximalIntegralCurveInterval.out h0 hx ⟨hs, hst⟩

/-- For nonpositive times `s ≤ t ≤ 0`, the backward domain slice shrinks: `D_s ⊆ D_t`. -/
theorem flowSlice_subset_of_nonpos {v : (x : M) → TangentSpace I x} {s t : ℝ}
    (hst : s ≤ t) (ht : t ≤ 0) : flowSlice v s ⊆ flowSlice v t := by
  intro x hx
  rw [mem_flowSlice, mem_flowDomain] at hx ⊢
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval v x :=
    zero_mem_maximalIntegralCurveInterval_of_nonempty ⟨s, hx⟩
  exact ordConnected_maximalIntegralCurveInterval.out hx h0 ⟨hst, ht⟩

/-- Every slice of a complete vector field is the whole manifold `univ`. -/
theorem IsCompleteVectorField.flowSlice_eq_univ {v : (x : M) → TangentSpace I x}
    (hv : IsCompleteVectorField v) (t : ℝ) : flowSlice v t = univ :=
  eq_univ_of_forall fun x ↦ hv.mem_flowDomain t x

/-- For a complete vector field, `flowPreimage v t A` coincides with the plain preimage. -/
theorem IsCompleteVectorField.flowPreimage_eq_preimage {v : (x : M) → TangentSpace I x}
    (hv : IsCompleteVectorField v) (t : ℝ) (A : Set M) :
    flowPreimage v t A = flowOf v t ⁻¹' A := by
  ext x
  simp [hv.mem_flowDomain t x]

section ManifoldC1

variable [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]

/-- If `(s, x)` and `(s + t, x)` lie in `flowDomain v`, then `(t, flowOf v s x)` lies in
`flowDomain v` and `flowOf v t (flowOf v s x) = flowOf v (s + t) x`. -/
theorem flowOf_add_of_mem {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {s t : ℝ} {x : M}
    (hs : (s, x) ∈ flowDomain v) (hst : (s + t, x) ∈ flowDomain v) :
    (t, flowOf v s x) ∈ flowDomain v ∧ flowOf v t (flowOf v s x) = flowOf v (s + t) x := by
  have hs' : s ∈ maximalIntegralCurveInterval v x := mem_flowDomain.mp hs
  have hst' : s + t ∈ maximalIntegralCurveInterval v x := mem_flowDomain.mp hst
  have ht : (t, flowOf v s x) ∈ flowDomain v := by
    rw [mem_flowDomain, flowOf_apply]
    exact (mem_maximalIntegralCurveInterval_maximalIntegralCurve_iff hv hs').mpr hst'
  exact ⟨ht, (flowOf_add hv hs ht).2⟩

/-- The time-`t` map `flowOf v t` is injective on `flowSlice v t`. -/
theorem injOn_flowOf {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) :
    InjOn (flowOf v t) (flowSlice v t) := by
  intro x hx y hy hxy
  rw [← flowOf_neg_flowOf hv hx, ← flowOf_neg_flowOf hv hy, hxy]

/-- Forward and backward time maps establish a bijection between `flowPreimage v t A` and
`A ∩ flowSlice v (-t)`. -/
theorem flowPreimage_eq_image_inter {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) (A : Set M) :
    flowPreimage v t A = flowOf v (-t) '' (A ∩ flowSlice v (-t)) := by
  ext x
  simp only [mem_flowPreimage, mem_image, mem_inter_iff, mem_flowSlice]
  constructor
  · rintro ⟨htx, hAx⟩
    refine ⟨flowOf v t x, ⟨hAx, neg_mem_flowDomain_flowOf hv htx⟩, flowOf_neg_flowOf hv htx⟩
  · rintro ⟨y, ⟨hyA, hty⟩, rfl⟩
    have hinv := neg_mem_flowDomain_flowOf hv hty
    rw [neg_neg] at hinv
    have hback := flowOf_neg_flowOf hv hty
    rw [neg_neg] at hback
    exact ⟨hinv, by simpa only [hback] using hyA⟩

/-- One direction of the preimage semigroup law holds unconditionally, even with finite-time
blowup: `φ_τ⁻¹(φ_t⁻¹(A)) ⊆ φ_{t+τ}⁻¹(A)`. -/
theorem flowPreimage_comp_subset {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t τ : ℝ) (A : Set M) :
    flowPreimage v τ (flowPreimage v t A) ⊆ flowPreimage v (t + τ) A := by
  intro x hx
  rcases hx with ⟨hτ, ht, hA⟩
  obtain ⟨hst, heq⟩ := flowOf_add hv hτ ht
  rw [add_comm τ t] at hst heq
  exact ⟨hst, by simpa only [← heq] using hA⟩

/-- For a complete `C¹` vector field, `φ_{t+τ}⁻¹(A) = φ_τ⁻¹(φ_t⁻¹(A))` holds for all `t, τ : ℝ`. -/
theorem flowPreimage_add_eq_of_isCompleteVectorField {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField v) (t τ : ℝ) (A : Set M) :
    flowPreimage v (t + τ) A = flowPreimage v τ (flowPreimage v t A) := by
  refine Subset.antisymm ?_ (flowPreimage_comp_subset hv t τ A)
  intro x ⟨_, hA⟩
  have hτ := hc.mem_flowDomain τ x
  have ht := hc.mem_flowDomain t (flowOf v τ x)
  refine ⟨hτ, ht, ?_⟩
  rw [(flowOf_add hv hτ ht).2, add_comm τ t]
  exact hA

variable [CompleteSpace E]

omit [T2Space M] in
/-- For a `C¹` vector field on a complete-model boundaryless manifold, the time-`0` slice is
all of `M`. -/
@[simp]
theorem flowSlice_zero {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    flowSlice v 0 = univ :=
  eq_univ_of_forall fun x ↦ mem_flowDomain_zero (hv x)

omit [T2Space M] in
/-- The shrinking positive-time slices `D_{1/(k+1)}` cover `M`. -/
theorem iUnion_flowSlice_inv_nat_eq_univ {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) :
    (⋃ k : ℕ, flowSlice v (1 / ((k : ℝ) + 1))) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  have hopen := isOpen_maximalIntegralCurveInterval (v := v) (x := x)
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval v x :=
    mem_flowDomain.mp (mem_flowDomain_zero (hv x))
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hopen 0 h0
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
  refine mem_iUnion.mpr ⟨k, ?_⟩
  rw [mem_flowSlice, mem_flowDomain]
  exact hr (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by positivity)]
    exact hk)

omit [T2Space M] in
@[simp]
theorem flowPreimage_zero {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (A : Set M) :
    flowPreimage v 0 A = A := by
  ext x
  simp [mem_flowDomain_zero (hv x)]

/-- For a `C¹` vector field on a complete-model manifold, each domain slice `D_t` is open. -/
theorem isOpen_flowSlice {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (t : ℝ) :
    IsOpen (flowSlice v t) :=
  (isOpen_flowDomain hv).preimage (continuous_const.prodMk continuous_id)

/-- For same-sign times (`0 ≤ t * τ`), preimages satisfy `φ_{t+τ}⁻¹(A) = φ_τ⁻¹(φ_t⁻¹(A))`. -/
theorem flowPreimage_add_eq_of_mul_nonneg {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {t τ : ℝ} (htτ : 0 ≤ t * τ)
    (A : Set M) :
    flowPreimage v (t + τ) A = flowPreimage v τ (flowPreimage v t A) := by
  refine Subset.antisymm ?_ (flowPreimage_comp_subset hv t τ A)
  intro x ⟨hst, hA⟩
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval v x :=
    mem_flowDomain.mp (mem_flowDomain_zero (hv x))
  have hst' : τ + t ∈ maximalIntegralCurveInterval v x := by
    rw [add_comm]
    exact mem_flowDomain.mp hst
  have hτ_mem : (τ, x) ∈ flowDomain v := by
    rw [mem_flowDomain]
    rcases mul_nonneg_iff.mp htτ with ⟨ht0, hτ0⟩ | ⟨ht0, hτ0⟩
    · exact ordConnected_maximalIntegralCurveInterval.out h0 hst' ⟨hτ0, le_add_of_nonneg_right ht0⟩
    · exact ordConnected_maximalIntegralCurveInterval.out hst' h0 ⟨add_le_of_nonpos_right ht0, hτ0⟩
  have hst_swap : (τ + t, x) ∈ flowDomain v := by rwa [add_comm]
  obtain ⟨ht_mem, heq⟩ := flowOf_add_of_mem hv hτ_mem hst_swap
  rw [add_comm τ t] at heq
  exact ⟨hτ_mem, ht_mem, by simpa only [heq] using hA⟩

/-- Compactness tube lemma for `flowDomain`: every compact set `K ⊆ M` admits `δ > 0` such
that `K ⊆ flowSlice v t` for every `t ∈ [-δ, δ]`. -/
theorem exists_pos_Icc_prod_subset_flowDomain {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) {K : Set M} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (-δ) δ, K ⊆ flowSlice v t := by
  obtain ⟨U, V, hUo, _, h0U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK (isOpen_flowDomain hv) (by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      rcases mem_singleton_iff.mp ht with rfl
      exact mem_flowDomain_zero (hv x))
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hUo 0 (h0U rfl)
  refine ⟨r / 2, half_pos hr_pos, fun t ht x hx ↦ hUV ⟨hr ?_, hKV hx⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

end ManifoldC1

end ManifoldFlow

/-! ### 2. Banach-space regularity, bounded-derivative completeness, and escape sets -/

section BanachFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At time `0`, the spatial Fréchet derivative of `flowOf v 0` at `x` is the identity continuous
linear map on `E`. -/
theorem fderiv_flowOf_zero (v : E → E) (x : E) :
    fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v 0) x = ContinuousLinearMap.id ℝ E := by
  have heq : flowOf (I := 𝓘(ℝ, E)) v 0 = id := funext (flowOf_zero (I := 𝓘(ℝ, E)) v)
  rw [heq, fderiv_id]

variable [CompleteSpace E]

/-- On a real Banach space, a `C^n` vector field (`1 ≤ n`) generates a `C^n` flow on each open
slice `flowSlice (I := 𝓘(ℝ, E)) v t`. -/
theorem contDiffOn_flowSlice {v : E → E} {n : ℕ∞} (hn : 1 ≤ n) (hv : ContDiff ℝ n v) (t : ℝ) :
    ContDiffOn ℝ n (flowOf (I := 𝓘(ℝ, E)) v t) (flowSlice (I := 𝓘(ℝ, E)) v t) := by
  have hflow := contMDiffOn_flowOf (I := 𝓘(ℝ, E)) hn (contMDiff_vectorSpace_iff_contDiff.mpr hv)
  have hconst : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) n (fun x : E ↦ (t, x))
      (flowSlice (I := 𝓘(ℝ, E)) v t) :=
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn
  have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n (flowOf (I := 𝓘(ℝ, E)) v t)
      (flowSlice (I := 𝓘(ℝ, E)) v t) :=
    (hflow.comp hconst fun _ hx ↦ hx).congr fun _ _ ↦ rfl
  exact contMDiffOn_iff_contDiffOn.mp hcomp

/-- On a real Banach space, the spatial Fréchet derivative `(t, x) ↦ fderiv ℝ (flowOf v t) x` is
jointly continuous on the open maximal flow domain `flowDomain (I := 𝓘(ℝ, E)) v`. -/
theorem continuousOn_fderiv_flowOf {v : E → E} (hv : ContDiff ℝ 1 v) :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v p.1) p.2)
      (flowDomain (I := 𝓘(ℝ, E)) v) := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hflow : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ flowOf (I := 𝓘(ℝ, E)) v p.1 p.2)
      (flowDomain (I := 𝓘(ℝ, E)) v) :=
    contMDiffOn_iff_contDiffOn.mp
      (contMDiffOn_prod_modelWithCornersSelf_iff.mp (contMDiffOn_flowOf (I := 𝓘(ℝ, E)) le_rfl hv_m))
  have hopen : IsOpen (flowDomain (I := 𝓘(ℝ, E)) v) := isOpen_flowDomain hv_m
  have hderiv : ContinuousOn
      (fderiv ℝ (fun p : ℝ × E ↦ flowOf (I := 𝓘(ℝ, E)) v p.1 p.2))
      (flowDomain (I := 𝓘(ℝ, E)) v) :=
    hflow.continuousOn_fderiv_of_isOpen hopen le_rfl
  have hcomp : ContinuousOn
      (fun p : ℝ × E ↦
        (fderiv ℝ (fun q : ℝ × E ↦ flowOf (I := 𝓘(ℝ, E)) v q.1 q.2) p).comp
          (ContinuousLinearMap.inr ℝ ℝ E))
      (flowDomain (I := 𝓘(ℝ, E)) v) :=
    ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn hderiv
  refine hcomp.congr fun p hp ↦ ?_
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × E ↦ flowOf (I := 𝓘(ℝ, E)) v q.1 q.2) p :=
    (hflow.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hp)
  have hsnd : HasFDerivAt (fun y : E ↦ (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (hdiff.hasFDerivAt.comp p.2 hsnd).fderiv

/-- Spatial Fréchet differentiability of `flowOf v t` at every point `(t, x) ∈ flowDomain v`. -/
theorem hasFDerivAt_flowOf {v : E → E} (hv : ContDiff ℝ 1 v) {t : ℝ} {x : E}
    (hx : (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v) :
    HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) v t)
      (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v t) x) x :=
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  (((contDiffOn_flowSlice le_rfl hv t).differentiableOn (by simp)).differentiableAt
    ((isOpen_flowSlice hv_m t).mem_nhds hx)).hasFDerivAt

/-- Spatial differentiability of `flowOf v t` on the open slice `flowSlice v t`. -/
theorem differentiableOn_flowSlice {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) :
    DifferentiableOn ℝ (flowOf (I := 𝓘(ℝ, E)) v t) (flowSlice (I := 𝓘(ℝ, E)) v t) :=
  (contDiffOn_flowSlice le_rfl hv t).differentiableOn (by simp)

omit [CompleteSpace E] in
/-- Time-derivative of a maximal trajectory `s ↦ flowOf v s x` throughout `flowDomain v`. -/
theorem hasDerivAt_flowOf {v : E → E} (hv : ContDiff ℝ 1 v) {t : ℝ} {x : E}
    (hx : (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v) :
    HasDerivAt (fun s ↦ flowOf (I := 𝓘(ℝ, E)) v s x)
      (v (flowOf (I := 𝓘(ℝ, E)) v t x)) t := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hd : DifferentiableAt ℝ (fun s ↦ flowOf (I := 𝓘(ℝ, E)) v s x) t :=
    (mdifferentiableAt_flowOf hv_m hx).differentiableAt
  have h1 := mfderiv_flowOf_trajectory_apply hv_m hx (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h1
  have hder : deriv (fun s ↦ flowOf (I := 𝓘(ℝ, E)) v s x) t =
      v (flowOf (I := 𝓘(ℝ, E)) v t x) := by
    rw [← fderiv_apply_one_eq_deriv]
    exact h1.trans (one_smul ℝ _)
  rw [← hder]
  exact hd.hasDerivAt

/-- A globally Lipschitz vector field on a real Banach space is complete. -/
theorem isCompleteVectorField_of_lipschitzWith {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) :
    IsCompleteVectorField (I := 𝓘(ℝ, E)) v := by
  refine isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨ODE.globalSolution v hv x, ODE.globalSolution_zero v hv x, fun t ↦ ?_⟩
  exact (ODE.hasDerivAt_globalSolution v hv x t).hasFDerivAt.hasMFDerivAt

/-- A `C¹` vector field on a real Banach space with uniformly bounded derivative is complete
(in both forward and backward time). -/
theorem isCompleteVectorField_of_bounded_fderiv {v : E → E} (hv : ContDiff ℝ 1 v)
    (hb : ∃ C : ℝ, ∀ x : E, ‖fderiv ℝ v x‖ ≤ C) :
    IsCompleteVectorField (I := 𝓘(ℝ, E)) v := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hlip : LipschitzWith C.toNNReal v :=
    lipschitzWith_of_nnNorm_fderiv_le (hv.differentiable one_ne_zero) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal C hC0]
      exact hC x
  exact isCompleteVectorField_of_lipschitzWith hlip

/-- The maximal forward existence interval is bounded above precisely when `[0, ∞)` is not
contained in it. -/
theorem bddAbove_flowInterval_iff_not_Ici_subset {v : E → E} (hv : ContDiff ℝ 1 v) (x : E) :
    BddAbove {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} ↔
      ¬ Set.Ici (0 : ℝ) ⊆ {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x :=
    mem_flowDomain.mp (mem_flowDomain_zero (hv_m x))
  have hdom : {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} =
      maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x := by
    ext t
    exact mem_flowDomain
  rw [hdom]
  constructor
  · rintro ⟨b, hb⟩ hsub
    have h0le : 0 ≤ b := hb h0
    linarith [hb (hsub (show (0 : ℝ) ≤ b + 1 by linarith))]
  · intro hnot
    rw [Set.not_subset] at hnot
    obtain ⟨t, ht0, htn⟩ := hnot
    refine ⟨t, fun s hs ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact htn (ordConnected_maximalIntegralCurveInterval.out h0 hs ⟨ht0, hlt.le⟩)

/-- Guarded version of `sup I_x < T`: `∃ b, IsLUB I_x b ∧ b < T` equals a countable union of
complements of open flow slices, bypassing `sSup = 0` totalization for unbounded intervals. -/
theorem exists_isLUB_flowInterval_lt_iff {v : E → E} (hv : ContDiff ℝ 1 v) (T : ℝ) (x : E) :
    (∃ b : ℝ, IsLUB {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} b ∧ b < T) ↔
      ∃ n : ℕ, 0 ≤ T - 1 / ((n : ℝ) + 1) ∧
        x ∉ flowSlice (I := 𝓘(ℝ, E)) v (T - 1 / ((n : ℝ) + 1)) := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x :=
    mem_flowDomain.mp (mem_flowDomain_zero (hv_m x))
  have hdom : {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} =
      maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x := by
    ext t
    exact mem_flowDomain
  rw [hdom]
  constructor
  · rintro ⟨b, hb, hbT⟩
    obtain ⟨_, _, hbpos, _⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hb
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hbT)
    refine ⟨n, by linarith, fun hmem ↦ ?_⟩
    have hmem' : T - 1 / ((n : ℝ) + 1) ∈ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x :=
      mem_flowDomain.mp hmem
    linarith [hb.1 hmem']
  · rintro ⟨n, hnn, hx⟩
    have hx' : T - 1 / ((n : ℝ) + 1) ∉ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x :=
      fun hm ↦ hx (mem_flowDomain.mpr hm)
    set q := T - 1 / ((n : ℝ) + 1)
    have hbdd : BddAbove (maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x) := by
      refine ⟨q, fun s hs ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      exact hx' (ordConnected_maximalIntegralCurveInterval.out h0 hs ⟨hnn, hlt.le⟩)
    refine ⟨sSup (maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x),
      isLUB_csSup ⟨0, h0⟩ hbdd, ?_⟩
    have hle : sSup (maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x) ≤ q :=
      csSup_le ⟨0, h0⟩ fun s hs ↦ by
        by_contra hlt
        push Not at hlt
        exact hx' (ordConnected_maximalIntegralCurveInterval.out h0 hs ⟨hnn, hlt.le⟩)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- The maximal existence interval is bounded above precisely when it has a least upper bound
strictly below some natural number `k`. -/
theorem bddAbove_flowInterval_iff_exists_isLUB_lt {v : E → E} (hv : ContDiff ℝ 1 v) (x : E) :
    BddAbove {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} ↔
      ∃ k : ℕ, ∃ b : ℝ,
        IsLUB {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} b ∧ b < (k : ℝ) := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have h0 : ((0 : ℝ), x) ∈ flowDomain (I := 𝓘(ℝ, E)) v := mem_flowDomain_zero (hv_m x)
  constructor
  · intro hbdd
    obtain ⟨k, hk⟩ := exists_nat_gt (sSup {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v})
    exact ⟨k, _, isLUB_csSup ⟨0, h0⟩ hbdd, hk⟩
  · rintro ⟨_, b, hb, -⟩
    exact hb.bddAbove

/-- Sublevel sets of the finite forward escape time (`sup I_x < T`) are Borel measurable. -/
theorem measurableSet_exists_isLUB_flowInterval_lt [MeasurableSpace E] [BorelSpace E]
    {v : E → E} (hv : ContDiff ℝ 1 v) (T : ℝ) :
    MeasurableSet {x : E | ∃ b : ℝ,
      IsLUB {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} b ∧ b < T} := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hset :
      {x : E | ∃ b : ℝ, IsLUB {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} b ∧ b < T} =
        ⋃ n : ℕ,
          {x : E | 0 ≤ T - 1 / ((n : ℝ) + 1) ∧
            x ∉ flowSlice (I := 𝓘(ℝ, E)) v (T - 1 / ((n : ℝ) + 1))} := by
    ext x
    simp [exists_isLUB_flowInterval_lt_iff hv T x]
  rw [hset]
  refine MeasurableSet.iUnion fun n ↦ ?_
  by_cases h0 : 0 ≤ T - 1 / ((n : ℝ) + 1)
  · simp only [h0, true_and]
    exact (isOpen_flowSlice hv_m _).isClosed_compl.measurableSet
  · simp only [h0, false_and, Set.ofPred_false, MeasurableSet.empty]

/-- The set of initial states escaping forward in finite time is Borel measurable. -/
theorem measurableSet_bddAbove_flowInterval [MeasurableSpace E] [BorelSpace E]
    {v : E → E} (hv : ContDiff ℝ 1 v) :
    MeasurableSet {x : E | BddAbove {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v}} := by
  have hset : {x : E | BddAbove {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v}} =
      ⋃ k : ℕ, {x : E | ∃ b : ℝ,
        IsLUB {t : ℝ | (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} b ∧ b < (k : ℝ)} := by
    ext x
    simp [bddAbove_flowInterval_iff_exists_isLUB_lt hv x]
  rw [hset]
  exact MeasurableSet.iUnion fun k ↦ measurableSet_exists_isLUB_flowInterval_lt hv k

end BanachFlow

/-! ### 3. Finite-dimensional Jacobian positivity, nonsingularity, and change of variables -/

section FiniteDimFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For `(t, x) ∈ flowDomain v`, the inverse flow map reverses `flowOf v t` on a neighborhood of
`x`, so `fderiv ℝ (flowOf v t) x` is invertible with non-vanishing determinant. -/
theorem det_fderiv_flowOf_ne_zero {v : E → E} (hv : ContDiff ℝ 1 v) {t : ℝ} {x : E}
    (hx : (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v) :
    (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v t) x).det ≠ 0 := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hy : (-t, flowOf (I := 𝓘(ℝ, E)) v t x) ∈ flowDomain (I := 𝓘(ℝ, E)) v :=
    neg_mem_flowDomain_flowOf hv_m hx
  have hdf : HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) v t)
      (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v t) x) x :=
    hasFDerivAt_flowOf hv hx
  have hdg : HasFDerivAt (flowOf (I := 𝓘(ℝ, E)) v (-t))
      (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) (flowOf (I := 𝓘(ℝ, E)) v t x))
      (flowOf (I := 𝓘(ℝ, E)) v t x) :=
    hasFDerivAt_flowOf hv hy
  have hev : (fun y : E ↦ flowOf (I := 𝓘(ℝ, E)) v (-t) (flowOf (I := 𝓘(ℝ, E)) v t y)) =ᶠ[𝓝 x]
      id := by
    filter_upwards [(isOpen_flowSlice hv_m t).mem_nhds hx] with y hy_mem
    exact flowOf_neg_flowOf hv_m hy_mem
  have hid : ((fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) (flowOf (I := 𝓘(ℝ, E)) v t x)).comp
      (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v t) x)) = ContinuousLinearMap.id ℝ E :=
    ((hdg.comp x hdf).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id x)
  have hid' : (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t))
        (flowOf (I := 𝓘(ℝ, E)) v t x)).toLinearMap.comp
      (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v t) x).toLinearMap = LinearMap.id := by
    ext y
    exact DFunLike.congr_fun hid y
  have hdet := congrArg LinearMap.det hid'
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  change (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) (flowOf (I := 𝓘(ℝ, E)) v t x)).det *
      (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v t) x).det = 1 at hdet
  exact right_ne_zero_of_mul_eq_one hdet

/-- By connectedness along the trajectory segment between `0` and `t`, the Jacobian determinant
`det (D φ_t(x))` is strictly positive throughout `flowDomain v`. -/
theorem det_fderiv_flowOf_pos {v : E → E} (hv : ContDiff ℝ 1 v) {t : ℝ} {x : E}
    (hx : (t, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v) :
    0 < (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v t) x).det := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x :=
    mem_flowDomain.mp (mem_flowDomain_zero (hv_m x))
  have ht : t ∈ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x := mem_flowDomain.mp hx
  have hseg : uIcc 0 t ⊆ {s : ℝ | (s, x) ∈ flowDomain (I := 𝓘(ℝ, E)) v} := fun s hs ↦
    mem_flowDomain.mpr (ordConnected_maximalIntegralCurveInterval.uIcc_subset h0 ht hs)
  let g : ℝ → ℝ := fun s ↦ (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v s) x).det
  have hcont_fderiv : ContinuousOn (fun s ↦ fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v s) x) (uIcc 0 t) :=
    (continuousOn_fderiv_flowOf hv).comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ hseg hs
  have hcont_det : ContinuousOn g (uIcc 0 t) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hcont_fderiv
  have hg0 : g 0 = 1 := by
    have hid : (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v 0) x).toLinearMap = LinearMap.id := by
      ext y
      simp [fderiv_flowOf_zero]
    simp only [g, ContinuousLinearMap.det, hid, LinearMap.det_id]
  have hne : ∀ s ∈ uIcc 0 t, g s ≠ 0 := fun s hs ↦ det_fderiv_flowOf_ne_zero hv (hseg hs)
  rcases lt_or_gt_of_ne (hne t right_mem_uIcc) with hneg | hpos
  · exfalso
    have h0mem : (0 : ℝ) ∈ uIcc (g 0) (g t) := by
      rw [hg0, uIcc_of_ge (by linarith)]
      exact ⟨hneg.le, zero_le_one⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_uIcc hcont_det h0mem
    exact hne s hs hgs
  · exact hpos

/-- Joint continuity of the Jacobian determinant `(t, x) ↦ det (D φ_t(x))` on `flowDomain v`. -/
theorem continuousOn_det_fderiv_flowOf {v : E → E} (hv : ContDiff ℝ 1 v) :
    ContinuousOn (fun p : ℝ × E ↦ (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v p.1) p.2).det)
      (flowDomain (I := 𝓘(ℝ, E)) v) :=
  ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_fderiv_flowOf hv)

section MeasureFlow

variable [MeasurableSpace E] [BorelSpace E]

/-- The totalized time-`t` flow map `flowOf v t` is Borel measurable on `E`. -/
theorem measurable_flowOf {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) :
    Measurable (flowOf (I := 𝓘(ℝ, E)) v t) := by
  classical
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have heq : flowOf (I := 𝓘(ℝ, E)) v t =
      (flowSlice (I := 𝓘(ℝ, E)) v t).piecewise (flowOf (I := 𝓘(ℝ, E)) v t) id := by
    ext x
    by_cases hx : x ∈ flowSlice (I := 𝓘(ℝ, E)) v t
    · simp [Set.piecewise_eq_of_mem _ _ _ hx]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hx, id_eq]
      have hx' : t ∉ maximalIntegralCurveInterval (I := 𝓘(ℝ, E)) v x :=
        fun hm ↦ hx (mem_flowDomain.mpr hm)
      rw [TauCeti.flowOf_apply (I := 𝓘(ℝ, E)) v t x]
      exact maximalIntegralCurve_eq_of_not_mem hx'
  rw [heq]
  exact ContinuousOn.measurable_piecewise
    ((differentiableOn_flowSlice hv t).continuousOn) continuous_id.continuousOn
    (isOpen_flowSlice hv_m t).measurableSet

/-- For any Borel measurable set `A`, its guarded flow preimage `flowPreimage v t A` is Borel
measurable. -/
theorem measurableSet_flowPreimage {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) {A : Set E}
    (hA : MeasurableSet A) :
    MeasurableSet (flowPreimage (I := 𝓘(ℝ, E)) v t A) := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  change MeasurableSet (flowSlice (I := 𝓘(ℝ, E)) v t ∩ (flowOf (I := 𝓘(ℝ, E)) v t) ⁻¹' A)
  exact (isOpen_flowSlice hv_m t).measurableSet.inter ((measurable_flowOf hv t) hA)

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Nonsingularity of the maximal flow.** For every `C¹` vector field on a finite-dimensional
real normed space with a Haar measure `μ` and every null set `N`, `μ (flowPreimage v t N) = 0`.
No measurability of `N` is required. -/
theorem measure_flowPreimage_eq_zero {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) {N : Set E}
    (hN : μ N = 0) :
    μ (flowPreimage (I := 𝓘(ℝ, E)) v t N) = 0 := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  rw [flowPreimage_eq_image_inter hv_m t N]
  have hdiff : DifferentiableOn ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t))
      (N ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t)) :=
    (differentiableOn_flowSlice hv (-t)).mono inter_subset_right
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hdiff
    (measure_mono_null inter_subset_left hN)

/-- Every `μ`-null-measurable set (in particular, every Lebesgue measurable set) has
`μ`-null-measurable flow preimage `flowPreimage v t A`. -/
theorem nullMeasurableSet_flowPreimage {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) {A : Set E}
    (hA : NullMeasurableSet A μ) :
    NullMeasurableSet (flowPreimage (I := 𝓘(ℝ, E)) v t A) μ := by
  rcases hA with ⟨B, hB, hAB⟩
  refine ⟨flowPreimage (I := 𝓘(ℝ, E)) v t B, measurableSet_flowPreimage hv t hB, ?_⟩
  refine ae_eq_set.mpr ?_
  have hsub : symmDiff (flowPreimage (I := 𝓘(ℝ, E)) v t A)
      (flowPreimage (I := 𝓘(ℝ, E)) v t B) ⊆
      flowPreimage (I := 𝓘(ℝ, E)) v t (symmDiff A B) := by
    intro x hx
    rcases hx with ⟨⟨ht, hA'⟩, hnot⟩ | ⟨⟨ht, hB'⟩, hnot⟩
    · exact ⟨ht, Or.inl ⟨hA', fun hB'' ↦ hnot ⟨ht, hB''⟩⟩⟩
    · exact ⟨ht, Or.inr ⟨hB', fun hA'' ↦ hnot ⟨ht, hA''⟩⟩⟩
  have hsymm : μ (symmDiff A B) = 0 := by
    rw [Set.symmDiff_def]
    exact measure_union_null (ae_eq_set.mp hAB).1 (ae_eq_set.mp hAB).2
  have hnull : μ (symmDiff (flowPreimage (I := 𝓘(ℝ, E)) v t A)
      (flowPreimage (I := 𝓘(ℝ, E)) v t B)) = 0 :=
    measure_mono_null hsub (measure_flowPreimage_eq_zero μ hv t hsymm)
  rw [Set.symmDiff_def] at hnull
  exact ⟨measure_mono_null subset_union_left hnull, measure_mono_null subset_union_right hnull⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivWithinAt_flowOf_subset {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ)
    {s : Set E} (hs : s ⊆ flowSlice (I := 𝓘(ℝ, E)) v t) :
    ∀ x ∈ s, HasFDerivWithinAt (flowOf (I := 𝓘(ℝ, E)) v t)
      (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v t) x) s x :=
  fun _ hx ↦ (hasFDerivAt_flowOf hv (hs hx)).hasFDerivWithinAt

/-- Change of variables for nonnegative extended-real integrals over `flowPreimage v t A`:
`∫⁻ x in flowPreimage v t A, g x ∂μ = ∫⁻ x in A ∩ D_{-t}, det(D φ_{-t}(x)) * g(φ_{-t}(x)) ∂μ`. -/
theorem lintegral_flowPreimage_eq_lintegral_det_mul {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ)
    {A : Set E} (hA : MeasurableSet A) (g : E → ℝ≥0∞) :
    ∫⁻ x in flowPreimage (I := 𝓘(ℝ, E)) v t A, g x ∂μ =
      ∫⁻ x in A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t),
        ENNReal.ofReal (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det *
          g (flowOf (I := 𝓘(ℝ, E)) v (-t) x) ∂μ := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hS : MeasurableSet (A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t)) :=
    hA.inter (isOpen_flowSlice hv_m (-t)).measurableSet
  have himg := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hS
    (hasFDerivWithinAt_flowOf_subset hv (-t) inter_subset_right)
    ((injOn_flowOf hv_m (-t)).mono inter_subset_right) g
  rw [flowPreimage_eq_image_inter hv_m t A, himg]
  refine setLIntegral_congr_fun hS fun x hx ↦ ?_
  rw [abs_of_pos (det_fderiv_flowOf_pos hv hx.2)]

/-- Change of variables for Bochner integrals over `flowPreimage v t A`. -/
theorem integral_flowPreimage_eq_integral_det_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) {A : Set E}
    (hA : MeasurableSet A) (g : E → F) :
    ∫ x in flowPreimage (I := 𝓘(ℝ, E)) v t A, g x ∂μ =
      ∫ x in A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t),
        (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det •
          g (flowOf (I := 𝓘(ℝ, E)) v (-t) x) ∂μ := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hS : MeasurableSet (A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t)) :=
    hA.inter (isOpen_flowSlice hv_m (-t)).measurableSet
  have himg := integral_image_eq_integral_abs_det_fderiv_smul μ hS
    (hasFDerivWithinAt_flowOf_subset hv (-t) inter_subset_right)
    ((injOn_flowOf hv_m (-t)).mono inter_subset_right) g
  rw [flowPreimage_eq_image_inter hv_m t A, himg]
  refine setIntegral_congr_fun hS fun x hx ↦ ?_
  rw [abs_of_pos (det_fderiv_flowOf_pos hv hx.2)]

/-- Integrability equivalence over `flowPreimage v t A`. -/
theorem integrableOn_flowPreimage_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : E → E} (hv : ContDiff ℝ 1 v) (t : ℝ) {A : Set E} (hA : MeasurableSet A) (g : E → F) :
    IntegrableOn g (flowPreimage (I := 𝓘(ℝ, E)) v t A) μ ↔
      IntegrableOn (fun x ↦ (fderiv ℝ (flowOf (I := 𝓘(ℝ, E)) v (-t)) x).det •
          g (flowOf (I := 𝓘(ℝ, E)) v (-t) x))
        (A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t)) μ := by
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hS : MeasurableSet (A ∩ flowSlice (I := 𝓘(ℝ, E)) v (-t)) :=
    hA.inter (isOpen_flowSlice hv_m (-t)).measurableSet
  rw [flowPreimage_eq_image_inter hv_m t A,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hS
      (hasFDerivWithinAt_flowOf_subset hv (-t) inter_subset_right)
      ((injOn_flowOf hv_m (-t)).mono inter_subset_right) g]
  refine integrableOn_congr_fun (fun x hx ↦ ?_) hS
  rw [abs_of_pos (det_fderiv_flowOf_pos hv hx.2)]

end MeasureFlow

end FiniteDimFlow

/-! ### 4. Active and sharpness witnesses -/

section Witnesses

/-- Active witness: the linear damped field `v(x) = -x` on a real Banach space has uniformly
bounded Fréchet derivative, hence is complete with explicit flow `exp (-t) • x`. -/
theorem flowOf_neg_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (t : ℝ) (x : E) :
    IsCompleteVectorField (I := 𝓘(ℝ, E)) (fun y : E ↦ -y) ∧
      flowOf (I := 𝓘(ℝ, E)) (fun y : E ↦ -y) t x = Real.exp (-t) • x := by
  have hv : ContDiff ℝ 1 (fun y : E ↦ -y) := contDiff_neg
  have hv_m : CMDiff 1 (fun y : E ↦ (⟨y, -y⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hb : ∃ C : ℝ, ∀ y : E, ‖fderiv ℝ (fun z : E ↦ -z) y‖ ≤ C := by
    refine ⟨1, fun y ↦ ?_⟩
    have hfd : fderiv ℝ (fun z : E ↦ -z) y = -ContinuousLinearMap.id ℝ E :=
      (hasFDerivAt_id y).neg.fderiv
    rw [hfd, norm_neg]
    exact ContinuousLinearMap.norm_id_le
  have hγ : ∀ y : E, IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun s : ℝ ↦ Real.exp (-s) • y)
      (fun z : E ↦ -z) := by
    intro y
    refine isMIntegralCurve_iff_isMIntegralCurveOn.mpr
      ((TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn
        (v := (fun z : E ↦ -z : (x : E) → TangentSpace 𝓘(ℝ, E) x))).mpr fun s _ ↦ ?_)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using ((hasDerivAt_id s).neg).exp
    have hdx : HasDerivAt (fun r : ℝ ↦ Real.exp (-r) • y) (-(Real.exp (-s) • y)) s := by
      simpa only [neg_smul] using hexp.smul_const y
    exact hdx.hasDerivWithinAt
  exact ⟨isCompleteVectorField_of_bounded_fderiv hv hb, by
    simpa only [neg_zero, Real.exp_zero, one_smul] using
      flowOf_eq_of_isMIntegralCurve hv_m (hγ x) t⟩

/-- Finite-time blowup and opposite-sign `flowPreimage` sharpness witness on `ℝ`: for
`v(x) = x ^ 2` starting at `x₀ = 1`, `flowSlice v 1` excludes `1`, and
`flowPreimage v 2 (flowPreimage v (-2) {1}) = ∅` whereas `flowPreimage v (-2 + 2) {1} = {1}`. -/
theorem sq_flowPreimage_opposite_sign_strict :
    (1 : ℝ) ∉ flowSlice (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) 1 ∧
      flowPreimage (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) (-2 + 2) ({(1 : ℝ)} : Set ℝ) ≠
        flowPreimage (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) 2
          (flowPreimage (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) (-2) ({(1 : ℝ)} : Set ℝ)) := by
  have hv : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  have hv_m : CMDiff 1 (fun y : ℝ ↦ (⟨y, y ^ 2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hv
  have hcurve : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ))
      (fun t : ℝ ↦ 1 / (1 - t)) (fun x : ℝ ↦ x ^ 2) (Ioo (-1) 1) := by
    refine (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn
      (v := (fun x : ℝ ↦ x ^ 2 : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x))).mpr fun t ht ↦ ?_
    have hne : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hinv : HasDerivAt (fun r : ℝ ↦ (1 - r)⁻¹) (-(-1) / (1 - t) ^ 2) t :=
      h1.fun_inv hne
    have hderiv : HasDerivAt (fun r : ℝ ↦ 1 / (1 - r)) ((1 / (1 - t)) ^ 2) t := by
      simp only [one_div]
      exact hinv.congr_deriv (by rw [neg_neg, one_div, inv_pow])
    exact hderiv.hasDerivWithinAt
  have hnot1 : (1 : ℝ) ∉ maximalIntegralCurveInterval (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) 1 := by
    intro hmem
    have hcont : ContinuousAt (flowOf (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) · 1) 1 :=
      (mdifferentiableAt_flowOf hv_m (mem_flowDomain.mpr hmem)).continuousAt
    have heq : (fun t ↦ flowOf (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) t 1) =ᶠ[𝓝[<] 1]
        fun t ↦ 1 / (1 - t) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
      rw [flowOf_apply]
      exact hcurve.eqOn_maximalIntegralCurve hv_m (by norm_num) (by norm_num) ht
    have hlim : Tendsto (fun t : ℝ ↦ 1 / (1 - t)) (𝓝[<] 1)
        (𝓝 (flowOf (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) 1 1)) :=
      (hcont.mono_left nhdsWithin_le_nhds).congr' heq
    have hsub1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.sub continuous_id').tendsto' 1 0 (sub_self 1)).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht ↦ sub_pos.mpr ht)
    have hdiv : Tendsto (fun t : ℝ ↦ 1 / (1 - t)) (𝓝[<] (1 : ℝ)) atTop := by
      simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hsub1
    exact absurd hdiv (hlim.not_tendsto (disjoint_nhds_atTop _))
  have hnot1' : (1 : ℝ) ∉ flowSlice (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) 1 :=
    fun h ↦ hnot1 (mem_flowDomain.mp h)
  refine ⟨hnot1', ?_⟩
  have hnot2 : (1 : ℝ) ∉ flowSlice (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) (-(-2 : ℝ)) := by
    rw [neg_neg]
    exact fun h2 ↦ hnot1' (flowSlice_subset_of_nonneg (v := fun x : ℝ ↦ x ^ 2) zero_le_one
      (by norm_num : (1 : ℝ) ≤ 2) h2)
  have hempty : flowPreimage (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) (-2) ({(1 : ℝ)} : Set ℝ) = ∅ := by
    rw [flowPreimage_eq_image_inter hv_m (-2) {1}]
    have hinter : ({(1 : ℝ)} : Set ℝ) ∩
        flowSlice (I := 𝓘(ℝ, ℝ)) (fun x : ℝ ↦ x ^ 2) (-(-2)) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact hnot2
    rw [hinter, image_empty]
  rw [neg_add_cancel, flowPreimage_zero hv_m, hempty, flowPreimage_empty]
  exact (singleton_nonempty 1).ne_empty

end Witnesses

end ODE
