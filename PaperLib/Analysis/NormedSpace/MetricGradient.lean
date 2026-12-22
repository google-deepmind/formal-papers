module

public import PaperLib.Analysis.NormedSpace.DualityMap
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Metric Gradients in Normed Spaces

This module develops the Golomb--Tapia metric gradient in real seminormed and normed linear
spaces, including its variational norm-squared characterization, closedness and convexity,
existence in reflexive normed spaces via weak compactness of closed balls, uniqueness under strict
convexity, identification with the Riesz dual and Fréchet gradient in inner product and Hilbert
spaces, steepest ascent and descent properties for Fréchet-differentiable functionals, duality-set
correspondence, and sharpness witnesses on Euclidean spaces, supremum-norm spaces, `ℓ¹(ℕ; ℝ)`, and
incomplete pre-Hilbert subspaces of `ℓ²(ℕ; ℝ)`.

## Main declarations

* `NormedSpace.metricGradientSet`: the Golomb--Tapia metric gradient set
  `{η : E | ‖η‖ ≤ ‖ℓ‖ ∧ ∀ v : E, ‖v‖ ≤ ‖ℓ‖ → ℓ v ≤ ℓ η}` of a continuous linear functional
  `ℓ : StrongDual ℝ E`.
* `NormedSpace.metricGradientSet_def`, `NormedSpace.mem_metricGradientSet_iff`,
  `NormedSpace.mem_metricGradientSet_iff_eq_norm_sq`,
  `NormedSpace.norm_eq_of_mem_metricGradientSet`, `NormedSpace.zero_mem_metricGradientSet_iff`,
  `NormedSpace.metricGradientSet_zero`, `NormedSpace.metricGradientSet_smul_nonneg`,
  `NormedSpace.metricGradientSet_smul_of_ne_zero`, `NormedSpace.metricGradientSet_neg`:
  definitional, norm-attainment, and scaling API.
* `NormedSpace.mem_metricGradientSet_iff_mem_dualitySet`,
  `NormedSpace.mem_metricGradientSet_iff_mem_dualitySetP_two`,
  `NormedSpace.mem_metricGradientSet_iff_dualityMapP_eq`: exact inverse-relation equivalence with
  `TauCeti.dualitySet ℝ`, `NormedSpace.dualitySetP 2`, and `NormedSpace.dualityMapP 2`.
* `NormedSpace.isClosed_metricGradientSet`, `NormedSpace.convex_metricGradientSet`: topological
  closedness and convexity.
* `NormedSpace.metricGradientSet_nonempty_of_reflexive`: existence of a metric gradient in any
  reflexive real normed space.
* `NormedSpace.subsingleton_metricGradientSet_of_strictConvex`,
  `NormedSpace.existsUnique_mem_metricGradientSet`: uniqueness under `StrictConvexSpace ℝ E` and
  existence-uniqueness in reflexive strictly convex spaces.
* `InnerProductSpace.metricGradientSet_toDualMap`,
  `InnerProductSpace.metricGradientSet_eq_singleton`: inner-product and Hilbert-space
  identifications.
* `NormedSpace.metricGradient`, `NormedSpace.metricGradient_def`,
  `NormedSpace.mem_metricGradient_iff`, `NormedSpace.isClosed_metricGradient`,
  `NormedSpace.convex_metricGradient`, `NormedSpace.metricGradient_nonempty_of_reflexive`,
  `NormedSpace.subsingleton_metricGradient_of_strictConvex`,
  `NormedSpace.existsUnique_mem_metricGradient`, `NormedSpace.fderiv_apply_of_mem_metricGradient`,
  `NormedSpace.fderiv_apply_neg_of_mem_metricGradient`,
  `InnerProductSpace.metricGradient_eq_singleton_gradient`,
  `InnerProductSpace.metricGradient_eq_singleton_of_hasGradientAt`: metric gradient of a scalar
  function `f : E → ℝ` at `x : E`, steepest ascent/descent identities, and Hilbert-gradient
  coincidence.
* Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`, `(Fin 2 → ℝ, ‖·‖_∞)`,
  `lp (fun _ : ℕ ↦ ℝ) 1`, and an incomplete finitely supported subspace of `lp (fun _ : ℕ ↦ ℝ) 2`.

## References

* Jonas Püschel, *Metric-Free Riemannian Optimization*, arXiv:2606.09465 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped InnerProductSpace Pointwise

namespace NormedSpace

/-! ### Metric gradient set of a continuous linear functional -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Golomb--Tapia metric gradient set** of a continuous linear functional
`ℓ : StrongDual ℝ E`, consisting of all vectors `η : E` with `‖η‖ ≤ ‖ℓ‖` maximizing `ℓ` over
the closed ball of radius `‖ℓ‖`. -/
def metricGradientSet (ℓ : StrongDual ℝ E) : Set E :=
  {η : E | ‖η‖ ≤ ‖ℓ‖ ∧ ∀ v : E, ‖v‖ ≤ ‖ℓ‖ → ℓ v ≤ ℓ η}

/-- Defining set-comprehension formula for `NormedSpace.metricGradientSet`. -/
theorem metricGradientSet_def (ℓ : StrongDual ℝ E) :
    metricGradientSet ℓ = {η : E | ‖η‖ ≤ ‖ℓ‖ ∧ ∀ v : E, ‖v‖ ≤ ‖ℓ‖ → ℓ v ≤ ℓ η} := by
  rfl

@[simp, grind =]
theorem mem_metricGradientSet_iff {ℓ : StrongDual ℝ E} {η : E} :
    η ∈ metricGradientSet ℓ ↔ ‖η‖ ≤ ‖ℓ‖ ∧ ∀ v : E, ‖v‖ ≤ ‖ℓ‖ → ℓ v ≤ ℓ η := by
  rfl

private lemma norm_sq_le_of_forall_norm_le_apply_le {ℓ : StrongDual ℝ E} {η : E}
    (hmax : ∀ v : E, ‖v‖ ≤ ‖ℓ‖ → ℓ v ≤ ℓ η) : ‖ℓ‖ ^ 2 ≤ ℓ η := by
  rcases eq_or_lt_of_le (norm_nonneg ℓ) with h0 | hpos
  · have hzero := hmax 0 (by simp [← h0])
    simpa [← h0] using hzero
  · refine le_of_forall_lt_imp_ne fun c hc ↦ ?_
    by_contra hEq
    subst hEq
    have hc_lt : ℓ η / ‖ℓ‖ < ‖ℓ‖ := (div_lt_iff₀ hpos).mpr (by simpa [sq] using hc)
    let r : ℝ := max (ℓ η / ‖ℓ‖) 0
    have hr_nonneg : 0 ≤ r := le_max_right _ _
    have hr_lt : r < ‖ℓ‖ := max_lt hc_lt hpos
    have hnot : ¬ ∀ x : E, ‖ℓ x‖ ≤ r * ‖x‖ := by
      intro hbound
      have hle : ‖ℓ‖ ≤ r := ContinuousLinearMap.opNorm_le_bound ℓ hr_nonneg hbound
      exact hr_lt.not_ge hle
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    have hx_norm_pos : 0 < ‖x‖ := by
      by_contra hle
      have hx0 : ‖x‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg x)
      have hℓx0 : ‖ℓ x‖ ≤ 0 := by simpa [hx0] using ℓ.le_opNorm x
      rw [hx0, mul_zero] at hx
      linarith
    let s : ℝ := if 0 ≤ ℓ x then 1 else -1
    have hs_abs : |s| = 1 := by
      by_cases hsign : 0 ≤ ℓ x <;> simp [s, hsign]
    have hs_mul : s * ℓ x = |ℓ x| := by
      by_cases hsign : 0 ≤ ℓ x
      · simp [s, hsign, abs_of_nonneg hsign]
      · have hneg : ℓ x < 0 := not_le.mp hsign
        simp [s, hsign, abs_of_neg hneg]
    let t : ℝ := s * (‖ℓ‖ / ‖x‖)
    let v : E := t • x
    have hv_norm : ‖v‖ ≤ ‖ℓ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have heq : |t| * ‖x‖ = ‖ℓ‖ := by
        calc
          |t| * ‖x‖ = |s| * (‖ℓ‖ / ‖x‖) * ‖x‖ := by
            rw [show t = s * (‖ℓ‖ / ‖x‖) from rfl, abs_mul,
              abs_of_nonneg (div_nonneg hpos.le hx_norm_pos.le)]
          _ = ‖ℓ‖ := by
            rw [hs_abs, one_mul, div_mul_cancel₀ _ hx_norm_pos.ne']
      exact heq.le
    have hv_apply : ℓ v = ‖ℓ‖ * (‖ℓ x‖ / ‖x‖) := by
      change ℓ (t • x) = _
      rw [map_smul, smul_eq_mul]
      calc
        t * ℓ x = (‖ℓ‖ / ‖x‖) * (s * ℓ x) := by dsimp [t]; ring
        _ = (‖ℓ‖ / ‖x‖) * ‖ℓ x‖ := by rw [hs_mul, Real.norm_eq_abs]
        _ = ‖ℓ‖ * (‖ℓ x‖ / ‖x‖) := by ring
    have hgt : r < ‖ℓ x‖ / ‖x‖ := (lt_div_iff₀ hx_norm_pos).mpr hx
    have hlt_apply : ℓ η < ℓ v := by
      calc
        ℓ η = (ℓ η / ‖ℓ‖) * ‖ℓ‖ := by rw [div_mul_cancel₀ _ hpos.ne']
        _ ≤ r * ‖ℓ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
        _ < (‖ℓ x‖ / ‖x‖) * ‖ℓ‖ := mul_lt_mul_of_pos_right hgt hpos
        _ = ℓ v := by rw [hv_apply, mul_comm]
    exact hlt_apply.not_ge (hmax v hv_norm)

/-- Variational norm-squared characterization of `NormedSpace.metricGradientSet`:
`η ∈ metricGradientSet ℓ` if and only if `‖η‖ ≤ ‖ℓ‖` and `ℓ η = ‖ℓ‖ ^ 2`. -/
theorem mem_metricGradientSet_iff_eq_norm_sq {ℓ : StrongDual ℝ E} {η : E} :
    η ∈ metricGradientSet ℓ ↔ ‖η‖ ≤ ‖ℓ‖ ∧ ℓ η = ‖ℓ‖ ^ 2 := by
  rw [mem_metricGradientSet_iff]
  constructor
  · rintro ⟨hnorm, hmax⟩
    refine ⟨hnorm, le_antisymm ?_ (norm_sq_le_of_forall_norm_le_apply_le hmax)⟩
    calc
      ℓ η ≤ ‖ℓ η‖ := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖η‖ := ℓ.le_opNorm η
      _ ≤ ‖ℓ‖ * ‖ℓ‖ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg ℓ)
      _ = ‖ℓ‖ ^ 2 := (sq ‖ℓ‖).symm
  · rintro ⟨hnorm, heq⟩
    refine ⟨hnorm, fun v hv ↦ ?_⟩
    calc
      ℓ v ≤ ‖ℓ v‖ := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖v‖ := ℓ.le_opNorm v
      _ ≤ ‖ℓ‖ * ‖ℓ‖ := mul_le_mul_of_nonneg_left hv (norm_nonneg ℓ)
      _ = ‖ℓ‖ ^ 2 := (sq ‖ℓ‖).symm
      _ = ℓ η := heq.symm

/-- Every element of `metricGradientSet ℓ` achieves the operator norm `‖ℓ‖`. -/
theorem norm_eq_of_mem_metricGradientSet {ℓ : StrongDual ℝ E} {η : E}
    (hη : η ∈ metricGradientSet ℓ) : ‖η‖ = ‖ℓ‖ := by
  rw [mem_metricGradientSet_iff_eq_norm_sq] at hη
  refine le_antisymm hη.1 ?_
  rcases eq_or_lt_of_le (norm_nonneg ℓ) with h0 | hpos
  · exact h0.symm.le.trans (norm_nonneg η)
  · have hmul : ‖ℓ‖ * ‖ℓ‖ ≤ ‖ℓ‖ * ‖η‖ := by
      calc
        ‖ℓ‖ * ‖ℓ‖ = ‖ℓ‖ ^ 2 := (sq ‖ℓ‖).symm
        _ = ℓ η := hη.2.symm
        _ ≤ ‖ℓ η‖ := le_abs_self _
        _ ≤ ‖ℓ‖ * ‖η‖ := ℓ.le_opNorm η
    exact le_of_mul_le_mul_left hmul hpos

/-- Equivalence of `metricGradientSet` membership with exact norm equality `‖η‖ = ‖ℓ‖` and
attainment `ℓ η = ‖ℓ‖ ^ 2`. -/
theorem mem_metricGradientSet_iff_norm_eq_and_eq_norm_sq {ℓ : StrongDual ℝ E} {η : E} :
    η ∈ metricGradientSet ℓ ↔ ‖η‖ = ‖ℓ‖ ∧ ℓ η = ‖ℓ‖ ^ 2 :=
  ⟨fun h ↦ ⟨norm_eq_of_mem_metricGradientSet h,
      (mem_metricGradientSet_iff_eq_norm_sq.mp h).2⟩,
    fun ⟨hn, he⟩ ↦ mem_metricGradientSet_iff_eq_norm_sq.mpr ⟨hn.le, he⟩⟩

/-- Every `η ∈ metricGradientSet ℓ` satisfies `ℓ η = ‖ℓ‖ ^ 2`. -/
theorem apply_eq_norm_sq_of_mem_metricGradientSet {ℓ : StrongDual ℝ E} {η : E}
    (hη : η ∈ metricGradientSet ℓ) : ℓ η = ‖ℓ‖ ^ 2 :=
  (mem_metricGradientSet_iff_eq_norm_sq.mp hη).2

/-- Every `η ∈ metricGradientSet ℓ` gives steepest descent `-η` with `ℓ (-η) = -‖ℓ‖ ^ 2`. -/
theorem apply_neg_eq_neg_norm_sq_of_mem_metricGradientSet {ℓ : StrongDual ℝ E} {η : E}
    (hη : η ∈ metricGradientSet ℓ) : ℓ (-η) = -‖ℓ‖ ^ 2 := by
  rw [map_neg, apply_eq_norm_sq_of_mem_metricGradientSet hη]

/-- Every `η ∈ metricGradientSet ℓ` maximizes `ℓ` on the closed ball of radius `‖ℓ‖`. -/
theorem apply_le_of_mem_metricGradientSet {ℓ : StrongDual ℝ E} {η v : E}
    (hη : η ∈ metricGradientSet ℓ) (hv : ‖v‖ ≤ ‖ℓ‖) : ℓ v ≤ ℓ η :=
  (mem_metricGradientSet_iff.mp hη).2 v hv

/-- The zero vector belongs to `metricGradientSet ℓ` if and only if `ℓ = 0`. -/
theorem zero_mem_metricGradientSet_iff {ℓ : StrongDual ℝ E} :
    (0 : E) ∈ metricGradientSet ℓ ↔ ℓ = 0 := by
  rw [mem_metricGradientSet_iff_eq_norm_sq, norm_zero, map_zero]
  constructor
  · rintro ⟨_, h0⟩
    have hn : ‖ℓ‖ = 0 := sq_eq_zero_iff.mp h0.symm
    ext y
    have hy : ‖ℓ y‖ ≤ 0 := by simpa [hn] using ℓ.le_opNorm y
    exact norm_le_zero_iff.mp hy
  · rintro rfl
    simp

/-- Scaling any element of `metricGradientSet ℓ` by `c : ℝ` yields an element of
`metricGradientSet (c • ℓ)`. -/
theorem smul_mem_metricGradientSet (c : ℝ) {ℓ : StrongDual ℝ E} {η : E}
    (hη : η ∈ metricGradientSet ℓ) : c • η ∈ metricGradientSet (c • ℓ) := by
  rw [mem_metricGradientSet_iff_eq_norm_sq] at hη ⊢
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hη.1 (abs_nonneg c)
  · simp only [smul_apply, map_smul, smul_eq_mul, hη.2, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring

/-- For any nonzero scalar `c : ℝ`, `metricGradientSet (c • ℓ) = c • metricGradientSet ℓ`. -/
theorem metricGradientSet_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (ℓ : StrongDual ℝ E) :
    metricGradientSet (c • ℓ) = c • metricGradientSet ℓ := by
  ext η
  constructor
  · intro hη
    refine ⟨c⁻¹ • η, ?_, by simp [smul_smul, hc]⟩
    have h := smul_mem_metricGradientSet c⁻¹ hη
    rwa [inv_smul_smul₀ hc] at h
  · rintro ⟨v, hv, rfl⟩
    exact smul_mem_metricGradientSet c hv

/-- Negating the functional negates its metric gradient set:
`metricGradientSet (-ℓ) = -metricGradientSet ℓ`. -/
theorem metricGradientSet_neg (ℓ : StrongDual ℝ E) :
    metricGradientSet (-ℓ) = -metricGradientSet ℓ := by
  have h := metricGradientSet_smul_of_ne_zero (c := (-1 : ℝ)) (by norm_num) ℓ
  simpa using h

/-- For any real seminormed space, `metricGradientSet ℓ` is topologically closed. -/
theorem isClosed_metricGradientSet (ℓ : StrongDual ℝ E) : IsClosed (metricGradientSet ℓ) := by
  have heq : metricGradientSet ℓ = closedBall (0 : E) ‖ℓ‖ ∩ ℓ ⁻¹' {‖ℓ‖ ^ 2} := by
    ext η
    rw [mem_metricGradientSet_iff_eq_norm_sq]
    simp
  rw [heq]
  exact isClosed_closedBall.inter (isClosed_singleton.preimage ℓ.continuous)

/-- For any real seminormed space, `metricGradientSet ℓ` is convex. -/
theorem convex_metricGradientSet (ℓ : StrongDual ℝ E) : Convex ℝ (metricGradientSet ℓ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_metricGradientSet_iff_eq_norm_sq] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * ‖ℓ‖ + b * ‖ℓ‖ := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
        (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = (a + b) * ‖ℓ‖ := by ring
      _ = ‖ℓ‖ := by rw [hab, one_mul]
  · simp only [map_add, map_smul, smul_eq_mul, hx.2, hy.2]
    calc
      a * ‖ℓ‖ ^ 2 + b * ‖ℓ‖ ^ 2 = (a + b) * ‖ℓ‖ ^ 2 := by ring
      _ = ‖ℓ‖ ^ 2 := by rw [hab, one_mul]

/-- The metric gradient set is the inverse relation of `TauCeti.dualitySet ℝ`:
`η ∈ metricGradientSet ℓ` if and only if `ℓ ∈ TauCeti.dualitySet ℝ η`. -/
theorem mem_metricGradientSet_iff_mem_dualitySet {ℓ : StrongDual ℝ E} {η : E} :
    η ∈ metricGradientSet ℓ ↔ ℓ ∈ TauCeti.dualitySet ℝ η := by
  rw [mem_metricGradientSet_iff_norm_eq_and_eq_norm_sq, TauCeti.mem_dualitySet_iff]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  constructor
  · rintro ⟨hn, he⟩
    exact ⟨by rw [he, hn], hn.symm⟩
  · rintro ⟨he, hn⟩
    exact ⟨hn.symm, by rw [he, hn]⟩

/-- The metric gradient set is the inverse relation of `NormedSpace.dualitySetP 2`. -/
theorem mem_metricGradientSet_iff_mem_dualitySetP_two {ℓ : StrongDual ℝ E} {η : E} :
    η ∈ metricGradientSet ℓ ↔ ℓ ∈ dualitySetP 2 η := by
  rw [dualitySetP_two_eq_dualitySet]
  exact mem_metricGradientSet_iff_mem_dualitySet

/-- On a smooth seminormed space, `η ∈ metricGradientSet ℓ` if and only if `dualityMapP 2 η = ℓ`. -/
theorem mem_metricGradientSet_iff_dualityMapP_eq [IsSmoothNorm E] {ℓ : StrongDual ℝ E}
    {η : E} : η ∈ metricGradientSet ℓ ↔ dualityMapP 2 η = ℓ := by
  rw [mem_metricGradientSet_iff_mem_dualitySetP_two, mem_dualitySetP_iff_eq_dualityMapP one_lt_two,
    eq_comm]

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The metric gradient set of the zero functional in a normed space is `{0}`. -/
@[simp]
theorem metricGradientSet_zero : metricGradientSet (0 : StrongDual ℝ E) = {(0 : E)} := by
  ext η
  rw [mem_metricGradientSet_iff_eq_norm_sq, mem_singleton_iff]
  simp

/-- Positive-semidefinite homogeneity when `metricGradientSet ℓ` is nonempty: for `c ≥ 0`,
`metricGradientSet (c • ℓ) = c • metricGradientSet ℓ`. -/
theorem metricGradientSet_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {ℓ : StrongDual ℝ E}
    (hne : (metricGradientSet ℓ).Nonempty) :
    metricGradientSet (c • ℓ) = c • metricGradientSet ℓ := by
  rcases eq_or_lt_of_le hc with h0 | hpos
  · subst h0
    obtain ⟨η, hη⟩ := hne
    ext x
    simp only [zero_smul, metricGradientSet_zero, mem_singleton_iff, mem_smul_set]
    exact ⟨fun hx ↦ ⟨η, hη, by simp [hx]⟩, fun ⟨_, _, hy⟩ ↦ by simpa using hy.symm⟩
  · exact metricGradientSet_smul_of_ne_zero hpos.ne' ℓ

/-- Full scalar homogeneity when `metricGradientSet ℓ` is nonempty: for every `c : ℝ`,
`metricGradientSet (c • ℓ) = c • metricGradientSet ℓ`. -/
theorem metricGradientSet_smul (c : ℝ) {ℓ : StrongDual ℝ E}
    (hne : (metricGradientSet ℓ).Nonempty) :
    metricGradientSet (c • ℓ) = c • metricGradientSet ℓ := by
  by_cases hc : c = 0
  · subst hc
    exact metricGradientSet_smul_nonneg le_rfl hne
  · exact metricGradientSet_smul_of_ne_zero hc ℓ

/-- In a reflexive real normed space, the metric gradient set of every continuous linear
functional is nonempty. -/
theorem metricGradientSet_nonempty_of_reflexive
    (hrefl : Function.Surjective (inclusionInDoubleDual ℝ E)) (ℓ : StrongDual ℝ E) :
    (metricGradientSet ℓ).Nonempty := by
  let K : Set (WeakDual ℝ (StrongDual ℝ E)) :=
    WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) ‖ℓ‖
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 ‖ℓ‖
  have hnorm_map (x : E) :
      ‖WeakDual.toStrongDual (inclusionInDoubleDualWeak ℝ E (toWeakSpace ℝ E x))‖ = ‖x‖ := by
    rw [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
      StrongDual.toStrongDual_toWeakDual]
    exact (inclusionInDoubleDualLi (𝕜 := ℝ) (E := E)).norm_map x
  have hpre :
      inclusionInDoubleDualWeak ℝ E ⁻¹' K = toWeakSpace ℝ E '' closedBall (0 : E) ‖ℓ‖ := by
    ext w
    simp only [mem_preimage, K, mem_closedBall_zero_iff, mem_image]
    constructor
    · intro hw
      refine ⟨(toWeakSpace ℝ E).symm w, ?_, (toWeakSpace ℝ E).apply_symm_apply w⟩
      have hw' :
          ‖WeakDual.toStrongDual
            (inclusionInDoubleDualWeak ℝ E (toWeakSpace ℝ E ((toWeakSpace ℝ E).symm w)))‖ ≤
            ‖ℓ‖ := by
        simpa using hw
      rwa [hnorm_map] at hw'
    · rintro ⟨x, hx, rfl⟩
      rwa [hnorm_map x]
  have hrange : K ⊆ range (inclusionInDoubleDualWeak ℝ E) := by
    intro Φ _
    obtain ⟨x, hx⟩ := hrefl (WeakDual.toStrongDual Φ)
    refine ⟨toWeakSpace ℝ E x, ?_⟩
    apply WeakDual.toStrongDual.injective
    simpa [inclusionInDoubleDualWeak_apply] using hx
  have hcomp : IsCompact (toWeakSpace ℝ E '' closedBall (0 : E) ‖ℓ‖) :=
    hpre ▸ (isEmbedding_inclusionInDoubleDualWeak ℝ E).isCompact_preimage' hK hrange
  have hne : (toWeakSpace ℝ E '' closedBall (0 : E) ‖ℓ‖).Nonempty :=
    ⟨toWeakSpace ℝ E 0, 0, mem_closedBall_self (norm_nonneg ℓ), rfl⟩
  let φ : WeakSpace ℝ E → ℝ := fun w ↦ ℓ ((toWeakSpace ℝ E).symm w)
  have hcont : Continuous φ :=
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) ℓ
  obtain ⟨w, hw_mem, hw_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  obtain ⟨η, hη_mem, rfl⟩ := hw_mem
  refine ⟨η, mem_metricGradientSet_iff.mpr ⟨mem_closedBall_zero_iff.mp hη_mem, fun v hv ↦ ?_⟩⟩
  have hv_mem : toWeakSpace ℝ E v ∈ toWeakSpace ℝ E '' closedBall (0 : E) ‖ℓ‖ :=
    ⟨v, mem_closedBall_zero_iff.mpr hv, rfl⟩
  simpa [φ] using hw_max hv_mem

/-- In a strictly convex real normed space, the metric gradient set of any continuous linear
functional contains at most one element. -/
theorem subsingleton_metricGradientSet_of_strictConvex [StrictConvexSpace ℝ E]
    (ℓ : StrongDual ℝ E) : (metricGradientSet ℓ).Subsingleton := by
  intro η₁ h₁ η₂ h₂
  rw [mem_metricGradientSet_iff_eq_norm_sq] at h₁ h₂
  rcases eq_or_lt_of_le (norm_nonneg ℓ) with h0 | hpos
  · have hn₁ : ‖η₁‖ = 0 := le_antisymm (h₁.1.trans h0.symm.le) (norm_nonneg η₁)
    have hn₂ : ‖η₂‖ = 0 := le_antisymm (h₂.1.trans h0.symm.le) (norm_nonneg η₂)
    rw [norm_eq_zero.mp hn₁, norm_eq_zero.mp hn₂]
  · by_contra hne
    have hmid_norm : ‖(1 / 2 : ℝ) • η₁ + (1 / 2 : ℝ) • η₂‖ < ‖ℓ‖ :=
      norm_combo_lt_of_ne h₁.1 h₂.1 hne (by positivity) (by positivity) (by norm_num)
    have hmid_apply : ℓ ((1 / 2 : ℝ) • η₁ + (1 / 2 : ℝ) • η₂) = ‖ℓ‖ ^ 2 := by
      simp only [map_add, map_smul, smul_eq_mul, h₁.2, h₂.2]
      ring
    have hle : ‖ℓ‖ ^ 2 ≤ ‖ℓ‖ * ‖(1 / 2 : ℝ) • η₁ + (1 / 2 : ℝ) • η₂‖ := by
      calc
        ‖ℓ‖ ^ 2 = ℓ ((1 / 2 : ℝ) • η₁ + (1 / 2 : ℝ) • η₂) := hmid_apply.symm
        _ ≤ ‖ℓ ((1 / 2 : ℝ) • η₁ + (1 / 2 : ℝ) • η₂)‖ := le_abs_self _
        _ ≤ ‖ℓ‖ * ‖(1 / 2 : ℝ) • η₁ + (1 / 2 : ℝ) • η₂‖ := ℓ.le_opNorm _
    have hlt : ‖ℓ‖ * ‖(1 / 2 : ℝ) • η₁ + (1 / 2 : ℝ) • η₂‖ < ‖ℓ‖ ^ 2 := by
      rw [sq]
      exact mul_lt_mul_of_pos_left hmid_norm hpos
    exact hlt.not_ge hle

/-- In a reflexive strictly convex real normed space, every continuous linear functional has a
unique metric gradient. -/
theorem existsUnique_mem_metricGradientSet
    (hrefl : Function.Surjective (inclusionInDoubleDual ℝ E)) [StrictConvexSpace ℝ E]
    (ℓ : StrongDual ℝ E) : ∃! η : E, η ∈ metricGradientSet ℓ := by
  obtain ⟨η, hη⟩ := metricGradientSet_nonempty_of_reflexive hrefl ℓ
  exact ⟨η, hη, fun y hy ↦ subsingleton_metricGradientSet_of_strictConvex ℓ hy hη⟩

end Normed

end NormedSpace

/-! ### Inner product and Hilbert space specialization for dual functionals -/

namespace InnerProductSpace

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space (not necessarily complete), the metric gradient set of the Riesz
functional `toDualMap ℝ E g` is `{g}`. -/
theorem metricGradientSet_toDualMap (g : E) :
    NormedSpace.metricGradientSet (toDualMap ℝ E g) = {g} := by
  ext η
  rw [NormedSpace.mem_metricGradientSet_iff_eq_norm_sq, mem_singleton_iff,
    (toDualMap ℝ E).norm_map, toDualMap_apply_apply]
  constructor
  · rintro ⟨hnorm, hinner⟩
    have hsq : ‖η - g‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_comm, hinner]
      have hnsq : ‖η‖ ^ 2 ≤ ‖g‖ ^ 2 := by nlinarith [norm_nonneg η, norm_nonneg g]
      linarith
    have hzero : ‖η - g‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · rintro rfl
    exact ⟨le_rfl, real_inner_self_eq_norm_sq η⟩

/-- Membership characterization in `metricGradientSet (toDualMap ℝ E g)`. -/
theorem mem_metricGradientSet_toDualMap_iff (g η : E) :
    η ∈ NormedSpace.metricGradientSet (toDualMap ℝ E g) ↔ η = g := by
  rw [metricGradientSet_toDualMap, mem_singleton_iff]

end InnerProduct

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a real Hilbert space, the metric gradient set of any continuous linear functional `ℓ` is the
singleton `{(toDual ℝ E).symm ℓ}`. -/
theorem metricGradientSet_eq_singleton (ℓ : StrongDual ℝ E) :
    NormedSpace.metricGradientSet ℓ = {(toDual ℝ E).symm ℓ} := by
  let g : E := (toDual ℝ E).symm ℓ
  have hℓ : ℓ = toDualMap ℝ E g := by
    rw [← toDual_apply_eq_toDualMap_apply]
    exact ((toDual ℝ E).apply_symm_apply ℓ).symm
  nth_rw 1 [hℓ]
  rw [metricGradientSet_toDualMap]

/-- In a real Hilbert space, `η ∈ metricGradientSet ℓ` if and only if `η = (toDual ℝ E).symm ℓ`. -/
theorem mem_metricGradientSet_iff_eq_toDual_symm {ℓ : StrongDual ℝ E} {η : E} :
    η ∈ NormedSpace.metricGradientSet ℓ ↔ η = (toDual ℝ E).symm ℓ := by
  rw [metricGradientSet_eq_singleton, mem_singleton_iff]

end Hilbert

end InnerProductSpace

/-! ### Metric gradient of a scalar function -/

namespace NormedSpace

section FunctionSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Golomb--Tapia metric gradient** of a scalar function `f : E → ℝ` at `x : E`, defined as
`metricGradientSet (fderiv ℝ f x)`. -/
noncomputable def metricGradient (f : E → ℝ) (x : E) : Set E :=
  metricGradientSet (fderiv ℝ f x)

/-- Defining formula for `NormedSpace.metricGradient`. -/
theorem metricGradient_def (f : E → ℝ) (x : E) :
    metricGradient f x = metricGradientSet (fderiv ℝ f x) := by
  rfl

@[simp, grind =]
theorem mem_metricGradient_iff {f : E → ℝ} {x η : E} :
    η ∈ metricGradient f x ↔
      ‖η‖ ≤ ‖fderiv ℝ f x‖ ∧ ∀ v : E, ‖v‖ ≤ ‖fderiv ℝ f x‖ → fderiv ℝ f x v ≤ fderiv ℝ f x η := by
  rfl

/-- Variational norm-squared characterization of `NormedSpace.metricGradient`. -/
theorem mem_metricGradient_iff_eq_norm_sq {f : E → ℝ} {x η : E} :
    η ∈ metricGradient f x ↔ ‖η‖ ≤ ‖fderiv ℝ f x‖ ∧ fderiv ℝ f x η = ‖fderiv ℝ f x‖ ^ 2 :=
  mem_metricGradientSet_iff_eq_norm_sq

/-- Every element of `metricGradient f x` has norm equal to `‖fderiv ℝ f x‖`. -/
theorem norm_eq_of_mem_metricGradient {f : E → ℝ} {x η : E} (hη : η ∈ metricGradient f x) :
    ‖η‖ = ‖fderiv ℝ f x‖ :=
  norm_eq_of_mem_metricGradientSet hη

/-- **Steepest ascent identity**: any `η ∈ metricGradient f x` satisfies
`fderiv ℝ f x η = ‖fderiv ℝ f x‖ ^ 2`. -/
theorem fderiv_apply_of_mem_metricGradient {f : E → ℝ} {x η : E} (hη : η ∈ metricGradient f x) :
    fderiv ℝ f x η = ‖fderiv ℝ f x‖ ^ 2 :=
  apply_eq_norm_sq_of_mem_metricGradientSet hη

/-- **Steepest descent identity**: for any `η ∈ metricGradient f x`, `-η` satisfies
`fderiv ℝ f x (-η) = -‖fderiv ℝ f x‖ ^ 2`. -/
theorem fderiv_apply_neg_of_mem_metricGradient {f : E → ℝ} {x η : E}
    (hη : η ∈ metricGradient f x) : fderiv ℝ f x (-η) = -‖fderiv ℝ f x‖ ^ 2 :=
  apply_neg_eq_neg_norm_sq_of_mem_metricGradientSet hη

/-- Any `η ∈ metricGradient f x` maximizes the directional derivative `fderiv ℝ f x` over the
closed ball of radius `‖fderiv ℝ f x‖`. -/
theorem fderiv_apply_le_of_mem_metricGradient {f : E → ℝ} {x η v : E}
    (hη : η ∈ metricGradient f x) (hv : ‖v‖ ≤ ‖fderiv ℝ f x‖) :
    fderiv ℝ f x v ≤ fderiv ℝ f x η :=
  apply_le_of_mem_metricGradientSet hη hv

/-- Any `η ∈ metricGradient f x` yields a steepest-descent vector `-η` minimizing
`fderiv ℝ f x` over the closed ball of radius `‖fderiv ℝ f x‖`. -/
theorem le_fderiv_apply_neg_of_mem_metricGradient {f : E → ℝ} {x η v : E}
    (hη : η ∈ metricGradient f x) (hv : ‖v‖ ≤ ‖fderiv ℝ f x‖) :
    fderiv ℝ f x (-η) ≤ fderiv ℝ f x v := by
  have hneg : ‖-v‖ ≤ ‖fderiv ℝ f x‖ := by simpa using hv
  have h := apply_le_of_mem_metricGradientSet hη hneg
  rw [map_neg] at h ⊢
  linarith

/-- For any function `f : E → ℝ` and point `x : E`, `metricGradient f x` is closed. -/
theorem isClosed_metricGradient (f : E → ℝ) (x : E) : IsClosed (metricGradient f x) :=
  isClosed_metricGradientSet (fderiv ℝ f x)

/-- For any function `f : E → ℝ` and point `x : E`, `metricGradient f x` is convex. -/
theorem convex_metricGradient (f : E → ℝ) (x : E) : Convex ℝ (metricGradient f x) :=
  convex_metricGradientSet (fderiv ℝ f x)

end FunctionSeminormed

section FunctionNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `f` is not Fréchet differentiable at `x`, `fderiv ℝ f x = 0`, so
`metricGradient f x = {0}`. -/
theorem metricGradient_eq_zero_of_not_differentiableAt {f : E → ℝ} {x : E}
    (h : ¬DifferentiableAt ℝ f x) : metricGradient f x = {0} := by
  rw [metricGradient_def, fderiv_zero_of_not_differentiableAt h, metricGradientSet_zero]

/-- If `HasFDerivAt f ℓ x`, then `metricGradient f x = metricGradientSet ℓ`. -/
theorem metricGradient_of_hasFDerivAt {f : E → ℝ} {ℓ : StrongDual ℝ E} {x : E}
    (hf : HasFDerivAt f ℓ x) : metricGradient f x = metricGradientSet ℓ := by
  rw [metricGradient_def, hf.fderiv]

/-- In a reflexive real normed space, `metricGradient f x` is nonempty at every point `x`. -/
theorem metricGradient_nonempty_of_reflexive
    (hrefl : Function.Surjective (inclusionInDoubleDual ℝ E)) (f : E → ℝ) (x : E) :
    (metricGradient f x).Nonempty :=
  metricGradientSet_nonempty_of_reflexive hrefl (fderiv ℝ f x)

/-- In a strictly convex real normed space, `metricGradient f x` is a subsingleton. -/
theorem subsingleton_metricGradient_of_strictConvex [StrictConvexSpace ℝ E] (f : E → ℝ) (x : E) :
    (metricGradient f x).Subsingleton :=
  subsingleton_metricGradientSet_of_strictConvex (fderiv ℝ f x)

/-- In a reflexive strictly convex real normed space, `metricGradient f x` contains a unique
element. -/
theorem existsUnique_mem_metricGradient
    (hrefl : Function.Surjective (inclusionInDoubleDual ℝ E)) [StrictConvexSpace ℝ E]
    (f : E → ℝ) (x : E) : ∃! η : E, η ∈ metricGradient f x :=
  existsUnique_mem_metricGradientSet hrefl (fderiv ℝ f x)

/-- Along any metric gradient vector `η ∈ metricGradient f x` at a differentiable point `x`, the
directional derivative of `f` equals `‖fderiv ℝ f x‖ ^ 2`. -/
theorem hasDerivAt_add_smul_of_mem_metricGradient {f : E → ℝ} {x η : E}
    (hf : DifferentiableAt ℝ f x) (hη : η ∈ metricGradient f x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • η)) (‖fderiv ℝ f x‖ ^ 2) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add x
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [fderiv_apply_of_mem_metricGradient hη] at hcomp
  exact hcomp

/-- Along `-η` for `η ∈ metricGradient f x` at a differentiable point `x`, the directional
derivative of `f` equals `-‖fderiv ℝ f x‖ ^ 2`. -/
theorem hasDerivAt_add_smul_neg_of_mem_metricGradient {f : E → ℝ} {x η : E}
    (hf : DifferentiableAt ℝ f x) (hη : η ∈ metricGradient f x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • (-η))) (-‖fderiv ℝ f x‖ ^ 2) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (-η)) (-η) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-η)).const_add x
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [fderiv_apply_neg_of_mem_metricGradient hη] at hcomp
  exact hcomp

/-- When `fderiv ℝ f x ≠ 0`, normalizing any `η ∈ metricGradient f x` by `‖η‖⁻¹` produces a unit
vector achieving the full operator norm `‖fderiv ℝ f x‖` as directional derivative. -/
theorem fderiv_apply_inv_norm_smul_of_mem_metricGradient {f : E → ℝ} {x η : E}
    (hf : fderiv ℝ f x ≠ 0) (hη : η ∈ metricGradient f x) :
    ‖‖η‖⁻¹ • η‖ = 1 ∧ fderiv ℝ f x (‖η‖⁻¹ • η) = ‖fderiv ℝ f x‖ := by
  have hnorm_pos : 0 < ‖fderiv ℝ f x‖ := by
    by_contra hle
    have hn0 : ‖fderiv ℝ f x‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    apply hf
    ext y
    have hy : ‖fderiv ℝ f x y‖ ≤ 0 := by simpa [hn0] using (fderiv ℝ f x).le_opNorm y
    exact norm_le_zero_iff.mp hy
  have hη_norm : ‖η‖ = ‖fderiv ℝ f x‖ := norm_eq_of_mem_metricGradient hη
  have hη_pos : 0 < ‖η‖ := hη_norm ▸ hnorm_pos
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hη_pos.le),
      inv_mul_cancel₀ hη_pos.ne']
  · rw [map_smul, smul_eq_mul, fderiv_apply_of_mem_metricGradient hη, hη_norm, sq,
      inv_mul_cancel_left₀ hnorm_pos.ne']

end FunctionNormed

end NormedSpace

namespace InnerProductSpace

section FunctionInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `HasFDerivAt f (toDualMap ℝ E g) x` in a real inner product space, then
`metricGradient f x = {g}`. -/
theorem metricGradient_eq_singleton_of_hasFDerivAt_toDualMap {f : E → ℝ} {g x : E}
    (hf : HasFDerivAt f (toDualMap ℝ E g) x) :
    NormedSpace.metricGradient f x = {g} := by
  rw [NormedSpace.metricGradient_of_hasFDerivAt hf, metricGradientSet_toDualMap]

end FunctionInnerProduct

section FunctionHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- In a real Hilbert space, `metricGradient f x` is always the singleton `{gradient f x}`. -/
theorem metricGradient_eq_singleton_gradient (f : E → ℝ) (x : E) :
    NormedSpace.metricGradient f x = {gradient f x} := by
  rw [NormedSpace.metricGradient_def, metricGradientSet_eq_singleton, ← toDual_gradient,
    (toDual ℝ E).symm_apply_apply]

/-- In a real Hilbert space, if `HasGradientAt f g x`, then `metricGradient f x = {g}`. -/
theorem metricGradient_eq_singleton_of_hasGradientAt {f : E → ℝ} {g x : E}
    (hf : HasGradientAt f g x) :
    NormedSpace.metricGradient f x = {g} := by
  rw [metricGradient_eq_singleton_gradient, hf.gradient]

end FunctionHilbert

end InnerProductSpace

/-! ### Non-vacuity and sharpness witnesses -/

namespace NormedSpace

section Witnesses

/-- Positive Euclidean witness on `EuclideanSpace ℝ (Fin 2)`: for `f x = x 0 + 2 * x 1` and
`g = (1, 2)`, `gradient f x = g`, `metricGradient f x = {g}`, and `fderiv ℝ f x g = 5`. -/
theorem metricGradient_euclideanFinTwo_witness (x : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ u 0 + 2 * u 1
    let g : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
    HasGradientAt f g x ∧ gradient f x = g ∧ metricGradient f x = {g} ∧
      fderiv ℝ f x g = 5 ∧ ‖fderiv ℝ f x‖ ^ 2 = 5 ∧ fderiv ℝ f x (-g) = -5 := by
  intro f g
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := InnerProductSpace.toDual ℝ _ g
  have hL_apply : ∀ u : EuclideanSpace ℝ (Fin 2), L u = f u := by
    intro u
    change ⟪g, u⟫_ℝ = u 0 + 2 * u 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [g, dotProduct, Fin.sum_univ_two]
    ring
  have hf_fderiv : HasFDerivAt f L x := by
    have heq : f = L := funext fun u ↦ (hL_apply u).symm
    rw [heq]
    exact L.hasFDerivAt
  have hgrad : HasGradientAt f g x :=
    hasGradientAt_iff_hasFDerivAt.mpr hf_fderiv
  have hmg : metricGradient f x = {g} :=
    InnerProductSpace.metricGradient_eq_singleton_of_hasGradientAt hgrad
  have hg_mem : g ∈ metricGradient f x := by simp [hmg]
  have hf_norm : ‖fderiv ℝ f x‖ ^ 2 = 5 := by
    rw [hf_fderiv.fderiv]
    change ‖InnerProductSpace.toDual ℝ _ g‖ ^ 2 = 5
    rw [(InnerProductSpace.toDual ℝ _).norm_map, EuclideanSpace.norm_sq_eq]
    simp [g, Fin.sum_univ_two]
    norm_num
  have hfg : fderiv ℝ f x g = 5 := by
    rw [fderiv_apply_of_mem_metricGradient hg_mem, hf_norm]
  have hfneg : fderiv ℝ f x (-g) = -5 := by
    rw [fderiv_apply_neg_of_mem_metricGradient hg_mem, hf_norm]
  exact ⟨hgrad, hgrad.gradient, hmg, hfg, hf_norm, hfneg⟩

/-- Sharpness of strict convexity: on `(Fin 2 → ℝ, ‖·‖_∞)`, the first coordinate projection `ℓ`
has `‖ℓ‖ = 1` and admits both `![1, 1]` and `![1, -1]` in `metricGradientSet ℓ`, so
`metricGradientSet ℓ` is not a subsingleton. -/
theorem not_subsingleton_metricGradientSet_pi_fin_two :
    ∃ ℓ : StrongDual ℝ (Fin 2 → ℝ),
      ‖ℓ‖ = 1 ∧ ![1, 1] ∈ metricGradientSet ℓ ∧ ![1, -1] ∈ metricGradientSet ℓ ∧
        ¬ (metricGradientSet ℓ).Subsingleton ∧
        ¬ (metricGradient (fun x : Fin 2 → ℝ ↦ x 0) 0).Subsingleton := by
  let ℓ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) 0
  have hnorm_le : ‖ℓ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound ℓ zero_le_one fun x ↦ ?_
    simpa [ℓ, one_mul] using norm_le_pi_norm x 0
  have hnorm_ge : 1 ≤ ‖ℓ‖ := by
    have hv : ‖(![1, 1] : Fin 2 → ℝ)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
    have h1 := ℓ.le_opNorm ![1, 1]
    have hval : ‖ℓ ![1, 1]‖ = 1 := by simp [ℓ]
    rw [hval] at h1
    nlinarith [norm_nonneg ℓ]
  have hnorm : ‖ℓ‖ = 1 := le_antisymm hnorm_le hnorm_ge
  have hv1 : ![1, 1] ∈ metricGradientSet ℓ := by
    rw [mem_metricGradientSet_iff_eq_norm_sq, hnorm]
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [ℓ]
  have hv2 : ![1, -1] ∈ metricGradientSet ℓ := by
    rw [mem_metricGradientSet_iff_eq_norm_sq, hnorm]
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [ℓ]
  have hnsub : ¬ (metricGradientSet ℓ).Subsingleton := by
    intro hsub
    have heq := hsub hv1 hv2
    have h1 := congrArg (fun v : Fin 2 → ℝ ↦ v 1) heq
    norm_num at h1
  have hf_eq : metricGradient (fun x : Fin 2 → ℝ ↦ x 0) 0 = metricGradientSet ℓ := by
    exact metricGradient_of_hasFDerivAt ℓ.hasFDerivAt
  refine ⟨ℓ, hnorm, hv1, hv2, hnsub, ?_⟩
  rwa [hf_eq]

/-- Sharpness of reflexivity on a complete Banach space: on `lp (fun _ : ℕ ↦ ℝ) 1`, the
functional `x ↦ ∑' n, ((n + 1 : ℝ) / (n + 2)) * x n` has unit norm and empty metric gradient
set. -/
theorem metricGradientSet_lp_one_eq_empty :
    ∃ ℓ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
      ‖ℓ‖ = 1 ∧ metricGradientSet ℓ = ∅ ∧
        metricGradient (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ ℓ x) 0 = ∅ := by
  let aFun : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) / (n + 2)
  have ha_mem : Memℓp aFun ⊤ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (by dsimp [aFun]; positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  let a : lp (fun _ : ℕ ↦ ℝ) ⊤ := ⟨aFun, ha_mem⟩
  let ℓ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.dualEquiv ℝ ℕ ⊤ 1 (by norm_num) a
  have hsingle_raw (n : ℕ) : ℓ (lp.single 1 n (1 : ℝ)) = aFun n := by
    simp [ℓ, a]
  have hsingle (n : ℕ) : ‖ℓ (lp.single 1 n (1 : ℝ))‖ = (n + 1 : ℝ) / (n + 2) := by
    rw [hsingle_raw n, Real.norm_of_nonneg (by dsimp [aFun]; positivity)]
  have hnorm : ‖ℓ‖ = 1 := by
    rw [ContinuousLinearMap.norm_eq_ciSup_norm_lp_single]
    simp_rw [hsingle]
    have hbd : BddAbove (range fun n : ℕ ↦ (n + 1 : ℝ) / (n + 2)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    refine le_antisymm (ciSup_le fun n ↦ div_le_one_of_le₀ (by linarith) (by positivity)) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have hleN : (N + 1 : ℝ) / (N + 2) ≤ ⨆ n : ℕ, (n + 1 : ℝ) / (n + 2) := le_ciSup hbd N
    have hN1 : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have heqN : (N + 1 : ℝ) / (N + 2) = 1 - 1 / ((N : ℝ) + 2) := by
      field_simp
      ring
    linarith
  have hemp : metricGradientSet ℓ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro η hη
    rw [mem_metricGradientSet_iff_eq_norm_sq, hnorm, one_pow] at hη
    rcases hη with ⟨hη_norm, hη_apply⟩
    have hsum_norm : Summable fun n : ℕ ↦ ‖η n‖ := (lp.hasSum_norm_one η).summable
    have hsum_apply : HasSum (fun n : ℕ ↦ aFun n * η n) (ℓ η) := by
      have h0 := ContinuousLinearMap.hasSum_smul_lp_single (𝕜 := ℝ) (ι := ℕ) (q := 1)
        (by norm_num) ℓ η
      refine h0.congr_fun fun n ↦ ?_
      simp only [hsingle_raw n, smul_eq_mul, mul_comm]
    have hterm_le (n : ℕ) : aFun n * η n ≤ ‖η n‖ := by
      have ha0 : 0 ≤ aFun n := by dsimp [aFun]; positivity
      have ha1 : aFun n ≤ 1 := by
        dsimp [aFun]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      calc
        aFun n * η n ≤ aFun n * ‖η n‖ :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using le_abs_self (η n)) ha0
        _ ≤ 1 * ‖η n‖ := mul_le_mul_of_nonneg_right ha1 (norm_nonneg (η n))
        _ = ‖η n‖ := one_mul _
    by_cases hzero : ∀ n : ℕ, η n = 0
    · have hη0 : η = 0 := by ext n; exact hzero n
      rw [hη0, map_zero] at hη_apply
      norm_num at hη_apply
    · push Not at hzero
      obtain ⟨k, hk⟩ := hzero
      have hterm_lt : aFun k * η k < ‖η k‖ := by
        have ha0 : 0 ≤ aFun k := by dsimp [aFun]; positivity
        have ha_lt : aFun k < 1 := by
          dsimp [aFun]
          rw [div_lt_one (by positivity)]
          linarith
        have hnk_pos : 0 < ‖η k‖ := norm_pos_iff.mpr hk
        calc
          aFun k * η k ≤ aFun k * ‖η k‖ :=
            mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using le_abs_self (η k)) ha0
          _ < 1 * ‖η k‖ := mul_lt_mul_of_pos_right ha_lt hnk_pos
          _ = ‖η k‖ := one_mul _
      have htsum_lt := hsum_apply.summable.tsum_lt_tsum hterm_le hterm_lt hsum_norm
      rw [hsum_apply.tsum_eq, (lp.hasSum_norm_one η).tsum_eq, hη_apply] at htsum_lt
      linarith
  have hf_eq : metricGradient (fun x : lp (fun _ : ℕ ↦ ℝ) 1 ↦ ℓ x) 0 = ∅ := by
    rw [metricGradient_of_hasFDerivAt ℓ.hasFDerivAt, hemp]
  exact ⟨ℓ, hnorm, hemp, hf_eq⟩

/-- Corollary of `metricGradientSet_lp_one_eq_empty`: `lp (fun _ : ℕ ↦ ℝ) 1` is not reflexive. -/
theorem not_surjective_inclusionInDoubleDual_lp_one :
    ¬ Function.Surjective (inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  intro hrefl
  obtain ⟨ℓ, _, hemp, _⟩ := metricGradientSet_lp_one_eq_empty
  obtain ⟨η, hη⟩ := metricGradientSet_nonempty_of_reflexive hrefl ℓ
  rw [hemp] at hη
  exact hη

/-- Sharpness of the nonemptiness hypothesis in `metricGradientSet_smul_nonneg`: on
`lp (fun _ : ℕ ↦ ℝ) 1`, the functional `ℓ` from `metricGradientSet_lp_one_eq_empty` satisfies
`metricGradientSet ((0 : ℝ) • ℓ) = {0}` whereas `(0 : ℝ) • metricGradientSet ℓ = ∅`. -/
theorem not_metricGradientSet_zero_smul_eq_lp_one :
    ∃ ℓ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1),
      metricGradientSet ((0 : ℝ) • ℓ) ≠ (0 : ℝ) • metricGradientSet ℓ := by
  obtain ⟨ℓ, _, hemp, _⟩ := metricGradientSet_lp_one_eq_empty
  refine ⟨ℓ, ?_⟩
  rw [zero_smul, metricGradientSet_zero, hemp, smul_set_empty]
  exact (Set.singleton_nonempty 0).ne_empty

/-- Sharpness of completeness in Hilbert/inner-product spaces: on the incomplete finitely
supported subspace `c₀₀` of `lp (fun _ : ℕ ↦ ℝ) 2`, there exists a nonzero continuous linear
functional whose metric gradient set is empty. -/
theorem metricGradientSet_c00_eq_empty :
    let V0 : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      Submodule.span ℝ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℝ))
    ∃ ℓ : StrongDual ℝ V0, ‖ℓ‖ ≠ 0 ∧ metricGradientSet ℓ = ∅ := by
  intro V0
  let yFun : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hy_mem : Memℓp yFun 2 := by
    refine Memℓp.of_norm_le_geometric (r := (1 / 2 : ℝ)) (C := 1 / 2)
      (by positivity) (by norm_num) (fun n ↦ ?_) (by norm_num)
    dsimp only [yFun]
    rw [Real.norm_of_nonneg (by positivity), pow_succ']
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨yFun, hy_mem⟩
  let ℓ : StrongDual ℝ V0 :=
    (InnerProductSpace.toDualMap ℝ (lp (fun _ : ℕ ↦ ℝ) 2) y).comp V0.subtypeL
  have hy_ne : y ≠ 0 := by
    intro h0
    have hy0 : y 0 = 0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h0
    simp [y, yFun] at hy0
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hnorm_le : ‖ℓ‖ ≤ ‖y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound ℓ (norm_nonneg y) fun v ↦ ?_
    change ‖⟪y, (v : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ‖ ≤ ‖y‖ * ‖v‖
    simpa using abs_real_inner_le_norm y (v : lp (fun _ : ℕ ↦ ℝ) 2)
  have hnorm_ge : ‖y‖ ≤ ‖ℓ‖ := by
    have hhas : HasSum (fun n : ℕ ↦ ‖y n‖ ^ 2) (‖y‖ ^ 2) := by
      have hi := lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : ℕ ↦ ℝ) y y
      simpa [real_inner_self_eq_norm_sq, sq] using hi
    have hsum_le (N : ℕ) :
        ∑ n ∈ Finset.range N, (y n) ^ 2 ≤ ‖ℓ‖ * Real.sqrt (∑ n ∈ Finset.range N, (y n) ^ 2) := by
      let sVec : lp (fun _ : ℕ ↦ ℝ) 2 :=
        ∑ n ∈ Finset.range N, y n • lp.single 2 n (1 : ℝ)
      have hs_mem : sVec ∈ V0 := by
        refine Submodule.sum_mem V0 fun n _ ↦ ?_
        exact Submodule.smul_mem V0 (y n) (Submodule.subset_span ⟨n, rfl⟩)
      let v : V0 := ⟨sVec, hs_mem⟩
      have hv_norm_sq : ‖v‖ ^ 2 = ∑ n ∈ Finset.range N, (y n) ^ 2 := by
        have hs_eq : sVec = ∑ n ∈ Finset.range N, lp.single 2 n (y n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          ext k
          by_cases hk : k = n <;> simp [hk]
        change ‖sVec‖ ^ 2 = _
        rw [hs_eq, lp.norm_sum_single_sq]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
      have hv_norm : ‖v‖ = Real.sqrt (∑ n ∈ Finset.range N, (y n) ^ 2) := by
        rw [← hv_norm_sq, Real.sqrt_sq (norm_nonneg v)]
      have hℓv : ℓ v = ∑ n ∈ Finset.range N, (y n) ^ 2 := by
        change ⟪y, sVec⟫_ℝ = _
        simp only [sVec, inner_sum, real_inner_smul_right, lp.inner_single_right]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp [sq]
      have hbound := ℓ.le_opNorm v
      rw [hℓv, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hv_norm] at hbound
      exact hbound
    have hsq_le (N : ℕ) : ∑ n ∈ Finset.range N, (y n) ^ 2 ≤ ‖ℓ‖ ^ 2 := by
      have hnonneg : 0 ≤ ∑ n ∈ Finset.range N, (y n) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases eq_or_lt_of_le hnonneg with h0 | hpos
      · rw [← h0]; exact sq_nonneg _
      · have hsqrt_pos : 0 < Real.sqrt (∑ n ∈ Finset.range N, (y n) ^ 2) :=
          Real.sqrt_pos.mpr hpos
        have h1 : Real.sqrt (∑ n ∈ Finset.range N, (y n) ^ 2) *
            Real.sqrt (∑ n ∈ Finset.range N, (y n) ^ 2) ≤
            ‖ℓ‖ * Real.sqrt (∑ n ∈ Finset.range N, (y n) ^ 2) := by
          simpa [Real.mul_self_sqrt hnonneg] using hsum_le N
        have h2 : Real.sqrt (∑ n ∈ Finset.range N, (y n) ^ 2) ≤ ‖ℓ‖ :=
          le_of_mul_le_mul_right h1 hsqrt_pos
        calc
          ∑ n ∈ Finset.range N, (y n) ^ 2 =
              (Real.sqrt (∑ n ∈ Finset.range N, (y n) ^ 2)) ^ 2 := (Real.sq_sqrt hnonneg).symm
          _ ≤ ‖ℓ‖ ^ 2 := pow_le_pow_left₀ hsqrt_pos.le h2 2
    have hy_sq_le : ‖y‖ ^ 2 ≤ ‖ℓ‖ ^ 2 := by
      have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (y n) ^ 2) atTop (𝓝 (‖y‖ ^ 2)) := by
        simpa [Real.norm_eq_abs, sq_abs] using hhas.tendsto_sum_nat
      exact le_of_tendsto htend (Eventually.of_forall hsq_le)
    nlinarith [norm_nonneg y, norm_nonneg ℓ]
  have hnorm : ‖ℓ‖ = ‖y‖ := le_antisymm hnorm_le hnorm_ge
  have hnorm_ne : ‖ℓ‖ ≠ 0 := by rw [hnorm]; exact hy_pos.ne'
  have hemp : metricGradientSet ℓ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro η hη
    rw [mem_metricGradientSet_iff_eq_norm_sq, hnorm] at hη
    have hsq : ‖(η : lp (fun _ : ℕ ↦ ℝ) 2) - y‖ ^ 2 ≤ 0 := by
      have h1 : ‖(η : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ ‖y‖ := hη.1
      have h2 : ⟪y, (η : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = ‖y‖ ^ 2 := hη.2
      rw [norm_sub_sq_real, real_inner_comm, h2]
      have hnsq : ‖(η : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        nlinarith [norm_nonneg (η : lp (fun _ : ℕ ↦ ℝ) 2), norm_nonneg y]
      linarith
    have hzero : ‖(η : lp (fun _ : ℕ ↦ ℝ) 2) - y‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    have heq : (η : lp (fun _ : ℕ ↦ ℝ) 2) = y :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp η.property
    let k : ℕ := c.support.sup id + 1
    have hk_not : k ∉ c.support := by
      intro hk_mem
      have hle := Finset.le_sup (f := id) hk_mem
      dsimp [k, id] at hle
      omega
    have hc_val : (η : lp (fun _ : ℕ ↦ ℝ) 2) k = 0 := by
      rw [← hc]
      simp only [Finsupp.sum]
      change (∑ i ∈ c.support, c i • lp.single 2 i (1 : ℝ)) k = 0
      rw [FunLike.coe_sum]
      simp only [Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : k ≠ i := fun h ↦ hk_not (h ▸ hi)
      simp [lp.single_apply, hne]
    rw [heq] at hc_val
    have hyk : y k ≠ 0 := by dsimp [y, yFun]; positivity
    exact hyk hc_val
  exact ⟨ℓ, hnorm_ne, hemp⟩

end Witnesses

end NormedSpace
