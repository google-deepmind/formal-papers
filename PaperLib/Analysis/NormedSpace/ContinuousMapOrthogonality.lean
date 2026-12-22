module

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import PaperLib.Analysis.PolyhedralBanach.ExtremeContraction
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Directional Birkhoff--James Half-Spaces, `C(U, X)` Norm Attainment, and Sphere Restriction

This module develops directional Birkhoff--James half-spaces (`NormedSpace.birkhoffPlus` and
`NormedSpace.birkhoffMinus`) together with their convex strict-increase and inner-product
characterizations, establishes the compactness and nonemptiness API for the norm-attainment set
`ContinuousMap.normAttainmentSet` of continuous functions on compact spaces, and defines the
norm-preserving unit-sphere restriction bridge `ContinuousLinearMap.restrictSphere` connecting
bounded linear operators to `C(S_X, Y)`.

## Main declarations

* `NormedSpace.birkhoffPlus`, `NormedSpace.birkhoffMinus`: forward and backward directional
  Birkhoff--James half-spaces, with `birkhoffPlus_inter_birkhoffMinus`,
  `mem_birkhoffPlus_or_mem_birkhoffMinus`, convex strict-increase lemmas
  (`norm_lt_of_exists_neg_norm_lt`, `norm_lt_of_exists_pos_norm_lt`,
  `norm_add_smul_lt_of_norm_le`), and scalar/inner-product characterizations
  (`Real.mem_birkhoffPlus_iff`, `Real.mem_birkhoffMinus_iff`,
  `InnerProductSpace.mem_birkhoffPlus_iff`, `InnerProductSpace.mem_birkhoffMinus_iff`).
* `ContinuousMap.normAttainmentSet`: the set of points `u : U` attaining `‖f u‖ = ‖f‖` on a
  compact space `U`, with closedness, compactness, and nonemptiness (`normAttainmentSet_nonempty`,
  `normAttainmentSet_nonempty_of_ne_zero`).
* `ContinuousLinearMap.restrictSphere`, `ContinuousLinearMap.norm_restrictSphere`,
  `ContinuousLinearMap.mem_normAttainmentSet_restrictSphere_iff`,
  `ContinuousLinearMap.image_val_normAttainmentSet_restrictSphere`,
  `ContinuousLinearMap.isBirkhoffOrthogonal_iff_restrictSphere`: unit-sphere restriction bridge to
  `C(S_X, Y)` and `ContinuousLinearMap.normAttainmentSet`.
* `ContinuousMap.halfSpaces_witness_real`,
  `ContinuousLinearMap.isBirkhoffOrthogonal_zero_fin0_and_normAttainmentSet_eq_empty`:
  concrete `ℝ` half-space asymmetry witness and `Fin 0 → ℝ` empty unit-sphere witness.

## References

* Saikat Roy, Tanusri Senapati, Debmalya Sain, *Orthogonality of bilinear forms and application
  to matrices*, arXiv:2407.13713 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

/-! ### Section 1: Directional Birkhoff--James half-spaces -/

namespace NormedSpace

section HalfSpacesBasic

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]

/-- The **forward Birkhoff--James half-space** at `x` in a real seminormed module `E`, consisting
of all `y : E` with `‖x‖ ≤ ‖x + t • y‖` for every `t ≥ 0`. -/
@[expose] def birkhoffPlus (x : E) : Set E :=
  {y : E | ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ ‖x + t • y‖}

/-- The **backward Birkhoff--James half-space** at `x` in a real seminormed module `E`, consisting
of all `y : E` with `‖x‖ ≤ ‖x + t • y‖` for every `t ≤ 0`. -/
@[expose] def birkhoffMinus (x : E) : Set E :=
  {y : E | ∀ t : ℝ, t ≤ 0 → ‖x‖ ≤ ‖x + t • y‖}

/-- Definitional characterization of `NormedSpace.birkhoffPlus`. -/
theorem birkhoffPlus_def (x : E) :
    birkhoffPlus x = {y : E | ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ ‖x + t • y‖} :=
  rfl

/-- Definitional characterization of `NormedSpace.birkhoffMinus`. -/
theorem birkhoffMinus_def (x : E) :
    birkhoffMinus x = {y : E | ∀ t : ℝ, t ≤ 0 → ‖x‖ ≤ ‖x + t • y‖} :=
  rfl

@[simp, grind =]
theorem mem_birkhoffPlus_iff {x y : E} :
    y ∈ birkhoffPlus x ↔ ∀ t : ℝ, 0 ≤ t → ‖x‖ ≤ ‖x + t • y‖ :=
  Iff.rfl

@[simp, grind =]
theorem mem_birkhoffMinus_iff {x y : E} :
    y ∈ birkhoffMinus x ↔ ∀ t : ℝ, t ≤ 0 → ‖x‖ ≤ ‖x + t • y‖ :=
  Iff.rfl

/-- The intersection `birkhoffPlus x ∩ birkhoffMinus x` coincides with the set of vectors `y`
satisfying `IsBirkhoffOrthogonal ℝ x y`. -/
theorem birkhoffPlus_inter_birkhoffMinus (x : E) :
    birkhoffPlus x ∩ birkhoffMinus x = {y : E | IsBirkhoffOrthogonal ℝ x y} := by
  ext y
  simp only [Set.mem_inter_iff, mem_birkhoffPlus_iff, mem_birkhoffMinus_iff, Set.mem_ofPred_eq,
    isBirkhoffOrthogonal_def]
  exact ⟨fun ⟨h1, h2⟩ c ↦ (le_total 0 c).elim (h1 c) (h2 c),
    fun h ↦ ⟨fun t _ ↦ h t, fun t _ ↦ h t⟩⟩

/-- A vector `y` is Birkhoff--James orthogonal to `x` over `ℝ` if and only if `y` belongs to both
`birkhoffPlus x` and `birkhoffMinus x`. -/
theorem isBirkhoffOrthogonal_iff_mem_birkhoffPlus_and_mem_birkhoffMinus {x y : E} :
    IsBirkhoffOrthogonal ℝ x y ↔ y ∈ birkhoffPlus x ∧ y ∈ birkhoffMinus x := by
  have hmem : y ∈ birkhoffPlus x ∩ birkhoffMinus x ↔ y ∈ {z : E | IsBirkhoffOrthogonal ℝ x z} := by
    rw [birkhoffPlus_inter_birkhoffMinus]
  simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq] using hmem.symm

/-- Zero belongs to `birkhoffPlus x` for every `x`. -/
theorem zero_mem_birkhoffPlus (x : E) : (0 : E) ∈ birkhoffPlus x := by
  simp

/-- Zero belongs to `birkhoffMinus x` for every `x`. -/
theorem zero_mem_birkhoffMinus (x : E) : (0 : E) ∈ birkhoffMinus x := by
  simp

/-- At `x = 0`, `birkhoffPlus 0` equals `Set.univ`. -/
theorem birkhoffPlus_zero : birkhoffPlus (0 : E) = Set.univ := by
  ext y
  simp

/-- At `x = 0`, `birkhoffMinus 0` equals `Set.univ`. -/
theorem birkhoffMinus_zero : birkhoffMinus (0 : E) = Set.univ := by
  ext y
  simp

/-- Negating `y` swaps `birkhoffPlus x` and `birkhoffMinus x`. -/
theorem neg_mem_birkhoffPlus_iff {x y : E} : -y ∈ birkhoffPlus x ↔ y ∈ birkhoffMinus x := by
  simp only [mem_birkhoffPlus_iff, mem_birkhoffMinus_iff]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa [smul_neg, ← neg_smul] using h (-t) (neg_nonneg.mpr ht)
  · simpa [smul_neg, ← neg_smul] using h (-t) (neg_nonpos.mpr ht)

/-- Negating `y` swaps `birkhoffMinus x` and `birkhoffPlus x`. -/
theorem neg_mem_birkhoffMinus_iff {x y : E} : -y ∈ birkhoffMinus x ↔ y ∈ birkhoffPlus x := by
  simpa using (neg_mem_birkhoffPlus_iff (x := x) (y := -y)).symm

/-- Negating the anchor vector `x` swaps `birkhoffPlus` into `birkhoffMinus`. -/
theorem mem_birkhoffPlus_neg_iff {x y : E} : y ∈ birkhoffPlus (-x) ↔ y ∈ birkhoffMinus x := by
  simp only [mem_birkhoffPlus_iff, mem_birkhoffMinus_iff, norm_neg]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · have h' := h (-t) (neg_nonneg.mpr ht)
    rwa [show -x + (-t) • y = -(x + t • y) by rw [neg_smul, ← neg_add], norm_neg] at h'
  · have h' := h (-t) (neg_nonpos.mpr ht)
    rwa [show -x + t • y = -(x + (-t) • y) by rw [neg_smul, neg_add, neg_neg], norm_neg]

/-- Negating the anchor vector `x` swaps `birkhoffMinus` into `birkhoffPlus`. -/
theorem mem_birkhoffMinus_neg_iff {x y : E} : y ∈ birkhoffMinus (-x) ↔ y ∈ birkhoffPlus x := by
  simpa using (mem_birkhoffPlus_neg_iff (x := -x) (y := y)).symm

/-- Joint negation of both `x` and `y` preserves `birkhoffPlus`. -/
theorem neg_mem_birkhoffPlus_neg_iff {x y : E} : -y ∈ birkhoffPlus (-x) ↔ y ∈ birkhoffPlus x := by
  rw [mem_birkhoffPlus_neg_iff, neg_mem_birkhoffMinus_iff]

/-- Joint negation of both `x` and `y` preserves `birkhoffMinus`. -/
theorem neg_mem_birkhoffMinus_neg_iff {x y : E} :
    -y ∈ birkhoffMinus (-x) ↔ y ∈ birkhoffMinus x := by
  rw [mem_birkhoffMinus_neg_iff, neg_mem_birkhoffPlus_iff]

end HalfSpacesBasic

section HalfSpacesNormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- By convexity of `t ↦ ‖x + t • y‖`, if `‖x + μ • y‖ < ‖x‖` for some `μ < 0`, then
`‖x‖ < ‖x + t • y‖` strictly for every `t > 0`. -/
theorem norm_lt_of_exists_neg_norm_lt {x y : E}
    (hneg : ∃ μ < (0 : ℝ), ‖x + μ • y‖ < ‖x‖) {t : ℝ} (ht : 0 < t) :
    ‖x‖ < ‖x + t • y‖ := by
  obtain ⟨μ, hμ, hlt⟩ := hneg
  have hden : 0 < t - μ := sub_pos.mpr (hμ.trans ht)
  let a : ℝ := t / (t - μ)
  let b : ℝ := -μ / (t - μ)
  have ha : 0 < a := div_pos ht hden
  have hb : 0 < b := div_pos (neg_pos.mpr hμ) hden
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hx_eq : x = a • (x + μ • y) + b • (x + t • y) := by
    have hcoeff : a * μ + b * t = 0 := by
      dsimp [a, b]
      field_simp [hden.ne']
      ring
    calc
      x = (a + b) • x + (a * μ + b * t) • y := by rw [hab, one_smul, hcoeff, zero_smul, add_zero]
      _ = a • (x + μ • y) + b • (x + t • y) := by
        rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]
        abel
  have htri : ‖x‖ ≤ a * ‖x + μ • y‖ + b * ‖x + t • y‖ := by
    calc
      ‖x‖ = ‖a • (x + μ • y) + b • (x + t • y)‖ := congrArg norm hx_eq
      _ ≤ ‖a • (x + μ • y)‖ + ‖b • (x + t • y)‖ := norm_add_le _ _
      _ = a * ‖x + μ • y‖ + b * ‖x + t • y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  by_contra hle
  push Not at hle
  have h1 : a * ‖x + μ • y‖ < a * ‖x‖ := mul_lt_mul_of_pos_left hlt ha
  have h2 : b * ‖x + t • y‖ ≤ b * ‖x‖ := mul_le_mul_of_nonneg_left hle hb.le
  linarith [show a * ‖x‖ + b * ‖x‖ = ‖x‖ by rw [← add_mul, hab, one_mul]]

/-- Every vector `y` in a real seminormed space belongs to at least one of the two directional
Birkhoff--James half-spaces `birkhoffPlus x` or `birkhoffMinus x`. -/
theorem mem_birkhoffPlus_or_mem_birkhoffMinus (x y : E) :
    y ∈ birkhoffPlus x ∨ y ∈ birkhoffMinus x := by
  by_contra h
  rw [not_or, mem_birkhoffPlus_iff, mem_birkhoffMinus_iff] at h
  push Not at h
  obtain ⟨⟨t, ht0, hlt⟩, ⟨μ, hμ0, hμlt⟩⟩ := h
  have ht : 0 < t := lt_of_le_of_ne ht0 (fun h0 ↦ by
    rw [← h0, zero_smul, add_zero] at hlt
    exact hlt.false)
  have hμ : μ < 0 := lt_of_le_of_ne hμ0 (fun h0 ↦ by
    rw [h0, zero_smul, add_zero] at hμlt
    exact hμlt.false)
  exact not_lt_of_gt (norm_lt_of_exists_neg_norm_lt ⟨μ, hμ, hμlt⟩ ht) hlt

/-- By convexity of `t ↦ ‖x + t • y‖`, if `‖x + μ • y‖ < ‖x‖` for some `μ > 0`, then
`‖x‖ < ‖x + t • y‖` strictly for every `t < 0`. -/
theorem norm_lt_of_exists_pos_norm_lt {x y : E}
    (hpos : ∃ μ > (0 : ℝ), ‖x + μ • y‖ < ‖x‖) {t : ℝ} (ht : t < 0) :
    ‖x‖ < ‖x + t • y‖ := by
  obtain ⟨μ, hμ, hlt⟩ := hpos
  have hneg : ∃ ν < (0 : ℝ), ‖x + ν • (-y)‖ < ‖x‖ :=
    ⟨-μ, neg_lt_zero.mpr hμ, by simpa [smul_neg, ← neg_smul] using hlt⟩
  simpa [smul_neg, ← neg_smul] using norm_lt_of_exists_neg_norm_lt hneg (neg_pos.mpr ht)

/-- Segment strict-drop interpolation: if `‖x‖ ≤ M` and `‖x + μ • y‖ < M` for some `μ > 0`, then
`‖x + t • y‖ < M` for every `0 < t ≤ μ`. -/
theorem norm_add_smul_lt_of_norm_le {x y : E} {M μ t : ℝ} (hx : ‖x‖ ≤ M) (hμ : 0 < μ)
    (hlt : ‖x + μ • y‖ < M) (ht0 : 0 < t) (htμ : t ≤ μ) : ‖x + t • y‖ < M := by
  let θ : ℝ := t / μ
  have hθ0 : 0 < θ := div_pos ht0 hμ
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hμ).mpr htμ)
  have hcomb : x + t • y = (1 - θ) • x + θ • (x + μ • y) := by
    dsimp [θ]
    rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ hμ.ne']
    abel
  have htri : ‖x + t • y‖ ≤ (1 - θ) * ‖x‖ + θ * ‖x + μ • y‖ := by
    calc
      ‖x + t • y‖ = ‖(1 - θ) • x + θ • (x + μ • y)‖ := congrArg norm hcomb
      _ ≤ ‖(1 - θ) • x‖ + ‖θ • (x + μ • y)‖ := norm_add_le _ _
      _ = (1 - θ) * ‖x‖ + θ * ‖x + μ • y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ1, Real.norm_of_nonneg hθ0.le]
  have h1 : (1 - θ) * ‖x‖ ≤ (1 - θ) * M := mul_le_mul_of_nonneg_left hx hθ1
  have h2 : θ * ‖x + μ • y‖ < θ * M := mul_lt_mul_of_pos_left hlt hθ0
  linarith

end HalfSpacesNormed

end NormedSpace

namespace Real

/-- Scalar characterization of `NormedSpace.birkhoffPlus` on `ℝ`. -/
theorem mem_birkhoffPlus_iff {x y : ℝ} :
    y ∈ NormedSpace.birkhoffPlus x ↔ x = 0 ∨ 0 ≤ x * y := by
  rw [NormedSpace.mem_birkhoffPlus_iff]
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr (not_lt.mp fun hxy ↦ ?_)
      have hy : y ≠ 0 := fun hy0 ↦ by simp [hy0] at hxy
      have ht_pos : 0 < -x / y := by
        rw [neg_div, neg_pos, div_neg_iff]
        exact mul_neg_iff.mp hxy
      have hle := h (-x / y) ht_pos.le
      have hzero : x + (-x / y) * y = 0 := by
        rw [div_mul_cancel₀ _ hy, add_neg_cancel]
      simp only [smul_eq_mul, hzero, norm_zero, norm_le_zero_iff] at hle
      exact hx hle
  · rintro (rfl | hxy) t ht
    · simp only [zero_add, norm_zero, norm_nonneg]
    · have hsq : ‖x‖ ^ 2 ≤ ‖x + t • y‖ ^ 2 := by
        simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
        nlinarith [sq_nonneg (t * y), mul_nonneg ht hxy]
      nlinarith [norm_nonneg x, norm_nonneg (x + t • y)]

/-- Scalar characterization of `NormedSpace.birkhoffMinus` on `ℝ`. -/
theorem mem_birkhoffMinus_iff {x y : ℝ} :
    y ∈ NormedSpace.birkhoffMinus x ↔ x = 0 ∨ x * y ≤ 0 := by
  rw [← NormedSpace.neg_mem_birkhoffPlus_iff, Real.mem_birkhoffPlus_iff, mul_neg, neg_nonneg]

end Real

namespace InnerProductSpace

/-- In a real inner product space, `y ∈ NormedSpace.birkhoffPlus x` if and only if
`0 ≤ ⟪x, y⟫_ℝ`. -/
theorem mem_birkhoffPlus_iff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} : y ∈ NormedSpace.birkhoffPlus x ↔ 0 ≤ ⟪x, y⟫_ℝ := by
  rw [NormedSpace.mem_birkhoffPlus_iff]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hy0 : ‖y‖ ≠ 0 := fun hy ↦ by
      have hcs := abs_real_inner_le_norm x y
      rw [hy, mul_zero, abs_nonpos_iff] at hcs
      linarith
    have hy2_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero hy0
    let t : ℝ := -⟪x, y⟫_ℝ / ‖y‖ ^ 2
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hlt) hy2_pos
    have hle := h t ht_pos.le
    have hsq_le : ‖x‖ ^ 2 ≤ ‖x + t • y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hle 2
    have hsq_eq : ‖x + t • y‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 / ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
      dsimp [t]
      field_simp [hy2_pos.ne']
      ring
    have hneg_term : 0 < ⟪x, y⟫_ℝ ^ 2 / ‖y‖ ^ 2 := div_pos (sq_pos_of_ne_zero hlt.ne) hy2_pos
    linarith
  · intro hxy t ht
    have hsq : ‖x‖ ^ 2 ≤ ‖x + t • y‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht, mul_pow]
      nlinarith [mul_nonneg ht hxy, sq_nonneg (t * ‖y‖)]
    nlinarith [norm_nonneg x, norm_nonneg (x + t • y)]

/-- In a real inner product space, `y ∈ NormedSpace.birkhoffMinus x` if and only if
`⟪x, y⟫_ℝ ≤ 0`. -/
theorem mem_birkhoffMinus_iff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} : y ∈ NormedSpace.birkhoffMinus x ↔ ⟪x, y⟫_ℝ ≤ 0 := by
  rw [← NormedSpace.neg_mem_birkhoffPlus_iff, InnerProductSpace.mem_birkhoffPlus_iff,
    inner_neg_right, neg_nonneg]

end InnerProductSpace

/-! ### Section 2: Norm-attainment sets of continuous maps on compact spaces -/

namespace ContinuousMap

section CompactNormAttainment

variable {U X : Type*} [TopologicalSpace U] [CompactSpace U] [SeminormedAddCommGroup X]

/-- The **norm-attainment set** of a continuous function `f : C(U, X)` on a compact space `U`,
consisting of all points `u : U` where `‖f u‖ = ‖f‖`. -/
@[expose] def normAttainmentSet (f : C(U, X)) : Set U :=
  {u : U | ‖f u‖ = ‖f‖}

/-- Definitional characterization of `ContinuousMap.normAttainmentSet`. -/
theorem normAttainmentSet_def (f : C(U, X)) :
    f.normAttainmentSet = {u : U | ‖f u‖ = ‖f‖} :=
  rfl

@[simp, grind =]
theorem mem_normAttainmentSet_iff (f : C(U, X)) {u : U} :
    u ∈ f.normAttainmentSet ↔ ‖f u‖ = ‖f‖ :=
  Iff.rfl

/-- Negating a continuous function leaves its norm-attainment set unchanged. -/
theorem normAttainmentSet_neg (f : C(U, X)) : (-f).normAttainmentSet = f.normAttainmentSet := by
  ext u
  simp

/-- The norm-attainment set of `f : C(U, X)` is closed in `U`. -/
theorem isClosed_normAttainmentSet (f : C(U, X)) : IsClosed f.normAttainmentSet := by
  have hpre : f.normAttainmentSet = (fun u : U ↦ ‖f u‖) ⁻¹' {‖f‖} := by
    ext u
    simp
  rw [hpre]
  exact isClosed_singleton.preimage f.continuous.norm

/-- The norm-attainment set of `f : C(U, X)` is compact. -/
theorem isCompact_normAttainmentSet (f : C(U, X)) : IsCompact f.normAttainmentSet :=
  f.isClosed_normAttainmentSet.isCompact

/-- On a nonempty compact space `U`, every continuous function `f : C(U, X)` attains its norm. -/
theorem normAttainmentSet_nonempty [Nonempty U] (f : C(U, X)) :
    f.normAttainmentSet.Nonempty := by
  obtain ⟨u, _, hu_max⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set U)).exists_isMaxOn Set.univ_nonempty
      f.continuous.norm.continuousOn
  refine ⟨u, (mem_normAttainmentSet_iff f).mpr (le_antisymm (f.norm_coe_le_norm u) ?_)⟩
  exact (norm_le_of_nonempty f).mpr fun v ↦ hu_max (Set.mem_univ v)

/-- Any nonzero continuous function `f : C(U, X)` on a compact space `U` attains its norm. -/
theorem normAttainmentSet_nonempty_of_ne_zero {f : C(U, X)} (hf : f ≠ 0) :
    f.normAttainmentSet.Nonempty := by
  have : Nonempty U := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hf (by ext u; exact (IsEmpty.false u).elim)
  exact f.normAttainmentSet_nonempty

end CompactNormAttainment

end ContinuousMap

/-! ### Section 3: Unit-sphere restriction bridge for continuous linear operators -/

namespace ContinuousLinearMap

section RestrictSphereDef

variable {𝕜 X Y : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]

/-- Restrict a continuous linear map `T : X →L[𝕜] Y` to a continuous map on the unit sphere
`Metric.sphere (0 : X) 1`. -/
@[expose] def restrictSphere (T : X →L[𝕜] Y) : C(Metric.sphere (0 : X) 1, Y) :=
  ⟨fun x ↦ T x, T.continuous.comp continuous_subtypeVal⟩

/-- Definitional characterization of `ContinuousLinearMap.restrictSphere`. -/
theorem restrictSphere_def (T : X →L[𝕜] Y) :
    T.restrictSphere = ⟨fun x ↦ T x, T.continuous.comp continuous_subtypeVal⟩ :=
  rfl

@[simp, grind =]
theorem restrictSphere_apply (T : X →L[𝕜] Y) (x : Metric.sphere (0 : X) 1) :
    T.restrictSphere x = T x :=
  rfl

end RestrictSphereDef

section RestrictSphereAlgebra

/-- Restriction to the unit sphere preserves addition of continuous linear maps. -/
theorem restrictSphere_add {𝕜 X Y : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] (T A : X →L[𝕜] Y) :
    (T + A).restrictSphere = T.restrictSphere + A.restrictSphere := by
  ext x
  simp

/-- Restriction to the unit sphere preserves negation of continuous linear maps. -/
theorem restrictSphere_neg {𝕜 X Y : Type*} [Ring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] (T : X →L[𝕜] Y) :
    (-T).restrictSphere = -T.restrictSphere := by
  ext x
  simp

/-- Restriction to the unit sphere preserves scalar multiplication by a compatible scalar ring. -/
theorem restrictSphere_smul {𝕜 X Y R : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] [Monoid R] [DistribMulAction R Y]
    [SMulCommClass 𝕜 R Y] [ContinuousConstSMul R Y] (c : R) (T : X →L[𝕜] Y) :
    (c • T).restrictSphere = c • T.restrictSphere := by
  ext x
  simp

end RestrictSphereAlgebra

section SphereNormBridge

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [ProperSpace X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- On a proper normed space `X`, the uniform norm of `T.restrictSphere` on the unit sphere equals
the operator norm `‖T‖`. -/
theorem norm_restrictSphere (T : X →L[𝕜] Y) : ‖T.restrictSphere‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le T.restrictSphere (norm_nonneg T)).mpr fun x ↦ ?_
    have hx : ‖(x : X)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    simpa [hx] using T.le_opNorm (x : X)
  · refine T.opNorm_le_bound (norm_nonneg T.restrictSphere) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : X := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hu : u ∈ Metric.sphere (0 : X) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']
      have hle : ‖T u‖ ≤ ‖T.restrictSphere‖ := T.restrictSphere.norm_coe_le_norm ⟨u, hu⟩
      have hTu : ‖T u‖ = ‖x‖⁻¹ * ‖T x‖ := by
        dsimp [u]
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxp)]
      rw [hTu, inv_mul_le_iff₀ hxp, mul_comm] at hle
      exact hle

/-- A point `x` of the unit sphere lies in `T.restrictSphere.normAttainmentSet` if and only if
`(x : X) ∈ T.normAttainmentSet`. -/
theorem mem_normAttainmentSet_restrictSphere_iff (T : X →L[𝕜] Y)
    {x : Metric.sphere (0 : X) 1} :
    x ∈ T.restrictSphere.normAttainmentSet ↔ (x : X) ∈ T.normAttainmentSet := by
  have hx : ‖(x : X)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [ContinuousMap.mem_normAttainmentSet_iff, mem_normAttainmentSet_iff,
    restrictSphere_apply, norm_restrictSphere]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- The image of `T.restrictSphere.normAttainmentSet` under the subtype inclusion
`Metric.sphere (0 : X) 1 → X` equals `T.normAttainmentSet`. -/
theorem image_val_normAttainmentSet_restrictSphere (T : X →L[𝕜] Y) :
    Subtype.val '' T.restrictSphere.normAttainmentSet = T.normAttainmentSet := by
  ext x
  simp only [Set.mem_image, Subtype.exists, mem_normAttainmentSet_restrictSphere_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, _, hyM, rfl⟩
    exact hyM
  · exact ⟨x, normAttainmentSet_subset_sphere T hx, hx, rfl⟩

end SphereNormBridge

section RealSphereOrthogonality

/-- Operator Birkhoff--James orthogonality `T ⊥_B A` over `ℝ` is equivalent to
Birkhoff--James orthogonality `T.restrictSphere ⊥_B A.restrictSphere` on the unit sphere. -/
theorem isBirkhoffOrthogonal_iff_restrictSphere {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T A : X →L[ℝ] Y) :
    NormedSpace.IsBirkhoffOrthogonal ℝ T A ↔
      NormedSpace.IsBirkhoffOrthogonal ℝ T.restrictSphere A.restrictSphere := by
  simp only [NormedSpace.isBirkhoffOrthogonal_def]
  refine forall_congr' fun c ↦ ?_
  rw [← norm_restrictSphere T, ← norm_restrictSphere (T + c • A),
    restrictSphere_add, restrictSphere_smul]

end RealSphereOrthogonality

end ContinuousLinearMap

/-! ### Section 4: Nontrivial half-space and sphere-emptiness witnesses -/

namespace ContinuousMap

/-- **Half-space asymmetry witness on `ℝ`**: at `x = 1` and `y = 1`, `y ∈ birkhoffPlus x` holds
whereas `y ∉ birkhoffMinus x` and `¬ IsBirkhoffOrthogonal ℝ x y`. -/
theorem halfSpaces_witness_real :
    (1 : ℝ) ∈ NormedSpace.birkhoffPlus (1 : ℝ) ∧
      (1 : ℝ) ∉ NormedSpace.birkhoffMinus (1 : ℝ) ∧
      ¬ NormedSpace.IsBirkhoffOrthogonal ℝ (1 : ℝ) 1 := by
  refine ⟨Real.mem_birkhoffPlus_iff.mpr (Or.inr (by norm_num)), ?_, ?_⟩
  · intro hm
    rcases Real.mem_birkhoffMinus_iff.mp hm with h0 | hle
    · norm_num at h0
    · norm_num at hle
  · intro horth
    have hlt := NormedSpace.isBirkhoffOrthogonal_def.mp horth (-1)
    norm_num at hlt

end ContinuousMap

namespace ContinuousLinearMap

/-- **Nontriviality sharpness witness for operators**: on the zero normed space `Fin 0 → ℝ`, the
zero operator satisfies `0 ⊥_B 0` yet has empty norm-attainment set `normAttainmentSet = ∅`. -/
theorem isBirkhoffOrthogonal_zero_fin0_and_normAttainmentSet_eq_empty :
    NormedSpace.IsBirkhoffOrthogonal ℝ
        (0 : (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ)) 0 ∧
      (0 : (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ)).normAttainmentSet = ∅ := by
  refine ⟨NormedSpace.isBirkhoffOrthogonal_zero_left 0, ?_⟩
  ext x
  simp only [mem_normAttainmentSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx
  have hx0 : x = 0 := Subsingleton.elim x 0
  rw [hx0, norm_zero] at hx
  norm_num at hx

end ContinuousLinearMap
