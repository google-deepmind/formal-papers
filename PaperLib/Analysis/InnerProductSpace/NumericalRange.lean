module

public import Mathlib.Analysis.InnerProductSpace.Positive

import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Numerical Range, Toeplitz–Hausdorff Convexity, and Buzano's Inequality

This module develops the numerical range $W(T) = \{\langle x, T x \rangle : \|x\| = 1\}$ and
numerical radius $w(T) = \sup\{|z| : z \in W(T)\}$ of continuous linear operators on inner product
spaces over `ℝ` or `ℂ` (`RCLike 𝕜`): boundedness, affine covariance, unitary/isometric conjugation
invariance, adjoint symmetry, complex numerical-range characterizations of self-adjoint and positive
operators, seminorm laws, the sharp complex two-sided norm equivalence
$\frac{1}{2}\|T\| \le w(T) \le \|T\|$ (with a `90°` real rotation separating `ℝ` from `ℂ`), the
self-adjoint norm identity $w(T) = \|T\|$, spectral inclusion $\sigma(T) \subseteq \overline{W(T)}$,
Toeplitz–Hausdorff convexity, Buzano's inequality, and the Fujii–Kubo rank-one formula.

## Main declarations

- `ContinuousLinearMap.numericalRange`, `ContinuousLinearMap.numericalRadius`: numerical range and
  numerical radius of `T : E →L[𝕜] E`.
- `ContinuousLinearMap.numericalRange_linearIsometryEquiv_conj`,
  `ContinuousLinearMap.numericalRadius_linearIsometryEquiv_conj`,
  `ContinuousLinearMap.numericalRange_adjoint`, `ContinuousLinearMap.numericalRadius_adjoint`,
  `ContinuousLinearMap.isSelfAdjoint_iff_im_eq_zero_on_numericalRange`,
  `ContinuousLinearMap.isPositive_iff_numericalRange`: isometric invariance, adjoint conjugation,
  and complex order characterizations.
- `ContinuousLinearMap.norm_inner_apply_self_le_numericalRadius`,
  `ContinuousLinearMap.numericalRadius_le_opNorm`, `ContinuousLinearMap.numericalRadius_smul`,
  `ContinuousLinearMap.numericalRadius_add_le`,
  `ContinuousLinearMap.opNorm_le_two_mul_numericalRadius`,
  `ContinuousLinearMap.half_opNorm_le_numericalRadius`,
  `ContinuousLinearMap.numericalRadius_eq_zero_iff`, `ContinuousLinearMap.skewRotFinTwo`,
  `ContinuousLinearMap.exists_ne_zero_numericalRadius_eq_zero_real`: seminorm laws, complex norm
  equivalence, and real `2 × 2` rotation witness.
- `IsSelfAdjoint.numericalRadius_eq_opNorm`,
  `ContinuousLinearMap.spectrum_subset_closure_numericalRange`,
  `ContinuousLinearMap.spectralRadius_le_numericalRadius`,
  `ContinuousLinearMap.toReal_spectralRadius_le_numericalRadius`: self-adjoint norm equality and
  spectral bounds.
- `ContinuousLinearMap.convex_numericalRange`: Toeplitz–Hausdorff convexity theorem.
- `InnerProductSpace.norm_inner_mul_inner_le`, `ContinuousLinearMap.numericalRadius_rankOne`,
  `ContinuousLinearMap.jordanShiftFinTwo`,
  `ContinuousLinearMap.exists_opNorm_eq_two_mul_numericalRadius`: Buzano's inequality, Fujii–Kubo
  rank-one formula, and `2 × 2` Jordan shift sharpness witness.

## References

* Abderrahim Baghdad, Mohamed Chraibi Kaadoud, *An application of normaloid operators*,
  arXiv:1805.09939 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped Pointwise

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

section UnitNormalizeHelper

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable (𝕜) in
private noncomputable def unitNormalize (x : E) : E := ((‖x‖ : 𝕜)⁻¹) • x

private lemma norm_unitNormalize {x : E} (hx : x ≠ 0) : ‖unitNormalize 𝕜 x‖ = 1 := by
  rw [unitNormalize, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma smul_unitNormalize {x : E} (hx : x ≠ 0) : (‖x‖ : 𝕜) • unitNormalize 𝕜 x = x := by
  have hne : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  rw [unitNormalize, smul_smul, mul_inv_cancel₀ hne, one_smul]

end UnitNormalizeHelper

/-! ### Buzano's Inequality -/

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Buzano's inequality**: for all vectors `a, b, x` in a normed inner product space,
`‖⟪a, x⟫_𝕜 * ⟪x, b⟫_𝕜‖ ≤ (‖a‖ * ‖b‖ + ‖⟪a, b⟫_𝕜‖) / 2 * ‖x‖ ^ 2`. -/
theorem norm_inner_mul_inner_le (a b x : E) :
    ‖⟪a, x⟫_𝕜 * ⟪x, b⟫_𝕜‖ ≤ (‖a‖ * ‖b‖ + ‖⟪a, b⟫_𝕜‖) / 2 * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · set u : E := unitNormalize 𝕜 x
    have hu : ‖u‖ = 1 := norm_unitNormalize hx
    have hxu : x = (‖x‖ : 𝕜) • u := (smul_unitNormalize hx).symm
    set v : E := a - (2 * ⟪u, a⟫_𝕜) • u
    have hv_norm : ‖v‖ = ‖a‖ := by
      have huu : ⟪u, u⟫_𝕜 = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
      have hvv : ⟪v, v⟫_𝕜 = ⟪a, a⟫_𝕜 := by
        simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          huu, mul_one, map_mul, map_ofNat]
        rw [inner_conj_symm a u]; ring
      exact (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg a)).mp <| by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) v, ← inner_self_eq_norm_sq (𝕜 := 𝕜) a, hvv]
    have hdiff : ⟪a, b⟫_𝕜 - ⟪v, b⟫_𝕜 = 2 * (⟪a, u⟫_𝕜 * ⟪u, b⟫_𝕜) := by
      rw [← inner_sub_left, show a - v = (2 * ⟪u, a⟫_𝕜) • u by simp [v], inner_smul_left,
        map_mul, map_ofNat, inner_conj_symm, mul_assoc]
    have hunit : 2 * ‖⟪a, u⟫_𝕜 * ⟪u, b⟫_𝕜‖ ≤ ‖a‖ * ‖b‖ + ‖⟪a, b⟫_𝕜‖ := by
      rw [show 2 * ‖⟪a, u⟫_𝕜 * ⟪u, b⟫_𝕜‖ = ‖(2 : 𝕜) * (⟪a, u⟫_𝕜 * ⟪u, b⟫_𝕜)‖ by simp, ← hdiff]
      linarith [norm_sub_le ⟪a, b⟫_𝕜 ⟪v, b⟫_𝕜, @norm_inner_le_norm 𝕜 E _ _ _ v b,
        show ‖v‖ * ‖b‖ = ‖a‖ * ‖b‖ by rw [hv_norm]]
    have hprod : ‖⟪a, x⟫_𝕜 * ⟪x, b⟫_𝕜‖ = ‖⟪a, u⟫_𝕜 * ⟪u, b⟫_𝕜‖ * ‖x‖ ^ 2 := by
      conv_lhs => rw [hxu]
      rw [inner_smul_right, inner_smul_left, RCLike.conj_ofReal,
        show ((‖x‖ : 𝕜) * ⟪a, u⟫_𝕜) * ((‖x‖ : 𝕜) * ⟪u, b⟫_𝕜) =
          (⟪a, u⟫_𝕜 * ⟪u, b⟫_𝕜) * ((‖x‖ : 𝕜) ^ 2) by ring,
        norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm]
    rw [hprod]
    nlinarith [sq_nonneg ‖x‖]


end InnerProductSpace

namespace ContinuousLinearMap

/-! ### Numerical Range, Boundedness, and Affine Transformation Laws -/

section Seminormed

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The *numerical range* (or *field of values*) of `T : E →L[𝕜] E` on a seminormed inner product
space, defined as the image of `Metric.sphere 0 1` under `x ↦ ⟪x, T x⟫_𝕜`. -/
def numericalRange (T : E →L[𝕜] E) : Set 𝕜 :=
  (fun x : E ↦ ⟪x, T x⟫_𝕜) '' Metric.sphere (0 : E) 1

lemma numericalRange_def (T : E →L[𝕜] E) :
    T.numericalRange = (fun x : E ↦ ⟪x, T x⟫_𝕜) '' Metric.sphere (0 : E) 1 := rfl

@[simp, grind =] lemma mem_numericalRange_iff {T : E →L[𝕜] E} {z : 𝕜} :
    z ∈ T.numericalRange ↔ ∃ x : E, ‖x‖ = 1 ∧ ⟪x, T x⟫_𝕜 = z := by
  simp [numericalRange_def]

/-- For every unit vector `x`, the quadratic-form value `⟪x, T x⟫_𝕜` lies in `T.numericalRange`. -/
lemma inner_apply_self_mem_numericalRange (T : E →L[𝕜] E) {x : E} (hx : ‖x‖ = 1) :
    ⟪x, T x⟫_𝕜 ∈ T.numericalRange :=
  mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩

/-- The *numerical radius* of `T : E →L[𝕜] E` on a seminormed inner product space, defined as
`sSup (norm '' T.numericalRange)` (which equals `0` when the unit sphere of `E` is empty). -/
noncomputable def numericalRadius (T : E →L[𝕜] E) : ℝ :=
  sSup (norm '' T.numericalRange)

lemma numericalRadius_def (T : E →L[𝕜] E) :
    T.numericalRadius = sSup (norm '' T.numericalRange) := rfl

/-- The norms of elements of `T.numericalRange` equal the image of `x ↦ ‖⟪x, T x⟫_𝕜‖` on the unit
sphere. -/
lemma norm_image_numericalRange_eq (T : E →L[𝕜] E) :
    norm '' T.numericalRange = (fun x : E ↦ ‖⟪x, T x⟫_𝕜‖) '' Metric.sphere (0 : E) 1 :=
  Set.image_image norm (fun x : E ↦ ⟪x, T x⟫_𝕜) (Metric.sphere (0 : E) 1)

/-- Every element of `T.numericalRange` has norm bounded above by `‖T‖`. -/
lemma norm_le_opNorm_of_mem_numericalRange {T : E →L[𝕜] E} {z : 𝕜} (hz : z ∈ T.numericalRange) :
    ‖z‖ ≤ ‖T‖ := by
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  exact (norm_inner_le_norm x (T x)).trans <| by simpa [hx] using T.le_opNorm x

/-- The set of norms of elements in `T.numericalRange` is bounded above by `‖T‖`. -/
lemma bddAbove_norm_image_numericalRange (T : E →L[𝕜] E) :
    BddAbove (norm '' T.numericalRange) :=
  ⟨‖T‖, by rintro _ ⟨z, hz, rfl⟩; exact norm_le_opNorm_of_mem_numericalRange hz⟩

/-- The numerical range `T.numericalRange` is contained in the closed disk of radius `‖T‖`. -/
lemma numericalRange_subset_closedBall (T : E →L[𝕜] E) :
    T.numericalRange ⊆ Metric.closedBall (0 : 𝕜) ‖T‖ :=
  fun _ hz ↦ Metric.mem_closedBall.mpr (by simpa using norm_le_opNorm_of_mem_numericalRange hz)

/-- The numerical range of any continuous linear operator is metrically bounded. -/
lemma isBounded_numericalRange (T : E →L[𝕜] E) : Bornology.IsBounded T.numericalRange :=
  Metric.isBounded_closedBall.subset T.numericalRange_subset_closedBall

/-- On a subsingleton seminormed inner product space, `T.numericalRange = ∅`. -/
lemma numericalRange_eq_empty_of_subsingleton [Subsingleton E] (T : E →L[𝕜] E) :
    T.numericalRange = ∅ := by
  ext z
  simp only [mem_numericalRange_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun x hx ↦ absurd hx (by rw [Subsingleton.elim x 0, norm_zero]; exact zero_ne_one)

/-- Scaling an operator by `c : 𝕜` scales its numerical range by `c`. -/
lemma numericalRange_smul (c : 𝕜) (T : E →L[𝕜] E) :
    (c • T).numericalRange = (c * ·) '' T.numericalRange := by
  ext z
  simp only [mem_numericalRange_iff, smul_apply, inner_smul_right, Set.mem_image]
  exact ⟨fun ⟨x, hx, hz⟩ ↦ ⟨⟪x, T x⟫_𝕜, ⟨x, hx, rfl⟩, hz⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦ ⟨x, hx, hz⟩⟩

/-- Negation negates the numerical range: `(-T).numericalRange = -T.numericalRange`. -/
@[simp] lemma numericalRange_neg (T : E →L[𝕜] E) : (-T).numericalRange = -T.numericalRange := by
  ext z
  simp only [mem_numericalRange_iff, neg_apply, inner_neg_right, Set.mem_neg, neg_eq_iff_eq_neg]

/-- Shifting `T` by `c • 1` translates its numerical range by `c`. -/
lemma numericalRange_add_smul_one (T : E →L[𝕜] E) (c : 𝕜) :
    (T + c • (1 : E →L[𝕜] E)).numericalRange = (· + c) '' T.numericalRange := by
  ext z
  simp only [mem_numericalRange_iff, add_apply, smul_apply, one_def, id_apply, inner_add_right,
    inner_smul_right, Set.mem_image]
  exact ⟨fun ⟨x, hx, hz⟩ ↦ ⟨⟪x, T x⟫_𝕜, ⟨x, hx, rfl⟩,
      by rw [← hz, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦ ⟨x, hx,
      by rw [← hz, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one]⟩⟩

/-- Subtracting `c • 1` from `T` translates its numerical range by `-c`. -/
lemma numericalRange_sub_smul_one (T : E →L[𝕜] E) (c : 𝕜) :
    (T - c • (1 : E →L[𝕜] E)).numericalRange = (· - c) '' T.numericalRange := by
  simpa [sub_eq_add_neg, neg_smul] using T.numericalRange_add_smul_one (-c)

end Seminormed

section IsometricInvariance

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Conjugating `T : E →L[𝕜] E` by a linear isometric equivalence `U : F ≃ₗᵢ[𝕜] E` preserves
`numericalRange`. -/
@[simp] lemma numericalRange_toContinuousLinearEquiv_conj (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) :
    (((U.toContinuousLinearEquiv.symm : E →L[𝕜] F) ∘L T ∘L
      (U : F →L[𝕜] E))).numericalRange = T.numericalRange := by
  ext z
  simp only [mem_numericalRange_iff, comp_apply, ← LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    LinearIsometryEquiv.coe_coe'']
  exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨U y, (U.norm_map y).trans hy,
      by rw [← hz, ← U.inner_map_map, U.apply_symm_apply]⟩,
    fun ⟨x, hx, hz⟩ ↦ ⟨U.symm x, (U.symm.norm_map x).trans hx,
      by rw [← hz, ← U.inner_map_map, U.apply_symm_apply, U.apply_symm_apply]⟩⟩

/-- Conjugating `T : E →L[𝕜] E` by `U : F ≃ₗᵢ[𝕜] E` preserves `numericalRange`. -/
lemma numericalRange_linearIsometryEquiv_conj (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) :
    ((U.symm : E →L[𝕜] F) ∘L T ∘L (U : F →L[𝕜] E)).numericalRange = T.numericalRange := by
  simp

/-- Conjugating `T : E →L[𝕜] E` by a linear isometric equivalence `U : F ≃ₗᵢ[𝕜] E` preserves
`numericalRadius`. -/
@[simp] lemma numericalRadius_toContinuousLinearEquiv_conj (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) :
    (((U.toContinuousLinearEquiv.symm : E →L[𝕜] F) ∘L T ∘L
      (U : F →L[𝕜] E))).numericalRadius = T.numericalRadius := by
  rw [numericalRadius_def, numericalRange_toContinuousLinearEquiv_conj, ← numericalRadius_def]

/-- Conjugating `T : E →L[𝕜] E` by `U : F ≃ₗᵢ[𝕜] E` preserves `numericalRadius`. -/
lemma numericalRadius_linearIsometryEquiv_conj (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) :
    ((U.symm : E →L[𝕜] F) ∘L T ∘L (U : F →L[𝕜] E)).numericalRadius = T.numericalRadius := by
  simp

end IsometricInvariance

/-! ### Elementary Operators on Nontrivial Spaces and Isometric Invariance -/

section UnitNormalize

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma inner_apply_self_unitNormalize (T : E →L[𝕜] E) (x : E) :
    ⟪x, T x⟫_𝕜 = ((‖x‖ : 𝕜) ^ 2) * ⟪unitNormalize 𝕜 x, T (unitNormalize 𝕜 x)⟫_𝕜 := by
  by_cases hx : x = 0
  · simp [hx]
  · conv_lhs => rw [← smul_unitNormalize (𝕜 := 𝕜) hx]
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    ring

/-- On a nontrivial normed inner product space, `T.numericalRange` is nonempty. -/
lemma numericalRange_nonempty [Nontrivial E] (T : E →L[𝕜] E) : T.numericalRange.Nonempty :=
  let ⟨v, hv⟩ := exists_ne (0 : E)
  ⟨⟪unitNormalize 𝕜 v, T (unitNormalize 𝕜 v)⟫_𝕜,
    T.inner_apply_self_mem_numericalRange (norm_unitNormalize (𝕜 := 𝕜) hv)⟩

/-- On a nontrivial space, the numerical range of the zero operator is `{0}`. -/
@[simp] lemma numericalRange_zero [Nontrivial E] : (0 : E →L[𝕜] E).numericalRange = {0} :=
  Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨numericalRange_nonempty 0, by
    rintro _ ⟨_, -, rfl⟩; simp⟩

/-- On a nontrivial space, the numerical range of the identity operator `1` is `{1}`. -/
@[simp] lemma numericalRange_one [Nontrivial E] : (1 : E →L[𝕜] E).numericalRange = {1} :=
  Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨numericalRange_nonempty 1, fun _ hz ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    rw [one_def, id_apply, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]⟩

/-- On a nontrivial space, the numerical range of `ContinuousLinearMap.id 𝕜 E` is `{1}`. -/
@[simp] lemma numericalRange_id [Nontrivial E] :
    (ContinuousLinearMap.id 𝕜 E).numericalRange = {1} := numericalRange_one

/-- Taking the Hilbert-space adjoint conjugates the numerical range:
`T.adjoint.numericalRange = star '' T.numericalRange`. -/
@[simp] lemma numericalRange_adjoint [CompleteSpace E] (T : E →L[𝕜] E) :
    T.adjoint.numericalRange = star '' T.numericalRange := by
  ext z
  simp only [mem_numericalRange_iff, Set.mem_image]
  exact ⟨fun ⟨x, hx, hz⟩ ↦ ⟨⟪x, T x⟫_𝕜, ⟨x, hx, rfl⟩,
      by rw [← hz, RCLike.star_def, inner_conj_symm, adjoint_inner_right]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦ ⟨x, hx,
      by rw [← hz, RCLike.star_def, inner_conj_symm, adjoint_inner_right]⟩⟩

/-- Taking the Hilbert-space adjoint preserves the numerical radius. -/
@[simp] lemma numericalRadius_adjoint [CompleteSpace E] (T : E →L[𝕜] E) :
    T.adjoint.numericalRadius = T.numericalRadius := by
  rw [numericalRadius_def, numericalRange_adjoint, Set.image_image]
  simp only [norm_star, ← numericalRadius_def]

/-! ### Quadratic Bound, Seminorm Laws, and Symmetric Norm Identity -/

/-- For every vector `x : E`, `‖⟪x, T x⟫_𝕜‖ ≤ T.numericalRadius * ‖x‖ ^ 2`. -/
theorem norm_inner_apply_self_le_numericalRadius (T : E →L[𝕜] E) (x : E) :
    ‖⟪x, T x⟫_𝕜‖ ≤ T.numericalRadius * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hle := le_csSup T.bddAbove_norm_image_numericalRange
      ⟨_, T.inner_apply_self_mem_numericalRange (norm_unitNormalize (𝕜 := 𝕜) hx), rfl⟩
    rw [inner_apply_self_unitNormalize T x, norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm,
      mul_comm]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)

/-- The numerical radius of any continuous linear operator is nonnegative. -/
theorem numericalRadius_nonneg (T : E →L[𝕜] E) : 0 ≤ T.numericalRadius :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)

/-- For `0 ≤ c`, `T.numericalRadius ≤ c` iff `‖⟪x, T x⟫_𝕜‖ ≤ c` for all unit vectors `x`. -/
theorem numericalRadius_le_iff {T : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c) :
    T.numericalRadius ≤ c ↔ ∀ x : E, ‖x‖ = 1 → ‖⟪x, T x⟫_𝕜‖ ≤ c := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Real.sSup_le ?_ hc⟩
  · simpa [hx] using (T.norm_inner_apply_self_le_numericalRadius x).trans
      (mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖))
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    exact h x hx

/-- The numerical radius is bounded above by the operator norm: `T.numericalRadius ≤ ‖T‖`. -/
theorem numericalRadius_le_opNorm (T : E →L[𝕜] E) : T.numericalRadius ≤ ‖T‖ :=
  Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact norm_le_opNorm_of_mem_numericalRange hz)
    (opNorm_nonneg T)

/-- On a subsingleton inner product space, `T.numericalRadius = 0`. -/
lemma numericalRadius_eq_zero_of_subsingleton [Subsingleton E] (T : E →L[𝕜] E) :
    T.numericalRadius = 0 := by simp [numericalRadius_def, numericalRange_eq_empty_of_subsingleton]

/-- The zero operator has numerical radius `0`. -/
@[simp] theorem numericalRadius_zero : (0 : E →L[𝕜] E).numericalRadius = 0 :=
  le_antisymm ((numericalRadius_le_opNorm 0).trans (by simp)) (numericalRadius_nonneg 0)

/-- On a nontrivial space, the identity operator `1` has numerical radius `1`. -/
@[simp] theorem numericalRadius_one [Nontrivial E] : (1 : E →L[𝕜] E).numericalRadius = 1 := by
  rw [numericalRadius_def, numericalRange_one, Set.image_singleton, norm_one, csSup_singleton]

/-- On a nontrivial space, `ContinuousLinearMap.id 𝕜 E` has numerical radius `1`. -/
@[simp] theorem numericalRadius_id [Nontrivial E] :
    (ContinuousLinearMap.id 𝕜 E).numericalRadius = 1 := numericalRadius_one

/-- Absolute homogeneity: `(c • T).numericalRadius = ‖c‖ * T.numericalRadius`. -/
theorem numericalRadius_smul (c : 𝕜) (T : E →L[𝕜] E) :
    (c • T).numericalRadius = ‖c‖ * T.numericalRadius := by
  have hle : ∀ (a : 𝕜) (S : E →L[𝕜] E), (a • S).numericalRadius ≤ ‖a‖ * S.numericalRadius := by
    intro a S
    rw [numericalRadius_le_iff (mul_nonneg (norm_nonneg a) S.numericalRadius_nonneg)]
    intro x hx
    rw [smul_apply, inner_smul_right, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [hx] using S.norm_inner_apply_self_le_numericalRadius x) (norm_nonneg a)
  refine le_antisymm (hle c T) ?_
  by_cases hc : c = 0
  · simp [hc]
  · have hinv := hle c⁻¹ (c • T)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Negation preserves the numerical radius. -/
@[simp] theorem numericalRadius_neg (T : E →L[𝕜] E) : (-T).numericalRadius = T.numericalRadius := by
  rw [← neg_one_smul 𝕜 T, numericalRadius_smul, norm_neg, norm_one, one_mul]

/-- Subadditivity (triangle inequality) of the numerical radius. -/
theorem numericalRadius_add_le (S T : E →L[𝕜] E) :
    (S + T).numericalRadius ≤ S.numericalRadius + T.numericalRadius := by
  rw [numericalRadius_le_iff (add_nonneg S.numericalRadius_nonneg T.numericalRadius_nonneg)]
  intro x hx
  rw [add_apply, inner_add_right]
  exact (norm_add_le _ _).trans <| add_le_add
    (by simpa [hx] using S.norm_inner_apply_self_le_numericalRadius x)
    (by simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x)


/-- Every symmetric bounded linear operator `T : E →L[𝕜] E` satisfies `T.numericalRadius = ‖T‖`. -/
theorem numericalRadius_eq_opNorm_of_isSymmetric {T : E →L[𝕜] E} (hT : T.IsSymmetric) :
    T.numericalRadius = ‖T‖ := by
  refine le_antisymm T.numericalRadius_le_opNorm <|
    T.opNorm_le_bound T.numericalRadius_nonneg fun y ↦ ?_
  by_cases hy : y = 0
  · simp [hy]
  · by_cases hTy : T y = 0
    · rw [hTy, norm_zero]
      exact mul_nonneg T.numericalRadius_nonneg (norm_nonneg y)
    · set x : E := ((‖y‖ / ‖T y‖ : ℝ) : 𝕜) • T y
      have hx_norm : ‖x‖ = ‖y‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hTy)]
      have hsymm_re : RCLike.re ⟪y, T x⟫_𝕜 = RCLike.re ⟪x, T y⟫_𝕜 := by
        rw [← hT.apply_clm y x, inner_re_symm]
      have hpol : 4 * RCLike.re ⟪x, T y⟫_𝕜 =
          RCLike.re ⟪x + y, T (x + y)⟫_𝕜 - RCLike.re ⟪x - y, T (x - y)⟫_𝕜 := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        linarith
      have hb1 :=
        (RCLike.abs_re_le_norm _).trans (T.norm_inner_apply_self_le_numericalRadius (x + y))
      have hb2 :=
        (RCLike.abs_re_le_norm _).trans (T.norm_inner_apply_self_le_numericalRadius (x - y))
      have hre_val : RCLike.re ⟪x, T y⟫_𝕜 = ‖y‖ * ‖T y‖ := by
        rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, sq,
          ← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hTy)]
      have hpar : T.numericalRadius * ‖x + y‖ ^ 2 + T.numericalRadius * ‖x - y‖ ^ 2 =
          4 * (T.numericalRadius * ‖y‖ ^ 2) := by
        rw [← mul_add, parallelogram_law_with_norm 𝕜 x y, hx_norm]; ring
      have h4 : 4 * (‖y‖ * ‖T y‖) ≤ 4 * (T.numericalRadius * ‖y‖ ^ 2) := by
        linarith [hre_val, hpol, hpar, hb1, hb2, le_abs_self (RCLike.re ⟪x + y, T (x + y)⟫_𝕜),
          neg_le_abs (RCLike.re ⟪x - y, T (x - y)⟫_𝕜)]
      nlinarith [norm_pos_iff.mpr hy]

end UnitNormalize

/-! ### Complex Order Characterizations -/

section ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Over `ℂ`, `T` is symmetric if and only if every element of `T.numericalRange` has zero
imaginary part. -/
theorem isSymmetric_iff_im_eq_zero_on_numericalRange (T : E →L[ℂ] E) :
    T.IsSymmetric ↔ ∀ z ∈ T.numericalRange, z.im = 0 := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  simp only [coe_coe]
  refine ⟨fun hT z hz ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_numericalRange_iff.mp hz
    exact Complex.conj_eq_iff_im.mp <| (inner_conj_symm (T x) x).trans <|
      (hT x).symm.trans (inner_conj_symm x (T x))
  · by_cases hx : x = 0
    · simp [hx]
    · have him_u := h _ (T.inner_apply_self_mem_numericalRange (norm_unitNormalize (𝕜 := ℂ) hx))
      have him : (⟪x, T x⟫_ℂ).im = 0 := by
        rw [inner_apply_self_unitNormalize T x, sq]
        simp [Complex.mul_im, him_u]
      exact (inner_conj_symm x (T x)).trans <|
        (Complex.conj_eq_iff_im.mpr him).symm.trans (inner_conj_symm (T x) x)

/-- Over `ℂ` on a complete Hilbert space, `T` is self-adjoint if and only if every element of
`T.numericalRange` has zero imaginary part. -/
theorem isSelfAdjoint_iff_im_eq_zero_on_numericalRange [CompleteSpace E] (T : E →L[ℂ] E) :
    IsSelfAdjoint T ↔ ∀ z ∈ T.numericalRange, z.im = 0 :=
  T.isSelfAdjoint_iff_isSymmetric.trans T.isSymmetric_iff_im_eq_zero_on_numericalRange

/-- Over `ℂ`, `T` is positive (`T.IsPositive`) if and only if every `z ∈ T.numericalRange`
satisfies `z.im = 0` and `0 ≤ z.re`. -/
theorem isPositive_iff_numericalRange (T : E →L[ℂ] E) :
    T.IsPositive ↔ ∀ z ∈ T.numericalRange, z.im = 0 ∧ 0 ≤ z.re := by
  rw [isPositive_def, T.isSymmetric_iff_im_eq_zero_on_numericalRange]
  refine ⟨fun ⟨him, hre⟩ z hz ↦ ?_, fun h ↦ ⟨fun z hz ↦ (h z hz).1, fun x ↦ ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    exact ⟨him _ (T.inner_apply_self_mem_numericalRange hx),
      by simpa [reApplyInnerSelf_apply, inner_re_symm] using hre x⟩
  · rw [reApplyInnerSelf_apply, inner_re_symm]
    by_cases hx : x = 0
    · simp [hx]
    · have hre_u := (h _ (T.inner_apply_self_mem_numericalRange (norm_unitNormalize (𝕜 := ℂ) hx))).2
      rw [inner_apply_self_unitNormalize T x, RCLike.re_to_complex]
      simpa [Complex.mul_re, sq] using mul_nonneg (mul_self_nonneg ‖x‖) hre_u

/-! ### Complex Polarization Norm Equivalence and Spectral Inclusion -/

/-- Sesquilinear polarization bound over `ℂ`:
`‖⟪x, T y⟫_ℂ‖ ≤ T.numericalRadius * (‖x‖ ^ 2 + ‖y‖ ^ 2)` for all `x, y : E`. -/
theorem norm_inner_apply_le_numericalRadius (T : E →L[ℂ] E) (x y : E) :
    ‖⟪x, T y⟫_ℂ‖ ≤ T.numericalRadius * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hpol : ‖⟪x, T y⟫_ℂ‖ ≤ (‖⟪y + x, T (y + x)⟫_ℂ‖ + ‖⟪y - x, T (y - x)⟫_ℂ‖ +
      ‖⟪y + Complex.I • x, T (y + Complex.I • x)⟫_ℂ‖ +
      ‖⟪y - Complex.I • x, T (y - Complex.I • x)⟫_ℂ‖) / 4 :=
    T.toLinearMap.norm_inner_le_add x y
  have hp1 := parallelogram_law_with_norm ℂ y x
  have hp2 : ‖y + Complex.I • x‖ ^ 2 + ‖y - Complex.I • x‖ ^ 2 = 2 * (‖y‖ ^ 2 + ‖x‖ ^ 2) := by
    simpa [norm_smul] using parallelogram_law_with_norm ℂ y (Complex.I • x)
  have hsum : T.numericalRadius * ‖y + x‖ ^ 2 +
      T.numericalRadius * ‖y + Complex.I • x‖ ^ 2 +
      T.numericalRadius * ‖y - x‖ ^ 2 +
      T.numericalRadius * ‖y - Complex.I • x‖ ^ 2 =
      4 * (T.numericalRadius * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
    linear_combination T.numericalRadius * hp1 + T.numericalRadius * hp2
  linarith [hpol, hsum, T.norm_inner_apply_self_le_numericalRadius (y + x),
    T.norm_inner_apply_self_le_numericalRadius (y - x),
    T.norm_inner_apply_self_le_numericalRadius (y + Complex.I • x),
    T.norm_inner_apply_self_le_numericalRadius (y - Complex.I • x)]

/-- On a complex normed inner product space, `‖T‖ ≤ 2 * T.numericalRadius`. -/
theorem opNorm_le_two_mul_numericalRadius (T : E →L[ℂ] E) :
    ‖T‖ ≤ 2 * T.numericalRadius := by
  refine T.opNorm_le_bound (mul_nonneg zero_le_two T.numericalRadius_nonneg) fun y ↦ ?_
  by_cases hy : y = 0
  · simp [hy]
  · by_cases hTy : T y = 0
    · rw [hTy, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_two T.numericalRadius_nonneg) (norm_nonneg y)
    · set x : E := ((‖y‖ / ‖T y‖ : ℝ) : ℂ) • T y
      have hx_norm : ‖x‖ = ‖y‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hTy)]
      have hinner_eq : ⟪x, T y⟫_ℂ = ((‖y‖ * ‖T y‖ : ℝ) : ℂ) := by
        rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        congr 1
        rw [sq, ← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hTy)]
      have hbound := T.norm_inner_apply_le_numericalRadius x y
      rw [hinner_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        hx_norm] at hbound
      nlinarith [norm_pos_iff.mpr hy]

/-- Equivalent lower form `‖T‖ / 2 ≤ T.numericalRadius` over `ℂ`. -/
theorem half_opNorm_le_numericalRadius (T : E →L[ℂ] E) : ‖T‖ / 2 ≤ T.numericalRadius := by
  linarith [T.opNorm_le_two_mul_numericalRadius]

/-- Over `ℂ`, an operator has zero numerical radius if and only if it is the zero operator. -/
@[simp] theorem numericalRadius_eq_zero_iff (T : E →L[ℂ] E) :
    T.numericalRadius = 0 ↔ T = 0 :=
  ⟨fun h ↦ norm_le_zero_iff.mp (by simpa [h] using T.opNorm_le_two_mul_numericalRadius),
    fun h ↦ by simp [h]⟩


/-- On a complete complex Hilbert space, `spectrum ℂ T ⊆ closure T.numericalRange`. -/
theorem spectrum_subset_closure_numericalRange [CompleteSpace E] (T : E →L[ℂ] E) :
    spectrum ℂ T ⊆ closure T.numericalRange := by
  by_cases hE : Subsingleton E
  · exact fun _ hμ ↦ False.elim (hμ (isUnit_of_subsingleton _))
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    intro μ hμ
    by_contra hnot
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl μ hnot
    have hdist : ∀ z ∈ T.numericalRange, δ ≤ ‖μ - z‖ := fun z hz ↦ by
      by_contra hlt
      push Not at hlt
      exact hball (by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]) (subset_closure hz)
    refine hμ (isUnit_of_forall_le_norm_inner_map (algebraMap ℂ (E →L[ℂ] E) μ - T)
      (c := Real.toNNReal δ) (Real.toNNReal_pos.mpr hδ) fun x ↦ ?_)
    rw [Real.coe_toNNReal δ hδ.le, norm_inner_symm]
    by_cases hx : x = 0
    · simp [hx]
    · set u : E := unitNormalize ℂ x
      have hu : ‖u‖ = 1 := norm_unitNormalize hx
      have hquad : ⟪x, (algebraMap ℂ (E →L[ℂ] E) μ - T) x⟫_ℂ =
          ((‖x‖ : ℂ) ^ 2) * (μ - ⟪u, T u⟫_ℂ) := by
        rw [inner_apply_self_unitNormalize (algebraMap ℂ (E →L[ℂ] E) μ - T) x]; congr 1
        simp only [u, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_def, id_apply,
          inner_sub_right, inner_smul_right]
        rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow, mul_one]
      rw [hquad, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      gcongr; exact hdist _ (T.inner_apply_self_mem_numericalRange hu)

/-- Every spectral value `μ ∈ spectrum ℂ T` satisfies `‖μ‖ ≤ T.numericalRadius`. -/
theorem norm_le_numericalRadius_of_mem_spectrum [CompleteSpace E] {T : E →L[ℂ] E} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ T) : ‖μ‖ ≤ T.numericalRadius := by
  have hmem := closure_minimal (t := Metric.closedBall (0 : ℂ) T.numericalRadius)
    (fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, numericalRadius_def]
      exact le_csSup T.bddAbove_norm_image_numericalRange ⟨z, hz, rfl⟩)
    Metric.isClosed_closedBall (T.spectrum_subset_closure_numericalRange hμ)
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

/-- On a complete complex Hilbert space, `spectralRadius ℂ T ≤ ENNReal.ofReal T.numericalRadius`. -/
theorem spectralRadius_le_numericalRadius [CompleteSpace E] (T : E →L[ℂ] E) :
    spectralRadius ℂ T ≤ ENNReal.ofReal T.numericalRadius := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_numericalRadius_of_mem_spectrum hμ)

/-- On a complete complex Hilbert space, `spectralRadius ℂ T` is finite (`≠ ⊤`). -/
lemma spectralRadius_ne_top [CompleteSpace E] (T : E →L[ℂ] E) : spectralRadius ℂ T ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top T.spectralRadius_le_numericalRadius

/-- Real-valued spectral radius bound `(spectralRadius ℂ T).toReal ≤ T.numericalRadius`. -/
theorem toReal_spectralRadius_le_numericalRadius [CompleteSpace E] (T : E →L[ℂ] E) :
    (spectralRadius ℂ T).toReal ≤ T.numericalRadius :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top T.spectralRadius_le_numericalRadius).trans_eq
    (ENNReal.toReal_ofReal T.numericalRadius_nonneg)

end ComplexOrder

/-- The `90°` skew-symmetric planar rotation `e₀ ⊗ e₁^* - e₁ ⊗ e₀^*` on `EuclideanSpace ℝ (Fin 2)`,
whose numerical range is `{0}` despite being nonzero. -/
noncomputable def skewRotFinTwo :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) -
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)

lemma skewRotFinTwo_def :
    skewRotFinTwo =
      InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) -
        InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := rfl

/-- The `90°` skew-symmetric rotation `skewRotFinTwo` on `EuclideanSpace ℝ (Fin 2)` is nonzero. -/
lemma skewRotFinTwo_ne_zero : skewRotFinTwo ≠ 0 := by
  intro h
  have h1 := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
    (T (EuclideanSpace.single 1 1)).ofLp 0) h
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)
  have h01 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), EuclideanSpace.single 1 1⟫_ℝ = 0 :=
    horth.2 (by decide)
  have h11 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), EuclideanSpace.single 1 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, horth.1 1, one_pow]
  rw [skewRotFinTwo_def, sub_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, h11, h01, one_smul, zero_smul, sub_zero, zero_apply] at h1
  simp at h1

private lemma inner_skewRotFinTwo_self (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, skewRotFinTwo x⟫_ℝ = 0 := by
  rw [skewRotFinTwo_def, sub_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_comm x (EuclideanSpace.single 0 1), real_inner_comm x (EuclideanSpace.single 1 1)]
  ring

/-- The real numerical range of the `90°` planar rotation `skewRotFinTwo` is `{0}`. -/
@[simp] lemma numericalRange_skewRotFinTwo : skewRotFinTwo.numericalRange = {0} := by
  ext r; simp only [mem_numericalRange_iff, inner_skewRotFinTwo_self, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦
    ⟨EuclideanSpace.single 0 1, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0,
      hr.symm⟩⟩

/-- The real numerical radius of the `90°` planar rotation `skewRotFinTwo` is `0`. -/
@[simp] lemma numericalRadius_skewRotFinTwo : skewRotFinTwo.numericalRadius = 0 := by
  rw [numericalRadius_def, numericalRange_skewRotFinTwo, Set.image_singleton, norm_zero,
    csSup_singleton]

/-- Over `ℝ`, a nonzero bounded operator on `EuclideanSpace ℝ (Fin 2)` can have vanishing numerical
radius, showing that `numericalRadius_eq_zero_iff` fails over `ℝ`. -/
theorem exists_ne_zero_numericalRadius_eq_zero_real :
    ∃ R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      R ≠ 0 ∧ R.numericalRadius = 0 :=
  ⟨skewRotFinTwo, skewRotFinTwo_ne_zero, numericalRadius_skewRotFinTwo⟩

/-! ### Toeplitz–Hausdorff Convexity -/

section ToeplitzHausdorff

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma exists_unit_inner_apply_self_eq_of_zero_one (A : E →L[𝕜] E)
    {u₀ u₁ : E} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (hA₀ : ⟪u₀, A u₀⟫_𝕜 = 0) (hA₁ : ⟪u₁, A u₁⟫_𝕜 = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x : E, ‖x‖ = 1 ∧ ⟪x, A x⟫_𝕜 = (t : 𝕜) := by
  set γ : 𝕜 := ⟪u₀, A u₁⟫_𝕜 - star ⟪u₁, A u₀⟫_𝕜
  obtain ⟨ω, hω_norm, hω_mul⟩ := RCLike.exists_norm_eq_mul_self γ
  have hω_star : ω * star ω = 1 := by
    rw [RCLike.star_def, RCLike.mul_conj, hω_norm, RCLike.ofReal_one, one_pow]
  set v₁ : E := ω • u₁
  have hv₁ : ‖v₁‖ = 1 := by rw [norm_smul, hω_norm, hu₁, one_mul]
  have hAv₁ : ⟪v₁, A v₁⟫_𝕜 = 1 := by
    rw [map_smul, inner_smul_left, inner_smul_right, hA₁, mul_one, ← RCLike.star_def,
      mul_comm (star ω) ω, hω_star]
  set cross : 𝕜 := ⟪u₀, A v₁⟫_𝕜 + ⟪v₁, A u₀⟫_𝕜
  have hcross_real : (RCLike.re cross : 𝕜) = cross := by
    refine RCLike.conj_eq_iff_re.mp ?_
    rw [← RCLike.star_def, ← sub_eq_zero]
    have hdiff : star cross - cross = star (ω * γ) - ω * γ := by
      simp only [cross, v₁, map_smul, inner_smul_right, inner_smul_left, RCLike.star_def,
        map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      simp only [← RCLike.star_def, star_star, γ, star_sub]; ring
    rw [hdiff, ← hω_mul, RCLike.star_def, RCLike.conj_ofReal, sub_self]
  set r : ℝ := RCLike.re cross
  set w : ℝ → E := fun s ↦ ((1 - s : ℝ) : 𝕜) • u₀ + (s : 𝕜) • v₁
  have hw_ne : ∀ s : ℝ, w s ≠ 0 := fun s hws ↦ by
    by_cases hs : s = 0
    · have hu0 : u₀ = 0 := by simpa [w, hs] using hws
      exact absurd hu₀ (by rw [hu0, norm_zero]; exact zero_ne_one)
    · have hsK : (s : 𝕜) ≠ 0 := by exact_mod_cast hs
      have h1 : (s : 𝕜) • v₁ = (-(1 - s : ℝ) : 𝕜) • u₀ := by
        rw [show (s : 𝕜) • v₁ = w s - ((1 - s : ℝ) : 𝕜) • u₀ by simp [w], hws, zero_sub, neg_smul]
      have hv₁_eq : v₁ = ((s : 𝕜)⁻¹ * (-(1 - s : ℝ) : 𝕜)) • u₀ := by
        rw [← one_smul 𝕜 v₁, ← inv_mul_cancel₀ hsK, ← smul_smul, h1, smul_smul]
      exact one_ne_zero <| by
        rw [← hAv₁, hv₁_eq]; simp [map_smul, inner_smul_left, inner_smul_right, hA₀]
  have hw_quad : ∀ s : ℝ, ⟪w s, A (w s)⟫_𝕜 = (((1 - s) * s * r + s ^ 2 : ℝ) : 𝕜) := fun s ↦ by
    have hexp : ⟪w s, A (w s)⟫_𝕜 = ((1 - s : ℝ) : 𝕜) ^ 2 * ⟪u₀, A u₀⟫_𝕜 +
        ((1 - s : ℝ) : 𝕜) * (s : 𝕜) * cross + (s : 𝕜) ^ 2 * ⟪v₁, A v₁⟫_𝕜 := by
      simp only [w, cross, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_ofReal]; ring
    rw [hexp, hA₀, hAv₁, ← hcross_real]
    simp only [RCLike.ofReal_add, RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_pow,
      RCLike.ofReal_one]; ring
  set f : ℝ → ℝ := fun s ↦ ((1 - s) * s * r + s ^ 2) / ‖w s‖ ^ 2
  have hw_cont : Continuous w := by fun_prop
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (hw_cont.norm.pow 2).continuousOn fun s _ ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw_ne s))
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f, w, hv₁]
  obtain ⟨s, -, hfs⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf_cont (by rwa [hf0, hf1])
  refine ⟨unitNormalize 𝕜 (w s), norm_unitNormalize (hw_ne s), ?_⟩
  have hnorm_ne : (‖w s‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hw_ne s)
  have hquad_s := inner_apply_self_unitNormalize A (w s)
  rw [hw_quad s] at hquad_s
  have hfs_coe : (t : 𝕜) = (((1 - s) * s * r + s ^ 2 : ℝ) : 𝕜) / ((‖w s‖ : 𝕜) ^ 2) := by
    rw [← hfs]; simp only [f, RCLike.ofReal_div, RCLike.ofReal_pow]
  rw [hfs_coe, eq_div_iff (pow_ne_zero 2 hnorm_ne), mul_comm]
  exact hquad_s.symm

/-- **Toeplitz–Hausdorff convexity theorem**: for every bounded linear operator `T : E →L[𝕜] E`
on a normed inner product space over `ℝ` or `ℂ`, `T.numericalRange` is convex over `ℝ`. -/
theorem convex_numericalRange (T : E →L[𝕜] E) : Convex ℝ T.numericalRange := by
  intro z₀ hz₀ z₁ hz₁ a b ha hb hab
  obtain ⟨u₀, hu₀, rfl⟩ := mem_numericalRange_iff.mp hz₀
  obtain ⟨u₁, hu₁, rfl⟩ := mem_numericalRange_iff.mp hz₁
  by_cases hz : ⟪u₀, T u₀⟫_𝕜 = ⟪u₁, T u₁⟫_𝕜
  · rw [hz, ← add_smul, hab, one_smul]
    exact T.inner_apply_self_mem_numericalRange hu₁
  · set z₀' : 𝕜 := ⟪u₀, T u₀⟫_𝕜
    set z₁' : 𝕜 := ⟪u₁, T u₁⟫_𝕜
    have hsub_ne : z₁' - z₀' ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    set A : E →L[𝕜] E := (z₁' - z₀')⁻¹ • (T - z₀' • (1 : E →L[𝕜] E))
    have hA_unit : ∀ x : E, ‖x‖ = 1 → ⟪x, A x⟫_𝕜 = (z₁' - z₀')⁻¹ * (⟪x, T x⟫_𝕜 - z₀') :=
      fun x hx ↦ by
        simp only [A, smul_apply, sub_apply, one_def, id_apply, inner_smul_right, inner_sub_right]
        rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, mul_one]
    have hA₀ : ⟪u₀, A u₀⟫_𝕜 = 0 := by rw [hA_unit u₀ hu₀]; simp [z₀']
    have hA₁ : ⟪u₁, A u₁⟫_𝕜 = 1 := by rw [hA_unit u₁ hu₁, inv_mul_cancel₀ hsub_ne]
    obtain ⟨x, hx, hAx⟩ := exists_unit_inner_apply_self_eq_of_zero_one A hu₀ hu₁ hA₀ hA₁
      ⟨hb, by linarith⟩
    refine mem_numericalRange_iff.mpr ⟨x, hx, ?_⟩
    have hTx : ⟪x, T x⟫_𝕜 = z₀' + (z₁' - z₀') * ⟪x, A x⟫_𝕜 := by
      rw [hA_unit x hx, mul_inv_cancel_left₀ hsub_ne, add_sub_cancel]
    rw [hTx, hAx, show a = 1 - b by linarith, RCLike.real_smul_eq_coe_mul,
      RCLike.real_smul_eq_coe_mul, RCLike.ofReal_sub, RCLike.ofReal_one]
    ring

/-! ### Fujii–Kubo Rank-One Formula and Jordan Shift Sharpness Witness -/

/-- **Fujii–Kubo rank-one numerical radius formula**: for all `x, y : E`, the rank-one operator
`InnerProductSpace.rankOne 𝕜 x y` has numerical radius `(‖x‖ * ‖y‖ + ‖⟪y, x⟫_𝕜‖) / 2`. -/
@[simp] theorem numericalRadius_rankOne (x y : E) :
    (InnerProductSpace.rankOne 𝕜 x y).numericalRadius = (‖x‖ * ‖y‖ + ‖⟪y, x⟫_𝕜‖) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff (by positivity)]
    intro z hz
    rw [InnerProductSpace.rankOne_apply, inner_smul_right]
    have hb := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := 𝕜) y x z
    rwa [hz, one_pow, mul_one, mul_comm ‖y‖ ‖x‖] at hb
  · by_cases hx : x = 0
    · rw [hx, map_zero, zero_apply, numericalRadius_zero (𝕜 := 𝕜) (E := E), norm_zero,
        inner_zero_right, norm_zero]; norm_num
    · by_cases hy : y = 0
      · rw [hy, map_zero, numericalRadius_zero (𝕜 := 𝕜) (E := E), norm_zero,
          inner_zero_left, norm_zero]; norm_num
      · set α : 𝕜 := ⟪y, x⟫_𝕜
        obtain ⟨ω, hω_norm, hω_mul⟩ := RCLike.exists_norm_eq_mul_self α
        have hω_star : ω * star ω = 1 := by
          rw [RCLike.star_def, RCLike.mul_conj, hω_norm, RCLike.ofReal_one, one_pow]
        set s : ℝ := ‖x‖ * ‖y‖ + ‖α‖
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hs_pos : 0 < s := by positivity
        set z : E := (‖x‖ : 𝕜) • y + ((‖y‖ : 𝕜) * ω) • x
        have hyz : ⟪y, z⟫_𝕜 = ((‖y‖ * s : ℝ) : 𝕜) := by
          simp only [z, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
          rw [show (‖x‖ : 𝕜) * (‖y‖ : 𝕜) ^ 2 + (‖y‖ : 𝕜) * ω * α =
              (‖x‖ : 𝕜) * (‖y‖ : 𝕜) ^ 2 + (‖y‖ : 𝕜) * (ω * α) by ring, ← hω_mul]
          simp only [s, RCLike.ofReal_mul, RCLike.ofReal_add]; ring
        have hωzx : ω * ⟪z, x⟫_𝕜 = ((‖x‖ * s : ℝ) : 𝕜) := by
          rw [show z = (‖x‖ : 𝕜) • y + ((‖y‖ : 𝕜) * ω) • x from rfl,
            inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_ofReal,
            map_mul, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
            show ω * ((‖x‖ : 𝕜) * α + (‖y‖ : 𝕜) * conj ω * (‖x‖ : 𝕜) ^ 2) =
              (‖x‖ : 𝕜) * (ω * α) + (‖y‖ : 𝕜) * (ω * star ω) * (‖x‖ : 𝕜) ^ 2 by
              rw [RCLike.star_def]; ring,
            ← hω_mul, hω_star]
          simp only [s, RCLike.ofReal_mul, RCLike.ofReal_add]; ring
        have hzx_norm : ‖⟪z, x⟫_𝕜‖ = ‖x‖ * s := by
          rw [← one_mul ‖⟪z, x⟫_𝕜‖, ← hω_norm, ← norm_mul, hωzx,
            RCLike.norm_ofReal, abs_of_pos (mul_pos hx_pos hs_pos)]
        have hyz_norm : ‖⟪y, z⟫_𝕜‖ = ‖y‖ * s := by
          rw [hyz, RCLike.norm_ofReal, abs_of_pos (mul_pos hy_pos hs_pos)]
        have hz_sq : ‖z‖ ^ 2 = 2 * ‖x‖ * ‖y‖ * s := by
          have hzz : ⟪z, z⟫_𝕜 = ((2 * ‖x‖ * ‖y‖ * s : ℝ) : 𝕜) := by
            calc ⟪z, z⟫_𝕜 = ⟪z, (‖x‖ : 𝕜) • y + ((‖y‖ : 𝕜) * ω) • x⟫_𝕜 := rfl
              _ = ((2 * ‖x‖ * ‖y‖ * s : ℝ) : 𝕜) := by
                rw [inner_add_right, inner_smul_right, inner_smul_right, ← inner_conj_symm z y,
                  mul_assoc, hyz, hωzx, RCLike.conj_ofReal]
                simp only [RCLike.ofReal_mul, RCLike.ofReal_ofNat]; ring
          rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) z, hzz, RCLike.ofReal_re]
        have hq := (InnerProductSpace.rankOne 𝕜 x y).norm_inner_apply_self_le_numericalRadius z
        rw [InnerProductSpace.rankOne_apply, inner_smul_right, norm_mul, hyz_norm, hzx_norm,
          show (‖y‖ * s) * (‖x‖ * s) = (s / 2) * ‖z‖ ^ 2 by rw [hz_sq]; ring] at hq
        exact le_of_mul_le_mul_right hq (by rw [hz_sq]; positivity)

end ToeplitzHausdorff

/-- The `2 × 2` nilpotent Jordan shift `e₀ ⊗ e₁^*` on `EuclideanSpace ℂ (Fin 2)`, achieving
equality `‖J‖ = 2 * J.numericalRadius`. -/
noncomputable def jordanShiftFinTwo :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

lemma jordanShiftFinTwo_def :
    jordanShiftFinTwo =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := rfl

/-- The `2 × 2` nilpotent Jordan shift `jordanShiftFinTwo` has operator norm `1`. -/
@[simp] theorem norm_jordanShiftFinTwo : ‖jordanShiftFinTwo‖ = 1 := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  rw [jordanShiftFinTwo_def, InnerProductSpace.norm_rankOne, horth.1 0, horth.1 1, mul_one]

/-- The `2 × 2` nilpotent Jordan shift `jordanShiftFinTwo` is nonzero. -/
lemma jordanShiftFinTwo_ne_zero : jordanShiftFinTwo ≠ 0 :=
  fun h ↦ by simpa [h] using norm_jordanShiftFinTwo

/-- The `2 × 2` nilpotent Jordan shift `jordanShiftFinTwo` has numerical radius `1 / 2`. -/
@[simp] theorem numericalRadius_jordanShiftFinTwo : jordanShiftFinTwo.numericalRadius = 1 / 2 := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h10 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single 0 1⟫_ℂ = 0 :=
    horth.2 (by decide)
  rw [jordanShiftFinTwo_def, numericalRadius_rankOne, horth.1 0, horth.1 1, h10, norm_zero]
  norm_num

/-- The numerical radius of `jordanShiftFinTwo` is strictly below its norm (`1 / 2 < 1`). -/
lemma numericalRadius_jordanShiftFinTwo_lt_norm :
    jordanShiftFinTwo.numericalRadius < ‖jordanShiftFinTwo‖ := by
  rw [numericalRadius_jordanShiftFinTwo, norm_jordanShiftFinTwo]; norm_num

/-- Sharpness of `opNorm_le_two_mul_numericalRadius` on `EuclideanSpace ℂ (Fin 2)`: there exists a
nonzero bounded linear operator `T` with `‖T‖ = 2 * T.numericalRadius`. -/
theorem exists_opNorm_eq_two_mul_numericalRadius :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T ≠ 0 ∧ ‖T‖ = 2 * T.numericalRadius :=
  ⟨jordanShiftFinTwo, jordanShiftFinTwo_ne_zero, by
    rw [norm_jordanShiftFinTwo, numericalRadius_jordanShiftFinTwo]; norm_num⟩

end ContinuousLinearMap

namespace IsSelfAdjoint

/-- On a complete Hilbert space, every self-adjoint bounded linear operator `T : E →L[𝕜] E`
satisfies `T.numericalRadius = ‖T‖`. -/
theorem numericalRadius_eq_opNorm {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) :
    T.numericalRadius = ‖T‖ :=
  T.numericalRadius_eq_opNorm_of_isSymmetric hT.isSymmetric

end IsSelfAdjoint
