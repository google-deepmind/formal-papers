module

public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame

/-!
# Scalable Frames: Definitions, Invariance, Synthesis Rows, and Gram Criteria

Foundations of finite-indexed scalable and strictly scalable frames in inner product spaces over
`𝕜` (`[RCLike 𝕜]`): scaling predicates, quadratic-form and rank-one positive-cone
characterizations, norm and trace laws for Parseval scalings, isometric/unitary/permutation/
rescaling invariance, orthogonal-subspace assembly, synthesis-row weighted orthonormality,
Gram-operator and Gram-matrix idempotency criteria, Han--Larson scaled orthogonal-projection
realization, and the Gram-squared normal-equation characterization.

## Main declarations & source correspondence

* `def:scalable-frame-basic-predicates` & `prop:scalable-frame-basic-invariance`:
  `FiniteFrame.IsScalable`, `FiniteFrame.isScalable_def`, `FiniteFrame.isScalable_iff`,
  `FiniteFrame.IsStrictlyScalable`, `FiniteFrame.isStrictlyScalable_def`,
  `FiniteFrame.isStrictlyScalable_iff`, `FiniteFrame.IsStrictlyScalable.isScalable`,
  `FiniteFrame.IsScalable.isFrame`, `FiniteFrame.IsTight.isStrictlyScalable`,
  `FiniteFrame.IsTight.isScalable`, `FiniteFrame.IsParseval.isStrictlyScalable`,
  `FiniteFrame.IsParseval.isScalable`, `OrthonormalBasis.isStrictlyScalable`,
  `OrthonormalBasis.isScalable`, `FiniteFrame.sum_rankOne_eq_one_iff_sum_norm_inner_sq`,
  `FiniteFrame.isScalable_iff_exists_nonneg_sum_norm_inner_sq`,
  `FiniteFrame.isStrictlyScalable_iff_exists_pos_sum_norm_inner_sq`,
  `FiniteFrame.isScalable_iff_exists_scalar`, `FiniteFrame.isScalable_iff_exists_real`,
  `FiniteFrame.isStrictlyScalable_iff_exists_ne_zero`,
  `FiniteFrame.isScalable_iff_exists_nonneg_sum_smul_rankOne`,
  `FiniteFrame.isStrictlyScalable_iff_exists_pos_sum_smul_rankOne`,
  `FiniteFrame.isScalable_iff_exists_nonneg_sum_inner_smul`,
  `FiniteFrame.isStrictlyScalable_iff_exists_pos_sum_inner_smul`,
  `FiniteFrame.isScalable_iff_exists_nonneg_frameOp`,
  `FiniteFrame.isStrictlyScalable_iff_exists_pos_frameOp`,
  `FiniteFrame.norm_le_one_of_isParseval`, `FiniteFrame.inner_eq_zero_of_isParseval_norm_eq_one`,
  `FiniteFrame.IsParseval.scaling_mul_norm_le_one`, `FiniteFrame.IsParseval.scaling_le_inv_norm`,
  `FiniteFrame.IsParseval.abs_scaling_eq_one_iff_inner_eq_zero`,
  `FiniteFrame.IsParseval.sum_scaling_sq_mul_norm_sq_eq_finrank`,
  `FiniteFrame.IsParseval.sum_scaling_sq_eq_finrank`,
  `FiniteFrame.isScalable_comp_linearIsometryEquiv_iff`,
  `FiniteFrame.isStrictlyScalable_comp_linearIsometryEquiv_iff`,
  `FiniteFrame.isScalable_comp_unitary_iff`,
  `FiniteFrame.isStrictlyScalable_comp_unitary_iff`,
  `FiniteFrame.isScalable_comp_equiv_iff`, `FiniteFrame.isStrictlyScalable_comp_equiv_iff`,
  `FiniteFrame.isScalable_smul_iff`, `FiniteFrame.isStrictlyScalable_smul_iff`,
  `FiniteFrame.isScalable_normalize_iff`, `FiniteFrame.isStrictlyScalable_normalize_iff`,
  `FiniteFrame.isScalable_sum_elim_of_orthogonal`,
  `FiniteFrame.isStrictlyScalable_sum_elim_of_orthogonal`.
* `thm:scalable-frame-basic-gram`:
  `FiniteFrame.isScalable_iff_exists_nonneg_sum_frameRow`,
  `FiniteFrame.isScalable_iff_exists_nonneg_orthonormal_frameRow`,
  `FiniteFrame.isParseval_iff_span_range_eq_top_and_gramOperator_idempotent`,
  `FiniteFrame.isParseval_iff_gramOperator_idempotent_and_sum_norm_sq`,
  `FiniteFrame.isParseval_iff_gramOperator_idempotent_and_finrank_range`,
  `FiniteFrame.isScalable_iff_exists_nonneg_diagonal_mul_gram_idempotent`,
  `FiniteFrame.isScalable_iff_exists_starProjection_linearIsometry`,
  `FiniteFrame.sum_mul_norm_inner_sq_eq_norm_sq_of_isParseval_smul`,
  `FiniteFrame.isScalable_iff_exists_nonneg_gramSq_of_id_mem_span_rankOne`.

## References

* Peter G. Casazza, Laura De Carli, Tin T. Tran, *Piecewise scalable frames*, arXiv:2203.12678
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace InnerProduct

namespace FiniteFrame

/-! ### Scalable and Strictly Scalable Frame Predicates -/

section ScalablePredicates

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A finite family `Φ : ι → E` is **scalable** over `𝕜` if there exist nonnegative real scalars
`c : ι → ℝ` (`∀ i, 0 ≤ c i`) such that `fun i ↦ (c i : 𝕜) • Φ i` is a Parseval frame over `𝕜`. -/
def IsScalable (Φ : ι → E) : Prop :=
  ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsScalable`. -/
theorem isScalable_def (Φ : ι → E) :
    IsScalable 𝕜 Φ =
      (∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) := rfl

/-- Characterization of `FiniteFrame.IsScalable`. -/
@[simp, grind =]
theorem isScalable_iff {Φ : ι → E} :
    IsScalable 𝕜 Φ ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) := Iff.rfl

variable (𝕜) in
/-- A finite family `Φ : ι → E` is **strictly scalable** over `𝕜` if there exist strictly positive
real scalars `c : ι → ℝ` (`∀ i, 0 < c i`) such that `fun i ↦ (c i : 𝕜) • Φ i` is a Parseval frame
over `𝕜`. -/
def IsStrictlyScalable (Φ : ι → E) : Prop :=
  ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsStrictlyScalable`. -/
theorem isStrictlyScalable_def (Φ : ι → E) :
    IsStrictlyScalable 𝕜 Φ =
      (∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) := rfl

/-- Characterization of `FiniteFrame.IsStrictlyScalable`. -/
@[simp, grind =]
theorem isStrictlyScalable_iff {Φ : ι → E} :
    IsStrictlyScalable 𝕜 Φ ↔
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) := Iff.rfl

/-- Every strictly scalable family is scalable. -/
theorem IsStrictlyScalable.isScalable {Φ : ι → E} (h : IsStrictlyScalable 𝕜 Φ) :
    IsScalable 𝕜 Φ := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun i ↦ (hc i).le, hp⟩

private lemma norm_inner_real_smul_sq (r : ℝ) (u x : E) :
    ‖⟪(r : 𝕜) • u, x⟫_𝕜‖ ^ 2 = r ^ 2 * ‖⟪u, x⟫_𝕜‖ ^ 2 := by
  rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

/-- Every scalable finite family is a finite frame. -/
theorem IsScalable.isFrame {Φ : ι → E} (h : IsScalable 𝕜 Φ) : IsFrame 𝕜 Φ := by
  obtain ⟨c, _, hp⟩ := h
  let M : ℝ := 1 + ∑ i : ι, c i ^ 2
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let B : ℝ := max M⁻¹ (∑ i : ι, ‖Φ i‖ ^ 2)
  refine ⟨M⁻¹, B, inv_pos.mpr hM, le_max_left _ _, fun x ↦ ⟨?_, ?_⟩⟩
  · have hx : ‖x‖ ^ 2 = ∑ i, c i ^ 2 * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := by
      rw [← isParseval_iff.mp hp x]
      refine Finset.sum_congr rfl fun i _ ↦ norm_inner_real_smul_sq (c i) (Φ i) x
    have hle : ∑ i, c i ^ 2 * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ M * ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hci : c i ^ 2 ≤ M := by
        have hle_sum : c i ^ 2 ≤ ∑ j : ι, c j ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ i)
        linarith
      exact mul_le_mul_of_nonneg_right hci (sq_nonneg _)
    rw [← hx] at hle
    exact (inv_mul_le_iff₀ hM).mpr hle
  · have hcs : ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 ≤ (∑ i, ‖Φ i‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (Φ i) x) 2).trans_eq
        (mul_pow _ _ 2)
    exact hcs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Every `A`-tight frame is strictly scalable via the constant scaling `(√A)⁻¹`. -/
theorem IsTight.isStrictlyScalable {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) :
    IsStrictlyScalable 𝕜 Φ := by
  have hsq : 0 < Real.sqrt A := Real.sqrt_pos.mpr h.pos
  refine ⟨fun _ ↦ (Real.sqrt A)⁻¹, fun _ ↦ inv_pos.mpr hsq, fun x ↦ ?_⟩
  dsimp only
  have hsum : ∑ i, ‖⟪(((Real.sqrt A)⁻¹ : ℝ) : 𝕜) • Φ i, x⟫_𝕜‖ ^ 2 =
      A⁻¹ * ∑ i, ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_inner_real_smul_sq ((Real.sqrt A)⁻¹) (Φ i) x, inv_pow, Real.sq_sqrt h.pos.le]
  rw [hsum, h.sum_norm_inner_sq x, ← mul_assoc, inv_mul_cancel₀ h.pos.ne', one_mul]

/-- Every `A`-tight frame is scalable. -/
theorem IsTight.isScalable {A : ℝ} {Φ : ι → E} (h : IsTight 𝕜 A Φ) : IsScalable 𝕜 Φ :=
  h.isStrictlyScalable.isScalable

/-- Every Parseval frame is strictly scalable. -/
theorem IsParseval.isStrictlyScalable {Φ : ι → E} (h : IsParseval 𝕜 Φ) :
    IsStrictlyScalable 𝕜 Φ :=
  h.isTight.isStrictlyScalable

/-- Every Parseval frame is scalable. -/
theorem IsParseval.isScalable {Φ : ι → E} (h : IsParseval 𝕜 Φ) : IsScalable 𝕜 Φ :=
  h.isStrictlyScalable.isScalable

/-- Every finite orthonormal basis is strictly scalable. -/
theorem _root_.OrthonormalBasis.isStrictlyScalable (b : OrthonormalBasis ι 𝕜 E) :
    IsStrictlyScalable 𝕜 (⇑b) :=
  (isParseval_orthonormalBasis b).isStrictlyScalable

/-- Every finite orthonormal basis is scalable. -/
theorem _root_.OrthonormalBasis.isScalable (b : OrthonormalBasis ι 𝕜 E) :
    IsScalable 𝕜 (⇑b) :=
  b.isStrictlyScalable.isScalable

private lemma sum_rankOne_isSymmetric (w : ι → ℝ) (Φ : ι → E) :
    (∑ i : ι, (w i : 𝕜) • (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap).IsSymmetric :=
  LinearMap.isSymmetric_sum Finset.univ fun i _ ↦
    (InnerProductSpace.isSymmetric_rankOne_self (Φ i)).smul (RCLike.conj_ofReal (w i))

/-- Equivalence between `∑ i, (w i : 𝕜) • rankOne 𝕜 (Φ i) (Φ i) = 1` and the quadratic-form
Parseval identity `∑ i, w i * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2`. -/
theorem sum_rankOne_eq_one_iff_sum_norm_inner_sq (w : ι → ℝ) (Φ : ι → E) :
    ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1 ↔
      ∀ x : E, ∑ i : ι, w i * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsym : (∑ i : ι, (w i : 𝕜) • (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap -
      LinearMap.id).IsSymmetric :=
    (sum_rankOne_isSymmetric w Φ).sub LinearMap.IsSymmetric.id
  have hquad : ∀ x : E,
      RCLike.re ⟪(∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) - 1) x, x⟫_𝕜 =
        (∑ i : ι, w i * ‖⟪Φ i, x⟫_𝕜‖ ^ 2) - ‖x‖ ^ 2 := fun x ↦ by
    simp only [sub_apply, sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
      one_apply_eq_self, inner_sub_left, sum_inner, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, map_sub, map_sum, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.conj_mul, RCLike.re_ofReal_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx := hquad x
    rw [h, sub_self, zero_apply, inner_zero_left, map_zero] at hx
    linarith
  · rw [← sub_eq_zero]
    let D : E →L[𝕜] E := ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) - 1
    have hDsym : D.toLinearMap.IsSymmetric := by
      rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one,
        ContinuousLinearMap.toLinearMap_sum]
      simp_rw [ContinuousLinearMap.toLinearMap_smul]
      exact (sum_rankOne_isSymmetric w Φ).sub LinearMap.IsSymmetric.id
    apply ContinuousLinearMap.coe_injective
    change D.toLinearMap = 0
    refine hDsym.inner_map_self_eq_zero.mp fun x ↦ ?_
    rw [← hDsym.coe_re_inner_apply_self x]
    change (RCLike.re ⟪D x, x⟫_𝕜 : 𝕜) = 0
    have hx := hquad x
    change RCLike.re ⟪D x, x⟫_𝕜 = (∑ i, w i * ‖⟪Φ i, x⟫_𝕜‖ ^ 2) - ‖x‖ ^ 2 at hx
    rw [hx, h x, sub_self, RCLike.ofReal_zero]

/-- A finite family `Φ` is scalable over `𝕜` if and only if there exist nonnegative weights
`w : ι → ℝ` such that `∑ i, w i * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2` for every `x : E`. -/
theorem isScalable_iff_exists_nonneg_sum_norm_inner_sq {Φ : ι → E} :
    IsScalable 𝕜 Φ ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ x : E, ∑ i, w i * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := by
  constructor
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun i ↦ c i ^ 2, fun i ↦ sq_nonneg (c i), fun x ↦ ?_⟩
    rw [← isParseval_iff.mp hp x]
    refine Finset.sum_congr rfl fun i _ ↦ (norm_inner_real_smul_sq (c i) (Φ i) x).symm
  · rintro ⟨w, hw, hsum⟩
    refine ⟨fun i ↦ Real.sqrt (w i), fun i ↦ Real.sqrt_nonneg (w i), fun x ↦ ?_⟩
    rw [← hsum x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_inner_real_smul_sq, Real.sq_sqrt (hw i)]

/-- A finite family `Φ` is strictly scalable over `𝕜` if and only if there exist strictly positive
weights `w : ι → ℝ` such that `∑ i, w i * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2` for every `x : E`. -/
theorem isStrictlyScalable_iff_exists_pos_sum_norm_inner_sq {Φ : ι → E} :
    IsStrictlyScalable 𝕜 Φ ↔
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ x : E, ∑ i, w i * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 := by
  constructor
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun i ↦ c i ^ 2, fun i ↦ sq_pos_of_pos (hc i), fun x ↦ ?_⟩
    rw [← isParseval_iff.mp hp x]
    refine Finset.sum_congr rfl fun i _ ↦ (norm_inner_real_smul_sq (c i) (Φ i) x).symm
  · rintro ⟨w, hw, hsum⟩
    refine ⟨fun i ↦ Real.sqrt (w i), fun i ↦ Real.sqrt_pos.mpr (hw i), fun x ↦ ?_⟩
    rw [← hsum x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_inner_real_smul_sq, Real.sq_sqrt (hw i).le]

/-- Allowing arbitrary `𝕜`-scalars `c : ι → 𝕜` yields the same scalability predicate. -/
theorem isScalable_iff_exists_scalar {Φ : ι → E} :
    IsScalable 𝕜 Φ ↔ ∃ c : ι → 𝕜, IsParseval 𝕜 (fun i ↦ c i • Φ i) := by
  refine ⟨fun ⟨c, _, hp⟩ ↦ ⟨fun i ↦ (c i : 𝕜), hp⟩, fun ⟨c, hp⟩ ↦ ?_⟩
  refine ⟨fun i ↦ ‖c i‖, fun _ ↦ norm_nonneg _, fun x ↦ ?_⟩
  rw [← isParseval_iff.mp hp x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_inner_real_smul_sq, inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]

/-- Allowing arbitrary real scalars `c : ι → ℝ` (without a sign restriction) yields the same
scalability predicate. -/
theorem isScalable_iff_exists_real {Φ : ι → E} :
    IsScalable 𝕜 Φ ↔ ∃ c : ι → ℝ, IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) := by
  refine ⟨fun ⟨c, _, hp⟩ ↦ ⟨c, hp⟩, fun ⟨c, hp⟩ ↦ ?_⟩
  exact isScalable_iff_exists_scalar.mpr ⟨fun i ↦ (c i : 𝕜), hp⟩

/-- Allowing nonzero `𝕜`-scalars `c : ι → 𝕜` yields the same strict-scalability predicate. -/
theorem isStrictlyScalable_iff_exists_ne_zero {Φ : ι → E} :
    IsStrictlyScalable 𝕜 Φ ↔ ∃ c : ι → 𝕜, (∀ i, c i ≠ 0) ∧ IsParseval 𝕜 (fun i ↦ c i • Φ i) := by
  refine ⟨fun ⟨c, hc, hp⟩ ↦ ⟨fun i ↦ (c i : 𝕜), fun i ↦ RCLike.ofReal_ne_zero.mpr (hc i).ne', hp⟩,
    fun ⟨c, hc, hp⟩ ↦ ?_⟩
  refine ⟨fun i ↦ ‖c i‖, fun i ↦ norm_pos_iff.mpr (hc i), fun x ↦ ?_⟩
  rw [← isParseval_iff.mp hp x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_inner_real_smul_sq, inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]

/-- **Rank-one positive-cone characterization.** `Φ` is scalable if and only if `1 : E →L[𝕜] E`
lies in the nonnegative real cone generated by `InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)`. -/
theorem isScalable_iff_exists_nonneg_sum_smul_rankOne {Φ : ι → E} :
    IsScalable 𝕜 Φ ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
        ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1 := by
  rw [isScalable_iff_exists_nonneg_sum_norm_inner_sq]
  exact exists_congr fun w ↦ and_congr_right fun _ ↦
    (sum_rankOne_eq_one_iff_sum_norm_inner_sq w Φ).symm

/-- `Φ` is strictly scalable if and only if `1 : E →L[𝕜] E` is a strictly positive linear
combination of `InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)`. -/
theorem isStrictlyScalable_iff_exists_pos_sum_smul_rankOne {Φ : ι → E} :
    IsStrictlyScalable 𝕜 Φ ↔
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
        ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1 := by
  rw [isStrictlyScalable_iff_exists_pos_sum_norm_inner_sq]
  exact exists_congr fun w ↦ and_congr_right fun _ ↦
    (sum_rankOne_eq_one_iff_sum_norm_inner_sq w Φ).symm

/-- Weighted reconstruction characterization of `IsScalable`. -/
theorem isScalable_iff_exists_nonneg_sum_inner_smul {Φ : ι → E} :
    IsScalable 𝕜 Φ ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ x : E, ∑ i, (w i : 𝕜) • ⟪Φ i, x⟫_𝕜 • Φ i = x := by
  rw [isScalable_iff_exists_nonneg_sum_smul_rankOne]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  simp [ContinuousLinearMap.ext_iff]

/-- Weighted reconstruction characterization of `IsStrictlyScalable`. -/
theorem isStrictlyScalable_iff_exists_pos_sum_inner_smul {Φ : ι → E} :
    IsStrictlyScalable 𝕜 Φ ↔
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ x : E, ∑ i, (w i : 𝕜) • ⟪Φ i, x⟫_𝕜 • Φ i = x := by
  rw [isStrictlyScalable_iff_exists_pos_sum_smul_rankOne]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  simp [ContinuousLinearMap.ext_iff]

/-- Frame-operator characterization of `IsScalable` on a complete Hilbert space. -/
theorem isScalable_iff_exists_nonneg_frameOp [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {Φ : ι → E} :
    IsScalable 𝕜 Φ ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ frameOp 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) = 1 := by
  simp_rw [isScalable_iff, isParseval_iff_frameOp_eq_one]

/-- Frame-operator characterization of `IsStrictlyScalable` on a complete Hilbert space. -/
theorem isStrictlyScalable_iff_exists_pos_frameOp [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {Φ : ι → E} :
    IsStrictlyScalable 𝕜 Φ ↔
      ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ frameOp 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) = 1 := by
  simp_rw [isStrictlyScalable_iff, isParseval_iff_frameOp_eq_one]

/-- Every vector of a Parseval frame has norm at most `1`. -/
theorem norm_le_one_of_isParseval {Ψ : ι → E} (hΨ : IsParseval 𝕜 Ψ) (i : ι) : ‖Ψ i‖ ≤ 1 := by
  have hsum := isParseval_iff.mp hΨ (Ψ i)
  have hself : ‖Ψ i‖ ^ 4 ≤ ∑ j, ‖⟪Ψ j, Ψ i⟫_𝕜‖ ^ 2 := by
    have hsingle := Finset.single_le_sum (f := fun j ↦ ‖⟪Ψ j, Ψ i⟫_𝕜‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg _), ← pow_mul] at hsingle
    exact hsingle
  rw [hsum] at hself
  have hsq : ‖Ψ i‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖Ψ i‖]
  nlinarith [norm_nonneg (Ψ i)]

/-- A unit vector in a Parseval frame is orthogonal to every other vector of the frame. -/
theorem inner_eq_zero_of_isParseval_norm_eq_one {Ψ : ι → E} (hΨ : IsParseval 𝕜 Ψ)
    {i j : ι} (hi : ‖Ψ i‖ = 1) (hij : j ≠ i) : ⟪Ψ j, Ψ i⟫_𝕜 = 0 := by
  classical
  have hsum := isParseval_iff.mp hΨ (Ψ i)
  rw [hi, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), inner_self_eq_norm_sq_to_K, hi]
    at hsum
  simp only [one_pow, RCLike.ofReal_one, norm_one] at hsum
  have hrest : ∑ k ∈ Finset.univ.erase i, ‖⟪Ψ k, Ψ i⟫_𝕜‖ ^ 2 = 0 := by linarith
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrest j
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-- Every nonnegative scaling `c` of `Φ` satisfies `c i * ‖Φ i‖ ≤ 1` for all `i`. -/
theorem IsParseval.scaling_mul_norm_le_one {c : ι → ℝ} {Φ : ι → E} (hc : ∀ i, 0 ≤ c i)
    (hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) (i : ι) : c i * ‖Φ i‖ ≤ 1 := by
  have hle := norm_le_one_of_isParseval hp i
  rwa [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hc i)] at hle

/-- If `Φ i ≠ 0`, any nonnegative scaling satisfies `c i ≤ ‖Φ i‖⁻¹`. -/
theorem IsParseval.scaling_le_inv_norm {c : ι → ℝ} {Φ : ι → E} (hc : ∀ i, 0 ≤ c i)
    (hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) {i : ι} (hi : Φ i ≠ 0) :
    c i ≤ ‖Φ i‖⁻¹ := by
  have hpos : 0 < ‖Φ i‖ := norm_pos_iff.mpr hi
  rw [← one_div, le_div_iff₀ hpos]
  exact hp.scaling_mul_norm_le_one hc i

/-- For a unit-norm family scaled to a Parseval frame with nonzero weights `c j ≠ 0`, `|c i| = 1`
holds if and only if `Φ i` is orthogonal to every other `Φ j` (`j ≠ i`). -/
theorem IsParseval.abs_scaling_eq_one_iff_inner_eq_zero {c : ι → ℝ} {Φ : ι → E}
    (hunit : ∀ j, ‖Φ j‖ = 1) (hc : ∀ j, c j ≠ 0)
    (hp : IsParseval 𝕜 (fun j ↦ (c j : 𝕜) • Φ j)) (i : ι) :
    |c i| = 1 ↔ ∀ j, j ≠ i → ⟪Φ j, Φ i⟫_𝕜 = 0 := by
  classical
  constructor
  · intro hi j hij
    have hnorm : ‖(c i : 𝕜) • Φ i‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, hunit i, mul_one, hi]
    have h0 := inner_eq_zero_of_isParseval_norm_eq_one hp hnorm hij
    rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at h0
    rcases mul_eq_zero.mp h0 with hcj | hrest
    · exact False.elim ((hc j) (RCLike.ofReal_eq_zero.mp hcj))
    · rcases mul_eq_zero.mp hrest with hci | h
      · exact False.elim ((hc i) (RCLike.ofReal_eq_zero.mp hci))
      · exact h
  · intro horth
    have hx := isParseval_iff.mp hp (Φ i)
    rw [hunit i, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hx
    have hrest : ∑ j ∈ Finset.univ.erase i, ‖⟪(c j : 𝕜) • Φ j, Φ i⟫_𝕜‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [norm_inner_real_smul_sq, horth j (Finset.mem_erase.mp hj).1, norm_zero,
          zero_pow two_ne_zero, mul_zero]
    rw [hrest, add_zero, norm_inner_real_smul_sq] at hx
    have hself : ‖⟪Φ i, Φ i⟫_𝕜‖ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hunit i]
      norm_num
    rw [hself, one_pow, mul_one] at hx
    exact (abs_eq zero_le_one).mpr (sq_eq_one_iff.mp hx)

/-- In finite dimension, any scaling `c : ι → ℝ` of `Φ` satisfies
`∑ i, c i ^ 2 * ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ)`. -/
theorem IsParseval.sum_scaling_sq_mul_norm_sq_eq_finrank [FiniteDimensional 𝕜 E]
    {c : ι → ℝ} {Φ : ι → E} (hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) :
    ∑ i, c i ^ 2 * ‖Φ i‖ ^ 2 = (finrank 𝕜 E : ℝ) := by
  have htr := hp.sum_norm_sq_eq_finrank
  rw [← htr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]

/-- For a unit-norm family (`∀ i, ‖Φ i‖ = 1`), any scaling `c` satisfies
`∑ i, c i ^ 2 = (finrank 𝕜 E : ℝ)`. -/
theorem IsParseval.sum_scaling_sq_eq_finrank [FiniteDimensional 𝕜 E]
    {c : ι → ℝ} {Φ : ι → E} (hunit : ∀ i, ‖Φ i‖ = 1)
    (hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) :
    ∑ i, c i ^ 2 = (finrank 𝕜 E : ℝ) := by
  simpa [hunit] using hp.sum_scaling_sq_mul_norm_sq_eq_finrank

end ScalablePredicates

/-! ### Isometric, Unitary, Permutation, Rescaling, and Subspace Invariance -/

section Invariance

variable {𝕜 E F ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype ι] [Fintype ι']

/-- Scalability is invariant under any linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F`. -/
theorem isScalable_comp_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsScalable 𝕜 (fun i ↦ U (Φ i)) ↔ IsScalable 𝕜 Φ := by
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  have hfun : (fun i ↦ (c i : 𝕜) • U (Φ i)) = fun i ↦ U ((c i : 𝕜) • Φ i) := by
    funext i; rw [map_smul]
  rw [hfun]
  exact isParseval_comp_linearIsometryEquiv_iff U _

/-- Strict scalability is invariant under any linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F`. -/
theorem isStrictlyScalable_comp_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] F) (Φ : ι → E) :
    IsStrictlyScalable 𝕜 (fun i ↦ U (Φ i)) ↔ IsStrictlyScalable 𝕜 Φ := by
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  have hfun : (fun i ↦ (c i : 𝕜) • U (Φ i)) = fun i ↦ U ((c i : 𝕜) • Φ i) := by
    funext i; rw [map_smul]
  rw [hfun]
  exact isParseval_comp_linearIsometryEquiv_iff U _

/-- Scalability is invariant under any unitary operator on a complete Hilbert space. -/
theorem isScalable_comp_unitary_iff [CompleteSpace E] (U : unitary (E →L[𝕜] E)) (Φ : ι → E) :
    IsScalable 𝕜 (fun i ↦ (U : E →L[𝕜] E) (Φ i)) ↔ IsScalable 𝕜 Φ :=
  isScalable_comp_linearIsometryEquiv_iff (Unitary.linearIsometryEquiv U) Φ

/-- Strict scalability is invariant under any unitary operator on a complete Hilbert space. -/
theorem isStrictlyScalable_comp_unitary_iff [CompleteSpace E] (U : unitary (E →L[𝕜] E))
    (Φ : ι → E) :
    IsStrictlyScalable 𝕜 (fun i ↦ (U : E →L[𝕜] E) (Φ i)) ↔ IsStrictlyScalable 𝕜 Φ :=
  isStrictlyScalable_comp_linearIsometryEquiv_iff (Unitary.linearIsometryEquiv U) Φ

/-- Scalability is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isScalable_comp_equiv_iff (σ : ι' ≃ ι) (Φ : ι → E) :
    IsScalable 𝕜 (Φ ∘ σ) ↔ IsScalable 𝕜 Φ := by
  constructor
  · rintro ⟨c, hc, hp⟩
    refine ⟨c ∘ σ.symm, fun i ↦ hc _, ?_⟩
    rw [← isParseval_comp_equiv_iff σ]
    simpa [Function.comp_apply] using hp
  · rintro ⟨c, hc, hp⟩
    refine ⟨c ∘ σ, fun i ↦ hc _, ?_⟩
    rw [← isParseval_comp_equiv_iff σ] at hp
    simpa [Function.comp_apply] using hp

/-- Strict scalability is invariant under index reparametrization along `σ : ι' ≃ ι`. -/
theorem isStrictlyScalable_comp_equiv_iff (σ : ι' ≃ ι) (Φ : ι → E) :
    IsStrictlyScalable 𝕜 (Φ ∘ σ) ↔ IsStrictlyScalable 𝕜 Φ := by
  constructor
  · rintro ⟨c, hc, hp⟩
    refine ⟨c ∘ σ.symm, fun i ↦ hc _, ?_⟩
    rw [← isParseval_comp_equiv_iff σ]
    simpa [Function.comp_apply] using hp
  · rintro ⟨c, hc, hp⟩
    refine ⟨c ∘ σ, fun i ↦ hc _, ?_⟩
    rw [← isParseval_comp_equiv_iff σ] at hp
    simpa [Function.comp_apply] using hp

/-- Scalability is invariant under arbitrary individual nonzero rescaling `i ↦ a i • Φ i`. -/
theorem isScalable_smul_iff {a : ι → 𝕜} (ha : ∀ i, a i ≠ 0) (Φ : ι → E) :
    IsScalable 𝕜 (fun i ↦ a i • Φ i) ↔ IsScalable 𝕜 Φ := by
  rw [isScalable_iff_exists_scalar, isScalable_iff_exists_scalar]
  refine ⟨fun ⟨c, hp⟩ ↦ ⟨fun i ↦ c i * a i, ?_⟩, fun ⟨c, hp⟩ ↦ ⟨fun i ↦ c i * (a i)⁻¹, ?_⟩⟩
  · simpa [smul_smul] using hp
  · intro x
    rw [← isParseval_iff.mp hp x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (c i * (a i)⁻¹) • a i • Φ i = c i • Φ i := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ (ha i), mul_one]
    dsimp only
    rw [hi]

/-- Strict scalability is invariant under arbitrary individual nonzero rescaling `i ↦ a i • Φ i`.
-/
theorem isStrictlyScalable_smul_iff {a : ι → 𝕜} (ha : ∀ i, a i ≠ 0) (Φ : ι → E) :
    IsStrictlyScalable 𝕜 (fun i ↦ a i • Φ i) ↔ IsStrictlyScalable 𝕜 Φ := by
  rw [isStrictlyScalable_iff_exists_ne_zero, isStrictlyScalable_iff_exists_ne_zero]
  refine ⟨fun ⟨c, hc, hp⟩ ↦ ⟨fun i ↦ c i * a i, fun i ↦ mul_ne_zero (hc i) (ha i), ?_⟩,
    fun ⟨c, hc, hp⟩ ↦ ⟨fun i ↦ c i * (a i)⁻¹, fun i ↦ mul_ne_zero (hc i) (inv_ne_zero (ha i)),
      ?_⟩⟩
  · simpa [smul_smul] using hp
  · intro x
    rw [← isParseval_iff.mp hp x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (c i * (a i)⁻¹) • a i • Φ i = c i • Φ i := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ (ha i), mul_one]
    dsimp only
    rw [hi]

/-- A nowhere-zero family `Φ` is scalable if and only if its unit normalization is scalable. -/
theorem isScalable_normalize_iff {Φ : ι → E} (hΦ : ∀ i, Φ i ≠ 0) :
    IsScalable 𝕜 (fun i ↦ ((‖Φ i‖⁻¹ : ℝ) : 𝕜) • Φ i) ↔ IsScalable 𝕜 Φ :=
  isScalable_smul_iff (a := fun i ↦ ((‖Φ i‖⁻¹ : ℝ) : 𝕜))
    (fun i ↦ RCLike.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hΦ i)))) Φ

/-- A nowhere-zero family `Φ` is strictly scalable if and only if its unit normalization is
strictly scalable. -/
theorem isStrictlyScalable_normalize_iff {Φ : ι → E} (hΦ : ∀ i, Φ i ≠ 0) :
    IsStrictlyScalable 𝕜 (fun i ↦ ((‖Φ i‖⁻¹ : ℝ) : 𝕜) • Φ i) ↔ IsStrictlyScalable 𝕜 Φ :=
  isStrictlyScalable_smul_iff (a := fun i ↦ ((‖Φ i‖⁻¹ : ℝ) : 𝕜))
    (fun i ↦ RCLike.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hΦ i)))) Φ

private lemma sum_elim_isParseval_of_orthogonal (W : Submodule 𝕜 E) [W.HasOrthogonalProjection]
    {Φ : ι → W} {Ψ : ι' → Wᗮ} (hΦ : IsParseval 𝕜 Φ) (hΨ : IsParseval 𝕜 Ψ) :
    IsParseval 𝕜 (Sum.elim (fun i ↦ (Φ i : E)) (fun j ↦ (Ψ j : E))) := fun x ↦ by
  let xW : W := W.orthogonalProjectionOnto x
  let xO : Wᗮ := ⟨x - W.starProjection x, Submodule.sub_starProjection_mem_orthogonal x⟩
  have hdecomp : x = (xW : E) + (xO : E) := by
    simp only [xW, xO, Submodule.coe_orthogonalProjectionOnto_apply]
    exact (add_sub_cancel (W.starProjection x) x).symm
  have horth : ⟪(xW : E), (xO : E)⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal W (xO : E)).mp xO.property (xW : E) xW.property
  have hnorm_sq : ‖x‖ ^ 2 = ‖xW‖ ^ 2 + ‖xO‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (xW : E) (xO : E) horth
    rw [← hdecomp, ← pow_two, ← pow_two, ← pow_two] at h
    simpa only [Submodule.norm_coe] using h
  have h1 : ∀ i : ι, ⟪(Φ i : E), x⟫_𝕜 = ⟪Φ i, xW⟫_𝕜 := fun i ↦ by
    conv_lhs => rw [hdecomp]
    rw [inner_add_right, (Submodule.mem_orthogonal W (xO : E)).mp xO.property (Φ i : E)
        (Φ i).property,
      add_zero]
    rfl
  have h2 : ∀ j : ι', ⟪(Ψ j : E), x⟫_𝕜 = ⟪Ψ j, xO⟫_𝕜 := fun j ↦ by
    conv_lhs => rw [hdecomp]
    have h0 : ⟪(Ψ j : E), (xW : E)⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' W (Ψ j : E)).mp (Ψ j).property (xW : E) xW.property
    rw [inner_add_right, h0, zero_add]
    rfl
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hs1 : ∑ i : ι, ‖⟪(Φ i : E), x⟫_𝕜‖ ^ 2 = ‖xW‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ ↦ by rw [h1 i]), isParseval_iff.mp hΦ xW]
  have hs2 : ∑ j : ι', ‖⟪(Ψ j : E), x⟫_𝕜‖ ^ 2 = ‖xO‖ ^ 2 := by
    rw [Finset.sum_congr rfl (fun j _ ↦ by rw [h2 j]), isParseval_iff.mp hΨ xO]
  rw [hs1, hs2, ← hnorm_sq]

/-- If `W : Submodule 𝕜 E` admits an orthogonal projection, and `Φ : ι → W` and `Ψ : ι' → Wᗮ`
are scalable in `W` and `Wᗮ` respectively, then their disjoint union in `E` is scalable. -/
theorem isScalable_sum_elim_of_orthogonal (W : Submodule 𝕜 E) [W.HasOrthogonalProjection]
    {Φ : ι → W} {Ψ : ι' → Wᗮ} (hΦ : IsScalable 𝕜 Φ) (hΨ : IsScalable 𝕜 Ψ) :
    IsScalable 𝕜 (Sum.elim (fun i ↦ (Φ i : E)) (fun j ↦ (Ψ j : E))) := by
  obtain ⟨c, hc, hp⟩ := hΦ
  obtain ⟨d, hd, hq⟩ := hΨ
  refine ⟨Sum.elim c d, fun s ↦ Sum.casesOn s hc hd, ?_⟩
  have heq : (fun s : ι ⊕ ι' ↦ ((Sum.elim c d s : ℝ) : 𝕜) •
      Sum.elim (fun i ↦ (Φ i : E)) (fun j ↦ (Ψ j : E)) s) =
      Sum.elim (fun i ↦ (((c i : 𝕜) • Φ i : W) : E))
        (fun j ↦ (((d j : 𝕜) • Ψ j : Wᗮ) : E)) := by
    funext s; cases s <;> rfl
  rw [heq]
  exact sum_elim_isParseval_of_orthogonal W hp hq

/-- Strict-scalability version of `isScalable_sum_elim_of_orthogonal`. -/
theorem isStrictlyScalable_sum_elim_of_orthogonal (W : Submodule 𝕜 E) [W.HasOrthogonalProjection]
    {Φ : ι → W} {Ψ : ι' → Wᗮ} (hΦ : IsStrictlyScalable 𝕜 Φ) (hΨ : IsStrictlyScalable 𝕜 Ψ) :
    IsStrictlyScalable 𝕜 (Sum.elim (fun i ↦ (Φ i : E)) (fun j ↦ (Ψ j : E))) := by
  obtain ⟨c, hc, hp⟩ := hΦ
  obtain ⟨d, hd, hq⟩ := hΨ
  refine ⟨Sum.elim c d, fun s ↦ Sum.casesOn s hc hd, ?_⟩
  have heq : (fun s : ι ⊕ ι' ↦ ((Sum.elim c d s : ℝ) : 𝕜) •
      Sum.elim (fun i ↦ (Φ i : E)) (fun j ↦ (Ψ j : E)) s) =
      Sum.elim (fun i ↦ (((c i : 𝕜) • Φ i : W) : E))
        (fun j ↦ (((d j : 𝕜) • Ψ j : Wᗮ) : E)) := by
    funext s; cases s <;> rfl
  rw [heq]
  exact sum_elim_isParseval_of_orthogonal W hp hq

end Invariance

/-! ### Synthesis-Row, Gram-Operator, and Projection Criteria -/

section GramAndProjection

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- **Synthesis-row weighted orthonormality criterion.** With respect to any finite orthonormal
basis `b : OrthonormalBasis κ 𝕜 E`, `Φ` is scalable over `𝕜` if and only if there exist weights
`w : ι → ℝ` (`0 ≤ w i`) making the synthesis rows `frameRow b Φ` orthonormal under the `w`-weighted
inner product on `ι → 𝕜`. -/
theorem isScalable_iff_exists_nonneg_sum_frameRow {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ 𝕜 E) (Φ : ι → E) :
    IsScalable 𝕜 Φ ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ j k : κ,
        ∑ i : ι, (w i : 𝕜) * star (frameRow b Φ j i) * frameRow b Φ k i =
          if j = k then (1 : 𝕜) else 0 := by
  rw [isScalable_iff_exists_nonneg_sum_smul_rankOne]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  have hentry : ∀ j k : κ,
      ⟪b j, (∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)) (b k)⟫_𝕜 =
        ∑ i : ι, (w i : 𝕜) * star (frameRow b Φ j i) * frameRow b Φ k i := fun j k ↦ by
    simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right,
      frameRow_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.star_def, inner_conj_symm]
    ring
  refine ⟨fun h j k ↦ ?_, fun h ↦ ?_⟩
  · rw [← hentry j k, h, one_apply_eq_self]
    exact orthonormal_iff_ite.mp b.orthonormal j k
  · apply ContinuousLinearMap.coe_injective
    refine b.toBasis.ext fun k ↦ ?_
    refine b.repr.injective (PiLp.ext fun j ↦ ?_)
    rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, one_apply_eq_self, OrthonormalBasis.coe_toBasis,
      hentry j k, h j k, orthonormal_iff_ite.mp b.orthonormal j k]

/-- On a complete Hilbert space, `Φ` is scalable over `𝕜` if and only if some nonnegative real
rescaling `i ↦ (c i : 𝕜) • Φ i` has orthonormal synthesis rows `frameRow b`. -/
theorem isScalable_iff_exists_nonneg_orthonormal_frameRow [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ 𝕜 E) (Φ : ι → E) :
    IsScalable 𝕜 Φ ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ Orthonormal 𝕜 (frameRow b (fun i ↦ (c i : 𝕜) • Φ i)) := by
  simp_rw [isScalable_iff, isParseval_iff_orthonormal_frameRow b]

private lemma isParseval_iff_frameOperator_eq_id (Ψ : ι → E) :
    IsParseval 𝕜 Ψ ↔ TauCeti.frameOperator 𝕜 Ψ = LinearMap.id := by
  have hsym : (TauCeti.frameOperator 𝕜 Ψ - LinearMap.id).IsSymmetric :=
    (TauCeti.isSymmetric_frameOperator Ψ).sub LinearMap.IsSymmetric.id
  refine ⟨fun hp ↦ ?_, fun hid x ↦ ?_⟩
  · rw [← sub_eq_zero]
    refine hsym.inner_map_self_eq_zero.mp fun x ↦ ?_
    rw [← hsym.coe_re_inner_apply_self x, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
      map_sub, TauCeti.re_inner_frameOperator_apply_self, isParseval_iff.mp hp x,
      inner_self_eq_norm_sq, sub_self, RCLike.ofReal_zero]
  · rw [← TauCeti.re_inner_frameOperator_apply_self, hid, LinearMap.id_apply,
      inner_self_eq_norm_sq]

/-- **Gram-idempotency characterization (general Hilbert space).** A finite family `Ψ : ι → E`
is a Parseval frame if and only if it spans `E` and its Gram operator `TauCeti.gramOperator 𝕜 Ψ`
is idempotent. -/
theorem isParseval_iff_span_range_eq_top_and_gramOperator_idempotent (Ψ : ι → E) :
    IsParseval 𝕜 Ψ ↔
      Submodule.span 𝕜 (Set.range Ψ) = ⊤ ∧
        TauCeti.gramOperator 𝕜 Ψ ∘ₗ TauCeti.gramOperator 𝕜 Ψ = TauCeti.gramOperator 𝕜 Ψ := by
  rw [isParseval_iff_frameOperator_eq_id]
  constructor
  · intro hid
    refine ⟨?_, ?_⟩
    · rw [← TauCeti.range_synthesisMap, eq_top_iff]
      intro x _
      exact ⟨TauCeti.analysisMap 𝕜 Ψ x,
        (by simpa [TauCeti.frameOperator_def] using LinearMap.congr_fun hid x)⟩
    · rw [TauCeti.gramOperator_def, LinearMap.comp_assoc,
        ← LinearMap.comp_assoc (TauCeti.synthesisMap 𝕜 Ψ), ← TauCeti.frameOperator_def, hid,
        LinearMap.id_comp]
  · rintro ⟨hspan, hgram⟩
    have hinj : Function.Injective (TauCeti.analysisMap 𝕜 Ψ) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have h0 : ∀ i, ⟪Ψ i, x⟫_𝕜 = 0 := fun i ↦ by
        simpa [TauCeti.analysisMap_apply] using congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v i) hx
      have hmem : x ∈ Submodule.span 𝕜 (Set.range Ψ) := by rw [hspan]; trivial
      have hxx : ⟪x, x⟫_𝕜 = 0 := by
        refine Submodule.span_induction (p := fun w _ ↦ ⟪w, x⟫_𝕜 = 0) ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hmem
        rintro _ ⟨i, rfl⟩
        exact h0 i
      exact inner_self_eq_zero.mp hxx
    have hsurj : Function.Surjective (TauCeti.synthesisMap 𝕜 Ψ) :=
      LinearMap.range_eq_top.mp ((TauCeti.range_synthesisMap Ψ).trans hspan)
    ext x
    obtain ⟨a, rfl⟩ := hsurj x
    apply hinj
    have hg := LinearMap.congr_fun hgram a
    simpa [TauCeti.gramOperator_def, TauCeti.frameOperator_def] using hg

private lemma trace_frameOperator_eq_sum_norm_sq [FiniteDimensional 𝕜 E] (Ψ : ι → E) :
    LinearMap.trace 𝕜 E (TauCeti.frameOperator 𝕜 Ψ) = ∑ i : ι, (‖Ψ i‖ ^ 2 : 𝕜) := by
  have heq : TauCeti.frameOperator 𝕜 Ψ =
      ∑ i : ι, (InnerProductSpace.rankOne 𝕜 (Ψ i) (Ψ i)).toLinearMap := by
    ext x; simp [TauCeti.frameOperator_apply]
  rw [heq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K]

/-- **Gram-idempotency + trace characterization (finite dimension).** In finite dimension, `Ψ`
is a Parseval frame if and only if `TauCeti.gramOperator 𝕜 Ψ` is idempotent and
`∑ i, ‖Ψ i‖ ^ 2 = (finrank 𝕜 E : ℝ)`. -/
theorem isParseval_iff_gramOperator_idempotent_and_sum_norm_sq [FiniteDimensional 𝕜 E]
    (Ψ : ι → E) :
    IsParseval 𝕜 Ψ ↔
      TauCeti.gramOperator 𝕜 Ψ ∘ₗ TauCeti.gramOperator 𝕜 Ψ = TauCeti.gramOperator 𝕜 Ψ ∧
        ∑ i, ‖Ψ i‖ ^ 2 = (finrank 𝕜 E : ℝ) := by
  constructor
  · intro hp
    exact ⟨(isParseval_iff_span_range_eq_top_and_gramOperator_idempotent Ψ).mp hp |>.2,
      hp.sum_norm_sq_eq_finrank⟩
  · rintro ⟨hgram, hsum⟩
    have hidem : IsIdempotentElem (TauCeti.gramOperator 𝕜 Ψ) := by
      rw [IsIdempotentElem, Module.End.mul_eq_comp]
      exact hgram
    have htr_eq : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 ι) (TauCeti.gramOperator 𝕜 Ψ) =
        (finrank 𝕜 E : 𝕜) := by
      rw [TauCeti.gramOperator_def, LinearMap.trace_comp_comm', ← TauCeti.frameOperator_def,
        trace_frameOperator_eq_sum_norm_sq]
      have hcast := congrArg (fun r : ℝ ↦ (r : 𝕜)) hsum
      simpa only [RCLike.ofReal_sum, RCLike.ofReal_pow, RCLike.ofReal_natCast] using hcast
    rw [LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _ hidem)] at htr_eq
    have hfr_range : finrank 𝕜 (LinearMap.range (TauCeti.gramOperator 𝕜 Ψ)) = finrank 𝕜 E :=
      Nat.cast_injective htr_eq
    have hle_a : LinearMap.range (TauCeti.gramOperator 𝕜 Ψ) ≤
        LinearMap.range (TauCeti.analysisMap 𝕜 Ψ) := by
      rw [TauCeti.gramOperator_def, LinearMap.range_comp]
      exact LinearMap.map_le_range
    have hfr_le1 : finrank 𝕜 (LinearMap.range (TauCeti.gramOperator 𝕜 Ψ)) ≤
        finrank 𝕜 (LinearMap.range (TauCeti.analysisMap 𝕜 Ψ)) := Submodule.finrank_mono hle_a
    have hfr_le2 : finrank 𝕜 (LinearMap.range (TauCeti.analysisMap 𝕜 Ψ)) ≤ finrank 𝕜 E :=
      LinearMap.finrank_range_le (TauCeti.analysisMap 𝕜 Ψ)
    have hfr_eq : finrank 𝕜 (LinearMap.range (TauCeti.analysisMap 𝕜 Ψ)) = finrank 𝕜 E :=
      le_antisymm hfr_le2 (hfr_range ▸ hfr_le1)
    have hinj : Function.Injective (TauCeti.analysisMap 𝕜 Ψ) := by
      rw [← LinearMap.ker_eq_bot]
      have hker := LinearMap.finrank_range_add_finrank_ker (TauCeti.analysisMap 𝕜 Ψ)
      rw [hfr_eq, add_eq_left] at hker
      exact Submodule.finrank_eq_zero.mp hker
    have hspan : Submodule.span 𝕜 (Set.range Ψ) = ⊤ := by
      have : FiniteDimensional 𝕜 E := inferInstance
      have hcompl := (Submodule.span 𝕜 (Set.range Ψ)).orthogonal_orthogonal
      rw [← hcompl]
      suffices hbot : (Submodule.span 𝕜 (Set.range Ψ))ᗮ = ⊥ by
        rw [hbot, Submodule.bot_orthogonal_eq_top]
      rw [Submodule.eq_bot_iff]
      intro x hx
      apply hinj
      ext i
      rw [TauCeti.analysisMap_apply, map_zero, PiLp.zero_apply]
      exact (Submodule.mem_orthogonal _ _).mp hx (Ψ i) (Submodule.subset_span ⟨i, rfl⟩)
    exact (isParseval_iff_span_range_eq_top_and_gramOperator_idempotent Ψ).mpr ⟨hspan, hgram⟩

/-- **Gram-idempotency + rank characterization (finite dimension).** In finite dimension, `Ψ` is
a Parseval frame if and only if `TauCeti.gramOperator 𝕜 Ψ` is idempotent and its range has
dimension `finrank 𝕜 E`. -/
theorem isParseval_iff_gramOperator_idempotent_and_finrank_range [FiniteDimensional 𝕜 E]
    (Ψ : ι → E) :
    IsParseval 𝕜 Ψ ↔
      TauCeti.gramOperator 𝕜 Ψ ∘ₗ TauCeti.gramOperator 𝕜 Ψ = TauCeti.gramOperator 𝕜 Ψ ∧
        finrank 𝕜 (LinearMap.range (TauCeti.gramOperator 𝕜 Ψ)) = finrank 𝕜 E := by
  constructor
  · intro hp
    have ⟨hgram, hsum⟩ := (isParseval_iff_gramOperator_idempotent_and_sum_norm_sq Ψ).mp hp
    refine ⟨hgram, ?_⟩
    have hidem : IsIdempotentElem (TauCeti.gramOperator 𝕜 Ψ) := by
      rw [IsIdempotentElem, Module.End.mul_eq_comp]; exact hgram
    have htr : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 ι) (TauCeti.gramOperator 𝕜 Ψ) =
        (finrank 𝕜 (LinearMap.range (TauCeti.gramOperator 𝕜 Ψ)) : 𝕜) :=
      LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _ hidem)
    have htr' : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 ι) (TauCeti.gramOperator 𝕜 Ψ) =
        (finrank 𝕜 E : 𝕜) := by
      rw [TauCeti.gramOperator_def, LinearMap.trace_comp_comm', ← TauCeti.frameOperator_def,
        trace_frameOperator_eq_sum_norm_sq]
      have h' := congrArg (fun r : ℝ ↦ (r : 𝕜)) hsum
      simpa only [RCLike.ofReal_sum, RCLike.ofReal_pow, RCLike.ofReal_natCast] using h'
    exact Nat.cast_injective (htr.symm.trans htr')
  · rintro ⟨hgram, hfr⟩
    refine (isParseval_iff_gramOperator_idempotent_and_sum_norm_sq Ψ).mpr ⟨hgram, ?_⟩
    have hidem : IsIdempotentElem (TauCeti.gramOperator 𝕜 Ψ) := by
      rw [IsIdempotentElem, Module.End.mul_eq_comp]; exact hgram
    have htr := LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _ hidem)
    rw [hfr, TauCeti.gramOperator_def, LinearMap.trace_comp_comm', ← TauCeti.frameOperator_def,
      trace_frameOperator_eq_sum_norm_sq] at htr
    have hre := congrArg RCLike.re htr
    simpa only [RCLike.natCast_re, map_sum, ← RCLike.ofReal_pow, RCLike.ofReal_re] using hre

/-- **Scaled Gram-matrix projection criterion.** In finite dimension, `Φ` is scalable over `𝕜`
if and only if there exist `c : ι → ℝ` (`0 ≤ c i`) such that the diagonally scaled Gram matrix
`M = D_c * Matrix.gram 𝕜 Φ * D_c` satisfies `M * M = M` and `Matrix.trace M = finrank 𝕜 E`. -/
theorem isScalable_iff_exists_nonneg_diagonal_mul_gram_idempotent [FiniteDimensional 𝕜 E]
    [DecidableEq ι] (Φ : ι → E) :
    IsScalable 𝕜 Φ ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧
        let M := Matrix.diagonal (fun i ↦ (c i : 𝕜)) * Matrix.gram 𝕜 Φ *
          Matrix.diagonal (fun i ↦ (c i : 𝕜))
        M * M = M ∧ Matrix.trace M = (finrank 𝕜 E : 𝕜) := by
  simp_rw [isScalable_iff, isParseval_iff_gramOperator_idempotent_and_sum_norm_sq]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  let Ψ : ι → E := fun i ↦ (c i : 𝕜) • Φ i
  have hgram : Matrix.gram 𝕜 Ψ =
      Matrix.diagonal (fun i ↦ (c i : 𝕜)) * Matrix.gram 𝕜 Φ *
        Matrix.diagonal (fun i ↦ (c i : 𝕜)) := by
    ext i j
    simp only [Ψ, Matrix.gram_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq,
      inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
    ring
  have hidem : (TauCeti.gramOperator 𝕜 Ψ ∘ₗ TauCeti.gramOperator 𝕜 Ψ = TauCeti.gramOperator 𝕜 Ψ) ↔
      Matrix.gram 𝕜 Ψ * Matrix.gram 𝕜 Ψ = Matrix.gram 𝕜 Ψ := by
    rw [TauCeti.gramOperator_eq_toEuclideanLin_gram]
    have hmul : Matrix.toEuclideanLin (Matrix.gram 𝕜 Ψ) ∘ₗ
        Matrix.toEuclideanLin (Matrix.gram 𝕜 Ψ) =
        Matrix.toEuclideanLin (Matrix.gram 𝕜 Ψ * Matrix.gram 𝕜 Ψ) := by
      exact (Matrix.toLpLin_mul_same 2 (Matrix.gram 𝕜 Ψ) (Matrix.gram 𝕜 Ψ)).symm
    rw [hmul]
    exact ⟨fun h ↦ Matrix.toEuclideanLin.injective h, fun h ↦ by rw [h]⟩
  have htr : Matrix.trace (Matrix.gram 𝕜 Ψ) = ∑ i : ι, (‖Ψ i‖ ^ 2 : 𝕜) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.gram_apply, inner_self_eq_norm_sq_to_K]
  rw [← hgram, hidem]
  refine and_congr_right fun _ ↦ ?_
  rw [htr]
  constructor
  · intro h
    have hcast := congrArg (fun r : ℝ ↦ (r : 𝕜)) h
    simpa only [RCLike.ofReal_sum, RCLike.ofReal_pow, RCLike.ofReal_natCast] using hcast
  · intro h
    have hre := congrArg RCLike.re h
    simpa only [map_sum, ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.natCast_re] using hre

/-- **Han--Larson / Naimark scaled orthogonal-projection realization.** `Φ : ι → E` is scalable
over `𝕜` if and only if there exist an orthogonal projection `P` on `EuclideanSpace 𝕜 ι`, a
linear isometry `U : E →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι` onto `P.range`, and nonnegative scalars
`c : ι → ℝ` such that `(c i : 𝕜) • U (Φ i) = P (EuclideanSpace.single i 1)` for all `i`. -/
theorem isScalable_iff_exists_starProjection_linearIsometry [DecidableEq ι] (Φ : ι → E) :
    IsScalable 𝕜 Φ ↔
      ∃ (P : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) (U : E →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι)
        (c : ι → ℝ),
        IsStarProjection P ∧ LinearMap.range U.toLinearMap = LinearMap.range P.toLinearMap ∧
          (∀ i, 0 ≤ c i) ∧ ∀ i, (c i : 𝕜) • U (Φ i) = P (EuclideanSpace.single i (1 : 𝕜)) := by
  constructor
  · rintro ⟨c, hc, hp⟩
    let U : E →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι := hp.analysisIsometry
    let W : Submodule 𝕜 (EuclideanSpace 𝕜 ι) := LinearMap.range U.toLinearMap
    let P : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι := W.starProjection
    refine ⟨P, U, c, isStarProjection_starProjection, ?_, hc, fun i ↦ ?_⟩
    · exact (Submodule.range_starProjection W).symm
    · have hdiff : (c i : 𝕜) • U (Φ i) - P (EuclideanSpace.single i (1 : 𝕜)) ∈ W :=
        W.sub_mem (W.smul_mem _ ⟨Φ i, rfl⟩) (Submodule.starProjection_apply_mem W _)
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := 𝕜)]
      obtain ⟨x, hx⟩ := hdiff
      have hleft : ⟪(c i : 𝕜) • U (Φ i) - P (EuclideanSpace.single i (1 : 𝕜)), U x⟫_𝕜 = 0 := by
        rw [inner_sub_left, ← U.map_smul, U.inner_map_map]
        have hUx : U x ∈ W := ⟨x, rfl⟩
        have hP : ⟪P (EuclideanSpace.single i (1 : 𝕜)), U x⟫_𝕜 =
            ⟪EuclideanSpace.single i (1 : 𝕜), U x⟫_𝕜 := by
          have hsym := (isStarProjection_starProjection (U := W)).isSelfAdjoint.isSymmetric
          exact (hsym (EuclideanSpace.single i (1 : 𝕜)) (U x)).trans
            (by rw [ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff.mpr hUx])
        rw [hP, EuclideanSpace.inner_single_left, map_one, one_mul]
        have hUx_i : (U x) i = ⟪(c i : 𝕜) • Φ i, x⟫_𝕜 := analysisIsometry_apply hp x i
        rw [hUx_i, sub_self]
      have hx' : U x = (c i : 𝕜) • U (Φ i) - P (EuclideanSpace.single i (1 : 𝕜)) := hx
      conv_lhs => rhs; rw [← hx']
      exact hleft
  · rintro ⟨P, U, c, hP, hrange, hc, hproj⟩
    refine ⟨c, hc, fun x ↦ ?_⟩
    have hUx_mem : U x ∈ LinearMap.range P.toLinearMap := by
      rw [← hrange]; exact ⟨x, rfl⟩
    have hPUx : P (U x) = U x := by
      obtain ⟨y, hy⟩ := hUx_mem
      have hPy := DFunLike.congr_fun hP.isIdempotentElem.eq y
      simpa [← hy] using hPy
    have hsum : ∀ i, ‖⟪(c i : 𝕜) • Φ i, x⟫_𝕜‖ ^ 2 = ‖(U x) i‖ ^ 2 := fun i ↦ by
      rw [← U.inner_map_map, map_smul, hproj i]
      have hsym := hP.isSelfAdjoint.isSymmetric
      let ei : EuclideanSpace 𝕜 ι := EuclideanSpace.single i (1 : 𝕜)
      have h1 : ⟪P ei, U x⟫_𝕜 = ⟪ei, P (U x)⟫_𝕜 := hsym ei (U x)
      rw [h1, hPUx, EuclideanSpace.inner_single_left, map_one, one_mul]
    simp_rw [hsum]
    rw [← EuclideanSpace.norm_sq_eq, U.norm_map]

/-- Every nonnegative scaling weight `w` of `Φ` satisfies the Gram-squared linear system
`∑ i, w i * ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = ‖Φ j‖ ^ 2` for all `j : ι`. -/
theorem sum_mul_norm_inner_sq_eq_norm_sq_of_isParseval_smul {c : ι → ℝ} {Φ : ι → E}
    (hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) (j : ι) :
    ∑ i : ι, c i ^ 2 * ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = ‖Φ j‖ ^ 2 := by
  have hx := isParseval_iff.mp hp (Φ j)
  rw [← hx]
  refine Finset.sum_congr rfl fun i _ ↦ (norm_inner_real_smul_sq (c i) (Φ i) (Φ j)).symm

/-- **Normal-equation sufficiency of the Gram-squared system.** If `1 : E →L[𝕜] E` lies in the
`ℝ`-linear span of `{ rankOne 𝕜 (Φ i) (Φ i) | i : ι }`, then `Φ` is scalable if and only if
there exist nonnegative weights `w : ι → ℝ` solving the Gram-squared linear system
`∑ i, w i * ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = ‖Φ j‖ ^ 2` for all `j : ι`. -/
theorem isScalable_iff_exists_nonneg_gramSq_of_id_mem_span_rankOne [FiniteDimensional 𝕜 E]
    {Φ : ι → E}
    (hspan : ∃ α : ι → ℝ, ∑ i : ι, (α i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1) :
    IsScalable 𝕜 Φ ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ j : ι, ∑ i : ι, w i * ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 = ‖Φ j‖ ^ 2 := by
  constructor
  · rintro ⟨c, hc, hp⟩
    exact ⟨fun i ↦ c i ^ 2, fun i ↦ sq_nonneg (c i),
      fun j ↦ sum_mul_norm_inner_sq_eq_norm_sq_of_isParseval_smul hp j⟩
  · rintro ⟨w, hw, hgram⟩
    rw [isScalable_iff_exists_nonneg_sum_smul_rankOne]
    refine ⟨w, hw, ?_⟩
    obtain ⟨α, hα⟩ := hspan
    let A : E →L[𝕜] E :=
      ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) - 1
    have hA_eq : A = ∑ i : ι, ((w i - α i : ℝ) : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) := by
      dsimp only [A]
      conv_lhs => rhs; rw [← hα]
      simp only [← Finset.sum_sub_distrib, ← sub_smul, RCLike.ofReal_sub]
    have hAsym : (A : E →ₗ[𝕜] E).IsSymmetric := by
      rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one,
        ContinuousLinearMap.toLinearMap_sum]
      simp_rw [ContinuousLinearMap.toLinearMap_smul]
      exact (sum_rankOne_isSymmetric w Φ).sub LinearMap.IsSymmetric.id
    have hpair : ∀ j : ι, RCLike.re ⟪Φ j, A (Φ j)⟫_𝕜 = 0 := fun j ↦ by
      simp only [A, sub_apply, sum_apply, smul_apply, InnerProductSpace.rankOne_apply,
        one_apply_eq_self, inner_sub_right, inner_sum, inner_smul_right,
        inner_self_eq_norm_sq_to_K, map_sub, map_sum]
      have h1 : ∀ i : ι, RCLike.re ((w i : 𝕜) * (⟪Φ i, Φ j⟫_𝕜 * ⟪Φ j, Φ i⟫_𝕜)) =
          w i * ‖⟪Φ i, Φ j⟫_𝕜‖ ^ 2 := fun i ↦ by
        rw [← inner_conj_symm (Φ i) (Φ j), RCLike.conj_mul, RCLike.re_ofReal_mul,
          ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.norm_conj, norm_inner_symm]
      have hj : ∑ i : ι, RCLike.re ((w i : 𝕜) * (⟪Φ i, Φ j⟫_𝕜 * ⟪Φ j, Φ i⟫_𝕜)) -
          RCLike.re (‖Φ j‖ ^ 2 : 𝕜) = 0 := by
        simp_rw [h1, ← RCLike.ofReal_pow, RCLike.ofReal_re, hgram j, sub_self]
      simpa only [mul_assoc, RCLike.re_ofReal_mul] using hj
    have htr0 : RCLike.re (LinearMap.trace 𝕜 E (A ∘L A).toLinearMap) = 0 := by
      have hA_lin : A.toLinearMap = ∑ i : ι, ((w i - α i : ℝ) : 𝕜) •
          (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap := by
        have h := congrArg ContinuousLinearMap.toLinearMap hA_eq
        simpa only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul]
          using h
      have hmul : (A ∘L A).toLinearMap =
          ∑ i : ι, ((w i - α i : ℝ) : 𝕜) •
            ((InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap ∘ₗ A.toLinearMap) := by
        rw [ContinuousLinearMap.toLinearMap_comp, hA_lin]
        ext x
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [hmul, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [LinearMap.map_smul, LinearMap.trace_comp_comm',
        ← ContinuousLinearMap.toLinearMap_comp, InnerProductSpace.comp_rankOne,
        InnerProductSpace.trace_rankOne, smul_eq_mul, RCLike.re_ofReal_mul]
      have hpair_i := hpair i
      rw [mul_comm, mul_eq_zero]
      exact Or.inl hpair_i
    let b := stdOrthonormalBasis 𝕜 E
    have hsum_b : ∑ k, ‖A (b k)‖ ^ 2 = 0 := by
      rw [LinearMap.trace_eq_sum_inner _ b, map_sum] at htr0
      refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) htr0
      have hk : ⟪b k, (A ∘L A).toLinearMap (b k)⟫_𝕜 = ⟪A (b k), A (b k)⟫_𝕜 := by
        rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_apply]
        exact (hAsym (b k) (A (b k))).symm
      rw [hk, inner_self_eq_norm_sq]
    have hAb : ∀ k, A (b k) = 0 := fun k ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        sq_nonneg _).mp hsum_b k (Finset.mem_univ k)))
    have hA0 : A = 0 := ContinuousLinearMap.coe_injective (b.toBasis.ext fun k ↦ by
      simp [hAb k])
    exact sub_eq_zero.mp hA0

end GramAndProjection

end FiniteFrame
