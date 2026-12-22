module

public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Lagrange's Pairwise Inertia Identity, Configuration Similarity, and Dziobek Configurations

Develops three general-dimensional pillars for Newtonian $N$-body configurations on real normed and
inner-product spaces, serving as the geometric foundation for planar convex and co-circular theory:

1. **Lagrange's pairwise moment-of-inertia identity**
   (`PaperLib.Dynamics.NBodyGeometry.totalMass_mul_massNormSq_recenter`,
   `PaperLib.Dynamics.NBodyGeometry.totalMass_mul_massNormSq_recenter_eq_half_sum`,
   `PaperLib.Dynamics.NBodyGeometry.massNormSq_eq_inv_totalMass_mul_sum_lt`): for any configuration
   `q : Fin
   N → E` in a
   real inner-product space and mass tuple `m : Fin N → ℝ` with `totalMass m ≠ 0`,
   $$M(m)\,\|q - q_0(m, q)\|_M^2 = \sum_{i < j} m_i m_j \|q_i - q_j\|^2
     = \frac{1}{2}\sum_{i, j} m_i m_j \|q_i - q_j\|^2.$$
2. **Euclidean configuration similarity**
   (`PaperLib.Dynamics.NBodyGeometry.IsCenteredSimilarConfig`,
   `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig`,
   `PaperLib.Dynamics.NBodyGeometry.equivalence_isCenteredSimilarConfig`,
   `PaperLib.Dynamics.NBodyGeometry.equivalence_isSimilarConfig`,
   `PaperLib.Dynamics.NBodyGeometry.isSimilarConfig_recenter_iff`,
   `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig.isCentralConfig_iff`): positive scaling composed
   with a
   linear
   isometry equivalence (and translation), equivalence-relation instances, reduction to centered
   similarity of recentered configurations, and preservation of collision-freeness and central
   configurations.
3. **Centered position span, configuration dimension, and Dziobek configurations**
   (`PaperLib.Dynamics.NBodyGeometry.centeredSpan`,
   `PaperLib.Dynamics.NBodyGeometry.centeredSpan_eq_vectorSpan`,
   `PaperLib.Dynamics.NBodyGeometry.configDim`,
   `PaperLib.Dynamics.NBodyGeometry.IsDziobekConfig`,
   `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig`,
   `PaperLib.Dynamics.NBodyGeometry.isDziobekConfig_fin_four_iff_not_collinear`,
   `PaperLib.Dynamics.NBodyGeometry.isDziobekCentralConfig_fin_four_iff_not_collinear`,
   `PaperLib.Dynamics.NBodyGeometry.isDziobekCentralConfig_fin_four_euclideanSpace_iff`): the
   subspace
   spanned by
   recentered positions, its agreement with `vectorSpan ℝ (Set.range q)` when `totalMass m ≠ 0`,
   full similarity and permutation invariances, Dziobek configurations satisfying
   `configDim m q + 2 = N`, the planar $4$-body equivalence with non-collinearity, and nontrivial
   positive and negative witnesses.

## Main declarations

- `PaperLib.Dynamics.NBodyGeometry.sum_mul_norm_sub_sq_eq_two_mul_sum_lt`,
  `PaperLib.Dynamics.NBodyGeometry.totalMass_mul_massNormSq_sub_norm_sum_sq`,
  `PaperLib.Dynamics.NBodyGeometry.totalMass_mul_massNormSq_recenter`,
  `PaperLib.Dynamics.NBodyGeometry.totalMass_mul_massNormSq_recenter_eq_half_sum`,
  `PaperLib.Dynamics.NBodyGeometry.massNormSq_eq_inv_totalMass_mul_sum_lt`:
  Lagrange's pairwise moment-of-inertia identities.
- `PaperLib.Dynamics.NBodyGeometry.IsCenteredSimilarConfig`,
  `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig`,
  `PaperLib.Dynamics.NBodyGeometry.equivalence_isCenteredSimilarConfig`,
  `PaperLib.Dynamics.NBodyGeometry.equivalence_isSimilarConfig`,
  `PaperLib.Dynamics.NBodyGeometry.isSimilarConfig_recenter_iff`,
  `PaperLib.Dynamics.NBodyGeometry.isSimilarConfig_iff_isCenteredSimilarConfig`,
  `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig.isCentralConfig_iff`,
  `PaperLib.Dynamics.NBodyGeometry.exists_isCenteredSimilarConfig_fin_two`,
  `PaperLib.Dynamics.NBodyGeometry.exists_not_isSimilarConfig_fin_three`:
  centered and general Euclidean similarity of $N$-body configurations and witnesses.
- `PaperLib.Dynamics.NBodyGeometry.centeredSpan`,
  `PaperLib.Dynamics.NBodyGeometry.centeredSpan_eq_vectorSpan`,
  `PaperLib.Dynamics.NBodyGeometry.configDim`,
  `PaperLib.Dynamics.NBodyGeometry.configDim_eq_finrank_vectorSpan`,
  `PaperLib.Dynamics.NBodyGeometry.IsDziobekConfig`,
  `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig`,
  `PaperLib.Dynamics.NBodyGeometry.isDziobekConfig_fin_four_iff_not_collinear`,
  `PaperLib.Dynamics.NBodyGeometry.isDziobekCentralConfig_fin_four_iff_not_collinear`,
  `PaperLib.Dynamics.NBodyGeometry.isDziobekCentralConfig_fin_four_euclideanSpace_iff`,
  `PaperLib.Dynamics.NBodyGeometry.exists_isDziobekCentralConfig_fin_three`,
  `PaperLib.Dynamics.NBodyGeometry.exists_isCentralConfig_not_isDziobekCentralConfig_fin_four`:
  centered span, configuration dimension, Dziobek central configurations, planar $4$-body
  characterization, and nontrivial witnesses.

## References

* Manuele Santoprete, *On the Uniqueness of Co-circular Four Body Central Configurations*,
  arXiv:2302.10089 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics.NBodyGeometry

open _root_.Dynamics

open scoped InnerProductSpace

/-! ### Lagrange's pairwise moment-of-inertia identity -/

section LagrangeInertia

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- Double pairwise squared-distance sum expressed as twice the ordered-pair sum over `i < j`. -/
theorem sum_mul_norm_sub_sq_eq_two_mul_sum_lt (m : Fin N → ℝ) (q : Fin N → E) :
    ∑ i, ∑ j, m i * m j * ‖q i - q j‖ ^ 2 =
      2 * ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        m p.val.1 * m p.val.2 * ‖q p.val.1 - q p.val.2‖ ^ 2 := by
  classical
  let f : Fin N × Fin N → ℝ := fun p ↦ m p.1 * m p.2 * ‖q p.1 - q p.2‖ ^ 2
  let Slt := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  let Sgt := Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1
  let Seq := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2
  have hd1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases Finset.mem_union.mp h1 with h | h
    exacts [(Finset.mem_filter.mp h).2.ne (Finset.mem_filter.mp h2).2,
      (Finset.mem_filter.mp h).2.ne' (Finset.mem_filter.mp h2).2]
  have huniv : Slt ∪ Sgt ∪ Seq = Finset.univ := by
    ext p
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    exacts [Or.inl (Or.inl h), Or.inr h, Or.inl (Or.inr h)]
  have hSeq : ∑ p ∈ Seq, f p = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by simp [f, (Finset.mem_filter.mp hp).2]
  have hSgt : ∑ p ∈ Sgt, f p = ∑ p ∈ Slt, f p := Finset.sum_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by simpa [Slt, Sgt] using (Finset.mem_filter.mp hp).2)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp ↦ ⟨(p.2, p.1), by simpa [Slt, Sgt] using (Finset.mem_filter.mp hp).2, rfl⟩)
    (fun p _ ↦ by simp [f, mul_comm, norm_sub_rev])
  rw [show (∑ i, ∑ j, f (i, j)) = ∑ p : Fin N × Fin N, f p from (Fintype.sum_prod_type f).symm,
    ← huniv, Finset.sum_union hd2, Finset.sum_union hd1, hSeq, add_zero, hSgt,
    ← Finset.sum_subtype Slt (fun _ ↦ by simp [Slt]) f, two_mul]

variable [InnerProductSpace ℝ E]

/-- Algebraic Lagrange identity relating `M * ‖q‖_M^2 - ‖∑ i, m i • q i‖^2` to the ordered-pair
squared-distance sum over `i < j`. -/
theorem totalMass_mul_massNormSq_sub_norm_sum_sq (m : Fin N → ℝ) (q : Fin N → E) :
    totalMass m * massNormSq m q - ‖∑ i, m i • q i‖ ^ 2 =
      ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        m p.val.1 * m p.val.2 * ‖q p.val.1 - q p.val.2‖ ^ 2 := by
  have hnorm : ‖∑ i, m i • q i‖ ^ 2 = ∑ i, ∑ j, m i * m j * ⟪q i, q j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hl : ∑ i, ∑ j, m i * m j * ‖q i‖ ^ 2 = totalMass m * massNormSq m q := by
    rw [mul_comm, totalMass_def, massNormSq_eq_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr : ∑ i, ∑ j, m i * m j * ‖q j‖ ^ 2 = totalMass m * massNormSq m q := by
    rw [totalMass_def, massNormSq_eq_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdouble : ∑ i, ∑ j, m i * m j * ‖q i - q j‖ ^ 2 =
      2 * (totalMass m * massNormSq m q - ‖∑ i, m i • q i‖ ^ 2) := by
    simp_rw [show ∀ i j, m i * m j * ‖q i - q j‖ ^ 2 = m i * m j * ‖q i‖ ^ 2 -
        2 * (m i * m j * ⟪q i, q j⟫_ℝ) + m i * m j * ‖q j‖ ^ 2 from
      fun i j ↦ by rw [norm_sub_sq_real]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hl, hr, hnorm]; ring
  linarith [sum_mul_norm_sub_sq_eq_two_mul_sum_lt m q]

/-- **Lagrange's pairwise moment-of-inertia identity** for the recentered configuration: whenever
`totalMass m ≠ 0`, `totalMass m * massNormSq m (fun k ↦ q k - barycenter m q)` equals the sum over
`i < j` of `m i * m j * ‖q i - q j‖ ^ 2`. -/
theorem totalMass_mul_massNormSq_recenter {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E) :
    totalMass m * massNormSq m (fun k ↦ q k - barycenter m q) =
      ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        m p.val.1 * m p.val.2 * ‖q p.val.1 - q p.val.2‖ ^ 2 := by
  have h := totalMass_mul_massNormSq_sub_norm_sum_sq m (fun k ↦ q k - barycenter m q)
  rw [sum_smul_sub_barycenter hm q, norm_zero, sq, mul_zero, sub_zero] at h
  simpa [sub_sub_sub_cancel_right] using h

/-- Double-sum version of **Lagrange's pairwise moment-of-inertia identity**. -/
theorem totalMass_mul_massNormSq_recenter_eq_half_sum {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    (q : Fin N → E) :
    totalMass m * massNormSq m (fun k ↦ q k - barycenter m q) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, m i * m j * ‖q i - q j‖ ^ 2 := by
  rw [totalMass_mul_massNormSq_recenter hm q, sum_mul_norm_sub_sq_eq_two_mul_sum_lt]; ring

/-- Centered form of **Lagrange's pairwise moment-of-inertia identity**: when `totalMass m ≠ 0`
and `barycenter m q = 0`, `massNormSq m q` equals `(totalMass m)⁻¹` times the ordered-pair sum. -/
theorem massNormSq_eq_inv_totalMass_mul_sum_lt {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : Fin N → E} (hb : barycenter m q = 0) :
    massNormSq m q = (totalMass m)⁻¹ *
      ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        m p.val.1 * m p.val.2 * ‖q p.val.1 - q p.val.2‖ ^ 2 := by
  have h := totalMass_mul_massNormSq_recenter hm q
  simp only [hb, sub_zero] at h
  rw [← h, inv_mul_cancel_left₀ hm]

end LagrangeInertia

/-! ### Euclidean configuration similarity -/

section ConfigurationSimilarity

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centered Euclidean similarity between two $N$-body configurations `q₁, q₂ : Fin N → E`:
there exist a positive scale `k > 0` and a linear isometry equivalence `L : E ≃ₗᵢ[ℝ] E` such that
`q₂ i = k • L (q₁ i)` for all `i`. -/
def IsCenteredSimilarConfig (q₁ q₂ : Fin N → E) : Prop :=
  ∃ (k : ℝ) (L : E ≃ₗᵢ[ℝ] E), 0 < k ∧ ∀ i, q₂ i = k • L (q₁ i)

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.IsCenteredSimilarConfig`. -/
lemma isCenteredSimilarConfig_def (q₁ q₂ : Fin N → E) :
    IsCenteredSimilarConfig q₁ q₂ =
      ∃ (k : ℝ) (L : E ≃ₗᵢ[ℝ] E), 0 < k ∧ ∀ i, q₂ i = k • L (q₁ i) := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.IsCenteredSimilarConfig`. -/
@[grind =]
lemma isCenteredSimilarConfig_iff {q₁ q₂ : Fin N → E} :
    IsCenteredSimilarConfig q₁ q₂ ↔
      ∃ (k : ℝ) (L : E ≃ₗᵢ[ℝ] E), 0 < k ∧ ∀ i, q₂ i = k • L (q₁ i) := by rfl

/-- Reflexivity of `PaperLib.Dynamics.NBodyGeometry.IsCenteredSimilarConfig`. -/
@[refl]
lemma isCenteredSimilarConfig_refl (q : Fin N → E) : IsCenteredSimilarConfig q q :=
  ⟨1, LinearIsometryEquiv.refl ℝ E, zero_lt_one, fun _ ↦ by simp⟩

/-- Symmetry of `PaperLib.Dynamics.NBodyGeometry.IsCenteredSimilarConfig`. -/
@[symm]
lemma IsCenteredSimilarConfig.symm {q₁ q₂ : Fin N → E} (h : IsCenteredSimilarConfig q₁ q₂) :
    IsCenteredSimilarConfig q₂ q₁ := by
  rcases h with ⟨k, L, hk, h⟩
  exact ⟨k⁻¹, L.symm, inv_pos.mpr hk, fun i ↦ by simp [h i, inv_smul_smul₀ hk.ne']⟩

/-- Transitivity of `PaperLib.Dynamics.NBodyGeometry.IsCenteredSimilarConfig`. -/
@[trans]
lemma IsCenteredSimilarConfig.trans {q₁ q₂ q₃ : Fin N → E}
    (h₁₂ : IsCenteredSimilarConfig q₁ q₂) (h₂₃ : IsCenteredSimilarConfig q₂ q₃) :
    IsCenteredSimilarConfig q₁ q₃ := by
  rcases h₁₂ with ⟨k₁, L₁, hk₁, h₁⟩
  rcases h₂₃ with ⟨k₂, L₂, hk₂, h₂⟩
  exact ⟨k₂ * k₁, L₁.trans L₂, mul_pos hk₂ hk₁, fun i ↦ by
    rw [h₂ i, h₁ i, LinearIsometryEquiv.trans_apply, map_smul, smul_smul]⟩

/-- `PaperLib.Dynamics.NBodyGeometry.IsCenteredSimilarConfig` is an equivalence relation. -/
theorem equivalence_isCenteredSimilarConfig :
    Equivalence (IsCenteredSimilarConfig (N := N) (E := E)) :=
  ⟨isCenteredSimilarConfig_refl, IsCenteredSimilarConfig.symm, IsCenteredSimilarConfig.trans⟩

/-- Euclidean similarity between two $N$-body configurations `q₁, q₂ : Fin N → E`: there exist a
positive scale `k > 0`, a linear isometry equivalence `L : E ≃ₗᵢ[ℝ] E`, and a translation vector
`v : E` such that `q₂ i = k • L (q₁ i) + v` for all `i`. -/
def IsSimilarConfig (q₁ q₂ : Fin N → E) : Prop :=
  ∃ (k : ℝ) (L : E ≃ₗᵢ[ℝ] E) (v : E), 0 < k ∧ ∀ i, q₂ i = k • L (q₁ i) + v

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig`. -/
lemma isSimilarConfig_def (q₁ q₂ : Fin N → E) :
    IsSimilarConfig q₁ q₂ =
      ∃ (k : ℝ) (L : E ≃ₗᵢ[ℝ] E) (v : E), 0 < k ∧ ∀ i, q₂ i = k • L (q₁ i) + v := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig`. -/
@[grind =]
lemma isSimilarConfig_iff {q₁ q₂ : Fin N → E} :
    IsSimilarConfig q₁ q₂ ↔
      ∃ (k : ℝ) (L : E ≃ₗᵢ[ℝ] E) (v : E), 0 < k ∧ ∀ i, q₂ i = k • L (q₁ i) + v := by rfl

/-- Reflexivity of `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig`. -/
@[refl]
lemma isSimilarConfig_refl (q : Fin N → E) : IsSimilarConfig q q :=
  ⟨1, LinearIsometryEquiv.refl ℝ E, 0, zero_lt_one, fun _ ↦ by simp⟩

/-- Symmetry of `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig`. -/
@[symm]
lemma IsSimilarConfig.symm {q₁ q₂ : Fin N → E} (h : IsSimilarConfig q₁ q₂) :
    IsSimilarConfig q₂ q₁ := by
  rcases h with ⟨k, L, v, hk, h⟩
  refine ⟨k⁻¹, L.symm, -(k⁻¹ • L.symm v), inv_pos.mpr hk, fun i ↦ ?_⟩
  rw [h i, map_add, map_smul, smul_add, inv_smul_smul₀ hk.ne', L.symm_apply_apply,
    add_neg_cancel_right]

/-- Transitivity of `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig`. -/
@[trans]
lemma IsSimilarConfig.trans {q₁ q₂ q₃ : Fin N → E}
    (h₁₂ : IsSimilarConfig q₁ q₂) (h₂₃ : IsSimilarConfig q₂ q₃) :
    IsSimilarConfig q₁ q₃ := by
  rcases h₁₂ with ⟨k₁, L₁, v₁, hk₁, h₁⟩
  rcases h₂₃ with ⟨k₂, L₂, v₂, hk₂, h₂⟩
  exact ⟨k₂ * k₁, L₁.trans L₂, k₂ • L₂ v₁ + v₂, mul_pos hk₂ hk₁, fun i ↦ by
    rw [h₂ i, h₁ i, map_add, map_smul, smul_add, smul_smul, LinearIsometryEquiv.trans_apply,
      add_assoc]⟩

/-- `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig` is an equivalence relation. -/
theorem equivalence_isSimilarConfig : Equivalence (IsSimilarConfig (N := N) (E := E)) :=
  ⟨isSimilarConfig_refl, IsSimilarConfig.symm, IsSimilarConfig.trans⟩

/-- Centered similarity implies general Euclidean similarity (with zero translation). -/
lemma IsCenteredSimilarConfig.isSimilarConfig {q₁ q₂ : Fin N → E}
    (h : IsCenteredSimilarConfig q₁ q₂) : IsSimilarConfig q₁ q₂ := by
  rcases h with ⟨k, L, hk, h⟩
  exact ⟨k, L, 0, hk, fun i ↦ by rw [h i, add_zero]⟩

/-- Centered similarity preserves unnormalized central configurations for any mass vector `m`. -/
lemma IsCenteredSimilarConfig.isCentralConfig_iff {m : Fin N → ℝ} {q₁ q₂ : Fin N → E}
    (h : IsCenteredSimilarConfig q₁ q₂) :
    IsCentralConfig m q₁ ↔ IsCentralConfig m q₂ := by
  rcases h with ⟨k, L, hk, h⟩
  rw [show q₂ = k • (L.toLinearIsometry ∘ q₁) from funext h,
    isCentralConfig_smul_iff hk.ne', isCentralConfig_comp_linearIsometry_iff]

/-- Simultaneous index relabeling preserves centered similarity. -/
theorem isCenteredSimilarConfig_comp_equiv_iff (σ : Fin N ≃ Fin N) {q₁ q₂ : Fin N → E} :
    IsCenteredSimilarConfig (q₁ ∘ σ) (q₂ ∘ σ) ↔ IsCenteredSimilarConfig q₁ q₂ :=
  ⟨fun ⟨k, L, hk, h⟩ ↦ ⟨k, L, hk, fun i ↦ by simpa using h (σ.symm i)⟩,
    fun ⟨k, L, hk, h⟩ ↦ ⟨k, L, hk, fun i ↦ h (σ i)⟩⟩

/-- When `totalMass m ≠ 0`, general similarity is equivalent to centered similarity of the
barycenter-recentered configurations. -/
theorem isSimilarConfig_recenter_iff {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q₁ q₂ : Fin N → E} :
    IsSimilarConfig q₁ q₂ ↔
      IsCenteredSimilarConfig (fun i ↦ q₁ i - barycenter m q₁)
        (fun i ↦ q₂ i - barycenter m q₂) := by
  constructor
  · rintro ⟨k, L, v, hk, h⟩
    have hb : barycenter m q₂ = k • L (barycenter m q₁) + v := by
      rw [show q₂ = fun i ↦ (k • (L.toLinearIsometry ∘ q₁)) i + v from funext h,
        barycenter_add_const hm, barycenter_smul, barycenter_comp_linearIsometry]; rfl
    exact ⟨k, L, hk, fun i ↦ by
      dsimp only
      rw [h i, hb, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]⟩
  · rintro ⟨k, L, hk, h⟩
    refine ⟨k, L, barycenter m q₂ - k • L (barycenter m q₁), hk, fun i ↦ ?_⟩
    have hi : q₂ i - barycenter m q₂ = k • L (q₁ i - barycenter m q₁) := h i
    rw [map_sub, smul_sub] at hi
    rw [← sub_add_cancel (q₂ i) (barycenter m q₂), hi]
    abel

/-- For configurations centered at the origin (`barycenter m q = 0` with `totalMass m ≠ 0`),
general similarity coincides with centered similarity. -/
theorem isSimilarConfig_iff_isCenteredSimilarConfig {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q₁ q₂ : Fin N → E} (h₁ : barycenter m q₁ = 0) (h₂ : barycenter m q₂ = 0) :
    IsSimilarConfig q₁ q₂ ↔ IsCenteredSimilarConfig q₁ q₂ := by
  simpa [h₁, h₂] using isSimilarConfig_recenter_iff hm (q₁ := q₁) (q₂ := q₂)

/-- Similar configurations have proportional mutual distances with a positive scale factor `k`. -/
lemma IsSimilarConfig.exists_pos_norm_sub_eq {q₁ q₂ : Fin N → E} (h : IsSimilarConfig q₁ q₂) :
    ∃ k : ℝ, 0 < k ∧ ∀ i j, ‖q₂ i - q₂ j‖ = k * ‖q₁ i - q₁ j‖ := by
  rcases h with ⟨k, L, _, hk, h⟩
  exact ⟨k, hk, fun i j ↦ by
    rw [h i, h j, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul,
      Real.norm_of_nonneg hk.le, L.norm_map]⟩

/-- Euclidean similarity preserves collision-freeness. -/
lemma IsSimilarConfig.isCollisionFree_iff {q₁ q₂ : Fin N → E} (h : IsSimilarConfig q₁ q₂) :
    IsCollisionFree q₁ ↔ IsCollisionFree q₂ := by
  rcases h with ⟨k, L, v, hk, h⟩
  rw [show q₂ = fun i ↦ (k • (L.toLinearIsometry ∘ q₁)) i + v from funext h,
    isCollisionFree_add_const_iff, isCollisionFree_smul_iff hk.ne',
    isCollisionFree_comp_linearIsometry_iff L.toLinearIsometry]

/-- Euclidean similarity preserves unnormalized central configurations whenever
`totalMass m ≠ 0`. -/
theorem IsSimilarConfig.isCentralConfig_iff {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q₁ q₂ : Fin N → E} (h : IsSimilarConfig q₁ q₂) :
    IsCentralConfig m q₁ ↔ IsCentralConfig m q₂ := by
  rcases h with ⟨k, L, v, hk, h⟩
  rw [show q₂ = fun i ↦ (k • (L.toLinearIsometry ∘ q₁)) i + v from funext h,
    isCentralConfig_add_const_iff hm, isCentralConfig_smul_iff hk.ne',
    isCentralConfig_comp_linearIsometry_iff]

/-- Simultaneous index relabeling preserves Euclidean similarity. -/
theorem isSimilarConfig_comp_equiv_iff (σ : Fin N ≃ Fin N) {q₁ q₂ : Fin N → E} :
    IsSimilarConfig (q₁ ∘ σ) (q₂ ∘ σ) ↔ IsSimilarConfig q₁ q₂ :=
  ⟨fun ⟨k, L, v, hk, h⟩ ↦ ⟨k, L, v, hk, fun i ↦ by simpa using h (σ.symm i)⟩,
    fun ⟨k, L, v, hk, h⟩ ↦ ⟨k, L, v, hk, fun i ↦ h (σ i)⟩⟩

private lemma isCollisionFree_neg_zero_self {v : E} (hv : v ≠ 0) :
    IsCollisionFree (![-v, 0, v] : Fin 3 → E) := by
  have hnv : -v ≠ v := fun h ↦ hv ((smul_eq_zero.mp (by
    rw [two_smul]; nth_rw 1 [← h]; rw [neg_add_cancel] : (2 : ℝ) • v = 0)).resolve_left two_ne_zero)
  refine isCollisionFree_iff.mpr fun a b hab ↦ ?_
  fin_cases a <;> fin_cases b <;> dsimp
  all_goals first | exact absurd rfl hab | exact neg_ne_zero.mpr hv | exact hnv |
    exact (neg_ne_zero.mpr hv).symm | exact hv.symm | exact hnv.symm | exact hv

/-- Positive witness for `PaperLib.Dynamics.NBodyGeometry.IsCenteredSimilarConfig` and
`PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig`: in any
nontrivial normed space `E`, there exist two distinct $2$-body configurations related by centered
and general Euclidean similarity. -/
theorem exists_isCenteredSimilarConfig_fin_two [Nontrivial E] :
    ∃ q₁ q₂ : Fin 2 → E, q₁ ≠ q₂ ∧ IsCenteredSimilarConfig q₁ q₂ ∧ IsSimilarConfig q₁ q₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let q₁ : Fin 2 → E := ![-v, v]
  refine ⟨q₁, (2 : ℝ) • q₁, fun h ↦ ?_, ⟨2, LinearIsometryEquiv.refl ℝ E, by norm_num, fun _ ↦ rfl⟩,
    ⟨2, LinearIsometryEquiv.refl ℝ E, 0, by norm_num, fun _ ↦ by simp⟩⟩
  have hv1 : v = (2 : ℝ) • v := by simpa [q₁] using congr_fun h 1
  exact hv ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hv1, sub_self] :
    (1 - 2 : ℝ) • v = 0)).resolve_left (by norm_num))

/-- Negative witness for `PaperLib.Dynamics.NBodyGeometry.IsSimilarConfig` and
`PaperLib.Dynamics.NBodyGeometry.IsCenteredSimilarConfig`: in any
nontrivial normed space `E`, there exist two collision-free $3$-body configurations with distinct
distance ratios that are not Euclidean-similar. -/
theorem exists_not_isSimilarConfig_fin_three [Nontrivial E] :
    ∃ q₁ q₂ : Fin 3 → E, IsCollisionFree q₁ ∧ IsCollisionFree q₂ ∧ ¬ IsSimilarConfig q₁ q₂ ∧
      ¬ IsCenteredSimilarConfig q₁ q₂ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := ‖w‖⁻¹ • w
  have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (by rw [← hv1, h, norm_zero])
  let q₁ : Fin 3 → E := ![-v, 0, v]
  let q₂ : Fin 3 → E := ![0, v, (4 : ℝ) • v]
  have hnot : ¬ IsSimilarConfig q₁ q₂ := fun h ↦ by
    obtain ⟨k, _, hdist⟩ := h.exists_pos_norm_sub_eq
    have h01 := hdist 0 1
    have h12 := hdist 1 2
    have hq₂12 : ‖q₂ 1 - q₂ 2‖ = 3 := by
      rw [show q₂ 1 - q₂ 2 = -((3 : ℝ) • v) by simp [q₂]; module, norm_neg, norm_smul,
        Real.norm_of_nonneg (by norm_num), hv1, mul_one]
    simp [q₁, q₂, hv1] at h01
    rw [show ‖q₁ 1 - q₁ 2‖ = 1 by simp [q₁, hv1], hq₂12] at h12
    linarith
  exact ⟨q₁, q₂, isCollisionFree_neg_zero_self hv, isCollisionFree_triple_zero_one_four hv1,
    hnot, fun h ↦ hnot h.isSimilarConfig⟩

end ConfigurationSimilarity

/-! ### Centered position space and Dziobek configurations -/

section DziobekConfigurations

variable {N : ℕ} {E : Type*}

section SpanAndDimension

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centered position span `centeredSpan m q := span ℝ {q i - barycenter m q | i}` of an $N$-body
configuration `q : Fin N → E` relative to mass vector `m`. -/
noncomputable def centeredSpan (m : Fin N → ℝ) (q : Fin N → E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun i ↦ q i - barycenter m q)

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.centeredSpan`. -/
lemma centeredSpan_def (m : Fin N → ℝ) (q : Fin N → E) :
    centeredSpan m q = Submodule.span ℝ (Set.range fun i ↦ q i - barycenter m q) := by rfl

/-- When `barycenter m q = 0`, `centeredSpan m q` is simply `Submodule.span ℝ (Set.range q)`. -/
lemma centeredSpan_eq_span_range {m : Fin N → ℝ} {q : Fin N → E} (hb : barycenter m q = 0) :
    centeredSpan m q = Submodule.span ℝ (Set.range q) := by
  simp [centeredSpan_def, hb]

/-- Whenever `totalMass m ≠ 0`, `centeredSpan m q` coincides with the affine direction
`vectorSpan ℝ (Set.range q)` and is therefore independent of the particular non-zero-total-mass
tuple `m`. -/
theorem centeredSpan_eq_vectorSpan {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E) :
    centeredSpan m q = vectorSpan ℝ (Set.range q) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro x ⟨i, rfl⟩
    have hmem : totalMass m • (q i - barycenter m q) ∈ vectorSpan ℝ (Set.range q) := by
      rw [totalMass_smul_sub_barycenter hm q i]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j))
    simpa [inv_smul_smul₀ hm] using Submodule.smul_mem _ (totalMass m)⁻¹ hmem
  · rintro x ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    dsimp only
    rw [show q i -ᵥ q j = (q i - barycenter m q) - (q j - barycenter m q) by rw [vsub_eq_sub]; abel]
    exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self i))
      (Submodule.subset_span (Set.mem_range_self j))

/-- Configuration dimension `configDim m q := Module.finrank ℝ (centeredSpan m q)` of an $N$-body
configuration `q : Fin N → E` relative to mass vector `m`. -/
noncomputable def configDim (m : Fin N → ℝ) (q : Fin N → E) : ℕ :=
  Module.finrank ℝ (centeredSpan m q)

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.configDim`. -/
lemma configDim_def (m : Fin N → ℝ) (q : Fin N → E) :
    configDim m q = Module.finrank ℝ (centeredSpan m q) := by rfl

/-- When `totalMass m ≠ 0`, `configDim m q` equals `Module.finrank ℝ (vectorSpan ℝ (Set.range q))`,
matching the affine dimension of the point configuration. -/
theorem configDim_eq_finrank_vectorSpan {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E) :
    configDim m q = Module.finrank ℝ (vectorSpan ℝ (Set.range q)) := by
  rw [configDim_def, centeredSpan_eq_vectorSpan hm]

/-- Translation invariance of `PaperLib.Dynamics.NBodyGeometry.configDim` when `totalMass m ≠ 0`. -/
lemma configDim_add_const {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E) (v : E) :
    configDim m (fun i ↦ q i + v) = configDim m q := by
  have hs : centeredSpan m (fun i ↦ q i + v) = centeredSpan m q := by
    simp [centeredSpan_def, barycenter_add_const hm]
  rw [configDim_def, configDim_def, hs]

/-- Nonzero scalar homothety invariance of `PaperLib.Dynamics.NBodyGeometry.configDim`. -/
lemma configDim_smul {r : ℝ} (hr : r ≠ 0) (m : Fin N → ℝ) (q : Fin N → E) :
    configDim m (r • q) = configDim m q := by
  have hs : centeredSpan m (r • q) = centeredSpan m q := by
    let S : Set E := Set.range fun i ↦ q i - barycenter m q
    let rS : Set E := Set.range fun i ↦ r • (q i - barycenter m q)
    change Submodule.span ℝ (Set.range fun i ↦ (r • q) i - barycenter m (r • q)) =
      Submodule.span ℝ S
    simp_rw [barycenter_smul, Pi.smul_apply, ← smul_sub]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_range_self i))
    · rintro _ ⟨i, rfl⟩
      simpa [inv_smul_smul₀ hr] using
        Submodule.smul_mem (Submodule.span ℝ rS) r⁻¹
          (Submodule.subset_span (s := rS) (Set.mem_range_self i))
  rw [configDim_def, configDim_def, hs]

/-- Linear-isometry invariance of `PaperLib.Dynamics.NBodyGeometry.configDim`. -/
lemma configDim_comp_linearIsometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : F →ₗᵢ[ℝ] E) (m : Fin N → ℝ) (q : Fin N → F) :
    configDim m (ι ∘ q) = configDim m q := by
  have hs : centeredSpan m (ι ∘ q) = Submodule.map ι.toLinearMap (centeredSpan m q) := by
    rw [centeredSpan_def, centeredSpan_def, Submodule.map_span]
    congr 1; ext x; simp [barycenter_comp_linearIsometry, ← map_sub]
  rw [configDim_def, configDim_def, hs]
  exact (Submodule.equivMapOfInjective ι.toLinearMap ι.injective (centeredSpan m q)).finrank_eq.symm

/-- Simultaneous permutation invariance of `PaperLib.Dynamics.NBodyGeometry.configDim`. -/
lemma configDim_comp_equiv (σ : Fin N ≃ Fin N) (m : Fin N → ℝ) (q : Fin N → E) :
    configDim (m ∘ σ) (q ∘ σ) = configDim m q := by
  have hr : (Set.range fun i ↦ q (σ i) - barycenter m q) =
      Set.range fun i ↦ q i - barycenter m q := by
    ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
  have hs : centeredSpan (m ∘ σ) (q ∘ σ) = centeredSpan m q := by
    simp only [centeredSpan_def, barycenter_comp_equiv, Function.comp_apply, hr]
  rw [configDim_def, configDim_def, hs]

/-- Nonzero mass-rescaling invariance of `PaperLib.Dynamics.NBodyGeometry.configDim`. -/
lemma configDim_smul_mass {c : ℝ} (hc : c ≠ 0) (m : Fin N → ℝ) (q : Fin N → E) :
    configDim (c • m) q = configDim m q := by
  have hs : centeredSpan (c • m) q = centeredSpan m q := by
    simp [centeredSpan_def, barycenter_smul_mass hc]
  rw [configDim_def, configDim_def, hs]

/-- Euclidean similarity preserves `PaperLib.Dynamics.NBodyGeometry.configDim` whenever
`totalMass m ≠ 0`. -/
lemma IsSimilarConfig.configDim_eq {m : Fin N → ℝ} (hm : totalMass m ≠ 0) {q₁ q₂ : Fin N → E}
    (h : IsSimilarConfig q₁ q₂) : configDim m q₁ = configDim m q₂ := by
  rcases h with ⟨k, L, v, hk, h⟩
  rw [show q₂ = fun i ↦ (k • (L.toLinearIsometry ∘ q₁)) i + v from funext h,
    configDim_add_const hm, configDim_smul hk.ne', configDim_comp_linearIsometry]

/-- In a finite-dimensional ambient space `E`, `configDim m q ≤ Module.finrank ℝ E`. -/
lemma configDim_le_finrank [FiniteDimensional ℝ E] (m : Fin N → ℝ) (q : Fin N → E) :
    configDim m q ≤ Module.finrank ℝ E :=
  Submodule.finrank_le _

/-- A collision-free $N$-body configuration `q : Fin N → E` is a **Dziobek configuration** for mass
vector `m` if `configDim m q + 2 = N` (equivalently, `dim span {q_i - q_0(m, q)} = N - 2` with
`N ≥ 2`), i.e., one dimension below the maximal $(N - 1)$-dimensional simplex dimension. -/
def IsDziobekConfig (m : Fin N → ℝ) (q : Fin N → E) : Prop :=
  IsCollisionFree q ∧ configDim m q + 2 = N

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.IsDziobekConfig`. -/
lemma isDziobekConfig_def (m : Fin N → ℝ) (q : Fin N → E) :
    IsDziobekConfig m q = (IsCollisionFree q ∧ configDim m q + 2 = N) := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.IsDziobekConfig`. -/
@[simp, grind =]
lemma isDziobekConfig_iff {m : Fin N → ℝ} {q : Fin N → E} :
    IsDziobekConfig m q ↔ IsCollisionFree q ∧ configDim m q + 2 = N := by rfl

/-- A **Dziobek central configuration** for mass vector `m` is an unnormalized central configuration
`q` whose centered position span has dimension `N - 2` (`configDim m q + 2 = N`). -/
def IsDziobekCentralConfig (m : Fin N → ℝ) (q : Fin N → E) : Prop :=
  IsCentralConfig m q ∧ configDim m q + 2 = N

/-- Definitional unfolding of `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig`. -/
lemma isDziobekCentralConfig_def (m : Fin N → ℝ) (q : Fin N → E) :
    IsDziobekCentralConfig m q = (IsCentralConfig m q ∧ configDim m q + 2 = N) := by rfl

/-- Characterization of `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig`. -/
@[simp, grind =]
lemma isDziobekCentralConfig_iff {m : Fin N → ℝ} {q : Fin N → E} :
    IsDziobekCentralConfig m q ↔ IsCentralConfig m q ∧ configDim m q + 2 = N := by rfl

/-- Every Dziobek central configuration is a Dziobek configuration. -/
lemma IsDziobekCentralConfig.isDziobekConfig {m : Fin N → ℝ} {q : Fin N → E}
    (hq : IsDziobekCentralConfig m q) : IsDziobekConfig m q :=
  ⟨hq.1.isCollisionFree, hq.2⟩

/-- Simultaneous permutation invariance of `PaperLib.Dynamics.NBodyGeometry.IsDziobekConfig`. -/
theorem isDziobekConfig_comp_equiv_iff (σ : Fin N ≃ Fin N) {m : Fin N → ℝ} {q : Fin N → E} :
    IsDziobekConfig (m ∘ σ) (q ∘ σ) ↔ IsDziobekConfig m q := by
  simp only [isDziobekConfig_iff, isCollisionFree_comp_equiv_iff, configDim_comp_equiv]

/-- Nonzero mass-rescaling invariance of `PaperLib.Dynamics.NBodyGeometry.IsDziobekConfig`. -/
theorem isDziobekConfig_smul_mass_iff {c : ℝ} (hc : c ≠ 0) {m : Fin N → ℝ} {q : Fin N → E} :
    IsDziobekConfig (c • m) q ↔ IsDziobekConfig m q := by
  simp only [isDziobekConfig_iff, configDim_smul_mass hc]

/-- Euclidean similarity invariance of `PaperLib.Dynamics.NBodyGeometry.IsDziobekConfig` when
`totalMass m ≠
0`. -/
theorem IsSimilarConfig.isDziobekConfig_iff {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q₁ q₂ : Fin N → E} (h : IsSimilarConfig q₁ q₂) :
    IsDziobekConfig m q₁ ↔ IsDziobekConfig m q₂ := by
  rw [NBodyGeometry.isDziobekConfig_iff, NBodyGeometry.isDziobekConfig_iff,
    h.isCollisionFree_iff, h.configDim_eq hm]

/-- Translation invariance of `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig` when
`totalMass m ≠
0`. -/
theorem isDziobekCentralConfig_add_const_iff {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : Fin N → E} (v : E) :
    IsDziobekCentralConfig m (fun i ↦ q i + v) ↔ IsDziobekCentralConfig m q := by
  simp only [isDziobekCentralConfig_iff, isCentralConfig_add_const_iff hm, configDim_add_const hm]

/-- Nonzero scalar homothety invariance of `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig`.
-/
theorem isDziobekCentralConfig_smul_iff {r : ℝ} (hr : r ≠ 0) {m : Fin N → ℝ} {q : Fin N → E} :
    IsDziobekCentralConfig m (r • q) ↔ IsDziobekCentralConfig m q := by
  simp only [isDziobekCentralConfig_iff, isCentralConfig_smul_iff hr, configDim_smul hr]

/-- Linear-isometry invariance of `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig`. -/
theorem isDziobekCentralConfig_comp_linearIsometry_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ι : F →ₗᵢ[ℝ] E) {m : Fin N → ℝ} {q : Fin N → F} :
    IsDziobekCentralConfig m (ι ∘ q) ↔ IsDziobekCentralConfig m q := by
  simp only [isDziobekCentralConfig_iff, isCentralConfig_comp_linearIsometry_iff,
    configDim_comp_linearIsometry]

/-- Simultaneous permutation invariance of `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig`.
-/
theorem isDziobekCentralConfig_comp_equiv_iff (σ : Fin N ≃ Fin N) {m : Fin N → ℝ}
    {q : Fin N → E} :
    IsDziobekCentralConfig (m ∘ σ) (q ∘ σ) ↔ IsDziobekCentralConfig m q := by
  simp only [isDziobekCentralConfig_iff, isCentralConfig_comp_equiv_iff, configDim_comp_equiv]

/-- Nonzero mass-rescaling invariance of `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig`.
-/
theorem isDziobekCentralConfig_smul_mass_iff {c : ℝ} (hc : c ≠ 0) {m : Fin N → ℝ}
    {q : Fin N → E} :
    IsDziobekCentralConfig (c • m) q ↔ IsDziobekCentralConfig m q := by
  simp only [isDziobekCentralConfig_iff, isCentralConfig_smul_mass_iff hc, configDim_smul_mass hc]

/-- Euclidean similarity invariance of `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig` when
`totalMass m ≠ 0`. -/
theorem IsSimilarConfig.isDziobekCentralConfig_iff {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q₁ q₂ : Fin N → E} (h : IsSimilarConfig q₁ q₂) :
    IsDziobekCentralConfig m q₁ ↔ IsDziobekCentralConfig m q₂ := by
  rw [NBodyGeometry.isDziobekCentralConfig_iff, NBodyGeometry.isDziobekCentralConfig_iff,
    h.isCentralConfig_iff hm, h.configDim_eq hm]

/-- In a $2$-dimensional real normed space (`Module.finrank ℝ E = 2`), a $4$-body configuration with
`totalMass m ≠ 0` is a Dziobek configuration if and only if it is collision-free and its points are
not collinear (`¬ Collinear ℝ (Set.range q)`). -/
theorem isDziobekConfig_fin_four_iff_not_collinear [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {m : Fin 4 → ℝ} (hm : totalMass m ≠ 0) {q : Fin 4 → E} :
    IsDziobekConfig m q ↔ IsCollisionFree q ∧ ¬ Collinear ℝ (Set.range q) := by
  have hle : configDim m q ≤ 2 := hdim ▸ configDim_le_finrank m q
  rw [isDziobekConfig_iff, collinear_iff_finrank_le_one, ← configDim_eq_finrank_vectorSpan hm]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- In a $2$-dimensional real normed space (`Module.finrank ℝ E = 2`), a $4$-body configuration with
`totalMass m ≠ 0` is a Dziobek central configuration if and only if it is a non-collinear central
configuration. -/
theorem isDziobekCentralConfig_fin_four_iff_not_collinear [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {m : Fin 4 → ℝ} (hm : totalMass m ≠ 0) {q : Fin 4 → E} :
    IsDziobekCentralConfig m q ↔ IsCentralConfig m q ∧ ¬ Collinear ℝ (Set.range q) := by
  have hle : configDim m q ≤ 2 := hdim ▸ configDim_le_finrank m q
  rw [isDziobekCentralConfig_iff, collinear_iff_finrank_le_one,
    ← configDim_eq_finrank_vectorSpan hm]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Specialization of
`PaperLib.Dynamics.NBodyGeometry.isDziobekCentralConfig_fin_four_iff_not_collinear` to
the canonical
plane `EuclideanSpace ℝ (Fin 2)`. -/
lemma isDziobekCentralConfig_fin_four_euclideanSpace_iff {m : Fin 4 → ℝ} (hm : totalMass m ≠ 0)
    {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} :
    IsDziobekCentralConfig m q ↔ IsCentralConfig m q ∧ ¬ Collinear ℝ (Set.range q) :=
  isDziobekCentralConfig_fin_four_iff_not_collinear (finrank_euclideanSpace_fin (𝕜 := ℝ)) hm

end SpanAndDimension

section DziobekWitnesses

/-- Positive witness for `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig` and
`PaperLib.Dynamics.NBodyGeometry.IsDziobekConfig` in any
nontrivial normed space `E`: the equal-mass symmetric collinear $3$-body Euler central configuration
`![-v, 0, v]` has `configDim m q = 1 = 3 - 2`. -/
theorem exists_isDziobekCentralConfig_fin_three {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (m : Fin 3 → ℝ) (q : Fin 3 → E), (∀ i, 0 < m i) ∧ IsDziobekCentralConfig m q := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := ‖w‖⁻¹ • w
  have hv1 : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (by rw [← hv1, h, norm_zero])
  let m : Fin 3 → ℝ := fun _ ↦ 1
  let q : Fin 3 → E := ![-v, 0, v]
  have hbary : barycenter m q = 0 := by
    rw [barycenter_def, show (∑ i : Fin 3, m i • q i) = 0 by
      rw [Fin.sum_univ_three]; simp [m, q], smul_zero]
  have h2v : ‖-v - v‖ = 2 ∧ ‖v + v‖ = 2 := by
    rw [show -v - v = -((2 : ℝ) • v) by module, norm_neg, ← two_smul ℝ, norm_smul,
      Real.norm_of_nonneg zero_le_two, hv1, mul_one]
    exact ⟨rfl, rfl⟩
  have hk : ∀ k : Fin 3, newtonianGrad m q k + (5 / 4 : ℝ) • (q k - barycenter m q) = 0 := by
    intro k
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three, hbary, sub_zero]
    fin_cases k <;> simp [m, q, hv1, h2v.1, h2v.2] <;> norm_num <;> module
  have hspan : centeredSpan m q = Submodule.span ℝ {v} := by
    rw [centeredSpan_eq_span_range hbary]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨2, rfl⟩)))
    rintro x ⟨i, rfl⟩
    fin_cases i
    exacts [Submodule.neg_mem _ (Submodule.subset_span rfl), Submodule.zero_mem _,
      Submodule.subset_span rfl]
  exact ⟨m, q, fun _ ↦ zero_lt_one, isCentralConfig_iff.mpr
    ⟨5 / 4, isCentralConfigWith_iff.mpr ⟨isCollisionFree_neg_zero_self hv, hk⟩⟩,
    by rw [configDim_def, hspan, finrank_span_singleton hv]⟩

/-- Negative witness for `PaperLib.Dynamics.NBodyGeometry.IsDziobekCentralConfig` and
`PaperLib.Dynamics.NBodyGeometry.IsDziobekConfig` in any
nontrivial inner-product space `E`: a $4$-body Moulton collinear central configuration has
`configDim m q = 1 ≠ 2`, so it is a central configuration that is not Dziobek. -/
theorem exists_isCentralConfig_not_isDziobekCentralConfig_fin_four {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (m : Fin 4 → ℝ) (q : Fin 4 → E), (∀ i, 0 < m i) ∧ IsCentralConfig m q ∧
      ¬ IsDziobekCentralConfig m q ∧ ¬ IsDziobekConfig m q := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have he : ‖‖w‖⁻¹ • w‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let ι : ℝ →ₗᵢ[ℝ] E := LinearIsometry.toSpanSingleton ℝ E he
  let m : Fin 4 → ℝ := fun _ ↦ 1
  obtain ⟨s₀, hmono, hs₀⟩ := exists_strictMono_isCentralConfiguration_real (N := 4) (by omega)
    (fun (_ : Fin 4) ↦ zero_lt_one)
  have hdim : configDim m (ι ∘ s₀) = 1 := by
    rw [configDim_comp_linearIsometry, configDim_eq_finrank_vectorSpan (by simp [totalMass_def, m])]
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range s₀)) ≤ 1 := by
      simpa using Submodule.finrank_le (vectorSpan ℝ (Set.range s₀))
    have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ (Set.range s₀)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨s₀ 1 -ᵥ s₀ 0,
        vsub_mem_vectorSpan ℝ (Set.mem_range_self 1) (Set.mem_range_self 0)⟩, by
          simpa [Subtype.ext_iff, vsub_eq_sub, sub_eq_zero] using
            (hmono (by decide : (0 : Fin 4) < 1)).ne'⟩
    omega
  exact ⟨m, ι ∘ s₀, fun _ ↦ zero_lt_one, (isCentralConfig_comp_linearIsometry_iff ι).mpr
    (hs₀.isCentralConfig (fun _ ↦ zero_lt_one) (by omega)),
    fun h ↦ by have := h.2; omega, fun h ↦ by have := h.2; omega⟩

end DziobekWitnesses

end DziobekConfigurations

end PaperLib.Dynamics.NBodyGeometry
