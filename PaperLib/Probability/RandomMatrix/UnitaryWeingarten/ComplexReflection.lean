module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Complex Reflections, Reflection Matrices, and Neretin Projections

This module develops the deterministic linear-algebraic and measurable theory of complex
reflections on `ℂⁿ`, the explicit reflection matrix `R_n(x)` (`Matrix.reflectionMat`) and its
rank-one difference `P_n(x) = I - R_n(x)` (`Matrix.reflectionDiffMat`), the top-left block
embedding `V ↦ diag(V, 1)` (`Matrix.unitaryBlockDiagOne`), Neretin's projection
`π_n : U(n + 1) → U(n)` (`Matrix.neretinProj`), and the measurable equivalence
`S^{2n+1} × U(n) ≃ᵐ U(n + 1)` (`Matrix.reflectionBlockEquiv`).

## Main declarations

* `Matrix.complexReflectionLinear`, `Matrix.complexReflectionMat`, `Matrix.IsComplexReflection`:
  complex reflections `v ↦ v - (1 - α) (⟪a, v⟫_ℂ / ⟪a, a⟫_ℂ) a` on `EuclideanSpace ℂ (Fin n)`,
  unitarity (`Matrix.complexReflectionMat_mem_unitaryGroup`), and existence and uniqueness of a
  complex reflection mapping one unit vector to another
  (`Matrix.existsUnique_isComplexReflection_mulVec_eq`).
* `Matrix.reflectionMat`, `Matrix.reflectionDiffMat`, `Matrix.reflectionUnitary`: the explicit
  reflection matrix sending `e_{n+1}` to a unit vector `x`, its rank-one difference `I - R_n(x)`
  with explicit block entry formulas, measurability (`Matrix.measurable_reflectionUnitary`), and
  continuity off the pole `x_{n+1} = 1` (`Matrix.continuousOn_reflectionUnitary`).
* `Matrix.unitaryBlockDiagOne`: the monoid embedding `U(n) →* U(n + 1)` placing `V` in the top-left
  `n × n` block, characterized by stabilizing `e_{n+1}`
  (`Matrix.mem_range_unitaryBlockDiagOne_iff`).
* `Matrix.lastColSphere`, `Matrix.neretinProj`, `Matrix.reflectionBlockEquiv`: the last-column
  projection `U(n + 1) → S^{2n+1}`, Neretin's projection `U(n + 1) → U(n)`, the factorization
  `(reflectionUnitary (lastColSphere U))⁻¹ * U = unitaryBlockDiagOne (neretinProj U)`, the
  measurable equivalence `S^{2n+1} × U(n) ≃ᵐ U(n + 1)`, and left-action compatibility
  (`Matrix.exists_unitaryBlockDiagOne_mul_reflectionUnitary`).

## References

* Benoît Collins, Sho Matsumoto, *Weingarten Calculus with Virtual Isometries*, arXiv:2510.21186
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Complex reflections on `ℂⁿ` -/

section ComplexReflection

/-- The complex reflection `v ↦ v - (1 - α) (⟪a, v⟫_ℂ / ⟪a, a⟫_ℂ) • a` on `ℂⁿ` along the vector
`a` with eigenvalue `α`. By Mathlib's inner product convention `⟪a, v⟫_ℂ` is conjugate-linear in
`a` and linear in `v`. -/
def complexReflectionLinear {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) (α : ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun v := v - ((1 - α) * (⟪a, v⟫_ℂ / ⟪a, a⟫_ℂ)) • a
  map_add' u v := by
    rw [inner_add_right, add_div, mul_add, add_smul]
    abel
  map_smul' c v := by
    rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

/-- Evaluation of `Matrix.complexReflectionLinear`. -/
@[simp]
theorem complexReflectionLinear_apply {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) (α : ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    complexReflectionLinear a α v = v - ((1 - α) * (⟪a, v⟫_ℂ / ⟪a, a⟫_ℂ)) • a :=
  rfl

/-- Applying a complex reflection along a nonzero vector `a` to `a` itself multiplies it by `α`. -/
theorem complexReflectionLinear_apply_self {n : ℕ} {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    (α : ℂ) : complexReflectionLinear a α a = α • a := by
  have haa : ⟪a, a⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha
  rw [complexReflectionLinear_apply, div_self haa, mul_one, sub_smul, one_smul]
  abel

/-- A complex reflection along `a` fixes every vector orthogonal to `a`. -/
theorem complexReflectionLinear_apply_of_inner_eq_zero {n : ℕ} {a w : EuclideanSpace ℂ (Fin n)}
    (α : ℂ) (hw : ⟪a, w⟫_ℂ = 0) : complexReflectionLinear a α w = w := by
  simp [hw]

/-- A complex reflection along a nonzero vector `a` with unit eigenvalue `‖α‖ = 1` preserves
inner products on `ℂⁿ`. -/
theorem inner_complexReflectionLinear_map_map {n : ℕ} {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    {α : ℂ} (hα : ‖α‖ = 1) (u v : EuclideanSpace ℂ (Fin n)) :
    ⟪complexReflectionLinear a α u, complexReflectionLinear a α v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have haa : ⟪a, a⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha
  have hconj_aa : starRingEnd ℂ ⟪a, a⟫_ℂ = ⟪a, a⟫_ℂ := by
    simp
  have hconj_α : starRingEnd ℂ α * α = 1 := by
    rw [Complex.conj_mul', hα, Complex.ofReal_one, one_pow]
  set c : ℂ := (1 - α) / ⟪a, a⟫_ℂ
  have hc : starRingEnd ℂ c = (1 - starRingEnd ℂ α) / ⟪a, a⟫_ℂ := by
    simp only [c, map_div₀, map_sub, map_one, hconj_aa]
  have hcoeff : -c - starRingEnd ℂ c + starRingEnd ℂ c * c * ⟪a, a⟫_ℂ = 0 := by
    simp only [c, hc]
    field_simp
    linear_combination hconj_α
  have hlin (x : EuclideanSpace ℂ (Fin n)) :
      complexReflectionLinear a α x = x - (c * ⟪a, x⟫_ℂ) • a := by
    simp only [complexReflectionLinear_apply, c]
    congr 2
    ring
  rw [hlin u, hlin v, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, map_mul, inner_conj_symm u a]
  have hid :
      ⟪u, v⟫_ℂ - c * ⟪a, v⟫_ℂ * ⟪u, a⟫_ℂ -
          (starRingEnd ℂ c * ⟪u, a⟫_ℂ * ⟪a, v⟫_ℂ -
            starRingEnd ℂ c * ⟪u, a⟫_ℂ * (c * ⟪a, v⟫_ℂ * ⟪a, a⟫_ℂ)) =
        ⟪u, v⟫_ℂ + ⟪u, a⟫_ℂ * ⟪a, v⟫_ℂ *
          (-c - starRingEnd ℂ c + starRingEnd ℂ c * c * ⟪a, a⟫_ℂ) := by
    ring
  rw [hid, hcoeff, mul_zero, add_zero]

/-- The matrix of the complex reflection along `a : EuclideanSpace ℂ (Fin n)` with eigenvalue
`α : ℂ` in the standard basis of `ℂⁿ`. -/
def complexReflectionMat {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) (α : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) -
      (1 - α) * (a i * starRingEnd ℂ (a j)) / (∑ k, (‖a k‖ : ℂ) ^ 2)

/-- Definitional expansion of `Matrix.complexReflectionMat`. -/
theorem complexReflectionMat_def {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) (α : ℂ) :
    complexReflectionMat a α =
      Matrix.of fun i j ↦
        (if i = j then 1 else 0) -
          (1 - α) * (a i * starRingEnd ℂ (a j)) / (∑ k, (‖a k‖ : ℂ) ^ 2) :=
  rfl

/-- Entrywise formula for `Matrix.complexReflectionMat`. -/
theorem complexReflectionMat_apply {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) (α : ℂ) (i j : Fin n) :
    complexReflectionMat a α i j =
      (if i = j then 1 else 0) -
        (1 - α) * (a i * starRingEnd ℂ (a j)) / (∑ k, (‖a k‖ : ℂ) ^ 2) :=
  rfl

private lemma sum_norm_sq_eq_inner_self {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) :
    (∑ k : Fin n, (‖a k‖ : ℂ) ^ 2) = ⟪a, a⟫_ℂ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply', Complex.conj_mul']

/-- Multiplication by `complexReflectionMat a α` implements `complexReflectionLinear a α`. -/
theorem complexReflectionMat_mulVec {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) (α : ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    complexReflectionMat a α *ᵥ v.ofLp = (complexReflectionLinear a α v).ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, complexReflectionMat_apply, complexReflectionLinear_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sum_norm_sq_eq_inner_self]
  have h1 :
      (∑ j : Fin n,
          ((if i = j then (1 : ℂ) else 0) -
            (1 - α) * (a.ofLp i * starRingEnd ℂ (a.ofLp j)) / ⟪a, a⟫_ℂ) * v.ofLp j) =
        v.ofLp i -
          ∑ j : Fin n,
            (1 - α) * (a.ofLp i * starRingEnd ℂ (a.ofLp j)) / ⟪a, a⟫_ℂ * v.ofLp j := by
    simp [sub_mul, Finset.sum_sub_distrib]
  rw [h1, sub_right_inj, PiLp.inner_apply a v]
  simp_rw [RCLike.inner_apply']
  rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- On `EuclideanSpace ℂ (Fin n)`, the linear map of `complexReflectionMat a α` is
`complexReflectionLinear a α`. -/
@[simp]
theorem toEuclideanLin_complexReflectionMat {n : ℕ} (a : EuclideanSpace ℂ (Fin n)) (α : ℂ) :
    toEuclideanLin (complexReflectionMat a α) = complexReflectionLinear a α := by
  ext v i
  exact congrFun (complexReflectionMat_mulVec a α v) i

/-- A complex reflection matrix along a nonzero vector `a` with `‖α‖ = 1` is unitary. -/
theorem complexReflectionMat_mem_unitaryGroup {n : ℕ} {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    {α : ℂ} (hα : ‖α‖ = 1) :
    complexReflectionMat a α ∈ unitaryGroup (Fin n) ℂ := by
  refine mem_unitaryGroup_iff_inner_toEuclideanCLM.mpr fun u v ↦ ?_
  simp only [toEuclideanCLM_apply, toEuclideanLin_complexReflectionMat]
  exact inner_complexReflectionLinear_map_map ha hα u v

/-- Multiplying a nonzero vector `a` by `complexReflectionMat a α` scales it by `α`. -/
theorem complexReflectionMat_apply_self {n : ℕ} {a : EuclideanSpace ℂ (Fin n)} (ha : a ≠ 0)
    (α : ℂ) : complexReflectionMat a α *ᵥ a.ofLp = α • a.ofLp := by
  rw [complexReflectionMat_mulVec, complexReflectionLinear_apply_self ha α]
  rfl

/-- `complexReflectionMat a α` fixes every vector orthogonal to `a`. -/
theorem complexReflectionMat_apply_of_inner_eq_zero {n : ℕ} {a w : EuclideanSpace ℂ (Fin n)}
    (α : ℂ) (hw : ⟪a, w⟫_ℂ = 0) :
    complexReflectionMat a α *ᵥ w.ofLp = w.ofLp := by
  rw [complexReflectionMat_mulVec, complexReflectionLinear_apply_of_inner_eq_zero α hw]

/-- A matrix `R : Matrix (Fin n) (Fin n) ℂ` is a **complex reflection** if it is unitary and
either `R = 1` or `1 - R` has rank `1`. -/
def IsComplexReflection {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  R ∈ unitaryGroup (Fin n) ℂ ∧
    (R = 1 ∨ Module.finrank ℂ (LinearMap.range (1 - R.mulVecLin)) = 1)

/-- Definitional unfolding of `Matrix.IsComplexReflection`. -/
theorem isComplexReflection_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    IsComplexReflection R ↔
      R ∈ unitaryGroup (Fin n) ℂ ∧
        (R = 1 ∨ Module.finrank ℂ (LinearMap.range (1 - R.mulVecLin)) = 1) :=
  Iff.rfl

/-- Characterization of `Matrix.IsComplexReflection` in terms of `Matrix.rank (1 - R)`. -/
theorem isComplexReflection_iff_rank {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} :
    IsComplexReflection R ↔ R ∈ unitaryGroup (Fin n) ℂ ∧ (R = 1 ∨ (1 - R).rank = 1) := by
  have hmulVec : (1 - R).mulVecLin = 1 - R.mulVecLin := by
    ext v i
    simp
  rw [isComplexReflection_def, ← Matrix.finrank_range_mulVecLin, hmulVec]

/-- The identity matrix is a complex reflection. -/
@[simp]
theorem isComplexReflection_one {n : ℕ} : IsComplexReflection (1 : Matrix (Fin n) (Fin n) ℂ) :=
  ⟨one_mem _, Or.inl rfl⟩

/-- Every `complexReflectionMat a α` with `a ≠ 0` and `‖α‖ = 1` is a complex reflection. -/
theorem isComplexReflection_complexReflectionMat {n : ℕ} {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ≠ 0) {α : ℂ} (hα : ‖α‖ = 1) :
    IsComplexReflection (complexReflectionMat a α) := by
  refine ⟨complexReflectionMat_mem_unitaryGroup ha hα, ?_⟩
  by_cases h1 : α = 1
  · left
    ext i j
    simp [complexReflectionMat_apply, h1, Matrix.one_apply]
  · right
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have haa : ⟪a, a⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha
    have ha_lp : a.ofLp ≠ 0 := fun h ↦ ha ((WithLp.ofLp_injective 2) h)
    have hrange :
        LinearMap.range (1 - (complexReflectionMat a α).mulVecLin) = Submodule.span ℂ {a.ofLp} := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨v, rfl⟩
        have hv :
            (1 - (complexReflectionMat a α).mulVecLin) v =
              ((1 - α) * (⟪a, WithLp.toLp 2 v⟫_ℂ / ⟪a, a⟫_ℂ)) • a.ofLp := by
          have hm := complexReflectionMat_mulVec a α (WithLp.toLp 2 v)
          simp only [complexReflectionLinear_apply, WithLp.ofLp_sub, WithLp.ofLp_smul] at hm
          simp only [LinearMap.sub_apply, one_apply_eq_self, mulVecLin_apply, hm]
          abel
        rw [hv]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨(1 - α)⁻¹ • a.ofLp, ?_⟩
        simp only [LinearMap.sub_apply, one_apply_eq_self, mulVecLin_apply, mulVec_smul,
          complexReflectionMat_apply_self ha α]
        rw [← smul_sub]
        have ha_sub : a.ofLp - α • a.ofLp = (1 - α) • a.ofLp := by
          rw [sub_smul, one_smul]
        rw [ha_sub, smul_smul, inv_mul_cancel₀ h1α, one_smul]
    rw [hrange, finrank_span_singleton ha_lp]

private lemma one_sub_inner_ne_zero_of_ne {n : ℕ} {e m : EuclideanSpace ℂ (Fin n)}
    (he : ‖e‖ = 1) (hm : ‖m‖ = 1) (hne : m ≠ e) :
    1 - ⟪m, e⟫_ℂ ≠ 0 := by
  intro h
  have hme : ⟪m, e⟫_ℂ = 1 := sub_eq_zero.mp h |>.symm
  have hem : ⟪e, m⟫_ℂ = 1 := by
    rw [← inner_conj_symm, hme, map_one]
  have hnorm : (‖m - e‖ : ℂ) ^ 2 = ⟪m - e, m - e⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (m - e)).symm
  have hsq : (‖m - e‖ : ℂ) ^ 2 = 0 := by
    rw [hnorm, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he, hm, hme, hem]
    norm_num
  have hsq_real : ‖m - e‖ ^ 2 = 0 := by
    exact_mod_cast hsq
  have hzero : ‖m - e‖ = 0 := sq_eq_zero_iff.mp hsq_real
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp hzero))

private lemma norm_neg_one_sub_inner_div {n : ℕ} {e m : EuclideanSpace ℂ (Fin n)}
    (he : ‖e‖ = 1) (hm : ‖m‖ = 1) (hne : m ≠ e) :
    ‖-((1 - ⟪e, m⟫_ℂ) / (1 - ⟪m, e⟫_ℂ))‖ = 1 := by
  have hden : 1 - ⟪m, e⟫_ℂ ≠ 0 := one_sub_inner_ne_zero_of_ne he hm hne
  have hconj : 1 - ⟪e, m⟫_ℂ = starRingEnd ℂ (1 - ⟪m, e⟫_ℂ) := by
    rw [map_sub, map_one, inner_conj_symm]
  rw [norm_neg, norm_div, hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden)]

/-- The explicit complex reflection sending unit vector `e` to a distinct unit vector `m`
actually sends `e` to `m`. -/
theorem complexReflectionMat_sub_mulVec_eq {n : ℕ} {e m : EuclideanSpace ℂ (Fin n)}
    (he : ‖e‖ = 1) (hm : ‖m‖ = 1) (hne : m ≠ e) :
    complexReflectionMat (m - e) (-((1 - ⟪e, m⟫_ℂ) / (1 - ⟪m, e⟫_ℂ))) *ᵥ e.ofLp = m.ofLp := by
  have hden : 1 - ⟪m, e⟫_ℂ ≠ 0 := one_sub_inner_ne_zero_of_ne he hm hne
  have ha : m - e ≠ 0 := sub_ne_zero.mpr hne
  have haa_ne : ⟪m - e, m - e⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha
  have haa : ⟪m - e, m - e⟫_ℂ = (1 - ⟪m, e⟫_ℂ) + (1 - ⟪e, m⟫_ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hm, he]
    norm_num
    ring
  have hae : ⟪m - e, e⟫_ℂ = -(1 - ⟪m, e⟫_ℂ) := by
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he]
    norm_num
  have h1α :
      1 - -((1 - ⟪e, m⟫_ℂ) / (1 - ⟪m, e⟫_ℂ)) = ⟪m - e, m - e⟫_ℂ / (1 - ⟪m, e⟫_ℂ) := by
    rw [haa]
    field_simp
    ring
  rw [complexReflectionMat_mulVec, complexReflectionLinear_apply, h1α, hae]
  have hsc :
      (⟪m - e, m - e⟫_ℂ / (1 - ⟪m, e⟫_ℂ)) * (-(1 - ⟪m, e⟫_ℂ) / ⟪m - e, m - e⟫_ℂ) = -1 := by
    field_simp
  rw [hsc, neg_one_smul, sub_neg_eq_add, add_sub_cancel]

/-- The explicit complex reflection sending unit vector `e` to `m ≠ e` is a complex reflection. -/
theorem isComplexReflection_sub {n : ℕ} {e m : EuclideanSpace ℂ (Fin n)}
    (he : ‖e‖ = 1) (hm : ‖m‖ = 1) (hne : m ≠ e) :
    IsComplexReflection (complexReflectionMat (m - e) (-((1 - ⟪e, m⟫_ℂ) / (1 - ⟪m, e⟫_ℂ)))) :=
  isComplexReflection_complexReflectionMat (sub_ne_zero.mpr hne)
    (norm_neg_one_sub_inner_div he hm hne)

/-- Uniqueness of the complex reflection carrying unit vector `e` to a distinct unit vector `m`. -/
theorem eq_complexReflectionMat_of_isComplexReflection_mulVec_eq {n : ℕ}
    {e m : EuclideanSpace ℂ (Fin n)} (he : ‖e‖ = 1) (hm : ‖m‖ = 1) (hne : m ≠ e)
    {R : Matrix (Fin n) (Fin n) ℂ} (hR : IsComplexReflection R) (hRe : R *ᵥ e.ofLp = m.ofLp) :
    R = complexReflectionMat (m - e) (-((1 - ⟪e, m⟫_ℂ) / (1 - ⟪m, e⟫_ℂ))) := by
  set R₀ := complexReflectionMat (m - e) (-((1 - ⟪e, m⟫_ℂ) / (1 - ⟪m, e⟫_ℂ)))
  have hden : 1 - ⟪m, e⟫_ℂ ≠ 0 := one_sub_inner_ne_zero_of_ne he hm hne
  have ha : m - e ≠ 0 := sub_ne_zero.mpr hne
  have hR_ne : R ≠ 1 := by
    intro h1
    rw [h1, one_mulVec] at hRe
    exact hne (WithLp.ofLp_injective 2 hRe).symm
  have hfinrank : Module.finrank ℂ (LinearMap.range (1 - R.mulVecLin)) = 1 :=
    hR.2.resolve_left hR_ne
  let T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := toEuclideanLin R
  have hTe : T e = m := WithLp.ofLp_injective 2 hRe
  have hT_inner : ∀ u v, ⟪T u, T v⟫_ℂ = ⟪u, v⟫_ℂ := by
    have hu := mem_unitaryGroup_iff_inner_toEuclideanCLM.mp hR.1
    simpa [T, toEuclideanCLM_apply] using hu
  -- The range of `I - T` is `ℂ ∙ (m - e)` because `finrank = 1` and `(I - T) e = -(m - e) ≠ 0`.
  let equivLp : EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] (Fin n → ℂ) := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  have hconj_lin :
      LinearMap.id - T = equivLp.symm.toLinearMap ∘ₗ (1 - R.mulVecLin) ∘ₗ equivLp.toLinearMap := by
    ext v i
    simp [T, equivLp]
  have hrank_T : Module.finrank ℂ (LinearMap.range (LinearMap.id - T)) = 1 := by
    rw [hconj_lin, LinearMap.range_comp, LinearEquiv.finrank_map_eq, LinearMap.range_comp,
      LinearEquiv.range, Submodule.map_top, hfinrank]
  have ha_mem : m - e ∈ LinearMap.range (LinearMap.id - T) := by
    refine ⟨-e, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, hTe]
    abel
  have hrange_T : LinearMap.range (LinearMap.id - T) = Submodule.span ℂ {m - e} :=
    (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ha_mem)
      (by rw [hrank_T, finrank_span_singleton ha])).symm
  -- Any vector `w` orthogonal to `m - e` satisfies `T w = w` by unitarity.
  have hfix_orth : ∀ w : EuclideanSpace ℂ (Fin n), ⟪m - e, w⟫_ℂ = 0 → T w = w := by
    intro w hw
    have hw_range : w - T w ∈ Submodule.span ℂ {m - e} := by
      rw [← hrange_T]
      exact ⟨w, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_range
    have hTw : T w = w - c • (m - e) := by
      rw [hc]
      abel
    have hmw_eq : ⟪m, w⟫_ℂ = ⟪e, w⟫_ℂ := sub_eq_zero.mp (by rwa [← inner_sub_left])
    have hinner_eq : ⟪e, w⟫_ℂ = ⟪m, w - c • (m - e)⟫_ℂ := by
      rw [← hTw, ← hTe, hT_inner]
    rw [inner_sub_right, inner_smul_right, hmw_eq, inner_sub_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hm] at hinner_eq
    norm_num at hinner_eq
    have hc_zero : c * (1 - ⟪m, e⟫_ℂ) = 0 := by
      linear_combination hinner_eq
    rcases mul_eq_zero.mp hc_zero with rfl | h0
    · simp [hTw]
    · exact absurd h0 hden
  -- Decompose any `v` along `e` and `(m - e)ᗮ`, since `⟪m - e, e⟫_ℂ = -(1 - ⟪m, e⟫_ℂ) ≠ 0`.
  have hae : ⟪m - e, e⟫_ℂ = -(1 - ⟪m, e⟫_ℂ) := by
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he]
    norm_num
  have hae_ne : ⟪m - e, e⟫_ℂ ≠ 0 := by
    rw [hae]
    exact neg_ne_zero.mpr hden
  have hT_eq_T₀ : T = toEuclideanLin R₀ := by
    ext v : 1
    set μ : ℂ := ⟪m - e, v⟫_ℂ / ⟪m - e, e⟫_ℂ
    set w : EuclideanSpace ℂ (Fin n) := v - μ • e
    have hw : ⟪m - e, w⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hae_ne, sub_self]
    have hv : v = μ • e + w := by
      simp [w]
    have hT₀e : toEuclideanLin R₀ e = m :=
      WithLp.ofLp_injective 2 (complexReflectionMat_sub_mulVec_eq he hm hne)
    have hT₀w : toEuclideanLin R₀ w = w := by
      apply WithLp.ofLp_injective 2
      exact complexReflectionMat_apply_of_inner_eq_zero _ hw
    rw [hv, map_add, map_smul, map_add, map_smul, hTe, hT₀e, hfix_orth w hw, hT₀w]
  exact toEuclideanLin.injective hT_eq_T₀

/-- **Existence and uniqueness of complex reflections**: for two distinct unit vectors `e` and `m`
in `ℂⁿ`, there exists a unique complex reflection matrix `R` with `R *ᵥ e = m`. -/
theorem existsUnique_isComplexReflection_mulVec_eq {n : ℕ} {e m : EuclideanSpace ℂ (Fin n)}
    (he : ‖e‖ = 1) (hm : ‖m‖ = 1) (hne : m ≠ e) :
    ∃! R : Matrix (Fin n) (Fin n) ℂ, IsComplexReflection R ∧ R *ᵥ e.ofLp = m.ofLp :=
  ⟨complexReflectionMat (m - e) (-((1 - ⟪e, m⟫_ℂ) / (1 - ⟪m, e⟫_ℂ))),
    ⟨isComplexReflection_sub he hm hne, complexReflectionMat_sub_mulVec_eq he hm hne⟩,
    fun _ ⟨hR, hRe⟩ ↦ eq_complexReflectionMat_of_isComplexReflection_mulVec_eq he hm hne hR hRe⟩

end ComplexReflection

/-! ### 2. Explicit reflection matrix `R_n(x)` and rank-one matrix `P_n(x) = I - R_n(x)` -/

section ReflectionMat

/-- The explicit complex reflection matrix `R_n(x)` on `Fin (n + 1)` carrying the last standard
basis vector `e_{n+1}` to a unit vector `x`. When `x (Fin.last n) = 1` it is the identity
matrix. -/
def reflectionMat {n : ℕ} (x : EuclideanSpace ℂ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    if x (Fin.last n) = 1 then (if i = j then 1 else 0)
    else if j = Fin.last n then x i
    else if i = Fin.last n then
      ((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n)))) * starRingEnd ℂ (x j)
    else
      (if i = j then 1 else 0) -
        x i * starRingEnd ℂ (x j) / (1 - starRingEnd ℂ (x (Fin.last n)))

/-- Definitional expansion of `Matrix.reflectionMat`. -/
theorem reflectionMat_def {n : ℕ} (x : EuclideanSpace ℂ (Fin (n + 1))) :
    reflectionMat x =
      Matrix.of fun i j ↦
        if x (Fin.last n) = 1 then (if i = j then 1 else 0)
        else if j = Fin.last n then x i
        else if i = Fin.last n then
          ((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n)))) * starRingEnd ℂ (x j)
        else
          (if i = j then 1 else 0) -
            x i * starRingEnd ℂ (x j) / (1 - starRingEnd ℂ (x (Fin.last n))) :=
  rfl

/-- Entrywise formula for `Matrix.reflectionMat`. -/
theorem reflectionMat_apply {n : ℕ} (x : EuclideanSpace ℂ (Fin (n + 1))) (i j : Fin (n + 1)) :
    reflectionMat x i j =
      if x (Fin.last n) = 1 then (if i = j then 1 else 0)
      else if j = Fin.last n then x i
      else if i = Fin.last n then
        ((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n)))) * starRingEnd ℂ (x j)
      else
        (if i = j then 1 else 0) -
          x i * starRingEnd ℂ (x j) / (1 - starRingEnd ℂ (x (Fin.last n))) :=
  rfl

/-- When `x (Fin.last n) = 1`, `reflectionMat x` is the identity matrix. -/
theorem reflectionMat_of_last_eq_one {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : x (Fin.last n) = 1) : reflectionMat x = 1 := by
  ext i j
  simp [reflectionMat_apply, hx, Matrix.one_apply]

/-- The rank-one difference `P_n(x) = I - R_n(x)`. -/
def reflectionDiffMat {n : ℕ} (x : EuclideanSpace ℂ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  1 - reflectionMat x

/-- Definitional expansion of `Matrix.reflectionDiffMat`. -/
theorem reflectionDiffMat_def {n : ℕ} (x : EuclideanSpace ℂ (Fin (n + 1))) :
    reflectionDiffMat x = 1 - reflectionMat x :=
  rfl

/-- Entrywise formula for `Matrix.reflectionDiffMat`. -/
theorem reflectionDiffMat_apply {n : ℕ} (x : EuclideanSpace ℂ (Fin (n + 1))) (i j : Fin (n + 1)) :
    reflectionDiffMat x i j = (if i = j then 1 else 0) - reflectionMat x i j := by
  simp [reflectionDiffMat_def, Matrix.one_apply]

/-- When `x (Fin.last n) = 1`, `reflectionDiffMat x` is zero. -/
theorem reflectionDiffMat_of_last_eq_one {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : x (Fin.last n) = 1) : reflectionDiffMat x = 0 := by
  simp [reflectionDiffMat_def, reflectionMat_of_last_eq_one hx]

private lemma last_eq_one_iff_eq_single_last {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : ‖x‖ = 1) :
    x (Fin.last n) = 1 ↔ x = EuclideanSpace.single (Fin.last n) 1 := by
  constructor
  · intro hlast
    have hsum : (∑ i : Fin n, ‖x i.castSucc‖ ^ 2) = 0 := by
      have hnorm : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, hlast, norm_one, one_pow] at hnorm
      linarith
    have hcast : ∀ i : Fin n, x i.castSucc = 0 := fun i ↦ by
      have hle : ‖x i.castSucc‖ ^ 2 ≤ ∑ j : Fin n, ‖x j.castSucc‖ ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j.castSucc‖) (Finset.mem_univ i)
      rw [hsum] at hle
      have hsq0 : ‖x i.castSucc‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [hlast]
    · simp [hcast i, (Fin.castSucc_lt_last i).ne]
  · rintro rfl
    simp

/-- For a unit vector `x ≠ e_{n+1}`, `reflectionMat x` equals the unique complex reflection
matrix sending `e_{n+1}` to `x`. -/
theorem reflectionMat_eq_complexReflectionMat {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : ‖x‖ = 1) (hxne : x ≠ EuclideanSpace.single (Fin.last n) 1) :
    reflectionMat x =
      complexReflectionMat (x - EuclideanSpace.single (Fin.last n) 1)
        (-((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n))))) := by
  set e : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  have he : ‖e‖ = 1 := by
    simp [e]
  have hxlast : x (Fin.last n) ≠ 1 := fun h ↦ hxne ((last_eq_one_iff_eq_single_last hx).mp h)
  have hden : 1 - starRingEnd ℂ (x (Fin.last n)) ≠ 0 := by
    intro h
    apply hxlast
    have hconj : starRingEnd ℂ (x (Fin.last n)) = 1 := sub_eq_zero.mp h |>.symm
    simpa using congrArg (starRingEnd ℂ) hconj
  have ha : x - e ≠ 0 := sub_ne_zero.mpr hxne
  have haa_ne : ⟪x - e, x - e⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha
  have hex : ⟪e, x⟫_ℂ = x (Fin.last n) := by
    simp [e, EuclideanSpace.inner_single_left]
  have hxe : ⟪x, e⟫_ℂ = starRingEnd ℂ (x (Fin.last n)) := by
    simp [e, EuclideanSpace.inner_single_right]
  have haa : ⟪x - e, x - e⟫_ℂ = (1 - starRingEnd ℂ (x (Fin.last n))) + (1 - x (Fin.last n)) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hx, he, hxe, hex]
    norm_num
    ring
  have hcoeff :
      (1 - -((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n))))) /
          (∑ k : Fin (n + 1), (‖(x - e) k‖ : ℂ) ^ 2) =
        1 / (1 - starRingEnd ℂ (x (Fin.last n))) := by
    rw [sum_norm_sq_eq_inner_self, haa]
    have haa_sum : (1 - starRingEnd ℂ (x (Fin.last n))) + (1 - x (Fin.last n)) ≠ 0 := by
      rwa [← haa]
    field_simp
    ring
  ext i j
  rw [reflectionMat_apply, complexReflectionMat_apply]
  simp only [hxlast, ↓reduceIte]
  have hsplit :
      (1 - -((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n))))) *
          ((x - e).ofLp i * starRingEnd ℂ ((x - e).ofLp j)) /
          ∑ k : Fin (n + 1), (‖(x - e).ofLp k‖ : ℂ) ^ 2 =
        ((1 - -((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n))))) /
            ∑ k : Fin (n + 1), (‖(x - e).ofLp k‖ : ℂ) ^ 2) *
          ((x - e).ofLp i * starRingEnd ℂ ((x - e).ofLp j)) := by
    ring
  rw [hsplit, hcoeff]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp only [↓reduceIte, e, PiLp.sub_apply, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_eq_same, map_sub, map_one]
    field_simp
    ring
  · have hjne : j'.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j').ne
    simp only [hjne, hjne.symm, ↓reduceIte, e, PiLp.sub_apply, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_eq_same, Pi.single_eq_of_ne hjne, sub_zero]
    field_simp
    ring
  · have hine : i'.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i').ne
    simp only [↓reduceIte, hine, e, PiLp.sub_apply, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_eq_of_ne hine, Pi.single_eq_same, sub_zero, map_sub, map_one]
    field_simp
    ring
  · have hine : i'.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i').ne
    have hjne : j'.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j').ne
    simp only [hjne, hine, ↓reduceIte, e, PiLp.sub_apply, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_eq_of_ne hine, Pi.single_eq_of_ne hjne, sub_zero]
    ring

/-- For every unit vector `x`, `reflectionMat x` is a unitary matrix. -/
theorem reflectionMat_mem_unitaryGroup {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : ‖x‖ = 1) : reflectionMat x ∈ unitaryGroup (Fin (n + 1)) ℂ := by
  by_cases h : x = EuclideanSpace.single (Fin.last n) 1
  · rw [reflectionMat_of_last_eq_one ((last_eq_one_iff_eq_single_last hx).mpr h)]
    exact one_mem _
  · rw [reflectionMat_eq_complexReflectionMat hx h]
    set e : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
    have he : ‖e‖ = 1 := by
      simp [e]
    have hconj_eq :
        -((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n)))) =
          -((1 - ⟪e, x⟫_ℂ) / (1 - ⟪x, e⟫_ℂ)) := by
      simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    rw [hconj_eq]
    exact complexReflectionMat_mem_unitaryGroup (sub_ne_zero.mpr h)
      (norm_neg_one_sub_inner_div he hx h)

/-- For every unit vector `x`, `reflectionMat x` is a complex reflection. -/
theorem isComplexReflection_reflectionMat {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : ‖x‖ = 1) : IsComplexReflection (reflectionMat x) := by
  by_cases h : x = EuclideanSpace.single (Fin.last n) 1
  · rw [reflectionMat_of_last_eq_one ((last_eq_one_iff_eq_single_last hx).mpr h)]
    exact isComplexReflection_one
  · rw [reflectionMat_eq_complexReflectionMat hx h]
    set e : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
    have he : ‖e‖ = 1 := by
      simp [e]
    have hconj_eq :
        -((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n)))) =
          -((1 - ⟪e, x⟫_ℂ) / (1 - ⟪x, e⟫_ℂ)) := by
      simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    rw [hconj_eq]
    exact isComplexReflection_sub he hx h

/-- The unitary reflection matrix associated to a point of the unit sphere `S^{2n+1}`. -/
def reflectionUnitary {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨reflectionMat (x : EuclideanSpace ℂ (Fin (n + 1))),
    reflectionMat_mem_unitaryGroup (mem_sphere_zero_iff_norm.mp x.property)⟩

/-- Definitional unfolding of `Matrix.reflectionUnitary`. -/
theorem reflectionUnitary_def {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    reflectionUnitary x =
      ⟨reflectionMat (x : EuclideanSpace ℂ (Fin (n + 1))),
        reflectionMat_mem_unitaryGroup (mem_sphere_zero_iff_norm.mp x.property)⟩ :=
  rfl

/-- Underlying matrix of `Matrix.reflectionUnitary`. -/
@[simp]
theorem coe_reflectionUnitary {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (reflectionUnitary x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      reflectionMat (x : EuclideanSpace ℂ (Fin (n + 1))) :=
  rfl

/-- The last column of `reflectionMat x` equals `x` whenever `‖x‖ = 1`. -/
@[simp]
theorem reflectionMat_apply_last {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))} (hx : ‖x‖ = 1)
    (i : Fin (n + 1)) : reflectionMat x i (Fin.last n) = x i := by
  by_cases hlast : x (Fin.last n) = 1
  · have hx_eq := (last_eq_one_iff_eq_single_last hx).mp hlast
    rw [reflectionMat_of_last_eq_one hlast, Matrix.one_apply, hx_eq]
    simp [EuclideanSpace.single, PiLp.single_apply]
  · simp [reflectionMat_apply, hlast]

/-- Multiplying `reflectionMat x` by the last standard basis vector returns `x` when `‖x‖ = 1`. -/
theorem reflectionMat_mulVec_single_last {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : ‖x‖ = 1) : reflectionMat x *ᵥ Pi.single (Fin.last n) 1 = x.ofLp := by
  ext i
  rw [mulVec_single_one, col_apply, reflectionMat_apply_last hx i]

/-- Off the pole `x (Fin.last n) = 1`, the top-left `n × n` entries of `reflectionDiffMat x`
are `x_i \overline{x_j} / (1 - \overline{x_{n+1}})`. -/
theorem reflectionDiffMat_apply_castSucc_castSucc {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : x (Fin.last n) ≠ 1) (i j : Fin n) :
    reflectionDiffMat x i.castSucc j.castSucc =
      x i.castSucc * starRingEnd ℂ (x j.castSucc) / (1 - starRingEnd ℂ (x (Fin.last n))) := by
  have hi : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
  have hj : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
  rw [reflectionDiffMat_apply, reflectionMat_apply]
  simp only [hx, hj, hi, ↓reduceIte]
  ring

/-- Off the pole `x (Fin.last n) = 1`, the last-row entries of `reflectionDiffMat x` (for
`j < n`) are `-((1 - x_{n+1}) / (1 - \overline{x_{n+1}})) \overline{x_j}`. -/
theorem reflectionDiffMat_apply_last_castSucc {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : x (Fin.last n) ≠ 1) (j : Fin n) :
    reflectionDiffMat x (Fin.last n) j.castSucc =
      -((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n)))) *
        starRingEnd ℂ (x j.castSucc) := by
  have hj : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
  have hne : Fin.last n ≠ j.castSucc := hj.symm
  rw [reflectionDiffMat_apply, reflectionMat_apply]
  simp only [hx, hj, hne, ↓reduceIte]
  ring

/-- For a unit vector `x`, the last-column entries of `reflectionDiffMat x` above the corner are
`-x_i`. -/
theorem reflectionDiffMat_apply_castSucc_last {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : ‖x‖ = 1) (i : Fin n) :
    reflectionDiffMat x i.castSucc (Fin.last n) = -x i.castSucc := by
  have hi : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
  rw [reflectionDiffMat_apply, reflectionMat_apply_last hx]
  simp only [hi, ↓reduceIte, zero_sub]

/-- For a unit vector `x`, the bottom-right entry of `reflectionDiffMat x` is `1 - x_{n+1}`. -/
theorem reflectionDiffMat_apply_last_last {n : ℕ} {x : EuclideanSpace ℂ (Fin (n + 1))}
    (hx : ‖x‖ = 1) :
    reflectionDiffMat x (Fin.last n) (Fin.last n) = 1 - x (Fin.last n) := by
  rw [reflectionDiffMat_apply, reflectionMat_apply_last hx]
  simp only [↓reduceIte]

/-- Measurability of `x ↦ reflectionMat x`. -/
@[fun_prop]
theorem measurable_reflectionMat {n : ℕ} :
    Measurable (reflectionMat (n := n)) := by
  rw [Matrix.measurable_iff]
  intro i j
  have hcoord (k : Fin (n + 1)) :
      Measurable fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦ x k :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℂ) k).measurable
  have hset : MeasurableSet {x : EuclideanSpace ℂ (Fin (n + 1)) | x (Fin.last n) = 1} :=
    measurableSet_eq_fun (hcoord (Fin.last n)) measurable_const
  refine Measurable.ite hset measurable_const ?_
  by_cases hj : j = Fin.last n
  · simp only [hj, ↓reduceIte]
    exact hcoord i
  · simp only [hj, ↓reduceIte]
    by_cases hi : i = Fin.last n
    · simp only [hi, ↓reduceIte]
      have h1 : Measurable fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦ 1 - x (Fin.last n) :=
        measurable_const.sub (hcoord (Fin.last n))
      have h2 :
          Measurable fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦
            1 - starRingEnd ℂ (x (Fin.last n)) :=
        measurable_const.sub (continuous_star.measurable.comp (hcoord (Fin.last n)))
      exact (h1.div h2).mul (continuous_star.measurable.comp (hcoord j))
    · simp only [hi, ↓reduceIte]
      have hnum :
          Measurable fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦
            x i * starRingEnd ℂ (x j) :=
        (hcoord i).mul (continuous_star.measurable.comp (hcoord j))
      have hden :
          Measurable fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦
            1 - starRingEnd ℂ (x (Fin.last n)) :=
        measurable_const.sub (continuous_star.measurable.comp (hcoord (Fin.last n)))
      exact measurable_const.sub (hnum.div hden)

/-- Continuity of `x ↦ reflectionMat x` away from the pole `x (Fin.last n) = 1`. -/
theorem continuousOn_reflectionMat {n : ℕ} :
    ContinuousOn (reflectionMat (n := n))
      {x : EuclideanSpace ℂ (Fin (n + 1)) | x (Fin.last n) ≠ 1} := by
  have hentry (i j : Fin (n + 1)) :
      ContinuousOn (fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦ reflectionMat x i j)
        {x : EuclideanSpace ℂ (Fin (n + 1)) | x (Fin.last n) ≠ 1} := by
    have hcoord (k : Fin (n + 1)) :
        Continuous fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦ x k :=
      PiLp.continuous_apply 2 (fun _ ↦ ℂ) k
    have hden_ne :
        ∀ x ∈ {x : EuclideanSpace ℂ (Fin (n + 1)) | x (Fin.last n) ≠ 1},
          1 - starRingEnd ℂ (x (Fin.last n)) ≠ 0 := fun x hx h ↦ by
      apply hx
      have hconj : starRingEnd ℂ (x (Fin.last n)) = 1 := sub_eq_zero.mp h |>.symm
      simpa using congrArg (starRingEnd ℂ) hconj
    by_cases hj : j = Fin.last n
    · refine (hcoord i).continuousOn.congr fun x hx ↦ ?_
      simp [reflectionMat_apply, Set.mem_ofPred_eq.mp hx, hj]
    · by_cases hi : i = Fin.last n
      · have hc :
            ContinuousOn
              (fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦
                ((1 - x (Fin.last n)) / (1 - starRingEnd ℂ (x (Fin.last n)))) *
                  starRingEnd ℂ (x j))
              {x : EuclideanSpace ℂ (Fin (n + 1)) | x (Fin.last n) ≠ 1} :=
          ((continuousOn_const.sub (hcoord (Fin.last n)).continuousOn).div
            (continuousOn_const.sub (continuous_star.comp (hcoord (Fin.last n))).continuousOn)
            hden_ne).mul (continuous_star.comp (hcoord j)).continuousOn
        refine hc.congr fun x hx ↦ ?_
        simp [reflectionMat_apply, Set.mem_ofPred_eq.mp hx, hj, hi]
      · have hc :
            ContinuousOn
              (fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦
                (if i = j then (1 : ℂ) else 0) -
                  x i * starRingEnd ℂ (x j) / (1 - starRingEnd ℂ (x (Fin.last n))))
              {x : EuclideanSpace ℂ (Fin (n + 1)) | x (Fin.last n) ≠ 1} :=
          continuousOn_const.sub
            (((hcoord i).continuousOn.mul
              (continuous_star.comp (hcoord j)).continuousOn).div
              (continuousOn_const.sub (continuous_star.comp (hcoord (Fin.last n))).continuousOn)
              hden_ne)
        refine hc.congr fun x hx ↦ ?_
        simp [reflectionMat_apply, Set.mem_ofPred_eq.mp hx, hj, hi]
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix fun i j ↦ (continuousOn_iff_continuous_domRestrict.mp (hentry i j))

/-- Measurability of `reflectionUnitary`. -/
@[fun_prop]
theorem measurable_reflectionUnitary {n : ℕ} :
    Measurable (reflectionUnitary (n := n)) :=
  Measurable.subtype_mk (measurable_reflectionMat.comp measurable_subtypeVal)

/-- Continuity of `reflectionUnitary` on the open set `{x | x (Fin.last n) ≠ 1}` of the unit
sphere. -/
theorem continuousOn_reflectionUnitary {n : ℕ} :
    ContinuousOn (reflectionUnitary (n := n))
      {x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 |
        (x : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n) ≠ 1} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  have hsub :
      Set.MapsTo (Subtype.val : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _)
        {x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 |
          (x : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n) ≠ 1}
        {x : EuclideanSpace ℂ (Fin (n + 1)) | x (Fin.last n) ≠ 1} :=
    fun _ hx ↦ hx
  exact (continuousOn_reflectionMat.comp continuous_subtypeVal.continuousOn hsub).domRestrict

end ReflectionMat

/-! ### 3. Top-left block embedding `unitaryBlockDiagOne` -/

section BlockDiagOne

/-- A square matrix placed in the upper-left block via `Matrix.blockSucc` is unitary if and only
if the original matrix is unitary. -/
theorem blockSucc_mem_unitaryGroup_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} :
    blockSucc M ∈ unitaryGroup (Fin (n + 1)) ℂ ↔ M ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_blockSucc,
    ← blockSucc_mul, ← blockSucc_one]
  exact blockSucc_injective.eq_iff

/-- The top-left block embedding `V ↦ diag(V, 1)` from `U(n)` into `U(n + 1)`. -/
def unitaryBlockDiagOne {n : ℕ} :
    unitaryGroup (Fin n) ℂ →* unitaryGroup (Fin (n + 1)) ℂ where
  toFun V := ⟨blockSucc (V : Matrix (Fin n) (Fin n) ℂ),
    blockSucc_mem_unitaryGroup_iff.mpr V.property⟩
  map_one' := Subtype.ext blockSucc_one
  map_mul' V W := Subtype.ext (blockSucc_mul V.val W.val)

/-- Underlying matrix of `Matrix.unitaryBlockDiagOne`. -/
theorem coe_unitaryBlockDiagOne {n : ℕ} (V : unitaryGroup (Fin n) ℂ) :
    (unitaryBlockDiagOne V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      blockSucc (V : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

@[simp]
theorem unitaryBlockDiagOne_apply_castSucc_castSucc {n : ℕ} (V : unitaryGroup (Fin n) ℂ)
    (i j : Fin n) :
    (unitaryBlockDiagOne V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc j.castSucc =
      (V : Matrix (Fin n) (Fin n) ℂ) i j :=
  blockSucc_castSucc_castSucc V.val i j

@[simp]
theorem unitaryBlockDiagOne_apply_castSucc_last {n : ℕ} (V : unitaryGroup (Fin n) ℂ) (i : Fin n) :
    (unitaryBlockDiagOne V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc (Fin.last n) = 0 :=
  blockSucc_castSucc_last V.val i

@[simp]
theorem unitaryBlockDiagOne_apply_last_castSucc {n : ℕ} (V : unitaryGroup (Fin n) ℂ) (j : Fin n) :
    (unitaryBlockDiagOne V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.last n) j.castSucc = 0 :=
  blockSucc_last_castSucc V.val j

@[simp]
theorem unitaryBlockDiagOne_apply_last_last {n : ℕ} (V : unitaryGroup (Fin n) ℂ) :
    (unitaryBlockDiagOne V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.last n) (Fin.last n) = 1 :=
  blockSucc_last_last V.val

/-- Continuity of `unitaryBlockDiagOne`. -/
@[fun_prop]
theorem continuous_unitaryBlockDiagOne {n : ℕ} :
    Continuous (unitaryBlockDiagOne (n := n)) := by
  refine continuous_induced_rng.2 <| continuous_matrix fun i j ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simpa using continuous_const
    | cast j => simpa using continuous_const
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa using continuous_const
    | cast j =>
      simpa only [Function.comp_def, unitaryBlockDiagOne_apply_castSucc_castSucc] using
        Continuous.matrix_elem continuous_subtypeVal i j

/-- Measurability of `unitaryBlockDiagOne`. -/
@[fun_prop]
theorem measurable_unitaryBlockDiagOne {n : ℕ} :
    Measurable (unitaryBlockDiagOne (n := n)) :=
  Measurable.subtype_mk (TauCeti.measurable_matrix_blockSucc.comp measurable_subtypeVal)

/-- Injectivity of `unitaryBlockDiagOne`. -/
theorem unitaryBlockDiagOne_injective {n : ℕ} :
    Function.Injective (unitaryBlockDiagOne (n := n)) := fun _ _ h ↦
  Subtype.ext <| blockSucc_injective (congrArg Subtype.val h)

private lemma unitary_last_row_eq_of_last_col_eq {n : ℕ} {U : unitaryGroup (Fin (n + 1)) ℂ}
    (hcol : ∀ i : Fin (n + 1), U.val i (Fin.last n) = if i = Fin.last n then 1 else 0)
    (j : Fin (n + 1)) :
    U.val (Fin.last n) j = if Fin.last n = j then 1 else 0 := by
  have h1 := congrFun (congrFun (mem_unitaryGroup_iff'.1 U.property) (Fin.last n)) j
  rw [star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply] at h1
  simpa [conjTranspose_apply, hcol, apply_ite (star : ℂ → ℂ), ite_mul] using h1

/-- A unitary matrix in `U(n + 1)` lies in the range of `unitaryBlockDiagOne` if and only if its
last column is the last standard basis vector `e_{n+1}`. -/
theorem mem_range_unitaryBlockDiagOne_iff {n : ℕ} {U : unitaryGroup (Fin (n + 1)) ℂ} :
    U ∈ (unitaryBlockDiagOne (n := n)).range ↔
      ∀ i : Fin (n + 1), U.val i (Fin.last n) = if i = Fin.last n then 1 else 0 := by
  refine ⟨?_, fun hcol ↦ ?_⟩
  · rintro ⟨V, rfl⟩ i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [(Fin.castSucc_lt_last i).ne]
  · have hrow := unitary_last_row_eq_of_last_col_eq hcol
    let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ U.val i.castSucc j.castSucc
    have hUV : blockSucc V = U.val := by
      ext i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          rw [blockSucc_last_last, hrow]
          simp
        | cast j =>
          rw [blockSucc_last_castSucc, hrow]
          simp [(Fin.castSucc_lt_last j).ne']
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [blockSucc_castSucc_last, hcol]
          simp [(Fin.castSucc_lt_last i).ne]
        | cast j => simp [V]
    have hV : V ∈ unitaryGroup (Fin n) ℂ :=
      blockSucc_mem_unitaryGroup_iff.mp (hUV ▸ U.property)
    exact ⟨⟨V, hV⟩, Subtype.ext hUV⟩

end BlockDiagOne

/-! ### 4. Last-column sphere projection, Neretin projection, and `reflectionBlockEquiv` -/

section Neretin

/-- The last-column projection `U(n + 1) → S^{2n+1}` sending a unitary matrix `U` to its last
column `i ↦ U i (Fin.last n)` on the unit sphere of `ℂⁿ⁺¹`. -/
def lastColSphere {n : ℕ} (U : unitaryGroup (Fin (n + 1)) ℂ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨WithLp.toLp 2 (U.val.col (Fin.last n)), by
    have h := UnitaryGroup.toLinearIsometryEquiv_single U (Fin.last n)
    have hnorm : ‖EuclideanSpace.single (Fin.last n) (1 : ℂ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin (n + 1))).norm_eq_one (Fin.last n)
    rw [mem_sphere_zero_iff_norm, ← h, LinearIsometryEquiv.norm_map, hnorm]⟩

/-- Underlying Euclidean vector of `Matrix.lastColSphere`. -/
theorem coe_lastColSphere {n : ℕ} (U : unitaryGroup (Fin (n + 1)) ℂ) :
    (lastColSphere U : EuclideanSpace ℂ (Fin (n + 1))) = WithLp.toLp 2 (U.val.col (Fin.last n)) :=
  rfl

/-- Coordinatewise evaluation of `Matrix.lastColSphere`. -/
@[simp]
theorem lastColSphere_apply {n : ℕ} (U : unitaryGroup (Fin (n + 1)) ℂ) (i : Fin (n + 1)) :
    (lastColSphere U : EuclideanSpace ℂ (Fin (n + 1))) i = U.val i (Fin.last n) :=
  rfl

/-- Continuity of `lastColSphere`. -/
@[fun_prop]
theorem continuous_lastColSphere {n : ℕ} :
    Continuous (lastColSphere (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact (Continuous.matrix_elem continuous_subtypeVal i (Fin.last n))

/-- Measurability of `lastColSphere`. -/
@[fun_prop]
theorem measurable_lastColSphere {n : ℕ} :
    Measurable (lastColSphere (n := n)) := by
  refine Measurable.subtype_mk ((WithLp.measurable_toLp 2 _).comp ?_)
  exact Measurable.of_eval fun i ↦
    measurable_subtypeVal.eval_matrix (i := i) (j := Fin.last n)

/-- Auxiliary identity factoring `(reflectionUnitary (lastColSphere U))⁻¹ * U` into `blockSucc` of
the Neretin matrix. -/
theorem star_reflectionUnitary_mul_eq_blockSucc {n : ℕ}
    (U : unitaryGroup (Fin (n + 1)) ℂ) :
    ((reflectionUnitary (lastColSphere U))⁻¹ * U : unitaryGroup (Fin (n + 1)) ℂ).val =
      blockSucc (Matrix.of fun i j : Fin n ↦
        if U.val (Fin.last n) (Fin.last n) = 1 then U.val i.castSucc j.castSucc
        else
          U.val i.castSucc j.castSucc +
            U.val i.castSucc (Fin.last n) * U.val (Fin.last n) j.castSucc /
              (1 - U.val (Fin.last n) (Fin.last n))) := by
  set x := lastColSphere U
  set R := reflectionUnitary x
  set W : unitaryGroup (Fin (n + 1)) ℂ := R⁻¹ * U
  have hx_norm : ‖(x : EuclideanSpace ℂ (Fin (n + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp x.property
  -- First check the last column of `W = R⁻¹ * U` is `e_{n+1}`.
  have hcol : ∀ i : Fin (n + 1), W.val i (Fin.last n) = if i = Fin.last n then 1 else 0 := by
    intro i
    have hmul : W.val i (Fin.last n) =
        ∑ k : Fin (n + 1), star (R.val k i) * R.val k (Fin.last n) := by
      simp only [W, Submonoid.coe_mul, UnitaryGroup.inv_val, Matrix.mul_apply, Matrix.star_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [coe_reflectionUnitary, reflectionMat_apply_last hx_norm k]
      rfl
    have hRR := congrFun (congrFun (mem_unitaryGroup_iff'.1 R.property) i) (Fin.last n)
    rw [Matrix.mul_apply, Matrix.one_apply] at hRR
    simpa [Matrix.star_apply] using hmul.trans hRR
  have hrow := unitary_last_row_eq_of_last_col_eq hcol
  -- Compute the top-left block `W.1 i.castSucc j.castSucc`.
  have htop :
      ∀ i j : Fin n,
        W.val i.castSucc j.castSucc =
          if U.val (Fin.last n) (Fin.last n) = 1 then U.val i.castSucc j.castSucc
          else
            U.val i.castSucc j.castSucc +
              U.val i.castSucc (Fin.last n) * U.val (Fin.last n) j.castSucc /
                (1 - U.val (Fin.last n) (Fin.last n)) := by
    intro i j
    by_cases hu : U.val (Fin.last n) (Fin.last n) = 1
    · have hx_last : (x : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n) = 1 := hu
      have hR1 : R.val = 1 := reflectionMat_of_last_eq_one hx_last
      have hW : W.val = U.val := by
        simp [W, Submonoid.coe_mul, UnitaryGroup.inv_val, hR1]
      simp [hW, hu]
    · have hx_last : (x : EuclideanSpace ℂ (Fin (n + 1))) (Fin.last n) ≠ 1 := hu
      have h1u : 1 - U.val (Fin.last n) (Fin.last n) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm hu)
      have h1cu : 1 - starRingEnd ℂ (U.val (Fin.last n) (Fin.last n)) ≠ 0 := by
        intro h
        apply h1u
        simpa [map_sub, map_one] using congrArg (starRingEnd ℂ) h
      have hcol_orth :
          ∑ l : Fin n, starRingEnd ℂ (U.val l.castSucc (Fin.last n)) * U.val l.castSucc j.castSucc =
            -(starRingEnd ℂ (U.val (Fin.last n) (Fin.last n)) * U.val (Fin.last n) j.castSucc) := by
        have h0 := congrFun (congrFun (mem_unitaryGroup_iff'.1 U.property) (Fin.last n)) j.castSucc
        rw [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_castSucc,
          Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne'] at h0
        simp only [conjTranspose_apply, RCLike.star_def] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hi_ne : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
      rw [show W.val i.castSucc j.castSucc =
          ∑ k : Fin (n + 1), starRingEnd ℂ (R.val k i.castSucc) * U.val k j.castSucc by
        simp [W, Submonoid.coe_mul, UnitaryGroup.inv_val, Matrix.mul_apply, Matrix.star_apply,
          RCLike.star_def]]
      rw [Fin.sum_univ_castSucc]
      have hsum_cast :
          ∑ l : Fin n, starRingEnd ℂ (R.val l.castSucc i.castSucc) * U.val l.castSucc j.castSucc =
            U.val i.castSucc j.castSucc -
              (U.val i.castSucc (Fin.last n) / (1 - U.val (Fin.last n) (Fin.last n))) *
                ∑ l : Fin n,
                  starRingEnd ℂ (U.val l.castSucc (Fin.last n)) * U.val l.castSucc j.castSucc := by
        have hterm :
            ∀ l : Fin n,
              starRingEnd ℂ (R.val l.castSucc i.castSucc) * U.val l.castSucc j.castSucc =
                (if l = i then U.val l.castSucc j.castSucc else 0) -
                  (U.val i.castSucc (Fin.last n) / (1 - U.val (Fin.last n) (Fin.last n))) *
                    (starRingEnd ℂ (U.val l.castSucc (Fin.last n)) * U.val l.castSucc j.castSucc)
                      := by
          intro l
          have hl_ne : l.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last l).ne
          have hRl :
              R.val l.castSucc i.castSucc =
                (if l = i then 1 else 0) -
                  U.val l.castSucc (Fin.last n) * starRingEnd ℂ (U.val i.castSucc (Fin.last n)) /
                    (1 - starRingEnd ℂ (U.val (Fin.last n) (Fin.last n))) := by
            simp only [R, x, coe_reflectionUnitary, reflectionMat_apply, lastColSphere_apply,
              hu, hi_ne, hl_ne, ↓reduceIte, Fin.castSucc_inj]
          rw [hRl, map_sub, apply_ite (starRingEnd ℂ), map_one, map_zero, map_div₀, map_mul,
            map_sub, map_one, Complex.conj_conj, Complex.conj_conj]
          simp only [sub_mul, ite_mul, one_mul, zero_mul]
          ring
        have hite_sum :
            (∑ l : Fin n, if l = i then U.val l.castSucc j.castSucc else 0) =
              U.val i.castSucc j.castSucc := by
          simp
        simp_rw [hterm, Finset.sum_sub_distrib, hite_sum, ← Finset.mul_sum]
      have hlast_term :
          starRingEnd ℂ (R.val (Fin.last n) i.castSucc) * U.val (Fin.last n) j.castSucc =
            U.val i.castSucc (Fin.last n) *
              ((1 - starRingEnd ℂ (U.val (Fin.last n) (Fin.last n))) /
                (1 - U.val (Fin.last n) (Fin.last n))) *
              U.val (Fin.last n) j.castSucc := by
        have hRlast :
            R.val (Fin.last n) i.castSucc =
              ((1 - U.val (Fin.last n) (Fin.last n)) /
                  (1 - starRingEnd ℂ (U.val (Fin.last n) (Fin.last n)))) *
                starRingEnd ℂ (U.val i.castSucc (Fin.last n)) := by
          simp only [R, x, coe_reflectionUnitary, reflectionMat_apply, lastColSphere_apply,
            hu, hi_ne, ↓reduceIte]
        rw [hRlast, map_mul, map_div₀, map_sub, map_one, map_sub, map_one, Complex.conj_conj,
          Complex.conj_conj]
        ring
      rw [hsum_cast, hlast_term, hcol_orth]
      simp only [hu, ↓reduceIte]
      field_simp
      ring
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [hrow]
    | cast j => simp [hrow, (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [hcol, (Fin.castSucc_lt_last i).ne]
    | cast j =>
      rw [blockSucc_castSucc_castSucc, Matrix.of_apply, htop i j]

/-- Neretin's projection `π_n : U(n + 1) → U(n)`. -/
def neretinProj {n : ℕ} (U : unitaryGroup (Fin (n + 1)) ℂ) : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j : Fin n ↦
    if U.val (Fin.last n) (Fin.last n) = 1 then U.val i.castSucc j.castSucc
    else
      U.val i.castSucc j.castSucc +
        U.val i.castSucc (Fin.last n) * U.val (Fin.last n) j.castSucc /
          (1 - U.val (Fin.last n) (Fin.last n)),
    blockSucc_mem_unitaryGroup_iff.mp
      (star_reflectionUnitary_mul_eq_blockSucc U ▸
        ((reflectionUnitary (lastColSphere U))⁻¹ * U : unitaryGroup (Fin (n + 1)) ℂ).property)⟩

/-- Entrywise formula for Neretin's projection `Matrix.neretinProj`. -/
theorem neretinProj_apply {n : ℕ} (U : unitaryGroup (Fin (n + 1)) ℂ) (i j : Fin n) :
    (neretinProj U : Matrix (Fin n) (Fin n) ℂ) i j =
      if U.val (Fin.last n) (Fin.last n) = 1 then U.val i.castSucc j.castSucc
      else
        U.val i.castSucc j.castSucc +
          U.val i.castSucc (Fin.last n) * U.val (Fin.last n) j.castSucc /
            (1 - U.val (Fin.last n) (Fin.last n)) :=
  rfl

/-- Measurability of Neretin's projection `Matrix.neretinProj`. -/
@[fun_prop]
theorem measurable_neretinProj {n : ℕ} :
    Measurable (neretinProj (n := n)) := by
  refine Measurable.subtype_mk ?_
  rw [Matrix.measurable_iff]
  intro i j
  have hentry (a b : Fin (n + 1)) :
      Measurable fun U : unitaryGroup (Fin (n + 1)) ℂ ↦ U.val a b :=
    measurable_subtypeVal.eval_matrix (i := a) (j := b)
  have hset :
      MeasurableSet {U : unitaryGroup (Fin (n + 1)) ℂ | U.val (Fin.last n) (Fin.last n) = 1} :=
    measurableSet_eq_fun (hentry (Fin.last n) (Fin.last n)) measurable_const
  refine Measurable.ite hset (hentry i.castSucc j.castSucc) ?_
  exact (hentry i.castSucc j.castSucc).add
    (((hentry i.castSucc (Fin.last n)).mul (hentry (Fin.last n) j.castSucc)).div
      (measurable_const.sub (hentry (Fin.last n) (Fin.last n))))

/-- Continuity of Neretin's projection `Matrix.neretinProj` away from `U_{n+1, n+1} = 1`. -/
theorem continuousOn_neretinProj {n : ℕ} :
    ContinuousOn (neretinProj (n := n))
      {U : unitaryGroup (Fin (n + 1)) ℂ | U.val (Fin.last n) (Fin.last n) ≠ 1} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
  refine continuous_matrix fun i j ↦ ?_
  have hentry (a b : Fin (n + 1)) :
      Continuous fun U : unitaryGroup (Fin (n + 1)) ℂ ↦ U.val a b :=
    Continuous.matrix_elem continuous_subtypeVal a b
  have hcont :
      ContinuousOn
        (fun U : unitaryGroup (Fin (n + 1)) ℂ ↦
          U.val i.castSucc j.castSucc +
            U.val i.castSucc (Fin.last n) * U.val (Fin.last n) j.castSucc /
              (1 - U.val (Fin.last n) (Fin.last n)))
        {U : unitaryGroup (Fin (n + 1)) ℂ | U.val (Fin.last n) (Fin.last n) ≠ 1} :=
    (hentry i.castSucc j.castSucc).continuousOn.add
      (((hentry i.castSucc (Fin.last n)).continuousOn.mul
        (hentry (Fin.last n) j.castSucc).continuousOn).div
        (continuousOn_const.sub (hentry (Fin.last n) (Fin.last n)).continuousOn)
        fun U hU h0 ↦ hU (sub_eq_zero.mp h0).symm)
  exact hcont.domRestrict.congr fun U ↦ by
    have hU : U.val.val (Fin.last n) (Fin.last n) ≠ 1 := U.property
    simp [neretinProj_apply, hU]

/-- Key factorization identity: `(reflectionUnitary (lastColSphere U))⁻¹ * U` equals
`unitaryBlockDiagOne (neretinProj U)`. -/
theorem star_reflectionUnitary_mul_eq_unitaryBlockDiagOne_neretinProj {n : ℕ}
    (U : unitaryGroup (Fin (n + 1)) ℂ) :
    (reflectionUnitary (lastColSphere U))⁻¹ * U = unitaryBlockDiagOne (neretinProj U) :=
  Subtype.ext (star_reflectionUnitary_mul_eq_blockSucc U)

/-- Every `U ∈ U(n + 1)` factors as
`reflectionUnitary (lastColSphere U) * unitaryBlockDiagOne (neretinProj U)`. -/
theorem reflectionUnitary_lastColSphere_mul_unitaryBlockDiagOne_neretinProj {n : ℕ}
    (U : unitaryGroup (Fin (n + 1)) ℂ) :
    reflectionUnitary (lastColSphere U) * unitaryBlockDiagOne (neretinProj U) = U :=
  eq_inv_mul_iff_mul_eq.mp (star_reflectionUnitary_mul_eq_unitaryBlockDiagOne_neretinProj U).symm

/-- The last column of `reflectionUnitary x * unitaryBlockDiagOne V` is `x`. -/
theorem reflectionUnitary_mul_unitaryBlockDiagOne_lastColSphere {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (V : unitaryGroup (Fin n) ℂ) :
    lastColSphere (reflectionUnitary x * unitaryBlockDiagOne V) = x := by
  ext i
  rw [lastColSphere_apply, Submonoid.coe_mul, Matrix.mul_apply]
  have hterm :
      ∀ k : Fin (n + 1),
        (reflectionUnitary x).val i k * (unitaryBlockDiagOne V).val k (Fin.last n) =
          if k = Fin.last n then (x : EuclideanSpace ℂ (Fin (n + 1))) i else 0 := by
    intro k
    induction k using Fin.lastCases with
    | last =>
      simp [coe_reflectionUnitary,
        reflectionMat_apply_last (mem_sphere_zero_iff_norm.mp x.property) i]
    | cast k =>
      simp [(Fin.castSucc_lt_last k).ne]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp

/-- Neretin's projection of `reflectionUnitary x * unitaryBlockDiagOne V` recovers `V`. -/
theorem neretinProj_reflectionUnitary_mul_unitaryBlockDiagOne {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (V : unitaryGroup (Fin n) ℂ) :
    neretinProj (reflectionUnitary x * unitaryBlockDiagOne V) = V := by
  apply unitaryBlockDiagOne_injective
  rw [← star_reflectionUnitary_mul_eq_unitaryBlockDiagOne_neretinProj,
    reflectionUnitary_mul_unitaryBlockDiagOne_lastColSphere, inv_mul_cancel_left]

/-- Measurable bijection `S^{2n+1} × U(n) ≃ᵐ U(n + 1)` given by
`(x, V) ↦ reflectionUnitary x * unitaryBlockDiagOne V`,
with inverse `U ↦ (lastColSphere U, neretinProj U)`. -/
def reflectionBlockEquiv {n : ℕ} :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 × unitaryGroup (Fin n) ℂ ≃ᵐ
      unitaryGroup (Fin (n + 1)) ℂ where
  toFun p := reflectionUnitary p.1 * unitaryBlockDiagOne p.2
  invFun U := (lastColSphere U, neretinProj U)
  left_inv p := Prod.ext (reflectionUnitary_mul_unitaryBlockDiagOne_lastColSphere p.1 p.2)
    (neretinProj_reflectionUnitary_mul_unitaryBlockDiagOne p.1 p.2)
  right_inv U := reflectionUnitary_lastColSphere_mul_unitaryBlockDiagOne_neretinProj U
  measurable_toFun := by
    have hmul :
        Measurable fun q : unitaryGroup (Fin (n + 1)) ℂ × unitaryGroup (Fin (n + 1)) ℂ ↦
          q.1 * q.2 :=
      Measurable.subtype_mk
        ((measurable_subtypeVal.comp measurable_fst).mul
          (measurable_subtypeVal.comp measurable_snd))
    exact hmul.comp ((measurable_reflectionUnitary.comp measurable_fst).prodMk
      (measurable_unitaryBlockDiagOne.comp measurable_snd))
  measurable_invFun := measurable_lastColSphere.prodMk measurable_neretinProj

/-- Forward evaluation of `Matrix.reflectionBlockEquiv`. -/
@[simp]
theorem reflectionBlockEquiv_apply {n : ℕ}
    (p : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 × unitaryGroup (Fin n) ℂ) :
    reflectionBlockEquiv p = reflectionUnitary p.1 * unitaryBlockDiagOne p.2 :=
  rfl

/-- Inverse evaluation of `Matrix.reflectionBlockEquiv`. -/
@[simp]
theorem reflectionBlockEquiv_symm_apply {n : ℕ} (U : unitaryGroup (Fin (n + 1)) ℂ) :
    reflectionBlockEquiv.symm U = (lastColSphere U, neretinProj U) :=
  rfl

/-- Right multiplication by `unitaryBlockDiagOne W` preserves the last column on the sphere. -/
@[simp]
theorem lastColSphere_mul_unitaryBlockDiagOne {n : ℕ} (U : unitaryGroup (Fin (n + 1)) ℂ)
    (W : unitaryGroup (Fin n) ℂ) :
    lastColSphere (U * unitaryBlockDiagOne W) = lastColSphere U := by
  ext i
  rw [lastColSphere_apply, lastColSphere_apply, Submonoid.coe_mul, Matrix.mul_apply]
  have hterm :
      ∀ k : Fin (n + 1),
        U.val i k * (unitaryBlockDiagOne W).val k (Fin.last n) =
          if k = Fin.last n then U.val i (Fin.last n) else 0 := by
    intro k
    induction k using Fin.lastCases with
    | last => simp
    | cast k => simp [(Fin.castSucc_lt_last k).ne]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp

/-- Right equivariance of Neretin's projection under `unitaryBlockDiagOne`:
`neretinProj (U * unitaryBlockDiagOne W) = neretinProj U * W`. -/
@[simp]
theorem neretinProj_mul_unitaryBlockDiagOne {n : ℕ} (U : unitaryGroup (Fin (n + 1)) ℂ)
    (W : unitaryGroup (Fin n) ℂ) :
    neretinProj (U * unitaryBlockDiagOne W) = neretinProj U * W := by
  apply unitaryBlockDiagOne_injective
  rw [← star_reflectionUnitary_mul_eq_unitaryBlockDiagOne_neretinProj,
    lastColSphere_mul_unitaryBlockDiagOne, map_mul,
    ← star_reflectionUnitary_mul_eq_unitaryBlockDiagOne_neretinProj, mul_assoc]

/-- Right multiplication by `unitaryBlockDiagOne W` on `reflectionBlockEquiv (x, V)` acts on the
second factor by right multiplication by `W`. -/
theorem reflectionBlockEquiv_mul_unitaryBlockDiagOne {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (V W : unitaryGroup (Fin n) ℂ) :
    reflectionBlockEquiv (x, V) * unitaryBlockDiagOne W = reflectionBlockEquiv (x, V * W) := by
  simp only [reflectionBlockEquiv_apply, map_mul, mul_assoc]

/-- The last column of `W * reflectionUnitary x` is `W • x` (the action of
`UnitaryGroup.toLinearIsometryEquiv W` on the unit sphere). -/
@[simp]
theorem lastColSphere_mul_reflectionUnitary {n : ℕ} (W : unitaryGroup (Fin (n + 1)) ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    lastColSphere (W * reflectionUnitary x) = UnitaryGroup.toLinearIsometryEquiv W • x := by
  ext i
  rw [lastColSphere_apply, LinearIsometryEquiv.coe_smul_unitSphere,
    UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp, Submonoid.coe_mul,
    Matrix.mulVec, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_reflectionUnitary, reflectionMat_apply_last (mem_sphere_zero_iff_norm.mp x.property) k]

/-- Explicit left-action factorization of `W * reflectionUnitary x` in terms of
`UnitaryGroup.toLinearIsometryEquiv W • x` and `neretinProj (W * reflectionUnitary x)`. -/
theorem mul_reflectionUnitary_eq {n : ℕ} (W : unitaryGroup (Fin (n + 1)) ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    W * reflectionUnitary x =
      reflectionUnitary (UnitaryGroup.toLinearIsometryEquiv W • x) *
        unitaryBlockDiagOne (neretinProj (W * reflectionUnitary x)) := by
  conv_lhs => rw [← reflectionUnitary_lastColSphere_mul_unitaryBlockDiagOne_neretinProj
    (W * reflectionUnitary x)]
  rw [lastColSphere_mul_reflectionUnitary]

/-- Left multiplication by a unitary matrix `W ∈ U(n + 1)` on `reflectionUnitary x` shifts `x` to
`W • x` up to right multiplication by `unitaryBlockDiagOne K` for some `K ∈ U(n)`. -/
theorem exists_unitaryBlockDiagOne_mul_reflectionUnitary {n : ℕ} (W : unitaryGroup (Fin (n + 1)) ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ∃ K : unitaryGroup (Fin n) ℂ,
      W * reflectionUnitary x =
        reflectionUnitary (UnitaryGroup.toLinearIsometryEquiv W • x) * unitaryBlockDiagOne K :=
  ⟨neretinProj (W * reflectionUnitary x), mul_reflectionUnitary_eq W x⟩

/-- Left multiplication by `W ∈ U(n + 1)` acts on `reflectionBlockEquiv (x, V)` as the skew
product `(x, V) ↦ (W • x, neretinProj (W * reflectionUnitary x) * V)`. -/
theorem mul_reflectionBlockEquiv {n : ℕ} (W : unitaryGroup (Fin (n + 1)) ℂ)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (V : unitaryGroup (Fin n) ℂ) :
    W * reflectionBlockEquiv (x, V) =
      reflectionBlockEquiv
        (UnitaryGroup.toLinearIsometryEquiv W • x, neretinProj (W * reflectionUnitary x) * V) := by
  simp only [reflectionBlockEquiv_apply, map_mul]
  rw [← mul_assoc]
  conv_lhs => rw [mul_reflectionUnitary_eq W x]
  rw [mul_assoc]

end Neretin

end Matrix

end
