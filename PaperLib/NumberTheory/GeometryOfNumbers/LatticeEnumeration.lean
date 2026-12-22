module

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Gram–Schmidt Projections, Cylinder Pruning, Coset Enumeration, and Spherical Projection Laws

Orthogonal projections onto Gram–Schmidt prefix complements in real inner product spaces,
downward Pythagorean residual recurrences for closest-vector and shortest-vector lattice
enumeration, unconditional finiteness of cylinder-pruned enumeration sets, half-up nearest-integer
rounding and the Schnorr–Euchner zig-zag enumeration bijection, exact characterization of
first-vector (`b₀`) coset minimizers (both away from and at half-integer ties), and the exact Beta
distribution, mean, and variance of squared subspace projections of uniform unit-sphere vectors.

## Main declarations

- **Gram–Schmidt prefix subspaces and projections**: `ZLattice.prefixSubmodule`,
  `ZLattice.instFiniteDimensionalPrefixSubmodule`, `ZLattice.prefixSubmodule_eq_span_gsoVec`,
  `ZLattice.projOrthoCompl`, `ZLattice.projOrthoCompl_zero`,
  `ZLattice.projOrthoCompl_eq_zero_of_mem_prefixSubmodule`, `ZLattice.projOrthoCompl_idempotent`,
  `ZLattice.inner_projOrthoCompl_eq_zero_of_lt`, `ZLattice.norm_projOrthoCompl_le`,
  `ZLattice.norm_projOrthoCompl_le_of_le`.
- **Enumeration centers and downward residual recurrence**: `ZLattice.enumCenter`,
  `ZLattice.enumResidualSq`, `ZLattice.projOrthoCompl_sub_eq_add_succ`,
  `ZLattice.enumResidualSq_eq_add_sq_mul`, `ZLattice.enumResidualSq_zero`,
  `ZLattice.enumResidualSq_self`, `ZLattice.enumResidualSq_self_eq_zero_of_mem_span`,
  `ZLattice.norm_sub_sq_eq_norm_projOrthoCompl_sq_add_sum`.
- **Cylinder pruning and finiteness**: `ZLattice.cylinderPruningSet`,
  `ZLattice.mem_cylinderPruningSet_iff`, `ZLattice.mem_cylinderPruningSet_iff_enumResidualSq_le`,
  `ZLattice.abs_sub_enumCenter_le_of_mem_cylinderPruningSet`, `ZLattice.finite_cylinderPruningSet`.
- **Half-up rounding and Schnorr–Euchner zig-zag bijection**: `ZLattice.roundHalfUp`,
  `ZLattice.abs_sub_roundHalfUp_le_half`, `ZLattice.eq_roundHalfUp_iff`,
  `ZLattice.schnorrEuchnerZigZag`, `ZLattice.schnorrEuchnerZigZag_zero`,
  `ZLattice.schnorrEuchnerZigZag_dist_mono`.
- **First-vector coset minimization**: `ZLattice.forall_norm_sub_le_add_smul_first_iff`,
  `ZLattice.forall_norm_sub_le_add_smul_first_iff_eq_roundHalfUp`,
  `ZLattice.norm_sub_lt_add_smul_first_of_eq_roundHalfUp`,
  `ZLattice.forall_norm_sub_le_add_smul_first_iff_eq_or_eq_add_one`.
- **Uniform-sphere subspace projection Beta law, mean, and variance**:
  `ProbabilityTheory.map_norm_starProjection_sq_uniformSphereMeasure`,
  `ProbabilityTheory.integral_norm_starProjection_sq_uniformSphereMeasure`,
  `ProbabilityTheory.variance_norm_starProjection_sq_uniformSphereMeasure`,
  `ProbabilityTheory.map_norm_starProjection_sq_uniformSphereMeasure_euclidean`,
  `ProbabilityTheory.map_norm_orthogonalProjectionOnto_sq_uniformSphereMeasure_euclidean`,
  `ProbabilityTheory.integral_norm_starProjection_sq_uniformSphereMeasure_euclidean`,
  `ProbabilityTheory.variance_norm_starProjection_sq_uniformSphereMeasure_euclidean`,
  `ProbabilityTheory.HasLaw.norm_starProjection_sq_uniformSphereMeasure`.

## References

* Seungki Kim, Phong Q. Nguyen, *On counterexamples to the Mertens conjecture*, arXiv:2502.21021
  (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ## Gram–Schmidt Prefix Projections, Centers, and Residual Recurrence -/

namespace ZLattice

section ProjectionsAndRecurrence
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subspace of `E` spanned by the first `k` vectors `{b j | j < k}` of an indexed family
`b : Fin d → E`. -/
def prefixSubmodule {d : ℕ} (b : Fin d → E) (k : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ {x | ∃ j : Fin d, j.val < k ∧ b j = x}

/-- Definitional equality unfolding `ZLattice.prefixSubmodule`. -/
theorem prefixSubmodule_def {d : ℕ} (b : Fin d → E) (k : ℕ) :
    prefixSubmodule b k = Submodule.span ℝ {x | ∃ j : Fin d, j.val < k ∧ b j = x} := by rfl

/-- Every prefix submodule of a finite indexed family `b : Fin d → E` is finite-dimensional over
`ℝ` (hence complete and admitting orthogonal projections in arbitrary inner product spaces). -/
instance instFiniteDimensionalPrefixSubmodule {d : ℕ} (b : Fin d → E) (k : ℕ) :
    FiniteDimensional ℝ (prefixSubmodule b k) := by
  rw [prefixSubmodule_def]
  exact FiniteDimensional.span_of_finite ℝ ((Set.finite_range b).subset fun _ ⟨j, _, hj⟩ ↦ ⟨j, hj⟩)

@[simp]
theorem prefixSubmodule_zero {d : ℕ} (b : Fin d → E) : prefixSubmodule b 0 = ⊥ := by
  rw [prefixSubmodule_def, show {x | ∃ j : Fin d, j.val < 0 ∧ b j = x} = ∅ by ext; simp,
    Submodule.span_empty]

/-- Monotonicity of `ZLattice.prefixSubmodule` in the cutoff index `k`. -/
theorem prefixSubmodule_mono {d : ℕ} (b : Fin d → E) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixSubmodule b k₁ ≤ prefixSubmodule b k₂ := by
  rw [prefixSubmodule_def, prefixSubmodule_def]
  exact Submodule.span_mono fun _ ⟨j, hj, hbj⟩ ↦ ⟨j, hj.trans_le hk, hbj⟩

/-- Every basis vector `b j` with `j < k` belongs to `prefixSubmodule b k`. -/
theorem mem_prefixSubmodule_of_lt {d : ℕ} (b : Fin d → E) {j : Fin d} {k : ℕ} (hj : j.val < k) :
    b j ∈ prefixSubmodule b k := by
  rw [prefixSubmodule_def]; exact Submodule.subset_span ⟨j, hj, rfl⟩

/-- When `d ≤ k`, `prefixSubmodule b k` is the full real span of `b`. -/
theorem prefixSubmodule_eq_span_range_of_le {d : ℕ} (b : Fin d → E) {k : ℕ} (hk : d ≤ k) :
    prefixSubmodule b k = Submodule.span ℝ (Set.range b) := by
  rw [prefixSubmodule_def]; congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]
  exact exists_congr fun j ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨j.isLt.trans_le hk, h⟩⟩

@[simp]
theorem prefixSubmodule_self {d : ℕ} (b : Fin d → E) :
    prefixSubmodule b d = Submodule.span ℝ (Set.range b) :=
  prefixSubmodule_eq_span_range_of_le b le_rfl

/-- The prefix submodule spanned by `{b j | j < k}` coincides with the span of the first `k`
Gram–Schmidt vectors `{gsoVec b j | j < k}`. -/
theorem prefixSubmodule_eq_span_gsoVec {d : ℕ} (b : Fin d → E) (k : ℕ) :
    prefixSubmodule b k = Submodule.span ℝ {x | ∃ j : Fin d, j.val < k ∧ gsoVec b j = x} := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [prefixSubmodule_zero,
      show {x | ∃ j : Fin d, j.val < 0 ∧ gsoVec b j = x} = ∅ by ext; simp, Submodule.span_empty]
  · by_cases hkd : k < d
    · have h1 : {x | ∃ j : Fin d, j.val < k ∧ b j = x} = b '' Set.Iio (⟨k, hkd⟩ : Fin d) := by
        ext x; simp [Fin.lt_def]
      have h2 : {x | ∃ j : Fin d, j.val < k ∧ gsoVec b j = x} =
          gsoVec b '' Set.Iio (⟨k, hkd⟩ : Fin d) := by ext x; simp [Fin.lt_def]
      rw [prefixSubmodule_def, h1, h2, funext (gsoVec_def b)]
      exact (InnerProductSpace.span_gramSchmidt_Iio ℝ b ⟨k, hkd⟩).symm
    · have hdk : d ≤ k := Nat.le_of_not_lt hkd
      have h2 : {x | ∃ j : Fin d, j.val < k ∧ gsoVec b j = x} = Set.range (gsoVec b) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]
        exact exists_congr fun j ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨j.isLt.trans_le hdk, h⟩⟩
      rw [prefixSubmodule_eq_span_range_of_le b hdk, h2, funext (gsoVec_def b)]
      exact (InnerProductSpace.span_gramSchmidt ℝ b).symm

/-- Every Gram–Schmidt vector `gsoVec b j` with `j < k` belongs to `prefixSubmodule b k`. -/
theorem gsoVec_mem_prefixSubmodule_of_lt {d : ℕ} (b : Fin d → E) {j : Fin d} {k : ℕ}
    (hj : j.val < k) : gsoVec b j ∈ prefixSubmodule b k := by
  rw [prefixSubmodule_eq_span_gsoVec]; exact Submodule.subset_span ⟨j, hj, rfl⟩

/-- Every Gram–Schmidt vector `gsoVec b i` with `k ≤ i` lies in `(prefixSubmodule b k)ᗮ`. -/
theorem gsoVec_mem_orthogonal_prefixSubmodule {d : ℕ} (b : Fin d → E) {i : Fin d} {k : ℕ}
    (hik : k ≤ i.val) : gsoVec b i ∈ (prefixSubmodule b k)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu; rw [prefixSubmodule_eq_span_gsoVec] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    exact gsoVec_orthogonal b (Fin.ne_of_val_ne (Nat.ne_of_lt (hj.trans_le hik)))
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]

private lemma prefixSubmodule_succ_eq_sup {d : ℕ} (b : Fin d → E) (k : Fin d) :
    prefixSubmodule b (k.val + 1) = prefixSubmodule b k.val ⊔ (ℝ ∙ gsoVec b k) := by
  rw [prefixSubmodule_eq_span_gsoVec b (k.val + 1), prefixSubmodule_eq_span_gsoVec b k.val,
    ← Submodule.span_union]
  congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact Or.inl ⟨j, hlt, hx⟩
    · exact Or.inr (hx.symm.trans (congrArg (gsoVec b) (Fin.ext heq)))
  · rcases h with ⟨j, hj, rfl⟩ | rfl
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · exact ⟨k, Nat.lt_succ_self k.val, rfl⟩

/-- Orthogonal projection onto the orthogonal complement `(prefixSubmodule b k)ᗮ` of the span of
the first `k` vectors of `b`. -/
noncomputable def projOrthoCompl {d : ℕ} (b : Fin d → E) (k : ℕ) : E →L[ℝ] E :=
  (prefixSubmodule b k)ᗮ.starProjection

/-- Definitional equality unfolding `ZLattice.projOrthoCompl`. -/
theorem projOrthoCompl_def {d : ℕ} (b : Fin d → E) (k : ℕ) :
    projOrthoCompl b k = (prefixSubmodule b k)ᗮ.starProjection := by rfl

/-- Evaluation of `ZLattice.projOrthoCompl` as `x - (prefixSubmodule b k).starProjection x`. -/
theorem projOrthoCompl_apply {d : ℕ} (b : Fin d → E) (k : ℕ) (x : E) :
    projOrthoCompl b k x = x - (prefixSubmodule b k).starProjection x := by
  rw [projOrthoCompl_def]; exact Submodule.starProjection_orthogonal_val x

/-- At `k = 0`, the orthogonal-complement projection is the identity continuous linear map. -/
@[simp]
theorem projOrthoCompl_zero {d : ℕ} (b : Fin d → E) :
    projOrthoCompl b 0 = ContinuousLinearMap.id ℝ E := by
  ext x; rw [projOrthoCompl_def, ContinuousLinearMap.id_apply]
  exact Submodule.starProjection_eq_self_iff.mpr
    (by rw [prefixSubmodule_zero, Submodule.bot_orthogonal_eq_top]; trivial)

/-- Vectors in `prefixSubmodule b k` are annihilated by `projOrthoCompl b k`. -/
theorem projOrthoCompl_eq_zero_of_mem_prefixSubmodule {d : ℕ} {b : Fin d → E} {k : ℕ} {x : E}
    (hx : x ∈ prefixSubmodule b k) : projOrthoCompl b k x = 0 := by
  rw [projOrthoCompl_def]; exact Submodule.starProjection_orthogonal_apply_eq_zero hx

/-- Every basis vector `b j` with `j < k` is annihilated by `projOrthoCompl b k`. -/
theorem projOrthoCompl_apply_of_lt {d : ℕ} (b : Fin d → E) {j : Fin d} {k : ℕ} (hj : j.val < k) :
    projOrthoCompl b k (b j) = 0 :=
  projOrthoCompl_eq_zero_of_mem_prefixSubmodule (mem_prefixSubmodule_of_lt b hj)

/-- Every Gram–Schmidt vector `gsoVec b i` with `k ≤ i` is fixed by `projOrthoCompl b k`. -/
theorem projOrthoCompl_gsoVec_of_le {d : ℕ} (b : Fin d → E) {i : Fin d} {k : ℕ} (hik : k ≤ i.val) :
    projOrthoCompl b k (gsoVec b i) = gsoVec b i := by
  rw [projOrthoCompl_def]
  exact Submodule.starProjection_eq_self_iff.mpr (gsoVec_mem_orthogonal_prefixSubmodule b hik)

/-- Idempotence of `ZLattice.projOrthoCompl`. -/
@[simp]
theorem projOrthoCompl_idempotent {d : ℕ} (b : Fin d → E) (k : ℕ) (x : E) :
    projOrthoCompl b k (projOrthoCompl b k x) = projOrthoCompl b k x := by
  rw [projOrthoCompl_def]
  exact congr_fun (congr_arg DFunLike.coe (prefixSubmodule b k)ᗮ.isIdempotentElem_starProjection) x

/-- For every `j < k`, `projOrthoCompl b k x` is orthogonal to `b j`. -/
theorem inner_projOrthoCompl_eq_zero_of_lt {d : ℕ} (b : Fin d → E) {j : Fin d} {k : ℕ}
    (hj : j.val < k) (x : E) : inner ℝ (projOrthoCompl b k x) (b j) = 0 := by
  rw [projOrthoCompl_def, real_inner_comm]
  exact (Submodule.mem_orthogonal (prefixSubmodule b k) _).mp
    ((prefixSubmodule b k)ᗮ.starProjection_apply_mem x) (b j) (mem_prefixSubmodule_of_lt b hj)

/-- For every `j < k`, `projOrthoCompl b k x` is orthogonal to `gsoVec b j`. -/
theorem inner_projOrthoCompl_gsoVec_eq_zero_of_lt {d : ℕ} (b : Fin d → E) {j : Fin d} {k : ℕ}
    (hj : j.val < k) (x : E) : inner ℝ (projOrthoCompl b k x) (gsoVec b j) = 0 := by
  rw [projOrthoCompl_def, real_inner_comm]
  exact (Submodule.mem_orthogonal (prefixSubmodule b k) _).mp
    ((prefixSubmodule b k)ᗮ.starProjection_apply_mem x) (gsoVec b j)
    (gsoVec_mem_prefixSubmodule_of_lt b hj)

/-- `ZLattice.projOrthoCompl` is norm non-increasing (`‖projOrthoCompl b k x‖ ≤ ‖x‖`). -/
theorem norm_projOrthoCompl_le {d : ℕ} (b : Fin d → E) (k : ℕ) (x : E) :
    ‖projOrthoCompl b k x‖ ≤ ‖x‖ := by
  rw [projOrthoCompl_def]; exact (prefixSubmodule b k)ᗮ.norm_starProjection_apply_le x

/-- Antitonicity of projected residual norms in the prefix cutoff: for `k₁ ≤ k₂`,
`‖projOrthoCompl b k₂ x‖ ≤ ‖projOrthoCompl b k₁ x‖`. -/
theorem norm_projOrthoCompl_le_of_le {d : ℕ} (b : Fin d → E) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : E) :
    ‖projOrthoCompl b k₂ x‖ ≤ ‖projOrthoCompl b k₁ x‖ := by
  have hle : (prefixSubmodule b k₂)ᗮ ≤ (prefixSubmodule b k₁)ᗮ :=
    Submodule.orthogonal_le (prefixSubmodule_mono b hk)
  have hcomp := congr_fun (congr_arg DFunLike.coe
    (Submodule.starProjection_comp_starProjection_of_le hle)) x
  simpa only [ContinuousLinearMap.comp_apply, ← projOrthoCompl_def] using
    hcomp ▸ (prefixSubmodule b k₂)ᗮ.norm_starProjection_apply_le (projOrthoCompl b k₁ x)

private lemma starProjection_prefixSubmodule_succ {d : ℕ} (b : Fin d → E) (k : Fin d) (x : E) :
    (prefixSubmodule b (k.val + 1)).starProjection x =
      (prefixSubmodule b k.val).starProjection x + (ℝ ∙ gsoVec b k).starProjection x := by
  set p := (prefixSubmodule b k.val).starProjection x
  set q := (ℝ ∙ gsoVec b k).starProjection x
  have hp_mem : p ∈ prefixSubmodule b k.val := (prefixSubmodule b k.val).starProjection_apply_mem x
  have hq_mem : q ∈ ℝ ∙ gsoVec b k := (ℝ ∙ gsoVec b k).starProjection_apply_mem x
  have hgk_ortho : gsoVec b k ∈ (prefixSubmodule b k.val)ᗮ :=
    gsoVec_mem_orthogonal_prefixSubmodule b le_rfl
  have hq_ortho : q ∈ (prefixSubmodule b k.val)ᗮ := by
    rcases Submodule.mem_span_singleton.mp hq_mem with ⟨r, hr⟩
    exact hr ▸ Submodule.smul_mem _ r hgk_ortho
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (prefixSubmodule_succ_eq_sup b k ▸ Submodule.add_mem_sup hp_mem hq_mem) fun y hy ↦ ?_
  rw [prefixSubmodule_succ_eq_sup, Submodule.mem_sup] at hy
  rcases hy with ⟨u, hu, w, hw, rfl⟩
  have hw_ortho : w ∈ (prefixSubmodule b k.val)ᗮ := by
    rcases Submodule.mem_span_singleton.mp hw with ⟨r, hr⟩
    exact hr ▸ Submodule.smul_mem _ r hgk_ortho
  have h1 : inner ℝ (x - (p + q)) u = 0 := by
    have hqu : inner ℝ q u = 0 := by rw [real_inner_comm]; exact hq_ortho u hu
    rw [show x - (p + q) = (x - p) - q by abel, inner_sub_left,
      (prefixSubmodule b k.val).starProjection_inner_eq_zero x u hu, hqu, sub_zero]
  have h2 : inner ℝ (x - (p + q)) w = 0 := by
    rw [show x - (p + q) = (x - q) - p by abel, inner_sub_left,
      (ℝ ∙ gsoVec b k).starProjection_inner_eq_zero x w hw, hw_ortho p hp_mem, sub_zero]
  rw [inner_add_right, h1, h2, add_zero]

private lemma projOrthoCompl_eq_smul_gsoVec_add_succ {d : ℕ} (b : Fin d → E) (k : Fin d) (x : E) :
    projOrthoCompl b k.val x =
      (inner ℝ x (gsoVec b k) / ‖gsoVec b k‖ ^ 2) • gsoVec b k + projOrthoCompl b (k.val +
          1) x := by
  rw [projOrthoCompl_apply b k.val x, projOrthoCompl_apply b (k.val + 1) x,
    starProjection_prefixSubmodule_succ b k x, Submodule.starProjection_singleton,
    RCLike.ofReal_real_eq_id, id_eq, real_inner_comm (gsoVec b k) x]; abel

/-- The `k`-th Gram–Schmidt enumeration center
`c_k = ⟪t, b_k*⟫ / ‖b_k*‖² - ∑_{j > k} μ_{j,k} v_j`, depending only on `t` and the higher-indexed
coordinates `v_j` (`j > k`). -/
noncomputable def enumCenter {d : ℕ} (b : Fin d → E) (t : E) (v : Fin d → ℤ) (k : Fin d) : ℝ :=
  inner ℝ t (gsoVec b k) / ‖gsoVec b k‖ ^ 2 - ∑ j ∈ Finset.Ioi k, gsoMu b j k * (v j : ℝ)

/-- Definitional equality unfolding `ZLattice.enumCenter`. -/
theorem enumCenter_def {d : ℕ} (b : Fin d → E) (t : E) (v : Fin d → ℤ) (k : Fin d) :
    enumCenter b t v k =
      inner ℝ t (gsoVec b k) / ‖gsoVec b k‖ ^ 2 -
        ∑ j ∈ Finset.Ioi k, gsoMu b j k * (v j : ℝ) := by rfl

/-- `enumCenter b t v k` depends on `v` only through indices strictly above `k`. -/
theorem enumCenter_congr_of_Ioi {d : ℕ} (b : Fin d → E) (t : E) {v₁ v₂ : Fin d → ℤ} {k : Fin d}
    (hv : ∀ j : Fin d, k < j → v₁ j = v₂ j) :
    enumCenter b t v₁ k = enumCenter b t v₂ k := by
  rw [enumCenter_def, enumCenter_def]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hv j (Finset.mem_Ioi.mp hj)]

/-- Squared norm of the orthogonal projection of `(∑ j, v_j • b_j) - t` onto
`(prefixSubmodule b k)ᗮ`. -/
noncomputable def enumResidualSq {d : ℕ} (b : Fin d → E) (t : E) (v : Fin d → ℤ) (k : ℕ) : ℝ :=
  ‖projOrthoCompl b k ((∑ j : Fin d, (v j : ℝ) • b j) - t)‖ ^ 2

/-- Definitional equality unfolding `ZLattice.enumResidualSq`. -/
theorem enumResidualSq_def {d : ℕ} (b : Fin d → E) (t : E) (v : Fin d → ℤ) (k : ℕ) :
    enumResidualSq b t v k =
      ‖projOrthoCompl b k ((∑ j : Fin d, (v j : ℝ) • b j) - t)‖ ^ 2 := by rfl

/-- Nonnegativity of `ZLattice.enumResidualSq`. -/
theorem enumResidualSq_nonneg {d : ℕ} (b : Fin d → E) (t : E) (v : Fin d → ℤ) (k : ℕ) :
    0 ≤ enumResidualSq b t v k := by rw [enumResidualSq_def]; exact sq_nonneg _

/-- Exact one-step orthogonal decomposition of the `k`-th projected lattice residual for a linearly
independent family `b`:
`π_k((∑ j, v_j b_j) - t) = (v_k - c_k) b_k* + π_{k+1}((∑ j, v_j b_j) - t)`. -/
theorem projOrthoCompl_sub_eq_add_succ {d : ℕ} {b : Fin d → E} (hb : LinearIndependent ℝ b)
    (t : E) (v : Fin d → ℤ) (k : Fin d) :
    projOrthoCompl b k.val ((∑ j : Fin d, (v j : ℝ) • b j) - t) =
      ((v k : ℝ) - enumCenter b t v k) • gsoVec b k +
        projOrthoCompl b (k.val + 1) ((∑ j : Fin d, (v j : ℝ) • b j) - t) := by
  rw [projOrthoCompl_eq_smul_gsoVec_add_succ b k]; congr 2
  rw [inner_sub_left, sub_div, sum_inner, Finset.sum_div]
  have hsum : ∑ j : Fin d, inner ℝ ((v j : ℝ) • b j) (gsoVec b k) / ‖gsoVec b k‖ ^ 2 =
      (v k : ℝ) + ∑ j ∈ Finset.Ioi k, gsoMu b j k * (v j : ℝ) := by
    have hterm : ∀ j : Fin d,
        inner ℝ ((v j : ℝ) • b j) (gsoVec b k) / ‖gsoVec b k‖ ^ 2 = gsoMu b j k * (v j : ℝ) :=
      fun j ↦ by rw [inner_smul_left, RCLike.conj_to_real, mul_div_assoc, ← gsoMu_def, mul_comm]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), gsoMu_self hb k, one_mul]; congr 1
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_Ioi.mp hj).ne', Finset.mem_univ j⟩) fun j hj hnot ↦ ?_).symm
    have hjk : j < k := lt_of_le_of_ne (le_of_not_gt (Finset.mem_Ioi.not.mp hnot))
      (Finset.mem_erase.mp hj).1
    rw [gsoMu_eq_zero_of_lt b hjk, zero_mul]
  rw [hsum, enumCenter_def]; ring

/-- Exact downward Pythagorean recurrence for the squared projected residual of a linearly
independent family `b`:
`enumResidualSq b t v k = enumResidualSq b t v (k + 1) + (v_k - c_k)² ‖b_k*‖²`. -/
theorem enumResidualSq_eq_add_sq_mul {d : ℕ} {b : Fin d → E} (hb : LinearIndependent ℝ b)
    (t : E) (v : Fin d → ℤ) (k : Fin d) :
    enumResidualSq b t v k.val =
      enumResidualSq b t v (k.val + 1) +
          ((v k : ℝ) - enumCenter b t v k) ^ 2 * ‖gsoVec b k‖ ^ 2 := by
  rw [enumResidualSq_def b t v k.val, projOrthoCompl_sub_eq_add_succ hb t v k, norm_add_sq_real]
  have horth : inner ℝ (((v k : ℝ) - enumCenter b t v k) • gsoVec b k)
      (projOrthoCompl b (k.val + 1) ((∑ j : Fin d, (v j : ℝ) • b j) - t)) = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      inner_projOrthoCompl_gsoVec_eq_zero_of_lt b (Nat.lt_succ_self k.val), mul_zero]
  rw [horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← enumResidualSq_def,
    add_comm]

/-- Boundary evaluation at `k = 0`: `enumResidualSq b t v 0 = ‖(∑ j, v_j b_j) - t‖²`. -/
@[simp]
theorem enumResidualSq_zero {d : ℕ} (b : Fin d → E) (t : E) (v : Fin d → ℤ) :
    enumResidualSq b t v 0 = ‖(∑ j : Fin d, (v j : ℝ) • b j) - t‖ ^ 2 := by
  simp [enumResidualSq_def]

/-- Boundary evaluation at `k = d`: `enumResidualSq b t v d = ‖projOrthoCompl b d t‖²`. -/
theorem enumResidualSq_self {d : ℕ} (b : Fin d → E) (t : E) (v : Fin d → ℤ) :
    enumResidualSq b t v d = ‖projOrthoCompl b d t‖ ^ 2 := by
  have hmem : (∑ j : Fin d, (v j : ℝ) • b j) ∈ prefixSubmodule b d := by
    rw [prefixSubmodule_self]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [enumResidualSq_def, map_sub, projOrthoCompl_eq_zero_of_mem_prefixSubmodule hmem, zero_sub,
    norm_neg]

/-- When `t ∈ span ℝ (range b)`, the terminal squared residual `enumResidualSq b t v d` vanishes. -/
theorem enumResidualSq_self_eq_zero_of_mem_span {d : ℕ} (b : Fin d → E) {t : E}
    (ht : t ∈ Submodule.span ℝ (Set.range b)) (v : Fin d → ℤ) :
    enumResidualSq b t v d = 0 := by
  rw [enumResidualSq_self,
    projOrthoCompl_eq_zero_of_mem_prefixSubmodule ((prefixSubmodule_self b).symm ▸ ht),
    norm_zero, sq]; ring

/-- Full Gram–Schmidt quadratic expansion of the squared distance from a lattice combination to `t`:
`‖(∑ j, v_j b_j) - t‖² = ‖projOrthoCompl b d t‖² + ∑ k, (v_k - c_k)² ‖b_k*‖²`. -/
theorem norm_sub_sq_eq_norm_projOrthoCompl_sq_add_sum {d : ℕ} {b : Fin d → E}
    (hb : LinearIndependent ℝ b) (t : E) (v : Fin d → ℤ) :
    ‖(∑ j : Fin d, (v j : ℝ) • b j) - t‖ ^ 2 =
      ‖projOrthoCompl b d t‖ ^ 2 +
        ∑ k : Fin d, ((v k : ℝ) - enumCenter b t v k) ^ 2 * ‖gsoVec b k‖ ^ 2 := by
  suffices h : ∀ m : ℕ, m ≤ d →
      enumResidualSq b t v 0 = enumResidualSq b t v m +
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val < m),
          ((v k : ℝ) - enumCenter b t v k) ^ 2 * ‖gsoVec b k‖ ^ 2 by
    have hd := h d le_rfl
    rwa [enumResidualSq_zero, enumResidualSq_self,
      show Finset.univ.filter (fun k : Fin d ↦ k.val < d) = Finset.univ by ext k; simp] at hd
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    let km : Fin d := ⟨m, hm⟩
    rw [ih (Nat.le_of_succ_le hm), enumResidualSq_eq_add_sq_mul hb t v km]
    have hfilt : Finset.univ.filter (fun k : Fin d ↦ k.val < m + 1) =
        insert km (Finset.univ.filter (fun k : Fin d ↦ k.val < m)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, km]; omega
    rw [hfilt, Finset.sum_insert (by simp [km])]; ring

/-! ## Cylinder-Pruned Enumeration Sets and Finiteness -/

/-- The cylinder-pruned enumeration set of integer coefficient vectors `v : Fin d → ℤ` whose
projected residuals onto `(prefixSubmodule b k)ᗮ` have norm at most `R (d - 1 - k)` for all `k`. -/
def cylinderPruningSet {d : ℕ} (b : Fin d → E) (t : E) (R : Fin d → ℝ) : Set (Fin d → ℤ) :=
  {v | ∀ k : Fin d,
    ‖projOrthoCompl b k.val ((∑ j : Fin d, (v j : ℝ) • b j) - t)‖ ≤ R ⟨d - 1 - k.val, by omega⟩}

/-- Definitional equality unfolding `ZLattice.cylinderPruningSet`. -/
theorem cylinderPruningSet_def {d : ℕ} (b : Fin d → E) (t : E) (R : Fin d → ℝ) :
    cylinderPruningSet b t R = {v | ∀ k : Fin d,
      ‖projOrthoCompl b k.val ((∑ j : Fin d, (v j : ℝ) • b j) - t)‖ ≤
        R ⟨d - 1 - k.val, by omega⟩} := by rfl

/-- Membership characterization for `ZLattice.cylinderPruningSet`. -/
theorem mem_cylinderPruningSet_iff {d : ℕ} (b : Fin d → E) (t : E) (R : Fin d → ℝ) (v : Fin d → ℤ) :
    v ∈ cylinderPruningSet b t R ↔ ∀ k : Fin d,
      ‖projOrthoCompl b k.val ((∑ j : Fin d, (v j : ℝ) • b j) - t)‖ ≤
        R ⟨d - 1 - k.val, by omega⟩ := by rfl

/-- For nonnegative pruning radii `R ≥ 0`, membership in `cylinderPruningSet b t R` is equivalent
to the squared residual bounds `enumResidualSq b t v k ≤ R (d - 1 - k)²`. -/
theorem mem_cylinderPruningSet_iff_enumResidualSq_le {d : ℕ} (b : Fin d → E) (t : E)
    {R : Fin d → ℝ} (hR : ∀ j : Fin d, 0 ≤ R j) (v : Fin d → ℤ) :
    v ∈ cylinderPruningSet b t R ↔
      ∀ k : Fin d, enumResidualSq b t v k.val ≤ R ⟨d - 1 - k.val, by omega⟩ ^ 2 := by
  rw [mem_cylinderPruningSet_iff]; refine forall_congr' fun k ↦ ?_
  rw [enumResidualSq_def, ← sq_le_sq₀ (norm_nonneg _) (hR _)]

/-- Tree-level coordinate interval bound: for any `v ∈ cylinderPruningSet b t R` and `k : Fin d`,
`|(v k : ℝ) - enumCenter b t v k| ≤ R (d - 1 - k) / ‖gsoVec b k‖`. -/
theorem abs_sub_enumCenter_le_of_mem_cylinderPruningSet {d : ℕ} {b : Fin d → E}
    (hb : LinearIndependent ℝ b) {t : E} {R : Fin d → ℝ} {v : Fin d → ℤ}
    (hv : v ∈ cylinderPruningSet b t R) (k : Fin d) :
    |(v k : ℝ) - enumCenter b t v k| ≤ R ⟨d - 1 - k.val, by omega⟩ / ‖gsoVec b k‖ := by
  have hk := (mem_cylinderPruningSet_iff b t R v).mp hv k
  have hR0 : 0 ≤ R ⟨d - 1 - k.val, by omega⟩ := (norm_nonneg _).trans hk
  have hnorm_pos : 0 < ‖gsoVec b k‖ := norm_pos_iff.mpr (gsoVec_ne_zero hb k)
  rw [le_div_iff₀ hnorm_pos]
  have hsq : (|(v k : ℝ) - enumCenter b t v k| * ‖gsoVec b k‖) ^ 2 ≤
      R ⟨d - 1 - k.val, by omega⟩ ^ 2 := by
    rw [mul_pow, sq_abs]
    calc ((v k : ℝ) - enumCenter b t v k) ^ 2 * ‖gsoVec b k‖ ^ 2
        ≤ enumResidualSq b t v (k.val + 1) +
            ((v k : ℝ) - enumCenter b t v k) ^ 2 * ‖gsoVec b k‖ ^ 2 :=
          le_add_of_nonneg_left (enumResidualSq_nonneg b t v (k.val + 1))
      _ = enumResidualSq b t v k.val := (enumResidualSq_eq_add_sq_mul hb t v k).symm
      _ ≤ R ⟨d - 1 - k.val, by omega⟩ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hk 2
  exact (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hnorm_pos.le) hR0).mp hsq

/-- Unconditional finiteness of cylinder-pruned enumeration sets: for every linearly independent
family `b : Fin d → E`, target `t : E`, and radius profile `R : Fin d → ℝ`, the set
`cylinderPruningSet b t R` of integer coefficient vectors is finite. -/
theorem finite_cylinderPruningSet {d : ℕ} {b : Fin d → E} (hb : LinearIndependent ℝ b)
    (t : E) (R : Fin d → ℝ) : (cylinderPruningSet b t R).Finite := by
  let tailRestr (m : ℕ) (v : Fin d → ℤ) : {j : Fin d // m ≤ j.val} → ℤ := fun j ↦ v j.val
  suffices htail : ∀ n : ℕ, n ≤ d → (tailRestr (d - n) '' cylinderPruningSet b t R).Finite by
    have h0 := htail d le_rfl; rw [Nat.sub_self] at h0
    exact Set.Finite.of_finite_image h0 fun v₁ _ v₂ _ heq ↦
      funext fun j ↦ congr_fun heq ⟨j, Nat.zero_le j.val⟩
  intro n hn
  induction n with
  | zero =>
    rw [Nat.sub_zero]
    have : IsEmpty {j : Fin d // d ≤ j.val} := ⟨fun ⟨j, hj⟩ ↦ Nat.not_lt.mpr hj j.isLt⟩
    exact Set.toFinite _
  | succ n ih =>
    set m := d - (n + 1)
    let km : Fin d := ⟨m, by omega⟩
    have hS : (tailRestr (m + 1) '' cylinderPruningSet b t R).Finite :=
      (by omega : d - n = m + 1) ▸ ih (Nat.le_of_succ_le hn)
    let uExt (u : {j : Fin d // m + 1 ≤ j.val} → ℤ) : Fin d → ℤ :=
      fun j ↦ if hj : m + 1 ≤ j.val then u ⟨j, hj⟩ else 0
    let B : ℝ := max 0 (R ⟨d - 1 - km.val, by omega⟩ / ‖gsoVec b km‖)
    let consTail (u : {j : Fin d // m + 1 ≤ j.val} → ℤ) (z : ℤ) : {j : Fin d // m ≤ j.val} → ℤ :=
      fun j ↦ if hj : m + 1 ≤ j.val.val then u ⟨j.val, hj⟩ else z
    have hfin : (⋃ u ∈ tailRestr (m + 1) '' cylinderPruningSet b t R,
        consTail u '' Set.Icc ⌊enumCenter b t (uExt u) km - B⌋
          ⌈enumCenter b t (uExt u) km + B⌉).Finite :=
      hS.biUnion fun u _ ↦ (Set.finite_Icc _ _).image (consTail u)
    refine hfin.subset ?_
    rintro _ ⟨v, hv, rfl⟩
    refine Set.mem_biUnion ⟨v, hv, rfl⟩ ⟨v km, ?_, ?_⟩
    · have hcenter : enumCenter b t v km = enumCenter b t (uExt (tailRestr (m + 1) v)) km :=
        enumCenter_congr_of_Ioi b t fun j hj ↦ by
          have hmj : m + 1 ≤ j.val := hj; dsimp only [uExt, tailRestr]; rw [dite_eq_left hmj]
      have habs : |(v km : ℝ) - enumCenter b t (uExt (tailRestr (m + 1) v)) km| ≤ B := by
        rw [← hcenter]
        exact (abs_sub_enumCenter_le_of_mem_cylinderPruningSet hb hv km).trans (le_max_right _ _)
      rw [abs_sub_le_iff] at habs
      exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
    · ext ⟨j, hj⟩; simp only [consTail, tailRestr]
      split_ifs with hmj
      · rfl
      · rw [show j = km from Fin.ext (by dsimp [km]; omega)]

end ProjectionsAndRecurrence

/-! ## Nearest-Integer Rounding and Schnorr–Euchner Zig-Zag Bijection -/

section ZigZag

/-- Half-up nearest-integer rounding `⌊c + 1/2⌋`, breaking half-integer ties toward `+∞`
(coinciding with `round c`). -/
noncomputable def roundHalfUp (c : ℝ) : ℤ := ⌊c + 1 / 2⌋

/-- Definitional equality unfolding `ZLattice.roundHalfUp`. -/
theorem roundHalfUp_def (c : ℝ) : roundHalfUp c = ⌊c + 1 / 2⌋ := by rfl

/-- `ZLattice.roundHalfUp` coincides with `round` on `ℝ`. -/
theorem roundHalfUp_eq_round (c : ℝ) : roundHalfUp c = round c := by rw [roundHalfUp_def, round_eq]

@[simp]
theorem roundHalfUp_intCast (z : ℤ) : roundHalfUp (z : ℝ) = z := by
  rw [roundHalfUp_eq_round, round_intCast]

@[simp]
theorem roundHalfUp_zero : roundHalfUp 0 = 0 := by rw [roundHalfUp_eq_round, round_zero]

/-- Distance from any real `c` to `roundHalfUp c` is at most `1/2`. -/
theorem abs_sub_roundHalfUp_le_half (c : ℝ) : |c - (roundHalfUp c : ℝ)| ≤ 1 / 2 := by
  rw [roundHalfUp_eq_round]; exact abs_sub_round c

/-- Nearest-integer optimality of `roundHalfUp c` among all integers `z : ℤ`. -/
theorem abs_sub_roundHalfUp_le (c : ℝ) (z : ℤ) :
    |c - (roundHalfUp c : ℝ)| ≤ |c - (z : ℝ)| := by
  rw [roundHalfUp_eq_round]; exact round_le c z

/-- Exact characterization of `z = roundHalfUp c`: an integer `z` equals `⌊c + 1/2⌋` if and only
if `c - 1/2 < z ≤ c + 1/2` (equivalently `z - 1/2 ≤ c < z + 1/2`). -/
theorem eq_roundHalfUp_iff {c : ℝ} {z : ℤ} :
    z = roundHalfUp c ↔ c - 1 / 2 < (z : ℝ) ∧ (z : ℝ) ≤ c + 1 / 2 := by
  rw [eq_comm, roundHalfUp_def, Int.floor_eq_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Interval characterization of `roundHalfUp c = z` in terms of `c ∈ [z - 1/2, z + 1/2)`. -/
theorem roundHalfUp_eq_iff {c : ℝ} {z : ℤ} :
    roundHalfUp c = z ↔ (z : ℝ) - 1 / 2 ≤ c ∧ c < (z : ℝ) + 1 / 2 := by
  rw [eq_comm, eq_roundHalfUp_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private def zigZagOffset : ℕ ≃ ℤ where
  toFun n := if n % 2 = 1 then ((n + 1) / 2 : ℕ) else -(((n + 1) / 2 : ℕ) : ℤ)
  invFun z := if 0 < z then 2 * z.natAbs - 1 else 2 * z.natAbs
  left_inv n := by
    by_cases hodd : n % 2 = 1
    · have hk : 0 < (((n + 1) / 2 : ℕ) : ℤ) := by omega
      simp only [hodd, ↓reduceIte, hk, Int.natAbs_natCast]; omega
    · have hk : ¬(0 < -(((n + 1) / 2 : ℕ) : ℤ)) := by omega
      simp only [hodd, ↓reduceIte, hk, Int.natAbs_neg, Int.natAbs_natCast]; omega
  right_inv z := by
    by_cases hz : 0 < z
    · have hmod : (2 * z.natAbs - 1) % 2 = 1 := by omega
      have hdiv : (2 * z.natAbs - 1 + 1) / 2 = z.natAbs := by omega
      simp only [hz, ↓reduceIte, hmod, hdiv]; omega
    · have hmod : ¬((2 * z.natAbs) % 2 = 1) := by omega
      have hdiv : (2 * z.natAbs + 1) / 2 = z.natAbs := by omega
      simp only [hz, ↓reduceIte, hmod, hdiv]; omega

/-- The Schnorr–Euchner zig-zag bijection `ℕ ≃ ℤ` centered at `c : ℝ`, starting at `roundHalfUp c`
and alternating outward in non-decreasing order of distance `|z - c|`. -/
noncomputable def schnorrEuchnerZigZag (c : ℝ) : ℕ ≃ ℤ :=
  zigZagOffset.trans <|
    if (roundHalfUp c : ℝ) ≤ c then Equiv.addLeft (roundHalfUp c)
    else (Equiv.neg ℤ).trans (Equiv.addLeft (roundHalfUp c))

/-- Explicit evaluation formula for `ZLattice.schnorrEuchnerZigZag`. -/
theorem schnorrEuchnerZigZag_apply (c : ℝ) (n : ℕ) :
    schnorrEuchnerZigZag c n =
      if (roundHalfUp c : ℝ) ≤ c then
        roundHalfUp c +
          (if n % 2 = 1 then (((n + 1) / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ))
      else
        roundHalfUp c -
          (if n % 2 = 1 then (((n + 1) / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ)) := by
  rw [schnorrEuchnerZigZag]
  by_cases h : (roundHalfUp c : ℝ) ≤ c <;> simp [h, zigZagOffset, sub_eq_add_neg]

/-- The Schnorr–Euchner zig-zag sequence starts at `roundHalfUp c`. -/
@[simp]
theorem schnorrEuchnerZigZag_zero (c : ℝ) : schnorrEuchnerZigZag c 0 = roundHalfUp c := by
  simp [schnorrEuchnerZigZag_apply]

@[simp]
theorem schnorrEuchnerZigZag_symm_roundHalfUp (c : ℝ) :
    (schnorrEuchnerZigZag c).symm (roundHalfUp c) = 0 := by
  exact (schnorrEuchnerZigZag c).symm_apply_eq.mpr (schnorrEuchnerZigZag_zero c).symm

/-- Unified closed-form formula for the distance `|(schnorrEuchnerZigZag c n : ℝ) - c|` at step
`n`: `((n + 1) / 2) - |c - roundHalfUp c|` for odd `n`, and `((n + 1) / 2) + |c - roundHalfUp c|`
for even `n`. -/
theorem abs_schnorrEuchnerZigZag_sub_eq (c : ℝ) (n : ℕ) :
    |(schnorrEuchnerZigZag c n : ℝ) - c| =
      (((n + 1) / 2 : ℕ) : ℝ) +
        if n % 2 = 1 then -|c - (roundHalfUp c : ℝ)| else |c - (roundHalfUp c : ℝ)| := by
  have hbound : |c - (roundHalfUp c : ℝ)| ≤ 1 / 2 := abs_sub_roundHalfUp_le_half c
  rw [schnorrEuchnerZigZag_apply]
  by_cases hle : (roundHalfUp c : ℝ) ≤ c
  · have habs : |c - (roundHalfUp c : ℝ)| = c - (roundHalfUp c : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr hle)
    simp only [hle, ↓reduceIte, habs]
    by_cases hodd : n % 2 = 1
    · have hk1 : (1 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (n + 1) / 2)
      simp only [hodd, ↓reduceIte, Int.cast_add, Int.cast_natCast]
      rw [abs_of_nonneg (by linarith [habs ▸ hbound])]; ring
    · have hk0 : (0 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [hodd, ↓reduceIte, Int.cast_add, Int.cast_neg, Int.cast_natCast]
      rw [abs_of_nonpos (by linarith), neg_sub]; ring
  · have hlt : c < (roundHalfUp c : ℝ) := not_le.mp hle
    have habs : |c - (roundHalfUp c : ℝ)| = (roundHalfUp c : ℝ) - c := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    simp only [hle, ↓reduceIte, habs]
    by_cases hodd : n % 2 = 1
    · have hk1 : (1 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (n + 1) / 2)
      simp only [hodd, ↓reduceIte, Int.cast_sub, Int.cast_natCast]
      rw [abs_of_nonpos (by linarith [habs ▸ hbound])]; ring
    · have hk0 : (0 : ℝ) ≤ (((n + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [hodd, ↓reduceIte, Int.cast_sub, Int.cast_neg, Int.cast_natCast]
      rw [abs_of_nonneg (by linarith)]; ring

/-- Monotonicity of distance along the Schnorr–Euchner zig-zag enumeration: for `m ≤ n`,
`|(schnorrEuchnerZigZag c m : ℝ) - c| ≤ |(schnorrEuchnerZigZag c n : ℝ) - c|`. -/
theorem schnorrEuchnerZigZag_dist_mono {c : ℝ} {m n : ℕ} (hmn : m ≤ n) :
    |(schnorrEuchnerZigZag c m : ℝ) - c| ≤ |(schnorrEuchnerZigZag c n : ℝ) - c| := by
  refine monotone_nat_of_le_succ (f := fun k : ℕ ↦ |(schnorrEuchnerZigZag c k : ℝ) - c|)
    (fun k ↦ ?_) hmn
  rw [abs_schnorrEuchnerZigZag_sub_eq c k, abs_schnorrEuchnerZigZag_sub_eq c (k + 1)]
  have hnonneg : 0 ≤ |c - (roundHalfUp c : ℝ)| := abs_nonneg _
  have hhalf : |c - (roundHalfUp c : ℝ)| ≤ 1 / 2 := abs_sub_roundHalfUp_le_half c
  by_cases hodd : k % 2 = 1
  · have hnext : ¬((k + 1) % 2 = 1) := by omega
    have hdiv : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
    simp only [hodd, hnext, ↓reduceIte, hdiv]; linarith
  · have hnext : (k + 1) % 2 = 1 := by omega
    have hdiv : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
    simp only [hodd, hnext, ↓reduceIte, hdiv, Nat.cast_add, Nat.cast_one]; linarith

end ZigZag

/-! ## First-Vector Coset Minimization -/

section FirstCosetMinimization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

private lemma norm_add_smul_first_sub_sq {b : Fin d → E} (hd : 0 < d)
    (hb : LinearIndependent ℝ b) (t : E) (v : Fin d → ℤ) (x : ℤ) :
    ‖(∑ j : Fin d, (v j : ℝ) • b j) + (x : ℝ) • b ⟨0, hd⟩ - t‖ ^ 2 =
      enumResidualSq b t v 1 +
        ((v ⟨0, hd⟩ : ℝ) + (x : ℝ) - enumCenter b t v ⟨0, hd⟩) ^ 2 * ‖b ⟨0, hd⟩‖ ^ 2 := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let v' : Fin d → ℤ := Function.update v i₀ (v i₀ + x)
  have hsum : (∑ j : Fin d, (v' j : ℝ) • b j) =
      (∑ j : Fin d, (v j : ℝ) • b j) + (x : ℝ) • b i₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ (fun j ↦ (v j : ℝ) • b j) (Finset.mem_univ i₀)]
    have herase : ∑ j ∈ Finset.univ.erase i₀, (v' j : ℝ) • b j =
        ∑ j ∈ Finset.univ.erase i₀, (v j : ℝ) • b j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [v', (Finset.mem_erase.mp hj).1]
    rw [herase]; simp only [v', Function.update_self, Int.cast_add, add_smul]; abel
  have hcenter : enumCenter b t v' i₀ = enumCenter b t v i₀ :=
    enumCenter_congr_of_Ioi b t fun j hj ↦ by simp [v', hj.ne']
  have hres1 : enumResidualSq b t v' 1 = enumResidualSq b t v 1 := by
    rw [enumResidualSq_def, enumResidualSq_def, hsum,
      show (∑ j : Fin d, (v j : ℝ) • b j) + (x : ℝ) • b i₀ - t =
        ((∑ j : Fin d, (v j : ℝ) • b j) - t) + (x : ℝ) • b i₀ by abel,
      map_add, map_smul, projOrthoCompl_apply_of_lt b (j := i₀) (k := 1) (by simp [i₀]),
      smul_zero, add_zero]
  have hrec := enumResidualSq_eq_add_sq_mul hb t v' i₀
  rw [enumResidualSq_zero, hsum, hres1, hcenter, gsoVec_zero hd] at hrec
  simpa only [v', Function.update_self, Int.cast_add, i₀] using hrec

private lemma norm_sub_le_add_smul_first_iff_sq {b : Fin d → E} (hd : 0 < d)
    (hb : LinearIndependent ℝ b) (t : E) (v : Fin d → ℤ) (x : ℤ) :
    ‖(∑ j : Fin d, (v j : ℝ) • b j) - t‖ ≤
        ‖(∑ j : Fin d, (v j : ℝ) • b j) + (x : ℝ) • b ⟨0, hd⟩ - t‖ ↔
      ((v ⟨0, hd⟩ : ℝ) - enumCenter b t v ⟨0, hd⟩) ^ 2 ≤
        ((v ⟨0, hd⟩ : ℝ) + (x : ℝ) - enumCenter b t v ⟨0, hd⟩) ^ 2 := by
  have hb0_pos : 0 < ‖b ⟨0, hd⟩‖ ^ 2 := gsoVec_zero (b := b) hd ▸ gsoVec_norm_sq_pos hb ⟨0, hd⟩
  have h0 := norm_add_smul_first_sub_sq hd hb t v 0
  simp only [Int.cast_zero, add_zero, zero_smul] at h0
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h0, norm_add_smul_first_sub_sq hd hb t v x,
    add_le_add_iff_left, mul_le_mul_iff_left₀ hb0_pos]

private lemma norm_sub_lt_add_smul_first_iff_sq {b : Fin d → E} (hd : 0 < d)
    (hb : LinearIndependent ℝ b) (t : E) (v : Fin d → ℤ) (x : ℤ) :
    ‖(∑ j : Fin d, (v j : ℝ) • b j) - t‖ <
        ‖(∑ j : Fin d, (v j : ℝ) • b j) + (x : ℝ) • b ⟨0, hd⟩ - t‖ ↔
      ((v ⟨0, hd⟩ : ℝ) - enumCenter b t v ⟨0, hd⟩) ^ 2 <
        ((v ⟨0, hd⟩ : ℝ) + (x : ℝ) - enumCenter b t v ⟨0, hd⟩) ^ 2 := by
  have hb0_pos : 0 < ‖b ⟨0, hd⟩‖ ^ 2 := gsoVec_zero (b := b) hd ▸ gsoVec_norm_sq_pos hb ⟨0, hd⟩
  have h0 := norm_add_smul_first_sub_sq hd hb t v 0
  simp only [Int.cast_zero, add_zero, zero_smul] at h0
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), h0, norm_add_smul_first_sub_sq hd hb t v x,
    add_lt_add_iff_left, mul_lt_mul_iff_left₀ hb0_pos]

/-- Exact characterization of `b₀`-coset distance minimization: a lattice point `∑ j, v_j b_j`
minimizes the distance to `t` along its entire `ℤ b₀`-coset if and only if
`|v_0 - enumCenter b t v 0| ≤ 1/2`. -/
theorem forall_norm_sub_le_add_smul_first_iff {b : Fin d → E} (hd : 0 < d)
    (hb : LinearIndependent ℝ b) (t : E) (v : Fin d → ℤ) :
    (∀ x : ℤ, ‖(∑ j : Fin d, (v j : ℝ) • b j) - t‖ ≤
        ‖(∑ j : Fin d, (v j : ℝ) • b j) + (x : ℝ) • b ⟨0, hd⟩ - t‖) ↔
      |(v ⟨0, hd⟩ : ℝ) - enumCenter b t v ⟨0, hd⟩| ≤ 1 / 2 := by
  simp_rw [norm_sub_le_add_smul_first_iff_sq hd hb t v]
  set δ : ℝ := (v ⟨0, hd⟩ : ℝ) - enumCenter b t v ⟨0, hd⟩
  simp_rw [show ∀ x : ℤ, (v ⟨0, hd⟩ : ℝ) + (x : ℝ) - enumCenter b t v ⟨0, hd⟩ = δ + (x : ℝ) from
    fun x ↦ by dsimp [δ]; ring]
  constructor
  · intro h
    have h1 := h 1; have hm1 := h (-1)
    simp only [Int.cast_one, Int.cast_neg] at h1 hm1
    rw [abs_le]; constructor <;> nlinarith
  · intro hδ x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
      have hmul : |(x : ℝ)| ≤ |(x : ℝ)| * |(x : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hx1
      have h2δ : |2 * (x : ℝ) * δ| ≤ |(x : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]; nlinarith [abs_nonneg (x : ℝ)]
      nlinarith [sq_abs (x : ℝ), (abs_le.mp h2δ).1]

/-- Uniqueness of `b₀`-coset minimizers away from half-integer ties: when
`enumCenter b t v 0 ∉ ℤ + 1/2`, `∑ j, v_j b_j` minimizes the distance to `t` along its `ℤ b₀`-coset
if and only if `v_0 = roundHalfUp (enumCenter b t v 0)`. -/
theorem forall_norm_sub_le_add_smul_first_iff_eq_roundHalfUp {b : Fin d → E} (hd : 0 < d)
    (hb : LinearIndependent ℝ b) (t : E) (v : Fin d → ℤ)
    (htie : ∀ m : ℤ, enumCenter b t v ⟨0, hd⟩ ≠ (m : ℝ) + 1 / 2) :
    (∀ x : ℤ, ‖(∑ j : Fin d, (v j : ℝ) • b j) - t‖ ≤
        ‖(∑ j : Fin d, (v j : ℝ) • b j) + (x : ℝ) • b ⟨0, hd⟩ - t‖) ↔
      v ⟨0, hd⟩ = roundHalfUp (enumCenter b t v ⟨0, hd⟩) := by
  rw [forall_norm_sub_le_add_smul_first_iff hd hb t v, eq_roundHalfUp_iff, abs_le]
  set z₀ : ℤ := v ⟨0, hd⟩; set c₀ : ℝ := enumCenter b t v ⟨0, hd⟩
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hlt : c₀ < (z₀ : ℝ) + 1 / 2 := lt_of_le_of_ne (by linarith) (htie z₀)
  exact ⟨by linarith, by linarith⟩

/-- Strict `b₀`-coset minimization away from half-integer ties: when
`enumCenter b t v 0 ∉ ℤ + 1/2` and `v_0 = roundHalfUp (enumCenter b t v 0)`, every nonzero integer
shift `x ≠ 0` strictly increases the distance to `t`. -/
theorem norm_sub_lt_add_smul_first_of_eq_roundHalfUp {b : Fin d → E} (hd : 0 < d)
    (hb : LinearIndependent ℝ b) (t : E) (v : Fin d → ℤ)
    (htie : ∀ m : ℤ, enumCenter b t v ⟨0, hd⟩ ≠ (m : ℝ) + 1 / 2)
    (hv0 : v ⟨0, hd⟩ = roundHalfUp (enumCenter b t v ⟨0, hd⟩)) {x : ℤ} (hx : x ≠ 0) :
    ‖(∑ j : Fin d, (v j : ℝ) • b j) - t‖ <
      ‖(∑ j : Fin d, (v j : ℝ) • b j) + (x : ℝ) • b ⟨0, hd⟩ - t‖ := by
  rw [norm_sub_lt_add_smul_first_iff_sq hd hb t v x]
  set z₀ : ℤ := v ⟨0, hd⟩; set c₀ : ℝ := enumCenter b t v ⟨0, hd⟩
  obtain ⟨h1, h2⟩ := eq_roundHalfUp_iff.mp hv0
  have hlt_right : (z₀ : ℝ) < c₀ + 1 / 2 := lt_of_le_of_ne h2 fun heq ↦
    htie (z₀ - 1) (by push_cast; linarith)
  set δ : ℝ := (z₀ : ℝ) - c₀
  have hδ_gt : -1 / 2 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < 1 / 2 := by dsimp [δ]; linarith
  rw [show (z₀ : ℝ) + (x : ℝ) - c₀ = δ + (x : ℝ) by dsimp [δ]; ring]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hx_le : (x : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith [sq_nonneg ((x : ℝ) + 1)]
  · have hx_ge : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hpos
    nlinarith [sq_nonneg ((x : ℝ) - 1)]

/-- Exact two-minimizer characterization at half-integer ties: when
`enumCenter b t v 0 = m + 1/2` (`m : ℤ`), `∑ j, v_j b_j` minimizes the distance to `t` along its
`ℤ b₀`-coset if and only if `v_0 = m` or `v_0 = m + 1`. -/
theorem forall_norm_sub_le_add_smul_first_iff_eq_or_eq_add_one {b : Fin d → E} (hd : 0 < d)
    (hb : LinearIndependent ℝ b) (t : E) (v : Fin d → ℤ) {m : ℤ}
    (htie : enumCenter b t v ⟨0, hd⟩ = (m : ℝ) + 1 / 2) :
    (∀ x : ℤ, ‖(∑ j : Fin d, (v j : ℝ) • b j) - t‖ ≤
        ‖(∑ j : Fin d, (v j : ℝ) • b j) + (x : ℝ) • b ⟨0, hd⟩ - t‖) ↔
      v ⟨0, hd⟩ = m ∨ v ⟨0, hd⟩ = m + 1 := by
  rw [forall_norm_sub_le_add_smul_first_iff hd hb t v, htie, abs_le]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle1 : m ≤ v ⟨0, hd⟩ := (Int.cast_le (R := ℝ)).mp (by linarith)
    have hle2 : v ⟨0, hd⟩ ≤ m + 1 := (Int.cast_le (R := ℝ)).mp (by push_cast; linarith)
    omega
  · rcases h with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith

end FirstCosetMinimization

end ZLattice

/-! ## Uniform-Sphere Orthogonal-Projection Beta Law, Mean, and Variance -/

namespace ProbabilityTheory

open _root_.MeasureTheory Metric Set TauCeti.Probability

section SubspaceProjectionLaw
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Beta law of squared orthogonal subspace projections on the unit sphere.** For any proper
nontrivial subspace `W` of a finite-dimensional real inner product space `E`
(`0 < finrank ℝ W < finrank ℝ E`), the squared norm `‖W.starProjection u‖²` of a uniform point `u`
on the unit sphere of `E` has the `Beta(finrank ℝ W / 2, (finrank ℝ E - finrank ℝ W) / 2)` law. -/
theorem map_norm_starProjection_sq_uniformSphereMeasure (W : Submodule ℝ E)
    (hW_pos : 0 < Module.finrank ℝ W) (hW_lt : Module.finrank ℝ W < Module.finrank ℝ E) :
    (uniformSphereMeasure E).map (fun u ↦ ‖W.starProjection u.val‖ ^ 2) =
      betaMeasure ((Module.finrank ℝ W : ℝ) / 2)
        (((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ) / 2) := by
  classical
  set d := Module.finrank ℝ E; set k := Module.finrank ℝ W
  have hk_compl : Module.finrank ℝ Wᗮ = d - k :=
    W.finrank_add_finrank_orthogonal' (Nat.add_sub_of_le hW_lt.le)
  let bW : OrthonormalBasis (Fin k) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr rfl)
  let bWc : OrthonormalBasis (Fin (d - k)) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hk_compl)
  let v : Fin d → E := fun j ↦
    if hj : j.val < k then (bW ⟨j.val, hj⟩ : E) else (bWc ⟨j.val - k, by omega⟩ : E)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j; dsimp only [v]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]; rw [← W.coe_inner, orthonormal_iff_ite.mp bW.orthonormal]
      simp [Fin.ext_iff]
    · have hne : i.val ≠ j.val := by omega
      simp only [hi, hj, ↓reduceDIte, Fin.ext_iff, hne, ↓reduceIte]
      exact (Submodule.mem_orthogonal W _).mp (bWc _).property _ (bW _).property
    · have hne : i.val ≠ j.val := by omega
      simp only [hi, hj, ↓reduceDIte, Fin.ext_iff, hne, ↓reduceIte]; rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W _).mp (bWc _).property _ (bW _).property
    · simp only [hi, hj, ↓reduceDIte]; rw [← Wᗮ.coe_inner, orthonormal_iff_ite.mp bWc.orthonormal]
      have hiff : (⟨i.val - k, by omega⟩ : Fin (d - k)) = ⟨j.val - k, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simp [hiff]
  let b : OrthonormalBasis (Fin d) ℝ E :=
    (basisOfLinearIndependentOfCardEqFinrank' v hv_ortho.linearIndependent
      (by simp [d])).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv_ortho)
  have hb_apply : ∀ j : Fin d, b j = v j := fun j ↦ by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hW_span : Submodule.span ℝ (Set.range fun i : Fin k ↦ (bW i : E)) = W := by
    have hmap : Submodule.span ℝ (Set.range fun i : Fin k ↦ (bW i : E)) =
        Submodule.map W.subtype (Submodule.span ℝ (Set.range bW)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [hmap, ← bW.coe_toBasis, bW.toBasis.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hW_orthonormal : Orthonormal ℝ (fun i : Fin k ↦ (bW i : E)) :=
    W.subtypeₗᵢ.orthonormal_comp_iff.mpr bW.orthonormal
  let s : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.val < k
  have hs_card : s.card = k := by
    have heq : s = Finset.map ⟨fun i : Fin k ↦ ⟨i.val, i.isLt.trans hW_lt⟩,
        fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ Finset.univ := by
      ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hsc_card : sᶜ.card = d - k := by rw [Finset.card_compl, Fintype.card_fin, hs_card]
  have hs_ne : s.Nonempty := Finset.card_pos.mp (hs_card ▸ hW_pos)
  have hsc_ne : sᶜ.Nonempty := Finset.card_pos.mp (hsc_card ▸ Nat.sub_pos_of_lt hW_lt)
  have hnorm_eq : ∀ x : E, ‖W.starProjection x‖ ^ 2 = ∑ j ∈ s, ((b.repr x) j) ^ 2 := fun x ↦ by
    rw [hW_orthonormal.norm_starProjection_sq_eq_sum hW_span x]
    simp only [Real.norm_eq_abs, sq_abs]
    have hbij : ∑ i : Fin k, (inner ℝ (bW i : E) x) ^ 2 = ∑ j ∈ s, (inner ℝ (b j) x) ^ 2 := by
      refine Finset.sum_bij (fun (i : Fin k) _ ↦ (⟨i.val, i.isLt.trans hW_lt⟩ : Fin d))
        (fun i _ ↦ by simp [s, i.isLt]) (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        fun i _ ↦ by rw [hb_apply]; simp [v, i.isLt]
    rw [hbij]; exact Finset.sum_congr rfl fun j _ ↦ by rw [b.repr_apply_apply]
  let g : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map b.repr fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := b.repr.continuous.measurable.subtype_map _
  have hcomp : (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection u.val‖ ^ 2) =
      (fun w : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ∑ j ∈ s, (w.val j) ^ 2) ∘ g := by
    ext u; simp [g, hnorm_eq]
  rw [hcomp, ← Measure.map_map (by fun_prop) hg_meas, b.repr.map_uniformSphereMeasure,
    map_sum_sq_uniformSphereMeasure hs_ne hsc_ne, hs_card, hsc_card]

/-- **Mean of the squared orthogonal subspace projection on the unit sphere.** For `0 < finrank ℝ W`
and `finrank ℝ W < finrank ℝ E`, the spherical mean of `‖W.starProjection u‖²` equals
`finrank ℝ W / finrank ℝ E`. -/
theorem integral_norm_starProjection_sq_uniformSphereMeasure (W : Submodule ℝ E)
    (hW_pos : 0 < Module.finrank ℝ W) (hW_lt : Module.finrank ℝ W < Module.finrank ℝ E) :
    ∫ u : sphere (0 : E) 1, ‖W.starProjection u.val‖ ^ 2 ∂uniformSphereMeasure E =
      (Module.finrank ℝ W : ℝ) / (Module.finrank ℝ E : ℝ) := by
  have hα : 0 < (Module.finrank ℝ W : ℝ) / 2 := by positivity
  have hβ : 0 < (((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ) / 2) := by
    have : 0 < Module.finrank ℝ E - Module.finrank ℝ W := Nat.sub_pos_of_lt hW_lt; positivity
  have hmap := map_norm_starProjection_sq_uniformSphereMeasure W hW_pos hW_lt
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection u.val‖ ^ 2) := by fun_prop
  have hid := integral_id_betaMeasure hα hβ
  rw [← hmap, integral_map (f := fun x : ℝ ↦ x) hmeas.aemeasurable
    measurable_id.aestronglyMeasurable] at hid
  rw [hid, show (Module.finrank ℝ W : ℝ) / 2 +
      (((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ) / 2) = (Module.finrank ℝ E : ℝ) / 2 by
    rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hW_lt.le],
    div_div_div_cancel_right₀ two_ne_zero]

/-- **Variance of the squared orthogonal subspace projection on the unit sphere.** For
`0 < finrank ℝ W < finrank ℝ E`, the spherical variance of `‖W.starProjection u‖²` equals
`2 * finrank ℝ W * (finrank ℝ E - finrank ℝ W) / ((finrank ℝ E)² * (finrank ℝ E + 2))`. -/
theorem variance_norm_starProjection_sq_uniformSphereMeasure (W : Submodule ℝ E)
    (hW_pos : 0 < Module.finrank ℝ W) (hW_lt : Module.finrank ℝ W < Module.finrank ℝ E) :
    Var[fun u : sphere (0 : E) 1 ↦ ‖W.starProjection u.val‖ ^ 2; uniformSphereMeasure E] =
      2 * (Module.finrank ℝ W : ℝ) * ((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ) /
        ((Module.finrank ℝ E : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) + 2)) := by
  have hα : 0 < (Module.finrank ℝ W : ℝ) / 2 := by positivity
  have hβ : 0 < (((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ) / 2) := by
    have : 0 < Module.finrank ℝ E - Module.finrank ℝ W := Nat.sub_pos_of_lt hW_lt; positivity
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast lt_trans hW_pos hW_lt
  have hmap := map_norm_starProjection_sq_uniformSphereMeasure W hW_pos hW_lt
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ‖W.starProjection u.val‖ ^ 2) := by fun_prop
  have hvar := variance_id_betaMeasure hα hβ
  rw [← hmap, variance_map measurable_id.aemeasurable hmeas.aemeasurable] at hvar
  simpa only [Function.id_comp] using hvar.trans <| by
    rw [show (Module.finrank ℝ W : ℝ) / 2 +
        (((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ) / 2) = (Module.finrank ℝ E : ℝ) / 2 by
      rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hW_lt.le]]
    field_simp

/-- Euclidean specialization of `map_norm_starProjection_sq_uniformSphereMeasure` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem map_norm_starProjection_sq_uniformSphereMeasure_euclidean {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW_pos : 0 < Module.finrank ℝ W) (hW_lt : Module.finrank ℝ W < n) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map (fun u ↦ ‖W.starProjection u.val‖ ^ 2) =
      betaMeasure ((Module.finrank ℝ W : ℝ) / 2) (((n - Module.finrank ℝ W : ℕ) : ℝ) / 2) := by
  simpa only [finrank_euclideanSpace_fin] using map_norm_starProjection_sq_uniformSphereMeasure W
    hW_pos (by simpa only [finrank_euclideanSpace_fin] using hW_lt)

/-- Subtype-valued projection (`Submodule.orthogonalProjectionOnto`) form of the Beta law on
`EuclideanSpace ℝ (Fin n)`. -/
theorem map_norm_orthogonalProjectionOnto_sq_uniformSphereMeasure_euclidean {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW_pos : 0 < Module.finrank ℝ W) (hW_lt : Module.finrank ℝ W < n) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u ↦ ‖W.orthogonalProjectionOnto u.val‖ ^ 2) =
      betaMeasure ((Module.finrank ℝ W : ℝ) / 2) (((n - Module.finrank ℝ W : ℕ) : ℝ) / 2) := by
  exact map_norm_starProjection_sq_uniformSphereMeasure_euclidean W hW_pos hW_lt

/-- Exact spherical mean `(finrank ℝ W) / n` of `‖W.starProjection u‖²` on `EuclideanSpace`. -/
theorem integral_norm_starProjection_sq_uniformSphereMeasure_euclidean {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW_pos : 0 < Module.finrank ℝ W) (hW_lt : Module.finrank ℝ W < n) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖W.starProjection u.val‖ ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = (Module.finrank ℝ W : ℝ) / (n : ℝ) := by
  simpa only [finrank_euclideanSpace_fin] using integral_norm_starProjection_sq_uniformSphereMeasure
    W hW_pos (by simpa only [finrank_euclideanSpace_fin] using hW_lt)

/-- Exact spherical variance `2 * finrank ℝ W * (n - finrank ℝ W) / (n² * (n + 2))` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem variance_norm_starProjection_sq_uniformSphereMeasure_euclidean {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW_pos : 0 < Module.finrank ℝ W) (hW_lt : Module.finrank ℝ W < n) :
    Var[fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ‖W.starProjection u.val‖ ^ 2;
        uniformSphereMeasure (EuclideanSpace ℝ (Fin n))] =
      2 * (Module.finrank ℝ W : ℝ) * ((n - Module.finrank ℝ W : ℕ) : ℝ) /
        ((n : ℝ) ^ 2 * ((n : ℝ) + 2)) := by
  simpa only [finrank_euclideanSpace_fin] using variance_norm_starProjection_sq_uniformSphereMeasure
    W hW_pos (by simpa only [finrank_euclideanSpace_fin] using hW_lt)

end SubspaceProjectionLaw

/-- Random-variable (`HasLaw`) form of the Beta law for the squared norm of the orthogonal
projection onto a nontrivial proper subspace `W` of a uniform unit-sphere vector. -/
theorem HasLaw.norm_starProjection_sq_uniformSphereMeasure
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → sphere (0 : E) 1} (hU : HasLaw U (uniformSphereMeasure E) P)
    (W : Submodule ℝ E) (hW_pos : 0 < Module.finrank ℝ W)
    (hW_lt : Module.finrank ℝ W < Module.finrank ℝ E) :
    HasLaw (fun ω ↦ ‖W.starProjection (U ω).val‖ ^ 2)
      (betaMeasure ((Module.finrank ℝ W : ℝ) / 2)
        (((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ) / 2)) P :=
  (HasLaw.mk (by fun_prop)
    (map_norm_starProjection_sq_uniformSphereMeasure W hW_pos hW_lt)).fun_comp hU

end ProbabilityTheory
