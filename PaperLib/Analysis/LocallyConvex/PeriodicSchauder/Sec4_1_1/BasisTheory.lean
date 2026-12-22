module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.Analysis.InnerProductSpace.Modulus

/-!
# Locally Convex Schauder Bases, Riesz Bases, and Markushevich Bases

Foundational basis theory across finite-dimensional complex spaces, locally convex topological
vector spaces, and Hilbert spaces:

1. **Finite-dimensional basic frames**: canonical coordinate isomorphism `E ≃ₗ[ℂ] (Fin n → ℂ)`
   from `Module.finBasis`, coordinate trace formulas for `LinearMap.trace`, and embedding of every
   finite `Module.Basis` in a finite-dimensional normed space as an absolute unconditional
   `LocallyConvex.SchauderBasis`.
2. **Locally convex Schauder bases and absolute bases** (`LocallyConvex`): `SchauderBasis`,
   `UnconditionalSchauderBasis`, `SeqSchauderBasis`, `SchauderBasis.IsAbsolute`, finite-rank
   coordinate projections `proj`, uniqueness of expansions, transport along continuous linear
   equivalences and index reindexing, bridge `ofGeneralSchauderBasis` from Mathlib's normed
   `GeneralSchauderBasis`, and automatic unconditional convergence of absolute Schauder bases in
   complete Hausdorff polynormable spaces.
3. **Riesz bases as topological linear images of Hilbert bases** (`InnerProductSpace`):
   `IsRieszBasis.of_hilbertBasis_cle`, `IsRieszBasis.of_hilbertBasis_cle_bounds`,
   `IsRieszBasis.synthesisCLE`, `IsRieszBasis.toUnconditionalSchauderBasis`, and the
   characterization `isRieszBasis_iff_exists_hilbertBasis_cle` via the positive operator square
   root.
4. **Markushevich bases and dense-range images** (`LocallyConvex`): `IsMarkushevichBasis`,
   `SchauderBasis.isMarkushevichBasis`, `IsMarkushevichBasis.pushforward_of_denseRange`, and the
   sharpness counterexample `exists_injective_denseRange_not_isMarkushevichBasis` showing that a
   continuous injective dense-range image of an orthonormal basis on `ℓ²(ℕ, ℂ)` need not be a
   Markushevich basis.
5. **Non-vacuity witnesses**: finite-dimensional frame and trace witness on
   `EuclideanSpace ℂ (Fin 2)` and a concrete non-orthonormal Riesz basis on `ℓ²(ℕ, ℂ)`.

## Main declarations

- `LinearMap.trace_eq_sum_basis_coord`, `LinearMap.trace_eq_finBasis_coord_and_matrix_trace`,
  `Module.Basis.toLocallyConvexUnconditionalSchauderBasis`,
  `Module.Basis.isAbsolute_toLocallyConvexUnconditionalSchauderBasis`
- `LocallyConvex.SchauderBasis`, `LocallyConvex.UnconditionalSchauderBasis`,
  `LocallyConvex.SeqSchauderBasis`, `LocallyConvex.SchauderBasis.IsAbsolute`,
  `LocallyConvex.SchauderBasis.isAbsolute_iff_withSeminorms`,
  `LocallyConvex.SchauderBasis.linearIndependent`, `LocallyConvex.SchauderBasis.proj`,
  `LocallyConvex.SchauderBasis.dense_span`,
  `LocallyConvex.SchauderBasis.eq_zero_of_forall_coord_eq_zero`,
  `LocallyConvex.SchauderBasis.coord_eq_of_hasSum`, `LocallyConvex.SchauderBasis.map`,
  `LocallyConvex.SchauderBasis.reindex`, `LocallyConvex.SchauderBasis.ofGeneralSchauderBasis`,
  `LocallyConvex.SchauderBasis.IsAbsolute.hasSum_unconditional`,
  `LocallyConvex.SchauderBasis.IsAbsolute.toUnconditionalSchauderBasis`
- `InnerProductSpace.IsRieszBasis.of_hilbertBasis_cle`,
  `InnerProductSpace.IsRieszBasis.of_hilbertBasis_cle_bounds`,
  `InnerProductSpace.IsRieszBasis.synthesisCLE`,
  `InnerProductSpace.IsRieszBasis.toUnconditionalSchauderBasis`,
  `InnerProductSpace.isRieszBasis_iff_exists_hilbertBasis_cle`
- `LocallyConvex.IsMarkushevichBasis`, `LocallyConvex.SchauderBasis.isMarkushevichBasis`,
  `LocallyConvex.IsMarkushevichBasis.pushforward_of_denseRange`,
  `LocallyConvex.exists_injective_denseRange_not_isMarkushevichBasis`
- `LocallyConvex.exists_finiteDimensional_frame_trace_witness`,
  `InnerProductSpace.exists_nonOrthonormal_rieszBasis_l2Nat`

## Source correspondence

Self-contained reusable locally convex and Hilbert basis infrastructure.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal lp

/-! ### Locally convex Schauder bases and absolute Schauder bases -/

namespace LocallyConvex

section SchauderBasisDefs

variable (ι 𝕜 E : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- A generalized Schauder basis of a topological vector space `E` over `𝕜`, indexed by `ι` with
convergence along a `SummationFilter ι`. -/
@[ext]
structure SchauderBasis (L : SummationFilter ι) where
  /-- The basis vectors. -/
  basis : ι → E
  /-- The continuous biorthogonal coordinate functionals. -/
  coord : ι → StrongDual 𝕜 E
  /-- Biorthogonality `coord i (basis j) = δ_{ij}`. -/
  ortho (i j : ι) : coord i (basis j) =
    @Pi.single ι (fun _ ↦ 𝕜) _ (Classical.decEq ι) j (1 : 𝕜) i
  /-- Basis expansion `x = ∑ i, coord i x • basis i` along `L`. -/
  expansion (x : E) : HasSum (fun i ↦ coord i x • basis i) x L

/-- An unconditional Schauder basis of a topological vector space `E` over `𝕜`. -/
abbrev UnconditionalSchauderBasis :=
  SchauderBasis ι 𝕜 E (SummationFilter.unconditional ι)

end SchauderBasisDefs

/-- A classical `ℕ`-indexed Schauder basis of a topological vector space `E` over `𝕜` with
conditional convergence of partial sums. -/
abbrev SeqSchauderBasis (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] :=
  SchauderBasis ℕ 𝕜 E (SummationFilter.conditional ℕ)

section SchauderBasisAPI

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] {L : SummationFilter ι}

/-- Coercion from a `LocallyConvex.SchauderBasis` to its underlying family of basis vectors. -/
instance : CoeFun (SchauderBasis ι 𝕜 E L) (fun _ ↦ ι → E) where
  coe b := b.basis

attribute [coe] SchauderBasis.basis

namespace SchauderBasis

variable (b : SchauderBasis ι 𝕜 E L)

/-- Evaluation of `b.coord i (b j)` as an `if`-expression. -/
theorem ortho_eq_ite [DecidableEq ι] (i j : ι) :
    b.coord i (b j) = if i = j then 1 else 0 := by
  have h := b.ortho i j
  by_cases hij : i = j
  · subst hij
    rw [@Pi.single_eq_same ι (fun _ ↦ 𝕜) _ (Classical.decEq ι) i (1 : 𝕜)] at h
    simpa using h
  · rw [@Pi.single_eq_of_ne ι (fun _ ↦ 𝕜) _ (Classical.decEq ι) j i hij (1 : 𝕜)] at h
    simpa [hij] using h

/-- A locally convex Schauder basis is `𝕜`-linearly independent. -/
theorem linearIndependent : LinearIndependent 𝕜 b := by
  classical
  refine linearIndependent_iff.mpr fun l hl ↦ l.ext fun i ↦ ?_
  have h := congrArg (b.coord i) hl
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zero] at h
  simp only [map_smul, smul_eq_mul, b.ortho_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finsupp.mem_support_iff] at h
  by_cases hi : l i = 0
  · exact hi
  · simp [hi] at h

/-- Every basis vector of a `LocallyConvex.SchauderBasis` is nonzero. -/
theorem basis_ne_zero (i : ι) : b i ≠ 0 := by
  classical
  intro h; have h1 := b.ortho_eq_ite i i
  rw [h, map_zero, ite_eq_left rfl] at h1; exact zero_ne_one h1

/-- Every coordinate functional of a `LocallyConvex.SchauderBasis` is nonzero. -/
theorem coord_ne_zero (i : ι) : b.coord i ≠ 0 := by
  classical
  intro h; have h1 := b.ortho_eq_ite i i
  rw [h, zero_apply, ite_eq_left rfl] at h1; exact zero_ne_one h1

/-- Finite-rank projection onto the span of `{b i | i ∈ A}`. -/
def proj [ContinuousAdd E] [ContinuousSMul 𝕜 E] (A : Finset ι) : E →L[𝕜] E :=
  ∑ i ∈ A, (b.coord i).smulRight (b i)

/-- The projection onto the empty finset is zero. -/
@[simp] theorem proj_empty [ContinuousAdd E] [ContinuousSMul 𝕜 E] : b.proj ∅ = 0 := by simp [proj]

/-- Pointwise action of `b.proj A`. -/
@[simp] theorem proj_apply [ContinuousAdd E] [ContinuousSMul 𝕜 E] (A : Finset ι) (x : E) :
    b.proj A x = ∑ i ∈ A, b.coord i x • b i := by
  simp [proj, ContinuousLinearMap.smulRight_apply]

/-- Action of `b.proj A` on a basis vector `b i`. -/
theorem proj_apply_basis_mem [DecidableEq ι] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    (A : Finset ι) (i : ι) : b.proj A (b i) = if i ∈ A then b i else 0 := by
  rw [proj_apply]
  have hterm : ∀ j ∈ A, b.coord j (b i) • b j = if j = i then b i else 0 := fun j _ ↦ by
    rw [b.ortho_eq_ite]; split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

/-- Composition of finite-set basis projections: `proj A (proj B x) = proj (A ∩ B) x`. -/
theorem proj_comp [DecidableEq ι] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    (A B : Finset ι) (x : E) : b.proj A (b.proj B x) = b.proj (A ∩ B) x := by
  rw [b.proj_apply B x, map_sum, b.proj_apply (A ∩ B) x]
  have h1 : ∑ i ∈ B, b.proj A (b.coord i x • b i) =
      ∑ i ∈ B, if i ∈ A then b.coord i x • b i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, b.proj_apply_basis_mem]; split_ifs <;> simp
  rw [h1, Finset.sum_ite_mem, Finset.inter_comm]

/-- Convergence of the finite-set basis projections `b.proj A x → x` along `L`. -/
theorem tendsto_proj [ContinuousAdd E] [ContinuousSMul 𝕜 E] (x : E) :
    Tendsto (fun A ↦ b.proj A x) L.filter (𝓝 x) :=
  (b.expansion x).congr fun A ↦ (b.proj_apply A x).symm

/-- The range of `b.proj A` equals `Submodule.span 𝕜 (b '' A)`. -/
theorem range_proj_eq_span [ContinuousAdd E] [ContinuousSMul 𝕜 E] (A : Finset ι) :
    LinearMap.range (b.proj A : E →ₗ[𝕜] E) = Submodule.span 𝕜 (b '' (A : Set ι)) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, proj_apply]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨b i, by rw [ContinuousLinearMap.coe_coe, b.proj_apply_basis_mem,
      ite_eq_left (Finset.mem_coe.mp hi)]⟩

/-- Every finite-set basis projection has finite-dimensional range. -/
theorem hasFiniteRange_proj [ContinuousAdd E] [ContinuousSMul 𝕜 E] (A : Finset ι) :
    LinearMap.HasFiniteRange (b.proj A : E →ₗ[𝕜] E) := by
  rw [LinearMap.hasFiniteRange_iff_range, b.range_proj_eq_span]
  exact Submodule.fg_span (A.finite_toSet.image b)

/-- The linear span of a `LocallyConvex.SchauderBasis` is dense when `L.NeBot`. -/
theorem dense_span [L.NeBot] : Dense (Submodule.span 𝕜 (Set.range b) : Set E) := fun x ↦
  mem_closure_of_tendsto (b.expansion x) (Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- A vector with all basis coordinates zero is zero in a Hausdorff space (for `[L.NeBot]`). -/
theorem eq_zero_of_forall_coord_eq_zero [T2Space E] [L.NeBot] {x : E}
    (h : ∀ i, b.coord i x = 0) : x = 0 := by
  have hx := b.expansion x; simp only [h, zero_smul] at hx
  exact tendsto_nhds_unique hx (hasSum_zero (L := L))

/-- Two vectors with identical basis coordinates coincide in a Hausdorff space. -/
theorem eq_of_forall_coord_eq [T2Space E] [L.NeBot] {x y : E}
    (h : ∀ i, b.coord i x = b.coord i y) : x = y := by
  have hx := b.expansion x; simp_rw [h] at hx; exact tendsto_nhds_unique hx (b.expansion y)

/-- Uniqueness of expansion coefficients for any converging series `∑ a_i b_i = x`. -/
theorem coord_eq_of_hasSum {L' : SummationFilter ι} [L'.NeBot] [L'.LeAtTop]
    {a : ι → 𝕜} {x : E} (h : HasSum (fun i ↦ a i • b i) x L') (i : ι) :
    b.coord i x = a i := by
  classical
  have hmap : Tendsto (fun s : Finset ι ↦ ∑ j ∈ s, b.coord i (a j • b j)) L'.filter
      (𝓝 (b.coord i x)) :=
    (((b.coord i).continuous.tendsto x).comp h).congr fun s ↦ by
      simp only [Function.comp_apply, map_sum]
  have hsingle : HasSum (fun j ↦ b.coord i (a j • b j)) (a i) L' := by
    have heq : (fun j ↦ b.coord i (a j • b j)) = fun j ↦ if j = i then a i else 0 := by
      funext j; rw [map_smul, smul_eq_mul, b.ortho_eq_ite]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
    rw [heq]; exact (hasSum_ite_eq i (a i)).mono_left L'.le_atTop
  exact tendsto_nhds_unique hmap hsingle

/-- A `LocallyConvex.SchauderBasis` is *absolute* if `∑' i, ‖b.coord i x‖ * p (b i)` converges
for every continuous seminorm `p` on `E` and every `x : E`. -/
def IsAbsolute : Prop :=
  ∀ (p : Seminorm 𝕜 E), Continuous p → ∀ x : E, Summable (fun i ↦ ‖b.coord i x‖ * p (b i))

/-- Definitional equation for `LocallyConvex.SchauderBasis.IsAbsolute`. -/
theorem isAbsolute_def : b.IsAbsolute =
    (∀ (p : Seminorm 𝕜 E), Continuous p → ∀ x : E, Summable (fun i ↦ ‖b.coord i x‖ * p (b i))) :=
  rfl

/-- Characterization of `LocallyConvex.SchauderBasis.IsAbsolute`. -/
@[simp, grind =] theorem isAbsolute_iff : b.IsAbsolute ↔
    ∀ (p : Seminorm 𝕜 E), Continuous p → ∀ x : E, Summable (fun i ↦ ‖b.coord i x‖ * p (b i)) :=
  Iff.rfl

/-- For any generating seminorm family `WithSeminorms q`, a Schauder basis is absolute iff
`i ↦ ‖b.coord i x‖ * q k (b i)` is summable for every `k` and every `x : E`. -/
theorem isAbsolute_iff_withSeminorms {κ : Type*} {q : SeminormFamily 𝕜 E κ}
    (hq : WithSeminorms q) :
    b.IsAbsolute ↔ ∀ k : κ, ∀ x : E, Summable (fun i ↦ ‖b.coord i x‖ * q k (b i)) := by
  refine ⟨fun habs k x ↦ habs (q k) (hq.continuous_seminorm k) x, fun h p hp x ↦ ?_⟩
  obtain ⟨s, C, -, hbound⟩ := Seminorm.bound_sum_of_continuous hq p hp
  have hsum_fin : Summable (fun i ↦ (C : ℝ) * ∑ k ∈ s, (‖b.coord i x‖ * q k (b i))) :=
    (summable_sum fun k _ ↦ h k x).mul_left (C : ℝ)
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p _))
    (fun i ↦ ?_) hsum_fin
  have hpi : p (b i) ≤ (C : ℝ) * ∑ k ∈ s, q k (b i) := by
    have hsum_eval : (∑ k ∈ s, q k) (b i) = ∑ k ∈ s, q k (b i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat _ => simp [Finset.sum_insert hat]
    simpa [smul_apply, hsum_eval, NNReal.smul_def, smul_eq_mul] using hbound (b i)
  calc ‖b.coord i x‖ * p (b i) ≤ ‖b.coord i x‖ * ((C : ℝ) * ∑ k ∈ s, q k (b i)) :=
        mul_le_mul_of_nonneg_left hpi (norm_nonneg _)
    _ = (C : ℝ) * ∑ k ∈ s, ‖b.coord i x‖ * q k (b i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pushforward of a `LocallyConvex.SchauderBasis` along a continuous linear equivalence
`e : E ≃L[𝕜] F`. -/
def map {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (e : E ≃L[𝕜] F) :
    SchauderBasis ι 𝕜 F L where
  basis i := e (b i)
  coord i := (b.coord i).comp e.symm.toContinuousLinearMap
  ortho i j := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    exact b.ortho i j
  expansion y := by
    have ht : Tendsto (fun s : Finset ι ↦ e (∑ i ∈ s, b.coord i (e.symm y) • b i)) L.filter
        (𝓝 (e (e.symm y))) := (e.continuous.tendsto _).comp (b.expansion (e.symm y))
    rw [e.apply_symm_apply] at ht
    exact ht.congr fun s ↦ by
      simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- Evaluation of the mapped basis vectors. -/
@[simp] theorem map_apply {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) (i : ι) : b.map e i = e (b i) := rfl

/-- Evaluation of the mapped coordinate functionals. -/
@[simp] theorem map_coord_apply {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) (i : ι) (y : F) : (b.map e).coord i y = b.coord i (e.symm y) := rfl

/-- Compatibility of finite-set basis projections with `b.map e`. -/
theorem map_proj_apply {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    (e : E ≃L[𝕜] F) (A : Finset ι) (y : F) :
    (b.map e).proj A y = e (b.proj A (e.symm y)) := by simp [proj_apply, map_sum, map_smul]

/-- Absoluteness is invariant under pushforward by a continuous linear equivalence
`e : E ≃L[𝕜] F`. -/
theorem isAbsolute_map_iff {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (e : E ≃L[𝕜] F) : (b.map e).IsAbsolute ↔ b.IsAbsolute := by
  refine ⟨fun habs p hp x ↦ ?_, fun habs q hq y ↦ ?_⟩
  · simpa [map_coord_apply, map_apply, Seminorm.comp_apply] using
      habs (p.comp e.symm.toLinearMap) (hp.comp e.symm.continuous) (e x)
  · simpa [map_coord_apply, map_apply, Seminorm.comp_apply] using
      habs (q.comp e.toLinearMap) (hq.comp e.continuous) (e.symm y)

/-- Reindexing an unconditional Schauder basis along an equivalence `σ : ι' ≃ ι`. -/
def reindex {ι' : Type*} (b : UnconditionalSchauderBasis ι 𝕜 E) (σ : ι' ≃ ι) :
    UnconditionalSchauderBasis ι' 𝕜 E where
  basis i' := b (σ i')
  coord i' := b.coord (σ i')
  ortho i' j' := by
    classical
    have h := b.ortho_eq_ite (σ i') (σ j')
    rw [Pi.single_apply]
    by_cases hij : i' = j'
    · subst hij; simpa using h
    · have hne : σ i' ≠ σ j' := fun heq ↦ hij (σ.injective heq); simpa [hij, hne] using h
  expansion x := (σ.hasSum_iff (f := fun i ↦ b.coord i x • b i)).mpr (b.expansion x)

/-- Evaluation of a reindexed unconditional Schauder basis. -/
@[simp] theorem reindex_apply {ι' : Type*} (b : UnconditionalSchauderBasis ι 𝕜 E) (σ : ι' ≃ ι)
    (i' : ι') : b.reindex σ i' = b (σ i') := rfl

/-- Evaluation of the coordinate functionals of a reindexed unconditional Schauder basis. -/
@[simp] theorem reindex_coord_apply {ι' : Type*} (b : UnconditionalSchauderBasis ι 𝕜 E)
    (σ : ι' ≃ ι) (i' : ι') (x : E) : (b.reindex σ).coord i' x = b.coord (σ i') x := rfl

/-- Absoluteness is invariant under index reparametrization of an unconditional Schauder basis. -/
theorem isAbsolute_reindex_iff {ι' : Type*} (b : UnconditionalSchauderBasis ι 𝕜 E) (σ : ι' ≃ ι) :
    (b.reindex σ).IsAbsolute ↔ b.IsAbsolute := by
  simp only [isAbsolute_iff, reindex_coord_apply, reindex_apply]
  exact forall_congr' fun p ↦ imp_congr_right fun _ ↦ forall_congr' fun x ↦
    σ.summable_iff (f := fun i ↦ ‖b.coord i x‖ * p (b i))

end SchauderBasis

end SchauderBasisAPI

namespace SchauderBasis

section OfGeneral

variable {ι 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {L : SummationFilter ι}

/-- Conversion from Mathlib's normed `GeneralSchauderBasis` to `LocallyConvex.SchauderBasis`. -/
def ofGeneralSchauderBasis (b : GeneralSchauderBasis ι 𝕜 X L) : SchauderBasis ι 𝕜 X L where
  basis := b.basis
  coord := b.coord
  ortho i j := b.ortho i j
  expansion := b.expansion

/-- Basis vectors of `ofGeneralSchauderBasis`. -/
@[simp] theorem ofGeneralSchauderBasis_apply (b : GeneralSchauderBasis ι 𝕜 X L) (i : ι) :
    ofGeneralSchauderBasis b i = b i := rfl

/-- Coordinate functionals of `ofGeneralSchauderBasis`. -/
@[simp] theorem ofGeneralSchauderBasis_coord (b : GeneralSchauderBasis ι 𝕜 X L) (i : ι) :
    (ofGeneralSchauderBasis b).coord i = b.coord i := rfl

/-- Finite-set projections of `ofGeneralSchauderBasis`. -/
@[simp] theorem ofGeneralSchauderBasis_proj (b : GeneralSchauderBasis ι 𝕜 X L) (A : Finset ι) :
    (ofGeneralSchauderBasis b).proj A = b.proj A := by
  ext x
  simp [proj_apply]

end OfGeneral

end SchauderBasis

private lemma seminorm_sum_le {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (p : Seminorm 𝕜 E) (t : Finset ι) (f : ι → E) :
    p (∑ i ∈ t, f i) ≤ ∑ i ∈ t, p (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)

section AbsoluteUnconditional

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] [PolynormableSpace 𝕜 E]
  {L : SummationFilter ι} [L.NeBot] [L.LeAtTop]

/-- In a complete Hausdorff polynormable space, every absolute Schauder basis expansion converges
unconditionally to `x`. -/
theorem SchauderBasis.IsAbsolute.hasSum_unconditional {b : SchauderBasis ι 𝕜 E L}
    (habs : b.IsAbsolute) (x : E) : HasSum (fun i ↦ b.coord i x • b i) x := by
  have hsum : Summable (fun i ↦ b.coord i x • b i) := by
    rw [summable_iff_vanishing]; intro U hU
    obtain ⟨p, hp_cont, hball⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hU
    obtain ⟨s, hs⟩ := (summable_iff_vanishing.mp (habs p hp_cont x)) (Metric.ball (0 : ℝ) 1)
      (Metric.ball_mem_nhds 0 one_pos)
    refine ⟨s, fun t ht ↦ hball ?_⟩; rw [Seminorm.mem_ball_zero]
    have htri : p (∑ i ∈ t, b.coord i x • b i) ≤ ∑ i ∈ t, ‖b.coord i x‖ * p (b i) :=
      (seminorm_sum_le p t _).trans_eq (Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul p _ _)
    have hmem := hs t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (norm_nonneg _) (apply_nonneg p _))] at hmem
    exact htri.trans_lt hmem
  have hL : HasSum (fun i ↦ b.coord i x • b i) (∑' i, b.coord i x • b i) L :=
    hsum.hasSum.mono_left L.le_atTop
  have heq : (∑' i, b.coord i x • b i) = x := tendsto_nhds_unique hL (b.expansion x)
  have hhs := hsum.hasSum; rwa [heq] at hhs

/-- An absolute Schauder basis in a complete Hausdorff polynormable space is automatically an
unconditional Schauder basis. -/
def SchauderBasis.IsAbsolute.toUnconditionalSchauderBasis {b : SchauderBasis ι 𝕜 E L}
    (habs : b.IsAbsolute) : UnconditionalSchauderBasis ι 𝕜 E where
  basis := b.basis
  coord := b.coord
  ortho := b.ortho
  expansion := habs.hasSum_unconditional

end AbsoluteUnconditional

end LocallyConvex

/-! ### Finite-dimensional basic frames and trace formulas -/

section FiniteDimensionalFrames

/-- In a finite-dimensional `ℂ`-vector space `E`, the intrinsic trace `LinearMap.trace ℂ E T`
equals `∑ i, b.coord i (T (b i))` for every finite `ℂ`-basis `b : Module.Basis ι ℂ E`. -/
theorem LinearMap.trace_eq_sum_basis_coord {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [Fintype ι] (b : Module.Basis ι ℂ E) (T : E →ₗ[ℂ] E) :
    LinearMap.trace ℂ E T = ∑ i : ι, b.coord i (T (b i)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b T, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

/-- Canonical finite-dimensional coordinate frame on `E` via `Module.finBasis ℂ E`: the linear
equivalence `E ≃ₗ[ℂ] (Fin (Module.finrank ℂ E) → ℂ)` computes `LinearMap.trace ℂ E T` as both the
basis coordinate sum and the matrix trace `Matrix.trace (LinearMap.toMatrix b b T)`. -/
theorem LinearMap.trace_eq_finBasis_coord_and_matrix_trace {E : Type*} [AddCommGroup E]
    [Module ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) :
    let b := Module.finBasis ℂ E
    LinearMap.trace ℂ E T = ∑ i : Fin (Module.finrank ℂ E), b.equivFun (T (b i)) i ∧
      LinearMap.trace ℂ E T = Matrix.trace (LinearMap.toMatrix b b T) := by
  intro b; refine ⟨?_, LinearMap.trace_eq_matrix_trace ℂ b T⟩
  rw [LinearMap.trace_eq_sum_basis_coord b T]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Module.Basis.coord_apply, Module.Basis.equivFun_apply]

/-- Every finite basis `b : Module.Basis ι ℂ E` of a finite-dimensional normed `ℂ`-space yields a
`LocallyConvex.UnconditionalSchauderBasis` with coordinate functionals
`(b.coord i).toContinuousLinearMap`. -/
noncomputable def Module.Basis.toLocallyConvexUnconditionalSchauderBasis {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] (b : Module.Basis ι ℂ E) :
    LocallyConvex.UnconditionalSchauderBasis ι ℂ E :=
  have : FiniteDimensional ℂ E := Module.Finite.of_basis b
  { basis := b
    coord i := (b.coord i).toContinuousLinearMap
    ortho i j := by
      classical
      rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Pi.single_apply]
    expansion x := by
      have hsum : ∑ i : ι, (b.coord i).toContinuousLinearMap x • b i = x := by
        simp [Module.Basis.coord_apply]
      have hf := hasSum_fintype (fun i : ι ↦ (b.coord i).toContinuousLinearMap x • b i)
      rwa [hsum] at hf }

/-- Basis vectors of `b.toLocallyConvexUnconditionalSchauderBasis`. -/
@[simp] theorem Module.Basis.toLocallyConvexUnconditionalSchauderBasis_apply {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] (b : Module.Basis ι ℂ E) (i : ι) :
    b.toLocallyConvexUnconditionalSchauderBasis i = b i := rfl

/-- Coordinate functionals of `b.toLocallyConvexUnconditionalSchauderBasis`. -/
@[simp] theorem Module.Basis.toLocallyConvexUnconditionalSchauderBasis_coord {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] (b : Module.Basis ι ℂ E) (i : ι)
    (x : E) : b.toLocallyConvexUnconditionalSchauderBasis.coord i x = b.coord i x := rfl

/-- Every finite basis of a finite-dimensional normed `ℂ`-space is an absolute
`LocallyConvex.UnconditionalSchauderBasis`. -/
theorem Module.Basis.isAbsolute_toLocallyConvexUnconditionalSchauderBasis {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] (b : Module.Basis ι ℂ E) :
    b.toLocallyConvexUnconditionalSchauderBasis.IsAbsolute := fun _ _ _ ↦ Summable.of_finite

end FiniteDimensionalFrames

/-! ### Riesz bases as topological linear images of Hilbert bases -/

namespace InnerProductSpace

section RieszBasisCharacterization

variable {𝕜 H H' ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

private lemma dense_span_range_map_cle {v : ι → H} (T : H ≃L[𝕜] H')
    (hd : Dense (Submodule.span 𝕜 (Set.range v) : Set H)) :
    Dense (Submodule.span 𝕜 (Set.range fun i ↦ T (v i)) : Set H') := by
  have himg : T '' (Submodule.span 𝕜 (Set.range v) : Set H) =
      (Submodule.span 𝕜 (Set.range fun i ↦ T (v i)) : Set H') := by
    have hmap : Submodule.map T.toLinearMap (Submodule.span 𝕜 (Set.range v)) =
        Submodule.span 𝕜 (Set.range fun i ↦ T (v i)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap]; ext y; simp
  rw [← himg]
  exact T.surjective.denseRange.dense_image T.continuous hd

/-- Explicit Riesz basis bounds for the image of a `HilbertBasis` under a continuous linear
equivalence `T : H ≃L[𝕜] H'` on a nontrivial Hilbert space: `A = ‖T.symm‖⁻¹ ^ 2`, `B = ‖T‖ ^ 2`. -/
theorem IsRieszBasis.of_hilbertBasis_cle_bounds [Nontrivial H] (e : HilbertBasis ι 𝕜 H)
    (T : H ≃L[𝕜] H') :
    IsRieszBasis 𝕜 (fun i ↦ T (e i)) (‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2) (‖(T : H →L[𝕜] H')‖ ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hTinv_pos : 0 < ‖(T.symm : H' →L[𝕜] H)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hx₀ (by
      have h0' : (T.symm : H' →L[𝕜] H) (T x₀) = 0 := by simp [h0]
      simpa using h0')
  have hAB : ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 ≤ ‖(T : H →L[𝕜] H')‖ ^ 2 := by
    have hx_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have h1 : ‖x₀‖ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * (‖(T : H →L[𝕜] H')‖ * ‖x₀‖) :=
      calc ‖x₀‖ = ‖(T.symm : H' →L[𝕜] H) ((T : H →L[𝕜] H') x₀)‖ := by simp
        _ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖(T : H →L[𝕜] H') x₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * (‖(T : H →L[𝕜] H')‖ * ‖x₀‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    have hprod : 1 ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖(T : H →L[𝕜] H')‖ :=
      le_of_mul_le_mul_right (by simpa [mul_assoc] using h1) hx_pos
    exact pow_le_pow_left₀ (inv_nonneg.mpr hTinv_pos.le)
      ((inv_le_iff_one_le_mul₀' hTinv_pos).mpr hprod) 2
  refine isRieszBasis_iff.mpr ⟨isRieszSequence_iff_finset.mpr
    ⟨sq_pos_of_pos (inv_pos.mpr hTinv_pos), hAB, fun s c ↦ ?_⟩,
    dense_span_range_map_cle T (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span)⟩
  set x : H := ∑ i ∈ s, c i • e i
  have hTx : ∑ i ∈ s, c i • T (e i) = T x := by simp [x, map_sum, map_smul]
  have hx_sq : ‖x‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    simpa [x, LinearIsometry.toSpanSingleton_apply] using
      e.orthonormal.orthogonalFamily.norm_sum c s
  rw [hTx, ← hx_sq]
  refine ⟨?_, ?_⟩
  · have hinv : ‖x‖ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖T x‖ := by
      simpa using (T.symm : H' →L[𝕜] H).le_opNorm (T x)
    calc ‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2 * ‖x‖ ^ 2
        = (‖(T.symm : H' →L[𝕜] H)‖⁻¹ * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm
      _ ≤ ‖T x‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) ((inv_mul_le_iff₀ hTinv_pos).mpr hinv) 2
  · calc ‖T x‖ ^ 2 ≤ (‖(T : H →L[𝕜] H')‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((T : H →L[𝕜] H').le_opNorm x) 2
      _ = ‖(T : H →L[𝕜] H')‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2

/-- The image of a `HilbertBasis` under any continuous linear equivalence `T : H ≃L[𝕜] H'` is a
Riesz basis of `H'`. -/
theorem IsRieszBasis.of_hilbertBasis_cle (e : HilbertBasis ι 𝕜 H) (T : H ≃L[𝕜] H') :
    ∃ A B : ℝ, IsRieszBasis 𝕜 (fun i ↦ T (e i)) A B := by
  by_cases hH : Nontrivial H
  · exact ⟨‖(T.symm : H' →L[𝕜] H)‖⁻¹ ^ 2, ‖(T : H →L[𝕜] H')‖ ^ 2,
      IsRieszBasis.of_hilbertBasis_cle_bounds e T⟩
  · rw [not_nontrivial_iff_subsingleton] at hH
    have : Subsingleton H' := T.symm.injective.subsingleton
    refine ⟨1, 1, isRieszBasis_iff.mpr ⟨isRieszSequence_iff_finset.mpr
      ⟨zero_lt_one, le_rfl, fun s c ↦ ?_⟩, fun y ↦ ?_⟩⟩
    · have hempty : IsEmpty ι := ⟨fun i ↦ by
        have h1 : ‖e i‖ = 1 := e.orthonormal.1 i
        rw [Subsingleton.elim (e i) 0, norm_zero] at h1
        exact zero_ne_one h1⟩
      simp [Finset.eq_empty_of_isEmpty s]
    · rw [Subsingleton.elim y 0]; exact subset_closure (Submodule.zero_mem _)

/-- Synthesis continuous linear equivalence `ℓ²(ι, 𝕜) ≃L[𝕜] H` associated with an `(A, B)`-Riesz
basis `v` of a complete Hilbert space `H`, mapping `lp.single 2 i 1 ↦ v i` with inverse the
canonical dual frame analysis operator. -/
noncomputable def IsRieszBasis.synthesisCLE [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hb : IsRieszBasis 𝕜 v A B) : lp (fun _ : ι ↦ 𝕜) 2 ≃L[𝕜] H :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    hb.isHilbertFrame.isBesselFamily.synthesisCLM
    hb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM
    (ContinuousLinearMap.ext fun x ↦ hb.isHilbertFrame.synthesisCLM_dualFamily_analysisCLM x)
    hb.dualFamily_analysisCLM_comp_synthesisCLM

/-- On basis singletons, `hb.synthesisCLE (lp.single 2 i 1) = v i`. -/
@[simp] theorem IsRieszBasis.synthesisCLE_single_one [CompleteSpace H] [DecidableEq ι] {v : ι → H}
    {A B : ℝ} (hb : IsRieszBasis 𝕜 v A B) (i : ι) :
    hb.synthesisCLE (lp.single 2 i (1 : 𝕜)) = v i := by
  change hb.isHilbertFrame.isBesselFamily.synthesisCLM (lp.single 2 i (1 : 𝕜)) = v i; simp

/-- Pointwise evaluation of `hb.synthesisCLE.symm` via the canonical dual family. -/
@[simp] theorem IsRieszBasis.synthesisCLE_symm_apply [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hb : IsRieszBasis 𝕜 v A B) (x : H) (i : ι) :
    (hb.synthesisCLE.symm x : ι → 𝕜) i = ⟪hb.isHilbertFrame.dualFamily i, x⟫_𝕜 :=
  hb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM_apply x i

/-- Every `(A, B)`-Riesz basis of a complete Hilbert space `H` is an `UnconditionalSchauderBasis`
with coordinate functionals `x ↦ ⟪\tilde{v}_i, x⟫_𝕜` from the canonical dual family. -/
noncomputable def IsRieszBasis.toUnconditionalSchauderBasis [CompleteSpace H] {v : ι → H}
    {A B : ℝ} (hb : IsRieszBasis 𝕜 v A B) : UnconditionalSchauderBasis ι 𝕜 H where
  basis := v
  coord i := InnerProductSpace.toDual 𝕜 H (hb.isHilbertFrame.dualFamily i)
  ortho i j := by
    classical
    rw [InnerProductSpace.toDual_apply_apply, hb.dualFamily_inner_eq_ite i j, Pi.single_apply]
  expansion x := by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      hb.isHilbertFrame.hasSum_dualFamily_inner x

/-- Basis vectors of `hb.toUnconditionalSchauderBasis`. -/
@[simp] theorem IsRieszBasis.toUnconditionalSchauderBasis_apply [CompleteSpace H] {v : ι → H}
    {A B : ℝ} (hb : IsRieszBasis 𝕜 v A B) (i : ι) : hb.toUnconditionalSchauderBasis i = v i := rfl

/-- Coordinate functionals of `hb.toUnconditionalSchauderBasis`. -/
@[simp] theorem IsRieszBasis.toUnconditionalSchauderBasis_coord [CompleteSpace H] {v : ι → H}
    {A B : ℝ} (hb : IsRieszBasis 𝕜 v A B) (i : ι) (x : H) :
    hb.toUnconditionalSchauderBasis.coord i x = ⟪hb.isHilbertFrame.dualFamily i, x⟫_𝕜 :=
  InnerProductSpace.toDual_apply_apply

/-- **Characterization of Riesz bases**: in a complete Hilbert space `H`, a family `v : ι → H` is a
Riesz basis (for some bounds `0 < A ≤ B`) if and only if it is the image of some `HilbertBasis` of
`H` under a continuous linear automorphism `T : H ≃L[𝕜] H`. -/
theorem isRieszBasis_iff_exists_hilbertBasis_cle [CompleteSpace H] {v : ι → H} :
    (∃ A B : ℝ, IsRieszBasis 𝕜 v A B) ↔
      ∃ (b : HilbertBasis ι 𝕜 H) (T : H ≃L[𝕜] H), ∀ i : ι, T (b i) = v i := by
  constructor
  · rintro ⟨A, B, hb⟩
    classical
    have hf := hb.isHilbertFrame
    let Sinv : H →L[𝕜] H := (hf.frameEquiv.symm : H →L[𝕜] H)
    let Ttilde : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
      hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM
    let R : H →L[𝕜] H := Ttilde.modulus
    have hR_sq : R.comp R = Sinv := by
      calc R.comp R = Ttilde.adjoint.comp Ttilde := Ttilde.modulus_comp_modulus
        _ = hf.isHilbertFrame_dualFamily.isBesselFamily.frameCLM := by
            rw [IsBesselFamily.frameCLM_def, IsBesselFamily.synthesisCLM_def]
        _ = Sinv := hf.frameCLM_dualFamily
    have hR_bij : Function.Bijective R := by
      have hSinv_bij : Function.Bijective Sinv := hf.frameEquiv.symm.bijective
      refine ⟨fun x y hxy ↦ hSinv_bij.1 ?_, fun y ↦ ?_⟩
      · calc Sinv x = R (R x) := by rw [← hR_sq]; rfl
          _ = R (R y) := by rw [hxy]
          _ = Sinv y := by rw [← hR_sq]; rfl
      · obtain ⟨z, hz⟩ := hSinv_bij.2 y
        exact ⟨R z, by simpa [← hR_sq] using hz⟩
    let eR : H ≃L[𝕜] H := ContinuousLinearEquiv.ofBijective R
      (LinearMap.ker_eq_bot.mpr hR_bij.1) (LinearMap.range_eq_top.mpr hR_bij.2)
    let w : ι → H := fun i ↦ R (v i)
    have hw_ortho : Orthonormal 𝕜 w := by
      rw [orthonormal_iff_ite]; intro i j
      calc ⟪w i, w j⟫_𝕜 = ⟪R (v i), R (v j)⟫_𝕜 := rfl
        _ = ⟪R (R (v i)), v j⟫_𝕜 :=
            (Ttilde.isSelfAdjoint_modulus.isSymmetric (R (v i)) (v j)).symm
        _ = ⟪Sinv (v i), v j⟫_𝕜 := by rw [← ContinuousLinearMap.comp_apply, hR_sq]
        _ = ⟪hf.dualFamily i, v j⟫_𝕜 := by rw [hf.dualFamily_apply]; rfl
        _ = if i = j then 1 else 0 := hb.dualFamily_inner_eq_ite i j
    have hw_dense : ⊤ ≤ (Submodule.span 𝕜 (Set.range w)).topologicalClosure :=
      (Submodule.dense_iff_topologicalClosure_eq_top.mp
        (dense_span_range_map_cle eR (isRieszBasis_iff.mp hb).2)).ge
    let b : HilbertBasis ι 𝕜 H := HilbertBasis.mk hw_ortho hw_dense
    refine ⟨b, eR.symm, fun i ↦ ?_⟩
    have hbi : b i = eR (v i) := by
      rw [show b i = w i from congrFun (HilbertBasis.coe_mk hw_ortho hw_dense) i]; rfl
    rw [hbi, eR.symm_apply_apply]
  · rintro ⟨b, T, hT⟩
    rw [show v = fun i ↦ T (b i) from funext fun i ↦ (hT i).symm]
    exact IsRieszBasis.of_hilbertBasis_cle b T

end RieszBasisCharacterization

end InnerProductSpace

/-! ### Markushevich bases and dense-range continuous injective images -/

namespace LocallyConvex

section MarkushevichBasis

variable {ι 𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- A biorthogonal system `(x, f)` in a topological vector space `E` over `𝕜` is a
*Markushevich basis* (or M-basis) if `f_i(x_j) = δ_{ij}`, the linear span of `range x` is dense in
`E`, and the coordinate functionals `f_i` separate points of `E` (totality). -/
def IsMarkushevichBasis (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  (∀ i j : ι, f i (x j) = @Pi.single ι (fun _ ↦ 𝕜) _ (Classical.decEq ι) j (1 : 𝕜) i) ∧
    Dense (Submodule.span 𝕜 (Set.range x) : Set E) ∧
    ∀ v : E, (∀ i : ι, f i v = 0) → v = 0

/-- Definitional equation for `LocallyConvex.IsMarkushevichBasis`. -/
theorem isMarkushevichBasis_def (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    IsMarkushevichBasis x f =
      ((∀ i j : ι, f i (x j) = @Pi.single ι (fun _ ↦ 𝕜) _ (Classical.decEq ι) j (1 : 𝕜) i) ∧
        Dense (Submodule.span 𝕜 (Set.range x) : Set E) ∧
        ∀ v : E, (∀ i : ι, f i v = 0) → v = 0) := rfl

/-- Characterization of `LocallyConvex.IsMarkushevichBasis`. -/
@[simp, grind =] theorem isMarkushevichBasis_iff {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsMarkushevichBasis x f ↔
      (∀ i j : ι, f i (x j) = @Pi.single ι (fun _ ↦ 𝕜) _ (Classical.decEq ι) j (1 : 𝕜) i) ∧
        Dense (Submodule.span 𝕜 (Set.range x) : Set E) ∧
        ∀ v : E, (∀ i : ι, f i v = 0) → v = 0 := Iff.rfl

/-- Every `LocallyConvex.SchauderBasis` in a Hausdorff space (with `[L.NeBot]`) is a
`LocallyConvex.IsMarkushevichBasis`. -/
theorem SchauderBasis.isMarkushevichBasis [T2Space E] {L : SummationFilter ι}
    [L.NeBot] (b : SchauderBasis ι 𝕜 E L) :
    IsMarkushevichBasis (b : ι → E) b.coord :=
  ⟨b.ortho, b.dense_span, fun _ h ↦ b.eq_zero_of_forall_coord_eq_zero h⟩

/-- Pushforward of a Markushevich basis along a continuous linear map `J : E →L[𝕜] F` with dense
range, assuming the dual functionals extend continuously and separate points of `F`. -/
theorem IsMarkushevichBasis.pushforward_of_denseRange {F : Type*} [AddCommGroup F] [Module 𝕜 F]
    [TopologicalSpace F] {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (hM : IsMarkushevichBasis x f) {J : E →L[𝕜] F} (hJ : DenseRange J)
    {g : ι → StrongDual 𝕜 F} (hext : ∀ i : ι, (g i).comp J = f i)
    (hsep : ∀ w : F, (∀ i : ι, g i w = 0) → w = 0) :
    IsMarkushevichBasis (J ∘ x) g := by
  refine ⟨fun i j ↦ ?_, ?_, hsep⟩
  · calc g i ((J ∘ x) j) = ((g i).comp J) (x j) := rfl
      _ = f i (x j) := by rw [hext i]
      _ = _ := hM.1 i j
  · refine (hJ.dense_image J.continuous hM.2.1).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    have hmem : J v ∈ Submodule.map J.toLinearMap (Submodule.span 𝕜 (Set.range x)) := ⟨v, hv, rfl⟩
    rwa [Submodule.map_span, ← Set.range_comp] at hmem

end MarkushevichBasis

/-! ### Counterexample: injective dense-range image of an orthonormal basis failing minimality -/

section Counterexample

private abbrev l2Nat : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma summable_pow_neg_two_sq :
    Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ 2) := by
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ 2 = (4⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ k := fun k ↦ by
    have hk : -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hk, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, pow_succ',
      mul_inv, inv_pow]
    norm_num
  simp_rw [hterm]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma counterexample_term_bound (x : l2Nat) (k : ℕ) :
    ‖(((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) * (x 0 + x (k + 1))‖ ^ 2 ≤
      ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ 2 * (4 * ‖x‖ ^ 2) := by
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (-(k + 1 : ℤ)) := by positivity
  have hsum_le : ‖x 0 + x (k + 1)‖ ≤ 2 * ‖x‖ := (norm_add_le _ _).trans (by
    linarith [lp.norm_apply_le_norm (by norm_num) x 0,
      lp.norm_apply_le_norm (by norm_num) x (k + 1)])
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_nonneg, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc ‖x 0 + x (k + 1)‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    _ = 4 * ‖x‖ ^ 2 := by ring

private lemma memℓp_counterexample (x : l2Nat) :
    Memℓp (fun k : ℕ ↦ (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) * (x 0 + x (k + 1))) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_; rw [h2]; simp_rw [Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (counterexample_term_bound x)
    (summable_pow_neg_two_sq.mul_right _)

private noncomputable def counterexampleOp : l2Nat →L[ℂ] l2Nat :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun k ↦ (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) * (x 0 + x (k + 1)),
        memℓp_counterexample x⟩
      map_add' x y := by ext k; simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk]; ring
      map_smul' c x := by
        ext k
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, lp.coe_mk]
        ring }
    (2 * √(∑' k : ℕ, ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ 2))
    fun x ↦ by
      have hC : 0 ≤ 2 * √(∑' k : ℕ, ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ 2) := by positivity
      refine lp.norm_le_of_tsum_le (by norm_num) (mul_nonneg hC (norm_nonneg x)) ?_
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      rw [h2]; simp_rw [Real.rpow_two]
      have htsum_nonneg : 0 ≤ ∑' k : ℕ, ((2 : ℝ) ^ (-(k + 1 : ℤ))) ^ 2 :=
        tsum_nonneg fun _ ↦ sq_nonneg _
      have hsum_lhs : Summable (fun k : ℕ ↦
          ‖(((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) * (x 0 + x (k + 1))‖ ^ 2) :=
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (counterexample_term_bound x)
          (summable_pow_neg_two_sq.mul_right _)
      have htsum_le := hsum_lhs.tsum_le_tsum (counterexample_term_bound x)
        (summable_pow_neg_two_sq.mul_right _)
      rw [tsum_mul_right] at htsum_le
      refine htsum_le.trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt htsum_nonneg]; ring

private lemma counterexampleOp_apply (x : l2Nat) (k : ℕ) :
    counterexampleOp x k = (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) * (x 0 + x (k + 1)) := rfl

private lemma counterexampleOp_injective : Function.Injective counterexampleOp := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hcoord : ∀ k : ℕ, x (k + 1) = -x 0 := fun k ↦ by
    have hk : counterexampleOp x k = 0 := by rw [hx]; rfl
    rw [counterexampleOp_apply] at hk
    have hpow_ne : (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (zpow_ne_zero (-(k + 1 : ℤ)) (by norm_num : (2 : ℝ) ≠ 0))
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hk).resolve_left hpow_ne)
  have hx0 : x 0 = 0 := by
    by_contra h0
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
    have htend : Tendsto (fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    have hconst : (fun n : ℕ ↦ ‖x (n + 1)‖ ^ 2) = fun _ ↦ ‖x 0‖ ^ 2 :=
      funext fun n ↦ by rw [hcoord n, norm_neg]
    rw [hconst] at htend
    exact h0 (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (tendsto_nhds_unique tendsto_const_nhds htend)))
  ext n; cases n with
  | zero => exact hx0
  | succ k => rw [hcoord k, hx0, neg_zero]; rfl

private lemma counterexampleOp_denseRange : DenseRange counterexampleOp := by
  have hsingle_mem : ∀ k : ℕ, lp.single 2 k (1 : ℂ) ∈ Set.range counterexampleOp := fun k ↦ by
    refine ⟨(((2 : ℝ) ^ (k + 1 : ℕ) : ℝ) : ℂ) • lp.single 2 (k + 1) (1 : ℂ), ?_⟩
    ext m; rw [counterexampleOp_apply]
    have hne0 : (0 : ℕ) ≠ k + 1 := (Nat.succ_ne_zero k).symm
    simp only [FunLike.coe_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, hne0, ↓reduceIte,
      smul_eq_mul, mul_zero, zero_add]
    by_cases hmk : m = k
    · subst hmk; simp only [↓reduceIte, mul_one]
      have hreal : (2 : ℝ) ^ (-(m + 1 : ℤ)) * (2 : ℝ) ^ (m + 1 : ℕ) = 1 := by
        rw [show -(m + 1 : ℤ) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
      exact_mod_cast hreal
    · simp [hmk]
  intro y
  have hsum : HasSum (fun k : ℕ ↦ y k • lp.single 2 k (1 : ℂ)) y :=
    (lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) y).congr_fun fun k ↦ by
      ext m; simp [lp.single_apply, Pi.single_apply]
  refine mem_closure_of_tendsto hsum (Eventually.of_forall fun _ ↦ ?_)
  exact Submodule.sum_mem (LinearMap.range counterexampleOp.toLinearMap) fun k _ ↦
    Submodule.smul_mem _ _ (let ⟨u, hu⟩ := hsingle_mem k; ⟨u, hu⟩)

/-- **Sharpness counterexample for dense-range pushforwards of bases**: on `H := ℓ²(ℕ, ℂ)` with
canonical orthonormal basis `e n = lp.single 2 n 1`, there exists an injective continuous linear
operator `J : H →L[ℂ] H` with dense range such that `J (e 0)` lies in the closed linear span of
`{J (e n) | n ≠ 0}`; in particular, `J ∘ e` admits no biorthogonal family of continuous linear
functionals and is not a `LocallyConvex.IsMarkushevichBasis`. -/
theorem exists_injective_denseRange_not_isMarkushevichBasis :
    ∃ J : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      Function.Injective J ∧
      DenseRange J ∧
      J (lp.single 2 0 (1 : ℂ)) ∈
        (Submodule.span ℂ
          ((J ∘ fun n ↦ lp.single 2 n (1 : ℂ)) '' {n : ℕ | n ≠ 0})).topologicalClosure ∧
      ¬ ∃ g : ℕ → StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
        IsMarkushevichBasis (J ∘ fun n ↦ lp.single 2 n (1 : ℂ)) g := by
  let e : ℕ → l2Nat := fun n ↦ lp.single 2 n (1 : ℂ)
  have hJe_succ : ∀ k : ℕ, counterexampleOp (e (k + 1)) =
      (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) • lp.single 2 k (1 : ℂ) := fun k ↦ by
    ext m; rw [counterexampleOp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp only [e, lp.single_apply, Pi.single_apply]
    have h0 : (0 : ℕ) ≠ k + 1 := (Nat.succ_ne_zero k).symm
    simp only [h0, ↓reduceIte, zero_add]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk]
  have hJe0_eq : ∀ k : ℕ,
      counterexampleOp (e 0) k = (((2 : ℝ) ^ (-(k + 1 : ℤ)) : ℝ) : ℂ) := fun k ↦ by
    rw [counterexampleOp_apply]; simp [e, lp.single_apply]
  have hhasSum : HasSum (fun k : ℕ ↦ counterexampleOp (e (k + 1))) (counterexampleOp (e 0)) :=
    (lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num)
      (counterexampleOp (e 0))).congr_fun fun k ↦ by
        rw [hJe_succ k]; ext m; simp [lp.single_apply, Pi.single_apply, hJe0_eq k]
  have hmem_cl : counterexampleOp (e 0) ∈
      (Submodule.span ℂ ((counterexampleOp ∘ e) '' {n : ℕ | n ≠ 0})).topologicalClosure :=
    mem_closure_of_tendsto hhasSum (Eventually.of_forall fun _ ↦
      Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k + 1, Nat.succ_ne_zero k, rfl⟩)
  refine ⟨counterexampleOp, counterexampleOp_injective, counterexampleOp_denseRange, hmem_cl, ?_⟩
  rintro ⟨g, hg⟩
  have hzero_on_cl : ∀ w ∈
      (Submodule.span ℂ ((counterexampleOp ∘ e) '' {n : ℕ | n ≠ 0})).topologicalClosure,
      g 0 w = 0 := by
    have hclosed : IsClosed {w : l2Nat | g 0 w = 0} :=
      isClosed_eq (g 0).continuous continuous_const
    have hsub : (Submodule.span ℂ ((counterexampleOp ∘ e) '' {n : ℕ | n ≠ 0}) : Set l2Nat) ⊆
        {w : l2Nat | g 0 w = 0} := fun w hw ↦
      Submodule.span_induction
        (fun _ ⟨n, hn, hEq⟩ ↦ by
          subst hEq
          have h0n := hg.1 0 n
          rw [@Pi.single_eq_of_ne ℕ (fun _ ↦ ℂ) _ (Classical.decEq ℕ) n 0 (Ne.symm hn) (1 : ℂ)]
            at h0n
          exact h0n)
        (by simp)
        (fun a b _ _ ha hb ↦ by
          change g 0 a = 0 at ha; change g 0 b = 0 at hb
          change g 0 (a + b) = 0; rw [map_add, ha, hb, add_zero])
        (fun c a _ ha ↦ by
          change g 0 a = 0 at ha
          change g 0 (c • a) = 0; rw [map_smul, ha, smul_zero]) hw
    exact fun w hw ↦ closure_minimal hsub hclosed hw
  have h00 := hg.1 0 0
  rw [@Pi.single_eq_same ℕ (fun _ ↦ ℂ) _ (Classical.decEq ℕ) 0 (1 : ℂ)] at h00
  exact zero_ne_one ((hzero_on_cl _ hmem_cl).symm.trans h00)

end Counterexample

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Finite-dimensional non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: the standard orthonormal
basis yields an absolute unconditional `LocallyConvex.SchauderBasis`, and the trace of the
diagonal operator `diag(2, 3)` equals `5` via `LinearMap.trace_eq_sum_basis_coord`. -/
theorem exists_finiteDimensional_frame_trace_witness :
    ∃ (b : UnconditionalSchauderBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
      (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      b.IsAbsolute ∧ LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2)) T = 5 := by
  let b0 : Module.Basis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    b0.constr ℂ ![((2 : ℂ) • b0 0), ((3 : ℂ) • b0 1)]
  refine ⟨b0.toLocallyConvexUnconditionalSchauderBasis, T,
    b0.isAbsolute_toLocallyConvexUnconditionalSchauderBasis, ?_⟩
  rw [LinearMap.trace_eq_sum_basis_coord b0 T, Fin.sum_univ_two]
  have hT0 : T (b0 0) = (2 : ℂ) • b0 0 := by simp [T]
  have hT1 : T (b0 1) = (3 : ℂ) • b0 1 := by simp [T]
  rw [hT0, hT1, map_smul, map_smul, Module.Basis.coord_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Module.Basis.repr_self]; norm_num

end Witnesses

end LocallyConvex

namespace InnerProductSpace

/-- Concrete non-orthonormal `(1, 4)`-Riesz basis witness on `ℓ²(ℕ, ℂ)` obtained by rescaling the
`0`-th canonical basis vector by `2`: `v n = (if n = 0 then 2 else 1) • lp.single 2 n 1`. -/
theorem exists_nonOrthonormal_rieszBasis_l2Nat :
    ∃ v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2, IsRieszBasis ℂ v 1 4 ∧ ¬ Orthonormal ℂ v := by
  let v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ (if n = 0 then (2 : ℂ) else 1) • lp.single 2 n 1
  have hbasis_dense :
      Dense (Submodule.span ℂ (Set.range v) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := fun y ↦ by
    have hsum : HasSum (fun n : ℕ ↦ (if n = 0 then (2 : ℂ)⁻¹ * y 0 else y n) • v n) y :=
      (lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) y).congr_fun fun n ↦ by
        by_cases hn : n = 0
        · subst hn; ext m
          simp only [v, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
            Pi.single_apply]
          split_ifs <;> [ring; simp]
        · ext m; simp [v, hn, lp.single_apply, Pi.single_apply]
    exact mem_closure_of_tendsto hsum (Eventually.of_forall fun _ ↦
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
  refine ⟨v, isRieszBasis_iff.mpr ⟨isRieszSequence_iff_finset.mpr
    ⟨zero_lt_one, by norm_num, fun s c ↦ ?_⟩, hbasis_dense⟩, fun ho ↦ ?_⟩
  · have hsum_eq : ∑ n ∈ s, c n • v n =
        ∑ n ∈ s, lp.single 2 n (c n * (if n = 0 then (2 : ℂ) else 1)) :=
      Finset.sum_congr rfl fun n _ ↦ by
        ext m
        simp only [v, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
          Pi.single_apply]
        split_ifs <;> ring
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hnorm_sq : ‖∑ n ∈ s, c n • v n‖ ^ 2 =
        ∑ n ∈ s, ‖c n * (if n = 0 then (2 : ℂ) else 1)‖ ^ 2 := by
      rw [hsum_eq]
      have hn := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by rw [h2]; positivity)
        (fun n ↦ c n * (if n = 0 then (2 : ℂ) else 1)) s
      rw [h2] at hn; simpa [Real.rpow_two] using hn
    rw [hnorm_sq, one_mul, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun n _ ↦ ?_, Finset.sum_le_sum fun n _ ↦ ?_⟩
    · rw [norm_mul, mul_pow]; split_ifs
      · rw [show ‖(2 : ℂ)‖ ^ 2 = 4 by norm_num]; nlinarith [sq_nonneg ‖c n‖]
      · simp
    · rw [norm_mul, mul_pow]; split_ifs
      · rw [show ‖(2 : ℂ)‖ ^ 2 = 4 by norm_num]; ring_nf; exact le_rfl
      · simp only [norm_one, one_pow, mul_one]; nlinarith [sq_nonneg ‖c n‖]
  · have h0 := ho.1 0
    have hnorm0 : ‖v 0‖ = 2 := by simp [v, norm_smul, lp.norm_single]
    linarith

end InnerProductSpace
