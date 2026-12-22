module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

import PaperLib.Order.Filter.BoundedUltralimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Joint Approximate Point Spectrum and Commuting Operator Tuples

Theory of commuting families of bounded linear operators on Hilbert and normed spaces: tuple
operations (scalar shifts, Hilbert adjoints, invariant-subspace restrictions), the joint kernel,
the joint point spectrum, and the joint approximate point spectrum, culminating in three classical
existence theorems under standard Lean axioms:

1. **Common unit eigenvector in finite dimensions** (Chō–Takaguchi / simultaneous
   triangularization): every finite commuting family of operators on a nontrivial
   finite-dimensional complex inner product space admits a common unit eigenvector.
2. **Bunce's theorem** (J. W. Bunce, *Proc. Amer. Math. Soc.* **29** (1971), 499–505,
   Proposition 2), proved via Berberian's ultrapower Hilbert space construction
   (S. K. Berberian, *Proc. Amer. Math. Soc.* **13** (1962), 111–114): every finite commuting
   tuple of bounded linear operators on a nontrivial complex Hilbert space has nonempty compact
   joint approximate point spectrum.
3. **Simultaneous orthonormal eigenbasis for commuting compact self-adjoint operators**
   (R. Whitley, *Amer. Math. Monthly* **82** (1975), 922–923; T. Bhattacharyya, 1996): every
   finite commuting family of compact self-adjoint operators on a complex Hilbert space admits a
   Hilbert basis of simultaneous eigenvectors with real eigenvalues.

## Main declarations

* `ContinuousLinearMap.IsCommutingTuple`, `ContinuousLinearMap.tupleShift`,
  `ContinuousLinearMap.tupleAdjoint`, `ContinuousLinearMap.tupleRestrict`: commuting operator
  tuples and their shift, adjoint, and restriction operations.
* `ContinuousLinearMap.jointKer`, `ContinuousLinearMap.jointPointSpectrum`,
  `ContinuousLinearMap.jointApproxPointSpectrum`: joint kernel, joint point spectrum, and joint
  approximate point spectrum, together with coordinate-convergence, uniform-lower-bound,
  positive-sum spectrum, coordinate-projection, and compactness characterizations.
* `ContinuousLinearMap.exists_common_unit_eigenvector_of_finiteDimensional`,
  `ContinuousLinearMap.nonempty_jointPointSpectrum_of_finiteDimensional`: common unit eigenvector
  in finite dimensions.
* `ContinuousLinearMap.nonempty_jointApproxPointSpectrum`: Bunce's theorem.
* `ContinuousLinearMap.exists_hilbertBasis_common_eigenvectors_of_isCompactOperator_isSelfAdjoint`:
  simultaneous Hilbert eigenbasis with real eigenvalues for commuting compact self-adjoint tuples.
* `ContinuousLinearMap.commutingSelfAdjointPair`, `ContinuousLinearMap.pauliNoncommutingPair`:
  `Fin 2` non-vacuity and commutativity-sharpness witnesses on `WithLp 2 (ℂ × ℂ)`.

## References

* Sameer Chavan, Md. Ramiz Reza, Shanola S. Sequeira, *Sum of self-commutators of commuting
  operators*, arXiv:2609.19287 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### Section 1: Operator Tuple Operations and Commutativity -/

section CommutingTuple

variable {𝕜 H ι : Type*} [Semiring 𝕜] [TopologicalSpace H] [AddCommMonoid H] [Module 𝕜 H]

/-- A family `T : ι → H →L[𝕜] H` of continuous linear operators is pairwise commuting if every
pair of coordinate operators commutes under composition. -/
def IsCommutingTuple (T : ι → H →L[𝕜] H) : Prop :=
  ∀ i j, Commute (T i) (T j)

theorem isCommutingTuple_def (T : ι → H →L[𝕜] H) :
    IsCommutingTuple T = ∀ i j, Commute (T i) (T j) := by rfl

@[simp, grind =]
theorem isCommutingTuple_iff (T : ι → H →L[𝕜] H) :
    IsCommutingTuple T ↔ ∀ i j, Commute (T i) (T j) := by rfl

theorem IsCommutingTuple.apply {T : ι → H →L[𝕜] H} (hT : IsCommutingTuple T) (i j : ι) :
    Commute (T i) (T j) := hT i j

theorem IsCommutingTuple.mul_eq {T : ι → H →L[𝕜] H} (hT : IsCommutingTuple T) (i j : ι) :
    T i * T j = T j * T i := (hT i j).eq

theorem IsCommutingTuple.comp_eq {T : ι → H →L[𝕜] H} (hT : IsCommutingTuple T) (i j : ι) :
    (T i).comp (T j) = (T j).comp (T i) := (hT i j).eq

theorem IsCommutingTuple.apply_apply {T : ι → H →L[𝕜] H} (hT : IsCommutingTuple T) (i j : ι)
    (x : H) : T i (T j x) = T j (T i x) :=
  DFunLike.congr_fun (hT.comp_eq i j) x

/-- Reindexing a commuting operator tuple along any map preserves pairwise commutativity. -/
theorem IsCommutingTuple.reindex {ι' : Type*} {T : ι → H →L[𝕜] H} (hT : IsCommutingTuple T)
    (f : ι' → ι) : IsCommutingTuple (fun k ↦ T (f k)) :=
  fun i j ↦ hT (f i) (f j)

/-- Restricting a tuple of continuous linear operators to a common invariant submodule. -/
def tupleRestrict {M : Submodule 𝕜 H} {T : ι → H →L[𝕜] H}
    (hM : ∀ i, ∀ x ∈ M, T i x ∈ M) : ι → M →L[𝕜] M :=
  fun i ↦ (T i).restrict (hM i)

theorem tupleRestrict_def {M : Submodule 𝕜 H} {T : ι → H →L[𝕜] H}
    (hM : ∀ i, ∀ x ∈ M, T i x ∈ M) :
    tupleRestrict hM = fun i ↦ (T i).restrict (hM i) := by rfl

@[simp, grind =]
theorem tupleRestrict_apply {M : Submodule 𝕜 H} {T : ι → H →L[𝕜] H}
    (hM : ∀ i, ∀ x ∈ M, T i x ∈ M) (i : ι) :
    tupleRestrict hM i = (T i).restrict (hM i) := by rfl

/-- Evaluating `tupleRestrict` in the ambient module agrees with the original tuple coordinate. -/
theorem coe_tupleRestrict_apply {M : Submodule 𝕜 H} {T : ι → H →L[𝕜] H}
    (hM : ∀ i, ∀ x ∈ M, T i x ∈ M) (i : ι) (x : M) :
    ((tupleRestrict hM i x : M) : H) = T i x := by rfl

/-- Restricting a commuting operator tuple to a common invariant submodule yields a commuting
tuple. -/
theorem isCommutingTuple_tupleRestrict {M : Submodule 𝕜 H} {T : ι → H →L[𝕜] H}
    (hM : ∀ i, ∀ x ∈ M, T i x ∈ M) (hT : IsCommutingTuple T) :
    IsCommutingTuple (tupleRestrict hM) := by
  intro i j
  rw [Commute, SemiconjBy]
  ext x
  exact hT.apply_apply i j x

end CommutingTuple

section TupleShift

variable {𝕜 H ι : Type*} [CommRing 𝕜] [TopologicalSpace H] [AddCommGroup H] [Module 𝕜 H]
  [IsTopologicalAddGroup H] [ContinuousConstSMul 𝕜 H]

/-- Coordinatewise scalar shift `i ↦ T i - μ i • 1` of an operator tuple `T` by `μ : ι → 𝕜`. -/
def tupleShift (T : ι → H →L[𝕜] H) (μ : ι → 𝕜) : ι → H →L[𝕜] H :=
  fun i ↦ T i - μ i • 1

theorem tupleShift_def (T : ι → H →L[𝕜] H) (μ : ι → 𝕜) :
    tupleShift T μ = fun i ↦ T i - μ i • 1 := by rfl

@[simp, grind =]
theorem tupleShift_apply (T : ι → H →L[𝕜] H) (μ : ι → 𝕜) (i : ι) :
    tupleShift T μ i = T i - μ i • 1 := by rfl

@[simp]
theorem tupleShift_zero (T : ι → H →L[𝕜] H) : tupleShift T 0 = T := by
  ext i x; simp [tupleShift]

theorem tupleShift_tupleShift (T : ι → H →L[𝕜] H) (μ ν : ι → 𝕜) :
    tupleShift (tupleShift T μ) ν = tupleShift T (μ + ν) := by
  ext i x; simp [tupleShift, add_smul, sub_sub]

/-- Shifting a commuting operator tuple by scalars preserves pairwise commutativity. -/
theorem isCommutingTuple_tupleShift {T : ι → H →L[𝕜] H} (hT : IsCommutingTuple T) (μ : ι → 𝕜) :
    IsCommutingTuple (tupleShift T μ) := by
  intro i j
  simp only [tupleShift_apply]
  exact ((hT i j).sub_right ((Commute.one_right (T i)).smul_right (μ j))).sub_left
    (((Commute.one_left (T j)).smul_left (μ i)).sub_right
      (((Commute.one_left (1 : H →L[𝕜] H)).smul_left (μ i)).smul_right (μ j)))

theorem isCommutingTuple_tupleShift_iff (T : ι → H →L[𝕜] H) (μ : ι → 𝕜) :
    IsCommutingTuple (tupleShift T μ) ↔ IsCommutingTuple T := by
  refine ⟨fun h ↦ ?_, fun h ↦ isCommutingTuple_tupleShift h μ⟩
  have h' := isCommutingTuple_tupleShift h (-μ)
  rwa [tupleShift_tupleShift, add_neg_cancel, tupleShift_zero] at h'

end TupleShift

section TupleAdjoint

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Coordinatewise Hilbert space adjoint `i ↦ (T i).adjoint` of an operator tuple `T`. -/
noncomputable def tupleAdjoint (T : ι → H →L[𝕜] H) : ι → H →L[𝕜] H :=
  fun i ↦ (T i).adjoint

theorem tupleAdjoint_def (T : ι → H →L[𝕜] H) :
    tupleAdjoint T = fun i ↦ (T i).adjoint := by rfl

@[simp, grind =]
theorem tupleAdjoint_apply (T : ι → H →L[𝕜] H) (i : ι) :
    tupleAdjoint T i = (T i).adjoint := by rfl

@[simp]
theorem tupleAdjoint_tupleAdjoint (T : ι → H →L[𝕜] H) :
    tupleAdjoint (tupleAdjoint T) = T := by
  ext i x; simp [tupleAdjoint]

theorem tupleAdjoint_tupleShift (T : ι → H →L[𝕜] H) (μ : ι → 𝕜) :
    tupleAdjoint (tupleShift T μ) = tupleShift (tupleAdjoint T) (star μ) := by
  ext i x
  simp [tupleAdjoint, tupleShift, map_sub, map_smulₛₗ, one_def, adjoint_id]

/-- Taking coordinatewise Hilbert adjoints preserves pairwise commutativity. -/
theorem isCommutingTuple_tupleAdjoint {T : ι → H →L[𝕜] H} (hT : IsCommutingTuple T) :
    IsCommutingTuple (tupleAdjoint T) := by
  intro i j
  rw [Commute, SemiconjBy, tupleAdjoint_apply, tupleAdjoint_apply, ← star_eq_adjoint,
    ← star_eq_adjoint, ← star_mul, (hT j i).eq, star_mul]

theorem isCommutingTuple_tupleAdjoint_iff (T : ι → H →L[𝕜] H) :
    IsCommutingTuple (tupleAdjoint T) ↔ IsCommutingTuple T :=
  ⟨fun h ↦ tupleAdjoint_tupleAdjoint T ▸ isCommutingTuple_tupleAdjoint h,
    isCommutingTuple_tupleAdjoint⟩

end TupleAdjoint

/-! ### Section 2: Joint Kernel, Joint Point Spectrum, and Joint Approximate Point Spectrum -/

section JointKer

variable {𝕜 H ι : Type*} [Semiring 𝕜] [TopologicalSpace H] [AddCommMonoid H] [Module 𝕜 H]

/-- The joint kernel `⋂ i, ker (T i)` of a family of continuous linear operators, bundled as a
submodule of `H`. -/
def jointKer (T : ι → H →L[𝕜] H) : Submodule 𝕜 H :=
  ⨅ i, LinearMap.ker (T i : H →ₗ[𝕜] H)

theorem jointKer_def (T : ι → H →L[𝕜] H) :
    jointKer T = ⨅ i, LinearMap.ker (T i : H →ₗ[𝕜] H) := by rfl

@[simp, grind =]
theorem mem_jointKer_iff {T : ι → H →L[𝕜] H} {x : H} :
    x ∈ jointKer T ↔ ∀ i, T i x = 0 := by
  simp [jointKer]

/-- The joint kernel of continuous linear operators into a `T1Space` is closed. -/
theorem isClosed_jointKer [T1Space H] (T : ι → H →L[𝕜] H) :
    IsClosed (jointKer T : Set H) := by
  have hset : (jointKer T : Set H) = ⋂ i, ((T i).ker : Set H) := by ext x; simp
  exact hset ▸ isClosed_iInter fun i ↦ (T i).isClosed_ker

/-- Any operator `S` commuting with every `T i` leaves `jointKer T` invariant. -/
theorem mapsTo_jointKer_of_commute {T : ι → H →L[𝕜] H} {S : H →L[𝕜] H}
    (hS : ∀ i, Commute (T i) S) {x : H} (hx : x ∈ jointKer T) :
    S x ∈ jointKer T := by
  rw [mem_jointKer_iff] at hx ⊢
  intro i
  have hcomm : T i (S x) = S (T i x) := DFunLike.congr_fun (hS i).eq x
  rw [hcomm, hx i, map_zero]

end JointKer

/-- The joint point spectrum of an operator tuple `T : ι → H →L[𝕜] H` over `𝕜`: the set of scalar
tuples `μ : ι → 𝕜` for which `jointKer (tupleShift T μ)` is nontrivial. -/
def jointPointSpectrum (𝕜 : Type*) {H ι : Type*} [CommRing 𝕜] [TopologicalSpace H]
    [AddCommGroup H] [Module 𝕜 H] [IsTopologicalAddGroup H] [ContinuousConstSMul 𝕜 H]
    (T : ι → H →L[𝕜] H) : Set (ι → 𝕜) :=
  {μ | jointKer (tupleShift T μ) ≠ ⊥}

theorem jointPointSpectrum_def (𝕜 : Type*) {H ι : Type*} [CommRing 𝕜] [TopologicalSpace H]
    [AddCommGroup H] [Module 𝕜 H] [IsTopologicalAddGroup H] [ContinuousConstSMul 𝕜 H]
    (T : ι → H →L[𝕜] H) :
    jointPointSpectrum 𝕜 T = {μ | jointKer (tupleShift T μ) ≠ ⊥} := by rfl

section JointPointSpectrum

variable {𝕜 H ι : Type*} [CommRing 𝕜] [TopologicalSpace H] [AddCommGroup H] [Module 𝕜 H]
  [IsTopologicalAddGroup H] [ContinuousConstSMul 𝕜 H]

/-- Every operator in a commuting tuple leaves each shifted joint kernel
`jointKer (tupleShift T μ)` invariant. -/
theorem mapsTo_jointKer_tupleShift {T : ι → H →L[𝕜] H} (hT : IsCommutingTuple T) (μ : ι → 𝕜)
    (j : ι) {x : H} (hx : x ∈ jointKer (tupleShift T μ)) :
    T j x ∈ jointKer (tupleShift T μ) :=
  mapsTo_jointKer_of_commute
    (fun i ↦ (hT i j).sub_left ((Commute.one_left (T j)).smul_left (μ i))) hx

@[simp, grind =]
theorem mem_jointPointSpectrum_iff {T : ι → H →L[𝕜] H} {μ : ι → 𝕜} :
    μ ∈ jointPointSpectrum 𝕜 T ↔ jointKer (tupleShift T μ) ≠ ⊥ := by rfl

/-- A scalar tuple `μ` belongs to `jointPointSpectrum 𝕜 T` if and only if there exists a nonzero
simultaneous eigenvector `v ≠ 0` satisfying `T i v = μ i • v` for all `i`. -/
theorem mem_jointPointSpectrum_iff_exists_ne_zero {T : ι → H →L[𝕜] H} {μ : ι → 𝕜} :
    μ ∈ jointPointSpectrum 𝕜 T ↔ ∃ v : H, v ≠ 0 ∧ ∀ i, T i v = μ i • v := by
  rw [mem_jointPointSpectrum_iff, Submodule.ne_bot_iff]
  refine ⟨fun ⟨v, hv, hne⟩ ↦ ⟨v, hne, fun i ↦ ?_⟩, fun ⟨v, hne, hv⟩ ↦ ⟨v, ?_, hne⟩⟩
  · simpa [tupleShift, sub_eq_zero] using mem_jointKer_iff.mp hv i
  · exact mem_jointKer_iff.mpr fun i ↦ by simp [tupleShift, hv i]

/-- On a subsingleton space, the joint point spectrum is empty. -/
theorem jointPointSpectrum_eq_empty_of_subsingleton [Subsingleton H] (T : ι → H →L[𝕜] H) :
    jointPointSpectrum 𝕜 T = ∅ := by
  ext μ
  simp only [mem_jointPointSpectrum_iff_exists_ne_zero, mem_empty_iff_false, iff_false,
    not_exists, not_and]
  intro v hv
  exact absurd (Subsingleton.elim v 0) hv

end JointPointSpectrum

/-- The **joint approximate point spectrum** `σ_ap(T)` of a finite tuple `T : ι → H →L[𝕜] H` of
continuous linear operators: the set of scalar tuples `μ : ι → 𝕜` admitting a sequence of unit
vectors `u : ℕ → H` along which `∑ i, ‖(T i - μ i • 1) (u n)‖ ^ 2 → 0`. -/
def jointApproxPointSpectrum (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] [Fintype ι] (T : ι → H →L[𝕜] H) : Set (ι → 𝕜) :=
  {μ | ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
    Tendsto (fun n ↦ ∑ i, ‖(T i - μ i • 1) (u n)‖ ^ 2) atTop (𝓝 0)}

theorem jointApproxPointSpectrum_def (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] [Fintype ι] (T : ι → H →L[𝕜] H) :
    jointApproxPointSpectrum 𝕜 T =
      {μ | ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
        Tendsto (fun n ↦ ∑ i, ‖(T i - μ i • 1) (u n)‖ ^ 2) atTop (𝓝 0)} := by rfl

section JointApproxPointSpectrum

private lemma tendsto_sum_finset {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {κ : Type*} (s : Finset κ) {f : κ → α → β} {g : κ → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_sum_finset {α β : Type*} [AddCommMonoid β] [TopologicalSpace α]
    [TopologicalSpace β] [ContinuousAdd β] {κ : Type*} (s : Finset κ) {f : κ → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Over `RCLike 𝕜`, membership in `jointPointSpectrum 𝕜 T` is equivalent to the existence of a
unit simultaneous eigenvector. -/
theorem mem_jointPointSpectrum_iff_exists_norm_eq_one {T : ι → H →L[𝕜] H} {μ : ι → 𝕜} :
    μ ∈ jointPointSpectrum 𝕜 T ↔ ∃ v : H, ‖v‖ = 1 ∧ ∀ i, T i v = μ i • v := by
  rw [mem_jointPointSpectrum_iff_exists_ne_zero]
  refine ⟨fun ⟨v, hne, hv⟩ ↦ ?_, fun ⟨v, hnorm, hv⟩ ↦ ⟨v, ?_, hv⟩⟩
  · refine ⟨((‖v‖ : 𝕜)⁻¹) • v, ?_, fun i ↦ by rw [map_smul, hv i, smul_comm]⟩
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · intro hv0; rw [hv0, norm_zero] at hnorm; exact zero_ne_one hnorm

variable [Fintype ι]

@[simp, grind =]
theorem mem_jointApproxPointSpectrum_iff {T : ι → H →L[𝕜] H} {μ : ι → 𝕜} :
    μ ∈ jointApproxPointSpectrum 𝕜 T ↔
      ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
        Tendsto (fun n ↦ ∑ i, ‖(T i - μ i • 1) (u n)‖ ^ 2) atTop (𝓝 0) := by rfl

/-- Coordinate-convergence characterization of `jointApproxPointSpectrum`: `∑ i, ‖D_i (u n)‖^2 → 0`
along unit vectors is equivalent to `D_i (u n) → 0` in `H` for every coordinate `i : ι`. -/
theorem mem_jointApproxPointSpectrum_iff_forall_tendsto {T : ι → H →L[𝕜] H} {μ : ι → 𝕜} :
    μ ∈ jointApproxPointSpectrum 𝕜 T ↔
      ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
        ∀ i, Tendsto (fun n ↦ (T i - μ i • 1) (u n)) atTop (𝓝 0) := by
  rw [mem_jointApproxPointSpectrum_iff]
  refine ⟨fun ⟨u, hu, hsum⟩ ↦ ⟨u, hu, fun i ↦ ?_⟩, fun ⟨u, hu, hcoord⟩ ↦ ⟨u, hu, ?_⟩⟩
  · have hsq : Tendsto (fun n ↦ ‖(T i - μ i • 1) (u n)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun n ↦ Finset.single_le_sum (f := fun j ↦ ‖(T j - μ j • 1) (u n)‖ ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)) hsum
    have hnorm : Tendsto (fun n ↦ ‖(T i - μ i • 1) (u n)‖) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  · have h0 : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
    simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp (hcoord i)).pow 2)

/-- Epsilon-accuracy characterization of `jointApproxPointSpectrum`: for every `ε > 0`, there is a
unit vector `x` with `∑ i, ‖(T i - μ i • 1) x‖ ^ 2 < ε`. -/
theorem mem_jointApproxPointSpectrum_iff_forall_pos {T : ι → H →L[𝕜] H} {μ : ι → 𝕜} :
    μ ∈ jointApproxPointSpectrum 𝕜 T ↔
      ∀ ε : ℝ, 0 < ε → ∃ x : H, ‖x‖ = 1 ∧ ∑ i, ‖(T i - μ i • 1) x‖ ^ 2 < ε := by
  rw [mem_jointApproxPointSpectrum_iff]
  refine ⟨fun ⟨u, hu, hlim⟩ ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 ε hε).exists
    exact ⟨u n, hu n, hn⟩
  · choose u hu hres using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨u, hu, squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun n ↦ (hres n).le) ?_⟩
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Lower-bound characterization of the joint approximate point resolvent: `μ` lies outside
`jointApproxPointSpectrum 𝕜 T` if and only if the shifted tuple is jointly bounded below in mean
square (`∃ c > 0, ∀ x, c * ‖x‖ ^ 2 ≤ ∑ i, ‖(T i - μ i • 1) x‖ ^ 2`). -/
theorem notMem_jointApproxPointSpectrum_iff {T : ι → H →L[𝕜] H} {μ : ι → 𝕜} :
    μ ∉ jointApproxPointSpectrum 𝕜 T ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ^ 2 ≤ ∑ i, ‖(T i - μ i • 1) x‖ ^ 2 := by
  rw [mem_jointApproxPointSpectrum_iff_forall_pos]
  push Not
  refine ⟨fun ⟨c, hc, hunit⟩ ↦ ⟨c, hc, fun x ↦ ?_⟩,
    fun ⟨c, hc, hbound⟩ ↦ ⟨c, hc, fun x hx ↦ by simpa [hx] using hbound x⟩⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : H := ((‖x‖ : 𝕜)⁻¹) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hxpos.ne']
    have hcu : c ≤ ∑ i, ‖(T i - μ i • 1) u‖ ^ 2 := hunit u hu
    have hsum : ∑ i, ‖(T i - μ i • 1) u‖ ^ 2 =
        (‖x‖ ^ 2)⁻¹ * ∑ i, ‖(T i - μ i • 1) x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, mul_pow, inv_pow]
    rw [hsum] at hcu
    exact (le_inv_mul_iff₀' (sq_pos_of_pos hxpos)).mp hcu

/-- Every simultaneous eigenvalue lies in the joint approximate point spectrum. -/
theorem jointPointSpectrum_subset_jointApproxPointSpectrum (T : ι → H →L[𝕜] H) :
    jointPointSpectrum 𝕜 T ⊆ jointApproxPointSpectrum 𝕜 T := by
  intro μ hμ
  obtain ⟨v, hv, hT⟩ := mem_jointPointSpectrum_iff_exists_norm_eq_one.mp hμ
  exact ⟨fun _ ↦ v, fun _ ↦ hv, by simp [hT]⟩

/-- Projecting `jointApproxPointSpectrum 𝕜 T` onto its `i`-th coordinate lands inside the
single-operator approximate point spectrum `(T i).approximatePointSpectrum`. -/
theorem jointApproxPointSpectrum_coord_subset (T : ι → H →L[𝕜] H) (i : ι) :
    (fun μ : ι → 𝕜 ↦ μ i) '' jointApproxPointSpectrum 𝕜 T ⊆ (T i).approximatePointSpectrum := by
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨u, hu, hcoord⟩ := mem_jointApproxPointSpectrum_iff_forall_tendsto.mp hμ
  exact (mem_approximatePointSpectrum_iff (T i) (μ i)).mpr
    ⟨u, hu, by simpa [sub_apply, smul_apply] using hcoord i⟩

/-- On a subsingleton space, the joint approximate point spectrum is empty. -/
theorem jointApproxPointSpectrum_eq_empty_of_subsingleton [Subsingleton H] (T : ι → H →L[𝕜] H) :
    jointApproxPointSpectrum 𝕜 T = ∅ := by
  ext μ
  simp only [mem_jointApproxPointSpectrum_iff, mem_empty_iff_false, iff_false]
  rintro ⟨u, hu, _⟩
  have h0 : ‖u 0‖ = 0 := by rw [Subsingleton.elim (u 0) 0, norm_zero]
  linarith [hu 0]

/-- The joint approximate point spectrum of a finite operator tuple is closed in `ι → 𝕜`. -/
theorem isClosed_jointApproxPointSpectrum (T : ι → H →L[𝕜] H) :
    IsClosed (jointApproxPointSpectrum 𝕜 T) := by
  rw [← closure_subset_iff_isClosed]
  intro μ hμ
  rw [mem_jointApproxPointSpectrum_iff_forall_pos]
  intro ε hε
  by_cases hι : IsEmpty ι
  · have : IsEmpty ι := hι
    obtain ⟨ν, hν, -⟩ := Metric.mem_closure_iff.mp hμ 1 zero_lt_one
    obtain ⟨x, hx, -⟩ := (mem_jointApproxPointSpectrum_iff_forall_pos.mp hν) 1 zero_lt_one
    exact ⟨x, hx, by simp [hε]⟩
  · rw [not_isEmpty_iff] at hι
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let δ : ℝ := Real.sqrt (ε / (4 * Fintype.card ι))
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨ν, hν, hdist⟩ := Metric.mem_closure_iff.mp hμ δ hδ
    obtain ⟨x, hx, hsum⟩ :=
      (mem_jointApproxPointSpectrum_iff_forall_pos.mp hν) (ε / 4) (by linarith)
    have hpt : ∀ i : ι, ‖(T i - μ i • 1) x‖ ^ 2 ≤
        2 * ‖(T i - ν i • 1) x‖ ^ 2 + 2 * ‖ν i - μ i‖ ^ 2 := fun i ↦ by
      have hdecomp : (T i - μ i • 1) x = (T i - ν i • 1) x + (ν i - μ i) • x := by
        simp [sub_smul, sub_add_sub_cancel]
      have htri : ‖(T i - μ i • 1) x‖ ≤ ‖(T i - ν i • 1) x‖ + ‖ν i - μ i‖ := by
        rw [hdecomp]
        exact (norm_add_le _ _).trans (by rw [norm_smul, hx, mul_one])
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(T i - ν i • 1) x‖ - ‖ν i - μ i‖)]
    refine ⟨x, hx, (Finset.sum_le_sum fun i _ ↦ hpt i).trans_lt ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hcoord : ∀ i : ι, ‖ν i - μ i‖ ^ 2 < δ ^ 2 := fun i ↦ by
      have hi : ‖ν i - μ i‖ ≤ dist μ ν := by
        rw [dist_comm, dist_eq_norm]; exact norm_le_pi_norm (ν - μ) i
      exact pow_lt_pow_left₀ (hi.trans_lt hdist) (norm_nonneg _) (by norm_num)
    have hsum_coord : ∑ i : ι, ‖ν i - μ i‖ ^ 2 < Fintype.card ι * δ ^ 2 := by
      simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hcoord i
    have hprod : (Fintype.card ι : ℝ) * δ ^ 2 = ε / 4 := by
      rw [Real.sq_sqrt (by positivity)]; field_simp
    linarith

/-- The joint approximate point spectrum of a finite operator tuple is bounded in `ι → 𝕜`. -/
theorem isBounded_jointApproxPointSpectrum (T : ι → H →L[𝕜] H) :
    Bornology.IsBounded (jointApproxPointSpectrum 𝕜 T) := by
  refine (isBounded_closedBall (x := (0 : ι → 𝕜)) (r := ∑ i, ‖T i‖ + 1)).subset fun μ hμ ↦ ?_
  rw [mem_closedBall_zero_iff]
  obtain ⟨x, hx, hsum⟩ := (mem_jointApproxPointSpectrum_iff_forall_pos.mp hμ) 1 zero_lt_one
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have hi_sq : ‖(T i - μ i • 1) x‖ ^ 2 < 1 :=
    (Finset.single_le_sum (f := fun j ↦ ‖(T j - μ j • 1) x‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_lt hsum
  have hi : ‖T i x - μ i • x‖ ≤ 1 := by
    have hlt : ‖(T i - μ i • 1) x‖ < 1 := by nlinarith [norm_nonneg ((T i - μ i • 1) x)]
    simpa [sub_apply, smul_apply] using hlt.le
  have hμx : ‖μ i‖ ≤ ‖T i x‖ + ‖T i x - μ i • x‖ := by
    calc
      ‖μ i‖ = ‖μ i • x‖ := by rw [norm_smul, hx, mul_one]
      _ = ‖T i x - (T i x - μ i • x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖T i x‖ + ‖T i x - μ i • x‖ := norm_sub_le _ _
  have hTx : ‖T i x‖ ≤ ∑ j, ‖T j‖ :=
    ((T i).le_opNorm x).trans <| by
      rw [hx, mul_one]
      exact Finset.single_le_sum (f := fun j ↦ ‖T j‖) (fun j _ ↦ norm_nonneg _)
        (Finset.mem_univ i)
  linarith

/-- Over `RCLike 𝕜`, the joint approximate point spectrum of a finite operator tuple is compact. -/
theorem isCompact_jointApproxPointSpectrum (T : ι → H →L[𝕜] H) :
    IsCompact (jointApproxPointSpectrum 𝕜 T) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_jointApproxPointSpectrum T) (isBounded_jointApproxPointSpectrum T)

/-- On a finite-dimensional normed space over `RCLike 𝕜`, the joint approximate point spectrum
coincides with the joint point spectrum. -/
theorem jointApproxPointSpectrum_eq_jointPointSpectrum_of_finiteDimensional
    [FiniteDimensional 𝕜 H] (T : ι → H →L[𝕜] H) :
    jointApproxPointSpectrum 𝕜 T = jointPointSpectrum 𝕜 T := by
  refine Subset.antisymm ?_ (jointPointSpectrum_subset_jointApproxPointSpectrum T)
  intro μ hμ
  obtain ⟨u, hu, hcoord⟩ := mem_jointApproxPointSpectrum_iff_forall_tendsto.mp hμ
  have : ProperSpace H := FiniteDimensional.proper_rclike 𝕜 H
  obtain ⟨v, hv_mem, φ, hφ, hv_lim⟩ :=
    (isCompact_sphere (0 : H) 1).tendsto_subseq (x := u) fun n ↦ by simp [hu n]
  rw [mem_jointPointSpectrum_iff_exists_norm_eq_one]
  refine ⟨v, by simpa using hv_mem, fun i ↦ sub_eq_zero.mp ?_⟩
  have hlim1 : Tendsto (fun n ↦ (T i - μ i • 1) (u (φ n))) atTop (𝓝 ((T i - μ i • 1) v)) :=
    ((T i - μ i • 1).continuous.tendsto v).comp hv_lim
  have hlim2 : Tendsto (fun n ↦ (T i - μ i • 1) (u (φ n))) atTop (𝓝 0) :=
    (hcoord i).comp hφ.tendsto_atTop
  simpa [sub_apply, smul_apply] using tendsto_nhds_unique hlim1 hlim2

end JointApproxPointSpectrum

section HilbertJointApproxPointSpectrum

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Fintype ι]

/-- On a complete Hilbert space over `RCLike 𝕜`, a scalar tuple `μ` belongs to
`jointApproxPointSpectrum 𝕜 T` if and only if `0` lies in the spectrum of the positive sum
`∑ i, (T i - μ i • 1).adjoint * (T i - μ i • 1)`. -/
theorem mem_jointApproxPointSpectrum_iff_zero_mem_spectrum {T : ι → H →L[𝕜] H} {μ : ι → 𝕜} :
    μ ∈ jointApproxPointSpectrum 𝕜 T ↔
      0 ∈ spectrum 𝕜 (∑ i, (T i - μ i • 1).adjoint * (T i - μ i • 1)) := by
  let D : ι → H →L[𝕜] H := tupleShift T μ
  let S : H →L[𝕜] H := ∑ i, (D i).adjoint * D i
  change μ ∈ jointApproxPointSpectrum 𝕜 T ↔ 0 ∈ spectrum 𝕜 S
  have hneg : IsUnit (-S) ↔ IsUnit S := ⟨fun h ↦ neg_neg S ▸ h.neg, fun h ↦ h.neg⟩
  rw [spectrum.mem_iff, map_zero, zero_sub, hneg, ← not_iff_not, not_not,
    notMem_jointApproxPointSpectrum_iff]
  have hinner : ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 = ∑ i, ‖D i x‖ ^ 2 := fun x ↦ by
    simp only [S, sum_apply, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change RCLike.re ⟪(D i).adjoint (D i x), x⟫_𝕜 = ‖D i x‖ ^ 2
    rw [adjoint_inner_left, inner_self_eq_norm_sq]
  refine ⟨fun ⟨c, hc, hbound⟩ ↦ isUnit_of_coercive S hc fun x ↦ hinner x ▸ hbound x,
    fun ⟨u, hu⟩ ↦ ?_⟩
  let M : ℝ := ‖(↑u⁻¹ : H →L[𝕜] H)‖ + 1
  let K : ℝ := (∑ i, ‖(D i).adjoint‖ ^ 2) + 1
  have hM : 0 < M := by positivity
  have hK : 0 < K := by positivity
  refine ⟨(M ^ 2 * K)⁻¹, by positivity, fun x ↦ ?_⟩
  have hx_eq : (↑u⁻¹ : H →L[𝕜] H) (S x) = x :=
    DFunLike.congr_fun (show (↑u⁻¹ : H →L[𝕜] H) * S = 1 by rw [← hu]; exact u.inv_mul) x
  have hx_norm : ‖x‖ ≤ M * ‖S x‖ := by
    calc
      ‖x‖ = ‖(↑u⁻¹ : H →L[𝕜] H) (S x)‖ := by rw [hx_eq]
      _ ≤ ‖(↑u⁻¹ : H →L[𝕜] H)‖ * ‖S x‖ := (↑u⁻¹ : H →L[𝕜] H).le_opNorm (S x)
      _ ≤ M * ‖S x‖ := mul_le_mul_of_nonneg_right (by simp [M]) (norm_nonneg _)
  have hS_norm : ‖S x‖ ≤ ∑ i, ‖(D i).adjoint‖ * ‖D i x‖ := by
    calc
      ‖S x‖ = ‖∑ i, (D i).adjoint (D i x)‖ := by simp [S]
      _ ≤ ∑ i, ‖(D i).adjoint (D i x)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖(D i).adjoint‖ * ‖D i x‖ :=
        Finset.sum_le_sum fun i _ ↦ (D i).adjoint.le_opNorm (D i x)
  have hS_sq : ‖S x‖ ^ 2 ≤ K * ∑ i, ‖D i x‖ ^ 2 := by
    calc
      ‖S x‖ ^ 2 ≤ (∑ i, ‖(D i).adjoint‖ * ‖D i x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hS_norm 2
      _ ≤ (∑ i, ‖(D i).adjoint‖ ^ 2) * ∑ i, ‖D i x‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ K * ∑ i, ‖D i x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by simp [K]) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hx_sq : ‖x‖ ^ 2 ≤ (M ^ 2 * K) * ∑ i, ‖D i x‖ ^ 2 := by
    calc
      ‖x‖ ^ 2 ≤ (M * ‖S x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
      _ = M ^ 2 * ‖S x‖ ^ 2 := by ring
      _ ≤ M ^ 2 * (K * ∑ i, ‖D i x‖ ^ 2) := mul_le_mul_of_nonneg_left hS_sq (sq_nonneg M)
      _ = (M ^ 2 * K) * ∑ i, ‖D i x‖ ^ 2 := by ring
  exact (inv_mul_le_iff₀ (by positivity)).mpr hx_sq

end HilbertJointApproxPointSpectrum

/-! ### Section 3: Common Unit Eigenvector in Finite Dimensions -/

section FiniteDimensionalEigenvector

private theorem exists_common_eigenvector_fin :
    ∀ (n : ℕ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] [Nontrivial H] {T : Fin n → H →L[ℂ] H},
      IsCommutingTuple T → ∃ (μ : Fin n → ℂ) (v : H), v ≠ 0 ∧ ∀ i, T i v = μ i • v
  | 0, H, _, _, _, _, _, _ => by
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      exact ⟨Fin.elim0, v, hv, fun i ↦ i.elim0⟩
  | n + 1, H, _, _, _, _, T, hcomm => by
      obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue (T 0 : Module.End ℂ H)
      let E₀ : Submodule ℂ H := Module.End.eigenspace (T 0 : Module.End ℂ H) μ₀
      have : Nontrivial E₀ := Submodule.nontrivial_iff_ne_bot.mpr hμ₀
      have hinv : ∀ j : Fin n, ∀ x ∈ E₀, T j.succ x ∈ E₀ := fun j x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        change T 0 (T j.succ x) = μ₀ • T j.succ x
        rw [hcomm.apply_apply 0 j.succ x, show T 0 x = μ₀ • x from hx, map_smul]
      obtain ⟨μ', w, hw_ne, hw_eig⟩ := exists_common_eigenvector_fin n
        (isCommutingTuple_tupleRestrict hinv (hcomm.reindex Fin.succ))
      refine ⟨Fin.cons (α := fun _ ↦ ℂ) μ₀ μ', (w : H), fun h0 ↦ hw_ne (Subtype.ext h0),
        fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
      · simpa [Fin.cons_zero] using Module.End.mem_eigenspace_iff.mp w.property
      · simpa [Fin.cons_succ] using congrArg Subtype.val (hw_eig j)

/-- **Common Unit Eigenvector in Finite Dimensions**: every finite commuting family of operators on
a nontrivial finite-dimensional complex inner product space admits a simultaneous unit eigenvector.
-/
theorem exists_common_unit_eigenvector_of_finiteDimensional
    {ι : Type*} [Finite ι] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H]
    {T : ι → H →L[ℂ] H} (hcomm : IsCommutingTuple T) :
    ∃ (μ : ι → ℂ) (v : H), ‖v‖ = 1 ∧ ∀ i, T i v = μ i • v := by
  let _ := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨μ₀, v, hv_ne, hv_eig⟩ :=
    exists_common_eigenvector_fin (Fintype.card ι) (hcomm.reindex e.symm)
  let u : H := ((‖v‖ : ℂ)⁻¹) • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  refine ⟨fun i ↦ μ₀ (e i), u, hu_norm, fun i ↦ ?_⟩
  have hi := hv_eig (e i)
  simp only [e.symm_apply_apply] at hi
  rw [map_smul, hi, smul_comm]

/-- On a nontrivial finite-dimensional complex inner product space, every finite commuting family
of operators has nonempty joint point spectrum. -/
theorem nonempty_jointPointSpectrum_of_finiteDimensional
    {ι : Type*} [Finite ι] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H]
    {T : ι → H →L[ℂ] H} (hcomm : IsCommutingTuple T) :
    (jointPointSpectrum ℂ T).Nonempty := by
  obtain ⟨μ, v, hv, hT⟩ := exists_common_unit_eigenvector_of_finiteDimensional hcomm
  exact ⟨μ, mem_jointPointSpectrum_iff_exists_norm_eq_one.mpr ⟨v, hv, hT⟩⟩

end FiniteDimensionalEigenvector

/-! ### Section 4: Berberian's Ultrapower Space and Bunce's Theorem -/

section BunceTheorem

private def berberianSub (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (ℕ → H) where
  carrier := {x | Bornology.IsBounded (Set.range x)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx
    obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp hy
    refine isBounded_iff_forall_norm_le.mpr ⟨Cx + Cy, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hCx _ ⟨n, rfl⟩) (hCy _ ⟨n, rfl⟩))
  smul_mem' c {x} hx := by
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp hx
    refine isBounded_iff_forall_norm_le.mpr ⟨‖c‖ * Cx, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hCx _ ⟨n, rfl⟩) (norm_nonneg c)

/-- Bounded sequences in `H`, wrapped as a fresh type so the ultrafilter semi-inner product defines
its sole uniformity and seminorm. -/
@[ext]
private structure BerberianPre (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Type u where
  val : berberianSub H

private abbrev BerberianPre.seq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : BerberianPre H) : ℕ → H := x.val.val

private lemma BerberianPre.isBounded {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : BerberianPre H) : Bornology.IsBounded (Set.range x.seq) := x.val.property

private lemma BerberianPre.val_injective {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Function.Injective (@BerberianPre.val H _ _) :=
  fun _ _ h ↦ BerberianPre.ext h

private noncomputable instance instBerberianZero {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Zero (BerberianPre H) := ⟨⟨0⟩⟩

private noncomputable instance instBerberianAdd {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Add (BerberianPre H) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private noncomputable instance instBerberianNeg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Neg (BerberianPre H) := ⟨fun x ↦ ⟨-x.val⟩⟩

private noncomputable instance instBerberianSub {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Sub (BerberianPre H) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private noncomputable instance instBerberianSMulNat {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : SMul ℕ (BerberianPre H) := ⟨fun k x ↦ ⟨k • x.val⟩⟩

private noncomputable instance instBerberianSMulInt {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : SMul ℤ (BerberianPre H) := ⟨fun k x ↦ ⟨k • x.val⟩⟩

private noncomputable instance instBerberianSMul {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : SMul ℂ (BerberianPre H) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

private noncomputable instance instBerberianAddCommGroup {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : AddCommGroup (BerberianPre H) :=
  BerberianPre.val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private noncomputable instance instBerberianModule {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : Module ℂ (BerberianPre H) :=
  BerberianPre.val_injective.module ℂ ⟨⟨BerberianPre.val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

private lemma berberian_isBounded_inner {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : BerberianPre H) : Bornology.IsBounded (Set.range fun n ↦ ⟪x.seq n, y.seq n⟫_ℂ) := by
  obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp x.isBounded
  obtain ⟨Cy, hCy⟩ := isBounded_iff_forall_norm_le.mp y.isBounded
  have hCx0 : 0 ≤ Cx := (norm_nonneg (x.seq 0)).trans (hCx _ ⟨0, rfl⟩)
  refine isBounded_iff_forall_norm_le.mpr ⟨Cx * Cy, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (norm_inner_le_norm (x.seq n) (y.seq n)).trans
    (mul_le_mul (hCx _ ⟨n, rfl⟩) (hCy _ ⟨n, rfl⟩) (norm_nonneg _) hCx0)

private noncomputable def berberianU : Ultrafilter ℕ := Filter.hyperfilter ℕ

private lemma isFree_berberianU : berberianU.IsFree :=
  Ultrafilter.isFree_hyperfilter (α := ℕ)

@[instance_reducible]
private noncomputable def berberianPreCore {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : PreInnerProductSpace.Core ℂ (BerberianPre H) where
  inner x y := (berberianU : Filter ℕ).limUnder (fun n ↦ ⟪x.seq n, y.seq n⟫_ℂ)
  conj_inner_symm x y := by
    have hyx := (berberian_isBounded_inner y x).tendsto_limUnder_ultrafilter berberianU
    have hxy := (berberian_isBounded_inner x y).tendsto_limUnder_ultrafilter berberianU
    exact tendsto_nhds_unique
      (((continuous_star.tendsto _).comp hyx).congr fun n ↦ inner_conj_symm (x.seq n) (y.seq n)) hxy
  re_inner_nonneg x := by
    have hxx := (berberian_isBounded_inner x x).tendsto_limUnder_ultrafilter berberianU
    exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hxx)
      (Filter.Eventually.of_forall fun _ ↦ inner_self_nonneg (𝕜 := ℂ))
  add_left x y z := by
    have hxz := (berberian_isBounded_inner x z).tendsto_limUnder_ultrafilter berberianU
    have hyz := (berberian_isBounded_inner y z).tendsto_limUnder_ultrafilter berberianU
    have hsum := (berberian_isBounded_inner (x + y) z).tendsto_limUnder_ultrafilter berberianU
    exact tendsto_nhds_unique hsum
      ((hxz.add hyz).congr fun n ↦ (inner_add_left (x.seq n) (y.seq n) (z.seq n)).symm)
  smul_left x y r := by
    have hxy := (berberian_isBounded_inner x y).tendsto_limUnder_ultrafilter berberianU
    have hsm := (berberian_isBounded_inner (r • x) y).tendsto_limUnder_ultrafilter berberianU
    exact tendsto_nhds_unique hsm ((hxy.const_mul (starRingEnd ℂ r)).congr fun n ↦
      (inner_smul_left (x.seq n) (y.seq n) r).symm)

private noncomputable instance instBerberianSeminormed {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : SeminormedAddCommGroup (BerberianPre H) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (BerberianPre H) _ _ _ berberianPreCore

private noncomputable instance instBerberianIPS {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : InnerProductSpace ℂ (BerberianPre H) :=
  InnerProductSpace.ofCore berberianPreCore

private lemma berberian_isBounded_norm_sq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : BerberianPre H) :
    Bornology.IsBounded (Set.range fun n ↦ ‖x.seq n‖ ^ 2) := by
  obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp x.isBounded
  refine isBounded_iff_forall_norm_le.mpr ⟨Cx ^ 2, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hCx _ ⟨n, rfl⟩) 2

private lemma berberianPre_norm_sq_eq_limUnder {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : BerberianPre H) :
    ‖x‖ ^ 2 = (berberianU : Filter ℕ).limUnder (fun n ↦ ‖x.seq n‖ ^ 2) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hxx := (berberian_isBounded_inner x x).tendsto_limUnder_ultrafilter berberianU
  have hre : Tendsto (fun n ↦ (⟪x.seq n, x.seq n⟫_ℂ).re) (berberianU : Filter ℕ)
      (𝓝 ((⟪x, x⟫_ℂ).re)) := (Complex.continuous_re.tendsto _).comp hxx
  have hre' : Tendsto (fun n ↦ ‖x.seq n‖ ^ 2) (berberianU : Filter ℕ) (𝓝 ((⟪x, x⟫_ℂ).re)) :=
    hre.congr fun n ↦ (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (x.seq n)).symm
  change (⟪x, x⟫_ℂ).re = (berberianU : Filter ℕ).limUnder (fun n ↦ ‖x.seq n‖ ^ 2)
  exact tendsto_nhds_unique hre'
    ((berberian_isBounded_norm_sq x).tendsto_limUnder_ultrafilter berberianU)

private abbrev BerberianSpace (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Type u :=
  UniformSpace.Completion (BerberianPre H)

private noncomputable def berberianPreRaw {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (x : BerberianPre H) : BerberianPre H :=
  ⟨⟨fun n ↦ A (x.seq n), by
    obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp x.isBounded
    refine isBounded_iff_forall_norm_le.mpr ⟨‖A‖ * Cx, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (A.le_opNorm (x.seq n)).trans
      (mul_le_mul_of_nonneg_left (hCx _ ⟨n, rfl⟩) (norm_nonneg A))⟩⟩

private noncomputable def berberianPreMap {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) : BerberianPre H →L[ℂ] BerberianPre H :=
  LinearMap.mkContinuous
    { toFun := berberianPreRaw A
      map_add' := fun x y ↦ BerberianPre.ext (Subtype.ext (funext fun n ↦
        map_add A (x.seq n) (y.seq n)))
      map_smul' := fun c x ↦ BerberianPre.ext (Subtype.ext (funext fun n ↦
        map_smul A c (x.seq n))) }
    ‖A‖
    (fun x ↦ by
      let y := berberianPreRaw A x
      change ‖y‖ ≤ ‖A‖ * ‖x‖
      have hsq : ‖y‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
        rw [berberianPre_norm_sq_eq_limUnder y, mul_pow, berberianPre_norm_sq_eq_limUnder x]
        have hconst := ((berberian_isBounded_norm_sq x).tendsto_limUnder_ultrafilter
          berberianU).const_mul (‖A‖ ^ 2)
        rw [← hconst.limUnder_eq]
        refine Ultrafilter.limUnder_mono berberianU (berberian_isBounded_norm_sq y) ?_ fun n ↦ ?_
        · obtain ⟨Cx, hCx⟩ := isBounded_iff_forall_norm_le.mp (berberian_isBounded_norm_sq x)
          refine isBounded_iff_forall_norm_le.mpr ⟨‖A‖ ^ 2 * Cx, ?_⟩
          rintro _ ⟨m, rfl⟩
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_of_nonneg (sq_nonneg _)] using hCx _ ⟨m, rfl⟩) (sq_nonneg _)
        · have hn := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (x.seq n)) 2
          rwa [mul_pow] at hn
      nlinarith [norm_nonneg y, mul_nonneg (norm_nonneg A) (norm_nonneg x)])

private lemma berberianPreMap_seq {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (x : BerberianPre H) (n : ℕ) :
    (berberianPreMap A x).seq n = A (x.seq n) := rfl

private lemma berberianPreMap_sub {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (x : BerberianPre H) :
    berberianPreMap (A - B) x = berberianPreMap A x - berberianPreMap B x :=
  BerberianPre.ext (Subtype.ext rfl)

private lemma berberianPreMap_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (A : H →L[ℂ] H) (x : BerberianPre H) :
    berberianPreMap (c • A) x = c • berberianPreMap A x :=
  BerberianPre.ext (Subtype.ext rfl)

private lemma berberianPreMap_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : BerberianPre H) : berberianPreMap (1 : H →L[ℂ] H) x = x :=
  BerberianPre.ext (Subtype.ext rfl)

private lemma berberianPreMap_mul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (x : BerberianPre H) :
    berberianPreMap (A * B) x = berberianPreMap A (berberianPreMap B x) :=
  BerberianPre.ext (Subtype.ext rfl)

private noncomputable def berberianOp {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : BerberianSpace H →L[ℂ] BerberianSpace H :=
  (berberianPreMap A).completion

private lemma berberianOp_coe {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (x : BerberianPre H) :
    berberianOp A (x : BerberianSpace H) = (berberianPreMap A x : BerberianSpace H) :=
  completion_apply_coe (berberianPreMap A) x

private lemma berberianOp_sub {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : berberianOp (A - B) = berberianOp A - berberianOp B := by
  ext z
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (berberianOp (A - B)).continuous (berberianOp A - berberianOp B).continuous)
    fun x ↦ ?_
  change berberianOp (A - B) (x : BerberianSpace H) =
    berberianOp A (x : BerberianSpace H) - berberianOp B (x : BerberianSpace H)
  rw [berberianOp_coe, berberianOp_coe, berberianOp_coe, berberianPreMap_sub,
    UniformSpace.Completion.coe_sub]

private lemma berberianOp_smul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (A : H →L[ℂ] H) : berberianOp (c • A) = c • berberianOp A := by
  ext z
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (berberianOp (c • A)).continuous (c • berberianOp A).continuous)
    fun x ↦ ?_
  change berberianOp (c • A) (x : BerberianSpace H) = c • berberianOp A (x : BerberianSpace H)
  rw [berberianOp_coe, berberianOp_coe, berberianPreMap_smul, UniformSpace.Completion.coe_smul]

private lemma berberianOp_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    berberianOp (1 : H →L[ℂ] H) = 1 := by
  ext z
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (berberianOp 1).continuous
      (1 : BerberianSpace H →L[ℂ] BerberianSpace H).continuous)
    fun x ↦ ?_
  rw [berberianOp_coe, berberianPreMap_one]
  rfl

private lemma berberianOp_mul {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : berberianOp (A * B) = berberianOp A * berberianOp B := by
  ext z
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (berberianOp (A * B)).continuous (berberianOp A * berberianOp B).continuous)
    fun x ↦ ?_
  change berberianOp (A * B) (x : BerberianSpace H) =
    berberianOp A (berberianOp B (x : BerberianSpace H))
  rw [berberianOp_coe, berberianOp_coe, berberianOp_coe, berberianPreMap_mul]

private lemma berberian_exists_unit_eigenvector {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →L[ℂ] H} {μ : ℂ} (hμ : μ ∈ A.approximatePointSpectrum) :
    ∃ w : BerberianSpace H, ‖w‖ = 1 ∧ (berberianOp A - μ • 1) w = 0 := by
  obtain ⟨u, hu_norm, hu_lim⟩ := (mem_approximatePointSpectrum_iff A μ).mp hμ
  let x : BerberianPre H := ⟨⟨u, isBounded_iff_forall_norm_le.mpr ⟨1, by
    rintro _ ⟨n, rfl⟩; rw [hu_norm n]⟩⟩⟩
  refine ⟨(x : BerberianSpace H), ?_, ?_⟩
  · have hsq : ‖(x : BerberianSpace H)‖ ^ 2 = 1 := by
      rw [UniformSpace.Completion.norm_coe, berberianPre_norm_sq_eq_limUnder x]
      have h1 : (fun n ↦ ‖x.seq n‖ ^ 2) = fun _ : ℕ ↦ (1 : ℝ) := by ext n; simp [x, hu_norm n]
      rw [h1]
      exact isFree_berberianU.limUnder_eq_of_tendsto_atTop tendsto_const_nhds
    nlinarith [norm_nonneg (x : BerberianSpace H)]
  · rw [← berberianOp_one, ← berberianOp_smul, ← berberianOp_sub, berberianOp_coe,
      ← norm_eq_zero, UniformSpace.Completion.norm_coe]
    have hsq : ‖berberianPreMap (A - μ • 1) x‖ ^ 2 = 0 := by
      rw [berberianPre_norm_sq_eq_limUnder]
      refine isFree_berberianU.limUnder_eq_of_tendsto_atTop ?_
      have h0 : Tendsto (fun n ↦ ‖A (u n) - μ • u n‖ ^ 2) atTop (𝓝 (0 ^ 2)) :=
        (tendsto_zero_iff_norm_tendsto_zero.mp hu_lim).pow 2
      simpa [berberianPreMap_seq, x, sub_apply, smul_apply] using h0
    exact sq_eq_zero_iff.mp hsq

private lemma berberian_jointApproxPointSpectrum_subset {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) :
    jointApproxPointSpectrum ℂ (fun i ↦ berberianOp (T i)) ⊆ jointApproxPointSpectrum ℂ T := by
  intro μ hμ
  rw [mem_jointApproxPointSpectrum_iff_forall_pos]
  intro ε hε
  obtain ⟨w, hw_norm, hw_sum⟩ :=
    (mem_jointApproxPointSpectrum_iff_forall_pos.mp hμ) (ε / 8) (by positivity)
  let D : ι → H →L[ℂ] H := tupleShift T μ
  have hD_op : ∀ i, berberianOp (T i) - μ i • 1 = berberianOp (D i) := fun i ↦ by
    rw [← berberianOp_one, ← berberianOp_smul, ← berberianOp_sub]; rfl
  simp_rw [hD_op] at hw_sum
  let U_open : Set (BerberianSpace H) :=
    {z | (3 / 4 : ℝ) < ‖z‖ ^ 2 ∧ ∑ i, ‖berberianOp (D i) z‖ ^ 2 < ε / 4}
  have hU_open : IsOpen U_open :=
    (isOpen_lt continuous_const (continuous_norm.pow 2)).inter
      (isOpen_lt (continuous_sum_finset Finset.univ fun i _ ↦
        ((berberianOp (D i)).continuous.norm).pow 2) continuous_const)
  have hwU : w ∈ U_open := ⟨by rw [hw_norm]; norm_num, hw_sum.trans (by linarith)⟩
  obtain ⟨x, hx_norm, hx_sum⟩ :=
    UniformSpace.Completion.denseRange_coe.exists_mem_open hU_open ⟨w, hwU⟩
  rw [UniformSpace.Completion.norm_coe, berberianPre_norm_sq_eq_limUnder x] at hx_norm
  have hx_sum_eq : ∑ i, ‖berberianOp (D i) (x : BerberianSpace H)‖ ^ 2 =
      ∑ i, (berberianU : Filter ℕ).limUnder (fun n ↦ ‖D i (x.seq n)‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [berberianOp_coe, UniformSpace.Completion.norm_coe, berberianPre_norm_sq_eq_limUnder]; rfl
  rw [hx_sum_eq] at hx_sum
  have htend_norm := (berberian_isBounded_norm_sq x).tendsto_limUnder_ultrafilter berberianU
  have hev_norm : ∀ᶠ n in (berberianU : Filter ℕ), (1 / 2 : ℝ) < ‖x.seq n‖ ^ 2 :=
    (tendsto_order.mp htend_norm).1 (1 / 2) (by linarith)
  have htend_sum : Tendsto (fun n ↦ ∑ i, ‖D i (x.seq n)‖ ^ 2) (berberianU : Filter ℕ)
      (𝓝 (∑ i, (berberianU : Filter ℕ).limUnder (fun n ↦ ‖D i (x.seq n)‖ ^ 2))) :=
    tendsto_sum_finset Finset.univ fun i _ ↦
      (berberian_isBounded_norm_sq (berberianPreMap (D i) x)).tendsto_limUnder_ultrafilter
        berberianU
  have hev_sum : ∀ᶠ n in (berberianU : Filter ℕ), ∑ i, ‖D i (x.seq n)‖ ^ 2 < ε / 2 :=
    (tendsto_order.mp htend_sum).2 (ε / 2) (by linarith)
  obtain ⟨n, hn_norm, hn_sum⟩ := (hev_norm.and hev_sum).exists
  have hxn_pos : 0 < ‖x.seq n‖ := by nlinarith [norm_nonneg (x.seq n)]
  let v : H := ((‖x.seq n‖ : ℂ)⁻¹) • x.seq n
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ hxn_pos.ne']
  refine ⟨v, hv_norm, ?_⟩
  have hv_sum : ∑ i, ‖D i v‖ ^ 2 = (‖x.seq n‖ ^ 2)⁻¹ * ∑ i, ‖D i (x.seq n)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      mul_pow, inv_pow]
  change ∑ i, ‖D i v‖ ^ 2 < ε
  rw [hv_sum]
  have hinv_lt : (‖x.seq n‖ ^ 2)⁻¹ < 2 :=
    (inv_lt_comm₀ (by positivity) zero_lt_two).mpr (by simpa [one_div] using hn_norm)
  calc
    (‖x.seq n‖ ^ 2)⁻¹ * ∑ i, ‖D i (x.seq n)‖ ^ 2 ≤ 2 * ∑ i, ‖D i (x.seq n)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hinv_lt.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hn_sum zero_lt_two
    _ = ε := by ring

private lemma frontier_spectrum_nonempty {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (A : H →L[ℂ] H) :
    (frontier (spectrum ℂ A)).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at h_empty
  rcases h_empty with hbot | htop
  · exact (spectrum.nonempty A).ne_empty hbot
  · have hmem : ((‖A‖ + 1 : ℝ) : ℂ) ∈ spectrum ℂ A := by rw [htop]; trivial
    have hle : ‖((‖A‖ + 1 : ℝ) : ℂ)‖ ≤ ‖A‖ := spectrum.norm_le_norm_of_mem hmem
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith

private theorem nonempty_jointApproxPointSpectrum_fin :
    ∀ (d : ℕ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [Nontrivial H] {T : Fin d → H →L[ℂ] H},
      IsCommutingTuple T → (jointApproxPointSpectrum ℂ T).Nonempty
  | 0, H, _, _, _, _, _, _ => by
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      let u₀ : H := ((‖v‖ : ℂ)⁻¹) • v
      have hu₀ : ‖u₀‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      exact ⟨Fin.elim0, ⟨fun _ ↦ u₀, fun _ ↦ hu₀, by simp⟩⟩
  | d + 1, H, _, _, _, _, T, hcomm => by
      obtain ⟨μ₀, hμ₀_fr⟩ := frontier_spectrum_nonempty (T 0)
      obtain ⟨w, hw_norm, hw_ker⟩ := berberian_exists_unit_eigenvector
        (frontier_spectrum_subset_approximatePointSpectrum (T 0) hμ₀_fr)
      let S : Fin (d + 1) → BerberianSpace H →L[ℂ] BerberianSpace H :=
        fun i ↦ berberianOp (T i)
      have hS_comm : IsCommutingTuple S := fun i j ↦ by
        rw [Commute, SemiconjBy, ← berberianOp_mul, (hcomm i j).eq, berberianOp_mul]
      let M : Submodule ℂ (BerberianSpace H) :=
        LinearMap.ker ((S 0 - μ₀ • 1 : BerberianSpace H →L[ℂ] BerberianSpace H) :
          BerberianSpace H →ₗ[ℂ] BerberianSpace H)
      have : CompleteSpace M := (S 0 - μ₀ • 1).isClosed_ker.completeSpace_coe
      have hw_ne : (⟨w, hw_ker⟩ : M) ≠ 0 := fun h0 ↦ by
        have hw0 : w = 0 := congrArg Subtype.val h0
        rw [hw0, norm_zero] at hw_norm; exact zero_ne_one hw_norm
      have : Nontrivial M := ⟨⟨⟨w, hw_ker⟩, 0, hw_ne⟩⟩
      have hinv : ∀ j : Fin d, ∀ x ∈ M, S j.succ x ∈ M := fun j x hx ↦ by
        change (S 0 - μ₀ • 1) (S j.succ x) = 0
        have hc : Commute (S 0 - μ₀ • 1) (S j.succ) :=
          (hS_comm 0 j.succ).sub_left ((Commute.one_left (S j.succ)).smul_left μ₀)
        have hceq : (S 0 - μ₀ • 1) (S j.succ x) = S j.succ ((S 0 - μ₀ • 1) x) :=
          DFunLike.congr_fun hc.eq x
        rw [hceq, show (S 0 - μ₀ • 1) x = 0 from hx, map_zero]
      obtain ⟨μ', u, hu_norm, hu_lim⟩ := nonempty_jointApproxPointSpectrum_fin d
        (isCommutingTuple_tupleRestrict hinv (hS_comm.reindex Fin.succ))
      let μ : Fin (d + 1) → ℂ := Fin.cons (α := fun _ ↦ ℂ) μ₀ μ'
      have hmem_S : μ ∈ jointApproxPointSpectrum ℂ S := by
        refine ⟨fun n ↦ (u n : BerberianSpace H), fun n ↦ hu_norm n, hu_lim.congr fun n ↦ ?_⟩
        rw [Fin.sum_univ_succ]
        have h0 : ‖(S 0 - μ 0 • 1) (u n : BerberianSpace H)‖ ^ 2 = 0 := by
          have hker : (S 0 - μ₀ • 1) (u n : BerberianSpace H) = 0 := (u n).property
          simp [μ, Fin.cons_zero, hker]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hval : (((tupleRestrict hinv j - μ' j • 1) (u n) : M) : BerberianSpace H) =
            (S j.succ - μ j.succ • 1) (u n : BerberianSpace H) := by
          simp [μ, Fin.cons_succ, sub_apply, smul_apply]
        rw [← Submodule.norm_coe, hval]
      exact ⟨μ, berberian_jointApproxPointSpectrum_subset T hmem_S⟩

/-- **Bunce's Theorem** (J. W. Bunce, *Proc. Amer. Math. Soc.* **29** (1971), 499–505,
Proposition 2): for every finite commuting tuple `T : ι → H →L[ℂ] H` of bounded linear operators
on a nontrivial complex Hilbert space `H`, the joint approximate point spectrum
`jointApproxPointSpectrum ℂ T` is nonempty. -/
theorem nonempty_jointApproxPointSpectrum
    {ι : Type*} [Fintype ι] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {T : ι → H →L[ℂ] H} (hcomm : IsCommutingTuple T) :
    (jointApproxPointSpectrum ℂ T).Nonempty := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨μ₀, u, hu_norm, hu_lim⟩ :=
    nonempty_jointApproxPointSpectrum_fin (Fintype.card ι) (hcomm.reindex e.symm)
  refine ⟨fun i ↦ μ₀ (e i), u, hu_norm, hu_lim.congr fun n ↦ ?_⟩
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (e.symm.sum_comp fun i ↦ ‖(T i - μ₀ (e i) • 1) (u n)‖ ^ 2)
  simp

end BunceTheorem

/-! ### Section 5: Simultaneous Orthonormal Eigenbasis for Commuting Compact Self-Adjoint Tuples -/

section SimultaneousEigenbasis

private theorem exists_hilbertBasis_common_eigenvectors_fin :
    ∀ (d : ℕ) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {A : Fin d → H →L[ℂ] H},
      IsCommutingTuple A → (∀ i, IsCompactOperator (A i)) → (∀ i, IsSelfAdjoint (A i)) →
      ∃ (s : Set H) (b : HilbertBasis s ℂ H) (μ : s → Fin d → ℝ),
        ⇑b = ((↑) : s → H) ∧ ∀ (x : s) (i : Fin d), A i (b x) = (μ x i : ℂ) • b x
  | 0, H, _, _, _, _, _, _, _ => by
      obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ H
      exact ⟨s, b, fun _ i ↦ i.elim0, hb, fun _ i ↦ i.elim0⟩
  | d + 1, H, _, _, _, A, hcomm, hK, hsa => by
      classical
      have hsymm0 : (A 0 : H →ₗ[ℂ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp (hsa 0)
      let E : ℂ → Submodule ℂ H := fun c ↦ Module.End.eigenspace (A 0 : Module.End ℂ H) c
      have hcomp : ∀ c : ℂ, CompleteSpace (E c) := fun c ↦ by
        have hE_eq : (E c : Set H) = ((A 0 - c • 1 : H →L[ℂ] H).ker : Set H) := by
          ext x
          change x ∈ E c ↔ (A 0 - c • 1) x = 0
          rw [Module.End.mem_eigenspace_iff, sub_apply, smul_apply, one_def, id_apply, sub_eq_zero]
          rfl
        exact (hE_eq ▸ (A 0 - c • 1).isClosed_ker).completeSpace_coe
      have hinv : ∀ (c : ℂ) (j : Fin d), ∀ x ∈ E c, A j.succ x ∈ E c := fun c j x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        change A 0 (A j.succ x) = c • A j.succ x
        rw [hcomm.apply_apply 0 j.succ x, show A 0 x = c • x from hx, map_smul]
      have hIH : ∀ c : ℂ, ∃ (w : Set (E c)) (bw : HilbertBasis w ℂ (E c))
          (μ' : w → Fin d → ℝ),
          ⇑bw = ((↑) : w → E c) ∧
            ∀ (y : w) (j : Fin d), (tupleRestrict (hinv c) j) (bw y) = (μ' y j : ℂ) • bw y := by
        intro c
        let _ := hcomp c
        exact exists_hilbertBasis_common_eigenvectors_fin d
          (isCommutingTuple_tupleRestrict (hinv c) (hcomm.reindex Fin.succ))
          (fun j ↦ (hK j.succ).restrict' (hinv c j))
          (fun j ↦ isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦
            (isSelfAdjoint_iff_isSymmetric.mp (hsa j.succ)) x y)
      choose w bw μ' hbw hμ' using hIH
      let v : (Σ c : ℂ, w c) → H := fun p ↦ (E p.1).subtypeₗᵢ (bw p.1 p.2)
      have hv : Orthonormal ℂ v :=
        hsymm0.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
          fun c ↦ (bw c).orthonormal
      have hinj : Function.Injective v := hv.linearIndependent.injective
      have hspan0 : (⨆ c : ℂ, E c)ᗮ = ⊥ :=
        ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (hK 0) hsymm0
      have hvspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
        refine le_antisymm ?_ bot_le
        rw [← hspan0, ← Submodule.iInf_orthogonal]
        intro x hx
        have hx' : ∀ p, ⟪x, v p⟫_ℂ = 0 := fun p ↦
          (Submodule.mem_orthogonal' _ x).mp hx _ (Submodule.subset_span ⟨p, rfl⟩)
        simp only [Submodule.mem_iInf]
        intro c
        let _ := hcomp c
        rw [Submodule.mem_orthogonal']
        exact fun y hy ↦ (bw c).inner_eq_zero_of_forall_inner_eq_zero (fun q ↦ hx' ⟨c, q⟩) hy
      have key : ∀ x : Set.range v, ∃ r : Fin (d + 1) → ℝ,
          ∀ i : Fin (d + 1), A i (x : H) = (r i : ℂ) • (x : H) := by
        rintro ⟨-, ⟨c, q⟩, rfl⟩
        have hv_ne : v ⟨c, q⟩ ≠ 0 := fun h0 ↦ by
          have h1 := hv.1 ⟨c, q⟩; rw [h0, norm_zero] at h1; exact zero_ne_one h1
        have hc_eig : Module.End.HasEigenvalue (A 0 : Module.End ℂ H) c :=
          Module.End.hasEigenvalue_iff.mpr
            ((Submodule.ne_bot_iff _).mpr ⟨v ⟨c, q⟩, (bw c q).property, hv_ne⟩)
        have hc_real : (c.re : ℂ) = c :=
          Complex.conj_eq_iff_re.mp (hsymm0.conj_eigenvalue_eq_self hc_eig)
        refine ⟨Fin.cons (α := fun _ ↦ ℝ) c.re (μ' c q), fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
        · simp only [Fin.cons_zero, hc_real]
          exact Module.End.mem_eigenspace_iff.mp (bw c q).property
        · simp only [Fin.cons_succ]
          exact congrArg Subtype.val (hμ' c q j)
      choose μ hμ using key
      refine ⟨Set.range v, HilbertBasis.mkOfOrthogonalEqBot
        ((orthonormal_subtype_range hinj).2 hv) (by rwa [Subtype.range_coe]),
        μ, HilbertBasis.coe_mkOfOrthogonalEqBot _ _, fun x i ↦ ?_⟩
      simpa [HilbertBasis.coe_mkOfOrthogonalEqBot] using hμ x i

/-- Simultaneous Hilbert eigenbasis indexed by a subset `s : Set H` of unit simultaneous
eigenvectors for a finite commuting family of compact self-adjoint operators on a complex Hilbert
space. -/
theorem exists_hilbertBasis_set_common_eigenvectors_of_isCompactOperator_isSelfAdjoint
    {ι : Type*} [Finite ι] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : ι → H →L[ℂ] H}
    (hcomm : IsCommutingTuple A) (hK : ∀ i, IsCompactOperator (A i))
    (hsa : ∀ i, IsSelfAdjoint (A i)) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (μ : s → ι → ℝ),
      ⇑b = ((↑) : s → H) ∧ ∀ (x : s) (i : ι), A i (b x) = (μ x i : ℂ) • b x := by
  let _ := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨s, b, μ₀, hb, hμ₀⟩ := exists_hilbertBasis_common_eigenvectors_fin (Fintype.card ι)
    (hcomm.reindex e.symm) (fun j ↦ hK (e.symm j)) (fun j ↦ hsa (e.symm j))
  refine ⟨s, b, fun x i ↦ μ₀ x (e i), hb, fun x i ↦ ?_⟩
  simpa using hμ₀ x (e i)

/-- **Simultaneous Spectral Theorem for Commuting Compact Self-Adjoint Operators**: every finite
commuting family `A : ι → H →L[ℂ] H` of compact self-adjoint operators on a complex Hilbert space
admits a Hilbert basis `b` of common eigenvectors with real eigenvalues. -/
theorem exists_hilbertBasis_common_eigenvectors_of_isCompactOperator_isSelfAdjoint
    {ι : Type*} [Finite ι] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : ι → H →L[ℂ] H}
    (hcomm : IsCommutingTuple A) (hK : ∀ i, IsCompactOperator (A i))
    (hsa : ∀ i, IsSelfAdjoint (A i)) :
    ∃ (κ : Type u) (b : HilbertBasis κ ℂ H) (μ : κ → ι → ℝ),
      ∀ (k : κ) (i : ι), A i (b k) = (μ k i : ℂ) • b k := by
  obtain ⟨s, b, μ, _, hμ⟩ :=
    exists_hilbertBasis_set_common_eigenvectors_of_isCompactOperator_isSelfAdjoint hcomm hK hsa
  exact ⟨s, b, μ, hμ⟩

end SimultaneousEigenbasis

/-! ### Section 6: `Fin 2` Non-Vacuity and Commutativity-Sharpness Witnesses -/

section Witnesses

private lemma withLp2_ext {x y : WithLp 2 (ℂ × ℂ)}
    (h1 : (WithLp.ofLp x).1 = (WithLp.ofLp y).1)
    (h2 : (WithLp.ofLp x).2 = (WithLp.ofLp y).2) : x = y :=
  (WithLp.equiv 2 (ℂ × ℂ)).injective (Prod.ext h1 h2)

private noncomputable def swapOp : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 ((WithLp.ofLp z).2, (WithLp.ofLp z).1)
      map_add' := fun _ _ ↦ withLp2_ext (by simp) (by simp)
      map_smul' := fun _ _ ↦ withLp2_ext (by simp) (by simp) }

private noncomputable def diagSignOp : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 ((WithLp.ofLp z).1, -(WithLp.ofLp z).2)
      map_add' := fun _ _ ↦ withLp2_ext (by simp) (by simp [neg_add_rev, add_comm])
      map_smul' := fun _ _ ↦ withLp2_ext (by simp) (by simp) }

/-- A non-scalar, off-diagonal commuting `Fin 2` pair of compact self-adjoint operators on
`WithLp 2 (ℂ × ℂ)`: coordinate swap `(z₁, z₂) ↦ (z₂, z₁)` and
`(z₁, z₂) ↦ (2 z₁ - z₂, -z₁ + 2 z₂)`. -/
noncomputable def commutingSelfAdjointPair :
    Fin 2 → WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  ![swapOp, (2 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - swapOp]

theorem isCommutingTuple_commutingSelfAdjointPair :
    IsCommutingTuple commutingSelfAdjointPair := by
  have hc : Commute swapOp ((2 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - swapOp) :=
    ((Commute.one_right swapOp).smul_right 2).sub_right (Commute.refl swapOp)
  intro i j
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact hc
  · exact hc.symm
  · exact Commute.refl _

theorem isCompactOperator_commutingSelfAdjointPair (i : Fin 2) :
    IsCompactOperator (commutingSelfAdjointPair i) := by
  have : ProperSpace (WithLp 2 (ℂ × ℂ)) := FiniteDimensional.proper_rclike ℂ (WithLp 2 (ℂ × ℂ))
  exact isCompactOperator_of_locallyCompactSpace_dom (commutingSelfAdjointPair i)

theorem isSelfAdjoint_commutingSelfAdjointPair (i : Fin 2) :
    IsSelfAdjoint (commutingSelfAdjointPair i) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  fin_cases i <;>
    · simp [commutingSelfAdjointPair, swapOp, WithLp.prod_inner_apply, map_ofNat]; ring

/-- Exact computation of the joint approximate point spectrum of `commutingSelfAdjointPair`: it
consists of the two distinct eigenvalue pairs `![1, 1]` and `![-1, 3]`. -/
theorem jointApproxPointSpectrum_commutingSelfAdjointPair :
    jointApproxPointSpectrum ℂ commutingSelfAdjointPair = {![1, 1], ![-1, 3]} := by
  rw [jointApproxPointSpectrum_eq_jointPointSpectrum_of_finiteDimensional]
  ext μ
  rw [mem_jointPointSpectrum_iff_exists_ne_zero]
  refine ⟨fun ⟨v, hv_ne, hv⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · have h0 := hv 0
    have h1 := hv 1
    simp only [commutingSelfAdjointPair, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    have h1' : (2 : ℂ) • v - μ 0 • v = μ 1 • v := by
      simpa [sub_apply, smul_apply, h0] using h1
    have hμ1 : μ 1 = 2 - μ 0 := by
      have hsub : ((2 - μ 0 - μ 1) : ℂ) • v = 0 := by
        rw [sub_smul, sub_smul, sub_eq_zero, ← h1']
      rcases smul_eq_zero.mp hsub with hc | rfl
      · linear_combination -hc
      · exact absurd rfl hv_ne
    have hsq : (μ 0) ^ 2 = 1 := by
      have hswap2 : swapOp (swapOp v) = v := withLp2_ext (by simp [swapOp]) (by simp [swapOp])
      have hμ2 : (μ 0 ^ 2 - 1 : ℂ) • v = 0 := by
        rw [sub_smul, one_smul, sq, ← smul_smul, ← h0, ← map_smul, ← h0, hswap2, sub_self]
      rcases smul_eq_zero.mp hμ2 with hc | rfl
      · linear_combination hc
      · exact absurd rfl hv_ne
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · left; ext i; fin_cases i <;> norm_num [hpos, hμ1]
    · right; ext i; fin_cases i <;> norm_num [hneg, hμ1]
  · rcases hμ with rfl | rfl
    · refine ⟨WithLp.toLp 2 (1, 1),
        fun h0 ↦ one_ne_zero (congrArg (fun z ↦ (WithLp.ofLp z).1) h0), fun i ↦ ?_⟩
      fin_cases i <;> refine withLp2_ext
        (by norm_num [commutingSelfAdjointPair, swapOp, sub_apply, smul_apply])
        (by norm_num [commutingSelfAdjointPair, swapOp, sub_apply, smul_apply])
    · refine ⟨WithLp.toLp 2 (1, -1),
        fun h0 ↦ one_ne_zero (congrArg (fun z ↦ (WithLp.ofLp z).1) h0), fun i ↦ ?_⟩
      fin_cases i <;> refine withLp2_ext
        (by norm_num [commutingSelfAdjointPair, swapOp, sub_apply, smul_apply])
        (by norm_num [commutingSelfAdjointPair, swapOp, sub_apply, smul_apply])

/-- Pauli non-commuting pair `![diag(1, -1), swap]` of compact self-adjoint operators on
`WithLp 2 (ℂ × ℂ)`, demonstrating sharpness of the commutativity hypothesis in Bunce's theorem. -/
noncomputable def pauliNoncommutingPair :
    Fin 2 → WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  ![diagSignOp, swapOp]

theorem not_isCommutingTuple_pauliNoncommutingPair :
    ¬ IsCommutingTuple pauliNoncommutingPair := by
  intro hcomm
  have h := congrArg (fun z ↦ (WithLp.ofLp z).2)
    (hcomm.apply_apply 0 1 (WithLp.toLp 2 (1, 0)))
  simp [pauliNoncommutingPair, diagSignOp, swapOp] at h
  norm_num at h

/-- Without pairwise commutativity, the joint approximate point spectrum of self-adjoint operators
on a nontrivial complex Hilbert space can be empty. -/
theorem jointApproxPointSpectrum_pauliNoncommutingPair_eq_empty :
    jointApproxPointSpectrum ℂ pauliNoncommutingPair = ∅ := by
  rw [jointApproxPointSpectrum_eq_jointPointSpectrum_of_finiteDimensional]
  ext μ
  simp only [mem_jointPointSpectrum_iff_exists_ne_zero, mem_empty_iff_false, iff_false,
    not_exists, not_and]
  intro v hv_ne hv
  have h0 := hv 0
  have h1 := hv 1
  simp only [pauliNoncommutingPair, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h0 h1
  have h0a : (WithLp.ofLp v).1 = μ 0 * (WithLp.ofLp v).1 :=
    congrArg (fun z ↦ (WithLp.ofLp z).1) h0
  have h0b : -(WithLp.ofLp v).2 = μ 0 * (WithLp.ofLp v).2 :=
    congrArg (fun z ↦ (WithLp.ofLp z).2) h0
  have h1a : (WithLp.ofLp v).2 = μ 1 * (WithLp.ofLp v).1 :=
    congrArg (fun z ↦ (WithLp.ofLp z).1) h1
  have h1b : (WithLp.ofLp v).1 = μ 1 * (WithLp.ofLp v).2 :=
    congrArg (fun z ↦ (WithLp.ofLp z).2) h1
  apply hv_ne
  refine withLp2_ext ?_ ?_
  · by_cases hμ0 : μ 0 = 1
    · rw [hμ0, one_mul] at h0b
      have hv2 : (WithLp.ofLp v).2 = 0 := by linear_combination -h0b / 2
      rw [hv2, mul_zero] at h1b
      exact h1b
    · have hv1 : (1 - μ 0) * (WithLp.ofLp v).1 = 0 := by linear_combination h0a
      exact (mul_eq_zero.mp hv1).resolve_left (sub_ne_zero.mpr (Ne.symm hμ0))
  · by_cases hμ0 : μ 0 = 1
    · rw [hμ0, one_mul] at h0b
      change (WithLp.ofLp v).2 = 0
      linear_combination -h0b / 2
    · have hv1 : (1 - μ 0) * (WithLp.ofLp v).1 = 0 := by linear_combination h0a
      have hv1_zero : (WithLp.ofLp v).1 = 0 :=
        (mul_eq_zero.mp hv1).resolve_left (sub_ne_zero.mpr (Ne.symm hμ0))
      rw [hv1_zero, mul_zero] at h1a
      exact h1a

end Witnesses

end ContinuousLinearMap
