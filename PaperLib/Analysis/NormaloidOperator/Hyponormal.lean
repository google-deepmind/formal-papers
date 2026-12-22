module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.NormaloidOperator.Basic
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-!
# Hyponormal Operators, Fine Spectra, Quasinormal Polar Commutation, and Lee's Reduction

Further structural theory of Hilbert- and Banach-space operators built on
`PaperLib.Analysis.NormaloidOperator.Basic`, `TauCeti.Analysis.InnerProductSpace.Polar.Bounded`,
and `PaperLib.Analysis.Fredholm.EssentialSpectrum`:

- `*-paranormal` and `EP` (equal-projection / closed equal-range) operator classes on Hilbert
  spaces, including the closed-range kernel characterization of `EP` operators.
- The classical fine-spectrum partition of `spectrum 𝕜 T` into `pointSpectrum`,
  `residualSpectrum`, and `continuousSpectrum`, the isolated finite-multiplicity eigenvalues
  `isolatedFiniteEigenvalues` (`π₀₀(T)`), vanishing of the residual spectrum for normal and
  self-adjoint operators, and Weyl's identification `π₀₀(T) = σ(T) \ σ_ess(T)` for
  self-adjoint operators.
- Nonzero essential-spectrum and point-spectrum symmetry of products (`AB` vs `BA`), using
  Mathlib's `spectrum.nonzero_mul_comm` via the Calkin algebra.
- Quasinormal polar commutation (`T.IsQuasinormal ↔ Commute T.polarFactor T.modulus`) and
  reducing eigenspaces of `|T|`.
- Hyponormal operator theory: scalar-shift invariance, Stampfli's eigenspace reduction,
  Ando--Berberian--Stampfli compact and finite-dimensional normality, invertibility closure,
  Xia's canonical isometric factorization `hyponormalIsometry`, and Lee's norm-attaining
  `|T|`-eigenspace invariance and finite-dimensional reduction theorem.
- Concrete non-vacuity and sharpness witnesses on `WithLp 2 (ℂ × ℂ)` and `HardySpace`.

## Main declarations

- Operator classes: `ContinuousLinearMap.IsStarParanormal`, `ContinuousLinearMap.IsEPOperator`,
  `ContinuousLinearMap.isEPOperator_iff_ker_eq_ker_adjoint`,
  `ContinuousLinearMap.IsHyponormal.isStarParanormal`.
- Fine spectrum partition: `ContinuousLinearMap.pointSpectrum`,
  `ContinuousLinearMap.residualSpectrum`, `ContinuousLinearMap.continuousSpectrum`,
  `ContinuousLinearMap.isolatedFiniteEigenvalues`,
  `ContinuousLinearMap.pointSpectrum_union_residualSpectrum_union_continuousSpectrum`,
  `ContinuousLinearMap.residualSpectrum_eq_empty_of_isStarNormal`.
- Product spectral symmetry: `spectrum.nonzero_mul_comm` (Mathlib),
  `ContinuousLinearMap.essentialSpectrum_mul_diff_zero_comm`,
  `ContinuousLinearMap.essentialSpectrum_comp_diff_zero_comm`,
  `ContinuousLinearMap.pointSpectrum_mul_diff_zero_comm`.
- Quasinormal polar commutation:
  `ContinuousLinearMap.isQuasinormal_iff_commute_polarFactor_modulus`,
  `ContinuousLinearMap.IsQuasinormal.isReducing_ker_modulus_sub`.
- Hyponormal theory: `ContinuousLinearMap.isHyponormal_sub_smul_iff`,
  `ContinuousLinearMap.IsHyponormal.isReducing_ker_sub`,
  `ContinuousLinearMap.IsHyponormal.isStarNormal_of_isCompactOperator`,
  `ContinuousLinearMap.IsHyponormal.isStarNormal_of_finiteDimensional`,
  `ContinuousLinearMap.IsHyponormal.inv_units`,
  `ContinuousLinearMap.IsHyponormal.ringInverse`,
  `ContinuousLinearMap.hyponormalIsometry`,
  `ContinuousLinearMap.IsHyponormal.isometry_hyponormalIsometry`,
  `ContinuousLinearMap.IsHyponormal.mem_unitary_hyponormalIsometry_of_ker_eq_ker_adjoint`,
  `ContinuousLinearMap.IsHyponormal.polarFactor_mem_ker_modulus_sub_norm`,
  `ContinuousLinearMap.IsHyponormal.isReducing_ker_modulus_sub_norm_of_finiteDimensional`,
  `ContinuousLinearMap.IsHyponormal.restrict_polarFactor_mem_unitary_of_finiteDimensional`.

## References

* G. Ramesh, Shanola S. Sequeira, *Representation and normality of Hyponormal operators in the
  closure of $\mathcal{AN}$-operators*, arXiv:2208.06574 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace InnerProduct ENNReal

namespace ContinuousLinearMap

/-! ### Section 1: `*-Paranormal` and `EP` Operators -/

section StarParanormalAndEP

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- A bounded Hilbert-space operator `T` is *`*-paranormal`* if
`‖T.adjoint x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖` for every `x : H`. -/
def IsStarParanormal (T : H →L[𝕜] H) : Prop :=
  ∀ x : H, ‖T.adjoint x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖

/-- Definitional unfolding of `ContinuousLinearMap.IsStarParanormal`. -/
theorem isStarParanormal_def (T : H →L[𝕜] H) :
    T.IsStarParanormal = ∀ x : H, ‖T.adjoint x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖ := (rfl)

/-- Pointwise characterization of `*-paranormal` operators. -/
@[simp, grind =]
theorem isStarParanormal_iff (T : H →L[𝕜] H) :
    T.IsStarParanormal ↔ ∀ x : H, ‖T.adjoint x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖ := Iff.rfl

/-- Every hyponormal operator is `*-paranormal`. -/
theorem IsHyponormal.isStarParanormal {T : H →L[𝕜] H} (hT : T.IsHyponormal) :
    T.IsStarParanormal := fun x ↦ by
  have h1 : ‖T.adjoint x‖ ≤ ‖T x‖ := (isHyponormal_iff_norm_adjoint_le T).mp hT x
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1).trans (hT.isParanormal x)

/-- Every normal operator is `*-paranormal`. -/
theorem _root_.IsStarNormal.isStarParanormal {T : H →L[𝕜] H} (hT : IsStarNormal T) :
    T.IsStarParanormal :=
  hT.isQuasinormal.isHyponormal.isStarParanormal

/-- A bounded Hilbert-space operator `T` is an *`EP` operator* if its range is closed and equals
the range of its adjoint. -/
def IsEPOperator (T : H →L[𝕜] H) : Prop :=
  IsClosed (T.range : Set H) ∧ T.range = (T.adjoint).range

/-- Definitional unfolding of `ContinuousLinearMap.IsEPOperator`. -/
theorem isEPOperator_def (T : H →L[𝕜] H) :
    T.IsEPOperator = (IsClosed (T.range : Set H) ∧ T.range = (T.adjoint).range) := (rfl)

/-- Range characterization of `EP` operators. -/
@[simp, grind =]
theorem isEPOperator_iff (T : H →L[𝕜] H) :
    T.IsEPOperator ↔ IsClosed (T.range : Set H) ∧ T.range = (T.adjoint).range := Iff.rfl

/-- A bounded Hilbert-space operator is an `EP` operator if and only if it has closed range and
the same kernel as its adjoint. -/
theorem isEPOperator_iff_ker_eq_ker_adjoint (T : H →L[𝕜] H) :
    T.IsEPOperator ↔ IsClosed (T.range : Set H) ∧ T.ker = (T.adjoint).ker := by
  constructor
  · rintro ⟨hcl, hr⟩
    refine ⟨hcl, ?_⟩
    have h1 : T.rangeᗮ = (T.adjoint).ker := T.orthogonal_range
    have h2 : (T.adjoint).rangeᗮ = T.ker := by
      simpa only [adjoint_adjoint] using (T.adjoint).orthogonal_range
    rw [← h2, ← hr, h1]
  · rintro ⟨hcl, hk⟩
    refine ⟨hcl, ?_⟩
    have hcl' : IsClosed ((T.adjoint).range : Set H) := (isClosed_range_adjoint_iff T).mpr hcl
    have hr1 : (T.adjoint).range = T.kerᗮ :=
      T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hcl
    have hr2 : T.range = (T.adjoint).kerᗮ := by
      simpa only [adjoint_adjoint] using
        (T.adjoint).range_adjoint_eq_orthogonal_ker_of_isClosed_range hcl'
    rw [hr2, hr1, hk]

/-- The adjoint of an `EP` operator is an `EP` operator. -/
theorem IsEPOperator.adjoint {T : H →L[𝕜] H} (hT : T.IsEPOperator) :
    (T.adjoint).IsEPOperator := by
  rw [isEPOperator_iff] at hT ⊢
  exact ⟨(isClosed_range_adjoint_iff T).mpr hT.1,
    by simpa only [adjoint_adjoint] using hT.2.symm⟩

/-- An operator is `EP` if and only if its adjoint is `EP`. -/
theorem isEPOperator_adjoint_iff (T : H →L[𝕜] H) :
    (T.adjoint).IsEPOperator ↔ T.IsEPOperator :=
  ⟨fun h ↦ by simpa only [adjoint_adjoint] using h.adjoint, IsEPOperator.adjoint⟩

/-- Every normal operator with closed range is an `EP` operator. -/
theorem _root_.IsStarNormal.isEPOperator_of_isClosed_range {T : H →L[𝕜] H}
    (hT : IsStarNormal T) (hcl : IsClosed (T.range : Set H)) : T.IsEPOperator := by
  rw [isEPOperator_iff_ker_eq_ker_adjoint]
  refine ⟨hcl, ?_⟩
  ext x
  simp only [LinearMap.mem_ker, coe_coe, ← norm_eq_zero (a := T x),
    ← norm_eq_zero (a := T.adjoint x), isStarNormal_iff_norm_eq_adjoint.mp hT x]

/-- Every invertible operator on a Hilbert space is an `EP` operator. -/
theorem _root_.IsUnit.isEPOperator {T : H →L[𝕜] H} (hT : IsUnit T) : T.IsEPOperator := by
  have hrT : T.range = ⊤ := LinearMap.range_eq_top.mpr (isUnit_iff_bijective.mp hT).2
  have hrA : (T.adjoint).range = ⊤ :=
    LinearMap.range_eq_top.mpr (isUnit_iff_bijective.mp (isUnit_adjoint_iff.mpr hT)).2
  exact ⟨by rw [hrT]; exact isClosed_univ, hrT.trans hrA.symm⟩

end StarParanormalAndEP

/-! ### Section 2: Classical Fine Spectrum Partition and Isolated Finite Eigenvalues -/

section FineSpectrum

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- The **point spectrum** `σ_p(T)` of `T : E →L[𝕜] E`: scalars `μ` with nontrivial
eigenspace `(T - μ • 1).ker ≠ ⊥`. -/
def pointSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ : 𝕜 | (T - μ • (1 : E →L[𝕜] E)).ker ≠ ⊥}

/-- Definitional unfolding of `ContinuousLinearMap.pointSpectrum`. -/
theorem pointSpectrum_def (T : E →L[𝕜] E) :
    pointSpectrum 𝕜 T = {μ : 𝕜 | (T - μ • (1 : E →L[𝕜] E)).ker ≠ ⊥} := (rfl)

/-- Membership in `pointSpectrum 𝕜 T`. -/
@[simp, grind =]
theorem mem_pointSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ pointSpectrum 𝕜 T ↔ (T - μ • (1 : E →L[𝕜] E)).ker ≠ ⊥ := Iff.rfl

/-- Membership in `pointSpectrum 𝕜 T` is equivalent to `Module.End.HasEigenvalue`. -/
theorem mem_pointSpectrum_iff_hasEigenvalue {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ pointSpectrum 𝕜 T ↔ Module.End.HasEigenvalue (T : Module.End 𝕜 E) μ := by
  rw [mem_pointSpectrum_iff, Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  have heq : (T - μ • (1 : E →L[𝕜] E)).ker =
      LinearMap.ker ((T : Module.End 𝕜 E) - μ • (1 : Module.End 𝕜 E)) := by
    ext x
    simp [LinearMap.mem_ker]
  rw [heq]

/-- The point spectrum is contained in the spectrum. -/
theorem pointSpectrum_subset_spectrum (T : E →L[𝕜] E) :
    pointSpectrum 𝕜 T ⊆ spectrum 𝕜 T := by
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hu
  have hu' : IsUnit (T - μ • (1 : E →L[𝕜] E)) := by
    simpa only [neg_sub] using hu.neg
  obtain ⟨v, hv⟩ := hu'
  have hinj : Function.Injective (T - μ • (1 : E →L[𝕜] E)) := by
    intro x y hxy
    have h1 := DFunLike.congr_fun v.inv_val x
    have h2 := DFunLike.congr_fun v.inv_val y
    change v.inv ((v : E →L[𝕜] E) x) = x at h1
    change v.inv ((v : E →L[𝕜] E) y) = y at h2
    rw [hv] at h1 h2
    rw [← h1, ← h2, hxy]
  exact hμ (LinearMap.ker_eq_bot.mpr hinj)

variable (𝕜) in
/-- The **residual spectrum** `σ_r(T)` of `T : E →L[𝕜] E`: values `μ ∈ spectrum 𝕜 T`
such that `T - μ • 1` is injective without dense range. -/
def residualSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ ∈ spectrum 𝕜 T | (T - μ • (1 : E →L[𝕜] E)).ker = ⊥ ∧
    (T - μ • (1 : E →L[𝕜] E)).range.topologicalClosure ≠ ⊤}

/-- Definitional unfolding of `ContinuousLinearMap.residualSpectrum`. -/
theorem residualSpectrum_def (T : E →L[𝕜] E) :
    residualSpectrum 𝕜 T =
      {μ ∈ spectrum 𝕜 T | (T - μ • (1 : E →L[𝕜] E)).ker = ⊥ ∧
        (T - μ • (1 : E →L[𝕜] E)).range.topologicalClosure ≠ ⊤} := (rfl)

/-- Membership in `residualSpectrum 𝕜 T`. -/
@[simp, grind =]
theorem mem_residualSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ residualSpectrum 𝕜 T ↔
      μ ∈ spectrum 𝕜 T ∧ (T - μ • (1 : E →L[𝕜] E)).ker = ⊥ ∧
        (T - μ • (1 : E →L[𝕜] E)).range.topologicalClosure ≠ ⊤ := Iff.rfl

/-- The residual spectrum is contained in the spectrum. -/
theorem residualSpectrum_subset_spectrum (T : E →L[𝕜] E) :
    residualSpectrum 𝕜 T ⊆ spectrum 𝕜 T := fun _ h ↦ h.1

variable (𝕜) in
/-- The **continuous spectrum** `σ_c(T)` of `T : E →L[𝕜] E`: spectral values
`μ ∈ spectrum 𝕜 T` such that `T - μ • 1` is injective with dense range. -/
def continuousSpectrum (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ ∈ spectrum 𝕜 T | (T - μ • (1 : E →L[𝕜] E)).ker = ⊥ ∧
    (T - μ • (1 : E →L[𝕜] E)).range.topologicalClosure = ⊤}

/-- Definitional unfolding of `ContinuousLinearMap.continuousSpectrum`. -/
theorem continuousSpectrum_def (T : E →L[𝕜] E) :
    continuousSpectrum 𝕜 T =
      {μ ∈ spectrum 𝕜 T | (T - μ • (1 : E →L[𝕜] E)).ker = ⊥ ∧
        (T - μ • (1 : E →L[𝕜] E)).range.topologicalClosure = ⊤} := (rfl)

/-- Membership in `continuousSpectrum 𝕜 T`. -/
@[simp, grind =]
theorem mem_continuousSpectrum_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ continuousSpectrum 𝕜 T ↔
      μ ∈ spectrum 𝕜 T ∧ (T - μ • (1 : E →L[𝕜] E)).ker = ⊥ ∧
        (T - μ • (1 : E →L[𝕜] E)).range.topologicalClosure = ⊤ := Iff.rfl

/-- The continuous spectrum is contained in the spectrum. -/
theorem continuousSpectrum_subset_spectrum (T : E →L[𝕜] E) :
    continuousSpectrum 𝕜 T ⊆ spectrum 𝕜 T := fun _ h ↦ h.1

/-- The point spectrum and residual spectrum are disjoint. -/
theorem disjoint_pointSpectrum_residualSpectrum (T : E →L[𝕜] E) :
    Disjoint (pointSpectrum 𝕜 T) (residualSpectrum 𝕜 T) :=
  Set.disjoint_left.mpr fun _ hp hr ↦ hp hr.2.1

/-- The point spectrum and continuous spectrum are disjoint. -/
theorem disjoint_pointSpectrum_continuousSpectrum (T : E →L[𝕜] E) :
    Disjoint (pointSpectrum 𝕜 T) (continuousSpectrum 𝕜 T) :=
  Set.disjoint_left.mpr fun _ hp hc ↦ hp hc.2.1

/-- The residual spectrum and continuous spectrum are disjoint. -/
theorem disjoint_residualSpectrum_continuousSpectrum (T : E →L[𝕜] E) :
    Disjoint (residualSpectrum 𝕜 T) (continuousSpectrum 𝕜 T) :=
  Set.disjoint_left.mpr fun _ hr hc ↦ hr.2.2 hc.2.2

/-- The point, residual, and continuous spectra partition `spectrum 𝕜 T`. -/
theorem pointSpectrum_union_residualSpectrum_union_continuousSpectrum (T : E →L[𝕜] E) :
    pointSpectrum 𝕜 T ∪ residualSpectrum 𝕜 T ∪ continuousSpectrum 𝕜 T =
      spectrum 𝕜 T := by
  ext μ
  simp only [Set.mem_union, mem_pointSpectrum_iff, mem_residualSpectrum_iff,
    mem_continuousSpectrum_iff]
  constructor
  · rintro ((hp | hr) | hc)
    · exact pointSpectrum_subset_spectrum T hp
    · exact hr.1
    · exact hc.1
  · intro hμ
    by_cases hk : (T - μ • (1 : E →L[𝕜] E)).ker = ⊥
    · by_cases hr : (T - μ • (1 : E →L[𝕜] E)).range.topologicalClosure = ⊤
      · exact Or.inr ⟨hμ, hk, hr⟩
      · exact Or.inl (Or.inr ⟨hμ, hk, hr⟩)
    · exact Or.inl (Or.inl hk)

/-- The continuous spectrum is the complement of `pointSpectrum 𝕜 T ∪ residualSpectrum 𝕜 T`
in `spectrum 𝕜 T`. -/
theorem continuousSpectrum_eq_spectrum_diff (T : E →L[𝕜] E) :
    continuousSpectrum 𝕜 T =
      spectrum 𝕜 T \ (pointSpectrum 𝕜 T ∪ residualSpectrum 𝕜 T) := by
  ext μ
  simp only [Set.mem_sdiff, Set.mem_union, mem_continuousSpectrum_iff,
    mem_pointSpectrum_iff, mem_residualSpectrum_iff]
  tauto

variable (𝕜) in
/-- The set `π₀₀(T)` of isolated eigenvalues of finite geometric multiplicity of
`T : E →L[𝕜] E`. -/
def isolatedFiniteEigenvalues (T : E →L[𝕜] E) : Set 𝕜 :=
  {μ ∈ spectrum 𝕜 T | ¬ AccPt μ (𝓟 (spectrum 𝕜 T)) ∧
    (T - μ • (1 : E →L[𝕜] E)).ker ≠ ⊥ ∧
    FiniteDimensional 𝕜 (T - μ • (1 : E →L[𝕜] E)).ker}

/-- Definitional unfolding of `ContinuousLinearMap.isolatedFiniteEigenvalues`. -/
theorem isolatedFiniteEigenvalues_def (T : E →L[𝕜] E) :
    isolatedFiniteEigenvalues 𝕜 T =
      {μ ∈ spectrum 𝕜 T | ¬ AccPt μ (𝓟 (spectrum 𝕜 T)) ∧
        (T - μ • (1 : E →L[𝕜] E)).ker ≠ ⊥ ∧
        FiniteDimensional 𝕜 (T - μ • (1 : E →L[𝕜] E)).ker} := (rfl)

/-- Membership in `isolatedFiniteEigenvalues 𝕜 T`. -/
@[simp, grind =]
theorem mem_isolatedFiniteEigenvalues_iff {T : E →L[𝕜] E} {μ : 𝕜} :
    μ ∈ isolatedFiniteEigenvalues 𝕜 T ↔
      μ ∈ spectrum 𝕜 T ∧ ¬ AccPt μ (𝓟 (spectrum 𝕜 T)) ∧
        (T - μ • (1 : E →L[𝕜] E)).ker ≠ ⊥ ∧
        FiniteDimensional 𝕜 (T - μ • (1 : E →L[𝕜] E)).ker := Iff.rfl

/-- Isolated finite-multiplicity eigenvalues lie in the point spectrum. -/
theorem isolatedFiniteEigenvalues_subset_pointSpectrum (T : E →L[𝕜] E) :
    isolatedFiniteEigenvalues 𝕜 T ⊆ pointSpectrum 𝕜 T := fun _ h ↦ h.2.2.1

/-- Isolated finite-multiplicity eigenvalues lie in the spectrum. -/
theorem isolatedFiniteEigenvalues_subset_spectrum (T : E →L[𝕜] E) :
    isolatedFiniteEigenvalues 𝕜 T ⊆ spectrum 𝕜 T := fun _ h ↦ h.1

/-- Nonzero point-spectrum symmetry of products: `σ_p(A * B) \ {0} = σ_p(B * A) \ {0}`. -/
theorem pointSpectrum_mul_diff_zero_comm (A B : E →L[𝕜] E) :
    pointSpectrum 𝕜 (A * B) \ {0} = pointSpectrum 𝕜 (B * A) \ {0} := by
  have hsub (X Y : E →L[𝕜] E) :
      pointSpectrum 𝕜 (X * Y) \ {0} ⊆ pointSpectrum 𝕜 (Y * X) \ {0} := by
    rintro μ ⟨hμ, hne⟩
    rw [Set.mem_singleton_iff] at hne
    refine ⟨?_, hne⟩
    rw [mem_pointSpectrum_iff] at hμ ⊢
    intro hbot
    apply hμ
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hXY : X (Y x) = μ • x := sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using hx)
    have hYx : Y x ∈ (Y * X - μ • (1 : E →L[𝕜] E)).ker := by
      rw [LinearMap.mem_ker]
      change Y (X (Y x)) - μ • Y x = 0
      rw [hXY, map_smul, sub_self]
    have hYx0 : Y x = 0 := (Submodule.mem_bot 𝕜).mp (hbot ▸ hYx)
    rw [hYx0, map_zero] at hXY
    exact (smul_eq_zero.mp hXY.symm).resolve_left hne
  exact Set.Subset.antisymm (hsub A B) (hsub B A)

/-- Nonzero point-spectrum symmetry for composition:
`σ_p(A ∘L B) \ {0} = σ_p(B ∘L A) \ {0}`. -/
theorem pointSpectrum_comp_diff_zero_comm (A B : E →L[𝕜] E) :
    pointSpectrum 𝕜 (A ∘L B) \ {0} = pointSpectrum 𝕜 (B ∘L A) \ {0} :=
  pointSpectrum_mul_diff_zero_comm A B

end FineSpectrum

section FineSpectrumHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- If `μ` lies in the residual spectrum of `T`, then `star μ` lies in the point spectrum of
`T.adjoint`. -/
theorem mem_pointSpectrum_adjoint_of_mem_residualSpectrum {T : H →L[𝕜] H} {μ : 𝕜}
    (hμ : μ ∈ residualSpectrum 𝕜 T) : star μ ∈ pointSpectrum 𝕜 T.adjoint := by
  rw [mem_residualSpectrum_iff] at hμ
  rw [mem_pointSpectrum_iff]
  have hadj : (T - μ • (1 : H →L[𝕜] H)).adjoint =
      T.adjoint - star μ • (1 : H →L[𝕜] H) := by
    change star (T - μ • (1 : H →L[𝕜] H)) = star T - star μ • 1
    simp [star_sub, star_smul]
  rw [← hadj, ← (T - μ • (1 : H →L[𝕜] H)).orthogonal_range]
  intro hbot
  exact hμ.2.2 (Submodule.topologicalClosure_eq_top_iff.mpr hbot)

/-- Every normal operator on a Hilbert space has empty residual spectrum. -/
theorem residualSpectrum_eq_empty_of_isStarNormal {T : H →L[𝕜] H} (hT : IsStarNormal T) :
    residualSpectrum 𝕜 T = ∅ := by
  ext μ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hμ
  have hsub_norm : IsStarNormal (T - μ • (1 : H →L[𝕜] H)) := ⟨by
    rw [star_sub, star_smul, star_one]
    exact (hT.star_comm_self.sub_right ((Commute.one_right _).smul_right μ)).sub_left
      (((Commute.one_left T).sub_right
        ((Commute.one_right _).smul_right μ)).smul_left (star μ))⟩
  have hker_eq :
      (T - μ • (1 : H →L[𝕜] H)).ker = ((T - μ • (1 : H →L[𝕜] H)).adjoint).ker := by
    ext x
    simp only [LinearMap.mem_ker, coe_coe,
      ← norm_eq_zero (a := (T - μ • (1 : H →L[𝕜] H)) x),
      ← norm_eq_zero (a := (T - μ • (1 : H →L[𝕜] H)).adjoint x),
      isStarNormal_iff_norm_eq_adjoint.mp hsub_norm x]
  have hbot : (T - μ • (1 : H →L[𝕜] H)).rangeᗮ = ⊥ := by
    rw [orthogonal_range, ← hker_eq, hμ.2.1]
  exact hμ.2.2 (Submodule.topologicalClosure_eq_top_iff.mpr hbot)

/-- Every self-adjoint operator on a Hilbert space has empty residual spectrum. -/
theorem residualSpectrum_eq_empty_of_isSelfAdjoint {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    residualSpectrum 𝕜 T = ∅ :=
  residualSpectrum_eq_empty_of_isStarNormal hT.isStarNormal

/-- For a normal operator on a Hilbert space,
`continuousSpectrum 𝕜 T = spectrum 𝕜 T \ pointSpectrum 𝕜 T`. -/
theorem continuousSpectrum_eq_spectrum_diff_pointSpectrum_of_isStarNormal {T : H →L[𝕜] H}
    (hT : IsStarNormal T) :
    continuousSpectrum 𝕜 T = spectrum 𝕜 T \ pointSpectrum 𝕜 T := by
  rw [continuousSpectrum_eq_spectrum_diff, residualSpectrum_eq_empty_of_isStarNormal hT,
    Set.union_empty]

/-- For a self-adjoint operator on a Hilbert space,
`continuousSpectrum 𝕜 T = spectrum 𝕜 T \ pointSpectrum 𝕜 T`. -/
theorem continuousSpectrum_eq_spectrum_diff_pointSpectrum_of_isSelfAdjoint {T : H →L[𝕜] H}
    (hT : IsSelfAdjoint T) :
    continuousSpectrum 𝕜 T = spectrum 𝕜 T \ pointSpectrum 𝕜 T :=
  continuousSpectrum_eq_spectrum_diff_pointSpectrum_of_isStarNormal hT.isStarNormal

/-- **Weyl's theorem** for self-adjoint operators in terms of `isolatedFiniteEigenvalues`:
`π₀₀(T) = σ(T) \ σ_ess(T)`. -/
theorem isolatedFiniteEigenvalues_eq_spectrum_diff_essentialSpectrum_of_isSelfAdjoint
    {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    isolatedFiniteEigenvalues 𝕜 T = spectrum 𝕜 T \ essentialSpectrum 𝕜 T := by
  ext μ
  rw [mem_isolatedFiniteEigenvalues_iff,
    mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hT]
  refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩,
    fun ⟨h1, h2, h4⟩ ↦ ⟨h1, h2, ?_, h4⟩⟩
  have hmem : μ ∈ spectrum 𝕜 T \ essentialSpectrum 𝕜 T :=
    (mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hT).mpr ⟨h1, h2, h4⟩
  exact Submodule.nontrivial_iff_ne_bot.mp
    (nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hT hmem)

end FineSpectrumHilbert

end ContinuousLinearMap

/-! ### Section 3: Nonzero Essential-Spectrum Symmetry of Products -/

namespace ContinuousLinearMap

section ProductEssentialSpectrum

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Nonzero essential-spectrum symmetry of products:
`essentialSpectrum 𝕜 (A * B) \ {0} = essentialSpectrum 𝕜 (B * A) \ {0}`. -/
theorem essentialSpectrum_mul_diff_zero_comm (A B : E →L[𝕜] E) :
    essentialSpectrum 𝕜 (A * B) \ {0} = essentialSpectrum 𝕜 (B * A) \ {0} := by
  rw [essentialSpectrum_eq_spectrum_calkinMk, essentialSpectrum_eq_spectrum_calkinMk,
    map_mul, map_mul]
  exact spectrum.nonzero_mul_comm (calkinMk 𝕜 E A) (calkinMk 𝕜 E B)

/-- Nonzero essential-spectrum symmetry for composition:
`essentialSpectrum 𝕜 (A ∘L B) \ {0} = essentialSpectrum 𝕜 (B ∘L A) \ {0}`. -/
theorem essentialSpectrum_comp_diff_zero_comm (A B : E →L[𝕜] E) :
    essentialSpectrum 𝕜 (A ∘L B) \ {0} = essentialSpectrum 𝕜 (B ∘L A) \ {0} :=
  essentialSpectrum_mul_diff_zero_comm A B

end ProductEssentialSpectrum

/-! ### Section 4: Quasinormal Polar Commutation and Reducing `|T|`-Eigenspaces -/

section QuasinormalPolar

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma isReducing_ker_sub_of_commute_isSelfAdjoint {S P : H →L[𝕜] H}
    (hP : IsSelfAdjoint P) (hSP : Commute S P) (μ : 𝕜) :
    ((P - μ • (1 : H →L[𝕜] H)).ker).IsReducing (S : Module.End 𝕜 H) := by
  have : CompleteSpace (P - μ • (1 : H →L[𝕜] H)).ker :=
    (P - μ • (1 : H →L[𝕜] H)).isClosed_ker.completeSpace_coe
  have hS_comm : Commute S (P - μ • (1 : H →L[𝕜] H)) :=
    hSP.sub_right ((Commute.one_right S).smul_right μ)
  have hSP' : Commute S.adjoint P := by
    have hstar := congrArg star hSP.eq
    rw [star_mul, star_mul, hP.star_eq, star_eq_adjoint] at hstar
    exact hstar.symm
  have hA_comm : Commute S.adjoint (P - μ • (1 : H →L[𝕜] H)) :=
    hSP'.sub_right ((Commute.one_right S.adjoint).smul_right μ)
  refine isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : (P - μ • (1 : H →L[𝕜] H)) x = 0 := LinearMap.mem_ker.mp hx
    change (P - μ • (1 : H →L[𝕜] H)) (S x) = 0
    have h := DFunLike.congr_fun hS_comm.eq.symm x
    change (P - μ • (1 : H →L[𝕜] H)) (S x) = S ((P - μ • (1 : H →L[𝕜] H)) x) at h
    rw [h, hx0, map_zero]
  · have hx0 : (P - μ • (1 : H →L[𝕜] H)) x = 0 := LinearMap.mem_ker.mp hx
    change (P - μ • (1 : H →L[𝕜] H)) (S.adjoint x) = 0
    have h := DFunLike.congr_fun hA_comm.eq.symm x
    change (P - μ • (1 : H →L[𝕜] H)) (S.adjoint x) =
      S.adjoint ((P - μ • (1 : H →L[𝕜] H)) x) at h
    rw [h, hx0, map_zero]

/-- A quasinormal operator commutes with its modulus `|T|`. -/
theorem IsQuasinormal.commute_modulus {T : H →L[𝕜] H} (hT : T.IsQuasinormal) :
    Commute T T.modulus :=
  T.commute_modulus_of_commute hT

/-- A bounded Hilbert-space operator `T` is quasinormal if and only if its polar factor `U`
commutes with its modulus `|T|`. -/
theorem isQuasinormal_iff_commute_polarFactor_modulus (T : H →L[𝕜] H) :
    T.IsQuasinormal ↔ Commute T.polarFactor T.modulus := by
  constructor
  · intro hT
    have hTP : Commute T T.modulus := hT.commute_modulus
    let D : H →L[𝕜] H := T.polarFactor * T.modulus - T.modulus * T.polarFactor
    have hdiff_range : (T.modulus.range : Set H) ⊆ {y : H | D y = 0} := by
      rintro _ ⟨x, rfl⟩
      change T.polarFactor (T.modulus (T.modulus x)) -
        T.modulus (T.polarFactor (T.modulus x)) = 0
      rw [T.polarFactor_modulus_apply, T.polarFactor_modulus_apply]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hTP.eq x)
    have hdiff_orth : ∀ y ∈ T.kerᗮ, D y = 0 := by
      intro y hy
      rw [← T.topologicalClosure_range_modulus] at hy
      exact closure_minimal hdiff_range
        (isClosed_eq D.continuous continuous_const) hy
    have hdiff_ker : ∀ y ∈ T.ker, D y = 0 := by
      intro y hy
      have hPy : T.modulus y = 0 := LinearMap.mem_ker.mp (T.ker_modulus.symm ▸ hy)
      have hUy : T.polarFactor y = 0 := T.polarFactor_apply_of_mem_ker hy
      change T.polarFactor (T.modulus y) - T.modulus (T.polarFactor y) = 0
      rw [hPy, hUy, map_zero, map_zero, sub_self]
    have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
    rw [Commute, SemiconjBy, ← sub_eq_zero]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change D x = 0
    have hsplit : x = T.ker.starProjection x + T.kerᗮ.starProjection x :=
      (Submodule.starProjection_add_starProjection_orthogonal x).symm
    rw [hsplit, map_add, hdiff_ker _ (T.ker.starProjection_apply_mem x),
      hdiff_orth _ (T.kerᗮ.starProjection_apply_mem x), add_zero]
  · intro hUP
    rw [isQuasinormal_iff]
    have hT_eq : T.polarFactor * T.modulus = T := T.polarFactor_comp_modulus
    have hG_eq : T.modulus * T.modulus = T.adjoint * T := T.modulus_comp_modulus
    have hcomm : Commute (T.polarFactor * T.modulus) (T.modulus * T.modulus) :=
      (hUP.mul_left (Commute.refl T.modulus)).mul_right
        (hUP.mul_left (Commute.refl T.modulus))
    rwa [hT_eq, hG_eq] at hcomm

/-- Every eigenspace `(T.modulus - μ • 1).ker` of the modulus reduces `T.modulus`. -/
theorem isReducing_modulus_ker_modulus_sub (T : H →L[𝕜] H) (μ : 𝕜) :
    ((T.modulus - μ • (1 : H →L[𝕜] H)).ker).IsReducing (T.modulus : Module.End 𝕜 H) :=
  isReducing_ker_sub_of_commute_isSelfAdjoint T.isSelfAdjoint_modulus (Commute.refl T.modulus) μ

/-- For a quasinormal operator `T`, every eigenspace `(T.modulus - μ • 1).ker` reduces `T`. -/
theorem IsQuasinormal.isReducing_ker_modulus_sub {T : H →L[𝕜] H} (hT : T.IsQuasinormal)
    (μ : 𝕜) :
    ((T.modulus - μ • (1 : H →L[𝕜] H)).ker).IsReducing (T : Module.End 𝕜 H) :=
  isReducing_ker_sub_of_commute_isSelfAdjoint T.isSelfAdjoint_modulus hT.commute_modulus μ

/-- For a quasinormal operator `T`, every eigenspace `(T.modulus - μ • 1).ker` reduces
`T.polarFactor`. -/
theorem IsQuasinormal.isReducing_polarFactor_ker_modulus_sub {T : H →L[𝕜] H}
    (hT : T.IsQuasinormal) (μ : 𝕜) :
    ((T.modulus - μ • (1 : H →L[𝕜] H)).ker).IsReducing
      (T.polarFactor : Module.End 𝕜 H) :=
  isReducing_ker_sub_of_commute_isSelfAdjoint T.isSelfAdjoint_modulus
    ((isQuasinormal_iff_commute_polarFactor_modulus T).mp hT) μ

end QuasinormalPolar

/-! ### Section 5: Hyponormal Operator Theory (Stampfli, Xia, Inverse, Compact/Finite-Dim, Lee) -/

section HyponormalTheory

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- The kernel of a hyponormal operator is contained in the kernel of its adjoint. -/
theorem IsHyponormal.ker_le_ker_adjoint {T : H →L[𝕜] H} (hT : T.IsHyponormal) :
    T.ker ≤ (T.adjoint).ker := by
  intro x hx
  have hx0 : T x = 0 := LinearMap.mem_ker.mp hx
  have hle : ‖T.adjoint x‖ ≤ ‖T x‖ := (isHyponormal_iff_norm_adjoint_le T).mp hT x
  rw [hx0, norm_zero] at hle
  exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hle)

/-- Shifting a bounded operator by a scalar multiple of the identity preserves hyponormality. -/
theorem isHyponormal_sub_smul_iff (T : H →L[𝕜] H) (c : 𝕜) :
    (T - c • (1 : H →L[𝕜] H)).IsHyponormal ↔ T.IsHyponormal := by
  have hcomm : (T - c • (1 : H →L[𝕜] H)).adjoint * (T - c • (1 : H →L[𝕜] H)) -
      (T - c • (1 : H →L[𝕜] H)) * (T - c • (1 : H →L[𝕜] H)).adjoint =
      T.adjoint * T - T * T.adjoint := by
    have hadj : (T - c • (1 : H →L[𝕜] H)).adjoint =
        T.adjoint - star c • (1 : H →L[𝕜] H) := by
      change star (T - c • (1 : H →L[𝕜] H)) = star T - star c • 1
      simp [star_sub, star_smul]
    rw [hadj]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [isHyponormal_iff, isHyponormal_iff, le_def, le_def, hcomm]

/-- Adding a scalar multiple of the identity preserves hyponormality. -/
theorem isHyponormal_add_smul_iff (T : H →L[𝕜] H) (c : 𝕜) :
    (T + c • (1 : H →L[𝕜] H)).IsHyponormal ↔ T.IsHyponormal := by
  simpa only [neg_smul, sub_neg_eq_add] using isHyponormal_sub_smul_iff T (-c)

/-- **Stampfli's eigenspace inclusion**: for a hyponormal operator `T`,
`(T - μ • 1).ker ≤ (T.adjoint - star μ • 1).ker`. -/
theorem IsHyponormal.ker_sub_le_ker_adjoint_sub {T : H →L[𝕜] H} (hT : T.IsHyponormal)
    (μ : 𝕜) :
    (T - μ • (1 : H →L[𝕜] H)).ker ≤
      (T.adjoint - star μ • (1 : H →L[𝕜] H)).ker := by
  have hsub : (T - μ • (1 : H →L[𝕜] H)).IsHyponormal :=
    (isHyponormal_sub_smul_iff T μ).mpr hT
  have hadj : (T - μ • (1 : H →L[𝕜] H)).adjoint =
      T.adjoint - star μ • (1 : H →L[𝕜] H) := by
    change star (T - μ • (1 : H →L[𝕜] H)) = star T - star μ • 1
    simp [star_sub, star_smul]
  simpa only [hadj] using hsub.ker_le_ker_adjoint

/-- If `T` is hyponormal and `T x = μ • x`, then `T.adjoint x = star μ • x`. -/
theorem IsHyponormal.adjoint_apply_eq_star_smul {T : H →L[𝕜] H} (hT : T.IsHyponormal)
    {x : H} {μ : 𝕜} (hx : T x = μ • x) : T.adjoint x = star μ • x := by
  have hx' : x ∈ (T - μ • (1 : H →L[𝕜] H)).ker := by
    rw [LinearMap.mem_ker]; change T x - μ • x = 0; rw [hx, sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hT.ker_sub_le_ker_adjoint_sub μ hx'))

/-- **Stampfli's eigenspace reduction theorem**: every eigenspace `(T - μ • 1).ker` of a
hyponormal operator `T` reduces `T`. -/
theorem IsHyponormal.isReducing_ker_sub {T : H →L[𝕜] H} (hT : T.IsHyponormal) (μ : 𝕜) :
    ((T - μ • (1 : H →L[𝕜] H)).ker).IsReducing (T : Module.End 𝕜 H) := by
  have : CompleteSpace (T - μ • (1 : H →L[𝕜] H)).ker :=
    (T - μ • (1 : H →L[𝕜] H)).isClosed_ker.completeSpace_coe
  refine isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hTx : T x = μ • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    change T x ∈ (T - μ • (1 : H →L[𝕜] H)).ker
    rw [hTx]
    exact (T - μ • (1 : H →L[𝕜] H)).ker.smul_mem μ hx
  · have hTx : T x = μ • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    change T.adjoint x ∈ (T - μ • (1 : H →L[𝕜] H)).ker
    rw [hT.adjoint_apply_eq_star_smul hTx]
    exact (T - μ • (1 : H →L[𝕜] H)).ker.smul_mem (star μ) hx

/-- On an eigenspace `(T - μ • 1).ker`, a hyponormal operator acts as scalar multiplication
`μ • 1`. -/
theorem IsHyponormal.restrict_ker_sub_eq_smul {T : H →L[𝕜] H} (hT : T.IsHyponormal)
    (μ : 𝕜) :
    T.restrict (hT.isReducing_ker_sub μ).mapsTo =
      μ • (1 : (T - μ • (1 : H →L[𝕜] H)).ker →L[𝕜]
        (T - μ • (1 : H →L[𝕜] H)).ker) := by
  ext x
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp x.property)

/-- The restriction of a hyponormal operator to any eigenspace `(T - μ • 1).ker` is normal. -/
theorem IsHyponormal.isStarNormal_restrict_ker_sub {T : H →L[𝕜] H} (hT : T.IsHyponormal)
    (μ : 𝕜) :
    IsStarNormal (T.restrict (hT.isReducing_ker_sub μ).mapsTo) := by
  have : CompleteSpace (T - μ • (1 : H →L[𝕜] H)).ker :=
    (T - μ • (1 : H →L[𝕜] H)).isClosed_ker.completeSpace_coe
  exact (IsScalarOperator.isScalarMultipleOfUnitary
    ⟨μ, hT.restrict_ker_sub_eq_smul μ⟩).isStarNormal

/-- The restriction of a hyponormal operator to the orthogonal complement of any eigenspace
`(T - μ • 1).ker` is hyponormal. -/
theorem IsHyponormal.restrict_orthogonal_ker_sub {T : H →L[𝕜] H} (hT : T.IsHyponormal)
    (μ : 𝕜) :
    (T.restrict (hT.isReducing_ker_sub μ).orthogonal_mapsTo).IsHyponormal := by
  have : CompleteSpace ((T - μ • (1 : H →L[𝕜] H)).ker)ᗮ :=
    ((T - μ • (1 : H →L[𝕜] H)).ker).isClosed_orthogonal.completeSpace_coe
  exact hT.restrict (hT.isReducing_ker_sub μ).orthogonal_mapsTo

/-- Every hyponormal operator is completely normaloid. -/
theorem IsHyponormal.isCompletelyNormaloid {T : H →L[𝕜] H} (hT : T.IsHyponormal) :
    T.IsCompletelyNormaloid :=
  ((hT.isParanormal.isKParanormal le_rfl).isHereditarilyNormaloid).isCompletelyNormaloid

/-- **Ando--Berberian--Stampfli theorem (compact case)**: every compact hyponormal operator on a
complex Hilbert space is normal. -/
theorem IsHyponormal.isStarNormal_of_isCompactOperator {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {T : H' →L[ℂ] H'} (hT : T.IsHyponormal)
    (hc : IsCompactOperator T) : IsStarNormal T :=
  hT.isCompletelyNormaloid.isStarNormal_of_isCompactOperator hc

/-- **Ando--Berberian--Stampfli theorem (finite-dimensional case)**: every hyponormal operator on
a finite-dimensional complex Hilbert space is normal. -/
theorem IsHyponormal.isStarNormal_of_finiteDimensional {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] [FiniteDimensional ℂ H'] {T : H' →L[ℂ] H'}
    (hT : T.IsHyponormal) : IsStarNormal T :=
  hT.isCompletelyNormaloid.isStarNormal_of_finiteDimensional

/-- **Inverse of an invertible hyponormal operator**: if `u` is a unit in `H →L[𝕜] H` and
`u` is hyponormal, then `u⁻¹` is hyponormal. -/
theorem IsHyponormal.inv_units {u : (H →L[𝕜] H)ˣ} (h : (u : H →L[𝕜] H).IsHyponormal) :
    ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H).IsHyponormal := by
  set T : H →L[𝕜] H := (u : H →L[𝕜] H)
  set S : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  set C : H →L[𝕜] H := T.adjoint ∘L S
  have hTS : T ∘L S = 1 := u.mul_inv
  have hC_norm : ‖C‖ ≤ 1 := opNorm_le_bound C zero_le_one fun y ↦ by
    have h1 : ‖T.adjoint (S y)‖ ≤ ‖T (S y)‖ :=
      (isHyponormal_iff_norm_adjoint_le T).mp h (S y)
    have h2 : T (S y) = y := DFunLike.congr_fun hTS y
    simpa only [C, comp_apply, h2, one_mul] using h1
  have hCa_norm : ‖C.adjoint‖ ≤ 1 := by rwa [adjoint.norm_map]
  have hCaS : C.adjoint ∘L S = S.adjoint := by
    rw [show C.adjoint = S.adjoint ∘L T by simp [C, adjoint_comp], comp_assoc, hTS,
      one_def, comp_id]
  rw [isHyponormal_iff_norm_adjoint_le]
  intro w
  calc ‖S.adjoint w‖ = ‖C.adjoint (S w)‖ := by rw [← hCaS, comp_apply]
    _ ≤ ‖C.adjoint‖ * ‖S w‖ := C.adjoint.le_opNorm (S w)
    _ ≤ 1 * ‖S w‖ := mul_le_mul_of_nonneg_right hCa_norm (norm_nonneg _)
    _ = ‖S w‖ := one_mul _

/-- The `Ring.inverse` of any hyponormal operator is hyponormal. -/
theorem IsHyponormal.ringInverse {T : H →L[𝕜] H} (hT : T.IsHyponormal) :
    (Ring.inverse T).IsHyponormal := by
  by_cases hu : IsUnit T
  · obtain ⟨u, rfl⟩ := hu
    rw [Ring.inverse_unit]
    exact hT.inv_units
  · rw [Ring.inverse_non_unit T hu, isHyponormal_iff, map_zero, mul_zero]

/-! #### Xia's Canonical Isometric Factorization -/

/-- **Xia's canonical isometric extension** of the polar factor of `T : H →L[𝕜] H`:
`V = T.polarFactor + T.ker.starProjection`. When `T` is hyponormal, `V` is an isometry
satisfying `V ∘L |T| = T`. -/
noncomputable def hyponormalIsometry (T : H →L[𝕜] H) : H →L[𝕜] H :=
  let _ : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  T.polarFactor + T.ker.starProjection

/-- Definitional unfolding of `ContinuousLinearMap.hyponormalIsometry`. -/
theorem hyponormalIsometry_def (T : H →L[𝕜] H) [T.ker.HasOrthogonalProjection] :
    T.hyponormalIsometry = T.polarFactor + T.ker.starProjection := by
  rw [hyponormalIsometry]

/-- Xia's isometric factorization: `T.hyponormalIsometry ∘L T.modulus = T`. -/
@[simp]
theorem hyponormalIsometry_comp_modulus (T : H →L[𝕜] H) :
    T.hyponormalIsometry ∘L T.modulus = T := by
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  rw [hyponormalIsometry_def, add_comp, polarFactor_comp_modulus]
  suffices h : T.ker.starProjection ∘L T.modulus = 0 by rw [h, add_zero]
  ext x
  have hmem : T.modulus x ∈ T.kerᗮ := by
    rw [← T.topologicalClosure_range_modulus]
    exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  exact (T.ker.starProjection_apply_eq_zero_iff).mpr hmem

/-- `T.hyponormalIsometry` fixes every vector in `T.ker`. -/
@[simp]
theorem hyponormalIsometry_apply_of_mem_ker (T : H →L[𝕜] H) {x : H} (hx : x ∈ T.ker) :
    T.hyponormalIsometry x = x := by
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  rw [hyponormalIsometry_def, add_apply, T.polarFactor_apply_of_mem_ker hx, zero_add,
    Submodule.starProjection_eq_self_iff.mpr hx]

/-- `T.hyponormalIsometry` agrees with `T.polarFactor` on `T.kerᗮ`. -/
theorem hyponormalIsometry_apply_of_mem_ker_orthogonal (T : H →L[𝕜] H) {x : H}
    (hx : x ∈ T.kerᗮ) :
    T.hyponormalIsometry x = T.polarFactor x := by
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  rw [hyponormalIsometry_def, add_apply,
    (T.ker.starProjection_apply_eq_zero_iff).mpr hx, add_zero]

/-- For a hyponormal operator `T`, `T.hyponormalIsometry` preserves norms on all of `H`. -/
theorem IsHyponormal.norm_hyponormalIsometry_apply {T : H →L[𝕜] H} (hT : T.IsHyponormal)
    (x : H) :
    ‖T.hyponormalIsometry x‖ = ‖x‖ := by
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let x₁ : H := T.ker.starProjection x
  let x₂ : H := T.kerᗮ.starProjection x
  have hx₁ : x₁ ∈ T.ker := T.ker.starProjection_apply_mem x
  have hx₂ : x₂ ∈ T.kerᗮ := T.kerᗮ.starProjection_apply_mem x
  have hx : x = x₁ + x₂ := (Submodule.starProjection_add_starProjection_orthogonal x).symm
  have hVx : T.hyponormalIsometry x = x₁ + T.polarFactor x₂ := by
    rw [hx, map_add, T.hyponormalIsometry_apply_of_mem_ker hx₁,
      T.hyponormalIsometry_apply_of_mem_ker_orthogonal hx₂]
  have horth_x : ⟪x₁, x₂⟫_𝕜 = 0 := (T.ker.mem_orthogonal x₂).mp hx₂ x₁ hx₁
  have horth_V : ⟪x₁, T.polarFactor x₂⟫_𝕜 = 0 := by
    have hkerA : x₁ ∈ (T.adjoint).ker := hT.ker_le_ker_adjoint hx₁
    rw [← T.orthogonal_range, ← Submodule.orthogonal_closure, ← T.range_polarFactor] at hkerA
    rw [← inner_conj_symm, hkerA (T.polarFactor x₂) ⟨x₂, rfl⟩, map_zero]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsq1 :
      ‖x₁ + T.polarFactor x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖T.polarFactor x₂‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x₁ _ horth_V
  rw [hVx, hsq1, T.norm_polarFactor_apply hx₂]
  conv_rhs => rw [hx]
  simpa only [sq] using
    (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x₁ x₂ horth_x).symm

/-- For a hyponormal operator `T`, `T.hyponormalIsometry` is an isometry. -/
theorem IsHyponormal.isometry_hyponormalIsometry {T : H →L[𝕜] H} (hT : T.IsHyponormal) :
    Isometry T.hyponormalIsometry :=
  AddMonoidHomClass.isometry_of_norm T.hyponormalIsometry hT.norm_hyponormalIsometry_apply

/-- For a hyponormal operator `T`, `T.hyponormalIsometry` bundled as a `LinearIsometry`. -/
noncomputable def IsHyponormal.hyponormalLinearIsometry {T : H →L[𝕜] H}
    (hT : T.IsHyponormal) : H →ₗᵢ[𝕜] H :=
  ⟨T.hyponormalIsometry.toLinearMap, hT.norm_hyponormalIsometry_apply⟩

/-- Evaluation of `IsHyponormal.hyponormalLinearIsometry`. -/
@[simp]
theorem IsHyponormal.hyponormalLinearIsometry_apply {T : H →L[𝕜] H}
    (hT : T.IsHyponormal) (x : H) :
    hT.hyponormalLinearIsometry x = T.hyponormalIsometry x := (rfl)

/-- Coercion of `IsHyponormal.hyponormalLinearIsometry` to a continuous linear map. -/
@[simp]
theorem IsHyponormal.coe_hyponormalLinearIsometry {T : H →L[𝕜] H} (hT : T.IsHyponormal) :
    hT.hyponormalLinearIsometry.toContinuousLinearMap = T.hyponormalIsometry := (rfl)

/-- For a hyponormal operator `T`, `V† ∘L V = 1` where `V = T.hyponormalIsometry`. -/
theorem IsHyponormal.adjoint_hyponormalIsometry_comp_self {T : H →L[𝕜] H}
    (hT : T.IsHyponormal) :
    T.hyponormalIsometry.adjoint ∘L T.hyponormalIsometry = 1 := by
  ext x
  refine ext_inner_right 𝕜 fun y ↦ ?_
  rw [comp_apply, adjoint_inner_left, one_apply_eq_self]
  exact hT.hyponormalLinearIsometry.inner_map_map x y

/-- If `T` is hyponormal and `T.ker = (T.adjoint).ker`, then Xia's isometric factor
`T.hyponormalIsometry` is unitary. -/
theorem IsHyponormal.mem_unitary_hyponormalIsometry_of_ker_eq_ker_adjoint {T : H →L[𝕜] H}
    (hT : T.IsHyponormal) (hker : T.ker = (T.adjoint).ker) :
    T.hyponormalIsometry ∈ unitary (H →L[𝕜] H) := by
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  have hleft : star T.hyponormalIsometry * T.hyponormalIsometry = 1 := by
    rw [star_eq_adjoint, mul_def, hT.adjoint_hyponormalIsometry_comp_self]
  have hUP : T.polarFactor ∘L T.ker.starProjection = 0 := by
    ext x
    exact T.polarFactor_apply_of_mem_ker (T.ker.starProjection_apply_mem x)
  have hPUa : T.ker.starProjection ∘L T.polarFactor.adjoint = 0 := by
    have h := congrArg adjoint hUP
    simpa only [adjoint_comp, map_zero,
      (isSelfAdjoint_starProjection T.ker).adjoint_eq] using h
  have hcl_eq : T.range.topologicalClosure = T.kerᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, T.orthogonal_range, ← hker]
  have hright : T.hyponormalIsometry * star T.hyponormalIsometry = 1 := by
    rw [star_eq_adjoint, mul_def, hyponormalIsometry_def, map_add,
      (isSelfAdjoint_starProjection T.ker).adjoint_eq, comp_add, add_comp, add_comp,
      T.polarFactor_comp_adjoint_polarFactor, hUP, hPUa, zero_add, add_zero]
    have hPsq : T.ker.starProjection ∘L T.ker.starProjection = T.ker.starProjection :=
      Submodule.isIdempotentElem_starProjection T.ker
    rw [hPsq]
    ext x
    have hproj : T.range.topologicalClosure.starProjection x =
        T.kerᗮ.starProjection x := by
      refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun y hy ↦ ?_).symm
      · rw [← hcl_eq]; exact T.range.topologicalClosure.starProjection_apply_mem x
      · rw [← hcl_eq] at hy
        exact Submodule.starProjection_inner_eq_zero x y hy
    rw [add_apply, hproj, one_apply_eq_self, add_comm]
    exact Submodule.starProjection_add_starProjection_orthogonal x
  exact Unitary.mem_iff.mpr ⟨hleft, hright⟩

/-! #### Lee's Norm-Attaining Eigenspace Invariance and Finite-Dimensional Reduction -/

section LeeReduction

attribute [local instance] realAlgebra realIsScalarTower

private lemma modulus_apply_eq_norm_smul_of_norm_apply_eq {P : H →L[𝕜] H} (hP : P.IsPositive)
    {c : ℝ} (hc : 0 < c) (hnorm : ‖P‖ ≤ c) {y : H} (hy : ‖P y‖ = c * ‖y‖) :
    P y = (c : 𝕜) • y := by
  let Q : H →L[𝕜] H := (c ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - P ∘L P
  have hQ_sa : IsSelfAdjoint Q := by
    change star ((c ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - P * P) =
      (c ^ 2 : 𝕜) • (1 : H →L[𝕜] H) - P * P
    rw [star_sub, star_smul, star_one, star_mul, hP.isSelfAdjoint.star_eq,
      show star ((c ^ 2 : 𝕜)) = (c ^ 2 : 𝕜) by
        rw [← RCLike.ofReal_pow, RCLike.star_def, RCLike.conj_ofReal]]
  have hQ_inner (z : H) :
      ⟪Q z, z⟫_𝕜 = ((c ^ 2 * ‖z‖ ^ 2 - ‖P z‖ ^ 2 : ℝ) : 𝕜) := by
    change ⟪(c ^ 2 : 𝕜) • z - P (P z), z⟫_𝕜 = _
    rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K,
      ← hP.isSelfAdjoint.adjoint_eq, adjoint_inner_left, hP.isSelfAdjoint.adjoint_eq,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_pow,
      RCLike.ofReal_pow, RCLike.ofReal_pow]
    simp [RCLike.conj_ofReal]
  have hQ_pos : 0 ≤ Q := by
    rw [nonneg_iff_isPositive, isPositive_iff']
    refine ⟨hQ_sa, fun z ↦ ?_⟩
    rw [hQ_inner z, RCLike.ofReal_nonneg, sub_nonneg]
    have hPz : ‖P z‖ ≤ c * ‖z‖ :=
      (P.le_opNorm z).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg z))
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _))).mpr hPz
  let S : H →L[𝕜] H := CFC.sqrt Q
  have hS_sa : IsSelfAdjoint S := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Q)).isSelfAdjoint
  have hSS : S ∘L S = Q := CFC.sqrt_mul_sqrt_self Q hQ_pos
  have hSy : S y = 0 := by
    refine inner_self_eq_zero (𝕜 := 𝕜).mp ?_
    calc ⟪S y, S y⟫_𝕜 = ⟪y, S.adjoint (S y)⟫_𝕜 := (adjoint_inner_right S y (S y)).symm
      _ = ⟪y, Q y⟫_𝕜 := by rw [hS_sa.adjoint_eq, ← comp_apply, hSS]
      _ = (starRingEnd 𝕜) ⟪Q y, y⟫_𝕜 := (inner_conj_symm y (Q y)).symm
      _ = 0 := by rw [hQ_inner y, hy, mul_pow, sub_self, RCLike.ofReal_zero, map_zero]
  have hQy : Q y = 0 := by rw [← hSS, comp_apply, hSy, map_zero]
  have hPPy : P (P y) = (c ^ 2 : 𝕜) • y := (sub_eq_zero.mp hQy).symm
  let w : H := P y - (c : 𝕜) • y
  have hw_eq : (P + (c : 𝕜) • (1 : H →L[𝕜] H)) w = 0 := by
    change P (P y - (c : 𝕜) • y) + (c : 𝕜) • (P y - (c : 𝕜) • y) = 0
    rw [map_sub, map_smul, smul_sub, smul_smul, ← sq, hPPy]
    abel
  have hinner0 : ⟪P w, w⟫_𝕜 + (c : 𝕜) * (‖w‖ : 𝕜) ^ 2 = 0 := by
    have h1 : ⟪(P + (c : 𝕜) • (1 : H →L[𝕜] H)) w, w⟫_𝕜 = 0 := by
      rw [hw_eq, inner_zero_left]
    rw [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_smul_left,
      inner_self_eq_norm_sq_to_K, RCLike.conj_ofReal] at h1
    exact h1
  have hre : RCLike.re ⟪P w, w⟫_𝕜 + c * ‖w‖ ^ 2 = 0 := by
    have h := congrArg RCLike.re hinner0
    rw [map_add, map_zero, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re] at h
    exact h
  have hPw_nonneg : 0 ≤ RCLike.re ⟪P w, w⟫_𝕜 := hP.re_inner_nonneg_left w
  have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖w‖]))
  exact sub_eq_zero.mp hw0

private lemma mem_ker_orthogonal_of_mem_ker_modulus_sub_norm {T : H →L[𝕜] H}
    (hT0 : ‖T‖ ≠ 0) {x : H}
    (hx : x ∈ (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker) :
    x ∈ T.kerᗮ := by
  have hPx : T.modulus x = (‖T‖ : 𝕜) • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  rw [← T.topologicalClosure_range_modulus]
  apply Submodule.le_topologicalClosure
  refine ⟨(‖T‖ : 𝕜)⁻¹ • x, ?_⟩
  change T.modulus ((‖T‖ : 𝕜)⁻¹ • x) = x
  rw [map_smul, hPx, smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hT0), one_smul]

/-- On the norm-attaining eigenspace `(T.modulus - ‖T‖ • 1).ker`,
`T x = (‖T‖ : 𝕜) • T.polarFactor x`. -/
theorem IsHyponormal.apply_eq_norm_smul_polarFactor {T : H →L[𝕜] H}
    {x : H} (hx : x ∈ (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker) :
    T x = (‖T‖ : 𝕜) • T.polarFactor x := by
  have hPx : T.modulus x = (‖T‖ : 𝕜) • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  rw [← T.polarFactor_modulus_apply x, hPx, map_smul]

/-- On the norm-attaining eigenspace `(T.modulus - ‖T‖ • 1).ker`,
`T.adjoint (T.polarFactor x) = (‖T‖ : 𝕜) • x`. -/
theorem IsHyponormal.adjoint_apply_polarFactor_eq_norm_smul {T : H →L[𝕜] H}
    {x : H} (hx : x ∈ (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker) :
    T.adjoint (T.polarFactor x) = (‖T‖ : 𝕜) • x := by
  by_cases hT0 : ‖T‖ = 0
  · have hTeq : T = 0 := norm_eq_zero.mp hT0
    simp [hTeq]
  · have hPx : T.modulus x = (‖T‖ : 𝕜) • x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
    have hx_orth : x ∈ T.kerᗮ := mem_ker_orthogonal_of_mem_ker_modulus_sub_norm hT0 hx
    have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
    have hUU : T.polarFactor.adjoint (T.polarFactor x) = x := by
      have h1 := DFunLike.congr_fun T.adjoint_polarFactor_comp_polarFactor x
      rw [comp_apply] at h1
      rw [h1, Submodule.starProjection_eq_self_iff.mpr hx_orth]
    rw [← T.modulus_apply_adjoint_polarFactor_apply, hUU, hPx]

/-- **Lee's theorem (polar factor invariance)**: for a hyponormal operator `T`, the norm-attaining
eigenspace `(T.modulus - ‖T‖ • 1).ker` is invariant under `T.polarFactor`. -/
theorem IsHyponormal.polarFactor_mem_ker_modulus_sub_norm {T : H →L[𝕜] H} (hT : T.IsHyponormal)
    {x : H} (hx : x ∈ (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker) :
    T.polarFactor x ∈ (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker := by
  by_cases hT0 : ‖T‖ = 0
  · have hTeq : T = 0 := norm_eq_zero.mp hT0
    simp [hTeq]
  · have hpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    have hx_orth : x ∈ T.kerᗮ := mem_ker_orthogonal_of_mem_ker_modulus_sub_norm hT0 hx
    have hnorm_y : ‖T.polarFactor x‖ = ‖x‖ := T.norm_polarFactor_apply hx_orth
    have hnorm_Py : ‖T.modulus (T.polarFactor x)‖ = ‖T‖ * ‖T.polarFactor x‖ := by
      refine le_antisymm ?_ ?_
      · calc ‖T.modulus (T.polarFactor x)‖ ≤ ‖T.modulus‖ * ‖T.polarFactor x‖ :=
              T.modulus.le_opNorm _
          _ = ‖T‖ * ‖T.polarFactor x‖ := by rw [T.norm_modulus]
      · calc ‖T‖ * ‖T.polarFactor x‖ = ‖(‖T‖ : 𝕜) • x‖ := by
              rw [hnorm_y, norm_smul, RCLike.norm_ofReal, abs_norm]
          _ = ‖T.adjoint (T.polarFactor x)‖ := by
              rw [IsHyponormal.adjoint_apply_polarFactor_eq_norm_smul hx]
          _ ≤ ‖T (T.polarFactor x)‖ := (isHyponormal_iff_norm_adjoint_le T).mp hT _
          _ = ‖T.modulus (T.polarFactor x)‖ := (T.norm_modulus_apply _).symm
    have heq := modulus_apply_eq_norm_smul_of_norm_apply_eq T.isPositive_modulus hpos
      T.norm_modulus.le hnorm_Py
    rw [LinearMap.mem_ker]
    change T.modulus (T.polarFactor x) - (‖T‖ : 𝕜) • T.polarFactor x = 0
    rw [heq, sub_self]

/-- **Lee's theorem (`T`-invariance)**: for a hyponormal operator `T`,
`(T.modulus - ‖T‖ • 1).ker` is invariant under `T`. -/
theorem IsHyponormal.apply_mem_ker_modulus_sub_norm {T : H →L[𝕜] H} (hT : T.IsHyponormal)
    {x : H} (hx : x ∈ (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker) :
    T x ∈ (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker := by
  rw [IsHyponormal.apply_eq_norm_smul_polarFactor hx]
  exact (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker.smul_mem (‖T‖ : 𝕜)
    (hT.polarFactor_mem_ker_modulus_sub_norm hx)

/-- **Lee's theorem (`hyponormalIsometry`-invariance)**: for a hyponormal operator `T`,
`(T.modulus - ‖T‖ • 1).ker` is invariant under `T.hyponormalIsometry`. -/
theorem IsHyponormal.hyponormalIsometry_mem_ker_modulus_sub_norm {T : H →L[𝕜] H}
    (hT : T.IsHyponormal)
    {x : H} (hx : x ∈ (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker) :
    T.hyponormalIsometry x ∈ (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker := by
  by_cases hT0 : ‖T‖ = 0
  · have hTeq : T = 0 := norm_eq_zero.mp hT0
    simp [hTeq]
  · have hx_orth : x ∈ T.kerᗮ := mem_ker_orthogonal_of_mem_ker_modulus_sub_norm hT0 hx
    rw [T.hyponormalIsometry_apply_of_mem_ker_orthogonal hx_orth]
    exact hT.polarFactor_mem_ker_modulus_sub_norm hx

/-- **Lee's theorem (unitary polar factor on finite-dimensional norm-attaining eigenspace)**:
for a nonzero hyponormal operator `T`, if `M = (T.modulus - ‖T‖ • 1).ker` is
finite-dimensional, then `T.polarFactor` restricted to `M` is unitary. -/
theorem IsHyponormal.restrict_polarFactor_mem_unitary_of_finiteDimensional {T : H →L[𝕜] H}
    (hT : T.IsHyponormal) (hpos : 0 < ‖T‖)
    [FiniteDimensional 𝕜 (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker] :
    T.polarFactor.restrict (fun _ hx ↦ hT.polarFactor_mem_ker_modulus_sub_norm hx) ∈
      unitary ((T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker →L[𝕜]
        (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker) := by
  let M : Submodule 𝕜 H := (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker
  have : CompleteSpace M :=
    (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).isClosed_ker.completeSpace_coe
  let U_M : M →L[𝕜] M :=
    T.polarFactor.restrict (fun _ hx ↦ hT.polarFactor_mem_ker_modulus_sub_norm hx)
  have hnorm : ∀ x : M, ‖U_M x‖ = ‖x‖ := fun x ↦
    T.norm_polarFactor_apply (mem_ker_orthogonal_of_mem_ker_modulus_sub_norm hpos.ne' x.property)
  let f : M →ₗᵢ[𝕜] M := ⟨U_M.toLinearMap, hnorm⟩
  have hbij : Function.Bijective U_M :=
    ⟨f.injective, LinearMap.injective_iff_surjective.mp f.injective⟩
  refine IsUnit.mem_unitary_of_star_mul_self (isUnit_iff_bijective.mpr hbij) ?_
  rw [star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right 𝕜 fun y : M ↦ ?_
  change ⟪U_M.adjoint (U_M x), y⟫_𝕜 = ⟪x, y⟫_𝕜
  rw [adjoint_inner_left]
  exact f.inner_map_map x y

/-- **Lee's theorem (unitary `hyponormalIsometry` on finite-dimensional norm-attaining
eigenspace)**: for a nonzero hyponormal operator `T`, if `M = (T.modulus - ‖T‖ • 1).ker` is
finite-dimensional, then `T.hyponormalIsometry` restricted to `M` is unitary. -/
theorem IsHyponormal.restrict_hyponormalIsometry_mem_unitary_of_finiteDimensional
    {T : H →L[𝕜] H} (hT : T.IsHyponormal) (hpos : 0 < ‖T‖)
    [FiniteDimensional 𝕜 (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker] :
    T.hyponormalIsometry.restrict
        (fun _ hx ↦ hT.hyponormalIsometry_mem_ker_modulus_sub_norm hx) ∈
      unitary ((T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker →L[𝕜]
        (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker) := by
  have heq : T.hyponormalIsometry.restrict
      (fun _ hx ↦ hT.hyponormalIsometry_mem_ker_modulus_sub_norm hx) =
      T.polarFactor.restrict (fun _ hx ↦ hT.polarFactor_mem_ker_modulus_sub_norm hx) := by
    ext x
    exact T.hyponormalIsometry_apply_of_mem_ker_orthogonal
      (mem_ker_orthogonal_of_mem_ker_modulus_sub_norm hpos.ne' x.property)
  rw [heq]
  exact hT.restrict_polarFactor_mem_unitary_of_finiteDimensional hpos

/-- **Lee's theorem (finite-dimensional reduction)**: for a hyponormal operator `T`, if the
norm-attaining eigenspace `M = (T.modulus - ‖T‖ • 1).ker` is finite-dimensional, then `M`
reduces `T`. -/
theorem IsHyponormal.isReducing_ker_modulus_sub_norm_of_finiteDimensional {T : H →L[𝕜] H}
    (hT : T.IsHyponormal)
    [FiniteDimensional 𝕜 (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker] :
    ((T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker).IsReducing
      (T : Module.End 𝕜 H) := by
  by_cases hT0 : ‖T‖ = 0
  · have hTeq : T = 0 := norm_eq_zero.mp hT0
    have htop : (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker = ⊤ := by simp [hTeq]
    rw [htop]
    exact Submodule.isReducing_top
  · have hpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    have : CompleteSpace (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker :=
      (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).isClosed_ker.completeSpace_coe
    refine isReducing_iff_mem_invtSubmodule_adjoint.mpr
      ⟨fun _ hx ↦ hT.apply_mem_ker_modulus_sub_norm hx, fun y hy ↦ ?_⟩
    let u_pol : unitary ((T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker →L[𝕜]
        (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker) :=
      ⟨_, hT.restrict_polarFactor_mem_unitary_of_finiteDimensional hpos⟩
    have hunit : IsUnit (T.polarFactor.restrict
        (fun _ hx ↦ hT.polarFactor_mem_ker_modulus_sub_norm hx)) :=
      Unitary.isUnit_coe (U := u_pol)
    obtain ⟨x, hx⟩ := (isUnit_iff_bijective.mp hunit).2 ⟨y, hy⟩
    have hUx : T.polarFactor (x : H) = y := congrArg Subtype.val hx
    change T.adjoint y ∈ (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker
    rw [← hUx, IsHyponormal.adjoint_apply_polarFactor_eq_norm_smul x.property]
    exact (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker.smul_mem (‖T‖ : 𝕜) x.property

/-- On the norm-attaining eigenspace `M = (T.modulus - ‖T‖ • 1).ker`, a hyponormal
operator `T` restricts to `(‖T‖ : 𝕜)` times the restricted polar factor. -/
theorem IsHyponormal.restrict_eq_norm_smul_polarFactor_of_finiteDimensional {T : H →L[𝕜] H}
    (hT : T.IsHyponormal) :
    T.restrict (fun _ hx ↦ hT.apply_mem_ker_modulus_sub_norm hx) =
      (‖T‖ : 𝕜) • T.polarFactor.restrict
        (fun _ hx ↦ hT.polarFactor_mem_ker_modulus_sub_norm hx) := by
  ext x
  exact IsHyponormal.apply_eq_norm_smul_polarFactor x.property

/-- **Lee's theorem (normality on finite-dimensional norm-attaining eigenspace)**: if `T` is
hyponormal and `M = (T.modulus - ‖T‖ • 1).ker` is finite-dimensional, then `T|_M` is a scalar
multiple of a unitary operator and hence normal. -/
theorem IsHyponormal.isStarNormal_restrict_ker_modulus_sub_norm_of_finiteDimensional
    {T : H →L[𝕜] H} (hT : T.IsHyponormal)
    [FiniteDimensional 𝕜 (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker] :
    IsStarNormal (T.restrict (fun _ hx ↦ hT.apply_mem_ker_modulus_sub_norm hx)) := by
  have : CompleteSpace (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).ker :=
    (T.modulus - (‖T‖ : 𝕜) • (1 : H →L[𝕜] H)).isClosed_ker.completeSpace_coe
  by_cases hT0 : ‖T‖ = 0
  · have hTeq : T = 0 := norm_eq_zero.mp hT0
    have hzero : T.restrict (fun _ hx ↦ hT.apply_mem_ker_modulus_sub_norm hx) = 0 := by
      ext x
      change (T (x : H) : H) = 0
      simp [hTeq]
    rw [hzero]
    infer_instance
  · have hpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    have hsmu : (T.restrict
        (fun _ hx ↦ hT.apply_mem_ker_modulus_sub_norm hx)).IsScalarMultipleOfUnitary :=
      ⟨(‖T‖ : 𝕜), ⟨_, hT.restrict_polarFactor_mem_unitary_of_finiteDimensional hpos⟩,
        hT.restrict_eq_norm_smul_polarFactor_of_finiteDimensional⟩
    exact hsmu.isStarNormal

end LeeReduction

end HyponormalTheory

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `reflection2Op` is `*-paranormal` (positive witness for `IsStarParanormal`). -/
theorem isStarParanormal_reflection2Op : reflection2Op.IsStarParanormal :=
  isSymmetryOperator_reflection2Op.1.isStarNormal.isStarParanormal

/-- `shift2Op` is not `*-paranormal` (negative witness for `IsStarParanormal`). -/
theorem not_isStarParanormal_shift2Op : ¬ shift2Op.IsStarParanormal := by
  intro h
  let e1 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)
  let e2 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
  have hadj : shift2Op.adjoint e1 = e2 := ext_inner_right ℂ fun y ↦ by
    rw [adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp [shift2Op_apply, e1, e2]
  have h1 := h e1
  rw [hadj, shift2Op_sq, zero_apply, norm_zero, zero_mul] at h1
  have he2_sq : ‖e2‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [e2]
  linarith

private lemma isInvolutionOperator_reflection2Op : reflection2Op.IsInvolutionOperator := by
  have htfae : reflection2Op.IsSymmetryOperator ↔
      reflection2Op ∈ unitary (WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) ∧
        reflection2Op.IsInvolutionOperator :=
    (isSymmetryOperator_tfae reflection2Op).out 1 2
  exact (htfae.mp isSymmetryOperator_reflection2Op).2

/-- `reflection2Op` is an `EP` operator (positive witness for `IsEPOperator`). -/
theorem isEPOperator_reflection2Op : reflection2Op.IsEPOperator :=
  isInvolutionOperator_reflection2Op.isUnit.isEPOperator

/-- `shift2Op` is not an `EP` operator (negative witness for `IsEPOperator`). -/
theorem not_isEPOperator_shift2Op : ¬ shift2Op.IsEPOperator := by
  rw [isEPOperator_iff_ker_eq_ker_adjoint]
  rintro ⟨_, hker⟩
  let e1 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)
  let e2 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
  have he1_ker : e1 ∈ shift2Op.ker := by
    rw [LinearMap.mem_ker]
    exact WithLp.ofLp_injective 2 (by simp [shift2Op_apply, e1])
  have hadj : shift2Op.adjoint e1 = e2 := ext_inner_right ℂ fun y ↦ by
    rw [adjoint_inner_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp [shift2Op_apply, e1, e2]
  have he20 : e2 = 0 := by
    rw [← hadj]
    exact LinearMap.mem_ker.mp (hker ▸ he1_ker)
  simpa [e2] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).2) he20

/-- `1` is an isolated finite-multiplicity eigenvalue of `reflection2Op`. -/
theorem one_mem_isolatedFiniteEigenvalues_reflection2Op :
    (1 : ℂ) ∈ isolatedFiniteEigenvalues ℂ reflection2Op := by
  let e1 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)
  have hker_ne :
      (reflection2Op - (1 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _)).ker ≠ ⊥ := by
    intro hbot
    have he1_mem :
        e1 ∈ (reflection2Op - (1 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _)).ker := by
      rw [LinearMap.mem_ker]
      exact WithLp.ofLp_injective 2 (by simp [reflection2Op_apply, e1])
    have he10 : e1 = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ he1_mem)
    simpa [e1] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) he10
  have h1_spec : (1 : ℂ) ∈ spectrum ℂ reflection2Op :=
    pointSpectrum_subset_spectrum reflection2Op hker_ne
  have hspec_sub : spectrum ℂ reflection2Op ⊆ {1, -1} := by
    intro μ hμ
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have hsq : reflection2Op * reflection2Op = 1 := by
      have h1 : reflection2Op ^ 2 = 1 :=
        (isInvolutionOperator_iff reflection2Op).mp isInvolutionOperator_reflection2Op
      rwa [sq] at h1
    have hden : μ ^ 2 - 1 ≠ 0 := by
      intro h0
      have : (μ - 1) * (μ + 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hnot.1 (sub_eq_zero.mp h1)
      · exact hnot.2 (eq_neg_of_add_eq_zero_left h2)
    have hprod1 : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - reflection2Op) *
        (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) + reflection2Op) =
        (μ ^ 2 - 1) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
      module
    have hprod2 : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) + reflection2Op) *
        (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - reflection2Op) =
        (μ ^ 2 - 1) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) := by
      simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
      module
    have hmul : (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - reflection2Op) *
        ((μ ^ 2 - 1)⁻¹ •
          (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) + reflection2Op)) = 1 := by
      rw [mul_smul_comm, hprod1, smul_smul, inv_mul_cancel₀ hden, one_smul]
    have hmul' : ((μ ^ 2 - 1)⁻¹ •
        (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) + reflection2Op)) *
        (μ • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] _) - reflection2Op) = 1 := by
      rw [smul_mul_assoc, hprod2, smul_smul, inv_mul_cancel₀ hden, one_smul]
    exact (spectrum.mem_iff.mp hμ) (by
      rw [Algebra.algebraMap_eq_smul_one]
      exact ⟨⟨_, _, hmul, hmul'⟩, rfl⟩)
  have hnot_acc : ¬ AccPt (1 : ℂ) (𝓟 (spectrum ℂ reflection2Op)) := by
    intro hacc
    have hacc' := hacc.mono (principal_mono.mpr hspec_sub)
    rw [accPt_iff_frequently] at hacc'
    have hball : ∀ᶠ z in 𝓝 (1 : ℂ), z ∈ Metric.ball (1 : ℂ) 1 :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)
    obtain ⟨z, ⟨hz_ne, hz_mem⟩, hz_ball⟩ := (hacc'.and_eventually hball).exists
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz_mem
    rcases hz_mem with rfl | rfl
    · exact hz_ne rfl
    · rw [Metric.mem_ball, Complex.dist_eq] at hz_ball
      norm_num at hz_ball
  exact ⟨h1_spec, hnot_acc, hker_ne, inferInstance⟩

section HardyWitnesses

open TauCeti

/-- The unilateral shift `S = toeplitz (fourierLp (T := 1) ∞ 1)` on `HardySpace` is quasinormal
(hence hyponormal and `*-paranormal`). -/
theorem isQuasinormal_toeplitz_one :
    (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).IsQuasinormal := by
  let S : HardySpace →L[ℂ] HardySpace := toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  have hS_iso : Isometry S := by simpa using isometry_toeplitz_fourierLp_natCast 1
  let hS_li : HardySpace →ₗᵢ[ℂ] HardySpace :=
    ⟨S.toLinearMap, fun x ↦ hS_iso.norm_map_of_map_zero (map_zero S) x⟩
  have hStS : S.adjoint * S = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y : HardySpace ↦ ?_
    change ⟪S.adjoint (S x), y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [adjoint_inner_left]
    exact hS_li.inner_map_map x y
  rw [isQuasinormal_iff, hStS]
  exact Commute.one_right S

/-- The unilateral shift on `HardySpace` is hyponormal. -/
theorem isHyponormal_toeplitz_one :
    (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).IsHyponormal :=
  isQuasinormal_toeplitz_one.isHyponormal

/-- The unilateral shift on `HardySpace` is not normal (separating quasinormal/hyponormal from
normal). -/
theorem not_isStarNormal_toeplitz_one :
    ¬ IsStarNormal (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) := by
  let S : HardySpace →L[ℂ] HardySpace := toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  intro hN
  have h0_orth : hardyBasis 0 ∈ S.rangeᗮ := by
    rw [range_toeplitz_fourierLp_one, Submodule.orthogonal_orthogonal]
    exact Submodule.subset_span rfl
  have hA0 : S.adjoint (hardyBasis 0) = 0 := LinearMap.mem_ker.mp (S.orthogonal_range ▸ h0_orth)
  have hnorm_eq := isStarNormal_iff_norm_eq_adjoint.mp hN (hardyBasis 0)
  have hS_iso : Isometry S := by simpa using isometry_toeplitz_fourierLp_natCast 1
  rw [hS_iso.norm_map_of_map_zero (map_zero S), hA0, norm_zero,
    hardyBasis.orthonormal.1 0] at hnorm_eq
  norm_num at hnorm_eq

/-- `0` lies in the residual spectrum of the unilateral shift on `HardySpace` (showing the
normality hypothesis in `residualSpectrum_eq_empty_of_isStarNormal` is sharp). -/
theorem zero_mem_residualSpectrum_toeplitz_one :
    (0 : ℂ) ∈ residualSpectrum ℂ (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)) := by
  let S : HardySpace →L[ℂ] HardySpace := toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  have hS_iso : Isometry S := by simpa using isometry_toeplitz_fourierLp_natCast 1
  have hker : S.ker = ⊥ := LinearMap.ker_eq_bot.mpr hS_iso.injective
  have hrange_ne : S.range.topologicalClosure ≠ ⊤ := by
    intro htop
    have h0_orth : hardyBasis 0 ∈ S.rangeᗮ := by
      rw [range_toeplitz_fourierLp_one, Submodule.orthogonal_orthogonal]
      exact Submodule.subset_span rfl
    have hbot : S.rangeᗮ = ⊥ := Submodule.topologicalClosure_eq_top_iff.mp htop
    exact hardyBasis.orthonormal.ne_zero 0 ((Submodule.mem_bot ℂ).mp (hbot ▸ h0_orth))
  have hspec : (0 : ℂ) ∈ spectrum ℂ S := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff]
    intro hu
    have htop : S.range = ⊤ := LinearMap.range_eq_top.mpr (isUnit_iff_bijective.mp hu).2
    have hcl_top : S.range.topologicalClosure = ⊤ :=
      top_unique (htop ▸ Submodule.le_topologicalClosure S.range)
    exact hrange_ne hcl_top
  simpa only [mem_residualSpectrum_iff, zero_smul, sub_zero] using ⟨hspec, hker, hrange_ne⟩

/-- Xia's isometric factor of the unilateral shift on `HardySpace` is isometric. -/
theorem isometry_hyponormalIsometry_toeplitz_one :
    Isometry (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).hyponormalIsometry :=
  isHyponormal_toeplitz_one.isometry_hyponormalIsometry

/-- Xia's isometric factor of the unilateral shift on `HardySpace` is not unitary (showing the
hypothesis `T.ker = (T.adjoint).ker` in
`IsHyponormal.mem_unitary_hyponormalIsometry_of_ker_eq_ker_adjoint` is sharp). -/
theorem hyponormalIsometry_toeplitz_one_notMem_unitary :
    (toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)).hyponormalIsometry ∉
      unitary (HardySpace →L[ℂ] HardySpace) := by
  let S : HardySpace →L[ℂ] HardySpace := toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  have hS_iso : Isometry S := by simpa using isometry_toeplitz_fourierLp_natCast 1
  let hS_li : HardySpace →ₗᵢ[ℂ] HardySpace :=
    ⟨S.toLinearMap, fun x ↦ hS_iso.norm_map_of_map_zero (map_zero S) x⟩
  have hmod : S.modulus = 1 := by
    refine (eq_modulus_iff.mpr ⟨isPositive_one, ?_⟩).symm
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y : HardySpace ↦ ?_
    change ⟪x, y⟫_ℂ = ⟪S.adjoint (S x), y⟫_ℂ
    rw [adjoint_inner_left]
    exact (hS_li.inner_map_map x y).symm
  have hV_eq : S.hyponormalIsometry = S := by
    have h := S.hyponormalIsometry_comp_modulus
    rwa [hmod, one_def, comp_id] at h
  intro hu
  rw [hV_eq] at hu
  have h0_mem : (0 : ℂ) ∈ residualSpectrum ℂ S := zero_mem_residualSpectrum_toeplitz_one
  have h0_spec : (0 : ℂ) ∈ spectrum ℂ S := h0_mem.1
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff]
    at h0_spec
  exact h0_spec (Unitary.isUnit_coe (U := ⟨S, hu⟩))

end HardyWitnesses

end Witnesses

end ContinuousLinearMap
