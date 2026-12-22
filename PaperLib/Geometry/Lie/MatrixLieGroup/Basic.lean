module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Derivative
import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
import TauCeti.Geometry.Lie.Subgroup.LimitCriterion
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Matrix Lie Groups, Lie Algebras, One-Parameter Subgroups, and Matrix ODEs

Algebraic, topological, and ODE foundations of matrix Lie groups
$G \le \mathrm{GL}_\iota(\mathbb{K})$ over `[RCLike 𝕂]`, reusing `TauCeti.Geometry.Lie` with
standard entrywise `TopologicalSpace` instances on `Matrix ι ι 𝕂` and `GL ι 𝕂`.

## Main declarations

* `PaperLib.Matrix.IsMatrixLieGroup`, `PaperLib.Matrix.isMatrixLieGroup_iff_seq`,
  `PaperLib.Matrix.specialLinearMatrixSubgroup`, `PaperLib.Matrix.orthogonalMatrixSubgroup`,
  `PaperLib.Matrix.specialOrthogonalMatrixSubgroup`, `PaperLib.Matrix.unitaryMatrixSubgroup`,
  `PaperLib.Matrix.specialUnitaryMatrixSubgroup`, `PaperLib.Matrix.indefiniteOrthogonalSubgroup`,
  `PaperLib.Matrix.o11Subgroup`, `PaperLib.Matrix.lorentzBoostMatrix`,
  `PaperLib.Matrix.lorentzBoostGL`, `PaperLib.Matrix.lorentzBoostSubgroup`,
  `PaperLib.Matrix.affineMatrixSubgroup`.
* `PaperLib.Matrix.expGL`, `PaperLib.Matrix.matrixLieSubmodule`,
  `PaperLib.Matrix.commutator_mem_matrixLieSubmodule`,
  `PaperLib.Matrix.isClosed_matrixLieSubmodule`,
  `PaperLib.Matrix.mem_matrixLieSubmodule_iff_exists_hasDerivAt`,
  `PaperLib.Matrix.matrixTangentSpace`, `PaperLib.Matrix.MatrixTangentBundle`,
  `PaperLib.Matrix.matrixTangentBundleEquiv`.
* `PaperLib.Matrix.matrixOneParameterSubgroup`, `PaperLib.Matrix.matrixOneParameterSubgroupEquiv`,
  `PaperLib.Matrix.contDiff_coe_oneParameterSubgroup`,
  `PaperLib.Matrix.hasDerivAt_coe_oneParameterSubgroup_zero`.
* `PaperLib.Matrix.autonomous_matrix_ode_iff`, `PaperLib.Matrix.isUnit_mul_exp_smul_iff`,
  `PaperLib.Matrix.det_mul_exp_smul`, `PaperLib.Matrix.det_mul_exp_smul_pos_iff`,
  `PaperLib.Matrix.det_mul_exp_smul_neg_iff`,
  `PaperLib.Matrix.mul_expGL_smul_mem_connectedComponent`,
  `PaperLib.Matrix.hasDerivAt_mul_exp_intervalIntegral_of_commute`,
  `PaperLib.Matrix.mem_matrixLieSubmodule_specialLinear_iff`,
  `PaperLib.Matrix.mem_matrixLieSubmodule_orthogonal_iff`,
  `PaperLib.Matrix.trace_exp_ge_neg_two_of_trace_eq_zero_fin_two`,
  `PaperLib.Matrix.exists_mem_specialLinear_not_mem_range_expGL`.

## References

* Fernando Montaner, Irene Paniello, *Continuous Evolution Algebras*, arXiv:2202.02803 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ContDiff Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Closed Subgroups of `GL ι 𝕂` and Sequential Criterion -/

section ClosedSubgroup
variable {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂]

/-- A subgroup `G ≤ GL ι 𝕂` is a **matrix Lie group** if its carrier is closed in `GL ι 𝕂`. -/
class IsMatrixLieGroup (G : Subgroup (GL ι 𝕂)) : Prop where
  /-- The underlying set of `G` is closed in `GL ι 𝕂`. -/
  isClosed : IsClosed (G : Set (GL ι 𝕂))

/-- Unfolding characterization of `PaperLib.Matrix.IsMatrixLieGroup`. -/
theorem isMatrixLieGroup_def (G : Subgroup (GL ι 𝕂)) :
    IsMatrixLieGroup G ↔ IsClosed (G : Set (GL ι 𝕂)) := ⟨fun h ↦ h.isClosed, fun h ↦ ⟨h⟩⟩

/-- The general linear group `⊤ : Subgroup (GL ι 𝕂)` is a matrix Lie group. -/
instance instIsMatrixLieGroupTop : IsMatrixLieGroup (⊤ : Subgroup (GL ι 𝕂)) :=
  ⟨by rw [Subgroup.coe_top]; exact isClosed_univ⟩

/-- The intersection of two matrix Lie groups in `GL ι 𝕂` is a matrix Lie group. -/
instance instIsMatrixLieGroupInf (G H : Subgroup (GL ι 𝕂))
    [IsMatrixLieGroup G] [IsMatrixLieGroup H] : IsMatrixLieGroup (G ⊓ H) :=
  ⟨by rw [Subgroup.coe_inf]; exact IsMatrixLieGroup.isClosed.inter IsMatrixLieGroup.isClosed⟩

section OperatorEmbedding
open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace
private lemma isEmbedding_units_val_gl_aux :
    Topology.IsEmbedding (Units.val : GL ι 𝕂 → _root_.Matrix ι ι 𝕂) :=
  (Units.isOpenEmbedding_val (R := _root_.Matrix ι ι 𝕂)).isEmbedding

private lemma firstCountableTopology_gl_aux : FirstCountableTopology (GL ι 𝕂) :=
  isEmbedding_units_val_gl_aux.isInducing.firstCountableTopology
end OperatorEmbedding

/-- **Sequential convergence criterion for matrix Lie groups.** A subgroup `G ≤ GL ι 𝕂` is closed
in `GL ι 𝕂` iff every sequence in `G` converging entrywise to `L : Matrix ι ι 𝕂` either converges
to an element of `G` or has a non-invertible limit `L`. -/
theorem isMatrixLieGroup_iff_seq (G : Subgroup (GL ι 𝕂)) :
    IsMatrixLieGroup G ↔
      ∀ (u : ℕ → GL ι 𝕂) (L : _root_.Matrix ι ι 𝕂),
        (∀ m, u m ∈ G) → Tendsto (fun m ↦ (u m : _root_.Matrix ι ι 𝕂)) atTop (𝓝 L) →
        (∃ g ∈ G, (g : _root_.Matrix ι ι 𝕂) = L) ∨ ¬ IsUnit L := by
  have hemb : Topology.IsEmbedding (Units.val : GL ι 𝕂 → _root_.Matrix ι ι 𝕂) :=
    isEmbedding_units_val_gl_aux
  constructor
  · intro hG u L hu hL
    by_cases hunit : IsUnit L
    · refine Or.inl ⟨hunit.unit, ?_, hunit.unit_spec⟩
      have hut : Tendsto u atTop (𝓝 hunit.unit) :=
        hemb.tendsto_nhds_iff.mpr (by simpa only [Function.comp_def, IsUnit.unit_spec] using hL)
      exact hG.isClosed.mem_of_tendsto hut (Eventually.of_forall hu)
    · exact Or.inr hunit
  · intro hseq
    have _ : FirstCountableTopology (GL ι 𝕂) := firstCountableTopology_gl_aux
    refine ⟨IsSeqClosed.isClosed fun {u g₀} hu hg₀ ↦ ?_⟩
    rcases hseq u (g₀ : _root_.Matrix ι ι 𝕂) hu ((Units.continuous_val.tendsto g₀).comp hg₀) with
      ⟨g, hgG, hval⟩ | hnotunit
    · exact Units.ext hval ▸ hgG
    · exact (hnotunit g₀.isUnit).elim
end ClosedSubgroup

/-! ### 2. Classical Matrix Subgroups, Compactness, and Lorentz Boosts -/

section ClassicalSubgroups

/-- The special linear subgroup `SL(ι, 𝕂) ≤ GL ι 𝕂` as the range of `SpecialLinearGroup.toGL`. -/
@[expose] def specialLinearMatrixSubgroup (ι 𝕂 : Type*) [Fintype ι] [DecidableEq ι] [CommRing 𝕂] :
    Subgroup (GL ι 𝕂) :=
  (_root_.Matrix.SpecialLinearGroup.toGL : SpecialLinearGroup ι 𝕂 →* GL ι 𝕂).range

/-- Unfolding definition of `PaperLib.Matrix.specialLinearMatrixSubgroup`. -/
theorem specialLinearMatrixSubgroup_def (ι 𝕂 : Type*) [Fintype ι] [DecidableEq ι] [CommRing 𝕂] :
    specialLinearMatrixSubgroup ι 𝕂 =
      (_root_.Matrix.SpecialLinearGroup.toGL : SpecialLinearGroup ι 𝕂 →* GL ι 𝕂).range := rfl

@[simp, grind =] theorem mem_specialLinearMatrixSubgroup_iff {ι 𝕂 : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing 𝕂] {g : GL ι 𝕂} :
    g ∈ specialLinearMatrixSubgroup ι 𝕂 ↔ (g : _root_.Matrix ι ι 𝕂).det = 1 := by
  rw [specialLinearMatrixSubgroup_def, _root_.Matrix.SpecialLinearGroup.range_toGL_eq_ker_det,
    MonoidHom.mem_ker, Units.ext_iff, _root_.Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]

/-- The special linear group `SL(ι, 𝕂)` over `[RCLike 𝕂]` is a matrix Lie group. -/
instance instIsMatrixLieGroupSpecialLinear (ι 𝕂 : Type*) [Fintype ι] [DecidableEq ι]
    [RCLike 𝕂] : IsMatrixLieGroup (specialLinearMatrixSubgroup ι 𝕂) := by
  refine ⟨?_⟩
  rw [show (specialLinearMatrixSubgroup ι 𝕂 : Set (GL ι 𝕂)) =
    {g : GL ι 𝕂 | (g : _root_.Matrix ι ι 𝕂).det = 1} from
      Set.ext fun _ ↦ mem_specialLinearMatrixSubgroup_iff]
  exact isClosed_eq Units.continuous_val.matrix_det continuous_const

/-- The real orthogonal subgroup `O(ι) = {g ∈ GL ι ℝ | gᵀ * g = 1}`. -/
@[expose] def orthogonalMatrixSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (GL ι ℝ) where
  carrier := {g : GL ι ℝ | (g : _root_.Matrix ι ι ℝ)ᵀ * (g : _root_.Matrix ι ι ℝ) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ((a : _root_.Matrix ι ι ℝ) * (b : _root_.Matrix ι ι ℝ))ᵀ *
      ((a : _root_.Matrix ι ι ℝ) * (b : _root_.Matrix ι ι ℝ)) = 1
    rw [transpose_mul, _root_.Matrix.mul_assoc,
      ← _root_.Matrix.mul_assoc (a : _root_.Matrix ι ι ℝ)ᵀ, ha, _root_.Matrix.one_mul, hb]
  inv_mem' {a} ha := by
    change (Units.val a⁻¹)ᵀ * Units.val a⁻¹ = 1
    rw [a.inv_eq_of_mul_eq_one_left ha, transpose_transpose, mul_eq_one_comm.mp ha]

/-- Unfolding characterization of `PaperLib.Matrix.orthogonalMatrixSubgroup`. -/
theorem orthogonalMatrixSubgroup_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (orthogonalMatrixSubgroup ι : Set (GL ι ℝ)) =
      {g : GL ι ℝ | (g : _root_.Matrix ι ι ℝ)ᵀ * (g : _root_.Matrix ι ι ℝ) = 1} := rfl

@[simp, grind =] theorem mem_orthogonalMatrixSubgroup_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : GL ι ℝ} :
    g ∈ orthogonalMatrixSubgroup ι ↔
      (g : _root_.Matrix ι ι ℝ)ᵀ * (g : _root_.Matrix ι ι ℝ) = 1 := Iff.rfl

private lemma orthogonalMatrixSubgroup_eq_unitarySubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    orthogonalMatrixSubgroup ι = unitarySubgroup (GL ι ℝ) := by
  ext g
  rw [mem_orthogonalMatrixSubgroup_iff, mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff,
    Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact ⟨fun h ↦ ⟨h, mul_eq_one_comm.mp h⟩, fun h ↦ h.1⟩

/-- The orthogonal group `O(ι)` is a matrix Lie group. -/
instance instIsMatrixLieGroupOrthogonal (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsMatrixLieGroup (orthogonalMatrixSubgroup ι) :=
  ⟨isClosed_eq (Units.continuous_val.matrix_transpose.mul Units.continuous_val) continuous_const⟩

/-- The special orthogonal subgroup `SO(ι) = O(ι) ⊓ SL(ι, ℝ)`. -/
@[expose] def specialOrthogonalMatrixSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (GL ι ℝ) :=
  orthogonalMatrixSubgroup ι ⊓ specialLinearMatrixSubgroup ι ℝ

/-- Unfolding definition of `PaperLib.Matrix.specialOrthogonalMatrixSubgroup`. -/
theorem specialOrthogonalMatrixSubgroup_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    specialOrthogonalMatrixSubgroup ι =
      orthogonalMatrixSubgroup ι ⊓ specialLinearMatrixSubgroup ι ℝ := rfl

@[simp, grind =] theorem mem_specialOrthogonalMatrixSubgroup_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : GL ι ℝ} :
    g ∈ specialOrthogonalMatrixSubgroup ι ↔
      (g : _root_.Matrix ι ι ℝ)ᵀ * (g : _root_.Matrix ι ι ℝ) = 1 ∧
        (g : _root_.Matrix ι ι ℝ).det = 1 := by
  rw [specialOrthogonalMatrixSubgroup_def, Subgroup.mem_inf, mem_orthogonalMatrixSubgroup_iff,
    mem_specialLinearMatrixSubgroup_iff]

/-- The special orthogonal group `SO(ι)` is a matrix Lie group. -/
instance instIsMatrixLieGroupSpecialOrthogonal (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsMatrixLieGroup (specialOrthogonalMatrixSubgroup ι) := by
  rw [specialOrthogonalMatrixSubgroup_def]; infer_instance

/-- The complex unitary subgroup `U(ι) = {g ∈ GL ι ℂ | star g * g = 1}`. -/
@[expose] def unitaryMatrixSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (GL ι ℂ) where
  carrier := {g : GL ι ℂ | star (g : _root_.Matrix ι ι ℂ) * (g : _root_.Matrix ι ι ℂ) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change star ((a : _root_.Matrix ι ι ℂ) * (b : _root_.Matrix ι ι ℂ)) *
      ((a : _root_.Matrix ι ι ℂ) * (b : _root_.Matrix ι ι ℂ)) = 1
    rw [star_mul, _root_.Matrix.mul_assoc,
      ← _root_.Matrix.mul_assoc (star (a : _root_.Matrix ι ι ℂ)), ha,
      _root_.Matrix.one_mul, hb]
  inv_mem' {a} ha := by
    change star (Units.val a⁻¹) * Units.val a⁻¹ = 1
    rw [a.inv_eq_of_mul_eq_one_left ha, star_star, mul_eq_one_comm.mp ha]

/-- Unfolding characterization of `PaperLib.Matrix.unitaryMatrixSubgroup`. -/
theorem unitaryMatrixSubgroup_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (unitaryMatrixSubgroup ι : Set (GL ι ℂ)) =
      {g : GL ι ℂ | star (g : _root_.Matrix ι ι ℂ) * (g : _root_.Matrix ι ι ℂ) = 1} := rfl

@[simp, grind =] theorem mem_unitaryMatrixSubgroup_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : GL ι ℂ} :
    g ∈ unitaryMatrixSubgroup ι ↔
      star (g : _root_.Matrix ι ι ℂ) * (g : _root_.Matrix ι ι ℂ) = 1 := Iff.rfl

private lemma unitaryMatrixSubgroup_eq_unitarySubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    unitaryMatrixSubgroup ι = unitarySubgroup (GL ι ℂ) := by
  ext g
  rw [mem_unitaryMatrixSubgroup_iff, mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff,
    Unitary.mem_iff]
  exact ⟨fun h ↦ ⟨h, mul_eq_one_comm.mp h⟩, fun h ↦ h.1⟩

/-- The unitary group `U(ι)` is a matrix Lie group. -/
instance instIsMatrixLieGroupUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsMatrixLieGroup (unitaryMatrixSubgroup ι) :=
  ⟨isClosed_eq (Units.continuous_val.star.mul Units.continuous_val) continuous_const⟩

/-- The special unitary subgroup `SU(ι) = U(ι) ⊓ SL(ι, ℂ)`. -/
@[expose] def specialUnitaryMatrixSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (GL ι ℂ) :=
  unitaryMatrixSubgroup ι ⊓ specialLinearMatrixSubgroup ι ℂ

/-- Unfolding definition of `PaperLib.Matrix.specialUnitaryMatrixSubgroup`. -/
theorem specialUnitaryMatrixSubgroup_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    specialUnitaryMatrixSubgroup ι =
      unitaryMatrixSubgroup ι ⊓ specialLinearMatrixSubgroup ι ℂ := rfl

@[simp, grind =] theorem mem_specialUnitaryMatrixSubgroup_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : GL ι ℂ} :
    g ∈ specialUnitaryMatrixSubgroup ι ↔
      star (g : _root_.Matrix ι ι ℂ) * (g : _root_.Matrix ι ι ℂ) = 1 ∧
        (g : _root_.Matrix ι ι ℂ).det = 1 := by
  rw [specialUnitaryMatrixSubgroup_def, Subgroup.mem_inf, mem_unitaryMatrixSubgroup_iff,
    mem_specialLinearMatrixSubgroup_iff]

/-- The special unitary group `SU(ι)` is a matrix Lie group. -/
instance instIsMatrixLieGroupSpecialUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsMatrixLieGroup (specialUnitaryMatrixSubgroup ι) := by
  rw [specialUnitaryMatrixSubgroup_def]; infer_instance

/-- Compactness of `O(ι) ≤ GL ι ℝ`. -/
theorem isCompact_orthogonalMatrixSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (orthogonalMatrixSubgroup ι : Set (GL ι ℝ)) :=
  orthogonalMatrixSubgroup_eq_unitarySubgroup ι ▸ GeneralLinearGroup.isCompact_unitarySubgroup

/-- Compactness of `SO(ι) ≤ GL ι ℝ`. -/
theorem isCompact_specialOrthogonalMatrixSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (specialOrthogonalMatrixSubgroup ι : Set (GL ι ℝ)) :=
  (isCompact_orthogonalMatrixSubgroup ι).of_isClosed_subset IsMatrixLieGroup.isClosed fun _ h ↦ h.1

/-- Compactness of `U(ι) ≤ GL ι ℂ`. -/
theorem isCompact_unitaryMatrixSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (unitaryMatrixSubgroup ι : Set (GL ι ℂ)) :=
  unitaryMatrixSubgroup_eq_unitarySubgroup ι ▸ GeneralLinearGroup.isCompact_unitarySubgroup

/-- Compactness of `SU(ι) ≤ GL ι ℂ`. -/
theorem isCompact_specialUnitaryMatrixSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (specialUnitaryMatrixSubgroup ι : Set (GL ι ℂ)) :=
  (isCompact_unitaryMatrixSubgroup ι).of_isClosed_subset IsMatrixLieGroup.isClosed fun _ h ↦ h.1

/-- The indefinite orthogonal subgroup `O(η) ≤ GL ι ℝ` preserving `Matrix.diagonal η`. -/
@[expose] def indefiniteOrthogonalSubgroup {ι : Type*} [Fintype ι] [DecidableEq ι] (η : ι → ℝ) :
    Subgroup (GL ι ℝ) where
  carrier := {g : GL ι ℝ |
    (g : _root_.Matrix ι ι ℝ).transpose * _root_.Matrix.diagonal η * (g : _root_.Matrix ι ι ℝ) =
      _root_.Matrix.diagonal η}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ((a : _root_.Matrix ι ι ℝ) * (b : _root_.Matrix ι ι ℝ))ᵀ *
      _root_.Matrix.diagonal η * ((a : _root_.Matrix ι ι ℝ) * (b : _root_.Matrix ι ι ℝ)) =
      _root_.Matrix.diagonal η
    calc ((a : _root_.Matrix ι ι ℝ) * (b : _root_.Matrix ι ι ℝ))ᵀ * _root_.Matrix.diagonal η *
        ((a : _root_.Matrix ι ι ℝ) * (b : _root_.Matrix ι ι ℝ))
      _ = (b : _root_.Matrix ι ι ℝ)ᵀ * ((a : _root_.Matrix ι ι ℝ)ᵀ * _root_.Matrix.diagonal η *
            (a : _root_.Matrix ι ι ℝ)) * (b : _root_.Matrix ι ι ℝ) := by
          simp only [transpose_mul, _root_.Matrix.mul_assoc]
      _ = _root_.Matrix.diagonal η := by rw [ha, hb]
  inv_mem' {a} ha := by
    have h1 : (Units.val a⁻¹)ᵀ * (a : _root_.Matrix ι ι ℝ)ᵀ = 1 := by
      rw [← transpose_mul, a.mul_inv, transpose_one]
    change (Units.val a⁻¹)ᵀ * _root_.Matrix.diagonal η * Units.val a⁻¹ = _root_.Matrix.diagonal η
    calc (Units.val a⁻¹)ᵀ * _root_.Matrix.diagonal η * Units.val a⁻¹
      _ = ((Units.val a⁻¹)ᵀ * (a : _root_.Matrix ι ι ℝ)ᵀ) * _root_.Matrix.diagonal η *
            ((a : _root_.Matrix ι ι ℝ) * Units.val a⁻¹) := by
          conv_lhs => rw [← ha]
          simp only [_root_.Matrix.mul_assoc]
      _ = _root_.Matrix.diagonal η := by
          rw [h1, a.mul_inv, _root_.Matrix.one_mul, _root_.Matrix.mul_one]

/-- Unfolding characterization of `PaperLib.Matrix.indefiniteOrthogonalSubgroup`. -/
theorem indefiniteOrthogonalSubgroup_def {ι : Type*} [Fintype ι] [DecidableEq ι] (η : ι → ℝ) :
    (indefiniteOrthogonalSubgroup η : Set (GL ι ℝ)) =
      {g : GL ι ℝ | (g : _root_.Matrix ι ι ℝ).transpose * _root_.Matrix.diagonal η *
        (g : _root_.Matrix ι ι ℝ) = _root_.Matrix.diagonal η} := rfl

@[simp, grind =] theorem mem_indefiniteOrthogonalSubgroup_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {η : ι → ℝ} {g : GL ι ℝ} :
    g ∈ indefiniteOrthogonalSubgroup η ↔
      (g : _root_.Matrix ι ι ℝ).transpose * _root_.Matrix.diagonal η *
        (g : _root_.Matrix ι ι ℝ) = _root_.Matrix.diagonal η := Iff.rfl

/-- Every indefinite orthogonal group `O(η)` is a matrix Lie group. -/
instance instIsMatrixLieGroupIndefiniteOrthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : ι → ℝ) : IsMatrixLieGroup (indefiniteOrthogonalSubgroup η) :=
  ⟨isClosed_eq
    ((Units.continuous_val.matrix_transpose.mul continuous_const).mul Units.continuous_val)
    continuous_const⟩

/-- The planar split indefinite orthogonal group `O(1, 1) ≤ GL (Fin 2) ℝ` (`η = ![1, -1]`). -/
@[expose] def o11Subgroup : Subgroup (GL (Fin 2) ℝ) := indefiniteOrthogonalSubgroup ![1, -1]

/-- Unfolding definition of `PaperLib.Matrix.o11Subgroup`. -/
theorem o11Subgroup_def : o11Subgroup = indefiniteOrthogonalSubgroup ![1, -1] := rfl

@[simp, grind =] theorem mem_o11Subgroup_iff {g : GL (Fin 2) ℝ} :
    g ∈ o11Subgroup ↔
      (g : _root_.Matrix (Fin 2) (Fin 2) ℝ).transpose * _root_.Matrix.diagonal ![1, -1] *
        (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) = _root_.Matrix.diagonal ![1, -1] := Iff.rfl

/-- `O(1, 1)` is a matrix Lie group. -/
instance instIsMatrixLieGroupO11 : IsMatrixLieGroup o11Subgroup := by
  rw [o11Subgroup_def]; infer_instance

/-- The planar Lorentz boost matrix at rapidity `t : ℝ`. -/
@[expose] noncomputable def lorentzBoostMatrix (t : ℝ) : _root_.Matrix (Fin 2) (Fin 2) ℝ :=
  _root_.Matrix.of fun i j ↦ if i = j then Real.cosh t else Real.sinh t

/-- Unfolding definition of `PaperLib.Matrix.lorentzBoostMatrix`. -/
theorem lorentzBoostMatrix_def (t : ℝ) :
    lorentzBoostMatrix t =
      _root_.Matrix.of fun i j ↦ if i = j then Real.cosh t else Real.sinh t := rfl

@[simp, grind =] theorem lorentzBoostMatrix_apply (t : ℝ) (i j : Fin 2) :
    lorentzBoostMatrix t i j = if i = j then Real.cosh t else Real.sinh t := rfl

@[simp] theorem lorentzBoostMatrix_zero : lorentzBoostMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Addition law for planar Lorentz boost matrices. -/
theorem lorentzBoostMatrix_add (s t : ℝ) :
    lorentzBoostMatrix (s + t) = lorentzBoostMatrix s * lorentzBoostMatrix t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [_root_.Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_add, Real.sinh_add] <;> ring

@[simp] theorem det_lorentzBoostMatrix (t : ℝ) : (lorentzBoostMatrix t).det = 1 := by
  rw [_root_.Matrix.det_fin_two]
  simp only [lorentzBoostMatrix_apply, ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one]
  linarith [Real.cosh_sq_sub_sinh_sq t]

/-- The planar Lorentz boost `lorentzBoostMatrix t` packaged in `GL (Fin 2) ℝ`. -/
@[expose] noncomputable def lorentzBoostGL (t : ℝ) : GL (Fin 2) ℝ :=
  Units.mkOfMulEqOne (lorentzBoostMatrix t) (lorentzBoostMatrix (-t)) <| by
    rw [← lorentzBoostMatrix_add, add_neg_cancel, lorentzBoostMatrix_zero]

@[simp, grind =] theorem coe_lorentzBoostGL (t : ℝ) :
    (lorentzBoostGL t : _root_.Matrix (Fin 2) (Fin 2) ℝ) = lorentzBoostMatrix t := rfl

@[simp] theorem lorentzBoostGL_zero : lorentzBoostGL 0 = 1 := Units.ext lorentzBoostMatrix_zero

@[simp] theorem lorentzBoostGL_neg (t : ℝ) : lorentzBoostGL (-t) = (lorentzBoostGL t)⁻¹ :=
  Units.ext rfl

/-- Group homomorphism law for `PaperLib.Matrix.lorentzBoostGL`. -/
theorem lorentzBoostGL_add (s t : ℝ) :
    lorentzBoostGL (s + t) = lorentzBoostGL s * lorentzBoostGL t :=
  Units.ext (lorentzBoostMatrix_add s t)

/-- Continuity of `t ↦ lorentzBoostGL t`. -/
@[fun_prop] theorem continuous_lorentzBoostGL : Continuous lorentzBoostGL := by
  refine Units.continuous_iff.mpr ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩
  · change Continuous fun t ↦ lorentzBoostMatrix t i j
    simp only [lorentzBoostMatrix_apply]; split_ifs <;> fun_prop
  · change Continuous fun t ↦ lorentzBoostMatrix (-t) i j
    simp only [lorentzBoostMatrix_apply]; split_ifs <;> fun_prop

/-- The planar Lorentz boost subgroup `Lor(1, 1) ≤ GL (Fin 2) ℝ`. -/
@[expose] noncomputable def lorentzBoostSubgroup : Subgroup (GL (Fin 2) ℝ) :=
  MonoidHom.range
    { toFun := fun t : Multiplicative ℝ ↦ lorentzBoostGL (Multiplicative.toAdd t)
      map_one' := by simp
      map_mul' := fun s t ↦ lorentzBoostGL_add (Multiplicative.toAdd s) (Multiplicative.toAdd t) }

/-- Unfolding characterization of `PaperLib.Matrix.lorentzBoostSubgroup`. -/
theorem lorentzBoostSubgroup_def :
    (lorentzBoostSubgroup : Set (GL (Fin 2) ℝ)) = Set.range lorentzBoostGL := by
  ext g
  exact ⟨fun ⟨t, h⟩ ↦ ⟨Multiplicative.toAdd t, h⟩, fun ⟨t, h⟩ ↦ ⟨Multiplicative.ofAdd t, h⟩⟩

@[grind =] theorem mem_lorentzBoostSubgroup_iff {g : GL (Fin 2) ℝ} :
    g ∈ lorentzBoostSubgroup ↔ ∃ t : ℝ, lorentzBoostGL t = g := by
  rw [← SetLike.mem_coe, lorentzBoostSubgroup_def, Set.mem_range]

private lemma mem_lorentzBoostSubgroup_iff_entries (g : GL (Fin 2) ℝ) :
    g ∈ lorentzBoostSubgroup ↔
      (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 1 ∧
      (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 0 ∧
      (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 -
        (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 = 1 ∧
      1 ≤ (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
  rw [mem_lorentzBoostSubgroup_iff]
  constructor
  · rintro ⟨t, rfl⟩
    have hp : 0 < Real.exp t := Real.exp_pos t
    have hcosh_ge : 1 ≤ Real.cosh t := by
      rw [Real.cosh_eq, Real.exp_neg]
      nlinarith [sq_nonneg (Real.exp t - 1), mul_inv_cancel₀ hp.ne']
    exact ⟨by simp, by simp, by simp [Real.cosh_sq_sub_sinh_sq], hcosh_ge⟩
  · rintro ⟨hd, ho, hsq, hge⟩
    let a := (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let b := (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 1
    have hprod : (a + b) * (a - b) = 1 := by linear_combination hsq
    have hapos : 0 < a + b := by nlinarith
    refine ⟨Real.log (a + b), Units.ext ?_⟩
    have hexp : Real.exp (Real.log (a + b)) = a + b := Real.exp_log hapos
    have hexp_neg : Real.exp (-Real.log (a + b)) = a - b := by
      rw [Real.exp_neg, hexp]; exact (eq_inv_of_mul_eq_one_right hprod).symm
    have hcosh : Real.cosh (Real.log (a + b)) = (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
      rw [Real.cosh_eq, hexp, hexp_neg]; dsimp [a, b]; ring
    have hsinh : Real.sinh (Real.log (a + b)) = (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
      rw [Real.sinh_eq, hexp, hexp_neg]; dsimp [a, b]; ring
    ext i j; fin_cases i <;> fin_cases j <;> simp [hcosh, hsinh, ← hd, ← ho]

/-- The planar Lorentz boost group `Lor(1, 1)` is a matrix Lie group. -/
instance instIsMatrixLieGroupLorentzBoost : IsMatrixLieGroup lorentzBoostSubgroup := by
  refine ⟨?_⟩
  have hset : (lorentzBoostSubgroup : Set (GL (Fin 2) ℝ)) =
      {g : GL (Fin 2) ℝ |
        (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 1} ∩
      {g : GL (Fin 2) ℝ |
        (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 1 0} ∩
      {g : GL (Fin 2) ℝ | (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 -
        (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 = 1} ∩
      {g : GL (Fin 2) ℝ | 1 ≤ (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) 0 0} := by
    ext g
    simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, SetLike.mem_coe, and_assoc] using
      mem_lorentzBoostSubgroup_iff_entries g
  rw [hset]
  have hc (i j : Fin 2) :
      Continuous fun g : GL (Fin 2) ℝ ↦ (g : _root_.Matrix (Fin 2) (Fin 2) ℝ) i j :=
    Units.continuous_val.matrix_elem i j
  exact (((isClosed_eq (hc 0 0) (hc 1 1)).inter (isClosed_eq (hc 0 1) (hc 1 0))).inter
    (isClosed_eq (((hc 0 0).pow 2).sub ((hc 0 1).pow 2)) continuous_const)).inter
    (isClosed_le continuous_const (hc 0 0))

/-- Connectedness of `Lor(1, 1)`. -/
theorem isConnected_lorentzBoostSubgroup :
    IsConnected (lorentzBoostSubgroup : Set (GL (Fin 2) ℝ)) := by
  rw [lorentzBoostSubgroup_def]; exact isConnected_range continuous_lorentzBoostGL

/-- Every planar Lorentz boost belongs to `O(1, 1) ⊓ SL(2, ℝ)`. -/
theorem lorentzBoostSubgroup_le_o11Subgroup_inf_specialLinear :
    lorentzBoostSubgroup ≤ o11Subgroup ⊓ specialLinearMatrixSubgroup (Fin 2) ℝ := by
  intro g hg
  obtain ⟨t, rfl⟩ := mem_lorentzBoostSubgroup_iff.mp hg
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [mem_o11Subgroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [_root_.Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [Real.cosh_sq_sub_sinh_sq t]
  · rw [mem_specialLinearMatrixSubgroup_iff, coe_lorentzBoostGL, det_lorentzBoostMatrix]

/-- `-1 : GL (Fin 2) ℝ` belongs to `O(1, 1)` with determinant `1`, yet lies outside `Lor(1, 1)`. -/
theorem neg_one_mem_o11Subgroup_and_not_mem_lorentzBoostSubgroup :
    (-1 : GL (Fin 2) ℝ) ∈ o11Subgroup ∧
      ((-1 : GL (Fin 2) ℝ) : _root_.Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      (-1 : GL (Fin 2) ℝ) ∉ lorentzBoostSubgroup := by
  refine ⟨by rw [mem_o11Subgroup_iff]; simp, by simp [_root_.Matrix.det_fin_two], ?_⟩
  rw [mem_lorentzBoostSubgroup_iff_entries]; simp

/-- `Lor(1, 1)` is strictly contained in `O(1, 1) ⊓ SL(2, ℝ)`. -/
theorem lorentzBoostSubgroup_lt_o11Subgroup_inf_specialLinear :
    lorentzBoostSubgroup < o11Subgroup ⊓ specialLinearMatrixSubgroup (Fin 2) ℝ := by
  refine lt_of_le_of_ne lorentzBoostSubgroup_le_o11Subgroup_inf_specialLinear fun heq ↦ ?_
  obtain ⟨ho11, hdet, hnot⟩ := neg_one_mem_o11Subgroup_and_not_mem_lorentzBoostSubgroup
  exact hnot (heq.symm ▸ Subgroup.mem_inf.mpr ⟨ho11, mem_specialLinearMatrixSubgroup_iff.mpr hdet⟩)

/-- The `n`-dimensional affine transformation subgroup `Aff_n(𝕂) ≤ GL (Fin (n + 1)) 𝕂` cut out by
bottom row `(0, ..., 0, 1)`. -/
@[expose] def affineMatrixSubgroup (n : ℕ) (𝕂 : Type*) [CommRing 𝕂] :
    Subgroup (GL (Fin (n + 1)) 𝕂) where
  carrier := {g : GL (Fin (n + 1)) 𝕂 | ∀ j : Fin (n + 1),
    (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (Fin.last n) j =
      if j = Fin.last n then 1 else 0}
  one_mem' j := by simp [_root_.Matrix.one_apply, eq_comm]
  mul_mem' {a b} ha hb j := by
    change ((a : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) *
      (b : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂)) (Fin.last n) j = _
    rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · simp [ha (Fin.last n), hb j]
    · intro k _ hk; simp [ha k, hk]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  inv_mem' {a} ha j := by
    have hmul : ((a : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) *
        Units.val a⁻¹) (Fin.last n) j =
        (1 : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (Fin.last n) j := by rw [a.mul_inv]
    rw [_root_.Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)] at hmul
    · simpa [ha (Fin.last n), _root_.Matrix.one_apply, eq_comm] using hmul
    · intro k _ hk; simp [ha k, hk]
    · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- Unfolding characterization of `PaperLib.Matrix.affineMatrixSubgroup`. -/
theorem affineMatrixSubgroup_def (n : ℕ) (𝕂 : Type*) [CommRing 𝕂] :
    (affineMatrixSubgroup n 𝕂 : Set (GL (Fin (n + 1)) 𝕂)) =
      {g : GL (Fin (n + 1)) 𝕂 | ∀ j : Fin (n + 1),
        (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (Fin.last n) j =
          if j = Fin.last n then 1 else 0} := rfl

@[grind =] theorem mem_affineMatrixSubgroup_iff {n : ℕ} {𝕂 : Type*} [CommRing 𝕂]
    {g : GL (Fin (n + 1)) 𝕂} :
    g ∈ affineMatrixSubgroup n 𝕂 ↔ ∀ j : Fin (n + 1),
      (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (Fin.last n) j =
        if j = Fin.last n then 1 else 0 := Iff.rfl

/-- The affine group `Aff_n(𝕂)` over `[RCLike 𝕂]` is a matrix Lie group. -/
instance instIsMatrixLieGroupAffine (n : ℕ) (𝕂 : Type*) [RCLike 𝕂] :
    IsMatrixLieGroup (affineMatrixSubgroup n 𝕂) := by
  refine ⟨?_⟩
  rw [show (affineMatrixSubgroup n 𝕂 : Set (GL (Fin (n + 1)) 𝕂)) =
    ⋂ j : Fin (n + 1), {g : GL (Fin (n + 1)) 𝕂 |
      (g : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕂) (Fin.last n) j =
        if j = Fin.last n then 1 else 0} by ext g; simp [mem_affineMatrixSubgroup_iff]]
  exact isClosed_iInter fun j ↦
    isClosed_eq (Units.continuous_val.matrix_elem (Fin.last n) j) continuous_const
end ClassicalSubgroups

/-! ### 3. Units-Valued Matrix Exponential, Real Lie Algebra, and Tangent Bundle -/

section LieAlgebraAndTangentBundle
variable {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂]

/-- The matrix exponential `NormedSpace.exp X` lifted to `GL ι 𝕂` with inverse `exp (-X)`. -/
@[expose] noncomputable def expGL (X : _root_.Matrix ι ι 𝕂) : GL ι 𝕂 :=
  Units.mkOfMulEqOne (NormedSpace.exp X) (NormedSpace.exp (-X))
    (_root_.Matrix.exp_mul_exp_neg X)

/-- Unfolding definition of `PaperLib.Matrix.expGL`. -/
theorem expGL_def (X : _root_.Matrix ι ι 𝕂) :
    expGL X =
      Units.mkOfMulEqOne (NormedSpace.exp X) (NormedSpace.exp (-X))
        (_root_.Matrix.exp_mul_exp_neg X) :=
  rfl

@[simp, grind =] theorem coe_expGL (X : _root_.Matrix ι ι 𝕂) :
    (expGL X : _root_.Matrix ι ι 𝕂) = NormedSpace.exp X := rfl

@[simp, grind =] theorem expGL_zero :
    expGL (0 : _root_.Matrix ι ι 𝕂) = 1 := Units.ext NormedSpace.exp_zero

@[simp, grind =] theorem expGL_neg (X : _root_.Matrix ι ι 𝕂) :
    expGL (-X) = (expGL X)⁻¹ := Units.ext rfl

/-- Addition law for `PaperLib.Matrix.expGL` on commuting matrices. -/
theorem expGL_add_of_commute {X Y : _root_.Matrix ι ι 𝕂} (h : Commute X Y) :
    expGL (X + Y) = expGL X * expGL Y := Units.ext (_root_.Matrix.exp_add_of_commute X Y h)

@[simp, grind =] theorem expGL_add_smul (X : _root_.Matrix ι ι 𝕂) (s t : ℝ) :
    expGL ((s + t) • X) = expGL (s • X) * expGL (t • X) := by
  rw [add_smul]; exact expGL_add_of_commute (((Commute.refl X).smul_left s).smul_right t)

section TauCetiBridge
open scoped Matrix.Norms.Operator Manifold
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace
attribute [local instance 2000] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing
private lemma continuous_expGL_aux : Continuous (expGL : _root_.Matrix ι ι 𝕂 → GL ι 𝕂) :=
  Units.continuous_iff.mpr ⟨NormedSpace.exp_continuous,
    NormedSpace.exp_continuous.comp continuous_neg⟩

private lemma forall_expGL_smul_mem_iff_tauCeti (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : _root_.Matrix ι ι 𝕂) :
    (∀ t : ℝ, expGL (t • X) ∈ G) ↔
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := _root_.Matrix ι ι 𝕂)).symm X ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, _root_.Matrix ι ι 𝕂)) G := by
  have hclosed : IsClosed (G : Set (GL ι 𝕂)) := IsMatrixLieGroup.isClosed (G := G)
  rw [TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff hclosed]
  refine forall_congr' fun t ↦ ?_
  rw [show expGL (t • X) = TauCeti.expUnit (t • X) from
    Units.ext (TauCeti.expUnit_coe (t • X)).symm]

private lemma expGL_smul_add_mem_aux {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    {X Y : _root_.Matrix ι ι 𝕂} (hX : ∀ t : ℝ, expGL (t • X) ∈ G)
    (hY : ∀ t : ℝ, expGL (t • Y) ∈ G) (t : ℝ) : expGL (t • (X + Y)) ∈ G := by
  have hX' := (forall_expGL_smul_mem_iff_tauCeti G X).mp hX
  have hY' := (forall_expGL_smul_mem_iff_tauCeti G Y).mp hY
  refine (forall_expGL_smul_mem_iff_tauCeti G (X + Y)).mpr ?_ t
  rw [map_add]
  exact (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, _root_.Matrix ι ι 𝕂)) G).add_mem hX' hY'

private lemma expGL_smul_commutator_mem_aux {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    {X Y : _root_.Matrix ι ι 𝕂} (hX : ∀ t : ℝ, expGL (t • X) ∈ G)
    (hY : ∀ t : ℝ, expGL (t • Y) ∈ G) (t : ℝ) : expGL (t • (X * Y - Y * X)) ∈ G := by
  have hX' := (forall_expGL_smul_mem_iff_tauCeti G X).mp hX
  have hY' := (forall_expGL_smul_mem_iff_tauCeti G Y).mp hY
  refine (forall_expGL_smul_mem_iff_tauCeti G (X * Y - Y * X)).mpr ?_ t
  rw [show X * Y - Y * X = ⁅X, Y⁆ from (LieRing.of_associative_ring_bracket X Y).symm,
    LieEquiv.map_lie]
  exact (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, _root_.Matrix ι ι 𝕂)) G).lie_mem hX' hY'
end TauCetiBridge
/-- Continuity of `expGL : Matrix ι ι 𝕂 → GL ι 𝕂`. -/
@[fun_prop] theorem continuous_expGL : Continuous (expGL : _root_.Matrix ι ι 𝕂 → GL ι 𝕂) :=
  continuous_expGL_aux

/-- Additive closure of exponential lines in a matrix Lie group `G`. -/
theorem expGL_smul_add_mem {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    {X Y : _root_.Matrix ι ι 𝕂} (hX : ∀ t : ℝ, expGL (t • X) ∈ G)
    (hY : ∀ t : ℝ, expGL (t • Y) ∈ G) (t : ℝ) :
    expGL (t • (X + Y)) ∈ G := expGL_smul_add_mem_aux hX hY t

/-- The **real Lie algebra** $\mathfrak{g} = \{X \in M_\iota(\mathbb{K}) \mid \forall t \in
\mathbb{R},\ \exp(t X) \in G\}$ of a matrix Lie group `G ≤ GL ι 𝕂`. -/
@[expose] noncomputable def matrixLieSubmodule (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] :
    Submodule ℝ (_root_.Matrix ι ι 𝕂) where
  carrier := {X : _root_.Matrix ι ι 𝕂 | ∀ t : ℝ, expGL (t • X) ∈ G}
  zero_mem' t := by simp
  smul_mem' c {X} hX t := by rw [smul_smul]; exact hX (t * c)
  add_mem' hX hY := expGL_smul_add_mem hX hY

@[grind =] theorem mem_matrixLieSubmodule_iff {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    {X : _root_.Matrix ι ι 𝕂} :
    X ∈ matrixLieSubmodule G ↔ ∀ t : ℝ, expGL (t • X) ∈ G := Iff.rfl

/-- Closure of `PaperLib.Matrix.matrixLieSubmodule G` under `[X, Y] = X * Y - Y * X`. -/
theorem commutator_mem_matrixLieSubmodule {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    {X Y : _root_.Matrix ι ι 𝕂} (hX : X ∈ matrixLieSubmodule G)
    (hY : Y ∈ matrixLieSubmodule G) :
    X * Y - Y * X ∈ matrixLieSubmodule G := expGL_smul_commutator_mem_aux hX hY

/-- `PaperLib.Matrix.matrixLieSubmodule G` is a closed subset of `Matrix ι ι 𝕂`. -/
theorem isClosed_matrixLieSubmodule (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] :
    IsClosed (matrixLieSubmodule G : Set (_root_.Matrix ι ι 𝕂)) := by
  rw [show (matrixLieSubmodule G : Set (_root_.Matrix ι ι 𝕂)) =
    ⋂ t : ℝ, (fun X : _root_.Matrix ι ι 𝕂 ↦ expGL (t • X)) ⁻¹' (G : Set (GL ι 𝕂)) by
      ext X; simp [mem_matrixLieSubmodule_iff]]
  exact isClosed_iInter fun t ↦
    IsMatrixLieGroup.isClosed.preimage (continuous_expGL.comp (continuous_const_smul t))

/-- The left-translated **matrix tangent space** $T_B G = B\mathfrak{g}$ at `B : GL ι 𝕂`. -/
@[expose] noncomputable def matrixTangentSpace (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (B : GL ι 𝕂) : Submodule ℝ (_root_.Matrix ι ι 𝕂) :=
  (matrixLieSubmodule G).comap (LinearMap.mulLeft ℝ (Units.val B⁻¹))

/-- Unfolding definition of `PaperLib.Matrix.matrixTangentSpace`. -/
theorem matrixTangentSpace_def (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] (B : GL ι 𝕂) :
    matrixTangentSpace G B =
      (matrixLieSubmodule G).comap (LinearMap.mulLeft ℝ (Units.val B⁻¹)) := rfl

@[simp, grind =] theorem mem_matrixTangentSpace_iff {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    {B : GL ι 𝕂} {V : _root_.Matrix ι ι 𝕂} :
    V ∈ matrixTangentSpace G B ↔ Units.val B⁻¹ * V ∈ matrixLieSubmodule G := Iff.rfl

@[simp] theorem matrixTangentSpace_one (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] :
    matrixTangentSpace G 1 = matrixLieSubmodule G := by ext V; simp [mem_matrixTangentSpace_iff]

/-- `V ∈ matrixTangentSpace G B` if and only if `V = B * X` for some `X ∈ matrixLieSubmodule G`. -/
theorem mem_matrixTangentSpace_iff_exists {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    {B : GL ι 𝕂} {V : _root_.Matrix ι ι 𝕂} :
    V ∈ matrixTangentSpace G B ↔
      ∃ X ∈ matrixLieSubmodule G, V = (B : _root_.Matrix ι ι 𝕂) * X := by
  rw [mem_matrixTangentSpace_iff]
  refine ⟨fun h ↦
    ⟨Units.val B⁻¹ * V, h, by rw [← _root_.Matrix.mul_assoc, B.mul_inv, _root_.Matrix.one_mul]⟩,
    ?_⟩
  rintro ⟨X, hX, rfl⟩; rwa [← _root_.Matrix.mul_assoc, B.inv_mul, _root_.Matrix.one_mul]

/-- The **matrix tangent bundle** $T(G) = \bigsqcup_{B \in G} T_B G$ of a matrix Lie group `G`. -/
@[expose] def MatrixTangentBundle (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] : Type _ :=
  Σ B : G, matrixTangentSpace G B.val

/-- Canonical left-trivialization equivalence $T(G) \simeq G \times \mathfrak{g}$. -/
@[expose] noncomputable def matrixTangentBundleEquiv (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] :
    MatrixTangentBundle G ≃ G × matrixLieSubmodule G where
  toFun | ⟨B, V⟩ => (B, ⟨Units.val B.val⁻¹ * V.val, mem_matrixTangentSpace_iff.mp V.property⟩)
  invFun | (B, X) => ⟨B, ⟨(B.val : _root_.Matrix ι ι 𝕂) * X.val, by
    rw [mem_matrixTangentSpace_iff, ← _root_.Matrix.mul_assoc, B.val.inv_mul, _root_.Matrix.one_mul]
    exact X.property⟩⟩
  left_inv := fun ⟨B, ⟨_, _⟩⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext
    (by dsimp only; rw [← _root_.Matrix.mul_assoc, B.val.mul_inv, _root_.Matrix.one_mul])))
  right_inv := fun ⟨B, ⟨_, _⟩⟩ ↦ Prod.ext rfl (Subtype.ext
    (by dsimp only; rw [← _root_.Matrix.mul_assoc, B.val.inv_mul, _root_.Matrix.one_mul]))

@[simp, grind =] theorem matrixTangentBundleEquiv_apply (G : Subgroup (GL ι 𝕂))
    [IsMatrixLieGroup G] (B : G) (V : matrixTangentSpace G B.val) :
    matrixTangentBundleEquiv G ⟨B, V⟩ =
      (B, ⟨Units.val B.val⁻¹ * V.val, mem_matrixTangentSpace_iff.mp V.property⟩) := rfl

@[simp, grind =] theorem matrixTangentBundleEquiv_symm_apply (G : Subgroup (GL ι 𝕂))
    [IsMatrixLieGroup G] (B : G) (X : matrixLieSubmodule G) :
    (matrixTangentBundleEquiv G).symm (B, X) =
      ⟨B, ⟨(B.val : _root_.Matrix ι ι 𝕂) * X.val, by
        rw [mem_matrixTangentSpace_iff, ← _root_.Matrix.mul_assoc, B.val.inv_mul,
          _root_.Matrix.one_mul]
        exact X.property⟩⟩ := rfl
end LieAlgebraAndTangentBundle

/-! ### 4. One-Parameter Subgroups, Velocity Characterization, and Matrix ODEs -/

section OneParameterAndODEs
variable {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕂]

/-- The continuous one-parameter subgroup `t ↦ expGL (t • X)` in `G` generated by `X`. -/
@[expose] noncomputable def matrixOneParameterSubgroup (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G]
    (X : matrixLieSubmodule G) : Multiplicative ℝ →ₜ* G where
  toFun t := ⟨expGL (Multiplicative.toAdd t • X.val),
    mem_matrixLieSubmodule_iff.mp X.property (Multiplicative.toAdd t)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' s t := Subtype.ext (by simp [toAdd_mul, expGL_add_smul])
  continuous_toFun :=
    (continuous_expGL.comp (continuous_toAdd.smul continuous_const)).subtype_mk _

@[simp, grind =] theorem matrixOneParameterSubgroup_apply (G : Subgroup (GL ι 𝕂))
    [IsMatrixLieGroup G] (X : matrixLieSubmodule G) (t : ℝ) :
    matrixOneParameterSubgroup G X (Multiplicative.ofAdd t) =
      ⟨expGL (t • X.val), mem_matrixLieSubmodule_iff.mp X.property t⟩ := rfl

section PrivateOperatorAux
open scoped Matrix.Norms.Operator Manifold
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] _root_.Matrix.linftyOpTopologicalSpace
attribute [local instance 2000] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing
private lemma matrixOneParameterSubgroup_injective_aux (G : Subgroup (GL ι 𝕂))
    [IsMatrixLieGroup G] : Function.Injective (matrixOneParameterSubgroup G) := by
  intro X Y hXY; apply Subtype.ext
  exact TauCeti.eq_of_forall_exp_smul_eq fun t ↦
    congrArg (fun γ : Multiplicative ℝ →ₜ* G ↦
      ((γ (Multiplicative.ofAdd t)).val : _root_.Matrix ι ι 𝕂)) hXY

private lemma matrixOneParameterSubgroup_surjective_aux (G : Subgroup (GL ι 𝕂))
    [IsMatrixLieGroup G] : Function.Surjective (matrixOneParameterSubgroup G) := by
  intro γ
  let φ : Multiplicative ℝ →ₜ* GL ι 𝕂 :=
    ⟨G.subtype.comp γ.toMonoidHom, continuous_subtypeVal.comp γ.continuous⟩
  obtain ⟨v, hv⟩ :=
    exists_eq_mulInvariantOneParameterSubgroup (I := 𝓘(ℝ, _root_.Matrix ι ι 𝕂)) (G := GL ι 𝕂) φ
  let X : _root_.Matrix ι ι 𝕂 := v
  have hv' : φ = TauCeti.expUnitHom X := hv.trans (mulInvariantOneParameterSubgroup_eq_expUnitHom X)
  have hγt (t : ℝ) : (γ (Multiplicative.ofAdd t)).val = expGL (t • X) := by
    have ht := congrArg Units.val (DFunLike.congr_fun hv' (Multiplicative.ofAdd t))
    rw [TauCeti.expUnitHom_apply, TauCeti.expUnit_coe] at ht; exact Units.ext ht
  have hX : X ∈ matrixLieSubmodule G :=
    mem_matrixLieSubmodule_iff.mpr fun t ↦ hγt t ▸ (γ (Multiplicative.ofAdd t)).property
  refine ⟨⟨X, hX⟩, ContinuousMonoidHom.ext fun t ↦ ?_⟩
  rw [← ofAdd_toAdd t]; exact Subtype.ext (hγt (Multiplicative.toAdd t)).symm

private lemma contDiff_exp_smul_aux (Y : _root_.Matrix ι ι 𝕂) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ NormedSpace.exp (t • Y)) :=
  (TauCeti.contDiff_exp_smul Y).of_le (by simp)

private lemma hasDerivAt_exp_smul_zero_aux (Y : _root_.Matrix ι ι 𝕂) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Y)) Y 0 := by
  simpa using hasDerivAt_exp_smul_const Y (0 : ℝ)

private lemma mem_matrixLieSubmodule_iff_exists_hasDerivAt_aux {G : Subgroup (GL ι 𝕂)}
    [IsMatrixLieGroup G] {X : _root_.Matrix ι ι 𝕂} :
    X ∈ matrixLieSubmodule G ↔
      ∃ γ : ℝ → _root_.Matrix ι ι 𝕂, Differentiable ℝ γ ∧
        (∀ t : ℝ, ∃ g ∈ G, (g : _root_.Matrix ι ι 𝕂) = γ t) ∧ γ 0 = 1 ∧ HasDerivAt γ X 0 := by
  constructor
  · intro hX
    exact ⟨fun t ↦ NormedSpace.exp (t • X),
      fun t ↦ (hasDerivAt_exp_smul_const X t).differentiableAt,
      fun t ↦ ⟨expGL (t • X), mem_matrixLieSubmodule_iff.mp hX t, rfl⟩,
      by simp, hasDerivAt_exp_smul_zero_aux X⟩
  · rintro ⟨γ, _, hmem, h0, hderiv⟩
    rw [mem_matrixLieSubmodule_iff, forall_expGL_smul_mem_iff_tauCeti]
    have hexp0_raw := TauCeti.hasStrictFDerivAt_exp (𝕂 := ℝ) (0 : _root_.Matrix ι ι 𝕂)
    rw [TauCeti.expFDeriv_zero] at hexp0_raw
    have hexp0 : HasStrictFDerivAt
        (NormedSpace.exp : _root_.Matrix ι ι 𝕂 → _root_.Matrix ι ι 𝕂)
        (ContinuousLinearEquiv.refl ℝ (_root_.Matrix ι ι 𝕂) :
          _root_.Matrix ι ι 𝕂 →L[ℝ] _root_.Matrix ι ι 𝕂) 0 :=
      hexp0_raw
    let L := hexp0.localInverse NormedSpace.exp
      (ContinuousLinearEquiv.refl ℝ (_root_.Matrix ι ι 𝕂)) (0 : _root_.Matrix ι ι 𝕂)
    have hL1 : L 1 = 0 := by
      have h := hexp0.localInverse_apply_image; rwa [NormedSpace.exp_zero] at h
    have hLderiv : HasFDerivAt L (ContinuousLinearMap.id ℝ (_root_.Matrix ι ι 𝕂)) 1 := by
      have h := hexp0.to_localInverse.hasFDerivAt; rwa [NormedSpace.exp_zero] at h
    have hLγ : HasDerivAt (L ∘ γ) X 0 := by
      simpa only [ContinuousLinearMap.id_apply] using (h0 ▸ hLderiv).comp_hasDerivAt 0 hderiv
    let t : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
    have ht_pos : ∀ m : ℕ, 0 < t m := fun m ↦ by positivity
    have ht_zero : Tendsto t atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ one_div ((m : ℝ) + 1)
    have ht_nhds : Tendsto t atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_zero, Eventually.of_forall fun m ↦ (ht_pos m).ne'⟩
    let Xn : ℕ → _root_.Matrix ι ι 𝕂 := fun m ↦ (t m)⁻¹ • L (γ (t m))
    have hXn : Tendsto Xn atTop (𝓝 X) :=
      ((hasDerivAt_iff_tendsto_slope.mp hLγ).comp ht_nhds).congr fun m ↦ by
        simp [Xn, slope_def_module, Function.comp_apply, h0, hL1]
    have hγ_tendsto : Tendsto (γ ∘ t) atTop (𝓝 1) := by
      rw [← h0]; exact hderiv.continuousAt.tendsto.comp ht_zero
    have hev_exp : ∀ᶠ m in atTop, NormedSpace.exp (t m • Xn m) = γ (t m) := by
      have hrinv := hexp0.eventually_right_inverse; rw [NormedSpace.exp_zero] at hrinv
      filter_upwards [hγ_tendsto.eventually hrinv] with m hm
      simpa only [Xn, Function.comp_apply, smul_inv_smul₀ (ht_pos m).ne'] using hm
    let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := _root_.Matrix ι ι 𝕂)
    have hclosed : IsClosed (G : Set (GL ι 𝕂)) := IsMatrixLieGroup.isClosed (G := G)
    refine TauCeti.Lie.mem_lieSubalgebraOfSubgroup_of_seq hclosed
      (Eventually.of_forall ht_pos) ht_zero
      (e.symm.toLinearEquiv.toContinuousLinearEquiv.continuous.tendsto X |>.comp hXn) ?_
    filter_upwards [hev_exp] with m hm
    obtain ⟨gm, hgmG, hgmval⟩ := hmem (t m)
    have hexp_eq : lieExp (t m • e.symm (Xn m)) = gm := by
      rw [← map_smul, TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_apply,
        lieExp_eq_expUnit, LinearEquiv.apply_symm_apply]
      exact Units.ext ((TauCeti.expUnit_coe _).trans (hm.trans hgmval.symm))
    exact hexp_eq ▸ hgmG

private lemma exp_neg_mul_exp_op (M : _root_.Matrix ι ι 𝕂) :
    NormedSpace.exp (-M) * NormedSpace.exp M = 1 := by
  rw [← NormedSpace.exp_add_of_commute ((Commute.refl M).neg_left), neg_add_cancel,
    NormedSpace.exp_zero]

private lemma autonomous_matrix_ode_iff_aux (A₀ X : _root_.Matrix ι ι 𝕂)
    (A : ℝ → _root_.Matrix ι ι 𝕂) :
    ((∀ t : ℝ, HasDerivAt A (A t * X) t) ∧ A 0 = A₀) ↔
      ∀ t : ℝ, A t = A₀ * NormedSpace.exp (t • X) := by
  constructor
  · rintro ⟨hA, h0⟩ t
    let F : ℝ → _root_.Matrix ι ι 𝕂 := fun s ↦ A s * NormedSpace.exp (s • (-X))
    have hFderiv (s : ℝ) : HasDerivAt F 0 s :=
      ((hA s).mul (hasDerivAt_exp_smul_const' (-X) s)).congr_deriv <| by
        simp only [_root_.Matrix.mul_neg, _root_.Matrix.neg_mul, _root_.Matrix.mul_assoc,
          add_neg_cancel]
    have hconst : F t = F 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hFderiv s).differentiableAt)
        (fun s ↦ (hFderiv s).deriv) t 0
    have hFt : F t * NormedSpace.exp (t • X) = A t := by
      dsimp only [F]
      rw [_root_.Matrix.mul_assoc, smul_neg, exp_neg_mul_exp_op, _root_.Matrix.mul_one]
    rw [← hFt, hconst, show F 0 = A₀ by simp [F, h0]]
  · intro h
    refine ⟨fun t ↦ ?_, by simp [h 0]⟩
    rw [show A = fun s ↦ A₀ * NormedSpace.exp (s • X) from funext h]
    dsimp only; rw [_root_.Matrix.mul_assoc]; exact (hasDerivAt_exp_smul_const X t).const_mul A₀

private lemma hasDerivAt_mul_exp_intervalIntegral_of_commute_aux (A₀ : _root_.Matrix ι ι 𝕂)
    {X : ℝ → _root_.Matrix ι ι 𝕂} (hX : Continuous X)
    (hcomm : ∀ t : ℝ, Commute (∫ τ in (0 : ℝ)..t, X τ) (X t)) :
    (A₀ * NormedSpace.exp (∫ τ in (0 : ℝ)..(0 : ℝ), X τ) = A₀) ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ A₀ * NormedSpace.exp (∫ τ in (0 : ℝ)..s, X τ))
        ((A₀ * NormedSpace.exp (∫ τ in (0 : ℝ)..t, X τ)) * X t) t := by
  refine ⟨by simp, fun t ↦ ?_⟩
  let Ω : ℝ → _root_.Matrix ι ι 𝕂 := fun s ↦ ∫ τ in (0 : ℝ)..s, X τ
  have hΩ : HasDerivAt Ω (X t) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hX.intervalIntegrable 0 t)
      (hX.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hX.continuousAt).hasDerivAt
  have hexp : HasDerivAt (fun s ↦ NormedSpace.exp (Ω s))
      (TauCeti.expFDeriv ℝ (Ω t) (X t)) t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (Ω t)).comp_hasDerivAt t hΩ
  have hdexp : TauCeti.expFDeriv ℝ (Ω t) (X t) = NormedSpace.exp (Ω t) * X t := by
    rw [TauCeti.Lie.expFDeriv_apply_eq_exp_mul_banachDexpFactor,
      TauCeti.Lie.banachDexpFactor_apply_eq_integral]
    congr 1
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        NormedSpace.exp (-(s • Ω t)) * X t * NormedSpace.exp (s • Ω t) = X t := fun s _ ↦ by
      rw [_root_.Matrix.mul_assoc, (((hcomm t).symm.smul_right s).exp_right).eq,
        ← _root_.Matrix.mul_assoc, exp_neg_mul_exp_op, _root_.Matrix.one_mul]
    exact (intervalIntegral.integral_congr hcongr).trans (by simp)
  rw [hdexp] at hexp; simpa only [Ω, _root_.Matrix.mul_assoc] using hexp.const_mul A₀

private lemma mem_orthogonal_lie_aux (Y : _root_.Matrix ι ι ℝ) :
    (∀ t : ℝ, NormedSpace.exp (t • Y) ∈ _root_.Matrix.orthogonalGroup ι ℝ) ↔ Yᵀ + Y = 0 :=
  (_root_.Matrix.forall_exp_smul_mem_orthogonalGroup_iff_mem_so Y).trans
    ((LieAlgebra.Orthogonal.mem_so ι ℝ Y).trans add_eq_zero_iff_eq_neg.symm)
end PrivateOperatorAux

/-- Distinct elements of `matrixLieSubmodule G` generate distinct one-parameter subgroups. -/
theorem matrixOneParameterSubgroup_injective (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] :
    Function.Injective (matrixOneParameterSubgroup G) := matrixOneParameterSubgroup_injective_aux G

/-- Every continuous one-parameter subgroup of `G` is generated by `matrixLieSubmodule G`. -/
theorem matrixOneParameterSubgroup_surjective (G : Subgroup (GL ι 𝕂)) [IsMatrixLieGroup G] :
    Function.Surjective (matrixOneParameterSubgroup G) :=
  matrixOneParameterSubgroup_surjective_aux G

/-- **Bijection between the real Lie algebra and continuous one-parameter subgroups.** -/
@[expose] noncomputable def matrixOneParameterSubgroupEquiv (G : Subgroup (GL ι 𝕂))
    [IsMatrixLieGroup G] :
    matrixLieSubmodule G ≃ (Multiplicative ℝ →ₜ* G) :=
  Equiv.ofBijective (matrixOneParameterSubgroup G)
    ⟨matrixOneParameterSubgroup_injective G, matrixOneParameterSubgroup_surjective G⟩

@[simp, grind =] theorem matrixOneParameterSubgroupEquiv_apply (G : Subgroup (GL ι 𝕂))
    [IsMatrixLieGroup G] (X : matrixLieSubmodule G) :
    matrixOneParameterSubgroupEquiv G X = matrixOneParameterSubgroup G X :=
  Equiv.ofBijective_apply _ _ X

private lemma coe_oneParameterSubgroup_eq_exp {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    (γ : Multiplicative ℝ →ₜ* G) :
    (fun t : ℝ ↦ ((γ (Multiplicative.ofAdd t)).val : _root_.Matrix ι ι 𝕂)) =
      fun t : ℝ ↦ NormedSpace.exp (t • (((matrixOneParameterSubgroupEquiv G).symm γ :
        matrixLieSubmodule G) : _root_.Matrix ι ι 𝕂)) := by
  funext t
  have hγ : matrixOneParameterSubgroup G ((matrixOneParameterSubgroupEquiv G).symm γ) = γ := by
    rw [← matrixOneParameterSubgroupEquiv_apply]
    exact (matrixOneParameterSubgroupEquiv G).apply_symm_apply γ
  conv_lhs => rw [← hγ]
  rw [matrixOneParameterSubgroup_apply, coe_expGL]

section PublicCalculusAndODEs
open scoped Matrix.Norms.Operator
/-- **Initial-velocity characterization of the matrix Lie algebra.** -/
theorem mem_matrixLieSubmodule_iff_exists_hasDerivAt {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    {X : _root_.Matrix ι ι 𝕂} :
    X ∈ matrixLieSubmodule G ↔
      ∃ γ : ℝ → _root_.Matrix ι ι 𝕂, Differentiable ℝ γ ∧
        (∀ t : ℝ, ∃ g ∈ G, (g : _root_.Matrix ι ι 𝕂) = γ t) ∧ γ 0 = 1 ∧ HasDerivAt γ X 0 :=
  mem_matrixLieSubmodule_iff_exists_hasDerivAt_aux

/-- **Automatic smoothness of continuous one-parameter subgroups.** -/
theorem contDiff_coe_oneParameterSubgroup {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    (γ : Multiplicative ℝ →ₜ* G) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ((γ (Multiplicative.ofAdd t)).val : _root_.Matrix ι ι 𝕂)) := by
  rw [coe_oneParameterSubgroup_eq_exp γ]; exact contDiff_exp_smul_aux _

/-- The initial velocity at `0` of `γ : Multiplicative ℝ →ₜ* G` recovers its generator. -/
theorem hasDerivAt_coe_oneParameterSubgroup_zero {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G]
    (γ : Multiplicative ℝ →ₜ* G) :
    HasDerivAt (fun t : ℝ ↦ ((γ (Multiplicative.ofAdd t)).val : _root_.Matrix ι ι 𝕂))
      (((matrixOneParameterSubgroupEquiv G).symm γ : matrixLieSubmodule G) :
        _root_.Matrix ι ι 𝕂) 0 := by
  rw [coe_oneParameterSubgroup_eq_exp γ]; exact hasDerivAt_exp_smul_zero_aux _

/-- **Existence and uniqueness for autonomous linear matrix ODEs.** -/
theorem autonomous_matrix_ode_iff (A₀ X : _root_.Matrix ι ι 𝕂) (A : ℝ → _root_.Matrix ι ι 𝕂) :
    ((∀ t : ℝ, HasDerivAt A (A t * X) t) ∧ A 0 = A₀) ↔
      ∀ t : ℝ, A t = A₀ * NormedSpace.exp (t • X) := autonomous_matrix_ode_iff_aux A₀ X A

/-- **Non-autonomous commuting matrix ODE.** -/
theorem hasDerivAt_mul_exp_intervalIntegral_of_commute (A₀ : _root_.Matrix ι ι 𝕂)
    {X : ℝ → _root_.Matrix ι ι 𝕂} (hX : Continuous X)
    (hcomm : ∀ t : ℝ, Commute (∫ τ in (0 : ℝ)..t, X τ) (X t)) :
    (A₀ * NormedSpace.exp (∫ τ in (0 : ℝ)..(0 : ℝ), X τ) = A₀) ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ A₀ * NormedSpace.exp (∫ τ in (0 : ℝ)..s, X τ))
        ((A₀ * NormedSpace.exp (∫ τ in (0 : ℝ)..t, X τ)) * X t) t :=
  hasDerivAt_mul_exp_intervalIntegral_of_commute_aux A₀ hX hcomm
end PublicCalculusAndODEs
end OneParameterAndODEs

/-! ### 5. Invertibility Dichotomy, Determinant Sign, Connected Components, and Witnesses -/

section AlgebraicODEAndWitnesses
/-- **Invertibility dichotomy for autonomous matrix ODEs.** -/
@[grind =] theorem isUnit_mul_exp_smul_iff {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕂] (A₀ X : _root_.Matrix ι ι 𝕂) (t : ℝ) :
    IsUnit (A₀ * NormedSpace.exp (t • X)) ↔ IsUnit A₀ :=
  (_root_.Matrix.isUnit_exp (t • X)).mul_right_iff

/-- **Jacobi determinant formula along matrix exponential trajectories.** -/
theorem det_mul_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ X : _root_.Matrix ι ι ℝ) (t : ℝ) :
    (A₀ * NormedSpace.exp (t • X)).det = A₀.det * Real.exp (t * X.trace) := by
  rw [_root_.Matrix.det_mul, _root_.Matrix.det_exp, _root_.Matrix.trace_smul, smul_eq_mul,
    Real.exp_eq_exp_ℝ]

@[grind =] theorem det_mul_exp_smul_pos_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ X : _root_.Matrix ι ι ℝ) (t : ℝ) :
    0 < (A₀ * NormedSpace.exp (t • X)).det ↔ 0 < A₀.det := by
  rw [det_mul_exp_smul, mul_pos_iff_of_pos_right (Real.exp_pos _)]

@[grind =] theorem det_mul_exp_smul_neg_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₀ X : _root_.Matrix ι ι ℝ) (t : ℝ) :
    (A₀ * NormedSpace.exp (t • X)).det < 0 ↔ A₀.det < 0 := by
  rw [det_mul_exp_smul]
  exact ⟨fun h ↦ neg_of_mul_neg_left h (Real.exp_pos _).le,
    fun h ↦ mul_neg_of_neg_of_pos h (Real.exp_pos _)⟩

/-- **Connected-component invariance in a matrix Lie group.** -/
theorem mul_expGL_smul_mem_connectedComponent {ι 𝕂 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕂] {G : Subgroup (GL ι 𝕂)} [IsMatrixLieGroup G] (B : G) {X : _root_.Matrix ι ι 𝕂}
    (hX : X ∈ matrixLieSubmodule G) (t : ℝ) :
    (⟨B.val * expGL (t • X), G.mul_mem B.property (mem_matrixLieSubmodule_iff.mp hX t)⟩ : G) ∈
      connectedComponent B := by
  let c : ℝ → G := fun s ↦
    ⟨B.val * expGL (s • X), G.mul_mem B.property (mem_matrixLieSubmodule_iff.mp hX s)⟩
  have hc : Continuous c :=
    (continuous_const.mul (continuous_expGL.comp (continuous_id.smul continuous_const))).subtype_mk
      _
  exact (isPreconnected_range hc).subset_connectedComponent ⟨0, Subtype.ext (by simp [c])⟩ ⟨t, rfl⟩

/-- The real Lie algebra of `specialLinearMatrixSubgroup ι 𝕂` consists of trace-zero matrices. -/
@[grind =] theorem mem_matrixLieSubmodule_specialLinear_iff {ι 𝕂 : Type*} [Fintype ι]
    [DecidableEq ι] [RCLike 𝕂] {X : _root_.Matrix ι ι 𝕂} :
    X ∈ matrixLieSubmodule (specialLinearMatrixSubgroup ι 𝕂) ↔ X.trace = 0 := by
  rw [mem_matrixLieSubmodule_iff]
  simp only [mem_specialLinearMatrixSubgroup_iff, coe_expGL,
    _root_.Matrix.forall_det_exp_smul_eq_one_iff_mem_sl, LieAlgebra.SpecialLinear.mem_sl_iff]

/-- The real Lie algebra of `orthogonalMatrixSubgroup ι` consists of skew-symmetric matrices. -/
@[grind =] theorem mem_matrixLieSubmodule_orthogonal_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : _root_.Matrix ι ι ℝ} :
    X ∈ matrixLieSubmodule (orthogonalMatrixSubgroup ι) ↔ Xᵀ + X = 0 := by
  have horth (M : _root_.Matrix ι ι ℝ) : Mᵀ * M = 1 ↔ M ∈ _root_.Matrix.orthogonalGroup ι ℝ := by
    rw [_root_.Matrix.mem_orthogonalGroup_iff, mul_eq_one_comm]
  exact mem_matrixLieSubmodule_iff.trans
    ((forall_congr' fun _ ↦ mem_orthogonalMatrixSubgroup_iff.trans (horth _)).trans
      (mem_orthogonal_lie_aux X))

/-- **Trace lower bound on $\exp(\mathfrak{sl}_2(\mathbb{R}))$.** Every `2 × 2` real matrix `X` of
trace zero satisfies `-2 ≤ (NormedSpace.exp X).trace`. -/
theorem trace_exp_ge_neg_two_of_trace_eq_zero_fin_two (X : _root_.Matrix (Fin 2) (Fin 2) ℝ)
    (hX : X.trace = 0) : -2 ≤ (NormedSpace.exp X).trace := by
  let M : _root_.Matrix (Fin 2) (Fin 2) ℝ := NormedSpace.exp ((1 / 2 : ℝ) • X)
  have hsq : NormedSpace.exp X = M * M := _root_.Matrix.exp_eq_mul_exp_half X
  have hdet : M.det = 1 := by
    rw [_root_.Matrix.det_exp, _root_.Matrix.trace_smul, hX, smul_zero, NormedSpace.exp_zero]
  rw [_root_.Matrix.det_fin_two] at hdet
  rw [hsq, _root_.Matrix.trace_fin_two, _root_.Matrix.mul_apply, _root_.Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  nlinarith [sq_nonneg (M 0 0 + M 1 1)]

/-- **Non-surjectivity of $\exp \colon \mathfrak{sl}_2(\mathbb{R}) \to \mathrm{SL}_2(\mathbb{R})$.**
The diagonal matrix `diag(-2, -1/2)` lies in `SL(2, ℝ)` with trace `-5/2 < -2`. -/
theorem exists_mem_specialLinear_not_mem_range_expGL :
    ∃ g ∈ specialLinearMatrixSubgroup (Fin 2) ℝ,
      ¬ ∃ X ∈ matrixLieSubmodule (specialLinearMatrixSubgroup (Fin 2) ℝ), expGL X = g := by
  let g : GL (Fin 2) ℝ :=
    Units.mkOfMulEqOne (_root_.Matrix.diagonal ![-2, (-1 / 2 : ℝ)])
      (_root_.Matrix.diagonal ![(-1 / 2 : ℝ), -2]) <| by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [_root_.Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨g, ?_, ?_⟩
  · rw [mem_specialLinearMatrixSubgroup_iff]
    change (_root_.Matrix.diagonal ![-2, (-1 / 2 : ℝ)]).det = 1
    rw [_root_.Matrix.det_fin_two]; simp; norm_num
  · rintro ⟨X, hX, heq⟩
    have hge := trace_exp_ge_neg_two_of_trace_eq_zero_fin_two X
      (mem_matrixLieSubmodule_specialLinear_iff.mp hX)
    have htr_g : (NormedSpace.exp X).trace = -5 / 2 := by
      rw [show NormedSpace.exp X = _root_.Matrix.diagonal ![-2, (-1 / 2 : ℝ)] from
        congrArg Units.val heq, _root_.Matrix.trace_fin_two]
      simp; norm_num
    linarith
end AlgebraicODEAndWitnesses

end PaperLib.Matrix
