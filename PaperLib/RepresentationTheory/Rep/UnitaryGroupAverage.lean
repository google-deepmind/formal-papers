module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.RepresentationTheory.CharacterTable.BlockRepresentation
import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition
import TauCeti.RepresentationTheory.CharacterTable.IsotypicProjection
import TauCeti.RepresentationTheory.CharacterTable.Wedderburn
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.RepresentationTheory.Continuous.Unitary.Equivalence
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Finite-Group Unitary Averaging and Isotypic Spectral Approximation

This module develops finite-group unitary averaging operators and deterministic isotypic spectral
approximation bounds on arbitrary (possibly infinite-dimensional) real or complex inner product
spaces.

## Main declarations

* `Representation.fullGroupAverageLM`, `Representation.fullGroupAverage`: the full group-averaging
  operator `|G|⁻¹ ∑ g, U g` of a finite-group unitary representation.
* `Representation.sampleGroupAverageLM`, `Representation.sampleGroupAverage`: the empirical
  sample-averaging operator `m⁻¹ ∑ j, U (S j)⁻¹` along a finite tuple `S : Fin m → G`.
* `Representation.invariantSubmodule`: the closed `G`-invariant submodule
  `{h : H | ∀ g, U g h = h}`.
* `Representation.isSymmetricProjection_fullGroupAverage`, `Representation.range_fullGroupAverage`,
  `Representation.fullGroupAverage_eq_starProjection`: `fullGroupAverage U hU` is the orthogonal
  projection onto `invariantSubmodule U`.
* `Representation.norm_sampleGroupAverage_sub_fullGroupAverage_le_one`: unconditional deterministic
  operator-norm bound `‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ 1`.
* `Representation.complexifyL2`, `Representation.norm_sampleGroupAverage_sub_fullGroupAverage_real`:
  lifting real unitary representations to `WithLp 2 (TauCeti.Complexification H)` preserves
  unitarity and the operator norm of `sampleGroupAverage - fullGroupAverage`.
* `Representation.unitaryIrrepDim`, `Representation.unitaryIrrep`,
  `Representation.unitaryIrrepRep`, `Representation.IsNontrivialIrrep`,
  `Representation.sum_nontrivial_unitaryIrrepRep_eq_zero`,
  `Representation.sum_nontrivial_unitaryIrrepDim_le`: canonical unitary irreducible
  representations indexed by `ConjClasses G`.
* `Representation.norm_sampleGroupAverage_sub_fullGroupAverage_le`,
  `Representation.norm_sampleGroupAverage_unitaryIrrepRep_le_of_intertwiner`: deterministic
  block-supremum spectral bound `‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ min 1 τ`
  across all `RCLike 𝕜` and arbitrary inner product spaces `H`, together with its sharpness
  under equivariant isometric embeddings of nontrivial irreducible blocks.

## References

* Behrooz Tahmasebi, Melanie Weber, *Sparse Data Augmentation for Optimization with Provable
  Guarantees*, arXiv:2609.08133 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace MonoidAlgebra

namespace Representation

section LinearMaps

variable {𝕜 G H : Type*} [Field 𝕜] [Group G] [AddCommGroup H] [Module 𝕜 H]

/-- The empirical group-averaging linear map `m⁻¹ • ∑ j : Fin m, U (S j)⁻¹` attached to a
tuple `S : Fin m → G`. -/
@[expose] def sampleGroupAverageLM (U : Representation 𝕜 G H) {m : ℕ} (S : Fin m → G) :
    H →ₗ[𝕜] H :=
  (m : 𝕜)⁻¹ • ∑ j : Fin m, U (S j)⁻¹

theorem sampleGroupAverageLM_def (U : Representation 𝕜 G H) {m : ℕ} (S : Fin m → G) :
    sampleGroupAverageLM U S = (m : 𝕜)⁻¹ • ∑ j : Fin m, U (S j)⁻¹ := rfl

@[simp, grind =]
theorem sampleGroupAverageLM_apply (U : Representation 𝕜 G H) {m : ℕ} (S : Fin m → G) (h : H) :
    sampleGroupAverageLM U S h = (m : 𝕜)⁻¹ • ∑ j : Fin m, U (S j)⁻¹ h := by
  simp [sampleGroupAverageLM]

section Finite

variable [Fintype G]

/-- The full group-averaging linear map `|G|⁻¹ • ∑ g : G, U g` of a representation of a finite
group `G`. -/
@[expose] def fullGroupAverageLM (U : Representation 𝕜 G H) : H →ₗ[𝕜] H :=
  ((Fintype.card G : ℕ) : 𝕜)⁻¹ • ∑ g : G, U g

theorem fullGroupAverageLM_def (U : Representation 𝕜 G H) :
    fullGroupAverageLM U = ((Fintype.card G : ℕ) : 𝕜)⁻¹ • ∑ g : G, U g := rfl

@[simp, grind =]
theorem fullGroupAverageLM_apply (U : Representation 𝕜 G H) (h : H) :
    fullGroupAverageLM U h = ((Fintype.card G : ℕ) : 𝕜)⁻¹ • ∑ g : G, U g h := by
  simp [fullGroupAverageLM]

end Finite

end LinearMaps

section InvariantSubmodule

variable {𝕜 G H : Type*} [CommRing 𝕜] [Group G] [AddCommGroup H] [Module 𝕜 H]

/-- The `G`-invariant submodule `{h : H | ∀ g : G, U g h = h}` of a representation `U`. -/
@[expose] def invariantSubmodule (U : Representation 𝕜 G H) : Submodule 𝕜 H where
  carrier := {h : H | ∀ g : G, U g h = h}
  zero_mem' g := map_zero (U g)
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c x hx g := by rw [map_smul, hx g]

theorem invariantSubmodule_def (U : Representation 𝕜 G H) :
    (invariantSubmodule U : Set H) = {h : H | ∀ g : G, U g h = h} := rfl

@[simp, grind =]
theorem mem_invariantSubmodule (U : Representation 𝕜 G H) (h : H) :
    h ∈ invariantSubmodule U ↔ ∀ g : G, U g h = h := Iff.rfl

/-- `invariantSubmodule U` coincides with `U.invariants`. -/
theorem invariantSubmodule_eq_invariants (U : Representation 𝕜 G H) :
    invariantSubmodule U = U.invariants := rfl

end InvariantSubmodule

section UnitaryOperators

variable {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma norm_unitary_apply (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) (g : G) (v : H) :
    ‖U g v‖ = ‖v‖ :=
  (LinearMap.norm_map_iff_inner_map_map (U g)).mpr (hU g) v

private lemma inner_unitary_left (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) (g : G) (v w : H) :
    ⟪U g v, w⟫_𝕜 = ⟪v, U g⁻¹ w⟫_𝕜 := by
  simpa [self_inv_apply] using hU g v (U g⁻¹ w)

private lemma norm_unitary_avg_le {ι : Type*} [Fintype ι] (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) (f : ι → G) (h : H) :
    ‖((Fintype.card ι : ℕ) : 𝕜)⁻¹ • ∑ i : ι, U (f i) h‖ ≤ ‖h‖ := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · have hpos' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hpos
    rw [norm_smul, norm_inv, RCLike.norm_natCast]
    calc ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ‖∑ i : ι, U (f i) h‖
        ≤ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, ‖U (f i) h‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos'.le)
      _ = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ _i : ι, ‖h‖ :=
          congrArg _ (Finset.sum_congr rfl fun i _ ↦ norm_unitary_apply U hU (f i) h)
      _ = ((Fintype.card ι : ℕ) : ℝ)⁻¹ * (((Fintype.card ι : ℕ) : ℝ) * ‖h‖) := by
          simp [nsmul_eq_mul]
      _ = ‖h‖ := inv_mul_cancel_left₀ hpos'.ne' _

/-- The empirical group-averaging continuous linear operator `m⁻¹ • ∑ j : Fin m, U (S j)⁻¹`
for a unitary representation `U`. -/
@[expose] def sampleGroupAverage (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) {m : ℕ} (S : Fin m → G) : H →L[𝕜] H :=
  (sampleGroupAverageLM U S).mkContinuous 1 fun h ↦ by
    rw [one_mul, sampleGroupAverageLM_apply]
    simpa only [Fintype.card_fin] using norm_unitary_avg_le U hU (fun j : Fin m ↦ (S j)⁻¹) h

theorem sampleGroupAverage_def (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) {m : ℕ} (S : Fin m → G) :
    (sampleGroupAverage U hU S : H →ₗ[𝕜] H) = sampleGroupAverageLM U S := rfl

@[simp, grind =]
theorem sampleGroupAverage_apply (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) {m : ℕ} (S : Fin m → G) (h : H) :
    sampleGroupAverage U hU S h = (m : 𝕜)⁻¹ • ∑ j : Fin m, U (S j)⁻¹ h := by
  simp only [sampleGroupAverage, LinearMap.mkContinuous_apply, sampleGroupAverageLM_apply]

/-- The empirical group-averaging operator is a contraction (`‖sampleGroupAverage U hU S‖ ≤ 1`). -/
theorem norm_sampleGroupAverage_le (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) {m : ℕ} (S : Fin m → G) :
    ‖sampleGroupAverage U hU S‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

section Finite

variable [Fintype G]

/-- The full group-averaging continuous linear operator `|G|⁻¹ • ∑ g : G, U g` for a unitary
representation `U` of a finite group `G`. -/
@[expose] def fullGroupAverage (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) : H →L[𝕜] H :=
  (fullGroupAverageLM U).mkContinuous 1 fun h ↦ by
    rw [one_mul, fullGroupAverageLM_apply]
    exact norm_unitary_avg_le U hU id h

theorem fullGroupAverage_def (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) :
    (fullGroupAverage U hU : H →ₗ[𝕜] H) = fullGroupAverageLM U := rfl

@[simp, grind =]
theorem fullGroupAverage_apply (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) (h : H) :
    fullGroupAverage U hU h = ((Fintype.card G : ℕ) : 𝕜)⁻¹ • ∑ g : G, U g h := by
  simp only [fullGroupAverage, LinearMap.mkContinuous_apply, fullGroupAverageLM_apply]

/-- The full group-averaging operator has operator norm at most `1`. -/
theorem norm_fullGroupAverage_le (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) :
    ‖fullGroupAverage U hU‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every vector in the image of `fullGroupAverage U hU` is `G`-invariant. -/
theorem apply_fullGroupAverage (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) (g : G) (v : H) :
    U g (fullGroupAverage U hU v) = fullGroupAverage U hU v := by
  simp only [fullGroupAverage_apply, map_smul, map_sum]
  have hmul : ∀ x : G, U g (U x v) = U (g * x) v := fun x ↦ by rw [map_mul, mul_apply_eq_comp]
  simp_rw [hmul]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft g) (fun x ↦ U x v))

/-- `fullGroupAverage U hU` fixes every vector in `invariantSubmodule U`. -/
theorem fullGroupAverage_eq_self_of_mem (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) {v : H}
    (hv : v ∈ invariantSubmodule U) :
    fullGroupAverage U hU v = v := by
  rw [fullGroupAverage_apply, Finset.sum_congr rfl fun g _ ↦ hv g, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

/-- For a unitary representation `U`, `fullGroupAverage U hU` is a symmetric projection. -/
theorem isSymmetricProjection_fullGroupAverage (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) :
    (fullGroupAverage U hU).toLinearMap.IsSymmetricProjection := by
  refine ⟨?_, ?_⟩
  · ext v
    rw [mul_apply_eq_comp, ContinuousLinearMap.coe_coe]
    exact fullGroupAverage_eq_self_of_mem U hU (apply_fullGroupAverage U hU · v)
  · intro v w
    simp only [ContinuousLinearMap.coe_coe, fullGroupAverage_apply, inner_smul_left,
      inner_smul_right, sum_inner, inner_sum]
    have hconj : conj ((Fintype.card G : ℕ) : 𝕜)⁻¹ = ((Fintype.card G : ℕ) : 𝕜)⁻¹ := by simp
    rw [hconj, Finset.sum_congr rfl fun g _ ↦ inner_unitary_left U hU g v w]
    exact congrArg _ (Equiv.sum_comp (Equiv.inv G) (fun g ↦ ⟪v, U g w⟫_𝕜))

/-- The range of `fullGroupAverage U hU` is `invariantSubmodule U`. -/
theorem range_fullGroupAverage (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) :
    LinearMap.range (fullGroupAverage U hU).toLinearMap = invariantSubmodule U := by
  ext v
  exact ⟨fun ⟨w, hw⟩ g ↦ hw ▸ apply_fullGroupAverage U hU g w,
    fun hv ↦ ⟨v, fullGroupAverage_eq_self_of_mem U hU hv⟩⟩

/-- `fullGroupAverage U hU` equals the orthogonal projection
`(invariantSubmodule U).starProjection`. -/
theorem fullGroupAverage_eq_starProjection (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    [(invariantSubmodule U).HasOrthogonalProjection] :
    fullGroupAverage U hU = (invariantSubmodule U).starProjection := by
  ext v
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (fun g ↦ apply_fullGroupAverage U hU g v) ?_).symm
  rw [Submodule.mem_orthogonal]
  intro w hw
  have hsymm : ⟪fullGroupAverage U hU w, v⟫_𝕜 = ⟪w, fullGroupAverage U hU v⟫_𝕜 :=
    (isSymmetricProjection_fullGroupAverage U hU).isSymmetric w v
  rw [inner_sub_right, ← hsymm, fullGroupAverage_eq_self_of_mem U hU hw, sub_self]

/-- For `0 < m`, composing `sampleGroupAverage U hU S` with `fullGroupAverage U hU` leaves
`fullGroupAverage U hU` unchanged. -/
theorem sampleGroupAverage_comp_fullGroupAverage (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) {m : ℕ} (hm : 0 < m) (S : Fin m → G) :
    (sampleGroupAverage U hU S).comp (fullGroupAverage U hU) = fullGroupAverage U hU := by
  ext v
  rw [ContinuousLinearMap.comp_apply, sampleGroupAverage_apply,
    Finset.sum_congr rfl fun j _ ↦ apply_fullGroupAverage U hU (S j)⁻¹ v, Finset.sum_const,
    Finset.card_fin, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]

/-- Unconditional deterministic bound: `‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ 1`. -/
theorem norm_sampleGroupAverage_sub_fullGroupAverage_le_one (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) {m : ℕ} (S : Fin m → G) :
    ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : sampleGroupAverage U hU S = 0 := by ext v; simp
    rw [hzero, zero_sub, norm_neg]
    exact norm_fullGroupAverage_le U hU
  · refine (sampleGroupAverage U hU S - fullGroupAverage U hU).opNorm_le_bound zero_le_one
      fun v ↦ ?_
    rw [one_mul]
    have hcomp : (sampleGroupAverage U hU S - fullGroupAverage U hU) v =
        sampleGroupAverage U hU S (v - fullGroupAverage U hU v) := by
      have h := DFunLike.congr_fun (sampleGroupAverage_comp_fullGroupAverage U hU hm S) v
      rw [ContinuousLinearMap.comp_apply] at h
      rw [sub_apply, map_sub, h]
    rw [hcomp]
    refine ((sampleGroupAverage U hU S).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (norm_sampleGroupAverage_le U hU S) (norm_nonneg _)).trans ?_)
    rw [one_mul]
    have horth : ⟪fullGroupAverage U hU v, v - fullGroupAverage U hU v⟫_𝕜 = 0 := by
      have hsymm : ⟪fullGroupAverage U hU (fullGroupAverage U hU v), v⟫_𝕜 =
          ⟪fullGroupAverage U hU v, fullGroupAverage U hU v⟫_𝕜 :=
        (isSymmetricProjection_fullGroupAverage U hU).isSymmetric (fullGroupAverage U hU v) v
      rw [fullGroupAverage_eq_self_of_mem U hU (apply_fullGroupAverage U hU · v)] at hsymm
      rw [inner_sub_right, hsymm, sub_self]
    have hpyth : ‖v‖ ^ 2 =
        ‖fullGroupAverage U hU v‖ ^ 2 + ‖v - fullGroupAverage U hU v‖ ^ 2 := by
      simpa only [add_sub_cancel, sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    nlinarith [sq_nonneg ‖fullGroupAverage U hU v‖]

end Finite

section FiniteClass

variable [Finite G]

/-- The invariant submodule of a unitary representation is closed. -/
theorem isClosed_invariantSubmodule (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) :
    IsClosed (invariantSubmodule U : Set H) := by
  let _ := Fintype.ofFinite G
  have hset : (invariantSubmodule U : Set H) = {v : H | fullGroupAverage U hU v = v} := by
    ext v
    exact ⟨fun hv ↦ fullGroupAverage_eq_self_of_mem U hU hv,
      fun hv g ↦ hv ▸ apply_fullGroupAverage U hU g v⟩
  rw [hset]
  exact isClosed_eq (fullGroupAverage U hU).continuous continuous_id

/-- The invariant submodule of a unitary representation admits an orthogonal projection. -/
theorem hasOrthogonalProjection_invariantSubmodule (U : Representation 𝕜 G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) :
    (invariantSubmodule U).HasOrthogonalProjection := by
  let _ := Fintype.ofFinite G
  rw [← range_fullGroupAverage U hU]
  exact (isSymmetricProjection_fullGroupAverage U hU).hasOrthogonalProjection_range

end FiniteClass

end UnitaryOperators

section Complexification

open TauCeti WithLp

private lemma complexification_re_sum {ι H : Type*} [AddCommGroup H] (s : Finset ι)
    (f : ι → Complexification H) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (⟨⟨Complexification.re, rfl⟩, fun _ _ ↦ rfl⟩ : Complexification H →+ H) f s

private lemma complexification_im_sum {ι H : Type*} [AddCommGroup H] (s : Finset ι)
    (f : ι → Complexification H) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum (⟨⟨Complexification.im, rfl⟩, fun _ _ ↦ rfl⟩ : Complexification H →+ H) f s

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lift a real representation `U : Representation ℝ G H` to the `L²` complexification
`WithLp 2 (TauCeti.Complexification H)`. -/
@[expose] def complexifyL2 (U : Representation ℝ G H) :
    Representation ℂ G (WithLp 2 (Complexification H)) where
  toFun g :=
    { toFun := fun z ↦ toLp 2 ⟨U g z.ofLp.re, U g z.ofLp.im⟩
      map_add' := fun z w ↦ ofLp_injective 2 (by ext <;> simp)
      map_smul' := fun c z ↦ ofLp_injective 2 (by ext <;> simp [map_sub, map_add, map_smul]) }
  map_one' := LinearMap.ext fun z ↦ ofLp_injective 2 (by ext <;> simp)
  map_mul' g h := LinearMap.ext fun z ↦
    ofLp_injective 2 (by ext <;> simp [mul_apply_eq_comp])

@[simp, grind =]
theorem ofLp_complexifyL2_apply (U : Representation ℝ G H) (g : G)
    (z : WithLp 2 (Complexification H)) :
    (U.complexifyL2 g z).ofLp = ⟨U g z.ofLp.re, U g z.ofLp.im⟩ := rfl

/-- Complexifying a real unitary representation yields a complex unitary representation on
`WithLp 2 (TauCeti.Complexification H)`. -/
theorem isUnitary_complexifyL2 (U : Representation ℝ G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_ℝ = ⟪v, w⟫_ℝ) :
    ∀ g (z w : WithLp 2 (Complexification H)),
      ⟪U.complexifyL2 g z, U.complexifyL2 g w⟫_ℂ = ⟪z, w⟫_ℂ := fun g _ _ ↦ by
  apply Complex.ext <;> simp [hU g]

/-- Complexifying `sampleGroupAverage` yields `sampleGroupAverage` of the complexified
representation. -/
theorem complexifyL2_sampleGroupAverage (U : Representation ℝ G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_ℝ = ⟪v, w⟫_ℝ) {m : ℕ} (S : Fin m → G) :
    (sampleGroupAverage U hU S).complexifyL2 =
      sampleGroupAverage U.complexifyL2 (isUnitary_complexifyL2 U hU) S := by
  refine ContinuousLinearMap.ext fun z ↦ ofLp_injective 2 ?_
  ext <;> simp [complexification_re_sum, complexification_im_sum]

section Finite

variable [Fintype G]

/-- Complexifying `fullGroupAverage` yields `fullGroupAverage` of the complexified
representation. -/
theorem complexifyL2_fullGroupAverage (U : Representation ℝ G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_ℝ = ⟪v, w⟫_ℝ) :
    (fullGroupAverage U hU).complexifyL2 =
      fullGroupAverage U.complexifyL2 (isUnitary_complexifyL2 U hU) := by
  refine ContinuousLinearMap.ext fun z ↦ ofLp_injective 2 ?_
  ext <;> simp [complexification_re_sum, complexification_im_sum]

/-- Complexification commutes with `sampleGroupAverage - fullGroupAverage`. -/
theorem complexifyL2_sampleGroupAverage_sub_fullGroupAverage (U : Representation ℝ G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_ℝ = ⟪v, w⟫_ℝ) {m : ℕ} (S : Fin m → G) :
    (sampleGroupAverage U hU S - fullGroupAverage U hU).complexifyL2 =
      sampleGroupAverage U.complexifyL2 (isUnitary_complexifyL2 U hU) S -
        fullGroupAverage U.complexifyL2 (isUnitary_complexifyL2 U hU) := by
  rw [sub_eq_add_neg, ContinuousLinearMap.complexifyL2_add, ← neg_one_smul ℝ,
    ContinuousLinearMap.complexifyL2_smul, neg_one_smul, ← sub_eq_add_neg,
    complexifyL2_sampleGroupAverage, complexifyL2_fullGroupAverage]

/-- The operator norm of `sampleGroupAverage U hU S - fullGroupAverage U hU` for a real unitary
representation equals that of its complexification. -/
theorem norm_sampleGroupAverage_sub_fullGroupAverage_real (U : Representation ℝ G H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_ℝ = ⟪v, w⟫_ℝ) {m : ℕ} (S : Fin m → G) :
    ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ =
      ‖sampleGroupAverage U.complexifyL2 (isUnitary_complexifyL2 U hU) S -
        fullGroupAverage U.complexifyL2 (isUnitary_complexifyL2 U hU)‖ := by
  rw [← ContinuousLinearMap.norm_complexifyL2,
    complexifyL2_sampleGroupAverage_sub_fullGroupAverage]

end Finite

end Complexification

section CanonicalUnitaryIrreps

private lemma natCard_ne_zero_complex (G : Type*) [Group G] [Finite G] :
    (Nat.card G : ℂ) ≠ 0 := by
  have _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

private noncomputable def wedderburnChoice (G : Type*) [Group G] [Fintype G] :
    Σ d : ConjClasses G → ℕ,
      (MonoidAlgebra ℂ G ≃ₐ[ℂ] Π C, Matrix (Fin (d C)) (Fin (d C)) ℂ) ×'
        ((∀ C, NeZero (d C)) ∧ ∑ᶠ C, d C ^ 2 = Nat.card G) :=
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (natCard_ne_zero_complex G)
  let h := TauCeti.exists_algEquiv_pi_matrix_conjClasses ℂ G
  let d := Classical.choose h
  let hd := Classical.choose_spec h
  let e := Classical.choice hd.2.2
  ⟨d, ⟨e, hd.1, hd.2.1⟩⟩

/-- Canonical dimension of the Wedderburn irreducible block indexed by `C : ConjClasses G`. -/
def unitaryIrrepDim (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) : ℕ :=
  (wedderburnChoice G).1 C

/-- Every Wedderburn block dimension `unitaryIrrepDim G C` is positive. -/
instance instNeZeroUnitaryIrrepDim (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) :
    NeZero (unitaryIrrepDim G C) :=
  (wedderburnChoice G).2.2.1 C

private noncomputable def wedderburnAlgEquiv (G : Type*) [Group G] [Fintype G] :
    MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π C : ConjClasses G, Matrix (Fin (unitaryIrrepDim G C)) (Fin (unitaryIrrepDim G C)) ℂ :=
  (wedderburnChoice G).2.1

/-- The sum of the squares of `unitaryIrrepDim G C` over all conjugacy classes equals `|G|`. -/
theorem finsum_unitaryIrrepDim_sq (G : Type*) [Group G] [Fintype G] :
    ∑ᶠ C : ConjClasses G, (unitaryIrrepDim G C) ^ 2 = Fintype.card G := by
  rw [← Nat.card_eq_fintype_card]
  exact (wedderburnChoice G).2.2.2

/-- The sum of the squares of `unitaryIrrepDim G C` over all conjugacy classes equals `|G|`. -/
theorem sum_unitaryIrrepDim_sq (G : Type*) [Group G] [Fintype G] [Fintype (ConjClasses G)] :
    ∑ C : ConjClasses G, (unitaryIrrepDim G C) ^ 2 = Fintype.card G := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_unitaryIrrepDim_sq G

private noncomputable def unitaryIrrepAux (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) :
    {π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin (unitaryIrrepDim G C))) //
      π.IsUnitary ∧ IsIrreducible π.toRepresentation ∧
        Nonempty ((TauCeti.blockRepresentation (wedderburnAlgEquiv G) C).Equiv
          π.toRepresentation)} := by
  let e := wedderburnAlgEquiv G
  let ρ₀ := TauCeti.blockRepresentation e C
  have hρ₀_irr : IsIrreducible ρ₀ := TauCeti.isIrreducible_blockRepresentation e C
  let _ : TopologicalSpace G := ⊥
  let _ : DiscreteTopology G := ⟨rfl⟩
  let π₀ : ContRepresentation ℂ G (Fin (unitaryIrrepDim G C) → ℂ) :=
    ContRepresentation.ofMonoidHom
      { toFun := fun g ↦ (ρ₀ g).toContinuousLinearMap
        map_one' := ContinuousLinearMap.ext fun x ↦ by simp
        map_mul' := fun g h ↦ ContinuousLinearMap.ext fun x ↦ by
          simp [map_mul, mul_apply_eq_comp] }
  let E : (Fin (unitaryIrrepDim G C) → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin (unitaryIrrepDim G C)) :=
    (EuclideanSpace.equiv (Fin (unitaryIrrepDim G C)) ℂ).symm
  let π₁ : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin (unitaryIrrepDim G C))) :=
    ContinuousLinearEquiv.congr E π₀
  let hunit := ContRepresentation.exists_isUnitary_congr π₁ continuous_of_discreteTopology
  let u := Classical.choose hunit
  let hu := Classical.choose_spec hunit
  let π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin (unitaryIrrepDim G C))) :=
    ContinuousLinearEquiv.congr u π₁
  have hπ_irr : IsIrreducible π.toRepresentation :=
    ContinuousLinearEquiv.isIrreducible_congr u
      (ContinuousLinearEquiv.isIrreducible_congr E hρ₀_irr)
  have heq : Nonempty (ρ₀.Equiv π.toRepresentation) := by
    let φ : (Fin (unitaryIrrepDim G C) → ℂ) ≃ₗ[ℂ]
        EuclideanSpace ℂ (Fin (unitaryIrrepDim G C)) :=
      (E.trans u).toLinearEquiv
    refine ⟨Equiv.mk φ fun g ↦ LinearMap.ext fun x ↦ ?_⟩
    rw [show π = ContinuousLinearEquiv.congr (E.trans u) π₀ from
      ContinuousLinearEquiv.congr_congr E u π₀]
    change φ (ρ₀ g x) = ((E.trans u).congr π₀) g ((E.trans u) x)
    rw [ContinuousLinearEquiv.congr_apply (E.trans u) π₀ g ((E.trans u) x),
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  exact ⟨π, hu, hπ_irr, heq⟩

/-- Canonical continuous unitary irreducible representation of `G` indexed by `C : ConjClasses G`,
acting on `EuclideanSpace ℂ (Fin (unitaryIrrepDim G C))`. -/
def unitaryIrrep (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) :
    ContRepresentation ℂ G (EuclideanSpace ℂ (Fin (unitaryIrrepDim G C))) :=
  (unitaryIrrepAux G C).val

/-- Canonical unitary irreducible representation of `G` indexed by `C : ConjClasses G`,
acting on `EuclideanSpace ℂ (Fin (unitaryIrrepDim G C))`. -/
@[expose] def unitaryIrrepRep (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) :
    Representation ℂ G (EuclideanSpace ℂ (Fin (unitaryIrrepDim G C))) :=
  (unitaryIrrep G C).toRepresentation

/-- Each canonical representation `unitaryIrrep G C` is unitary. -/
theorem isUnitary_unitaryIrrep (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) :
    (unitaryIrrep G C).IsUnitary :=
  (unitaryIrrepAux G C).property.1

/-- Each canonical representation `unitaryIrrepRep G C` preserves the inner product. -/
theorem isUnitary_unitaryIrrepRep (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) :
    ∀ g (v w : EuclideanSpace ℂ (Fin (unitaryIrrepDim G C))),
      ⟪unitaryIrrepRep G C g v, unitaryIrrepRep G C g w⟫_ℂ = ⟪v, w⟫_ℂ :=
  (isUnitary_unitaryIrrep G C).inner_map_map

/-- Each canonical representation `unitaryIrrepRep G C` is irreducible. -/
theorem isIrreducible_unitaryIrrepRep (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) :
    IsIrreducible (unitaryIrrepRep G C) :=
  (unitaryIrrepAux G C).property.2.1

/-- Distinct conjugacy classes index pairwise inequivalent representations
`unitaryIrrepRep G C`. -/
theorem pairwise_isEmpty_equiv_unitaryIrrepRep (G : Type*) [Group G] [Fintype G] :
    Pairwise fun C D : ConjClasses G ↦
      IsEmpty ((unitaryIrrepRep G C).Equiv (unitaryIrrepRep G D)) := by
  intro C D hCD
  obtain ⟨φC⟩ := (unitaryIrrepAux G C).property.2.2
  obtain ⟨φD⟩ := (unitaryIrrepAux G D).property.2.2
  have hempty : IsEmpty ((TauCeti.blockRepresentation (wedderburnAlgEquiv G) C).Equiv
      (TauCeti.blockRepresentation (wedderburnAlgEquiv G) D)) :=
    TauCeti.isEmpty_equiv_blockRepresentation (wedderburnAlgEquiv G) hCD
  exact ⟨fun ψ ↦ hempty.false ((φC.trans ψ).trans φD.symm)⟩

/-- Predicate asserting that the canonical irreducible representation at `C : ConjClasses G` is
not equivalent to the trivial `1`-dimensional representation. -/
@[expose] def IsNontrivialIrrep (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) : Prop :=
  IsEmpty ((unitaryIrrepRep G C).Equiv (trivial ℂ G ℂ))

theorem isNontrivialIrrep_def (G : Type*) [Group G] [Fintype G] (C : ConjClasses G) :
    IsNontrivialIrrep G C ↔ IsEmpty ((unitaryIrrepRep G C).Equiv (trivial ℂ G ℂ)) := Iff.rfl

private theorem exists_nonempty_equiv_trivial (G : Type*) [Group G] [Fintype G] :
    ∃ C₀ : ConjClasses G, Nonempty ((unitaryIrrepRep G C₀).Equiv (trivial ℂ G ℂ)) := by
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (natCard_ne_zero_complex G)
  have _ : ∀ C, IsIrreducible (unitaryIrrepRep G C) := isIrreducible_unitaryIrrepRep G
  obtain ⟨C₀, ⟨φ₀⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv (unitaryIrrepRep G)
    (pairwise_isEmpty_equiv_unitaryIrrepRep G) rfl (trivial ℂ G ℂ)
  exact ⟨C₀, ⟨φ₀.symm⟩⟩

/-- For every nontrivial irreducible block `C`, the group sum `∑ g : G, unitaryIrrepRep G C g`
vanishes. -/
theorem sum_nontrivial_unitaryIrrepRep_eq_zero (G : Type*) [Group G] [Fintype G]
    (C : ConjClasses G) (hC : IsNontrivialIrrep G C) :
    ∑ g : G, unitaryIrrepRep G C g = 0 := by
  have hirr : IsIrreducible (unitaryIrrepRep G C) := isIrreducible_unitaryIrrepRep G C
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.zero_apply]
  set w : EuclideanSpace ℂ (Fin (unitaryIrrepDim G C)) := ∑ g : G, unitaryIrrepRep G C g v
  have hw : w ∈ (unitaryIrrepRep G C).invariants := by
    intro h
    simp only [w, map_sum]
    have hmul : ∀ g : G, unitaryIrrepRep G C h (unitaryIrrepRep G C g v) =
        unitaryIrrepRep G C (h * g) v := fun g ↦ by rw [map_mul, mul_apply_eq_comp]
    simp_rw [hmul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g ↦ unitaryIrrepRep G C g v)
  by_contra hw0
  have hne : (unitaryIrrepRep G C).invariants ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨w, hw, hw0⟩
  have hdim : unitaryIrrepDim G C = 1 := by
    simpa only [finrank_euclideanSpace_fin] using hirr.finrank_eq_one_of_invariants_ne_bot hne
  have htriv : unitaryIrrepRep G C =
      trivial ℂ G (EuclideanSpace ℂ (Fin (unitaryIrrepDim G C))) :=
    hirr.eq_trivial_of_invariants_ne_bot hne
  have _ : Unique (Fin (unitaryIrrepDim G C)) := hdim ▸ inferInstance
  let e1 : EuclideanSpace ℂ (Fin (unitaryIrrepDim G C)) ≃ₗ[ℂ] ℂ :=
    (EuclideanSpace.equiv (Fin (unitaryIrrepDim G C)) ℂ).toLinearEquiv.trans
      (LinearEquiv.funUnique (Fin (unitaryIrrepDim G C)) ℂ ℂ)
  exact hC.false (Equiv.mk e1 fun g ↦ LinearMap.ext fun x ↦ by rw [htriv]; simp)

/-- For every nontrivial irreducible block `C`, the continuous group sum
`∑ g : G, unitaryIrrep G C g` vanishes. -/
theorem sum_nontrivial_unitaryIrrep_eq_zero (G : Type*) [Group G] [Fintype G]
    (C : ConjClasses G) (hC : IsNontrivialIrrep G C) :
    ∑ g : G, unitaryIrrep G C g = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hterm : ∀ g : G, unitaryIrrep G C g v = unitaryIrrepRep G C g v := fun _ ↦ rfl
  simpa only [LinearMap.sum_apply, LinearMap.zero_apply, sum_apply, zero_apply, hterm] using
    DFunLike.congr_fun (sum_nontrivial_unitaryIrrepRep_eq_zero G C hC) v

/-- The sum of dimensions of all nontrivial irreducible representations of `G` is at most
`|G| - 1`. -/
theorem sum_nontrivial_unitaryIrrepDim_le (G : Type*) [Group G] [Fintype G]
    [Fintype (ConjClasses G)] [DecidablePred (IsNontrivialIrrep G)] :
    ∑ C ∈ Finset.univ.filter (IsNontrivialIrrep G), unitaryIrrepDim G C ≤ Fintype.card G - 1 := by
  obtain ⟨C₀, ⟨φ₀⟩⟩ := exists_nonempty_equiv_trivial G
  have hC₀_not : ¬ IsNontrivialIrrep G C₀ := fun h ↦ h.false φ₀
  have hC₀_dim : unitaryIrrepDim G C₀ = 1 := by
    simpa only [finrank_euclideanSpace_fin, Module.finrank_self] using
      φ₀.toLinearEquiv.finrank_eq
  have hle_sq : ∑ C ∈ Finset.univ.filter (IsNontrivialIrrep G), unitaryIrrepDim G C ≤
      ∑ C ∈ Finset.univ.filter (IsNontrivialIrrep G), (unitaryIrrepDim G C) ^ 2 :=
    Finset.sum_le_sum fun C _ ↦ Nat.le_self_pow (by decide) (unitaryIrrepDim G C)
  let _ := Classical.decEq (ConjClasses G)
  have hsub : Finset.univ.filter (IsNontrivialIrrep G) ⊆ Finset.univ.erase C₀ := fun C hC ↦
    Finset.mem_erase.mpr
      ⟨fun hEq ↦ hC₀_not (hEq ▸ (Finset.mem_filter.mp hC).2), Finset.mem_univ C⟩
  have hle_erase : ∑ C ∈ Finset.univ.filter (IsNontrivialIrrep G), (unitaryIrrepDim G C) ^ 2 ≤
      ∑ C ∈ Finset.univ.erase C₀, (unitaryIrrepDim G C) ^ 2 :=
    Finset.sum_le_sum_of_subset hsub
  have hadd_erase := Finset.add_sum_erase Finset.univ
    (fun C ↦ (unitaryIrrepDim G C) ^ 2) (Finset.mem_univ C₀)
  rw [sum_unitaryIrrepDim_sq G, hC₀_dim, one_pow] at hadd_erase
  omega

/-- Finsum version of `sum_nontrivial_unitaryIrrepDim_le` requiring no
`Fintype (ConjClasses G)` instance. -/
theorem finsum_nontrivial_unitaryIrrepDim_le (G : Type*) [Group G] [Fintype G]
    [DecidablePred (IsNontrivialIrrep G)] :
    (∑ᶠ C : ConjClasses G, if IsNontrivialIrrep G C then unitaryIrrepDim G C else 0) ≤
      Fintype.card G - 1 := by
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  exact sum_nontrivial_unitaryIrrepDim_le G

section SpectralBound

private lemma asAlgebraHom_apply_eq_sum {G W : Type*} [Group G] [Fintype G]
    [AddCommGroup W] [Module ℂ W] (U : Representation ℂ G W) (a : ℂ[G]) (z : W) :
    U.asAlgebraHom a z = ∑ g : G, a.coeff g • U g z := by
  have ha : a = ∑ g : G, MonoidAlgebra.single g (a.coeff g) := by ext h; simp
  conv_lhs => rw [ha]
  simp [map_sum, asAlgebraHom_single]

private lemma norm_sum_sq_of_pairwise_inner_eq_zero {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (f : ι → E)
    (hf : Pairwise fun i j ↦ ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have hsum_re : ∀ (t : Finset ι) (g : ι → ℂ), (∑ j ∈ t, g j).re = ∑ j ∈ t, (g j).re :=
    fun t g ↦ by induction t using Finset.cons_induction <;> simp [*]
  have hre_sq : ∀ r : ℝ, ((algebraMap ℝ ℂ r) ^ 2).re = r ^ 2 := fun r ↦ by simp [sq]
  have h1 : (⟪∑ i ∈ s, f i, ∑ j ∈ s, f j⟫_ℂ).re = ∑ i ∈ s, ‖f i‖ ^ 2 := by
    rw [sum_inner, hsum_re]
    simp_rw [inner_sum, hsum_re]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hf hji, Complex.zero_re])
      (fun hni ↦ absurd hi hni)]
    rw [inner_self_eq_norm_sq_to_K, hre_sq ‖f i‖]
  rw [inner_self_eq_norm_sq_to_K, hre_sq ‖∑ i ∈ s, f i‖] at h1
  exact h1

private lemma sampleGroupAverage_unitaryIrrepRep_eq (G : Type*) [Group G] [Fintype G]
    {m : ℕ} (S : Fin m → G) (C : ConjClasses G) :
    sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S =
      (m : ℂ)⁻¹ • ∑ j : Fin m, (unitaryIrrepRep G C (S j)⁻¹).toContinuousLinearMap := by
  ext v; simp

private lemma complex_norm_sampleGroupAverage_sub_fullGroupAverage_le
    {G W : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (U : Representation ℂ G W) (hU : ∀ g v w, ⟪U g v, U g w⟫_ℂ = ⟪v, w⟫_ℂ)
    {m : ℕ} (hm : 0 < m) (S : Fin m → G) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ_bound : ∀ C, IsNontrivialIrrep G C →
      ‖(m : ℂ)⁻¹ • ∑ j : Fin m, (unitaryIrrepRep G C (S j)⁻¹).toContinuousLinearMap‖ ≤ τ) :
    ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ τ := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (natCard_ne_zero_complex G)
  have _ : ∀ C, IsIrreducible (unitaryIrrepRep G C) := isIrreducible_unitaryIrrepRep G
  let ρ := unitaryIrrepRep G
  let e : ConjClasses G → ℂ[G] := fun C ↦ TauCeti.Representation.primitiveCentralIdempotent (ρ C)
  let P : ConjClasses G → (W →L[ℂ] W) :=
    fun C ↦ LinearMap.toContinuousLinearMap (U.asAlgebraHom (e C))
  have hP_toLM : ∀ C, (P C : W →ₗ[ℂ] W) = U.asAlgebraHom (e C) := fun C ↦ by ext x; simp [P]
  have hP_apply : ∀ C (x : W), P C x = U.asAlgebraHom (e C) x := fun C x ↦ by simp [P]
  have hP_symm : ∀ C, (P C : W →ₗ[ℂ] W).IsSymmetric := fun C ↦ by
    rw [hP_toLM C]
    exact (isSymmetricProjection_asAlgebraHom_primitiveCentralIdempotent (ρ C) U hU).isSymmetric
  have hP_idem : ∀ C x, P C (P C x) = P C x := fun C x ↦ by
    have hid := (TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent
      (ρ C)).map U.asAlgebraHom
    simp only [hP_apply]
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hid x
  have hP_ortho : ∀ C D, C ≠ D → ∀ x y : W, ⟪P C x, P D y⟫_ℂ = 0 := by
    intro C D hCD x y
    rw [(hP_symm C).apply_clm x (P D y)]
    have hmul : P C (P D y) = U.asAlgebraHom (e C * e D) y := by
      simp only [hP_apply, map_mul, mul_apply_eq_comp]
    rw [hmul, TauCeti.Representation.primitiveCentralIdempotent_mul_eq_zero ρ
      (pairwise_isEmpty_equiv_unitaryIrrepRep G) hCD, map_zero, LinearMap.zero_apply,
      inner_zero_right]
  have hP_sum : ∀ x : W, ∑ C : ConjClasses G, P C x = x := fun x ↦ by
    have hsum : ∑ C : ConjClasses G, e C = 1 :=
      TauCeti.Representation.sum_primitiveCentralIdempotent ρ
        (pairwise_isEmpty_equiv_unitaryIrrepRep G) rfl
    have hmap : ∑ C : ConjClasses G, U.asAlgebraHom (e C) = 1 := by
      rw [← map_sum, hsum, map_one]
    simp only [hP_apply]
    simpa using DFunLike.congr_fun hmap x
  have hP_comm_U : ∀ C g (x : W), U g (P C x) = P C (U g x) := fun C g x ↦ by
    have hmap := DFunLike.congr_fun (congrArg U.asAlgebraHom
      (Subalgebra.mem_center_iff.mp
        (TauCeti.Representation.primitiveCentralIdempotent_mem_center (ρ C))
        (MonoidAlgebra.single g (1 : ℂ)))) x
    simpa [P, e, map_mul, mul_apply_eq_comp] using hmap
  let T := sampleGroupAverage U hU S - fullGroupAverage U hU
  have hP_comm_T : ∀ C (x : W), P C (T x) = T (P C x) := fun C x ↦ by
    simp only [T, sub_apply, map_sub, sampleGroupAverage_apply,
      fullGroupAverage_apply, map_smul, map_sum, hP_comm_U]
  have htriv_char : ∀ g : G, character (trivial ℂ G ℂ) g = 1 := fun g ↦ by
    change LinearMap.trace ℂ ℂ LinearMap.id = 1; simp
  -- Bound `‖T x‖ ≤ τ * ‖x‖` on each isotypic block `C`
  have hblock : ∀ C : ConjClasses G, ∀ x ∈ LinearMap.range (P C).toLinearMap,
      ‖T x‖ ≤ τ * ‖x‖ := by
    intro C
    by_cases hC : IsNontrivialIrrep G C
    · -- Nontrivial irreducible block: `fullGroupAverage` vanishes and `sampleGroupAverage`
      -- is bounded by `τ` via strong induction on `finrank ℂ M` for invariant `M ≤ range (P C)`.
      have hG_zero : ∀ x ∈ LinearMap.range (P C).toLinearMap, fullGroupAverage U hU x = 0 := by
        rintro _ ⟨y, rfl⟩
        have havg_eq : (fullGroupAverage U hU : W →ₗ[ℂ] W) =
            U.asAlgebraHom (TauCeti.Representation.primitiveCentralIdempotent
              (trivial ℂ G ℂ)) := by
          ext z
          rw [ContinuousLinearMap.coe_coe, fullGroupAverage_apply, asAlgebraHom_apply_eq_sum,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          simp [TauCeti.Representation.primitiveCentralIdempotent_coeff, htriv_char,
            Nat.card_eq_fintype_card]
        have hmul0 : TauCeti.Representation.primitiveCentralIdempotent
            (trivial ℂ G ℂ) * e C = 0 := by
          rw [TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent]
          exact ite_eq_right_iff.mpr fun ⟨φ⟩ ↦ (hC.false φ.symm).elim
        calc fullGroupAverage U hU (P C y)
            = U.asAlgebraHom (TauCeti.Representation.primitiveCentralIdempotent
                (trivial ℂ G ℂ)) (U.asAlgebraHom (e C) y) := by
              rw [hP_apply]
              exact DFunLike.congr_fun havg_eq (U.asAlgebraHom (e C) y)
          _ = U.asAlgebraHom (TauCeti.Representation.primitiveCentralIdempotent
                (trivial ℂ G ℂ) * e C) y := by
              rw [map_mul, mul_apply_eq_comp]
          _ = 0 := by rw [hmul0, map_zero, LinearMap.zero_apply]
      have hind_sub : ∀ (n : ℕ) (M : Submodule ℂ W),
          Module.finrank ℂ M ≤ n →
          (∀ g, ∀ x ∈ M, U g x ∈ M) →
          M ≤ LinearMap.range (P C).toLinearMap →
          ∀ x ∈ M, ‖sampleGroupAverage U hU S x‖ ≤ τ * ‖x‖ := by
        intro n
        induction n with
        | zero =>
          intro M hfin _ _ x hx
          rw [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hfin), Submodule.mem_bot] at hx
          simp [hx]
        | succ n ih =>
          intro M hfin hMinv hMle x hx
          rcases eq_or_ne M ⊥ with rfl | hMne
          · rw [Submodule.mem_bot] at hx; simp [hx]
          · have _ : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hMne
            let U_M := U.subrepresentation M hMinv
            obtain ⟨N_sub, hN_ne, hN_irr⟩ := exists_isIrreducible_subrepresentation U_M
            let N : Submodule ℂ W := N_sub.toSubmodule.map M.subtype
            have hNM : N ≤ M := Submodule.map_subtype_le M N_sub.toSubmodule
            have hNne : N ≠ ⊥ := fun hbot ↦ hN_ne <| Subrepresentation.toSubmodule_injective <| by
              rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]
              intro y hy
              have hym : (M.subtype y : W) ∈ N := Submodule.mem_map_of_mem hy
              rw [hbot, Submodule.mem_bot] at hym
              exact Subtype.ext hym
            have hNle : N ≤ LinearMap.range (P C).toLinearMap := hNM.trans hMle
            have hNinv : ∀ g, ∀ y ∈ N, U g y ∈ N := by
              rintro g _ ⟨y, hy, rfl⟩
              exact ⟨U_M g y, N_sub.apply_mem_toSubmodule g hy, rfl⟩
            let U_N := U.subrepresentation N hNinv
            have hU_N_irr : IsIrreducible U_N := by
              let eMN : N_sub.toSubmodule ≃ₗ[ℂ] N :=
                { toFun := fun y ↦ ⟨M.subtype y, Submodule.mem_map_of_mem y.property⟩
                  invFun := fun z ↦ ⟨⟨z.val, hNM z.property⟩, by
                    obtain ⟨y, hy, hyz⟩ := z.property
                    exact (Subtype.ext hyz : y = ⟨z.val, hNM z.property⟩) ▸ hy⟩
                  left_inv := fun _ ↦ Subtype.ext rfl
                  right_inv := fun _ ↦ Subtype.ext rfl
                  map_add' := fun _ _ ↦ Subtype.ext rfl
                  map_smul' := fun _ _ ↦ Subtype.ext rfl }
              exact isIrreducible_of_linearEquiv eMN (fun _ _ ↦ Subtype.ext rfl) hN_irr
            have hU_N_unit : ∀ g (u v : N), ⟪U_N g u, U_N g v⟫_ℂ = ⟪u, v⟫_ℂ := fun g u v ↦
              hU g u v
            have _ : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hNne
            -- Identify `U_N` with `ρ C` up to equivalence, then rescale to a linear isometry
            have hUN_equiv : Nonempty ((ρ C).Equiv U_N) := by
              obtain ⟨D, ⟨φD⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv ρ
                (pairwise_isEmpty_equiv_unitaryIrrepRep G) rfl U_N
              obtain ⟨y₀, hy₀⟩ := exists_ne (0 : N)
              have hy₀_fix : U_N.asAlgebraHom (e C) y₀ = y₀ := by
                obtain ⟨z, hz⟩ := hNle y₀.property
                apply Subtype.ext
                rw [asAlgebraHom_apply_eq_sum, AddSubmonoidClass.coe_finsetSum]
                simp only [SetLike.val_smul]
                have hU_eq := (asAlgebraHom_apply_eq_sum U (e C) (y₀ : W)).symm
                change (∑ g : G, (e C).coeff g • U g (y₀ : W)) = (y₀ : W)
                rw [hU_eq, ← hP_apply, ← (hz : P C z = (y₀ : W))]
                exact hP_idem C z
              have hCD : D = C := by
                by_contra hneCD
                let u₀ := φD y₀
                have hu₀ : u₀ ≠ 0 := fun h ↦ hy₀ (φD.injective (by simpa [u₀] using h))
                have hact : (ρ D).asAlgebraHom (e C) u₀ = u₀ := by
                  have hinter_sum : (ρ D).asAlgebraHom (e C) (φD y₀) =
                      φD (U_N.asAlgebraHom (e C) y₀) := by
                    rw [asAlgebraHom_apply_eq_sum, asAlgebraHom_apply_eq_sum, map_sum]
                    refine Finset.sum_congr rfl fun g _ ↦ ?_
                    rw [map_smul]
                    exact congrArg _
                      (LinearMap.ext_iff.mp (φD.toIntertwiningMap.isIntertwining' g) y₀).symm
                  change (ρ D).asAlgebraHom (e C) (φD y₀) = φD y₀
                  rw [hinter_sum, hy₀_fix]
                have hzero : (ρ D).asAlgebraHom (e C) = 0 := by
                  rw [TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent]
                  exact ite_eq_right_iff.mpr fun ⟨ψ⟩ ↦
                    ((pairwise_isEmpty_equiv_unitaryIrrepRep G (Ne.symm hneCD)).false ψ).elim
                rw [hzero, LinearMap.zero_apply] at hact
                exact hu₀ hact.symm
              exact ⟨hCD ▸ φD.symm⟩
            obtain ⟨φ⟩ := hUN_equiv
            let π_N : ContRepresentation ℂ G N :=
              ContRepresentation.ofMonoidHom
                { toFun := fun g ↦ (U_N g).toContinuousLinearMap
                  map_one' := ContinuousLinearMap.ext fun y ↦ by simp
                  map_mul' := fun g h ↦ ContinuousLinearMap.ext fun y ↦ by simp [map_mul] }
            have hpiN_apply : ∀ (g : G) (y : N), π_N g y = U_N g y := fun _ _ ↦ rfl
            have hπ_N_unit : π_N.IsUnitary :=
              (ContRepresentation.isUnitary_iff_norm_map π_N).mpr fun g u ↦ by
                rw [hpiN_apply]
                exact (LinearMap.norm_map_iff_inner_map_map (U_N g)).mpr (hU_N_unit g) u
            let φc : (unitaryIrrep G C).Equiv π_N :=
              ContRepresentation.Equiv.mk φ.toLinearEquiv.toContinuousLinearEquiv fun g ↦
                ContinuousLinearMap.ext fun u ↦ by
                  have hint := LinearMap.ext_iff.mp (φ.toIntertwiningMap.isIntertwining' g) u
                  change φ (unitaryIrrep G C g u) = π_N g (φ u)
                  rw [hpiN_apply]; exact hint
            obtain ⟨ψ, hψ⟩ := ContRepresentation.exists_linearIsometryEquiv_congr_eq
              (isUnitary_unitaryIrrep G C) hπ_N_unit (isIrreducible_unitaryIrrepRep G C) φc
            have hψ_inter : ∀ g (u : EuclideanSpace ℂ (Fin (unitaryIrrepDim G C))),
                ψ (unitaryIrrepRep G C g u) = U_N g (ψ u) := by
              intro g u
              have hgu := DFunLike.congr_fun (DFunLike.congr_fun hψ g) (ψ u)
              rw [ContinuousLinearEquiv.congr_apply ψ.toContinuousLinearEquiv
                (unitaryIrrep G C) g (ψ u)] at hgu
              change ψ (unitaryIrrep G C g ((ψ.toContinuousLinearEquiv).symm
                (ψ.toContinuousLinearEquiv u))) = π_N g (ψ u) at hgu
              rw [ContinuousLinearEquiv.symm_apply_apply, hpiN_apply] at hgu
              exact hgu
            have hN_bound : ∀ y ∈ N, ‖sampleGroupAverage U hU S y‖ ≤ τ * ‖y‖ := by
              intro y hy
              let yN : N := ⟨y, hy⟩
              let u := ψ.symm yN
              have hu_norm : ‖u‖ = ‖y‖ := by simp [u, yN]
              have hterm : ∀ j : Fin m, U (S j)⁻¹ y = (U_N (S j)⁻¹ yN : W) := fun _ ↦ rfl
              have hS_eq : sampleGroupAverage U hU S y =
                  (ψ (((m : ℂ)⁻¹ • ∑ j : Fin m,
                    (unitaryIrrepRep G C (S j)⁻¹).toContinuousLinearMap) u) : W) := by
                rw [sampleGroupAverage_apply]
                simp_rw [hterm, ← AddSubmonoidClass.coe_finsetSum, ← SetLike.val_smul]
                congr 1
                rw [← ψ.apply_symm_apply yN]
                change (m : ℂ)⁻¹ • ∑ j : Fin m, U_N (S j)⁻¹ (ψ u) = _
                simp [hψ_inter]
              rw [hS_eq, Submodule.norm_coe, ψ.norm_map, ← hu_norm]
              exact (ContinuousLinearMap.le_opNorm _ u).trans
                (mul_le_mul_of_nonneg_right (hτ_bound C hC) (norm_nonneg u))
            -- Split `M = N ⊕ (Nᗮ ⊓ M)`
            let M' : Submodule ℂ W := Nᗮ ⊓ M
            have hM'inv : ∀ g, ∀ z ∈ M', U g z ∈ M' := by
              intro g z ⟨hzN, hzM⟩
              refine ⟨?_, hMinv g z hzM⟩
              change U g z ∈ Nᗮ
              rw [Submodule.mem_orthogonal]
              intro u hu
              have hinner_eq : ⟪u, U g z⟫_ℂ = ⟪U g⁻¹ u, z⟫_ℂ := by
                simpa [self_inv_apply] using hU g (U g⁻¹ u) z
              rw [hinner_eq]
              exact hzN (U g⁻¹ u) (hNinv g⁻¹ u hu)
            have hM'le : M' ≤ LinearMap.range (P C).toLinearMap := inf_le_right.trans hMle
            have hM'fin : Module.finrank ℂ M' ≤ n := by
              have hsup : N ⊔ M' = M := by
                refine le_antisymm (sup_le hNM inf_le_right) fun z hz ↦ ?_
                rw [← add_sub_cancel (N.starProjection z) z]
                exact Submodule.add_mem _ (Submodule.mem_sup_left (N.starProjection_apply_mem z))
                  (Submodule.mem_sup_right ⟨N.sub_starProjection_mem_orthogonal z,
                    M.sub_mem hz (hNM (N.starProjection_apply_mem z))⟩)
              have hinf : N ⊓ M' = ⊥ :=
                eq_bot_iff.mpr ((inf_le_inf_left N inf_le_left).trans N.inf_orthogonal_eq_bot.le)
              have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq N M'
              rw [hsup, hinf, finrank_bot, add_zero] at hdim_sum
              have _ : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hNne
              have hNpos : 0 < Module.finrank ℂ N := Module.finrank_pos
              omega
            -- Orthogonal decomposition `x = y + z` with `y ∈ N`, `z ∈ M'`
            let y := N.starProjection x
            let z := x - N.starProjection x
            have hyN : y ∈ N := N.starProjection_apply_mem x
            have hzN' : z ∈ Nᗮ := N.sub_starProjection_mem_orthogonal x
            have hzM' : z ∈ M' := ⟨hzN', M.sub_mem hx (hNM hyN)⟩
            have hxy : x = y + z := (add_sub_cancel y x).symm
            have hSyN : sampleGroupAverage U hU S y ∈ N := by
              rw [sampleGroupAverage_apply]
              exact N.smul_mem _ (N.sum_mem fun j _ ↦ hNinv (S j)⁻¹ y hyN)
            have hSzM' : sampleGroupAverage U hU S z ∈ M' := by
              rw [sampleGroupAverage_apply]
              exact M'.smul_mem _ (M'.sum_mem fun j _ ↦ hM'inv (S j)⁻¹ z hzM')
            have horth_S : ⟪sampleGroupAverage U hU S y, sampleGroupAverage U hU S z⟫_ℂ = 0 :=
              hSzM'.1 _ hSyN
            have horth_x : ⟪y, z⟫_ℂ = 0 := hzN' _ hyN
            refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
            calc ‖sampleGroupAverage U hU S x‖ ^ 2
                = ‖sampleGroupAverage U hU S y‖ ^ 2 + ‖sampleGroupAverage U hU S z‖ ^ 2 := by
                  rw [hxy, map_add]
                  simpa only [sq] using
                    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_S
              _ ≤ (τ * ‖y‖) ^ 2 + (τ * ‖z‖) ^ 2 :=
                  add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hN_bound y hyN) 2)
                    (pow_le_pow_left₀ (norm_nonneg _) (ih M' hM'fin hM'inv hM'le z hzM') 2)
              _ = τ ^ 2 * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by ring
              _ = (τ * ‖x‖) ^ 2 := by
                  have hnorm_x : ‖y + z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
                    simpa only [sq] using
                      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y z horth_x
                  rw [← hnorm_x, ← hxy]; ring
      intro x hx
      have hM_inv : ∀ g, ∀ y ∈ LinearMap.range (P C).toLinearMap,
          U g y ∈ LinearMap.range (P C).toLinearMap := by
        rintro g _ ⟨y, rfl⟩
        exact ⟨U g y, (hP_comm_U C g y).symm⟩
      have hT_eq : T x = sampleGroupAverage U hU S x := by simp [T, hG_zero x hx]
      rw [hT_eq]
      exact hind_sub (Module.finrank ℂ (LinearMap.range (P C).toLinearMap))
        (LinearMap.range (P C).toLinearMap) le_rfl hM_inv le_rfl x hx
    · -- Trivial block: every vector in `range (P C)` is `G`-invariant, so `T x = 0`.
      rw [IsNontrivialIrrep, not_isEmpty_iff] at hC
      obtain ⟨φ⟩ := hC
      have he_triv : e C = TauCeti.Representation.primitiveCentralIdempotent (trivial ℂ G ℂ) :=
        TauCeti.Representation.primitiveCentralIdempotent_eq_of_nonempty_equiv (ρ C)
          (trivial ℂ G ℂ) ⟨φ⟩
      have he_avg : e C = GroupAlgebra.average ℂ G := by
        rw [he_triv]
        ext g
        simp [GroupAlgebra.average, MonoidAlgebra.of_apply, Finsupp.single_apply, invOf_eq_inv,
          Nat.card_eq_fintype_card, htriv_char]
      rintro _ ⟨y, rfl⟩
      have hfix : ∀ g : G, U g (P C y) = P C y := fun g ↦ by
        have hmul : MonoidAlgebra.single g (1 : ℂ) * GroupAlgebra.average ℂ G =
            GroupAlgebra.average ℂ G := GroupAlgebra.mul_average_left ℂ G g
        have hsingle : U.asAlgebraHom (MonoidAlgebra.single g (1 : ℂ)) = U g := by simp
        rw [hP_apply, ← hsingle, ← mul_apply_eq_comp, ← map_mul, he_avg, hmul]
      have hS_eq : sampleGroupAverage U hU S (P C y) = P C y := by
        rw [sampleGroupAverage_apply, Finset.sum_congr rfl fun j _ ↦ hfix (S j)⁻¹,
          Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
      have hG_eq : fullGroupAverage U hU (P C y) = P C y :=
        fullGroupAverage_eq_self_of_mem U hU hfix
      have hT0 : T (P C y) = 0 := by simp [T, hS_eq, hG_eq]
      change ‖T (P C y)‖ ≤ τ * ‖P C y‖
      rw [hT0, norm_zero]
      exact mul_nonneg hτ (norm_nonneg _)
  -- Assemble across all blocks `C` by Pythagoras
  refine T.opNorm_le_bound hτ fun w ↦ ?_
  have hTw_sum : ∑ C : ConjClasses G, P C (T w) = T w := hP_sum (T w)
  have hw_sum : ∑ C : ConjClasses G, P C w = w := hP_sum w
  have hTw_ortho : Pairwise fun C D : ConjClasses G ↦ ⟪P C (T w), P D (T w)⟫_ℂ = 0 :=
    fun C D hCD ↦ hP_ortho C D hCD (T w) (T w)
  have hw_ortho : Pairwise fun C D : ConjClasses G ↦ ⟪P C w, P D w⟫_ℂ = 0 :=
    fun C D hCD ↦ hP_ortho C D hCD w w
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc ‖T w‖ ^ 2
      = ‖∑ C : ConjClasses G, P C (T w)‖ ^ 2 := by rw [hTw_sum]
    _ = ∑ C : ConjClasses G, ‖P C (T w)‖ ^ 2 :=
        norm_sum_sq_of_pairwise_inner_eq_zero Finset.univ (fun C ↦ P C (T w)) hTw_ortho
    _ = ∑ C : ConjClasses G, ‖T (P C w)‖ ^ 2 :=
        Finset.sum_congr rfl fun C _ ↦ by rw [hP_comm_T C w]
    _ ≤ ∑ C : ConjClasses G, (τ * ‖P C w‖) ^ 2 :=
        Finset.sum_le_sum fun C _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hblock C (P C w) ⟨w, rfl⟩) 2
    _ = τ ^ 2 * ∑ C : ConjClasses G, ‖P C w‖ ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
    _ = τ ^ 2 * ‖∑ C : ConjClasses G, P C w‖ ^ 2 :=
        congrArg _
          (norm_sum_sq_of_pairwise_inner_eq_zero Finset.univ (fun C ↦ P C w) hw_ortho).symm
    _ = (τ * ‖w‖) ^ 2 := by rw [hw_sum]; ring

private lemma complex_infinite_norm_sampleGroupAverage_sub_fullGroupAverage_le
    {G H : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Representation ℂ G H) (hU : ∀ g v w, ⟪U g v, U g w⟫_ℂ = ⟪v, w⟫_ℂ)
    {m : ℕ} (hm : 0 < m) (S : Fin m → G) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ_bound : ∀ C, IsNontrivialIrrep G C →
      ‖(m : ℂ)⁻¹ • ∑ j : Fin m, (unitaryIrrepRep G C (S j)⁻¹).toContinuousLinearMap‖ ≤ τ) :
    ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ τ := by
  refine (sampleGroupAverage U hU S - fullGroupAverage U hU).opNorm_le_bound hτ fun v ↦ ?_
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range fun g : G ↦ U g v)
  have hvW : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
  have hWinv : ∀ g, ∀ w ∈ W, U g w ∈ W := by
    intro g w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g', rfl⟩ := hx
      exact Submodule.subset_span ⟨g * g', by simp [map_mul]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  have _ : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range fun g : G ↦ U g v)
  let U_W := U.subrepresentation W hWinv
  have hU_W : ∀ g (x y : W), ⟪U_W g x, U_W g y⟫_ℂ = ⟪x, y⟫_ℂ := fun g x y ↦ hU g x y
  let vW : W := ⟨v, hvW⟩
  have hvec : (sampleGroupAverage U hU S - fullGroupAverage U hU) v =
      ((sampleGroupAverage U_W hU_W S - fullGroupAverage U_W hU_W) vW : H) := by
    simp [vW, U_W]
  rw [hvec, Submodule.norm_coe]
  exact (ContinuousLinearMap.le_opNorm _ vW).trans
    (mul_le_mul_of_nonneg_right
      (complex_norm_sampleGroupAverage_sub_fullGroupAverage_le U_W hU_W hm S hτ hτ_bound)
      (norm_nonneg vW))

private def complexRingEquivOfImI {𝕜 : Type*} [RCLike 𝕜] (hI : RCLike.im (RCLike.I : 𝕜) = 1) :
    ℂ ≃+* 𝕜 where
  toFun z := (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I
  invFun w := ⟨RCLike.re w, RCLike.im w⟩
  left_inv z := by apply Complex.ext <;> simp [hI]
  right_inv w := by simp [RCLike.re_add_im]
  map_add' z w := by simp only [Complex.add_re, Complex.add_im, RCLike.ofReal_add, add_mul]; ring
  map_mul' z w := by
    have hI2 : (RCLike.I : 𝕜) * RCLike.I = -1 := by
      rcases RCLike.I_mul_I_ax (K := 𝕜) with h0 | h1
      · exfalso
        have h := congrArg RCLike.im h0
        simp [hI] at h
      · exact h1
    simp only [Complex.mul_re, Complex.mul_im, RCLike.ofReal_sub, RCLike.ofReal_add,
      RCLike.ofReal_mul]
    calc ((z.re : 𝕜) * (w.re : 𝕜) - (z.im : 𝕜) * (w.im : 𝕜)) +
          ((z.re : 𝕜) * (w.im : 𝕜) + (z.im : 𝕜) * (w.re : 𝕜)) * RCLike.I
        = (z.re : 𝕜) * (w.re : 𝕜) + (z.re : 𝕜) * ((w.im : 𝕜) * RCLike.I) +
          (z.im : 𝕜) * RCLike.I * (w.re : 𝕜) +
          (z.im : 𝕜) * (w.im : 𝕜) * (RCLike.I * RCLike.I) := by rw [hI2]; ring
      _ = ((z.re : 𝕜) + (z.im : 𝕜) * RCLike.I) * ((w.re : 𝕜) + (w.im : 𝕜) * RCLike.I) := by ring

private lemma norm_complexRingEquivOfImI {𝕜 : Type*} [RCLike 𝕜]
    (hI : RCLike.im (RCLike.I : 𝕜) = 1) (z : ℂ) :
    ‖complexRingEquivOfImI hI z‖ = ‖z‖ := by
  have hsq : ‖complexRingEquivOfImI hI z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [RCLike.norm_sq_eq_def, Complex.sq_norm, Complex.normSq_apply]
    simp [complexRingEquivOfImI, hI]
  exact (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) hsq.le).antisymm
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg (complexRingEquivOfImI hI z)) hsq.ge)

private lemma star_complexRingEquivOfImI {𝕜 : Type*} [RCLike 𝕜]
    (hI : RCLike.im (RCLike.I : 𝕜) = 1) (z : ℂ) :
    starRingEnd 𝕜 (complexRingEquivOfImI hI z) =
      complexRingEquivOfImI hI (starRingEnd ℂ z) := by
  simp [complexRingEquivOfImI, RCLike.conj_I]

private lemma complexRingEquivOfImI_natCast {𝕜 : Type*} [RCLike 𝕜]
    (hI : RCLike.im (RCLike.I : 𝕜) = 1) (n : ℕ) :
    complexRingEquivOfImI hI (n : ℂ) = (n : 𝕜) :=
  map_natCast (complexRingEquivOfImI hI) n

/-- **Master deterministic isotypic block-supremum spectral bound.**
For any `RCLike 𝕜`, any (possibly infinite-dimensional) inner product space `H`, any unitary
representation `U : Representation 𝕜 G H`, any `m : ℕ` with `0 < m`, any `S : Fin m → G`,
and any `τ ≥ 0`, if every nontrivial irreducible block `C` satisfies
`‖(m : ℂ)⁻¹ • ∑ j : Fin m, (unitaryIrrepRep G C (S j)⁻¹).toContinuousLinearMap‖ ≤ τ`, then
`‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ min 1 τ`. -/
theorem norm_sampleGroupAverage_sub_fullGroupAverage_le
    {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (U : Representation 𝕜 G H) (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {m : ℕ} (hm : 0 < m) (S : Fin m → G) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ_bound : ∀ C, IsNontrivialIrrep G C →
      ‖(m : ℂ)⁻¹ • ∑ j : Fin m, (unitaryIrrepRep G C (S j)⁻¹).toContinuousLinearMap‖ ≤ τ) :
    ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ min 1 τ := by
  refine le_min (norm_sampleGroupAverage_sub_fullGroupAverage_le_one U hU S) ?_
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · -- Case `𝕜 ≃ ℝ`: restrict scalars to `ℝ` and complexify via `Representation.complexifyL2`
    let _ := InnerProductSpace.rclikeToReal 𝕜 H
    let _ := IsScalarTower.restrictScalars ℝ 𝕜 H
    let U_R : Representation ℝ G H :=
      { toFun := fun g ↦ (U g).restrictScalars ℝ
        map_one' := by ext x; simp
        map_mul' := fun g h ↦ by ext x; simp }
    have hU_R : ∀ g (v w : H), ⟪U_R g v, U_R g w⟫_ℝ = ⟪v, w⟫_ℝ := fun g v w ↦ by
      simp [U_R, real_inner_eq_re_inner, hU g v w]
    have hop_le : ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤
        ‖sampleGroupAverage U_R hU_R S - fullGroupAverage U_R hU_R‖ := by
      refine (sampleGroupAverage U hU S - fullGroupAverage U hU).opNorm_le_bound
        (norm_nonneg _) fun v ↦ ?_
      have hvec : (sampleGroupAverage U hU S - fullGroupAverage U hU) v =
          (sampleGroupAverage U_R hU_R S - fullGroupAverage U_R hU_R) v := by
        have hU_eq : ∀ g : G, U_R g v = U g v := fun _ ↦ rfl
        simp only [sub_apply, sampleGroupAverage_apply, fullGroupAverage_apply, hU_eq]
        have hsmul : ∀ (n : ℕ) (x : H), ((n : ℕ) : 𝕜)⁻¹ • x = ((n : ℕ) : ℝ)⁻¹ • x :=
          fun n x ↦ by
            rw [← (by simp : ((((n : ℕ) : ℝ)⁻¹ : ℝ) : 𝕜) = ((n : ℕ) : 𝕜)⁻¹)]
            exact algebraMap_smul 𝕜 ((n : ℕ) : ℝ)⁻¹ x
        rw [hsmul m, hsmul (Fintype.card G)]
      rw [hvec]
      exact (sampleGroupAverage U_R hU_R S - fullGroupAverage U_R hU_R).le_opNorm v
    refine hop_le.trans ?_
    rw [norm_sampleGroupAverage_sub_fullGroupAverage_real U_R hU_R S]
    exact complex_infinite_norm_sampleGroupAverage_sub_fullGroupAverage_le
      U_R.complexifyL2 (isUnitary_complexifyL2 U_R hU_R) hm S hτ hτ_bound
  · -- Case `𝕜 ≃ ℂ`: transport the complex structure along `complexRingEquivOfImI hI`
    let e := complexRingEquivOfImI hI
    let _ : Module ℂ H := Module.compHom H e.toRingHom
    have hsmul_def : ∀ (c : ℂ) (x : H), c • x = (e c : 𝕜) • x := fun _ _ ↦ rfl
    let _ : InnerProductSpace ℂ H :=
      { norm_smul_le := fun c x ↦ by rw [hsmul_def, norm_smul, norm_complexRingEquivOfImI]
        inner := fun x y ↦ e.symm ⟪x, y⟫_𝕜
        norm_sq_eq_re_inner := fun x ↦ by simp [e, complexRingEquivOfImI]
        conj_inner_symm := fun x y ↦ e.injective <| by
          rw [← star_complexRingEquivOfImI hI, e.apply_symm_apply, e.apply_symm_apply,
            inner_conj_symm]
        add_left := fun x y z ↦ by simp [inner_add_left]
        smul_left := fun x y c ↦ by
          simp only [hsmul_def, inner_smul_left]
          rw [star_complexRingEquivOfImI hI, map_mul, e.symm_apply_apply] }
    let U_C : Representation ℂ G H :=
      { toFun := fun g ↦
          { toFun := U g
            map_add' := (U g).map_add
            map_smul' := fun c x ↦ by simp [hsmul_def] }
        map_one' := by ext x; simp
        map_mul' := fun g h ↦ by ext x; simp }
    have hU_C : ∀ g (v w : H), ⟪U_C g v, U_C g w⟫_ℂ = ⟪v, w⟫_ℂ := fun g v w ↦ by
      change e.symm ⟪U g v, U g w⟫_𝕜 = e.symm ⟪v, w⟫_𝕜
      rw [hU g v w]
    have hop_le : ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤
        ‖sampleGroupAverage U_C hU_C S - fullGroupAverage U_C hU_C‖ := by
      refine (sampleGroupAverage U hU S - fullGroupAverage U hU).opNorm_le_bound
        (norm_nonneg _) fun v ↦ ?_
      have hvec : (sampleGroupAverage U hU S - fullGroupAverage U hU) v =
          (sampleGroupAverage U_C hU_C S - fullGroupAverage U_C hU_C) v := by
        have hU_eq : ∀ g : G, U_C g v = U g v := fun _ ↦ rfl
        simp only [sub_apply, sampleGroupAverage_apply, fullGroupAverage_apply, hU_eq, hsmul_def]
        have hinv_coe : ∀ n : ℕ, e ((n : ℂ)⁻¹) = ((n : 𝕜)⁻¹) := fun n ↦ by
          rw [map_inv₀, complexRingEquivOfImI_natCast]
        rw [hinv_coe m, hinv_coe (Fintype.card G)]
      rw [hvec]
      exact (sampleGroupAverage U_C hU_C S - fullGroupAverage U_C hU_C).le_opNorm v
    exact hop_le.trans
      (complex_infinite_norm_sampleGroupAverage_sub_fullGroupAverage_le
        U_C hU_C hm S hτ hτ_bound)

/-- Bundled `sampleGroupAverage` form of `norm_sampleGroupAverage_sub_fullGroupAverage_le`. -/
theorem norm_sampleGroupAverage_sub_fullGroupAverage_le_of_sample
    {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [Fintype G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (U : Representation 𝕜 G H) (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜)
    {m : ℕ} (hm : 0 < m) (S : Fin m → G) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτ_bound : ∀ C, IsNontrivialIrrep G C →
      ‖sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S‖ ≤ τ) :
    ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ ≤ min 1 τ := by
  refine norm_sampleGroupAverage_sub_fullGroupAverage_le U hU hm S hτ fun C hC ↦ ?_
  rw [← sampleGroupAverage_unitaryIrrepRep_eq]
  exact hτ_bound C hC

/-- **Sharpness of the isotypic block-supremum bound.**
If a nontrivial canonical irreducible representation `unitaryIrrepRep G C` embeds isometrically
and equivariantly into a complex unitary representation `U : Representation ℂ G H`, then for every
`m : ℕ` and `S : Fin m → G`, the empirical block operator norm is bounded above by
`‖sampleGroupAverage U hU S - fullGroupAverage U hU‖`. -/
theorem norm_sampleGroupAverage_unitaryIrrepRep_le_of_intertwiner
    {G H : Type*} [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Representation ℂ G H) (hU : ∀ g v w, ⟪U g v, U g w⟫_ℂ = ⟪v, w⟫_ℂ)
    {C : ConjClasses G} (hC : IsNontrivialIrrep G C)
    (ι : EuclideanSpace ℂ (Fin (unitaryIrrepDim G C)) →ₗᵢ[ℂ] H)
    (hι : ∀ g u, ι (unitaryIrrepRep G C g u) = U g (ι u))
    {m : ℕ} (S : Fin m → G) :
    ‖sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S‖ ≤
      ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ := by
  refine (sampleGroupAverage (unitaryIrrepRep G C)
    (isUnitary_unitaryIrrepRep G C) S).opNorm_le_bound (norm_nonneg _) fun u ↦ ?_
  have hS : sampleGroupAverage U hU S (ι u) =
      ι (sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S u) := by
    simp only [sampleGroupAverage_apply, map_smul, map_sum, hι]
  have hG : fullGroupAverage U hU (ι u) = 0 := by
    have h0 := DFunLike.congr_fun (sum_nontrivial_unitaryIrrepRep_eq_zero G C hC) u
    rw [LinearMap.sum_apply, LinearMap.zero_apply] at h0
    rw [fullGroupAverage_apply, ← Finset.sum_congr rfl fun g _ ↦ hι g u, ← map_sum, h0,
      map_zero, smul_zero]
  calc ‖sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S u‖
      = ‖ι (sampleGroupAverage (unitaryIrrepRep G C) (isUnitary_unitaryIrrepRep G C) S u)‖ :=
        (ι.norm_map _).symm
    _ = ‖(sampleGroupAverage U hU S - fullGroupAverage U hU) (ι u)‖ := by
        rw [sub_apply, hS, hG, sub_zero]
    _ ≤ ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ * ‖ι u‖ :=
        (sampleGroupAverage U hU S - fullGroupAverage U hU).le_opNorm (ι u)
    _ = ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ * ‖u‖ := by rw [ι.norm_map]

end SpectralBound

section Witnesses

/-- Sum of squared dimensions of the canonical irreducible representations of `Equiv.Perm (Fin 3)`
is `6`. -/
theorem sum_unitaryIrrepDim_sq_perm3 :
    ∑ᶠ C : ConjClasses (Equiv.Perm (Fin 3)),
      (unitaryIrrepDim (Equiv.Perm (Fin 3)) C) ^ 2 = 6 := by
  rw [finsum_unitaryIrrepDim_sq]; decide

private lemma card_conjClasses_perm3_le :
    Nat.card (ConjClasses (Equiv.Perm (Fin 3))) ≤ 3 := by
  let _ := Fintype.ofFinite (ConjClasses (Equiv.Perm (Fin 3)))
  let g0 : Equiv.Perm (Fin 3) := 1
  let g1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let f : Fin 3 → ConjClasses (Equiv.Perm (Fin 3)) :=
    ![ConjClasses.mk g0, ConjClasses.mk g1, ConjClasses.mk g2]
  have hf : Function.Surjective f := by
    intro C
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
    have hex : ∃ i : Fin 3, ∃ c : Equiv.Perm (Fin 3), c * ![g0, g1, g2] i * c⁻¹ = g := by
      revert g; decide
    obtain ⟨i, c, hc⟩ := hex
    have hmk := ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨c, hc⟩)
    exact ⟨i, by fin_cases i <;> exact hmk⟩
  calc Nat.card (ConjClasses (Equiv.Perm (Fin 3)))
      = Fintype.card (ConjClasses (Equiv.Perm (Fin 3))) :=
        @Nat.card_eq_fintype_card (ConjClasses (Equiv.Perm (Fin 3))) _
    _ ≤ Fintype.card (Fin 3) := Fintype.card_le_of_surjective f hf
    _ = 3 := Fintype.card_fin 3

/-- `Equiv.Perm (Fin 3)` admits a `2`-dimensional canonical unitary irreducible representation. -/
theorem exists_unitaryIrrepDim_eq_two_perm3 :
    ∃ C : ConjClasses (Equiv.Perm (Fin 3)), unitaryIrrepDim (Equiv.Perm (Fin 3)) C = 2 := by
  let _ := Fintype.ofFinite (ConjClasses (Equiv.Perm (Fin 3)))
  have hsum6 : ∑ C : ConjClasses (Equiv.Perm (Fin 3)),
      (unitaryIrrepDim (Equiv.Perm (Fin 3)) C) ^ 2 = 6 := by
    rw [← finsum_eq_sum_of_fintype]
    exact sum_unitaryIrrepDim_sq_perm3
  by_contra hno
  push Not at hno
  have hle1 : ∀ C : ConjClasses (Equiv.Perm (Fin 3)),
      unitaryIrrepDim (Equiv.Perm (Fin 3)) C ≤ 1 := by
    intro C
    have hpos : 0 < unitaryIrrepDim (Equiv.Perm (Fin 3)) C := NeZero.pos _
    have hne2 : unitaryIrrepDim (Equiv.Perm (Fin 3)) C ≠ 2 := hno C
    have hle2 : unitaryIrrepDim (Equiv.Perm (Fin 3)) C ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have hsq_ge : 9 ≤ (unitaryIrrepDim (Equiv.Perm (Fin 3)) C) ^ 2 := by nlinarith
      have hsingle := Finset.single_le_sum
        (f := fun D : ConjClasses (Equiv.Perm (Fin 3)) ↦
          (unitaryIrrepDim (Equiv.Perm (Fin 3)) D) ^ 2)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ C)
      rw [hsum6] at hsingle
      omega
    omega
  have hsum_le : ∑ C : ConjClasses (Equiv.Perm (Fin 3)),
      (unitaryIrrepDim (Equiv.Perm (Fin 3)) C) ^ 2 ≤
      Fintype.card (ConjClasses (Equiv.Perm (Fin 3))) := by
    calc ∑ C : ConjClasses (Equiv.Perm (Fin 3)), (unitaryIrrepDim (Equiv.Perm (Fin 3)) C) ^ 2
        ≤ ∑ _C : ConjClasses (Equiv.Perm (Fin 3)), 1 ^ 2 :=
          Finset.sum_le_sum fun C _ ↦ Nat.pow_le_pow_left (hle1 C) 2
      _ = Fintype.card (ConjClasses (Equiv.Perm (Fin 3))) := by simp
  rw [hsum6, ← Nat.card_eq_fintype_card] at hsum_le
  have hle3 := card_conjClasses_perm3_le
  omega

/-- `Equiv.Perm (Fin 3)` admits a nontrivial canonical unitary irreducible representation. -/
theorem exists_isNontrivialIrrep_perm3 :
    ∃ C : ConjClasses (Equiv.Perm (Fin 3)), IsNontrivialIrrep (Equiv.Perm (Fin 3)) C := by
  obtain ⟨C, hC2⟩ := exists_unitaryIrrepDim_eq_two_perm3
  refine ⟨C, ⟨fun φ ↦ ?_⟩⟩
  have hfr : Module.finrank ℂ (EuclideanSpace ℂ (Fin (unitaryIrrepDim (Equiv.Perm (Fin 3)) C))) =
      Module.finrank ℂ ℂ := φ.toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace_fin, Module.finrank_self, hC2] at hfr
  exact absurd hfr (by decide)

/-- For the trivial group `Unit`, `fullGroupAverage` is the identity operator. -/
theorem fullGroupAverage_unit {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (U : Representation 𝕜 Unit H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) :
    fullGroupAverage U hU = ContinuousLinearMap.id 𝕜 H := by
  ext v
  rw [fullGroupAverage_apply, Fintype.univ_punit, Finset.sum_singleton,
    (rfl : (PUnit.unit : Unit) = 1), map_one, one_apply_eq_self]
  simp

/-- For the trivial group `Unit` and `0 < m`, `sampleGroupAverage` is the identity operator. -/
theorem sampleGroupAverage_unit {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (U : Representation 𝕜 Unit H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) {m : ℕ} (hm : 0 < m) (S : Fin m → Unit) :
    sampleGroupAverage U hU S = ContinuousLinearMap.id 𝕜 H := by
  ext v
  have hunit : ∀ j : Fin m, (S j)⁻¹ = 1 := fun j ↦ Subsingleton.elim _ _
  simp only [sampleGroupAverage_apply, hunit, map_one,
    Finset.sum_const, Finset.card_fin, ContinuousLinearMap.id_apply]
  change (m : 𝕜)⁻¹ • (m • (1 : H →ₗ[𝕜] H) v) = v
  rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
    one_smul, one_apply_eq_self]

/-- For the trivial group `Unit`, `‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ = 0`. -/
theorem norm_sampleGroupAverage_sub_fullGroupAverage_unit {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (U : Representation 𝕜 Unit H)
    (hU : ∀ g v w, ⟪U g v, U g w⟫_𝕜 = ⟪v, w⟫_𝕜) {m : ℕ} (hm : 0 < m) (S : Fin m → Unit) :
    ‖sampleGroupAverage U hU S - fullGroupAverage U hU‖ = 0 := by
  rw [sampleGroupAverage_unit U hU hm S, fullGroupAverage_unit U hU, sub_self, norm_zero]

/-- The trivial group `Unit` has no nontrivial irreducible representations. -/
theorem not_isNontrivialIrrep_unit (C : ConjClasses Unit) : ¬ IsNontrivialIrrep Unit C := by
  obtain ⟨C₀, ⟨φ₀⟩⟩ := exists_nonempty_equiv_trivial Unit
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective C
  obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective C₀
  rw [Subsingleton.elim a b]
  exact fun h ↦ h.false φ₀

end Witnesses

end CanonicalUnitaryIrreps

end Representation

end
