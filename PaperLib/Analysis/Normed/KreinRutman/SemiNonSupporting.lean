/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.KreinRutman.Theorem
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Non-Support Points, Semi-Non-Supporting Operators, and Marek's Theorem

Building on `PaperLib.Analysis.Normed.KreinRutman.Theorem` and
`PaperLib.Analysis.Spectral.RieszProjection.SimplePole`, this module develops the basic cone
geometry and spectral-radius theory of semi-non-supporting operators on total cones in real Banach
spaces:

1. **Cone geometry and operator predicates**:
   - `IsNonSupportPoint K x`: points `x ∈ K` strictly positive against every nonzero dual-cone
     functional (`φ x > 0` for all `φ ∈ dualCone K \ {0}`).
   - `IsStrictlyPositiveFunctional K φ`: functionals `φ ∈ dualCone K` strictly positive on
     `K \ {0}`.
   - `IsSemiNonSupportingOp K T`: cone-preserving bounded operators `T` such that for every
     `x ∈ K \ {0}` and `φ ∈ dualCone K \ {0}`, there exists `n ≥ 1` with `φ ((T ^ n) x) > 0`.
2. **Cone, eigenvector, and resolvent expansion helpers**:
   `IsSemiNonSupportingOp.mapsTo_pow`, `IsSemiNonSupportingOp.nonSupportPoint_of_eigenvector`,
   `IsSemiNonSupportingOp.strictlyPositiveFunctional_of_precomp_eigenvector`,
   `IsTotalCone.exists_mem_cone_apply_ne_zero`, `IsTotalCone.exists_mem_cone_ne_zero`,
   `ContinuousLinearMap.resolvent_eq_tsum_of_gelfandRadius_lt`, and
   `ContinuousLinearMap.resolvent_mapsTo_of_gelfandRadius_lt`.
3. **Marek (1970) Theorem 4.3**: strict monotonicity of the Gelfand spectral radius
   `gelfandRadius T₁ < gelfandRadius T₂` when `T₁ ≤ T₂` on a total cone `K`, `T₂ ≠ T₁`, and `T₂`
   is semi-non-supporting (`ContinuousLinearMap.gelfandRadius_lt_of_isSemiNonSupportingOp`),
   together with the compact-operator corollary
   (`ContinuousLinearMap.gelfandRadius_lt_of_isSemiNonSupportingOp_of_isCompact`).
4. **Spectral-radius positivity under resolvent meromorphicity**:
   `ContinuousLinearMap.gelfandRadius_pos_of_isSemiNonSupportingOp_of_meromorphicAt`.
5. **Concrete witnesses**: Marek strict comparison on `Fin 2 → ℝ`
   (`ContinuousLinearMap.marekStrictInequalityFinTwo_witness`) and a non-support point in an
   empty-interior cone on `lp (fun _ : ℕ ↦ ℝ) 2`
   (`ContinuousLinearMap.nonSupport_emptyInterior_l2_witness`).

## Main declarations

* `IsNonSupportPoint`, `isNonSupportPoint_def`, `isNonSupportPoint_iff`,
  `IsNonSupportPoint.mem_cone`, `IsNonSupportPoint.dual_pos`,
  `IsNonSupportPoint.of_mem_interior`
* `IsStrictlyPositiveFunctional`, `isStrictlyPositiveFunctional_def`,
  `isStrictlyPositiveFunctional_iff`, `IsStrictlyPositiveFunctional.mem_dualCone`,
  `IsStrictlyPositiveFunctional.apply_pos`
* `IsSemiNonSupportingOp`, `isSemiNonSupportingOp_def`, `isSemiNonSupportingOp_iff`,
  `IsSemiNonSupportingOp.mapsTo`, `IsSemiNonSupportingOp.exists_pow_pos`,
  `IsSemiNonSupportingOp.mapsTo_pow`,
  `IsSemiNonSupportingOp.nonSupportPoint_of_eigenvector`,
  `IsSemiNonSupportingOp.strictlyPositiveFunctional_of_precomp_eigenvector`,
  `IsStronglyPositiveOp.isSemiNonSupportingOp`
* `IsTotalCone.exists_mem_cone_apply_ne_zero`, `IsTotalCone.exists_mem_cone_ne_zero`
* `ContinuousLinearMap.resolvent_eq_tsum_of_gelfandRadius_lt`,
  `ContinuousLinearMap.resolvent_mapsTo_of_gelfandRadius_lt`
* `ContinuousLinearMap.gelfandRadius_lt_of_isSemiNonSupportingOp`,
  `ContinuousLinearMap.gelfandRadius_lt_of_isSemiNonSupportingOp_of_isCompact`
* `ContinuousLinearMap.gelfandRadius_pos_of_isSemiNonSupportingOp_of_meromorphicAt`
* `ContinuousLinearMap.marekStrictInequalityFinTwo_witness`,
  `ContinuousLinearMap.nonSupport_emptyInterior_l2_witness`

## References

* Alberto Cabada, Paula Cambeses-Franco, *Second order periodic boundary value problems with
  reflection and piecewise constant arguments*, arXiv:2601.13291 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal BigOperators

/-! ### Part 1: Non-support points, strictly positive functionals, and semi-non-supporting ops -/

section ConePredicates

/-- A vector `x` in a subset `K` of a real seminormed space is a **non-support point**
(quasi-interior point) of `K` if `x ∈ K` and `0 < φ x` for every nonzero `φ ∈ dualCone K`. -/
def IsNonSupportPoint {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (x : E) : Prop :=
  x ∈ K ∧ ∀ φ ∈ dualCone K, φ ≠ 0 → 0 < φ x

/-- Definitional unfolding of `IsNonSupportPoint K x`. -/
theorem isNonSupportPoint_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (x : E) :
    IsNonSupportPoint K x = (x ∈ K ∧ ∀ φ ∈ dualCone K, φ ≠ 0 → 0 < φ x) := by
  rw [IsNonSupportPoint]

@[simp, grind =]
theorem isNonSupportPoint_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x : E} :
    IsNonSupportPoint K x ↔ x ∈ K ∧ ∀ φ ∈ dualCone K, φ ≠ 0 → 0 < φ x := Iff.rfl

/-- Every non-support point of `K` belongs to `K`. -/
theorem IsNonSupportPoint.mem_cone {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x : E} (h : IsNonSupportPoint K x) : x ∈ K := h.1

/-- Every nonzero dual-cone functional is strictly positive at a non-support point. -/
theorem IsNonSupportPoint.dual_pos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x : E} (h : IsNonSupportPoint K x) {φ : StrongDual ℝ E}
    (hφ : φ ∈ dualCone K) (hφ0 : φ ≠ 0) : 0 < φ x := h.2 φ hφ hφ0

/-- Every interior point of `K` in a real normed space is a non-support point of `K`. -/
theorem IsNonSupportPoint.of_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x : E} (hx : x ∈ interior K) : IsNonSupportPoint K x :=
  ⟨interior_subset hx, fun _ hφ hφ0 ↦ dualCone_apply_pos_of_mem_interior hx hφ hφ0⟩

/-- A continuous linear functional `φ : StrongDual ℝ E` is **strictly positive** with respect to
`K` if `φ ∈ dualCone K` and `0 < φ x` for every nonzero `x ∈ K`. -/
def IsStrictlyPositiveFunctional {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (φ : StrongDual ℝ E) : Prop :=
  φ ∈ dualCone K ∧ ∀ x ∈ K, x ≠ 0 → 0 < φ x

/-- Definitional unfolding of `IsStrictlyPositiveFunctional K φ`. -/
theorem isStrictlyPositiveFunctional_def {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Set E) (φ : StrongDual ℝ E) :
    IsStrictlyPositiveFunctional K φ = (φ ∈ dualCone K ∧ ∀ x ∈ K, x ≠ 0 → 0 < φ x) := by
  rw [IsStrictlyPositiveFunctional]

@[simp, grind =]
theorem isStrictlyPositiveFunctional_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {φ : StrongDual ℝ E} :
    IsStrictlyPositiveFunctional K φ ↔ φ ∈ dualCone K ∧ ∀ x ∈ K, x ≠ 0 → 0 < φ x := Iff.rfl

/-- Every strictly positive functional lies in `dualCone K`. -/
theorem IsStrictlyPositiveFunctional.mem_dualCone {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {φ : StrongDual ℝ E}
    (h : IsStrictlyPositiveFunctional K φ) : φ ∈ dualCone K := h.1

/-- Every strictly positive functional takes strictly positive values on `K \ {0}`. -/
theorem IsStrictlyPositiveFunctional.apply_pos {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {φ : StrongDual ℝ E}
    (h : IsStrictlyPositiveFunctional K φ) {x : E} (hx : x ∈ K) (hx0 : x ≠ 0) :
    0 < φ x := h.2 x hx hx0

/-- A bounded operator `T : E →L[ℝ] E` is **semi-non-supporting** with respect to `K` if
`MapsTo T K K` and for every `x ∈ K \ {0}` and `φ ∈ dualCone K \ {0}`, there exists `n > 0`
such that `0 < φ ((T ^ n) x)`. -/
def IsSemiNonSupportingOp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (T : E →L[ℝ] E) : Prop :=
  MapsTo T K K ∧
    ∀ x ∈ K, x ≠ 0 → ∀ φ ∈ dualCone K, φ ≠ 0 → ∃ n : ℕ, 0 < n ∧ 0 < φ ((T ^ n) x)

/-- Definitional unfolding of `IsSemiNonSupportingOp K T`. -/
theorem isSemiNonSupportingOp_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (T : E →L[ℝ] E) :
    IsSemiNonSupportingOp K T = (MapsTo T K K ∧
      ∀ x ∈ K, x ≠ 0 → ∀ φ ∈ dualCone K, φ ≠ 0 → ∃ n : ℕ, 0 < n ∧ 0 < φ ((T ^ n) x)) := by
  rw [IsSemiNonSupportingOp]

@[simp, grind =]
theorem isSemiNonSupportingOp_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {T : E →L[ℝ] E} :
    IsSemiNonSupportingOp K T ↔ MapsTo T K K ∧
      ∀ x ∈ K, x ≠ 0 → ∀ φ ∈ dualCone K, φ ≠ 0 → ∃ n : ℕ, 0 < n ∧ 0 < φ ((T ^ n) x) := Iff.rfl

/-- A semi-non-supporting operator preserves the cone `K`. -/
theorem IsSemiNonSupportingOp.mapsTo {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {T : E →L[ℝ] E} (h : IsSemiNonSupportingOp K T) : MapsTo T K K := h.1

/-- For `x ∈ K \ {0}` and `φ ∈ dualCone K \ {0}`, a semi-non-supporting operator admits `n > 0`
with `0 < φ ((T ^ n) x)`. -/
theorem IsSemiNonSupportingOp.exists_pow_pos {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {T : E →L[ℝ] E} (h : IsSemiNonSupportingOp K T)
    {x : E} (hx : x ∈ K) (hx0 : x ≠ 0) {φ : StrongDual ℝ E} (hφ : φ ∈ dualCone K)
    (hφ0 : φ ≠ 0) : ∃ n : ℕ, 0 < n ∧ 0 < φ ((T ^ n) x) :=
  h.2 x hx hx0 φ hφ hφ0

/-- Every strongly positive operator with respect to a solid cone is semi-non-supporting (with
uniform witness `n = 1`). -/
theorem IsStronglyPositiveOp.isSemiNonSupportingOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsSolidCone K) {T : E →L[ℝ] E}
    (hsp : IsStronglyPositiveOp K T) : IsSemiNonSupportingOp K T :=
  ⟨hsp.mapsTo hK.1.zero_mem, fun x hx hx0 _ hφ hφ0 ↦
    ⟨1, Nat.one_pos, by simpa using dualCone_apply_pos_of_mem_interior (hsp x hx hx0) hφ hφ0⟩⟩

end ConePredicates

/-! ### Part 2: Cone, eigenvector, and resolvent expansion helpers -/

private lemma mapsTo_pow_of_mapsTo_cone {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {T : E →L[ℝ] E} (hpos : MapsTo T K K) :
    ∀ n : ℕ, MapsTo (T ^ n) K K
  | 0 => fun _ hx ↦ by simpa using hx
  | n + 1 => fun x hx ↦ by
    rw [pow_succ', mul_apply_eq_comp]
    exact hpos (mapsTo_pow_of_mapsTo_cone hpos n hx)

private lemma pow_apply_eq_pow_smul_of_apply_eq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {r : ℝ} {x : E} (hx : T x = r • x) :
    ∀ n : ℕ, (T ^ n) x = r ^ n • x
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', mul_apply_eq_comp,
      pow_apply_eq_pow_smul_of_apply_eq hx n, map_smul, hx, smul_smul, pow_succ]

private lemma precomp_pow_apply_eq_pow_smul {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {T : E →L[ℝ] E} {r : ℝ} {φ : StrongDual ℝ E}
    (hφ : ContinuousLinearMap.precomp ℝ T φ = r • φ) :
    ∀ n : ℕ, (ContinuousLinearMap.precomp ℝ (T ^ n) : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) φ =
      r ^ n • φ
  | 0 => by ext x; simp
  | n + 1 => by
    ext x
    have ih := DFunLike.congr_fun (precomp_pow_apply_eq_pow_smul hφ n) x
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, pow_succ',
      mul_apply_eq_comp] at ih ⊢
    have h1 := DFunLike.congr_fun hφ ((T ^ n) x)
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
      smul_apply, smul_eq_mul] at h1
    rw [h1, smul_apply, smul_eq_mul]
    rw [ih, smul_apply, smul_eq_mul]
    ring

/-- Every iterate `T ^ n` of a semi-non-supporting operator preserves the cone `K`. -/
theorem IsSemiNonSupportingOp.mapsTo_pow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {T : E →L[ℝ] E} (h : IsSemiNonSupportingOp K T) (n : ℕ) :
    MapsTo (T ^ n) K K :=
  mapsTo_pow_of_mapsTo_cone h.mapsTo n

/-- Any nonzero cone eigenvector of a semi-non-supporting operator at a strictly positive
eigenvalue is a non-support point of `K`. -/
theorem IsSemiNonSupportingOp.nonSupportPoint_of_eigenvector {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {T : E →L[ℝ] E} (hSNS : IsSemiNonSupportingOp K T)
    {r : ℝ} (hr : 0 < r) {u : E} (huK : u ∈ K) (hu_ne : u ≠ 0) (hTu : T u = r • u) :
    IsNonSupportPoint K u := by
  refine ⟨huK, fun φ hφ hφ0 ↦ ?_⟩
  obtain ⟨n, _, hpos⟩ := hSNS.exists_pow_pos huK hu_ne hφ hφ0
  rw [pow_apply_eq_pow_smul_of_apply_eq hTu n, map_smul, smul_eq_mul] at hpos
  exact pos_of_mul_pos_right hpos (pow_nonneg hr.le n)

/-- Any nonzero dual-cone eigenfunctional of `precomp ℝ T` for a semi-non-supporting operator at
a strictly positive eigenvalue is strictly positive on `K`. -/
theorem IsSemiNonSupportingOp.strictlyPositiveFunctional_of_precomp_eigenvector {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {T : E →L[ℝ] E}
    (hSNS : IsSemiNonSupportingOp K T) {r : ℝ} (hr : 0 < r) {φ : StrongDual ℝ E}
    (hφK : φ ∈ dualCone K) (hφ_ne : φ ≠ 0)
    (hTφ : ContinuousLinearMap.precomp ℝ T φ = r • φ) :
    IsStrictlyPositiveFunctional K φ := by
  refine ⟨hφK, fun x hxK hx_ne ↦ ?_⟩
  obtain ⟨n, _, hpos⟩ := hSNS.exists_pow_pos hxK hx_ne hφK hφ_ne
  have heval := DFunLike.congr_fun (precomp_pow_apply_eq_pow_smul hTφ n) x
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    smul_apply, smul_eq_mul] at heval
  rw [heval] at hpos
  exact pos_of_mul_pos_right hpos (pow_nonneg hr.le n)

/-- A nonzero bounded linear operator cannot vanish identically on a total cone. -/
theorem IsTotalCone.exists_mem_cone_apply_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsTotalCone K) {A : E →L[ℝ] E} (hA : A ≠ 0) :
    ∃ x ∈ K, A x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsub : ∀ z ∈ {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y}, A z = 0 := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [map_sub, hall x hx, hall y hy, sub_self]
  have hclosed : IsClosed {z : E | A z = 0} := isClosed_eq A.continuous continuous_const
  have huniv : {z : E | A z = 0} = Set.univ :=
    Set.eq_univ_of_subset (closure_minimal hsub hclosed) hK.dense_sub.closure_eq
  apply hA
  ext z
  have hz : z ∈ {z : E | A z = 0} := huniv.symm ▸ Set.mem_univ z
  exact hz

/-- Every total cone in a nontrivial real normed space contains a nonzero element. -/
theorem IsTotalCone.exists_mem_cone_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {K : Set E} (hK : IsTotalCone K) :
    ∃ x ∈ K, x ≠ 0 :=
  hK.exists_mem_cone_apply_ne_zero (A := ContinuousLinearMap.id ℝ E) fun hI ↦ by
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    exact hw (by simpa using DFunLike.congr_fun hI w)

namespace ContinuousLinearMap

/-- Neumann-series expansion of `_root_.resolvent T z` for `gelfandRadius T < ‖z‖`. -/
theorem resolvent_eq_tsum_of_gelfandRadius_lt {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E} {z : 𝕜}
    (hz : gelfandRadius T < ‖z‖) :
    z ∈ _root_.resolventSet 𝕜 T ∧
      HasSum (fun n : ℕ ↦ (z⁻¹ ^ (n + 1)) • (T ^ n)) (_root_.resolvent T z) := by
  have hz_pos : 0 < ‖z‖ := (gelfandRadius_nonneg T).trans_lt hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  let S : E →L[𝕜] E := z⁻¹ • T
  have hS_gr : gelfandRadius S < 1 := by
    rw [gelfandRadius_smul, norm_inv]
    exact (inv_mul_lt_iff₀ hz_pos).mpr (by simpa using hz)
  set ρ : ℝ := (gelfandRadius S + 1) / 2 with hρ_def
  have hρ_lt : ρ < 1 := by linarith [hρ_def]
  have hS_lt_ρ : gelfandRadius S < ρ := by linarith [hρ_def]
  have hρ_nn : 0 ≤ ρ := by linarith [hρ_def, gelfandRadius_nonneg S]
  obtain ⟨C, _, hCpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt S hS_lt_ρ
  have hsumm : Summable (fun n : ℕ ↦ S ^ n) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left C) hCpow
  let R : E →L[𝕜] E := z⁻¹ • (∑' n : ℕ, S ^ n)
  have hS0 : Tendsto (fun n : ℕ ↦ S ^ n) atTop (𝓝 0) :=
    squeeze_zero_norm hCpow <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul C
  have h1S : Tendsto (fun n : ℕ ↦ (1 : E →L[𝕜] E) - S ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hS0
  have hmul_sub : (1 - S) * (∑' n : ℕ, S ^ n) = 1 :=
    tendsto_nhds_unique (hsumm.hasSum.mul_left (1 - S)).tendsto_sum_nat <|
      h1S.congr fun n ↦ by
        rw [← Finset.mul_sum]; simpa [neg_sub] using (mul_neg_geom_sum S n).symm
  have hsub_mul : (∑' n : ℕ, S ^ n) * (1 - S) = 1 :=
    tendsto_nhds_unique (hsumm.hasSum.mul_right (1 - S)).tendsto_sum_nat <|
      h1S.congr fun n ↦ by
        rw [← Finset.sum_mul]; simpa [neg_sub] using (geom_sum_mul_neg S n).symm
  have hzT : algebraMap 𝕜 (E →L[𝕜] E) z - T = z • (1 - S) := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp [S, smul_sub, smul_smul, mul_inv_cancel₀ hz_ne]
  have hR_left : R * (algebraMap 𝕜 (E →L[𝕜] E) z - T) = 1 := by
    rw [hzT, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hz_ne, one_smul,
      hsub_mul]
  have hR_right : (algebraMap 𝕜 (E →L[𝕜] E) z - T) * R = 1 := by
    rw [hzT, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz_ne, one_smul,
      hmul_sub]
  have hunit : IsUnit (algebraMap 𝕜 (E →L[𝕜] E) z - T) :=
    ⟨⟨algebraMap 𝕜 (E →L[𝕜] E) z - T, R, hR_right, hR_left⟩, rfl⟩
  have hR_eq : _root_.resolvent T z = R := by
    calc _root_.resolvent T z
        = _root_.resolvent T z * ((algebraMap 𝕜 (E →L[𝕜] E) z - T) * R) := by
            rw [hR_right, mul_one]
      _ = (_root_.resolvent T z * (algebraMap 𝕜 (E →L[𝕜] E) z - T)) * R := by rw [mul_assoc]
      _ = R := by rw [resolvent, Ring.inverse_mul_cancel _ hunit, one_mul]
  refine ⟨hunit, ?_⟩
  rw [hR_eq]
  have hrew : (fun n : ℕ ↦ z⁻¹ ^ (n + 1) • (T ^ n)) = fun n : ℕ ↦ z⁻¹ • S ^ n := by
    ext n x
    simp [S, smul_pow, pow_succ', smul_smul]
  rw [hrew]
  exact hsumm.hasSum.const_smul z⁻¹

/-- For a cone-preserving operator `T`, the resolvent `_root_.resolvent T z` preserves `K` for
all real `z > gelfandRadius T`. -/
theorem resolvent_mapsTo_of_gelfandRadius_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsProperConvexCone K)
    {T : E →L[ℝ] E} (hpos : MapsTo T K K) {z : ℝ} (hz : gelfandRadius T < z) :
    MapsTo ⇑(_root_.resolvent T z) K K := by
  have hz_pos : 0 < z := (gelfandRadius_nonneg T).trans_lt hz
  have hnorm : gelfandRadius T < ‖z‖ := by simpa [abs_of_pos hz_pos] using hz
  obtain ⟨_, hsum⟩ := resolvent_eq_tsum_of_gelfandRadius_lt hnorm
  intro x hxK
  have heval : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (z⁻¹ ^ (n + 1) • (T ^ n)) x)
      atTop (𝓝 (_root_.resolvent T z x)) := by
    have hlim := ((ContinuousLinearMap.apply ℝ E x).continuous.tendsto _).comp
      hsum.tendsto_sum_nat
    exact hlim.congr fun N ↦ by simp
  refine hK.isClosed.mem_of_tendsto heval (Eventually.of_forall fun N ↦ ?_)
  induction N with
  | zero => simpa using hK.zero_mem
  | succ N ih =>
    rw [Finset.sum_range_succ]
    refine hK.add_mem ih (hK.smul_mem (by positivity) ?_)
    exact mapsTo_pow_of_mapsTo_cone hpos N hxK

/-! ### Part 3: Marek (1970) Theorem 4.3 — Strict Monotonicity of Spectral Radius -/

section Marek

/-- **Marek (1970) Theorem 4.3 (strict comparison of spectral radii)**: let `K` be a total cone
in a real normed space `E`, and let `T₁, T₂ : E →L[ℝ] E` satisfy `T₁ ≤ T₂` on `K`
(`MapsTo (T₂ - T₁) K K`) with `T₂ ≠ T₁`. If `T₂` is semi-non-supporting with respect to `K`,
`x₀ ∈ K \ {0}` is an eigenvector of `T₂` for `gelfandRadius T₂`, and `x₁' ∈ dualCone K \ {0}` is
a dual eigenvector of `T₁` for `gelfandRadius T₁`, then `gelfandRadius T₁ < gelfandRadius T₂`. -/
theorem gelfandRadius_lt_of_isSemiNonSupportingOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsTotalCone K) {T₁ T₂ : E →L[ℝ] E}
    (hT₂_sns : IsSemiNonSupportingOp K T₂) {x₀ : E} (hx₀K : x₀ ∈ K) (hx₀_ne : x₀ ≠ 0)
    (hx₀_eig : T₂ x₀ = gelfandRadius T₂ • x₀) {x₁' : StrongDual ℝ E} (hx₁'K : x₁' ∈ dualCone K)
    (hx₁'_ne : x₁' ≠ 0)
    (hx₁'_eig : ContinuousLinearMap.precomp ℝ T₁ x₁' = gelfandRadius T₁ • x₁')
    (hle : MapsTo (T₂ - T₁) K K) (hne : T₂ ≠ T₁) :
    gelfandRadius T₁ < gelfandRadius T₂ := by
  set r₁ : ℝ := gelfandRadius T₁
  set r₂ : ℝ := gelfandRadius T₂
  obtain ⟨n, hn_pos, hn_val⟩ := hT₂_sns.exists_pow_pos hx₀K hx₀_ne hx₁'K hx₁'_ne
  have hpow_eval : x₁' ((T₂ ^ n) x₀) = r₂ ^ n * x₁' x₀ := by
    rw [pow_apply_eq_pow_smul_of_apply_eq hx₀_eig n, map_smul, smul_eq_mul]
  rw [hpow_eval] at hn_val
  have hr₂_nn : 0 ≤ r₂ := gelfandRadius_nonneg T₂
  have hx₁'x₀_nn : 0 ≤ x₁' x₀ := hx₁'K x₀ hx₀K
  have hr₂_pow_pos : 0 < r₂ ^ n := by
    by_contra hle0
    push Not at hle0
    have h0 : r₂ ^ n * x₁' x₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 hx₁'x₀_nn
    linarith
  have hr₂_pos : 0 < r₂ := by
    by_contra hle0
    push Not at hle0
    have hr₂0 : r₂ = 0 := le_antisymm hle0 hr₂_nn
    rw [hr₂0, zero_pow hn_pos.ne'] at hr₂_pow_pos
    exact lt_irrefl 0 hr₂_pow_pos
  have hx₁'x₀_pos : 0 < x₁' x₀ := pos_of_mul_pos_right hn_val (pow_nonneg hr₂_nn n)
  have hdiff_nn : 0 ≤ x₁' ((T₂ - T₁) x₀) := hx₁'K _ (hle hx₀K)
  have hdiff_eq : x₁' ((T₂ - T₁) x₀) = (r₂ - r₁) * x₁' x₀ := by
    have hT₁x₀ : x₁' (T₁ x₀) = r₁ * x₁' x₀ := by
      have h := DFunLike.congr_fun hx₁'_eig x₀
      simpa [precomp_apply, comp_apply, smul_apply, smul_eq_mul] using h
    rw [sub_apply, map_sub, hx₀_eig, map_smul, smul_eq_mul, hT₁x₀, sub_mul]
  have hr₁_le_r₂ : r₁ ≤ r₂ := by
    rw [hdiff_eq] at hdiff_nn
    have hsub_nn : 0 ≤ r₂ - r₁ := nonneg_of_mul_nonneg_left hdiff_nn hx₁'x₀_pos
    linarith
  by_contra hnot_lt
  push Not at hnot_lt
  have hr_eq : r₁ = r₂ := le_antisymm hr₁_le_r₂ hnot_lt
  have hx₀_ns : IsNonSupportPoint K x₀ :=
    hT₂_sns.nonSupportPoint_of_eigenvector hr₂_pos hx₀K hx₀_ne hx₀_eig
  let η : StrongDual ℝ E := ContinuousLinearMap.precomp ℝ T₂ x₁' - r₂ • x₁'
  have hηK : η ∈ dualCone K := fun y hyK ↦ by
    have h0 : 0 ≤ x₁' ((T₂ - T₁) y) := hx₁'K _ (hle hyK)
    have hT₁y : x₁' (T₁ y) = r₂ * x₁' y := by
      have h := DFunLike.congr_fun hx₁'_eig y
      simpa [precomp_apply, comp_apply, smul_apply, smul_eq_mul, hr_eq] using h
    change 0 ≤ x₁' (T₂ y) - r₂ * x₁' y
    simpa [sub_apply, map_sub, hT₁y] using h0
  have hηx₀ : η x₀ = 0 := by
    change x₁' (T₂ x₀) - r₂ * x₁' x₀ = 0
    rw [hx₀_eig, map_smul, smul_eq_mul, sub_self]
  have hη0 : η = 0 := by
    by_contra hη_ne
    linarith [hx₀_ns.dual_pos hηK hη_ne]
  have hT₂x₁' : ContinuousLinearMap.precomp ℝ T₂ x₁' = r₂ • x₁' := sub_eq_zero.mp hη0
  have hx₁'_strict : IsStrictlyPositiveFunctional K x₁' :=
    hT₂_sns.strictlyPositiveFunctional_of_precomp_eigenvector hr₂_pos hx₁'K hx₁'_ne hT₂x₁'
  obtain ⟨y, hyK, hy_ne⟩ := hK.exists_mem_cone_apply_ne_zero (sub_ne_zero.mpr hne)
  have hy_pos : 0 < x₁' ((T₂ - T₁) y) := hx₁'_strict.apply_pos (hle hyK) hy_ne
  have hy_zero : x₁' ((T₂ - T₁) y) = 0 := by
    have h1 := DFunLike.congr_fun hT₂x₁' y
    have h2 := DFunLike.congr_fun hx₁'_eig y
    simp only [precomp_apply, comp_apply, smul_apply, smul_eq_mul] at h1 h2
    rw [sub_apply, map_sub, h1, h2, hr_eq, sub_self]
  linarith

/-- **Marek (1970) Theorem 4.3 (compact-operator form)**: for compact operators
`T₁, T₂ : E →L[ℝ] E` on a real Banach space `E` with total cone `K`, if `MapsTo T₁ K K`,
`IsSemiNonSupportingOp K T₂`, `MapsTo (T₂ - T₁) K K`, `T₂ ≠ T₁`, and `0 < gelfandRadius T₁`,
then `gelfandRadius T₁ < gelfandRadius T₂`. -/
theorem gelfandRadius_lt_of_isSemiNonSupportingOp_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E} (hK : IsTotalCone K) {T₁ T₂ : E →L[ℝ] E}
    (hT₁ : IsCompactOperator T₁) (hT₂ : IsCompactOperator T₂) (hT₁_pos : MapsTo T₁ K K)
    (hT₂_sns : IsSemiNonSupportingOp K T₂) (hle : MapsTo (T₂ - T₁) K K) (hne : T₂ ≠ T₁)
    (hr₁ : 0 < gelfandRadius T₁) :
    gelfandRadius T₁ < gelfandRadius T₂ := by
  obtain ⟨⟨u₁, hu₁K, hu₁_ne, hu₁_eig⟩, ⟨x₁', hx₁'K, hx₁'_ne, hx₁'_eig⟩⟩ :=
    kreinRutman_totalCone hK hT₁ hT₁_pos hr₁
  have hdiff_pow : ∀ k : ℕ, (T₂ ^ k) u₁ - (T₁ ^ k) u₁ ∈ K := fun k ↦ by
    induction k with
    | zero => simpa using hK.1.zero_mem
    | succ k ih =>
      have h1 : T₂ ((T₂ ^ k) u₁ - (T₁ ^ k) u₁) ∈ K := hT₂_sns.mapsTo ih
      have h2 : (T₂ - T₁) ((T₁ ^ k) u₁) ∈ K := hle (mapsTo_pow_of_mapsTo_cone hT₁_pos k hu₁K)
      have hsum := hK.1.add_mem h1 h2
      have hrew : T₂ ((T₂ ^ k) u₁ - (T₁ ^ k) u₁) + (T₂ - T₁) ((T₁ ^ k) u₁) =
          (T₂ ^ (k + 1)) u₁ - (T₁ ^ (k + 1)) u₁ := by
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, map_sub, sub_apply]
        abel
      rwa [hrew] at hsum
  obtain ⟨ψ, hψK, hψu₁⟩ := hK.1.exists_dualCone_apply_pos hu₁K hu₁_ne
  have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hψu₁
  have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁_ne
  let M : ℝ := ψ u₁ / (‖ψ‖ * ‖u₁‖)
  have hM_pos : 0 < M := by positivity
  have hpow_le : ∀ k : ℕ, M * (gelfandRadius T₁) ^ k ≤ ‖T₂ ^ k‖ := fun k ↦ by
    have h0 : 0 ≤ ψ ((T₂ ^ k) u₁ - (T₁ ^ k) u₁) := hψK _ (hdiff_pow k)
    rw [map_sub, pow_apply_eq_pow_smul_of_apply_eq hu₁_eig k, map_smul, smul_eq_mul,
      sub_nonneg] at h0
    have h1 : (gelfandRadius T₁) ^ k * ψ u₁ ≤ ‖ψ‖ * ‖T₂ ^ k‖ * ‖u₁‖ :=
      calc (gelfandRadius T₁) ^ k * ψ u₁ ≤ ψ ((T₂ ^ k) u₁) := h0
        _ ≤ ‖ψ ((T₂ ^ k) u₁)‖ := le_abs_self _
        _ ≤ ‖ψ‖ * ‖(T₂ ^ k) u₁‖ := ψ.le_opNorm _
        _ ≤ ‖ψ‖ * (‖T₂ ^ k‖ * ‖u₁‖) := mul_le_mul_of_nonneg_left ((T₂ ^ k).le_opNorm u₁)
            (norm_nonneg ψ)
        _ = ‖ψ‖ * ‖T₂ ^ k‖ * ‖u₁‖ := by ring
    dsimp only [M]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hψ_pos hu₁_pos)]
    linarith
  have hr₁_le_r₂ : gelfandRadius T₁ ≤ gelfandRadius T₂ := by
    have hlim : Tendsto (fun k : ℕ ↦ M ^ (k : ℝ)⁻¹ * gelfandRadius T₁) atTop
        (𝓝 (gelfandRadius T₁)) := by
      simpa using (((Real.continuous_const_rpow hM_pos.ne').tendsto' 0 1
        (Real.rpow_zero _)).comp tendsto_inv_atTop_nhds_zero_nat).mul_const (gelfandRadius T₁)
    refine le_of_tendsto_of_tendsto hlim (tendsto_gelfandRadius T₂) ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    have h1 := Real.rpow_le_rpow (by positivity) (hpow_le k) (inv_nonneg.mpr (Nat.cast_nonneg k))
    rwa [Real.mul_rpow hM_pos.le (by positivity),
      Real.pow_rpow_inv_natCast (gelfandRadius_nonneg T₁) hk] at h1
  have hr₂ : 0 < gelfandRadius T₂ := hr₁.trans_le hr₁_le_r₂
  obtain ⟨⟨x₀, hx₀K, hx₀_ne, hx₀_eig⟩, -⟩ :=
    kreinRutman_totalCone hK hT₂ hT₂_sns.mapsTo hr₂
  exact gelfandRadius_lt_of_isSemiNonSupportingOp hK hT₂_sns hx₀K hx₀_ne hx₀_eig hx₁'K hx₁'_ne
    hx₁'_eig hle hne

end Marek

/-! ### Part 4: Spectral-radius positivity under resolvent meromorphicity -/

section MeromorphicPositivity

private lemma isBounded_of_resolvent_mul_pow {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {S : F →L[ℂ] F} {p : ℕ} (hp : 1 ≤ p)
    (hres : ∀ z : ℂ, z ≠ 0 → z ∈ _root_.resolventSet ℂ S)
    {F_ent : ℂ → (F →L[ℂ] F)} (hF_diff : Differentiable ℂ F_ent)
    (hF_eq : ∀ z : ℂ, z ≠ 0 → F_ent z = z ^ p • _root_.resolvent S z) :
    S ^ p = 0 := by
  have hF_O : F_ent =O[Bornology.cobounded ℂ] (fun z : ℂ ↦ z ^ (p - 1)) := by
    have hO_inv := resolvent_isBigO_cobounded_inv S (𝕜 := ℂ)
    have hpow_O : (fun z : ℂ ↦ z ^ p • _root_.resolvent S z) =O[Bornology.cobounded ℂ]
        (fun z : ℂ ↦ z ^ (p - 1)) := by
      have hz_ne : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 :=
        Bornology.eventually_ne_cobounded 0
      obtain ⟨C, hC⟩ := hO_inv.bound
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [hz_ne, hC] with z hz0 hzb
      have hp_eq : z ^ p = z ^ (p - 1) * z := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      rw [norm_smul, hp_eq, norm_mul, mul_assoc]
      have h1 : ‖z‖ * ‖_root_.resolvent S z‖ ≤ C := by
        have hzb' : ‖_root_.resolvent S z‖ ≤ C * ‖z⁻¹‖ := hzb
        rw [norm_inv] at hzb'
        calc ‖z‖ * ‖_root_.resolvent S z‖ ≤ ‖z‖ * (C * ‖z‖⁻¹) :=
              mul_le_mul_of_nonneg_left hzb' (norm_nonneg z)
          _ = C := by
              rw [mul_left_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), mul_one]
      calc ‖z ^ (p - 1)‖ * (‖z‖ * ‖_root_.resolvent S z‖)
          ≤ ‖z ^ (p - 1)‖ * C := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = C * ‖z ^ (p - 1)‖ := mul_comm _ _
    refine hpow_O.congr' ?_ EventuallyEq.rfl
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz0
    exact (hF_eq z hz0).symm
  have hcomp_zero : ∀ (x : F) (ψ : StrongDual ℂ F), ψ ((S ^ p) x) = 0 := by
    intro x ψ
    let f : ℂ → ℂ := fun z ↦ ψ (F_ent z x)
    have hf_diff : Differentiable ℂ f := fun z ↦
      (ψ.differentiableAt.comp _ ((ContinuousLinearMap.apply ℂ F x).differentiableAt.comp _
        (hF_diff z)))
    have hf_O : f =O[Bornology.cobounded ℂ] (· ^ (p - 1)) := by
      have hL : (fun z : ℂ ↦ ψ (F_ent z x)) =O[Bornology.cobounded ℂ] F_ent :=
        Asymptotics.IsBigO.of_bound (‖ψ‖ * ‖x‖) <| Eventually.of_forall fun z ↦ by
          calc ‖ψ (F_ent z x)‖ ≤ ‖ψ‖ * ‖F_ent z x‖ := ψ.le_opNorm _
            _ ≤ ‖ψ‖ * (‖F_ent z‖ * ‖x‖) := mul_le_mul_of_nonneg_left
                ((F_ent z).le_opNorm x) (norm_nonneg ψ)
            _ = ‖ψ‖ * ‖x‖ * ‖F_ent z‖ := by ring
      exact hL.trans hF_O
    obtain ⟨P, hP_deg, hP_eq⟩ := hf_diff.exists_eq_polynomial_eval_of_isBigO_pow hf_O
    let Q : Polynomial ℂ :=
      ∑ j ∈ Finset.range p, Polynomial.C (P.coeff j) * Polynomial.X ^ (p - j)
    have hQ_eq : ∀ w : ℂ, w ≠ 0 → Q.eval w = w ^ p * P.eval (w⁻¹) := fun w hw ↦ by
      rw [← Polynomial.coe_evalRingHom w, map_sum]
      have hP_sum : P.eval (w⁻¹) = ∑ j ∈ Finset.range p, P.coeff j * (w⁻¹) ^ j :=
        Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hP_deg (by omega)) (w⁻¹)
      rw [hP_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < p := Finset.mem_range.mp hj
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [mul_left_comm, inv_pow, ← zpow_natCast w p, ← zpow_natCast w j, ← zpow_neg,
        ← zpow_add₀ hw, show (p : ℤ) + -(j : ℤ) = ((p - j : ℕ) : ℤ) by omega, zpow_natCast]
    have hQ_zero : Q.eval 0 = 0 := by
      rw [← Polynomial.coe_evalRingHom 0, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < p := Finset.mem_range.mp hj
      simp [zero_pow (by omega : p - j ≠ 0)]
    let φL : (F →L[ℂ] F) →L[ℂ] ℂ := ψ.comp (ContinuousLinearMap.apply ℂ F x)
    let h_inv : ℂ → ℂ := fun w ↦ φL (Ring.inverse (1 - w • S))
    have h_series : HasFPowerSeriesOnBall (fun w : ℂ ↦ Ring.inverse (1 - w • S))
        (fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (S ^ n)) 0 (‖S‖₊ : ℝ≥0∞)⁻¹ :=
      hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ S
    have hh_series : HasFPowerSeriesOnBall h_inv
        (fun n ↦ φL.compContinuousMultilinearMap
          (ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (S ^ n))) 0 (‖S‖₊ : ℝ≥0∞)⁻¹ :=
      φL.comp_hasFPowerSeriesOnBall h_series
    have hQ_on_ball : ∀ w ∈ Metric.eball (0 : ℂ) (‖S‖₊ : ℝ≥0∞)⁻¹, w * h_inv w = Q.eval w := by
      intro w hw
      by_cases hw0 : w = 0
      · subst hw0; simp [hQ_zero]
      · have hinv_res : _root_.resolvent S (w⁻¹) = w • Ring.inverse (1 - w • S) := by
          have hw_res : w⁻¹ ∈ _root_.resolventSet ℂ S := hres (w⁻¹) (inv_ne_zero hw0)
          have h1 : algebraMap ℂ (F →L[ℂ] F) (w⁻¹) - S = w⁻¹ • (1 - w • S) := by
            rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, inv_mul_cancel₀ hw0, one_smul]
          have hunit_sub : IsUnit (1 - w • S) := by
            have hu : IsUnit ((Units.mk0 w⁻¹ (inv_ne_zero hw0)) • (1 - w • S)) := h1 ▸ hw_res
            exact (isUnit_smul_iff (Units.mk0 w⁻¹ (inv_ne_zero hw0)) (1 - w • S)).mp hu
          have hmul : (w⁻¹ • (1 - w • S)) * (w • Ring.inverse (1 - w • S)) = 1 := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hw0, one_smul,
              Ring.mul_inverse_cancel _ hunit_sub]
          calc _root_.resolvent S (w⁻¹) = _root_.resolvent S (w⁻¹) * 1 := (mul_one _).symm
            _ = _root_.resolvent S (w⁻¹) *
                ((algebraMap ℂ (F →L[ℂ] F) (w⁻¹) - S) * (w • Ring.inverse (1 - w • S))) := by
                rw [h1, hmul]
            _ = (_root_.resolvent S (w⁻¹) * (algebraMap ℂ (F →L[ℂ] F) (w⁻¹) - S)) *
                (w • Ring.inverse (1 - w • S)) := by rw [mul_assoc]
            _ = w • Ring.inverse (1 - w • S) := by
                rw [resolvent, Ring.inverse_mul_cancel _ hw_res, one_mul]
        have hG_eq : w * h_inv w = ψ (_root_.resolvent S (w⁻¹) x) := by
          simp only [h_inv, φL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
            hinv_res, smul_apply, map_smul, smul_eq_mul]
        have hf_w : P.eval (w⁻¹) = ψ (F_ent (w⁻¹) x) := (congrFun hP_eq (w⁻¹)).symm
        rw [hQ_eq w hw0, hf_w, hF_eq (w⁻¹) (inv_ne_zero hw0), smul_apply, map_smul, smul_eq_mul,
          inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hw0), one_mul, hG_eq]
    have hev_eq : (fun w : ℂ ↦ w * h_inv w) =ᶠ[𝓝 0] Q.eval := by
      filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hh_series.r_pos] with w hw
      exact hQ_on_ball w hw
    have hderiv_eq : iteratedDeriv (p + 1) (fun w : ℂ ↦ w * h_inv w) 0 =
        iteratedDeriv (p + 1) Q.eval 0 := hev_eq.iteratedDeriv_eq (p + 1)
    have hderiv_Q : iteratedDeriv (p + 1) Q.eval 0 = 0 := by
      have hQ_fun : Q.eval = fun w : ℂ ↦
          ∑ j ∈ Finset.range p, P.coeff j * w ^ (p - j) := by
        ext w
        simp only [Q, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
        simp
      rw [hQ_fun, iteratedDeriv_fun_sum (fun j _ ↦ by fun_prop)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < p := Finset.mem_range.mp hj
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      simp [show p + 1 ≠ p - j by omega]
    have hderiv_mul : iteratedDeriv (p + 1) (fun w : ℂ ↦ w * h_inv w) 0 =
        ((p + 1 : ℕ) : ℂ) * iteratedDeriv p h_inv 0 := by
      have hid_cd : ContDiffAt ℂ (p + 1) (id : ℂ → ℂ) 0 := contDiffAt_id
      have hh_cd : ContDiffAt ℂ (p + 1) h_inv 0 := hh_series.analyticAt.contDiffAt
      change iteratedDeriv (p + 1) (id * h_inv) 0 = _
      rw [iteratedDeriv_mul hid_cd hh_cd]
      rw [Finset.sum_eq_single 1]
      · simp [iteratedDeriv_id]
      · intro i _ hi1
        rw [iteratedDeriv_id]
        rcases eq_or_ne i 0 with rfl | hi0
        · simp
        · simp [hi0, hi1]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by dsimp only; omega)) hnot
    have hderiv_h : iteratedDeriv p h_inv 0 = (p.factorial : ℂ) * ψ ((S ^ p) x) := by
      have hsum := hh_series.iteratedFDeriv_eq_sum_of_completeSpace (n := p) (fun _ ↦ 1)
      have hLHS : iteratedFDeriv ℂ p h_inv 0 (fun _ ↦ 1) = iteratedDeriv p h_inv 0 := by
        rw [← iteratedDeriv_eq_iteratedFDeriv]
      rw [hLHS] at hsum
      rw [hsum]
      simp [φL, Fintype.card_perm]
    rw [hderiv_mul, hderiv_h, hderiv_Q] at hderiv_eq
    have hne1 : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    have hne2 : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hderiv_eq).resolve_left hne1)).resolve_left hne2
  ext x
  by_contra hx0
  obtain ⟨ψ, -, hψ⟩ := exists_dual_vector ℂ ((S ^ p) x) (norm_ne_zero_iff.mpr hx0)
  have h0 : (‖(S ^ p) x‖ : ℂ) = 0 := hψ.symm.trans (hcomp_zero x ψ)
  exact hx0 (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp h0))

/-- **Spectral-radius positivity under resolvent meromorphicity**: if `K` is a total cone in a
nontrivial real Banach space `E`, `T : E →L[ℝ] E` is semi-non-supporting with respect to `K`,
and `(T.complexify.toLinearMap.toPMap ⊤).resolvent` is meromorphic at `(gelfandRadius T : ℂ)`,
then `0 < gelfandRadius T`. -/
theorem gelfandRadius_pos_of_isSemiNonSupportingOp_of_meromorphicAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] {K : Set E}
    (hK : IsTotalCone K) {T : E →L[ℝ] E} (hSNS : IsSemiNonSupportingOp K T)
    (hmero : MeromorphicAt (T.complexify.toLinearMap.toPMap ⊤).resolvent
      (gelfandRadius T : ℂ)) :
    0 < gelfandRadius T := by
  by_contra hle
  push Not at hle
  have hr0 : gelfandRadius T = 0 := le_antisymm hle (gelfandRadius_nonneg T)
  rw [hr0, Complex.ofReal_zero] at hmero
  set S := T.complexify
  set A := S.toLinearMap.toPMap ⊤
  have hres_ne0 : ∀ z : ℂ, z ≠ 0 → z ∈ _root_.resolventSet ℂ S := by
    intro z hz0
    by_contra hnot
    have hmem : z ∈ spectrum ℂ S := (spectrum.mem_iff).mpr hnot
    have hle_norm := norm_le_gelfandRadius_of_mem_spectrum_complexify hmem
    rw [hr0] at hle_norm
    exact hz0 (norm_le_zero_iff.mp hle_norm)
  have hord_ne_top : meromorphicOrderAt A.resolvent 0 ≠ ⊤ := by
    intro htop
    have hev0 : A.resolvent =ᶠ[𝓝[≠] 0] 0 := meromorphicOrderAt_eq_top_iff.mp htop
    obtain ⟨z, hz_eq, hz0⟩ := (hev0.and eventually_mem_nhdsWithin).exists
    have hz_ne0 : z ≠ 0 := hz0
    have hres_z : z ∈ _root_.resolventSet ℂ S := hres_ne0 z hz_ne0
    have hunit : IsUnit (_root_.resolvent S z) := by
      rw [resolvent, ← hres_z.unit_spec, Ring.inverse_unit]
      exact (hres_z.unit⁻¹).isUnit
    rw [← ContinuousLinearMap.resolvent_toPMap_top S hres_z] at hunit
    change IsUnit (A.resolvent z) at hunit
    rw [hz_eq] at hunit
    have : Nontrivial (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) := by
      obtain ⟨w, hw⟩ := exists_ne (0 : E)
      refine ⟨⟨1, 0, fun h10 ↦ hw ?_⟩⟩
      have h0 := congrArg (fun L : TauCeti.Complexification E →L[ℂ] _ ↦
        (L (TauCeti.Complexification.ofReal w)).re) h10
      simpa using h0
    exact not_isUnit_zero hunit
  obtain ⟨g, hg_an, _, hg_eq⟩ := (meromorphicOrderAt_ne_top_iff hmero).mp hord_ne_top
  set k₀ : ℤ := (meromorphicOrderAt A.resolvent 0).untop₀
  let p : ℕ := max 1 (-k₀).toNat
  have hp1 : 1 ≤ p := le_max_left _ _
  have hpk : 0 ≤ (p : ℤ) + k₀ := by
    have h1 : -k₀ ≤ ((-k₀).toNat : ℤ) := Int.self_le_toNat (-k₀)
    have h2 : ((-k₀).toNat : ℤ) ≤ (p : ℤ) := Int.ofNat_le.mpr (le_max_right 1 _)
    linarith
  let m : ℕ := ((p : ℤ) + k₀).toNat
  have hm_eq : (m : ℤ) = (p : ℤ) + k₀ := Int.toNat_of_nonneg hpk
  let F_ent : ℂ → (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) := fun z ↦
    if z = 0 then (if m = 0 then g 0 else 0) else z ^ p • _root_.resolvent S z
  have hF_diff : Differentiable ℂ F_ent := by
    intro z
    by_cases hz0 : z = 0
    · subst hz0
      have hev_F : F_ent =ᶠ[𝓝 0] fun w : ℂ ↦ w ^ m • g w := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        obtain ⟨U, hU, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp hg_eq
        rw [mem_nhdsWithin] at hU
        obtain ⟨V, hV_open, h0V, hVU⟩ := hU
        refine ⟨V, hV_open.mem_nhds h0V, fun w hw ↦ ?_⟩
        by_cases hw0 : w = 0
        · subst hw0
          simp only [F_ent, ↓reduceIte]
          cases m <;> simp
        · have hA_eq := hU_eq _ (hVU ⟨hw, hw0⟩)
          rw [ContinuousLinearMap.resolvent_toPMap_top S (hres_ne0 w hw0)] at hA_eq
          simp only [F_ent, hw0, ↓reduceIte, hA_eq, sub_zero, smul_smul]
          congr 1
          rw [← zpow_natCast w p, ← zpow_add₀ hw0, ← hm_eq, zpow_natCast]
      have hm_an : AnalyticAt ℂ (fun w : ℂ ↦ w ^ m • g w) 0 :=
        (analyticAt_id.pow m).smul hg_an
      exact (hm_an.differentiableAt.congr_of_eventuallyEq hev_F)
    · have hev_F : F_ent =ᶠ[𝓝 z] fun w : ℂ ↦ w ^ p • _root_.resolvent S w := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [F_ent, hw]
      have hres_diff : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ p • _root_.resolvent S w) z :=
        (differentiableAt_id.pow p).smul
          (spectrum.hasDerivAt_resolvent_const_left (hres_ne0 z hz0)).differentiableAt
      exact hres_diff.congr_of_eventuallyEq hev_F
  have hS_nilp : S ^ p = 0 := isBounded_of_resolvent_mul_pow hp1 hres_ne0 hF_diff fun z hz0 ↦ by
    simp [F_ent, hz0]
  have hT_nilp : T ^ p = 0 := by
    ext x
    have h0 := congrArg (fun z : TauCeti.Complexification E ↦ z.re)
      (DFunLike.congr_fun hS_nilp (TauCeti.Complexification.ofReal x))
    simpa [S, ← complexify_pow, complexify_apply_re] using h0
  classical
  have hex_nilp : ∃ k : ℕ, T ^ (k + 1) = 0 := ⟨p - 1, by rwa [Nat.sub_add_cancel hp1]⟩
  let q : ℕ := Nat.find hex_nilp
  have hq_zero : T ^ (q + 1) = 0 := Nat.find_spec hex_nilp
  rcases eq_or_ne q 0 with hq0 | hq_ne
  · rw [hq0, zero_add, pow_one] at hq_zero
    obtain ⟨x₀, hx₀K, hx₀_ne⟩ := hK.exists_mem_cone_ne_zero
    obtain ⟨φ₀, hφ₀K, hφ₀x₀⟩ := hK.1.exists_dualCone_apply_pos hx₀K hx₀_ne
    have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hφ₀x₀
    obtain ⟨n, hn_pos, hn_val⟩ := hSNS.exists_pow_pos hx₀K hx₀_ne hφ₀K hφ₀_ne
    have hTn : T ^ n = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, hq_zero, mul_zero]
    rw [hTn, zero_apply, map_zero] at hn_val
    exact lt_irrefl 0 hn_val
  · have hq_ne0 : T ^ q ≠ 0 := by
      have hlt : q - 1 < q := Nat.sub_lt (Nat.pos_of_ne_zero hq_ne) Nat.one_pos
      have h := Nat.find_min hex_nilp hlt
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq_ne)] at h
    obtain ⟨x₀, hx₀K, hy₀_ne⟩ := hK.exists_mem_cone_apply_ne_zero hq_ne0
    let y₀ : E := (T ^ q) x₀
    have hy₀K : y₀ ∈ K := hSNS.mapsTo_pow q hx₀K
    have hTy₀ : T y₀ = 0 := by
      change T ((T ^ q) x₀) = 0
      rw [← mul_apply_eq_comp, ← pow_succ', hq_zero, zero_apply]
    obtain ⟨φ₀, hφ₀K, hφ₀y₀⟩ := hK.1.exists_dualCone_apply_pos hy₀K hy₀_ne
    have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hφ₀y₀
    obtain ⟨n, hn_pos, hn_val⟩ := hSNS.exists_pow_pos hy₀K hy₀_ne hφ₀K hφ₀_ne
    have hTny₀ : (T ^ n) y₀ = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ, mul_apply_eq_comp, hTy₀, map_zero]
    rw [hTny₀, map_zero] at hn_val
    exact lt_irrefl 0 hn_val

end MeromorphicPositivity

/-! ### Part 5: Concrete Marek and infinite-dimensional non-support witnesses -/

section Witnesses

/-- Concrete Marek witness on `Fin 2 → ℝ`: `T₁ = I` (`gelfandRadius T₁ = 1`) and
`T₂ (x₀, x₁) = (2 x₀ + x₁, x₀ + 2 x₁)` (`gelfandRadius T₂ = 3`) satisfy `T₁ ≤ T₂`,
`T₂ ≠ T₁`, and `IsSemiNonSupportingOp K T₂`, giving `gelfandRadius T₁ < gelfandRadius T₂`. -/
theorem marekStrictInequalityFinTwo_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    ∃ T₁ T₂ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      IsCompactOperator T₁ ∧ IsCompactOperator T₂ ∧
      MapsTo T₁ K K ∧ IsSemiNonSupportingOp K T₂ ∧ MapsTo (T₂ - T₁) K K ∧
      T₂ ≠ T₁ ∧ 0 < gelfandRadius T₁ ∧ gelfandRadius T₁ < gelfandRadius T₂ := by
  intro K
  let T₁ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := 1
  let T₂ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ![2 * v 0 + v 1, v 0 + 2 * v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hT₁_cpt : IsCompactOperator T₁ := isCompactOperator_of_locallyCompactSpace_dom T₁
  have hT₂_cpt : IsCompactOperator T₂ := isCompactOperator_of_locallyCompactSpace_dom T₂
  have hT₁_pos : MapsTo T₁ K K := fun _ hx ↦ hx
  have hmem_int : ∀ w : Fin 2 → ℝ, (∀ i, 0 < w i) → w ∈ interior K := fun w hw ↦ by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    let δ : ℝ := min (w 0) (w 1)
    have hδ : 0 < δ := lt_min (hw 0) (hw 1)
    refine ⟨δ, hδ, fun (y : Fin 2 → ℝ) hy i ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hy
    have hle : |y i - w i| ≤ ‖y - w‖ :=
      (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (y - w) i)
    have hlt : |y i - w i| < δ := hle.trans_lt hy
    have hwi : δ ≤ w i := by fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]
    linarith [(abs_lt.mp hlt).1]
  have hsp₂ : IsStronglyPositiveOp K T₂ := by
    intro x hx hx0
    have hsum_pos : 0 < x 0 + x 1 := by
      by_contra hle
      push Not at hle
      have hx0' : x 0 = 0 := by linarith [hx 0, hx 1]
      have hx1' : x 1 = 0 := by linarith [hx 0, hx 1]
      exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
    refine hmem_int (T₂ x) fun i ↦ ?_
    fin_cases i
    · change 0 < 2 * x 0 + x 1; linarith [hx 0]
    · change 0 < x 0 + 2 * x 1; linarith [hx 1]
  have hT₂_sns : IsSemiNonSupportingOp K T₂ :=
    IsStronglyPositiveOp.isSemiNonSupportingOp nonnegCone_finTwo_isSolidCone hsp₂
  have hle : MapsTo (T₂ - T₁) K K := fun v hv i ↦ by
    fin_cases i
    · change 0 ≤ (2 * v 0 + v 1) - v 0; linarith [hv 0, hv 1]
    · change 0 ≤ (v 0 + 2 * v 1) - v 1; linarith [hv 0, hv 1]
  have hne : T₂ ≠ T₁ := fun heq ↦ by
    have h0 := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ (L ![1, 0]) 0) heq
    norm_num [T₁, T₂] at h0
  have hr₁ : gelfandRadius T₁ = 1 := gelfandRadius_one
  have hr₁_pos : 0 < gelfandRadius T₁ := by rw [hr₁]; exact one_pos
  have hlt : gelfandRadius T₁ < gelfandRadius T₂ :=
    gelfandRadius_lt_of_isSemiNonSupportingOp_of_isCompact
      nonnegCone_finTwo_isSolidCone.isTotalCone hT₁_cpt hT₂_cpt hT₁_pos hT₂_sns hle hne hr₁_pos
  exact ⟨T₁, T₂, hT₁_cpt, hT₂_cpt, hT₁_pos, hT₂_sns, hle, hne, hr₁_pos, hlt⟩

/-- Infinite-dimensional cone-geometry witness on `lp (fun _ : ℕ ↦ ℝ) 2`: the nonnegative
orthant `K = {x | ∀ n, 0 ≤ x n}` is a total cone with `interior K = ∅`, yet admits the
non-support point `u n = (2 : ℝ)⁻¹ ^ n`. -/
theorem nonSupport_emptyInterior_l2_witness :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let K : Set E := {x | ∀ n, 0 ≤ x n}
    IsTotalCone K ∧ interior K = ∅ ∧ ∃ u : E, IsNonSupportPoint K u := by
  intro E K
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h2_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hK_proper : IsProperConvexCone K := by
    refine ⟨?_, ?_, fun _ ↦ le_rfl, fun _ hc _ hx n ↦ mul_nonneg hc (hx n),
      fun x hx hnx ↦ lp.ext (funext fun n ↦ le_antisymm (neg_nonneg.mp (hnx n)) (hx n))⟩
    · have heq : K = ⋂ n : ℕ, {x : E | 0 ≤ x n} := by ext x; simp [K]
      rw [heq]
      refine isClosed_iInter fun n ↦ isClosed_le continuous_const ?_
      exact (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 n).continuous
    · intro x hx y hy a b ha hb _ n
      exact add_nonneg (mul_nonneg ha (hx n)) (mul_nonneg hb (hy n))
  have abs_max_zero_le : ∀ x : ℝ, |max x 0| ≤ |x| := fun x ↦ by
    rcases le_total x 0 with hx | hx <;> simp [hx]
  have hK_dense : Dense {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y} := by
    have huniv : {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y} = Set.univ := by
      ext z
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      let xp : E := ⟨fun n ↦ max (z n) 0, Memℓp.mono' (lp.memℓp z) fun n ↦ by
        simp only [Real.norm_eq_abs, abs_max_zero_le]⟩
      let xm : E := ⟨fun n ↦ max (-z n) 0, Memℓp.mono' (lp.memℓp z) fun n ↦ by
        simp only [Real.norm_eq_abs]
        exact (abs_max_zero_le (-z n)).trans_eq (abs_neg (z n))⟩
      refine ⟨xp, fun n ↦ le_max_right _ _, xm, fun n ↦ le_max_right _ _, ?_⟩
      ext n
      change z n = max (z n) 0 - max (-z n) 0
      rcases le_total (z n) 0 with hz | hz <;> simp [hz]
    rw [huniv]
    exact dense_univ
  have hK_total : IsTotalCone K := ⟨hK_proper, hK_dense⟩
  have hint_empty : interior K = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    have hsumm : Summable (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp x).summable h2_pos
    have htend : Tendsto (fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    have hev := (htend.eventually (gt_mem_nhds (by positivity : 0 < (ε / 2) ^ (2 : ℝ)))).exists
    obtain ⟨N, hN⟩ := hev
    rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hN
    have hxN_abs : |x N| < ε / 2 := by
      have hpow : |x N| ^ 2 < (ε / 2) ^ 2 := by simpa [Real.norm_eq_abs] using hN
      nlinarith [abs_nonneg (x N)]
    let y : E := x - (ε / 2) • lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) N (1 : ℝ)
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm,
        show y - x = -((ε / 2) • lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) N 1) by simp [y],
        norm_neg, norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
        Real.norm_eq_abs, abs_of_pos (half_pos hε), norm_one, mul_one]
      linarith
    have hy_neg : y N < 0 := by
      change x N - (ε / 2) * lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) N (1 : ℝ) N < 0
      rw [lp.single_apply, Pi.single_eq_same]
      linarith [(abs_lt.mp hxN_abs).2]
    exact not_le_of_gt hy_neg (hball hy_ball N)
  have hu_mem : Memℓp (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) (2 : ℝ≥0∞) := by
    refine memℓp_gen ?_
    have hrew : (fun n : ℕ ↦ ‖(2 : ℝ)⁻¹ ^ n‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n := by
      ext n
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two, ← pow_mul, mul_comm n 2,
        pow_mul]
      norm_num
    rw [hrew]
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)
  let u : E := ⟨fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n, hu_mem⟩
  have hu_ns : IsNonSupportPoint K u := by
    refine ⟨fun n ↦ show 0 ≤ (2 : ℝ)⁻¹ ^ n by positivity, fun φ hφ hφ0 ↦ ?_⟩
    obtain ⟨x, hx⟩ : ∃ x : E, φ x ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ0 (ContinuousLinearMap.ext h)
    have hsum : HasSum (fun n : ℕ ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) n (x n)))
        (φ x) :=
      (lp.hasSum_single h2_top x).map φ φ.continuous
    obtain ⟨N, hN⟩ :
        ∃ N : ℕ, φ (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) N (x N)) ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : (fun n : ℕ ↦ φ (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) n (x n))) = 0 :=
        funext h
      rw [h0] at hsum
      exact hx (hasSum_zero.unique hsum).symm
    let eN : E := lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) N (1 : ℝ)
    have heN_apply : ∀ n : ℕ, eN n = if n = N then 1 else 0 := fun n ↦ by
      change (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) N (1 : ℝ)) n = _
      rw [lp.single_apply, Pi.single_apply]
    have heN_K : eN ∈ K := fun n ↦ by
      rw [heN_apply]
      split_ifs <;> norm_num
    have heN_pos : 0 < φ eN := by
      have hne : φ eN ≠ 0 := fun h0 ↦ hN <| by
        have hs : lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) N (x N) = x N • eN := by
          ext n
          change (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) N (x N) : ℕ → ℝ) n = x N * eN n
          rw [lp.single_apply, Pi.single_apply, heN_apply]
          split_ifs <;> ring
        rw [hs, map_smul, smul_eq_mul, h0, mul_zero]
      exact lt_of_le_of_ne (hφ eN heN_K) hne.symm
    have hdiff_K : u - ((2 : ℝ)⁻¹ ^ N) • eN ∈ K := fun n ↦ by
      change 0 ≤ (2 : ℝ)⁻¹ ^ n - ((2 : ℝ)⁻¹ ^ N) * eN n
      rw [heN_apply]
      split_ifs with hn
      · subst hn; simp
      · rw [mul_zero, sub_zero]; positivity
    have hdiff_nn : 0 ≤ φ (u - ((2 : ℝ)⁻¹ ^ N) • eN) := hφ _ hdiff_K
    rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at hdiff_nn
    have hcoeff_pos : 0 < (2 : ℝ)⁻¹ ^ N * φ eN := mul_pos (by positivity) heN_pos
    exact hcoeff_pos.trans_le hdiff_nn
  exact ⟨hK_total, hint_empty, u, hu_ns⟩

end Witnesses

end ContinuousLinearMap

end
