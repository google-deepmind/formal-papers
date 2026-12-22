/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.InducedOperatorNorm
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.LinearAlgebra.Matrix.InducedLpNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Vector Norms, Subordinate Matrix Norms, and Spectral Radius Bounds

This module develops finite-dimensional vector norms, induced/subordinate and submultiplicative
matrix norms over `[RCLike 𝕜]`, finite-dimensional norm equivalence, spectral-radius domination,
Householder's norm-approximation theorem, Gelfand's spectral-radius formula across arbitrary
matrix norms, stationary splitting convergence bounds, and sharp Frobenius separation witnesses:

1. **Vector norms and norm equivalence**: `Matrix.IsVectorNorm` on any `𝕜`-module, packaging to
   `Seminorm 𝕜 E`, continuity and finite-dimensional equivalence
   `Matrix.IsVectorNorm.norm_equiv` for any two vector norms over `[RCLike 𝕜]`, and standard
   instances (`‖·‖`, `ℓ_q`, RMS, Frobenius).
2. **Induced and subordinate matrix norms**: `Matrix.inducedVecOpNorm`,
   `Matrix.IsInducedMatrixNorm`, `Matrix.IsSubordinateMatrixNorm`,
   `Matrix.IsCompatibleMatrixNorm`, and `Matrix.IsSubmultiplicativeMatrixNorm`, including
   unit-ball attainment `Matrix.isGreatest_inducedVecOpNorm` and submultiplicativity.
3. **Spectral radius, Householder approximation, and Gelfand's formula**:
   `Matrix.IsSubmultiplicativeMatrixNorm.spectralRadius_le` and `.perronRoot_le`, Householder's
   theorem `Matrix.exists_subordinateMatrixNorm_le_spectralRadius_add`, and Gelfand's formula
   `Matrix.tendsto_pow_norm_pow_one_div_spectralRadius_complex` / `_real` for any matrix norm.
4. **Stationary splitting convergence**:
   `Matrix.tendsto_splittingStep_iterate_of_submultiplicative_lt_one` and quantitative error bounds
   under any compatible submultiplicative norm with `N G < 1`.
5. **Bridges and Frobenius separation**: `Matrix.isSubordinateMatrixNorm_lpOpNorm`, bridges to
   `Matrix.inducedMatOpNorm`, Frobenius compatibility/submultiplicativity, and non-subordinacy
   `Matrix.not_isSubordinateMatrixNorm_frobenius_of_two_le_card`.

## Main declarations

* `Matrix.IsVectorNorm`, `Matrix.IsVectorNorm.norm_equiv`, `Matrix.inducedVecOpNorm`,
  `Matrix.IsSubmultiplicativeMatrixNorm`, `Matrix.IsCompatibleMatrixNorm`,
  `Matrix.IsInducedMatrixNorm`, `Matrix.IsSubordinateMatrixNorm`.
* `Matrix.IsSubmultiplicativeMatrixNorm.spectralRadius_le`,
  `Matrix.IsSubmultiplicativeMatrixNorm.perronRoot_le`,
  `Matrix.exists_subordinateMatrixNorm_le_spectralRadius_add`,
  `Matrix.tendsto_pow_norm_pow_one_div_spectralRadius_complex`,
  `Matrix.tendsto_pow_norm_pow_one_div_spectralRadius_real`.
* `Matrix.tendsto_splittingStep_iterate_of_submultiplicative_lt_one`,
  `Matrix.norm_splittingStep_iterate_sub_le`,
  `Matrix.norm_inv_mulVec_sub_splittingStep_iterate_le`.
* `Matrix.isSubordinateMatrixNorm_lpOpNorm`,
  `Matrix.isSubmultiplicativeMatrixNorm_frobenius`,
  `Matrix.isCompatibleMatrixNorm_l2_frobenius`,
  `Matrix.not_isSubordinateMatrixNorm_frobenius_of_two_le_card`,
  `Matrix.exists_not_isSubordinateMatrixNorm_frobenius_fin_two`.

## References

* Ufuk Sevim, Leyla Goren-Sumer, *Consensus of Double Integrator Multiagent Systems under
  Nonuniform Sampling and Changing Topology*, arXiv:2212.02922 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators Matrix NNReal ENNReal

namespace Matrix

/-! ### 1. Vector Norms and Finite-Dimensional Norm Equivalence -/

section VectorNormBasic

variable (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Predicate asserting that `v : E → ℝ` is a `𝕜`-vector norm on `E`: nonnegative, definite
(`v x = 0 ↔ x = 0`), absolutely homogeneous (`v (c • x) = ‖c‖ * v x`), and subadditive. -/
def IsVectorNorm (v : E → ℝ) : Prop :=
  (∀ x : E, 0 ≤ v x) ∧ (∀ x : E, v x = 0 ↔ x = 0) ∧
    (∀ (c : 𝕜) (x : E), v (c • x) = ‖c‖ * v x) ∧ (∀ x y : E, v (x + y) ≤ v x + v y)

/-- Definitional unfolding of `Matrix.IsVectorNorm`. -/
theorem isVectorNorm_def (v : E → ℝ) :
    IsVectorNorm 𝕜 v ↔ (∀ x : E, 0 ≤ v x) ∧ (∀ x : E, v x = 0 ↔ x = 0) ∧
      (∀ (c : 𝕜) (x : E), v (c • x) = ‖c‖ * v x) ∧ (∀ x y : E, v (x + y) ≤ v x + v y) := Iff.rfl

/-- Characterization of `Matrix.IsVectorNorm`. -/
theorem isVectorNorm_iff {v : E → ℝ} :
    IsVectorNorm 𝕜 v ↔ (∀ x : E, 0 ≤ v x) ∧ (∀ x : E, v x = 0 ↔ x = 0) ∧
      (∀ (c : 𝕜) (x : E), v (c • x) = ‖c‖ * v x) ∧ (∀ x y : E, v (x + y) ≤ v x + v y) := Iff.rfl

variable {𝕜}

theorem IsVectorNorm.nonneg {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) (x : E) : 0 ≤ v x := hv.1 x

theorem IsVectorNorm.eq_zero_iff {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) (x : E) :
    v x = 0 ↔ x = 0 := hv.2.1 x

theorem IsVectorNorm.zero {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) : v 0 = 0 :=
  (hv.eq_zero_iff 0).mpr rfl

theorem IsVectorNorm.eq_zero_of_apply_eq_zero {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) {x : E}
    (hx : v x = 0) : x = 0 :=
  (hv.eq_zero_iff x).mp hx

theorem IsVectorNorm.pos_of_ne_zero {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) {x : E} (hx : x ≠ 0) :
    0 < v x :=
  lt_of_le_of_ne (hv.nonneg x) (Ne.symm ((hv.eq_zero_iff x).not.mpr hx))

theorem IsVectorNorm.smul {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) (c : 𝕜) (x : E) :
    v (c • x) = ‖c‖ * v x :=
  hv.2.2.1 c x

theorem IsVectorNorm.neg {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) (x : E) : v (-x) = v x := by
  rw [← neg_one_smul 𝕜 x, hv.smul, norm_neg, norm_one, one_mul]

theorem IsVectorNorm.add_le {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) (x y : E) :
    v (x + y) ≤ v x + v y :=
  hv.2.2.2 x y

theorem IsVectorNorm.sub_le_add {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) (x y : E) :
    v (x - y) ≤ v x + v y := by
  rw [sub_eq_add_neg]
  exact (hv.add_le x (-y)).trans_eq (by rw [hv.neg])

theorem IsVectorNorm.abs_sub_le {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) (x y : E) :
    |v x - v y| ≤ v (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := hv.add_le (x - y) y
    rw [sub_add_cancel] at h
    linarith
  · have h := hv.add_le (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, hv.neg] at h
    linarith

theorem IsVectorNorm.sum_le {ι : Type*} {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) (s : Finset ι)
    (f : ι → E) : v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hv.zero]
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact (hv.add_le _ _).trans (add_le_add le_rfl ih)

/-- Package a `Matrix.IsVectorNorm` as a `Seminorm 𝕜 E`. -/
@[expose] def IsVectorNorm.toSeminorm {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) : Seminorm 𝕜 E where
  toFun := v
  map_zero' := hv.zero
  add_le' := hv.add_le
  neg' := hv.neg
  smul' := hv.smul

@[simp]
theorem IsVectorNorm.toSeminorm_apply {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) (x : E) :
    hv.toSeminorm x = v x := rfl

end VectorNormBasic

section VectorNormEquivalence

variable {𝕜 E : Type*}

/-- Every vector norm on a finite-dimensional normed space over `[NontriviallyNormedField 𝕜]`
with `[CompleteSpace 𝕜]` is continuous. -/
theorem IsVectorNorm.continuous [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) : Continuous v := by
  change Continuous hv.toSeminorm
  exact hv.toSeminorm.continuous_of_finiteDimensional

/-- Upper norm-comparison bound: `∃ C > 0, ∀ x, v x ≤ C * ‖x‖`. -/
theorem IsVectorNorm.exists_le_mul_norm [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) : ∃ C : ℝ, 0 < C ∧ ∀ x : E, v x ≤ C * ‖x‖ :=
  hv.toSeminorm.bound_of_continuous_normedSpace hv.continuous

/-- Lower norm-comparison bound over `[RCLike 𝕜]`: `∃ c > 0, ∀ x, c * ‖x‖ ≤ v x`. -/
theorem IsVectorNorm.exists_mul_norm_le [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ v x := by
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, mul_zero, hv.zero]
  · obtain ⟨y, hy⟩ := exists_ne (0 : E)
    let x₁ : E := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
    have hx₁ : x₁ ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn ⟨x₁, hx₁⟩ hv.continuous.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      have hx₀_norm : ‖x₀‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx₀_mem
      exact norm_ne_zero_iff.mp (by rw [hx₀_norm]; exact one_ne_zero)
    refine ⟨v x₀, hv.pos_of_ne_zero hx₀_ne, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hv.zero]
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
      have hu_mem : u ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, RCLike.norm_ofReal,
          abs_of_nonneg (inv_nonneg.mpr hnx_pos.le), inv_mul_cancel₀ hnx_pos.ne']
      have hu_le : v x₀ ≤ v u := hx₀_min hu_mem
      rw [hv.smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hnx_pos.le)] at hu_le
      exact (mul_comm (v x₀) ‖x‖).trans_le ((le_inv_mul_iff₀ hnx_pos).mp hu_le)

/-- Equivalence of any vector norm on a finite-dimensional normed space over `[RCLike 𝕜]`
with the ambient norm `‖·‖`. -/
theorem IsVectorNorm.exists_equiv_norm [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {v : E → ℝ} (hv : IsVectorNorm 𝕜 v) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : E, c₁ * ‖x‖ ≤ v x ∧ v x ≤ c₂ * ‖x‖ := by
  obtain ⟨c₁, hc₁, hlow⟩ := hv.exists_mul_norm_le
  obtain ⟨c₂, hc₂, hup⟩ := hv.exists_le_mul_norm
  exact ⟨c₁, c₂, hc₁, hc₂, fun x ↦ ⟨hlow x, hup x⟩⟩

/-- **Finite-dimensional norm equivalence**: any two `𝕜`-vector norms `p` and `q` on a
finite-dimensional normed space `E` over `[RCLike 𝕜]` satisfy `c₁ * p x ≤ q x ≤ c₂ * p x` for
constants `c₁, c₂ > 0`. -/
theorem IsVectorNorm.norm_equiv [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {p q : E → ℝ} (hp : IsVectorNorm 𝕜 p) (hq : IsVectorNorm 𝕜 q) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : E, c₁ * p x ≤ q x ∧ q x ≤ c₂ * p x := by
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := hp.exists_equiv_norm
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := hq.exists_equiv_norm
  refine ⟨b₁ / a₂, b₂ / a₁, div_pos hb₁ ha₂, div_pos hb₂ ha₁, fun x ↦ ⟨?_, ?_⟩⟩
  · calc (b₁ / a₂) * p x ≤ (b₁ / a₂) * (a₂ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ha x).2 (div_nonneg hb₁.le ha₂.le)
      _ = b₁ * ‖x‖ := by field_simp [ha₂.ne']
      _ ≤ q x := (hb x).1
  · calc q x ≤ b₂ * ‖x‖ := (hb x).2
      _ = (b₂ / a₁) * (a₁ * ‖x‖) := by field_simp [ha₁.ne']
      _ ≤ (b₂ / a₁) * p x := mul_le_mul_of_nonneg_left (ha x).1 (div_nonneg hb₂.le ha₁.le)

/-- The ambient norm `‖·‖` on a normed space is a `Matrix.IsVectorNorm`. -/
theorem isVectorNorm_norm (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : IsVectorNorm 𝕜 (fun x : E ↦ ‖x‖) :=
  ⟨norm_nonneg, fun _ ↦ norm_eq_zero, norm_smul, norm_add_le⟩

/-- The `ℓ_q` norm on `n → 𝕜` (`1 ≤ q ≤ ∞`) is a `Matrix.IsVectorNorm`. -/
theorem isVectorNorm_lp (𝕜 : Type*) {n : Type*} [RCLike 𝕜] [Fintype n] (q : ℝ≥0∞)
    [Fact (1 ≤ q)] : IsVectorNorm 𝕜 (fun x : n → 𝕜 ↦ ‖WithLp.toLp q x‖) :=
  ⟨fun _ ↦ norm_nonneg _,
   fun x ↦ by
     rw [norm_eq_zero]
     exact ⟨fun h ↦ funext fun i ↦ congrArg (fun w : PiLp q (fun _ : n ↦ 𝕜) ↦ w i) h,
       fun h ↦ by subst h; rfl⟩,
   fun c x ↦ norm_smul c (WithLp.toLp q x),
   fun x y ↦ norm_add_le (WithLp.toLp q x) (WithLp.toLp q y)⟩

/-- The root-mean-square norm `Matrix.rmsVecNorm` on `n → ℝ` is a `Matrix.IsVectorNorm`. -/
theorem isVectorNorm_rmsVecNorm {n : Type*} [Fintype n] :
    IsVectorNorm ℝ (rmsVecNorm (n := n)) :=
  ⟨rmsVecNorm_nonneg, fun _ ↦ rmsVecNorm_eq_zero_iff,
   fun c x ↦ by simpa only [Real.norm_eq_abs] using rmsVecNorm_smul c x,
   rmsVecNorm_add_le⟩

section FrobeniusVectorNorm
open scoped Matrix.Norms.Frobenius

/-- The Frobenius norm on `Matrix m n 𝕜` is a `Matrix.IsVectorNorm`. -/
theorem isVectorNorm_frobenius (𝕜 : Type*) {m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] :
    IsVectorNorm 𝕜 (fun A : Matrix m n 𝕜 ↦ ‖A‖) :=
  ⟨norm_nonneg, fun _ ↦ norm_eq_zero, norm_smul, norm_add_le⟩

end FrobeniusVectorNorm

end VectorNormEquivalence

/-! ### 2. Induced, Subordinate, Compatible, and Submultiplicative Matrix Norms -/

section InducedAndSubordinateDefs

variable {𝕜 m n : Type*}

/-- Induced operator norm of a matrix `A : Matrix m n 𝕜` from input gauge `v_in : (n → 𝕜) → ℝ`
to output gauge `v_out : (m → 𝕜) → ℝ`: `sup {v_out (A *ᵥ x) | v_in x ≤ 1}`. -/
@[expose] noncomputable def inducedVecOpNorm (v_in : (n → 𝕜) → ℝ) (v_out : (m → 𝕜) → ℝ)
    [Fintype n] [NonUnitalNonAssocSemiring 𝕜] (A : Matrix m n 𝕜) : ℝ :=
  sSup {t : ℝ | ∃ x : n → 𝕜, v_in x ≤ 1 ∧ t = v_out (A *ᵥ x)}

/-- Definitional expansion of `Matrix.inducedVecOpNorm`. -/
theorem inducedVecOpNorm_def (v_in : (n → 𝕜) → ℝ) (v_out : (m → 𝕜) → ℝ)
    [Fintype n] [NonUnitalNonAssocSemiring 𝕜] (A : Matrix m n 𝕜) :
    inducedVecOpNorm v_in v_out A =
      sSup {t : ℝ | ∃ x : n → 𝕜, v_in x ≤ 1 ∧ t = v_out (A *ᵥ x)} := rfl

/-- Over `ℝ`, `Matrix.inducedVecOpNorm` coincides with `Matrix.inducedMatOpNorm`. -/
theorem inducedVecOpNorm_real_eq_inducedMatOpNorm [Fintype n]
    (p : (n → ℝ) → ℝ) (q : (m → ℝ) → ℝ) (A : Matrix m n ℝ) :
    inducedVecOpNorm p q A = inducedMatOpNorm p q A := by
  rw [inducedVecOpNorm_def, inducedMatOpNorm_def]

variable (𝕜) [Fintype n] [NormedField 𝕜]

/-- A matrix norm `N : Matrix n n 𝕜 → ℝ` is **submultiplicative** if it is a vector norm on
`Matrix n n 𝕜` and satisfies `N (A * B) ≤ N A * N B` for all square matrices `A, B`. -/
def IsSubmultiplicativeMatrixNorm (N : Matrix n n 𝕜 → ℝ) : Prop :=
  IsVectorNorm 𝕜 N ∧ ∀ A B : Matrix n n 𝕜, N (A * B) ≤ N A * N B

/-- Definitional unfolding of `Matrix.IsSubmultiplicativeMatrixNorm`. -/
theorem isSubmultiplicativeMatrixNorm_def (N : Matrix n n 𝕜 → ℝ) :
    IsSubmultiplicativeMatrixNorm 𝕜 N ↔
      IsVectorNorm 𝕜 N ∧ ∀ A B : Matrix n n 𝕜, N (A * B) ≤ N A * N B := Iff.rfl

/-- Simplification characterization of `Matrix.IsSubmultiplicativeMatrixNorm`. -/
@[simp]
theorem isSubmultiplicativeMatrixNorm_iff {N : Matrix n n 𝕜 → ℝ} :
    IsSubmultiplicativeMatrixNorm 𝕜 N ↔
      IsVectorNorm 𝕜 N ∧ ∀ A B : Matrix n n 𝕜, N (A * B) ≤ N A * N B := Iff.rfl

/-- A matrix norm `N` is **compatible** with vector norms `v_in` and `v_out` if all three are
vector norms and `v_out (A *ᵥ x) ≤ N A * v_in x` for all `A, x`. -/
def IsCompatibleMatrixNorm (v_in : (n → 𝕜) → ℝ) (v_out : (m → 𝕜) → ℝ)
    (N : Matrix m n 𝕜 → ℝ) : Prop :=
  IsVectorNorm 𝕜 v_in ∧ IsVectorNorm 𝕜 v_out ∧ IsVectorNorm 𝕜 N ∧
    ∀ (A : Matrix m n 𝕜) (x : n → 𝕜), v_out (A *ᵥ x) ≤ N A * v_in x

/-- Definitional unfolding of `Matrix.IsCompatibleMatrixNorm`. -/
theorem isCompatibleMatrixNorm_def (v_in : (n → 𝕜) → ℝ) (v_out : (m → 𝕜) → ℝ)
    (N : Matrix m n 𝕜 → ℝ) :
    IsCompatibleMatrixNorm 𝕜 v_in v_out N ↔
      IsVectorNorm 𝕜 v_in ∧ IsVectorNorm 𝕜 v_out ∧ IsVectorNorm 𝕜 N ∧
        ∀ (A : Matrix m n 𝕜) (x : n → 𝕜), v_out (A *ᵥ x) ≤ N A * v_in x := Iff.rfl

/-- Simplification characterization of `Matrix.IsCompatibleMatrixNorm`. -/
@[simp]
theorem isCompatibleMatrixNorm_iff {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    {N : Matrix m n 𝕜 → ℝ} :
    IsCompatibleMatrixNorm 𝕜 v_in v_out N ↔
      IsVectorNorm 𝕜 v_in ∧ IsVectorNorm 𝕜 v_out ∧ IsVectorNorm 𝕜 N ∧
        ∀ (A : Matrix m n 𝕜) (x : n → 𝕜), v_out (A *ᵥ x) ≤ N A * v_in x := Iff.rfl

/-- A matrix function `N : Matrix m n 𝕜 → ℝ` is **induced** by vector norms `v_in` and `v_out`
if both are vector norms and `N A = inducedVecOpNorm v_in v_out A` for all `A`. -/
def IsInducedMatrixNorm (v_in : (n → 𝕜) → ℝ) (v_out : (m → 𝕜) → ℝ)
    (N : Matrix m n 𝕜 → ℝ) : Prop :=
  IsVectorNorm 𝕜 v_in ∧ IsVectorNorm 𝕜 v_out ∧
    ∀ A : Matrix m n 𝕜, N A = inducedVecOpNorm v_in v_out A

/-- Definitional unfolding of `Matrix.IsInducedMatrixNorm`. -/
theorem isInducedMatrixNorm_def (v_in : (n → 𝕜) → ℝ) (v_out : (m → 𝕜) → ℝ)
    (N : Matrix m n 𝕜 → ℝ) :
    IsInducedMatrixNorm 𝕜 v_in v_out N ↔
      IsVectorNorm 𝕜 v_in ∧ IsVectorNorm 𝕜 v_out ∧
        ∀ A : Matrix m n 𝕜, N A = inducedVecOpNorm v_in v_out A := Iff.rfl

/-- Simplification characterization of `Matrix.IsInducedMatrixNorm`. -/
@[simp]
theorem isInducedMatrixNorm_iff {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    {N : Matrix m n 𝕜 → ℝ} :
    IsInducedMatrixNorm 𝕜 v_in v_out N ↔
      IsVectorNorm 𝕜 v_in ∧ IsVectorNorm 𝕜 v_out ∧
        ∀ A : Matrix m n 𝕜, N A = inducedVecOpNorm v_in v_out A := Iff.rfl

/-- A square matrix norm `N : Matrix n n 𝕜 → ℝ` is **subordinate** to a vector norm `v` on
`n → 𝕜` if `N` is induced by `(v, v)`. -/
def IsSubordinateMatrixNorm (v : (n → 𝕜) → ℝ) (N : Matrix n n 𝕜 → ℝ) : Prop :=
  IsInducedMatrixNorm 𝕜 v v N

/-- Definitional unfolding of `Matrix.IsSubordinateMatrixNorm`. -/
theorem isSubordinateMatrixNorm_def (v : (n → 𝕜) → ℝ) (N : Matrix n n 𝕜 → ℝ) :
    IsSubordinateMatrixNorm 𝕜 v N ↔ IsInducedMatrixNorm 𝕜 v v N := Iff.rfl

/-- Simplification characterization of `Matrix.IsSubordinateMatrixNorm`. -/
@[simp]
theorem isSubordinateMatrixNorm_iff {v : (n → 𝕜) → ℝ} {N : Matrix n n 𝕜 → ℝ} :
    IsSubordinateMatrixNorm 𝕜 v N ↔ IsInducedMatrixNorm 𝕜 v v N := Iff.rfl

variable {𝕜}

theorem IsSubmultiplicativeMatrixNorm.isVectorNorm {N : Matrix n n 𝕜 → ℝ}
    (hN : IsSubmultiplicativeMatrixNorm 𝕜 N) : IsVectorNorm 𝕜 N := hN.1

theorem IsSubmultiplicativeMatrixNorm.mul_le {N : Matrix n n 𝕜 → ℝ}
    (hN : IsSubmultiplicativeMatrixNorm 𝕜 N) (A B : Matrix n n 𝕜) :
    N (A * B) ≤ N A * N B := hN.2 A B

theorem IsSubmultiplicativeMatrixNorm.pow_le_of_pos [DecidableEq n] {N : Matrix n n 𝕜 → ℝ}
    (hN : IsSubmultiplicativeMatrixNorm 𝕜 N) (A : Matrix n n 𝕜) :
    ∀ {k : ℕ}, 0 < k → N (A ^ k) ≤ N A ^ k
  | 0, hk => absurd hk (lt_irrefl 0)
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ, pow_succ]
    exact (hN.mul_le (A ^ (k + 1)) A).trans
      (mul_le_mul_of_nonneg_right (hN.pow_le_of_pos A (Nat.succ_pos k)) (hN.isVectorNorm.nonneg A))

theorem IsCompatibleMatrixNorm.isVectorNorm_in {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    {N : Matrix m n 𝕜 → ℝ} (h : IsCompatibleMatrixNorm 𝕜 v_in v_out N) :
    IsVectorNorm 𝕜 v_in := h.1

theorem IsCompatibleMatrixNorm.isVectorNorm_out {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    {N : Matrix m n 𝕜 → ℝ} (h : IsCompatibleMatrixNorm 𝕜 v_in v_out N) :
    IsVectorNorm 𝕜 v_out := h.2.1

theorem IsCompatibleMatrixNorm.isVectorNorm_mat {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    {N : Matrix m n 𝕜 → ℝ} (h : IsCompatibleMatrixNorm 𝕜 v_in v_out N) :
    IsVectorNorm 𝕜 N := h.2.2.1

theorem IsCompatibleMatrixNorm.mulVec_le {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    {N : Matrix m n 𝕜 → ℝ} (h : IsCompatibleMatrixNorm 𝕜 v_in v_out N)
    (A : Matrix m n 𝕜) (x : n → 𝕜) : v_out (A *ᵥ x) ≤ N A * v_in x := h.2.2.2 A x

theorem IsInducedMatrixNorm.isVectorNorm_in {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    {N : Matrix m n 𝕜 → ℝ} (h : IsInducedMatrixNorm 𝕜 v_in v_out N) :
    IsVectorNorm 𝕜 v_in := h.1

theorem IsInducedMatrixNorm.isVectorNorm_out {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    {N : Matrix m n 𝕜 → ℝ} (h : IsInducedMatrixNorm 𝕜 v_in v_out N) :
    IsVectorNorm 𝕜 v_out := h.2.1

theorem IsInducedMatrixNorm.eq_inducedVecOpNorm {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    {N : Matrix m n 𝕜 → ℝ} (h : IsInducedMatrixNorm 𝕜 v_in v_out N) (A : Matrix m n 𝕜) :
    N A = inducedVecOpNorm v_in v_out A := h.2.2 A

theorem IsSubordinateMatrixNorm.isInducedMatrixNorm {v : (n → 𝕜) → ℝ} {N : Matrix n n 𝕜 → ℝ}
    (h : IsSubordinateMatrixNorm 𝕜 v N) : IsInducedMatrixNorm 𝕜 v v N := h

theorem IsSubordinateMatrixNorm.isVectorNorm {v : (n → 𝕜) → ℝ} {N : Matrix n n 𝕜 → ℝ}
    (h : IsSubordinateMatrixNorm 𝕜 v N) : IsVectorNorm 𝕜 v := h.1

theorem IsSubordinateMatrixNorm.eq_inducedVecOpNorm {v : (n → 𝕜) → ℝ} {N : Matrix n n 𝕜 → ℝ}
    (h : IsSubordinateMatrixNorm 𝕜 v N) (A : Matrix n n 𝕜) :
    N A = inducedVecOpNorm v v A := h.2.2 A

end InducedAndSubordinateDefs

section InducedVecOpNormTheory

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype n]

private def vecNormPiLp (v : (n → 𝕜) → ℝ) (x : PiLp 2 (fun _ : n ↦ 𝕜)) : ℝ := v x.ofLp

omit [Fintype n] in
private lemma isVectorNorm_vecNormPiLp {v : (n → 𝕜) → ℝ} (hv : IsVectorNorm 𝕜 v) :
    IsVectorNorm 𝕜 (vecNormPiLp v) :=
  ⟨fun x ↦ hv.nonneg x.ofLp,
   fun x ↦ by
     change v x.ofLp = 0 ↔ x = 0
     rw [hv.eq_zero_iff]
     exact ⟨fun h ↦ PiLp.ext (congrFun h), fun h ↦ by subst h; rfl⟩,
   fun c x ↦ hv.smul c x.ofLp,
   fun x y ↦ hv.add_le x.ofLp y.ofLp⟩

private noncomputable def mulVecPiLpLM (A : Matrix m n 𝕜) :
    PiLp 2 (fun _ : n ↦ 𝕜) →ₗ[𝕜] PiLp 2 (fun _ : m ↦ 𝕜) where
  toFun x := WithLp.toLp 2 (A *ᵥ x.ofLp)
  map_add' x y := by ext i; simp [mulVec_add]
  map_smul' c x := by ext i; simp [mulVec_smul]

/-- The induced operator supremum over the closed `v_in`-unit ball is always attained over
`[RCLike 𝕜]`. -/
theorem isGreatest_inducedVecOpNorm [Finite m] {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) (A : Matrix m n 𝕜) :
    ∃ C : ℝ, IsGreatest {t : ℝ | ∃ x : n → 𝕜, v_in x ≤ 1 ∧ t = v_out (A *ᵥ x)} C ∧
      inducedVecOpNorm v_in v_out A = C := by
  let _ : Fintype m := Fintype.ofFinite m
  let p_in := isVectorNorm_vecNormPiLp hv_in
  let p_out := isVectorNorm_vecNormPiLp hv_out
  obtain ⟨c₁, hc₁, hlow⟩ := p_in.exists_mul_norm_le
  let B : Set (PiLp 2 (fun _ : n ↦ 𝕜)) := {x | vecNormPiLp v_in x ≤ 1}
  have hB_sub : B ⊆ Metric.closedBall (0 : PiLp 2 (fun _ : n ↦ 𝕜)) c₁⁻¹ := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, inv_eq_one_div, le_div_iff₀ hc₁, mul_comm]
    exact (hlow x).trans hx
  have hB_compact : IsCompact B :=
    (isCompact_closedBall (0 : PiLp 2 (fun _ : n ↦ 𝕜)) c₁⁻¹).of_isClosed_subset
      (isClosed_le p_in.continuous continuous_const) hB_sub
  let f : PiLp 2 (fun _ : n ↦ 𝕜) → ℝ := fun x ↦ vecNormPiLp v_out (mulVecPiLpLM A x)
  have hf_cont : Continuous f :=
    p_out.continuous.comp (mulVecPiLpLM A).continuous_of_finiteDimensional
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    hB_compact.exists_isMaxOn ⟨0, by simp [B, vecNormPiLp, hv_in.zero]⟩ hf_cont.continuousOn
  have hmax : IsGreatest {t : ℝ | ∃ x : n → 𝕜, v_in x ≤ 1 ∧ t = v_out (A *ᵥ x)} (f x₀) :=
    ⟨⟨x₀.ofLp, hx₀_mem, rfl⟩, fun _ ⟨x, hx, ht⟩ ↦ ht ▸ hx₀_max (a := WithLp.toLp 2 x) hx⟩
  exact ⟨f x₀, hmax, inducedVecOpNorm_def v_in v_out A ▸ hmax.csSup_eq⟩

/-- For any vector norms `v_in`, `v_out` over `[RCLike 𝕜]`, the unit-ball image
`{v_out (A *ᵥ x) | v_in x ≤ 1}` is bounded above. -/
theorem bddAbove_inducedVecOpNorm [Finite m] {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) (A : Matrix m n 𝕜) :
    BddAbove {t : ℝ | ∃ x : n → 𝕜, v_in x ≤ 1 ∧ t = v_out (A *ᵥ x)} :=
  (isGreatest_inducedVecOpNorm hv_in hv_out A).choose_spec.1.bddAbove

/-- Nonnegativity of `Matrix.inducedVecOpNorm`. -/
theorem inducedVecOpNorm_nonneg [Finite m] {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) (A : Matrix m n 𝕜) :
    0 ≤ inducedVecOpNorm v_in v_out A :=
  inducedVecOpNorm_def v_in v_out A ▸ (hv_out.nonneg 0).trans (le_csSup
    (bddAbove_inducedVecOpNorm hv_in hv_out A) ⟨0, by simp [hv_in.zero], by simp [hv_out.zero]⟩)

/-- Vector-action bound `v_out (A *ᵥ x) ≤ inducedVecOpNorm v_in v_out A * v_in x`. -/
theorem apply_le_inducedVecOpNorm_mul [Finite m] {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) (A : Matrix m n 𝕜)
    (x : n → 𝕜) :
    v_out (A *ᵥ x) ≤ inducedVecOpNorm v_in v_out A * v_in x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hv_in.zero, hv_out.zero]
  · have hpos : 0 < v_in x := hv_in.pos_of_ne_zero hx
    let c : 𝕜 := ((v_in x)⁻¹ : ℝ)
    let u : n → 𝕜 := c • x
    have hc_norm : ‖c‖ = (v_in x)⁻¹ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hu : v_in u ≤ 1 := by
      rw [hv_in.smul, hc_norm, inv_mul_cancel₀ hpos.ne']
    have hmem : v_out (A *ᵥ u) ≤ inducedVecOpNorm v_in v_out A :=
      inducedVecOpNorm_def v_in v_out A ▸
        le_csSup (bddAbove_inducedVecOpNorm hv_in hv_out A) ⟨u, hu, rfl⟩
    rw [show u = c • x from rfl, mulVec_smul, hv_out.smul, hc_norm] at hmem
    exact ((inv_mul_le_iff₀ hpos).mp hmem).trans_eq (mul_comm _ _)

/-- Universal upper bound for `Matrix.inducedVecOpNorm`. -/
theorem inducedVecOpNorm_le_of_forall {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (A : Matrix m n 𝕜) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : n → 𝕜, v_out (A *ᵥ x) ≤ C * v_in x) :
    inducedVecOpNorm v_in v_out A ≤ C := by
  rw [inducedVecOpNorm_def]
  refine csSup_le ⟨v_out (A *ᵥ 0), 0, by simp [hv_in.zero], rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hbound x).trans (mul_le_of_le_one_right hC hx)

/-- Universal characterization of `inducedVecOpNorm v_in v_out A ≤ C`. -/
theorem inducedVecOpNorm_le_iff [Finite m] {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) (A : Matrix m n 𝕜)
    {C : ℝ} (hC : 0 ≤ C) :
    inducedVecOpNorm v_in v_out A ≤ C ↔ ∀ x : n → 𝕜, v_out (A *ᵥ x) ≤ C * v_in x :=
  ⟨fun h x ↦ (apply_le_inducedVecOpNorm_mul hv_in hv_out A x).trans
    (mul_le_mul_of_nonneg_right h (hv_in.nonneg x)),
   inducedVecOpNorm_le_of_forall hv_in A hC⟩

@[simp]
theorem inducedVecOpNorm_zero {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) :
    inducedVecOpNorm v_in v_out (0 : Matrix m n 𝕜) = 0 := by
  refine le_antisymm ?_ ?_
  · exact inducedVecOpNorm_le_of_forall hv_in 0 le_rfl fun x ↦ by simp [zero_mulVec, hv_out.zero]
  · rw [inducedVecOpNorm_def]
    exact (hv_out.nonneg 0).trans (le_csSup
      ⟨0, fun _ ⟨_, _, ht⟩ ↦ by simp [ht, zero_mulVec, hv_out.zero]⟩
      ⟨0, by simp [hv_in.zero], by simp [hv_out.zero]⟩)

@[simp]
theorem inducedVecOpNorm_eq_zero_iff [Finite m] {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) (A : Matrix m n 𝕜) :
    inducedVecOpNorm v_in v_out A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_,
    fun h ↦ by subst h; exact inducedVecOpNorm_zero hv_in hv_out⟩
  classical
  have hle := apply_le_inducedVecOpNorm_mul hv_in hv_out A (Pi.single j (1 : 𝕜))
  rw [h, zero_mul] at hle
  have hAe : A *ᵥ Pi.single j (1 : 𝕜) = 0 :=
    hv_out.eq_zero_of_apply_eq_zero (le_antisymm hle (hv_out.nonneg _))
  simpa [mulVec_single] using congrFun hAe i

theorem inducedVecOpNorm_smul [Finite m] {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) (c : 𝕜)
    (A : Matrix m n 𝕜) :
    inducedVecOpNorm v_in v_out (c • A) = ‖c‖ * inducedVecOpNorm v_in v_out A := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [inducedVecOpNorm_zero hv_in hv_out]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm ?_ ?_
    · refine inducedVecOpNorm_le_of_forall hv_in (c • A)
        (mul_nonneg hc_pos.le (inducedVecOpNorm_nonneg hv_in hv_out A)) fun x ↦ ?_
      rw [smul_mulVec, hv_out.smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (apply_le_inducedVecOpNorm_mul hv_in hv_out A x) hc_pos.le
    · rw [← le_inv_mul_iff₀ hc_pos]
      refine inducedVecOpNorm_le_of_forall hv_in A
        (mul_nonneg (inv_nonneg.mpr hc_pos.le)
          (inducedVecOpNorm_nonneg hv_in hv_out (c • A))) fun x ↦ ?_
      have hsc := apply_le_inducedVecOpNorm_mul hv_in hv_out (c • A) x
      rw [smul_mulVec, hv_out.smul] at hsc
      exact ((le_inv_mul_iff₀ hc_pos).mpr hsc).trans_eq (mul_assoc _ _ _).symm

theorem inducedVecOpNorm_add_le [Finite m] {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) (A B : Matrix m n 𝕜) :
    inducedVecOpNorm v_in v_out (A + B) ≤
      inducedVecOpNorm v_in v_out A + inducedVecOpNorm v_in v_out B := by
  refine inducedVecOpNorm_le_of_forall hv_in (A + B)
    (add_nonneg (inducedVecOpNorm_nonneg hv_in hv_out A)
      (inducedVecOpNorm_nonneg hv_in hv_out B)) fun x ↦ ?_
  calc v_out ((A + B) *ᵥ x) = v_out (A *ᵥ x + B *ᵥ x) := by rw [add_mulVec]
    _ ≤ v_out (A *ᵥ x) + v_out (B *ᵥ x) := hv_out.add_le _ _
    _ ≤ inducedVecOpNorm v_in v_out A * v_in x + inducedVecOpNorm v_in v_out B * v_in x :=
        add_le_add (apply_le_inducedVecOpNorm_mul hv_in hv_out A x)
          (apply_le_inducedVecOpNorm_mul hv_in hv_out B x)
    _ = (inducedVecOpNorm v_in v_out A + inducedVecOpNorm v_in v_out B) * v_in x := by ring

omit [Fintype n] in
theorem inducedVecOpNorm_mul_le [Fintype l] [Fintype m] [Finite n] {v₁ : (l → 𝕜) → ℝ}
    {v₂ : (m → 𝕜) → ℝ} {v₃ : (n → 𝕜) → ℝ} (hv₁ : IsVectorNorm 𝕜 v₁) (hv₂ : IsVectorNorm 𝕜 v₂)
    (hv₃ : IsVectorNorm 𝕜 v₃) (A : Matrix n m 𝕜) (B : Matrix m l 𝕜) :
    inducedVecOpNorm v₁ v₃ (A * B) ≤
      inducedVecOpNorm v₂ v₃ A * inducedVecOpNorm v₁ v₂ B := by
  refine inducedVecOpNorm_le_of_forall hv₁ (A * B)
    (mul_nonneg (inducedVecOpNorm_nonneg hv₂ hv₃ A)
      (inducedVecOpNorm_nonneg hv₁ hv₂ B)) fun x ↦ ?_
  calc v₃ ((A * B) *ᵥ x) = v₃ (A *ᵥ (B *ᵥ x)) := by rw [mulVec_mulVec]
    _ ≤ inducedVecOpNorm v₂ v₃ A * v₂ (B *ᵥ x) := apply_le_inducedVecOpNorm_mul hv₂ hv₃ A _
    _ ≤ inducedVecOpNorm v₂ v₃ A * (inducedVecOpNorm v₁ v₂ B * v₁ x) :=
        mul_le_mul_of_nonneg_left (apply_le_inducedVecOpNorm_mul hv₁ hv₂ B x)
          (inducedVecOpNorm_nonneg hv₂ hv₃ A)
    _ = (inducedVecOpNorm v₂ v₃ A * inducedVecOpNorm v₁ v₂ B) * v₁ x := by ring

theorem inducedVecOpNorm_one_le [DecidableEq n] {v : (n → 𝕜) → ℝ} (hv : IsVectorNorm 𝕜 v) :
    inducedVecOpNorm v v (1 : Matrix n n 𝕜) ≤ 1 :=
  inducedVecOpNorm_le_of_forall hv 1 zero_le_one fun x ↦ by simp [one_mulVec]

theorem inducedVecOpNorm_one [DecidableEq n] [Nonempty n] {v : (n → 𝕜) → ℝ}
    (hv : IsVectorNorm 𝕜 v) :
    inducedVecOpNorm v v (1 : Matrix n n 𝕜) = 1 := by
  refine le_antisymm (inducedVecOpNorm_one_le hv) ?_
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e : n → 𝕜 := Pi.single i₀ (1 : 𝕜)
  have he_ne : e ≠ 0 := fun h ↦ by simpa [e] using congrFun h i₀
  have hmul := apply_le_inducedVecOpNorm_mul hv hv (1 : Matrix n n 𝕜) e
  rw [one_mulVec] at hmul
  exact (le_mul_iff_one_le_left (hv.pos_of_ne_zero he_ne)).mp hmul

theorem inducedVecOpNorm_pow_le [DecidableEq n] {v : (n → 𝕜) → ℝ} (hv : IsVectorNorm 𝕜 v)
    (A : Matrix n n 𝕜) (k : ℕ) :
    inducedVecOpNorm v v (A ^ k) ≤ inducedVecOpNorm v v A ^ k := by
  induction k with
  | zero => simpa using inducedVecOpNorm_one_le hv
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (inducedVecOpNorm_mul_le hv hv hv (A ^ k) A).trans
      (mul_le_mul_of_nonneg_right ih (inducedVecOpNorm_nonneg hv hv A))

theorem isVectorNorm_inducedVecOpNorm [Finite m] {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) :
    IsVectorNorm 𝕜 (inducedVecOpNorm v_in v_out) :=
  ⟨inducedVecOpNorm_nonneg hv_in hv_out, inducedVecOpNorm_eq_zero_iff hv_in hv_out,
   inducedVecOpNorm_smul hv_in hv_out, inducedVecOpNorm_add_le hv_in hv_out⟩

theorem isInducedMatrixNorm_inducedVecOpNorm {v_in : (n → 𝕜) → ℝ} {v_out : (m → 𝕜) → ℝ}
    (hv_in : IsVectorNorm 𝕜 v_in) (hv_out : IsVectorNorm 𝕜 v_out) :
    IsInducedMatrixNorm 𝕜 v_in v_out (inducedVecOpNorm v_in v_out) :=
  ⟨hv_in, hv_out, fun _ ↦ rfl⟩

theorem isSubordinateMatrixNorm_inducedVecOpNorm {v : (n → 𝕜) → ℝ} (hv : IsVectorNorm 𝕜 v) :
    IsSubordinateMatrixNorm 𝕜 v (inducedVecOpNorm v v) :=
  isInducedMatrixNorm_inducedVecOpNorm hv hv

theorem IsInducedMatrixNorm.isVectorNorm_mat [Finite m] {v_in : (n → 𝕜) → ℝ}
    {v_out : (m → 𝕜) → ℝ} {N : Matrix m n 𝕜 → ℝ}
    (hN : IsInducedMatrixNorm 𝕜 v_in v_out N) : IsVectorNorm 𝕜 N := by
  rw [show N = inducedVecOpNorm v_in v_out from funext hN.eq_inducedVecOpNorm]
  exact isVectorNorm_inducedVecOpNorm hN.isVectorNorm_in hN.isVectorNorm_out

theorem IsInducedMatrixNorm.isCompatibleMatrixNorm [Finite m] {v_in : (n → 𝕜) → ℝ}
    {v_out : (m → 𝕜) → ℝ} {N : Matrix m n 𝕜 → ℝ}
    (hN : IsInducedMatrixNorm 𝕜 v_in v_out N) : IsCompatibleMatrixNorm 𝕜 v_in v_out N :=
  ⟨hN.isVectorNorm_in, hN.isVectorNorm_out, hN.isVectorNorm_mat, fun A x ↦ by
    rw [hN.eq_inducedVecOpNorm A]
    exact apply_le_inducedVecOpNorm_mul hN.isVectorNorm_in hN.isVectorNorm_out A x⟩

theorem IsSubordinateMatrixNorm.isCompatibleMatrixNorm {v : (n → 𝕜) → ℝ}
    {N : Matrix n n 𝕜 → ℝ} (hN : IsSubordinateMatrixNorm 𝕜 v N) :
    IsCompatibleMatrixNorm 𝕜 v v N :=
  IsInducedMatrixNorm.isCompatibleMatrixNorm hN

theorem IsSubordinateMatrixNorm.isSubmultiplicativeMatrixNorm
    {v : (n → 𝕜) → ℝ} {N : Matrix n n 𝕜 → ℝ} (hN : IsSubordinateMatrixNorm 𝕜 v N) :
    IsSubmultiplicativeMatrixNorm 𝕜 N :=
  ⟨hN.isInducedMatrixNorm.isVectorNorm_mat, fun A B ↦ by
    rw [hN.eq_inducedVecOpNorm (A * B), hN.eq_inducedVecOpNorm A, hN.eq_inducedVecOpNorm B]
    exact inducedVecOpNorm_mul_le hN.isVectorNorm hN.isVectorNorm hN.isVectorNorm A B⟩

theorem IsSubordinateMatrixNorm.mulVec_le {v : (n → 𝕜) → ℝ} {N : Matrix n n 𝕜 → ℝ}
    (hN : IsSubordinateMatrixNorm 𝕜 v N) (A : Matrix n n 𝕜) (x : n → 𝕜) :
    v (A *ᵥ x) ≤ N A * v x :=
  hN.isCompatibleMatrixNorm.mulVec_le A x

theorem IsSubordinateMatrixNorm.one_le_one [DecidableEq n] {v : (n → 𝕜) → ℝ}
    {N : Matrix n n 𝕜 → ℝ} (hN : IsSubordinateMatrixNorm 𝕜 v N) :
    N (1 : Matrix n n 𝕜) ≤ 1 := by
  rw [hN.eq_inducedVecOpNorm 1]
  exact inducedVecOpNorm_one_le hN.isVectorNorm

theorem IsSubordinateMatrixNorm.one_eq_one [DecidableEq n] [Nonempty n] {v : (n → 𝕜) → ℝ}
    {N : Matrix n n 𝕜 → ℝ} (hN : IsSubordinateMatrixNorm 𝕜 v N) :
    N (1 : Matrix n n 𝕜) = 1 := by
  rw [hN.eq_inducedVecOpNorm 1]
  exact inducedVecOpNorm_one hN.isVectorNorm

theorem IsSubordinateMatrixNorm.pow_le [DecidableEq n] {v : (n → 𝕜) → ℝ}
    {N : Matrix n n 𝕜 → ℝ} (hN : IsSubordinateMatrixNorm 𝕜 v N) (A : Matrix n n 𝕜) (k : ℕ) :
    N (A ^ k) ≤ N A ^ k := by
  rw [hN.eq_inducedVecOpNorm (A ^ k), hN.eq_inducedVecOpNorm A]
  exact inducedVecOpNorm_pow_le hN.isVectorNorm A k

end InducedVecOpNormTheory

/-! ### 3. Spectral Radius Domination, Householder Approximation, and Gelfand's Formula -/

section SpectralPrivateHelpers

private lemma isVectorNorm_lpOpNorm {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] : IsVectorNorm 𝕜 (fun A : Matrix n n 𝕜 ↦ lpOpNorm q A) :=
  ⟨lpOpNorm_nonneg q, lpOpNorm_eq_zero_iff q, lpOpNorm_smul q, lpOpNorm_add_le q⟩

private lemma matrix_norm_equiv {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    {p q : Matrix n n 𝕜 → ℝ} (hp : IsVectorNorm 𝕜 p) (hq : IsVectorNorm 𝕜 q) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ A : Matrix n n 𝕜, c₁ * p A ≤ q A ∧ q A ≤ c₂ * p A := by
  let _ : Fintype n := Fintype.ofFinite n
  open scoped Matrix.Norms.Frobenius in exact hp.norm_equiv hq

private lemma map_ofReal_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) : (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases hij : i = j <;> simp [hij]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    simp [Matrix.mul_apply]

private lemma pow_mulVec_eq_smul {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} {v : n → 𝕜} {μ : 𝕜} (hv : A *ᵥ v = μ • v) (k : ℕ) :
    (A ^ k) *ᵥ v = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hv, smul_smul, pow_succ', mul_comm]

private lemma conj_pow_eq {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ}
    (hS : IsUnit S) (T : Matrix n n ℂ) (k : ℕ) :
    T ^ k = S⁻¹ * (S * T * S⁻¹) ^ k * S := by
  have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  have hconj : (S * T * S⁻¹) ^ k = S * T ^ k * S⁻¹ := by
    induction k with
    | zero => simp [mul_nonsing_inv S hdet]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S⁻¹ S, nonsing_inv_mul S hdet, Matrix.one_mul]
  rw [hconj]
  calc T ^ k = (S⁻¹ * S) * T ^ k * (S⁻¹ * S) := by
        rw [nonsing_inv_mul S hdet, Matrix.one_mul, Matrix.mul_one]
    _ = S⁻¹ * (S * T ^ k * S⁻¹) * S := by simp only [Matrix.mul_assoc]

private lemma tendsto_const_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ c ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
  have ht := (Real.continuousAt_const_rpow hc.ne').tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  simpa only [Function.comp_def, Real.rpow_zero] using ht

private lemma tendsto_pow_one_div_of_equiv {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {p q : Matrix n n 𝕜 → ℝ} (hp : IsVectorNorm 𝕜 p) (hq : IsVectorNorm 𝕜 q)
    (T : Matrix n n 𝕜) {r : ℝ}
    (htp : Tendsto (fun k : ℕ ↦ p (T ^ k) ^ (1 / (k : ℝ))) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ ↦ q (T ^ k) ^ (1 / (k : ℝ))) atTop (𝓝 r) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, heq⟩ := matrix_norm_equiv hp hq
  have hl : Tendsto (fun k : ℕ ↦ c₁ ^ (1 / (k : ℝ)) * p (T ^ k) ^ (1 / (k : ℝ))) atTop (𝓝 r) := by
    simpa only [one_mul] using (tendsto_const_rpow_one_div hc₁).mul htp
  have hu : Tendsto (fun k : ℕ ↦ c₂ ^ (1 / (k : ℝ)) * p (T ^ k) ^ (1 / (k : ℝ))) atTop (𝓝 r) := by
    simpa only [one_mul] using (tendsto_const_rpow_one_div hc₂).mul htp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · refine (eventually_ge_atTop 1).mono fun k _ ↦ ?_
    have hpow := Real.rpow_le_rpow (mul_nonneg hc₁.le (hp.nonneg _)) (heq (T ^ k)).1
      (by positivity : 0 ≤ 1 / (k : ℝ))
    rwa [← Real.mul_rpow hc₁.le (hp.nonneg _)]
  · refine (eventually_ge_atTop 1).mono fun k _ ↦ ?_
    have hpow := Real.rpow_le_rpow (hq.nonneg _) (heq (T ^ k)).2 (by positivity : 0 ≤ 1 / (k : ℝ))
    rwa [← Real.mul_rpow hc₂.le (hp.nonneg _)]

end SpectralPrivateHelpers

section SpectralAndGelfand

/-- Every submultiplicative complex matrix norm bounds every eigenvalue and the spectral radius:
`spectralRadius ℂ T ≤ ENNReal.ofReal (N T)`. -/
theorem IsSubmultiplicativeMatrixNorm.spectralRadius_le {n : Type*} [Fintype n]
    {N : Matrix n n ℂ → ℝ} (hN : IsSubmultiplicativeMatrixNorm ℂ N) (T : Matrix n n ℂ) :
    spectralRadius ℂ T ≤ ENNReal.ofReal (N T) := by
  let _ := Classical.decEq n
  rcases isEmpty_or_nonempty n with _ | _
  · simp [spectralRadius_of_subsingleton]
  · rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨v, hv_ne, hTv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
    let V : Matrix n n ℂ := Matrix.of fun i j ↦ if j = j₀ then v i else 0
    have hV_ne : V ≠ 0 := fun h ↦ by
      have h0 : V j₀ j₀ = 0 := congrFun (congrFun h j₀) j₀
      simp only [V, of_apply, ↓reduceIte] at h0
      exact hj₀ h0
    have hTV : T * V = μ • V := by
      ext i j
      by_cases hj : j = j₀
      · subst hj
        simpa [V, Matrix.mul_apply, mulVec, dotProduct] using congrFun hTv i
      · simp [V, Matrix.mul_apply, hj]
    have hle : ‖μ‖ * N V ≤ N T * N V := by
      calc ‖μ‖ * N V = N (μ • V) := (hN.isVectorNorm.smul μ V).symm
        _ = N (T * V) := by rw [hTV]
        _ ≤ N T * N V := hN.mul_le T V
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (le_of_mul_le_mul_right hle (hN.isVectorNorm.pos_of_ne_zero hV_ne))

/-- Real-valued spectral-radius bound for any submultiplicative complex matrix norm. -/
theorem IsSubmultiplicativeMatrixNorm.toReal_spectralRadius_le {n : Type*} [Fintype n]
    {N : Matrix n n ℂ → ℝ} (hN : IsSubmultiplicativeMatrixNorm ℂ N)
    (T : Matrix n n ℂ) : (spectralRadius ℂ T).toReal ≤ N T :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN.spectralRadius_le T)).trans_eq
    (ENNReal.toReal_ofReal (hN.isVectorNorm.nonneg T))

private lemma norm_le_toReal_spectralRadius {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ T) :
    ‖μ‖ ≤ (spectralRadius ℂ T).toReal := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ T) ↦ (‖z‖₊ : ℝ≥0∞)) μ hμ
  have hne_top : spectralRadius ℂ T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((isSubordinateMatrixNorm_inducedVecOpNorm
      (isVectorNorm_lp ℂ 2)).isSubmultiplicativeMatrixNorm.spectralRadius_le T)
  simpa only [ENNReal.coe_toReal, coe_nnNorm] using ENNReal.toReal_mono hne_top hle

/-- Every submultiplicative real matrix norm bounds the complex spectral radius of `A`:
`spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal (N A)`. -/
theorem IsSubmultiplicativeMatrixNorm.spectralRadius_map_ofReal_le {n : Type*} [Fintype n]
    {N : Matrix n n ℝ → ℝ} (hN : IsSubmultiplicativeMatrixNorm ℝ N)
    (A : Matrix n n ℝ) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal (N A) := by
  let _ := Classical.decEq n
  rcases isEmpty_or_nonempty n with _ | _
  · simp [spectralRadius_of_subsingleton]
  · obtain ⟨c₁, _, hc₁_pos, _, heq⟩ :=
      matrix_norm_equiv (isVectorNorm_lpOpNorm (𝕜 := ℝ) (n := n) 2) hN.isVectorNorm
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    by_cases hA : A = 0
    · subst hA
      obtain ⟨v, hv_ne, hv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
      have hv0 : (0 : Matrix n n ℂ) *ᵥ v = μ • v := by simpa [Matrix.map_apply] using hv
      have h0 := congrFun hv0 i₀
      rw [zero_mulVec, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0
      have hμ0 : μ = 0 := (mul_eq_zero.mp h0.symm).resolve_right hi₀
      simp [hμ0]
    · have hNA_pos : 0 < N A := hN.isVectorNorm.pos_of_ne_zero hA
      have hpow_bound : ∀ k : ℕ, 0 < k → (‖μ‖ / N A) ^ k ≤ c₁⁻¹ := fun k hk ↦ by
        obtain ⟨v, hv_ne, hv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
        have hμk_mem : μ ^ k ∈ spectrum ℂ ((A ^ k).map Complex.ofReal) :=
          mem_spectrum_iff_exists_mulVec_eq_smul.mpr
            ⟨v, hv_ne, by rw [← map_ofReal_pow, pow_mulVec_eq_smul hv k]⟩
        have hle1 : ‖μ‖ ^ k ≤ perronRoot (A ^ k) := by
          simpa only [norm_pow, perronRoot_def] using
            norm_le_toReal_spectralRadius ((A ^ k).map Complex.ofReal) hμk_mem
        have hnorm_le : ‖μ‖ ^ k ≤ lpOpNorm 2 (A ^ k) :=
          hle1.trans (perronRoot_le_lpOpNorm 2 (A ^ k))
        have hN_le : lpOpNorm 2 (A ^ k) ≤ c₁⁻¹ * N A ^ k :=
          calc lpOpNorm 2 (A ^ k) = c₁⁻¹ * (c₁ * lpOpNorm 2 (A ^ k)) := by field_simp [hc₁_pos.ne']
            _ ≤ c₁⁻¹ * N (A ^ k) :=
                mul_le_mul_of_nonneg_left (heq (A ^ k)).1 (inv_nonneg.mpr hc₁_pos.le)
            _ ≤ c₁⁻¹ * N A ^ k :=
                mul_le_mul_of_nonneg_left (hN.pow_le_of_pos A hk) (inv_nonneg.mpr hc₁_pos.le)
        rw [div_pow]
        exact (div_le_iff₀ (pow_pos hNA_pos k)).mpr
          (by simpa [mul_comm c₁⁻¹ _] using hnorm_le.trans hN_le)
      have hμ_le : ‖μ‖ ≤ N A := by
        by_contra hlt
        push Not at hlt
        obtain ⟨k, hk_gt, hk1⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
          ((one_lt_div hNA_pos).mpr hlt)).eventually (eventually_gt_atTop (max c₁⁻¹ 0))).and
          (eventually_ge_atTop 1) |>.exists
        have := hpow_bound k hk1
        linarith [le_max_left c₁⁻¹ (0 : ℝ)]
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hμ_le

/-- For any submultiplicative real matrix norm `N`, `perronRoot A ≤ N A`. -/
theorem IsSubmultiplicativeMatrixNorm.perronRoot_le {n : Type*} [Fintype n]
    {N : Matrix n n ℝ → ℝ} (hN : IsSubmultiplicativeMatrixNorm ℝ N) (A : Matrix n n ℝ) :
    perronRoot A ≤ N A := by
  rw [perronRoot_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN.spectralRadius_map_ofReal_le A)).trans_eq
    (ENNReal.toReal_ofReal (hN.isVectorNorm.nonneg A))

theorem IsSubordinateMatrixNorm.spectralRadius_le {n : Type*} [Fintype n]
    {v : (n → ℂ) → ℝ} {N : Matrix n n ℂ → ℝ} (hN : IsSubordinateMatrixNorm ℂ v N)
    (T : Matrix n n ℂ) : spectralRadius ℂ T ≤ ENNReal.ofReal (N T) :=
  hN.isSubmultiplicativeMatrixNorm.spectralRadius_le T

theorem IsSubordinateMatrixNorm.spectralRadius_map_ofReal_le {n : Type*} [Fintype n]
    {v : (n → ℝ) → ℝ} {N : Matrix n n ℝ → ℝ}
    (hN : IsSubordinateMatrixNorm ℝ v N) (A : Matrix n n ℝ) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ ENNReal.ofReal (N A) :=
  hN.isSubmultiplicativeMatrixNorm.spectralRadius_map_ofReal_le A

theorem IsSubordinateMatrixNorm.perronRoot_le {n : Type*} [Fintype n]
    {v : (n → ℝ) → ℝ} {N : Matrix n n ℝ → ℝ} (hN : IsSubordinateMatrixNorm ℝ v N)
    (A : Matrix n n ℝ) : perronRoot A ≤ N A :=
  hN.isSubmultiplicativeMatrixNorm.perronRoot_le A

/-- **Householder's subordinate-norm approximation theorem**: for every `T : Matrix n n ℂ` and
`0 < ε`, there exists a vector norm `v` on `n → ℂ` whose subordinate matrix norm satisfies
`(spectralRadius ℂ T).toReal ≤ inducedVecOpNorm v v T ≤ (spectralRadius ℂ T).toReal + ε`. -/
theorem exists_subordinateMatrixNorm_le_spectralRadius_add {n : Type*} [Fintype n]
    (T : Matrix n n ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : (n → ℂ) → ℝ, IsVectorNorm ℂ v ∧
      (spectralRadius ℂ T).toReal ≤ inducedVecOpNorm v v T ∧
      inducedVecOpNorm v v T ≤ (spectralRadius ℂ T).toReal + ε := by
  let _ := Classical.decEq n
  let r : ℝ := (spectralRadius ℂ T).toReal
  have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
  have hspec : ∀ μ ∈ spectrum ℂ T, ‖μ‖ ≤ r := fun μ hμ ↦ norm_le_toReal_spectralRadius T hμ
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨S, hS_unit, hS_norm⟩ :=
    exists_isUnit_l2_opNorm_conj_le_of_forall_mem_spectrum T hr_nn hspec hε
  let v : (n → ℂ) → ℝ := fun x ↦ ‖WithLp.toLp 2 (S *ᵥ x)‖
  have hv : IsVectorNorm ℂ v := by
    have hinj := mulVec_injective_iff_isUnit.mpr hS_unit
    refine ⟨fun _ ↦ norm_nonneg _, fun x ↦ ?_, fun c x ↦ ?_, fun x y ↦ ?_⟩
    · simp only [v, norm_eq_zero]
      exact ⟨fun h ↦ hinj (by
          rw [mulVec_zero]
          exact funext fun i ↦ congrArg (fun w : PiLp 2 (fun _ : n ↦ ℂ) ↦ w i) h),
        fun hx ↦ by subst hx; simp [mulVec_zero]⟩
    · simp [v, mulVec_smul, norm_smul]
    · simp only [v, mulVec_add]
      exact norm_add_le (WithLp.toLp 2 (S *ᵥ x)) (WithLp.toLp 2 (S *ᵥ y))
  have hop_eq : inducedVecOpNorm v v T ≤ r + ε := by
    refine inducedVecOpNorm_le_of_forall hv T (by positivity) fun x ↦ ?_
    have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
    have hSx : S *ᵥ (T *ᵥ x) = (S * T * S⁻¹) *ᵥ (S *ᵥ x) := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (S * T) S⁻¹ S,
        nonsing_inv_mul S hdet, Matrix.mul_one]
    change ‖WithLp.toLp 2 (S *ᵥ (T *ᵥ x))‖ ≤ (r + ε) * ‖WithLp.toLp 2 (S *ᵥ x)‖
    rw [hSx]
    open scoped Matrix.Norms.L2Operator in
    exact ((S * T * S⁻¹).l2_opNorm_mulVec (WithLp.toLp 2 (S *ᵥ x))).trans
      (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _))
  exact ⟨v, hv,
    (isSubordinateMatrixNorm_inducedVecOpNorm
      hv).isSubmultiplicativeMatrixNorm.toReal_spectralRadius_le T,
    hop_eq⟩

section L2OpPrivate

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_conj_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : IsUnit S) {b : ℝ} (hb : ‖S * T * S⁻¹‖ ≤ b) (k : ℕ) (hk : 0 < k) :
    ‖T ^ k‖ ≤ (‖S⁻¹‖ * ‖S‖) * b ^ k := by
  rw [conj_pow_eq hS T k]
  have hBk : ‖(S * T * S⁻¹) ^ k‖ ≤ b ^ k :=
    (norm_pow_le' _ hk).trans (pow_le_pow_left₀ (norm_nonneg _) hb k)
  calc ‖S⁻¹ * (S * T * S⁻¹) ^ k * S‖ ≤ ‖S⁻¹ * (S * T * S⁻¹) ^ k‖ * ‖S‖ := norm_mul_le _ _
    _ ≤ (‖S⁻¹‖ * ‖(S * T * S⁻¹) ^ k‖) * ‖S‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = (‖S⁻¹‖ * ‖S‖) * ‖(S * T * S⁻¹) ^ k‖ := by ring
    _ ≤ (‖S⁻¹‖ * ‖S‖) * b ^ k :=
        mul_le_mul_of_nonneg_left hBk (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma tendsto_l2_opNorm_pow_one_div_complex {n : Type*} [Fintype n] [DecidableEq n]
    (T : Matrix n n ℂ) :
    Tendsto (fun k : ℕ ↦ ‖T ^ k‖ ^ (1 / (k : ℝ))) atTop (𝓝 (spectralRadius ℂ T).toReal) := by
  rcases isEmpty_or_nonempty n with _ | _
  · have hT0 : ∀ k : ℕ, T ^ k = 0 := fun k ↦ Subsingleton.elim _ 0
    have hr0 : (spectralRadius ℂ T).toReal = 0 := by simp [spectralRadius_of_subsingleton]
    rw [hr0]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    dsimp only
    rw [hT0 k, norm_zero, one_div,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  · let r : ℝ := (spectralRadius ℂ T).toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hspec : ∀ μ ∈ spectrum ℂ T, ‖μ‖ ≤ r := fun μ hμ ↦ norm_le_toReal_spectralRadius T hμ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨S, hS_unit, hS_norm⟩ :=
      exists_isUnit_l2_opNorm_conj_le_of_forall_mem_spectrum T hr_nn hspec (half_pos hε)
    have hdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
    have hS_ne : S ≠ 0 := fun h ↦ by rw [h] at hS_unit; exact not_isUnit_zero hS_unit
    have hSinv_ne : S⁻¹ ≠ 0 := fun h ↦ by
      have hmul := mul_nonsing_inv S hdet
      rw [h, Matrix.mul_zero] at hmul
      exact zero_ne_one hmul
    let C : ℝ := ‖S⁻¹‖ * ‖S‖
    have hC_pos : 0 < C := mul_pos (norm_pos_iff.mpr hSinv_ne) (norm_pos_iff.mpr hS_ne)
    have hupper_ev : ∀ᶠ k : ℕ in atTop, ‖T ^ k‖ ^ (1 / (k : ℝ)) < r + ε := by
      have hC1 : Tendsto (fun k : ℕ ↦ C ^ (1 / (k : ℝ)) * (r + ε / 2)) atTop (𝓝 (r + ε / 2)) := by
        simpa only [one_mul] using (tendsto_const_rpow_one_div hC_pos).mul_const (r + ε / 2)
      refine ((hC1.eventually (gt_mem_nhds (by linarith : r + ε / 2 < r + ε))).and
        (eventually_ge_atTop 1)).mono fun k ⟨hk_lt, hk1⟩ ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrε_nn : 0 ≤ r + ε / 2 := by linarith
      have hpow := Real.rpow_le_rpow (norm_nonneg _)
        (l2_opNorm_conj_pow_le hS_unit hS_norm k hk1) (by positivity : 0 ≤ 1 / (k : ℝ))
      rw [Real.mul_rpow hC_pos.le (pow_nonneg hrε_nn k), ← Real.rpow_natCast (r + ε / 2) k,
        ← Real.rpow_mul hrε_nn, mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hpow
      exact lt_of_le_of_lt hpow hk_lt
    have hlower_ev : ∀ᶠ k : ℕ in atTop, r - ε < ‖T ^ k‖ ^ (1 / (k : ℝ)) := by
      rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
      · refine (eventually_ge_atTop 1).mono fun k _ ↦ ?_
        have hnn : 0 ≤ ‖T ^ k‖ ^ (1 / (k : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
        linarith
      · refine (eventually_ge_atTop 1).mono fun k hk1 ↦ ?_
        have hT_norm : r ^ k ≤ ‖T ^ k‖ := by
          have hspec_ne : (spectrum ℂ T).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            have h0 : spectralRadius ℂ T = 0 := by simp [spectralRadius_eq_of_unital, hempty]
            simp [r, h0] at hr_pos
          obtain ⟨μ, hμ_mem, hμ_eq⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty hspec_ne
          have hμ_norm : ‖μ‖ = r := by
            calc ‖μ‖ = ((‖μ‖₊ : ℝ≥0∞)).toReal := by simp
              _ = r := congrArg ENNReal.toReal hμ_eq
          obtain ⟨v, hv_ne, hTv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_mem
          let v₂ : EuclideanSpace ℂ n := WithLp.toLp 2 v
          have hv₂_ne : v₂ ≠ 0 := fun h ↦ hv_ne (funext fun i ↦
            congrArg (fun w : EuclideanSpace ℂ n ↦ w i) h)
          have hle := (T ^ k).l2_opNorm_mulVec v₂
          have hEq : WithLp.toLp 2 ((T ^ k) *ᵥ v₂.ofLp) = (μ ^ k) • v₂ := by
            ext i; simpa [v₂] using congrFun (pow_mulVec_eq_smul hTv k) i
          rw [hEq, norm_smul, norm_pow, hμ_norm] at hle
          exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hv₂_ne)
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow := Real.rpow_le_rpow (pow_nonneg hr_pos.le k) hT_norm
          (by positivity : 0 ≤ 1 / (k : ℝ))
        rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hk_pos.ne',
          Real.rpow_one] at hpow
        linarith
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hupper_ev
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hlower_ev
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hN₂ k (le_trans (le_max_right _ _) hk)],
      by linarith [hN₁ k (le_trans (le_max_left _ _) hk)]⟩

private lemma isVectorNorm_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n] :
    IsVectorNorm ℂ (fun A : Matrix n n ℂ ↦ ‖A‖) :=
  ⟨norm_nonneg, fun _ ↦ norm_eq_zero, norm_smul, norm_add_le⟩

end L2OpPrivate

/-- **Gelfand's spectral-radius formula (complex)**: for any vector norm `N` on `Matrix n n ℂ`
(in particular any subordinate or submultiplicative matrix norm),
`N (T ^ k) ^ (1 / k) → (spectralRadius ℂ T).toReal` as `k → ∞`. -/
theorem tendsto_pow_norm_pow_one_div_spectralRadius_complex {n : Type*} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℂ → ℝ} (hN : IsVectorNorm ℂ N) (T : Matrix n n ℂ) :
    Tendsto (fun k : ℕ ↦ (N (T ^ k)) ^ (1 / (k : ℝ))) atTop (𝓝 (spectralRadius ℂ T).toReal) :=
  tendsto_pow_one_div_of_equiv isVectorNorm_l2_opNorm hN T (tendsto_l2_opNorm_pow_one_div_complex T)

/-- **Gelfand's spectral-radius formula (real)**: for any vector norm `N` on `Matrix n n ℝ`
(in particular any induced/subordinate or submultiplicative matrix norm),
`N (A ^ k) ^ (1 / k) → perronRoot A` as `k → ∞`. -/
theorem tendsto_pow_norm_pow_one_div_spectralRadius_real {n : Type*} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℝ → ℝ} (hN : IsVectorNorm ℝ N) (A : Matrix n n ℝ) :
    Tendsto (fun k : ℕ ↦ (N (A ^ k)) ^ (1 / (k : ℝ))) atTop (𝓝 (perronRoot A)) := by
  have hcomp := tendsto_pow_norm_pow_one_div_spectralRadius_complex
    (isVectorNorm_lpOpNorm (𝕜 := ℂ) (n := n) 2) (A.map Complex.ofReal)
  have hlp_tend : Tendsto (fun k : ℕ ↦ (lpOpNorm 2 (A ^ k)) ^ (1 / (k : ℝ))) atTop
      (𝓝 (perronRoot A)) := by
    rw [perronRoot_def]
    simpa only [map_ofReal_pow, lpOpNorm_map_ofReal] using hcomp
  exact tendsto_pow_one_div_of_equiv (isVectorNorm_lpOpNorm (𝕜 := ℝ) (n := n) 2) hN A hlp_tend

private lemma isUnit_one_sub_of_forall_pow_mulVec_tendsto {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {B : Matrix n n 𝕜}
    (hB : ∀ v : n → 𝕜, Tendsto (fun k : ℕ ↦ (B ^ k) *ᵥ v) atTop (𝓝 0)) :
    IsUnit (1 - B) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff.not]
  intro ⟨v, hv_ne, hv0⟩
  have hBv : B *ᵥ v = v := (sub_eq_zero.mp (by simpa [sub_mulVec, one_mulVec] using hv0)).symm
  have hv_pow : ∀ k : ℕ, (B ^ k) *ᵥ v = v := fun k ↦ by
    have hBv1 : B *ᵥ v = (1 : 𝕜) • v := by simpa only [one_smul] using hBv
    simpa only [one_pow, one_smul] using pow_mulVec_eq_smul hBv1 k
  exact hv_ne (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hv_pow k).symm) (hB v))

/-- **Neumann series (complex)**: if `spectralRadius ℂ B < 1`, then `1 - B` is a unit and
`(1 - B)⁻¹ = ∑' j : ℕ, B ^ j` (`HasSum (fun j : ℕ ↦ B ^ j) (1 - B)⁻¹`). -/
theorem hasSum_pow_inv_one_sub_of_spectralRadius_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : spectralRadius ℂ B < 1) :
    IsUnit (1 - B) ∧ HasSum (fun j : ℕ ↦ B ^ j) (1 - B)⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  have hpow_zero : Tendsto (fun k : ℕ ↦ B ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one B).mpr hB
  obtain ⟨S, hS_unit, hS_lt⟩ :=
    (tendsto_pow_atTop_nhds_zero_iff_exists_isUnit_l2_opNorm_conj_lt_one B).mp hpow_zero
  have hunit : IsUnit (1 - B) := isUnit_one_sub_of_forall_pow_mulVec_tendsto
    ((forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one B).mpr hB)
  have hdet : IsUnit (1 - B).det := (1 - B).isUnit_iff_isUnit_det.mp hunit
  have hpart : ∀ k : ℕ, ∑ j ∈ Finset.range k, B ^ j = (1 - B)⁻¹ * (1 - B ^ k) := fun k ↦ by
    have htel : (1 - B) * ∑ j ∈ Finset.range k, B ^ j = 1 - B ^ k := by
      induction k with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
    calc ∑ j ∈ Finset.range k, B ^ j
        = ((1 - B)⁻¹ * (1 - B)) * ∑ j ∈ Finset.range k, B ^ j := by
          rw [nonsing_inv_mul (1 - B) hdet, Matrix.one_mul]
      _ = (1 - B)⁻¹ * (1 - B ^ k) := by rw [Matrix.mul_assoc, htel]
  have htend_part : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, B ^ j) atTop (𝓝 (1 - B)⁻¹) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 - B)⁻¹ * (1 - B ^ k)) atTop (𝓝 ((1 - B)⁻¹ * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow_zero)
    simpa only [sub_zero, Matrix.mul_one] using h1.congr (fun k ↦ (hpart k).symm)
  have hsumm : Summable (fun j : ℕ ↦ B ^ j) := by
    refine .of_norm ((summable_nat_add_iff 1).mp ?_)
    open scoped Matrix.Norms.L2Operator in
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ l2_opNorm_conj_pow_le hS_unit le_rfl (j + 1) (by omega))
      (((summable_geometric_of_lt_one (norm_nonneg _) hS_lt).comp_injective
        Nat.succ_injective).mul_left (‖S⁻¹‖ * ‖S‖))
  exact ⟨hunit, hsumm.hasSum_iff_tendsto_nat.mpr htend_part⟩

end SpectralAndGelfand

/-! ### 4. Stationary Splitting Convergence Under Submultiplicative Bounds -/

section StationarySplitting

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- If `N` is a submultiplicative matrix norm over `[RCLike 𝕜]` and `N T < 1`, then `T ^ k → 0`
as `k → ∞` (both in `N` and entrywise on `Matrix n n 𝕜`). -/
theorem tendsto_pow_atTop_nhds_zero_of_submultiplicative_lt_one {N : Matrix n n 𝕜 → ℝ}
    (hN : IsSubmultiplicativeMatrixNorm 𝕜 N) {T : Matrix n n 𝕜} (hT : N T < 1) :
    Tendsto (fun k : ℕ ↦ N (T ^ k)) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ T ^ k) atTop (𝓝 0) := by
  have hN_pow : Tendsto (fun k : ℕ ↦ N (T ^ k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hN.isVectorNorm.nonneg T) hT)
      (Eventually.of_forall fun k ↦ hN.isVectorNorm.nonneg (T ^ k))
      ((eventually_ge_atTop 1).mono fun k hk ↦ hN.pow_le_of_pos T hk)
  obtain ⟨c₁, _, hc₁, _, heq⟩ :=
    matrix_norm_equiv (isVectorNorm_lpOpNorm (𝕜 := 𝕜) (n := n) 2) hN.isVectorNorm
  have hT_zero : Tendsto (fun k : ℕ ↦ T ^ k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    change Tendsto (fun k : ℕ ↦ (T ^ k) i j) atTop (𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hscale : Tendsto (fun k : ℕ ↦ c₁⁻¹ * N (T ^ k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hN_pow.const_mul c₁⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    calc ‖(T ^ k) i j‖ ≤ lpOpNorm 2 (T ^ k) := norm_apply_le_lpOpNorm 2 (T ^ k) i j
      _ = c₁⁻¹ * (c₁ * lpOpNorm 2 (T ^ k)) := by field_simp [hc₁.ne']
      _ ≤ c₁⁻¹ * N (T ^ k) := mul_le_mul_of_nonneg_left (heq (T ^ k)).1 (inv_nonneg.mpr hc₁.le)
  exact ⟨hN_pow, hT_zero⟩

/-- Invertibility under any submultiplicative matrix norm `< 1`: if `(M, P)` splits `A` and
`N (M⁻¹ * P) < 1`, then `IsUnit (1 - M⁻¹ * P)` and `IsUnit A`. -/
theorem isUnit_of_isMatrixSplitting_of_norm_lt_one {N : Matrix n n 𝕜 → ℝ}
    (hN : IsSubmultiplicativeMatrixNorm 𝕜 N) {A M P : Matrix n n 𝕜}
    (hsplit : A.IsMatrixSplitting M P) (hG : N (splittingIterMatrix M P) < 1) :
    IsUnit (1 - splittingIterMatrix M P) ∧ IsUnit A := by
  let G := splittingIterMatrix M P
  have hG_tend := (tendsto_pow_atTop_nhds_zero_of_submultiplicative_lt_one hN hG).2
  have h1G_unit : IsUnit (1 - G) := isUnit_one_sub_of_forall_pow_mulVec_tendsto fun x ↦ by
    have hcont : Continuous (fun E : Matrix n n 𝕜 ↦ E *ᵥ x) := by
      refine continuous_pi fun i ↦ ?_
      simp only [mulVec, dotProduct]
      fun_prop
    simpa only [Function.comp_def, zero_mulVec] using (hcont.tendsto 0).comp hG_tend
  have hA_eq : A = M * (1 - G) := by
    rw [one_sub_splittingIterMatrix hsplit, ← Matrix.mul_assoc,
      mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hsplit.isUnit), Matrix.one_mul]
  exact ⟨h1G_unit, hA_eq ▸ hsplit.isUnit.mul h1G_unit⟩

/-- **A priori error bound** for stationary splitting iteration (`chap1.tex` `cor:norm`):
`v ((splittingStep M P b)^[k] x₀ - A⁻¹ *ᵥ b) ≤ N (M⁻¹ * P) ^ k * v (x₀ - A⁻¹ *ᵥ b)`. -/
theorem norm_splittingStep_iterate_sub_le {v : (n → 𝕜) → ℝ} {N : Matrix n n 𝕜 → ℝ}
    (hcompat : IsCompatibleMatrixNorm 𝕜 v v N) (hsub : IsSubmultiplicativeMatrixNorm 𝕜 N)
    {A M P : Matrix n n 𝕜} (hsplit : A.IsMatrixSplitting M P) (hA : IsUnit A)
    (b x₀ : n → 𝕜) (k : ℕ) :
    v ((splittingStep M P b)^[k] x₀ - A⁻¹ *ᵥ b) ≤
      N (splittingIterMatrix M P) ^ k * v (x₀ - A⁻¹ *ᵥ b) := by
  rw [splittingStep_iterate_sub_inv_mulVec hsplit hA b x₀ k]
  cases k with
  | zero => simp
  | succ m =>
    calc v ((splittingIterMatrix M P ^ (m + 1)) *ᵥ (x₀ - A⁻¹ *ᵥ b))
        ≤ N (splittingIterMatrix M P ^ (m + 1)) * v (x₀ - A⁻¹ *ᵥ b) :=
          hcompat.mulVec_le _ _
      _ ≤ N (splittingIterMatrix M P) ^ (m + 1) * v (x₀ - A⁻¹ *ᵥ b) :=
          mul_le_mul_of_nonneg_right (hsub.pow_le_of_pos _ (Nat.succ_pos m))
            (hcompat.isVectorNorm_in.nonneg _)

/-- **A posteriori error bound** for stationary splitting iteration (`chap1.tex` `cor:norm`):
when `N (M⁻¹ * P) < 1`,
`v (A⁻¹ *ᵥ b - (splittingStep M P b)^[k] x₀) ≤ (N (M⁻¹ * P) ^ k / (1 - N (M⁻¹ * P))) *
v (splittingStep M P b x₀ - x₀)`. -/
theorem norm_inv_mulVec_sub_splittingStep_iterate_le {v : (n → 𝕜) → ℝ} {N : Matrix n n 𝕜 → ℝ}
    (hcompat : IsCompatibleMatrixNorm 𝕜 v v N) (hsub : IsSubmultiplicativeMatrixNorm 𝕜 N)
    {A M P : Matrix n n 𝕜} (hsplit : A.IsMatrixSplitting M P)
    (hG : N (splittingIterMatrix M P) < 1) (b x₀ : n → 𝕜) (k : ℕ) :
    v (A⁻¹ *ᵥ b - (splittingStep M P b)^[k] x₀) ≤
      (N (splittingIterMatrix M P) ^ k / (1 - N (splittingIterMatrix M P))) *
        v (splittingStep M P b x₀ - x₀) := by
  have hA : IsUnit A := (isUnit_of_isMatrixSplitting_of_norm_lt_one hsub hsplit hG).2
  let xstar : n → 𝕜 := A⁻¹ *ᵥ b
  let x₁ : n → 𝕜 := splittingStep M P b x₀
  let G : Matrix n n 𝕜 := splittingIterMatrix M P
  have hx0_xstar : xstar - x₀ = (x₁ - x₀) + G *ᵥ (xstar - x₀) := by
    have hdiff : x₁ - xstar = G *ᵥ (x₀ - xstar) := by
      calc x₁ - xstar = splittingStep M P b x₀ - splittingStep M P b xstar := by
            rw [splittingStep_inv_mulVec hsplit hA b]
        _ = (G *ᵥ x₀ + M⁻¹ *ᵥ b) - (G *ᵥ xstar + M⁻¹ *ᵥ b) := by
            rw [splittingStep_eq_splittingIterMatrix_mulVec_add,
              splittingStep_eq_splittingIterMatrix_mulVec_add]
        _ = G *ᵥ (x₀ - xstar) := by rw [add_sub_add_right_eq_sub, mulVec_sub]
    calc xstar - x₀ = (x₁ - x₀) + -(x₁ - xstar) := by abel
      _ = (x₁ - x₀) + -(G *ᵥ (x₀ - xstar)) := by rw [hdiff]
      _ = (x₁ - x₀) + G *ᵥ (xstar - x₀) := by rw [← mulVec_neg, neg_sub]
  have hv_x0 : (1 - N G) * v (xstar - x₀) ≤ v (x₁ - x₀) := by
    have hle : v (xstar - x₀) ≤ v (x₁ - x₀) + N G * v (xstar - x₀) := by
      conv_lhs => rw [hx0_xstar]
      exact (hcompat.isVectorNorm_in.add_le _ _).trans
        (add_le_add le_rfl (hcompat.mulVec_le G (xstar - x₀)))
    linarith
  have hx0_bound : v (xstar - x₀) ≤ v (x₁ - x₀) / (1 - N G) :=
    (le_div_iff₀ (sub_pos.mpr hG)).mpr (by rwa [mul_comm])
  have h_apriori : v (xstar - (splittingStep M P b)^[k] x₀) ≤ N G ^ k * v (xstar - x₀) := by
    rw [← hcompat.isVectorNorm_in.neg (xstar - (splittingStep M P b)^[k] x₀), neg_sub,
      ← hcompat.isVectorNorm_in.neg (xstar - x₀), neg_sub]
    exact norm_splittingStep_iterate_sub_le hcompat hsub hsplit hA b x₀ k
  calc v (A⁻¹ *ᵥ b - (splittingStep M P b)^[k] x₀)
      ≤ N G ^ k * v (xstar - x₀) := h_apriori
    _ ≤ N G ^ k * (v (x₁ - x₀) / (1 - N G)) :=
        mul_le_mul_of_nonneg_left hx0_bound (pow_nonneg (hsub.isVectorNorm.nonneg G) k)
    _ = (N G ^ k / (1 - N G)) * v (x₁ - x₀) := by ring

/-- **Stationary splitting convergence criterion**: for any compatible submultiplicative matrix
norm `N` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), if `(M, P)` splits `A` and `N (M⁻¹ * P) < 1`, then
`A` is invertible and `(splittingStep M P b)^[k] x₀ → A⁻¹ *ᵥ b` for all `b, x₀`. -/
theorem tendsto_splittingStep_iterate_of_submultiplicative_lt_one {v : (n → 𝕜) → ℝ}
    {N : Matrix n n 𝕜 → ℝ} (hcompat : IsCompatibleMatrixNorm 𝕜 v v N)
    (hsub : IsSubmultiplicativeMatrixNorm 𝕜 N) {A M P : Matrix n n 𝕜}
    (hsplit : A.IsMatrixSplitting M P) (hG : N (splittingIterMatrix M P) < 1)
    (b x₀ : n → 𝕜) :
    Tendsto (fun k : ℕ ↦ (splittingStep M P b)^[k] x₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  have hA : IsUnit A := (isUnit_of_isMatrixSplitting_of_norm_lt_one hsub hsplit hG).2
  have hv_tend : Tendsto (fun k : ℕ ↦ v ((splittingStep M P b)^[k] x₀ - A⁻¹ *ᵥ b)) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (hsub.isVectorNorm.nonneg _) hG).mul_const (v (x₀ - A⁻¹ *ᵥ b)))
      (fun k ↦ hcompat.isVectorNorm_in.nonneg _)
      (norm_splittingStep_iterate_sub_le hcompat hsub hsplit hA b x₀)
  obtain ⟨c₁, _, hc₁, _, heq⟩ := (isVectorNorm_lp 𝕜 (n := n) 2).norm_equiv hcompat.isVectorNorm_in
  rw [← tendsto_sub_nhds_zero_iff, tendsto_pi_nhds]
  intro i
  simp only [Pi.zero_apply]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hscale : Tendsto (fun k : ℕ ↦ c₁⁻¹ * v ((splittingStep M P b)^[k] x₀ - A⁻¹ *ᵥ b))
      atTop (𝓝 0) := by simpa only [mul_zero] using hv_tend.const_mul c₁⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  let e : n → 𝕜 := (splittingStep M P b)^[k] x₀ - A⁻¹ *ᵥ b
  calc ‖e i‖ ≤ ‖WithLp.toLp 2 e‖ := PiLp.norm_apply_le (WithLp.toLp 2 e) i
    _ = c₁⁻¹ * (c₁ * ‖WithLp.toLp 2 e‖) := by field_simp [hc₁.ne']
    _ ≤ c₁⁻¹ * v e := mul_le_mul_of_nonneg_left (heq e).1 (inv_nonneg.mpr hc₁.le)

end StationarySplitting

/-! ### 5. Subordination Bridges, Unitary Invariance, and Frobenius Separation -/

section BridgesAndFrobenius

/-- For every `1 ≤ q ≤ ∞`, `Matrix.lpOpNorm q` coincides with `inducedVecOpNorm` for the `ℓ_q`
vector norm on `n → 𝕜`. -/
theorem inducedVecOpNorm_lp {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix m n 𝕜) :
    inducedVecOpNorm (fun x : n → 𝕜 ↦ ‖WithLp.toLp q x‖)
      (fun y : m → 𝕜 ↦ ‖WithLp.toLp q y‖) A = lpOpNorm q A := by
  have hv_n : IsVectorNorm 𝕜 (fun x : n → 𝕜 ↦ ‖WithLp.toLp q x‖) := isVectorNorm_lp 𝕜 q
  have hv_m : IsVectorNorm 𝕜 (fun y : m → 𝕜 ↦ ‖WithLp.toLp q y‖) := isVectorNorm_lp 𝕜 q
  refine le_antisymm ?_ ?_
  · exact inducedVecOpNorm_le_of_forall hv_n A (lpOpNorm_nonneg q A) (norm_toLp_mulVec_le q A)
  · rw [lpOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inducedVecOpNorm_nonneg hv_n hv_m A) fun x ↦ ?_
    exact apply_le_inducedVecOpNorm_mul hv_n hv_m A x.ofLp

/-- Every `Matrix.lpOpNorm q` (`1 ≤ q ≤ ∞`) is a subordinate matrix norm. -/
theorem isSubordinateMatrixNorm_lpOpNorm (𝕜 : Type*) {n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    IsSubordinateMatrixNorm 𝕜 (fun x : n → 𝕜 ↦ ‖WithLp.toLp q x‖)
      (fun A : Matrix n n 𝕜 ↦ lpOpNorm q A) :=
  ⟨isVectorNorm_lp 𝕜 q, isVectorNorm_lp 𝕜 q, fun A ↦ (inducedVecOpNorm_lp q A).symm⟩

/-- Over `ℝ`, the subordinate norm for `ℓ_1` equals `Matrix.maxColL1Norm`. -/
theorem inducedVecOpNorm_l1_l1_real {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    inducedVecOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp 1 v‖)
      (fun w : m → ℝ ↦ ‖WithLp.toLp 1 w‖) A = maxColL1Norm A := by
  rw [inducedVecOpNorm_real_eq_inducedMatOpNorm]
  exact inducedMatOpNorm_l1_l1 A

/-- Over `ℝ`, the subordinate norm for `ℓ_∞` equals `Matrix.maxRowL1Norm`. -/
theorem inducedVecOpNorm_linfty_linfty_real {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    inducedVecOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp ⊤ v‖)
      (fun w : m → ℝ ↦ ‖WithLp.toLp ⊤ w‖) A = maxRowL1Norm A := by
  rw [inducedVecOpNorm_real_eq_inducedMatOpNorm]
  exact inducedMatOpNorm_linfty_linfty A

/-- Over `ℝ`, the subordinate norm for `ℓ_2` equals `Matrix.spectralNorm`. -/
theorem inducedVecOpNorm_l2_l2_real {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    inducedVecOpNorm (fun v : n → ℝ ↦ ‖WithLp.toLp 2 v‖)
      (fun w : m → ℝ ↦ ‖WithLp.toLp 2 w‖) A = spectralNorm A := by
  rw [inducedVecOpNorm_real_eq_inducedMatOpNorm]
  exact inducedMatOpNorm_l2_l2 A

/-- Over `ℝ`, the subordinate norm for `Matrix.rmsVecNorm` equals `Matrix.rmsOpNorm`. -/
theorem inducedVecOpNorm_rms_rms_real {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    inducedVecOpNorm rmsVecNorm rmsVecNorm A = rmsOpNorm A := by
  rw [inducedVecOpNorm_real_eq_inducedMatOpNorm]
  exact inducedMatOpNorm_rms_rms A

section L2OpBridge

open scoped Matrix.Norms.L2Operator

/-- The induced `ℓ₂` operator norm of `A : Matrix m n 𝕜` coincides with `‖A‖` under
`Matrix.Norms.L2Operator`. -/
theorem inducedVecOpNorm_l2_eq_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    inducedVecOpNorm (fun v : n → 𝕜 ↦ ‖WithLp.toLp 2 v‖)
      (fun w : m → 𝕜 ↦ ‖WithLp.toLp 2 w‖) A = ‖A‖ := by
  rw [inducedVecOpNorm_lp 2 A, lpOpNorm_def, Matrix.l2_opNorm_def]
  rfl

/-- The induced `ℓ₂` operator norm of a diagonal matrix `diagonal d` equals `‖d‖`
(`sup_i ‖d i‖`). -/
theorem inducedVecOpNorm_l2_diagonal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (d : n → 𝕜) :
    inducedVecOpNorm (fun v : n → 𝕜 ↦ ‖WithLp.toLp 2 v‖)
      (fun w : n → 𝕜 ↦ ‖WithLp.toLp 2 w‖) (diagonal d) = ‖d‖ := by
  rw [inducedVecOpNorm_l2_eq_l2_opNorm, l2_opNorm_diagonal]

/-- Unitary left/right multiplication preserves the induced `ℓ₂` matrix operator norm over
`[RCLike 𝕜]`. -/
theorem inducedVecOpNorm_l2_unitary_mul_unitary {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (U : unitaryGroup m 𝕜) (A : Matrix m n 𝕜)
    (V : unitaryGroup n 𝕜) :
    inducedVecOpNorm (fun v : n → 𝕜 ↦ ‖WithLp.toLp 2 v‖)
      (fun w : m → 𝕜 ↦ ‖WithLp.toLp 2 w‖) ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)) =
      inducedVecOpNorm (fun v : n → 𝕜 ↦ ‖WithLp.toLp 2 v‖)
        (fun w : m → 𝕜 ↦ ‖WithLp.toLp 2 w‖) A := by
  rw [inducedVecOpNorm_l2_eq_l2_opNorm, inducedVecOpNorm_l2_eq_l2_opNorm,
    l2_opNorm_mul_unitary, l2_opNorm_unitary_mul]

end L2OpBridge

section FrobeniusProperties

open scoped Matrix.Norms.Frobenius

/-- The Frobenius norm on square matrices over `[RCLike 𝕜]` is a submultiplicative matrix norm. -/
theorem isSubmultiplicativeMatrixNorm_frobenius (𝕜 : Type*) {n : Type*} [RCLike 𝕜] [Fintype n] :
    IsSubmultiplicativeMatrixNorm 𝕜 (fun A : Matrix n n 𝕜 ↦ ‖A‖) := by
  let _ := Classical.decEq n
  exact ⟨isVectorNorm_frobenius 𝕜, fun A B ↦ norm_mul_le A B⟩

/-- The Frobenius norm is compatible with the Euclidean `ℓ₂` vector norms on `n → 𝕜` and
`m → 𝕜`: `‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖_F * ‖WithLp.toLp 2 x‖`. -/
theorem isCompatibleMatrixNorm_l2_frobenius (𝕜 : Type*) {m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] :
    IsCompatibleMatrixNorm 𝕜 (fun x : n → 𝕜 ↦ ‖WithLp.toLp 2 x‖)
      (fun y : m → 𝕜 ↦ ‖WithLp.toLp 2 y‖) (fun A : Matrix m n 𝕜 ↦ ‖A‖) := by
  refine ⟨isVectorNorm_lp 𝕜 2, isVectorNorm_lp 𝕜 2, isVectorNorm_frobenius 𝕜, fun A x ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have hsq : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, hsq]
  have hrow : ∀ i : m, ‖(A *ᵥ x) i‖ ^ 2 ≤ (∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x j‖ ^ 2 := by
    intro i
    have htri : ‖(A *ᵥ x) i‖ ≤ ∑ j : n, ‖A i j‖ * ‖x j‖ := by
      rw [mulVec, dotProduct]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖))
  calc ∑ i : m, ‖(A *ᵥ x) i‖ ^ 2
      ≤ ∑ i : m, (∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x j‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x j‖ ^ 2 := (Finset.sum_mul _ _ _).symm

/-- **Frobenius norm is not subordinate** whenever `2 ≤ Fintype.card n`: there is no vector
norm `v` on `n → 𝕜` inducing the Frobenius norm on `Matrix n n 𝕜`. -/
theorem not_isSubordinateMatrixNorm_frobenius_of_two_le_card (𝕜 : Type*) {n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (hn : 2 ≤ Fintype.card n) (v : (n → 𝕜) → ℝ) :
    ¬ IsSubordinateMatrixNorm 𝕜 v (fun A : Matrix n n 𝕜 ↦ ‖A‖) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  intro hsub
  have h1 : ‖(1 : Matrix n n 𝕜)‖ = 1 := hsub.one_eq_one
  rw [frobenius_norm_one] at h1
  have hcard : (1 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card n)
  have hgt : 1 < Real.sqrt (Fintype.card n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hcard
  linarith

/-- Explicit `Fin 2` witness that the Frobenius norm on `2 × 2` matrices is not induced by any
vector norm. -/
theorem exists_not_isSubordinateMatrixNorm_frobenius_fin_two (𝕜 : Type*) [RCLike 𝕜]
    (v : (Fin 2 → 𝕜) → ℝ) :
    ¬ IsSubordinateMatrixNorm 𝕜 v (fun A : Matrix (Fin 2) (Fin 2) 𝕜 ↦ ‖A‖) :=
  not_isSubordinateMatrixNorm_frobenius_of_two_le_card 𝕜 (by decide) v

end FrobeniusProperties

end BridgesAndFrobenius

end Matrix
