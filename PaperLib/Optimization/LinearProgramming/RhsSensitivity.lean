/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import PaperLib.Optimization.Convex.PolyhedralErrorBound

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Right-Hand-Side Sensitivity for Linear Programs: Uniform Hoffman and Mangasarian–Shiau Bounds

This module develops right-hand-side perturbation theory for linear inequality systems and
box-constrained maximization linear programs over finite index types under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Uniform Hoffman error bound** (Hoffman 1952): for a finite family of constraint normals
   `a : ι → E` in a finite-dimensional real inner product space `E`, there exists a constant
   `C > 0` depending only on `a` (independent of the right-hand side `b : ι → ℝ`) such that for
   every `b` with nonempty half-space polyhedron `P = {x : E | ∀ i, ⟪a i, x⟫ ≤ b i}` and every
   `x : E`, the distance from `x` to its Hilbert projection onto `P` is bounded by `C` times the
   `ℓ²` constraint violation.
2. **Box-constrained maximization linear programs**: feasibility
   (`PaperLib.LinearProgramming.boxMaxFeasible`), optimality
   (`PaperLib.LinearProgramming.boxMaxOptimal`), optimal value
   (`PaperLib.LinearProgramming.boxMaxVal`), compactness and attainment
   (`isCompact_boxMaxFeasible`, `exists_boxMaxOptimal`), monotonicity in capacities and box bounds
   (`boxMaxVal_mono_c`, `boxMaxVal_mono_h`), Lagrangian weak and strong duality
   (`dotProduct_le_of_dual`, `boxMaxVal_le_of_dual`, `exists_boxMax_dual_opt`), and Lipschitz
   continuity of the optimal value in the box upper bounds (`boxMaxVal_sub_le_of_nonneg`,
   `boxMaxVal_lipschitz_rhs`).
3. **Mangasarian–Shiau right-hand-side solution sensitivity** (Mangasarian–Shiau 1987): for any
   entrywise nonnegative constraint matrix `A` and reward vector `r`, there exists `α > 0`
   depending only on `A` and `r` such that every optimal solution `zHat` under upper bounds `h'`
   lies within `ℓ∞`-distance `α * ‖h - h'‖_∞` of an optimal solution `zStar` under upper bounds
   `h` (`PaperLib.LinearProgramming.exists_boxMax_rhs_lipschitz_solution`).
4. **Dual ratio bound for capacity perturbations**: when `r j ≤ q * A i j` whenever `A i j > 0`,
   clamping an optimal dual multiplier to `[0, q]` yields
   `boxMaxVal A r (c + Δ) h - boxMaxVal A r c h ≤ q * ∑ i, Δ i`
   (`PaperLib.LinearProgramming.boxMaxVal_sub_le_mul_of_ratio`).

## Main definitions

- `PaperLib.LinearProgramming.boxMaxFeasible`: feasibility predicate `A *ᵥ z ≤ c` and `0 ≤ z ≤ h`.
- `PaperLib.LinearProgramming.boxMaxOptimal`: optimality predicate for maximizing `r ⬝ᵥ z`.
- `PaperLib.LinearProgramming.boxMaxVal`: supremum optimal value of the box-constrained LP.

## Main results

- `PaperLib.LinearProgramming.exists_uniform_hoffman_bound`
- `PaperLib.LinearProgramming.isCompact_boxMaxFeasible`,
  `PaperLib.LinearProgramming.exists_boxMaxOptimal_of_nonempty`,
  `PaperLib.LinearProgramming.exists_boxMaxOptimal`,
  `PaperLib.LinearProgramming.boxMaxOptimal.dotProduct_eq_boxMaxVal`,
  `PaperLib.LinearProgramming.dotProduct_le_boxMaxVal`,
  `PaperLib.LinearProgramming.boxMaxVal_mono_c`,
  `PaperLib.LinearProgramming.boxMaxVal_mono_h`,
  `PaperLib.LinearProgramming.boxMaxVal_le_boxMaxVal_of_le_c`,
  `PaperLib.LinearProgramming.boxMaxVal_le_boxMaxVal_of_le_h`,
  `PaperLib.LinearProgramming.boxMaxVal_zero_reward`,
  `PaperLib.LinearProgramming.boxMaxVal_empty`,
  `PaperLib.LinearProgramming.boxMaxVal_nonneg`,
  `PaperLib.LinearProgramming.boxMaxVal_smul_nonneg`,
  `PaperLib.LinearProgramming.dotProduct_le_of_dual`,
  `PaperLib.LinearProgramming.boxMaxVal_le_of_dual`,
  `PaperLib.LinearProgramming.exists_boxMax_dual_opt`,
  `PaperLib.LinearProgramming.boxMaxVal_sub_le_of_nonneg`,
  `PaperLib.LinearProgramming.boxMaxVal_lipschitz_rhs`
- `PaperLib.LinearProgramming.exists_boxMax_rhs_lipschitz_solution`
- `PaperLib.LinearProgramming.boxMaxVal_sub_le_mul_of_ratio`

## References

- A. J. Hoffman, *On approximate solutions of systems of linear inequalities*, J. Res. Nat. Bur.
  Standards **49** (1952), 263–265, `doi:10.6028/jres.049.027`.
- O. L. Mangasarian and T.-H. Shiau, *Lipschitz continuity of solutions of linear inequalities,
  programs and complementarity problems*, SIAM J. Control Optim. **25** (1987), no. 3, 583–595.
* Jiashuo Jiang, Xiaocheng Li, Jiawei Zhang, *Online Stochastic Optimization with Wasserstein
  Based Non-stationarity*, arXiv:2012.06961 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace PaperLib.LinearProgramming

open _root_.LinearProgramming

/-! ### Uniform Hoffman error bound -/

section UniformHoffman

private theorem exists_norm_sum_smul_ge_of_linearIndependent {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : Finset ι) (a : ι → E)
    (hJ : LinearIndependent ℝ (fun j : J ↦ a j.val)) :
    ∃ c > 0, ∀ μ : ι → ℝ, Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ c * ‖∑ j ∈ J, μ j • a j‖ := by
  classical
  by_cases hne : J.Nonempty
  · have : Nonempty J := hne.to_subtype
    let T : EuclideanSpace ℝ J →L[ℝ] E := LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ ∑ j : J, w j • a j.val
        map_add' := fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
    have hT_inj : ∀ w : EuclideanSpace ℝ J, T w = 0 → w = 0 := fun w hw ↦ by
      ext j
      exact (Fintype.linearIndependent_iff.mp hJ) (fun k ↦ w k)
        (by simpa [T, Fintype.linearCombination_apply] using hw) j
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ J) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨j₀, hj₀⟩ (1 : ℝ), by simp [PiLp.norm_single]⟩
      (continuous_norm.comp T.continuous).continuousOn
    have hδ_pos : 0 < ‖T w₀‖ := norm_pos_iff.mpr fun h0 ↦ by
      have hw0 : w₀ = 0 := hT_inj w₀ h0
      rw [Metric.mem_sphere, hw0, dist_zero_right, norm_zero] at hw₀_mem
      norm_num at hw₀_mem
    refine ⟨‖T w₀‖⁻¹, inv_pos.mpr hδ_pos, fun μ ↦ ?_⟩
    let w : EuclideanSpace ℝ J := (WithLp.equiv 2 (J → ℝ)).symm fun j : J ↦ μ j.val
    have hw_norm : ‖w‖ = Real.sqrt (∑ j ∈ J, (μ j) ^ 2) := by
      rw [EuclideanSpace.norm_eq, ← Finset.sum_coe_sort J fun j ↦ (μ j) ^ 2]
      exact congrArg Real.sqrt <|
        Finset.sum_congr rfl fun _ _ ↦ by simp [w, Real.norm_eq_abs, sq_abs]
    have hTw : T w = ∑ j ∈ J, μ j • a j := Finset.sum_coe_sort J fun j ↦ μ j • a j
    rw [← hw_norm, ← hTw]
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hunit : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : EuclideanSpace ℝ J) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hwn_pos.ne']
      have hle : ‖T w₀‖ ≤ ‖w‖⁻¹ * ‖T w‖ := by
        simpa [map_smul, norm_smul, norm_inv, norm_norm] using hw₀_min hunit
      have hmul : ‖T w₀‖ * ‖w‖ ≤ ‖T w‖ := by
        have h := mul_le_mul_of_nonneg_right hle hwn_pos.le
        rwa [mul_comm (‖w‖⁻¹), mul_assoc, inv_mul_cancel₀ hwn_pos.ne', mul_one] at h
      calc ‖w‖ = ‖T w₀‖⁻¹ * (‖T w₀‖ * ‖w‖) := (inv_mul_cancel_left₀ hδ_pos.ne' _).symm
        _ ≤ ‖T w₀‖⁻¹ * ‖T w‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hδ_pos.le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun _ ↦ by simp [hne]⟩

/-- **Uniform Hoffman error bound (Hoffman 1952).** For any finite family of constraint normals
`a : ι → E` in a finite-dimensional real inner product space `E`, there exists a constant `C > 0`
depending only on `a` (independent of the right-hand side `b : ι → ℝ`) such that for every `b`
with nonempty half-space polyhedron `P = {x : E | ∀ i, ⟪a i, x⟫ ≤ b i}` and every `x : E`,
the distance from `x` to its Hilbert projection onto `P` is at most `C` times the `ℓ²` constraint
violation `√(∑ i, (max 0 (⟪a i, x⟫ - b i)) ^ 2)`. -/
theorem exists_uniform_hoffman_bound {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (a : ι → E) :
    ∃ C > 0, ∀ (b : ι → ℝ) (hne : ({x : E | ∀ i, ⟪a i, x⟫ ≤ b i}).Nonempty) (x : E),
      ‖x - GameTheory.hilbertProjection {x : E | ∀ i, ⟪a i, x⟫ ≤ b i} hne
        (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
        (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex x‖ ≤
        C * Real.sqrt (∑ i : ι, (max 0 (⟪a i, x⟫ - b i)) ^ 2) := by
  classical
  have hbound : ∀ J : Finset ι, ∃ cJ > 0,
      LinearIndependent ℝ (fun j : J ↦ a j.val) →
        ∀ μ : ι → ℝ, Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ cJ * ‖∑ j ∈ J, μ j • a j‖ := fun J ↦ by
    by_cases hJ : LinearIndependent ℝ (fun j : J ↦ a j.val)
    · obtain ⟨cJ, hcJ_pos, hcJ⟩ := exists_norm_sum_smul_ge_of_linearIndependent J a hJ
      exact ⟨cJ, hcJ_pos, fun _ ↦ hcJ⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hJ⟩
  choose cJ hcJ_pos hcJ using hbound
  let C : ℝ := 1 + ∑ J : Finset ι, cJ J
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun J _ ↦ (hcJ_pos J).le)
  have hcJ_le (J : Finset ι) : cJ J ≤ C := by
    have := Finset.single_le_sum (fun K _ ↦ (hcJ_pos K).le) (Finset.mem_univ J)
    linarith
  refine ⟨C, hC_pos, fun b hne x ↦ ?_⟩
  let P : Set E := {x : E | ∀ i, ⟪a i, x⟫ ≤ b i}
  have hP : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_halfspaceInter a b
  let p := GameTheory.hilbertProjection P hne hP.isClosed.isComplete hP.convex x
  have hp : p ∈ P := GameTheory.hilbertProjection_mem P hne hP.isClosed.isComplete hP.convex x
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hv_sum⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero a b hp
      fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero hne hP.isClosed.isComplete hP.convex
        x hy
  obtain ⟨J, μ, hJli, hμ_nonneg, _hμJ, hμ_supp, hvμ⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hv_sum
  have hμ_active (j : ι) : μ j * (⟪a j, p⟫ - b j) = 0 := by
    rcases (hp j).eq_or_lt with heq | hlt
    · simp [heq]
    · simp [hμ_supp j (hc₀_inact j hlt)]
  have hsq : ‖x - p‖ ^ 2 ≤
      C * ‖x - p‖ * Real.sqrt (∑ i : ι, (max 0 (⟪a i, x⟫ - b i)) ^ 2) := by
    have hinner : ‖x - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, x⟫ - b j) := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪x - p, x - p⟫ = ⟪∑ j ∈ J, μ j • a j, x - p⟫ by rw [hvμ], sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, inner_sub_right]; linarith [hμ_active j]
    have hmu_bound : Real.sqrt (∑ j ∈ J, (μ j) ^ 2) ≤ C * ‖x - p‖ :=
      (hcJ J hJli μ).trans <| by
        rw [← hvμ]; exact mul_le_mul_of_nonneg_right (hcJ_le J) (norm_nonneg _)
    calc ‖x - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, x⟫ - b j) := hinner
      _ ≤ ∑ j ∈ J, μ j * max 0 (⟪a j, x⟫ - b j) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hμ_nonneg j)
      _ ≤ Real.sqrt (∑ j ∈ J, (μ j) ^ 2) *
            Real.sqrt (∑ j ∈ J, (max 0 (⟪a j, x⟫ - b j)) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt J μ (fun j ↦ max 0 (⟪a j, x⟫ - b j))
      _ ≤ (C * ‖x - p‖) * Real.sqrt (∑ i : ι, (max 0 (⟪a i, x⟫ - b i)) ^ 2) :=
          mul_le_mul hmu_bound
            (Real.sqrt_le_sqrt (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _))
            (Real.sqrt_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg _))
  by_cases h0 : ‖x - p‖ = 0
  · rw [h0]; exact mul_nonneg hC_pos.le (Real.sqrt_nonneg _)
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

end UniformHoffman

/-! ### Box-constrained maximization linear programs -/

section BoxMaxLP

variable {m n : Type*}

/-- Feasibility for a box-constrained maximization linear program: `A *ᵥ z ≤ c` and
`0 ≤ z j ≤ h j` for every coordinate `j`. -/
@[expose]
def boxMaxFeasible [Fintype n] (A : Matrix m n ℝ) (c : m → ℝ) (h z : n → ℝ) : Prop :=
  (∀ i, (A *ᵥ z) i ≤ c i) ∧ (∀ j, 0 ≤ z j) ∧ (∀ j, z j ≤ h j)

/-- Definitional unfolding of `PaperLib.LinearProgramming.boxMaxFeasible`. -/
lemma boxMaxFeasible_def [Fintype n] (A : Matrix m n ℝ) (c : m → ℝ) (h z : n → ℝ) :
    boxMaxFeasible A c h z =
      ((∀ i, (A *ᵥ z) i ≤ c i) ∧ (∀ j, 0 ≤ z j) ∧ (∀ j, z j ≤ h j)) :=
  rfl

/-- Characterization of `PaperLib.LinearProgramming.boxMaxFeasible`. -/
@[grind =]
lemma boxMaxFeasible_iff [Fintype n] {A : Matrix m n ℝ} {c : m → ℝ} {h z : n → ℝ} :
    boxMaxFeasible A c h z ↔ (∀ i, (A *ᵥ z) i ≤ c i) ∧ (∀ j, 0 ≤ z j) ∧ (∀ j, z j ≤ h j) :=
  Iff.rfl

/-- A box-LP feasible vector satisfies the resource capacity constraints `A *ᵥ z ≤ c`. -/
theorem boxMaxFeasible.mulVec_le [Fintype n] {A : Matrix m n ℝ} {c : m → ℝ} {h z : n → ℝ}
    (hz : boxMaxFeasible A c h z) (i : m) : (A *ᵥ z) i ≤ c i :=
  hz.1 i

/-- Every coordinate of a box-LP feasible vector is nonnegative. -/
theorem boxMaxFeasible.nonneg [Fintype n] {A : Matrix m n ℝ} {c : m → ℝ} {h z : n → ℝ}
    (hz : boxMaxFeasible A c h z) (j : n) : 0 ≤ z j :=
  hz.2.1 j

/-- Every coordinate of a box-LP feasible vector obeys its box upper bound. -/
theorem boxMaxFeasible.le_upper [Fintype n] {A : Matrix m n ℝ} {c : m → ℝ} {h z : n → ℝ}
    (hz : boxMaxFeasible A c h z) (j : n) : z j ≤ h j :=
  hz.2.2 j

/-- The zero vector is feasible whenever capacities `c` and box upper bounds `h` are nonnegative. -/
theorem boxMaxFeasible_zero [Fintype n] {A : Matrix m n ℝ} {c : m → ℝ} {h : n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hh : ∀ j, 0 ≤ h j) : boxMaxFeasible A c h 0 :=
  ⟨fun i ↦ by simpa using hc i, fun _ ↦ le_rfl, hh⟩

/-- Optimality for a box-constrained maximization linear program: `z` is box-LP feasible and
maximizes `r ⬝ᵥ z` over all box-LP feasible vectors. -/
@[expose]
def boxMaxOptimal [Fintype n] (A : Matrix m n ℝ) (r : n → ℝ) (c : m → ℝ) (h z : n → ℝ) : Prop :=
  boxMaxFeasible A c h z ∧ ∀ z', boxMaxFeasible A c h z' → r ⬝ᵥ z' ≤ r ⬝ᵥ z

/-- Definitional unfolding of `PaperLib.LinearProgramming.boxMaxOptimal`. -/
lemma boxMaxOptimal_def [Fintype n] (A : Matrix m n ℝ) (r : n → ℝ) (c : m → ℝ) (h z : n → ℝ) :
    boxMaxOptimal A r c h z =
      (boxMaxFeasible A c h z ∧ ∀ z', boxMaxFeasible A c h z' → r ⬝ᵥ z' ≤ r ⬝ᵥ z) :=
  rfl

/-- Characterization of `PaperLib.LinearProgramming.boxMaxOptimal`. -/
@[grind =]
lemma boxMaxOptimal_iff [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ} {c : m → ℝ} {h z : n → ℝ} :
    boxMaxOptimal A r c h z ↔
      boxMaxFeasible A c h z ∧ ∀ z', boxMaxFeasible A c h z' → r ⬝ᵥ z' ≤ r ⬝ᵥ z :=
  Iff.rfl

/-- An optimal solution of a box-constrained LP is feasible. -/
theorem boxMaxOptimal.feasible [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ} {c : m → ℝ}
    {h z : n → ℝ} (hz : boxMaxOptimal A r c h z) : boxMaxFeasible A c h z :=
  hz.1

/-- An optimal solution of a box-constrained LP achieves objective at least that of any feasible
vector. -/
theorem boxMaxOptimal.le_of_feasible [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ} {c : m → ℝ}
    {h z z' : n → ℝ} (hz : boxMaxOptimal A r c h z) (hz' : boxMaxFeasible A c h z') :
    r ⬝ᵥ z' ≤ r ⬝ᵥ z :=
  hz.2 z' hz'

/-- The optimal value of the box-constrained maximization LP `max {r ⬝ᵥ z | A *ᵥ z ≤ c, 0 ≤ z ≤ h}`,
defined as the real supremum of the objective image over feasible vectors. -/
@[expose]
noncomputable def boxMaxVal [Fintype n] (A : Matrix m n ℝ) (r : n → ℝ) (c : m → ℝ)
    (h : n → ℝ) : ℝ :=
  sSup ((fun z ↦ r ⬝ᵥ z) '' {z | boxMaxFeasible A c h z})

/-- Definitional unfolding of `PaperLib.LinearProgramming.boxMaxVal`. -/
lemma boxMaxVal_def [Fintype n] (A : Matrix m n ℝ) (r : n → ℝ) (c : m → ℝ) (h : n → ℝ) :
    boxMaxVal A r c h = sSup ((fun z ↦ r ⬝ᵥ z) '' {z | boxMaxFeasible A c h z}) :=
  rfl

/-- The feasible region `{z | boxMaxFeasible A c h z}` is compact in the product topology on
`n → ℝ`. -/
theorem isCompact_boxMaxFeasible [Fintype n] (A : Matrix m n ℝ) (c : m → ℝ) (h : n → ℝ) :
    IsCompact {z : n → ℝ | boxMaxFeasible A c h z} := by
  have hbox : IsCompact (Set.univ.pi fun j : n ↦ Set.Icc (0 : ℝ) (h j)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {z : n → ℝ | ∀ i, (A *ᵥ z) i ≤ c i} := by
    have heq : {z : n → ℝ | ∀ i, (A *ᵥ z) i ≤ c i} =
        ⋂ i : m, {z : n → ℝ | (A *ᵥ z) i ≤ c i} := by ext z; simp
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
    change Continuous fun z : n → ℝ ↦ ∑ j : n, A i j * z j
    fun_prop
  have hset : {z : n → ℝ | boxMaxFeasible A c h z} =
      (Set.univ.pi fun j : n ↦ Set.Icc (0 : ℝ) (h j)) ∩ {z : n → ℝ | ∀ i, (A *ᵥ z) i ≤ c i} := by
    ext z
    simp only [Set.mem_ofPred_eq, boxMaxFeasible_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, forall_true_left]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun j ↦ ⟨h2 j, h3 j⟩, h1⟩,
      fun ⟨h23, h1⟩ ↦ ⟨h1, fun j ↦ (h23 j).1, fun j ↦ (h23 j).2⟩⟩
  rw [hset]
  exact hbox.inter_right hclosed

/-- Every nonempty box-constrained maximization LP attains an optimal solution. -/
theorem exists_boxMaxOptimal_of_nonempty [Fintype n] {A : Matrix m n ℝ} (r : n → ℝ)
    {c : m → ℝ} {h : n → ℝ} (hfeas : ∃ z, boxMaxFeasible A c h z) :
    ∃ z : n → ℝ, boxMaxOptimal A r c h z := by
  have hcont : Continuous fun z : n → ℝ ↦ r ⬝ᵥ z := by
    change Continuous fun z : n → ℝ ↦ ∑ j : n, r j * z j
    fun_prop
  obtain ⟨z, hz_mem, hz_max⟩ :=
    (isCompact_boxMaxFeasible A c h).exists_isMaxOn hfeas hcont.continuousOn
  exact ⟨z, hz_mem, fun z' hz' ↦ hz_max hz'⟩

/-- Whenever `c ≥ 0` and `h ≥ 0`, the box-constrained maximization LP attains an optimal
solution. -/
theorem exists_boxMaxOptimal [Fintype n] {A : Matrix m n ℝ} (r : n → ℝ) {c : m → ℝ} {h : n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hh : ∀ j, 0 ≤ h j) : ∃ z : n → ℝ, boxMaxOptimal A r c h z :=
  exists_boxMaxOptimal_of_nonempty r ⟨0, boxMaxFeasible_zero hc hh⟩

/-- The objective value of any optimal box-LP solution equals `boxMaxVal A r c h`. -/
theorem boxMaxOptimal.dotProduct_eq_boxMaxVal [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ}
    {c : m → ℝ} {h z : n → ℝ} (hz : boxMaxOptimal A r c h z) :
    r ⬝ᵥ z = boxMaxVal A r c h :=
  (show IsGreatest ((fun z' ↦ r ⬝ᵥ z') '' {z' | boxMaxFeasible A c h z'}) (r ⬝ᵥ z) from
    ⟨⟨z, hz.1, rfl⟩, by rintro _ ⟨z', hz', rfl⟩; exact hz.2 z' hz'⟩).csSup_eq.symm

/-- Every feasible box-LP vector has objective value at most `boxMaxVal A r c h`. -/
theorem dotProduct_le_boxMaxVal [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ}
    {c : m → ℝ} {h z : n → ℝ} (hz : boxMaxFeasible A c h z) :
    r ⬝ᵥ z ≤ boxMaxVal A r c h := by
  obtain ⟨zStar, hzStar⟩ := exists_boxMaxOptimal_of_nonempty r ⟨z, hz⟩
  rw [← hzStar.dotProduct_eq_boxMaxVal]
  exact hzStar.2 z hz

/-- Monotonicity of `boxMaxVal` in the capacity vector `c` (assuming the smaller program is
feasible). -/
theorem boxMaxVal_mono_c [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ} {c c' : m → ℝ} {h : n → ℝ}
    (hfeas : ∃ z, boxMaxFeasible A c h z) (hcc' : ∀ i, c i ≤ c' i) :
    boxMaxVal A r c h ≤ boxMaxVal A r c' h := by
  obtain ⟨z, hz⟩ := exists_boxMaxOptimal_of_nonempty r hfeas
  rw [← hz.dotProduct_eq_boxMaxVal]
  exact dotProduct_le_boxMaxVal ⟨fun i ↦ (hz.1.1 i).trans (hcc' i), hz.1.2.1, hz.1.2.2⟩

/-- Monotonicity of `boxMaxVal` in the box upper bound vector `h` (assuming the smaller program is
feasible). -/
theorem boxMaxVal_mono_h [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ} {c : m → ℝ} {h h' : n → ℝ}
    (hfeas : ∃ z, boxMaxFeasible A c h z) (hhh' : ∀ j, h j ≤ h' j) :
    boxMaxVal A r c h ≤ boxMaxVal A r c h' := by
  obtain ⟨z, hz⟩ := exists_boxMaxOptimal_of_nonempty r hfeas
  rw [← hz.dotProduct_eq_boxMaxVal]
  exact dotProduct_le_boxMaxVal ⟨hz.1.1, hz.1.2.1, fun j ↦ (hz.1.2.2 j).trans (hhh' j)⟩

/-- `gcongr`-compatible monotonicity of `boxMaxVal` in the capacity vector `c`. -/
@[gcongr]
theorem boxMaxVal_le_boxMaxVal_of_le_c [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ}
    {c c' : m → ℝ} {h : n → ℝ} (hfeas : ∃ z, boxMaxFeasible A c h z) (hcc' : c ≤ c') :
    boxMaxVal A r c h ≤ boxMaxVal A r c' h :=
  boxMaxVal_mono_c hfeas hcc'

/-- `gcongr`-compatible monotonicity of `boxMaxVal` in the box upper bound vector `h`. -/
@[gcongr]
theorem boxMaxVal_le_boxMaxVal_of_le_h [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ}
    {c : m → ℝ} {h h' : n → ℝ} (hfeas : ∃ z, boxMaxFeasible A c h z) (hhh' : h ≤ h') :
    boxMaxVal A r c h ≤ boxMaxVal A r c h' :=
  boxMaxVal_mono_h hfeas hhh'

/-- The box-LP optimal value vanishes identically when the reward vector is zero. -/
@[simp]
theorem boxMaxVal_zero_reward [Fintype n] (A : Matrix m n ℝ) (c : m → ℝ) (h : n → ℝ) :
    boxMaxVal A 0 c h = 0 := by
  by_cases hfeas : ∃ z, boxMaxFeasible A c h z
  · obtain ⟨z, hz⟩ := exists_boxMaxOptimal_of_nonempty 0 hfeas
    simpa using hz.dotProduct_eq_boxMaxVal.symm
  · have hemp : {z | boxMaxFeasible A c h z} = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
      hfeas ⟨z, hz⟩
    rw [boxMaxVal_def, hemp, Set.image_empty, Real.sSup_empty]

/-- The box-LP optimal value vanishes when the variable index type is empty. -/
@[simp]
theorem boxMaxVal_empty [Fintype n] [IsEmpty n] (A : Matrix m n ℝ) (r : n → ℝ) (c : m → ℝ)
    (h : n → ℝ) : boxMaxVal A r c h = 0 := by
  have hr : r = 0 := Subsingleton.elim r 0
  subst hr
  exact boxMaxVal_zero_reward A c h

/-- Whenever `c ≥ 0` and `h ≥ 0`, the box-LP optimal value is nonnegative. -/
theorem boxMaxVal_nonneg [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ} {c : m → ℝ} {h : n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hh : ∀ j, 0 ≤ h j) : 0 ≤ boxMaxVal A r c h := by
  simpa using dotProduct_le_boxMaxVal (r := r) (boxMaxFeasible_zero hc hh)

/-- Positive homogeneity of `boxMaxVal` in the reward vector `r` when feasible. -/
theorem boxMaxVal_smul_nonneg [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ} {c : m → ℝ}
    {h : n → ℝ} (hfeas : ∃ z, boxMaxFeasible A c h z) {t : ℝ} (ht : 0 ≤ t) :
    boxMaxVal A (t • r) c h = t * boxMaxVal A r c h := by
  obtain ⟨z, hz⟩ := exists_boxMaxOptimal_of_nonempty r hfeas
  have hz_smul : boxMaxOptimal A (t • r) c h z := by
    refine ⟨hz.1, fun z' hz' ↦ ?_⟩
    simp only [smul_eq_mul, smul_dotProduct]
    exact mul_le_mul_of_nonneg_left (hz.2 z' hz') ht
  rw [← hz_smul.dotProduct_eq_boxMaxVal, ← hz.dotProduct_eq_boxMaxVal, smul_dotProduct,
    smul_eq_mul]

/-- **Lagrangian weak duality for box-constrained LPs (primal point form)**: for any feasible `z`
and any nonnegative dual multiplier `p : m → ℝ`,
`r ⬝ᵥ z ≤ c ⬝ᵥ p + ∑ j, h j * max 0 (r j - (Aᵀ *ᵥ p) j)`. -/
theorem dotProduct_le_of_dual [Fintype m] [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ}
    {c : m → ℝ} {h z : n → ℝ} {p : m → ℝ}
    (hz : boxMaxFeasible A c h z) (hp : ∀ i, 0 ≤ p i) :
    r ⬝ᵥ z ≤ c ⬝ᵥ p + ∑ j : n, h j * max 0 (r j - (Aᵀ *ᵥ p) j) := by
  have hsplit : r ⬝ᵥ z = (A *ᵥ z) ⬝ᵥ p + (r - Aᵀ *ᵥ p) ⬝ᵥ z := by
    have hswap : (Aᵀ *ᵥ p) ⬝ᵥ z = (A *ᵥ z) ⬝ᵥ p := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
    rw [sub_dotProduct, hswap]; ring
  have h1 : (A *ᵥ z) ⬝ᵥ p ≤ c ⬝ᵥ p :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hz.1 i) (hp i)
  have h2 : (r - Aᵀ *ᵥ p) ⬝ᵥ z ≤ ∑ j : n, h j * max 0 (r j - (Aᵀ *ᵥ p) j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc (r j - (Aᵀ *ᵥ p) j) * z j
        ≤ max 0 (r j - (Aᵀ *ᵥ p) j) * z j :=
          mul_le_mul_of_nonneg_right (le_max_right 0 _) (hz.2.1 j)
      _ ≤ max 0 (r j - (Aᵀ *ᵥ p) j) * h j :=
          mul_le_mul_of_nonneg_left (hz.2.2 j) (le_max_left 0 _)
      _ = h j * max 0 (r j - (Aᵀ *ᵥ p) j) := mul_comm _ _
  linarith

/-- **Lagrangian weak duality for box-constrained LPs (optimal-value form)**: for any feasible
box-constrained LP and any nonnegative multiplier `p : m → ℝ`,
`boxMaxVal A r c h ≤ c ⬝ᵥ p + ∑ j, h j * max 0 (r j - (Aᵀ *ᵥ p) j)`. -/
theorem boxMaxVal_le_of_dual [Fintype m] [Fintype n] {A : Matrix m n ℝ} {r : n → ℝ}
    {c : m → ℝ} {h : n → ℝ} {p : m → ℝ}
    (hfeas : ∃ z, boxMaxFeasible A c h z) (hp : ∀ i, 0 ≤ p i) :
    boxMaxVal A r c h ≤ c ⬝ᵥ p + ∑ j : n, h j * max 0 (r j - (Aᵀ *ᵥ p) j) := by
  obtain ⟨z, hz⟩ := exists_boxMaxOptimal_of_nonempty r hfeas
  rw [← hz.dotProduct_eq_boxMaxVal]
  exact dotProduct_le_of_dual hz.1 hp

/-- **Strong Lagrangian duality for box-constrained LPs**: every feasible box-constrained
maximization LP admits a nonnegative dual multiplier `p : m → ℝ` achieving zero duality gap
`c ⬝ᵥ p + ∑ j, h j * max 0 (r j - (Aᵀ *ᵥ p) j) = boxMaxVal A r c h`. -/
theorem exists_boxMax_dual_opt [Fintype m] [Fintype n] {A : Matrix m n ℝ} (r : n → ℝ)
    {c : m → ℝ} {h : n → ℝ} (hfeas : ∃ z, boxMaxFeasible A c h z) :
    ∃ p : m → ℝ, (∀ i, 0 ≤ p i) ∧
      c ⬝ᵥ p + ∑ j : n, h j * max 0 (r j - (Aᵀ *ᵥ p) j) = boxMaxVal A r c h := by
  classical
  let M : Matrix n (m ⊕ n) ℝ := Matrix.of fun j k ↦
    match k with
    | .inl i => A i j
    | .inr j' => if j = j' then 1 else 0
  let d : m ⊕ n → ℝ := Sum.elim c h
  have hM_mul (w : m ⊕ n → ℝ) (j : n) :
      (M *ᵥ w) j = (Aᵀ *ᵥ fun i ↦ w (.inl i)) j + w (.inr j) := by
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hMT_mul (z : n → ℝ) :
      (∀ k, (Mᵀ *ᵥ z) k ≤ d k) ↔ (∀ i, (A *ᵥ z) i ≤ c i) ∧ (∀ j, z j ≤ h j) := by
    rw [Sum.forall]
    refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_) <;>
      simp [M, d, Matrix.mulVec, dotProduct]
  have hP : ∃ w : m ⊕ n → ℝ, IsIneqPrimalFeasible M r w := by
    refine ⟨Sum.elim 0 (fun j ↦ max 0 (r j)), fun j ↦ ?_, Sum.rec (fun _ ↦ le_rfl) fun j ↦ ?_⟩
    · rw [hM_mul]
      change r j ≤ (Aᵀ *ᵥ (0 : m → ℝ)) j + max 0 (r j)
      simp
    · exact le_max_left 0 (r j)
  obtain ⟨z₀, hz₀⟩ := hfeas
  have hD : ∃ z : n → ℝ, IsIneqDualFeasible M d z :=
    ⟨z₀, (hMT_mul z₀).mpr ⟨hz₀.1, hz₀.2.2⟩, hz₀.2.1⟩
  obtain ⟨wStar, zStar, hwStar, hzStar, hEq⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  let p : m → ℝ := fun i ↦ wStar (.inl i)
  let u : n → ℝ := fun j ↦ wStar (.inr j)
  have hp : ∀ i, 0 ≤ p i := fun i ↦ hwStar.isIneqPrimalFeasible.nonneg (.inl i)
  have hu : ∀ j, 0 ≤ u j := fun j ↦ hwStar.isIneqPrimalFeasible.nonneg (.inr j)
  have hbox_opt : boxMaxOptimal A r c h zStar := by
    have hfeas_zStar : boxMaxFeasible A c h zStar := by
      have h12 := (hMT_mul zStar).mp hzStar.isIneqDualFeasible.le
      exact ⟨h12.1, hzStar.isIneqDualFeasible.nonneg, h12.2⟩
    refine ⟨hfeas_zStar, fun z' hz' ↦
      hzStar.dotProduct_le ⟨(hMT_mul z').mpr ⟨hz'.1, hz'.2.2⟩, hz'.2.1⟩⟩
  have hle : c ⬝ᵥ p + ∑ j : n, h j * max 0 (r j - (Aᵀ *ᵥ p) j) ≤ boxMaxVal A r c h := by
    have hsum_le : ∑ j : n, h j * max 0 (r j - (Aᵀ *ᵥ p) j) ≤ h ⬝ᵥ u := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj_h : 0 ≤ h j := (hz₀.2.1 j).trans (hz₀.2.2 j)
      have hj_r : r j ≤ (Aᵀ *ᵥ p) j + u j := by
        simpa [p, u, hM_mul] using hwStar.isIneqPrimalFeasible.le_mulVec j
      exact mul_le_mul_of_nonneg_left (max_le (hu j) (by linarith)) hj_h
    have hd_eq : d ⬝ᵥ wStar = c ⬝ᵥ p + h ⬝ᵥ u := by
      simp [d, p, u, dotProduct, Fintype.sum_sum_type]
    rw [← hbox_opt.dotProduct_eq_boxMaxVal, ← hEq, hd_eq]
    linarith
  exact ⟨p, hp, le_antisymm hle (boxMaxVal_le_of_dual ⟨z₀, hz₀⟩ hp)⟩

/-- **One-sided Lipschitz bound for `boxMaxVal` in the box upper bounds**: for entrywise
nonnegative `A` and nonnegative `c, h, h'`,
`boxMaxVal A r c h - boxMaxVal A r c h' ≤ (∑ j, |r j|) * ‖h - h'‖_∞`. -/
theorem boxMaxVal_sub_le_of_nonneg [Fintype n] {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (r : n → ℝ) {c : m → ℝ} {h h' : n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hh : ∀ j, 0 ≤ h j) (hh' : ∀ j, 0 ≤ h' j) :
    boxMaxVal A r c h - boxMaxVal A r c h' ≤
      (∑ j : n, |r j|) * ((Finset.univ.sup fun j ↦ ‖h j - h' j‖₊ : NNReal) : ℝ) := by
  obtain ⟨w, hw⟩ := exists_boxMaxOptimal r hc hh
  let w' : n → ℝ := fun j ↦ min (w j) (h' j)
  have hw'_feas : boxMaxFeasible A c h' w' := by
    refine ⟨fun i ↦ ?_, fun j ↦ le_min (hw.1.2.1 j) (hh' j), fun j ↦ min_le_right _ _⟩
    exact (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (min_le_left (w j) (h' j)) (hA i j)).trans (hw.1.1 i)
  have hval' : r ⬝ᵥ w' ≤ boxMaxVal A r c h' := dotProduct_le_boxMaxVal hw'_feas
  let M : ℝ := ((Finset.univ.sup fun j ↦ ‖h j - h' j‖₊ : NNReal) : ℝ)
  have hdiff : r ⬝ᵥ w - r ⬝ᵥ w' ≤ (∑ j : n, |r j|) * M := by
    rw [Finset.sum_mul, ← dotProduct_sub]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsub_nonneg : 0 ≤ w j - w' j := sub_nonneg.mpr (min_le_left _ _)
    have hsub_le_abs : w j - w' j ≤ |h j - h' j| := by
      rcases le_total (w j) (h' j) with hle | hle
      · simp [w', min_eq_left hle]
      · have : w j - h' j ≤ h j - h' j := sub_le_sub_right (hw.1.2.2 j) _
        simpa [w', min_eq_right hle] using this.trans (le_abs_self _)
    have habs_le_M : |h j - h' j| ≤ M := by
      have hsup : ‖h j - h' j‖₊ ≤ Finset.univ.sup fun j' ↦ ‖h j' - h' j'‖₊ :=
        Finset.le_sup (f := fun j' ↦ ‖h j' - h' j'‖₊) (Finset.mem_univ j)
      simpa [M, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hsup
    calc r j * (w j - w' j) ≤ |r j| * (w j - w' j) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hsub_nonneg
      _ ≤ |r j| * M := mul_le_mul_of_nonneg_left (hsub_le_abs.trans habs_le_M) (abs_nonneg _)
  linarith [hw.dotProduct_eq_boxMaxVal]

/-- **Lipschitz continuity of `boxMaxVal` in the box upper bounds**: for entrywise nonnegative `A`
and nonnegative `c, h, h'`,
`|boxMaxVal A r c h - boxMaxVal A r c h'| ≤ (∑ j, |r j|) * ‖h - h'‖_∞`. -/
theorem boxMaxVal_lipschitz_rhs [Fintype n] {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (r : n → ℝ) {c : m → ℝ} {h h' : n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hh : ∀ j, 0 ≤ h j) (hh' : ∀ j, 0 ≤ h' j) :
    |boxMaxVal A r c h - boxMaxVal A r c h'| ≤
      (∑ j : n, |r j|) * ((Finset.univ.sup fun j ↦ ‖h j - h' j‖₊ : NNReal) : ℝ) := by
  have hrev : ((Finset.univ.sup fun j ↦ ‖h' j - h j‖₊ : NNReal) : ℝ) =
      ((Finset.univ.sup fun j ↦ ‖h j - h' j‖₊ : NNReal) : ℝ) := by
    congr 1
    refine Finset.sup_congr rfl fun j _ ↦ ?_
    ext
    simp [Real.norm_eq_abs, abs_sub_comm]
  refine abs_sub_le_iff.mpr ⟨boxMaxVal_sub_le_of_nonneg hA r hc hh hh', ?_⟩
  simpa only [hrev] using boxMaxVal_sub_le_of_nonneg hA r hc hh' hh

end BoxMaxLP

/-! ### Mangasarian–Shiau solution sensitivity and capacity ratio bound -/

section RhsSensitivity

variable {m n : Type*}

/-- **Mangasarian–Shiau (1987) right-hand-side solution sensitivity for box-constrained LPs.**
For any entrywise nonnegative matrix `A : Matrix m n ℝ` and reward vector `r : n → ℝ`, there
exists a constant `α > 0` depending only on `A` and `r` (independent of `c, h, h'`) such that for
all nonnegative `c, h, h'` and every optimal solution `zHat` of `(A, r, c, h')`, there exists an
optimal solution `zStar` of `(A, r, c, h)` satisfying
`∀ j, |zStar j - zHat j| ≤ α * ‖h - h'‖_∞`. -/
theorem exists_boxMax_rhs_lipschitz_solution [Finite m] [Fintype n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (r : n → ℝ) :
    ∃ α > 0, ∀ (c : m → ℝ) (h h' zHat : n → ℝ),
      (∀ i, 0 ≤ c i) → (∀ j, 0 ≤ h j) → (∀ j, 0 ≤ h' j) →
      boxMaxOptimal A r c h' zHat →
      ∃ zStar : n → ℝ, boxMaxOptimal A r c h zStar ∧
        ∀ j, |zStar j - zHat j| ≤
          α * ((Finset.univ.sup fun j' ↦ ‖h j' - h' j'‖₊ : NNReal) : ℝ) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  let toE : (n → ℝ) → EuclideanSpace ℝ n := (WithLp.equiv 2 (n → ℝ)).symm
  let fromE : EuclideanSpace ℝ n → (n → ℝ) := WithLp.equiv 2 (n → ℝ)
  have hinner_toE (u : n → ℝ) (x : EuclideanSpace ℝ n) : ⟪toE u, x⟫ = u ⬝ᵥ fromE x := by
    simp [toE, fromE, PiLp.inner_apply, dotProduct, mul_comm]
  -- Step 1: Fix a uniform Hoffman constant `C > 0` depending only on `(A, r)`.
  let a : m ⊕ n ⊕ n ⊕ Unit → EuclideanSpace ℝ n :=
    Sum.elim (fun i ↦ toE fun j ↦ A i j)
      (Sum.elim (fun j ↦ -EuclideanSpace.single j (1 : ℝ))
        (Sum.elim (fun j ↦ EuclideanSpace.single j (1 : ℝ))
          (fun _ ↦ toE (-r))))
  obtain ⟨C, hC_pos, hHoff⟩ := exists_uniform_hoffman_bound a
  let R : ℝ := ∑ j : n, |r j|
  let K : ℝ := Real.sqrt (1 + (Fintype.card n : ℝ) + R ^ 2)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C * K, mul_pos hC_pos hK_pos, fun c h h' zHat hc hh hh' hzHat ↦ ?_⟩
  -- Step 2: Express the optimal solution set under `(c, h)` as a polyhedron `P` and project `zHat`.
  let b : m ⊕ n ⊕ n ⊕ Unit → ℝ :=
    Sum.elim c (Sum.elim (fun _ ↦ 0) (Sum.elim h (fun _ ↦ -boxMaxVal A r c h)))
  let P : Set (EuclideanSpace ℝ n) := {x | ∀ idx, ⟪a idx, x⟫ ≤ b idx}
  have hmem_P (x : EuclideanSpace ℝ n) : x ∈ P ↔ boxMaxOptimal A r c h (fromE x) := by
    simp only [P, Set.mem_ofPred_eq, Sum.forall, a, b, Sum.elim_inl, Sum.elim_inr,
      hinner_toE, inner_neg_left, EuclideanSpace.inner_single_left, map_one, one_mul,
      neg_nonpos, neg_dotProduct, neg_le_neg_iff]
    change ((∀ i, (A *ᵥ fromE x) i ≤ c i) ∧ (∀ j, 0 ≤ fromE x j) ∧ (∀ j, fromE x j ≤ h j) ∧
        ∀ _ : Unit, boxMaxVal A r c h ≤ r ⬝ᵥ fromE x) ↔ _
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, fun z' hz' ↦
        (dotProduct_le_boxMaxVal hz').trans (h4 ())⟩,
      fun hopt ↦ ⟨hopt.1.1, hopt.1.2.1, hopt.1.2.2, fun _ ↦ hopt.dotProduct_eq_boxMaxVal.ge⟩⟩
  obtain ⟨z₀, hz₀⟩ := exists_boxMaxOptimal r hc hh
  have hne : P.Nonempty := ⟨toE z₀, (hmem_P (toE z₀)).mpr hz₀⟩
  have hP : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_halfspaceInter a b
  let p := GameTheory.hilbertProjection P hne hP.isClosed.isComplete hP.convex (toE zHat)
  have hp_opt : boxMaxOptimal A r c h (fromE p) :=
    (hmem_P p).mp (GameTheory.hilbertProjection_mem P hne hP.isClosed.isComplete hP.convex _)
  refine ⟨fromE p, hp_opt, fun j ↦ ?_⟩
  -- Step 3: Bound the `ℓ²` constraint violation of `zHat` against `P` in terms of `‖h - h'‖_∞`.
  let M : ℝ := ((Finset.univ.sup fun j' ↦ ‖h j' - h' j'‖₊ : NNReal) : ℝ)
  have hM_nonneg : 0 ≤ M := NNReal.coe_nonneg _
  have hviol : ∑ idx : m ⊕ n ⊕ n ⊕ Unit, (max 0 (⟪a idx, toE zHat⟫ - b idx)) ^ 2 ≤
      (1 + (Fintype.card n : ℝ) + R ^ 2) * M ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_unique (ι := Unit)]
    have h1 : ∑ i : m, (max 0 (⟪a (.inl i), toE zHat⟫ - b (.inl i))) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hinner : ⟪a (.inl i), toE zHat⟫ = (A *ᵥ zHat) i := by
          simpa [a, fromE, toE, Matrix.mulVec] using hinner_toE (fun j ↦ A i j) (toE zHat)
        have hi : (A *ᵥ zHat) i - c i ≤ 0 := sub_nonpos.mpr (hzHat.1.1 i)
        simp [b, hinner, max_eq_left hi]
    have h2 : ∑ k : n, (max 0 (⟪a (.inr (.inl k)), toE zHat⟫ - b (.inr (.inl k)))) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk : -zHat k ≤ 0 := neg_nonpos.mpr (hzHat.1.2.1 k)
        simp [a, b, toE, EuclideanSpace.inner_single_left, max_eq_left hk]
    have h3 : ∑ k : n, (max 0 (⟪a (.inr (.inr (.inl k))), toE zHat⟫ -
        b (.inr (.inr (.inl k))))) ^ 2 ≤ (Fintype.card n : ℝ) * M ^ 2 := by
      calc ∑ k : n, (max 0 (⟪a (.inr (.inr (.inl k))), toE zHat⟫ -
              b (.inr (.inr (.inl k))))) ^ 2
          ≤ ∑ _k : n, M ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            have hk_le : zHat k - h k ≤ M := by
              have hsup : ‖h k - h' k‖₊ ≤ Finset.univ.sup fun j' ↦ ‖h j' - h' j'‖₊ :=
                Finset.le_sup (f := fun j' ↦ ‖h j' - h' j'‖₊) (Finset.mem_univ k)
              have habs : |h k - h' k| ≤ M := by
                simpa [M, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hsup
              linarith [hzHat.1.2.2 k, neg_le_abs (h k - h' k)]
            have hmax : max 0 (zHat k - h k) ≤ M := max_le hM_nonneg hk_le
            simpa [a, b, toE, EuclideanSpace.inner_single_left] using
              pow_le_pow_left₀ (le_max_left 0 _) hmax 2
        _ = (Fintype.card n : ℝ) * M ^ 2 := by simp
    have h4 : (max 0 (⟪a (.inr (.inr (.inr ()))), toE zHat⟫ -
        b (.inr (.inr (.inr ()))))) ^ 2 ≤ R ^ 2 * M ^ 2 := by
      have hval_diff : ⟪a (.inr (.inr (.inr ()))), toE zHat⟫ -
          b (.inr (.inr (.inr ()))) = boxMaxVal A r c h - boxMaxVal A r c h' := by
        simp only [a, b, Sum.elim_inr, hinner_toE, fromE, toE, Equiv.apply_symm_apply,
          neg_dotProduct, hzHat.dotProduct_eq_boxMaxVal]
        ring
      rw [hval_diff]
      have hlip : boxMaxVal A r c h - boxMaxVal A r c h' ≤ R * M :=
        boxMaxVal_sub_le_of_nonneg hA r hc hh hh'
      have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hmax : max 0 (boxMaxVal A r c h - boxMaxVal A r c h') ≤ R * M :=
        max_le (mul_nonneg hR_nonneg hM_nonneg) hlip
      calc (max 0 (boxMaxVal A r c h - boxMaxVal A r c h')) ^ 2
          ≤ (R * M) ^ 2 := pow_le_pow_left₀ (le_max_left 0 _) hmax 2
        _ = R ^ 2 * M ^ 2 := mul_pow R M 2
    nlinarith [sq_nonneg M]
  -- Step 4: Conclude coordinatewise distance via the uniform Hoffman bound.
  have hsqrt : Real.sqrt (∑ idx : m ⊕ n ⊕ n ⊕ Unit,
      (max 0 (⟪a idx, toE zHat⟫ - b idx)) ^ 2) ≤ K * M := by
    calc Real.sqrt (∑ idx : m ⊕ n ⊕ n ⊕ Unit, (max 0 (⟪a idx, toE zHat⟫ - b idx)) ^ 2)
        ≤ Real.sqrt ((1 + (Fintype.card n : ℝ) + R ^ 2) * M ^ 2) := Real.sqrt_le_sqrt hviol
      _ = K * M := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM_nonneg]
  have hcoord : |fromE p j - zHat j| ≤ ‖toE zHat - p‖ := by
    have h := PiLp.norm_apply_le (toE zHat - p) j
    simpa [fromE, toE, Real.norm_eq_abs, abs_sub_comm] using h
  calc |fromE p j - zHat j| ≤ ‖toE zHat - p‖ := hcoord
    _ ≤ C * Real.sqrt (∑ idx : m ⊕ n ⊕ n ⊕ Unit, (max 0 (⟪a idx, toE zHat⟫ - b idx)) ^ 2) :=
        hHoff b hne (toE zHat)
    _ ≤ C * (K * M) := mul_le_mul_of_nonneg_left hsqrt hC_pos.le
    _ = C * K * M := (mul_assoc C K M).symm

/-- **Dual ratio bound for capacity perturbations of box-constrained LPs.** If `A` is entrywise
nonnegative and `r j ≤ q * A i j` whenever `A i j > 0` (for some `q ≥ 0`), then increasing the
capacity vector from `c` to `c + Δ` (with `c, Δ, h ≥ 0`) increases `boxMaxVal` by at most
`q * ∑ i, Δ i`. -/
theorem boxMaxVal_sub_le_mul_of_ratio [Fintype m] [Fintype n] {A : Matrix m n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {r : n → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hratio : ∀ i j, 0 < A i j → r j ≤ q * A i j)
    {c Δ : m → ℝ} {h : n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hΔ : ∀ i, 0 ≤ Δ i) (hh : ∀ j, 0 ≤ h j) :
    boxMaxVal A r (c + Δ) h - boxMaxVal A r c h ≤ q * ∑ i : m, Δ i := by
  obtain ⟨p, hp_nonneg, hp_opt⟩ := exists_boxMax_dual_opt r ⟨0, boxMaxFeasible_zero hc hh⟩
  let p' : m → ℝ := fun i ↦ min (p i) q
  have hp'_nonneg : ∀ i, 0 ≤ p' i := fun i ↦ le_min (hp_nonneg i) hq
  have hp'_le_p : ∀ i, p' i ≤ p i := fun i ↦ min_le_left _ _
  have hp'_le_q : ∀ i, p' i ≤ q := fun i ↦ min_le_right _ _
  have hmax_le : ∀ j : n, max 0 (r j - (Aᵀ *ᵥ p') j) ≤ max 0 (r j - (Aᵀ *ᵥ p) j) := fun j ↦ by
    by_cases hex : ∃ i : m, 0 < A i j ∧ q ≤ p i
    · obtain ⟨i₀, hi₀_pos, hi₀_q⟩ := hex
      have hterm : q * A i₀ j ≤ (Aᵀ *ᵥ p') j := by
        have hsingle : A i₀ j * p' i₀ ≤ ∑ i : m, A i j * p' i :=
          Finset.single_le_sum (fun i _ ↦ mul_nonneg (hA i j) (hp'_nonneg i)) (Finset.mem_univ i₀)
        have hp'i₀ : p' i₀ = q := min_eq_right hi₀_q
        simpa [Matrix.mulVec, dotProduct, hp'i₀, mul_comm] using hsingle
      have hnonpos : r j - (Aᵀ *ᵥ p') j ≤ 0 := sub_nonpos.mpr ((hratio i₀ j hi₀_pos).trans hterm)
      rw [max_eq_left hnonpos]
      exact le_max_left 0 _
    · push Not at hex
      have heq : (Aᵀ *ᵥ p') j = (Aᵀ *ᵥ p) j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases (hA i j).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [show p' i = p i from min_eq_left (hex i hpos).le]
      rw [heq]
  have hc_le : c ⬝ᵥ p' ≤ c ⬝ᵥ p :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp'_le_p i) (hc i)
  have hΔ_le : Δ ⬝ᵥ p' ≤ q * ∑ i : m, Δ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hp'_le_q i) (hΔ i)
  have hfeas' : ∃ z, boxMaxFeasible A (c + Δ) h z :=
    ⟨0, boxMaxFeasible_zero (fun i ↦ add_nonneg (hc i) (hΔ i)) hh⟩
  have hweak : boxMaxVal A r (c + Δ) h ≤
      (c + Δ) ⬝ᵥ p' + ∑ j : n, h j * max 0 (r j - (Aᵀ *ᵥ p') j) :=
    boxMaxVal_le_of_dual hfeas' hp'_nonneg
  have hsum_le : ∑ j : n, h j * max 0 (r j - (Aᵀ *ᵥ p') j) ≤
      ∑ j : n, h j * max 0 (r j - (Aᵀ *ᵥ p) j) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hmax_le j) (hh j)
  rw [add_dotProduct] at hweak
  linarith

end RhsSensitivity

/-! ### Non-degenerate `1 × 2` witnesses and sharpness checks -/

section Witnesses

private lemma fin1_fin2_boxMaxOptimal_left {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    boxMaxOptimal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))
      ![2, 1] ![c₀] ![1, 1] ![c₀, 0] := by
  refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun z' hz' ↦ ?_⟩
  · fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases j <;> simp [hc₀]
  · fin_cases j <;> simp [hc₁]
  · have hcap := hz'.1 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
      one_mul, Matrix.cons_val_zero] at hcap
    have hz1 : 0 ≤ z' 1 := hz'.2.1 1
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- Positive `1 × 2` witness: for `A = [[1, 1]]`, `r = [2, 1]`, `c = [1]`, `h = [1, 1]`, the
vector `[1, 0]` is optimal with optimal value `2`. -/
private theorem boxMaxOptimal_fin1_fin2_witness :
    boxMaxOptimal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) ![2, 1] ![1] ![1, 1] ![1, 0] ∧
      boxMaxVal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) ![2, 1] ![1] ![1, 1] = 2 := by
  have hopt := fin1_fin2_boxMaxOptimal_left zero_le_one le_rfl
  refine ⟨hopt, ?_⟩
  rw [← hopt.dotProduct_eq_boxMaxVal]
  norm_num [dotProduct, Fin.sum_univ_two]

/-- Negative feasibility witness: `[1, 1]` violates `z 0 + z 1 ≤ 1`. -/
private theorem not_boxMaxFeasible_fin1_fin2_witness :
    ¬ boxMaxFeasible (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) ![1] ![1, 1] ![1, 1] :=
  fun h ↦ by
    have hcap := h.1 0
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hcap

/-- Negative optimality witness: `[0, 1]` is feasible for `A = [[1, 1]]`, `c = [1]`, `h = [1, 1]`,
yet strictly suboptimal for `r = [2, 1]`. -/
private theorem not_boxMaxOptimal_fin1_fin2_witness :
    boxMaxFeasible (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) ![1] ![1, 1] ![0, 1] ∧
      ¬ boxMaxOptimal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))
          ![2, 1] ![1] ![1, 1] ![0, 1] := by
  refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun hopt ↦ ?_⟩
  · fin_cases i; norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases j <;> norm_num
  · fin_cases j <;> norm_num
  · have hle := hopt.2 ![1, 0] boxMaxOptimal_fin1_fin2_witness.1.1
    norm_num [dotProduct, Fin.sum_univ_two] at hle

/-- Sharpness witness for `boxMaxVal_sub_le_mul_of_ratio`: with `A = [[1, 1]]`, `r = [2, 1]`,
`q = 2`, `c = [1/2]`, `Δ = [1/2]`, and `h = [1, 1]`, equality holds with
`boxMaxVal A r (c + Δ) h - boxMaxVal A r c h = 1 = 2 * ∑ i, Δ i`. -/
private theorem boxMaxVal_sub_eq_mul_of_ratio_sharpness_witness :
    (∀ (i : Fin 1) (j : Fin 2), 0 ≤ (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) i j) ∧
      (∀ (i : Fin 1) (j : Fin 2),
        0 < (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) i j →
          (![2, 1] : Fin 2 → ℝ) j ≤
            2 * (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) i j) ∧
      boxMaxVal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))
          ![2, 1] (![1 / 2] + ![1 / 2]) ![1, 1] -
        boxMaxVal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) ![2, 1] ![1 / 2] ![1, 1] =
        2 * ∑ i : Fin 1, (![1 / 2] : Fin 1 → ℝ) i := by
  have hopt_half := fin1_fin2_boxMaxOptimal_left (c₀ := 1 / 2) (by norm_num) (by norm_num)
  have hval_half :
      boxMaxVal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) ![2, 1] ![1 / 2] ![1, 1] = 1 := by
    rw [← hopt_half.dotProduct_eq_boxMaxVal]
    norm_num [dotProduct, Fin.sum_univ_two]
  have hadd : (![1 / 2] : Fin 1 → ℝ) + ![1 / 2] = ![1] := by
    ext i; fin_cases i; norm_num
  refine ⟨fun _ _ ↦ zero_le_one, fun i j _ ↦ by
      fin_cases i; fin_cases j <;> norm_num, ?_⟩
  rw [hadd, boxMaxOptimal_fin1_fin2_witness.2, hval_half]
  norm_num

/-- Non-degenerate RHS-sensitivity witness on `A = [[1, 1]]`, `r = [2, 1]`, `c = [1]`: perturbing
`h' = [1/2, 1]` to `h = [1, 1]` shifts the unique optimal solution from `[1/2, 1/2]` to `[1, 0]`,
moving both coordinates by exactly `‖h - h'‖_∞ = 1/2`. -/
private theorem boxMax_rhs_sensitivity_witness :
    boxMaxOptimal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))
        ![2, 1] ![1] ![1 / 2, 1] ![1 / 2, 1 / 2] ∧
      boxMaxOptimal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))
        ![2, 1] ![1] ![1, 1] ![1, 0] ∧
      ∀ j : Fin 2, |((![1, 0] : Fin 2 → ℝ) j) - ((![1 / 2, 1 / 2] : Fin 2 → ℝ) j)| =
        ((Finset.univ.sup fun j' : Fin 2 ↦
          ‖((![1, 1] : Fin 2 → ℝ) j') - ((![1 / 2, 1] : Fin 2 → ℝ) j')‖₊ : NNReal) : ℝ) := by
  have hopt' :
      boxMaxOptimal (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))
        ![2, 1] ![1] ![1 / 2, 1] ![1 / 2, 1 / 2] := by
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun z' hz' ↦ ?_⟩
    · fin_cases i; norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> norm_num
    · fin_cases j <;> norm_num
    · have hcap := hz'.1 0
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
        one_mul, Matrix.cons_val_zero] at hcap
      have hz0 : z' 0 ≤ 1 / 2 := hz'.2.2 0
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have hsup : ((Finset.univ.sup fun j' : Fin 2 ↦
      ‖((![1, 1] : Fin 2 → ℝ) j') - ((![1 / 2, 1] : Fin 2 → ℝ) j')‖₊ : NNReal) : ℝ) = 1 / 2 := by
    have hle : ((Finset.univ.sup fun j' : Fin 2 ↦
        ‖((![1, 1] : Fin 2 → ℝ) j') - ((![1 / 2, 1] : Fin 2 → ℝ) j')‖₊ : NNReal) : ℝ) ≤ 1 / 2 := by
      have hnn : (Finset.univ.sup fun j' : Fin 2 ↦
          ‖((![1, 1] : Fin 2 → ℝ) j') - ((![1 / 2, 1] : Fin 2 → ℝ) j')‖₊) ≤
          (1 / 2 : NNReal) := by
        refine Finset.sup_le fun j' _ ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
        fin_cases j' <;> norm_num
      exact_mod_cast hnn
    have hge : (1 / 2 : ℝ) ≤ ((Finset.univ.sup fun j' : Fin 2 ↦
        ‖((![1, 1] : Fin 2 → ℝ) j') - ((![1 / 2, 1] : Fin 2 → ℝ) j')‖₊ : NNReal) : ℝ) := by
      have h0 := Finset.le_sup
        (f := fun j' : Fin 2 ↦ ‖((![1, 1] : Fin 2 → ℝ) j') - ((![1 / 2, 1] : Fin 2 → ℝ) j')‖₊)
        (Finset.mem_univ (0 : Fin 2))
      have h0' : (‖((![1, 1] : Fin 2 → ℝ) 0) - ((![1 / 2, 1] : Fin 2 → ℝ) 0)‖₊ : ℝ) ≤ _ :=
        NNReal.coe_le_coe.mpr h0
      norm_num at h0'
      exact h0'
    exact le_antisymm hle hge
  refine ⟨hopt', boxMaxOptimal_fin1_fin2_witness.1, fun j ↦ ?_⟩
  rw [hsup]
  fin_cases j <;> norm_num

end Witnesses

end PaperLib.LinearProgramming
