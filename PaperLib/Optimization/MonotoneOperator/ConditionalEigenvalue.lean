/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MonotoneOperator.OrthantMonotone
public import PaperLib.Optimization.MonotoneOperator.StandardInterference
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Monotone Norms, Positive Concave Mappings, and Conditional Eigenvalues

Foundational theory of monotone norms on `ι → ℝ`, polyhedral weighted-`ℓ¹` maximum norms,
positive concave mappings, and Nuzman's conditional eigenvalue existence and uniqueness theorem on
the nonnegative orthant:

1. **Monotone norms and polyhedral maximum norms**:
   - `Optimization.IsMonotoneNorm`: definiteness and coordinatewise monotonicity of a real
     seminorm `n : Seminorm ℝ (ι → ℝ)` on `OrthantMonotone.nonnegOrthant ι`, continuity of
     arbitrary seminorms on `ι → ℝ` (`Optimization.continuous_seminorm`), and compactness and
     convexity of the nonnegative unit ball `{x ∈ nonnegOrthant ι | n x ≤ 1}`.
   - `Optimization.weightedL1Seminorm` and `Optimization.polyhedralMaxSeminorm`: the seminorm
     `x ↦ sup_j ∑_i A i j * |x i|` induced by an entrywise nonnegative matrix `A : Matrix ι κ ℝ`,
     which forms a monotone norm whenever every row of `A` has a strictly positive entry.
2. **Positive concave mappings**:
   - `Optimization.IsPositiveConcave`: strict positivity and coordinatewise concavity on
     `OrthantMonotone.nonnegOrthant ι`, implying `Optimization.IsStandardInterference`
     (`IsPositiveConcave.isStandardInterference`; Cavalcante, Shen, and Stańczak, 2016).
3. **Conditional eigenvalue problem and scaled fixed-point characterization**:
   - `Optimization.existsUnique_conditional_eigenvalue`: existence and uniqueness of a positive
     eigenvalue `lam > 0` and strictly positive eigenvector `x` (`∀ i, 0 < x i`) solving
     `T x = lam • x` with `n x = 1` for any continuous standard interference function `T` and
     monotone norm `n` on a nonempty finite index type (Nuzman, 2007).
   - `Optimization.existsUnique_scaled_fixedPt_norm_le_one`: characterization of the maximal
     scaling `t > 0` admitting a strictly positive solution to `x = t • T x` with `n x ≤ 1`.
4. **Concrete `Fin 2` witnesses**:
   - `Optimization.exists_affine_standardInterference_witness_finTwo` and sharpness witnesses
     `Optimization.not_isStandardInterference_const_zero_finTwo` and
     `Optimization.not_isStandardInterference_linear_finTwo`.

## Main declarations

* `Optimization.IsMonotoneNorm`, `Optimization.isMonotoneNorm_def`,
  `Optimization.isMonotoneNorm_iff`, `Optimization.continuous_seminorm`,
  `Optimization.IsMonotoneNorm.isCompact_nonneg_unitBall`,
  `Optimization.IsMonotoneNorm.convex_nonneg_unitBall`.
* `Optimization.weightedL1Seminorm`, `Optimization.polyhedralMaxSeminorm`,
  `Optimization.polyhedralMaxSeminorm_eq_sup'`,
  `Optimization.isMonotoneNorm_polyhedralMaxSeminorm`.
* `Optimization.IsPositiveConcave`, `Optimization.isPositiveConcave_iff`,
  `Optimization.IsPositiveConcave.isStandardInterference`.
* `Optimization.existsUnique_conditional_eigenvalue`,
  `Optimization.existsUnique_scaled_fixedPt_norm_le_one`.
* `Optimization.exists_affine_standardInterference_witness_finTwo`,
  `Optimization.not_isStandardInterference_const_zero_finTwo`,
  `Optimization.not_isStandardInterference_linear_finTwo`.

## References

* Lorenzo Miretti, Renato L. G. Cavalcante, Slawomir Stanczak, Martin Schubert, Ronald Boehnke,
  et al., *Closed-form max-min power control for some cellular and cell-free massive MIMO
  networks*, arXiv:2205.00429 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators Matrix NNReal

namespace Optimization

/-! ### 1. Monotone norms and polyhedral maximum norms -/

section MonotoneNorm

variable {ι : Type*}

/-- A real seminorm `n : Seminorm ℝ (ι → ℝ)` is a **monotone norm** if it is definite
(`n x = 0 → x = 0`) and coordinatewise monotone on `OrthantMonotone.nonnegOrthant ι`. -/
def IsMonotoneNorm (n : Seminorm ℝ (ι → ℝ)) : Prop :=
  (∀ x : ι → ℝ, n x = 0 → x = 0) ∧
    ∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ y ∈ OrthantMonotone.nonnegOrthant ι,
      (∀ i, x i ≤ y i) → n x ≤ n y

/-- Definitional expansion of `Optimization.IsMonotoneNorm`. -/
theorem isMonotoneNorm_def (n : Seminorm ℝ (ι → ℝ)) :
    IsMonotoneNorm n ↔
      (∀ x : ι → ℝ, n x = 0 → x = 0) ∧
        ∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ y ∈ OrthantMonotone.nonnegOrthant ι,
          (∀ i, x i ≤ y i) → n x ≤ n y := Iff.rfl

@[simp, grind =]
theorem isMonotoneNorm_iff {n : Seminorm ℝ (ι → ℝ)} :
    IsMonotoneNorm n ↔
      (∀ x : ι → ℝ, n x = 0 → x = 0) ∧
        ∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ y ∈ OrthantMonotone.nonnegOrthant ι,
          (∀ i, x i ≤ y i) → n x ≤ n y := Iff.rfl

/-- Definiteness of a monotone norm. -/
theorem IsMonotoneNorm.eq_zero_of_apply_eq_zero {n : Seminorm ℝ (ι → ℝ)} (hn : IsMonotoneNorm n)
    {x : ι → ℝ} (hx : n x = 0) : x = 0 :=
  hn.1 x hx

/-- Every nonzero vector has strictly positive value under a monotone norm. -/
theorem IsMonotoneNorm.apply_pos_of_ne_zero {n : Seminorm ℝ (ι → ℝ)} (hn : IsMonotoneNorm n)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < n x :=
  (apply_nonneg n x).lt_of_ne' fun h0 ↦ hx (hn.1 x h0)

/-- Coordinatewise monotonicity of a monotone norm on the nonnegative orthant. -/
theorem IsMonotoneNorm.le_of_forall_le {n : Seminorm ℝ (ι → ℝ)} (hn : IsMonotoneNorm n)
    {x y : ι → ℝ} (hx : x ∈ OrthantMonotone.nonnegOrthant ι)
    (hy : y ∈ OrthantMonotone.nonnegOrthant ι) (hxy : ∀ i, x i ≤ y i) : n x ≤ n y :=
  hn.2 x hx y hy hxy

/-- Every real seminorm on a finite product `ι → ℝ` is continuous with respect to the standard
product topology. -/
theorem continuous_seminorm [Finite ι] (n : Seminorm ℝ (ι → ℝ)) : Continuous n := by
  classical
  cases nonempty_fintype ι
  let C : ℝ := ∑ i : ι, n (Pi.single i (1 : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ apply_nonneg n _
  have hsum_le : ∀ s : Finset ι, ∀ f : ι → (ι → ℝ),
      n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, n (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add n _ _).trans (add_le_add_right ih _)
  have hbound : ∀ z : ι → ℝ, n z ≤ C * ‖z‖ := fun z ↦ by
    have hz : z = ∑ i : ι, z i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    calc n z = n (∑ i : ι, z i • Pi.single i (1 : ℝ)) := by rw [← hz]
      _ ≤ ∑ i : ι, n (z i • Pi.single i (1 : ℝ)) := hsum_le _ _
      _ = ∑ i : ι, ‖z i‖ * n (Pi.single i (1 : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul n (z i) _
      _ ≤ ∑ i : ι, ‖z‖ * n (Pi.single i (1 : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (apply_nonneg n _)
      _ = C * ‖z‖ := by rw [← Finset.mul_sum, mul_comm]
  let C_nn : ℝ≥0 := ⟨C, hC⟩
  have hlip : LipschitzWith C_nn n := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : n x - n y ≤ n (x - y) := by
      have := map_add_le_add n (x - y) y
      rw [sub_add_cancel] at this
      linarith
    have h2 : n y - n x ≤ n (x - y) := by
      have := map_add_le_add n (y - x) x
      rw [sub_add_cancel, ← neg_sub, map_neg_eq_map] at this
      linarith
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hbound (x - y))
  exact hlip.continuous

/-- The nonnegative unit ball `{x ∈ nonnegOrthant ι | n x ≤ 1}` of a monotone norm on a finite
index type is compact. -/
theorem IsMonotoneNorm.isCompact_nonneg_unitBall [Finite ι] {n : Seminorm ℝ (ι → ℝ)}
    (hn : IsMonotoneNorm n) :
    IsCompact {x : ι → ℝ | x ∈ OrthantMonotone.nonnegOrthant ι ∧ n x ≤ 1} := by
  classical
  cases nonempty_fintype ι
  have hclosed : IsClosed {x : ι → ℝ | x ∈ OrthantMonotone.nonnegOrthant ι ∧ n x ≤ 1} :=
    (OrthantMonotone.isClosed_nonnegOrthant ι).inter
      (isClosed_le (continuous_seminorm n) continuous_const)
  have hsingle_pos : ∀ i : ι, 0 < n (Pi.single i (1 : ℝ)) := fun i ↦
    hn.apply_pos_of_ne_zero fun h0 ↦ by
      have := congrFun h0 i
      simp at this
  let B : ℝ := ∑ i : ι, (n (Pi.single i (1 : ℝ)))⁻¹
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (hsingle_pos i).le
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)]
  refine ⟨B, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun i ↦ ?_
  have hxi_nn : 0 ≤ x i := hx.1 i
  have hle_vec : ∀ j : ι, (x i • Pi.single i (1 : ℝ)) j ≤ x j := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, hx.1 j]
  have horth : x i • Pi.single i (1 : ℝ) ∈ OrthantMonotone.nonnegOrthant ι := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using hxi_nn
    · simp [hji]
  have hmul : x i * n (Pi.single i (1 : ℝ)) ≤ 1 := by
    calc x i * n (Pi.single i (1 : ℝ))
        = ‖x i‖ * n (Pi.single i (1 : ℝ)) := by rw [Real.norm_of_nonneg hxi_nn]
      _ = n (x i • Pi.single i (1 : ℝ)) := (map_smul_eq_mul n (x i) _).symm
      _ ≤ n x := hn.le_of_forall_le horth hx.1 hle_vec
      _ ≤ 1 := hx.2
  have hxi_le : x i ≤ (n (Pi.single i (1 : ℝ)))⁻¹ :=
    ((le_inv_mul_iff₀ (hsingle_pos i)).mpr (by simpa [mul_comm] using hmul)).trans_eq (mul_one _)
  rw [Real.norm_of_nonneg hxi_nn]
  exact hxi_le.trans (Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (hsingle_pos j).le)
    (Finset.mem_univ i))

/-- The nonnegative unit ball `{x ∈ nonnegOrthant ι | n x ≤ 1}` is convex. -/
theorem IsMonotoneNorm.convex_nonneg_unitBall (n : Seminorm ℝ (ι → ℝ)) :
    Convex ℝ {x : ι → ℝ | x ∈ OrthantMonotone.nonnegOrthant ι ∧ n x ≤ 1} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  calc n (a • x + b • y)
      ≤ n (a • x) + n (b • y) := map_add_le_add n _ _
    _ = ‖a‖ * n x + ‖b‖ * n y := by rw [map_smul_eq_mul, map_smul_eq_mul]
    _ = a * n x + b * n y := by rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by linarith

/-- The origin belongs to the nonnegative unit ball of any seminorm. -/
theorem zero_mem_nonneg_unitBall (n : Seminorm ℝ (ι → ℝ)) :
    (0 : ι → ℝ) ∈ {x : ι → ℝ | x ∈ OrthantMonotone.nonnegOrthant ι ∧ n x ≤ 1} :=
  ⟨OrthantMonotone.zero_mem_nonnegOrthant ι, by simp⟩

/-! ### 2. Polyhedral weighted-`ℓ¹` maximum seminorms -/

section PolyhedralNorm

variable {κ : Type*} [Fintype ι]

/-- Weighted `ℓ¹` seminorm `x ↦ ∑ i, w i * |x i|` associated with nonnegative weights `w : ι → ℝ`.
-/
noncomputable def weightedL1Seminorm (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : Seminorm ℝ (ι → ℝ) :=
  Seminorm.of (fun x : ι → ℝ ↦ ∑ i : ι, w i * |x i|)
    (fun x y ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le (x i) (y i)) (hw i))
    (fun a x ↦ by
      rw [Real.norm_eq_abs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      ring)

@[simp, grind =]
theorem weightedL1Seminorm_apply (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : ι → ℝ) :
    weightedL1Seminorm w hw x = ∑ i : ι, w i * |x i| := rfl

/-- Polyhedral weighted-`ℓ¹` maximum seminorm `x ↦ sup_{j ∈ κ} ∑_{i ∈ ι} A i j * |x i|` induced
by an entrywise nonnegative matrix `A : Matrix ι κ ℝ`. -/
noncomputable def polyhedralMaxSeminorm [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) : Seminorm ℝ (ι → ℝ) :=
  Finset.univ.sup fun j : κ ↦ weightedL1Seminorm (fun i ↦ A i j) (fun i ↦ hA i j)

/-- Expansion of `polyhedralMaxSeminorm` as a `Finset.sup'` over a nonempty constraint index set.
-/
theorem polyhedralMaxSeminorm_eq_sup' [Fintype κ] [Nonempty κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (x : ι → ℝ) :
    polyhedralMaxSeminorm A hA x =
      Finset.univ.sup' Finset.univ_nonempty (fun j : κ ↦ ∑ i : ι, A i j * |x i|) := by
  rw [polyhedralMaxSeminorm, Seminorm.finset_sup_apply, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcoe : ((Finset.univ.sup' Finset.univ_nonempty
      (fun j : κ ↦ NNReal.mk (weightedL1Seminorm (fun i ↦ A i j) (fun i ↦ hA i j) x)
        (apply_nonneg _ x)) : ℝ≥0) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : κ ↦ (NNReal.mk (weightedL1Seminorm (fun i ↦ A i j) (fun i ↦ hA i j) x)
          (apply_nonneg _ x) : ℝ)) := by
    simpa only [Function.comp_def] using
      Finset.apply_sup'_eq_sup'_comp
        (f := fun j : κ ↦ NNReal.mk (weightedL1Seminorm (fun i ↦ A i j) (fun i ↦ hA i j) x)
          (apply_nonneg _ x))
        (g := ((↑) : ℝ≥0 → ℝ)) Finset.univ_nonempty (fun _ _ ↦ rfl)
  exact hcoe

/-- Upper bound characterization for `polyhedralMaxSeminorm`. -/
theorem polyhedralMaxSeminorm_le_iff [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (x : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    polyhedralMaxSeminorm A hA x ≤ r ↔ ∀ j : κ, ∑ i : ι, A i j * |x i| ≤ r := by
  rw [polyhedralMaxSeminorm]
  refine ⟨fun h j ↦ (Seminorm.le_finset_sup_apply (Finset.mem_univ j)).trans h, fun h ↦ ?_⟩
  exact Seminorm.finset_sup_apply_le hr fun j _ ↦ h j

/-- Attainment of `polyhedralMaxSeminorm` at some constraint index `j : κ` when `κ` is nonempty. -/
theorem exists_apply_eq_polyhedralMaxSeminorm [Fintype κ] [Nonempty κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (x : ι → ℝ) :
    ∃ j : κ, polyhedralMaxSeminorm A hA x = ∑ i : ι, A i j * |x i| := by
  obtain ⟨j, _, hj⟩ := Seminorm.exists_apply_eq_finset_sup
    (fun j : κ ↦ weightedL1Seminorm (fun i ↦ A i j) (fun i ↦ hA i j)) Finset.univ_nonempty x
  exact ⟨j, hj⟩

/-- `polyhedralMaxSeminorm A hA` is a monotone norm whenever every coordinate `i : ι` has positive
weight in at least one constraint column `j : κ`. -/
theorem isMonotoneNorm_polyhedralMaxSeminorm [Fintype κ] (A : Matrix ι κ ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hcol : ∀ i : ι, ∃ j : κ, 0 < A i j) :
    IsMonotoneNorm (polyhedralMaxSeminorm A hA) := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · ext i
    obtain ⟨j, hij⟩ := hcol i
    have hsum0 : ∑ k : ι, A k j * |x k| ≤ 0 :=
      (polyhedralMaxSeminorm_le_iff A hA x le_rfl).mp hx.le j
    have hterm_le : A i j * |x i| ≤ ∑ k : ι, A k j * |x k| :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (hA k j) (abs_nonneg _)) (Finset.mem_univ i)
    have hterm0 : A i j * |x i| = 0 :=
      le_antisymm (hterm_le.trans hsum0) (mul_nonneg (hA i j) (abs_nonneg _))
    exact abs_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left hij.ne')
  · rw [polyhedralMaxSeminorm_le_iff A hA x (apply_nonneg _ y)]
    intro j
    have hle_sup : ∑ i : ι, A i j * |y i| ≤ polyhedralMaxSeminorm A hA y :=
      Seminorm.le_finset_sup_apply
        (p := fun k : κ ↦ weightedL1Seminorm (fun i ↦ A i k) (fun i ↦ hA i k))
        (x := y) (Finset.mem_univ j)
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hle_sup
    rw [abs_of_nonneg (hx i), abs_of_nonneg (hy i)]
    exact mul_le_mul_of_nonneg_left (hxy i) (hA i j)

end PolyhedralNorm

end MonotoneNorm

/-! ### 3. Positive concave mappings -/

section PositiveConcave

variable {ι : Type*}

/-- A mapping `T : (ι → ℝ) → (ι → ℝ)` is a **positive concave mapping** on the nonnegative
orthant if every coordinate function `x ↦ T x i` is strictly positive and concave on
`OrthantMonotone.nonnegOrthant ι`. -/
structure IsPositiveConcave (T : (ι → ℝ) → (ι → ℝ)) : Prop where
  pos : ∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ i : ι, 0 < T x i
  concaveOn : ∀ i : ι, ConcaveOn ℝ (OrthantMonotone.nonnegOrthant ι) (fun x ↦ T x i)

/-- Characterization of `Optimization.IsPositiveConcave`. -/
theorem isPositiveConcave_iff {T : (ι → ℝ) → (ι → ℝ)} :
    IsPositiveConcave T ↔
      (∀ x ∈ OrthantMonotone.nonnegOrthant ι, ∀ i : ι, 0 < T x i) ∧
        ∀ i : ι, ConcaveOn ℝ (OrthantMonotone.nonnegOrthant ι) (fun x ↦ T x i) :=
  ⟨fun h ↦ ⟨h.pos, h.concaveOn⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- **Positive concave mappings are standard interference functions (Cavalcante, Shen, and
Stańczak, 2016, Proposition 1)**: every coordinatewise positive and concave mapping on
`OrthantMonotone.nonnegOrthant ι` satisfies positivity, monotonicity, and scalability. -/
theorem IsPositiveConcave.isStandardInterference [Fintype ι] [Nonempty ι]
    {T : (ι → ℝ) → (ι → ℝ)} (hT : IsPositiveConcave T) : IsStandardInterference T := by
  refine ⟨fun x hx i ↦ hT.pos x (OrthantMonotone.mem_nonnegOrthant_iff.mpr hx) i, ?_, ?_⟩
  · intro y x hx hxy i
    have hy_orth : y ∈ OrthantMonotone.nonnegOrthant ι :=
      fun j ↦ (hx j).trans (hxy j)
    have hx_orth' : x ∈ OrthantMonotone.nonnegOrthant ι := hx
    by_contra hlt
    push Not at hlt
    have hTx : 0 < T x i := hT.pos x hx_orth' i
    have hTy : 0 < T y i := hT.pos y hy_orth i
    let t : ℝ := (T x i - T y i) / (2 * T x i)
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hlt) (by linarith)
    have ht_lt_one : t < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    let z : ι → ℝ := x + t⁻¹ • (y - x)
    have hz : z ∈ OrthantMonotone.nonnegOrthant ι := fun j ↦
      add_nonneg (hx j) (mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr (hxy j)))
    have hcomb : (1 - t) • x + t • z = y := by
      ext j
      simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have ht_ne : t ≠ 0 := ht_pos.ne'
      field_simp [ht_ne]
      ring
    have hconc := (hT.concaveOn i).2 hx_orth' hz (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
    have htz_pos : 0 < t * T z i := mul_pos ht_pos (hT.pos z hz i)
    have hmid : (1 - t) * T x i = (T x i + T y i) / 2 := by
      dsimp [t]
      have hTx_ne : T x i ≠ 0 := hTx.ne'
      field_simp [hTx_ne]
      ring
    linarith
  · intro x α hx hα i
    have hx_orth : x ∈ OrthantMonotone.nonnegOrthant ι := hx
    have hα_pos : 0 < α := zero_lt_one.trans hα
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hαx : α • x ∈ OrthantMonotone.nonnegOrthant ι :=
      fun j ↦ mul_nonneg hα_pos.le (hx j)
    have h0 : (0 : ι → ℝ) ∈ OrthantMonotone.nonnegOrthant ι :=
      OrthantMonotone.zero_mem_nonnegOrthant ι
    have ha : 0 ≤ α⁻¹ := inv_nonneg.mpr hα_pos.le
    have hb : 0 < 1 - α⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hα)
    have hcomb : α⁻¹ • (α • x) + (1 - α⁻¹) • (0 : ι → ℝ) = x := by
      rw [smul_smul, inv_mul_cancel₀ hα_ne, one_smul, smul_zero, add_zero]
    have hconc := (hT.concaveOn i).2 hαx h0 ha hb.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
    have hT0_pos : 0 < (1 - α⁻¹) * T 0 i := mul_pos hb (hT.pos 0 h0 i)
    have hlt_inv : α⁻¹ * T (α • x) i < T x i := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt_inv hα_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul] at hmul

end PositiveConcave

/-! ### 4. Nuzman's conditional eigenvalue theorem and scaled fixed points -/

section ConditionalEigenvalue

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem ratio_sup'_bounds {n : Seminorm ℝ (ι → ℝ)} (hn : IsMonotoneNorm n)
    {T : (ι → ℝ) → (ι → ℝ)} (hT : IsStandardInterference T)
    {u v : ι → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hnu : n u = 1) (hnv : n v = 1) {μ₁ μ₂ : ℝ} (hTu : T u = μ₁ • u) (hTv : T v = μ₂ • v) :
    let r := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i / v i)
    1 ≤ r ∧ (1 < r → μ₁ < μ₂) ∧ (r = 1 → μ₁ ≤ μ₂) := by
  dsimp only
  set r := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ u i / v i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ u i / v i)
  have hr_pos : 0 < r := by
    rw [show r = u i₀ / v i₀ from hi₀]
    exact div_pos (hu i₀) (hv i₀)
  have hle_r : ∀ i, u i ≤ r * v i := fun i ↦
    (div_le_iff₀ (hv i)).mp (Finset.le_sup' (fun j ↦ u j / v j) (Finset.mem_univ i))
  have heq_i₀ : u i₀ = r * v i₀ := (div_eq_iff (hv i₀).ne').mp hi₀.symm
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ (hu i).le
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ (hv i).le
  have hu_orth : u ∈ OrthantMonotone.nonnegOrthant ι := hu_nn
  have hrv_orth : r • v ∈ OrthantMonotone.nonnegOrthant ι :=
    fun i ↦ mul_nonneg hr_pos.le (hv i).le
  have hr_ge_one : 1 ≤ r := by
    have hnorm := hn.le_of_forall_le hu_orth hrv_orth hle_r
    rw [hnu, map_smul_eq_mul, Real.norm_of_nonneg hr_pos.le, hnv, mul_one] at hnorm
    exact hnorm
  refine ⟨hr_ge_one, fun hgt ↦ ?_, fun heq1 ↦ ?_⟩
  · have hscal : T (r • v) i₀ < r * T v i₀ := hT.scalable v r hv_nn hgt i₀
    have hmono : T u i₀ ≤ T (r • v) i₀ := hT.mono (r • v) u hu_nn hle_r i₀
    rw [congrFun hTu i₀, Pi.smul_apply, smul_eq_mul] at hmono
    rw [congrFun hTv i₀, Pi.smul_apply, smul_eq_mul] at hscal
    have hlt_mul : μ₁ * u i₀ < μ₂ * u i₀ := by
      calc μ₁ * u i₀ ≤ T (r • v) i₀ := hmono
        _ < r * (μ₂ * v i₀) := hscal
        _ = μ₂ * (r * v i₀) := by ring
        _ = μ₂ * u i₀ := by rw [← heq_i₀]
    exact lt_of_mul_lt_mul_right hlt_mul (hu i₀).le
  · have hle_one : ∀ i, u i ≤ v i := fun i ↦ by
      have := hle_r i
      rw [heq1, one_mul] at this
      exact this
    have heq_one : u i₀ = v i₀ := by
      have := heq_i₀
      rw [heq1, one_mul] at this
      exact this
    have hmono : T u i₀ ≤ T v i₀ := hT.mono v u hu_nn hle_one i₀
    rw [congrFun hTu i₀, congrFun hTv i₀, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, ← heq_one] at hmono
    exact le_of_mul_le_mul_right hmono (hu i₀)

/-- **Nuzman's conditional eigenvalue theorem (Nuzman, 2007, Theorem 3.2)**: for any nonempty
finite index type `ι`, any continuous standard interference function `T : (ι → ℝ) → (ι → ℝ)`,
and any monotone norm `n : Seminorm ℝ (ι → ℝ)`, there exists a unique pair
`(lam, x) : ℝ × (ι → ℝ)` such that `0 < lam`, `∀ i, 0 < x i`, `T x = lam • x`, and
`n x = 1`. -/
theorem existsUnique_conditional_eigenvalue {T : (ι → ℝ) → (ι → ℝ)}
    (hT : IsStandardInterference T)
    (hcont : ContinuousOn T (OrthantMonotone.nonnegOrthant ι))
    {n : Seminorm ℝ (ι → ℝ)} (hn : IsMonotoneNorm n) :
    ∃! p : ℝ × (ι → ℝ),
      0 < p.1 ∧ (∀ i, 0 < p.2 i) ∧ T p.2 = p.1 • p.2 ∧ n p.2 = 1 := by
  let C : Set (ι → ℝ) := {x | x ∈ OrthantMonotone.nonnegOrthant ι ∧ n x ≤ 1}
  have hC_sub : C ⊆ OrthantMonotone.nonnegOrthant ι := fun _ hx ↦ hx.1
  have hT_pos_on_C : ∀ x ∈ C, 0 < n (T x) := fun x hx ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact hn.apply_pos_of_ne_zero fun h0 ↦ (hT.pos x hx.1 i₀).ne' (congrFun h0 i₀)
  let F : (ι → ℝ) → (ι → ℝ) := fun x ↦ (n (T x))⁻¹ • T x
  have hF_maps : MapsTo F C C := fun x hx ↦ by
    have hnT : 0 < n (T x) := hT_pos_on_C x hx
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hnT.le) (hT.pos x hx.1 i).le, ?_⟩
    dsimp [F]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hnT.le), inv_mul_cancel₀ hnT.ne']
  have hF_cont : ContinuousOn F C := by
    have hTC : ContinuousOn T C := hcont.mono hC_sub
    have hnTC : ContinuousOn (fun x ↦ n (T x)) C := (continuous_seminorm n).comp_continuousOn hTC
    exact (hnTC.inv₀ fun x hx ↦ (hT_pos_on_C x hx).ne').smul hTC
  obtain ⟨x, hxC, hxF⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    hn.isCompact_nonneg_unitBall (IsMonotoneNorm.convex_nonneg_unitBall n)
    ⟨0, zero_mem_nonneg_unitBall n⟩ hF_cont hF_maps
  have hnTx : 0 < n (T x) := hT_pos_on_C x hxC
  have hTx_eq : T x = n (T x) • x := by
    have h := congrArg (fun z : ι → ℝ ↦ n (T x) • z) hxF
    dsimp [F] at h
    rwa [smul_smul, mul_inv_cancel₀ hnTx.ne', one_smul] at h
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by
    have := congrFun hxF i
    change (n (T x))⁻¹ * T x i = x i at this
    rw [← this]
    exact mul_pos (inv_pos.mpr hnTx) (hT.pos x hxC.1 i)
  have hxF' : (n (T x))⁻¹ • T x = x := hxF
  have hnx : n x = 1 := by
    calc n x = n ((n (T x))⁻¹ • T x) := congrArg n hxF'.symm
      _ = ‖(n (T x))⁻¹‖ * n (T x) := map_smul_eq_mul n _ _
      _ = (n (T x))⁻¹ * n (T x) := by rw [Real.norm_of_nonneg (inv_nonneg.mpr hnTx.le)]
      _ = 1 := inv_mul_cancel₀ hnTx.ne'
  refine ⟨(n (T x), x), ⟨hnTx, hx_pos, hTx_eq, hnx⟩, ?_⟩
  rintro ⟨lam, y⟩ h
  dsimp only at h
  obtain ⟨hlam, hy_pos, hTy_eq, hny⟩ := h
  obtain ⟨hc1, hc_gt, hc_eq⟩ := ratio_sup'_bounds hn hT hx_pos hy_pos hnx hny hTx_eq hTy_eq
  obtain ⟨hd1, hd_gt, hd_eq⟩ := ratio_sup'_bounds hn hT hy_pos hx_pos hny hnx hTy_eq hTx_eq
  set c := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i / y i)
  set d := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i / x i)
  have hc_one : c = 1 := by
    rcases lt_or_eq_of_le hc1 with hgt | heq
    · rcases lt_or_eq_of_le hd1 with hdgt | hdeq
      · linarith [hc_gt hgt, hd_gt hdgt]
      · linarith [hc_gt hgt, hd_eq hdeq.symm]
    · exact heq.symm
  have hd_one : d = 1 := by
    rcases lt_or_eq_of_le hd1 with hdgt | hdeq
    · linarith [hd_gt hdgt, hc_eq hc_one]
    · exact hdeq.symm
  have hxy_eq : y = x := by
    ext i
    have hle1 : x i ≤ y i := by
      have hsup : x i / y i ≤ c :=
        Finset.le_sup' (f := fun j ↦ x j / y j) (Finset.mem_univ i)
      have := (div_le_iff₀ (hy_pos i)).mp hsup
      rwa [hc_one, one_mul] at this
    have hle2 : y i ≤ x i := by
      have hsup : y i / x i ≤ d :=
        Finset.le_sup' (f := fun j ↦ y j / x j) (Finset.mem_univ i)
      have := (div_le_iff₀ (hx_pos i)).mp hsup
      rwa [hd_one, one_mul] at this
    exact le_antisymm hle2 hle1
  have hlam_eq : lam = n (T x) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 := congrFun hTy_eq i₀
    rw [hxy_eq, hTx_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h1
    exact mul_right_cancel₀ (hx_pos i₀).ne' h1.symm
  rw [hlam_eq, hxy_eq]

/-- **Scaled fixed-point characterization (Cavalcante, Liao, and Stańczak, 2019)**: if `(lam₀, x₀)`
is the conditional eigenvalue solution of `T` and `n`, then `t₀ := lam₀⁻¹` is the unique maximum of
`t ≥ 0` over `(t, x)` with `∀ i, 0 < x i`, `x = t • T x`, and `n x ≤ 1`, attained uniquely at
`(t₀, x₀)`. -/
theorem existsUnique_scaled_fixedPt_norm_le_one {T : (ι → ℝ) → (ι → ℝ)}
    (hT : IsStandardInterference T)
    (hcont : ContinuousOn T (OrthantMonotone.nonnegOrthant ι))
    {n : Seminorm ℝ (ι → ℝ)} (hn : IsMonotoneNorm n) :
    ∃! p : ℝ × (ι → ℝ),
      (0 ≤ p.1 ∧ (∀ i, 0 < p.2 i) ∧ p.2 = p.1 • T p.2 ∧ n p.2 ≤ 1) ∧
        ∀ q : ℝ × (ι → ℝ),
          0 ≤ q.1 → (∀ i, 0 < q.2 i) → q.2 = q.1 • T q.2 → n q.2 ≤ 1 → q.1 ≤ p.1 := by
  obtain ⟨⟨lam₀, x₀⟩, h0, huniq⟩ := existsUnique_conditional_eigenvalue hT hcont hn
  dsimp only at h0
  obtain ⟨hlam₀, hx₀_pos, hTx₀, hnx₀⟩ := h0
  set t₀ : ℝ := lam₀⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr hlam₀
  have hx₀_fixed : x₀ = t₀ • T x₀ := by
    rw [hTx₀, smul_smul, inv_mul_cancel₀ hlam₀.ne', one_smul]
  have hmax : ∀ q : ℝ × (ι → ℝ),
      0 ≤ q.1 → (∀ i, 0 < q.2 i) → q.2 = q.1 • T q.2 → n q.2 ≤ 1 → q.1 ≤ t₀ := by
    rintro ⟨t, x⟩ ht hx_pos hfixed hnx
    dsimp only at ht hx_pos hfixed hnx
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have ht_pos : 0 < t := ht.lt_of_ne' fun h0 ↦ by
      have := congrFun hfixed i₀
      rw [h0, zero_smul, Pi.zero_apply] at this
      linarith [hx_pos i₀]
    have hTx : T x = t⁻¹ • x := by
      calc T x = t⁻¹ • (t • T x) := by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        _ = t⁻¹ • x := by rw [← hfixed]
    set c : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x₀ i / x i)
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ x₀ i / x i)
    have hc_pos : 0 < c := by
      rw [show c = x₀ i₁ / x i₁ from hi₁]
      exact div_pos (hx₀_pos i₁) (hx_pos i₁)
    have hle_c : ∀ i, x₀ i ≤ c * x i := fun i ↦
      (div_le_iff₀ (hx_pos i)).mp (Finset.le_sup' (fun j ↦ x₀ j / x j) (Finset.mem_univ i))
    have heq_i₁ : x₀ i₁ = c * x i₁ := (div_eq_iff (hx_pos i₁).ne').mp hi₁.symm
    have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ (hx₀_pos i).le
    have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ (hx_pos i).le
    have hx₀_orth : x₀ ∈ OrthantMonotone.nonnegOrthant ι := hx₀_nn
    have hx_orth : x ∈ OrthantMonotone.nonnegOrthant ι := hx_nn
    rcases le_or_gt c 1 with hc_le | hc_gt
    · have hle_one : ∀ i, x₀ i ≤ x i := fun i ↦
        (hle_c i).trans (mul_le_of_le_one_left (hx_pos i).le hc_le)
      have hnx_ge : 1 ≤ n x := by
        rw [← hnx₀]
        exact hn.le_of_forall_le hx₀_orth hx_orth hle_one
      have hnx_eq : n x = 1 := le_antisymm hnx hnx_ge
      have hpair := huniq (t⁻¹, x) ⟨inv_pos.mpr ht_pos, hx_pos, hTx, hnx_eq⟩
      have ht_inv : t⁻¹ = lam₀ := congrArg Prod.fst hpair
      have ht_eq : t = t₀ := by rw [← inv_inv t, ht_inv]
      exact ht_eq.le
    · have hscal : T (c • x) i₁ < c * T x i₁ := hT.scalable x c hx_nn hc_gt i₁
      have hmono : T x₀ i₁ ≤ T (c • x) i₁ := hT.mono (c • x) x₀ hx₀_nn hle_c i₁
      rw [congrFun hTx₀ i₁, Pi.smul_apply, smul_eq_mul] at hmono
      rw [congrFun hTx i₁, Pi.smul_apply, smul_eq_mul] at hscal
      have hlt_mul : lam₀ * x₀ i₁ < t⁻¹ * x₀ i₁ := by
        calc lam₀ * x₀ i₁ ≤ T (c • x) i₁ := hmono
          _ < c * (t⁻¹ * x i₁) := hscal
          _ = t⁻¹ * (c * x i₁) := by ring
          _ = t⁻¹ * x₀ i₁ := by rw [← heq_i₁]
      have hlam_lt : lam₀ < t⁻¹ := lt_of_mul_lt_mul_right hlt_mul (hx₀_pos i₁).le
      exact ((lt_inv_comm₀ hlam₀ ht_pos).mp hlam_lt).le
  refine ⟨(t₀, x₀), ⟨⟨ht₀_pos.le, hx₀_pos, hx₀_fixed, hnx₀.le⟩, hmax⟩, ?_⟩
  rintro ⟨t, x⟩ ⟨h1, hopt⟩
  dsimp only at h1 hopt
  obtain ⟨ht, hx_pos, hfixed, hnx⟩ := h1
  have ht_eq : t = t₀ :=
    le_antisymm (hmax (t, x) ht hx_pos hfixed hnx)
      (hopt (t₀, x₀) ht₀_pos.le hx₀_pos hx₀_fixed hnx₀.le)
  have ht_pos : 0 < t := ht_eq ▸ ht₀_pos
  have hTx : T x = t⁻¹ • x := by
    calc T x = t⁻¹ • (t • T x) := by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
      _ = t⁻¹ • x := by rw [← hfixed]
  have hnx_eq : n x = 1 := by
    by_contra hne
    have hlt_one : n x < 1 := hnx.lt_of_ne hne
    have hnx_pos : 0 < n x := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact hn.apply_pos_of_ne_zero fun h0 ↦ (hx_pos i₀).ne' (congrFun h0 i₀)
    set α : ℝ := (n x)⁻¹
    have hα : 1 < α := (one_lt_inv₀ hnx_pos).mpr hlt_one
    have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ (hx_pos i).le
    have hscal : ∀ i, T (α • x) i < α * T x i := hT.scalable x α hx_nn hα
    set c : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ T (α • x) i / (α * T x i))
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ T (α • x) i / (α * T x i))
    have hc_pos : 0 < c := by
      rw [show c = T (α • x) i₁ / (α * T x i₁) from hi₁]
      have hαx_nn : ∀ i, 0 ≤ (α • x) i :=
        fun i ↦ mul_nonneg (zero_lt_one.trans hα).le (hx_pos i).le
      exact div_pos (hT.pos (α • x) hαx_nn i₁)
        (mul_pos (zero_lt_one.trans hα) (hT.pos x hx_nn i₁))
    have hc_lt_one : c < 1 := by
      change Finset.univ.sup' Finset.univ_nonempty (fun i ↦ T (α • x) i / (α * T x i)) < 1
      rw [Finset.sup'_lt_iff Finset.univ_nonempty]
      intro i _
      exact (div_lt_one (mul_pos (zero_lt_one.trans hα) (hT.pos x hx_nn i))).mpr (hscal i)
    set t' : ℝ := t / c
    have ht'_pos : 0 < t' := div_pos ht_pos hc_pos
    have ht'_gt : t < t' := (lt_div_iff₀ hc_pos).mpr (mul_lt_of_lt_one_right ht_pos hc_lt_one)
    set x' : ι → ℝ := α • x
    have hx'_pos : ∀ i, 0 < x' i := fun i ↦ mul_pos (zero_lt_one.trans hα) (hx_pos i)
    have hnx' : n x' = 1 := by
      dsimp only [x', α]
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le),
        inv_mul_cancel₀ hnx_pos.ne']
    have hle_x' : ∀ i, t' * T x' i ≤ x' i := fun i ↦ by
      have hsup : T (α • x) i / (α * T x i) ≤ c :=
        Finset.le_sup' (f := fun j ↦ T (α • x) j / (α * T x j)) (Finset.mem_univ i)
      have h1 : T x' i ≤ c * (α * T x i) :=
        (div_le_iff₀ (mul_pos (zero_lt_one.trans hα) (hT.pos x hx_nn i))).mp hsup
      have h2 : x i = t * T x i := by
        have := congrFun hfixed i
        simpa [Pi.smul_apply, smul_eq_mul] using this
      change (t / c) * T x' i ≤ α * x i
      rw [h2, div_mul_eq_mul_div, div_le_iff₀ hc_pos]
      calc t * T x' i ≤ t * (c * (α * T x i)) := mul_le_mul_of_nonneg_left h1 ht_pos.le
        _ = α * (t * T x i) * c := by ring
    let step : (ι → ℝ) → (ι → ℝ) := fun u ↦ t' • T u
    let q : ℕ → (ι → ℝ) := fun m ↦ step^[m] x'
    have hq_succ : ∀ m, q (m + 1) = t' • T (q m) := fun m ↦
      Function.iterate_succ_apply' step m x'
    have hq_nn : ∀ m i, 0 ≤ q m i := fun m ↦ by
      induction m with
      | zero => exact fun j ↦ (hx'_pos j).le
      | succ m ih =>
        rw [hq_succ]
        exact fun j ↦ mul_nonneg ht'_pos.le (hT.pos (q m) ih j).le
    have hq_antitone : Antitone q := antitone_nat_of_succ_le fun m ↦ by
      induction m with
      | zero =>
        intro i
        rw [hq_succ, Pi.smul_apply, smul_eq_mul]
        exact hle_x' i
      | succ m ih =>
        intro i
        conv_lhs => rw [hq_succ (m + 1)]
        conv_rhs => rw [hq_succ m]
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (hT.mono (q m) (q (m + 1)) (hq_nn (m + 1)) ih i) ht'_pos.le
    have hq_lower : ∀ m i, t' * T 0 i ≤ q m i := fun m ↦ by
      induction m with
      | zero =>
        intro i
        have h0_le : T 0 i ≤ T x' i :=
          hT.mono x' 0 (fun _ ↦ le_rfl) (fun j ↦ (hx'_pos j).le) i
        exact (mul_le_mul_of_nonneg_left h0_le ht'_pos.le).trans (hle_x' i)
      | succ m ih =>
        intro i
        rw [hq_succ, Pi.smul_apply, smul_eq_mul]
        have h0_le : T 0 i ≤ T (q m) i :=
          hT.mono (q m) 0 (fun _ ↦ le_rfl) (hq_nn m) i
        exact mul_le_mul_of_nonneg_left h0_le ht'_pos.le
    let x_lim : ι → ℝ := fun i ↦ ⨅ m : ℕ, q m i
    have hlim_tendsto : Tendsto q atTop (𝓝 x_lim) := by
      rw [tendsto_pi_nhds]
      intro i
      exact tendsto_atTop_ciInf (fun a b hab ↦ hq_antitone hab i)
        ⟨t' * T 0 i, by rintro _ ⟨m, rfl⟩; exact hq_lower m i⟩
    have hx_lim_pos : ∀ i, 0 < x_lim i := fun i ↦
      (mul_pos ht'_pos (hT.pos 0 (fun _ ↦ le_rfl) i)).trans_le
        (le_ciInf fun m ↦ hq_lower m i)
    have hx_lim_le_x' : ∀ i, x_lim i ≤ x' i := fun i ↦ ciInf_le ⟨t' * T 0 i,
      by rintro _ ⟨m, rfl⟩; exact hq_lower m i⟩ 0
    have hnx_lim : n x_lim ≤ 1 :=
      (hn.le_of_forall_le (fun i ↦ (hx_lim_pos i).le) (fun i ↦ (hx'_pos i).le) hx_lim_le_x').trans
        hnx'.le
    have hlim_fixed : x_lim = t' • T x_lim := by
      have hcont_at : ContinuousWithinAt (fun u : ι → ℝ ↦ t' • T u)
          (OrthantMonotone.nonnegOrthant ι) x_lim :=
        (hcont x_lim fun i ↦ (hx_lim_pos i).le).const_smul t'
      have h1 : Tendsto (fun m ↦ t' • T (q m)) atTop (𝓝 (t' • T x_lim)) :=
        hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hlim_tendsto (Eventually.of_forall hq_nn))
      have h2 : Tendsto (fun m ↦ q (m + 1)) atTop (𝓝 x_lim) :=
        hlim_tendsto.comp (tendsto_add_atTop_nat 1)
      simp only [hq_succ] at h2
      exact tendsto_nhds_unique h2 h1
    have ht'_le := hopt (t', x_lim) ht'_pos.le hx_lim_pos hlim_fixed hnx_lim
    linarith
  have hpair := huniq (t⁻¹, x) ⟨inv_pos.mpr ht_pos, hx_pos, hTx, hnx_eq⟩
  have hx_eq : x = x₀ := congrArg Prod.snd hpair
  rw [ht_eq, hx_eq]

end ConditionalEigenvalue

/-! ### 5. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `Fin 2 → ℝ`: the affine mapping `x ↦ M *ᵥ x + u` with positive `u` and
nonnegative `M` is a continuous standard interference function, and under the `ℓ¹` polyhedral norm
it admits a unique conditional eigenvalue pair `(lam, x)` with `lam > 0`, `x > 0`, and `n x = 1`.
-/
theorem exists_affine_standardInterference_witness_finTwo :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ) / 4, 1 / 4], ![0, 1 / 2]]
    let u : Fin 2 → ℝ := ![1, 1]
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ M *ᵥ x + u
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let hA : ∀ i j, 0 ≤ A i j := fun _ _ ↦ zero_le_one
    IsStandardInterference T ∧ Continuous T ∧ IsMonotoneNorm (polyhedralMaxSeminorm A hA) ∧
      ∃! p : ℝ × (Fin 2 → ℝ),
        0 < p.1 ∧ (∀ i, 0 < p.2 i) ∧ T p.2 = p.1 • p.2 ∧ polyhedralMaxSeminorm A hA p.2 = 1 := by
  intro M u T A hA
  have hM : ∀ i j, 0 ≤ M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hu : ∀ i, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hT_pos : IsPositiveConcave T := by
    refine ⟨fun x hx i ↦ ?_, fun i ↦ ?_⟩
    · have hMx : 0 ≤ (M *ᵥ x) i := by
        dsimp [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (hx j)
      dsimp [T]
      linarith [hu i]
    · refine ⟨fun x hx y hy a b ha hb hab j ↦
          add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j)),
        fun x hx y hy a b ha hb hab ↦ ?_⟩
      dsimp [T]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      have hab1 : a * u i + b * u i = u i := by linear_combination u i * hab
      nlinarith
  have hT_std : IsStandardInterference T := hT_pos.isStandardInterference
  have hcont : Continuous T :=
    (continuous_const.matrix_mulVec continuous_id).add continuous_const
  have hn : IsMonotoneNorm (polyhedralMaxSeminorm A hA) :=
    isMonotoneNorm_polyhedralMaxSeminorm A hA fun i ↦ ⟨0, by simp [A]⟩
  exact ⟨hT_std, hcont, hn, existsUnique_conditional_eigenvalue hT_std hcont.continuousOn hn⟩

/-- Sharpness witness: the constant zero map on `Fin 2 → ℝ` fails strict positivity and therefore
is not a standard interference function. -/
theorem not_isStandardInterference_const_zero_finTwo :
    ¬ IsStandardInterference (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ)) := by
  intro h
  exact lt_irrefl 0 (h.pos 0 (fun _ ↦ le_rfl) 0)

/-- Sharpness witness: the homogeneous scaling map `x ↦ 2 • x` on `Fin 2 → ℝ` vanishes at `0`
and therefore fails strict positivity and is not a standard interference function. -/
theorem not_isStandardInterference_linear_finTwo :
    ¬ IsStandardInterference (fun x : Fin 2 → ℝ ↦ (2 : ℝ) • x) := by
  intro h
  have h0 := h.pos 0 (fun _ ↦ le_rfl) 0
  simp at h0

end Witnesses

end Optimization
