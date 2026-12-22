/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.UniformSpace.Real

import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Superposition
import PaperLib.LinearAlgebra.LinearIndependent.RealInterval
import Mathlib.Data.Rat.Denumerable

/-!
# Kolmogorov–Arnold Superposition Theorem (Factored Cube and Compact Forms)

Provides positive `ℚ`-linearly independent weights summing to at most `1` (from
`PaperLib.LinearAlgebra.LinearIndependent.RealInterval`) and the factored unit-cube, arbitrary-cube,
and Tietze compact-set formulations of the Kolmogorov–Arnold–Lorentz–Kahane superposition theorem
(factored through the canonical Baire-category proof in
`PaperLib.Analysis.Approximation.KolmogorovSuperposition.Superposition`).

## Main declarations

* `Analysis.exists_linearIndependent_rat_pos`: existence of positive `ℚ`-linearly independent
  weights `μ : Fin m → ℝ` summing to at most `1` for every `m : ℕ`.
* `Analysis.kolmogorov_superposition_unitCube`: universal factored single-outer representation on
  `[0, 1]^m` (`1 ≤ m`) with continuous monotone `[0, 1]`-valued profiles `ψ₀` and positive weights
  `μ` summing to at most `1`.
* `Analysis.kolmogorov_superposition_cube`: affine-rescaled Kolmogorov superposition on any
  nondegenerate compact cube `[a, b]^m` (`a < b`).
* `Analysis.kolmogorov_superposition_compact`: Tietze-extended Kolmogorov superposition for finite
  families `G : Fin r → C(K, ℝ)` on any compact `K ⊆ ℝ^m` with shared inner functions `ψ`.

## References

* Kevin Slote, Jeremie Fish, *Higher-Order Kolmogorov-Arnold Networks for Dynamics*,
  arXiv:2610.02637 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Analysis

/-! ### 1. Positive `ℚ`-Linearly Independent Weights -/

/-- Existence of positive `ℚ`-linearly independent weights `μ : Fin m → ℝ` summing to at most
`1`, for every dimension `m : ℕ`. -/
theorem exists_linearIndependent_rat_pos (m : ℕ) :
    ∃ μ : Fin m → ℝ, (∀ i, 0 < μ i) ∧ (∑ i, μ i ≤ 1) ∧ LinearIndependent ℚ μ := by
  obtain ⟨μ, hμ_li, hμ_mem⟩ := Real.exists_linearIndependent_mem_Ioo_fin ℚ
    (l := fun _ : Fin m ↦ (0 : ℝ)) (u := fun _ : Fin m ↦ 1 / ((m : ℝ) + 1))
    (fun _ ↦ div_pos one_pos (by positivity))
  refine ⟨μ, fun i ↦ (hμ_mem i).1, ?_, hμ_li⟩
  calc ∑ i : Fin m, μ i
      ≤ ∑ _i : Fin m, (1 / ((m : ℝ) + 1)) := Finset.sum_le_sum fun i _ ↦ (hμ_mem i).2.le
    _ = (m : ℝ) / ((m : ℝ) + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)

/-! ### 2. Kolmogorov–Arnold Superposition on Cubes and Compact Sets -/

/-- **Kolmogorov–Arnold superposition theorem on `[0, 1]^m`** (Kahane 1975 Baire-category
proof): for every `m ≥ 1`, there exist continuous monotone inner functions
`ψ₀ : Fin (2 * m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)` taking values in `[0, 1]` and positive weights
`μ : Fin m → ℝ` summing to at most `1` such that every `f : C(Fin m → Set.Icc (0 : ℝ) 1, ℝ)`
admits a single continuous outer function `Φ : C(ℝ, ℝ)` satisfying
`f y = ∑ q, Φ (∑ i, μ i * ψ₀ q (y i))` for all `y`. -/
theorem kolmogorov_superposition_unitCube {m : ℕ} (hm : 1 ≤ m) :
    ∃ (ψ₀ : Fin (2 * m + 1) → C(Set.Icc (0 : ℝ) 1, ℝ)) (μ : Fin m → ℝ),
      (∀ q, Monotone (ψ₀ q)) ∧ (∀ q t, ψ₀ q t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, 0 < μ i) ∧ (∑ i, μ i ≤ 1) ∧
      ∀ f : C(Fin m → Set.Icc (0 : ℝ) 1, ℝ), ∃ Φ : C(ℝ, ℝ),
        ∀ y : Fin m → Set.Icc (0 : ℝ) 1,
          f y = ∑ q : Fin (2 * m + 1), Φ (∑ i : Fin m, μ i * ψ₀ q (y i)) := by
  have _ := hm
  obtain ⟨ψ₀, μ, hmono, hrange, hμ_pos, hμ_sum, hrep⟩ :=
    ContinuousMap.exists_factored_kolmogorovSuperposition m
  refine ⟨ψ₀, μ, hmono, hrange, hμ_pos, hμ_sum, fun f ↦ ?_⟩
  obtain ⟨Φ, hΦ⟩ := hrep f
  refine ⟨Φ, fun y ↦ ?_⟩
  simpa [ContinuousMap.kolmogorovSuperposition_apply, smul_eq_mul] using
    congrArg (fun g : C(Fin m → unitInterval, ℝ) ↦ g y) hΦ

/-- **Kolmogorov–Arnold superposition theorem on arbitrary compact cubes `[a, b]^m`** (`a < b`,
`1 ≤ m`): obtained by affine rescaling `t ↦ (t - a) / (b - a)` from the unit-cube theorem. -/
theorem kolmogorov_superposition_cube {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b) :
    ∃ (ψ₀ : Fin (2 * m + 1) → C(Set.Icc a b, ℝ)) (μ : Fin m → ℝ),
      (∀ q, Monotone (ψ₀ q)) ∧ (∀ q t, ψ₀ q t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, 0 < μ i) ∧ (∑ i, μ i ≤ 1) ∧
      ∀ f : C(Fin m → Set.Icc a b, ℝ), ∃ Φ : C(ℝ, ℝ),
        ∀ y : Fin m → Set.Icc a b,
          f y = ∑ q : Fin (2 * m + 1), Φ (∑ i : Fin m, μ i * ψ₀ q (y i)) := by
  have _ := hm
  exact ContinuousMap.exists_factored_kolmogorovSuperposition_cube m hab

/-- **Kolmogorov–Arnold superposition theorem on arbitrary compact sets `K ⊆ ℝ^m`** (`1 ≤ m`):
using Tietze extension onto an enclosing compact cube `[a, b]^m ⊇ K`, every finite family
`G : Fin r → C(K, ℝ)` is represented exactly by shared continuous monotone inner functions
`ψ : Fin (2 * m + 1) → Fin m → C(Set.Icc a b, ℝ)` (independent of `r`, `G`, and `k`) and
continuous outer functions `Ψ : Fin r → Fin (2 * m + 1) → C(ℝ, ℝ)`. -/
theorem kolmogorov_superposition_compact {m : ℕ} (hm : 1 ≤ m) {K : Set (Fin m → ℝ)}
    (hK : IsCompact K) :
    ∃ a b : ℝ, a < b ∧
      ∃ (hKB : K ⊆ Set.pi Set.univ (fun _ ↦ Set.Icc a b))
        (ψ : Fin (2 * m + 1) → Fin m → C(Set.Icc a b, ℝ)),
        (∀ q i, Monotone (ψ q i)) ∧
        ∀ {r : ℕ} (G : Fin r → C(K, ℝ)), ∃ Ψ : Fin r → Fin (2 * m + 1) → C(ℝ, ℝ),
          ∀ (y : Fin m → ℝ) (hy : y ∈ K) (k : Fin r),
            G k ⟨y, hy⟩ = ∑ q : Fin (2 * m + 1),
              Ψ k q (∑ i : Fin m, ψ q i ⟨y i, hKB hy i (Set.mem_univ i)⟩) := by
  have _ := hm
  obtain ⟨a, b, hab, hKB, ψ, hmono, hrep⟩ := ContinuousMap.exists_kolmogorovSuperposition_compact hK
  refine ⟨a, b, hab, hKB, ψ, hmono, fun {r} G ↦ ?_⟩
  obtain ⟨Φ, hΦ⟩ := hrep G
  exact ⟨fun k _ ↦ Φ k, hΦ⟩

end Analysis
