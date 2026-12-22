/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.Optimization.GameTheory.VariationalInequality

/-!
# Bilinear Variational Inequalities on Real Normed and Hilbert Spaces

This module develops the general theory of linear-bilinear variational inequalities on real
normed and complete real inner product spaces, bridging the abstract nonlinear operator framework of
`PaperLib.Optimization.GameTheory.VariationalInequality` with the coercive bilinear form and
Dirichlet energy framework of `PaperLib.NumericalAnalysis.FiniteElement.Galerkin`:

1. **Bilinear variational inequality solutions
   (`PaperLib.VariationalInequality.IsBilinVISolution`)**:
   for a continuous bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ`, a subset `K : Set V`, and a continuous
   linear functional `ℓ : StrongDual ℝ V`, `IsBilinVISolution B K ℓ u` holds when `u ∈ K` and
   `ℓ (v - u) ≤ B u (v - u)` for all `v ∈ K`.
2. **Fréchet–Riesz equivalence
   (`PaperLib.VariationalInequality.isBilinVISolution_iff_isVariationalInequalitySol`)**:
   on any complete real inner product space `V`, `IsBilinVISolution B K ℓ u` is equivalent to
   `GameTheory.IsVariationalInequalitySol K (fun x ↦ A x - f) u`, where
   `A = InnerProductSpace.continuousLinearMapOfBilin B` and
   `f = (InnerProductSpace.toDual ℝ V).symm ℓ`.
3. **Bilinear Lions–Stampacchia theorem
   (`PaperLib.VariationalInequality.existsUnique_isBilinVISolution_of_isCoercive`)**:
   if `K` is nonempty, closed, and convex in a complete real inner product space `V` and `B` is
   coercive, then for every `ℓ : StrongDual ℝ V` there exists a unique `u` solving the bilinear
   variational inequality.
4. **Difference monotonicity, Lipschitz stability, and conforming subspace approximation**:
   for any two solutions `u₁, u₂` corresponding to functionals `ℓ₁, ℓ₂`,
   `B (u₁ - u₂) (u₁ - u₂) ≤ (ℓ₁ - ℓ₂) (u₁ - u₂)`
   (`PaperLib.VariationalInequality.bilin_sub_le_of_isBilinVISolution`),
   yielding `‖u₁ - u₂‖ ≤ ‖ℓ₁ - ℓ₂‖ / α` under `α`-coercivity
   (`PaperLib.VariationalInequality.norm_sub_le_of_isBilinVISolution`), uniqueness
   (`PaperLib.VariationalInequality.eq_of_isBilinVISolution`), and conforming subspace solvability
   on any complete submodule `W` without requiring completeness of the ambient inner product space
   (`PaperLib.VariationalInequality.existsUnique_mem_isBilinVISolution_subspace`).
5. **Symmetric Dirichlet energy minimization equivalence**: when `B` is symmetric and positive
   semidefinite and `K` is convex, `IsBilinVISolution B K ℓ u` is equivalent to
   `u ∈ K ∧ IsMinOn (B.dirichletEnergy ℓ) K u`
   (`PaperLib.VariationalInequality.isBilinVISolution_iff_isMinOn_dirichletEnergy`), yielding unique
   global minimization under coercivity
   (`PaperLib.VariationalInequality.existsUnique_isMinOn_dirichletEnergy_of_isCoercive`).
6. **Nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)`**: explicit symmetric and non-symmetric
   unique solutions on the closed half-space `{x | 1 ≤ x 0}`, together with failure of existence
   when closedness (`Ioo 1 2`) or coercivity (`B = 0`) is omitted.

## Main definitions

* `PaperLib.VariationalInequality.IsBilinVISolution`: solution predicate for bilinear variational
  inequalities `VI(B, K, ℓ)`.
* `PaperLib.VariationalInequality.planarHalfSpace`: closed half-space obstacle set `{x | 1 ≤ x 0}`
  in `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.VariationalInequality.isBilinVISolution_iff`,
  `PaperLib.VariationalInequality.IsBilinVISolution.mem`,
  `PaperLib.VariationalInequality.IsBilinVISolution.ineq`: basic API for `IsBilinVISolution`.
* `PaperLib.VariationalInequality.isBilinVISolution_iff_isVariationalInequalitySol`,
  `PaperLib.VariationalInequality.isBilinVISolution_iff_hilbertProjection_eq`,
  `PaperLib.VariationalInequality.existsUnique_isBilinVISolution_of_isCoercive`: Fréchet–Riesz
  reformulation, Hilbert projection fixed-point equivalence, and bilinear Lions–Stampacchia theorem.
* `PaperLib.VariationalInequality.bilin_sub_le_of_isBilinVISolution`,
  `PaperLib.VariationalInequality.norm_sub_le_of_isBilinVISolution`,
  `PaperLib.VariationalInequality.exists_norm_sub_le_of_isCoercive`,
  `PaperLib.VariationalInequality.eq_of_isBilinVISolution`,
  `PaperLib.VariationalInequality.existsUnique_mem_isBilinVISolution_subspace`: monotonicity,
  Lipschitz continuous dependence, uniqueness, and conforming subspace approximation.
* `PaperLib.VariationalInequality.dirichletEnergy_sub_eq_of_symm`,
  `PaperLib.VariationalInequality.isBilinVISolution_iff_isMinOn_dirichletEnergy`,
  `PaperLib.VariationalInequality.existsUnique_isMinOn_dirichletEnergy_of_isCoercive`: symmetric
  Dirichlet energy minimization equivalence.
* `PaperLib.VariationalInequality.isBilinVISolution_innerSL_planarHalfSpace_iff`,
  `PaperLib.VariationalInequality.isBilinVISolution_planarSkewAdvection_planarHalfSpace_iff`,
  `PaperLib.VariationalInequality.not_exists_isBilinVISolution_Ioo_planar`,
  `PaperLib.VariationalInequality.not_exists_isBilinVISolution_zero_bilin_planar`: concrete planar
  witnesses and necessity obstructions.

## References

* J.-L. Lions and G. Stampacchia, *Variational inequalities*, Comm. Pure Appl. Math. **20**
  (1967), no. 3, 493–519, DOI `10.1002/cpa.3160200302`.
* D. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Classics in Applied Mathematics **31**, SIAM, 2000,
  DOI `10.1137/1.9780898719451`.
* R. E. Showalter, *Monotone Operators in Banach Space and Nonlinear Partial Differential
  Equations*, Mathematical Surveys and Monographs **49**, AMS, 2013, DOI `10.1090/surv/049`.
* F. E. Browder, *Continuity properties of monotone nonlinear operators in Banach spaces*, Bull.
  Amer. Math. Soc. **70** (1964), no. 4, 551–553, DOI `10.1090/s0002-9904-1964-11196-4`.
* Tameem Almani, Kundan Kumar, *Fixed stress splitting approach for contact problems in a porous
  medium*, arXiv:2407.13459 (2024) (source licensed under CC BY 4.0).

## Tags

bilinear variational inequality, Lions-Stampacchia theorem, Dirichlet energy, coercive bilinear form
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace PaperLib.VariationalInequality

section DefinitionsAndStability

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A vector `u : V` solves the bilinear variational inequality `VI(B, K, ℓ)` on a subset
`K : Set V` for a continuous bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ` and continuous linear
functional `ℓ : StrongDual ℝ V` if `u ∈ K` and `ℓ (v - u) ≤ B u (v - u)` for all `v ∈ K`. -/
def IsBilinVISolution (B : V →L[ℝ] V →L[ℝ] ℝ) (K : Set V) (ℓ : StrongDual ℝ V)
    (u : V) : Prop :=
  u ∈ K ∧ ∀ v ∈ K, ℓ (v - u) ≤ B u (v - u)

/-- Definitional equality for `PaperLib.VariationalInequality.IsBilinVISolution`. -/
lemma isBilinVISolution_def (B : V →L[ℝ] V →L[ℝ] ℝ) (K : Set V) (ℓ : StrongDual ℝ V) (u : V) :
    IsBilinVISolution B K ℓ u = (u ∈ K ∧ ∀ v ∈ K, ℓ (v - u) ≤ B u (v - u)) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.VariationalInequality.IsBilinVISolution`. -/
@[grind =]
lemma isBilinVISolution_iff {B : V →L[ℝ] V →L[ℝ] ℝ} {K : Set V} {ℓ : StrongDual ℝ V} {u : V} :
    IsBilinVISolution B K ℓ u ↔ u ∈ K ∧ ∀ v ∈ K, ℓ (v - u) ≤ B u (v - u) := by
  rfl

/-- Any solution `u` of `IsBilinVISolution B K ℓ u` belongs to `K`. -/
lemma IsBilinVISolution.mem {B : V →L[ℝ] V →L[ℝ] ℝ} {K : Set V} {ℓ : StrongDual ℝ V} {u : V}
    (h : IsBilinVISolution B K ℓ u) : u ∈ K := by
  exact h.1

/-- Any solution `u` of `IsBilinVISolution B K ℓ u` satisfies `ℓ (v - u) ≤ B u (v - u)` for every
`v ∈ K`. -/
lemma IsBilinVISolution.ineq {B : V →L[ℝ] V →L[ℝ] ℝ} {K : Set V} {ℓ : StrongDual ℝ V} {u v : V}
    (h : IsBilinVISolution B K ℓ u) (hv : v ∈ K) : ℓ (v - u) ≤ B u (v - u) := by
  exact h.2 v hv

/-- **Two-solution difference estimate**: if `u₁` solves `IsBilinVISolution B K ℓ₁` and `u₂` solves
`IsBilinVISolution B K ℓ₂` on the same admissible set `K`, then
`B (u₁ - u₂) (u₁ - u₂) ≤ (ℓ₁ - ℓ₂) (u₁ - u₂)`. -/
theorem bilin_sub_le_of_isBilinVISolution {B : V →L[ℝ] V →L[ℝ] ℝ} {K : Set V}
    {ℓ₁ ℓ₂ : StrongDual ℝ V} {u₁ u₂ : V}
    (hu₁ : IsBilinVISolution B K ℓ₁ u₁) (hu₂ : IsBilinVISolution B K ℓ₂ u₂) :
    B (u₁ - u₂) (u₁ - u₂) ≤ (ℓ₁ - ℓ₂) (u₁ - u₂) := by
  have h₁ : ℓ₁ (u₂ - u₁) ≤ B u₁ (u₂ - u₁) := hu₁.ineq hu₂.mem
  have h₂ : ℓ₂ (u₁ - u₂) ≤ B u₂ (u₁ - u₂) := hu₂.ineq hu₁.mem
  have hneg : u₂ - u₁ = -(u₁ - u₂) := by abel
  rw [hneg, map_neg, map_neg] at h₁
  have hB : B (u₁ - u₂) (u₁ - u₂) = B u₁ (u₁ - u₂) - B u₂ (u₁ - u₂) := by
    rw [B.map_sub u₁ u₂, sub_apply]
  have hL : (ℓ₁ - ℓ₂) (u₁ - u₂) = ℓ₁ (u₁ - u₂) - ℓ₂ (u₁ - u₂) :=
    sub_apply ℓ₁ ℓ₂ (u₁ - u₂)
  linarith

/-- **Lipschitz stability estimate**: if `α * ‖w‖ ^ 2 ≤ B w w` for all `w : V` with `0 < α`, then
any two solutions `u₁, u₂` of `IsBilinVISolution B K ℓ₁` and `IsBilinVISolution B K ℓ₂` satisfy
`‖u₁ - u₂‖ ≤ ‖ℓ₁ - ℓ₂‖ / α`. -/
theorem norm_sub_le_of_isBilinVISolution {B : V →L[ℝ] V →L[ℝ] ℝ} {K : Set V}
    {ℓ₁ ℓ₂ : StrongDual ℝ V} {u₁ u₂ : V}
    (hu₁ : IsBilinVISolution B K ℓ₁ u₁) (hu₂ : IsBilinVISolution B K ℓ₂ u₂)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ w : V, α * ‖w‖ ^ 2 ≤ B w w) :
    ‖u₁ - u₂‖ ≤ ‖ℓ₁ - ℓ₂‖ / α := by
  rcases eq_or_lt_of_le (norm_nonneg (u₁ - u₂)) with h0 | hpos
  · rw [← h0]
    exact div_nonneg (norm_nonneg _) hα.le
  · have hdiff := bilin_sub_le_of_isBilinVISolution hu₁ hu₂
    have h1 : α * ‖u₁ - u₂‖ * ‖u₁ - u₂‖ ≤ B (u₁ - u₂) (u₁ - u₂) := by
      calc α * ‖u₁ - u₂‖ * ‖u₁ - u₂‖ = α * ‖u₁ - u₂‖ ^ 2 := by ring
        _ ≤ B (u₁ - u₂) (u₁ - u₂) := hcoer (u₁ - u₂)
    have h2 : (ℓ₁ - ℓ₂) (u₁ - u₂) ≤ ‖ℓ₁ - ℓ₂‖ * ‖u₁ - u₂‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (ℓ₁ - ℓ₂).le_opNorm (u₁ - u₂))
    have h3 : α * ‖u₁ - u₂‖ ≤ ‖ℓ₁ - ℓ₂‖ :=
      le_of_mul_le_mul_right ((h1.trans hdiff).trans h2) hpos
    exact (le_div_iff₀' hα).mpr h3

/-- **Uniform Lipschitz stability from `IsCoercive`**: if `B` is coercive on a real seminormed
space `V`, there exists `C > 0` depending only on `B` such that for every admissible set `K`,
every pair of forcings `ℓ₁, ℓ₂ : StrongDual ℝ V`, and any solutions `u₁, u₂` of
`IsBilinVISolution B K ℓ₁ u₁` and `IsBilinVISolution B K ℓ₂ u₂`, `‖u₁ - u₂‖ ≤ C * ‖ℓ₁ - ℓ₂‖`. -/
theorem exists_norm_sub_le_of_isCoercive {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Set V} {ℓ₁ ℓ₂ : StrongDual ℝ V} {u₁ u₂ : V},
        IsBilinVISolution B K ℓ₁ u₁ → IsBilinVISolution B K ℓ₂ u₂ →
        ‖u₁ - u₂‖ ≤ C * ‖ℓ₁ - ℓ₂‖ := by
  obtain ⟨α, hα, hcoer⟩ := hB
  refine ⟨α⁻¹, inv_pos.mpr hα, fun hu₁ hu₂ ↦ ?_⟩
  have hle := norm_sub_le_of_isBilinVISolution hu₁ hu₂ hα fun w ↦ by
    calc α * ‖w‖ ^ 2 = α * ‖w‖ * ‖w‖ := by ring
      _ ≤ B w w := hcoer w
  exact hle.trans_eq (div_eq_inv_mul _ _)

end DefinitionsAndStability

section UniquenessNormed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Uniqueness of bilinear variational inequality solutions**: if `B` is coercive, then
`IsBilinVISolution B K ℓ` admits at most one solution on any subset `K : Set V`. -/
theorem eq_of_isBilinVISolution {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) {K : Set V}
    {ℓ : StrongDual ℝ V} {u₁ u₂ : V}
    (hu₁ : IsBilinVISolution B K ℓ u₁) (hu₂ : IsBilinVISolution B K ℓ u₂) :
    u₁ = u₂ := by
  obtain ⟨α, hα, hcoer⟩ := hB
  have hle := norm_sub_le_of_isBilinVISolution hu₁ hu₂ hα fun w ↦ by
    calc α * ‖w‖ ^ 2 = α * ‖w‖ * ‖w‖ := by ring
      _ ≤ B w w := hcoer w
  rw [sub_self, norm_zero, zero_div] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end UniquenessNormed

section DirichletMinimization

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Exact quadratic Dirichlet energy increment identity**: when `B` is symmetric,
`B.dirichletEnergy ℓ v - B.dirichletEnergy ℓ u = (B u (v - u) - ℓ (v - u)) +
(1 / 2) * B (v - u) (v - u)`. -/
theorem dirichletEnergy_sub_eq_of_symm {B : V →L[ℝ] V →L[ℝ] ℝ} (hSymm : ∀ x y : V, B x y = B y x)
    (ℓ : StrongDual ℝ V) (u v : V) :
    B.dirichletEnergy ℓ v - B.dirichletEnergy ℓ u =
      (B u (v - u) - ℓ (v - u)) + (1 / 2 : ℝ) * B (v - u) (v - u) := by
  have hv : v = u + (v - u) := (add_sub_cancel u v).symm
  have hsym : B (v - u) u = B u (v - u) := hSymm (v - u) u
  have hB : B (u + (v - u)) (u + (v - u)) =
      B u u + B u (v - u) + B (v - u) u + B (v - u) (v - u) := by
    rw [B.map_add u (v - u), add_apply, map_add, map_add]
    ring
  have hL : ℓ (u + (v - u)) = ℓ u + ℓ (v - u) := map_add ℓ u (v - u)
  rw [ContinuousLinearMap.dirichletEnergy_def, ContinuousLinearMap.dirichletEnergy_def]
  conv_lhs => rw [hv, hB, hL]
  linarith

/-- **Symmetric variational inequality equivalence with Dirichlet energy minimization**: when `B`
is symmetric and positive semidefinite and `K` is convex, `u` solves `IsBilinVISolution B K ℓ` if
and only if `u ∈ K` and `u` minimizes `B.dirichletEnergy ℓ` over `K`. -/
theorem isBilinVISolution_iff_isMinOn_dirichletEnergy {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hSymm : ∀ x y : V, B x y = B y x) (hPos : ∀ x : V, 0 ≤ B x x)
    {K : Set V} (hconv : Convex ℝ K) (ℓ : StrongDual ℝ V) (u : V) :
    IsBilinVISolution B K ℓ u ↔ u ∈ K ∧ IsMinOn (B.dirichletEnergy ℓ) K u := by
  refine ⟨fun hu ↦ ⟨hu.mem, fun v hv ↦ ?_⟩, fun ⟨huK, hmin⟩ ↦ ⟨huK, fun v hv ↦ ?_⟩⟩
  · have hinc := dirichletEnergy_sub_eq_of_symm hSymm ℓ u v
    have h1 : 0 ≤ B u (v - u) - ℓ (v - u) := sub_nonneg.mpr (hu.ineq hv)
    have h2 : 0 ≤ (1 / 2 : ℝ) * B (v - u) (v - u) := mul_nonneg (by positivity) (hPos (v - u))
    change B.dirichletEnergy ℓ u ≤ B.dirichletEnergy ℓ v
    linarith
  · by_contra! hlt
    set δ : ℝ := ℓ (v - u) - B u (v - u)
    have hδ : 0 < δ := sub_pos.mpr hlt
    set M : ℝ := B (v - u) (v - u)
    have hM : 0 ≤ M := hPos (v - u)
    set t : ℝ := min 1 (δ / (M + 1))
    have ht_pos : 0 < t := lt_min one_pos (div_pos hδ (by linarith))
    have ht_le_one : t ≤ 1 := min_le_left 1 _
    have ht_le_div : t ≤ δ / (M + 1) := min_le_right 1 _
    let w : V := (1 - t) • u + t • v
    have hwK : w ∈ K := hconv huK hv (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hw_sub : w - u = t • (v - u) := by
      dsimp only [w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hJ : B.dirichletEnergy ℓ u ≤ B.dirichletEnergy ℓ w := hmin hwK
    have hinc := dirichletEnergy_sub_eq_of_symm hSymm ℓ u w
    have hinc' : 0 ≤ B.dirichletEnergy ℓ w - B.dirichletEnergy ℓ u := sub_nonneg.mpr hJ
    rw [hw_sub, (B u).map_smul, ℓ.map_smul, B.map_smul, smul_apply, (B (v - u)).map_smul]
      at hinc
    simp only [smul_eq_mul] at hinc
    have hmul_pos : 0 ≤ -t * δ + (t * t / 2) * M := by
      change 0 ≤ -t * (ℓ (v - u) - B u (v - u)) + (t * t / 2) * B (v - u) (v - u)
      linarith
    have hdiv : 0 ≤ -δ + (t / 2) * M := by
      have hfac : -t * δ + (t * t / 2) * M = t * (-δ + (t / 2) * M) := by ring
      rw [hfac] at hmul_pos
      exact (mul_nonneg_iff_of_pos_left ht_pos).mp hmul_pos
    have hbound : (t / 2) * M ≤ (δ / (2 * (M + 1))) * M := by
      have hne : M + 1 ≠ 0 := by linarith
      have h1 : t / 2 ≤ δ / (2 * (M + 1)) := by
        calc t / 2 ≤ (δ / (M + 1)) / 2 := div_le_div_of_nonneg_right ht_le_div zero_le_two
          _ = δ / (2 * (M + 1)) := by field_simp
      exact mul_le_mul_of_nonneg_right h1 hM
    have hlt_half : (δ / (2 * (M + 1))) * M < δ := by
      have hM1 : M < 2 * (M + 1) := by linarith
      have hpos1 : 0 < 2 * (M + 1) := by linarith
      calc (δ / (2 * (M + 1))) * M = δ * (M / (2 * (M + 1))) := by ring
        _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos1).mpr hM1) hδ
        _ = δ := mul_one δ
    linarith

end DirichletMinimization

section HilbertLionsStampacchia

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Fréchet–Riesz equivalence** between `PaperLib.VariationalInequality.IsBilinVISolution` and
`GameTheory.IsVariationalInequalitySol` on a complete real inner product space `V`. -/
theorem isBilinVISolution_iff_isVariationalInequalitySol
    (B : V →L[ℝ] V →L[ℝ] ℝ) (K : Set V) (ℓ : StrongDual ℝ V) (u : V) :
    IsBilinVISolution B K ℓ u ↔
      GameTheory.IsVariationalInequalitySol K
        (fun x ↦ InnerProductSpace.continuousLinearMapOfBilin B x -
          (InnerProductSpace.toDual ℝ V).symm ℓ) u := by
  rw [isBilinVISolution_iff, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [inner_sub_left, InnerProductSpace.continuousLinearMapOfBilin_apply,
    InnerProductSpace.toDual_symm_apply, sub_nonneg]

/-- **Hilbert projection fixed-point characterization** of `IsBilinVISolution` for any step size
`0 < γ` on a nonempty closed convex subset `K` of a complete real inner product space `V`. -/
theorem isBilinVISolution_iff_hilbertProjection_eq
    (B : V →L[ℝ] V →L[ℝ] ℝ) {K : Set V} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (ℓ : StrongDual ℝ V) {γ : ℝ} (hγ : 0 < γ) (u : V) :
    IsBilinVISolution B K ℓ u ↔
      GameTheory.hilbertProjection K hne hclosed.isComplete hconv
        (u - γ • (InnerProductSpace.continuousLinearMapOfBilin B u -
          (InnerProductSpace.toDual ℝ V).symm ℓ)) = u :=
  (isBilinVISolution_iff_isVariationalInequalitySol B K ℓ u).trans
    (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hclosed.isComplete hconv hγ)

/-- **Bilinear Lions–Stampacchia theorem**: if `K` is a nonempty closed convex subset of a complete
real inner product space `V` and `B : V →L[ℝ] V →L[ℝ] ℝ` is coercive, then for every
`ℓ : StrongDual ℝ V` there exists a unique `u : V` solving `IsBilinVISolution B K ℓ u`. -/
theorem existsUnique_isBilinVISolution_of_isCoercive {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) {K : Set V} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (ℓ : StrongDual ℝ V) :
    ∃! u : V, IsBilinVISolution B K ℓ u := by
  obtain ⟨α, hα, hcoer⟩ := hB
  let A : V →L[ℝ] V := InnerProductSpace.continuousLinearMapOfBilin B
  let f : V := (InnerProductSpace.toDual ℝ V).symm ℓ
  let G : V → V := fun x ↦ A x - f
  let L : ℝ := max α (‖A‖ + 1)
  have hL : α ≤ L := le_max_left α (‖A‖ + 1)
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K α G := by
    intro x _ y _
    have hGx : G x - G y = A (x - y) := by
      dsimp only [G]
      rw [map_sub]
      abel
    rw [hGx, InnerProductSpace.continuousLinearMapOfBilin_apply]
    calc α * ‖x - y‖ ^ 2 = α * ‖x - y‖ * ‖x - y‖ := by ring
      _ ≤ B (x - y) (x - y) := hcoer (x - y)
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖G x - G y‖ ≤ L * ‖x - y‖ := by
    intro x _ y _
    have hGx : G x - G y = A (x - y) := by
      dsimp only [G]
      rw [map_sub]
      abel
    rw [hGx]
    calc ‖A (x - y)‖ ≤ ‖A‖ * ‖x - y‖ := A.le_opNorm (x - y)
      _ ≤ (‖A‖ + 1) * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_right α (‖A‖ + 1)) (norm_nonneg _)
  obtain ⟨u, hu, huniq⟩ := GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hne hclosed.isComplete hconv hα hL hstrong hlip
  exact ⟨u, (isBilinVISolution_iff_isVariationalInequalitySol B K ℓ u).mpr hu,
    fun v hv ↦ huniq v ((isBilinVISolution_iff_isVariationalInequalitySol B K ℓ v).mp hv)⟩

/-- **Unique Dirichlet energy minimizer under symmetric coercivity**: if `B` is symmetric and
coercive on a complete real inner product space `V`, `K` is nonempty, closed, and convex, and
`ℓ : StrongDual ℝ V`, then `B.dirichletEnergy ℓ` admits a unique minimizer on `K`. -/
theorem existsUnique_isMinOn_dirichletEnergy_of_isCoercive {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsCoercive B) (hSymm : ∀ x y : V, B x y = B y x)
    {K : Set V} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (ℓ : StrongDual ℝ V) :
    ∃! u : V, u ∈ K ∧ IsMinOn (B.dirichletEnergy ℓ) K u := by
  have hPos : ∀ x : V, 0 ≤ B x x := hB.apply_self_nonneg
  simp_rw [← isBilinVISolution_iff_isMinOn_dirichletEnergy hSymm hPos hconv ℓ]
  exact existsUnique_isBilinVISolution_of_isCoercive hB hne hclosed hconv ℓ

end HilbertLionsStampacchia

section ConformingSubspace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Conforming subspace variational inequality theorem**: for any complete submodule
`W : Submodule ℝ V`, any nonempty closed convex subset `K_h ⊆ (W : Set V)`, coercive
`B : V →L[ℝ] V →L[ℝ] ℝ`, and `ℓ : StrongDual ℝ V`, there exists a unique `u_h ∈ K_h` satisfying
`ℓ (v_h - u_h) ≤ B u_h (v_h - u_h)` for all `v_h ∈ K_h`. -/
theorem existsUnique_mem_isBilinVISolution_subspace (W : Submodule ℝ V) [CompleteSpace W]
    {K_h : Set V} (hsub : K_h ⊆ (W : Set V)) (hne : K_h.Nonempty) (hclosed : IsClosed K_h)
    (hconv : Convex ℝ K_h) {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) (ℓ : StrongDual ℝ V) :
    ∃! u_h ∈ K_h, ∀ v_h ∈ K_h, ℓ (v_h - u_h) ≤ B u_h (v_h - u_h) := by
  let K_W : Set W := Subtype.val ⁻¹' K_h
  have hne_W : K_W.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hne
    exact ⟨⟨w₀, hsub hw₀⟩, hw₀⟩
  have hclosed_W : IsClosed K_W := hclosed.preimage continuous_subtypeVal
  have hconv_W : Convex ℝ K_W := fun x hx y hy a b ha hb hab ↦ by
    change a • (x : V) + b • (y : V) ∈ K_h
    exact hconv hx hy ha hb hab
  let B_W : W →L[ℝ] W →L[ℝ] ℝ := B.bilinearComp W.subtypeL W.subtypeL
  let ℓ_W : StrongDual ℝ W := ℓ.comp W.subtypeL
  obtain ⟨u_W, hu_W, huniq_W⟩ := existsUnique_isBilinVISolution_of_isCoercive
    (hB.restrictSubmodule W) hne_W hclosed_W hconv_W ℓ_W
  refine ⟨(u_W : V), ⟨hu_W.mem, fun v_h hv_h ↦ ?_⟩, fun v_h ⟨hv_h_mem, hv_h_ineq⟩ ↦ ?_⟩
  · have hv_W : (⟨v_h, hsub hv_h⟩ : W) ∈ K_W := hv_h
    have hineq := hu_W.ineq hv_W
    simpa only [B_W, ℓ_W, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Submodule.coe_sub] using hineq
  · have hv_W : IsBilinVISolution B_W K_W ℓ_W ⟨v_h, hsub hv_h_mem⟩ := by
      refine ⟨hv_h_mem, fun z hz ↦ ?_⟩
      simpa only [B_W, ℓ_W, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, Submodule.coe_sub] using hv_h_ineq (z : V) hz
    exact congrArg Subtype.val (huniq_W ⟨v_h, hsub hv_h_mem⟩ hv_W)

end ConformingSubspace

section Witnesses

/-- Closed half-space `{x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0}` used as a concrete unilateral
obstacle set in `ℝ²`. -/
def planarHalfSpace : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 ≤ x 0}

/-- Membership characterization of `PaperLib.VariationalInequality.planarHalfSpace`. -/
@[simp, grind =]
lemma mem_planarHalfSpace_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarHalfSpace ↔ 1 ≤ x 0 := by
  rfl

/-- `PaperLib.VariationalInequality.planarHalfSpace` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_planarHalfSpace : IsClosed planarHalfSpace := by
  exact isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

/-- `PaperLib.VariationalInequality.planarHalfSpace` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_planarHalfSpace : Convex ℝ planarHalfSpace := by
  intro x hx y hy a b ha hb hab
  rw [mem_planarHalfSpace_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

/-- `PaperLib.VariationalInequality.planarHalfSpace` is nonempty, witnessed by `(1, 0)`. -/
theorem nonempty_planarHalfSpace : planarHalfSpace.Nonempty := by
  exact ⟨EuclideanSpace.single (0 : Fin 2) 1, by simp⟩

/-- **Positive symmetric witness on `EuclideanSpace ℝ (Fin 2)`**: for `B = innerSL ℝ` and
`ℓ = innerSL ℝ (WithLp.toLp 2 ![0, 2])` on `planarHalfSpace`, `u = (1, 2)` is the unique solution
of `IsBilinVISolution B planarHalfSpace ℓ` and the unique minimizer of `B.dirichletEnergy ℓ`. -/
theorem isBilinVISolution_innerSL_planarHalfSpace_iff (u : EuclideanSpace ℝ (Fin 2)) :
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      innerSL ℝ (WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ))
    IsBilinVISolution B planarHalfSpace ℓ u ↔ u = WithLp.toLp 2 (![1, 2] : Fin 2 → ℝ) := by
  intro B ℓ
  let u_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 2] : Fin 2 → ℝ)
  have hB : IsCoercive B :=
    ⟨1, one_pos, fun x ↦ by
      change 1 * ‖x‖ * ‖x‖ ≤ ⟪x, x⟫_ℝ
      rw [one_mul, ← sq, real_inner_self_eq_norm_sq]⟩
  have hsol : IsBilinVISolution B planarHalfSpace ℓ u_star := by
    refine ⟨by change (1 : ℝ) ≤ 1; exact le_rfl, fun v hv ↦ ?_⟩
    rw [mem_planarHalfSpace_iff] at hv
    change ⟪WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ), v - u_star⟫_ℝ ≤ ⟪u_star, v - u_star⟫_ℝ
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, u_star, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  exact ⟨fun hu ↦ eq_of_isBilinVISolution hB hu hsol, fun hu ↦ hu ▸ hsol⟩

/-- **Positive non-symmetric coercive witness on `EuclideanSpace ℝ (Fin 2)`**: for the coercive
non-symmetric form `ContinuousLinearMap.planarSkewAdvectionBilin 1` on `planarHalfSpace` with zero
forcing `ℓ = 0`, the unique solution is `(1, 1)` (distinct from the orthogonal projection `(1, 0)`
of `0`), separating bilinear VIs from orthogonal projection and energy minimization. -/
theorem isBilinVISolution_planarSkewAdvection_planarHalfSpace_iff
    (u : EuclideanSpace ℝ (Fin 2)) :
    IsBilinVISolution (ContinuousLinearMap.planarSkewAdvectionBilin 1) planarHalfSpace 0 u ↔
      u = WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ) := by
  let B := ContinuousLinearMap.planarSkewAdvectionBilin 1
  let u_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
  have hB : IsCoercive B := ContinuousLinearMap.isCoercive_planarSkewAdvectionBilin 1
  have hsol : IsBilinVISolution B planarHalfSpace 0 u_star := by
    refine ⟨by change (1 : ℝ) ≤ 1; exact le_rfl, fun v hv ↦ ?_⟩
    rw [mem_planarHalfSpace_iff] at hv
    simp only [zero_apply, B, ContinuousLinearMap.planarSkewAdvectionBilin_apply, PiLp.sub_apply,
      u_star, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  exact ⟨fun hu ↦ eq_of_isBilinVISolution hB hu hsol, fun hu ↦ hu ▸ hsol⟩

/-- **Negative witness 1 (necessity of closedness)**: on the bounded nonempty convex set
`K = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo 1 2 ∧ x 1 = 0}`, which is not closed, the
coercive bilinear form `innerSL ℝ` with `ℓ = 0` admits no variational inequality solution. -/
theorem not_exists_isBilinVISolution_Ioo_planar :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Ioo (1 : ℝ) 2 ∧ x 1 = 0}
    K.Nonempty ∧ Convex ℝ K ∧ ¬ IsClosed K ∧
      ¬ ∃ u : EuclideanSpace ℝ (Fin 2),
        IsBilinVISolution (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) K 0 u := by
  intro K
  have hne : K.Nonempty :=
    ⟨WithLp.toLp 2 (![3 / 2, 0] : Fin 2 → ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩
  have hconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨⟨hx1, hx2⟩, hx3⟩
    rcases hy with ⟨⟨hy1, hy2⟩, hy3⟩
    have h0_mem : a * x 0 + b * y 0 ∈ Set.Ioo (1 : ℝ) 2 :=
      convex_Ioo (1 : ℝ) 2 ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ha hb hab
    exact ⟨by change a * x 0 + b * y 0 ∈ Set.Ioo (1 : ℝ) 2; exact h0_mem,
      by change a * x 1 + b * y 1 = 0; rw [hx3, hy3, mul_zero, mul_zero, add_zero]⟩
  have hnot_closed : ¬ IsClosed K := by
    intro hcl
    let seq : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun n ↦ WithLp.toLp 2 (![1 + 1 / ((n : ℝ) + 2), 0] : Fin 2 → ℝ)
    let lim : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    have hmem : ∀ n, seq n ∈ K := fun n ↦ by
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        change 1 < 1 + 1 / ((n : ℝ) + 2)
        linarith
      · have hlt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        change 1 + 1 / ((n : ℝ) + 2) < 2
        linarith
    have hnorm_sub : ∀ n : ℕ, ‖seq n - lim‖ = 1 / ((n : ℝ) + 2) := fun n ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      have h0 : (seq n - lim) 0 = 1 / ((n : ℝ) + 2) := by
        change (1 + 1 / ((n : ℝ) + 2)) - 1 = 1 / ((n : ℝ) + 2)
        ring
      have h1 : (seq n - lim) 1 = 0 := by
        change (0 : ℝ) - 0 = 0
        ring
      rw [h0, h1]
      ring
    have hlim : Filter.Tendsto seq Filter.atTop (nhds lim) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [hnorm_sub]
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact hdiv
    have h1_mem : lim ∈ K := hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem)
    exact lt_irrefl (1 : ℝ) h1_mem.1.1
  refine ⟨hne, hconv, hnot_closed, ?_⟩
  rintro ⟨u, ⟨⟨hu1, hu2⟩, hu3⟩, hvi⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![(1 + u 0) / 2, 0] : Fin 2 → ℝ)
  have hvK : v ∈ K := ⟨⟨by change 1 < (1 + u 0) / 2; linarith,
    by change (1 + u 0) / 2 < 2; linarith⟩, rfl⟩
  have hineq := hvi v hvK
  change (0 : ℝ) ≤ ⟪u, v - u⟫_ℝ at hineq
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hineq
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, hu3,
    mul_zero, add_zero] at hineq
  have hv0 : v 0 = (1 + u 0) / 2 := rfl
  rw [hv0] at hineq
  nlinarith

/-- **Negative witness 2 (necessity of coercivity)**: for the zero bilinear form `B = 0` on
`planarHalfSpace` with nonzero functional `ℓ = EuclideanSpace.proj (𝕜 := ℝ) 0`, `B` is not
coercive and `IsBilinVISolution 0 planarHalfSpace ℓ` admits no solution. -/
theorem not_exists_isBilinVISolution_zero_bilin_planar :
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := 0
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    ¬ IsCoercive B ∧ ¬ ∃ u : EuclideanSpace ℝ (Fin 2), IsBilinVISolution B planarHalfSpace ℓ u := by
  intro B ℓ
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, hcoer⟩
    have h := hcoer (EuclideanSpace.single (0 : Fin 2) 1)
    have hn : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    change α * ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ *
        ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 0 at h
    rw [hn, mul_one, mul_one] at h
    linarith
  · rintro ⟨u, huK, hvi⟩
    have hvK : u + EuclideanSpace.single (0 : Fin 2) 1 ∈ planarHalfSpace := by
      rw [mem_planarHalfSpace_iff] at huK ⊢
      change 1 ≤ u 0 + (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
      simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte]
      linarith
    have hineq := hvi (u + EuclideanSpace.single (0 : Fin 2) 1) hvK
    rw [add_sub_cancel_left] at hineq
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 ≤ 0 at hineq
    simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte] at hineq
    linarith

end Witnesses

end PaperLib.VariationalInequality

end
