/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ConvexDomain
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.PoissonBoundary
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Linear second-order elliptic operators on `DomainCkHolderSpace`

This module sets up the linear second-order uniformly elliptic non-divergence operator
`L_E u = -(∑ᵢⱼ aᵢⱼ ∂ᵢⱼu + Du(b) - c u)` on `DomainCkHolderSpace 2 α U ℝ`, together with the two
global analytic ingredients needed for the Schauder a priori estimate and method of continuity:

1. **`EllipticCoeffs` and `nonDivOpCLM` / `nonDivZeroCLM`**:
   Uniformly elliptic `C^{0,α}(closure U)` coefficient packages `E = (a, b, c)` with `c ≥ 0`,
   the negative-Laplacian basepoint `EllipticCoeffs.negLaplacian`, the linear homotopy
   `EllipticCoeffs.homotopy t` preserving uniform ellipticity and `C^{0,α}` bounds for
   `t ∈ [0, 1]`, and the continuous linear operators `nonDivOpCLM` and `nonDivZeroCLM`.
2. **Global `C^{2,α}` interpolation** (`exists_c2alpha_interpolation`):
   On any bounded convex nonempty open set `U ⊆ ℝ^{m+1}`, for every `η > 0` there is `C_η > 0` with
   `‖u.iteratedFDeriv 1‖ + ‖u.iteratedFDeriv 2‖ ≤ η * [D²u]_α + C_η * ‖u.iteratedFDeriv 0‖`.
3. **Maximum-principle `C⁰` bound** (`norm_iteratedFDeriv_zero_le_of_nonDivZeroCLM`):
   For `u ∈ zeroBoundarySubmodule 2 α U ℝ`, `‖u.1.iteratedFDeriv 0‖` is controlled uniformly in
   `(E.lam, E.M, diam (closure U))` by `‖nonDivZeroCLM E u‖`, yielding injectivity of
   `nonDivZeroCLM`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace negLaplacianCLM negLaplacianCLM_apply_mem
  negLaplacianZeroCLM negLaplacianZeroCLM_apply)
open Filter Laplacian Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Uniformly elliptic `C^{0,α}` coefficient packages -/

section CoeffData

/-- Uniformly elliptic `C^{0,α}(closure Ω)` coefficient data for the second-order non-divergence
operator `L u = -(∑ᵢⱼ aᵢⱼ ∂ᵢⱼ u + Du(b) - c u)` with `c ≥ 0`. -/
structure EllipticCoeffs (m : ℕ) (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) where
  /-- Principal second-order matrix coefficient `a`. -/
  a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  /-- First-order drift vector field `b`. -/
  b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  /-- Nonnegative zeroth-order absorption coefficient `c`. -/
  c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ
  /-- Lower ellipticity constant `λ > 0`. -/
  lam : ℝ
  /-- Upper ellipticity constant `Λ`. -/
  Lam : ℝ
  /-- Uniform `C^{0,α}` bound `M` on `a`, `b`, and `c` over `closure Ω`. -/
  M : ℝ≥0
  /-- Positivity of `λ`. -/
  lam_pos : 0 < lam
  /-- Lower uniform ellipticity on `closure Ω`. -/
  elliptic_lower : ∀ x ∈ closure Ω, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
    lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ
  /-- Upper uniform ellipticity on `closure Ω`. -/
  elliptic_upper : ∀ x ∈ closure Ω, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
    (a x).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2
  /-- Entrywise uniform bound on `a` over `closure Ω`. -/
  a_bound : ∀ x ∈ closure Ω, ∀ i j, |a x i j| ≤ M
  /-- Entrywise `α`-Hölder regularity of `a` on `closure Ω`. -/
  a_holder : ∀ i j, HolderOnWith M α (fun x ↦ a x i j) (closure Ω)
  /-- Uniform norm bound on `b` over `closure Ω`. -/
  b_bound : ∀ x ∈ closure Ω, ‖b x‖ ≤ M
  /-- `α`-Hölder regularity of `b` on `closure Ω`. -/
  b_holder : HolderOnWith M α b (closure Ω)
  /-- Nonnegativity of `c` on `closure Ω`. -/
  c_nonneg : ∀ x ∈ closure Ω, 0 ≤ c x
  /-- Uniform bound on `c` over `closure Ω`. -/
  c_bound : ∀ x ∈ closure Ω, |c x| ≤ M
  /-- `α`-Hölder regularity of `c` on `closure Ω`. -/
  c_holder : HolderOnWith M α c (closure Ω)

namespace EllipticCoeffs

/-- The negative Laplacian coefficient package `(a = I, b = 0, c = 0)` with
constants `(1, 1, 1)`. -/
def negLaplacian {m : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
    EllipticCoeffs m α Ω where
  a := fun _ ↦ 1
  b := fun _ ↦ 0
  c := fun _ ↦ 0
  lam := 1
  Lam := 1
  M := 1
  lam_pos := one_pos
  elliptic_lower := fun _ _ ξ ↦ by simp [toQuadraticForm'_one]
  elliptic_upper := fun _ _ ξ ↦ by simp [toQuadraticForm'_one]
  a_bound := fun _ _ i j ↦ by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  a_holder := fun _ _ ↦ HolderOnWith.of_dist_le fun _ _ _ _ ↦ by
    simpa using Real.rpow_nonneg dist_nonneg _
  b_bound := fun _ _ ↦ by simp
  b_holder := HolderOnWith.of_dist_le fun _ _ _ _ ↦ by
    simpa using Real.rpow_nonneg dist_nonneg _
  c_nonneg := fun _ _ ↦ le_rfl
  c_bound := fun _ _ ↦ by simp
  c_holder := HolderOnWith.of_dist_le fun _ _ _ _ ↦ by
    simpa using Real.rpow_nonneg dist_nonneg _

@[simp]
theorem negLaplacian_a {m : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (negLaplacian α Ω).a x = 1 := by rfl

@[simp]
theorem negLaplacian_b {m : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (negLaplacian α Ω).b x = 0 := by rfl

@[simp]
theorem negLaplacian_c {m : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (negLaplacian α Ω).c x = 0 := by rfl

@[simp]
theorem negLaplacian_lam {m : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
    (negLaplacian α Ω).lam = 1 := by rfl

@[simp]
theorem negLaplacian_Lam {m : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
    (negLaplacian α Ω).Lam = 1 := by rfl

@[simp]
theorem negLaplacian_M {m : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
    (negLaplacian α Ω).M = 1 := by rfl

/-- Linear homotopy `(1 - t) • (-Δ) + t • E` for `t ∈ [0, 1]`, with uniform ellipticity and
Hölder bounds `(min 1 E.lam, max 1 E.Lam, max 1 E.M)` independent of `t`. -/
def homotopy {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    EllipticCoeffs m α Ω where
  a := fun x ↦ (1 - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + t • E.a x
  b := fun x ↦ t • E.b x
  c := fun x ↦ t * E.c x
  lam := min 1 E.lam
  Lam := max 1 E.Lam
  M := max 1 E.M
  lam_pos := lt_min one_pos E.lam_pos
  elliptic_lower := fun x hx ξ ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hq : ((1 - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + t • E.a x).toQuadraticForm'
        ξ = (1 - t) * ‖ξ‖ ^ 2 + t * (E.a x).toQuadraticForm' ξ := by
      rw [Matrix.toQuadraticForm'_add, Matrix.toQuadraticForm'_smul,
        Matrix.toQuadraticForm'_smul, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, toQuadraticForm'_one]
    rw [hq]
    have hlow := E.elliptic_lower x hx ξ
    have h1 : min 1 E.lam * ‖ξ‖ ^ 2 ≤ 1 * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : min 1 E.lam * ‖ξ‖ ^ 2 ≤ E.lam * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have h3 : (1 - t) * (min 1 E.lam * ‖ξ‖ ^ 2) ≤ (1 - t) * ‖ξ‖ ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_left h1 h1t
    have h4 : t * (min 1 E.lam * ‖ξ‖ ^ 2) ≤ t * (E.a x).toQuadraticForm' ξ :=
      mul_le_mul_of_nonneg_left (h2.trans hlow) ht.1
    linarith
  elliptic_upper := fun x hx ξ ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hq : ((1 - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + t • E.a x).toQuadraticForm'
        ξ = (1 - t) * ‖ξ‖ ^ 2 + t * (E.a x).toQuadraticForm' ξ := by
      rw [Matrix.toQuadraticForm'_add, Matrix.toQuadraticForm'_smul,
        Matrix.toQuadraticForm'_smul, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, toQuadraticForm'_one]
    rw [hq]
    have hup := E.elliptic_upper x hx ξ
    have h1 : 1 * ‖ξ‖ ^ 2 ≤ max 1 E.Lam * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : E.Lam * ‖ξ‖ ^ 2 ≤ max 1 E.Lam * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have h3 : (1 - t) * ‖ξ‖ ^ 2 ≤ (1 - t) * (max 1 E.Lam * ‖ξ‖ ^ 2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_left h1 h1t
    have h4 : t * (E.a x).toQuadraticForm' ξ ≤ t * (max 1 E.Lam * ‖ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hup.trans h2) ht.1
    linarith
  a_bound := fun x hx i j ↦ by
    have ht0 : 0 ≤ t := ht.1
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have h1ij : |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have ha := E.a_bound x hx i j
    have hM1 : (1 : ℝ) ≤ (max 1 E.M : ℝ≥0) := by exact_mod_cast le_max_left (1 : ℝ≥0) E.M
    have hMM : (E.M : ℝ) ≤ (max 1 E.M : ℝ≥0) := by exact_mod_cast le_max_right (1 : ℝ≥0) E.M
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm1 : (1 - t) * |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| ≤
        (1 - t) * (max 1 E.M : ℝ≥0) :=
      mul_le_mul_of_nonneg_left (h1ij.trans hM1) h1t
    have hterm2 : t * |E.a x i j| ≤ t * (max 1 E.M : ℝ≥0) :=
      mul_le_mul_of_nonneg_left (ha.trans hMM) ht0
    calc |(1 - t) * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j + t * E.a x i j|
        ≤ |(1 - t) * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| + |t * E.a x i j| :=
          abs_add_le _ _
      _ = (1 - t) * |(1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j| + t * |E.a x i j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
      _ ≤ (1 - t) * (max 1 E.M : ℝ≥0) + t * (max 1 E.M : ℝ≥0) := add_le_add hterm1 hterm2
      _ = (max 1 E.M : ℝ≥0) := by ring
  a_holder := fun i j ↦ HolderOnWith.of_dist_le fun x hx y hy ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Real.dist_eq]
    have hsub : (1 - t) * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j + t * E.a x i j -
        ((1 - t) * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j + t * E.a y i j) =
        t * (E.a x i j - E.a y i j) := by ring
    rw [hsub, abs_mul, abs_of_nonneg ht.1]
    have hH := (E.a_holder i j).dist_le hx hy
    rw [Real.dist_eq] at hH
    have hMM : (E.M : ℝ) ≤ (max 1 E.M : ℝ≥0) := by exact_mod_cast le_max_right (1 : ℝ≥0) E.M
    calc t * |E.a x i j - E.a y i j|
        ≤ 1 * ((E.M : ℝ) * dist x y ^ (α : ℝ)) := by
          exact mul_le_mul ht.2 hH (abs_nonneg _) zero_le_one
      _ ≤ (max 1 E.M : ℝ≥0) * dist x y ^ (α : ℝ) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right hMM (by positivity)
  b_bound := fun x hx ↦ by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    have hMM : (E.M : ℝ) ≤ (max 1 E.M : ℝ≥0) := by exact_mod_cast le_max_right (1 : ℝ≥0) E.M
    calc t * ‖E.b x‖ ≤ 1 * (E.M : ℝ) :=
          mul_le_mul ht.2 (E.b_bound x hx) (norm_nonneg _) zero_le_one
      _ ≤ (max 1 E.M : ℝ≥0) := by linarith
  b_holder := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1]
    have hH := E.b_holder.dist_le hx hy
    rw [dist_eq_norm] at hH
    have hMM : (E.M : ℝ) ≤ (max 1 E.M : ℝ≥0) := by exact_mod_cast le_max_right (1 : ℝ≥0) E.M
    calc t * ‖E.b x - E.b y‖
        ≤ 1 * ((E.M : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul ht.2 hH (norm_nonneg _) zero_le_one
      _ ≤ (max 1 E.M : ℝ≥0) * dist x y ^ (α : ℝ) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right hMM (by positivity)
  c_nonneg := fun x hx ↦ mul_nonneg ht.1 (E.c_nonneg x hx)
  c_bound := fun x hx ↦ by
    rw [abs_mul, abs_of_nonneg ht.1]
    have hMM : (E.M : ℝ) ≤ (max 1 E.M : ℝ≥0) := by exact_mod_cast le_max_right (1 : ℝ≥0) E.M
    calc t * |E.c x| ≤ 1 * (E.M : ℝ) :=
          mul_le_mul ht.2 (E.c_bound x hx) (abs_nonneg _) zero_le_one
      _ ≤ (max 1 E.M : ℝ≥0) := by linarith
  c_holder := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg ht.1]
    have hH := E.c_holder.dist_le hx hy
    rw [Real.dist_eq] at hH
    have hMM : (E.M : ℝ) ≤ (max 1 E.M : ℝ≥0) := by exact_mod_cast le_max_right (1 : ℝ≥0) E.M
    calc t * |E.c x - E.c y|
        ≤ 1 * ((E.M : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul ht.2 hH (abs_nonneg _) zero_le_one
      _ ≤ (max 1 E.M : ℝ≥0) * dist x y ^ (α : ℝ) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right hMM (by positivity)

@[simp]
theorem homotopy_a {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (E.homotopy ht).a x =
      (1 - t) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) + t • E.a x := by rfl

@[simp]
theorem homotopy_b {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (E.homotopy ht).b x = t • E.b x := by rfl

@[simp]
theorem homotopy_c {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (E.homotopy ht).c x = t * E.c x := by rfl

@[simp]
theorem homotopy_lam {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (E.homotopy ht).lam = min 1 E.lam := by rfl

@[simp]
theorem homotopy_Lam {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (E.homotopy ht).Lam = max 1 E.Lam := by rfl

@[simp]
theorem homotopy_M {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (E.homotopy ht).M = max 1 E.M := by rfl

theorem continuousOn_a {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α Ω) (hα : 0 < α) (i j : Fin (m + 1)) :
    ContinuousOn (fun x ↦ E.a x i j) (closure Ω) :=
  (E.a_holder i j).continuousOn hα

theorem continuousOn_b {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α Ω) (hα : 0 < α) :
    ContinuousOn E.b (closure Ω) :=
  E.b_holder.continuousOn hα

theorem continuousOn_c {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α Ω) (hα : 0 < α) :
    ContinuousOn E.c (closure Ω) :=
  E.c_holder.continuousOn hα

end EllipticCoeffs

end CoeffData

/-! ## Section 2: Continuous linear non-divergence operator on `DomainCkHolderSpace` -/

section NonDivOpCLM

private theorem eq_on_closure_of_eq_on_open_ell {m : ℕ} {U : Opens (Euc m)}
    {g₁ g₂ : closure (U : Set (Euc m)) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq : ∀ x (hx : x ∈ (U : Set (Euc m))),
      g₁ ⟨x, subset_closure hx⟩ = g₂ ⟨x, subset_closure hx⟩) :
    ∀ y, g₁ y = g₂ y := by
  have hdense : Dense {z : closure (U : Set (Euc m)) | z.val ∈ (U : Set (Euc m))} := by
    rw [dense_iff_inter_open]
    rintro V hV ⟨⟨x, hx⟩, hxV⟩
    obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨z, hzW, hzU⟩ := mem_closure_iff.1 hx W hW_open hxV
    exact ⟨⟨z, subset_closure hzU⟩, hzW, hzU⟩
  have hsub : {z : closure (U : Set (Euc m)) | z.val ∈ (U : Set (Euc m))} ⊆ {z | g₁ z = g₂ z} :=
    fun z hz ↦ heq z.val hz
  have hcl := closure_minimal hsub (isClosed_eq hg₁ hg₂)
  rw [hdense.closure_eq] at hcl
  exact fun y ↦ hcl (Set.mem_univ y)

private theorem curry0_iteratedFDeriv_zero_eq {m : ℕ} {k : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (f : DomainCkHolderSpace k α U ℝ) (y : closure (U : Set (Euc m))) :
    (f.iteratedFDeriv 0 y).curry0 = f y := by
  have h1 : Continuous fun z : closure (U : Set (Euc m)) ↦ (f.iteratedFDeriv 0 z).curry0 :=
    (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).continuous.comp (f.iteratedFDeriv 0).continuous
  have h2 : Continuous fun z : closure (U : Set (Euc m)) ↦ f z :=
    (continuousOn_iff_continuous_domRestrict.1 f.continuousOn_closure).congr fun z ↦ by
      change f.toAmbientFun z.val = f z
      rw [f.toAmbientFun_of_mem z.property, DomainCkHolderSpace.toFun_eq_coe]
  refine eq_on_closure_of_eq_on_open_ell h1 h2 (fun x hx ↦ ?_) y
  rw [← f.iteratedFDeriv_toAmbientFun_eq (0 : Fin (k + 1)) hx]
  simp only [Fin.val_zero, ContinuousMultilinearMap.curry0_apply, iteratedFDeriv_zero_apply,
    f.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]

private theorem norm_le_of_forall_mem_open {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    {U : Opens (Euc m)} (g : closure (U : Set (Euc m)) →ᵇ G) {B : ℝ} (hB : 0 ≤ B)
    (hmem : ∀ x (hx : x ∈ (U : Set (Euc m))), ‖g ⟨x, subset_closure hx⟩‖ ≤ B) :
    ‖g‖ ≤ B := by
  refine (BoundedContinuousFunction.norm_le hB).2 fun y ↦ ?_
  have hdense : Dense {z : closure (U : Set (Euc m)) | z.val ∈ (U : Set (Euc m))} := by
    rw [dense_iff_inter_open]
    rintro V hV ⟨⟨x, hx⟩, hxV⟩
    obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨z, hzW, hzU⟩ := mem_closure_iff.1 hx W hW_open hxV
    exact ⟨⟨z, subset_closure hzU⟩, hzW, hzU⟩
  have hsub : {z : closure (U : Set (Euc m)) | z.val ∈ (U : Set (Euc m))} ⊆ {z | ‖g z‖ ≤ B} :=
    fun z hz ↦ hmem z.val hz
  have hcl := closure_minimal hsub (isClosed_le g.continuous.norm continuous_const)
  rw [hdense.closure_eq] at hcl
  exact hcl (Set.mem_univ y)

private theorem holder_of_lipschitz_bounded {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {s : Set X} (hs_bdd : Bornology.IsBounded s) {α : ℝ≥0} (hα1 : α ≤ 1)
    {L : ℝ≥0} {f : X → Y} (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ L * dist x y) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤
      (L * (Metric.diam s).toNNReal ^ ((1 : ℝ) - α) : ℝ) * dist x y ^ (α : ℝ) := by
  intro x hx y hy
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · have hxy : x = y := dist_eq_zero.1 hd0.symm
    subst hxy
    simp only [sub_self, norm_zero, dist_self]
    positivity
  · have hsub : 0 ≤ (1 : ℝ) - α := sub_nonneg.2 (by exact_mod_cast hα1)
    have hdiam : dist x y ≤ (Metric.diam s).toNNReal := by
      have h1 := Metric.dist_le_diam_of_mem hs_bdd hx hy
      exact h1.trans (Real.le_coe_toNNReal _)
    have hsplit : dist x y = dist x y ^ ((1 : ℝ) - α) * dist x y ^ (α : ℝ) := by
      rw [← Real.rpow_add hdpos, sub_add_cancel, Real.rpow_one]
    have hpow : dist x y ^ ((1 : ℝ) - α) ≤ ((Metric.diam s).toNNReal : ℝ) ^ ((1 : ℝ) - α) :=
      Real.rpow_le_rpow dist_nonneg hdiam hsub
    calc ‖f x - f y‖
        ≤ L * dist x y := hf x hx y hy
      _ = L * (dist x y ^ ((1 : ℝ) - α) * dist x y ^ (α : ℝ)) := by rw [← hsplit]
      _ ≤ L * (((Metric.diam s).toNNReal : ℝ) ^ ((1 : ℝ) - α) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg dist_nonneg _)) L.coe_nonneg
      _ = (L * (Metric.diam s).toNNReal ^ ((1 : ℝ) - α) : ℝ) * dist x y ^ (α : ℝ) := by ring

/-- Pointwise evaluation of `L_E u = -(∑ᵢⱼ aᵢⱼ ∂ᵢⱼ u + Du(b) - c u)` on `closure U`. -/
def nonDivOpPoint {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (u : DomainCkHolderSpace 2 α U ℝ)
    (y : closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) : ℝ :=
  -(∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      E.a y.val i j * u.iteratedFDeriv 2 y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] +
    u.iteratedFDeriv 1 y ![E.b y.val] - E.c y.val * u y)

private theorem nonDivOpPoint_add {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (E : EllipticCoeffs m α (U : Set (Euc m)))
    (u v : DomainCkHolderSpace 2 α U ℝ) (y : closure (U : Set (Euc m))) :
    nonDivOpPoint E (u + v) y = nonDivOpPoint E u y + nonDivOpPoint E v y := by
  simp only [nonDivOpPoint, DomainCkHolderSpace.iteratedFDeriv_add, DomainCkHolderSpace.coe_add,
    Pi.add_apply, _root_.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem nonDivOpPoint_smul {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (E : EllipticCoeffs m α (U : Set (Euc m)))
    (r : ℝ) (u : DomainCkHolderSpace 2 α U ℝ) (y : closure (U : Set (Euc m))) :
    nonDivOpPoint E (r • u) y = r * nonDivOpPoint E u y := by
  simp only [nonDivOpPoint, DomainCkHolderSpace.iteratedFDeriv_smul, DomainCkHolderSpace.coe_smul,
    Pi.smul_apply, _root_.smul_apply, smul_eq_mul]
  have hsum :
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a y.val i j * (r * u.iteratedFDeriv 2 y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) =
      r * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a y.val i j * u.iteratedFDeriv 2 y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

private theorem norm_eval_iteratedFDeriv_two {m : ℕ}
    (T : Euc m [×2]→L[ℝ] ℝ) (i j : Fin (m + 1)) :
    |T ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ ‖T‖ := by
  have h := T.le_opNorm ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  exact h

private theorem norm_eval_iteratedFDeriv_one {m : ℕ}
    (T : Euc m [×1]→L[ℝ] ℝ) (v : Euc m) :
    |T ![v]| ≤ ‖T‖ * ‖v‖ := by
  have h := T.le_opNorm ![v]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Real.norm_eq_abs] at h
  exact h

private theorem nonDivOpPoint_bound {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (E : EllipticCoeffs m α (U : Set (Euc m)))
    (u : DomainCkHolderSpace 2 α U ℝ) (y : closure (U : Set (Euc m))) :
    |nonDivOpPoint E u y| ≤
      ((((m + 1 : ℕ) : ℝ) ^ 2 + 2) * (E.M : ℝ)) * ‖u‖ := by
  have h2_le : ‖u.iteratedFDeriv 2 y‖ ≤ ‖u‖ :=
    ((u.iteratedFDeriv 2).norm_coe_le_norm y).trans (u.norm_iteratedFDeriv_le 2)
  have h1_le : ‖u.iteratedFDeriv 1 y‖ ≤ ‖u‖ :=
    ((u.iteratedFDeriv 1).norm_coe_le_norm y).trans (u.norm_iteratedFDeriv_le 1)
  have h0_le : |u y| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using u.norm_apply_le y
  have hsum :
      |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a y.val i j * u.iteratedFDeriv 2 y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (E.M : ℝ) * ‖u‖ := by
    calc |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a y.val i j * u.iteratedFDeriv 2 y
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
        ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            |E.a y.val i j * u.iteratedFDeriv 2 y
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), (E.M : ℝ) * ‖u‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (E.a_bound y.val y.property i j)
            ((norm_eval_iteratedFDeriv_two _ i j).trans h2_le) (abs_nonneg _) E.M.coe_nonneg
      _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (E.M : ℝ) * ‖u‖ := by
          simp [sq]; ring
  have hdrift : |u.iteratedFDeriv 1 y ![E.b y.val]| ≤ (E.M : ℝ) * ‖u‖ := by
    calc |u.iteratedFDeriv 1 y ![E.b y.val]|
        ≤ ‖u.iteratedFDeriv 1 y‖ * ‖E.b y.val‖ := norm_eval_iteratedFDeriv_one _ _
      _ ≤ ‖u‖ * (E.M : ℝ) :=
          mul_le_mul h1_le (E.b_bound y.val y.property) (norm_nonneg _) (norm_nonneg _)
      _ = (E.M : ℝ) * ‖u‖ := mul_comm _ _
  have hzero : |E.c y.val * u y| ≤ (E.M : ℝ) * ‖u‖ := by
    rw [abs_mul]
    exact mul_le_mul (E.c_bound y.val y.property) h0_le (abs_nonneg _) E.M.coe_nonneg
  dsimp only [nonDivOpPoint]
  rw [abs_neg]
  have htri :
      |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a y.val i j * u.iteratedFDeriv 2 y
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] +
        u.iteratedFDeriv 1 y ![E.b y.val] - E.c y.val * u y| ≤
      |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a y.val i j * u.iteratedFDeriv 2 y
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| +
        |u.iteratedFDeriv 1 y ![E.b y.val]| + |E.c y.val * u y| := by
    have h1 := abs_sub
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a y.val i j * u.iteratedFDeriv 2 y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] +
        u.iteratedFDeriv 1 y ![E.b y.val]) (E.c y.val * u y)
    have h2 := abs_add_le
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a y.val i j * u.iteratedFDeriv 2 y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
      (u.iteratedFDeriv 1 y ![E.b y.val])
    linarith
  linarith

private theorem continuous_nonDivOpPoint {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (E : EllipticCoeffs m α (U : Set (Euc m))) (hα : 0 < α)
    (u : DomainCkHolderSpace 2 α U ℝ) :
    Continuous (nonDivOpPoint E u) := by
  have ha_cont : ∀ i j : Fin (m +
      1), Continuous fun y : closure (U : Set (Euc m)) ↦ E.a y.val i j :=
    fun i j ↦ continuousOn_iff_continuous_domRestrict.1 (E.continuousOn_a hα i j)
  have hb_cont : Continuous fun y : closure (U : Set (Euc m)) ↦ E.b y.val :=
    continuousOn_iff_continuous_domRestrict.1 (E.continuousOn_b hα)
  have hc_cont : Continuous fun y : closure (U : Set (Euc m)) ↦ E.c y.val :=
    continuousOn_iff_continuous_domRestrict.1 (E.continuousOn_c hα)
  have hu_cont : Continuous fun y : closure (U : Set (Euc m)) ↦ u y :=
    (continuousOn_iff_continuous_domRestrict.1 u.continuousOn_closure).congr fun y ↦ by
      change u.toAmbientFun y.val = u y
      rw [u.toAmbientFun_of_mem y.property, DomainCkHolderSpace.toFun_eq_coe]
  have hsum_cont : Continuous fun y : closure (U : Set (Euc m)) ↦
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a y.val i j * u.iteratedFDeriv 2 y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    refine (ha_cont i j).mul ?_
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]).continuous.comp
      (u.iteratedFDeriv 2).continuous
  have hdrift_cont : Continuous fun y : closure (U : Set (Euc m)) ↦
      u.iteratedFDeriv 1 y ![E.b y.val] := by
    have hcur : (fun y : closure (U : Set (Euc m)) ↦ u.iteratedFDeriv 1 y ![E.b y.val]) =
        fun y ↦ (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ (u.iteratedFDeriv 1 y))
            (E.b y.val) := by
      ext y
      simp [continuousMultilinearCurryFin1_apply]
    rw [hcur]
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc m) (F := ℝ)).continuous.comp
      (((continuousMultilinearCurryFin1 ℝ (Euc m) ℝ).continuous.comp
        (u.iteratedFDeriv 1).continuous).prodMk hb_cont)
  exact ((hsum_cont.add hdrift_cont).sub (hc_cont.mul hu_cont)).neg

/-- Explicit `C^{0,α}` multiplier for `nonDivOpCLM` in terms of `m`, `α`, `diam(closure U)`,
and `E.M`. -/
private def nonDivOpHolderConst (m : ℕ) (α : ℝ≥0) (U : Opens (Euc m)) (M : ℝ≥0) : ℝ≥0 :=
  let D : ℝ≥0 := (Metric.diam (closure (U : Set (Euc m)))).toNNReal ^ ((1 : ℝ) - α)
  (2 * ((m + 1 : ℝ≥0) ^ 2) + 2 + 2 * D) * M

private theorem nonDivOpPoint_holder {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (hU_bdd : Bornology.IsBounded (U : Set (Euc m))) (hU_conv : Convex ℝ (U : Set (Euc m)))
    (hα1 : α ≤ 1) (E : EllipticCoeffs m α (U : Set (Euc m)))
    (u : DomainCkHolderSpace 2 α U ℝ) :
    HolderWith (nonDivOpHolderConst m α U E.M * ‖u‖₊) α (nonDivOpPoint E u) := by
  classical
  let D : ℝ≥0 := (Metric.diam (closure (U : Set (Euc m)))).toNNReal ^ ((1 : ℝ) - α)
  have hcl_bdd : Bornology.IsBounded (closure (U : Set (Euc m))) := hU_bdd.closure
  have h2_le : ∀ y, ‖u.iteratedFDeriv 2 y‖ ≤ ‖u‖ := fun y ↦
    ((u.iteratedFDeriv 2).norm_coe_le_norm y).trans (u.norm_iteratedFDeriv_le 2)
  have h1_le : ∀ y, ‖u.iteratedFDeriv 1 y‖ ≤ ‖u‖ := fun y ↦
    ((u.iteratedFDeriv 1).norm_coe_le_norm y).trans (u.norm_iteratedFDeriv_le 1)
  have h0_le : ∀ y, |u y| ≤ ‖u‖ := fun y ↦ by
    simpa only [Real.norm_eq_abs] using u.norm_apply_le y
  have h2_hol : ∀ x y : closure (U : Set (Euc m)),
      ‖u.iteratedFDeriv 2 x - u.iteratedFDeriv 2 y‖ ≤ ‖u‖ * dist x y ^ (α : ℝ) := fun x y ↦ by
    have hx : u.iteratedFDeriv 2 x = u.iteratedFDerivHolder x := by
      change u.iteratedFDeriv (Fin.last 2) x = u.iteratedFDerivHolder x
      rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    have hy : u.iteratedFDeriv 2 y = u.iteratedFDerivHolder y := by
      change u.iteratedFDeriv (Fin.last 2) y = u.iteratedFDerivHolder y
      rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    rw [hx, hy, ← dist_eq_norm]
    exact (u.iteratedFDerivHolder.holderWith.dist_le x y).trans
      (mul_le_mul_of_nonneg_right u.nnHolderNorm_iteratedFDerivHolder_le (by positivity))
  have h1_hol : ∀ x y : closure (U : Set (Euc m)),
      ‖u.iteratedFDeriv 1 x - u.iteratedFDeriv 1 y‖ ≤
        ((D : ℝ) * ‖u‖) * dist x y ^ (α : ℝ) := fun x y ↦ by
    have h := holder_of_lipschitz_bounded hcl_bdd hα1 (L := ‖u‖₊)
      (f := fun z ↦ if hz : z ∈ closure (U : Set (Euc m)) then u.iteratedFDeriv 1 ⟨z, hz⟩ else 0)
      (fun a ha b hb ↦ by
        simp only [ha, hb, ↓reduceDIte]
        have h' := (u.holderWith_one_iteratedFDeriv_of_lt hU_conv 1).dist_le ⟨a, ha⟩ ⟨b, hb⟩
        simpa only [dist_eq_norm, Subtype.dist_eq, NNReal.coe_one, Real.rpow_one, coe_nnNorm,
          Fin.castSucc_one] using h')
      x.val x.property y.val y.property
    simp only [x.property, y.property, ↓reduceDIte, coe_nnNorm] at h
    calc ‖u.iteratedFDeriv 1 x - u.iteratedFDeriv 1 y‖
        ≤ (‖u‖ * (Metric.diam (closure (U : Set (Euc m)))).toNNReal ^ ((1 : ℝ) - α)) *
            dist x.val y.val ^ (α : ℝ) := h
      _ = ((D : ℝ) * ‖u‖) * dist x y ^ (α : ℝ) := by
          dsimp only [D]
          rw [Subtype.dist_eq]
          push_cast; ring
  have h0_hol : ∀ x y : closure (U : Set (Euc m)),
      |u x - u y| ≤ ((D : ℝ) * ‖u‖) * dist x y ^ (α : ℝ) := fun x y ↦ by
    have h := holder_of_lipschitz_bounded hcl_bdd hα1 (L := ‖u‖₊)
      (f := fun z ↦ if hz : z ∈ closure (U : Set (Euc m)) then u.iteratedFDeriv 0 ⟨z, hz⟩ else 0)
      (fun a ha b hb ↦ by
        simp only [ha, hb, ↓reduceDIte]
        have h' := (u.holderWith_one_iteratedFDeriv_of_lt hU_conv 0).dist_le ⟨a, ha⟩ ⟨b, hb⟩
        simpa only [dist_eq_norm, Subtype.dist_eq, NNReal.coe_one, Real.rpow_one, coe_nnNorm,
          Fin.castSucc_zero] using h')
      x.val x.property y.val y.property
    simp only [x.property, y.property, ↓reduceDIte, coe_nnNorm] at h
    have hcur : |u x - u y| = ‖u.iteratedFDeriv 0 x - u.iteratedFDeriv 0 y‖ := by
      rw [← Real.norm_eq_abs, ← curry0_iteratedFDeriv_zero_eq u x,
        ← curry0_iteratedFDeriv_zero_eq u y,
        ← (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).norm_map
          (u.iteratedFDeriv 0 x - u.iteratedFDeriv 0 y), map_sub]
      simp [continuousMultilinearCurryFin0_apply]
    rw [hcur]
    calc ‖u.iteratedFDeriv 0 x - u.iteratedFDeriv 0 y‖
        ≤ (‖u‖ * (Metric.diam (closure (U : Set (Euc m)))).toNNReal ^ ((1 : ℝ) - α)) *
            dist x.val y.val ^ (α : ℝ) := h
      _ = ((D : ℝ) * ‖u‖) * dist x y ^ (α : ℝ) := by
          dsimp only [D]
          rw [Subtype.dist_eq]
          push_cast; ring
  refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq]
  have hterm2 : ∀ i j : Fin (m + 1),
      |E.a x.val i j * u.iteratedFDeriv 2 x ![EuclideanSpace.single i 1, EuclideanSpace.single j
          1] -
        E.a y.val i j * u.iteratedFDeriv 2 y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
      (2 * (E.M : ℝ) * ‖u‖) * dist x y ^ (α : ℝ) := fun i j ↦ by
    let e := ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]
    have hsplit :
        E.a x.val i j * u.iteratedFDeriv 2 x e - E.a y.val i j * u.iteratedFDeriv 2 y e =
        E.a x.val i j * (u.iteratedFDeriv 2 x - u.iteratedFDeriv 2 y) e +
        (E.a x.val i j - E.a y.val i j) * u.iteratedFDeriv 2 y e := by
      simp only [_root_.sub_apply]; ring
    rw [hsplit]
    have hA : |E.a x.val i j * (u.iteratedFDeriv 2 x - u.iteratedFDeriv 2 y) e| ≤
        (E.M : ℝ) * (‖u‖ * dist x y ^ (α : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul (E.a_bound x.val x.property i j)
        ((norm_eval_iteratedFDeriv_two _ i j).trans (h2_hol x y)) (abs_nonneg _) E.M.coe_nonneg
    have hB : |(E.a x.val i j - E.a y.val i j) * u.iteratedFDeriv 2 y e| ≤
        ((E.M : ℝ) * dist x y ^ (α : ℝ)) * ‖u‖ := by
      rw [abs_mul]
      have haH := (E.a_holder i j).dist_le x.property y.property
      rw [Real.dist_eq, ← Subtype.dist_eq (x := x) (y := y)] at haH
      exact mul_le_mul haH ((norm_eval_iteratedFDeriv_two _ i j).trans (h2_le y))
        (abs_nonneg _) (by positivity)
    linarith [abs_add_le
      (E.a x.val i j * (u.iteratedFDeriv 2 x - u.iteratedFDeriv 2 y) e)
      ((E.a x.val i j - E.a y.val i j) * u.iteratedFDeriv 2 y e)]
  have hsum2 :
      |(∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a x.val i j * u.iteratedFDeriv 2 x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) -
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a y.val i j * u.iteratedFDeriv 2 y
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])| ≤
      (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (E.M : ℝ) * ‖u‖) * dist x y ^ (α : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin (m + 1), (∑ j : Fin (m + 1),
            E.a x.val i j * u.iteratedFDeriv 2 x
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] -
          ∑ j : Fin (m + 1),
            E.a y.val i j * u.iteratedFDeriv 2 y
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])|
        ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            |E.a x.val i j * u.iteratedFDeriv 2 x
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] -
            E.a y.val i j * u.iteratedFDeriv 2 y
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1),
            (2 * (E.M : ℝ) * ‖u‖) * dist x y ^ (α : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm2 i j
      _ = (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (E.M : ℝ) * ‖u‖) * dist x y ^ (α : ℝ) := by
          simp [sq]; ring
  have hterm1 :
      |u.iteratedFDeriv 1 x ![E.b x.val] - u.iteratedFDeriv 1 y ![E.b y.val]| ≤
      ((1 + (D : ℝ)) * (E.M : ℝ) * ‖u‖) * dist x y ^ (α : ℝ) := by
    have hsplit :
        u.iteratedFDeriv 1 x ![E.b x.val] - u.iteratedFDeriv 1 y ![E.b y.val] =
        (u.iteratedFDeriv 1 x - u.iteratedFDeriv 1 y) ![E.b x.val] +
        u.iteratedFDeriv 1 y ![E.b x.val - E.b y.val] := by
      have hlin : u.iteratedFDeriv 1 y ![E.b x.val - E.b y.val] =
          u.iteratedFDeriv 1 y ![E.b x.val] - u.iteratedFDeriv 1 y ![E.b y.val] := by
        have heq := (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ (u.iteratedFDeriv 1 y)).map_sub
          (E.b x.val) (E.b y.val)
        simpa [continuousMultilinearCurryFin1_apply, Matrix.cons_val_fin_one] using heq
      rw [hlin, _root_.sub_apply]
      ring
    rw [hsplit]
    have hA : |(u.iteratedFDeriv 1 x - u.iteratedFDeriv 1 y) ![E.b x.val]| ≤
        ((D : ℝ) * ‖u‖ * dist x y ^ (α : ℝ)) * (E.M : ℝ) := by
      calc |(u.iteratedFDeriv 1 x - u.iteratedFDeriv 1 y) ![E.b x.val]|
          ≤ ‖u.iteratedFDeriv 1 x - u.iteratedFDeriv 1 y‖ * ‖E.b x.val‖ :=
            norm_eval_iteratedFDeriv_one _ _
        _ ≤ (((D : ℝ) * ‖u‖) * dist x y ^ (α : ℝ)) * (E.M : ℝ) :=
            mul_le_mul (h1_hol x y) (E.b_bound x.val x.property) (norm_nonneg _) (by positivity)
    have hB : |u.iteratedFDeriv 1 y ![E.b x.val - E.b y.val]| ≤
        ‖u‖ * ((E.M : ℝ) * dist x y ^ (α : ℝ)) := by
      have hbH := E.b_holder.dist_le x.property y.property
      rw [dist_eq_norm, ← Subtype.dist_eq (x := x) (y := y)] at hbH
      calc |u.iteratedFDeriv 1 y ![E.b x.val - E.b y.val]|
          ≤ ‖u.iteratedFDeriv 1 y‖ * ‖E.b x.val - E.b y.val‖ := norm_eval_iteratedFDeriv_one _ _
        _ ≤ ‖u‖ * ((E.M : ℝ) * dist x y ^ (α : ℝ)) :=
            mul_le_mul (h1_le y) hbH (norm_nonneg _) (norm_nonneg _)
    linarith [abs_add_le
      ((u.iteratedFDeriv 1 x - u.iteratedFDeriv 1 y) ![E.b x.val])
      (u.iteratedFDeriv 1 y ![E.b x.val - E.b y.val])]
  have hterm0 :
      |E.c x.val * u x - E.c y.val * u y| ≤
      ((1 + (D : ℝ)) * (E.M : ℝ) * ‖u‖) * dist x y ^ (α : ℝ) := by
    have hsplit : E.c x.val * u x - E.c y.val * u y =
        E.c x.val * (u x - u y) + (E.c x.val - E.c y.val) * u y := by ring
    rw [hsplit]
    have hA : |E.c x.val * (u x - u y)| ≤ (E.M : ℝ) * (((D : ℝ) * ‖u‖) * dist x y ^ (α : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul (E.c_bound x.val x.property) (h0_hol x y) (abs_nonneg _) E.M.coe_nonneg
    have hB : |(E.c x.val - E.c y.val) * u y| ≤ ((E.M : ℝ) * dist x y ^ (α : ℝ)) * ‖u‖ := by
      rw [abs_mul]
      have hcH := E.c_holder.dist_le x.property y.property
      rw [Real.dist_eq, ← Subtype.dist_eq (x := x) (y := y)] at hcH
      exact mul_le_mul hcH (h0_le y) (abs_nonneg _) (by positivity)
    linarith [abs_add_le (E.c x.val * (u x - u y)) ((E.c x.val - E.c y.val) * u y)]
  have hdiff :
      |nonDivOpPoint E u x - nonDivOpPoint E u y| ≤
      |(∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a x.val i j * u.iteratedFDeriv 2 x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) -
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a y.val i j * u.iteratedFDeriv 2 y
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])| +
      |u.iteratedFDeriv 1 x ![E.b x.val] - u.iteratedFDeriv 1 y ![E.b y.val]| +
      |E.c x.val * u x - E.c y.val * u y| := by
    dsimp only [nonDivOpPoint]
    have heq :
        -(∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a x.val i j * u.iteratedFDeriv 2 x
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] +
          u.iteratedFDeriv 1 x ![E.b x.val] - E.c x.val * u x) -
        -(∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a y.val i j * u.iteratedFDeriv 2 y
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] +
          u.iteratedFDeriv 1 y ![E.b y.val] - E.c y.val * u y) =
        -((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a x.val i j * u.iteratedFDeriv 2 x
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] -
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a y.val i j * u.iteratedFDeriv 2 y
              ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
          (u.iteratedFDeriv 1 x ![E.b x.val] - u.iteratedFDeriv 1 y ![E.b y.val]) -
          (E.c x.val * u x - E.c y.val * u y)) := by ring
    rw [heq, abs_neg]
    have h1 := abs_sub
      ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a x.val i j * u.iteratedFDeriv 2 x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a y.val i j * u.iteratedFDeriv 2 y
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
        (u.iteratedFDeriv 1 x ![E.b x.val] - u.iteratedFDeriv 1 y ![E.b y.val]))
      (E.c x.val * u x - E.c y.val * u y)
    have h2 := abs_add_le
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a x.val i j * u.iteratedFDeriv 2 x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a y.val i j * u.iteratedFDeriv 2 y
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
      (u.iteratedFDeriv 1 x ![E.b x.val] - u.iteratedFDeriv 1 y ![E.b y.val])
    linarith
  have hcomb : |nonDivOpPoint E u x - nonDivOpPoint E u y| ≤
      (((nonDivOpHolderConst m α U E.M * ‖u‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) := by
    have hval : ((nonDivOpHolderConst m α U E.M * ‖u‖₊ : ℝ≥0) : ℝ) =
        (2 * ((m + 1 : ℕ) : ℝ) ^ 2 + 2 + 2 * (D : ℝ)) * (E.M : ℝ) * ‖u‖ := by
      dsimp only [nonDivOpHolderConst, D]
      push_cast
      ring
    rw [hval]
    linarith
  exact hcomb

private def nonDivOpFun {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (E : EllipticCoeffs m α (U : Set (Euc m)))
    (u : DomainCkHolderSpace 2 α U ℝ) (x : Euc m) : ℝ := by
  classical
  exact if hx : x ∈ closure (U : Set (Euc m)) then nonDivOpPoint E u ⟨x, hx⟩ else 0

private theorem nonDivOpFun_of_mem_closure {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (E : EllipticCoeffs m α (U : Set (Euc m)))
    (u : DomainCkHolderSpace 2 α U ℝ) {x : Euc m} (hx : x ∈ closure (U : Set (Euc m))) :
    nonDivOpFun E u x = nonDivOpPoint E u ⟨x, hx⟩ := by
  classical
  simp [nonDivOpFun, hx]

private def nonDivOpRaw {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (hU_bdd : Bornology.IsBounded (U : Set (Euc m))) (hU_conv : Convex ℝ (U : Set (Euc m)))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (Euc m)))
    (u : DomainCkHolderSpace 2 α U ℝ) : DomainCkHolderSpace 0 α U ℝ :=
  DomainCkHolderSpace.ofContDiffOn (k := 0) hU_conv (nonDivOpFun E u)
    (by
      have hcont : ContinuousOn (nonDivOpFun E u) (closure (U : Set (Euc m))) :=
        continuousOn_iff_continuous_domRestrict.2
          ((continuous_nonDivOpPoint E hα u).congr fun y ↦
            (nonDivOpFun_of_mem_closure E u y.property).symm)
      simpa only [Nat.cast_zero] using contDiffOn_zero.2 (hcont.mono subset_closure))
    (fun i hi ↦ by
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      refine ⟨((((m + 1 : ℕ) : ℝ) ^ 2 + 2) * (E.M : ℝ)) * ‖u‖, fun x hx ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
        nonDivOpFun_of_mem_closure E u (subset_closure hx)]
      exact nonDivOpPoint_bound E u ⟨x, subset_closure hx⟩)
    hα
    (HolderOnWith.of_dist_le fun x hx y hy ↦ by
      have h0 : dist (iteratedFDeriv ℝ 0 (nonDivOpFun E u) x)
          (iteratedFDeriv ℝ 0 (nonDivOpFun E u) y) =
          dist (nonDivOpFun E u x) (nonDivOpFun E u y) := by
        rw [dist_eq_norm, dist_eq_norm]
        have hnorm := (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).norm_map
          (iteratedFDeriv ℝ 0 (nonDivOpFun E u) x - iteratedFDeriv ℝ 0 (nonDivOpFun E u) y)
        simpa [_root_.sub_apply] using hnorm.symm
      rw [h0, nonDivOpFun_of_mem_closure E u (subset_closure hx),
        nonDivOpFun_of_mem_closure E u (subset_closure hy)]
      have hH := (nonDivOpPoint_holder hU_bdd hU_conv hα1 E u).dist_le
        ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩
      simpa only [Subtype.dist_eq] using hH)

private theorem nonDivOpRaw_apply {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (hU_bdd : Bornology.IsBounded (U : Set (Euc m))) (hU_conv : Convex ℝ (U : Set (Euc m)))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (Euc m)))
    (u : DomainCkHolderSpace 2 α U ℝ) (y : closure (U : Set (Euc m))) :
    nonDivOpRaw hU_bdd hU_conv hα hα1 E u y = nonDivOpPoint E u y := by
  have hcont : ContinuousOn (nonDivOpFun E u) (closure (U : Set (Euc m))) :=
    continuousOn_iff_continuous_domRestrict.2
      ((continuous_nonDivOpPoint E hα u).congr fun z ↦
        (nonDivOpFun_of_mem_closure E u z.property).symm)
  dsimp only [nonDivOpRaw]
  rw [DomainCkHolderSpace.ofContDiffOn_apply_closure (k := 0) hU_conv (nonDivOpFun E u) hcont,
    nonDivOpFun_of_mem_closure E u y.property]

private theorem norm_nonDivOpRaw_le {m : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (hU_bdd : Bornology.IsBounded (U : Set (Euc m))) (hU_conv : Convex ℝ (U : Set (Euc m)))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (Euc m)))
    (u : DomainCkHolderSpace 2 α U ℝ) :
    ‖nonDivOpRaw hU_bdd hU_conv hα hα1 E u‖ ≤
      (((((m + 1 : ℕ) : ℝ) ^ 2 + 2) * (E.M : ℝ)) + (nonDivOpHolderConst m α U E.M : ℝ)) * ‖u‖ := by
  let f := nonDivOpRaw hU_bdd hU_conv hα hα1 E u
  have hpt : ∀ y : closure (U : Set (Euc m)),
      (f.iteratedFDeriv 0 y).curry0 = nonDivOpPoint E u y := fun y ↦
    (curry0_iteratedFDeriv_zero_eq f y).trans (nonDivOpRaw_apply hU_bdd hU_conv hα hα1 E u y)
  have hnorm0 : ‖f.iteratedFDeriv 0‖ ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 + 2) * (E.M : ℝ)) * ‖u‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun y ↦ ?_
    have hcur : ‖f.iteratedFDeriv 0 y‖ = |(f.iteratedFDeriv 0 y).curry0| := by
      rw [← Real.norm_eq_abs]
      exact ((continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).norm_map _).symm
    rw [hcur, hpt y]
    exact nonDivOpPoint_bound E u y
  have hH : HolderWith (nonDivOpHolderConst m α U E.M * ‖u‖₊) α
      (f.iteratedFDerivHolder : closure (U : Set (Euc m)) → _) := by
    refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    have hfx : f.iteratedFDeriv 0 x = f.iteratedFDerivHolder x := by
      change f.iteratedFDeriv (Fin.last 0) x = f.iteratedFDerivHolder x
      rw [← f.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    have hfy : f.iteratedFDeriv 0 y = f.iteratedFDerivHolder y := by
      change f.iteratedFDeriv (Fin.last 0) y = f.iteratedFDerivHolder y
      rw [← f.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    have hcur : dist (f.iteratedFDerivHolder x) (f.iteratedFDerivHolder y) =
        dist ((f.iteratedFDeriv 0 x).curry0) ((f.iteratedFDeriv 0 y).curry0) := by
      rw [← hfx, ← hfy, dist_eq_norm, dist_eq_norm,
        ← (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).norm_map
          (f.iteratedFDeriv 0 x - f.iteratedFDeriv 0 y),
        map_sub, continuousMultilinearCurryFin0_apply, continuousMultilinearCurryFin0_apply,
        ← ContinuousMultilinearMap.curry0_apply, ← ContinuousMultilinearMap.curry0_apply]
    rw [hcur, hpt x, hpt y]
    exact (nonDivOpPoint_holder hU_bdd hU_conv hα1 E u).dist_le x y
  have hH_le : (nnHolderNorm α (f.iteratedFDerivHolder : _) : ℝ) ≤
      (nonDivOpHolderConst m α U E.M : ℝ) * ‖u‖ := by
    exact_mod_cast hH.nnholderNorm_le
  rw [f.norm_eq, Fin.sum_univ_one]
  linarith

/-- The continuous linear second-order non-divergence elliptic operator
`L_E : C^{2,α}(closure U) →L[ℝ] C^{0,α}(closure U)` defined by
`L_E u = -(∑ᵢⱼ aᵢⱼ ∂ᵢⱼ u + Du(b) - c u)`. -/
def nonDivOpCLM {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    DomainCkHolderSpace 2 α U ℝ →L[ℝ] DomainCkHolderSpace 0 α U ℝ :=
  LinearMap.mkContinuous
    { toFun := nonDivOpRaw hU_bdd hU_conv hα hα1 E
      map_add' := fun u v ↦ DomainCkHolderSpace.ext fun y ↦ by
        simp only [DomainCkHolderSpace.coe_add, Pi.add_apply,
          nonDivOpRaw_apply, nonDivOpPoint_add]
      map_smul' := fun r u ↦ DomainCkHolderSpace.ext fun y ↦ by
        simp only [RingHom.id_apply, DomainCkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul,
          nonDivOpRaw_apply, nonDivOpPoint_smul] }
    (((((m + 1 : ℕ) : ℝ) ^ 2 + 2) * (E.M : ℝ)) + (nonDivOpHolderConst m α U E.M : ℝ))
    (norm_nonDivOpRaw_le hU_bdd hU_conv hα hα1 E)

@[simp]
theorem nonDivOpCLM_apply {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (u : DomainCkHolderSpace 2 α U ℝ) (y : closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    nonDivOpCLM hU_bdd hU_conv hα hα1 E u y = nonDivOpPoint E u y := by
  exact nonDivOpRaw_apply hU_bdd hU_conv hα hα1 E u y

/-- Explicit operator-norm bound for `nonDivOpCLM` in terms of `m`, `α`, `diam(closure U)`,
and `E.M`. -/
theorem norm_nonDivOpCLM_le {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    ‖nonDivOpCLM hU_bdd hU_conv hα hα1 E‖ ≤
      ((((m + 1 : ℕ) : ℝ) ^ 2 + 2) * (E.M : ℝ)) +
        ((2 * ((m + 1 : ℕ) : ℝ) ^ 2 + 2 +
          2 * ((Metric.diam (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))).toNNReal ^
            ((1 : ℝ) - α) : ℝ)) * (E.M : ℝ)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have h := norm_nonDivOpRaw_le hU_bdd hU_conv hα hα1 E u
  refine h.trans (le_of_eq ?_)
  dsimp only [nonDivOpHolderConst]
  push_cast
  ring

/-- At every interior point `x ∈ U`, `nonDivOpCLM E u` equals the classical non-divergence
expression `-(∑ᵢⱼ aᵢⱼ ∂ᵢⱼ u + Du(b) - c u)`. -/
theorem nonDivOpCLM_apply_mem {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (u : DomainCkHolderSpace 2 α U ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    nonDivOpCLM hU_bdd hU_conv hα hα1 E u ⟨x, subset_closure hx⟩ =
      -(∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u.toAmbientFun x (E.b x) - E.c x * u.toAmbientFun x) := by
  rw [nonDivOpCLM_apply, nonDivOpPoint]
  have h2 : u.iteratedFDeriv 2 ⟨x, subset_closure hx⟩ =
      iteratedFDeriv ℝ 2 u.toAmbientFun x :=
    (DomainCkHolderSpace.iteratedFDeriv_toAmbientFun_eq u (2 : Fin 3) hx).symm
  have h1 : u.iteratedFDeriv 1 ⟨x, subset_closure hx⟩ =
      iteratedFDeriv ℝ 1 u.toAmbientFun x :=
    (DomainCkHolderSpace.iteratedFDeriv_toAmbientFun_eq u (1 : Fin 3) hx).symm
  have h0 : u ⟨x, subset_closure hx⟩ = u.toAmbientFun x := by
    rw [u.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
  rw [h2, h1, h0]
  congr 1
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedFDeriv_two_apply]
      simp
    · rw [iteratedFDeriv_one_apply]
      simp

/-- For `EllipticCoeffs.negLaplacian`, `nonDivOpCLM` agrees identically with
`negLaplacianCLM`. -/
theorem nonDivOpCLM_negLaplacian {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1) :
    nonDivOpCLM hU_bdd hU_conv hα hα1
        (EllipticCoeffs.negLaplacian α (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) =
      negLaplacianCLM := by
  ext1 u
  refine DomainCkHolderSpace.ext_on_open fun x hx ↦ ?_
  simp only [DomainCkHolderSpace.toFun_eq_coe]
  rw [nonDivOpCLM_apply_mem hU_bdd hU_conv hα hα1 _ u hx,
    negLaplacianCLM_apply_mem u hx]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u.toAmbientFun) x :=
    ((u.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).hasFDerivAt_fderiv le_rfl).differentiableAt
  have hlap := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) hdiff
  simp only [EllipticCoeffs.negLaplacian_a, EllipticCoeffs.negLaplacian_b,
    EllipticCoeffs.negLaplacian_c, Matrix.one_apply, map_zero, zero_mul, sub_zero, add_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hlap]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) i = EuclideanSpace.single i 1 := by
    ext j
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
  rw [hbi]
  have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp
    x hdiff.hasFDerivAt).fderiv
  have hval := congrArg (fun L : Euc m →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1)) hcomp
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] using hval.symm

/-- Along the homotopy `E.homotopy ht`, `nonDivOpCLM` is the linear convex combination
`(1 - t) • negLaplacianCLM + t • nonDivOpCLM E`. -/
theorem nonDivOpCLM_homotopy {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nonDivOpCLM hU_bdd hU_conv hα hα1 (E.homotopy ht) =
      (1 - t) • negLaplacianCLM + t • nonDivOpCLM hU_bdd hU_conv hα hα1 E := by
  rw [← nonDivOpCLM_negLaplacian hU_bdd hU_conv hα hα1]
  ext1 u
  refine DomainCkHolderSpace.ext fun y ↦ ?_
  simp only [_root_.add_apply, _root_.smul_apply,
    DomainCkHolderSpace.coe_add, DomainCkHolderSpace.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, nonDivOpCLM_apply, nonDivOpPoint, EllipticCoeffs.homotopy_a,
    EllipticCoeffs.homotopy_b, EllipticCoeffs.homotopy_c, EllipticCoeffs.negLaplacian_a,
    EllipticCoeffs.negLaplacian_b, EllipticCoeffs.negLaplacian_c, Matrix.add_apply,
    Matrix.smul_apply, zero_mul, sub_zero]
  have hvec : ∀ v : Euc m, Fin.snoc (0 : Fin 0 → Euc m) v = ![v] := fun v ↦
    funext fun k ↦ by fin_cases k; rfl
  have h0 : u.iteratedFDeriv 1 y ![0] = 0 := by
    have hz := (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ (u.iteratedFDeriv 1 y)).map_zero
    simp only [continuousMultilinearCurryFin1_apply, hvec] at hz
    exact hz
  have h1 : u.iteratedFDeriv 1 y ![t • E.b y.val] = t * u.iteratedFDeriv 1 y ![E.b y.val] := by
    have hsm := (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ (u.iteratedFDeriv 1 y)).map_smul
      t (E.b y.val)
    simp only [continuousMultilinearCurryFin1_apply, smul_eq_mul, hvec] at hsm
    exact hsm
  have h2 :
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((1 - t) * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j + t * E.a y.val i j) *
          u.iteratedFDeriv 2 y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      (1 - t) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j *
          u.iteratedFDeriv 2 y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] +
      t * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a y.val i j *
          u.iteratedFDeriv 2 y ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [h0, h1, h2]
  ring

/-- Restriction of `nonDivOpCLM` to the zero-boundary subspace
`zeroBoundarySubmodule 2 α U ℝ`. -/
def nonDivZeroCLM {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    DomainCkHolderSpace.zeroBoundarySubmodule 2 α U ℝ →L[ℝ]
      DomainCkHolderSpace 0 α U ℝ :=
  (nonDivOpCLM hU_bdd hU_conv hα hα1 E).comp
    (DomainCkHolderSpace.zeroBoundarySubmodule 2 α U ℝ).subtypeL

@[simp]
theorem nonDivZeroCLM_apply {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α U ℝ) :
    nonDivZeroCLM hU_bdd hU_conv hα hα1 E u = nonDivOpCLM hU_bdd hU_conv hα hα1 E u.val := by
  rfl

theorem nonDivZeroCLM_homotopy {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nonDivZeroCLM hU_bdd hU_conv hα hα1 (E.homotopy ht) =
      (1 - t) • negLaplacianZeroCLM + t • nonDivZeroCLM hU_bdd hU_conv hα hα1 E := by
  ext1 u
  simp only [nonDivZeroCLM_apply, _root_.add_apply, _root_.smul_apply,
    negLaplacianZeroCLM_apply, nonDivOpCLM_homotopy]

end NonDivOpCLM

/-! ## Section 3: Global `C^{2,α}` interpolation on bounded convex open domains -/

section GlobalInterpolation

/-- On a bounded convex nonempty open set `U ⊆ ℝ^{m+1}`, the `C¹` and `C²` sup-norms of any
`u ∈ DomainCkHolderSpace 2 α U ℝ` are controlled by an arbitrarily small multiple of the `C^{2,α}`
Hessian seminorm plus a large multiple of the `C⁰` sup-norm. -/
theorem exists_c2alpha_interpolation {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_ne : (U : Set (EuclideanSpace ℝ (Fin (m + 1)))).Nonempty)
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) {η : ℝ} (hη : 0 < η) :
    ∃ C_η : ℝ, 0 < C_η ∧
      ∀ u : DomainCkHolderSpace 2 α U ℝ,
        ‖u.iteratedFDeriv 1‖ + ‖u.iteratedFDeriv 2‖ ≤
          η * (nnHolderNorm α (u.iteratedFDerivHolder :
              closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) → _) : ℝ) +
          C_η * ‖u.iteratedFDeriv 0‖ := by
  obtain ⟨z₀, hz₀⟩ := hU_ne
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 U.isOpen z₀ hz₀
  obtain ⟨R₀_raw, hR₀_raw⟩ := hU_bdd.subset_closedBall z₀
  let R₀ : ℝ := max R₀_raw 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdist_R₀ : ∀ x ∈ (U : Set (Euc m)), dist x z₀ ≤ R₀ := fun x hx ↦
    (mem_closedBall.1 (hR₀_raw hx)).trans (le_max_left _ _)
  -- Step 1: Interior shifted point `x_δ = (1 - δ) • x + δ • z₀` carries an inscribed ball in `U`.
  have hshift : ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ x ∈ (U : Set (Euc m)),
      closedBall ((1 - δ) • x + δ • z₀) (δ * r₀ / 2) ⊆ (U : Set (Euc m)) ∧
      dist x ((1 - δ) • x + δ • z₀) ≤ δ * R₀ := by
    intro δ hδ0 hδ1 x hx
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · let w : Euc m := z₀ + δ⁻¹ • (y - ((1 - δ) • x + δ • z₀))
      have hw_ball : w ∈ ball z₀ r₀ := by
        rw [mem_ball, dist_eq_norm]
        have hsub : w - z₀ = δ⁻¹ • (y - ((1 - δ) • x + δ • z₀)) := by
          dsimp only [w]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ0.le), ← dist_eq_norm]
        have hy' : dist y ((1 - δ) • x + δ • z₀) ≤ δ * r₀ / 2 := mem_closedBall.1 hy
        have hmul : δ⁻¹ * dist y ((1 - δ) • x + δ • z₀) ≤ δ⁻¹ * (δ * r₀ / 2) :=
          mul_le_mul_of_nonneg_left hy' (inv_nonneg.2 hδ0.le)
        have hcalc : δ⁻¹ * (δ * r₀ / 2) = r₀ / 2 := by field_simp [hδ0.ne']
        linarith
      have hy_comb : (1 - δ) • x + δ • w = y := by
        dsimp only [w]
        rw [smul_add, smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul]
        abel
      rw [← hy_comb]
      exact hU_conv hx (hr₀_sub hw_ball) (sub_nonneg.2 hδ1.le) hδ0.le (by ring)
    · rw [dist_eq_norm]
      have hsub : x - ((1 - δ) • x + δ • z₀) = δ • (x - z₀) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg hδ0.le, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hdist_R₀ x hx) hδ0.le
  -- Step 2: Parametric Hessian interpolation for every `δ ∈ (0, 1)`.
  have hhess : ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ u : DomainCkHolderSpace 2 α U ℝ,
      ‖u.iteratedFDeriv 2‖ ≤
        ((3 * (r₀ / 4) ^ (α : ℝ) + R₀ ^ (α : ℝ)) * δ ^ (α : ℝ)) *
          (nnHolderNorm α (u.iteratedFDerivHolder : closure (U : Set (Euc m)) → _) : ℝ) +
        (32 / (δ ^ 2 * r₀ ^ 2)) * ‖u.iteratedFDeriv 0‖ := by
    intro δ hδ0 hδ1 u
    let H : ℝ≥0 := nnHolderNorm α (u.iteratedFDerivHolder : closure (U : Set (Euc m)) → _)
    have hH_U : HolderOnWith H α (iteratedFDeriv ℝ 2 u.toAmbientFun) (U : Set (Euc m)) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have h2x : iteratedFDeriv ℝ 2 u.toAmbientFun x = u.iteratedFDeriv 2 ⟨x, subset_closure hx⟩ :=
        by simpa only [Fin.val_two] using u.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) hx
      have h2y : iteratedFDeriv ℝ 2 u.toAmbientFun y = u.iteratedFDeriv 2 ⟨y, subset_closure hy⟩ :=
        by simpa only [Fin.val_two] using u.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) hy
      have hfx : u.iteratedFDeriv 2 ⟨x, subset_closure hx⟩ =
          u.iteratedFDerivHolder ⟨x, subset_closure hx⟩ := by
        change u.iteratedFDeriv (Fin.last 2) _ = _
        rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
          HolderSpace.toBoundedContinuousFunction_apply]
      have hfy : u.iteratedFDeriv 2 ⟨y, subset_closure hy⟩ =
          u.iteratedFDerivHolder ⟨y, subset_closure hy⟩ := by
        change u.iteratedFDeriv (Fin.last 2) _ = _
        rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
          HolderSpace.toBoundedContinuousFunction_apply]
      rw [h2x, h2y, hfx, hfy]
      simpa only [Subtype.dist_eq] using
        u.iteratedFDerivHolder.holderWith.dist_le ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩
    have hM0 : ∀ y ∈ (U : Set (Euc m)), ‖u.toAmbientFun y‖ ≤ ‖u.iteratedFDeriv 0‖ := fun y hy ↦ by
      rw [u.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe]
      have hcur : ‖u ⟨y, subset_closure hy⟩‖ = ‖u.iteratedFDeriv 0 ⟨y, subset_closure hy⟩‖ := by
        rw [← curry0_iteratedFDeriv_zero_eq u ⟨y, subset_closure hy⟩]
        exact (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).norm_map _
      rw [hcur]
      exact (u.iteratedFDeriv 0).norm_coe_le_norm _
    refine norm_le_of_forall_mem_open (u.iteratedFDeriv 2) (by positivity) fun x hx ↦ ?_
    let xδ : Euc m := (1 - δ) • x + δ • z₀
    obtain ⟨hball, hdist⟩ := hshift δ hδ0 hδ1 x hx
    have hxδ_mem : xδ ∈ (U : Set (Euc m)) := hball (mem_closedBall_self (by positivity))
    have hball2 : closedBall xδ (2 * (δ * r₀ / 4)) ⊆ (U : Set (Euc m)) := by
      have heq : 2 * (δ * r₀ / 4) = δ * r₀ / 2 := by ring
      rwa [heq]
    have h_at_xδ := hH_U.norm_iteratedFDeriv_two_le_of_contDiffOn U.isOpen u.contDiffOn
      Subset.rfl hM0 (ε := δ * r₀ / 4) (by positivity) hball2
    have hdiff := hH_U.dist_le hx hxδ_mem
    rw [dist_eq_norm] at hdiff
    have htri : ‖iteratedFDeriv ℝ 2 u.toAmbientFun x‖ ≤
        ‖iteratedFDeriv ℝ 2 u.toAmbientFun xδ‖ +
        ‖iteratedFDeriv ℝ 2 u.toAmbientFun x - iteratedFDeriv ℝ 2 u.toAmbientFun xδ‖ := by
      have h := norm_add_le (iteratedFDeriv ℝ 2 u.toAmbientFun xδ)
        (iteratedFDeriv ℝ 2 u.toAmbientFun x - iteratedFDeriv ℝ 2 u.toAmbientFun xδ)
      simpa only [add_sub_cancel] using h
    have hrpow1 : (δ * r₀ / 4) ^ (α : ℝ) = (r₀ / 4) ^ (α : ℝ) * δ ^ (α : ℝ) := by
      have heq : δ * r₀ / 4 = (r₀ / 4) * δ := by ring
      rw [heq, Real.mul_rpow (by positivity) hδ0.le]
    have hrpow2 : dist x xδ ^ (α : ℝ) ≤ R₀ ^ (α : ℝ) * δ ^ (α : ℝ) := by
      calc dist x xδ ^ (α : ℝ)
          ≤ (δ * R₀) ^ (α : ℝ) := Real.rpow_le_rpow dist_nonneg hdist α.coe_nonneg
        _ = R₀ ^ (α : ℝ) * δ ^ (α : ℝ) := by
            rw [mul_comm, Real.mul_rpow hR₀_pos.le hδ0.le]
    have hfrac : 2 * ‖u.iteratedFDeriv 0‖ / (δ * r₀ / 4) ^ 2 =
        (32 / (δ ^ 2 * r₀ ^ 2)) * ‖u.iteratedFDeriv 0‖ := by
      field_simp [hδ0.ne', hr₀_pos.ne']
      ring
    have h2x : u.iteratedFDeriv 2 ⟨x, subset_closure hx⟩ = iteratedFDeriv ℝ 2 u.toAmbientFun x :=
      (u.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) hx).symm
    rw [h2x]
    have hH2 : (H : ℝ) * dist x xδ ^ (α : ℝ) ≤ (H : ℝ) * (R₀ ^ (α : ℝ) * δ ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left hrpow2 H.coe_nonneg
    rw [hfrac, hrpow1] at h_at_xδ
    linarith
  -- Step 3: Parametric gradient interpolation via `x_δ` + MVT on `[x, x_δ]`.
  have hgrad : ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ u : DomainCkHolderSpace 2 α U ℝ,
      ‖u.iteratedFDeriv 1‖ ≤
        (δ * r₀ / 2) ^ (1 + (α : ℝ)) *
          (nnHolderNorm α (u.iteratedFDerivHolder : closure (U : Set (Euc m)) → _) : ℝ) +
        (δ * R₀) * ‖u.iteratedFDeriv 2‖ +
        (2 / (δ * r₀)) * ‖u.iteratedFDeriv 0‖ := by
    intro δ hδ0 hδ1 u
    let H : ℝ≥0 := nnHolderNorm α (u.iteratedFDerivHolder : closure (U : Set (Euc m)) → _)
    have hH_U : HolderOnWith H α (iteratedFDeriv ℝ 2 u.toAmbientFun) (U : Set (Euc m)) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have h2x : iteratedFDeriv ℝ 2 u.toAmbientFun x = u.iteratedFDeriv 2 ⟨x, subset_closure hx⟩ :=
        by simpa only [Fin.val_two] using u.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) hx
      have h2y : iteratedFDeriv ℝ 2 u.toAmbientFun y = u.iteratedFDeriv 2 ⟨y, subset_closure hy⟩ :=
        by simpa only [Fin.val_two] using u.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) hy
      have hfx : u.iteratedFDeriv 2 ⟨x, subset_closure hx⟩ =
          u.iteratedFDerivHolder ⟨x, subset_closure hx⟩ := by
        change u.iteratedFDeriv (Fin.last 2) _ = _
        rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
          HolderSpace.toBoundedContinuousFunction_apply]
      have hfy : u.iteratedFDeriv 2 ⟨y, subset_closure hy⟩ =
          u.iteratedFDerivHolder ⟨y, subset_closure hy⟩ := by
        change u.iteratedFDeriv (Fin.last 2) _ = _
        rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
          HolderSpace.toBoundedContinuousFunction_apply]
      rw [h2x, h2y, hfx, hfy]
      simpa only [Subtype.dist_eq] using
        u.iteratedFDerivHolder.holderWith.dist_le ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩
    have hM0 : ∀ y ∈ (U : Set (Euc m)), ‖u.toAmbientFun y‖ ≤ ‖u.iteratedFDeriv 0‖ := fun y hy ↦ by
      rw [u.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe]
      have hcur : ‖u ⟨y, subset_closure hy⟩‖ = ‖u.iteratedFDeriv 0 ⟨y, subset_closure hy⟩‖ := by
        rw [← curry0_iteratedFDeriv_zero_eq u ⟨y, subset_closure hy⟩]
        exact (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).norm_map _
      rw [hcur]
      exact (u.iteratedFDeriv 0).norm_coe_le_norm _
    refine norm_le_of_forall_mem_open (u.iteratedFDeriv 1) (by positivity) fun x hx ↦ ?_
    let xδ : Euc m := (1 - δ) • x + δ • z₀
    obtain ⟨hball, hdist⟩ := hshift δ hδ0 hδ1 x hx
    have hxδ_mem : xδ ∈ (U : Set (Euc m)) := hball (mem_closedBall_self (by positivity))
    have h_at_xδ := hH_U.norm_fderiv_le_of_contDiffOn U.isOpen u.contDiffOn
      Subset.rfl hM0 (ε := δ * r₀ / 2) (by positivity) hball
    have hmvt : ‖fderiv ℝ u.toAmbientFun x - fderiv ℝ u.toAmbientFun xδ‖ ≤
        ‖u.iteratedFDeriv 2‖ * dist x xδ := by
      have h := hU_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fderiv ℝ u.toAmbientFun)
        (f' := fderiv ℝ (fderiv ℝ u.toAmbientFun))
        (C := ‖u.iteratedFDeriv 2‖)
        (fun y hy ↦ ((u.contDiffOn.contDiffAt (U.isOpen.mem_nhds hy)).hasFDerivAt_fderiv
          le_rfl).hasFDerivWithinAt)
        (fun y hy ↦ by
          have h2y : iteratedFDeriv ℝ 2 u.toAmbientFun y =
              u.iteratedFDeriv 2 ⟨y, subset_closure hy⟩ := by
            simpa only [Fin.val_two] using u.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) hy
          rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
            LinearIsometryEquiv.norm_map, h2y]
          exact (u.iteratedFDeriv 2).norm_coe_le_norm _)
        hxδ_mem hx
      simpa only [dist_eq_norm] using h
    have htri : ‖fderiv ℝ u.toAmbientFun x‖ ≤
        ‖fderiv ℝ u.toAmbientFun xδ‖ +
        ‖fderiv ℝ u.toAmbientFun x - fderiv ℝ u.toAmbientFun xδ‖ := by
      have h := norm_add_le (fderiv ℝ u.toAmbientFun xδ)
        (fderiv ℝ u.toAmbientFun x - fderiv ℝ u.toAmbientFun xδ)
      simpa only [add_sub_cancel] using h
    have h1x : ‖u.iteratedFDeriv 1 ⟨x, subset_closure hx⟩‖ = ‖fderiv ℝ u.toAmbientFun x‖ := by
      have h1eq : u.iteratedFDeriv 1 ⟨x, subset_closure hx⟩ =
          iteratedFDeriv ℝ 1 u.toAmbientFun x := by
        simpa only [Fin.val_one] using (u.iteratedFDeriv_toAmbientFun_eq (1 : Fin 3) hx).symm
      rw [h1eq, norm_iteratedFDeriv_one]
    have hfrac : ‖u.iteratedFDeriv 0‖ / (δ * r₀ / 2) =
        (2 / (δ * r₀)) * ‖u.iteratedFDeriv 0‖ := by
      field_simp [hδ0.ne', hr₀_pos.ne']
    rw [h1x]
    have hmvt' : ‖u.iteratedFDeriv 2‖ * dist x xδ ≤ (δ * R₀) * ‖u.iteratedFDeriv 2‖ := by
      calc ‖u.iteratedFDeriv 2‖ * dist x xδ
          ≤ ‖u.iteratedFDeriv 2‖ * (δ * R₀) :=
            mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
        _ = (δ * R₀) * ‖u.iteratedFDeriv 2‖ := mul_comm _ _
    rw [hfrac] at h_at_xδ
    linarith
  -- Step 4: Choose `δ₂` for the gradient term and `δ₁` for the Hessian term so total `H`-coeff ≤ η.
  let A : ℝ := 3 * (r₀ / 4) ^ (α : ℝ) + R₀ ^ (α : ℝ)
  have hA_pos : 0 < A := by positivity
  let δ₂ : ℝ := min (1 / 2) (min (2 / r₀) (η / (2 * r₀)))
  have hδ₂_pos : 0 < δ₂ :=
    lt_min (by norm_num) (lt_min (div_pos two_pos hr₀_pos) (div_pos hη (by positivity)))
  have hδ₂_lt : δ₂ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ₂_le1 : δ₂ * r₀ / 2 ≤ 1 := by
    have h1 : δ₂ ≤ 2 / r₀ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ₂ * r₀ ≤ 2 := (le_div_iff₀ hr₀_pos).1 h1
    linarith
  have hδ₂_leη : δ₂ * r₀ / 2 ≤ η / 4 := by
    have h1 : δ₂ ≤ η / (2 * r₀) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : δ₂ * (2 * r₀) ≤ η := (le_div_iff₀ (by positivity)).1 h1
    linarith
  have hδ₂_pow : (δ₂ * r₀ / 2) ^ (1 + (α : ℝ)) ≤ η / 4 := by
    have hpow : (δ₂ * r₀ / 2) ^ (1 + (α : ℝ)) ≤ (δ₂ * r₀ / 2) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hδ₂_le1 (by linarith [α.coe_nonneg])
    rw [Real.rpow_one] at hpow
    exact hpow.trans hδ₂_leη
  let K : ℝ := 1 + δ₂ * R₀
  have hK_pos : 0 < K := by positivity
  let t₀ : ℝ := η / (2 * K * A)
  have ht₀_pos : 0 < t₀ := div_pos hη (by positivity)
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.2 hα
  let δ₁ : ℝ := min (1 / 2) (t₀ ^ (1 / (α : ℝ)))
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (Real.rpow_pos_of_pos ht₀_pos _)
  have hδ₁_lt : δ₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ₁_pow : δ₁ ^ (α : ℝ) ≤ t₀ := by
    have hle : δ₁ ≤ t₀ ^ (1 / (α : ℝ)) := min_le_right _ _
    calc δ₁ ^ (α : ℝ)
        ≤ (t₀ ^ (1 / (α : ℝ))) ^ (α : ℝ) := Real.rpow_le_rpow hδ₁_pos.le hle hα_pos.le
      _ = t₀ ^ ((1 / (α : ℝ)) * (α : ℝ)) := (Real.rpow_mul ht₀_pos.le _ _).symm
      _ = t₀ := by rw [one_div_mul_cancel hα_pos.ne', Real.rpow_one]
  have hKA_le : K * (A * δ₁ ^ (α : ℝ)) ≤ η / 2 := by
    calc K * (A * δ₁ ^ (α : ℝ))
        ≤ K * (A * t₀) := by gcongr
      _ = η / 2 := by
          dsimp only [t₀]
          field_simp [hK_pos.ne', hA_pos.ne']
  let C_η : ℝ := 2 / (δ₂ * r₀) + K * (32 / (δ₁ ^ 2 * r₀ ^ 2))
  refine ⟨C_η, by positivity, fun u ↦ ?_⟩
  let H : ℝ := (nnHolderNorm α (u.iteratedFDerivHolder : closure (U : Set (Euc m)) → _) : ℝ)
  have hH_nn : 0 ≤ H := NNReal.coe_nonneg _
  have hg := hgrad δ₂ hδ₂_pos hδ₂_lt u
  have hh := hhess δ₁ hδ₁_pos hδ₁_lt u
  have h1 : (δ₂ * r₀ / 2) ^ (1 + (α : ℝ)) * H ≤ (η / 4) * H :=
    mul_le_mul_of_nonneg_right hδ₂_pow hH_nn
  have h2 : K * ‖u.iteratedFDeriv 2‖ ≤
      K * ((A * δ₁ ^ (α : ℝ)) * H + (32 / (δ₁ ^ 2 * r₀ ^ 2)) * ‖u.iteratedFDeriv 0‖) :=
    mul_le_mul_of_nonneg_left hh hK_pos.le
  have h3 : (K * (A * δ₁ ^ (α : ℝ))) * H ≤ (η / 2) * H :=
    mul_le_mul_of_nonneg_right hKA_le hH_nn
  have h4 : ‖u.iteratedFDeriv 1‖ + ‖u.iteratedFDeriv 2‖ ≤
      (δ₂ * r₀ / 2) ^ (1 + (α : ℝ)) * H + K * ‖u.iteratedFDeriv 2‖ +
      (2 / (δ₂ * r₀)) * ‖u.iteratedFDeriv 0‖ := by
    dsimp only [K, H] at hg ⊢
    linarith
  dsimp only [C_η]
  nlinarith

end GlobalInterpolation

/-! ## Section 4: Maximum principle `C⁰` bound and injectivity of `nonDivZeroCLM` -/

section MaximumPrincipleBound

/-- Maximum-principle `C⁰` a priori bound for `nonDivZeroCLM`: on a bounded convex nonempty open
domain `U ⊆ ℝ^{m+1}`, every `u ∈ zeroBoundarySubmodule 2 α U ℝ` satisfies
`‖u.1.iteratedFDeriv 0‖ ≤ ((exp ((E.M / E.lam + 1) * diam (closure U)) - 1) / E.lam) * ‖L_E u‖`. -/
theorem norm_iteratedFDeriv_zero_le_of_nonDivZeroCLM {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_ne : (U : Set (EuclideanSpace ℝ (Fin (m + 1)))).Nonempty)
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α U ℝ) :
    ‖u.val.iteratedFDeriv 0‖ ≤
      ((Real.exp (((E.M : ℝ) / E.lam + 1) *
          Metric.diam (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))) - 1) / E.lam) *
        ‖nonDivZeroCLM hU_bdd hU_conv hα hα1 E u‖ := by
  let K : Set (Euc m) := closure (U : Set (Euc m))
  have hK_cpt : IsCompact K := hU_bdd.isCompact_closure
  have hint_K : interior K = (U : Set (Euc m)) := by
    have hne_int : (interior (U : Set (Euc m))).Nonempty := by
      rwa [U.isOpen.interior_eq]
    rw [hU_conv.interior_closure_eq_interior_of_nonempty_interior hne_int, U.isOpen.interior_eq]
  have hfr_K : frontier K = frontier (U : Set (Euc m)) := by
    rw [frontier, closure_closure, hint_K, frontier, U.isOpen.interior_eq]
  let F : ℝ := ‖nonDivZeroCLM hU_bdd hU_conv hα hα1 E u‖
  have hmp := abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier
    (K := K) hK_cpt (a := E.a) (b := E.b) (c := E.c) (f := u.val.toAmbientFun)
    (lam := E.lam) (β := (E.M : ℝ)) (M := 0) (F := F)
    E.lam_pos
    (fun x hx ξ ↦ E.elliptic_lower x (subset_closure (hint_K ▸ hx)) ξ)
    (fun x hx ↦ E.b_bound x (subset_closure (hint_K ▸ hx)))
    (fun x hx ↦ E.c_nonneg x (subset_closure (hint_K ▸ hx)))
    E.M.coe_nonneg (norm_nonneg _)
    u.val.continuousOn_closure
    (fun x hx ↦ u.val.contDiffOn.contDiffAt (U.isOpen.mem_nhds (hint_K ▸ hx)))
    (fun x hx ↦ by
      have hxU : x ∈ (U : Set (Euc m)) := hint_K ▸ hx
      have heq := nonDivOpCLM_apply_mem hU_bdd hU_conv hα hα1 E u.val hxU
      have hneg :
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a x i j * fderiv ℝ (fderiv ℝ u.val.toAmbientFun) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ u.val.toAmbientFun x (E.b x) - E.c x * u.val.toAmbientFun x =
          -(nonDivZeroCLM hU_bdd hU_conv hα hα1 E u ⟨x, subset_closure hxU⟩) := by
        rw [nonDivZeroCLM_apply, heq, neg_neg]
      rw [hneg, abs_neg]
      simpa only [Real.norm_eq_abs] using
        (nonDivZeroCLM hU_bdd hU_conv hα hα1 E u).norm_apply_le ⟨x, subset_closure hxU⟩)
    (fun x hx ↦ by
      have hxfr : x ∈ frontier (U : Set (Euc m)) := hfr_K ▸ hx
      have h0 : u.val ⟨x, frontier_subset_closure hxfr⟩ = 0 :=
        (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 u.property) x hxfr
      rw [u.val.toAmbientFun_of_mem (frontier_subset_closure hxfr),
        DomainCkHolderSpace.toFun_eq_coe, h0, abs_zero])
  have hcoeff_nn : 0 ≤ (Real.exp (((E.M : ℝ) / E.lam + 1) * Metric.diam K) - 1) / E.lam := by
    have h1 : 0 ≤ ((E.M : ℝ) / E.lam + 1) * Metric.diam K :=
      mul_nonneg (add_nonneg (div_nonneg E.M.coe_nonneg E.lam_pos.le) zero_le_one)
        Metric.diam_nonneg
    have hexp : 1 ≤ Real.exp (((E.M : ℝ) / E.lam + 1) * Metric.diam K) :=
      Real.one_le_exp h1
    exact div_nonneg (sub_nonneg.2 hexp) E.lam_pos.le
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hcoeff_nn (norm_nonneg _))).2 fun y ↦ ?_
  have hcur : ‖u.val.iteratedFDeriv 0 y‖ = |u.val.toAmbientFun y.val| := by
    rw [u.val.toAmbientFun_of_mem y.property, DomainCkHolderSpace.toFun_eq_coe, ← Real.norm_eq_abs,
      ← curry0_iteratedFDeriv_zero_eq u.val y]
    exact ((continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).norm_map _).symm
  rw [hcur]
  have hy := hmp y.property
  rw [zero_add, mul_div_right_comm] at hy
  exact hy

/-- The zero-boundary elliptic operator `nonDivZeroCLM E` is injective on every bounded convex
nonempty open domain `U ⊆ ℝ^{m+1}`. -/
theorem injective_nonDivZeroCLM {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_ne : (U : Set (EuclideanSpace ℝ (Fin (m + 1)))).Nonempty)
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    Function.Injective (nonDivZeroCLM hU_bdd hU_conv hα hα1 E) := by
  intro u v huv
  have hdiff : nonDivZeroCLM hU_bdd hU_conv hα hα1 E (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hbound := norm_iteratedFDeriv_zero_le_of_nonDivZeroCLM hU_ne hU_bdd hU_conv hα hα1 E (u - v)
  rw [hdiff, norm_zero, mul_zero] at hbound
  have h0 : (u - v).val.iteratedFDeriv 0 = 0 := norm_le_zero_iff.1 hbound
  have heq : (u - v).val = 0 := DomainCkHolderSpace.ext fun y ↦ by
    rw [DomainCkHolderSpace.coe_zero, Pi.zero_apply, ← curry0_iteratedFDeriv_zero_eq (u - v).val y,
      h0]
    simp
  exact sub_eq_zero.1 (Subtype.ext heq)

end MaximumPrincipleBound

end TauCeti.PDE

end
