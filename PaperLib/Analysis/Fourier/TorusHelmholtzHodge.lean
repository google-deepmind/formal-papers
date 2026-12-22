module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Planar Bravais Lattices, Reciprocal Calculus, and 2D Torus Fourier Analysis

This module develops two-dimensional Bravais lattices `Fourier.Lattice2D`, reciprocal basis
geometry and `ZLattice.dual` bridges, coordinate calculus and change-of-variables integration on
the reciprocal fundamental cell $D^*$, torus harmonic rigidity (`laplacian2D u = 0`), and Fourier
analysis on $D^*$ bridged to `TauCeti.UnitAddTorus` (including character orthogonality and
Parseval's identity).

## Main declarations

* `Fourier.Lattice2D`, `Fourier.Lattice2D.det`, `Fourier.Lattice2D.cellArea`,
  `Fourier.Lattice2D.b₁`, `Fourier.Lattice2D.b₂`, `Fourier.Lattice2D.directSubmodule`,
  `Fourier.Lattice2D.recSubmodule`, `Fourier.Lattice2D.dual_directSubmodule_eq`,
  `Fourier.Lattice2D.mem_recSubmodule_iff_mem_dual`, `Fourier.Lattice2D.vec`,
  `Fourier.Lattice2D.recVec`, `Fourier.Lattice2D.kEquiv`,
  `Fourier.Lattice2D.two_pi_mul_abs_sum_le_norm_vec`,
  `Fourier.Lattice2D.exists_pos_le_norm_vec`, `Fourier.Lattice2D.recCell`,
  `Fourier.Lattice2D.IsReciprocalPeriodic`: planar Bravais lattice, reciprocal basis, dual-lattice
  correspondence, Brillouin fundamental cell $D^*$, and reciprocal periodicity.
* `Fourier.kDerivX`, `Fourier.kDerivY`, `Fourier.kappaDeriv1`, `Fourier.kappaDeriv2`,
  `Fourier.laplacian2D`, `Fourier.grad2D`, `Fourier.perpGrad2D`, `Fourier.div2D`,
  `Fourier.curl2D`, `Fourier.integral_recCell_eq`, `Fourier.integral_recCell_kDerivX_eq_zero`,
  `Fourier.integral_recCell_kDerivY_eq_zero`, `Fourier.integral_recCell_mul_kDerivX`,
  `Fourier.integral_recCell_mul_kDerivY`, `Fourier.eq_const_of_laplacian2D_eq_zero`:
  coordinate partial derivatives, chain-rule formulas, fundamental-cell change of variables,
  periodicity integration-by-parts identities, and torus harmonic rigidity.
* `Fourier.Lattice2D.fourierCoeff`, `Fourier.Lattice2D.toTorusFun`,
  `Fourier.Lattice2D.fourierCoeff_eq_mFourierCoeff`, `Fourier.integral_recCell_character_mul`,
  `Fourier.fourierCoeff_character`, `Fourier.hasSum_norm_sq_fourierCoeff`:
  2D reciprocal-torus Fourier coefficients, character orthogonality, and Parseval's identity.

## References

* Hanwen Zhang, *Constructing optimal Wannier functions via potential theory: isolated single
  band for matrix models*, arXiv:2502.08641 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped Real RealInnerProductSpace Interval ContDiff

namespace Fourier

/-! ### 1. Planar Bravais Lattices, Reciprocal Basis, and Dual Submodule -/

/-- A two-dimensional Bravais lattice in $\mathbb{R}^2$, specified by two $\mathbb{R}$-linearly
independent primitive basis vectors `a₁` and `a₂`. -/
@[ext]
structure Lattice2D where
  /-- First primitive lattice vector. -/
  a₁ : EuclideanSpace ℝ (Fin 2)
  /-- Second primitive lattice vector. -/
  a₂ : EuclideanSpace ℝ (Fin 2)
  /-- Linear independence of the primitive basis `(a₁, a₂)`. -/
  linIndep : LinearIndependent ℝ ![a₁, a₂]

namespace Lattice2D

/-- Oriented determinant `a₁₀ a₂₁ - a₁₁ a₂₀` of the primitive basis `(a₁, a₂)`. -/
def det (L : Lattice2D) : ℝ := L.a₁ 0 * L.a₂ 1 - L.a₁ 1 * L.a₂ 0

theorem det_def (L : Lattice2D) : L.det = L.a₁ 0 * L.a₂ 1 - L.a₁ 1 * L.a₂ 0 := rfl

private lemma linComb_eq_zero_of_det_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (hdet : u 0 * v 1 - u 1 * v 0 = 0) (j : Fin 2) :
    v j • u + (-u j) • v = 0 := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;>
    norm_num <;>
    linarith [hdet]

/-- The primitive basis determinant `L.det` is nonzero. -/
theorem det_ne_zero (L : Lattice2D) : L.det ≠ 0 := by
  intro hdet
  have hli := Fintype.linearIndependent_iff.mp L.linIndep
  have hc1 := hli ![L.a₂ 1, -L.a₁ 1]
    (by simpa [Fin.sum_univ_two] using linComb_eq_zero_of_det_zero hdet 1)
  have hc0 := hli ![L.a₂ 0, -L.a₁ 0]
    (by simpa [Fin.sum_univ_two] using linComb_eq_zero_of_det_zero hdet 0)
  have ha1 : L.a₁ = 0 := by
    ext i; fin_cases i
    · exact neg_eq_zero.mp (hc0 1)
    · exact neg_eq_zero.mp (hc1 1)
  exact L.linIndep.ne_zero 0 ha1

/-- Area `|L.det|` of a primitive fundamental cell of `L`. -/
def cellArea (L : Lattice2D) : ℝ := |L.det|

theorem cellArea_def (L : Lattice2D) : L.cellArea = |L.det| := rfl

/-- The primitive cell area `L.cellArea` is strictly positive. -/
theorem cellArea_pos (L : Lattice2D) : 0 < L.cellArea := abs_pos.mpr L.det_ne_zero

/-- First reciprocal lattice basis vector `b₁ = (2π / det L) (a₂₁, -a₂₀)`. -/
def b₁ (L : Lattice2D) : EuclideanSpace ℝ (Fin 2) :=
  (2 * Real.pi / L.det) • WithLp.toLp 2 ![L.a₂ 1, -L.a₂ 0]

/-- Second reciprocal lattice basis vector `b₂ = (2π / det L) (-a₁₁, a₁₀)`. -/
def b₂ (L : Lattice2D) : EuclideanSpace ℝ (Fin 2) :=
  (2 * Real.pi / L.det) • WithLp.toLp 2 ![-L.a₁ 1, L.a₁ 0]

theorem b₁_def (L : Lattice2D) :
    L.b₁ = (2 * Real.pi / L.det) • WithLp.toLp 2 ![L.a₂ 1, -L.a₂ 0] := rfl

theorem b₂_def (L : Lattice2D) :
    L.b₂ = (2 * Real.pi / L.det) • WithLp.toLp 2 ![-L.a₁ 1, L.a₁ 0] := rfl

@[simp] theorem b₁_apply_zero (L : Lattice2D) : L.b₁ 0 = (2 * Real.pi / L.det) * L.a₂ 1 := rfl

@[simp] theorem b₁_apply_one (L : Lattice2D) : L.b₁ 1 = (2 * Real.pi / L.det) * (-L.a₂ 0) := rfl

@[simp] theorem b₂_apply_zero (L : Lattice2D) : L.b₂ 0 = (2 * Real.pi / L.det) * (-L.a₁ 1) := rfl

@[simp] theorem b₂_apply_one (L : Lattice2D) : L.b₂ 1 = (2 * Real.pi / L.det) * L.a₁ 0 := rfl

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

@[simp] theorem inner_a₁_b₁ (L : Lattice2D) : ⟪L.a₁, L.b₁⟫ = 2 * Real.pi := by
  have hdet : L.a₁ 0 * L.a₂ 1 - L.a₁ 1 * L.a₂ 0 ≠ 0 := L.det_ne_zero
  rw [inner_fin2, b₁_apply_zero, b₁_apply_one, det_def]; field_simp; ring

@[simp] theorem inner_a₁_b₂ (L : Lattice2D) : ⟪L.a₁, L.b₂⟫ = 0 := by
  rw [inner_fin2, b₂_apply_zero, b₂_apply_one]; ring

@[simp] theorem inner_a₂_b₁ (L : Lattice2D) : ⟪L.a₂, L.b₁⟫ = 0 := by
  rw [inner_fin2, b₁_apply_zero, b₁_apply_one]; ring

@[simp] theorem inner_a₂_b₂ (L : Lattice2D) : ⟪L.a₂, L.b₂⟫ = 2 * Real.pi := by
  rw [inner_fin2, b₂_apply_zero, b₂_apply_one, det_def]
  rw [show L.a₂ 0 * (2 * Real.pi / (L.a₁ 0 * L.a₂ 1 - L.a₁ 1 * L.a₂ 0) * -L.a₁ 1) +
      L.a₂ 1 * (2 * Real.pi / (L.a₁ 0 * L.a₂ 1 - L.a₁ 1 * L.a₂ 0) * L.a₁ 0) =
      (2 * Real.pi) * ((L.a₁ 0 * L.a₂ 1 - L.a₁ 1 * L.a₂ 0) /
        (L.a₁ 0 * L.a₂ 1 - L.a₁ 1 * L.a₂ 0)) by ring,
    ← det_def, div_self L.det_ne_zero, mul_one]

@[simp] theorem inner_b₁_a₁ (L : Lattice2D) : ⟪L.b₁, L.a₁⟫ = 2 * Real.pi := by
  rw [real_inner_comm, inner_a₁_b₁]

@[simp] theorem inner_b₂_a₁ (L : Lattice2D) : ⟪L.b₂, L.a₁⟫ = 0 := by
  rw [real_inner_comm, inner_a₁_b₂]

@[simp] theorem inner_b₁_a₂ (L : Lattice2D) : ⟪L.b₁, L.a₂⟫ = 0 := by
  rw [real_inner_comm, inner_a₂_b₁]

@[simp] theorem inner_b₂_a₂ (L : Lattice2D) : ⟪L.b₂, L.a₂⟫ = 2 * Real.pi := by
  rw [real_inner_comm, inner_a₂_b₂]

/-- The reciprocal lattice basis `(b₁, b₂)` is $\mathbb{R}$-linearly independent. -/
theorem linIndep_reciprocal (L : Lattice2D) : LinearIndependent ℝ ![L.b₁, L.b₂] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • L.b₁ + c 1 • L.b₂ = 0 := by simpa [Fin.sum_univ_two] using hc
  have h0 : ⟪L.a₁, c 0 • L.b₁ + c 1 • L.b₂⟫ = 0 := by rw [hsum, inner_zero_right]
  have h1 : ⟪L.a₂, c 0 • L.b₁ + c 1 • L.b₂⟫ = 0 := by rw [hsum, inner_zero_right]
  simp only [inner_add_right, inner_smul_right, inner_a₁_b₁, inner_a₁_b₂, inner_a₂_b₁,
    inner_a₂_b₂, mul_zero, add_zero, zero_add] at h0 h1
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  intro i; fin_cases i
  · exact (mul_eq_zero.mp h0).resolve_right h2pi
  · exact (mul_eq_zero.mp h1).resolve_right h2pi

/-- Determinant of the reciprocal basis `(b₁, b₂)` equals `(2π)^2 / det L`. -/
theorem det_reciprocal (L : Lattice2D) :
    L.b₁ 0 * L.b₂ 1 - L.b₁ 1 * L.b₂ 0 = (2 * Real.pi) ^ 2 / L.det := by
  have hdet : L.a₁ 0 * L.a₂ 1 - L.a₁ 1 * L.a₂ 0 ≠ 0 := L.det_ne_zero
  rw [b₁_apply_zero, b₁_apply_one, b₂_apply_zero, b₂_apply_one, det_def]; field_simp

/-- The direct Bravais lattice `ℤ a₁ + ℤ a₂` as a `ℤ`-submodule of `EuclideanSpace ℝ (Fin 2)`. -/
def directSubmodule (L : Lattice2D) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ {L.a₁, L.a₂}

/-- The reciprocal lattice `ℤ b₁ + ℤ b₂` as a `ℤ`-submodule of `EuclideanSpace ℝ (Fin 2)`. -/
def recSubmodule (L : Lattice2D) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ {L.b₁, L.b₂}

/-- Membership in `ZLattice.dual L.directSubmodule` is characterized by integrality of pairings
with `L.a₁` and `L.a₂`. -/
theorem mem_dual_directSubmodule_iff (L : Lattice2D) {k : EuclideanSpace ℝ (Fin 2)} :
    k ∈ ZLattice.dual L.directSubmodule ↔
      (∃ m₀ : ℤ, ⟪k, L.a₁⟫ = m₀) ∧ (∃ m₁ : ℤ, ⟪k, L.a₂⟫ = m₁) := by
  rw [ZLattice.mem_dual]
  refine ⟨fun h ↦ ⟨h L.a₁ (Submodule.subset_span (Set.mem_insert _ _)),
    h L.a₂ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩,
    fun ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩⟩ y hy ↦ ?_⟩
  rw [directSubmodule, Submodule.mem_span_pair] at hy
  obtain ⟨c₀, c₁, rfl⟩ := hy
  refine ⟨c₀ * m₀ + c₁ * m₁, ?_⟩
  simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_right, inner_smul_right, hm₀, hm₁]
  push_cast; ring

/-- The Euclidean dual lattice `ZLattice.dual L.directSubmodule` is spanned by
`(2π)⁻¹ • L.b₁` and `(2π)⁻¹ • L.b₂`. -/
theorem dual_directSubmodule_eq (L : Lattice2D) :
    ZLattice.dual L.directSubmodule =
      Submodule.span ℤ {(2 * Real.pi)⁻¹ • L.b₁, (2 * Real.pi)⁻¹ • L.b₂} := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdet : L.a₁ 0 * L.a₂ 1 - L.a₁ 1 * L.a₂ 0 ≠ 0 := L.det_ne_zero
  ext k
  rw [mem_dual_directSubmodule_iff, Submodule.mem_span_pair]
  refine ⟨fun ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩⟩ ↦ ⟨m₀, m₁, ?_⟩, fun ⟨m₀, m₁, hk⟩ ↦ ⟨⟨m₀, ?_⟩, ⟨m₁, ?_⟩⟩⟩
  · rw [inner_fin2] at hm₀ hm₁
    ext i; fin_cases i <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul] <;>
      norm_num [b₁_apply_zero, b₁_apply_one, b₂_apply_zero, b₂_apply_one, det_def] <;>
      field_simp
    · linear_combination -L.a₂ 1 * hm₀ + L.a₁ 1 * hm₁
    · linear_combination L.a₂ 0 * hm₀ - L.a₁ 0 * hm₁
  · rw [← hk]
    simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_left, inner_smul_left, conj_trivial,
      inner_b₁_a₁, inner_b₂_a₁]
    field_simp; ring
  · rw [← hk]
    simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_left, inner_smul_left, conj_trivial,
      inner_b₁_a₂, inner_b₂_a₂]
    field_simp; ring

/-- A vector `k` lies in `L.recSubmodule` iff `(2π)⁻¹ • k` lies in
`ZLattice.dual L.directSubmodule`. -/
theorem mem_recSubmodule_iff_mem_dual (L : Lattice2D) {k : EuclideanSpace ℝ (Fin 2)} :
    k ∈ L.recSubmodule ↔ (2 * Real.pi)⁻¹ • k ∈ ZLattice.dual L.directSubmodule := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [recSubmodule, dual_directSubmodule_eq, Submodule.mem_span_pair, Submodule.mem_span_pair]
  refine ⟨fun ⟨m₀, m₁, hk⟩ ↦ ⟨m₀, m₁, ?_⟩, fun ⟨m₀, m₁, hk⟩ ↦ ⟨m₀, m₁, ?_⟩⟩
  · rw [← hk]
    simp only [smul_add, smul_comm (2 * Real.pi)⁻¹]
  · have hk' := congrArg (fun x ↦ (2 * Real.pi) • x) hk
    simp only [smul_add, smul_comm (2 * Real.pi), smul_smul, inv_mul_cancel₀ h2pi,
      one_smul] at hk'
    exact hk'

/-- Direct lattice vector `L.vec m = m₀ a₁ + m₁ a₂` indexed by `m : Fin 2 → ℤ`. -/
def vec (L : Lattice2D) (m : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (m 0 : ℝ) • L.a₁ + (m 1 : ℝ) • L.a₂

/-- Reciprocal lattice vector `L.recVec m = m₀ b₁ + m₁ b₂` indexed by `m : Fin 2 → ℤ`. -/
def recVec (L : Lattice2D) (m : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (m 0 : ℝ) • L.b₁ + (m 1 : ℝ) • L.b₂

theorem vec_def (L : Lattice2D) (m : Fin 2 → ℤ) :
    L.vec m = (m 0 : ℝ) • L.a₁ + (m 1 : ℝ) • L.a₂ := rfl

theorem recVec_def (L : Lattice2D) (m : Fin 2 → ℤ) :
    L.recVec m = (m 0 : ℝ) • L.b₁ + (m 1 : ℝ) • L.b₂ := rfl

@[simp] theorem vec_zero (L : Lattice2D) : L.vec 0 = 0 := by simp [vec_def]

@[simp] theorem recVec_zero (L : Lattice2D) : L.recVec 0 = 0 := by simp [recVec_def]

theorem vec_add (L : Lattice2D) (m n : Fin 2 → ℤ) : L.vec (m + n) = L.vec m + L.vec n := by
  simp only [vec_def, Pi.add_apply, Int.cast_add, add_smul]; abel

theorem vec_neg (L : Lattice2D) (m : Fin 2 → ℤ) : L.vec (-m) = -L.vec m := by
  simp only [vec_def, Pi.neg_apply, Int.cast_neg, neg_smul]; abel

theorem recVec_add (L : Lattice2D) (m n : Fin 2 → ℤ) :
    L.recVec (m + n) = L.recVec m + L.recVec n := by
  simp only [recVec_def, Pi.add_apply, Int.cast_add, add_smul]; abel

theorem recVec_neg (L : Lattice2D) (m : Fin 2 → ℤ) : L.recVec (-m) = -L.recVec m := by
  simp only [recVec_def, Pi.neg_apply, Int.cast_neg, neg_smul]; abel

@[simp]
theorem vec_eq_zero_iff (L : Lattice2D) (m : Fin 2 → ℤ) : L.vec m = 0 ↔ m = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hli := Fintype.linearIndependent_iff.mp L.linIndep (fun i ↦ (m i : ℝ))
    (by simpa [vec_def, Fin.sum_univ_two] using h)
  ext i; exact Int.cast_eq_zero.mp (hli i)

theorem norm_vec_pos (L : Lattice2D) {m : Fin 2 → ℤ} (hm : m ≠ 0) : 0 < ‖L.vec m‖ :=
  norm_pos_iff.mpr ((L.vec_eq_zero_iff m).not.mpr hm)

@[simp]
theorem inner_vec_recVec (L : Lattice2D) (m n : Fin 2 → ℤ) :
    ⟪L.vec m, L.recVec n⟫ = 2 * Real.pi * ((m 0 : ℝ) * n 0 + (m 1 : ℝ) * n 1) := by
  simp only [vec_def, recVec_def, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial, inner_a₁_b₁, inner_a₁_b₂, inner_a₂_b₁, inner_a₂_b₂]
  ring

/-- Continuous $\mathbb{R}$-linear equivalence `κ ↦ κ₀ b₁ + κ₁ b₂` from reciprocal coordinates
`Fin 2 → ℝ` onto `EuclideanSpace ℝ (Fin 2)`. -/
def kEquiv (L : Lattice2D) : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let toLin : (Fin 2 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun κ ↦ κ 0 • L.b₁ + κ 1 • L.b₂
      invFun := fun k ↦ ![⟪L.a₁, k⟫ / (2 * Real.pi), ⟪L.a₂, k⟫ / (2 * Real.pi)]
      left_inv := fun κ ↦ by
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        ext i; fin_cases i <;>
          simp [inner_add_right, inner_smul_right, inner_a₁_b₁, inner_a₁_b₂,
            inner_a₂_b₁, inner_a₂_b₂, h2pi]
      right_inv := fun k ↦ by
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hdet : L.a₁ 0 * L.a₂ 1 - L.a₁ 1 * L.a₂ 0 ≠ 0 := L.det_ne_zero
        ext i; fin_cases i <;>
          simp [b₁_apply_zero, b₁_apply_one, b₂_apply_zero, b₂_apply_one, inner_fin2, det_def] <;>
          field_simp <;> ring
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        smul_add, smul_smul] }
  { toLinearEquiv := toLin
    continuous_toFun := toLin.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := toLin.symm.toLinearMap.continuous_of_finiteDimensional }

@[simp] theorem kEquiv_apply (L : Lattice2D) (κ : Fin 2 → ℝ) :
    L.kEquiv κ = κ 0 • L.b₁ + κ 1 • L.b₂ := rfl

@[simp] theorem kEquiv_symm_apply (L : Lattice2D) (k : EuclideanSpace ℝ (Fin 2)) :
    L.kEquiv.symm k = ![⟪L.a₁, k⟫ / (2 * Real.pi), ⟪L.a₂, k⟫ / (2 * Real.pi)] := rfl

theorem kEquiv_int_eq_recVec (L : Lattice2D) (m : Fin 2 → ℤ) :
    L.kEquiv (fun i ↦ (m i : ℝ)) = L.recVec m := rfl

theorem inner_vec_kEquiv (L : Lattice2D) (m : Fin 2 → ℤ) (κ : Fin 2 → ℝ) :
    ⟪L.vec m, L.kEquiv κ⟫ = 2 * Real.pi * ((m 0 : ℝ) * κ 0 + (m 1 : ℝ) * κ 1) := by
  simp only [vec_def, kEquiv_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial, inner_a₁_b₁, inner_a₁_b₂, inner_a₂_b₁, inner_a₂_b₂]; ring

private lemma two_pi_mul_abs_coord_le (L : Lattice2D) (m : Fin 2 → ℤ) (i : Fin 2) :
    2 * Real.pi * |(m i : ℝ)| ≤ (if i = 0 then ‖L.b₁‖ else ‖L.b₂‖) * ‖L.vec m‖ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  fin_cases i
  · have hinner : ⟪L.vec m, L.b₁⟫ = (m 0 : ℝ) * (2 * Real.pi) := by
      simp [vec_def, inner_add_left, inner_smul_left]
    calc 2 * Real.pi * |(m 0 : ℝ)| = |(m 0 : ℝ)| * (2 * Real.pi) := mul_comm _ _
      _ = |(m 0 : ℝ) * (2 * Real.pi)| := by rw [abs_mul, abs_of_pos h2pi]
      _ = |⟪L.vec m, L.b₁⟫| := by rw [hinner]
      _ ≤ ‖L.vec m‖ * ‖L.b₁‖ := abs_real_inner_le_norm _ _
      _ = ‖L.b₁‖ * ‖L.vec m‖ := mul_comm _ _
  · have hinner : ⟪L.vec m, L.b₂⟫ = (m 1 : ℝ) * (2 * Real.pi) := by
      simp [vec_def, inner_add_left, inner_smul_left]
    calc 2 * Real.pi * |(m 1 : ℝ)| = |(m 1 : ℝ)| * (2 * Real.pi) := mul_comm _ _
      _ = |(m 1 : ℝ) * (2 * Real.pi)| := by rw [abs_mul, abs_of_pos h2pi]
      _ = |⟪L.vec m, L.b₂⟫| := by rw [hinner]
      _ ≤ ‖L.vec m‖ * ‖L.b₂‖ := abs_real_inner_le_norm _ _
      _ = ‖L.b₂‖ * ‖L.vec m‖ := mul_comm _ _

/-- Lower bound `2π (|m₀| + |m₁|) ≤ (‖b₁‖ + ‖b₂‖) ‖L.vec m‖` on direct lattice vectors. -/
theorem two_pi_mul_abs_sum_le_norm_vec (L : Lattice2D) (m : Fin 2 → ℤ) :
    2 * Real.pi * (|(m 0 : ℝ)| + |(m 1 : ℝ)|) ≤ (‖L.b₁‖ + ‖L.b₂‖) * ‖L.vec m‖ := by
  have h0 : 2 * Real.pi * |(m 0 : ℝ)| ≤ ‖L.b₁‖ * ‖L.vec m‖ := L.two_pi_mul_abs_coord_le m 0
  have h1 : 2 * Real.pi * |(m 1 : ℝ)| ≤ ‖L.b₂‖ * ‖L.vec m‖ := L.two_pi_mul_abs_coord_le m 1
  linarith

/-- Positive lower bound `c₀ ≤ ‖L.vec m‖` uniform over all nonzero integer indices `m ≠ 0`. -/
theorem exists_pos_le_norm_vec (L : Lattice2D) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : Fin 2 → ℤ, m ≠ 0 → c₀ ≤ ‖L.vec m‖ := by
  have hbpos : 0 < ‖L.b₁‖ + ‖L.b₂‖ := by
    by_contra hle; push Not at hle
    have hb1 : L.b₁ = 0 :=
      norm_le_zero_iff.mp (by linarith [norm_nonneg L.b₁, norm_nonneg L.b₂])
    exact L.linIndep_reciprocal.ne_zero 0 (by simpa using hb1)
  refine ⟨2 * Real.pi / (‖L.b₁‖ + ‖L.b₂‖), by positivity, fun m hm ↦ ?_⟩
  have hsum : (1 : ℝ) ≤ |(m 0 : ℝ)| + |(m 1 : ℝ)| := by
    by_cases hm0 : m 0 = 0
    · have hm1 : m 1 ≠ 0 := fun h ↦ hm (by ext i; fin_cases i <;> assumption)
      linarith [abs_nonneg (m 0 : ℝ),
        (show (1 : ℝ) ≤ |(m 1 : ℝ)| by exact_mod_cast Int.one_le_abs hm1)]
    · linarith [abs_nonneg (m 1 : ℝ),
        (show (1 : ℝ) ≤ |(m 0 : ℝ)| by exact_mod_cast Int.one_le_abs hm0)]
  rw [div_le_iff₀ hbpos]
  calc (2 * Real.pi : ℝ) = 2 * Real.pi * 1 := (mul_one _).symm
    _ ≤ 2 * Real.pi * (|(m 0 : ℝ)| + |(m 1 : ℝ)|) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (‖L.b₁‖ + ‖L.b₂‖) * ‖L.vec m‖ := L.two_pi_mul_abs_sum_le_norm_vec m
    _ = ‖L.vec m‖ * (‖L.b₁‖ + ‖L.b₂‖) := mul_comm _ _

/-- The centered reciprocal fundamental cell `D* = L.kEquiv '' ([-1/2, 1/2]²)`. -/
def recCell (L : Lattice2D) : Set (EuclideanSpace ℝ (Fin 2)) :=
  L.kEquiv '' (Set.univ.pi fun _ ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2))

theorem recCell_def (L : Lattice2D) :
    L.recCell = L.kEquiv '' (Set.univ.pi fun _ ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := rfl

theorem isCompact_recCell (L : Lattice2D) : IsCompact L.recCell :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).image L.kEquiv.continuous

theorem measurableSet_recCell (L : Lattice2D) : MeasurableSet L.recCell :=
  L.isCompact_recCell.measurableSet

/-- Periodicity with respect to the reciprocal lattice `ℤ b₁ + ℤ b₂`. -/
def IsReciprocalPeriodic (L : Lattice2D) {α : Type*}
    (f : EuclideanSpace ℝ (Fin 2) → α) : Prop :=
  ∀ (k : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ), f (k + L.recVec m) = f k

theorem isReciprocalPeriodic_def (L : Lattice2D) {α : Type*}
    (f : EuclideanSpace ℝ (Fin 2) → α) :
    L.IsReciprocalPeriodic f ↔
      ∀ (k : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ), f (k + L.recVec m) = f k := Iff.rfl

theorem IsReciprocalPeriodic.add_b₁ {L : Lattice2D} {α : Type*}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : L.IsReciprocalPeriodic f)
    (k : EuclideanSpace ℝ (Fin 2)) : f (k + L.b₁) = f k := by
  simpa [recVec_def] using hf k ![1, 0]

theorem IsReciprocalPeriodic.add_b₂ {L : Lattice2D} {α : Type*}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : L.IsReciprocalPeriodic f)
    (k : EuclideanSpace ℝ (Fin 2)) : f (k + L.b₂) = f k := by
  simpa [recVec_def] using hf k ![0, 1]

theorem IsReciprocalPeriodic.comp_kEquiv_periodic {L : Lattice2D} {α : Type*}
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : L.IsReciprocalPeriodic f)
    (κ : Fin 2 → ℝ) (m : Fin 2 → ℤ) :
    f (L.kEquiv (κ + fun i ↦ (m i : ℝ))) = f (L.kEquiv κ) := by
  rw [map_add, kEquiv_int_eq_recVec]; exact hf (L.kEquiv κ) m

theorem isReciprocalPeriodic_iff_comp_kEquiv {L : Lattice2D} {α : Type*}
    {f : EuclideanSpace ℝ (Fin 2) → α} :
    L.IsReciprocalPeriodic f ↔
      ∀ (κ : Fin 2 → ℝ) (m : Fin 2 → ℤ),
        f (L.kEquiv (κ + fun i ↦ (m i : ℝ))) = f (L.kEquiv κ) := by
  refine ⟨fun hf κ m ↦ hf.comp_kEquiv_periodic κ m, fun h k m ↦ ?_⟩
  have hk := h (L.kEquiv.symm k) m
  rwa [map_add, kEquiv_int_eq_recVec, L.kEquiv.apply_symm_apply] at hk

theorem IsReciprocalPeriodic.const (L : Lattice2D) {α : Type*} (c : α) :
    L.IsReciprocalPeriodic (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) := fun _ _ ↦ rfl

theorem IsReciprocalPeriodic.add {L : Lattice2D} {α : Type*} [Add α]
    {f g : EuclideanSpace ℝ (Fin 2) → α} (hf : L.IsReciprocalPeriodic f)
    (hg : L.IsReciprocalPeriodic g) : L.IsReciprocalPeriodic (f + g) :=
  fun k m ↦ by simp [hf k m, hg k m]

theorem IsReciprocalPeriodic.sub {L : Lattice2D} {α : Type*} [Sub α]
    {f g : EuclideanSpace ℝ (Fin 2) → α} (hf : L.IsReciprocalPeriodic f)
    (hg : L.IsReciprocalPeriodic g) : L.IsReciprocalPeriodic (f - g) :=
  fun k m ↦ by simp [hf k m, hg k m]

theorem IsReciprocalPeriodic.neg {L : Lattice2D} {α : Type*} [Neg α]
    {f : EuclideanSpace ℝ (Fin 2) → α} (hf : L.IsReciprocalPeriodic f) :
    L.IsReciprocalPeriodic (-f) := fun k m ↦ by simp [hf k m]

theorem IsReciprocalPeriodic.smul {L : Lattice2D} {R α : Type*} [SMul R α]
    (c : R) {f : EuclideanSpace ℝ (Fin 2) → α} (hf : L.IsReciprocalPeriodic f) :
    L.IsReciprocalPeriodic (c • f) := fun k m ↦ by simp [hf k m]

theorem IsReciprocalPeriodic.ofReal {L : Lattice2D} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : L.IsReciprocalPeriodic f) :
    L.IsReciprocalPeriodic (fun k ↦ (f k : ℂ)) := fun k m ↦ by simp [hf k m]

theorem IsReciprocalPeriodic.fderiv_apply {L : Lattice2D} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : L.IsReciprocalPeriodic f)
    (v : EuclideanSpace ℝ (Fin 2)) :
    L.IsReciprocalPeriodic (fun k ↦ _root_.fderiv ℝ f k v) := by
  intro k m
  have hfn : (fun x ↦ f (x + L.recVec m)) = f := funext fun x ↦ hf x m
  have hfd : _root_.fderiv ℝ (fun x ↦ f (x + L.recVec m)) k =
      _root_.fderiv ℝ f (k + L.recVec m) := fderiv_comp_add_right (L.recVec m) (x := k)
  rw [hfn] at hfd
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E ↦ T v) hfd.symm

end Lattice2D

/-! ### 2. Coordinate Calculus, Chain Rule, and Change of Variables on $D^*$ -/

/-- Partial derivative of `f : EuclideanSpace ℝ (Fin 2) → E` along the first Cartesian
coordinate direction at `k`. -/
def kDerivX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) : E :=
  fderiv ℝ f k (EuclideanSpace.single 0 1)

/-- Partial derivative of `f : EuclideanSpace ℝ (Fin 2) → E` along the second Cartesian
coordinate direction at `k`. -/
def kDerivY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) : E :=
  fderiv ℝ f k (EuclideanSpace.single 1 1)

/-- Directional derivative of `f : EuclideanSpace ℝ (Fin 2) → E` along the first reciprocal
basis vector `L.b₁` at `k`. -/
def kappaDeriv1 (L : Lattice2D) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) : E :=
  fderiv ℝ f k L.b₁

/-- Directional derivative of `f : EuclideanSpace ℝ (Fin 2) → E` along the second reciprocal
basis vector `L.b₂` at `k`. -/
def kappaDeriv2 (L : Lattice2D) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) : E :=
  fderiv ℝ f k L.b₂

/-- Two-dimensional Cartesian Laplacian `∂_x² f + ∂_y² f` on `EuclideanSpace ℝ (Fin 2)`. -/
def laplacian2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) : E :=
  kDerivX (kDerivX f) k + kDerivY (kDerivY f) k

/-- Two-dimensional Cartesian gradient `(∂_x ψ, ∂_y ψ)` on `EuclideanSpace ℝ (Fin 2)`. -/
def grad2D (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![kDerivX ψ k, kDerivY ψ k]

/-- Two-dimensional rotated gradient (`∇⊥ F = (∂_y F, -∂_x F)`) on
`EuclideanSpace ℝ (Fin 2)`. -/
def perpGrad2D (F : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![kDerivY F k, -kDerivX F k]

/-- Two-dimensional Cartesian divergence `∂_x v₀ + ∂_y v₁` on `EuclideanSpace ℝ (Fin 2)`. -/
def div2D (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  kDerivX (fun x ↦ v x 0) k + kDerivY (fun x ↦ v x 1) k

/-- Two-dimensional scalar curl `∂_x v₁ - ∂_y v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def curl2D (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  kDerivX (fun x ↦ v x 1) k - kDerivY (fun x ↦ v x 0) k

theorem kDerivX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) :
    kDerivX f k = fderiv ℝ f k (EuclideanSpace.single 0 1) := rfl

theorem kDerivY_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) :
    kDerivY f k = fderiv ℝ f k (EuclideanSpace.single 1 1) := rfl

theorem kappaDeriv1_def (L : Lattice2D) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) :
    kappaDeriv1 L f k = fderiv ℝ f k L.b₁ := rfl

theorem kappaDeriv2_def (L : Lattice2D) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) :
    kappaDeriv2 L f k = fderiv ℝ f k L.b₂ := rfl

theorem laplacian2D_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) :
    laplacian2D f k = kDerivX (kDerivX f) k + kDerivY (kDerivY f) k := rfl

theorem div2D_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (k : EuclideanSpace ℝ (Fin 2)) :
    div2D v k = kDerivX (fun x ↦ v x 0) k + kDerivY (fun x ↦ v x 1) k := rfl

theorem curl2D_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (k : EuclideanSpace ℝ (Fin 2)) :
    curl2D v k = kDerivX (fun x ↦ v x 1) k - kDerivY (fun x ↦ v x 0) k := rfl

@[simp] theorem grad2D_apply_zero (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : grad2D ψ k 0 = kDerivX ψ k := rfl

@[simp] theorem grad2D_apply_one (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : grad2D ψ k 1 = kDerivY ψ k := rfl

@[simp] theorem perpGrad2D_apply_zero (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : perpGrad2D F k 0 = kDerivY F k := rfl

@[simp] theorem perpGrad2D_apply_one (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : perpGrad2D F k 1 = -kDerivX F k := rfl

@[simp] theorem norm_sq_perpGrad2D (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : ‖perpGrad2D F k‖ ^ 2 = ‖grad2D F k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
    perpGrad2D_apply_zero, perpGrad2D_apply_one, grad2D_apply_zero, grad2D_apply_one]; ring

@[simp] theorem inner_grad2D_perpGrad2D_self (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : ⟪grad2D F k, perpGrad2D F k⟫ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, grad2D_apply_zero, grad2D_apply_one,
    perpGrad2D_apply_zero, perpGrad2D_apply_one, RCLike.inner_apply, conj_trivial]; ring

private lemma single_eq_b (L : Lattice2D) (j : Fin 2) :
    (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 2)) =
      (L.a₁ j / (2 * Real.pi)) • L.b₁ + (L.a₂ j / (2 * Real.pi)) • L.b₂ := by
  have h := L.kEquiv.apply_symm_apply (EuclideanSpace.single j 1)
  simp only [Lattice2D.kEquiv_symm_apply, Lattice2D.kEquiv_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  have h1 : ⟪L.a₁, (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 2))⟫ = L.a₁ j := by
    fin_cases j <;> simp [PiLp.inner_apply]
  have h2 : ⟪L.a₂, (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 2))⟫ = L.a₂ j := by
    fin_cases j <;> simp [PiLp.inner_apply]
  rw [h1, h2] at h; exact h.symm

private lemma vec_eq_single (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
      v 1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) := by
  ext i; fin_cases i <;> simp

theorem kDerivX_eq_kappaDeriv (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) :
    kDerivX f k =
      (L.a₁ 0 / (2 * Real.pi)) • kappaDeriv1 L f k +
        (L.a₂ 0 / (2 * Real.pi)) • kappaDeriv2 L f k := by
  rw [kDerivX, single_eq_b L 0, map_add, map_smul, map_smul]; rfl

theorem kDerivY_eq_kappaDeriv (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) :
    kDerivY f k =
      (L.a₁ 1 / (2 * Real.pi)) • kappaDeriv1 L f k +
        (L.a₂ 1 / (2 * Real.pi)) • kappaDeriv2 L f k := by
  rw [kDerivY, single_eq_b L 1, map_add, map_smul, map_smul]; rfl

theorem kappaDeriv1_eq_kDeriv (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) :
    kappaDeriv1 L f k = L.b₁ 0 • kDerivX f k + L.b₁ 1 • kDerivY f k := by
  rw [kappaDeriv1]; conv_lhs => rw [vec_eq_single L.b₁]
  rw [map_add, map_smul, map_smul]; simp only [kDerivX, kDerivY]

theorem kappaDeriv2_eq_kDeriv (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin 2) → E) (k : EuclideanSpace ℝ (Fin 2)) :
    kappaDeriv2 L f k = L.b₂ 0 • kDerivX f k + L.b₂ 1 • kDerivY f k := by
  rw [kappaDeriv2]; conv_lhs => rw [vec_eq_single L.b₂]
  rw [map_add, map_smul, map_smul]; simp only [kDerivX, kDerivY]

theorem hasDerivAt_comp_kEquiv_fst (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} {κ₁ κ₂ : ℝ}
    (hf : DifferentiableAt ℝ f (L.kEquiv ![κ₁, κ₂])) :
    HasDerivAt (fun t : ℝ ↦ f (L.kEquiv ![t, κ₂])) (kappaDeriv1 L f (L.kEquiv ![κ₁, κ₂])) κ₁ := by
  have hline : HasDerivAt (fun t : ℝ ↦ L.kEquiv ![κ₁, κ₂] + (t - κ₁) • L.b₁) L.b₁ κ₁ := by
    simpa using (((hasDerivAt_id κ₁).sub_const κ₁).smul_const L.b₁).const_add (L.kEquiv ![κ₁, κ₂])
  have hf' : HasFDerivAt f (fderiv ℝ f (L.kEquiv ![κ₁, κ₂]))
      (L.kEquiv ![κ₁, κ₂] + (κ₁ - κ₁) • L.b₁) := by simpa using hf.hasFDerivAt
  refine (hf'.comp_hasDerivAt κ₁ hline).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, Lattice2D.kEquiv_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_smul]; abel_nf

theorem hasDerivAt_comp_kEquiv_snd (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} {κ₁ κ₂ : ℝ}
    (hf : DifferentiableAt ℝ f (L.kEquiv ![κ₁, κ₂])) :
    HasDerivAt (fun t : ℝ ↦ f (L.kEquiv ![κ₁, t])) (kappaDeriv2 L f (L.kEquiv ![κ₁, κ₂])) κ₂ := by
  have hline : HasDerivAt (fun t : ℝ ↦ L.kEquiv ![κ₁, κ₂] + (t - κ₂) • L.b₂) L.b₂ κ₂ := by
    simpa using (((hasDerivAt_id κ₂).sub_const κ₂).smul_const L.b₂).const_add (L.kEquiv ![κ₁, κ₂])
  have hf' : HasFDerivAt f (fderiv ℝ f (L.kEquiv ![κ₁, κ₂]))
      (L.kEquiv ![κ₁, κ₂] + (κ₂ - κ₂) • L.b₂) := by simpa using hf.hasFDerivAt
  refine (hf'.comp_hasDerivAt κ₂ hline).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, Lattice2D.kEquiv_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_smul]; abel_nf

theorem analyticOnNhd_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : AnalyticOnNhd ℝ f Set.univ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ (fun k ↦ fderiv ℝ f k v) Set.univ :=
  fun k hk ↦ (ContinuousLinearMap.apply ℝ E v).analyticAt _ |>.comp (hf k hk).fderiv

theorem analyticOnNhd_kDerivX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (kDerivX f) Set.univ := analyticOnNhd_fderiv_apply hf _

theorem analyticOnNhd_kDerivY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (kDerivY f) Set.univ := analyticOnNhd_fderiv_apply hf _

theorem analyticOnNhd_laplacian2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (laplacian2D f) Set.univ :=
  (analyticOnNhd_kDerivX (analyticOnNhd_kDerivX hf)).add
    (analyticOnNhd_kDerivY (analyticOnNhd_kDerivY hf))

private lemma analyticOnNhd_coord {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : AnalyticOnNhd ℝ v Set.univ) (i : Fin 2) :
    AnalyticOnNhd ℝ (fun k ↦ v k i) Set.univ := fun k hk ↦
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt _ |>.comp (hv k hk)

theorem analyticOnNhd_div2D {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : AnalyticOnNhd ℝ v Set.univ) : AnalyticOnNhd ℝ (div2D v) Set.univ :=
  (analyticOnNhd_kDerivX (analyticOnNhd_coord hv 0)).add
    (analyticOnNhd_kDerivY (analyticOnNhd_coord hv 1))

theorem analyticOnNhd_curl2D {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv : AnalyticOnNhd ℝ v Set.univ) : AnalyticOnNhd ℝ (curl2D v) Set.univ :=
  (analyticOnNhd_kDerivX (analyticOnNhd_coord hv 1)).sub
    (analyticOnNhd_kDerivY (analyticOnNhd_coord hv 0))

theorem Lattice2D.IsReciprocalPeriodic.kDerivX {L : Lattice2D} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : L.IsReciprocalPeriodic f) :
    L.IsReciprocalPeriodic (kDerivX f) := hf.fderiv_apply _

theorem Lattice2D.IsReciprocalPeriodic.kDerivY {L : Lattice2D} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : L.IsReciprocalPeriodic f) :
    L.IsReciprocalPeriodic (kDerivY f) := hf.fderiv_apply _

theorem Lattice2D.IsReciprocalPeriodic.grad2D {L : Lattice2D}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : L.IsReciprocalPeriodic ψ) :
    L.IsReciprocalPeriodic (grad2D ψ) :=
  fun k m ↦ by ext i; fin_cases i <;> simp [hψ.kDerivX k m, hψ.kDerivY k m]

theorem Lattice2D.IsReciprocalPeriodic.perpGrad2D {L : Lattice2D}
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : L.IsReciprocalPeriodic F) :
    L.IsReciprocalPeriodic (perpGrad2D F) :=
  fun k m ↦ by ext i; fin_cases i <;> simp [hF.kDerivX k m, hF.kDerivY k m]

theorem Lattice2D.IsReciprocalPeriodic.div2D {L : Lattice2D}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : L.IsReciprocalPeriodic v) :
    L.IsReciprocalPeriodic (div2D v) :=
  (Lattice2D.IsReciprocalPeriodic.kDerivX (fun k m ↦ congrArg (fun x ↦ x 0) (hv k m))).add
    (Lattice2D.IsReciprocalPeriodic.kDerivY (fun k m ↦ congrArg (fun x ↦ x 1) (hv k m)))

theorem Lattice2D.IsReciprocalPeriodic.curl2D {L : Lattice2D}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : L.IsReciprocalPeriodic v) :
    L.IsReciprocalPeriodic (curl2D v) :=
  (Lattice2D.IsReciprocalPeriodic.kDerivX (fun k m ↦ congrArg (fun x ↦ x 1) (hv k m))).sub
    (Lattice2D.IsReciprocalPeriodic.kDerivY (fun k m ↦ congrArg (fun x ↦ x 0) (hv k m)))

private lemma integrableOn_recCell (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Continuous f) :
    IntegrableOn f L.recCell :=
  hf.continuousOn.integrableOn_compact L.isCompact_recCell

private lemma continuous_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : ContDiff ℝ 1 f) (v : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun k ↦ fderiv ℝ f k v) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Change-of-variables formula on the reciprocal fundamental cell `L.recCell`. -/
theorem integral_recCell_eq (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : ContinuousOn f L.recCell) :
    ∫ k in L.recCell, f k =
      ((2 * Real.pi) ^ 2 / L.cellArea) •
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), f (L.kEquiv ![κ₁, κ₂]) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearEquiv
  let A : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) := L.kEquiv.trans e
  have hdetA : A.toLinearMap.det = (2 * Real.pi) ^ 2 / L.det := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
    simp only [Matrix.det_fin_two, LinearMap.toMatrix_apply, Pi.basisFun_apply, A, e,
      EuclideanSpace.equiv, Pi.basisFun_repr]
    have h00 : (L.kEquiv ![1, 0]).ofLp 0 = L.b₁ 0 := by simp [Lattice2D.kEquiv_apply]
    have h01 : (L.kEquiv ![1, 0]).ofLp 1 = L.b₁ 1 := by simp [Lattice2D.kEquiv_apply]
    have h10 : (L.kEquiv ![0, 1]).ofLp 0 = L.b₂ 0 := by simp [Lattice2D.kEquiv_apply]
    have h11 : (L.kEquiv ![0, 1]).ofLp 1 = L.b₂ 1 := by simp [Lattice2D.kEquiv_apply]
    change (L.kEquiv ![1, 0]).ofLp 0 * (L.kEquiv ![0, 1]).ofLp 1 -
        (L.kEquiv ![0, 1]).ofLp 0 * (L.kEquiv ![1, 0]).ofLp 1 = _
    rw [h00, h01, h10, h11, mul_comm (L.b₂ 0) (L.b₁ 1)]
    exact L.det_reciprocal
  have habs : |A.toLinearMap.det| = (2 * Real.pi) ^ 2 / L.cellArea := by
    rw [hdetA, abs_div, abs_of_pos (by positivity), L.cellArea_def]
  have hdet_ne : A.toLinearMap.det ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  let Q : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hrec : L.recCell = e ⁻¹' (A '' Q) := by
    ext k
    simp only [Lattice2D.recCell_def, mem_preimage, mem_image, A,
      ContinuousLinearEquiv.trans_apply, Q]
    refine ⟨fun ⟨κ, hκ, hk⟩ ↦ ⟨κ, hκ, by rw [hk]⟩, fun ⟨κ, hκ, hk⟩ ↦ ⟨κ, hκ, e.injective ?_⟩⟩
    exact hk
  have he_mp : MeasurePreserving e volume volume := by
    convert EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    rfl
  have hstep1 : ∫ k in L.recCell, f k = ∫ y in A '' Q, f (e.symm y) := by
    rw [hrec]
    simpa using he_mp.setIntegral_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun y ↦ f (e.symm y)) (A '' Q)
  have hmapA : Measure.map A volume = ENNReal.ofReal |A.toLinearMap.det|⁻¹ • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin 2 → ℝ)) hdet_ne
    simpa [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv] using h
  have hstep2 : ∫ y in A '' Q, f (e.symm y) =
      |A.toLinearMap.det| • ∫ κ in Q, f (L.kEquiv κ) := by
    have hint := A.toHomeomorph.toMeasurableEquiv.measurableEmbedding.setIntegral_map
      (μ := volume) (fun y ↦ f (e.symm y)) (A '' Q)
    change ∫ y in A '' Q, f (e.symm y) ∂(Measure.map A volume) =
      ∫ x in A ⁻¹' (A '' Q), f (e.symm (A x)) at hint
    rw [Set.preimage_image_eq Q A.injective] at hint
    have hmap' : ∫ y in A '' Q, f (e.symm y) ∂(Measure.map A volume) =
        ∫ κ in Q, f (L.kEquiv κ) := by
      simpa [A] using hint
    rw [hmapA, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity)] at hmap'
    have hmul := congrArg (fun x ↦ |A.toLinearMap.det| • x) hmap'
    have hne0 : |A.toLinearMap.det| ≠ 0 := abs_ne_zero.mpr hdet_ne
    simp only [smul_smul, mul_inv_cancel₀ hne0, one_smul] at hmul
    exact hmul
  let p2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have hp2_mp : MeasurePreserving p2 (volume.prod volume) volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have hQ_pre : p2 ⁻¹' Q = Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext ⟨x, y⟩
    simp only [p2, Q, mem_preimage, mem_univ_pi, mem_prod, mem_Icc]
    exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2]⟩
  have hstep3 : ∫ κ in Q, f (L.kEquiv κ) =
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), f (L.kEquiv ![κ₁, κ₂]) := by
    have hp2_emb := hp2_mp.setIntegral_preimage_emb p2.measurableEmbedding
      (fun κ ↦ f (L.kEquiv κ)) Q
    rw [hQ_pre] at hp2_emb
    have hint_prod : IntegrableOn (fun x : ℝ × ℝ ↦ f (L.kEquiv ![x.1, x.2]))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))
        (volume.prod volume) := by
      have hcont : ContinuousOn (fun x : ℝ × ℝ ↦ f (L.kEquiv ![x.1, x.2]))
          (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
        hf.comp (L.kEquiv.continuous.comp (continuous_pi fun i ↦ by
          fin_cases i <;> [exact continuous_fst; exact continuous_snd])).continuousOn
          fun x hx ↦ ⟨![x.1, x.2], fun i _ ↦ by fin_cases i <;> [exact hx.1; exact hx.2], rfl⟩
      exact hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    change ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      f (L.kEquiv ![x.1, x.2]) ∂(volume.prod volume) = _ at hp2_emb
    rw [← hp2_emb, setIntegral_prod _ hint_prod]
    have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  rw [hstep1, hstep2, habs, hstep3]

theorem integral_recCell_const (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (c : E) :
    ∫ _k in L.recCell, c = ((2 * Real.pi) ^ 2 / L.cellArea) • c := by
  rw [integral_recCell_eq L continuousOn_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_smul, smul_smul]
  congr 1; norm_num

private lemma intervalIntegral_swap_rec (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : EuclideanSpace ℝ (Fin 2) → E} (hg : Continuous g) :
    (∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), g (L.kEquiv ![κ₁, κ₂])) =
      ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), g (L.kEquiv ![κ₁, κ₂]) := by
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  have hint_prod : Integrable (fun x : ℝ × ℝ ↦ g (L.kEquiv ![x.1, x.2]))
      ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod
        (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)))) := by
    rw [Measure.prod_restrict]
    have hcont : Continuous (fun x : ℝ × ℝ ↦ g (L.kEquiv ![x.1, x.2])) := hg.comp
      (L.kEquiv.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_fst; exact continuous_snd]))
    exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact MeasureTheory.integral_integral_swap hint_prod

theorem integral_recCell_kappaDeriv1_eq_zero (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : ContDiff ℝ 1 f)
    (hper : L.IsReciprocalPeriodic f) :
    ∫ k in L.recCell, kappaDeriv1 L f k = 0 := by
  have hcont : Continuous (kappaDeriv1 L f) := continuous_fderiv_apply hf L.b₁
  rw [integral_recCell_eq L hcont.continuousOn, intervalIntegral_swap_rec L hcont]
  have hinner : ∀ κ₂ : ℝ,
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), kappaDeriv1 L f (L.kEquiv ![κ₁, κ₂]) = 0 := by
    intro κ₂
    have hd : ∀ κ₁ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ f (L.kEquiv ![t, κ₂])) (kappaDeriv1 L f (L.kEquiv ![κ₁, κ₂])) κ₁ :=
      fun κ₁ _ ↦ hasDerivAt_comp_kEquiv_fst L (hf.differentiable one_ne_zero _)
    have hint : IntervalIntegrable (fun κ₁ ↦ kappaDeriv1 L f (L.kEquiv ![κ₁, κ₂]))
        volume (-1 / 2) (1 / 2) :=
      (hcont.comp (L.kEquiv.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_id; exact continuous_const]))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hper1 : f (L.kEquiv ![1 / 2, κ₂]) = f (L.kEquiv ![-1 / 2, κ₂]) := by
      have heq : (![1 / 2, κ₂] : Fin 2 → ℝ) =
          ![-1 / 2, κ₂] + fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℤ) i : ℝ) := by
        ext i; fin_cases i <;> norm_num
      rw [heq]; exact hper.comp_kEquiv_periodic ![-1 / 2, κ₂] ![1, 0]
    rw [hper1, sub_self]
  simp_rw [hinner]
  simp

theorem integral_recCell_kappaDeriv2_eq_zero (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : ContDiff ℝ 1 f)
    (hper : L.IsReciprocalPeriodic f) :
    ∫ k in L.recCell, kappaDeriv2 L f k = 0 := by
  have hcont : Continuous (kappaDeriv2 L f) := continuous_fderiv_apply hf L.b₂
  rw [integral_recCell_eq L hcont.continuousOn]
  have hinner : ∀ κ₁ : ℝ,
      ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), kappaDeriv2 L f (L.kEquiv ![κ₁, κ₂]) = 0 := by
    intro κ₁
    have hd : ∀ κ₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ f (L.kEquiv ![κ₁, t])) (kappaDeriv2 L f (L.kEquiv ![κ₁, κ₂])) κ₂ :=
      fun κ₂ _ ↦ hasDerivAt_comp_kEquiv_snd L (hf.differentiable one_ne_zero _)
    have hint : IntervalIntegrable (fun κ₂ ↦ kappaDeriv2 L f (L.kEquiv ![κ₁, κ₂]))
        volume (-1 / 2) (1 / 2) :=
      (hcont.comp (L.kEquiv.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_const; exact continuous_id]))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hper2 : f (L.kEquiv ![κ₁, 1 / 2]) = f (L.kEquiv ![κ₁, -1 / 2]) := by
      have heq : (![κ₁, 1 / 2] : Fin 2 → ℝ) =
          ![κ₁, -1 / 2] + fun i : Fin 2 ↦ ((![0, 1] : Fin 2 → ℤ) i : ℝ) := by
        ext i; fin_cases i <;> norm_num
      rw [heq]; exact hper.comp_kEquiv_periodic ![κ₁, -1 / 2] ![0, 1]
    rw [hper2, sub_self]
  simp_rw [hinner]
  simp

private lemma integral_recCell_single_eq_zero (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : ContDiff ℝ 1 f)
    (hper : L.IsReciprocalPeriodic f) (j : Fin 2) :
    ∫ k in L.recCell, fderiv ℝ f k (EuclideanSpace.single j 1) = 0 := by
  have h1 : IntegrableOn (fun k ↦ (L.a₁ j / (2 * Real.pi)) • kappaDeriv1 L f k) L.recCell :=
    integrableOn_recCell L ((continuous_fderiv_apply hf L.b₁).const_smul _)
  have h2 : IntegrableOn (fun k ↦ (L.a₂ j / (2 * Real.pi)) • kappaDeriv2 L f k) L.recCell :=
    integrableOn_recCell L ((continuous_fderiv_apply hf L.b₂).const_smul _)
  have hrew : (fun k ↦ fderiv ℝ f k (EuclideanSpace.single j 1)) =
      fun k ↦ (L.a₁ j / (2 * Real.pi)) • kappaDeriv1 L f k +
        (L.a₂ j / (2 * Real.pi)) • kappaDeriv2 L f k := by
    ext k; rw [single_eq_b L j, map_add, map_smul, map_smul]; rfl
  rw [hrew, integral_add h1 h2, integral_smul, integral_smul,
    integral_recCell_kappaDeriv1_eq_zero L hf hper,
    integral_recCell_kappaDeriv2_eq_zero L hf hper, smul_zero, smul_zero, add_zero]

theorem integral_recCell_kDerivX_eq_zero (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : ContDiff ℝ 1 f)
    (hper : L.IsReciprocalPeriodic f) :
    ∫ k in L.recCell, kDerivX f k = 0 :=
  integral_recCell_single_eq_zero L hf hper 0

theorem integral_recCell_kDerivY_eq_zero (L : Lattice2D) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : EuclideanSpace ℝ (Fin 2) → E} (hf : ContDiff ℝ 1 f)
    (hper : L.IsReciprocalPeriodic f) :
    ∫ k in L.recCell, kDerivY f k = 0 :=
  integral_recCell_single_eq_zero L hf hper 1

private lemma integral_recCell_mul_single (L : Lattice2D) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hfper : L.IsReciprocalPeriodic f)
    (hg : ContDiff ℝ 1 g) (hgper : L.IsReciprocalPeriodic g) (j : Fin 2) :
    ∫ k in L.recCell, f k * fderiv ℝ g k (EuclideanSpace.single j 1) =
      - ∫ k in L.recCell, fderiv ℝ f k (EuclideanSpace.single j 1) * g k := by
  have h0 := integral_recCell_single_eq_zero L (hf.mul hg)
    (fun k m ↦ by simp [hfper k m, hgper k m]) j
  have h1 : IntegrableOn (fun k ↦ fderiv ℝ f k (EuclideanSpace.single j 1) * g k) L.recCell :=
    integrableOn_recCell L ((continuous_fderiv_apply hf _).mul hg.continuous)
  have h2 : IntegrableOn (fun k ↦ f k * fderiv ℝ g k (EuclideanSpace.single j 1)) L.recCell :=
    integrableOn_recCell L (hf.continuous.mul (continuous_fderiv_apply hg _))
  have hsum : (∫ k in L.recCell, fderiv ℝ f k (EuclideanSpace.single j 1) * g k) +
      (∫ k in L.recCell, f k * fderiv ℝ g k (EuclideanSpace.single j 1)) = 0 := by
    rw [← integral_add h1 h2]
    refine (integral_congr_ae (.of_forall fun k ↦ ?_)).trans h0
    have hmul : HasFDerivAt (fun x ↦ f x * g x)
        (f k • fderiv ℝ g k + g k • fderiv ℝ f k) k :=
      (hf.differentiable one_ne_zero k).hasFDerivAt.mul
        (hg.differentiable one_ne_zero k).hasFDerivAt
    rw [hmul.fderiv]; simp [add_comm, mul_comm]
  exact eq_neg_of_add_eq_zero_right hsum

theorem integral_recCell_mul_kDerivX (L : Lattice2D) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hfper : L.IsReciprocalPeriodic f)
    (hg : ContDiff ℝ 1 g) (hgper : L.IsReciprocalPeriodic g) :
    ∫ k in L.recCell, f k * kDerivX g k = - ∫ k in L.recCell, kDerivX f k * g k :=
  integral_recCell_mul_single L hf hfper hg hgper 0

theorem integral_recCell_mul_kDerivY (L : Lattice2D) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hfper : L.IsReciprocalPeriodic f)
    (hg : ContDiff ℝ 1 g) (hgper : L.IsReciprocalPeriodic g) :
    ∫ k in L.recCell, f k * kDerivY g k = - ∫ k in L.recCell, kDerivY f k * g k :=
  integral_recCell_mul_single L hf hfper hg hgper 1

/-- If a continuous nonnegative function has zero integral over `L.recCell`, it vanishes on
`L.recCell`. -/
theorem eq_zero_on_recCell_of_integral_eq_zero (L : Lattice2D)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) (hnn : ∀ k, 0 ≤ g k)
    (hint : ∫ k in L.recCell, g k = 0) :
    ∀ k ∈ L.recCell, g k = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    L.kEquiv '' (Set.univ.pi fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
  have hU_open : IsOpen U :=
    L.kEquiv.toHomeomorph.isOpenMap _ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  have hU_sub : U ⊆ L.recCell := image_mono (pi_mono fun _ _ ↦ Ioo_subset_Icc_self)
  have hU_zero : ∫ k in U, g k = 0 :=
    le_antisymm ((setIntegral_mono_set (integrableOn_recCell L hg) (Eventually.of_forall hnn)
      (Filter.EventuallySubset.of_subset hU_sub)).trans_eq hint) (integral_nonneg hnn)
  have hae : g =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
      ((integrableOn_recCell L hg).mono_set hU_sub)).1 hU_zero
  have hae' : ∀ᵐ x ∂volume, x ∈ U → g x = 0 := (ae_restrict_iff' hU_open.measurableSet).1 hae
  rw [ae_iff] at hae'
  have hU_eq : ∀ k ∈ U, g k = 0 := by
    intro k hk
    by_contra hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU_open.inter (isOpen_lt continuous_const hg))
      k ⟨hk, lt_of_le_of_ne (hnn k) (Ne.symm hne)⟩
    have hnull : volume (Metric.ball k ε) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hae'
      exact fun hmem ↦ (ne_of_gt (hball hx).2) (hmem (hball hx).1)
    exact (Metric.measure_ball_pos volume k hε).ne' hnull
  have hpi : closure (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) =
      Set.univ.pi fun _ : Fin 2 ↦ closure (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
    closure_pi_set (I := Set.univ) (s := fun _ : Fin 2 ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
  have hclos : L.recCell = closure U := by
    rw [Lattice2D.recCell_def]
    change L.kEquiv.toHomeomorph '' _ = closure (L.kEquiv.toHomeomorph '' _)
    rw [← L.kEquiv.toHomeomorph.image_closure, hpi, closure_Ioo (by norm_num)]
  rw [hclos]
  exact fun k hk ↦ (isClosed_singleton.preimage hg).closure_subset_iff.2 hU_eq hk

/-- Every $C^2$ reciprocal-periodic harmonic function on $\mathbb{R}^2$ is constant. -/
theorem eq_const_of_laplacian2D_eq_zero (L : Lattice2D) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hper : L.IsReciprocalPeriodic u)
    (hlap : ∀ k, laplacian2D u k = 0) :
    ∃ c : ℝ, ∀ k, u k = c := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ u) := (contDiff_succ_iff_fderiv.1 hu).2.2
  have hux : ContDiff ℝ 1 (kDerivX u) := hfd1.clm_apply contDiff_const
  have huy : ContDiff ℝ 1 (kDerivY u) := hfd1.clm_apply contDiff_const
  have huxx : Continuous (kDerivX (kDerivX u)) := continuous_fderiv_apply hux _
  have huyy : Continuous (kDerivY (kDerivY u)) := continuous_fderiv_apply huy _
  have hx := integral_recCell_mul_kDerivX L hu1 hper hux hper.kDerivX
  have hy := integral_recCell_mul_kDerivY L hu1 hper huy hper.kDerivY
  have henergy : ∫ k in L.recCell, (kDerivX u k ^ 2 + kDerivY u k ^ 2) = 0 := by
    have hadd1 : (∫ k in L.recCell, kDerivX u k ^ 2) + (∫ k in L.recCell, kDerivY u k ^ 2) =
        ∫ k in L.recCell, (kDerivX u k ^ 2 + kDerivY u k ^ 2) :=
      (integral_add (integrableOn_recCell L (hux.continuous.pow 2))
        (integrableOn_recCell L (huy.continuous.pow 2))).symm
    have hsqx : ∫ k in L.recCell, kDerivX u k ^ 2 =
        - ∫ k in L.recCell, u k * kDerivX (kDerivX u) k := by
      rw [show (fun k ↦ kDerivX u k ^ 2) = fun k ↦ kDerivX u k * kDerivX u k from
        funext fun k ↦ sq _, hx, neg_neg]
    have hsqy : ∫ k in L.recCell, kDerivY u k ^ 2 =
        - ∫ k in L.recCell, u k * kDerivY (kDerivY u) k := by
      rw [show (fun k ↦ kDerivY u k ^ 2) = fun k ↦ kDerivY u k * kDerivY u k from
        funext fun k ↦ sq _, hy, neg_neg]
    have hadd2 : (∫ k in L.recCell, u k * kDerivX (kDerivX u) k) +
        (∫ k in L.recCell, u k * kDerivY (kDerivY u) k) =
        ∫ k in L.recCell, (u k * kDerivX (kDerivX u) k + u k * kDerivY (kDerivY u) k) :=
      (integral_add (integrableOn_recCell L (hu.continuous.mul huxx))
        (integrableOn_recCell L (hu.continuous.mul huyy))).symm
    have hzero : ∫ k in L.recCell,
        (u k * kDerivX (kDerivX u) k + u k * kDerivY (kDerivY u) k) = 0 := by
      refine (integral_congr_ae (.of_forall fun k ↦ ?_)).trans
        (integral_zero (G := ℝ) (μ := volume.restrict L.recCell))
      rw [← mul_add, ← laplacian2D, hlap k, mul_zero]
    linarith
  have hcell := eq_zero_on_recCell_of_integral_eq_zero L
    ((hux.continuous.pow 2).add (huy.continuous.pow 2))
    (fun k ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) henergy
  have hderiv_zero : ∀ k, fderiv ℝ u k = 0 := by
    intro k
    let k₀ := L.kEquiv (fun i ↦ (L.kEquiv.symm k i - round (L.kEquiv.symm k i) : ℝ))
    have hk_in : k₀ ∈ L.recCell := by
      refine ⟨fun i ↦ L.kEquiv.symm k i - round (L.kEquiv.symm k i), fun i _ ↦ ?_, rfl⟩
      rw [mem_Icc]
      simpa [neg_div] using abs_le.1 (abs_sub_round (L.kEquiv.symm k i))
    have hsq : kDerivX u k₀ ^ 2 + kDerivY u k₀ ^ 2 = 0 := hcell k₀ hk_in
    have hx0 : kDerivX u k₀ = 0 := by
      nlinarith [sq_nonneg (kDerivX u k₀), sq_nonneg (kDerivY u k₀)]
    have hy0 : kDerivY u k₀ = 0 := by
      nlinarith [sq_nonneg (kDerivX u k₀), sq_nonneg (kDerivY u k₀)]
    let m : Fin 2 → ℤ := fun i ↦ -round (L.kEquiv.symm k i)
    have hshift : k₀ = k + L.recVec m := by
      have harg : (fun i ↦ (L.kEquiv.symm k i - round (L.kEquiv.symm k i) : ℝ)) =
          L.kEquiv.symm k + fun i ↦ (m i : ℝ) := by ext i; simp [m, sub_eq_add_neg]
      dsimp only [k₀]
      rw [harg, map_add, L.kEquiv.apply_symm_apply, L.kEquiv_int_eq_recVec]
    rw [hshift] at hx0 hy0
    have hkx : kDerivX u k = 0 := by rwa [hper.kDerivX k m] at hx0
    have hky : kDerivY u k = 0 := by rwa [hper.kDerivY k m] at hy0
    ext v; conv_lhs => rw [vec_eq_single v]
    rw [map_add, map_smul, map_smul]
    change v 0 • kDerivX u k + v 1 • kDerivY u k = 0
    simp [hkx, hky]
  exact ⟨u 0, fun k ↦ is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num)) hderiv_zero k 0⟩

/-! ### 3. 2D Fourier Analysis on $D^*$ and Bridge to `TauCeti.UnitAddTorus` -/

/-- The `m`-th Fourier coefficient of `f : EuclideanSpace ℝ (Fin 2) → ℂ` on `L.recCell`. -/
def Lattice2D.fourierCoeff (L : Lattice2D) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (m : Fin 2 → ℤ) : ℂ :=
  (L.cellArea / (2 * Real.pi) ^ 2) *
    ∫ k in L.recCell, Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * f k

theorem Lattice2D.fourierCoeff_def (L : Lattice2D) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (m : Fin 2 → ℤ) :
    L.fourierCoeff f m =
      (L.cellArea / (2 * Real.pi) ^ 2) *
        ∫ k in L.recCell, Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * f k := rfl

/-- Descend a reciprocal-periodic function on `EuclideanSpace ℝ (Fin 2)` to `UnitAddTorus (Fin 2)`
via `L.kEquiv`. -/
def Lattice2D.toTorusFun (L : Lattice2D) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (z : UnitAddTorus (Fin 2)) : ℂ :=
  f (L.kEquiv fun i ↦ (AddCircle.equivIco 1 (-1 / 2) (z i) : ℝ))

theorem Lattice2D.toTorusFun_coe (L : Lattice2D) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hper : L.IsReciprocalPeriodic f) (κ : Fin 2 → ℝ) :
    L.toTorusFun f (fun i ↦ (κ i : UnitAddCircle)) = f (L.kEquiv κ) := by
  have hcoe : (fun i : Fin 2 ↦
      ((AddCircle.equivIco 1 (-1 / 2) (κ i : UnitAddCircle) : ℝ) : UnitAddCircle)) =
      fun i ↦ (κ i : UnitAddCircle) :=
    funext fun i ↦ by simp
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1 hcoe
  have hr : (fun i : Fin 2 ↦ (AddCircle.equivIco 1 (-1 / 2) (κ i : UnitAddCircle) : ℝ)) =
      κ + fun i ↦ ((-m i : ℤ) : ℝ) := by
    ext i
    have hi := congr_fun hm i
    simp only [Pi.add_apply, Int.cast_neg] at hi ⊢
    linarith
  rw [Lattice2D.toTorusFun, hr]
  exact hper.comp_kEquiv_periodic κ (-m)

private lemma integral_Ioc_neg_half_eq_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin 2 → ℝ) → E} (hg : Continuous g) :
    ∫ κ in {κ : Fin 2 → ℝ | ∀ i, κ i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}, g κ =
      ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2), g ![κ₁, κ₂] := by
  have hset : {κ : Fin 2 → ℝ | ∀ i, κ i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
      Set.univ.pi fun _ ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    ext κ; simp only [Set.mem_ofPred_eq, mem_univ_pi]; norm_num
  rw [hset]
  let p2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have hp2_mp : MeasurePreserving p2 (volume.prod volume) volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm
  have hpre : p2 ⁻¹' (Set.univ.pi fun _ ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) =
      Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    ext ⟨x, y⟩; simp [p2, Fin.forall_fin_two]
  have hp2_emb := hp2_mp.setIntegral_preimage_emb p2.measurableEmbedding g
    (Set.univ.pi fun _ ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2))
  rw [hpre] at hp2_emb
  have hint_prod : IntegrableOn (fun x : ℝ × ℝ ↦ g ![x.1, x.2])
      (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) (volume.prod volume) := by
    have hcont : Continuous (fun x : ℝ × ℝ ↦ g ![x.1, x.2]) := hg.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  change ∫ x in Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
    g ![x.1, x.2] ∂(volume.prod volume) = _ at hp2_emb
  rw [← hp2_emb, setIntegral_prod _ hint_prod]
  have hle : (-1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [← intervalIntegral.integral_of_le hle]

private lemma continuous_char_mul (L : Lattice2D) (m : Fin 2 → ℤ)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : Continuous f) :
    Continuous (fun k ↦ Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * f k) :=
  (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul hf

private lemma continuous_toTorusFun (L : Lattice2D) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Continuous f) (hper : L.IsReciprocalPeriodic f) :
    Continuous (L.toTorusFun f) := by
  have hlift : Continuous (fun κ : Fin 2 → ℝ ↦
      L.toTorusFun f (fun i ↦ (κ i : UnitAddCircle))) := by
    simp_rw [L.toTorusFun_coe hper]; exact hf.comp L.kEquiv.continuous
  exact TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2 hlift

/-- Bridge identifying `L.fourierCoeff f m` with `UnitAddTorus.mFourierCoeff` of `L.toTorusFun f`.
-/
theorem Lattice2D.fourierCoeff_eq_mFourierCoeff (L : Lattice2D)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : Continuous f) (hper : L.IsReciprocalPeriodic f)
    (m : Fin 2 → ℤ) :
    L.fourierCoeff f m = UnitAddTorus.mFourierCoeff (L.toTorusFun f) m := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  have harea : (L.cellArea : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.cellArea_pos.ne'
  rw [Lattice2D.fourierCoeff_def, integral_recCell_eq L (continuous_char_mul L m hf).continuousOn]
  simp only [real_smul, Complex.ofReal_div, Complex.ofReal_pow, ← mul_assoc]
  push_cast
  have hcancel : (L.cellArea : ℂ) / (2 * Real.pi) ^ 2 * ((2 * Real.pi) ^ 2 / L.cellArea) = 1 := by
    field_simp
  rw [hcancel, one_mul, UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ ↦ -1 / 2)]
  have hcont_torus : Continuous (fun κ : Fin 2 → ℝ ↦
      UnitAddTorus.mFourier (-m) (fun i ↦ (κ i : UnitAddCircle)) •
        L.toTorusFun f (fun i ↦ (κ i : UnitAddCircle))) := by
    have h1 : Continuous (fun κ : Fin 2 → ℝ ↦
        UnitAddTorus.mFourier (-m) (fun i ↦ (κ i : UnitAddCircle))) := by fun_prop
    have h2 : Continuous (fun κ : Fin 2 → ℝ ↦
        L.toTorusFun f (fun i ↦ (κ i : UnitAddCircle))) := by
      simp_rw [L.toTorusFun_coe hper]; exact hf.comp L.kEquiv.continuous
    exact Continuous.mul h1 h2
  rw [integral_Ioc_neg_half_eq_Icc hcont_torus]
  refine intervalIntegral.integral_congr fun κ₁ _ ↦ intervalIntegral.integral_congr fun κ₂ _ ↦ ?_
  rw [L.toTorusFun_coe hper ![κ₁, κ₂], smul_eq_mul, TauCeti.UnitAddTorus.mFourier_coe_apply,
    L.inner_vec_kEquiv m ![κ₁, κ₂] ]
  congr 2
  simp only [Fin.sum_univ_two, Pi.neg_apply, Int.cast_neg, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast; ring

/-- Orthogonality of reciprocal-periodic characters `k ↦ exp (i ⟪L.vec n, k⟫)` on `L.recCell`. -/
theorem integral_recCell_character_mul (L : Lattice2D) (m n : Fin 2 → ℤ) :
    ∫ k in L.recCell,
        Complex.exp (-Complex.I * ⟪L.vec m, k⟫) * Complex.exp (Complex.I * ⟪L.vec n, k⟫) =
      if m = n then ((2 * Real.pi) ^ 2 / L.cellArea : ℂ) else 0 := by
  let χ : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦ Complex.exp (Complex.I * ⟪L.vec n, k⟫)
  have hχ_cont : Continuous χ := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have hχ_per : L.IsReciprocalPeriodic χ := by
    intro k p
    simp only [χ, inner_add_right, L.inner_vec_recVec n p]
    have harg : Complex.I * ((⟪L.vec n, k⟫ + 2 * Real.pi * ((n 0 : ℝ) * p 0 + (n 1 : ℝ) * p 1) :
        ℝ) : ℂ) =
        Complex.I * (⟪L.vec n, k⟫ : ℂ) +
          ((n 0 * p 0 + n 1 * p 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_eq_one_iff.2 ⟨_, rfl⟩, mul_one]
  have hfc := L.fourierCoeff_eq_mFourierCoeff hχ_cont hχ_per m
  have htorus : L.toTorusFun χ = ⇑(UnitAddTorus.mFourier n) := by
    ext z
    obtain ⟨κ, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    rw [L.toTorusFun_coe hχ_per κ, TauCeti.UnitAddTorus.mFourier_coe_apply]
    simp only [χ, L.inner_vec_kEquiv n κ, Fin.sum_univ_two]
    congr 1; push_cast; ring
  rw [htorus, TauCeti.UnitAddTorus.mFourierCoeff_mFourier] at hfc
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  have harea : (L.cellArea : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.cellArea_pos.ne'
  rw [Lattice2D.fourierCoeff_def] at hfc
  have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi) ^ 2 / (L.cellArea : ℂ)) * z) hfc
  have hcancel : ((2 * Real.pi) ^ 2 / (L.cellArea : ℂ)) * ((L.cellArea : ℂ) / (2 * Real.pi) ^ 2) =
      1 := by field_simp
  rw [← mul_assoc, hcancel, one_mul] at hmul
  rw [hmul]
  split_ifs with hmn
  · subst hmn; simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hmn]

theorem fourierCoeff_character (L : Lattice2D) (m n : Fin 2 → ℤ) :
    L.fourierCoeff (fun k ↦ Complex.exp (Complex.I * ⟪L.vec n, k⟫)) m =
      if m = n then 1 else 0 := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  have harea : (L.cellArea : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.cellArea_pos.ne'
  rw [Lattice2D.fourierCoeff_def, integral_recCell_character_mul]
  split_ifs with hmn
  · field_simp
  · simp

/-- Parseval's identity on `L.recCell` for continuous reciprocal-periodic functions. -/
theorem hasSum_norm_sq_fourierCoeff (L : Lattice2D) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Continuous f) (hper : L.IsReciprocalPeriodic f) :
    HasSum (fun m : Fin 2 → ℤ ↦ ‖L.fourierCoeff f m‖ ^ 2)
      ((L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell, ‖f k‖ ^ 2) := by
  let μ : Measure (UnitAddTorus (Fin 2)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  let F : C(UnitAddTorus (Fin 2), ℂ) := ⟨L.toTorusFun f, continuous_toTorusFun L hf hper⟩
  let F₂ := ContinuousMap.toLp 2 μ ℂ F
  have hP : HasSum (fun m : Fin 2 → ℤ ↦ ‖UnitAddTorus.mFourierCoeff F₂ m‖ ^ 2)
      (∫ z : UnitAddTorus (Fin 2), ‖F₂ z‖ ^ 2 ∂μ) :=
    UnitAddTorus.hasSum_sq_mFourierCoeff F₂
  have hcoeff : (fun m : Fin 2 → ℤ ↦ ‖UnitAddTorus.mFourierCoeff F₂ m‖ ^ 2) =
      fun m ↦ ‖L.fourierCoeff f m‖ ^ 2 := by
    ext m
    have hm : UnitAddTorus.mFourierCoeff F₂ m = UnitAddTorus.mFourierCoeff F m :=
      UnitAddTorus.mFourierCoeff_toLp F m
    rw [hm, L.fourierCoeff_eq_mFourierCoeff hf hper m]
    rfl
  rw [hcoeff] at hP
  have hint_eq : ∫ z : UnitAddTorus (Fin 2), ‖F₂ z‖ ^ 2 ∂μ =
      (L.cellArea / (2 * Real.pi) ^ 2) * ∫ k in L.recCell, ‖f k‖ ^ 2 := by
    have hae : ∫ z : UnitAddTorus (Fin 2), ‖F₂ z‖ ^ 2 ∂μ =
        ∫ z : UnitAddTorus (Fin 2), ‖F z‖ ^ 2 ∂μ := by
      have hcoe : (F₂ : UnitAddTorus (Fin 2) → ℂ) =ᵐ[μ] F := F.coeFn_toLp μ
      exact integral_congr_ae (by filter_upwards [hcoe] with z hz; rw [hz])
    have hnormF : Continuous (fun κ : Fin 2 → ℝ ↦
        ‖F (fun i ↦ (κ i : UnitAddCircle))‖ ^ 2) := by fun_prop
    have himg : ∫ z : UnitAddTorus (Fin 2), ‖F z‖ ^ 2 ∂μ =
        ∫ κ in {κ : Fin 2 → ℝ | ∀ i, κ i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
          ‖F (fun i ↦ (κ i : UnitAddCircle))‖ ^ 2 :=
      UnitAddTorus.integral_preimage (fun z : UnitAddTorus (Fin 2) ↦ ‖F z‖ ^ 2) (fun _ ↦ -1 / 2)
    rw [hae, himg, integral_Ioc_neg_half_eq_Icc hnormF]
    have hnorm_eq : ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
          ‖F (fun i ↦ ((![κ₁, κ₂] : Fin 2 → ℝ) i : UnitAddCircle))‖ ^ 2 =
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
          ‖f (L.kEquiv ![κ₁, κ₂] )‖ ^ 2 :=
      intervalIntegral.integral_congr fun κ₁ _ ↦ intervalIntegral.integral_congr fun κ₂ _ ↦ by
        simp [F, L.toTorusFun_coe hper ![κ₁, κ₂] ]
    have hint := integral_recCell_eq L (hf.norm.pow 2).continuousOn
    dsimp only [Pi.pow_apply] at hint
    rw [hnorm_eq, hint]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have harea : L.cellArea ≠ 0 := L.cellArea_pos.ne'
    rw [smul_eq_mul, ← mul_assoc]
    have hcancel : L.cellArea / (2 * Real.pi) ^ 2 * ((2 * Real.pi) ^ 2 / L.cellArea) = 1 := by
      field_simp
    rw [hcancel, one_mul]
  rwa [hint_eq] at hP

end Fourier
