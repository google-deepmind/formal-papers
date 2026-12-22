module

public import PaperLib.Geometry.DifferentialGeometry.FramedCurve.IntervalFrenet
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Framed Curves, Curvature Invariants, and Adapted Frames

Formalization of framed curves in $\mathbb{R}^3$, their four curvature invariants
$(\ell, m, n, \alpha)$, Frenet–Serret-type equations, congruence invariance under
$\mathrm{SO}(3) \ltimes \mathbb{R}^3$, and Bishop-type adapted normal frames.

## Main declarations

- `InnerProductGeometry.IsFramedCurveOn`, `InnerProductGeometry.framedMu`,
  `InnerProductGeometry.framedEll`, `InnerProductGeometry.framedM`,
  `InnerProductGeometry.framedN`, `InnerProductGeometry.framedAlpha`,
  `InnerProductGeometry.framedSkewMatrix`, `InnerProductGeometry.framedRowMatrix`,
  `InnerProductGeometry.IsFramedCongruentOn`
- `InnerProductGeometry.isRightHandedFrame3_framed`,
  `InnerProductGeometry.derivWithin_eq_framedAlpha_smul_framedMu`,
  `InnerProductGeometry.framed_frenet_equations`,
  `InnerProductGeometry.hasDerivWithinAt_framedRowMatrix`,
  `InnerProductGeometry.derivWithin_framedRowMatrix`, `InnerProductGeometry.isFramedCurveOn_swap`,
  `InnerProductGeometry.framedCurve_orthogonal_transform`
- `InnerProductGeometry.rotatedNu1`, `InnerProductGeometry.rotatedNu2`,
  `InnerProductGeometry.isFramedCurveOn_rotated`, `InnerProductGeometry.framedMu_rotated`,
  `InnerProductGeometry.exists_adaptedFramedCurve`,
  `InnerProductGeometry.exists_smooth_rotation_of_framedMu_eq`,
  `InnerProductGeometry.rotation_unique_mod_two_pi`,
  `InnerProductGeometry.adapted_rotation_const_iff`
- `InnerProductGeometry.isFramedCurveOn_singularFramed`,
  `InnerProductGeometry.exists_isFramedCurveOn_singular`,
  `InnerProductGeometry.not_isFramedCurveOn_unitFrame_nonorth`,
  `InnerProductGeometry.not_isFramedCurveOn_zero`

## References

* Nozomi Nakatsuyama, Masatomo Takahashi, *Bertrand types of regular curves and Bertrand framed
  curves in the Euclidean 3-space*, arXiv:2403.19138 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Matrix Set Topology WithLp
open scoped ContDiff Interval Matrix RealInnerProductSpace

namespace InnerProductGeometry

/-! ### 1. Framed Curves, Curvatures, Matrices, and Congruence -/

section FramedCurveDefs
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A triple `(γ, ν₁, ν₂)` is a **framed curve on `I`** if `γ, ν₁, ν₂` are `C^∞` on `I`,
`(ν₁ t, ν₂ t)` is an orthonormal pair on `I`, and `derivWithin γ I t ⟂ ν₁ t, ν₂ t` on `I`. -/
def IsFramedCurveOn (I : Set ℝ) (γ ν₁ ν₂ : ℝ → ℝ³) : Prop :=
  ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ ν₁ I ∧ ContDiffOn ℝ ∞ ν₂ I ∧
    (∀ t ∈ I, ‖ν₁ t‖ = 1 ∧ ‖ν₂ t‖ = 1 ∧ ⟪ν₁ t, ν₂ t⟫ = 0) ∧
    (∀ t ∈ I, ⟪derivWithin γ I t, ν₁ t⟫ = 0 ∧ ⟪derivWithin γ I t, ν₂ t⟫ = 0)

lemma isFramedCurveOn_def (I : Set ℝ) (γ ν₁ ν₂ : ℝ → ℝ³) :
    IsFramedCurveOn I γ ν₁ ν₂ ↔ ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ ν₁ I ∧
      ContDiffOn ℝ ∞ ν₂ I ∧ (∀ t ∈ I, ‖ν₁ t‖ = 1 ∧ ‖ν₂ t‖ = 1 ∧ ⟪ν₁ t, ν₂ t⟫ = 0) ∧
      (∀ t ∈ I, ⟪derivWithin γ I t, ν₁ t⟫ = 0 ∧ ⟪derivWithin γ I t, ν₂ t⟫ = 0) := Iff.rfl

lemma isFramedCurveOn_iff {I : Set ℝ} {γ ν₁ ν₂ : ℝ → ℝ³} :
    IsFramedCurveOn I γ ν₁ ν₂ ↔ ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ ν₁ I ∧
      ContDiffOn ℝ ∞ ν₂ I ∧ (∀ t ∈ I, ‖ν₁ t‖ = 1 ∧ ‖ν₂ t‖ = 1 ∧ ⟪ν₁ t, ν₂ t⟫ = 0) ∧
      (∀ t ∈ I, ⟪derivWithin γ I t, ν₁ t⟫ = 0 ∧ ⟪derivWithin γ I t, ν₂ t⟫ = 0) := Iff.rfl

namespace IsFramedCurveOn
variable {I : Set ℝ} {γ ν₁ ν₂ : ℝ → ℝ³}
theorem contDiffOn_base (hγ : IsFramedCurveOn I γ ν₁ ν₂) : ContDiffOn ℝ ∞ γ I := hγ.1

theorem contDiffOn_nu1 (hγ : IsFramedCurveOn I γ ν₁ ν₂) : ContDiffOn ℝ ∞ ν₁ I := hγ.2.1

theorem contDiffOn_nu2 (hγ : IsFramedCurveOn I γ ν₁ ν₂) : ContDiffOn ℝ ∞ ν₂ I := hγ.2.2.1

theorem norm_nu1 (hγ : IsFramedCurveOn I γ ν₁ ν₂) {t : ℝ} (ht : t ∈ I) : ‖ν₁ t‖ = 1 :=
  (hγ.2.2.2.1 t ht).1

theorem norm_nu2 (hγ : IsFramedCurveOn I γ ν₁ ν₂) {t : ℝ} (ht : t ∈ I) : ‖ν₂ t‖ = 1 :=
  (hγ.2.2.2.1 t ht).2.1

theorem inner_nu1_nu2 (hγ : IsFramedCurveOn I γ ν₁ ν₂) {t : ℝ} (ht : t ∈ I) :
    ⟪ν₁ t, ν₂ t⟫ = 0 := (hγ.2.2.2.1 t ht).2.2

theorem inner_derivWithin_nu1 (hγ : IsFramedCurveOn I γ ν₁ ν₂) {t : ℝ} (ht : t ∈ I) :
    ⟪derivWithin γ I t, ν₁ t⟫ = 0 := (hγ.2.2.2.2 t ht).1

theorem inner_derivWithin_nu2 (hγ : IsFramedCurveOn I γ ν₁ ν₂) {t : ℝ} (ht : t ∈ I) :
    ⟪derivWithin γ I t, ν₂ t⟫ = 0 := (hγ.2.2.2.2 t ht).2

/-- Restriction of a framed curve on `I` to `J ⊆ I` remains a framed curve on `J`. -/
theorem mono (hγ : IsFramedCurveOn I γ ν₁ ν₂) {J : Set ℝ} (hJI : J ⊆ I) :
    IsFramedCurveOn J γ ν₁ ν₂ := by
  refine ⟨hγ.1.mono hJI, hγ.2.1.mono hJI, hγ.2.2.1.mono hJI,
    fun t ht ↦ hγ.2.2.2.1 t (hJI ht), fun t ht ↦ ?_⟩
  by_cases htu : UniqueDiffWithinAt ℝ J t
  · rw [(((hγ.1.differentiableOn (by simp)) t (hJI ht)).hasDerivWithinAt.mono hJI).derivWithin htu]
    exact hγ.2.2.2.2 t (hJI ht)
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt htu]

/-- Agreement on `I` preserves `IsFramedCurveOn`. -/
theorem congr (hγ : IsFramedCurveOn I γ ν₁ ν₂) {γ' ν₁' ν₂' : ℝ → ℝ³}
    (h0 : EqOn γ' γ I) (h1 : EqOn ν₁' ν₁ I) (h2 : EqOn ν₂' ν₂ I) :
    IsFramedCurveOn I γ' ν₁' ν₂' := by
  refine ⟨hγ.1.congr h0, hγ.2.1.congr h1, hγ.2.2.1.congr h2,
    fun t ht ↦ by rw [h1 ht, h2 ht]; exact hγ.2.2.2.1 t ht,
    fun t ht ↦ by rw [derivWithin_congr h0 (h0 ht), h1 ht, h2 ht]; exact hγ.2.2.2.2 t ht⟩
end IsFramedCurveOn

/-- The **tangent frame vector** (generalized unit tangent) `μ(t) = ν₁(t) × ν₂(t)`. -/
def framedMu (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) : ℝ³ := cross3 (ν₁ t) (ν₂ t)

lemma framedMu_def (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) : framedMu ν₁ ν₂ t = cross3 (ν₁ t) (ν₂ t) := rfl

@[simp] lemma framedMu_const (u v : ℝ³) (t : ℝ) :
    framedMu (fun _ ↦ u) (fun _ ↦ v) t = cross3 u v := rfl

/-- The normal-plane connection curvature `ℓ(t) = ⟪(ν₁)'_I(t), ν₂(t)⟫`. -/
def framedEll (ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) : ℝ := ⟪derivWithin ν₁ I t, ν₂ t⟫

lemma framedEll_def (ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    framedEll ν₁ ν₂ I t = ⟪derivWithin ν₁ I t, ν₂ t⟫ := rfl

@[simp] lemma framedEll_const_left (u : ℝ³) (ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    framedEll (fun _ ↦ u) ν₂ I t = 0 := by simp [framedEll_def]

/-- The first normal curvature `m(t) = ⟪(ν₁)'_I(t), μ(t)⟫`. -/
def framedM (ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) : ℝ :=
  ⟪derivWithin ν₁ I t, framedMu ν₁ ν₂ t⟫

lemma framedM_def (ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    framedM ν₁ ν₂ I t = ⟪derivWithin ν₁ I t, framedMu ν₁ ν₂ t⟫ := rfl

@[simp] lemma framedM_const_left (u : ℝ³) (ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    framedM (fun _ ↦ u) ν₂ I t = 0 := by simp [framedM_def]

/-- The second normal curvature `n(t) = ⟪(ν₂)'_I(t), μ(t)⟫`. -/
def framedN (ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) : ℝ :=
  ⟪derivWithin ν₂ I t, framedMu ν₁ ν₂ t⟫

lemma framedN_def (ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    framedN ν₁ ν₂ I t = ⟪derivWithin ν₂ I t, framedMu ν₁ ν₂ t⟫ := rfl

@[simp] lemma framedN_const_right (ν₁ : ℝ → ℝ³) (v : ℝ³) (I : Set ℝ) (t : ℝ) :
    framedN ν₁ (fun _ ↦ v) I t = 0 := by simp [framedN_def]

/-- The speed curvature `α(t) = ⟪γ'_I(t), μ(t)⟫`. -/
def framedAlpha (γ ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) : ℝ :=
  ⟪derivWithin γ I t, framedMu ν₁ ν₂ t⟫

lemma framedAlpha_def (γ ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    framedAlpha γ ν₁ ν₂ I t = ⟪derivWithin γ I t, framedMu ν₁ ν₂ t⟫ := rfl

@[simp] lemma framedAlpha_const_left (x : ℝ³) (ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    framedAlpha (fun _ ↦ x) ν₁ ν₂ I t = 0 := by simp [framedAlpha_def]

/-- The `3 × 3` skew-symmetric framed-curve coefficient matrix `K(ℓ, m, n)`. -/
def framedSkewMatrix (ℓ m n : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => ℓ | 0, 2 => m | 1, 0 => -ℓ | 1, 2 => n | 2, 0 => -m | 2, 1 => -n | _, _ => 0

lemma framedSkewMatrix_def (ℓ m n : ℝ) :
    framedSkewMatrix ℓ m n = Matrix.of (fun i j ↦ match i, j with
      | 0, 1 => ℓ | 0, 2 => m | 1, 0 => -ℓ | 1, 2 => n | 2, 0 => -m | 2, 1 => -n | _, _ => 0) :=
  rfl

@[simp, grind =] lemma framedSkewMatrix_apply_00 (ℓ m n : ℝ) : framedSkewMatrix ℓ m n 0 0 = 0 := rfl

@[simp, grind =] lemma framedSkewMatrix_apply_01 (ℓ m n : ℝ) : framedSkewMatrix ℓ m n 0 1 = ℓ := rfl

@[simp, grind =] lemma framedSkewMatrix_apply_02 (ℓ m n : ℝ) : framedSkewMatrix ℓ m n 0 2 = m := rfl

@[simp, grind =] lemma framedSkewMatrix_apply_10 (ℓ m n : ℝ) :
    framedSkewMatrix ℓ m n 1 0 = -ℓ := rfl

@[simp, grind =] lemma framedSkewMatrix_apply_11 (ℓ m n : ℝ) : framedSkewMatrix ℓ m n 1 1 = 0 := rfl

@[simp, grind =] lemma framedSkewMatrix_apply_12 (ℓ m n : ℝ) : framedSkewMatrix ℓ m n 1 2 = n := rfl

@[simp, grind =] lemma framedSkewMatrix_apply_20 (ℓ m n : ℝ) :
    framedSkewMatrix ℓ m n 2 0 = -m := rfl

@[simp, grind =] lemma framedSkewMatrix_apply_21 (ℓ m n : ℝ) :
    framedSkewMatrix ℓ m n 2 1 = -n := rfl

@[simp, grind =] lemma framedSkewMatrix_apply_22 (ℓ m n : ℝ) : framedSkewMatrix ℓ m n 2 2 = 0 := rfl

/-- The framed-curve matrix `framedSkewMatrix ℓ m n` is skew-symmetric. -/
@[simp] theorem transpose_framedSkewMatrix (ℓ m n : ℝ) :
    (framedSkewMatrix ℓ m n)ᵀ = -framedSkewMatrix ℓ m n := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem framedSkewMatrix_action_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ℓ m n : ℝ) (u₁ u₂ u₃ : V) :
    ∑ j : Fin 3, framedSkewMatrix ℓ m n 0 j • ![u₁, u₂, u₃] j = ℓ • u₂ + m • u₃ := by
  simp [Fin.sum_univ_three]

theorem framedSkewMatrix_action_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ℓ m n : ℝ) (u₁ u₂ u₃ : V) :
    ∑ j : Fin 3, framedSkewMatrix ℓ m n 1 j • ![u₁, u₂, u₃] j = (-ℓ) • u₁ + n • u₃ := by
  simp [Fin.sum_univ_three]

theorem framedSkewMatrix_action_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ℓ m n : ℝ) (u₁ u₂ u₃ : V) :
    ∑ j : Fin 3, framedSkewMatrix ℓ m n 2 j • ![u₁, u₂, u₃] j = (-m) • u₁ + (-n) • u₂ := by
  simp [Fin.sum_univ_three]

/-- The `3 × 3` row-frame matrix `E(t)` whose rows are `ν₁(t)ᵀ`, `ν₂(t)ᵀ`, and `μ(t)ᵀ`. -/
def framedRowMatrix (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i with
    | 0 => (ν₁ t).ofLp j | 1 => (ν₂ t).ofLp j | 2 => (framedMu ν₁ ν₂ t).ofLp j

lemma framedRowMatrix_def (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) :
    framedRowMatrix ν₁ ν₂ t = Matrix.of (fun i j ↦ match i with
      | 0 => (ν₁ t).ofLp j | 1 => (ν₂ t).ofLp j | 2 => (framedMu ν₁ ν₂ t).ofLp j) := rfl

@[simp, grind =] lemma framedRowMatrix_apply_0 (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) (j : Fin 3) :
    framedRowMatrix ν₁ ν₂ t 0 j = (ν₁ t).ofLp j := rfl

@[simp, grind =] lemma framedRowMatrix_apply_1 (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) (j : Fin 3) :
    framedRowMatrix ν₁ ν₂ t 1 j = (ν₂ t).ofLp j := rfl

@[simp, grind =] lemma framedRowMatrix_apply_2 (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) (j : Fin 3) :
    framedRowMatrix ν₁ ν₂ t 2 j = (framedMu ν₁ ν₂ t).ofLp j := rfl

private lemma inner_eq_dot_framed (u v : ℝ³) : ⟪u, v⟫ = ofLp u ⬝ᵥ ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Any orthonormal pair `(ν₁ t, ν₂ t)` produces a row-frame matrix in `SO(3)`. -/
theorem framedRowMatrix_mem_specialOrthogonalGroup {ν₁ ν₂ : ℝ → ℝ³} {t : ℝ}
    (h₁ : ‖ν₁ t‖ = 1) (h₂ : ‖ν₂ t‖ = 1) (h₁₂ : ⟪ν₁ t, ν₂ t⟫ = 0) :
    framedRowMatrix ν₁ ν₂ t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hf : IsRightHandedFrame3 (ν₁ t) (ν₂ t) (framedMu ν₁ ν₂ t) :=
    (isRightHandedFrame3_iff _ _ _).mpr ⟨h₁, h₂, h₁₂, framedMu_def ν₁ ν₂ t⟩
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ]
  refine ⟨?_, ?_⟩
  · ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; simp_rw [Matrix.transpose_apply]
    have hdot : ∀ k l : Fin 3,
        (∑ r : Fin 3, framedRowMatrix ν₁ ν₂ t k r * framedRowMatrix ν₁ ν₂ t l r) =
          ⟪![ν₁ t, ν₂ t, framedMu ν₁ ν₂ t] k, ![ν₁ t, ν₂ t, framedMu ν₁ ν₂ t] l⟫ := by
      intro k l; fin_cases k <;> fin_cases l <;>
        simp only [inner_eq_dot_framed, dotProduct, Fin.sum_univ_three] <;> rfl
    rw [hdot i j]; exact (orthonormal_iff_ite.mp hf.orthonormal) i j
  · have hmat : framedRowMatrix ν₁ ν₂ t =
        Matrix.of ![ofLp (ν₁ t), ofLp (ν₂ t), ofLp (framedMu ν₁ ν₂ t)] := by
      ext i j; fin_cases i <;> rfl
    rw [hmat, show Matrix.det (Matrix.of ![ofLp (ν₁ t), ofLp (ν₂ t), ofLp (framedMu ν₁ ν₂ t)]) =
        Matrix.det ![ofLp (ν₁ t), ofLp (ν₂ t), ofLp (framedMu ν₁ ν₂ t)] from rfl,
      ← triple_product_eq_det, ← inner_eq_dot_framed, ← cross3_def, ← tripleProduct3_def]
    exact hf.tripleProduct3_eq_one

/-- For a framed curve on `I`, `framedRowMatrix ν₁ ν₂ t ∈ SO(3)` for all `t ∈ I`. -/
theorem IsFramedCurveOn.framedRowMatrix_mem_specialOrthogonalGroup {I : Set ℝ} {γ ν₁ ν₂ : ℝ → ℝ³}
    (hγ : IsFramedCurveOn I γ ν₁ ν₂) {t : ℝ} (ht : t ∈ I) :
    framedRowMatrix ν₁ ν₂ t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  InnerProductGeometry.framedRowMatrix_mem_specialOrthogonalGroup
    (hγ.norm_nu1 ht) (hγ.norm_nu2 ht) (hγ.inner_nu1_nu2 ht)

/-- Two framed curves `(γ, ν₁, ν₂)` and `(γ', ν₁', ν₂')` on `I` are **congruent as framed curves**
if there exist `A ∈ SO(3)` and `b ∈ ℝ³` such that `(γ', ν₁', ν₂') = (Aγ + b, Aν₁, Aν₂)` on `I`. -/
def IsFramedCongruentOn (I : Set ℝ) (γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³) : Prop :=
  ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ b : ℝ³, ∀ t ∈ I,
    γ' t = toLp 2 (A *ᵥ ofLp (γ t)) + b ∧
      ν₁' t = toLp 2 (A *ᵥ ofLp (ν₁ t)) ∧ ν₂' t = toLp 2 (A *ᵥ ofLp (ν₂ t))

lemma isFramedCongruentOn_def (I : Set ℝ) (γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³) :
    IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂' ↔
      ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ b : ℝ³, ∀ t ∈ I,
        γ' t = toLp 2 (A *ᵥ ofLp (γ t)) + b ∧
          ν₁' t = toLp 2 (A *ᵥ ofLp (ν₁ t)) ∧ ν₂' t = toLp 2 (A *ᵥ ofLp (ν₂ t)) := Iff.rfl

lemma isFramedCongruentOn_iff {I : Set ℝ} {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³} :
    IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂' ↔
      ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ b : ℝ³, ∀ t ∈ I,
        γ' t = toLp 2 (A *ᵥ ofLp (γ t)) + b ∧
          ν₁' t = toLp 2 (A *ᵥ ofLp (ν₁ t)) ∧ ν₂' t = toLp 2 (A *ᵥ ofLp (ν₂ t)) := Iff.rfl

namespace IsFramedCongruentOn
theorem refl (I : Set ℝ) (γ ν₁ ν₂ : ℝ → ℝ³) : IsFramedCongruentOn I γ ν₁ ν₂ γ ν₁ ν₂ :=
  ⟨1, Submonoid.one_mem _, 0, fun _ _ ↦ by simp⟩

theorem symm {I : Set ℝ} {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³}
    (h : IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂') :
    IsFramedCongruentOn I γ' ν₁' ν₂' γ ν₁ ν₂ := by
  rcases h with ⟨A, hA, b, hEq⟩
  let Ainv : Matrix.specialOrthogonalGroup (Fin 3) ℝ := (⟨A, hA⟩ : _)⁻¹
  have hAinv : (Ainv : Matrix (Fin 3) (Fin 3) ℝ) * A = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA.1
  refine ⟨Ainv, Ainv.property, -toLp 2 ((Ainv : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp b), fun t ht ↦ ?_⟩
  rcases hEq t ht with ⟨hg, h1, h2⟩
  have hm : ∀ v : ℝ³, toLp 2 ((Ainv : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      ofLp (toLp 2 (A *ᵥ ofLp v))) = v := fun v ↦ by
    rw [ofLp_toLp, Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec, toLp_ofLp]
  exact ⟨by rw [hg, ofLp_add, Matrix.mulVec_add, toLp_add, hm (γ t), add_neg_cancel_right],
    by rw [h1, hm], by rw [h2, hm]⟩

theorem trans {I : Set ℝ} {γ ν₁ ν₂ γ' ν₁' ν₂' γ'' ν₁'' ν₂'' : ℝ → ℝ³}
    (h₁ : IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂')
    (h₂ : IsFramedCongruentOn I γ' ν₁' ν₂' γ'' ν₁'' ν₂'') :
    IsFramedCongruentOn I γ ν₁ ν₂ γ'' ν₁'' ν₂'' := by
  rcases h₁ with ⟨A₁, hA₁, b₁, hEq₁⟩; rcases h₂ with ⟨A₂, hA₂, b₂, hEq₂⟩
  refine ⟨A₂ * A₁, Submonoid.mul_mem _ hA₂ hA₁, toLp 2 (A₂ *ᵥ ofLp b₁) + b₂, fun t ht ↦ ?_⟩
  rcases hEq₁ t ht with ⟨hg₁, h1₁, h2₁⟩; rcases hEq₂ t ht with ⟨hg₂, h1₂, h2₂⟩
  exact ⟨by rw [hg₂, hg₁, ofLp_add, Matrix.mulVec_add, toLp_add, ofLp_toLp, Matrix.mulVec_mulVec,
      add_assoc], by rw [h1₂, h1₁, ofLp_toLp, Matrix.mulVec_mulVec],
    by rw [h2₂, h2₁, ofLp_toLp, Matrix.mulVec_mulVec]⟩

theorem mono {I J : Set ℝ} {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³}
    (h : IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂') (hJI : J ⊆ I) :
    IsFramedCongruentOn J γ ν₁ ν₂ γ' ν₁' ν₂' := by
  rcases h with ⟨A, hA, b, hEq⟩; exact ⟨A, hA, b, fun t ht ↦ hEq t (hJI ht)⟩
end IsFramedCongruentOn
end FramedCurveDefs

/-! ### 2. Framed Curve Calculus, Frenet–Serret Equations, Swaps, and Congruence Invariance -/

section FramedCurveCalculus
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma eq_of_hasDerivWithinAt_framed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f₁ f₂ : E} {I : Set ℝ} {t : ℝ} (hu : UniqueDiffWithinAt ℝ I t)
    (h₁ : HasDerivWithinAt f f₁ I t) (h₂ : HasDerivWithinAt f f₂ I t) : f₁ = f₂ :=
  (h₁.derivWithin hu).symm.trans (h₂.derivWithin hu)

private lemma contDiffOn_cross3_framed {f g : ℝ → ℝ³} {I : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I) :
    ContDiffOn ℝ ∞ (fun t ↦ cross3 (f t) (g t)) I := by
  have hfi := contDiffOn_euclidean.mp hf; have hgi := contDiffOn_euclidean.mp hg
  refine contDiffOn_euclidean.mpr fun i ↦ ?_; fin_cases i
  · simpa [cross3_apply_zero] using ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
  · simpa [cross3_apply_one] using ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
  · simpa [cross3_apply_two] using ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))

private lemma hasDerivWithinAt_euclidean_apply {φ : ℝ → ℝ³} {φ' : ℝ³} {I : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ φ' I t) (j : Fin 3) :
    HasDerivWithinAt (fun s ↦ (φ s).ofLp j) (φ'.ofLp j) I t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean] at hφ
  have hj := hφ j
  rw [show PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j ∘L ContinuousLinearMap.toSpanSingleton ℝ φ' =
    ContinuousLinearMap.toSpanSingleton ℝ (φ'.ofLp j) from by ext; simp,
    ← hasDerivWithinAt_iff_hasFDerivWithinAt] at hj
  exact hj

private lemma hasDerivWithinAt_cross3_framed {f g : ℝ → ℝ³} {f' g' : ℝ³} {I : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' I t) (hg : HasDerivWithinAt g g' I t) :
    HasDerivWithinAt (fun s ↦ cross3 (f s) (g s)) (cross3 f' (g t) + cross3 (f t) g') I t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]; intro i
  rw [show PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (cross3 f' (g t) + cross3 (f t) g') =
    ContinuousLinearMap.toSpanSingleton ℝ ((cross3 f' (g t) + cross3 (f t) g').ofLp i) from by
      ext; simp, ← hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hfi := hasDerivWithinAt_euclidean_apply hf; have hgi := hasDerivWithinAt_euclidean_apply hg
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, cross3_apply_zero]
    exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_deriv (by ring)
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, cross3_apply_one]
    exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_deriv (by ring)
  · simp only [Fin.reduceFinMk, Fin.isValue, PiLp.add_apply, cross3_apply_two]
    exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_deriv (by ring)

private lemma inner_derivWithin_eq_zero_of_norm_one {f : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsNontrivialInterval I) (hf : ContDiffOn ℝ ∞ f I) (hnorm : ∀ s ∈ I, ‖f s‖ = 1)
    {t : ℝ} (ht : t ∈ I) : ⟪derivWithin f I t, f t⟫ = 0 := by
  have hfd := ((hf.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have h1 := eq_of_hasDerivWithinAt_framed (hI.uniqueDiffOn t ht) (hfd.inner ℝ hfd)
    ((hasDerivWithinAt_const t I (1 : ℝ)).congr
      (fun s hs ↦ by rw [real_inner_self_eq_norm_sq, hnorm s hs, one_pow])
      (by rw [real_inner_self_eq_norm_sq, hnorm t ht, one_pow]))
  linarith [real_inner_comm (derivWithin f I t) (f t)]

private lemma inner_derivWithin_skew {f g : ℝ → ℝ³} {I : Set ℝ}
    (hI : IsNontrivialInterval I) (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I)
    (horth : ∀ s ∈ I, ⟪f s, g s⟫ = 0) {t : ℝ} (ht : t ∈ I) :
    ⟪derivWithin f I t, g t⟫ = -⟪derivWithin g I t, f t⟫ := by
  have hfd := ((hf.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hgd := ((hg.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have h0 := eq_of_hasDerivWithinAt_framed (hI.uniqueDiffOn t ht) (hfd.inner ℝ hgd)
    ((hasDerivWithinAt_const t I (0 : ℝ)).congr horth (horth t ht))
  linarith [real_inner_comm (f t) (derivWithin g I t)]

private def matCLM (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ³ →L[ℝ] ℝ³ :=
  (A.toLpLin 2 2).toContinuousLinearMap

private lemma matCLM_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ³) :
    matCLM A v = toLp 2 (A *ᵥ ofLp v) := rfl

section FramedCalculus
variable {I : Set ℝ} {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
include hγ

/-- At every `t ∈ I`, `(ν₁ t, ν₂ t, framedMu ν₁ ν₂ t)` is a right-handed orthonormal frame. -/
theorem isRightHandedFrame3_framed {t : ℝ} (ht : t ∈ I) :
    IsRightHandedFrame3 (ν₁ t) (ν₂ t) (framedMu ν₁ ν₂ t) :=
  (isRightHandedFrame3_iff _ _ _).mpr
    ⟨hγ.norm_nu1 ht, hγ.norm_nu2 ht, hγ.inner_nu1_nu2 ht, framedMu_def ν₁ ν₂ t⟩

/-- The tangent frame vector `framedMu ν₁ ν₂` is `C^∞` on `I`. -/
theorem contDiffOn_framedMu : ContDiffOn ℝ ∞ (framedMu ν₁ ν₂) I := by
  rw [show framedMu ν₁ ν₂ = _ from funext (framedMu_def ν₁ ν₂)]
  exact contDiffOn_cross3_framed hγ.contDiffOn_nu1 hγ.contDiffOn_nu2

/-- The velocity of a framed curve equals `α(t) • μ(t)` (`HasDerivWithinAt` form). -/
theorem hasDerivWithinAt_eq_framedAlpha_smul_framedMu {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt γ (framedAlpha γ ν₁ ν₂ I t • framedMu ν₁ ν₂ t) I t := by
  have hgd := ((hγ.contDiffOn_base.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have h1 : ⟪ν₁ t, derivWithin γ I t⟫ = 0 := by
    rw [real_inner_comm]; exact hγ.inner_derivWithin_nu1 ht
  have h2 : ⟪ν₂ t, derivWithin γ I t⟫ = 0 := by
    rw [real_inner_comm]; exact hγ.inner_derivWithin_nu2 ht
  have h3 : ⟪framedMu ν₁ ν₂ t, derivWithin γ I t⟫ = framedAlpha γ ν₁ ν₂ I t := by
    rw [real_inner_comm, framedAlpha_def]
  have hexp := (isRightHandedFrame3_framed hγ ht).eq_inner_smul_add (derivWithin γ I t)
  rw [h1, h2, h3, zero_smul, zero_smul, zero_add, zero_add] at hexp
  exact hexp ▸ hgd

/-- The velocity of a framed curve equals `α(t) • μ(t)` (`derivWithin` form). -/
theorem derivWithin_eq_framedAlpha_smul_framedMu {t : ℝ} (ht : t ∈ I) :
    derivWithin γ I t = framedAlpha γ ν₁ ν₂ I t • framedMu ν₁ ν₂ t := by
  by_cases htu : UniqueDiffWithinAt ℝ I t
  · exact (hasDerivWithinAt_eq_framedAlpha_smul_framedMu hγ ht).derivWithin htu
  · simp [framedAlpha_def, derivWithin_zero_of_not_uniqueDiffWithinAt htu]

/-- A parameter `t ∈ I` is a singular point `γ'_I(t) = 0` iff `α(t) = 0`. -/
theorem derivWithin_eq_zero_iff_framedAlpha_eq_zero {t : ℝ} (ht : t ∈ I) :
    derivWithin γ I t = 0 ↔ framedAlpha γ ν₁ ν₂ I t = 0 := by
  rw [derivWithin_eq_framedAlpha_smul_framedMu hγ ht, smul_eq_zero]
  have hμ0 : framedMu ν₁ ν₂ t ≠ 0 := fun h0 ↦ by
    have hn := (isRightHandedFrame3_framed hγ ht).norm_b; rw [h0, norm_zero] at hn; norm_num at hn
  simp [hμ0]

section MatrixNormedSmooth
open scoped Matrix.Norms.Operator
/-- The row-frame matrix `framedRowMatrix ν₁ ν₂` is `C^∞` on `I`. -/
theorem contDiffOn_framedRowMatrix : ContDiffOn ℝ ∞ (framedRowMatrix ν₁ ν₂) I := by
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    { (Matrix.ofLinearEquiv ℝ).toLinearMap with cont := by exact continuous_id }
  exact L.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ by
    fin_cases i
    · exact (contDiffOn_euclidean.mp hγ.contDiffOn_nu1) j
    · exact (contDiffOn_euclidean.mp hγ.contDiffOn_nu2) j
    · exact (contDiffOn_euclidean.mp (contDiffOn_framedMu hγ)) j)
end MatrixNormedSmooth

section NontrivialIntervalCalculus
variable (hI : IsNontrivialInterval I)
include hI
/-- The curvature `framedEll ν₁ ν₂ I` is `C^∞` on `I`. -/
theorem contDiffOn_framedEll : ContDiffOn ℝ ∞ (framedEll ν₁ ν₂ I) I := by
  rw [show framedEll ν₁ ν₂ I = _ from funext (framedEll_def ν₁ ν₂ I)]
  exact (hγ.contDiffOn_nu1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).inner ℝ
    hγ.contDiffOn_nu2

/-- The curvature `framedM ν₁ ν₂ I` is `C^∞` on `I`. -/
theorem contDiffOn_framedM : ContDiffOn ℝ ∞ (framedM ν₁ ν₂ I) I := by
  rw [show framedM ν₁ ν₂ I = _ from funext (framedM_def ν₁ ν₂ I)]
  exact (hγ.contDiffOn_nu1.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).inner ℝ
    (contDiffOn_framedMu hγ)

/-- The curvature `framedN ν₁ ν₂ I` is `C^∞` on `I`. -/
theorem contDiffOn_framedN : ContDiffOn ℝ ∞ (framedN ν₁ ν₂ I) I := by
  rw [show framedN ν₁ ν₂ I = _ from funext (framedN_def ν₁ ν₂ I)]
  exact (hγ.contDiffOn_nu2.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).inner ℝ
    (contDiffOn_framedMu hγ)

/-- The speed curvature `framedAlpha γ ν₁ ν₂ I` is `C^∞` on `I`. -/
theorem contDiffOn_framedAlpha : ContDiffOn ℝ ∞ (framedAlpha γ ν₁ ν₂ I) I := by
  rw [show framedAlpha γ ν₁ ν₂ I = _ from funext (framedAlpha_def γ ν₁ ν₂ I)]
  exact (hγ.contDiffOn_base.derivWithin (m := ∞) hI.uniqueDiffOn (by simp)).inner ℝ
    (contDiffOn_framedMu hγ)

/-- First framed Frenet equation (`HasDerivWithinAt` form): `(ν₁)'_I = ℓ ν₂ + m μ`. -/
theorem hasDerivWithinAt_framedNu1 {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt ν₁
      (framedEll ν₁ ν₂ I t • ν₂ t + framedM ν₁ ν₂ I t • framedMu ν₁ ν₂ t) I t := by
  have hd := ((hγ.contDiffOn_nu1.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have h1 : ⟪ν₁ t, derivWithin ν₁ I t⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_derivWithin_eq_zero_of_norm_one hI hγ.contDiffOn_nu1 (fun s hs ↦ hγ.norm_nu1 hs) ht
  have h2 : ⟪ν₂ t, derivWithin ν₁ I t⟫ = framedEll ν₁ ν₂ I t := by
    rw [real_inner_comm, framedEll_def]
  have h3 : ⟪framedMu ν₁ ν₂ t, derivWithin ν₁ I t⟫ = framedM ν₁ ν₂ I t := by
    rw [real_inner_comm, framedM_def]
  have hexp := (isRightHandedFrame3_framed hγ ht).eq_inner_smul_add (derivWithin ν₁ I t)
  rw [h1, h2, h3, zero_smul, zero_add] at hexp; exact hexp ▸ hd

/-- First framed Frenet equation (`derivWithin` form): `(ν₁)'_I = ℓ ν₂ + m μ`. -/
theorem derivWithin_framedNu1 {t : ℝ} (ht : t ∈ I) :
    derivWithin ν₁ I t = framedEll ν₁ ν₂ I t • ν₂ t + framedM ν₁ ν₂ I t • framedMu ν₁ ν₂ t :=
  (hasDerivWithinAt_framedNu1 hγ hI ht).derivWithin (hI.uniqueDiffOn t ht)

/-- Second framed Frenet equation (`HasDerivWithinAt` form): `(ν₂)'_I = -ℓ ν₁ + n μ`. -/
theorem hasDerivWithinAt_framedNu2 {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt ν₂
      ((-framedEll ν₁ ν₂ I t) • ν₁ t + framedN ν₁ ν₂ I t • framedMu ν₁ ν₂ t) I t := by
  have hd := ((hγ.contDiffOn_nu2.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have h1 : ⟪ν₁ t, derivWithin ν₂ I t⟫ = -framedEll ν₁ ν₂ I t := by
    rw [real_inner_comm, framedEll_def]; exact inner_derivWithin_skew hI hγ.contDiffOn_nu2
      hγ.contDiffOn_nu1 (fun s hs ↦ by rw [real_inner_comm]; exact hγ.inner_nu1_nu2 hs) ht
  have h2 : ⟪ν₂ t, derivWithin ν₂ I t⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_derivWithin_eq_zero_of_norm_one hI hγ.contDiffOn_nu2 (fun s hs ↦ hγ.norm_nu2 hs) ht
  have h3 : ⟪framedMu ν₁ ν₂ t, derivWithin ν₂ I t⟫ = framedN ν₁ ν₂ I t := by
    rw [real_inner_comm, framedN_def]
  have hexp := (isRightHandedFrame3_framed hγ ht).eq_inner_smul_add (derivWithin ν₂ I t)
  rw [h1, h2, h3, zero_smul, add_zero] at hexp; exact hexp ▸ hd

/-- Second framed Frenet equation (`derivWithin` form): `(ν₂)'_I = -ℓ ν₁ + n μ`. -/
theorem derivWithin_framedNu2 {t : ℝ} (ht : t ∈ I) :
    derivWithin ν₂ I t = (-framedEll ν₁ ν₂ I t) • ν₁ t + framedN ν₁ ν₂ I t • framedMu ν₁ ν₂ t :=
  (hasDerivWithinAt_framedNu2 hγ hI ht).derivWithin (hI.uniqueDiffOn t ht)

/-- Third framed Frenet equation (`HasDerivWithinAt` form): `μ'_I = -m ν₁ - n ν₂`. -/
theorem hasDerivWithinAt_framedMu {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (framedMu ν₁ ν₂)
      ((-framedM ν₁ ν₂ I t) • ν₁ t + (-framedN ν₁ ν₂ I t) • ν₂ t) I t := by
  have hf := isRightHandedFrame3_framed hγ ht
  have hraw := hasDerivWithinAt_cross3_framed (hasDerivWithinAt_framedNu1 hγ hI ht)
    (hasDerivWithinAt_framedNu2 hγ hI ht)
  change HasDerivWithinAt (framedMu ν₁ ν₂) _ I t at hraw
  refine hraw.congr_deriv ?_
  rw [cross3_add_left, cross3_smul_left, cross3_smul_left, cross3_self, smul_zero, zero_add,
    cross3_add_right, cross3_smul_right, cross3_smul_right, cross3_self, smul_zero, zero_add,
    hf.cross3_b_n, hf.cross3_t_b, smul_neg, smul_neg, ← neg_smul, ← neg_smul, add_comm]

/-- Third framed Frenet equation (`derivWithin` form): `μ'_I = -m ν₁ - n ν₂`. -/
theorem derivWithin_framedMu {t : ℝ} (ht : t ∈ I) :
    derivWithin (framedMu ν₁ ν₂) I t =
      (-framedM ν₁ ν₂ I t) • ν₁ t + (-framedN ν₁ ν₂ I t) • ν₂ t :=
  (hasDerivWithinAt_framedMu hγ hI ht).derivWithin (hI.uniqueDiffOn t ht)

/-- **Framed Frenet–Serret equations on an interval**. -/
theorem framed_frenet_equations {t : ℝ} (ht : t ∈ I) :
    derivWithin ν₁ I t = framedEll ν₁ ν₂ I t • ν₂ t + framedM ν₁ ν₂ I t • framedMu ν₁ ν₂ t ∧
      derivWithin ν₂ I t =
        (-framedEll ν₁ ν₂ I t) • ν₁ t + framedN ν₁ ν₂ I t • framedMu ν₁ ν₂ t ∧
      derivWithin (framedMu ν₁ ν₂) I t =
        (-framedM ν₁ ν₂ I t) • ν₁ t + (-framedN ν₁ ν₂ I t) • ν₂ t :=
  ⟨derivWithin_framedNu1 hγ hI ht, derivWithin_framedNu2 hγ hI ht, derivWithin_framedMu hγ hI ht⟩

/-- Vector-row matrix form of the framed Frenet–Serret equations. -/
theorem framed_frenet_matrix_form {t : ℝ} (ht : t ∈ I) (i : Fin 3) :
    ![derivWithin ν₁ I t, derivWithin ν₂ I t, derivWithin (framedMu ν₁ ν₂) I t] i =
      ∑ j : Fin 3,
        framedSkewMatrix (framedEll ν₁ ν₂ I t) (framedM ν₁ ν₂ I t) (framedN ν₁ ν₂ I t) i j •
          ![ν₁ t, ν₂ t, framedMu ν₁ ν₂ t] j := by
  fin_cases i
  · simpa [framedSkewMatrix_action_zero] using derivWithin_framedNu1 hγ hI ht
  · simpa [framedSkewMatrix_action_one] using derivWithin_framedNu2 hγ hI ht
  · simpa [framedSkewMatrix_action_two] using derivWithin_framedMu hγ hI ht

private lemma framedRowMatrix_mul_eq {t : ℝ} (ht : t ∈ I) (i j : Fin 3) :
    (framedSkewMatrix (framedEll ν₁ ν₂ I t) (framedM ν₁ ν₂ I t) (framedN ν₁ ν₂ I t) *
      framedRowMatrix ν₁ ν₂ t) i j =
      (![derivWithin ν₁ I t, derivWithin ν₂ I t, derivWithin (framedMu ν₁ ν₂) I t] i).ofLp j := by
  rw [framed_frenet_matrix_form hγ hI ht i, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- Entrywise `HasDerivWithinAt` form of the matrix ODE `E'_I = K E`. -/
theorem hasDerivWithinAt_framedRowMatrix_apply {t : ℝ} (ht : t ∈ I) (i j : Fin 3) :
    HasDerivWithinAt (fun s ↦ framedRowMatrix ν₁ ν₂ s i j)
      ((framedSkewMatrix (framedEll ν₁ ν₂ I t) (framedM ν₁ ν₂ I t) (framedN ν₁ ν₂ I t) *
        framedRowMatrix ν₁ ν₂ t) i j) I t := by
  rw [framedRowMatrix_mul_eq hγ hI ht i j]
  fin_cases i
  · exact hasDerivWithinAt_euclidean_apply
      (((hγ.contDiffOn_nu1.differentiableOn (by simp)) t ht).hasDerivWithinAt) j
  · exact hasDerivWithinAt_euclidean_apply
      (((hγ.contDiffOn_nu2.differentiableOn (by simp)) t ht).hasDerivWithinAt) j
  · exact hasDerivWithinAt_euclidean_apply
      ((((contDiffOn_framedMu hγ).differentiableOn (by simp)) t ht).hasDerivWithinAt) j

/-- Entrywise `derivWithin` form of the matrix ODE `E'_I = K E`. -/
theorem derivWithin_framedRowMatrix_apply {t : ℝ} (ht : t ∈ I) (i j : Fin 3) :
    derivWithin (fun s ↦ framedRowMatrix ν₁ ν₂ s i j) I t =
      (framedSkewMatrix (framedEll ν₁ ν₂ I t) (framedM ν₁ ν₂ I t) (framedN ν₁ ν₂ I t) *
        framedRowMatrix ν₁ ν₂ t) i j :=
  (hasDerivWithinAt_framedRowMatrix_apply hγ hI ht i j).derivWithin (hI.uniqueDiffOn t ht)

/-- Matrix ODE (`HasDerivWithinAt` form) `E'_I(t) = K(ℓ(t), m(t), n(t)) E(t)`. -/
theorem hasDerivWithinAt_framedRowMatrix {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (framedRowMatrix ν₁ ν₂)
      (framedSkewMatrix (framedEll ν₁ ν₂ I t) (framedM ν₁ ν₂ I t) (framedN ν₁ ν₂ I t) *
        framedRowMatrix ν₁ ν₂ t) I t :=
  hasDerivWithinAt_pi.mpr fun i ↦ hasDerivWithinAt_pi.mpr fun j ↦
    hasDerivWithinAt_framedRowMatrix_apply hγ hI ht i j

/-- Matrix ODE (`derivWithin` form) `E'_I(t) = K(ℓ(t), m(t), n(t)) E(t)`. -/
theorem derivWithin_framedRowMatrix {t : ℝ} (ht : t ∈ I) :
    derivWithin (framedRowMatrix ν₁ ν₂) I t =
      framedSkewMatrix (framedEll ν₁ ν₂ I t) (framedM ν₁ ν₂ I t) (framedN ν₁ ν₂ I t) *
        framedRowMatrix ν₁ ν₂ t := by
  have hd : ∀ i : Fin 3, DifferentiableWithinAt ℝ
      (fun s (j : Fin 3) ↦ framedRowMatrix ν₁ ν₂ s i j) I t := fun i ↦
    differentiableWithinAt_pi.mpr fun j ↦
      (hasDerivWithinAt_framedRowMatrix_apply hγ hI ht i j).differentiableWithinAt
  change derivWithin (fun s (i j : Fin 3) ↦ framedRowMatrix ν₁ ν₂ s i j) I t = _
  rw [derivWithin_pi hd]; ext i j
  rw [derivWithin_pi fun k ↦
    (hasDerivWithinAt_framedRowMatrix_apply hγ hI ht i k).differentiableWithinAt]
  exact derivWithin_framedRowMatrix_apply hγ hI ht i j
end NontrivialIntervalCalculus

/-- Swapping `(ν₁, ν₂)` preserves the framed-curve property. -/
theorem isFramedCurveOn_swap : IsFramedCurveOn I γ ν₂ ν₁ :=
  ⟨hγ.1, hγ.2.2.1, hγ.2.1, fun t ht ↦ ⟨hγ.norm_nu2 ht, hγ.norm_nu1 ht,
    by rw [real_inner_comm, hγ.inner_nu1_nu2 ht]⟩,
    fun t ht ↦ ⟨hγ.inner_derivWithin_nu2 ht, hγ.inner_derivWithin_nu1 ht⟩⟩

theorem framedEll_swap (hI : IsNontrivialInterval I) {t : ℝ} (ht : t ∈ I) :
    framedEll ν₂ ν₁ I t = -framedEll ν₁ ν₂ I t := by
  rw [framedEll_def, framedEll_def]
  exact inner_derivWithin_skew hI hγ.contDiffOn_nu2 hγ.contDiffOn_nu1
    (fun s hs ↦ by rw [real_inner_comm]; exact hγ.inner_nu1_nu2 hs) ht

/-- Negating `ν₁` preserves the framed-curve property. -/
theorem isFramedCurveOn_neg_nu1 : IsFramedCurveOn I γ (-ν₁) ν₂ :=
  ⟨hγ.1, hγ.2.1.neg, hγ.2.2.1,
    fun t ht ↦ ⟨by simp [hγ.norm_nu1 ht], hγ.norm_nu2 ht, by simp [hγ.inner_nu1_nu2 ht]⟩,
    fun t ht ↦ ⟨by simp [hγ.inner_derivWithin_nu1 ht], hγ.inner_derivWithin_nu2 ht⟩⟩

/-- Negating `ν₂` preserves the framed-curve property. -/
theorem isFramedCurveOn_neg_nu2 : IsFramedCurveOn I γ ν₁ (-ν₂) :=
  ⟨hγ.1, hγ.2.1, hγ.2.2.1.neg,
    fun t ht ↦ ⟨hγ.norm_nu1 ht, by simp [hγ.norm_nu2 ht], by simp [hγ.inner_nu1_nu2 ht]⟩,
    fun t ht ↦ ⟨hγ.inner_derivWithin_nu1 ht, by simp [hγ.inner_derivWithin_nu2 ht]⟩⟩

/-- Negating both `ν₁` and `ν₂` preserves the framed-curve property. -/
theorem isFramedCurveOn_neg_nu1_neg_nu2 : IsFramedCurveOn I γ (-ν₁) (-ν₂) :=
  isFramedCurveOn_neg_nu2 (isFramedCurveOn_neg_nu1 hγ)
end FramedCalculus

/-! #### Frame Swap and Sign-Flip Curvature Transformations -/

section SwapAndSigns
variable (γ ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ)
theorem framedMu_swap : framedMu ν₂ ν₁ t = -framedMu ν₁ ν₂ t := by
  rw [framedMu_def, framedMu_def, cross3_anticomm]

theorem framedM_swap : framedM ν₂ ν₁ I t = -framedN ν₁ ν₂ I t := by
  rw [framedM_def, framedN_def, framedMu_swap, inner_neg_right]

theorem framedN_swap : framedN ν₂ ν₁ I t = -framedM ν₁ ν₂ I t := by
  rw [framedN_def, framedM_def, framedMu_swap, inner_neg_right]

theorem framedAlpha_swap : framedAlpha γ ν₂ ν₁ I t = -framedAlpha γ ν₁ ν₂ I t := by
  rw [framedAlpha_def, framedAlpha_def, framedMu_swap, inner_neg_right]

theorem framedMu_neg_nu1 : framedMu (-ν₁) ν₂ t = -framedMu ν₁ ν₂ t := by
  rw [framedMu_def, Pi.neg_apply, cross3_neg_left, framedMu_def]

theorem framedEll_neg_nu1 : framedEll (-ν₁) ν₂ I t = -framedEll ν₁ ν₂ I t := by
  rw [framedEll_def, framedEll_def, derivWithin.neg, inner_neg_left]

theorem framedM_neg_nu1 : framedM (-ν₁) ν₂ I t = framedM ν₁ ν₂ I t := by
  rw [framedM_def, framedM_def, derivWithin.neg, framedMu_neg_nu1, inner_neg_left, inner_neg_right,
    neg_neg]

theorem framedN_neg_nu1 : framedN (-ν₁) ν₂ I t = -framedN ν₁ ν₂ I t := by
  rw [framedN_def, framedN_def, framedMu_neg_nu1, inner_neg_right]

theorem framedAlpha_neg_nu1 : framedAlpha γ (-ν₁) ν₂ I t = -framedAlpha γ ν₁ ν₂ I t := by
  rw [framedAlpha_def, framedAlpha_def, framedMu_neg_nu1, inner_neg_right]

theorem framedMu_neg_nu2 : framedMu ν₁ (-ν₂) t = -framedMu ν₁ ν₂ t := by
  rw [framedMu_def, Pi.neg_apply, cross3_neg_right, framedMu_def]

theorem framedEll_neg_nu2 : framedEll ν₁ (-ν₂) I t = -framedEll ν₁ ν₂ I t := by
  rw [framedEll_def, framedEll_def, Pi.neg_apply, inner_neg_right]

theorem framedM_neg_nu2 : framedM ν₁ (-ν₂) I t = -framedM ν₁ ν₂ I t := by
  rw [framedM_def, framedM_def, framedMu_neg_nu2, inner_neg_right]

theorem framedN_neg_nu2 : framedN ν₁ (-ν₂) I t = framedN ν₁ ν₂ I t := by
  rw [framedN_def, framedN_def, derivWithin.neg, framedMu_neg_nu2, inner_neg_left, inner_neg_right,
    neg_neg]

theorem framedAlpha_neg_nu2 : framedAlpha γ ν₁ (-ν₂) I t = -framedAlpha γ ν₁ ν₂ I t := by
  rw [framedAlpha_def, framedAlpha_def, framedMu_neg_nu2, inner_neg_right]

theorem framedMu_neg_nu1_neg_nu2 : framedMu (-ν₁) (-ν₂) t = framedMu ν₁ ν₂ t := by
  rw [framedMu_neg_nu1, framedMu_neg_nu2, neg_neg]

theorem framedEll_neg_nu1_neg_nu2 : framedEll (-ν₁) (-ν₂) I t = framedEll ν₁ ν₂ I t := by
  rw [framedEll_neg_nu1, framedEll_neg_nu2, neg_neg]

theorem framedM_neg_nu1_neg_nu2 : framedM (-ν₁) (-ν₂) I t = -framedM ν₁ ν₂ I t := by
  rw [framedM_neg_nu1, framedM_neg_nu2]

theorem framedN_neg_nu1_neg_nu2 : framedN (-ν₁) (-ν₂) I t = -framedN ν₁ ν₂ I t := by
  rw [framedN_neg_nu1, framedN_neg_nu2]

theorem framedAlpha_neg_nu1_neg_nu2 :
    framedAlpha γ (-ν₁) (-ν₂) I t = framedAlpha γ ν₁ ν₂ I t := by
  rw [framedAlpha_neg_nu1, framedAlpha_neg_nu2, neg_neg]
end SwapAndSigns

/-! #### Orthogonal and Special Orthogonal Transformations -/

private lemma inner_mulVec_of_mem_orthogonalGroup {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u v : ℝ³) :
    ⟪toLp 2 (A *ᵥ ofLp u), toLp 2 (A *ᵥ ofLp v)⟫ = ⟪u, v⟫ := by
  rw [inner_eq_dot_framed, inner_eq_dot_framed, ofLp_toLp, ofLp_toLp,
    ← Matrix.vecMul_transpose A (ofLp u), Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA, Matrix.vecMul_one]

private lemma norm_mulVec_of_mem_orthogonalGroup {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u : ℝ³) :
    ‖toLp 2 (A *ᵥ ofLp u)‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_mulVec_of_mem_orthogonalGroup hA]

private lemma cross3_mulVec_of_mem_orthogonalGroup {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u v : ℝ³) :
    cross3 (toLp 2 (A *ᵥ ofLp u)) (toLp 2 (A *ᵥ ofLp v)) =
      A.det • toLp 2 (A *ᵥ ofLp (cross3 u v)) := by
  refine ext_inner_right ℝ fun z ↦ ?_
  let w : ℝ³ := toLp 2 (Aᵀ *ᵥ ofLp z)
  have hw : toLp 2 (A *ᵥ ofLp w) = z := by
    simp [w, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hA]
  have hmat : Matrix.of ![A *ᵥ ofLp w, A *ᵥ ofLp u, A *ᵥ ofLp v] =
      Matrix.of ![ofLp w, ofLp u, ofLp v] * Aᵀ := by
    ext i j; fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  calc ⟪cross3 (toLp 2 (A *ᵥ ofLp u)) (toLp 2 (A *ᵥ ofLp v)), z⟫
      = ⟪toLp 2 (A *ᵥ ofLp w), cross3 (toLp 2 (A *ᵥ ofLp u)) (toLp 2 (A *ᵥ ofLp v))⟫ := by
        rw [hw, real_inner_comm]
    _ = Matrix.det (Matrix.of ![A *ᵥ ofLp w, A *ᵥ ofLp u, A *ᵥ ofLp v]) := by
        rw [inner_eq_dot_framed, ofLp_cross3, ofLp_toLp, ofLp_toLp, ofLp_toLp,
          show (A *ᵥ ofLp w) ⬝ᵥ ((A *ᵥ ofLp u) ⨯₃ (A *ᵥ ofLp v)) =
            Matrix.det ![A *ᵥ ofLp w, A *ᵥ ofLp u, A *ᵥ ofLp v] from
              triple_product_eq_det _ _ _]; rfl
    _ = A.det * Matrix.det (Matrix.of ![ofLp w, ofLp u, ofLp v]) := by
        rw [hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]
    _ = A.det * ⟪w, cross3 u v⟫ := by
        rw [show Matrix.det (Matrix.of ![ofLp w, ofLp u, ofLp v]) =
            Matrix.det ![ofLp w, ofLp u, ofLp v] from rfl,
          ← triple_product_eq_det, ← ofLp_cross3, ← inner_eq_dot_framed]
    _ = A.det * ⟪toLp 2 (A *ᵥ ofLp w), toLp 2 (A *ᵥ ofLp (cross3 u v))⟫ := by
        rw [inner_mulVec_of_mem_orthogonalGroup hA]
    _ = ⟪A.det • toLp 2 (A *ᵥ ofLp (cross3 u v)), z⟫ := by
        rw [hw, real_inner_smul_left, real_inner_comm]

private lemma derivWithin_matCLM_eq {I : Set ℝ} {f : ℝ → ℝ³} {t : ℝ}
    (hf : DifferentiableWithinAt ℝ f I t) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    derivWithin (fun s ↦ toLp 2 (A *ᵥ ofLp (f s))) I t =
      toLp 2 (A *ᵥ ofLp (derivWithin f I t)) := by
  by_cases htu : UniqueDiffWithinAt ℝ I t
  · exact ((matCLM A).hasFDerivAt.comp_hasDerivWithinAt t hf.hasDerivWithinAt).derivWithin htu
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt htu]

/-- Transformation of a framed curve and its curvatures under `A ∈ O(3)` and `b ∈ ℝ³`:
`IsFramedCurveOn` is preserved, `ℓ` is invariant, and `(μ, m, n, α)` scale by `det A`. -/
theorem framedCurve_orthogonal_transform {I : Set ℝ} {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³}
    (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (b : ℝ³)
    (hEq : ∀ t ∈ I, γ' t = toLp 2 (A *ᵥ ofLp (γ t)) + b ∧
      ν₁' t = toLp 2 (A *ᵥ ofLp (ν₁ t)) ∧ ν₂' t = toLp 2 (A *ᵥ ofLp (ν₂ t))) :
    IsFramedCurveOn I γ' ν₁' ν₂' ∧
      (∀ t ∈ I, framedMu ν₁' ν₂' t = A.det • toLp 2 (A *ᵥ ofLp (framedMu ν₁ ν₂ t))) ∧
      (∀ t ∈ I, framedEll ν₁' ν₂' I t = framedEll ν₁ ν₂ I t) ∧
      (∀ t ∈ I, framedM ν₁' ν₂' I t = A.det * framedM ν₁ ν₂ I t) ∧
      (∀ t ∈ I, framedN ν₁' ν₂' I t = A.det * framedN ν₁ ν₂ I t) ∧
      (∀ t ∈ I, framedAlpha γ' ν₁' ν₂' I t = A.det * framedAlpha γ ν₁ ν₂ I t) := by
  have hdγ : ∀ t ∈ I, derivWithin γ' I t = toLp 2 (A *ᵥ ofLp (derivWithin γ I t)) := fun t ht ↦ by
    rw [derivWithin_congr (fun s hs ↦ (hEq s hs).1) (hEq t ht).1]
    by_cases htu : UniqueDiffWithinAt ℝ I t
    · exact (((matCLM A).hasFDerivAt.comp_hasDerivWithinAt t
        ((hγ.contDiffOn_base.differentiableOn (by simp) t ht).hasDerivWithinAt)).add_const
          b).derivWithin htu
    · simp [derivWithin_zero_of_not_uniqueDiffWithinAt htu]
  have hd1 : ∀ t ∈ I, derivWithin ν₁' I t = toLp 2 (A *ᵥ ofLp (derivWithin ν₁ I t)) :=
    fun t ht ↦ by
      rw [derivWithin_congr (fun s hs ↦ (hEq s hs).2.1) (hEq t ht).2.1]
      exact derivWithin_matCLM_eq (hγ.contDiffOn_nu1.differentiableOn (by simp) t ht) A
  have hd2 : ∀ t ∈ I, derivWithin ν₂' I t = toLp 2 (A *ᵥ ofLp (derivWithin ν₂ I t)) :=
    fun t ht ↦ by
      rw [derivWithin_congr (fun s hs ↦ (hEq s hs).2.2) (hEq t ht).2.2]
      exact derivWithin_matCLM_eq (hγ.contDiffOn_nu2.differentiableOn (by simp) t ht) A
  have hfc' : IsFramedCurveOn I γ' ν₁' ν₂' :=
    ⟨(((matCLM A).contDiff.comp_contDiffOn hγ.contDiffOn_base).add
        contDiffOn_const).congr fun t ht ↦ (hEq t ht).1,
      ((matCLM A).contDiff.comp_contDiffOn hγ.contDiffOn_nu1).congr fun t ht ↦ (hEq t ht).2.1,
      ((matCLM A).contDiff.comp_contDiffOn hγ.contDiffOn_nu2).congr fun t ht ↦ (hEq t ht).2.2,
      fun t ht ↦ by rw [(hEq t ht).2.1, (hEq t ht).2.2, norm_mulVec_of_mem_orthogonalGroup hA,
        norm_mulVec_of_mem_orthogonalGroup hA, inner_mulVec_of_mem_orthogonalGroup hA]
                    exact ⟨hγ.norm_nu1 ht, hγ.norm_nu2 ht, hγ.inner_nu1_nu2 ht⟩,
      fun t ht ↦ by rw [hdγ t ht, (hEq t ht).2.1, (hEq t ht).2.2,
        inner_mulVec_of_mem_orthogonalGroup hA, inner_mulVec_of_mem_orthogonalGroup hA]
                    exact ⟨hγ.inner_derivWithin_nu1 ht, hγ.inner_derivWithin_nu2 ht⟩⟩
  have hμ' : ∀ t ∈ I, framedMu ν₁' ν₂' t = A.det • toLp 2 (A *ᵥ ofLp (framedMu ν₁ ν₂ t)) :=
    fun t ht ↦ by rw [framedMu_def, (hEq t ht).2.1, (hEq t ht).2.2,
      cross3_mulVec_of_mem_orthogonalGroup hA, framedMu_def]
  refine ⟨hfc', hμ',
    fun t ht ↦ by rw [framedEll_def, hd1 t ht, (hEq t ht).2.2,
      inner_mulVec_of_mem_orthogonalGroup hA, framedEll_def],
    fun t ht ↦ by rw [framedM_def, hd1 t ht, hμ' t ht, real_inner_smul_right,
      inner_mulVec_of_mem_orthogonalGroup hA, framedM_def],
    fun t ht ↦ by rw [framedN_def, hd2 t ht, hμ' t ht, real_inner_smul_right,
      inner_mulVec_of_mem_orthogonalGroup hA, framedN_def],
    fun t ht ↦ by rw [framedAlpha_def, hdγ t ht, hμ' t ht, real_inner_smul_right,
      inner_mulVec_of_mem_orthogonalGroup hA, framedAlpha_def]⟩

/-- Congruence preserves the framed-curve property. -/
theorem isFramedCurveOn_of_isFramedCongruentOn {I : Set ℝ} {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³}
    (hγ : IsFramedCurveOn I γ ν₁ ν₂) (hc : IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂') :
    IsFramedCurveOn I γ' ν₁' ν₂' := by
  rcases hc with ⟨A, hA, b, hEq⟩; exact (framedCurve_orthogonal_transform hγ hA.1 b hEq).1

namespace IsFramedCongruentOn
variable {I : Set ℝ} {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³}
theorem framedMu_eq_mulVec (hc : IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂') :
    ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ b : ℝ³,
      (∀ t ∈ I, γ' t = toLp 2 (A *ᵥ ofLp (γ t)) + b ∧
        ν₁' t = toLp 2 (A *ᵥ ofLp (ν₁ t)) ∧ ν₂' t = toLp 2 (A *ᵥ ofLp (ν₂ t))) ∧
      ∀ t ∈ I, framedMu ν₁' ν₂' t = toLp 2 (A *ᵥ ofLp (framedMu ν₁ ν₂ t)) := by
  rcases hc with ⟨A, hA, b, hEq⟩
  refine ⟨A, hA, b, hEq, fun t ht ↦ by rw [framedMu_def, (hEq t ht).2.1, (hEq t ht).2.2,
    cross3_mulVec_of_mem_orthogonalGroup hA.1, (Matrix.mem_specialOrthogonalGroup_iff.mp hA).2,
    one_smul, framedMu_def]⟩

theorem framedEll_eq (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hc : IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂') {t : ℝ} (ht : t ∈ I) :
    framedEll ν₁' ν₂' I t = framedEll ν₁ ν₂ I t := by
  rcases hc with ⟨A, hA, b, hEq⟩; exact (framedCurve_orthogonal_transform hγ hA.1 b hEq).2.2.1 t ht

theorem framedM_eq (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hc : IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂') {t : ℝ} (ht : t ∈ I) :
    framedM ν₁' ν₂' I t = framedM ν₁ ν₂ I t := by
  rcases hc with ⟨A, hA, b, hEq⟩
  simpa [(Matrix.mem_specialOrthogonalGroup_iff.mp hA).2] using
    (framedCurve_orthogonal_transform hγ hA.1 b hEq).2.2.2.1 t ht

theorem framedN_eq (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hc : IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂') {t : ℝ} (ht : t ∈ I) :
    framedN ν₁' ν₂' I t = framedN ν₁ ν₂ I t := by
  rcases hc with ⟨A, hA, b, hEq⟩
  simpa [(Matrix.mem_specialOrthogonalGroup_iff.mp hA).2] using
    (framedCurve_orthogonal_transform hγ hA.1 b hEq).2.2.2.2.1 t ht

theorem framedAlpha_eq (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hc : IsFramedCongruentOn I γ ν₁ ν₂ γ' ν₁' ν₂') {t : ℝ} (ht : t ∈ I) :
    framedAlpha γ' ν₁' ν₂' I t = framedAlpha γ ν₁ ν₂ I t := by
  rcases hc with ⟨A, hA, b, hEq⟩
  simpa [(Matrix.mem_specialOrthogonalGroup_iff.mp hA).2] using
    (framedCurve_orthogonal_transform hγ hA.1 b hEq).2.2.2.2.2 t ht
end IsFramedCongruentOn

/-- Under `A ∈ O(3)` with `det A = -1`, `μ` negates and `(ℓ, m, n, α)` becomes `(ℓ, -m, -n, -α)`. -/
theorem framedCurvature_of_det_eq_neg_one {I : Set ℝ} {γ ν₁ ν₂ γ' ν₁' ν₂' : ℝ → ℝ³}
    (hγ : IsFramedCurveOn I γ ν₁ ν₂) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hdet : A.det = -1) (b : ℝ³)
    (hEq : ∀ t ∈ I, γ' t = toLp 2 (A *ᵥ ofLp (γ t)) + b ∧
      ν₁' t = toLp 2 (A *ᵥ ofLp (ν₁ t)) ∧ ν₂' t = toLp 2 (A *ᵥ ofLp (ν₂ t))) :
    IsFramedCurveOn I γ' ν₁' ν₂' ∧
      (∀ t ∈ I, framedMu ν₁' ν₂' t = -toLp 2 (A *ᵥ ofLp (framedMu ν₁ ν₂ t))) ∧
      (∀ t ∈ I, framedEll ν₁' ν₂' I t = framedEll ν₁ ν₂ I t) ∧
      (∀ t ∈ I, framedM ν₁' ν₂' I t = -framedM ν₁ ν₂ I t) ∧
      (∀ t ∈ I, framedN ν₁' ν₂' I t = -framedN ν₁ ν₂ I t) ∧
      (∀ t ∈ I, framedAlpha γ' ν₁' ν₂' I t = -framedAlpha γ ν₁ ν₂ I t) := by
  have h := framedCurve_orthogonal_transform hγ hA b hEq; simpa [hdet] using h

/-- Row-frame transformation under `A ∈ SO(3)`: `E'(t) = E(t) Aᵀ`. -/
theorem framedRowMatrix_transform {ν₁ ν₂ ν₁' ν₂' : ℝ → ℝ³} {t : ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h1 : ν₁' t = toLp 2 (A *ᵥ ofLp (ν₁ t))) (h2 : ν₂' t = toLp 2 (A *ᵥ ofLp (ν₂ t))) :
    framedRowMatrix ν₁' ν₂' t = framedRowMatrix ν₁ ν₂ t * Aᵀ := by
  have hμ : framedMu ν₁' ν₂' t = toLp 2 (A *ᵥ ofLp (framedMu ν₁ ν₂ t)) := by
    rw [framedMu_def, h1, h2, cross3_mulVec_of_mem_orthogonalGroup hA.1,
      (Matrix.mem_specialOrthogonalGroup_iff.mp hA).2, one_smul, framedMu_def]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [h1, h2, hμ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

end FramedCurveCalculus

/-! ### 3. Adapted Frames and Bishop-Type Rotations -/

section AdaptedFrames
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- First rotated normal vector `cos (θ t) • ν₁ t - sin (θ t) • ν₂ t`. -/
def rotatedNu1 (θ : ℝ → ℝ) (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  Real.cos (θ t) • ν₁ t - Real.sin (θ t) • ν₂ t

lemma rotatedNu1_def (θ : ℝ → ℝ) (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) :
    rotatedNu1 θ ν₁ ν₂ t = Real.cos (θ t) • ν₁ t - Real.sin (θ t) • ν₂ t := rfl

@[simp] lemma rotatedNu1_zero (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) :
    rotatedNu1 (fun _ ↦ 0) ν₁ ν₂ t = ν₁ t := by simp [rotatedNu1_def]

/-- Second rotated normal vector `sin (θ t) • ν₁ t + cos (θ t) • ν₂ t`. -/
def rotatedNu2 (θ : ℝ → ℝ) (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  Real.sin (θ t) • ν₁ t + Real.cos (θ t) • ν₂ t

lemma rotatedNu2_def (θ : ℝ → ℝ) (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) :
    rotatedNu2 θ ν₁ ν₂ t = Real.sin (θ t) • ν₁ t + Real.cos (θ t) • ν₂ t := rfl

@[simp] lemma rotatedNu2_zero (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) :
    rotatedNu2 (fun _ ↦ 0) ν₁ ν₂ t = ν₂ t := by simp [rotatedNu2_def]

/-- Rotating `(ν₁, ν₂)` in the normal plane preserves `framedMu`. -/
@[simp] theorem framedMu_rotated (θ : ℝ → ℝ) (ν₁ ν₂ : ℝ → ℝ³) (t : ℝ) :
    framedMu (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) t = framedMu ν₁ ν₂ t := by
  rw [framedMu_def, rotatedNu1_def, rotatedNu2_def, framedMu_def]
  simp only [cross3_sub_left, cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self,
    smul_zero, zero_add, sub_zero, cross3_anticomm (ν₂ t) (ν₁ t), smul_neg, sub_neg_eq_add]
  rw [smul_smul, smul_smul, ← add_smul, ← sq, ← sq, Real.sin_sq_add_cos_sq, one_smul]

/-- A smooth normal-plane rotation `(γ, rotatedNu1 θ ν₁ ν₂, rotatedNu2 θ ν₁ ν₂)` is a framed
curve on `I`. -/
theorem isFramedCurveOn_rotated {I : Set ℝ} {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I) :
    IsFramedCurveOn I γ (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) := by
  have hcos := Real.contDiff_cos.comp_contDiffOn hθ
  have hsin := Real.contDiff_sin.comp_contDiffOn hθ
  refine ⟨hγ.contDiffOn_base, (hcos.smul hγ.contDiffOn_nu1).sub (hsin.smul hγ.contDiffOn_nu2),
    (hsin.smul hγ.contDiffOn_nu1).add (hcos.smul hγ.contDiffOn_nu2), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h11 : ⟪ν₁ t, ν₁ t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hγ.norm_nu1 ht, one_pow]
    have h22 : ⟪ν₂ t, ν₂ t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hγ.norm_nu2 ht, one_pow]
    have h12 : ⟪ν₁ t, ν₂ t⟫ = 0 := hγ.inner_nu1_nu2 ht
    have h21 : ⟪ν₂ t, ν₁ t⟫ = 0 := by rw [real_inner_comm, h12]
    refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_,
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_, ?_⟩
    · rw [one_pow, ← real_inner_self_eq_norm_sq, rotatedNu1_def]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        h11, h22, h12, h21]; linear_combination Real.cos_sq_add_sin_sq (θ t)
    · rw [one_pow, ← real_inner_self_eq_norm_sq, rotatedNu2_def]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h11, h22, h12, h21]; linear_combination Real.sin_sq_add_cos_sq (θ t)
    · rw [rotatedNu1_def, rotatedNu2_def]; simp only [inner_sub_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, h11, h22, h12, h21]; ring
  · rw [rotatedNu1_def, rotatedNu2_def, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hγ.inner_derivWithin_nu1 ht, hγ.inner_derivWithin_nu2 ht]; simp

private lemma hasDerivWithinAt_rotatedNu1 {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (rotatedNu1 θ ν₁ ν₂)
      ((framedEll ν₁ ν₂ I t - derivWithin θ I t) • rotatedNu2 θ ν₁ ν₂ t +
        (framedM ν₁ ν₂ I t * Real.cos (θ t) - framedN ν₁ ν₂ I t * Real.sin (θ t)) •
          framedMu ν₁ ν₂ t) I t := by
  have hθd := ((hθ.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hraw := (((Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t hθd).smul
    (hasDerivWithinAt_framedNu1 hγ hI ht)).sub
    (((Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t hθd).smul
      (hasDerivWithinAt_framedNu2 hγ hI ht))
  change HasDerivWithinAt (rotatedNu1 θ ν₁ ν₂) _ I t at hraw
  refine hraw.congr_deriv ?_
  rw [rotatedNu2_def]; simp only [Function.comp_apply, smul_add, smul_smul, neg_smul,
    sub_eq_add_neg]; module

private lemma hasDerivWithinAt_rotatedNu2 {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (rotatedNu2 θ ν₁ ν₂)
      (-(framedEll ν₁ ν₂ I t - derivWithin θ I t) • rotatedNu1 θ ν₁ ν₂ t +
        (framedM ν₁ ν₂ I t * Real.sin (θ t) + framedN ν₁ ν₂ I t * Real.cos (θ t)) •
          framedMu ν₁ ν₂ t) I t := by
  have hθd := ((hθ.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hraw := (((Real.hasDerivAt_sin (θ t)).comp_hasDerivWithinAt t hθd).smul
    (hasDerivWithinAt_framedNu1 hγ hI ht)).add
    (((Real.hasDerivAt_cos (θ t)).comp_hasDerivWithinAt t hθd).smul
      (hasDerivWithinAt_framedNu2 hγ hI ht))
  change HasDerivWithinAt (rotatedNu2 θ ν₁ ν₂) _ I t at hraw
  refine hraw.congr_deriv ?_
  rw [rotatedNu1_def]; simp only [Function.comp_apply, smul_add, smul_smul, neg_smul,
    sub_eq_add_neg]; module

section RotatedCurvatures
variable {I : Set ℝ} (hI : IsNontrivialInterval I) {γ ν₁ ν₂ : ℝ → ℝ³}
  (hγ : IsFramedCurveOn I γ ν₁ ν₂) {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I) {t : ℝ} (ht : t ∈ I)
include hI hγ hθ ht
/-- Rotation formula for `ℓ`: `ℓ̃(t) = ℓ(t) - θ'_I(t)`. -/
theorem framedEll_rotated :
    framedEll (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t =
      framedEll ν₁ ν₂ I t - derivWithin θ I t := by
  have hf := isRightHandedFrame3_framed (isFramedCurveOn_rotated hγ hθ) ht
  have hbn : ⟪framedMu ν₁ ν₂ t, rotatedNu2 θ ν₁ ν₂ t⟫ = 0 := by
    rw [← framedMu_rotated θ ν₁ ν₂ t]; exact hf.inner_b_n
  rw [framedEll_def, (hasDerivWithinAt_rotatedNu1 hI hγ hθ ht).derivWithin (hI.uniqueDiffOn t ht),
    inner_add_left, real_inner_smul_left, real_inner_smul_left, hf.inner_n_n, hbn,
    mul_one, mul_zero, add_zero]

/-- Rotation formula for `m`: `m̃(t) = m(t) cos θ(t) - n(t) sin θ(t)`. -/
theorem framedM_rotated :
    framedM (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t =
      framedM ν₁ ν₂ I t * Real.cos (θ t) - framedN ν₁ ν₂ I t * Real.sin (θ t) := by
  have hf := isRightHandedFrame3_framed (isFramedCurveOn_rotated hγ hθ) ht
  have hnb : ⟪rotatedNu2 θ ν₁ ν₂ t, framedMu ν₁ ν₂ t⟫ = 0 := by
    rw [← framedMu_rotated θ ν₁ ν₂ t]; exact hf.inner_n_b
  have hbb : ⟪framedMu ν₁ ν₂ t, framedMu ν₁ ν₂ t⟫ = 1 := by
    rw [← framedMu_rotated θ ν₁ ν₂ t]; exact hf.inner_b_b
  rw [framedM_def, (hasDerivWithinAt_rotatedNu1 hI hγ hθ ht).derivWithin (hI.uniqueDiffOn t ht),
    framedMu_rotated, inner_add_left, real_inner_smul_left, real_inner_smul_left, hnb, hbb,
    mul_zero, mul_one, zero_add]

/-- Rotation formula for `n`: `ñ(t) = m(t) sin θ(t) + n(t) cos θ(t)`. -/
theorem framedN_rotated :
    framedN (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t =
      framedM ν₁ ν₂ I t * Real.sin (θ t) + framedN ν₁ ν₂ I t * Real.cos (θ t) := by
  have hf := isRightHandedFrame3_framed (isFramedCurveOn_rotated hγ hθ) ht
  have htb : ⟪rotatedNu1 θ ν₁ ν₂ t, framedMu ν₁ ν₂ t⟫ = 0 := by
    rw [← framedMu_rotated θ ν₁ ν₂ t]; exact hf.inner_t_b
  have hbb : ⟪framedMu ν₁ ν₂ t, framedMu ν₁ ν₂ t⟫ = 1 := by
    rw [← framedMu_rotated θ ν₁ ν₂ t]; exact hf.inner_b_b
  rw [framedN_def, (hasDerivWithinAt_rotatedNu2 hI hγ hθ ht).derivWithin (hI.uniqueDiffOn t ht),
    framedMu_rotated, inner_add_left, real_inner_smul_left, real_inner_smul_left, htb, hbb,
    mul_zero, mul_one, zero_add]
end RotatedCurvatures

/-- Rotation invariance for `α`: `α̃(t) = α(t)`. -/
theorem framedAlpha_rotated (γ : ℝ → ℝ³) (θ : ℝ → ℝ) (ν₁ ν₂ : ℝ → ℝ³) (I : Set ℝ) (t : ℝ) :
    framedAlpha γ (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t = framedAlpha γ ν₁ ν₂ I t := by
  rw [framedAlpha_def, framedMu_rotated, framedAlpha_def]

/-- **Existence of an adapted rotation angle** `θ(t) = θ₀ + ∫ τ in t₀..t, ℓ(τ)` making
`(γ, rotatedNu1 θ ν₁ ν₂, rotatedNu2 θ ν₁ ν₂)` adapted on `I`. -/
theorem exists_adaptedAngle_of_isFramedCurveOn {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (θ₀ : ℝ) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧ θ t₀ = θ₀ ∧
      (∀ t ∈ I, derivWithin θ I t = framedEll ν₁ ν₂ I t) ∧
      IsFramedCurveOn I γ (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) ∧
      (∀ t ∈ I, framedMu (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) t = framedMu ν₁ ν₂ t) ∧
      (∀ t ∈ I, framedEll (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t = 0) ∧
      (∀ t ∈ I,
        derivWithin (rotatedNu1 θ ν₁ ν₂) I t =
          framedM (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t • framedMu ν₁ ν₂ t ∧
        derivWithin (rotatedNu2 θ ν₁ ν₂) I t =
          framedN (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t • framedMu ν₁ ν₂ t ∧
        derivWithin (framedMu ν₁ ν₂) I t =
          (-framedM (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t) • rotatedNu1 θ ν₁ ν₂ t +
          (-framedN (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t) • rotatedNu2 θ ν₁ ν₂ t) := by
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ τ in t₀..t, framedEll ν₁ ν₂ I τ
  have hℓ := contDiffOn_framedEll hγ hI
  have hθ_cd : ContDiffOn ℝ ∞ θ I :=
    contDiffOn_const.add (contDiffOn_intervalIntegral hI hℓ ht₀)
  have hθ_d : ∀ t ∈ I, derivWithin θ I t = framedEll ν₁ ν₂ I t := fun t ht ↦
    ((hasDerivWithinAt_intervalIntegral hI hℓ.continuousOn ht₀ ht).const_add θ₀).derivWithin
      (hI.uniqueDiffOn t ht)
  have hrot := isFramedCurveOn_rotated hγ hθ_cd
  have hℓ_rot : ∀ t ∈ I, framedEll (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t = 0 :=
    fun t ht ↦ by rw [framedEll_rotated hI hγ hθ_cd ht, hθ_d t ht, sub_self]
  refine ⟨θ, hθ_cd, by simp [θ], hθ_d, hrot, fun t _ ↦ framedMu_rotated θ ν₁ ν₂ t, hℓ_rot,
    fun t ht ↦ ?_⟩
  have hfe := framed_frenet_equations hrot hI ht
  have hμ_eq : framedMu (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) = framedMu ν₁ ν₂ :=
    funext (framedMu_rotated θ ν₁ ν₂)
  rw [hℓ_rot t ht, hμ_eq] at hfe; rcases hfe with ⟨h1, h2, h3⟩
  exact ⟨by simpa using h1, by simpa using h2, h3⟩

/-- **Existence of adapted normal frames**: every framed curve on `I` admits a Bishop-type adapted
frame `(ν₁', ν₂')` with `μ' = μ` and `ℓ' = 0` on `I`. -/
theorem exists_adaptedFramedCurve {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂) :
    ∃ ν₁' ν₂' : ℝ → ℝ³, IsFramedCurveOn I γ ν₁' ν₂' ∧
      (∀ t ∈ I, framedMu ν₁' ν₂' t = framedMu ν₁ ν₂ t) ∧
      (∀ t ∈ I, framedEll ν₁' ν₂' I t = 0) ∧
      (∀ t ∈ I, framedAlpha γ ν₁' ν₂' I t = framedAlpha γ ν₁ ν₂ I t) := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  obtain ⟨θ, _, _, _, hrot, hμ, hℓ, _⟩ := exists_adaptedAngle_of_isFramedCurveOn hI hγ ht₀ 0
  exact ⟨rotatedNu1 θ ν₁ ν₂, rotatedNu2 θ ν₁ ν₂, hrot, hμ, hℓ,
    fun t _ ↦ framedAlpha_rotated γ θ ν₁ ν₂ I t⟩

/-- **Smooth rotation lifting between framed curves sharing `γ` and `μ`**. -/
theorem exists_smooth_rotation_of_framedMu_eq {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ ν₁' ν₂' : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hγ' : IsFramedCurveOn I γ ν₁' ν₂')
    (hμ : ∀ t ∈ I, framedMu ν₁' ν₂' t = framedMu ν₁ ν₂ t) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧
      ∀ t ∈ I, ν₁' t = rotatedNu1 θ ν₁ ν₂ t ∧ ν₂' t = rotatedNu2 θ ν₁ ν₂ t :=
  exists_smooth_frame_rotation_on_interval hI hγ.contDiffOn_nu1 hγ.contDiffOn_nu2
    hγ'.contDiffOn_nu1 (fun _ ht ↦ isRightHandedFrame3_framed hγ ht)
    (fun _ ht ↦ isRightHandedFrame3_framed hγ' ht) (fun _ ht ↦ (hμ _ ht).symm)

/-- **Uniqueness modulo `2πℤ`** of a continuous rotation angle between two frames on `I`. -/
theorem rotation_unique_mod_two_pi {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    {θ₁ θ₂ : ℝ → ℝ} (hθ₁ : ContinuousOn θ₁ I) (hθ₂ : ContinuousOn θ₂ I)
    (hrot : ∀ t ∈ I, rotatedNu1 θ₁ ν₁ ν₂ t = rotatedNu1 θ₂ ν₁ ν₂ t) :
    ∃ k : ℤ, ∀ t ∈ I, θ₁ t = θ₂ t + 2 * (k : ℝ) * Real.pi := by
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let q : ℝ → ℝ := fun t ↦ (θ₁ t - θ₂ t) / (2 * Real.pi)
  have hq_cont : ContinuousOn q I := (hθ₁.sub hθ₂).div_const (2 * Real.pi)
  have hq_int : ∀ t ∈ I, ∃ k : ℤ, q t = k := fun t ht ↦ by
    have h11 : ⟪ν₁ t, ν₁ t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hγ.norm_nu1 ht, one_pow]
    have h22 : ⟪ν₂ t, ν₂ t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hγ.norm_nu2 ht, one_pow]
    have h12 : ⟪ν₁ t, ν₂ t⟫ = 0 := hγ.inner_nu1_nu2 ht
    have h21 : ⟪ν₂ t, ν₁ t⟫ = 0 := by rw [real_inner_comm, h12]
    have hi1 := congrArg (fun v ↦ ⟪v, ν₁ t⟫) (hrot t ht)
    rw [rotatedNu1_def, rotatedNu1_def, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, h11, h21,
      mul_one, mul_zero, sub_zero, mul_one, mul_zero, sub_zero] at hi1
    have hi2 := congrArg (fun v ↦ ⟪v, ν₂ t⟫) (hrot t ht)
    rw [rotatedNu1_def, rotatedNu1_def, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, h12, h22,
      mul_zero, zero_sub, mul_one, mul_zero, zero_sub, mul_one, neg_inj] at hi2
    have hcos1 : Real.cos (θ₁ t - θ₂ t) = 1 := by
      rw [Real.cos_sub, hi1, hi2]; linear_combination Real.cos_sq_add_sin_sq (θ₂ t)
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (θ₁ t - θ₂ t)).mp hcos1
    refine ⟨k, ?_⟩; dsimp only [q]; field_simp [hpi]; linarith [hk]
  obtain ⟨t₀, ht₀⟩ := hI.nonempty; obtain ⟨k, hk⟩ := hq_int t₀ ht₀
  refine ⟨k, fun t ht ↦ ?_⟩
  have hqt : q t = k := by
    by_contra hne; obtain ⟨kt, hkt⟩ := hq_int t ht
    have hne_z : kt ≠ k := fun h ↦ hne (hkt.trans (congrArg Int.cast h))
    have hmid : ∃ x ∈ I, q x = ((min k kt : ℤ) : ℝ) + 1 / 2 := by
      rcases lt_or_gt_of_ne hne_z with hlt | hgt
      · have hmem : ((min k kt : ℤ) : ℝ) + 1 / 2 ∈ Icc (q t) (q t₀) := by
          rw [hkt, hk, min_eq_right hlt.le]
          have : (kt : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          exact ⟨by linarith, by linarith⟩
        exact hI.isPreconnected.intermediate_value ht ht₀ hq_cont hmem
      · have hmem : ((min k kt : ℤ) : ℝ) + 1 / 2 ∈ Icc (q t₀) (q t) := by
          rw [hkt, hk, min_eq_left hgt.le]
          have : (k : ℝ) + 1 ≤ kt := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          exact ⟨by linarith, by linarith⟩
        exact hI.isPreconnected.intermediate_value ht₀ ht hq_cont hmem
    obtain ⟨x, hx, hxq⟩ := hmid; obtain ⟨kx, hkx⟩ := hq_int x hx
    have hsub : ((kx - min k kt : ℤ) : ℝ) = 1 / 2 := by rw [Int.cast_sub]; linarith [hxq, hkx]
    rcases le_or_gt (kx - min k kt) 0 with hle | hgt
    · have : ((kx - min k kt : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle
      linarith
    · have : (1 : ℝ) ≤ ((kx - min k kt : ℤ) : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith
  have hdiff : θ₁ t - θ₂ t = 2 * (k : ℝ) * Real.pi := by
    calc θ₁ t - θ₂ t = q t * (2 * Real.pi) := by dsimp only [q]; field_simp [hpi]
      _ = 2 * (k : ℝ) * Real.pi := by rw [hqt]; ring
  linarith

/-- **Adapted-frame rotation characterization**: assuming `(γ, ν₁, ν₂)` is adapted (`ℓ ≡ 0`), a
smooth rotation `(γ, rotatedNu1 θ ν₁ ν₂, rotatedNu2 θ ν₁ ν₂)` is adapted iff `θ` is constant on
`I`. -/
theorem adapted_rotation_const_iff {I : Set ℝ} (hI : IsNontrivialInterval I)
    {γ ν₁ ν₂ : ℝ → ℝ³} (hγ : IsFramedCurveOn I γ ν₁ ν₂)
    (hℓ : ∀ t ∈ I, framedEll ν₁ ν₂ I t = 0) {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ I) :
    (∀ t ∈ I, framedEll (rotatedNu1 θ ν₁ ν₂) (rotatedNu2 θ ν₁ ν₂) I t = 0) ↔
      ∃ c : ℝ, ∀ t ∈ I, θ t = c := by
  constructor
  · intro hℓ'; obtain ⟨t₀, ht₀⟩ := hI.nonempty
    refine ⟨θ t₀, fun t ht ↦ eq_const_of_derivWithin_eq_zero hI
      (hθ.differentiableOn (by simp)) (fun s hs ↦ ?_) ht ht₀⟩
    have hs' := hℓ' s hs
    rw [framedEll_rotated hI hγ hθ hs, hℓ s hs, zero_sub, neg_eq_zero] at hs'; exact hs'
  · rintro ⟨c, hc⟩ t ht
    rw [framedEll_rotated hI hγ hθ ht, hℓ t ht, zero_sub, neg_eq_zero]
    exact (derivWithin_congr hc (hc t ht)).trans (by simp)
end AdaptedFrames


/-! ### 4. Positive and Negative Witnesses -/

section FramedWitnesses
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma inner_toLp_vec3_framed (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(toLp 2 ![a₀, a₁, a₂] : ℝ³), toLp 2 ![b₀, b₁, b₂]⟫ = a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLp, ofLp_toLp,
    Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]

private lemma norm_eq_one_of_sq_framed {a₀ a₁ a₂ : ℝ} (h : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1) :
    ‖(toLp 2 ![a₀, a₁, a₂] : ℝ³)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, inner_toLp_vec3_framed]; linarith

private lemma hasDerivAt_vec3_framed {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]

/-- Base curve `(1/√2)(t sin t + cos t - 1, -t cos t + sin t, t² / 2)` of the singular framed
witness. -/
def singularFramedBase (t : ℝ) : ℝ³ :=
  toLp 2 ![(t * Real.sin t + Real.cos t - 1) / √2,
    (-t * Real.cos t + Real.sin t) / √2, (t ^ 2 / 2) / √2]

/-- First normal frame vector `(-sin t, cos t, 0)` of the singular framed witness. -/
def singularFramedNu1 (t : ℝ) : ℝ³ := toLp 2 ![-Real.sin t, Real.cos t, 0]

/-- Second normal frame vector `(1/√2)(-cos t, -sin t, 1)` of the singular framed witness. -/
def singularFramedNu2 (t : ℝ) : ℝ³ :=
  toLp 2 ![-Real.cos t / √2, -Real.sin t / √2, 1 / √2]

private lemma deriv_singularFramedBase (t : ℝ) :
    deriv singularFramedBase t =
      toLp 2 ![t * Real.cos t / √2, t * Real.sin t / √2, t / √2] := by
  have h0 : HasDerivAt (fun s ↦ (s * Real.sin s + Real.cos s - 1) / √2)
      (t * Real.cos t / √2) t :=
    ((((hasDerivAt_id' t).mul (Real.hasDerivAt_sin t)).add
      (Real.hasDerivAt_cos t)).sub_const 1 |>.div_const √2).congr_deriv (by ring)
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id' t).neg
  have h1 : HasDerivAt (fun s ↦ (-s * Real.cos s + Real.sin s) / √2)
      (t * Real.sin t / √2) t :=
    (((hneg.mul (Real.hasDerivAt_cos t)).add
      (Real.hasDerivAt_sin t)).div_const √2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ (s ^ 2 / 2) / √2) (t / √2) t :=
    (((hasDerivAt_pow 2 t).div_const 2).div_const √2).congr_deriv (by ring)
  exact (hasDerivAt_vec3_framed h0 h1 h2).deriv

/-- Positive witness: `(singularFramedBase, singularFramedNu1, singularFramedNu2)` is a framed
curve on `Set.univ` singular at `t = 0`. -/
theorem isFramedCurveOn_singularFramed :
    IsFramedCurveOn univ singularFramedBase singularFramedNu1 singularFramedNu2 := by
  have h0_cd : ContDiff ℝ ∞ singularFramedBase := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i
    · exact (((contDiff_id.mul Real.contDiff_sin).add Real.contDiff_cos).sub
        contDiff_const).div_const _
    · exact ((contDiff_id.neg.mul Real.contDiff_cos).add Real.contDiff_sin).div_const _
    · exact ((contDiff_id.pow 2).div_const 2).div_const _
  have h1_cd : ContDiff ℝ ∞ singularFramedNu1 := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;> [exact Real.contDiff_sin.neg; exact Real.contDiff_cos; exact contDiff_const]
  have h2_cd : ContDiff ℝ ∞ singularFramedNu2 := contDiff_euclidean.mpr fun i ↦ by
    fin_cases i <;> [exact Real.contDiff_cos.neg.div_const _;
      exact Real.contDiff_sin.neg.div_const _; exact contDiff_const]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨h0_cd.contDiffOn, h1_cd.contDiffOn, h2_cd.contDiffOn, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · refine ⟨norm_eq_one_of_sq_framed (by linear_combination Real.sin_sq_add_cos_sq t),
      norm_eq_one_of_sq_framed ?_, ?_⟩
    · calc (-Real.cos t / √2) ^ 2 + (-Real.sin t / √2) ^ 2 + (1 / √2) ^ 2
          = (Real.cos t ^ 2 + Real.sin t ^ 2 + 1) / (√2) ^ 2 := by ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq t, hsq2]; norm_num
    · rw [singularFramedNu1, singularFramedNu2, inner_toLp_vec3_framed]; ring
  · rw [derivWithin_univ, deriv_singularFramedBase, singularFramedNu1, singularFramedNu2]
    refine ⟨by rw [inner_toLp_vec3_framed]; ring, ?_⟩
    rw [inner_toLp_vec3_framed]
    calc t * Real.cos t / √2 * (-Real.cos t / √2) +
        t * Real.sin t / √2 * (-Real.sin t / √2) + t / √2 * (1 / √2)
        = t * (1 - (Real.cos t ^ 2 + Real.sin t ^ 2)) / (√2) ^ 2 := by ring
      _ = 0 := by rw [Real.cos_sq_add_sin_sq t]; ring

/-- Singular framed curve witness: there exists a framed curve on `I` with `γ'_I(t₀) = 0`. -/
theorem exists_isFramedCurveOn_singular :
    ∃ (I : Set ℝ) (γ ν₁ ν₂ : ℝ → ℝ³), IsNontrivialInterval I ∧
      IsFramedCurveOn I γ ν₁ ν₂ ∧ ∃ t₀ ∈ I, derivWithin γ I t₀ = 0 := by
  refine ⟨univ, singularFramedBase, singularFramedNu1, singularFramedNu2,
    isNontrivialInterval_univ, isFramedCurveOn_singularFramed, 0, mem_univ _, ?_⟩
  rw [derivWithin_univ, deriv_singularFramedBase]; ext i; fin_cases i <;> simp

/-- Negative witness: `(t, 0, 0)` paired with `(e₁, e₂)` is not a framed curve on `I`. -/
theorem not_isFramedCurveOn_unitFrame_nonorth {I : Set ℝ} (hI : IsNontrivialInterval I) :
    ¬ IsFramedCurveOn I (fun t ↦ (toLp 2 ![t, 0, 0] : ℝ³))
      (fun _ ↦ (toLp 2 ![1, 0, 0] : ℝ³)) (fun _ ↦ (toLp 2 ![0, 1, 0] : ℝ³)) := fun hfc ↦ by
  obtain ⟨t, ht⟩ := hI.nonempty
  have hd : derivWithin (fun s ↦ (toLp 2 ![s, 0, 0] : ℝ³)) I t = toLp 2 ![1, 0, 0] :=
    (hasDerivAt_vec3_framed (hasDerivAt_id' t) (hasDerivAt_const t (0 : ℝ))
      (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt.derivWithin (hI.uniqueDiffOn t ht)
  have h0 := hfc.inner_derivWithin_nu1 ht; rw [hd, inner_toLp_vec3_framed] at h0; norm_num at h0

/-- Negative witness: the zero triple on a nonempty set `I` is not a framed curve. -/
theorem not_isFramedCurveOn_zero {I : Set ℝ} (hI : I.Nonempty) :
    ¬ IsFramedCurveOn I (fun _ ↦ (0 : ℝ³)) (fun _ ↦ 0) (fun _ ↦ 0) := fun hfc ↦ by
  obtain ⟨t, ht⟩ := hI; have h1 := hfc.norm_nu1 ht; rw [norm_zero] at h1; norm_num at h1


end FramedWitnesses
end InnerProductGeometry
