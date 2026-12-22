module

public import PaperLib.Geometry.PseudoRiemannian.StationaryWeierstrass

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Spacelike Parametric Surfaces and Marginally Trapped Immersions in Pseudo-Euclidean Spaces

Intrinsic and extrinsic geometry of 2-dimensional spacelike parametric surfaces
`X : ℂ → Fin m → ℝ` in `(ℝ^m, ⟨·, ·⟩_ε)`, specialized to `ℝ_1^4` (`minkowski31Sign`): first
fundamental form (`surfaceMetricE/F/G/Det`, `surfaceInducedMetric`), basis-free spacelike
immersions, conformal patches, pseudo-orthogonal normal projection (`surfaceNormalProj`), second
fundamental form (`surfaceSecondFundForm`), tension and mean curvature vectors
(`surfaceTensionVec`, `surfaceMeanCurvatureVec`), orthonormal-basis trace, isothermal
Laplace--Beltrami identity, marginally trapped immersions (`IsMarginallyTrappedAt/On`), affine
pseudo-orthogonal congruence invariance, quadric umbilical decomposition
(`surfaceQuadricMeanCurvatureVec`), and explicit `ℝ_1^4` witnesses.

## Main declarations
- `PseudoEuclidean.surfaceMetricE`, `PseudoEuclidean.surfaceMetricF`,
  `PseudoEuclidean.surfaceMetricG`, `PseudoEuclidean.surfaceMetricDet`,
  `PseudoEuclidean.surfaceInducedMetric`, `PseudoEuclidean.IsSpacelikeImmersionAt`,
  `PseudoEuclidean.IsSpacelikeImmersionOn`, `PseudoEuclidean.IsConformalPatchAt`,
  `PseudoEuclidean.IsConformalSpacelikeOn`,
  `PseudoEuclidean.isSpacelikeImmersionAt_iff_forall_ne_zero`,
  `PseudoEuclidean.isConformalPatchAt_minkowski31Sign_iff_wirtingerDeriv`.
- `PseudoEuclidean.surfaceNormalProj`, `PseudoEuclidean.surfaceSecondFundForm`,
  `PseudoEuclidean.surfaceTensionVec`, `PseudoEuclidean.surfaceMeanCurvatureVec`,
  `PseudoEuclidean.surfaceTensionVec_eq_add_of_orthonormal`,
  `PseudoEuclidean.surfaceTensionVec_eq_inv_smul_laplacian_of_conformal`.
- `PseudoEuclidean.IsMarginallyTrappedAt`, `PseudoEuclidean.IsMarginallyTrappedOn`,
  `PseudoEuclidean.isMarginallyTrappedOn_iff_of_isConformalSpacelikeOn`,
  `PseudoEuclidean.surfaceTensionVec_affine_isometry`,
  `PseudoEuclidean.isMarginallyTrappedOn_affine_isometry_iff`,
  `PseudoEuclidean.surfaceQuadricMeanCurvatureVec`,
  `PseudoEuclidean.signedInner_surfaceQuadricMeanCurvatureVec_self`,
  `PseudoEuclidean.flatPlane31`, `PseudoEuclidean.nullParaboloid31`,
  `PseudoEuclidean.paraboloid31`.

## References

* Hojoo Lee, *Marginally trapped surfaces in ${\mathbb{L}}^{4}$ and three Weierstrass
  representations*, arXiv:2202.09800 (2022) (source licensed under CC BY 4.0).
-/
public section
open scoped BigOperators Matrix ComplexConjugate
open Complex
namespace PseudoEuclidean

/-! ### 1. First Fundamental Form, Spacelike Immersions, and Conformal Patches -/
section FirstFundamentalForm
private lemma fderiv_apply_re_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (z v : ℂ) : fderiv ℝ f z v = v.re • fderiv ℝ f z 1 + v.im • fderiv ℝ f z I := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.real_smul]
  conv_lhs => rw [hv]; rw [map_add, map_smul, map_smul]

section MetricDefs
variable {m : ℕ} (ε : Fin m → ℝ) (Ω : Set ℂ) (X : ℂ → Fin m → ℝ) (z : ℂ)
/-- Coefficient `E(z) = ⟨X_u(z), X_u(z)⟩_ε` of the first fundamental form along `1 ∈ ℂ`. -/
noncomputable def surfaceMetricE : ℝ := signedInner ε (fderiv ℝ X z 1) (fderiv ℝ X z 1)

/-- Coefficient `F(z) = ⟨X_u(z), X_v(z)⟩_ε` of the first fundamental form along `1, I ∈ ℂ`. -/
noncomputable def surfaceMetricF : ℝ := signedInner ε (fderiv ℝ X z 1) (fderiv ℝ X z I)

/-- Coefficient `G(z) = ⟨X_v(z), X_v(z)⟩_ε` of the first fundamental form along `I ∈ ℂ`. -/
noncomputable def surfaceMetricG : ℝ := signedInner ε (fderiv ℝ X z I) (fderiv ℝ X z I)

/-- Discriminant `E(z) G(z) - F(z)^2` of the first fundamental form at `z`. -/
noncomputable def surfaceMetricDet : ℝ :=
  surfaceMetricE ε X z * surfaceMetricG ε X z - surfaceMetricF ε X z ^ 2

/-- Pullback bilinear metric `g_z(v, w) = ⟨dX_z(v), dX_z(w)⟩_ε` on `T_z ℂ ≃ ℂ`. -/
noncomputable def surfaceInducedMetric (v w : ℂ) : ℝ :=
  signedInner ε (fderiv ℝ X z v) (fderiv ℝ X z w)

theorem surfaceMetricE_def :
    surfaceMetricE ε X = fun z ↦ signedInner ε (fderiv ℝ X z 1) (fderiv ℝ X z 1) := by rfl

theorem surfaceMetricF_def :
    surfaceMetricF ε X = fun z ↦ signedInner ε (fderiv ℝ X z 1) (fderiv ℝ X z I) := by rfl

theorem surfaceMetricG_def :
    surfaceMetricG ε X = fun z ↦ signedInner ε (fderiv ℝ X z I) (fderiv ℝ X z I) := by rfl

theorem surfaceMetricDet_def : surfaceMetricDet ε X =
    fun z ↦ surfaceMetricE ε X z * surfaceMetricG ε X z - surfaceMetricF ε X z ^ 2 := by rfl

theorem surfaceInducedMetric_def : surfaceInducedMetric ε X z =
    fun v w ↦ signedInner ε (fderiv ℝ X z v) (fderiv ℝ X z w) := by rfl

@[simp, grind =] theorem surfaceMetricE_apply :
    surfaceMetricE ε X z = signedInner ε (fderiv ℝ X z 1) (fderiv ℝ X z 1) := by rfl

@[simp, grind =] theorem surfaceMetricF_apply :
    surfaceMetricF ε X z = signedInner ε (fderiv ℝ X z 1) (fderiv ℝ X z I) := by rfl

@[simp, grind =] theorem surfaceMetricG_apply :
    surfaceMetricG ε X z = signedInner ε (fderiv ℝ X z I) (fderiv ℝ X z I) := by rfl

@[simp, grind =] theorem surfaceMetricDet_apply : surfaceMetricDet ε X z =
    surfaceMetricE ε X z * surfaceMetricG ε X z - surfaceMetricF ε X z ^ 2 := by rfl

@[simp, grind =] theorem surfaceInducedMetric_apply (v w : ℂ) :
    surfaceInducedMetric ε X z v w = signedInner ε (fderiv ℝ X z v) (fderiv ℝ X z w) := by rfl

/-- Symmetry `g_z(v, w) = g_z(w, v)` of `surfaceInducedMetric`. -/
theorem surfaceInducedMetric_comm (v w : ℂ) :
    surfaceInducedMetric ε X z v w = surfaceInducedMetric ε X z w v :=
  signedInner_comm ε (fderiv ℝ X z v) (fderiv ℝ X z w)

/-- Left `ℝ`-additivity of `surfaceInducedMetric`. -/
theorem surfaceInducedMetric_add_left (v₁ v₂ w : ℂ) : surfaceInducedMetric ε X z (v₁ + v₂) w =
    surfaceInducedMetric ε X z v₁ w + surfaceInducedMetric ε X z v₂ w := by
  rw [surfaceInducedMetric_apply, map_add, signedInner_add_left]; rfl

/-- Right `ℝ`-additivity of `surfaceInducedMetric`. -/
theorem surfaceInducedMetric_add_right (v w₁ w₂ : ℂ) : surfaceInducedMetric ε X z v (w₁ + w₂) =
    surfaceInducedMetric ε X z v w₁ + surfaceInducedMetric ε X z v w₂ := by
  rw [surfaceInducedMetric_apply, map_add, signedInner_add_right]; rfl

/-- Left real scalar homogeneity of `surfaceInducedMetric`. -/
theorem surfaceInducedMetric_smul_left (c : ℝ) (v w : ℂ) :
    surfaceInducedMetric ε X z (c • v) w = c * surfaceInducedMetric ε X z v w := by
  rw [surfaceInducedMetric_apply, map_smul, signedInner_smul_left]; rfl

/-- Right real scalar homogeneity of `surfaceInducedMetric`. -/
theorem surfaceInducedMetric_smul_right (c : ℝ) (v w : ℂ) :
    surfaceInducedMetric ε X z v (c • w) = c * surfaceInducedMetric ε X z v w := by
  rw [surfaceInducedMetric_apply, map_smul, signedInner_smul_right]; rfl

/-- Expansion of `surfaceInducedMetric` in terms of `E`, `F`, and `G`. -/
theorem surfaceInducedMetric_eq (v w : ℂ) : surfaceInducedMetric ε X z v w =
    v.re * w.re * surfaceMetricE ε X z + (v.re * w.im + v.im * w.re) * surfaceMetricF ε X z +
      v.im * w.im * surfaceMetricG ε X z := by
  rw [surfaceInducedMetric_apply, fderiv_apply_re_im X z v, fderiv_apply_re_im X z w]
  simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
    signedInner_smul_right, signedInner_comm ε (fderiv ℝ X z I) (fderiv ℝ X z 1),
    surfaceMetricE_apply, surfaceMetricF_apply, surfaceMetricG_apply]; ring

/-- Pointwise spacelike immersion predicate (`E(z) > 0` and `E(z) G(z) - F(z)^2 > 0`). -/
def IsSpacelikeImmersionAt : Prop :=
  DifferentiableAt ℝ X z ∧ 0 < surfaceMetricE ε X z ∧ 0 < surfaceMetricDet ε X z

theorem isSpacelikeImmersionAt_def : IsSpacelikeImmersionAt ε X z =
    (DifferentiableAt ℝ X z ∧ 0 < surfaceMetricE ε X z ∧ 0 < surfaceMetricDet ε X z) := by rfl

/-- Pointwise weakly conformal (isothermal) patch predicate (`E(z) = G(z)` and `F(z) = 0`);
degenerate points with `E(z) = 0` are permitted unless paired with `0 < surfaceMetricE ε X z`. -/
def IsConformalPatchAt : Prop :=
  DifferentiableAt ℝ X z ∧ surfaceMetricE ε X z = surfaceMetricG ε X z ∧ surfaceMetricF ε X z = 0

theorem isConformalPatchAt_def : IsConformalPatchAt ε X z = (DifferentiableAt ℝ X z ∧
    surfaceMetricE ε X z = surfaceMetricG ε X z ∧ surfaceMetricF ε X z = 0) := by rfl

/-- Domain-wise `C^2` spacelike immersion predicate on `Ω ⊆ ℂ`. -/
def IsSpacelikeImmersionOn : Prop := ContDiffOn ℝ 2 X Ω ∧ ∀ z ∈ Ω, IsSpacelikeImmersionAt ε X z

/-- Domain-wise `C^2` conformal spacelike immersion predicate on `Ω ⊆ ℂ`. -/
def IsConformalSpacelikeOn : Prop :=
  ContDiffOn ℝ 2 X Ω ∧ ∀ z ∈ Ω, IsConformalPatchAt ε X z ∧ 0 < surfaceMetricE ε X z

theorem isSpacelikeImmersionOn_def : IsSpacelikeImmersionOn ε Ω X =
    (ContDiffOn ℝ 2 X Ω ∧ ∀ z ∈ Ω, IsSpacelikeImmersionAt ε X z) := by rfl

theorem isConformalSpacelikeOn_def : IsConformalSpacelikeOn ε Ω X =
    (ContDiffOn ℝ 2 X Ω ∧ ∀ z ∈ Ω, IsConformalPatchAt ε X z ∧ 0 < surfaceMetricE ε X z) := by rfl
end MetricDefs

section SpacelikeProps
variable {m : ℕ} {ε : Fin m → ℝ} {Ω : Set ℂ} {X : ℂ → Fin m → ℝ} {z : ℂ}
@[simp, grind =] theorem isSpacelikeImmersionAt_iff : IsSpacelikeImmersionAt ε X z ↔
    DifferentiableAt ℝ X z ∧ 0 < surfaceMetricE ε X z ∧ 0 < surfaceMetricDet ε X z := by rfl

theorem isSpacelikeImmersionOn_iff : IsSpacelikeImmersionOn ε Ω X ↔
    ContDiffOn ℝ 2 X Ω ∧ ∀ z ∈ Ω, IsSpacelikeImmersionAt ε X z := by rfl

@[simp, grind =] theorem isConformalPatchAt_iff : IsConformalPatchAt ε X z ↔
    DifferentiableAt ℝ X z ∧ surfaceMetricE ε X z = surfaceMetricG ε X z ∧
      surfaceMetricF ε X z = 0 := by rfl

theorem isConformalSpacelikeOn_iff : IsConformalSpacelikeOn ε Ω X ↔
    ContDiffOn ℝ 2 X Ω ∧ ∀ z ∈ Ω, IsConformalPatchAt ε X z ∧ 0 < surfaceMetricE ε X z := by rfl

/-- Coordinate-free characterization of `IsSpacelikeImmersionAt` via positive-definiteness. -/
theorem isSpacelikeImmersionAt_iff_forall_ne_zero : IsSpacelikeImmersionAt ε X z ↔
    DifferentiableAt ℝ X z ∧ ∀ v : ℂ, v ≠ 0 → 0 < surfaceInducedMetric ε X z v v := by
  refine ⟨fun ⟨hd, hE, hdet⟩ ↦ ⟨hd, fun v hv ↦ ?_⟩, fun ⟨hd, hpos⟩ ↦ ?_⟩
  · have hq := surfaceInducedMetric_eq ε X z v v; rw [surfaceMetricDet_apply] at hdet
    by_cases him : v.im = 0
    · rw [hq, him]; nlinarith [sq_pos_of_ne_zero (fun h0 ↦ hv (Complex.ext h0 him))]
    · have hid : surfaceMetricE ε X z * surfaceInducedMetric ε X z v v =
          (surfaceMetricE ε X z * v.re + surfaceMetricF ε X z * v.im) ^ 2 +
            (surfaceMetricE ε X z * surfaceMetricG ε X z - surfaceMetricF ε X z ^ 2) *
              v.im ^ 2 := by rw [hq]; ring
      nlinarith [add_pos_of_nonneg_of_pos (sq_nonneg
        (surfaceMetricE ε X z * v.re + surfaceMetricF ε X z * v.im))
        (mul_pos hdet (sq_pos_of_ne_zero him))]
  · have hE : 0 < surfaceMetricE ε X z := by
      have h1 := hpos 1 one_ne_zero; rw [surfaceInducedMetric_eq, one_re, one_im] at h1; linarith
    let w : ℂ := ⟨-surfaceMetricF ε X z, surfaceMetricE ε X z⟩
    have hw := hpos w (fun h0 ↦ hE.ne' ((congrArg Complex.im h0).trans zero_im))
    rw [surfaceInducedMetric_eq] at hw; dsimp only [w] at hw
    exact ⟨hd, hE, by rw [surfaceMetricDet_apply]; nlinarith⟩

/-- Positivity `surfaceMetricG ε X z > 0` at a spacelike immersion point. -/
theorem IsSpacelikeImmersionAt.surfaceMetricG_pos (h : IsSpacelikeImmersionAt ε X z) :
    0 < surfaceMetricG ε X z := by
  have hI := (isSpacelikeImmersionAt_iff_forall_ne_zero.mp h).2 I I_ne_zero
  rw [surfaceInducedMetric_eq, I_re, I_im] at hI; linarith

/-- Injectivity of `fderiv ℝ X z` at a spacelike immersion point. -/
theorem IsSpacelikeImmersionAt.injective_fderiv (h : IsSpacelikeImmersionAt ε X z) :
    Function.Injective (fderiv ℝ X z) := fun v₁ v₂ hv ↦ by
  by_contra hne
  have hpos := (isSpacelikeImmersionAt_iff_forall_ne_zero.mp h).2 (v₁ - v₂) (sub_ne_zero.mpr hne)
  rw [surfaceInducedMetric_apply, map_sub, hv, sub_self, signedInner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- At a conformal point, `surfaceMetricDet ε X z = surfaceMetricE ε X z ^ 2`. -/
theorem IsConformalPatchAt.surfaceMetricDet_eq_sq (h : IsConformalPatchAt ε X z) :
    surfaceMetricDet ε X z = surfaceMetricE ε X z ^ 2 := by
  rw [surfaceMetricDet_apply, ← h.2.1, h.2.2]; ring

/-- Every conformal point with `surfaceMetricE ε X z > 0` is a spacelike immersion point. -/
theorem IsConformalPatchAt.isSpacelikeImmersionAt_of_pos (h : IsConformalPatchAt ε X z)
    (hE : 0 < surfaceMetricE ε X z) : IsSpacelikeImmersionAt ε X z :=
  ⟨h.1, hE, h.surfaceMetricDet_eq_sq ▸ sq_pos_of_pos hE⟩

/-- Every `C^2` conformal spacelike map on `Ω` is a spacelike immersion on `Ω`. -/
theorem IsConformalSpacelikeOn.isSpacelikeImmersionOn (h : IsConformalSpacelikeOn ε Ω X) :
    IsSpacelikeImmersionOn ε Ω X :=
  ⟨h.1, fun z hz ↦ (h.2 z hz).1.isSpacelikeImmersionAt_of_pos (h.2 z hz).2⟩
end SpacelikeProps

/-- In `ℝ_1^4`, `IsConformalPatchAt minkowski31Sign X z` iff `X` is differentiable at `z` and
`complexMinkowski31Quad (∂_z X) = 0`. -/
theorem isConformalPatchAt_minkowski31Sign_iff_wirtingerDeriv {X : ℂ → Fin 4 → ℝ} {z : ℂ} :
    IsConformalPatchAt minkowski31Sign X z ↔ DifferentiableAt ℝ X z ∧
      complexMinkowski31Quad (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1) = 0 := by
  refine ⟨fun ⟨hd, hEG, hF⟩ ↦ ⟨hd, (complexMinkowski31Quad_wirtingerDeriv_eq_zero_iff hd).mpr ?_⟩,
    fun ⟨hd, h0⟩ ↦ ⟨hd, ?_⟩⟩
  · simpa only [minkowski31Quad_def, minkowski31Inner_def, surfaceMetricE_apply,
      surfaceMetricG_apply, surfaceMetricF_apply] using And.intro hEG hF
  · simpa only [minkowski31Quad_def, minkowski31Inner_def, surfaceMetricE_apply,
      surfaceMetricG_apply, surfaceMetricF_apply] using
      (complexMinkowski31Quad_wirtingerDeriv_eq_zero_iff hd).mp h0

/-- If `∂_z X(z) = weierstrassVec φ ψ f_h`, then `X` is conformal at `z` in `ℝ_1^4` with
`surfaceMetricE = 4 * weierstrassMetricFactor φ ψ f_h`. -/
theorem isConformalPatchAt_of_wirtingerDeriv_eq_weierstrassVec {X : ℂ → Fin 4 → ℝ}
    {z φ ψ f_h : ℂ} (hX : DifferentiableAt ℝ X z)
    (hΘ : TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = weierstrassVec φ ψ f_h) :
    IsConformalPatchAt minkowski31Sign X z ∧
      surfaceMetricE minkowski31Sign X z = 4 * weierstrassMetricFactor φ ψ f_h := by
  rcases minkowski31Quad_fderiv_one_of_wirtingerDeriv_eq_weierstrassVec hX hΘ with ⟨h1, h2, h3⟩
  rw [minkowski31Quad_def, minkowski31Inner_def] at h1 h2; rw [minkowski31Inner_def] at h3
  exact ⟨⟨hX, h1.trans h2.symm, h3⟩, h1⟩
end FirstFundamentalForm

/-! ### 2. Normal Projection, Second Fundamental Form, and Tension / Mean Curvature Vectors -/
section SecondFundamentalForm
section ExtrinsicDefs
variable {m : ℕ} (ε : Fin m → ℝ) (X : ℂ → Fin m → ℝ) (z : ℂ)
/-- Pseudo-orthogonal projection of `V ∈ ℝ^m` onto the normal complement `(dX_z(ℂ))^⊥` at `z`. -/
noncomputable def surfaceNormalProj (V : Fin m → ℝ) : Fin m → ℝ :=
  V - ((surfaceMetricG ε X z * signedInner ε V (fderiv ℝ X z 1) -
        surfaceMetricF ε X z * signedInner ε V (fderiv ℝ X z I)) / surfaceMetricDet ε X z) •
      fderiv ℝ X z 1 -
    ((surfaceMetricE ε X z * signedInner ε V (fderiv ℝ X z I) -
      surfaceMetricF ε X z * signedInner ε V (fderiv ℝ X z 1)) / surfaceMetricDet ε X z) •
      fderiv ℝ X z I

theorem surfaceNormalProj_def (V : Fin m → ℝ) : surfaceNormalProj ε X z V =
    V - ((surfaceMetricG ε X z * signedInner ε V (fderiv ℝ X z 1) -
          surfaceMetricF ε X z * signedInner ε V (fderiv ℝ X z I)) / surfaceMetricDet ε X z) •
        fderiv ℝ X z 1 -
      ((surfaceMetricE ε X z * signedInner ε V (fderiv ℝ X z I) -
        surfaceMetricF ε X z * signedInner ε V (fderiv ℝ X z 1)) / surfaceMetricDet ε X z) •
        fderiv ℝ X z I := by rfl

@[simp, grind =] theorem surfaceNormalProj_apply (V : Fin m → ℝ) (i : Fin m) :
    surfaceNormalProj ε X z V i = V i -
      ((surfaceMetricG ε X z * signedInner ε V (fderiv ℝ X z 1) -
        surfaceMetricF ε X z * signedInner ε V (fderiv ℝ X z I)) / surfaceMetricDet ε X z) *
        fderiv ℝ X z 1 i -
      ((surfaceMetricE ε X z * signedInner ε V (fderiv ℝ X z I) -
        surfaceMetricF ε X z * signedInner ε V (fderiv ℝ X z 1)) / surfaceMetricDet ε X z) *
        fderiv ℝ X z I i := by rfl

/-- Additivity of `surfaceNormalProj` in `V`. -/
theorem surfaceNormalProj_add (V W : Fin m → ℝ) : surfaceNormalProj ε X z (V + W) =
    surfaceNormalProj ε X z V + surfaceNormalProj ε X z W := by
  ext i; simp only [surfaceNormalProj_apply, Pi.add_apply, signedInner_add_left]; ring

/-- Real scalar homogeneity of `surfaceNormalProj` in `V`. -/
theorem surfaceNormalProj_smul (c : ℝ) (V : Fin m → ℝ) :
    surfaceNormalProj ε X z (c • V) = c • surfaceNormalProj ε X z V := by
  ext i; simp only [surfaceNormalProj_apply, Pi.smul_apply, smul_eq_mul, signedInner_smul_left]
  ring

@[simp] theorem surfaceNormalProj_zero : surfaceNormalProj ε X z 0 = 0 := by
  simpa using surfaceNormalProj_smul ε X z 0 0

/-- Normal-valued second fundamental form `II_z(v, w) = (d_v (dX · w)(z))^⊥`. -/
noncomputable def surfaceSecondFundForm (v w : ℂ) : Fin m → ℝ :=
  surfaceNormalProj ε X z (fderiv ℝ (fun y ↦ fderiv ℝ X y w) z v)

/-- Intrinsic tension vector `τ(X)(z) = Δ⁻¹ (G II(1,1) - 2F II(1,I) + E II(I,I))`. -/
noncomputable def surfaceTensionVec : Fin m → ℝ :=
  (surfaceMetricDet ε X z)⁻¹ • (surfaceMetricG ε X z • surfaceSecondFundForm ε X z 1 1 -
    (2 * surfaceMetricF ε X z) • surfaceSecondFundForm ε X z 1 I +
    surfaceMetricE ε X z • surfaceSecondFundForm ε X z I I)

/-- Mean curvature vector `H(z) = (1 / 2) τ(X)(z)` of a 2-dimensional surface `X`. -/
noncomputable def surfaceMeanCurvatureVec : Fin m → ℝ := (2⁻¹ : ℝ) • surfaceTensionVec ε X z

theorem surfaceSecondFundForm_def (v w : ℂ) : surfaceSecondFundForm ε X z v w =
    surfaceNormalProj ε X z (fderiv ℝ (fun y ↦ fderiv ℝ X y w) z v) := by rfl

theorem surfaceTensionVec_def : surfaceTensionVec ε X z = (surfaceMetricDet ε X z)⁻¹ •
    (surfaceMetricG ε X z • surfaceSecondFundForm ε X z 1 1 -
      (2 * surfaceMetricF ε X z) • surfaceSecondFundForm ε X z 1 I +
      surfaceMetricE ε X z • surfaceSecondFundForm ε X z I I) := by rfl

theorem surfaceMeanCurvatureVec_def :
    surfaceMeanCurvatureVec ε X z = (2⁻¹ : ℝ) • surfaceTensionVec ε X z := by rfl

@[simp, grind =] theorem surfaceSecondFundForm_apply (v w : ℂ) (i : Fin m) :
    surfaceSecondFundForm ε X z v w i =
      surfaceNormalProj ε X z (fderiv ℝ (fun y ↦ fderiv ℝ X y w) z v) i := by rfl

@[simp, grind =] theorem surfaceTensionVec_apply (i : Fin m) : surfaceTensionVec ε X z i =
    (surfaceMetricDet ε X z)⁻¹ * (surfaceMetricG ε X z * surfaceSecondFundForm ε X z 1 1 i -
      2 * surfaceMetricF ε X z * surfaceSecondFundForm ε X z 1 I i +
      surfaceMetricE ε X z * surfaceSecondFundForm ε X z I I i) := by simp [surfaceTensionVec_def]

@[simp, grind =] theorem surfaceMeanCurvatureVec_apply (i : Fin m) :
    surfaceMeanCurvatureVec ε X z i = 2⁻¹ * surfaceTensionVec ε X z i := by rfl
end ExtrinsicDefs

section ExtrinsicProps
variable {m : ℕ} {ε : Fin m → ℝ} {X : ℂ → Fin m → ℝ} {z : ℂ}
/-- When `surfaceMetricDet ε X z ≠ 0`, `surfaceNormalProj ε X z V` is normal to `dX_z(ℂ)`. -/
theorem signedInner_surfaceNormalProj_fderiv_eq_zero (hdet : surfaceMetricDet ε X z ≠ 0)
    (V : Fin m → ℝ) (v : ℂ) : signedInner ε (surfaceNormalProj ε X z V) (fderiv ℝ X z v) = 0 := by
  have h1 : signedInner ε (surfaceNormalProj ε X z V) (fderiv ℝ X z 1) = 0 := by
    rw [surfaceNormalProj_def, signedInner_sub_left, signedInner_sub_left, signedInner_smul_left,
      signedInner_smul_left, signedInner_comm ε (fderiv ℝ X z I), ← surfaceMetricE_apply,
      ← surfaceMetricF_apply]; field_simp [hdet]; rw [surfaceMetricDet_apply]; ring
  have hI : signedInner ε (surfaceNormalProj ε X z V) (fderiv ℝ X z I) = 0 := by
    rw [surfaceNormalProj_def, signedInner_sub_left, signedInner_sub_left, signedInner_smul_left,
      signedInner_smul_left, ← surfaceMetricF_apply, ← surfaceMetricG_apply]
    field_simp [hdet]; rw [surfaceMetricDet_apply]; ring
  rw [fderiv_apply_re_im X z v, signedInner_add_right, signedInner_smul_right,
    signedInner_smul_right, h1, hI, mul_zero, mul_zero, add_zero]

/-- When `surfaceMetricDet ε X z ≠ 0`, `surfaceNormalProj` annihilates every tangent vector. -/
theorem surfaceNormalProj_fderiv_eq_zero (hdet : surfaceMetricDet ε X z ≠ 0) (v : ℂ) :
    surfaceNormalProj ε X z (fderiv ℝ X z v) = 0 := by
  have h1 : surfaceNormalProj ε X z (fderiv ℝ X z 1) = 0 := by
    ext i; simp only [surfaceNormalProj_apply, ← surfaceMetricE_apply, ← surfaceMetricF_apply,
      Pi.zero_apply]; field_simp [hdet]; rw [surfaceMetricDet_apply]; ring
  have hI : surfaceNormalProj ε X z (fderiv ℝ X z I) = 0 := by
    ext i; simp only [surfaceNormalProj_apply,
      signedInner_comm ε (fderiv ℝ X z I) (fderiv ℝ X z 1), ← surfaceMetricF_apply,
      ← surfaceMetricG_apply, Pi.zero_apply]; field_simp [hdet]; rw [surfaceMetricDet_apply]; ring
  rw [fderiv_apply_re_im X z v, surfaceNormalProj_add, surfaceNormalProj_smul,
    surfaceNormalProj_smul, h1, hI, smul_zero, smul_zero, add_zero]

/-- Idempotence of `surfaceNormalProj` when `surfaceMetricDet ε X z ≠ 0`. -/
theorem surfaceNormalProj_idem (hdet : surfaceMetricDet ε X z ≠ 0) (V : Fin m → ℝ) :
    surfaceNormalProj ε X z (surfaceNormalProj ε X z V) = surfaceNormalProj ε X z V := by
  have h1 := signedInner_surfaceNormalProj_fderiv_eq_zero hdet V 1
  have hI := signedInner_surfaceNormalProj_fderiv_eq_zero hdet V I
  ext i; simp only [surfaceNormalProj_apply, h1, hI, mul_zero, zero_mul, sub_zero, zero_div]

/-- Characterization of normal vectors as fixed points of `surfaceNormalProj`. -/
theorem surfaceNormalProj_eq_self_iff (hdet : surfaceMetricDet ε X z ≠ 0) {V : Fin m → ℝ} :
    surfaceNormalProj ε X z V = V ↔ ∀ v : ℂ, signedInner ε V (fderiv ℝ X z v) = 0 := by
  refine ⟨fun h v ↦ h ▸ signedInner_surfaceNormalProj_fderiv_eq_zero hdet V v, fun h ↦ ?_⟩
  ext i; simp only [surfaceNormalProj_apply, h 1, h I, mul_zero, zero_mul, sub_zero, zero_div]

/-- When `surfaceMetricDet ε X z ≠ 0`, `surfaceTensionVec ε X z` is normal to `dX_z(ℂ)`. -/
theorem signedInner_surfaceTensionVec_fderiv_eq_zero (hdet : surfaceMetricDet ε X z ≠ 0) (v : ℂ) :
    signedInner ε (surfaceTensionVec ε X z) (fderiv ℝ X z v) = 0 := by
  simp only [surfaceTensionVec_def, surfaceSecondFundForm_def, signedInner_smul_left,
    signedInner_add_left, signedInner_sub_left,
    signedInner_surfaceNormalProj_fderiv_eq_zero hdet _ v]; ring

/-- When `surfaceMetricDet ε X z ≠ 0`, `surfaceMeanCurvatureVec ε X z` is normal to `dX_z(ℂ)`. -/
theorem signedInner_surfaceMeanCurvatureVec_fderiv_eq_zero (hdet : surfaceMetricDet ε X z ≠ 0)
    (v : ℂ) : signedInner ε (surfaceMeanCurvatureVec ε X z) (fderiv ℝ X z v) = 0 := by
  rw [surfaceMeanCurvatureVec_def, signedInner_smul_left,
    signedInner_surfaceTensionVec_fderiv_eq_zero hdet v, mul_zero]

private lemma fderiv_fderiv_apply_eq (hX : ContDiffAt ℝ 2 X z) (v w : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ X y w) z v = fderiv ℝ (fderiv ℝ X) z v w := by
  rw [(hX.hasFDerivAt_fderiv_apply le_rfl w).fderiv]; rfl

/-- Symmetry `II_z(v, w) = II_z(w, v)` of `surfaceSecondFundForm` for `C^2` maps. -/
theorem surfaceSecondFundForm_comm (hX : ContDiffAt ℝ 2 X z) (v w : ℂ) :
    surfaceSecondFundForm ε X z v w = surfaceSecondFundForm ε X z w v := by
  rw [surfaceSecondFundForm_def, surfaceSecondFundForm_def, fderiv_fderiv_apply_eq hX v w,
    fderiv_fderiv_apply_eq hX w v,
    (hX.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq v w]

private lemma surfaceSecondFundForm_diag_eq (hX : ContDiffAt ℝ 2 X z) (v : ℂ) :
    surfaceSecondFundForm ε X z v v = (v.re ^ 2) • surfaceSecondFundForm ε X z 1 1 +
      (2 * v.re * v.im) • surfaceSecondFundForm ε X z 1 I +
      (v.im ^ 2) • surfaceSecondFundForm ε X z I I := by
  have hsymm := (hX.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq I 1
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.real_smul]
  have hexp : fderiv ℝ (fderiv ℝ X) z v v = (v.re ^ 2) • fderiv ℝ (fderiv ℝ X) z 1 1 +
      (2 * v.re * v.im) • fderiv ℝ (fderiv ℝ X) z 1 I +
      (v.im ^ 2) • fderiv ℝ (fderiv ℝ X) z I I := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, add_apply, smul_apply, hsymm]; ext i; simp; ring
  rw [surfaceSecondFundForm_def, fderiv_fderiv_apply_eq hX v v, hexp, surfaceNormalProj_add,
    surfaceNormalProj_add, surfaceNormalProj_smul, surfaceNormalProj_smul, surfaceNormalProj_smul,
    ← fderiv_fderiv_apply_eq hX 1 1, ← fderiv_fderiv_apply_eq hX 1 I,
    ← fderiv_fderiv_apply_eq hX I I]; rfl

private lemma orthonormal_adjugate {e₁ e₂ : ℂ} (he₁ : surfaceInducedMetric ε X z e₁ e₁ = 1)
    (he₂ : surfaceInducedMetric ε X z e₂ e₂ = 1) (horth : surfaceInducedMetric ε X z e₁ e₂ = 0) :
    let d := e₁.re * e₂.im - e₁.im * e₂.re
    e₁.im ^ 2 + e₂.im ^ 2 = d ^ 2 * surfaceMetricE ε X z ∧
      e₁.re ^ 2 + e₂.re ^ 2 = d ^ 2 * surfaceMetricG ε X z ∧
      e₁.re * e₁.im + e₂.re * e₂.im = -(d ^ 2 * surfaceMetricF ε X z) ∧
      0 < d ^ 2 ∧ 0 < e₁.im ^ 2 + e₂.im ^ 2 ∧ d ^ 2 = d ^ 4 * surfaceMetricDet ε X z := by
  intro d; dsimp only [d]; rw [surfaceInducedMetric_eq] at he₁ he₂ horth
  have hb : e₁.im ^ 2 + e₂.im ^ 2 = (e₁.re * e₂.im - e₁.im * e₂.re) ^ 2 * surfaceMetricE ε X z := by
    linear_combination -(e₂.im ^ 2 * he₁ - 2 * e₁.im * e₂.im * horth + e₁.im ^ 2 * he₂)
  have ha : e₁.re ^ 2 + e₂.re ^ 2 = (e₁.re * e₂.im - e₁.im * e₂.re) ^ 2 * surfaceMetricG ε X z := by
    linear_combination -(e₂.re ^ 2 * he₁ - 2 * e₁.re * e₂.re * horth + e₁.re ^ 2 * he₂)
  have hab : e₁.re * e₁.im + e₂.re * e₂.im =
      -((e₁.re * e₂.im - e₁.im * e₂.re) ^ 2 * surfaceMetricF ε X z) := by
    linear_combination -(e₂.re * e₂.im * he₁ - (e₁.re * e₂.im + e₁.im * e₂.re) * horth +
      e₁.re * e₁.im * he₂)
  have hd0 : e₁.re * e₂.im - e₁.im * e₂.re ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_mul] at hb ha
    have h1 : e₁.re = 0 := by nlinarith [sq_nonneg e₁.re, sq_nonneg e₂.re]
    have h2 : e₁.im = 0 := by nlinarith [sq_nonneg e₁.im, sq_nonneg e₂.im]
    rw [h1, h2] at he₁; norm_num at he₁
  have hlagr : (e₁.im ^ 2 + e₂.im ^ 2) * (e₁.re ^ 2 + e₂.re ^ 2) -
      (e₁.re * e₁.im + e₂.re * e₂.im) ^ 2 = (e₁.re * e₂.im - e₁.im * e₂.re) ^ 2 := by ring
  have hd2 := sq_pos_of_ne_zero hd0
  exact ⟨hb, ha, hab, hd2, by
    nlinarith [sq_nonneg (e₁.re * e₁.im + e₂.re * e₂.im), sq_nonneg e₁.re, sq_nonneg e₂.re],
    by rw [← hlagr, hb, ha, hab, surfaceMetricDet_apply]; ring⟩

/-- Existence of a `surfaceInducedMetric`-orthonormal frame forces a spacelike immersion. -/
theorem isSpacelikeImmersionAt_of_orthonormal {e₁ e₂ : ℂ} (hX : DifferentiableAt ℝ X z)
    (he₁ : surfaceInducedMetric ε X z e₁ e₁ = 1) (he₂ : surfaceInducedMetric ε X z e₂ e₂ = 1)
    (horth : surfaceInducedMetric ε X z e₁ e₂ = 0) : IsSpacelikeImmersionAt ε X z := by
  rcases orthonormal_adjugate he₁ he₂ horth with ⟨hb, _, _, hd2, hbib, hdet_id⟩
  exact ⟨hX, by nlinarith, by nlinarith [sq_pos_of_pos hd2]⟩

/-- Coordinate-free orthonormal-basis trace formula `τ(X)(z) = II_z(e₁, e₁) + II_z(e₂, e₂)`. -/
theorem surfaceTensionVec_eq_add_of_orthonormal {e₁ e₂ : ℂ} (hX : ContDiffAt ℝ 2 X z)
    (he₁ : surfaceInducedMetric ε X z e₁ e₁ = 1) (he₂ : surfaceInducedMetric ε X z e₂ e₂ = 1)
    (horth : surfaceInducedMetric ε X z e₁ e₂ = 0) :
    surfaceTensionVec ε X z =
      surfaceSecondFundForm ε X z e₁ e₁ + surfaceSecondFundForm ε X z e₂ e₂ := by
  have hdet := (isSpacelikeImmersionAt_of_orthonormal (hX.differentiableAt (by decide))
    he₁ he₂ horth).2.2.ne'
  rcases orthonormal_adjugate he₁ he₂ horth with ⟨hb, ha, hab, hd2, _, hdet_id⟩
  have hd_inv : (e₁.re * e₂.im - e₁.im * e₂.re) ^ 2 = (surfaceMetricDet ε X z)⁻¹ := by
    apply mul_right_cancel₀ hdet; rw [inv_mul_cancel₀ hdet]
    apply mul_left_cancel₀ hd2.ne'; linear_combination -hdet_id
  rw [surfaceSecondFundForm_diag_eq hX e₁, surfaceSecondFundForm_diag_eq hX e₂]
  ext i; simp only [surfaceTensionVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hd_inv]
  linear_combination -(surfaceSecondFundForm ε X z 1 1 i * ha +
    2 * surfaceSecondFundForm ε X z 1 I i * hab + surfaceSecondFundForm ε X z I I i * hb)
end ExtrinsicProps

private lemma fderiv_signedInner_apply {m : ℕ} (ε : Fin m → ℝ) {u v : ℂ → Fin m → ℝ}
    {u' v' : ℂ →L[ℝ] (Fin m → ℝ)} {z : ℂ} (hu : HasFDerivAt u u' z) (hv : HasFDerivAt v v' z)
    (d : ℂ) : fderiv ℝ (fun y ↦ signedInner ε (u y) (v y)) z d =
      signedInner ε (u' d) (v z) + signedInner ε (u z) (v' d) := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin m, ε i * (u y i * v y i))
      (∑ i : Fin m, ε i • (u z i • (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin m ↦ ℝ) i).comp v' +
        v z i • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp u')) z :=
    HasFDerivAt.fun_sum fun i _ ↦ by
      let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i
      exact ((p.hasFDerivAt.comp z hu).fun_mul (p.hasFDerivAt.comp z hv)).const_mul (ε i)
  have h := hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ by
      change signedInner ε (u y) (v y) = ∑ i : Fin m, ε i * (u y i * v y i)
      simp only [signedInner_apply, mul_assoc])
  rw [h.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, signedInner_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

section IsothermalLaplacian
variable {m : ℕ} {ε : Fin m → ℝ} {Ω : Set ℂ} {X : ℂ → Fin m → ℝ} {z : ℂ}
/-- On an open conformal domain `Ω`, `X_{uu} + X_{vv}` is `ε`-orthogonal to `fderiv ℝ X z v`. -/
theorem signedInner_laplacian_fderiv_eq_zero_of_conformal (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ 2 X Ω) (hconf : ∀ w ∈ Ω, IsConformalPatchAt ε X w) (hz : z ∈ Ω) (v : ℂ) :
    signedInner ε (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I) (fderiv ℝ X z v) = 0 := by
  have hnhds : Ω ∈ nhds z := hΩ.mem_nhds hz
  have hXz : ContDiffAt ℝ 2 X z := hX.contDiffAt hnhds
  have hu := hXz.hasFDerivAt_fderiv_apply le_rfl (1 : ℂ)
  have hw := hXz.hasFDerivAt_fderiv_apply le_rfl I
  have hsymm : fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z I = fderiv ℝ (fun w ↦ fderiv ℝ X w I) z 1 := by
    rw [fderiv_fderiv_apply_eq hXz I 1, fderiv_fderiv_apply_eq hXz 1 I,
      (hXz.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq I 1]
  have hEG_ev : (fun w ↦ signedInner ε (fderiv ℝ X w 1) (fderiv ℝ X w 1)) =ᶠ[nhds z]
      fun w ↦ signedInner ε (fderiv ℝ X w I) (fderiv ℝ X w I) :=
    Filter.eventually_of_mem hnhds fun w hw' ↦ (hconf w hw').2.1
  have hF_ev : (fun w ↦ signedInner ε (fderiv ℝ X w 1) (fderiv ℝ X w I)) =ᶠ[nhds z] 0 :=
    Filter.eventually_of_mem hnhds fun w hw' ↦ (hconf w hw').2.2
  have hdiff_EG : ∀ d : ℂ,
      signedInner ε (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z d) (fderiv ℝ X z 1) =
        signedInner ε (fderiv ℝ (fun w ↦ fderiv ℝ X w I) z d) (fderiv ℝ X z I) := fun d ↦ by
    have h0 : fderiv ℝ (fun w ↦ signedInner ε (fderiv ℝ X w 1) (fderiv ℝ X w 1)) z d =
        fderiv ℝ (fun w ↦ signedInner ε (fderiv ℝ X w I) (fderiv ℝ X w I)) z d := by
      rw [hEG_ev.fderiv_eq]
    rw [fderiv_signedInner_apply ε hu hu d, fderiv_signedInner_apply ε hw hw d] at h0
    simp only [ContinuousLinearMap.flip_apply, ← fderiv_fderiv_apply_eq hXz,
      signedInner_comm ε (fderiv ℝ X z 1), signedInner_comm ε (fderiv ℝ X z I)] at h0; linarith
  have hdiff_F : ∀ d : ℂ,
      signedInner ε (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z d) (fderiv ℝ X z I) +
        signedInner ε (fderiv ℝ X z 1) (fderiv ℝ (fun w ↦ fderiv ℝ X w I) z d) = 0 := fun d ↦ by
    have h0 : fderiv ℝ (fun w ↦ signedInner ε (fderiv ℝ X w 1) (fderiv ℝ X w I)) z d = 0 := by
      rw [hF_ev.fderiv_eq]; simp
    rw [fderiv_signedInner_apply ε hu hw d] at h0
    simpa only [ContinuousLinearMap.flip_apply, ← fderiv_fderiv_apply_eq hXz] using h0
  have h1 := hdiff_EG 1; have h2 := hdiff_EG I; have h3 := hdiff_F 1; have h4 := hdiff_F I
  rw [hsymm] at h2 h4
  have horth1 : signedInner ε (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I) (fderiv ℝ X z 1) = 0 := by
    rw [signedInner_add_left, signedInner_comm ε (fderiv ℝ X z 1)] at *
    linarith [signedInner_comm ε (fderiv ℝ (fun w ↦ fderiv ℝ X w I) z 1) (fderiv ℝ X z I)]
  have horthI : signedInner ε (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I) (fderiv ℝ X z I) = 0 := by
    rw [signedInner_add_left]
    linarith [signedInner_comm ε (fderiv ℝ X z 1) (fderiv ℝ (fun w ↦ fderiv ℝ X w I) z 1)]
  rw [fderiv_apply_re_im X z v, signedInner_add_right, signedInner_smul_right,
    signedInner_smul_right, horth1, horthI, mul_zero, mul_zero, add_zero]

/-- On an open conformal domain `Ω`, `surfaceNormalProj` fixes `X_{uu} + X_{vv}`. -/
theorem surfaceNormalProj_laplacian_of_conformal (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 2 X Ω)
    (hconf : ∀ w ∈ Ω, IsConformalPatchAt ε X w) (hz : z ∈ Ω) :
    surfaceNormalProj ε X z (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I) =
      fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I := by
  have horth := signedInner_laplacian_fderiv_eq_zero_of_conformal hΩ hX hconf hz
  ext i; simp only [surfaceNormalProj_apply, horth 1, horth I, mul_zero, zero_mul, sub_zero,
    zero_div]

/-- Isothermal Laplace--Beltrami identity `τ(X)(z) = E(z)⁻¹ • (X_{uu}(z) + X_{vv}(z))`. -/
theorem surfaceTensionVec_eq_inv_smul_laplacian_of_conformal (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ 2 X Ω) (hconf : ∀ w ∈ Ω, IsConformalPatchAt ε X w) (hz : z ∈ Ω)
    (hE : 0 < surfaceMetricE ε X z) : surfaceTensionVec ε X z = (surfaceMetricE ε X z)⁻¹ •
      (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I) := by
  have hc := hconf z hz; have hE0 : surfaceMetricE ε X z ≠ 0 := hE.ne'
  rw [surfaceTensionVec_def, hc.surfaceMetricDet_eq_sq, ← hc.2.1, hc.2.2, mul_zero, zero_smul,
    sub_zero, ← smul_add, surfaceSecondFundForm_def, surfaceSecondFundForm_def,
    ← surfaceNormalProj_add, surfaceNormalProj_laplacian_of_conformal hΩ hX hconf hz, smul_smul]
  congr 1; field_simp
end IsothermalLaplacian
end SecondFundamentalForm

/-! ### 3. Marginally Trapped Immersions and Affine Pseudo-Orthogonal Congruence -/
section MarginallyTrappedAndIsometries
section MarginallyTrappedDefs
variable {m : ℕ} (ε : Fin m → ℝ) (Ω : Set ℂ) (X : ℂ → Fin m → ℝ) (z : ℂ)
/-- Pointwise marginally trapped (null mean curvature) immersion predicate at `z`. -/
def IsMarginallyTrappedAt : Prop :=
  IsSpacelikeImmersionAt ε X z ∧
    signedInner ε (surfaceTensionVec ε X z) (surfaceTensionVec ε X z) = 0

/-- Domain-wise `C^2` marginally trapped immersion predicate on `Ω ⊆ ℂ`. -/
def IsMarginallyTrappedOn : Prop := ContDiffOn ℝ 2 X Ω ∧ ∀ z ∈ Ω, IsMarginallyTrappedAt ε X z

theorem isMarginallyTrappedAt_def : IsMarginallyTrappedAt ε X z = (IsSpacelikeImmersionAt ε X z ∧
    signedInner ε (surfaceTensionVec ε X z) (surfaceTensionVec ε X z) = 0) := by rfl

theorem isMarginallyTrappedOn_def : IsMarginallyTrappedOn ε Ω X =
    (ContDiffOn ℝ 2 X Ω ∧ ∀ z ∈ Ω, IsMarginallyTrappedAt ε X z) := by rfl
end MarginallyTrappedDefs

section MarginallyTrappedProps
variable {m : ℕ} {ε : Fin m → ℝ} {Ω : Set ℂ} {X : ℂ → Fin m → ℝ} {z : ℂ}
@[simp, grind =] theorem isMarginallyTrappedAt_iff : IsMarginallyTrappedAt ε X z ↔
    IsSpacelikeImmersionAt ε X z ∧
      signedInner ε (surfaceTensionVec ε X z) (surfaceTensionVec ε X z) = 0 := by rfl

theorem isMarginallyTrappedOn_iff : IsMarginallyTrappedOn ε Ω X ↔
    ContDiffOn ℝ 2 X Ω ∧ ∀ z ∈ Ω, IsMarginallyTrappedAt ε X z := by rfl

/-- Every marginally trapped immersion on `Ω` is a spacelike immersion on `Ω`. -/
theorem IsMarginallyTrappedOn.isSpacelikeImmersionOn (h : IsMarginallyTrappedOn ε Ω X) :
    IsSpacelikeImmersionOn ε Ω X := ⟨h.1, fun z hz ↦ (h.2 z hz).1⟩

/-- Equivalence of `IsMarginallyTrappedAt` with nullity of `surfaceMeanCurvatureVec`. -/
theorem isMarginallyTrappedAt_iff_surfaceMeanCurvatureVec : IsMarginallyTrappedAt ε X z ↔
    IsSpacelikeImmersionAt ε X z ∧
      signedInner ε (surfaceMeanCurvatureVec ε X z) (surfaceMeanCurvatureVec ε X z) = 0 := by
  rw [isMarginallyTrappedAt_iff, surfaceMeanCurvatureVec_def, signedInner_smul_left,
    signedInner_smul_right]
  exact and_congr_right' ⟨fun h ↦ by rw [h]; ring, fun h ↦ by linarith⟩

/-- Non-vanishing of `surfaceMeanCurvatureVec` iff `surfaceTensionVec` is nonzero. -/
theorem surfaceMeanCurvatureVec_ne_zero_iff :
    surfaceMeanCurvatureVec ε X z ≠ 0 ↔ surfaceTensionVec ε X z ≠ 0 := by
  rw [surfaceMeanCurvatureVec_def, smul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by norm_num, h⟩⟩

/-- Isothermal characterization of marginally trapped immersions on open `Ω`. -/
theorem isMarginallyTrappedOn_iff_of_isConformalSpacelikeOn (hΩ : IsOpen Ω)
    (hX : IsConformalSpacelikeOn ε Ω X) : IsMarginallyTrappedOn ε Ω X ↔ ∀ z ∈ Ω,
      signedInner ε (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I)
        (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 +
          fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I) = 0 := by
  refine ⟨fun ⟨_, hmt⟩ z hz ↦ ?_, fun hnull ↦ ⟨hX.1, fun z hz ↦ ?_⟩⟩
  · have hτ := surfaceTensionVec_eq_inv_smul_laplacian_of_conformal hΩ hX.1
      (fun w hw ↦ (hX.2 w hw).1) hz (hX.2 z hz).2
    have h0 := (hmt z hz).2; rw [hτ, signedInner_smul_left, signedInner_smul_right] at h0
    have hE0 : (surfaceMetricE ε X z)⁻¹ ≠ 0 := inv_ne_zero (hX.2 z hz).2.ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hE0)).resolve_left hE0
  · refine ⟨(hX.2 z hz).1.isSpacelikeImmersionAt_of_pos (hX.2 z hz).2, ?_⟩
    rw [surfaceTensionVec_eq_inv_smul_laplacian_of_conformal hΩ hX.1
      (fun w hw ↦ (hX.2 w hw).1) hz (hX.2 z hz).2, signedInner_smul_left,
      signedInner_smul_right, hnull z hz, mul_zero, mul_zero]
end MarginallyTrappedProps

section AffineCongruence
variable {m : ℕ} {ε : Fin m → ℝ} (hε : IsCausalSignVec ε)
  {L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)} (hL : ∀ u v, signedInner ε (L u) (L v) = signedInner ε u v)
  (b : Fin m → ℝ) (X : ℂ → Fin m → ℝ)
private noncomputable def pseudoOrthogonalCLE : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
  have hinj : Function.Injective L := fun u v huv ↦
    sub_eq_zero.mp (eq_zero_of_forall_signedInner hε fun w ↦ by
      rw [← hL (u - v) w, map_sub, huv, sub_self, signedInner_zero_left])
  (LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)
    |>.toContinuousLinearEquiv

include hε hL
private lemma fderiv_affine_isometry (z v : ℂ) :
    fderiv ℝ (fun w ↦ L (X w) + b) z v = L (fderiv ℝ X z v) := by
  let e := pseudoOrthogonalCLE hε hL
  change fderiv ℝ (fun w ↦ (e ∘ X) w + b) z v = L (fderiv ℝ X z v)
  rw [fderiv_add_const, e.comp_fderiv]; rfl

private lemma fderiv_fderiv_affine_isometry (z v w : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ L (X x) + b) y w) z v =
      L (fderiv ℝ (fun y ↦ fderiv ℝ X y w) z v) := by
  let e := pseudoOrthogonalCLE hε hL
  have hfn : (fun y ↦ fderiv ℝ (fun x ↦ L (X x) + b) y w) = e ∘ fun y ↦ fderiv ℝ X y w :=
    funext fun y ↦ fderiv_affine_isometry hε hL b X y w
  rw [hfn, e.comp_fderiv]; rfl

private lemma differentiableAt_affine_isometry_iff (z : ℂ) :
    DifferentiableAt ℝ (fun w ↦ L (X w) + b) z ↔ DifferentiableAt ℝ X z := by
  let e := pseudoOrthogonalCLE hε hL
  refine ⟨fun h ↦ ?_, fun h ↦ (e.differentiableAt.comp z h).add (differentiableAt_const b)⟩
  have hfn : X = e.symm ∘ fun w ↦ (L (X w) + b) - b := funext fun w ↦ by
    change X w = e.symm (e (X w) + b - b)
    rw [add_sub_cancel_right, e.symm_apply_apply]
  rw [hfn]; exact e.symm.differentiableAt.comp z (h.sub (differentiableAt_const b))

private lemma contDiffOn_affine_isometry_iff (Ω : Set ℂ) :
    ContDiffOn ℝ 2 (fun w ↦ L (X w) + b) Ω ↔ ContDiffOn ℝ 2 X Ω := by
  let e := pseudoOrthogonalCLE hε hL
  refine ⟨fun h ↦ ?_, fun h ↦ (e.contDiff.comp_contDiffOn h).add contDiffOn_const⟩
  have hfn : X = e.symm ∘ fun w ↦ (L (X w) + b) - b := funext fun w ↦ by
    change X w = e.symm (e (X w) + b - b)
    rw [add_sub_cancel_right, e.symm_apply_apply]
  rw [hfn]; exact e.symm.contDiff.comp_contDiffOn (h.sub contDiffOn_const)

/-- Affine pseudo-orthogonal congruence invariance of `surfaceInducedMetric`. -/
theorem surfaceInducedMetric_affine_isometry (z v w : ℂ) :
    surfaceInducedMetric ε (fun x ↦ L (X x) + b) z v w = surfaceInducedMetric ε X z v w := by
  rw [surfaceInducedMetric_apply, fderiv_affine_isometry hε hL, fderiv_affine_isometry hε hL, hL]
  rfl

theorem surfaceMetricE_affine_isometry (z : ℂ) :
    surfaceMetricE ε (fun x ↦ L (X x) + b) z = surfaceMetricE ε X z :=
  surfaceInducedMetric_affine_isometry hε hL b X z 1 1

theorem surfaceMetricF_affine_isometry (z : ℂ) :
    surfaceMetricF ε (fun x ↦ L (X x) + b) z = surfaceMetricF ε X z :=
  surfaceInducedMetric_affine_isometry hε hL b X z 1 I

theorem surfaceMetricG_affine_isometry (z : ℂ) :
    surfaceMetricG ε (fun x ↦ L (X x) + b) z = surfaceMetricG ε X z :=
  surfaceInducedMetric_affine_isometry hε hL b X z I I

theorem surfaceMetricDet_affine_isometry (z : ℂ) :
    surfaceMetricDet ε (fun x ↦ L (X x) + b) z = surfaceMetricDet ε X z := by
  simp only [surfaceMetricDet_apply, surfaceMetricE_affine_isometry hε hL,
    surfaceMetricF_affine_isometry hε hL, surfaceMetricG_affine_isometry hε hL]

/-- Affine pseudo-orthogonal congruence invariance of `IsSpacelikeImmersionAt`. -/
theorem isSpacelikeImmersionAt_affine_isometry_iff (z : ℂ) :
    IsSpacelikeImmersionAt ε (fun x ↦ L (X x) + b) z ↔ IsSpacelikeImmersionAt ε X z := by
  simp only [isSpacelikeImmersionAt_iff, differentiableAt_affine_isometry_iff hε hL,
    surfaceMetricE_affine_isometry hε hL, surfaceMetricDet_affine_isometry hε hL]

/-- Affine pseudo-orthogonal congruence invariance of `IsConformalPatchAt`. -/
theorem isConformalPatchAt_affine_isometry_iff (z : ℂ) :
    IsConformalPatchAt ε (fun x ↦ L (X x) + b) z ↔ IsConformalPatchAt ε X z := by
  simp only [isConformalPatchAt_iff, differentiableAt_affine_isometry_iff hε hL,
    surfaceMetricE_affine_isometry hε hL, surfaceMetricF_affine_isometry hε hL,
    surfaceMetricG_affine_isometry hε hL]

/-- Affine pseudo-orthogonal congruence invariance of `IsConformalSpacelikeOn`. -/
theorem isConformalSpacelikeOn_affine_isometry_iff (Ω : Set ℂ) :
    IsConformalSpacelikeOn ε Ω (fun x ↦ L (X x) + b) ↔ IsConformalSpacelikeOn ε Ω X := by
  simp only [isConformalSpacelikeOn_iff, contDiffOn_affine_isometry_iff hε hL,
    isConformalPatchAt_affine_isometry_iff hε hL, surfaceMetricE_affine_isometry hε hL]

/-- Equivariance of `surfaceNormalProj` under affine pseudo-orthogonal congruences. -/
theorem surfaceNormalProj_affine_isometry (z : ℂ) (V : Fin m → ℝ) :
    surfaceNormalProj ε (fun x ↦ L (X x) + b) z (L V) = L (surfaceNormalProj ε X z V) := by
  simp only [surfaceNormalProj_def, map_sub, map_smul, surfaceMetricE_affine_isometry hε hL,
    surfaceMetricF_affine_isometry hε hL, surfaceMetricG_affine_isometry hε hL,
    surfaceMetricDet_affine_isometry hε hL, fderiv_affine_isometry hε hL, hL]

/-- Equivariance of `surfaceSecondFundForm` under affine pseudo-orthogonal congruences. -/
theorem surfaceSecondFundForm_affine_isometry (z v w : ℂ) :
    surfaceSecondFundForm ε (fun x ↦ L (X x) + b) z v w =
      L (surfaceSecondFundForm ε X z v w) := by
  rw [surfaceSecondFundForm_def, surfaceSecondFundForm_def, fderiv_fderiv_affine_isometry hε hL,
    surfaceNormalProj_affine_isometry hε hL]

/-- Equivariance of `surfaceTensionVec` under affine pseudo-orthogonal congruences. -/
theorem surfaceTensionVec_affine_isometry (z : ℂ) :
    surfaceTensionVec ε (fun x ↦ L (X x) + b) z = L (surfaceTensionVec ε X z) := by
  simp only [surfaceTensionVec_def, surfaceMetricE_affine_isometry hε hL,
    surfaceMetricF_affine_isometry hε hL, surfaceMetricG_affine_isometry hε hL,
    surfaceMetricDet_affine_isometry hε hL, surfaceSecondFundForm_affine_isometry hε hL,
    map_smul, map_add, map_sub]

/-- Equivariance of `surfaceMeanCurvatureVec` under affine pseudo-orthogonal congruences. -/
theorem surfaceMeanCurvatureVec_affine_isometry (z : ℂ) :
    surfaceMeanCurvatureVec ε (fun x ↦ L (X x) + b) z = L (surfaceMeanCurvatureVec ε X z) := by
  simp only [surfaceMeanCurvatureVec_def, surfaceTensionVec_affine_isometry hε hL, map_smul]

/-- Invariance of `IsMarginallyTrappedAt` under affine pseudo-orthogonal congruences. -/
theorem isMarginallyTrappedAt_affine_isometry_iff (z : ℂ) :
    IsMarginallyTrappedAt ε (fun x ↦ L (X x) + b) z ↔ IsMarginallyTrappedAt ε X z := by
  simp only [isMarginallyTrappedAt_iff, isSpacelikeImmersionAt_affine_isometry_iff hε hL,
    surfaceTensionVec_affine_isometry hε hL, hL]

/-- Invariance of `IsMarginallyTrappedOn` under affine pseudo-orthogonal congruences. -/
theorem isMarginallyTrappedOn_affine_isometry_iff (Ω : Set ℂ) :
    IsMarginallyTrappedOn ε Ω (fun x ↦ L (X x) + b) ↔ IsMarginallyTrappedOn ε Ω X := by
  simp only [isMarginallyTrappedOn_iff, contDiffOn_affine_isometry_iff hε hL,
    isMarginallyTrappedAt_affine_isometry_iff hε hL]
end AffineCongruence

/-- Equivariance of `surfaceTensionVec` in `ℝ_1^4` under `IsLorentz31Transformation`. -/
theorem IsLorentz31Transformation.surfaceTensionVec_eq {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hL : IsLorentz31Transformation L) (b : Fin 4 → ℝ) (X : ℂ → Fin 4 → ℝ) (z : ℂ) :
    surfaceTensionVec minkowski31Sign (fun x ↦ L (X x) + b) z =
      L (surfaceTensionVec minkowski31Sign X z) :=
  surfaceTensionVec_affine_isometry isCausalSignVec_minkowski31Sign hL b X z

/-- Invariance of `IsMarginallyTrappedOn` in `ℝ_1^4` under `IsLorentz31Isometry`. -/
theorem isMarginallyTrappedOn_comp_lorentz31Isometry_iff {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsLorentz31Isometry f) (Ω : Set ℂ) (X : ℂ → Fin 4 → ℝ) :
    IsMarginallyTrappedOn minkowski31Sign Ω (f ∘ X) ↔
      IsMarginallyTrappedOn minkowski31Sign Ω X := by
  rcases hf with ⟨L, b, hL, hfb⟩
  rw [show f ∘ X = fun x ↦ L (X x) + b from funext fun x ↦ hfb (X x)]
  exact isMarginallyTrappedOn_affine_isometry_iff isCausalSignVec_minkowski31Sign hL b X Ω
end MarginallyTrappedAndIsometries

/-! ### 4. Quadric Hypersurface Mean Curvature and Explicit `ℝ_1^4` Witnesses -/
section QuadricAndWitnesses
section QuadricDefs
variable {m : ℕ} (ε : Fin m → ℝ) (κ : ℝ) (X : ℂ → Fin m → ℝ) (z : ℂ)
/-- Intrinsic mean curvature vector `H_Q(z) = H(z) + κ X(z)` in `{p ∈ ℝ^m | ⟨p, p⟩_ε = κ}`. -/
noncomputable def surfaceQuadricMeanCurvatureVec : Fin m → ℝ :=
  surfaceMeanCurvatureVec ε X z + κ • X z

theorem surfaceQuadricMeanCurvatureVec_def :
    surfaceQuadricMeanCurvatureVec ε κ X z = surfaceMeanCurvatureVec ε X z + κ • X z := by rfl

@[simp, grind =] theorem surfaceQuadricMeanCurvatureVec_apply (i : Fin m) :
    surfaceQuadricMeanCurvatureVec ε κ X z i =
      surfaceMeanCurvatureVec ε X z i + κ * X z i := by rfl
end QuadricDefs

section QuadricProps
variable {m : ℕ} {ε : Fin m → ℝ} {Ω : Set ℂ} {κ : ℝ} {X : ℂ → Fin m → ℝ} {z : ℂ}
/-- Along a differentiable map into `⟨X, X⟩_ε = κ` on open `Ω`, `X z` is normal to `dX_z(ℂ)`. -/
theorem signedInner_self_fderiv_eq_zero_of_quadric (hΩ : IsOpen Ω)
    (hquad : ∀ w ∈ Ω, signedInner ε (X w) (X w) = κ) (hz : z ∈ Ω) (hX : DifferentiableAt ℝ X z)
    (v : ℂ) : signedInner ε (X z) (fderiv ℝ X z v) = 0 := by
  have hev : (fun w ↦ signedInner ε (X w) (X w)) =ᶠ[nhds z] fun _ ↦ κ :=
    Filter.eventually_of_mem (hΩ.mem_nhds hz) hquad
  have h0 : fderiv ℝ (fun w ↦ signedInner ε (X w) (X w)) z v = 0 := by rw [hev.fderiv_eq]; simp
  rw [fderiv_signedInner_apply ε hX.hasFDerivAt hX.hasFDerivAt v,
    signedInner_comm ε (fderiv ℝ X z v)] at h0; linarith

/-- For a `C^2` spacelike immersion into `⟨X, X⟩_ε = κ` on open `Ω`, `⟨X z, H(z)⟩_ε = -1`. -/
theorem signedInner_self_surfaceMeanCurvatureVec_of_quadric (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ 2 X Ω) (hquad : ∀ w ∈ Ω, signedInner ε (X w) (X w) = κ) (hz : z ∈ Ω)
    (hsp : IsSpacelikeImmersionAt ε X z) :
    signedInner ε (X z) (surfaceMeanCurvatureVec ε X z) = -1 := by
  have hnhds : Ω ∈ nhds z := hΩ.mem_nhds hz
  have hXz : ContDiffAt ℝ 2 X z := hX.contDiffAt hnhds
  have horth_z := signedInner_self_fderiv_eq_zero_of_quadric hΩ hquad hz hsp.1
  have hII : ∀ v w : ℂ, signedInner ε (X z) (surfaceSecondFundForm ε X z v w) =
      -surfaceInducedMetric ε X z v w := fun v w ↦ by
    have hev : (fun y ↦ signedInner ε (X y) (fderiv ℝ X y w)) =ᶠ[nhds z] 0 :=
      Filter.eventually_of_mem hnhds fun y hy ↦
        signedInner_self_fderiv_eq_zero_of_quadric hΩ hquad hy
          ((hX.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by decide)) w
    have h0 : fderiv ℝ (fun y ↦ signedInner ε (X y) (fderiv ℝ X y w)) z v = 0 := by
      rw [hev.fderiv_eq]; simp
    rw [fderiv_signedInner_apply ε hsp.1.hasFDerivAt (hXz.hasFDerivAt_fderiv_apply le_rfl w) v,
      ContinuousLinearMap.flip_apply, ← fderiv_fderiv_apply_eq hXz v w] at h0
    simp only [surfaceSecondFundForm_def, surfaceNormalProj_def, signedInner_sub_right,
      signedInner_smul_right, horth_z 1, horth_z I, mul_zero, sub_zero, surfaceInducedMetric_apply]
    linarith
  have hdet := hsp.2.2.ne'
  simp only [surfaceMeanCurvatureVec_def, surfaceTensionVec_def, signedInner_smul_right,
    signedInner_add_right, signedInner_sub_right, hII 1 1, hII 1 I, hII I I,
    surfaceInducedMetric_apply, ← surfaceMetricE_apply, ← surfaceMetricF_apply,
    ← surfaceMetricG_apply]
  field_simp [hdet]; rw [surfaceMetricDet_apply]; ring

/-- Tangency `⟨X z, H_Q(z)⟩_ε = 0` of `surfaceQuadricMeanCurvatureVec` when `κ^2 = 1`. -/
theorem signedInner_self_surfaceQuadricMeanCurvatureVec_eq_zero (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ 2 X Ω) (hκ : κ ^ 2 = 1) (hquad : ∀ w ∈ Ω, signedInner ε (X w) (X w) = κ)
    (hz : z ∈ Ω) (hsp : IsSpacelikeImmersionAt ε X z) :
    signedInner ε (X z) (surfaceQuadricMeanCurvatureVec ε κ X z) = 0 := by
  rw [surfaceQuadricMeanCurvatureVec_def, signedInner_add_right, signedInner_smul_right,
    signedInner_self_surfaceMeanCurvatureVec_of_quadric hΩ hX hquad hz hsp, hquad z hz]
  linear_combination hκ

/-- Normalcy `⟨H_Q(z), dX_z(v)⟩_ε = 0` inside `⟨X, X⟩_ε = κ`. -/
theorem signedInner_surfaceQuadricMeanCurvatureVec_fderiv_eq_zero (hΩ : IsOpen Ω)
    (hquad : ∀ w ∈ Ω, signedInner ε (X w) (X w) = κ) (hz : z ∈ Ω)
    (hsp : IsSpacelikeImmersionAt ε X z) (v : ℂ) :
    signedInner ε (surfaceQuadricMeanCurvatureVec ε κ X z) (fderiv ℝ X z v) = 0 := by
  rw [surfaceQuadricMeanCurvatureVec_def, signedInner_add_left, signedInner_smul_left,
    signedInner_surfaceMeanCurvatureVec_fderiv_eq_zero hsp.2.2.ne' v,
    signedInner_self_fderiv_eq_zero_of_quadric hΩ hquad hz hsp.1 v, mul_zero, add_zero]

/-- Umbilical squared-norm decomposition `⟨H_Q(z), H_Q(z)⟩_ε = ⟨H(z), H(z)⟩_ε - κ` (`κ^2 = 1`). -/
theorem signedInner_surfaceQuadricMeanCurvatureVec_self (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 2 X Ω)
    (hκ : κ ^ 2 = 1) (hquad : ∀ w ∈ Ω, signedInner ε (X w) (X w) = κ) (hz : z ∈ Ω)
    (hsp : IsSpacelikeImmersionAt ε X z) :
    signedInner ε (surfaceQuadricMeanCurvatureVec ε κ X z)
        (surfaceQuadricMeanCurvatureVec ε κ X z) =
      signedInner ε (surfaceMeanCurvatureVec ε X z) (surfaceMeanCurvatureVec ε X z) - κ := by
  have hXH := signedInner_self_surfaceMeanCurvatureVec_of_quadric hΩ hX hquad hz hsp
  have hHX : signedInner ε (surfaceMeanCurvatureVec ε X z) (X z) = -1 := by rwa [signedInner_comm]
  simp only [surfaceQuadricMeanCurvatureVec_def, signedInner_add_left, signedInner_add_right,
    signedInner_smul_left, signedInner_smul_right, hXH, hHX, hquad z hz]
  linear_combination κ * hκ

/-- A `C^2` spacelike surface in `⟨X, X⟩_ε = κ` (`κ^2 = 1`) is marginally trapped at `z` iff
`⟨H_Q(z), H_Q(z)⟩_ε = -κ`. -/
theorem isMarginallyTrappedAt_iff_quadric (hΩ : IsOpen Ω) (hX : ContDiffOn ℝ 2 X Ω)
    (hκ : κ ^ 2 = 1) (hquad : ∀ w ∈ Ω, signedInner ε (X w) (X w) = κ) (hz : z ∈ Ω)
    (hsp : IsSpacelikeImmersionAt ε X z) : IsMarginallyTrappedAt ε X z ↔
      signedInner ε (surfaceQuadricMeanCurvatureVec ε κ X z)
        (surfaceQuadricMeanCurvatureVec ε κ X z) = -κ := by
  rw [isMarginallyTrappedAt_iff_surfaceMeanCurvatureVec,
    signedInner_surfaceQuadricMeanCurvatureVec_self hΩ hX hκ hquad hz hsp]
  exact ⟨fun ⟨_, h0⟩ ↦ by linarith, fun h ↦ ⟨hsp, by linarith⟩⟩
end QuadricProps

/-- Flat horizontal plane `z ↦ (Re z, Im z, 0, 0)` in `ℝ_1^4`. -/
def flatPlane31 (z : ℂ) : Fin 4 → ℝ := ![z.re, z.im, 0, 0]

/-- Marginally trapped null paraboloid `z ↦ (Re z, Im z, |z|²/2, |z|²/2)` in `ℝ_1^4`. -/
noncomputable def nullParaboloid31 (z : ℂ) : Fin 4 → ℝ :=
  ![z.re, z.im, (z.re ^ 2 + z.im ^ 2) / 2, (z.re ^ 2 + z.im ^ 2) / 2]

/-- Spacelike Euclidean paraboloid `z ↦ (Re z, Im z, |z|²/2, 0)` in `ℝ_1^4`. -/
noncomputable def paraboloid31 (z : ℂ) : Fin 4 → ℝ := ![z.re, z.im, (z.re ^ 2 + z.im ^ 2) / 2, 0]

private noncomputable def quadSurface31 (c d : ℝ) (z : ℂ) : Fin 4 → ℝ :=
  ![z.re, z.im, c * (z.re ^ 2 + z.im ^ 2) / 2, d * (z.re ^ 2 + z.im ^ 2) / 2]

private lemma contDiff_quadSurface31 (c d : ℝ) : ContDiff ℝ 2 (quadSurface31 c d) := by
  have hsq : ContDiff ℝ 2 (fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2) :=
    (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  refine contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
    · exact (contDiff_const.mul hsq).div_const 2
    · exact (contDiff_const.mul hsq).div_const 2

private lemma fderiv_quadSurface31 (c d : ℝ) (z v : ℂ) : fderiv ℝ (quadSurface31 c d) z v =
    ![v.re, v.im, c * (z.re * v.re + z.im * v.im), d * (z.re * v.re + z.im * v.im)] := by
  have hr : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hq : ∀ a : ℝ, HasFDerivAt (fun w : ℂ ↦ a * (w.re ^ 2 + w.im ^ 2) / 2)
      ((a * z.re) • Complex.reCLM + (a * z.im) • Complex.imCLM) z := fun a ↦
    ((((hr.fun_mul hr).fun_add (hi.fun_mul hi)).const_mul (a / 2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by ring)).congr_fderiv
      (by ext u; simp [Complex.reCLM_apply, Complex.imCLM_apply]; ring)
  have h : HasFDerivAt (quadSurface31 c d) (ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM,
      (c * z.re) • Complex.reCLM + (c * z.im) • Complex.imCLM,
      (d * z.re) • Complex.reCLM + (d * z.im) • Complex.imCLM]) z :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hr
      · exact hi
      · exact hq c
      · exact hq d
  rw [h.fderiv]; ext i; fin_cases i <;> simp <;> ring

private lemma sndFDeriv_quadSurface31 (c d : ℝ) (z : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (quadSurface31 c d) w 1) z 1 = ![0, 0, c, d] ∧
      fderiv ℝ (fun w ↦ fderiv ℝ (quadSurface31 c d) w I) z I = ![0, 0, c, d] := by
  have hr : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h1 : (fun w ↦ fderiv ℝ (quadSurface31 c d) w 1) = fun w ↦ ![1, 0, c * w.re, d * w.re] := by
    ext w i; fin_cases i <;> simp [fderiv_quadSurface31]
  have hI : (fun w ↦ fderiv ℝ (quadSurface31 c d) w I) = fun w ↦ ![0, 1, c * w.im, d * w.im] := by
    ext w i; fin_cases i <;> simp [fderiv_quadSurface31]
  have hd1 : HasFDerivAt (fun w : ℂ ↦ ![1, 0, c * w.re, d * w.re])
      (ContinuousLinearMap.pi ![0, 0, c • Complex.reCLM, d • Complex.reCLM]) z :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hasFDerivAt_const (1 : ℝ) z
      · exact hasFDerivAt_const (0 : ℝ) z
      · simpa using hr.const_mul c
      · simpa using hr.const_mul d
  have hdI : HasFDerivAt (fun w : ℂ ↦ ![0, 1, c * w.im, d * w.im])
      (ContinuousLinearMap.pi ![0, 0, c • Complex.imCLM, d • Complex.imCLM]) z :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hasFDerivAt_const (0 : ℝ) z
      · exact hasFDerivAt_const (1 : ℝ) z
      · simpa using hi.const_mul c
      · simpa using hi.const_mul d
  rw [h1, hI, hd1.fderiv, hdI.fderiv]
  exact ⟨by ext i; fin_cases i <;> simp, by ext i; fin_cases i <;> simp⟩

private lemma isMarginallyTrappedOn_quadSurface31_diag (c : ℝ) :
    IsMarginallyTrappedOn minkowski31Sign Set.univ (quadSurface31 c c) ∧
      ∀ z : ℂ, surfaceMeanCurvatureVec minkowski31Sign (quadSurface31 c c) z = ![0, 0, c, c] := by
  have hE : ∀ z : ℂ, surfaceMetricE minkowski31Sign (quadSurface31 c c) z = 1 := fun z ↦ by
    simp [fderiv_quadSurface31, Fin.sum_univ_four, minkowski31Sign_def]
  have hconf : IsConformalSpacelikeOn minkowski31Sign Set.univ (quadSurface31 c c) :=
    ⟨(contDiff_quadSurface31 c c).contDiffOn, fun z _ ↦
      ⟨⟨(contDiff_quadSurface31 c c).contDiffAt.differentiableAt (by decide),
        by simp [fderiv_quadSurface31, Fin.sum_univ_four, minkowski31Sign_def],
        by simp [fderiv_quadSurface31, Fin.sum_univ_four, minkowski31Sign_def]⟩,
        by rw [hE]; norm_num⟩⟩
  refine ⟨(isMarginallyTrappedOn_iff_of_isConformalSpacelikeOn isOpen_univ hconf).mpr
    fun z _ ↦ ?_, fun z ↦ ?_⟩
  · rw [(sndFDeriv_quadSurface31 c c z).1, (sndFDeriv_quadSurface31 c c z).2]
    simp [Fin.sum_univ_four, minkowski31Sign_def]; ring
  · rw [surfaceMeanCurvatureVec_def, surfaceTensionVec_eq_inv_smul_laplacian_of_conformal
      isOpen_univ hconf.1 (fun w hw ↦ (hconf.2 w hw).1) (Set.mem_univ z) (by rw [hE]; norm_num),
      hE, (sndFDeriv_quadSurface31 c c z).1, (sndFDeriv_quadSurface31 c c z).2, inv_one, one_smul]
    ext i; fin_cases i <;> simp <;> ring

/-- The flat horizontal plane `flatPlane31` is a conformal marginally trapped immersion on `ℂ`. -/
theorem isMarginallyTrappedOn_flatPlane31 :
    IsMarginallyTrappedOn minkowski31Sign Set.univ flatPlane31 := by
  have hfn : flatPlane31 = quadSurface31 0 0 := by
    ext z i; fin_cases i <;> simp [flatPlane31, quadSurface31]
  exact hfn ▸ (isMarginallyTrappedOn_quadSurface31_diag 0).1

/-- The null paraboloid `nullParaboloid31` is globally marginally trapped (`H = nullVecPlus`). -/
theorem isMarginallyTrappedOn_nullParaboloid31 :
    IsMarginallyTrappedOn minkowski31Sign Set.univ nullParaboloid31 ∧
      ∀ z : ℂ, surfaceMeanCurvatureVec minkowski31Sign nullParaboloid31 z = nullVecPlus := by
  have hfn : nullParaboloid31 = quadSurface31 1 1 := by
    ext z i; fin_cases i <;> simp [nullParaboloid31, quadSurface31]
  rw [hfn, nullVecPlus_def]; exact isMarginallyTrappedOn_quadSurface31_diag 1

/-- The Euclidean paraboloid `paraboloid31` is a spacelike immersion at `0` in `ℝ_1^4`. -/
theorem isSpacelikeImmersionAt_paraboloid31_zero :
    IsSpacelikeImmersionAt minkowski31Sign paraboloid31 0 := by
  have hfn : paraboloid31 = quadSurface31 1 0 := by
    ext z i; fin_cases i <;> simp [paraboloid31, quadSurface31]
  rw [hfn]; refine ⟨(contDiff_quadSurface31 1 0).contDiffAt.differentiableAt (by decide), ?_, ?_⟩
  all_goals simp [fderiv_quadSurface31, Fin.sum_univ_four, minkowski31Sign_def]

/-- The Euclidean paraboloid `paraboloid31` is NOT marginally trapped at `0` in `ℝ_1^4`. -/
theorem not_isMarginallyTrappedAt_paraboloid31_zero :
    surfaceTensionVec minkowski31Sign paraboloid31 0 = ![0, 0, 2, 0] ∧
      ¬ IsMarginallyTrappedAt minkowski31Sign paraboloid31 0 := by
  have hfn : paraboloid31 = quadSurface31 1 0 := by
    ext z i; fin_cases i <;> simp [paraboloid31, quadSurface31]
  have hτ : surfaceTensionVec minkowski31Sign paraboloid31 0 = ![0, 0, 2, 0] := by
    rw [hfn]; ext i
    simp only [surfaceTensionVec_apply, surfaceSecondFundForm_apply, surfaceNormalProj_apply,
      surfaceMetricDet_apply, surfaceMetricE_apply, surfaceMetricF_apply, surfaceMetricG_apply]
    rw [(sndFDeriv_quadSurface31 1 0 0).1, (sndFDeriv_quadSurface31 1 0 0).2]
    fin_cases i <;> norm_num [fderiv_quadSurface31, Fin.sum_univ_four, minkowski31Sign_def]
  refine ⟨hτ, fun ⟨_, h0⟩ ↦ ?_⟩
  rw [hτ] at h0; norm_num [Fin.sum_univ_four, minkowski31Sign_def] at h0
end QuadricAndWitnesses
end PseudoEuclidean
