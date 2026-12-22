module

public import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet

import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Uniqueness
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
import TauCeti.Analysis.Normed.Group.RelativeApproximation
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Function.Jacobian.Decomposition

/-!
# Approximate Tangential Derivatives, Tangential Jacobians, and Bi-Lipschitz Covers

On a finite-dimensional real inner product space `E`, we define intrinsic approximate tangential
Fréchet derivatives `MeasureTheory.IsApproxTangentialFDerivAt` and
`MeasureTheory.approxTangentialFDeriv` along subsets `M ⊆ E` together with the `k`-dimensional
tangential area Jacobian `MeasureTheory.approxTangentialJacobian` and tangential coarea Jacobian
`MeasureTheory.approxTangentialCojacobian`. We prove ambient and within-set Fréchet compatibility,
`[Nontrivial]` planar witnesses, antilipschitz null-preimage and density-one derivative bounds, and
the disjoint `(1 ± ε)`-bi-Lipschitz Borel patch decomposition of countably `k`-rectifiable sets.

## Main declarations

- `MeasureTheory.IsApproxTangentialFDerivAt`, `MeasureTheory.approxTangentialFDeriv`:
  intrinsic approximate tangential Fréchet derivative along `M ⊆ E`, with congruence, constant,
  uniqueness, fallback, and projection-absorption API.
- `MeasureTheory.approxTangentialJacobian`, `MeasureTheory.approxTangentialCojacobian`:
  `k`-dimensional tangential area and coarea Jacobians, with nonnegativity, congruence, `√det`
  identities, and `MeasureTheory.approxTangentialCojacobian_eq_normDet_adjoint`.
- `HasFDerivWithinAt.isApproxTangentialFDerivAt`, `HasFDerivAt.isApproxTangentialFDerivAt`:
  within-set and ambient Fréchet compatibility with approximate tangential derivatives.
- `MeasureTheory.exists_isApproxTangentialFDerivAt_euclideanSpace_fin_two`,
  `MeasureTheory.exists_not_isApproxTangentialFDerivAt_euclideanSpace_fin_two`:
  `[Nontrivial]` planar positive and negative witnesses.
- `MeasureTheory.volume_inter_preimage_eq_zero_of_antilipschitz`,
  `MeasureTheory.norm_fderivWithin_le_mul_of_density_one`,
  `TauCeti.CountablyRectifiable.exists_disjoint_nearIsometric_cover`:
  antilipschitz null-preimage pullback, density-one relative derivative bound, and disjoint
  `(1 ± ε)`-bi-Lipschitz Borel patch decomposition.
-/

@[expose] public section
open Set Filter Metric Module Topology MeasureTheory Measure
open scoped InnerProductSpace ENNReal NNReal Pointwise symmDiff

/-! ### Part 1: Approximate Tangential Derivatives and Tangential Jacobians -/
namespace MeasureTheory
section TangentialFDerivDefs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- `L : E →L[ℝ] F` is an *approximate tangential derivative* of `f : E → F` along `M ⊆ E` at `x`
if there exists an approximate tangent `k`-plane `P ≤ E` of `M` at `x` with
`L ∘ P.starProjection = L` and vanishing `μHE[k]`-density in `closedBall x r` of
`{z ∈ M | ε * dist z x < ‖f z - f x - L (z - x)‖}` as `r → 0⁺` for every `ε > 0`. -/
def IsApproxTangentialFDerivAt (k : ℕ) (f : E → F) (M : Set E) (L : E →L[ℝ] F) (x : E) : Prop :=
  ∃ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P ∧ L.comp P.starProjection = L ∧
    ∀ ε > (0 : ℝ), Tendsto (fun r ↦
      μHE[k] {z ∈ M ∩ closedBall x r | ε * dist z x < ‖f z - f x - L (z - x)‖} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0)

/-- Unfolding definition of `MeasureTheory.IsApproxTangentialFDerivAt`. -/
theorem isApproxTangentialFDerivAt_def (k : ℕ) (f : E → F) (M : Set E) (L : E →L[ℝ] F) (x : E) :
    IsApproxTangentialFDerivAt k f M L x = (∃ P : Submodule ℝ E,
      IsApproximateTangentPlaneAt k M x P ∧ L.comp P.starProjection = L ∧ ∀ ε > (0 : ℝ),
        Tendsto (fun r ↦ μHE[k] {z ∈ M ∩ closedBall x r | ε * dist z x < ‖f z - f x - L (z - x)‖} /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0)) := rfl

/-- Characterization of `MeasureTheory.IsApproxTangentialFDerivAt`. -/
@[grind =] theorem isApproxTangentialFDerivAt_iff {k : ℕ} {f : E → F} {M : Set E}
    {L : E →L[ℝ] F} {x : E} : IsApproxTangentialFDerivAt k f M L x ↔
      ∃ P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P ∧ L.comp P.starProjection = L ∧
        ∀ ε > (0 : ℝ), Tendsto (fun r ↦
          μHE[k] {z ∈ M ∩ closedBall x r | ε * dist z x < ‖f z - f x - L (z - x)‖} /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- A `μHE[k]`-null set admits no approximate tangential derivative at any point. -/
theorem not_isApproxTangentialFDerivAt_of_measure_zero {k : ℕ} {f : E → F} {M : Set E}
    {L : E →L[ℝ] F} {x : E} (hM : μHE[k] M = 0) : ¬ IsApproxTangentialFDerivAt k f M L x :=
  fun ⟨_, hP, _, _⟩ ↦ not_isApproximateTangentPlaneAt_of_measure_zero hM hP

/-- The empty set admits no approximate tangential derivative at any point. -/
@[simp] theorem not_isApproxTangentialFDerivAt_empty (k : ℕ) (f : E → F) (L : E →L[ℝ] F) (x : E) :
    ¬ IsApproxTangentialFDerivAt k f (∅ : Set E) L x :=
  not_isApproxTangentialFDerivAt_of_measure_zero measure_empty

/-- Approximate tangential derivatives depend only on `f|_M` at points `x ∈ M`. -/
theorem IsApproxTangentialFDerivAt.congr_of_eqOn {k : ℕ} {f g : E → F} {M : Set E} {L : E →L[ℝ] F}
    {x : E} (h : IsApproxTangentialFDerivAt k f M L x) (hfg : EqOn g f M) (hx : x ∈ M) :
    IsApproxTangentialFDerivAt k g M L x :=
  let ⟨P, hP, hLP, herr⟩ := h
  ⟨P, hP, hLP, fun ε hε ↦ (herr ε hε).congr fun r ↦
    congrArg (μHE[k] · / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) <| by
      ext z; simp only [mem_ofPred_eq, mem_inter_iff, and_congr_right_iff]
      intro hz; rw [hfg hz.1, hfg hx]⟩

/-- Congruence of `IsApproxTangentialFDerivAt` for maps agreeing on `M` at `x ∈ M`. -/
theorem isApproxTangentialFDerivAt_congr {k : ℕ} {f g : E → F} {M : Set E} {L : E →L[ℝ] F} {x : E}
    (hfg : EqOn g f M) (hx : x ∈ M) :
    IsApproxTangentialFDerivAt k g M L x ↔ IsApproxTangentialFDerivAt k f M L x :=
  ⟨fun h ↦ h.congr_of_eqOn hfg.symm hx, fun h ↦ h.congr_of_eqOn hfg hx⟩

/-- A constant map has approximate tangential derivative `0` at any approximate tangent point. -/
theorem isApproxTangentialFDerivAt_const {k : ℕ} {M : Set E} {x : E} {P : Submodule ℝ E}
    (c : F) (hP : IsApproximateTangentPlaneAt k M x P) :
    IsApproxTangentialFDerivAt k (fun _ ↦ c) M 0 x := by
  refine ⟨P, hP, ContinuousLinearMap.zero_comp _, fun ε hε ↦ ?_⟩
  have h0 (r : ℝ) : μHE[k] {z ∈ M ∩ closedBall x r |
      ε * dist z x < ‖c - c - (0 : E →L[ℝ] F) (z - x)‖} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) = 0 := by
    have hempty : {z ∈ M ∩ closedBall x r |
        ε * dist z x < ‖c - c - (0 : E →L[ℝ] F) (z - x)‖} = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨_, hlt⟩ ↦ by
        simp only [sub_self, zero_apply, norm_zero] at hlt
        exact not_lt_of_ge (mul_nonneg hε.le dist_nonneg) hlt
    rw [hempty, measure_empty, ENNReal.zero_div]
  simp_rw [h0]; exact tendsto_const_nhds

/-- Canonical approximate tangential derivative `D^M_k f(x) : E →L[ℝ] F`, equal to the unique
approximate tangential derivative of `f` along `M` at `x` when both the approximate tangent
`k`-plane and the approximate tangential derivative exist uniquely at `x`, and `0` otherwise. -/
noncomputable def approxTangentialFDeriv (k : ℕ) (f : E → F) (M : Set E) (x : E) : E →L[ℝ] F := by
  classical exact if h : (∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P) ∧
    (∃! L : E →L[ℝ] F, IsApproxTangentialFDerivAt k f M L x) then h.2.choose else 0

/-- Unfolding definition of `MeasureTheory.approxTangentialFDeriv`. -/
theorem approxTangentialFDeriv_def (k : ℕ) (f : E → F) (M : Set E) (x : E) :
    approxTangentialFDeriv k f M x = by
      classical exact if h : (∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P) ∧
        (∃! L : E →L[ℝ] F, IsApproxTangentialFDerivAt k f M L x) then h.2.choose else 0 := rfl

/-- Under unique existence of both tangent `k`-plane and tangential derivative,
`approxTangentialFDeriv k f M x` satisfies `IsApproxTangentialFDerivAt`. -/
theorem isApproxTangentialFDerivAt_approxTangentialFDeriv_of_existsUnique {k : ℕ} {f : E → F}
    {M : Set E} {x : E} (hP : ∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P)
    (hL : ∃! L : E →L[ℝ] F, IsApproxTangentialFDerivAt k f M L x) :
    IsApproxTangentialFDerivAt k f M (approxTangentialFDeriv k f M x) x := by
  classical rw [approxTangentialFDeriv_def, dite_eq_left ⟨hP, hL⟩]; exact hL.choose_spec.1

/-- Identification of `approxTangentialFDeriv k f M x` under `∃!` of plane and derivative. -/
theorem approxTangentialFDeriv_eq_of_existsUnique {k : ℕ} {f : E → F} {M : Set E} {x : E}
    {L : E →L[ℝ] F} (hP : ∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P)
    (hL : ∃! L' : E →L[ℝ] F, IsApproxTangentialFDerivAt k f M L' x)
    (h : IsApproxTangentialFDerivAt k f M L x) : approxTangentialFDeriv k f M x = L := by
  classical
  rw [approxTangentialFDeriv_def, dite_eq_left ⟨hP, hL⟩]; exact (hL.choose_spec.2 L h).symm

/-- Explicit uniqueness characterization of `approxTangentialFDeriv k f M x`. -/
theorem approxTangentialFDeriv_eq_of_unique {k : ℕ} {f : E → F} {M : Set E} {x : E}
    {P : Submodule ℝ E} {L : E →L[ℝ] F} (hP : IsApproximateTangentPlaneAt k M x P)
    (hP_uniq : ∀ Q, IsApproximateTangentPlaneAt k M x Q → Q = P)
    (hL : IsApproxTangentialFDerivAt k f M L x)
    (hL_uniq : ∀ L', IsApproxTangentialFDerivAt k f M L' x → L' = L) :
    approxTangentialFDeriv k f M x = L :=
  approxTangentialFDeriv_eq_of_existsUnique ⟨P, hP, hP_uniq⟩ ⟨L, hL, hL_uniq⟩ hL

/-- Fallback identity `approxTangentialFDeriv k f M x = 0` when unique existence fails. -/
theorem approxTangentialFDeriv_eq_zero_of_not {k : ℕ} {f : E → F} {M : Set E} {x : E}
    (h : ¬ ((∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P) ∧
      (∃! L : E →L[ℝ] F, IsApproxTangentialFDerivAt k f M L x))) :
    approxTangentialFDeriv k f M x = 0 := by
  classical rw [approxTangentialFDeriv_def, dite_eq_right h]

/-- `approxTangentialFDeriv k f M x` vanishes on the orthogonal complement of
`approxTangentPlane k M x`, i.e., `D^M_k f(x) ∘ π^k_{M, x} = D^M_k f(x)`. -/
@[simp] theorem approxTangentialFDeriv_comp_approxTangentProjection (k : ℕ) (f : E → F)
    (M : Set E) (x : E) : (approxTangentialFDeriv k f M x).comp (approxTangentProjection k M x) =
      approxTangentialFDeriv k f M x := by
  classical
  by_cases h : (∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P) ∧
      (∃! L : E →L[ℝ] F, IsApproxTangentialFDerivAt k f M L x)
  · obtain ⟨P, hP, hcomp, _⟩ := isApproxTangentialFDerivAt_iff.mp
      (isApproxTangentialFDerivAt_approxTangentialFDeriv_of_existsUnique h.1 h.2)
    rw [(approxTangentProjection_eq_of_existsUnique h.1 hP).1, hcomp]
  · rw [approxTangentialFDeriv_eq_zero_of_not h, ContinuousLinearMap.zero_comp]

/-- The empty set has canonical approximate tangential derivative `0` at every point. -/
@[simp] theorem approxTangentialFDeriv_empty (k : ℕ) (f : E → F) (x : E) :
    approxTangentialFDeriv k f (∅ : Set E) x = 0 :=
  approxTangentialFDeriv_eq_zero_of_not fun ⟨⟨P, hP, _⟩, _⟩ ↦
    not_isApproximateTangentPlaneAt_empty k x P hP

/-- Extension invariance of `approxTangentialFDeriv` at any `x ∈ M` under `EqOn g f M`. -/
theorem approxTangentialFDeriv_congr {k : ℕ} {f g : E → F} {M : Set E} {x : E}
    (hfg : EqOn g f M) (hx : x ∈ M) :
    approxTangentialFDeriv k g M x = approxTangentialFDeriv k f M x := by
  classical
  by_cases hg : (∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P) ∧
      (∃! L : E →L[ℝ] F, IsApproxTangentialFDerivAt k g M L x)
  · have hLg := isApproxTangentialFDerivAt_approxTangentialFDeriv_of_existsUnique hg.1 hg.2
    exact (approxTangentialFDeriv_eq_of_existsUnique hg.1
      ⟨approxTangentialFDeriv k g M x, (isApproxTangentialFDerivAt_congr hfg hx).mp hLg,
        fun L' hL' ↦ hg.2.unique ((isApproxTangentialFDerivAt_congr hfg hx).mpr hL') hLg⟩
      ((isApproxTangentialFDerivAt_congr hfg hx).mp hLg)).symm
  · rw [approxTangentialFDeriv_eq_zero_of_not hg, approxTangentialFDeriv_eq_zero_of_not
      fun ⟨hP, L, hLf, huniq⟩ ↦ hg ⟨hP, L, (isApproxTangentialFDerivAt_congr hfg hx).mpr hLf,
        fun L' hL' ↦ huniq L' ((isApproxTangentialFDerivAt_congr hfg hx).mp hL')⟩]
end TangentialFDerivDefs

section TangentialJacobianDefs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- The `k`-dimensional *tangential area Jacobian* `J^M_k f(x)`, defined as the norm determinant of
`approxTangentialFDeriv k f M x` restricted to `approxTangentPlane k M x`. -/
noncomputable def approxTangentialJacobian (k : ℕ) (f : E → F) (M : Set E) (x : E) : ℝ :=
  ((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL).normDet

/-- Unfolding definition of `MeasureTheory.approxTangentialJacobian`. -/
theorem approxTangentialJacobian_def (k : ℕ) (f : E → F) (M : Set E) (x : E) :
    approxTangentialJacobian k f M x =
      ((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL).normDet := rfl

/-- Nonnegativity of `approxTangentialJacobian`. -/
theorem approxTangentialJacobian_nonneg (k : ℕ) (f : E → F) (M : Set E) (x : E) :
    0 ≤ approxTangentialJacobian k f M x := LinearMap.normDet_nonneg _

/-- The empty set has tangential area Jacobian `1` (`0`-dimensional empty determinant). -/
@[simp] theorem approxTangentialJacobian_empty (k : ℕ) (f : E → F) (x : E) :
    approxTangentialJacobian k f (∅ : Set E) x = 1 := by
  rw [approxTangentialJacobian_def, approxTangentPlane_empty]
  exact LinearMap.normDet_of_subsingleton _

/-- Extension invariance of `approxTangentialJacobian` at `x ∈ M` under `EqOn g f M`. -/
theorem approxTangentialJacobian_congr {k : ℕ} {f g : E → F} {M : Set E} {x : E}
    (hfg : EqOn g f M) (hx : x ∈ M) :
    approxTangentialJacobian k g M x = approxTangentialJacobian k f M x := by
  rw [approxTangentialJacobian_def, approxTangentialJacobian_def,
    approxTangentialFDeriv_congr hfg hx]

/-- Square of `approxTangentialJacobian` as `det(S† ∘ S)` on `approxTangentPlane k M x`. -/
theorem approxTangentialJacobian_sq [CompleteSpace F] (k : ℕ) (f : E → F) (M : Set E) (x : E) :
    approxTangentialJacobian k f M x ^ 2 =
      (((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL).adjoint.comp
        ((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL)).det :=
  ((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL).normDet_sq

/-- `approxTangentialJacobian` equals `√(det(S† ∘ S))` on `approxTangentPlane k M x`. -/
theorem approxTangentialJacobian_eq_sqrt_det [CompleteSpace F] (k : ℕ) (f : E → F) (M : Set E)
    (x : E) : approxTangentialJacobian k f M x =
      √((((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL).adjoint.comp
        ((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL)).det) := by
  rw [← approxTangentialJacobian_sq, Real.sqrt_sq (approxTangentialJacobian_nonneg k f M x)]
end TangentialJacobianDefs

section TangentialCojacobianDefs
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
/-- The *tangential coarea Jacobian* `C^M_k f(x)`, defined as the norm determinant of the adjoint
of `approxTangentialFDeriv k f M x` restricted to `approxTangentPlane k M x`. -/
noncomputable def approxTangentialCojacobian (k : ℕ) (f : E → F) (M : Set E) (x : E) : ℝ :=
  (((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL).adjoint).normDet

/-- Unfolding definition of `MeasureTheory.approxTangentialCojacobian`. -/
theorem approxTangentialCojacobian_def (k : ℕ) (f : E → F) (M : Set E) (x : E) :
    approxTangentialCojacobian k f M x = (((approxTangentialFDeriv k f M x).comp
      (approxTangentPlane k M x).subtypeL).adjoint).normDet := rfl

/-- Nonnegativity of `approxTangentialCojacobian`. -/
theorem approxTangentialCojacobian_nonneg (k : ℕ) (f : E → F) (M : Set E) (x : E) :
    0 ≤ approxTangentialCojacobian k f M x := LinearMap.normDet_nonneg _

/-- On the empty set, the tangential coarea Jacobian equals `0 ^ finrank ℝ F`. -/
@[simp] theorem approxTangentialCojacobian_empty (k : ℕ) (f : E → F) (x : E) :
    approxTangentialCojacobian k f (∅ : Set E) x = 0 ^ finrank ℝ F := by
  rw [approxTangentialCojacobian_def, approxTangentialFDeriv_empty, ContinuousLinearMap.zero_comp,
    map_zero]; exact LinearMap.normDet_zero

/-- Extension invariance of `approxTangentialCojacobian` at `x ∈ M` under `EqOn g f M`. -/
theorem approxTangentialCojacobian_congr {k : ℕ} {f g : E → F} {M : Set E} {x : E}
    (hfg : EqOn g f M) (hx : x ∈ M) :
    approxTangentialCojacobian k g M x = approxTangentialCojacobian k f M x := by
  rw [approxTangentialCojacobian_def, approxTangentialCojacobian_def,
    approxTangentialFDeriv_congr hfg hx]

/-- Square of `approxTangentialCojacobian` as `det(S ∘ S†)` on `F`. -/
theorem approxTangentialCojacobian_sq (k : ℕ) (f : E → F) (M : Set E) (x : E) :
    approxTangentialCojacobian k f M x ^ 2 =
      (((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL).comp
        ((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL).adjoint).det :=
  by
  let S := (approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL
  have hsq : S.adjoint.normDet ^ 2 = (S.adjoint.adjoint.comp S.adjoint).det := S.adjoint.normDet_sq
  rwa [ContinuousLinearMap.adjoint_adjoint] at hsq

/-- `approxTangentialCojacobian` equals `√(det(S ∘ S†))` on `F`. -/
theorem approxTangentialCojacobian_eq_sqrt_det (k : ℕ) (f : E → F) (M : Set E) (x : E) :
    approxTangentialCojacobian k f M x =
      √((((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL).comp
        ((approxTangentialFDeriv k f M x).comp (approxTangentPlane k M x).subtypeL).adjoint).det) :=
  by rw [← approxTangentialCojacobian_sq, Real.sqrt_sq (approxTangentialCojacobian_nonneg k f M x)]

private lemma subtypeL_comp_adjoint_subtypeL {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] (P : Submodule ℝ U) :
    P.subtypeL.comp P.subtypeL.adjoint = P.starProjection := by
  ext x; have hmem : P.subtypeL.adjoint x = P.orthogonalProjectionOnto x := by
    apply ext_inner_right ℝ; intro w
    rw [ContinuousLinearMap.adjoint_inner_left, P.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rfl
  exact congrArg P.subtypeL hmem

/-- Because `approxTangentialFDeriv` vanishes on `(approxTangentPlane k M x)ᗮ`, the tangential
coarea Jacobian equals `(approxTangentialFDeriv k f M x).adjoint.normDet` everywhere. -/
theorem approxTangentialCojacobian_eq_normDet_adjoint (k : ℕ) (f : E → F) (M : Set E) (x : E) :
    approxTangentialCojacobian k f M x = (approxTangentialFDeriv k f M x).adjoint.normDet := by
  let L := approxTangentialFDeriv k f M x; let P := approxTangentPlane k M x
  refine (sq_eq_sq₀ (approxTangentialCojacobian_nonneg k f M x) (LinearMap.normDet_nonneg _)).mp ?_
  have hLsq : L.adjoint.normDet ^ 2 = (L.comp L.adjoint).det := by
    have h := L.adjoint.normDet_sq; rwa [ContinuousLinearMap.adjoint_adjoint] at h
  rw [approxTangentialCojacobian_sq, hLsq]; refine congrArg ContinuousLinearMap.det ?_
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc P.subtypeL, subtypeL_comp_adjoint_subtypeL P,
    ← approxTangentProjection_def, ← ContinuousLinearMap.comp_assoc,
    approxTangentialFDeriv_comp_approxTangentProjection]
end TangentialCojacobianDefs
end MeasureTheory

/-! ### Part 2: Ambient Fréchet Compatibility and `[Nontrivial]` Planar Witnesses -/
section AmbientCompatibility
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- **Within-set Fréchet compatibility.** If `P` is an approximate tangent `k`-plane of `M` at `x`
and `f : E → F` has Fréchet derivative `D` within `M` at `x`, then `D.comp P.starProjection` is an
approximate tangential derivative of `f` along `M` at `x`. -/
theorem HasFDerivWithinAt.isApproxTangentialFDerivAt {k : ℕ} {f : E → F} {M : Set E}
    {D : E →L[ℝ] F} {x : E} {P : Submodule ℝ E} (hf : HasFDerivWithinAt f D M x)
    (hP : MeasureTheory.IsApproximateTangentPlaneAt k M x P) :
    MeasureTheory.IsApproxTangentialFDerivAt k f M (D.comp P.starProjection) x := by
  refine ⟨P, hP, by rw [ContinuousLinearMap.comp_assoc]; congr 1; exact
    P.isIdempotentElem_starProjection.eq, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp (hf.isLittleO.bound (half_pos hε)))
  let η : ℝ := ε / (2 * (‖D‖ + 1)); have hη : 0 < η := div_pos hε (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((MeasureTheory.isApproximateTangentPlaneAt_iff.mp hP).2.2 η hη)
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨_, hrδ⟩
  refine ENNReal.div_le_div_right (measure_mono ?_) _; rintro z ⟨hzMB, hlt⟩; refine ⟨hzMB, ?_⟩
  have hrem : ‖f z - f x - D (z - x)‖ ≤ (ε / 2) * dist z x := by
    simpa only [dist_eq_norm] using
      hball z (mem_ball.mpr ((mem_closedBall.mp hzMB.2).trans_lt hrδ)) hzMB.1
  have hsplit : f z - f x - (D.comp P.starProjection) (z - x) =
      (f z - f x - D (z - x)) + D (Pᗮ.starProjection (z - x)) := by
    rw [ContinuousLinearMap.comp_apply, P.starProjection_orthogonal_val, D.map_sub (z - x) _]; abel
  have horth := Pᗮ.norm_starProjection_eq_infDist (z - x)
  rw [Submodule.orthogonal_orthogonal] at horth
  have htri : ‖f z - f x - (D.comp P.starProjection) (z - x)‖ ≤
      (ε / 2) * dist z x + (‖D‖ + 1) * infDist (z - x) (P : Set E) :=
    hsplit ▸ (norm_add_le _ _).trans (add_le_add hrem
      ((horth ▸ D.le_opNorm (Pᗮ.starProjection (z - x))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) infDist_nonneg)))
  have hD1_pos : 0 < ‖D‖ + 1 := by positivity
  rw [show η * dist z x = ((ε / 2) * dist z x) / (‖D‖ + 1) by dsimp [η]; field_simp [hD1_pos.ne']]
  exact (div_lt_iff₀ hD1_pos).mpr (by linarith)

/-- **Ambient Fréchet compatibility.** If `P` is an approximate tangent `k`-plane of `M` at `x` and
`f : E → F` has ambient Fréchet derivative `D` at `x`, then `D.comp P.starProjection` is an
approximate tangential derivative of `f` along `M` at `x`. -/
theorem HasFDerivAt.isApproxTangentialFDerivAt {k : ℕ} {f : E → F} {M : Set E} {D : E →L[ℝ] F}
    {x : E} {P : Submodule ℝ E} (hf : HasFDerivAt f D x)
    (hP : MeasureTheory.IsApproximateTangentPlaneAt k M x P) :
    MeasureTheory.IsApproxTangentialFDerivAt k f M (D.comp P.starProjection) x :=
  hf.hasFDerivWithinAt.isApproxTangentialFDerivAt hP
end AmbientCompatibility

namespace MeasureTheory
section PlanarWitnesses
private lemma finrank_ker_proj_fin_two : finrank ℝ ↥(LinearMap.ker
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap) = 1 := by
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hrank := LinearMap.finrank_range_add_finrank_ker p.toLinearMap
  rw [LinearMap.range_eq_top.mpr fun t ↦ ⟨EuclideanSpace.single 1 t, by simp [p]⟩, finrank_top,
    Module.finrank_self, finrank_euclideanSpace_fin] at hrank; linarith

/-- Positive `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: along the horizontal `1`-plane,
the first-coordinate projection admits a nonzero approximate tangential derivative at `0`. -/
theorem exists_isApproxTangentialFDerivAt_euclideanSpace_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (M : Set (EuclideanSpace ℝ (Fin 2)))
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      L ≠ 0 ∧ IsApproxTangentialFDerivAt 1 f M L x := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  refine ⟨p₀, W, p₀.comp W.starProjection, 0, fun h0 ↦ ?_, p₀.hasFDerivAt.isApproxTangentialFDerivAt
    (isApproximateTangentPlaneAt_submodule W finrank_ker_proj_fin_two W.zero_mem)⟩
  have hval := ContinuousLinearMap.ext_iff.mp h0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  rw [ContinuousLinearMap.comp_apply, W.starProjection_eq_self_iff.mpr (by simp [W])] at hval
  simp [p₀] at hval

/-- Negative `[Nontrivial]` witness on `EuclideanSpace ℝ (Fin 2)`: along the horizontal `1`-plane,
`EuclideanSpace.proj 1` is not an approximate tangential derivative of `0` at `0`. -/
theorem exists_not_isApproxTangentialFDerivAt_euclideanSpace_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (M : Set (EuclideanSpace ℝ (Fin 2)))
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      IsApproximateTangentPlaneAt 1 M x (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap) ∧
      ¬ IsApproxTangentialFDerivAt 1 f M L x := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hTan := isApproximateTangentPlaneAt_submodule W finrank_ker_proj_fin_two W.zero_mem
  refine ⟨0, W, p₁, 0, hTan, fun ⟨P, hP, hcomp, _⟩ ↦ ?_⟩
  rw [IsApproximateTangentPlaneAt.unique_of_le_one le_rfl hP hTan] at hcomp
  have hmem : W.starProjection (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈ W :=
    Submodule.starProjection_apply_mem W _
  have hval := ContinuousLinearMap.ext_iff.mp hcomp (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have h0 : p₁ (W.starProjection (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) = 0 := hmem
  rw [ContinuousLinearMap.comp_apply, h0] at hval; simp [p₁] at hval
end PlanarWitnesses

/-! ### Part 3: Antilipschitz Pullbacks, Density-One Bounds, and Bi-Lipschitz Covers -/

section FoundationalTools

/-- If `φ : EuclideanSpace ℝ (Fin k) → E` is `L`-antilipschitz on `B` and `N ⊆ E` is `μHE[k]`-null,
then the restricted preimage `B ∩ φ ⁻¹' N` has Lebesgue measure zero. -/
theorem volume_inter_preimage_eq_zero_of_antilipschitz {E : Type*} [EMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} {B : Set (EuclideanSpace ℝ (Fin k))}
    {φ : EuclideanSpace ℝ (Fin k) → E} {L : ℝ≥0}
    (hanti : AntilipschitzWith L (B.domRestrict φ)) {N : Set E} (hN : μHE[k] N = 0) :
    volume (B ∩ φ ⁻¹' N) = 0 := by
  rcases B.eq_empty_or_nonempty with rfl | hB; · simp
  have _ : Nonempty (EuclideanSpace ℝ (Fin k)) := ⟨hB.some⟩
  have hinj : InjOn φ B := injOn_iff_injective.mpr hanti.injective
  have hinv : LipschitzOnWith L (Function.invFunOn φ B) (φ '' B) :=
    lipschitzOnWith_iff_restrict.mpr (hanti.to_rightInvOn' (fun _ hy ↦ Function.invFunOn_mem hy)
      fun _ hy ↦ Function.invFunOn_eq hy)
  have hsub : B ∩ φ ⁻¹' N ⊆ Function.invFunOn φ B '' (N ∩ φ '' B) := fun u ⟨huB, huN⟩ ↦
    ⟨φ u, ⟨huN, ⟨u, huB, rfl⟩⟩, hinj.leftInvOn_invFunOn huB⟩
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  refine measure_mono_null hsub (nonpos_iff_eq_zero.mp ?_)
  exact ((hinv.mono inter_subset_right).euclideanHausdorffMeasure_image_le k).trans_eq
    (by rw [measure_mono_null inter_subset_left hN, mul_zero])

/-- At a Lebesgue density-one point `u₀ ∈ B`, a relative bound `‖ψ u - ψ u₀‖ ≤ c * ‖φ u - φ u₀‖`
on `B` passes to the within-set Fréchet derivatives `‖Dψ v‖ ≤ c * ‖Dφ v‖`. -/
theorem norm_fderivWithin_le_mul_of_density_one {U E₁ E₂ : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {B : Set U} {u₀ : U}
    (hdens : Tendsto (fun r ↦ volume (B ∩ closedBall u₀ r) / volume (closedBall u₀ r))
      (𝓝[>] 0) (𝓝 1))
    {φ : U → E₁} {ψ : U → E₂} {Dφ : U →L[ℝ] E₁} {Dψ : U →L[ℝ] E₂} {c : ℝ} (hc : 0 ≤ c)
    (hφ : HasFDerivWithinAt φ Dφ B u₀) (hψ : HasFDerivWithinAt ψ Dψ B u₀)
    (hbound : ∀ u ∈ B, ‖ψ u - ψ u₀‖ ≤ c * ‖φ u - φ u₀‖) (v : U) :
    ‖Dψ v‖ ≤ c * ‖Dφ v‖ := by
  suffices H : ∀ ε > (0 : ℝ), ‖Dψ v‖ ≤
      c * (‖Dφ v‖ + ‖Dφ‖ * ε) + (c + 1) * ε * (‖v‖ + ε) + ‖Dψ‖ * ε by
    have hlim : Tendsto (fun ε : ℝ ↦
        c * (‖Dφ v‖ + ‖Dφ‖ * ε) + (c + 1) * ε * (‖v‖ + ε) + ‖Dψ‖ * ε)
        (𝓝[>] 0) (𝓝 (c * (‖Dφ v‖ + ‖Dφ‖ * 0) + (c + 1) * 0 * (‖v‖ + 0) + ‖Dψ‖ * 0)) :=
      Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    simpa using ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono H)
  intro ε hε
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := mem_nhdsWithin_iff.mp (hφ.isLittleO.def hε)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := mem_nhdsWithin_iff.mp (hψ.isLittleO.def hε)
  have B₁ := eventually_nonempty_inter_smul_of_density_one volume B u₀ hdens _
    measurableSet_closedBall (measure_closedBall_pos volume v hε).ne'
  have B₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ({u₀} : Set U) + r • closedBall v ε ⊆ ball u₀ (min ρ₁ ρ₂) :=
    nhdsWithin_le_nhds <| eventually_singleton_add_smul_subset isBounded_closedBall
      (ball_mem_nhds u₀ (lt_min hρ₁_pos hρ₂_pos))
  obtain ⟨r, ⟨y, hyB, hy⟩, hrρ, hr_pos⟩ := (B₁.and (B₂.and self_mem_nhdsWithin)).exists
  obtain ⟨a, hav, rfl⟩ : ∃ a ∈ closedBall v ε, y = u₀ + r • a := by
    simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
    rcases hy with ⟨a, hav, ha⟩; exact ⟨a, hav, by simp only [ha, add_neg_cancel_left]⟩
  have he₁ := hρ₁ ⟨ball_subset_ball (min_le_left _ _) (hrρ hy), hyB⟩
  have he₂ := hρ₂ ⟨ball_subset_ball (min_le_right _ _) (hrρ hy), hyB⟩
  simp only [mem_ofPred_eq, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hr_pos.le] at he₁ he₂
  have ha_norm : ‖a‖ ≤ ‖v‖ + ε := (show a = v + (a - v) by abel) ▸
    (norm_add_le _ _).trans (add_le_add_right (mem_closedBall_iff_norm.mp hav) _)
  have hφ_up : ‖φ (u₀ + r • a) - φ u₀‖ ≤ r * (‖Dφ a‖ + ε * ‖a‖) := by
    have ht := norm_add_le (φ (u₀ + r • a) - φ u₀ - r • Dφ a) (r • Dφ a)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hr_pos.le] at ht; nlinarith
  have hψ_low : r * ‖Dψ a‖ ≤ ‖ψ (u₀ + r • a) - ψ u₀‖ + ε * (r * ‖a‖) := by
    have ht := norm_sub_le (ψ (u₀ + r • a) - ψ u₀) (ψ (u₀ + r • a) - ψ u₀ - r • Dψ a)
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hr_pos.le] at ht; linarith
  have hDa : ‖Dψ a‖ ≤ c * ‖Dφ a‖ + (c + 1) * ε * (‖v‖ + ε) := (mul_le_mul_iff_right₀ hr_pos).mp <|
    by
    have hs := hψ_low.trans (add_le_add_left
      ((hbound _ hyB).trans (mul_le_mul_of_nonneg_left hφ_up hc)) _)
    nlinarith [mul_le_mul_of_nonneg_left ha_norm (by positivity : 0 ≤ (c + 1) * r * ε)]
  have hDφ_a : ‖Dφ a‖ ≤ ‖Dφ v‖ + ‖Dφ‖ * ε := (show Dφ a = Dφ v + Dφ (a - v) by
    rw [← map_add, add_sub_cancel]) ▸ (norm_add_le _ _).trans (add_le_add_right
      ((Dφ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (mem_closedBall_iff_norm.mp hav) (norm_nonneg _))) _)
  have hDψ_v : ‖Dψ v‖ ≤ ‖Dψ a‖ + ‖Dψ‖ * ε := (show Dψ v = Dψ a + Dψ (v - a) by
    rw [← map_add, add_sub_cancel]) ▸ (norm_add_le _ _).trans (add_le_add_right
      ((Dψ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (mem_closedBall_iff_norm'.mp hav) (norm_nonneg _))) _)
  nlinarith

/-- **Disjoint `(1 ± ε)`-bi-Lipschitz Borel patch decomposition.** Any `μHE[k]`-null-measurable
countably `k`-rectifiable set `M ⊆ E` is covered up to `μHE[k]`-measure zero by pairwise disjoint
Borel images `ψ n '' G n ⊆ M` where `G n ⊆ EuclideanSpace ℝ (Fin k)` is Borel measurable and `ψ n`
is globally Lipschitz, `(1 + ε)`-Lipschitz on `G n`, and `(1 - ε)⁻¹`-antilipschitz on `G n`. -/
theorem _root_.TauCeti.CountablyRectifiable.exists_disjoint_nearIsometric_cover {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} {M : Set E}
    (hM : TauCeti.CountablyRectifiable k M) (hMm : NullMeasurableSet M μHE[k])
    {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (G : ℕ → Set (EuclideanSpace ℝ (Fin k))) (ψ : ℕ → EuclideanSpace ℝ (Fin k) → E),
      (∀ n, MeasurableSet (G n)) ∧ (∀ n, ∃ Kψ : ℝ≥0, LipschitzWith Kψ (ψ n)) ∧
      (∀ n, LipschitzOnWith (1 + ε) (ψ n) (G n)) ∧
      (∀ n, AntilipschitzWith (1 - ε)⁻¹ ((G n).domRestrict (ψ n))) ∧
      (∀ n, ψ n '' G n ⊆ M) ∧ Pairwise (fun i j ↦ Disjoint (ψ i '' G i) (ψ j '' G j)) ∧
      (∀ n, MeasurableSet (ψ n '' G n)) ∧ μHE[k] (M \ ⋃ n, ψ n '' G n) = 0 := by
  obtain ⟨F_map, hF, hcover⟩ := hM.exists_lipschitzWith_cover
  choose KF hKF using hF
  choose P A hPm _ hAinj happ hPcover using fun m ↦
    (hKF m).exists_linear_approximation_cover (NNReal.coe_pos.mpr hε0)
  obtain ⟨M₁, hM₁m, hM₁_ae⟩ := hMm
  have hsymm : μHE[k] (M ∆ M₁) = 0 := measure_symmDiff_eq_zero_iff.mpr hM₁_ae
  let mOf (n : ℕ) := (Nat.unpair n).1; let jOf (n : ℕ) := (Nat.unpair n).2
  have hpatch (n : ℕ) : ∃ (G₀ : Set (EuclideanSpace ℝ (Fin k)))
      (ψ₀ : EuclideanSpace ℝ (Fin k) → E) (Kψ : ℝ≥0),
      MeasurableSet G₀ ∧ LipschitzWith Kψ ψ₀ ∧
      LipschitzOnWith (1 + ε) ψ₀ G₀ ∧ AntilipschitzWith (1 - ε)⁻¹ (G₀.domRestrict ψ₀) ∧
      ψ₀ '' G₀ ⊆ (F_map (mOf n) '' P (mOf n) (jOf n)) ∩ M ∧
      μHE[k] (((F_map (mOf n) '' P (mOf n) (jOf n)) ∩ M) \ ψ₀ '' G₀) = 0 := by
    rcases (P (mOf n) (jOf n)).eq_empty_or_nonempty with hemp | hne
    · refine ⟨∅, fun _ ↦ 0, 0, MeasurableSet.empty, LipschitzWith.const 0, by simp,
        fun x ↦ x.property.elim, by simp [hemp], by simp [hemp]⟩
    have hA := hAinj (mOf n) (jOf n) hne; let Alin := (A (mOf n) (jOf n)).toLinearMap
    let C : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
      (Alin.operatorAbsEquiv hA).toContinuousLinearEquiv
    let ψ₀ : EuclideanSpace ℝ (Fin k) → E := F_map (mOf n) ∘ C.symm
    let G_full := C '' (P (mOf n) (jOf n))
    let W := Alin.polarIsometry hA
    have hψ_app : ∀ u ∈ G_full, ∀ v ∈ G_full, ‖ψ₀ u - ψ₀ v - W (u - v)‖ ≤ ε * ‖W (u - v)‖ := by
      rintro _ ⟨x, hxP, rfl⟩ _ ⟨y, hyP, rfl⟩
      have hpol (z : EuclideanSpace ℝ (Fin k)) : W (C z) = A (mOf n) (jOf n) z := by
        have hCz : C z = Alin.operatorAbs z :=
          congrFun (LinearMap.coe_operatorAbsEquiv Alin hA) z
        rw [hCz, Alin.polarIsometry_apply, Alin.operatorAbsEquiv_symm_operatorAbs_apply]; rfl
      rw [map_sub, hpol x, hpol y, ← map_sub]
      simpa only [ψ₀, Function.comp_apply, C.symm_apply_apply] using
        happ (mOf n) (jOf n) x hxP y hyP
    have hlip_full : LipschitzOnWith (1 + ε) ψ₀ G_full :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        simp only [dist_eq_norm, NNReal.coe_add, NNReal.coe_one]
        have h := TauCeti.norm_sub_le_one_add_mul_norm_sub
          (A := W.toLinearMap.toContinuousLinearMap) hψ_app hu hv
        rwa [show ‖W.toLinearMap.toContinuousLinearMap u -
          W.toLinearMap.toContinuousLinearMap v‖ = ‖u - v‖ from
          (map_sub W.toLinearMap u v) ▸ W.norm_map (u - v)] at h
    have hanti_full : AntilipschitzWith (1 - ε)⁻¹ (G_full.domRestrict ψ₀) :=
      AntilipschitzWith.of_le_mul_dist fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
        simp only [Subtype.dist_eq, domRestrict_apply, dist_eq_norm, NNReal.coe_inv]
        rw [le_inv_mul_iff₀ (NNReal.coe_pos.mpr (tsub_pos_of_lt hε1)), NNReal.coe_sub hε1.le,
          NNReal.coe_one]
        have h := TauCeti.one_sub_mul_norm_sub_le_norm_sub
          (A := W.toLinearMap.toContinuousLinearMap) hψ_app hu hv
        rwa [show ‖W.toLinearMap.toContinuousLinearMap u -
          W.toLinearMap.toContinuousLinearMap v‖ = ‖u - v‖ from
          (map_sub W.toLinearMap u v) ▸ W.norm_map (u - v)] at h
    have hLip_ψ₀ := (hKF (mOf n)).comp C.symm.toContinuousLinearMap.lipschitzWith
    have hG_full_m : MeasurableSet G_full :=
      C.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (hPm (mOf n) (jOf n))
    have hnm : NullMeasurableSet (G_full ∩ ψ₀ ⁻¹' M) volume := by
      refine (hG_full_m.inter (hM₁m.preimage hLip_ψ₀.continuous.measurable)).nullMeasurableSet.congr
        (measure_symmDiff_eq_zero_iff.mp ?_)
      refine measure_mono_null (t := G_full ∩ ψ₀ ⁻¹' (M ∆ M₁))
        (fun u hu ↦ by simp only [mem_symmDiff, mem_inter_iff, mem_preimage] at hu ⊢; tauto)
        (volume_inter_preimage_eq_zero_of_antilipschitz hanti_full hsymm)
    obtain ⟨G₀, hG₀_sub, hG₀m, hG₀_ae⟩ := hnm.exists_measurable_subset_ae_eq
    have himg_full : ψ₀ '' (G_full ∩ ψ₀ ⁻¹' M) = (F_map (mOf n) '' P (mOf n) (jOf n)) ∩ M := by
      ext z; constructor
      · rintro ⟨_, ⟨⟨x, hxP, rfl⟩, hxM⟩, rfl⟩
        have hxM' : F_map (mOf n) x ∈ M := by
          simpa only [mem_preimage, ψ₀, Function.comp_apply, C.symm_apply_apply] using hxM
        simpa only [ψ₀, Function.comp_apply, C.symm_apply_apply] using ⟨⟨x, hxP, rfl⟩, hxM'⟩
      · rintro ⟨⟨x, hxP, rfl⟩, hxM⟩
        refine ⟨C x, ⟨⟨x, hxP, rfl⟩, ?_⟩,
          by simp only [ψ₀, Function.comp_apply, C.symm_apply_apply]⟩
        simpa only [mem_preimage, ψ₀, Function.comp_apply, C.symm_apply_apply] using hxM
    have hnull_rem : μHE[k] (((F_map (mOf n) '' P (mOf n) (jOf n)) ∩ M) \ ψ₀ '' G₀) = 0 := by
      rw [← himg_full]
      have hdiff_sub : ψ₀ '' (G_full ∩ ψ₀ ⁻¹' M) \ ψ₀ '' G₀ ⊆ ψ₀ '' ((G_full ∩ ψ₀ ⁻¹' M) \ G₀) := by
        rintro _ ⟨⟨u, hu, rfl⟩, hnot⟩; exact ⟨u, ⟨hu, fun hu₀ ↦ hnot ⟨u, hu₀, rfl⟩⟩, rfl⟩
      refine measure_mono_null hdiff_sub (nonpos_iff_eq_zero.mp ?_)
      have hle := (hLip_ψ₀.lipschitzOnWith (s := (G_full ∩ ψ₀ ⁻¹' M) \ G₀))
        |>.euclideanHausdorffMeasure_image_le k
      rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, (ae_eq_set.mp hG₀_ae).2, mul_zero]
        at hle
    exact ⟨G₀, ψ₀, _, hG₀m, hLip_ψ₀, hlip_full.mono (hG₀_sub.trans inter_subset_left),
      fun x y ↦ hanti_full ⟨x.val, (hG₀_sub x.property).1⟩ ⟨y.val, (hG₀_sub y.property).1⟩,
      himg_full ▸ image_mono hG₀_sub, hnull_rem⟩
  choose G₀ ψ hKψ hG₀m hLip_glob hLip_on hAnti₀ himg_sub hrem_null using hpatch
  let S (n : ℕ) : Set E := ψ n '' G₀ n
  have hSm (n : ℕ) : MeasurableSet (S n) := (hG₀m n).image_of_continuousOn_injOn
    (hLip_glob n).continuous.continuousOn (injOn_iff_injective.mpr (hAnti₀ n).injective)
  let G (n : ℕ) : Set (EuclideanSpace ℝ (Fin k)) := G₀ n ∩ ψ n ⁻¹' disjointed S n
  have hGm (n : ℕ) : MeasurableSet (G n) :=
    (hG₀m n).inter ((MeasurableSet.disjointed hSm n).preimage (hLip_glob n).continuous.measurable)
  have himg (n : ℕ) : ψ n '' G n = disjointed S n := by
    ext z; constructor
    · rintro ⟨u, ⟨_, huD⟩, rfl⟩; exact huD
    · intro hzD; obtain ⟨u, huG₀, rfl⟩ := disjointed_subset S n hzD; exact ⟨u, ⟨huG₀, hzD⟩, rfl⟩
  refine ⟨G, ψ, hGm, fun n ↦ ⟨hKψ n, hLip_glob n⟩, fun n ↦ (hLip_on n).mono inter_subset_left,
    fun n x y ↦ hAnti₀ n ⟨x.val, x.property.1⟩ ⟨y.val, y.property.1⟩,
    fun n ↦ by
      rw [himg n]
      exact (disjointed_subset S n).trans ((himg_sub n).trans inter_subset_right),
    fun i j hij ↦ by
      change Disjoint (ψ i '' G i) (ψ j '' G j)
      rw [himg i, himg j]
      exact disjoint_disjointed S hij,
    fun n ↦ himg n ▸ MeasurableSet.disjointed hSm n, ?_⟩
  simp_rw [himg, iUnion_disjointed]
  have hdrop (m : ℕ) : μHE[k] (range (F_map m) \ ⋃ j, F_map m '' P m j) = 0 := by
    simpa only [finrank_euclideanSpace_fin] using hPcover m
  refine measure_mono_null (fun z ⟨hzM, hzU⟩ ↦ ?_)
    (measure_union_null hcover (measure_union_null (measure_iUnion_null hdrop)
      (measure_iUnion_null hrem_null)))
  by_cases hzF : z ∈ ⋃ m, range (F_map m)
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hzF
    by_cases hj : z ∈ ⋃ j, F_map m '' P m j
    · obtain ⟨j, hzj⟩ := mem_iUnion.mp hj
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨Nat.pair m j,
        ⟨by simp only [mOf, jOf, Nat.unpair_pair]; exact ⟨hzj, hzM⟩,
          fun hzS ↦ hzU (mem_iUnion.mpr ⟨Nat.pair m j, hzS⟩)⟩⟩))
    · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨m, hm, hj⟩))
  · exact Or.inl ⟨hzM, hzF⟩

end FoundationalTools

end MeasureTheory
