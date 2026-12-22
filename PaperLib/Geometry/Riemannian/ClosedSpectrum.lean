module


public import PaperLib.Analysis.Spectral.FormPerturbation
public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import PaperLib.Geometry.Riemannian.WarpedSurface
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
public import TauCeti.Analysis.Complex.Fuchsian.Covolume
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Isometry
import TauCeti.MeasureTheory.Group.Action
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Variational Spectrum on Closed Riemannian Manifolds and Hyperbolic Area-Diameter Bounds

This module develops two complementary pieces of Riemannian and hyperbolic spectral geometry:

1. **Variational Laplace–Beltrami eigenvalues and spectral gaps on closed manifolds**
   (`namespace TauCeti.Manifold`):
   On a compact smooth boundaryless Riemannian manifold `(M, g)`:
   - the continuous `L²` mass bilinear form `SobolevH1.massForm` on `SobolevH1 I M` and smooth
     bilinear forms `closedMassBilinForm` and `closedDirichletBilinForm` on `C^∞⟮I, M; ℝ⟯`, with
     positivity and symmetry;
   - the `0`-indexed variational Laplace–Beltrami eigenvalues `laplaceEigenvalue I M k`
     (`λ₀ = 0 ≤ λ₁ ≤ λ₂ ≤ ...`), smooth density reduction `laplaceEigenvalue_eq_smooth`,
     subspace upper bounds, Dirichlet domain comparison
     `laplaceEigenvalue_le_dirichletEigenvalue`, and the eigenfunction Rayleigh identity;
   - the `i`-th spectral gap
     `spectralGap I M i := laplaceEigenvalue I M i - laplaceEigenvalue I M (i - 1)`;
   - exact Riemannian isometry invariance (`laplaceEigenvalue_eq_of_isometry`,
     `spectralGap_eq_of_isometry`).
2. **Exact hyperbolic disk area and Gauss–Bonnet diameter lower bounds**
   (`namespace UpperHalfPlane`, `namespace Real`, `namespace Subgroup`):
   - exact area `2π (cosh R - 1)` of any open or closed hyperbolic metric ball of radius `R ≥ 0` in
     `ℍ` (`UpperHalfPlane.volume_ball_eq`, `UpperHalfPlane.volume_closedBall_eq`);
   - covolume upper bound for fundamental domains contained in a closed hyperbolic ball and the
     resulting logarithmic genus-diameter lower bounds `log (2g - 1) ≤ D` and `log g ≤ D`
     (`Subgroup.covolume_le_two_pi_mul_cosh_sub_one_of_subset_closedBall`,
     `Real.log_two_mul_sub_one_le_of_area_le`, `Subgroup.log_le_diam_of_covolume_eq`).
3. **Concrete non-vacuity witnesses**:
   - flat unit circle `WithMetric (flatAddCircleMetric 1)`;
   - hyperbolic balls of radius `0` and `1` in `ℍ`;
   - genus-`2` hyperbolic surface group `TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup`.

## Main declarations

* `TauCeti.Manifold.SobolevH1.massForm`, `TauCeti.Manifold.SobolevH1.isPosDefOn_massForm`,
  `TauCeti.Manifold.SobolevH1.dirichletForm_isNonnegOn`.
* `TauCeti.Manifold.closedMassBilinForm`, `TauCeti.Manifold.closedDirichletBilinForm`,
  `TauCeti.Manifold.isPosDefOn_closedMassBilinForm`.
* `TauCeti.Manifold.laplaceEigenvalue`, `TauCeti.Manifold.laplaceEigenvalue_zero`,
  `TauCeti.Manifold.laplaceEigenvalue_mono`, `TauCeti.Manifold.laplaceEigenvalue_eq_smooth`,
  `TauCeti.Manifold.laplaceEigenvalue_le_of_subspace`,
  `TauCeti.Manifold.laplaceEigenvalue_le_dirichletEigenvalue`,
  `TauCeti.Manifold.dirichletForm_ofSmooth_eq_of_neg_laplaceBeltrami_eq`.
* `TauCeti.Manifold.spectralGap`, `TauCeti.Manifold.spectralGap_one`,
  `TauCeti.Manifold.spectralGap_nonneg`, `TauCeti.Manifold.spectralGap_le_laplaceEigenvalue`,
  `TauCeti.Manifold.sub_laplaceEigenvalue_nonneg`.
* `TauCeti.Manifold.laplaceEigenvalue_eq_of_isometry`,
  `TauCeti.Manifold.spectralGap_eq_of_isometry`.
* `UpperHalfPlane.volume_ball_eq`, `UpperHalfPlane.volume_closedBall_eq`.
* `Subgroup.covolume_le_two_pi_mul_cosh_sub_one_of_subset_closedBall`,
  `Real.log_two_mul_sub_one_le_of_area_le`, `Subgroup.log_le_diam_of_covolume_eq`.
* `TauCeti.Manifold.witness_laplaceEigenvalue_flatAddCircle`,
  `UpperHalfPlane.witness_volume_ball_zero_and_one`,
  `Subgroup.witness_log_three_le_diam_hyperbolicSurfaceGroup`.

## References

* Yunhui Wu, Haohao Zhang, Xuwen Zhu, *Degenerating hyperbolic surfaces and spectral gaps for
  large genus*, arXiv:2201.03056 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle MeasureTheory Set TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff ENNReal InnerProductSpace Manifold MatrixGroups Pointwise

/-! ### Part A: Variational Laplace–Beltrami Eigenvalues and Spectral Gaps on Closed Manifolds -/

namespace TauCeti.Manifold

section ClosedForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace SobolevH1

/-- Continuous `L²` mass bilinear form on `SobolevH1 I M`. -/
def massForm : SobolevH1 I M →L[ℝ] SobolevH1 I M →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (toLp (I := I) (M := M)) (toLp (I := I) (M := M))

theorem massForm_apply (w v : SobolevH1 I M) : massForm w v = ⟪toLp w, toLp v⟫_ℝ := (rfl)

@[simp]
theorem massForm_ofSmooth (u v : C^∞⟮I, M; ℝ⟯) :
    massForm (ofSmooth u) (ofSmooth v) = ∫ x, u x * v x ∂riemannianVolume I M := by
  rw [massForm_apply, inner_toLp_ofSmooth]

theorem massForm_comm (w v : SobolevH1 I M) : massForm w v = massForm v w := by
  rw [massForm_apply, massForm_apply, real_inner_comm]

theorem massForm_self_nonneg (w : SobolevH1 I M) : 0 ≤ massForm w w := by
  rw [massForm_apply]; exact real_inner_self_nonneg

lemma massForm_isNonnegOn :
    (massForm (I := I) (M := M)).toBilinForm.IsNonnegOn ⊤ := fun w _ ↦ massForm_self_nonneg w

lemma dirichletForm_isNonnegOn :
    (dirichletForm (I := I) (M := M)).toBilinForm.IsNonnegOn ⊤ :=
  fun w _ ↦ dirichletForm_self_nonneg w

section ClosedPosDef

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- `SobolevH1.massForm` is strictly positive definite on `SobolevH1 I M`. -/
theorem isPosDefOn_massForm :
    (massForm (I := I) (M := M)).toBilinForm.IsPosDefOn ⊤ := fun w _ hwne ↦ by
  change 0 < massForm w w
  rw [massForm_apply]
  exact real_inner_self_pos.mpr fun h0 ↦ hwne (toLp_injective (by simpa using h0))

end ClosedPosDef

end SobolevH1

private lemma integrable_mul_smooth {u v : C^∞⟮I, M; ℝ⟯} :
    Integrable (fun x ↦ u x * v x) (riemannianVolume I M) :=
  ((map_continuous u).mul (map_continuous v)).integrable_of_compactSpace

private lemma integrable_inner_mgradient_smooth {u v : C^∞⟮I, M; ℝ⟯} :
    Integrable (fun x ↦ ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ)
      (riemannianVolume I M) :=
  (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
    (v.contMDiff.of_le (by simp))).integrable_of_compactSpace

variable (I M) in
/-- The `L²` mass bilinear form `(u, v) ↦ ∫ u v dV` on `C^∞⟮I, M; ℝ⟯`. -/
def closedMassBilinForm : BilinForm ℝ C^∞⟮I, M; ℝ⟯ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∫ x, u x * v x ∂riemannianVolume I M)
    (fun u v w ↦ by
      simp only [ContMDiffMap.coe_add, Pi.add_apply, add_mul]
      exact integral_add integrable_mul_smooth integrable_mul_smooth)
    (fun c u v ↦ by
      simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        integral_const_mul])
    (fun u v w ↦ by
      simp only [ContMDiffMap.coe_add, Pi.add_apply, mul_add]
      exact integral_add integrable_mul_smooth integrable_mul_smooth)
    (fun c u v ↦ by
      simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
        integral_const_mul])

variable (I M) in
/-- The Dirichlet energy bilinear form `(u, v) ↦ ∫ ⟪∇u, ∇v⟫ dV` on `C^∞⟮I, M; ℝ⟯`. -/
def closedDirichletBilinForm : BilinForm ℝ C^∞⟮I, M; ℝ⟯ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M)
    (fun u v w ↦ by
      rw [ContMDiffMap.coe_add,
        mgradient_add ((u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
          ((v.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)]
      simp only [Pi.add_apply, inner_add_left]
      exact integral_add integrable_inner_mgradient_smooth integrable_inner_mgradient_smooth)
    (fun c u v ↦ by
      simp only [ContMDiffMap.coe_smul, mgradient_smul, Pi.smul_apply, inner_smul_left,
        conj_trivial, integral_const_mul, smul_eq_mul])
    (fun u v w ↦ by
      rw [ContMDiffMap.coe_add,
        mgradient_add ((v.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
          ((w.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)]
      simp only [Pi.add_apply, inner_add_right]
      exact integral_add integrable_inner_mgradient_smooth integrable_inner_mgradient_smooth)
    (fun c u v ↦ by
      simp only [ContMDiffMap.coe_smul, mgradient_smul, Pi.smul_apply, inner_smul_right,
        integral_const_mul, smul_eq_mul])

@[simp]
lemma closedMassBilinForm_apply (u v : C^∞⟮I, M; ℝ⟯) :
    closedMassBilinForm I M u v = ∫ x, u x * v x ∂riemannianVolume I M := (rfl)

@[simp]
lemma closedDirichletBilinForm_apply (u v : C^∞⟮I, M; ℝ⟯) :
    closedDirichletBilinForm I M u v =
      ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂riemannianVolume I M :=
  (rfl)

lemma closedMassBilinForm_comm (u v : C^∞⟮I, M; ℝ⟯) :
    closedMassBilinForm I M u v = closedMassBilinForm I M v u := by
  simp only [closedMassBilinForm_apply, mul_comm]

lemma closedDirichletBilinForm_comm (u v : C^∞⟮I, M; ℝ⟯) :
    closedDirichletBilinForm I M u v = closedDirichletBilinForm I M v u := by
  simp only [closedDirichletBilinForm_apply, real_inner_comm]

lemma closedMassBilinForm_self_nonneg (u : C^∞⟮I, M; ℝ⟯) : 0 ≤ closedMassBilinForm I M u u := by
  rw [closedMassBilinForm_apply]; exact integral_nonneg fun x ↦ mul_self_nonneg (u x)

lemma closedDirichletBilinForm_self_nonneg (u : C^∞⟮I, M; ℝ⟯) :
    0 ≤ closedDirichletBilinForm I M u u := by
  rw [closedDirichletBilinForm_apply]; exact integral_nonneg fun _ ↦ real_inner_self_nonneg

lemma closedMassBilinForm_isNonnegOn :
    (closedMassBilinForm I M).IsNonnegOn ⊤ := fun u _ ↦ closedMassBilinForm_self_nonneg u

lemma closedDirichletBilinForm_isNonnegOn :
    (closedDirichletBilinForm I M).IsNonnegOn ⊤ :=
  fun u _ ↦ closedDirichletBilinForm_self_nonneg u

/-- `closedMassBilinForm I M` is strictly positive definite on `C^∞⟮I, M; ℝ⟯`. -/
theorem isPosDefOn_closedMassBilinForm :
    (closedMassBilinForm I M).IsPosDefOn ⊤ := by
  intro u _ hune
  refine lt_of_le_of_ne (closedMassBilinForm_self_nonneg u) (Ne.symm fun h0 ↦ hune ?_)
  rw [closedMassBilinForm_apply] at h0
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_self_nonneg (u x))
    integrable_mul_smooth).mp h0
  have heq := ((map_continuous u).mul (map_continuous u)).ae_eq_iff_eq (riemannianVolume I M)
    continuous_const |>.mp hae
  exact DFunLike.ext _ _ fun x ↦ mul_self_eq_zero.mp (congrFun heq x)

end ClosedForms

/-! ### Variational Laplace–Beltrami Eigenvalues -/

section LaplaceEigenvalues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The `k`-th (0-indexed) variational Laplace–Beltrami eigenvalue of a compact Riemannian
manifold `(M, g)` on `SobolevH1 I M`: `λ₀ = 0 ≤ λ₁ ≤ λ₂ ≤ ...`. -/
def laplaceEigenvalue (k : ℕ) : ℝ :=
  (SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.courantFischer
    (SobolevH1.massForm (I := I) (M := M)).toBilinForm ⊤ k

variable {I} {M}

lemma laplaceEigenvalue_def (k : ℕ) :
    laplaceEigenvalue I M k =
      (SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.courantFischer
        (SobolevH1.massForm (I := I) (M := M)).toBilinForm ⊤ k := (rfl)

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Every variational Laplace–Beltrami eigenvalue on a closed manifold is nonnegative. -/
theorem laplaceEigenvalue_nonneg (k : ℕ) : 0 ≤ laplaceEigenvalue I M k := by
  rw [laplaceEigenvalue_def]
  exact LinearMap.BilinForm.courantFischer_nonneg SobolevH1.dirichletForm_isNonnegOn
    SobolevH1.isPosDefOn_massForm k

/-- On a nonempty closed Riemannian manifold, the `0`-th Laplace–Beltrami eigenvalue vanishes:
`λ₀(M) = 0`. -/
theorem laplaceEigenvalue_zero [Nonempty M] : laplaceEigenvalue I M 0 = 0 := by
  refine le_antisymm ?_ (laplaceEigenvalue_nonneg 0)
  let u₁ : C^∞⟮I, M; ℝ⟯ := 1
  have hu₁_ne : SobolevH1.ofSmooth u₁ ≠ 0 := SobolevH1.ofSmooth_one_ne_zero
  have hle := LinearMap.BilinForm.courantFischer_zero_le_rayleighQuotient
    (a := (SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm)
    (b := (SobolevH1.massForm (I := I) (M := M)).toBilinForm)
    Submodule.mem_top hu₁_ne
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      SobolevH1.dirichletForm_isNonnegOn SobolevH1.isPosDefOn_massForm 0)
  have hray : (SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.rayleighQuotient
      (SobolevH1.massForm (I := I) (M := M)).toBilinForm (SobolevH1.ofSmooth u₁) = 0 := by
    rw [LinearMap.BilinForm.rayleighQuotient_def]
    simp only [ContinuousLinearMap.toBilinForm_apply, SobolevH1.dirichletForm_ofSmooth, u₁,
      ContMDiffMap.coe_one, Pi.one_def, mgradient_const, Pi.zero_apply, inner_zero_left,
      integral_zero, zero_div]
  rw [← laplaceEigenvalue_def, hray] at hle
  exact hle

/-- Stepwise monotonicity of variational Laplace–Beltrami eigenvalues: `λ_k ≤ λ_{k+1}`. -/
theorem laplaceEigenvalue_le_succ {k : ℕ}
    (hne : ((SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.courantFischerSet
      (SobolevH1.massForm (I := I) (M := M)).toBilinForm ⊤ (k + 1)).Nonempty) :
    laplaceEigenvalue I M k ≤ laplaceEigenvalue I M (k + 1) := by
  rw [laplaceEigenvalue_def, laplaceEigenvalue_def]
  exact LinearMap.BilinForm.courantFischer_le_succ hne
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      SobolevH1.dirichletForm_isNonnegOn SobolevH1.isPosDefOn_massForm k)
    fun W' _ hFin _ ↦ LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite
      (SobolevH1.isPosDefOn_massForm.mono le_top)

private lemma courantFischerSet_nonempty_of_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    {a b : BilinForm ℝ X} {V : Submodule ℝ X} {j k : ℕ} (hjk : j ≤ k)
    (hne : (a.courantFischerSet b V k).Nonempty) :
    (a.courantFischerSet b V j).Nonempty := by
  obtain ⟨_, W', ⟨hW'V, hFin', hDim'⟩, rfl⟩ := hne
  obtain ⟨W, hWW', hFin, hDim⟩ :=
    @LinearMap.BilinForm.exists_submodule_le_finrank_eq X _ _ W' hFin' (j + 1) (by omega)
  exact ⟨_, W, ⟨hWW'.trans hW'V, hFin, hDim⟩, rfl⟩

/-- Monotonicity of variational Laplace–Beltrami eigenvalues: `j ≤ k → λ_j ≤ λ_k`. -/
theorem laplaceEigenvalue_mono {j k : ℕ} (hjk : j ≤ k)
    (hne : ((SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.courantFischerSet
      (SobolevH1.massForm (I := I) (M := M)).toBilinForm ⊤ k).Nonempty) :
    laplaceEigenvalue I M j ≤ laplaceEigenvalue I M k := by
  induction k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · rfl
    · have hne_k := courantFischerSet_nonempty_of_le (by omega : k ≤ k + 1) hne
      exact (ih (by omega) hne_k).trans (laplaceEigenvalue_le_succ hne)

private lemma dense_range_submodule_closed {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup X] [Module ℝ X] {f : X →ₗ[ℝ] Y} (hdense : DenseRange f) :
    ∀ x ∈ (⊤ : Submodule ℝ Y), ∀ ε > 0, ∃ y ∈ LinearMap.range f, ‖x - y‖ < ε :=
  fun x _ ε hε ↦ by
    obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp hdense x ε hε
    rw [dist_eq_norm] at hz
    exact ⟨f z, ⟨z, rfl⟩, hz⟩

/-- **Smooth density reduction** for closed-manifold Laplace–Beltrami eigenvalues:
`laplaceEigenvalue I M k` equals the Courant–Fischer infimum over `C^∞⟮I, M; ℝ⟯`. -/
theorem laplaceEigenvalue_eq_smooth {k : ℕ}
    (hne :
      ((closedDirichletBilinForm I M).courantFischerSet (closedMassBilinForm I M) ⊤ k).Nonempty) :
    laplaceEigenvalue I M k =
      (closedDirichletBilinForm I M).courantFischer (closedMassBilinForm I M) ⊤ k := by
  have hcomp_d : (SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.comp
      SobolevH1.ofSmooth SobolevH1.ofSmooth = closedDirichletBilinForm I M := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, ContinuousLinearMap.toBilinForm_apply,
      SobolevH1.dirichletForm_ofSmooth, closedDirichletBilinForm_apply]
  have hcomp_m : (SobolevH1.massForm (I := I) (M := M)).toBilinForm.comp
      SobolevH1.ofSmooth SobolevH1.ofSmooth = closedMassBilinForm I M := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, ContinuousLinearMap.toBilinForm_apply,
      SobolevH1.massForm_ofSmooth, closedMassBilinForm_apply]
  have hne_H1 := courantFischerSet_nonempty_of_smooth SobolevH1.ofSmooth_injective
    (a := (SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm)
    (b := (SobolevH1.massForm (I := I) (M := M)).toBilinForm) (by rwa [hcomp_d, hcomp_m])
  rw [laplaceEigenvalue_def,
    LinearMap.BilinForm.courantFischer_eq_of_dense_submodule
      SobolevH1.dirichletForm SobolevH1.massForm le_top
      (dense_range_submodule_closed SobolevH1.denseRange_ofSmooth)
      SobolevH1.isPosDefOn_massForm SobolevH1.dirichletForm_isNonnegOn hne_H1,
    ← Submodule.map_top,
    ← LinearMap.BilinForm.courantFischer_comp_of_injective _ _
      SobolevH1.ofSmooth_injective ⊤ k,
    hcomp_d, hcomp_m]

/-- Test-subspace upper bound for the `k`-th Laplace–Beltrami eigenvalue on `SobolevH1 I M`. -/
theorem laplaceEigenvalue_le_of_subspace {W : Submodule ℝ (SobolevH1 I M)} [Module.Finite ℝ W]
    {k : ℕ} (hDim : Module.finrank ℝ W = k + 1) {μ : ℝ}
    (hW : ∀ w ∈ W, SobolevH1.dirichletForm w w ≤ μ * SobolevH1.massForm w w) :
    laplaceEigenvalue I M k ≤ μ := by
  rw [laplaceEigenvalue_def]
  exact LinearMap.BilinForm.courantFischer_le_of_subspace le_top hDim
    SobolevH1.isPosDefOn_massForm
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      SobolevH1.dirichletForm_isNonnegOn SobolevH1.isPosDefOn_massForm k)
    hW

/-- Domain monotonicity from a closed manifold `M` to any open subset `Ω : Opens M`:
`λ_k(M) ≤ λ_{k+1}^D(Ω)`. -/
theorem laplaceEigenvalue_le_dirichletEigenvalue
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (Ω : Opens M) {k : ℕ}
    (hne : ((dirichletBilinForm I Ω).courantFischerSet (massBilinForm I Ω) ⊤ k).Nonempty) :
    laplaceEigenvalue I M k ≤ dirichletEigenvalue I Ω k := by
  let ι : SmoothCompactSupport I Ω →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ := (smoothCompactSupport I Ω).subtype
  have hι_inj : Function.Injective ι := Subtype.coe_injective
  have hcomp_d : (closedDirichletBilinForm I M).comp ι ι = dirichletBilinForm I Ω := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, closedDirichletBilinForm_apply,
      dirichletBilinForm_apply, ι, Submodule.coe_subtype]
    rfl
  have hcomp_m : (closedMassBilinForm I M).comp ι ι = massBilinForm I Ω := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, closedMassBilinForm_apply,
      massBilinForm_apply, ι, Submodule.coe_subtype]
    rfl
  have hne_M := courantFischerSet_nonempty_of_smooth
    (a := closedDirichletBilinForm I M) (b := closedMassBilinForm I M)
    hι_inj (by rwa [hcomp_d, hcomp_m])
  rw [laplaceEigenvalue_eq_smooth hne_M, dirichletEigenvalue_eq_smooth hne,
    ← hcomp_d, ← hcomp_m,
    LinearMap.BilinForm.courantFischer_comp_of_injective _ _ hι_inj ⊤ k]
  obtain ⟨_, W, ⟨_, hFin, hDim⟩, rfl⟩ := hne
  let eW : W ≃ₗ[ℝ] W.map ι := Submodule.equivMapOfInjective ι hι_inj W
  exact LinearMap.BilinForm.courantFischer_le_of_le le_top
    ⟨_, W.map ι, ⟨Submodule.map_mono le_top, Module.Finite.equiv eW,
      by rw [← eW.finrank_eq, hDim]⟩, rfl⟩
    (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
      closedDirichletBilinForm_isNonnegOn isPosDefOn_closedMassBilinForm k)

/-- **Eigenfunction Rayleigh identity**: if `-Δφ = μ φ` everywhere on `M`, then
`D(φ, φ) = μ M(φ, φ)`. -/
theorem dirichletForm_ofSmooth_eq_mul_massForm_of_neg_laplaceBeltrami_eq
    {φ : C^∞⟮I, M; ℝ⟯} {μ : ℝ}
    (hEig : ∀ x : M, -laplaceBeltrami I (φ : M → ℝ) x = μ * φ x) :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth φ) (SobolevH1.ofSmooth φ) =
      μ * SobolevH1.massForm (SobolevH1.ofSmooth φ) (SobolevH1.ofSmooth φ) := by
  rw [SobolevH1.dirichletForm_ofSmooth_right, SobolevH1.massForm_ofSmooth]
  have hpt : ∀ x : M, φ x * -laplaceBeltrami I (φ : M → ℝ) x = μ * (φ x * φ x) := fun x ↦ by
    rw [hEig x]; ring
  calc ∫ x, SobolevH1.toLp (SobolevH1.ofSmooth φ) x * -laplaceBeltrami I (φ : M → ℝ) x
        ∂riemannianVolume I M
      = ∫ x, φ x * -laplaceBeltrami I (φ : M → ℝ) x ∂riemannianVolume I M := by
          refine integral_congr_ae ?_
          filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq φ] with x hx
          rw [hx]
    _ = ∫ x, μ * (φ x * φ x) ∂riemannianVolume I M :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = μ * ∫ x, φ x * φ x ∂riemannianVolume I M := integral_const_mul μ _

/-- **Normalized eigenfunction Rayleigh identity**: if `-Δφ = μ φ` everywhere and
`∫ φ² dV = 1`, then `D(φ, φ) = μ` and `0 ≤ μ`. -/
theorem dirichletForm_ofSmooth_eq_of_neg_laplaceBeltrami_eq
    {φ : C^∞⟮I, M; ℝ⟯} {μ : ℝ}
    (hEig : ∀ x : M, -laplaceBeltrami I (φ : M → ℝ) x = μ * φ x)
    (hNorm : ∫ x, φ x ^ 2 ∂riemannianVolume I M = 1) :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth φ) (SobolevH1.ofSmooth φ) = μ ∧ 0 ≤ μ := by
  have hm : SobolevH1.massForm (SobolevH1.ofSmooth φ) (SobolevH1.ofSmooth φ) = 1 := by
    simpa only [SobolevH1.massForm_ofSmooth, ← sq] using hNorm
  have hd := dirichletForm_ofSmooth_eq_mul_massForm_of_neg_laplaceBeltrami_eq hEig
  rw [hm, mul_one] at hd
  exact ⟨hd, hd ▸ SobolevH1.dirichletForm_self_nonneg _⟩

end LaplaceEigenvalues

/-! ### The `i`-th Spectral Gap -/

section SpectralGap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The `i`-th spectral gap `λ_i(M) - λ_{i - 1}(M)` of a compact Riemannian manifold `(M, g)`. -/
def spectralGap (i : ℕ) : ℝ :=
  laplaceEigenvalue I M i - laplaceEigenvalue I M (i - 1)

variable {I} {M}

lemma spectralGap_def (i : ℕ) :
    spectralGap I M i = laplaceEigenvalue I M i - laplaceEigenvalue I M (i - 1) := (rfl)

@[simp]
lemma spectralGap_zero : spectralGap I M 0 = 0 := by
  simp [spectralGap_def]

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- On a nonempty closed manifold, the first spectral gap equals `λ₁(M)`. -/
theorem spectralGap_one [Nonempty M] :
    spectralGap I M 1 = laplaceEigenvalue I M 1 := by
  rw [spectralGap_def, Nat.sub_self, laplaceEigenvalue_zero, sub_zero]

/-- Nonnegativity of the `i`-th spectral gap (`1 ≤ i`) when `SobolevH1 I M` admits an
`(i + 1)`-dimensional subspace. -/
theorem spectralGap_nonneg {i : ℕ} (hi : 1 ≤ i)
    (hne : ((SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.courantFischerSet
      (SobolevH1.massForm (I := I) (M := M)).toBilinForm ⊤ i).Nonempty) :
    0 ≤ spectralGap I M i := by
  rw [spectralGap_def, sub_nonneg]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using laplaceEigenvalue_le_succ hne

/-- Every spectral gap is at most the corresponding eigenvalue: `spectralGap I M i ≤ λ_i(M)`. -/
theorem spectralGap_le_laplaceEigenvalue (i : ℕ) :
    spectralGap I M i ≤ laplaceEigenvalue I M i := by
  rw [spectralGap_def]
  exact sub_le_self _ (laplaceEigenvalue_nonneg (i - 1))

/-- Difference `λ_k(M) - λ_j(M)` is nonnegative whenever `j ≤ k` and `SobolevH1 I M` admits a
`(k + 1)`-dimensional subspace. -/
theorem sub_laplaceEigenvalue_nonneg {j k : ℕ} (hjk : j ≤ k)
    (hne : ((SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.courantFischerSet
      (SobolevH1.massForm (I := I) (M := M)).toBilinForm ⊤ k).Nonempty) :
    0 ≤ laplaceEigenvalue I M k - laplaceEigenvalue I M j :=
  sub_nonneg.mpr (laplaceEigenvalue_mono hjk hne)

/-- `λ_i(M) - spectralGap I M i` is nonnegative for every `i`. -/
theorem laplaceEigenvalue_sub_spectralGap_nonneg (i : ℕ) :
    0 ≤ laplaceEigenvalue I M i - spectralGap I M i := by
  rw [spectralGap_def, sub_sub_cancel]
  exact laplaceEigenvalue_nonneg (i - 1)

end SpectralGap

/-! ### Riemannian Isometry Invariance -/

section SmoothMapIsometryDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Pullback equivalence `C^∞⟮J, N; ℝ⟯ ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯` induced by a Riemannian isometry
`Φ : RiemannianIsometry I J M N`. -/
def smoothMapIsometryEquiv (Φ : RiemannianIsometry I J M N) :
    C^∞⟮J, N; ℝ⟯ ≃ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun u := ⟨(u : N → ℝ) ∘ Φ, u.contMDiff.comp Φ.contMDiff⟩
  invFun v := ⟨(v : M → ℝ) ∘ Φ.symm, v.contMDiff.comp Φ.symm.contMDiff⟩
  left_inv u := DFunLike.ext _ _ fun y ↦ by simp
  right_inv v := DFunLike.ext _ _ fun x ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma smoothMapIsometryEquiv_coe (Φ : RiemannianIsometry I J M N) (u : C^∞⟮J, N; ℝ⟯) :
    ((smoothMapIsometryEquiv Φ u : C^∞⟮I, M; ℝ⟯) : M → ℝ) = (u : N → ℝ) ∘ Φ := (rfl)

@[simp]
lemma smoothMapIsometryEquiv_symm_coe (Φ : RiemannianIsometry I J M N) (v : C^∞⟮I, M; ℝ⟯) :
    (((smoothMapIsometryEquiv Φ).symm v : C^∞⟮J, N; ℝ⟯) : N → ℝ) = (v : M → ℝ) ∘ Φ.symm := (rfl)

end SmoothMapIsometryDef

section ClosedIsometryInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [CompactSpace N] [IsManifold J 1 N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace J y)]

/-- **Isometry invariance of variational Laplace–Beltrami eigenvalues** on closed Riemannian
manifolds. -/
theorem laplaceEigenvalue_eq_of_isometry (Φ : RiemannianIsometry I J M N) (k : ℕ) :
    laplaceEigenvalue I M k = laplaceEigenvalue J N k := by
  let E_iso := SobolevH1.compRiemannianIsometry Φ
  have hmass :
      (SobolevH1.massForm (I := I) (M := M)).toBilinForm.comp
        E_iso.toLinearEquiv.toLinearMap E_iso.toLinearEquiv.toLinearMap =
      (SobolevH1.massForm (I := J) (M := N)).toBilinForm := by
    ext w v
    exact SobolevH1.inner_toLp_compRiemannianIsometry Φ w v
  have hdir :
      (SobolevH1.dirichletForm (I := I) (M := M)).toBilinForm.comp
        E_iso.toLinearEquiv.toLinearMap E_iso.toLinearEquiv.toLinearMap =
      (SobolevH1.dirichletForm (I := J) (M := N)).toBilinForm := by
    ext w v
    exact SobolevH1.dirichletForm_compRiemannianIsometry Φ w v
  have htop : (⊤ : Submodule ℝ (SobolevH1 J N)).map E_iso.toLinearEquiv.toLinearMap = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]; exact E_iso.surjective
  rw [laplaceEigenvalue_def, laplaceEigenvalue_def, ← htop,
    ← LinearMap.BilinForm.courantFischer_comp_linearEquiv _ _ E_iso.toLinearEquiv, hdir, hmass]

/-- **Isometry invariance of spectral gaps** on closed Riemannian manifolds. -/
theorem spectralGap_eq_of_isometry (Φ : RiemannianIsometry I J M N) (i : ℕ) :
    spectralGap I M i = spectralGap J N i := by
  rw [spectralGap_def, spectralGap_def,
    laplaceEigenvalue_eq_of_isometry Φ i, laplaceEigenvalue_eq_of_isometry Φ (i - 1)]

end ClosedIsometryInvariance

end TauCeti.Manifold

/-! ### Part B: Exact Hyperbolic Disk Area and Genus-Diameter Lower Bound -/

namespace UpperHalfPlane

private lemma det_toSpanSingleton_restrictScalars (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = Complex.normSq c := by
  let L : ℂ →ₗ[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap
  change LinearMap.det L = Complex.normSq c
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [L, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.normSq_apply]

private lemma invCayley_im_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ) * w) / (1 - w)).im := by
  have hw1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hw)
  have him :
      (((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ) * w) / (1 - w)).im =
        (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    rw [Complex.div_im]
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_im, Complex.conj_re, Complex.sub_re,
      Complex.mul_re, Complex.one_re, Complex.one_im, coe_im, coe_re, I_re, I_im,
      Complex.normSq_apply]
    ring
  rw [him]
  refine div_pos ?_ (Complex.normSq_pos.mpr hw1)
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

/-- **Exact hyperbolic area of an open metric ball in `ℍ`**:
`volume (Metric.ball z R) = ENNReal.ofReal (2 * Real.pi * (Real.cosh R - 1))` for all `z : ℍ`
and `0 ≤ R`. -/
theorem volume_ball_eq (z : ℍ) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball z R) = ENNReal.ofReal (2 * Real.pi * (Real.cosh R - 1)) := by
  rw [measure_ball_eq_measure_ball (G := PSL(2, ℝ)) volume z UpperHalfPlane.I R]
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp
  set r : ℝ := Real.tanh (R / 2)
  have hr_pos : 0 < r := by
    rw [show r = Real.tanh (R / 2) from rfl, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (half_pos hR_pos)) (Real.cosh_pos _)
  have hr_lt : r < 1 := Real.tanh_lt_one (R / 2)
  let ψ : ℂ → ℂ := fun w ↦
    ((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ) * w) / (1 - w)
  have himage :
      UpperHalfPlane.coe '' Metric.ball UpperHalfPlane.I R = ψ '' Metric.ball (0 : ℂ) r := by
    ext ζ
    refine ⟨?_, ?_⟩
    · rintro ⟨τ, hτ, rfl⟩
      have hτ_ball : discCoordinate .I τ ∈ Metric.ball (0 : ℂ) r := by
        rw [← image_discCoordinate_ball .I R]
        exact ⟨τ, hτ, rfl⟩
      refine ⟨discCoordinate .I τ, hτ_ball, ?_⟩
      let w𝔻 : Complex.UnitDisc :=
        ⟨discCoordinate .I τ, mem_ball_zero_iff.mpr (norm_discCoordinate_lt_one .I τ)⟩
      have hleft : (discCoordinateHomeomorph .I).symm w𝔻 = τ := by
        apply (discCoordinateHomeomorph .I).injective
        ext
        rw [coe_discCoordinateHomeomorph_apply, coe_discCoordinateHomeomorph_apply]
        exact discCoordinate_discCoordinateHomeomorph_symm .I w𝔻
      exact (coe_discCoordinateHomeomorph_symm_apply .I w𝔻).symm.trans
        (congrArg UpperHalfPlane.coe hleft)
    · rintro ⟨w, hw, rfl⟩
      have hw1 : ‖w‖ < 1 := (mem_ball_zero_iff.mp hw).trans hr_lt
      let w𝔻 : Complex.UnitDisc := ⟨w, mem_ball_zero_iff.mpr hw1⟩
      let τ : ℍ := (discCoordinateHomeomorph .I).symm w𝔻
      have hτ_coord : discCoordinate .I τ = w :=
        discCoordinate_discCoordinateHomeomorph_symm .I w𝔻
      have hτ_ball : τ ∈ Metric.ball UpperHalfPlane.I R := by
        rw [mem_ball_iff_norm_discCoordinate_lt, hτ_coord]
        exact mem_ball_zero_iff.mp hw
      exact ⟨τ, hτ_ball, coe_discCoordinateHomeomorph_symm_apply .I w𝔻⟩
  have hinj : Set.InjOn ψ (Metric.ball (0 : ℂ) r) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h₁ : ‖w₁‖ < 1 := (mem_ball_zero_iff.mp hw₁).trans hr_lt
    have h₂ : ‖w₂‖ < 1 := (mem_ball_zero_iff.mp hw₂).trans hr_lt
    let d₁ : Complex.UnitDisc := ⟨w₁, mem_ball_zero_iff.mpr h₁⟩
    let d₂ : Complex.UnitDisc := ⟨w₂, mem_ball_zero_iff.mpr h₂⟩
    have hcoe : ((discCoordinateHomeomorph .I).symm d₁ : ℂ) =
        ((discCoordinateHomeomorph .I).symm d₂ : ℂ) :=
      (coe_discCoordinateHomeomorph_symm_apply .I d₁).trans
        (heq.trans (coe_discCoordinateHomeomorph_symm_apply .I d₂).symm)
    have hd : d₁ = d₂ :=
      (discCoordinateHomeomorph .I).symm.injective (UpperHalfPlane.ext hcoe)
    exact congrArg Subtype.val hd
  have hderiv : ∀ w ∈ Metric.ball (0 : ℂ) r,
      HasFDerivWithinAt ψ
        ((ContinuousLinearMap.toSpanSingleton ℂ
          (((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ)) / (1 - w) ^ 2))
            |>.restrictScalars ℝ)
        (Metric.ball (0 : ℂ) r) w := fun w hw ↦ by
    have hw_ne : w ≠ 1 := by
      rintro rfl
      rw [Metric.mem_ball, dist_zero_right, norm_one] at hw
      linarith
    exact (hasDerivAt_discCoordinateHomeomorph_symm .I hw_ne).hasFDerivAt.restrictScalars
      ℝ |>.hasFDerivWithinAt
  rw [volume_eq_lintegral, himage,
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      measurableSet_ball hderiv hinj]
  have hcongr : ∀ w ∈ Metric.ball (0 : ℂ) r,
      ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℂ
          (((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ)) / (1 - w) ^ 2)
        |>.restrictScalars ℝ).det| * ↑((1 / ‖(ψ w).im‖₊) ^ 2 : NNReal) =
      ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2) := fun w hw ↦ by
    have hw_norm : ‖w‖ < 1 := (mem_ball_zero_iff.mp hw).trans hr_lt
    have hw_ne : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hw_norm)
    have him_pos : 0 < (ψ w).im := invCayley_im_pos hw_norm
    have him_eq : (ψ w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
      dsimp only [ψ]
      rw [Complex.div_im]
      simp only [Complex.sub_im, Complex.mul_im, Complex.conj_im, Complex.conj_re,
        Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.one_im, coe_im, coe_re,
        I_re, I_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hdet : ((ContinuousLinearMap.toSpanSingleton ℂ
          (((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ)) / (1 - w) ^ 2))
            |>.restrictScalars ℝ).det =
        4 / ‖1 - w‖ ^ 4 := by
      rw [det_toSpanSingleton_restrictScalars, Complex.normSq_div, map_pow]
      have hnum :
          Complex.normSq ((UpperHalfPlane.I : ℂ) - starRingEnd ℂ (UpperHalfPlane.I : ℂ)) = 4 := by
        simp [Complex.normSq_apply]; norm_num
      rw [hnum, Complex.normSq_eq_norm_sq, show (‖1 - w‖ ^ 2) ^ 2 = ‖1 - w‖ ^ 4 by ring]
    have hnn_eq : (↑((1 / ‖(ψ w).im‖₊) ^ 2 : NNReal) : ℝ≥0∞) =
        ENNReal.ofReal (1 / (ψ w).im ^ 2) := by
      rw [ENNReal.ofReal, ENNReal.coe_inj]
      ext
      simp [Real.norm_of_nonneg him_pos.le, sq_nonneg]
    rw [hdet, abs_of_nonneg (by positivity), hnn_eq,
      ← ENNReal.ofReal_mul (by positivity), him_eq]
    congr 1
    have h1 : 1 - ‖w‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg w]
    have h2 : ‖1 - w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    field_simp
  rw [setLIntegral_congr_fun measurableSet_ball hcongr]
  have hpolar :
      ∫⁻ w in Metric.ball (0 : ℂ) r, ENNReal.ofReal (4 / (1 - ‖w‖ ^ 2) ^ 2) =
        ∫⁻ p in Complex.polarCoord.target,
          (Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (4 * p.1 / (1 - p.1 ^ 2) ^ 2)) p := by
    rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p hp ↦ ?_
    rw [polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo] at hp
    have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    by_cases hmem : p.1 < r
    · have hball : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hnorm_p]; exact hmem
      have hprod : p ∈ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hmem⟩, hp.2⟩
      rw [indicator_of_mem hball, indicator_of_mem hprod, smul_eq_mul, hnorm_p,
        ← ENNReal.ofReal_mul hp.1.le]
      congr 1
      ring
    · have hball : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hnorm_p]; exact hmem
      have hprod : p ∉ Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hmem h.1.2
      rw [indicator_of_notMem hball, indicator_of_notMem hprod, smul_eq_mul, mul_zero]
  have hsub : Ioo (0 : ℝ) r ×ˢ Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  rw [hpolar, setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_left.mpr hsub, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (4 * p.1 / (1 - p.1 ^ 2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.mul measurable_fst).div
        ((measurable_const.sub (measurable_fst.pow_const 2)).pow_const 2)))
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ ρ ∈ Ioo (0 : ℝ) r,
      ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (4 * ρ / (1 - ρ ^ 2) ^ 2) =
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (4 * ρ / (1 - ρ ^ 2) ^ 2) := fun ρ _ ↦ by
    rw [setLIntegral_const, Real.volume_Ioo, mul_comm,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have hg_meas : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal (4 * ρ / (1 - ρ ^ 2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul measurable_id).div
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const 2))
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, lintegral_const_mul _ hg_meas]
  have hrad_int :
      ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal (4 * ρ / (1 - ρ ^ 2) ^ 2) =
        ENNReal.ofReal (Real.cosh R - 1) := by
    have hcont : ContinuousOn (fun ρ : ℝ ↦ 4 * ρ / (1 - ρ ^ 2) ^ 2) (Icc 0 r) :=
      continuousOn_of_forall_continuousAt fun ρ hρ ↦ by
        refine (continuousAt_const.mul continuousAt_id).div
          ((continuousAt_const.sub (continuousAt_id.pow 2)).pow 2) ?_
        have hlt1 : ρ < 1 := hρ.2.trans_lt hr_lt
        have hnn : 0 ≤ ρ := hρ.1
        exact pow_ne_zero 2 (by nlinarith)
    have hint_on : IntegrableOn (fun ρ : ℝ ↦ 4 * ρ / (1 - ρ ^ 2) ^ 2) (Ioo 0 r) volume :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
        div_nonneg (mul_nonneg (by norm_num) hρ.1.le) (sq_nonneg _))]
    have hIoo : ∫ ρ in Ioo 0 r, 4 * ρ / (1 - ρ ^ 2) ^ 2 =
        ∫ ρ in (0 : ℝ)..r, 4 * ρ / (1 - ρ ^ 2) ^ 2 := by
      rw [intervalIntegral.integral_of_le hr_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hftc : ∫ ρ in (0 : ℝ)..r, 4 * ρ / (1 - ρ ^ 2) ^ 2 =
        2 / (1 - r ^ 2) - 2 / (1 - (0 : ℝ) ^ 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ρ : ℝ ↦ 2 / (1 - ρ ^ 2)) (fun ρ hρ ↦ ?_)
        (hcont.intervalIntegrable_of_Icc hr_pos.le)
      rw [Set.uIcc_of_le hr_pos.le] at hρ
      have hden : 1 - ρ ^ 2 ≠ 0 := by
        have h1 : ρ < 1 := hρ.2.trans_lt hr_lt
        have h2 : 0 ≤ ρ := hρ.1
        nlinarith
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * ρ)) ρ := by
        convert ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_pow 2 ρ)) using 1
        ring
      have hd2 := (hasDerivAt_const ρ (2 : ℝ)).div hd1 hden
      convert hd2 using 1
      ring
    have hcosh : 2 / (1 - r ^ 2) - 2 / (1 - (0 : ℝ) ^ 2) = Real.cosh R - 1 := by
      have hc : Real.cosh (R / 2) ≠ 0 := (Real.cosh_pos _).ne'
      have hid : 1 - Real.tanh (R / 2) ^ 2 = (Real.cosh (R / 2))⁻¹ ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        field_simp [hc]
        linarith [Real.cosh_sq_sub_sinh_sq (R / 2)]
      have hdouble : Real.cosh R = 2 * Real.cosh (R / 2) ^ 2 - 1 := by
        have h := Real.cosh_two_mul (R / 2)
        rw [show 2 * (R / 2) = R by ring] at h
        linarith [Real.cosh_sq_sub_sinh_sq (R / 2)]
      dsimp only [r]
      rw [hid, inv_pow, div_inv_eq_mul]
      linarith [show (2 : ℝ) / (1 - (0 : ℝ) ^ 2) = 2 by norm_num]
    rw [hIoo, hftc, hcosh]
  rw [hrad_int, ← ENNReal.ofReal_mul (by positivity)]

/-- **Exact hyperbolic area of a closed metric ball in `ℍ`**:
`volume (Metric.closedBall z R) = ENNReal.ofReal (2 * Real.pi * (Real.cosh R - 1))` for all
`z : ℍ` and `0 ≤ R`. -/
theorem volume_closedBall_eq (z : ℍ) {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall z R) = ENNReal.ofReal (2 * Real.pi * (Real.cosh R - 1)) := by
  let B : ℕ → Set ℍ := fun n ↦ Metric.ball z (R + 1 / ((n : ℝ) + 1))
  have hinter : Metric.closedBall z R = ⋂ n : ℕ, B n := by
    ext τ
    simp only [Metric.mem_closedBall, Set.mem_iInter, Metric.mem_ball, B]
    refine ⟨fun h n ↦ h.trans_lt (lt_add_of_pos_right R (by positivity)), fun h ↦ ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (h n).le.trans (by linarith)
  have hanti : Antitone B := fun m n hmn ↦ Metric.ball_subset_ball <| by gcongr
  have hmeas : ∀ n : ℕ, NullMeasurableSet (B n) volume := fun _ ↦
    measurableSet_ball.nullMeasurableSet
  have hfin : ∃ n : ℕ, volume (B n) ≠ (⊤ : ℝ≥0∞) := ⟨0, by
    dsimp only [B]
    rw [volume_ball_eq z (by linarith)]
    exact ENNReal.ofReal_ne_top⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ volume (B n)) Filter.atTop
      (nhds (volume (Metric.closedBall z R))) := by
    rw [hinter]
    exact MeasureTheory.tendsto_measure_iInter_atTop hmeas hanti hfin
  have hval : (fun n : ℕ ↦ volume (B n)) =
      fun n : ℕ ↦ ENNReal.ofReal (2 * Real.pi * (Real.cosh (R + 1 / ((n : ℝ) + 1)) - 1)) := by
    ext n
    exact volume_ball_eq z (by positivity)
  rw [hval] at htend
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (2 * Real.pi * (Real.cosh (R + 1 / ((n : ℝ) + 1)) - 1)))
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (Real.cosh R - 1)))) := by
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ R + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds R) := by
      simpa using (tendsto_const_nhds (x := R)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have ht2 : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.pi * (Real.cosh (R + 1 / ((n : ℝ) + 1)) - 1))
        Filter.atTop (nhds (2 * Real.pi * (Real.cosh R - 1))) :=
      ((Real.continuous_cosh.continuousAt.tendsto.comp ht1).sub tendsto_const_nhds).const_mul _
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht2
  exact tendsto_nhds_unique htend hlim

end UpperHalfPlane

namespace Real

/-- Elementary hyperbolic-area to diameter bound: for `g ≥ 2` and `D ≥ 0`, if
`4π (g - 1) ≤ 2π (cosh D - 1)`, then `log (2g - 1) ≤ D` and `log g ≤ D`. -/
theorem log_two_mul_sub_one_le_of_area_le {g : ℕ} (hg : 2 ≤ g) {D : ℝ} (hD : 0 ≤ D)
    (harea : 4 * Real.pi * ((g : ℝ) - 1) ≤ 2 * Real.pi * (Real.cosh D - 1)) :
    Real.log (2 * (g : ℝ) - 1) ≤ D ∧ Real.log (g : ℝ) ≤ D := by
  have hg_real : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hcosh_le_exp : Real.cosh D ≤ Real.exp D := by
    rw [Real.cosh_eq]
    have hexp_le : Real.exp (-D) ≤ Real.exp D := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsub : 2 * ((g : ℝ) - 1) ≤ Real.cosh D - 1 := by
    nlinarith [harea, hpi]
  have h2g : 2 * (g : ℝ) - 1 ≤ Real.exp D := by linarith
  have hlog2g : Real.log (2 * (g : ℝ) - 1) ≤ D := by
    calc Real.log (2 * (g : ℝ) - 1)
        ≤ Real.log (Real.exp D) := Real.log_le_log (by linarith) h2g
      _ = D := Real.log_exp D
  have hlogg : Real.log (g : ℝ) ≤ D :=
    (Real.log_le_log (by linarith) (by linarith)).trans hlog2g
  exact ⟨hlog2g, hlogg⟩

end Real

namespace Subgroup

open UpperHalfPlane

/-- If a discrete Fuchsian group `Γ ≤ PSL(2, ℝ)` has a fundamental domain `F` contained in the
closed hyperbolic ball `Metric.closedBall z₀ D` (`0 ≤ D`), then
`covolume Γ ℍ ≤ ENNReal.ofReal (2π (cosh D - 1))`. -/
theorem covolume_le_two_pi_mul_cosh_sub_one_of_subset_closedBall
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    {F : Set ℍ} (hF : IsFundamentalDomain Γ F)
    {z₀ : ℍ} {D : ℝ} (hD : 0 ≤ D) (hsub : F ⊆ Metric.closedBall z₀ D) :
    covolume Γ ℍ ≤ ENNReal.ofReal (2 * Real.pi * (Real.cosh D - 1)) := by
  rw [hF.covolume_eq_volume]
  exact (measure_mono hsub).trans_eq (UpperHalfPlane.volume_closedBall_eq z₀ hD)

/-- **Gauss–Bonnet diameter lower bound**: if a discrete Fuchsian group `Γ ≤ PSL(2, ℝ)` has
covolume `4π (g - 1)` (`g ≥ 2`) and a fundamental domain `F ⊆ Metric.closedBall z₀ D` (`D ≥ 0`),
then `log (2g - 1) ≤ D` and `log g ≤ D`. -/
theorem log_le_diam_of_covolume_eq
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] {g : ℕ} (hg : 2 ≤ g)
    (hcov : covolume Γ ℍ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)))
    {F : Set ℍ} (hF : IsFundamentalDomain Γ F)
    {z₀ : ℍ} {D : ℝ} (hD : 0 ≤ D) (hsub : F ⊆ Metric.closedBall z₀ D) :
    Real.log (2 * (g : ℝ) - 1) ≤ D ∧ Real.log (g : ℝ) ≤ D := by
  have hle := covolume_le_two_pi_mul_cosh_sub_one_of_subset_closedBall Γ hF hD hsub
  rw [hcov] at hle
  have hcosh_nonneg : 0 ≤ 2 * Real.pi * (Real.cosh D - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_cosh D))
  have harea : 4 * Real.pi * ((g : ℝ) - 1) ≤ 2 * Real.pi * (Real.cosh D - 1) :=
    (ENNReal.ofReal_le_ofReal_iff hcosh_nonneg).mp hle
  exact Real.log_two_mul_sub_one_le_of_area_le hg hD harea

end Subgroup

/-! ### Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

open TauCeti

/-- Concrete closed-manifold witness on the flat unit circle `WithMetric (flatAddCircleMetric 1)`:
`λ₀ = 0` and `spectralGap 1 = λ₁`. -/
theorem _root_.TauCeti.Manifold.witness_laplaceEigenvalue_flatAddCircle :
    let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let _ : CompactSpace (WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))) :=
      (WithMetric.homeomorph _).symm.compactSpace
    TauCeti.Manifold.laplaceEigenvalue 𝓘(ℝ)
        (WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))) 0 = 0 ∧
      TauCeti.Manifold.spectralGap 𝓘(ℝ)
        (WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))) 1 =
        TauCeti.Manifold.laplaceEigenvalue 𝓘(ℝ)
          (WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))) 1 := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let _ : CompactSpace (WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))) :=
    (WithMetric.homeomorph _).symm.compactSpace
  exact ⟨TauCeti.Manifold.laplaceEigenvalue_zero, TauCeti.Manifold.spectralGap_one⟩

/-- Concrete non-vacuity witness for `UpperHalfPlane.volume_ball_eq` at `R = 0` and `R = 1`:
the radius-`0` ball has measure `0`, and the radius-`1` ball has strictly positive measure. -/
theorem _root_.UpperHalfPlane.witness_volume_ball_zero_and_one :
    volume (Metric.ball UpperHalfPlane.I 0) = 0 ∧
      0 < volume (Metric.ball UpperHalfPlane.I 1) := by
  rw [UpperHalfPlane.volume_ball_eq UpperHalfPlane.I le_rfl,
    UpperHalfPlane.volume_ball_eq UpperHalfPlane.I zero_le_one]
  refine ⟨by simp, ENNReal.ofReal_pos.mpr ?_⟩
  exact mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_cosh.mpr one_ne_zero))

/-- Concrete Fuchsian genus-`2` witness: `hyperbolicSurfaceGroup (g := 2) (by decide)` has
covolume `4π`, so any covering radius `D ≥ 0` of a fundamental domain satisfies `log 3 ≤ D`. -/
theorem _root_.Subgroup.witness_log_three_le_diam_hyperbolicSurfaceGroup
    {F : Set UpperHalfPlane} {z₀ : UpperHalfPlane} {D : ℝ} (hD : 0 ≤ D)
    (hF : IsFundamentalDomain
      (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) (by decide)) F)
    (hsub : F ⊆ Metric.closedBall z₀ D) :
    Real.log 3 ≤ D := by
  have hcov : covolume (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) (by decide))
        UpperHalfPlane =
      ENNReal.ofReal (4 * Real.pi * (((2 : ℕ) : ℝ) - 1)) :=
    TauCeti.UpperHalfPlane.covolume_hyperbolicSurfaceGroup (g := 2) (by decide)
  have h := Subgroup.log_le_diam_of_covolume_eq
    (TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) (by decide))
    (by decide) hcov hF hD hsub
  simpa [show (2 : ℝ) * 2 - 1 = 3 by norm_num] using h.1

end NonVacuityWitnesses

end
