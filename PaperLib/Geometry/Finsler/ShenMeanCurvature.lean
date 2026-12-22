module

public import PaperLib.Geometry.Finsler.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Shen's Mean Curvature, Jet Partial Derivatives, and Tangential Vanishing

Coordinate 1-jet calculus on `Matrix (Fin m) (Fin n) ℝ` (`Matrix.Norms.Elementwise`), induced
Busemann--Hausdorff 1-jet volume density, right `GL(n)`-equivariance, Euler homogeneity identities,
Shen's mean curvature, tangential vanishing, and codimension-1 normal reduction.

## Main declarations

- **Jet partials**: `elementwiseTopologicalSpace`, `jetBasis`, `jetPartialDeriv`,
  `jetPartialDeriv2`, `posPartialDeriv`, `jetPosPartialDeriv`, `jetPartialDeriv_add`,
  `jetPartialDeriv_const_mul`, `jetPartialDeriv_mul`, `jetPartialDeriv_div`,
  `jetPartialDeriv_comp`, `jetPartialDeriv_eq_deriv_line`, `jetPartialDeriv_congr_of_eventuallyEq`,
  `jetPartialDeriv2_eq_fderiv2`, `jetPartialDeriv2_comm`, `jetPartialDeriv2_congr_of_eventuallyEq`.
- **BH density & `GL(n)`-equivariance**: `inducedBHJetDensity`, `minkowskiBHJetDensity`,
  `inducedBHJetDensity_mul_right`, `minkowskiBHJetDensity_mul_right`,
  `hasDerivAt_inducedBHJetDensity_one_add_smul`, `deriv_inducedBHJetDensity_one_add_smul`,
  `IsRightGLEquivariantAt`, `IsRightGLEquivariant`, `isRightGLEquivariant_inducedBHJetDensity`,
  `isRightGLEquivariant_minkowskiBHJetDensity`, `jetAreaElement_mul_right`,
  `isRightGLEquivariant_jetAreaElement`, `contDiffAt_jetAreaElement`.
- **Euler & tangential vanishing**: `IsRightGLEquivariantAt.sum_jetPartialDeriv_mul`,
  `sum_jetPartialDeriv2_mul_eq`, `sum_jetPartialDeriv2_mul_partialDeriv2_col_eq_zero`,
  `sum_jetPartialDeriv2_mul_partialDeriv2_fderiv_eq_zero`.
- **Shen mean curvature**: `shenMeanCurvatureOfDensity`, `shenMeanCurvatureLinearMap`,
  `minkowskiShenMeanCurvatureOfDensity`, `shenMeanCurvatureOfDensity_const`, `shenMeanCurvature`,
  `shenMeanCurvature_eq_minkowski_of_eventuallyEq`, `IsShenMinimalImmersionAt`,
  `IsShenMinimalImmersionOn`, `forall_minkowskiShenMeanCurvatureOfDensity_eq_zero_iff_normal`,
  `isShenMinimalImmersionAt_const_base_iff_normal`.
- **Witnesses**: `isShenMinimalImmersionOn_affine`, `paraboloidMap`,
  `paraboloid_minkowskiShenMeanCurvature_eq_four`, `paraboloid_minkowskiShenMeanCurvature_ne_zero`,
  `exists_pointwise_equivariant_not_second_euler`.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace FinslerGeometry

/-- Topology underlying `Matrix.Norms.Elementwise`, definitionally equal to the product topology. -/
noncomputable abbrev elementwiseTopologicalSpace (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.seminormedAddCommGroup (m := m) (n := n) (α := α)).toUniformSpace.toTopologicalSpace

/-- `elementwiseTopologicalSpace` agrees definitionally with the product topology on matrices. -/
theorem elementwiseTopologicalSpace_eq (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] :
    elementwiseTopologicalSpace m n α = (inferInstance : TopologicalSpace (Matrix m n α)) := rfl

attribute [local instance] elementwiseTopologicalSpace

/-! ### 1. Jet Basis and Partial Derivatives -/

variable {m n : ℕ}

/-- The `(i, ε)`-th standard basis matrix in `Matrix (Fin m) (Fin n) ℝ`. -/
def jetBasis (i : Fin m) (ε : Fin n) : Matrix (Fin m) (Fin n) ℝ := Matrix.single i ε (1 : ℝ)

theorem jetBasis_def (i : Fin m) (ε : Fin n) : jetBasis i ε = Matrix.single i ε (1 : ℝ) := rfl

@[simp, grind =] theorem jetBasis_apply (i : Fin m) (ε : Fin n) (r : Fin m) (c : Fin n) :
    jetBasis i ε r c = if i = r ∧ ε = c then 1 else 0 := rfl

/-- Right multiplication of `z` by `Matrix.single δ ε 1` expands along the `ε`-th column. -/
theorem mul_single_eq_sum_single (z : Matrix (Fin m) (Fin n) ℝ) (δ ε : Fin n) :
    z * Matrix.single δ ε (1 : ℝ) = ∑ i : Fin m, z i δ • Matrix.single i ε (1 : ℝ) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hc : ε = c
  · subst hc; rw [Finset.sum_eq_single δ (fun _ _ hk ↦ by simp [hk.symm]) (by simp),
      Finset.sum_eq_single r (fun _ _ hi ↦ by simp [hi]) (by simp)]; simp
  · simp [hc]

section JetDefs
variable (g : Matrix (Fin m) (Fin n) ℝ → ℝ) (z : Matrix (Fin m) (Fin n) ℝ)
/-- First jet partial derivative `∂g / ∂z^i_ε` of `g : Matrix (Fin m) (Fin n) ℝ → ℝ` at `z`. -/
noncomputable def jetPartialDeriv (i : Fin m) (ε : Fin n) : ℝ :=
  fderiv ℝ g z (Matrix.single i ε 1)

theorem jetPartialDeriv_def :
    jetPartialDeriv g z = fun i ε ↦ fderiv ℝ g z (Matrix.single i ε 1) := rfl

@[simp, grind =] theorem jetPartialDeriv_apply (i : Fin m) (ε : Fin n) :
    jetPartialDeriv g z i ε = fderiv ℝ g z (Matrix.single i ε 1) := rfl

/-- Second jet partial derivative `∂²g / (∂z^j_η ∂z^i_ε)` of `g` at `z`. -/
noncomputable def jetPartialDeriv2 (i : Fin m) (ε : Fin n) (j : Fin m) (η : Fin n) : ℝ :=
  fderiv ℝ (fun w ↦ jetPartialDeriv g w i ε) z (Matrix.single j η 1)

theorem jetPartialDeriv2_def (i : Fin m) (ε : Fin n) : jetPartialDeriv2 g z i ε = fun j η ↦
    fderiv ℝ (fun w ↦ jetPartialDeriv g w i ε) z (Matrix.single j η 1) := rfl

@[simp, grind =] theorem jetPartialDeriv2_apply (i : Fin m) (ε : Fin n) (j : Fin m) (η : Fin n) :
    jetPartialDeriv2 g z i ε j η =
      fderiv ℝ (fun w ↦ fderiv ℝ g w (Matrix.single i ε 1)) z (Matrix.single j η 1) := rfl
end JetDefs

section PosDefs
variable (ℱ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin n) ℝ → ℝ)
  (p : EuclideanSpace ℝ (Fin m)) (z : Matrix (Fin m) (Fin n) ℝ)
/-- Position partial derivative `∂ℱ / ∂x̃^i` of a position-jet density `ℱ(p, z)` at `(p, z)`. -/
noncomputable def posPartialDeriv (i : Fin m) : ℝ :=
  fderiv ℝ (fun q ↦ ℱ q z) p (EuclideanSpace.single i 1)

theorem posPartialDeriv_def :
    posPartialDeriv ℱ p z = fun i ↦ fderiv ℝ (fun q ↦ ℱ q z) p (EuclideanSpace.single i 1) := rfl

@[simp, grind =] theorem posPartialDeriv_apply (i : Fin m) :
    posPartialDeriv ℱ p z i = fderiv ℝ (fun q ↦ ℱ q z) p (EuclideanSpace.single i 1) := rfl

/-- Mixed position-jet partial derivative `∂²ℱ / (∂x̃^j ∂z^i_ε)` of `ℱ(p, z)` at `(p, z)`. -/
noncomputable def jetPosPartialDeriv (i : Fin m) (ε : Fin n) (j : Fin m) : ℝ :=
  fderiv ℝ (fun q ↦ jetPartialDeriv (ℱ q) z i ε) p (EuclideanSpace.single j 1)

theorem jetPosPartialDeriv_def (i : Fin m) (ε : Fin n) : jetPosPartialDeriv ℱ p z i ε = fun j ↦
    fderiv ℝ (fun q ↦ jetPartialDeriv (ℱ q) z i ε) p (EuclideanSpace.single j 1) := rfl

@[simp, grind =] theorem jetPosPartialDeriv_apply (i : Fin m) (ε : Fin n) (j : Fin m) :
    jetPosPartialDeriv ℱ p z i ε j =
      fderiv ℝ (fun q ↦ fderiv ℝ (ℱ q) z (Matrix.single i ε 1)) p (EuclideanSpace.single j 1) :=
  rfl
end PosDefs

private def entryCLM (r : Fin m) (c : Fin n) : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ where
  toFun w := w r c; map_add' _ _ := rfl; map_smul' _ _ := rfl
  cont := (continuous_apply c).comp (continuous_apply r)

private lemma entryCLM_apply (r : Fin m) (c : Fin n) (w : Matrix (Fin m) (Fin n) ℝ) :
    entryCLM r c w = w r c := rfl

private lemma hasFDerivAt_entry (r : Fin m) (c : Fin n) (z : Matrix (Fin m) (Fin n) ℝ) :
    HasFDerivAt (fun w : Matrix (Fin m) (Fin n) ℝ ↦ w r c) (entryCLM r c) z :=
  (entryCLM r c).hasFDerivAt

private lemma contDiffAt_eventually_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  obtain ⟨s, hs, hcs⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  exact (hcs.differentiableOn two_ne_zero).eventually_differentiableAt hs

/-- First jet partial derivative of a constant function vanishes. -/
theorem jetPartialDeriv_const (c : ℝ) (z : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun _ ↦ c) z i ε = 0 := by simp [jetPartialDeriv_apply]

/-- First jet partial derivative of the coordinate projection `w ↦ w r c`. -/
theorem jetPartialDeriv_entry (z : Matrix (Fin m) (Fin n) ℝ) (r i : Fin m) (c ε : Fin n) :
    jetPartialDeriv (fun w : Matrix (Fin m) (Fin n) ℝ ↦ w r c) z i ε =
      if i = r ∧ ε = c then 1 else 0 := by
  rw [jetPartialDeriv_apply, (hasFDerivAt_entry r c z).fderiv]; exact Matrix.single_apply ..

/-- Constant scalar multiplication rule for `jetPartialDeriv`. -/
theorem jetPartialDeriv_const_mul (c : ℝ) (g : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (z : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun w ↦ c * g w) z i ε = c * jetPartialDeriv g z i ε := by
  by_cases hc : c = 0
  · subst hc; simp [jetPartialDeriv_apply]
  · have : Invertible c := invertibleOfNonzero hc
    exact DFunLike.congr_fun (fderiv_const_smul_of_invertible (𝕜 := ℝ) (f := g) (x := z) c) _

/-- Position-independent densities have identically vanishing `posPartialDeriv`. -/
theorem posPartialDeriv_const (ℱ₀ : Matrix (Fin m) (Fin n) ℝ → ℝ) (p : EuclideanSpace ℝ (Fin m))
    (z : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : posPartialDeriv (fun _ ↦ ℱ₀) p z i = 0 := by
  simp [posPartialDeriv_apply]

/-- Position-independent densities have identically vanishing `jetPosPartialDeriv`. -/
theorem jetPosPartialDeriv_const (ℱ₀ : Matrix (Fin m) (Fin n) ℝ → ℝ) (p : EuclideanSpace ℝ (Fin m))
    (z : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (ε : Fin n) (j : Fin m) :
    jetPosPartialDeriv (fun _ ↦ ℱ₀) p z i ε j = 0 := by simp [jetPosPartialDeriv_apply]

/-- Finite sum rule for `jetPartialDeriv`. -/
theorem jetPartialDeriv_sum {ι : Type*} (s : Finset ι) {g : ι → Matrix (Fin m) (Fin n) ℝ → ℝ}
    {z : Matrix (Fin m) (Fin n) ℝ} (hg : ∀ k ∈ s, DifferentiableAt ℝ (g k) z)
    (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun w ↦ ∑ k ∈ s, g k w) z i ε = ∑ k ∈ s, jetPartialDeriv (g k) z i ε := by
  rw [jetPartialDeriv_apply, (HasFDerivAt.fun_sum fun k hk ↦ (hg k hk).hasFDerivAt).fderiv]
  simp [jetPartialDeriv_apply]

section CalculusRules
variable {g g₁ g₂ : Matrix (Fin m) (Fin n) ℝ → ℝ} {z : Matrix (Fin m) (Fin n) ℝ}

/-- Reciprocal rule for `jetPartialDeriv`. -/
theorem jetPartialDeriv_inv (hg : DifferentiableAt ℝ g z) (hz : g z ≠ 0) (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun w ↦ (g w)⁻¹) z i ε = -jetPartialDeriv g z i ε / g z ^ 2 := by
  have hd : HasFDerivAt (fun w ↦ (g w)⁻¹) ((-(g z ^ 2)⁻¹) • fderiv ℝ g z) z :=
    (hasDerivAt_inv hz).comp_hasFDerivAt z hg.hasFDerivAt
  rw [jetPartialDeriv_apply, hd.fderiv]
  change (-(g z ^ 2)⁻¹) * jetPartialDeriv g z i ε = _; ring

/-- Scalar outer chain rule for `jetPartialDeriv`. -/
theorem jetPartialDeriv_comp {h : ℝ → ℝ} (hh : DifferentiableAt ℝ h (g z))
    (hg : DifferentiableAt ℝ g z) (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun w ↦ h (g w)) z i ε = deriv h (g z) * jetPartialDeriv g z i ε :=
  DFunLike.congr_fun (hh.hasDerivAt.comp_hasFDerivAt z hg.hasFDerivAt).fderiv _

/-- Line-derivative evaluation of `jetPartialDeriv` at a differentiable jet `z`. -/
theorem jetPartialDeriv_eq_deriv_line (hg : DifferentiableAt ℝ g z) (i : Fin m) (ε : Fin n) :
    jetPartialDeriv g z i ε = deriv (fun t : ℝ ↦ g (z + t • Matrix.single i ε (1 : ℝ))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • Matrix.single i ε (1 : ℝ))
      ((1 : ℝ) • Matrix.single i ε (1 : ℝ)) 0 := (hasDerivAt_id 0).smul_const _
  rw [one_smul] at h1
  have hg0 : HasFDerivAt g (fderiv ℝ g z) (z + (0 : ℝ) • Matrix.single i ε (1 : ℝ)) := by
    simpa only [zero_smul, add_zero] using hg.hasFDerivAt
  exact (hg0.comp_hasDerivAt 0 (h1.const_add z)).deriv.symm

/-- Relation between `jetPartialDeriv2` and `fderiv ℝ (fderiv ℝ g)`. -/
theorem jetPartialDeriv2_eq_fderiv2 (hd : DifferentiableAt ℝ (fderiv ℝ g) z)
    (i : Fin m) (ε : Fin n) (j : Fin m) (η : Fin n) :
    jetPartialDeriv2 g z i ε j η =
      fderiv ℝ (fderiv ℝ g) z (Matrix.single j η 1) (Matrix.single i ε 1) :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ (Matrix.single i ε (1 : ℝ))).hasFDerivAt.comp
    z hd.hasFDerivAt).fderiv _

/-- Differentiability of `w ↦ jetPartialDeriv g w i ε` at `z` when `g` is `C²` at `z`. -/
theorem differentiableAt_jetPartialDeriv_of_contDiffAt (hg : ContDiffAt ℝ 2 g z)
    (i : Fin m) (ε : Fin n) : DifferentiableAt ℝ (fun w ↦ jetPartialDeriv g w i ε) z :=
  ((ContinuousLinearMap.apply ℝ ℝ (Matrix.single i ε (1 : ℝ))).hasFDerivAt.comp z
    ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt).differentiableAt

/-- **Schwarz Symmetry for Second Jet Partials.** For `C²` `g` at `z`, mixed partials commute. -/
theorem jetPartialDeriv2_comm (hg : ContDiffAt ℝ 2 g z) (i : Fin m) (ε : Fin n) (j : Fin m)
    (η : Fin n) : jetPartialDeriv2 g z i ε j η = jetPartialDeriv2 g z j η i ε := by
  have hd := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [jetPartialDeriv2_eq_fderiv2 hd, jetPartialDeriv2_eq_fderiv2 hd]
  exact (hg.isSymmSndFDerivAt (by simp)).eq _ _

/-- Line derivative evaluation of `jetPartialDeriv2` for a `C²` function. -/
theorem jetPartialDeriv2_eq_deriv_line (hg : ContDiffAt ℝ 2 g z) (i : Fin m) (ε : Fin n)
    (j : Fin m) (η : Fin n) :
    jetPartialDeriv2 g z i ε j η =
      deriv (fun t : ℝ ↦ jetPartialDeriv g (z + t • Matrix.single j η (1 : ℝ)) i ε) 0 :=
  jetPartialDeriv_eq_deriv_line (differentiableAt_jetPartialDeriv_of_contDiffAt hg i ε) j η

/-- Sum rule for `jetPartialDeriv`. -/
theorem jetPartialDeriv_add (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z)
    (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun w ↦ g₁ w + g₂ w) z i ε =
      jetPartialDeriv g₁ z i ε + jetPartialDeriv g₂ z i ε :=
  DFunLike.congr_fun (hg₁.hasFDerivAt.fun_add hg₂.hasFDerivAt).fderiv _

/-- Difference rule for `jetPartialDeriv`. -/
theorem jetPartialDeriv_sub (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z)
    (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun w ↦ g₁ w - g₂ w) z i ε =
      jetPartialDeriv g₁ z i ε - jetPartialDeriv g₂ z i ε :=
  DFunLike.congr_fun (hg₁.hasFDerivAt.fun_sub hg₂.hasFDerivAt).fderiv _

/-- Product rule for `jetPartialDeriv`. -/
theorem jetPartialDeriv_mul (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z)
    (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun w ↦ g₁ w * g₂ w) z i ε =
      jetPartialDeriv g₁ z i ε * g₂ z + g₁ z * jetPartialDeriv g₂ z i ε := by
  rw [jetPartialDeriv_apply, (hg₁.hasFDerivAt.fun_mul hg₂.hasFDerivAt).fderiv]
  change g₁ z * jetPartialDeriv g₂ z i ε + g₂ z * jetPartialDeriv g₁ z i ε = _; ring

/-- Quotient rule for `jetPartialDeriv`. -/
theorem jetPartialDeriv_div (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z)
    (hz : g₂ z ≠ 0) (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun w ↦ g₁ w / g₂ w) z i ε =
      (jetPartialDeriv g₁ z i ε * g₂ z - g₁ z * jetPartialDeriv g₂ z i ε) / g₂ z ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (g₂ w)⁻¹) z :=
    ((hasDerivAt_inv hz).comp_hasFDerivAt z hg₂.hasFDerivAt).differentiableAt
  rw [show (fun w ↦ g₁ w / g₂ w) = fun w ↦ g₁ w * (g₂ w)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
    jetPartialDeriv_mul hg₁ hinv, jetPartialDeriv_inv hg₂ hz]; field_simp [hz]; ring

/-- Local congruence for `jetPartialDeriv`. -/
theorem jetPartialDeriv_congr_of_eventuallyEq (heq : g₁ =ᶠ[𝓝 z] g₂) (i : Fin m) (ε : Fin n) :
    jetPartialDeriv g₁ z i ε = jetPartialDeriv g₂ z i ε := by
  simp only [jetPartialDeriv_apply, heq.fderiv_eq]

/-- Local congruence for `jetPartialDeriv2`. -/
theorem jetPartialDeriv2_congr_of_eventuallyEq (heq : g₁ =ᶠ[𝓝 z] g₂) (i : Fin m) (ε : Fin n)
    (j : Fin m) (η : Fin n) : jetPartialDeriv2 g₁ z i ε j η = jetPartialDeriv2 g₂ z i ε j η := by
  have h1 : (fun w ↦ fderiv ℝ g₁ w (Matrix.single i ε 1)) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ g₂ w (Matrix.single i ε 1) :=
    (heq.fderiv (𝕜 := ℝ)).mono fun _ hw ↦ by dsimp only; rw [hw]
  simp only [jetPartialDeriv2_apply, h1.fderiv_eq]
end CalculusRules

/-! ### 2. Induced Busemann--Hausdorff 1-Jet Density and GL(n)-Equivariance -/

private lemma hasDerivAt_det_one_add_smul (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t • A).det) A.trace 0 := by
  let p : Polynomial ℝ := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
    A.map Polynomial.C)).divX.divX
  rw [show (fun t : ℝ ↦ (1 + t • A).det) = fun t : ℝ ↦ 1 + A.trace * t + p.eval t * t ^ 2 from
    funext fun t ↦ Matrix.det_one_add_smul t A]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + A.trace * t) A.trace 0 := by
    simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul A.trace).const_add 1
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  simpa only [add_zero] using h1.fun_add (show HasDerivAt (fun t ↦ p.eval t * t ^ 2) 0 0 by
    simpa using (p.hasDerivAt 0).fun_mul hsq)

private lemma eventually_det_one_add_smul_pos (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < (1 + t • A).det :=
  (hasDerivAt_det_one_add_smul A).continuousAt.eventually (Ioi_mem_nhds (by simp))

section BHExplicit
variable (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
  (p : EuclideanSpace ℝ (Fin m)) (z : Matrix (Fin m) (Fin n) ℝ)

/-- Induced Busemann--Hausdorff 1-jet volume density at ambient point `p` and Jacobian jet `z`. -/
noncomputable def inducedBHJetDensity : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) /
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
      {y : EuclideanSpace ℝ (Fin n) | F p (WithLp.toLp 2 (z.mulVec y.ofLp)) < 1}

theorem inducedBHJetDensity_def : inducedBHJetDensity F p z =
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) /
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        {y : EuclideanSpace ℝ (Fin n) | F p (WithLp.toLp 2 (z.mulVec y.ofLp)) < 1} := rfl

/-- The induced Busemann--Hausdorff 1-jet density is everywhere nonnegative. -/
theorem inducedBHJetDensity_nonneg : 0 ≤ inducedBHJetDensity F p z :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **GL(n)-Equivariance of Busemann--Hausdorff 1-Jet Density.** For invertible `M`,
`inducedBHJetDensity F p (z * M) = |M.det| * inducedBHJetDensity F p z`. -/
theorem inducedBHJetDensity_mul_right {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) :
    inducedBHJetDensity F p (z * M) = |M.det| * inducedBHJetDensity F p z := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let T := e.symm.toLinearMap.comp (M.mulVecLin.comp e.toLinearMap)
  have hdetT : LinearMap.det T = M.det :=
    (LinearMap.det_conj M.mulVecLin e.symm).trans (Matrix.det_mulVecLin M)
  let S : Set (EuclideanSpace ℝ (Fin n)) := {y | F p (WithLp.toLp 2 (z.mulVec y.ofLp)) < 1}
  have hpre : {y | F p (WithLp.toLp 2 ((z * M).mulVec y.ofLp)) < 1} = T ⁻¹' S := by
    ext y; change F p (WithLp.toLp 2 ((z * M).mulVec y.ofLp)) < 1 ↔
      F p (WithLp.toLp 2 (z.mulVec (M.mulVec y.ofLp))) < 1; rw [← Matrix.mulVec_mulVec]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).real (T ⁻¹' S) =
      |M.det|⁻¹ * (volume : Measure (EuclideanSpace ℝ (Fin n))).real S := by
    rw [Measure.real, Measure.addHaar_preimage_linearMap volume (hdetT ▸ hM) S, hdetT,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, Measure.real]
  rw [inducedBHJetDensity_def, inducedBHJetDensity_def, hpre, hvol]
  set s := (volume : Measure (EuclideanSpace ℝ (Fin n))).real S
  by_cases hs : s = 0
  · simp [hs]
  · field_simp [abs_ne_zero.mpr hM, hs]

/-- Infinitesimal `GL(n)` variation of `inducedBHJetDensity` at `t = 0`. -/
theorem hasDerivAt_inducedBHJetDensity_one_add_smul (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ inducedBHJetDensity F p (z * (1 + t • A)))
      (A.trace * inducedBHJetDensity F p z) 0 := by
  refine ((hasDerivAt_det_one_add_smul A).mul_const _).congr_of_eventuallyEq ?_
  filter_upwards [eventually_det_one_add_smul_pos A] with t ht
  rw [inducedBHJetDensity_mul_right F p z ht.ne', abs_of_pos ht]

/-- Derivative formula for the infinitesimal `GL(n)` variation of `inducedBHJetDensity`. -/
theorem deriv_inducedBHJetDensity_one_add_smul (A : Matrix (Fin n) (Fin n) ℝ) :
    deriv (fun t : ℝ ↦ inducedBHJetDensity F p (z * (1 + t • A))) 0 =
      A.trace * inducedBHJetDensity F p z :=
  (hasDerivAt_inducedBHJetDensity_one_add_smul F p z A).deriv
end BHExplicit

section MinkowskiBH
variable (F₀ : EuclideanSpace ℝ (Fin m) → ℝ) (z : Matrix (Fin m) (Fin n) ℝ)
/-- Minkowski (position-independent) Busemann--Hausdorff 1-jet volume density associated to `F₀`. -/
noncomputable def minkowskiBHJetDensity : ℝ := inducedBHJetDensity (fun _ ↦ F₀) 0 z

theorem minkowskiBHJetDensity_def :
    minkowskiBHJetDensity F₀ z = inducedBHJetDensity (fun _ ↦ F₀) 0 z := rfl

/-- The Minkowski Busemann--Hausdorff 1-jet density is everywhere nonnegative. -/
theorem minkowskiBHJetDensity_nonneg : 0 ≤ minkowskiBHJetDensity F₀ z :=
  inducedBHJetDensity_nonneg (fun _ ↦ F₀) 0 z

/-- For `fun _ ↦ F₀`, `inducedBHJetDensity` is base-independent. -/
theorem inducedBHJetDensity_const_base (p : EuclideanSpace ℝ (Fin m)) :
    inducedBHJetDensity (fun _ ↦ F₀) p z = minkowskiBHJetDensity F₀ z := rfl

/-- **GL(n)-Equivariance of Minkowski Busemann--Hausdorff 1-Jet Density.** -/
theorem minkowskiBHJetDensity_mul_right {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) :
    minkowskiBHJetDensity F₀ (z * M) = |M.det| * minkowskiBHJetDensity F₀ z :=
  inducedBHJetDensity_mul_right (fun _ ↦ F₀) 0 z hM
end MinkowskiBH

/-! ### 3. Right `GL⁺(n)`-Equivariance, Euler Identities, and Tangential Vanishing -/

/-- A 1-jet density `ℱ` is *right `GL⁺(n)`-equivariant at `z`* if `ℱ (z * M) = M.det * ℱ z` for
all `M` with `0 < M.det`. -/
def IsRightGLEquivariantAt (ℱ : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (z : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℝ, 0 < M.det → ℱ (z * M) = M.det * ℱ z

@[simp, grind =] theorem isRightGLEquivariantAt_iff {ℱ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {z : Matrix (Fin m) (Fin n) ℝ} : IsRightGLEquivariantAt ℱ z ↔
      ∀ M : Matrix (Fin n) (Fin n) ℝ, 0 < M.det → ℱ (z * M) = M.det * ℱ z := Iff.rfl

/-- A 1-jet density `ℱ` is globally *right `GL⁺(n)`-equivariant* if `IsRightGLEquivariantAt` holds
at every `z`. -/
def IsRightGLEquivariant (ℱ : Matrix (Fin m) (Fin n) ℝ → ℝ) : Prop :=
  ∀ z, IsRightGLEquivariantAt ℱ z

@[simp, grind =] theorem isRightGLEquivariant_iff {ℱ : Matrix (Fin m) (Fin n) ℝ → ℝ} :
    IsRightGLEquivariant ℱ ↔
      ∀ z (M : Matrix (Fin n) (Fin n) ℝ), 0 < M.det → ℱ (z * M) = M.det * ℱ z := Iff.rfl

/-- Every induced Busemann--Hausdorff 1-jet density is globally right `GL⁺(n)`-equivariant. -/
theorem isRightGLEquivariant_inducedBHJetDensity
    (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    IsRightGLEquivariant (inducedBHJetDensity F p : Matrix (Fin m) (Fin n) ℝ → ℝ) :=
  fun z M hM ↦ by rw [inducedBHJetDensity_mul_right F p z hM.ne', abs_of_pos hM]

/-- Every Minkowski Busemann--Hausdorff 1-jet density is globally right `GL⁺(n)`-equivariant. -/
theorem isRightGLEquivariant_minkowskiBHJetDensity (F₀ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsRightGLEquivariant (minkowskiBHJetDensity F₀ : Matrix (Fin m) (Fin n) ℝ → ℝ) :=
  isRightGLEquivariant_inducedBHJetDensity (fun _ ↦ F₀) 0

/-- Right `GL(n)`-equivariance of the Euclidean area element `jetAreaElement`. -/
theorem jetAreaElement_mul_right (z : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    jetAreaElement (z * M) = |M.det| * jetAreaElement z := by
  rw [jetAreaElement_def, jetAreaElement_def, jetGramMatrix_def, jetGramMatrix_def,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc zᵀ z M,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    show M.det * ((zᵀ * z).det * M.det) = M.det ^ 2 * (zᵀ * z).det by ring,
    Real.sqrt_mul (sq_nonneg M.det), Real.sqrt_sq_eq_abs]

/-- The Euclidean area element `jetAreaElement` is globally right `GL⁺(n)`-equivariant. -/
theorem isRightGLEquivariant_jetAreaElement :
    IsRightGLEquivariant (jetAreaElement : Matrix (Fin m) (Fin n) ℝ → ℝ) :=
  fun z M hM ↦ by rw [jetAreaElement_mul_right z M, abs_of_pos hM]

/-- The Euclidean area element `jetAreaElement` is `C^∞` at every injective `m × n` jet `z`. -/
theorem contDiffAt_jetAreaElement {z : Matrix (Fin m) (Fin n) ℝ}
    (hz : Function.Injective z.mulVec) :
    ContDiffAt ℝ ∞ (jetAreaElement : Matrix (Fin m) (Fin n) ℝ → ℝ) z := by
  have hentry (α β : Fin n) :
      ContDiff ℝ ∞ (fun w : Matrix (Fin m) (Fin n) ℝ ↦ jetGramMatrix w α β) := by
    rw [show (fun w ↦ jetGramMatrix w α β) = fun w ↦ ∑ i : Fin m, entryCLM i α w * entryCLM i β w
      from funext fun w ↦ jetGramMatrix_apply w α β]
    exact ContDiff.sum fun i _ ↦ (entryCLM i α).contDiff.mul (entryCLM i β).contDiff
  have hdet : ContDiff ℝ ∞ (fun w : Matrix (Fin m) (Fin n) ℝ ↦ (jetGramMatrix w).det) := by
    have h : (fun w : Matrix (Fin m) (Fin n) ℝ ↦ (jetGramMatrix w).det) = fun w ↦
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ α, jetGramMatrix w (σ α) α :=
      funext fun w ↦ by
        rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
    rw [h]; exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun α _ ↦ hentry (σ α) α)
  exact hdet.contDiffAt.sqrt (det_jetGramMatrix_pos hz).ne'

section EulerIdentities
variable {ℱ : Matrix (Fin m) (Fin n) ℝ → ℝ} {z : Matrix (Fin m) (Fin n) ℝ}

/-- Infinitesimal right `GL⁺(n)` variation at a point of right `GL⁺(n)`-equivariance. -/
theorem IsRightGLEquivariantAt.hasDerivAt_one_add_smul (hgl : IsRightGLEquivariantAt ℱ z)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ ℱ (z * (1 + t • A))) (A.trace * ℱ z) 0 := by
  refine ((hasDerivAt_det_one_add_smul A).mul_const (ℱ z)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_det_one_add_smul_pos A] with t ht using hgl (1 + t • A) ht

/-- **First Euler Homogeneity Identity.** `∑ i, (∂ℱ/∂z^i_ε)(z) * z^i_δ = δ_{εδ} ℱ(z)`. -/
theorem IsRightGLEquivariantAt.sum_jetPartialDeriv_mul (hgl : IsRightGLEquivariantAt ℱ z)
    (hdiff : DifferentiableAt ℝ ℱ z) (ε δ : Fin n) :
    ∑ i : Fin m, jetPartialDeriv ℱ z i ε * z i δ = if ε = δ then ℱ z else 0 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.single δ ε (1 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ ↦ t • (z * A)) ((1 : ℝ) • (z * A)) 0 :=
    (hasDerivAt_id 0).smul_const (z * A)
  rw [one_smul] at h1
  have hℱ0 : HasFDerivAt ℱ (fderiv ℝ ℱ z) (z + (0 : ℝ) • (z * A)) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have heq := (show HasDerivAt (fun t : ℝ ↦ ℱ (z * (1 + t • A))) (fderiv ℝ ℱ z (z * A)) 0 by
    rw [show (fun t : ℝ ↦ ℱ (z * (1 + t • A))) = fun t ↦ ℱ (z + t • (z * A)) from
      funext fun t ↦ by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]]
    exact hℱ0.comp_hasDerivAt 0 (h1.const_add z)).unique (hgl.hasDerivAt_one_add_smul A)
  have htr : A.trace = if ε = δ then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, A, Matrix.single_apply]
    rw [Finset.sum_eq_single δ (fun _ _ hk ↦ by simp [hk.symm]) (by simp)]
    by_cases h : ε = δ <;> simp [h]
  have hsum : fderiv ℝ ℱ z (z * A) = ∑ i : Fin m, jetPartialDeriv ℱ z i ε * z i δ := by
    change fderiv ℝ ℱ z (z * Matrix.single δ ε (1 : ℝ)) = _
    rw [mul_single_eq_sum_single z δ ε, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  rw [hsum, htr] at heq; simpa only [ite_mul, one_mul, zero_mul] using heq

/-- **Second (Differentiated) Euler Identity.** If `ℱ` is `C²` at `z` and right `GL⁺(n)`-equivariant
near `z`, then `∑ i, (∂²ℱ/∂z^j_η ∂z^i_ε) z^i_δ = δ_{εδ} (∂ℱ/∂z^j_η) - δ_{δη} (∂ℱ/∂z^j_ε)`. -/
theorem sum_jetPartialDeriv2_mul_eq (hgl : ∀ᶠ w in 𝓝 z, IsRightGLEquivariantAt ℱ w)
    (hℱ : ContDiffAt ℝ 2 ℱ z) (j : Fin m) (ε δ η : Fin n) :
    ∑ i : Fin m, jetPartialDeriv2 ℱ z i ε j η * z i δ =
      (if ε = δ then jetPartialDeriv ℱ z j η else 0) -
        (if δ = η then jetPartialDeriv ℱ z j ε else 0) := by
  have heuler : (fun w ↦ ∑ i : Fin m, jetPartialDeriv ℱ w i ε * w i δ) =ᶠ[𝓝 z]
      fun w ↦ if ε = δ then ℱ w else 0 := by
    filter_upwards [hgl, contDiffAt_eventually_differentiableAt hℱ] with w hwgl hwdiff
    exact hwgl.sum_jetPartialDeriv_mul hwdiff ε δ
  have hderiv := jetPartialDeriv_congr_of_eventuallyEq heuler j η
  have hterm : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (fun w ↦ jetPartialDeriv ℱ w i ε * w i δ) z :=
    fun i _ ↦ (differentiableAt_jetPartialDeriv_of_contDiffAt hℱ i ε).mul
      (hasFDerivAt_entry i δ z).differentiableAt
  rw [jetPartialDeriv_sum Finset.univ hterm j η] at hderiv
  have hlhs : ∑ i : Fin m, jetPartialDeriv (fun w ↦ jetPartialDeriv ℱ w i ε * w i δ) z j η =
      (∑ i : Fin m, jetPartialDeriv2 ℱ z i ε j η * z i δ) +
        (if δ = η then jetPartialDeriv ℱ z j ε else 0) := by
    have hsplit (i : Fin m) : jetPartialDeriv (fun w ↦ jetPartialDeriv ℱ w i ε * w i δ) z j η =
        jetPartialDeriv2 ℱ z i ε j η * z i δ +
          jetPartialDeriv ℱ z i ε * (if j = i ∧ η = δ then 1 else 0) := by
      rw [jetPartialDeriv_mul (differentiableAt_jetPartialDeriv_of_contDiffAt hℱ i ε)
        (hasFDerivAt_entry i δ z).differentiableAt j η, jetPartialDeriv_entry]; rfl
    simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_eq_single j (fun _ _ hi ↦ by simp [hi.symm]) (by simp)]
    by_cases h : δ = η <;> simp [h, eq_comm]
  have hrhs : jetPartialDeriv (fun w ↦ if ε = δ then ℱ w else 0) z j η =
      if ε = δ then jetPartialDeriv ℱ z j η else 0 := by by_cases h : ε = δ <;> simp [h]
  rw [hlhs, hrhs] at hderiv; linarith
end EulerIdentities

section TangentialVanishing
variable {ℱ : Matrix (Fin m) (Fin n) ℝ → ℝ}
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}

/-- **Shen's Tangential Vanishing Theorem (Column Form).** Contracting with column `δ` of
`jacobianMatrix φ x` vanishes identically. -/
theorem sum_jetPartialDeriv2_mul_partialDeriv2_col_eq_zero
    (hgl : ∀ᶠ w in 𝓝 (jacobianMatrix φ x), IsRightGLEquivariantAt ℱ w)
    (hℱ : ContDiffAt ℝ 2 ℱ (jacobianMatrix φ x)) (hφ : ContDiffAt ℝ 2 φ x) (δ : Fin n) :
    ∑ i : Fin m, (∑ j : Fin m, ∑ ε : Fin n, ∑ η : Fin n,
      jetPartialDeriv2 ℱ (jacobianMatrix φ x) i ε j η * partialDeriv2 φ x j ε η) *
        jacobianMatrix φ x i δ = 0 := by
  set z := jacobianMatrix φ x
  have hswap : ∑ i : Fin m, (∑ j : Fin m, ∑ ε : Fin n, ∑ η : Fin n,
      jetPartialDeriv2 ℱ z i ε j η * partialDeriv2 φ x j ε η) * z i δ =
      ∑ j : Fin m, ∑ ε : Fin n, ∑ η : Fin n,
        (∑ i : Fin m, jetPartialDeriv2 ℱ z i ε j η * z i δ) * partialDeriv2 φ x j ε η := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp_rw [sum_jetPartialDeriv2_mul_eq hgl hℱ j _ δ _, sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_eq_single δ (fun _ _ hε ↦ by simp [hε]) (by simp)]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [Finset.sum_eq_single δ (fun _ _ hη ↦ by simp [hη.symm]) (by simp)]
  simp only [↓reduceIte]; rw [partialDeriv2_comm hφ j δ ε]

/-- **Shen's Tangential Vanishing Theorem (Tangent Vector Form).** Contracting with any pushforward
tangent vector `fderiv ℝ φ x u` vanishes identically. -/
theorem sum_jetPartialDeriv2_mul_partialDeriv2_fderiv_eq_zero
    (hgl : ∀ᶠ w in 𝓝 (jacobianMatrix φ x), IsRightGLEquivariantAt ℱ w)
    (hℱ : ContDiffAt ℝ 2 ℱ (jacobianMatrix φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, (∑ j : Fin m, ∑ ε : Fin n, ∑ η : Fin n,
      jetPartialDeriv2 ℱ (jacobianMatrix φ x) i ε j η * partialDeriv2 φ x j ε η) *
        (fderiv ℝ φ x u) i = 0 := by
  have hf (i : Fin m) : (fderiv ℝ φ x u) i = ∑ δ : Fin n, jacobianMatrix φ x i δ * u δ :=
    (mulVec_jacobianMatrix_eq_fderiv φ x u i).symm
  simp_rw [hf, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun δ _ ↦ ?_
  have hfac (a : Fin m → ℝ) : ∑ i : Fin m, a i * (jacobianMatrix φ x i δ * u δ) =
      (∑ i : Fin m, a i * jacobianMatrix φ x i δ) * u δ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac, sum_jetPartialDeriv2_mul_partialDeriv2_col_eq_zero hgl hℱ hφ δ, zero_mul]
end TangentialVanishing

/-! ### 4. Shen Mean Curvature Operator and Minimal Immersions -/

section GeneralDensity
variable (ℱ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin n) ℝ → ℝ)
  (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))

/-- **Shen Mean Curvature of a Position-Jet Density.** Variational mean curvature of `φ` at `x`
along `v ∈ ℝᵐ`. -/
noncomputable def shenMeanCurvatureOfDensity (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let z := jacobianMatrix φ x
  (ℱ (φ x) z)⁻¹ * ∑ i : Fin m, (∑ j : Fin m, ∑ ε : Fin n, ∑ η : Fin n,
      jetPartialDeriv2 (ℱ (φ x)) z i ε j η * partialDeriv2 φ x j ε η +
    ∑ j : Fin m, ∑ ε : Fin n, jetPosPartialDeriv ℱ (φ x) z i ε j * jacobianMatrix φ x j ε -
    posPartialDeriv ℱ (φ x) z i) * v i

theorem shenMeanCurvatureOfDensity_def (v : EuclideanSpace ℝ (Fin m)) :
    shenMeanCurvatureOfDensity ℱ φ x v = (ℱ (φ x) (jacobianMatrix φ x))⁻¹ * ∑ i : Fin m,
      (∑ j : Fin m, ∑ ε : Fin n, ∑ η : Fin n,
          jetPartialDeriv2 (ℱ (φ x)) (jacobianMatrix φ x) i ε j η * partialDeriv2 φ x j ε η +
        ∑ j : Fin m, ∑ ε : Fin n,
          jetPosPartialDeriv ℱ (φ x) (jacobianMatrix φ x) i ε j * jacobianMatrix φ x j ε -
        posPartialDeriv ℱ (φ x) (jacobianMatrix φ x) i) * v i := rfl

@[simp] theorem shenMeanCurvatureOfDensity_zero : shenMeanCurvatureOfDensity ℱ φ x 0 = 0 := by
  simp [shenMeanCurvatureOfDensity_def]

/-- Additivity of `shenMeanCurvatureOfDensity` in `v`. -/
theorem shenMeanCurvatureOfDensity_add (u v : EuclideanSpace ℝ (Fin m)) :
    shenMeanCurvatureOfDensity ℱ φ x (u + v) =
      shenMeanCurvatureOfDensity ℱ φ x u + shenMeanCurvatureOfDensity ℱ φ x v := by
  simp only [shenMeanCurvatureOfDensity_def, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `shenMeanCurvatureOfDensity` in `v`. -/
theorem shenMeanCurvatureOfDensity_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    shenMeanCurvatureOfDensity ℱ φ x (c • v) = c * shenMeanCurvatureOfDensity ℱ φ x v := by
  rw [shenMeanCurvatureOfDensity_def, shenMeanCurvatureOfDensity_def, mul_left_comm]
  congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- Shen's mean curvature bundled as an `ℝ`-linear functional. -/
noncomputable def shenMeanCurvatureLinearMap : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ where
  toFun := shenMeanCurvatureOfDensity ℱ φ x
  map_add' := shenMeanCurvatureOfDensity_add ℱ φ x
  map_smul' := fun c v ↦ shenMeanCurvatureOfDensity_smul ℱ φ x c v

@[simp, grind =] theorem shenMeanCurvatureLinearMap_apply (v : EuclideanSpace ℝ (Fin m)) :
    shenMeanCurvatureLinearMap ℱ φ x v = shenMeanCurvatureOfDensity ℱ φ x v := rfl
end GeneralDensity

section MinkowskiDensity
variable (ℱ₀ : Matrix (Fin m) (Fin n) ℝ → ℝ)
  (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))

/-- **Minkowski Shen Mean Curvature.** Reduced operator for a position-independent density `ℱ₀`. -/
noncomputable def minkowskiShenMeanCurvatureOfDensity (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (ℱ₀ (jacobianMatrix φ x))⁻¹ * ∑ i : Fin m, (∑ j : Fin m, ∑ ε : Fin n, ∑ η : Fin n,
    jetPartialDeriv2 ℱ₀ (jacobianMatrix φ x) i ε j η * partialDeriv2 φ x j ε η) * v i

theorem minkowskiShenMeanCurvatureOfDensity_def (v : EuclideanSpace ℝ (Fin m)) :
    minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x v = (ℱ₀ (jacobianMatrix φ x))⁻¹ * ∑ i : Fin m,
      (∑ j : Fin m, ∑ ε : Fin n, ∑ η : Fin n,
        jetPartialDeriv2 ℱ₀ (jacobianMatrix φ x) i ε j η * partialDeriv2 φ x j ε η) * v i := rfl

/-- Reduction of `shenMeanCurvatureOfDensity` for a position-independent density `fun _ ↦ ℱ₀`. -/
theorem shenMeanCurvatureOfDensity_const (v : EuclideanSpace ℝ (Fin m)) :
    shenMeanCurvatureOfDensity (fun _ ↦ ℱ₀) φ x v =
      minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x v := by
  simp [shenMeanCurvatureOfDensity_def, minkowskiShenMeanCurvatureOfDensity_def]

@[simp] theorem minkowskiShenMeanCurvatureOfDensity_zero :
    minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x 0 = 0 := by
  rw [← shenMeanCurvatureOfDensity_const]; exact shenMeanCurvatureOfDensity_zero _ φ x

/-- Additivity of `minkowskiShenMeanCurvatureOfDensity` in `v`. -/
theorem minkowskiShenMeanCurvatureOfDensity_add (u v : EuclideanSpace ℝ (Fin m)) :
    minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x (u + v) =
      minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x u +
        minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x v := by
  simp_rw [← shenMeanCurvatureOfDensity_const]; exact shenMeanCurvatureOfDensity_add _ φ x u v

/-- Scalar homogeneity of `minkowskiShenMeanCurvatureOfDensity` in `v`. -/
theorem minkowskiShenMeanCurvatureOfDensity_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x (c • v) =
      c * minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x v := by
  simp_rw [← shenMeanCurvatureOfDensity_const]; exact shenMeanCurvatureOfDensity_smul _ φ x c v
end MinkowskiDensity

section MinkowskiProperties
variable {ℱ₀ ℱ₁ ℱ₂ : Matrix (Fin m) (Fin n) ℝ → ℝ}
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}

/-- When `ℱ₀ (jacobianMatrix φ x) ≠ 0`, vanishing matches the unnormalized Euler--Lagrange sum. -/
theorem minkowskiShenMeanCurvatureOfDensity_eq_zero_iff_sum (hℱ₀ : ℱ₀ (jacobianMatrix φ x) ≠ 0)
    (v : EuclideanSpace ℝ (Fin m)) :
    minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x v = 0 ↔
      ∑ i : Fin m, (∑ j : Fin m, ∑ ε : Fin n, ∑ η : Fin n,
        jetPartialDeriv2 ℱ₀ (jacobianMatrix φ x) i ε j η * partialDeriv2 φ x j ε η) * v i = 0 := by
  rw [minkowskiShenMeanCurvatureOfDensity_def, mul_eq_zero, inv_eq_zero]; exact or_iff_right hℱ₀

/-- Local congruence for `minkowskiShenMeanCurvatureOfDensity`. -/
theorem minkowskiShenMeanCurvatureOfDensity_congr_of_eventuallyEq
    (heq : ℱ₁ =ᶠ[𝓝 (jacobianMatrix φ x)] ℱ₂) (v : EuclideanSpace ℝ (Fin m)) :
    minkowskiShenMeanCurvatureOfDensity ℱ₁ φ x v =
      minkowskiShenMeanCurvatureOfDensity ℱ₂ φ x v := by
  rw [minkowskiShenMeanCurvatureOfDensity_def, minkowskiShenMeanCurvatureOfDensity_def,
    heq.eq_of_nhds]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ε _ ↦
    Finset.sum_congr rfl fun η _ ↦ by rw [jetPartialDeriv2_congr_of_eventuallyEq heq i ε j η]

/-- Column-vector tangential vanishing for `minkowskiShenMeanCurvatureOfDensity`. -/
theorem minkowskiShenMeanCurvatureOfDensity_col_eq_zero
    (hgl : ∀ᶠ w in 𝓝 (jacobianMatrix φ x), IsRightGLEquivariantAt ℱ₀ w)
    (hℱ₀ : ContDiffAt ℝ 2 ℱ₀ (jacobianMatrix φ x)) (hφ : ContDiffAt ℝ 2 φ x) (δ : Fin n) :
    minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x
      (WithLp.toLp 2 fun i ↦ jacobianMatrix φ x i δ) = 0 := by
  rw [minkowskiShenMeanCurvatureOfDensity_def,
    sum_jetPartialDeriv2_mul_partialDeriv2_col_eq_zero hgl hℱ₀ hφ δ, mul_zero]

/-- Tangential vanishing of `minkowskiShenMeanCurvatureOfDensity` along `fderiv ℝ φ x u`. -/
theorem minkowskiShenMeanCurvatureOfDensity_fderiv_eq_zero
    (hgl : ∀ᶠ w in 𝓝 (jacobianMatrix φ x), IsRightGLEquivariantAt ℱ₀ w)
    (hℱ₀ : ContDiffAt ℝ 2 ℱ₀ (jacobianMatrix φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (u : EuclideanSpace ℝ (Fin n)) :
    minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x (fderiv ℝ φ x u) = 0 := by
  rw [minkowskiShenMeanCurvatureOfDensity_def,
    sum_jetPartialDeriv2_mul_partialDeriv2_fderiv_eq_zero hgl hℱ₀ hφ u, mul_zero]
end MinkowskiProperties

section FinslerMeanCurvature
variable (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
  (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))

/-- **Shen Mean Curvature.** Mean curvature of `φ` at `x` along `v` with respect to `F`. -/
noncomputable def shenMeanCurvature (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  shenMeanCurvatureOfDensity (inducedBHJetDensity F) φ x v

theorem shenMeanCurvature_def (v : EuclideanSpace ℝ (Fin m)) :
    shenMeanCurvature F φ x v = shenMeanCurvatureOfDensity (inducedBHJetDensity F) φ x v := rfl

@[simp] theorem shenMeanCurvature_zero : shenMeanCurvature F φ x 0 = 0 :=
  shenMeanCurvatureOfDensity_zero (inducedBHJetDensity F) φ x

/-- Additivity of `shenMeanCurvature` in `v`. -/
theorem shenMeanCurvature_add (u v : EuclideanSpace ℝ (Fin m)) :
    shenMeanCurvature F φ x (u + v) = shenMeanCurvature F φ x u + shenMeanCurvature F φ x v :=
  shenMeanCurvatureOfDensity_add (inducedBHJetDensity F) φ x u v

/-- Scalar homogeneity of `shenMeanCurvature` in `v`. -/
theorem shenMeanCurvature_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    shenMeanCurvature F φ x (c • v) = c * shenMeanCurvature F φ x v :=
  shenMeanCurvatureOfDensity_smul (inducedBHJetDensity F) φ x c v

/-- `φ` is a *Shen minimal immersion at `x`* w.r.t. `F` if it is an immersion at `x` with zero
Shen mean curvature in every direction `v`. -/
def IsShenMinimalImmersionAt : Prop := IsImmersionAt φ x ∧ ∀ v, shenMeanCurvature F φ x v = 0
end FinslerMeanCurvature

@[simp, grind =] theorem isShenMinimalImmersionAt_iff
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    IsShenMinimalImmersionAt F φ x ↔
      (DifferentiableAt ℝ φ x ∧ Function.Injective (fderiv ℝ φ x)) ∧
        ∀ v, shenMeanCurvature F φ x v = 0 := Iff.rfl

/-- `φ : ℝⁿ → ℝᵐ` is a *Shen minimal immersion on `U`* if it is one at every `x ∈ U`. -/
def IsShenMinimalImmersionOn (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop := ∀ x ∈ U, IsShenMinimalImmersionAt F φ x

@[simp, grind =] theorem isShenMinimalImmersionOn_iff
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsShenMinimalImmersionOn F φ U ↔
      ∀ x ∈ U, (DifferentiableAt ℝ φ x ∧ Function.Injective (fderiv ℝ φ x)) ∧
        ∀ v, shenMeanCurvature F φ x v = 0 := Iff.rfl

section MinkowskiCurvature
variable {F₀ : EuclideanSpace ℝ (Fin m) → ℝ}
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
/-- Reduction of `shenMeanCurvature` for a Minkowski metric `fun _ ↦ F₀`. -/
theorem shenMeanCurvature_const_base (v : EuclideanSpace ℝ (Fin m)) :
    shenMeanCurvature (fun _ ↦ F₀) φ x v =
      minkowskiShenMeanCurvatureOfDensity (minkowskiBHJetDensity F₀) φ x v :=
  shenMeanCurvatureOfDensity_const (minkowskiBHJetDensity F₀) φ x v

/-- Congruence: if `ℱ₀` agrees with `minkowskiBHJetDensity F₀` near `jacobianMatrix φ x`, then
`shenMeanCurvature (fun _ ↦ F₀) φ x v = minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x v`. -/
theorem shenMeanCurvature_eq_minkowski_of_eventuallyEq {ℱ₀ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    (heq : ℱ₀ =ᶠ[𝓝 (jacobianMatrix φ x)] minkowskiBHJetDensity F₀)
    (v : EuclideanSpace ℝ (Fin m)) :
    shenMeanCurvature (fun _ ↦ F₀) φ x v = minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x v := by
  rw [shenMeanCurvature_const_base]
  exact minkowskiShenMeanCurvatureOfDensity_congr_of_eventuallyEq heq.symm v

/-- Tangential vanishing of `shenMeanCurvature` in any Minkowski space. -/
theorem shenMeanCurvature_const_base_fderiv_eq_zero
    (hℱ : ContDiffAt ℝ 2 (minkowskiBHJetDensity F₀) (jacobianMatrix φ x))
    (hφ : ContDiffAt ℝ 2 φ x) (u : EuclideanSpace ℝ (Fin n)) :
    shenMeanCurvature (fun _ ↦ F₀) φ x (fderiv ℝ φ x u) = 0 := by
  rw [shenMeanCurvature_const_base]
  exact minkowskiShenMeanCurvatureOfDensity_fderiv_eq_zero
    (Eventually.of_forall (isRightGLEquivariant_minkowskiBHJetDensity F₀)) hℱ hφ u
end MinkowskiCurvature

/-- **Codimension-1 Normal Reduction (`ℝ² → ℝ³`).** Vanishing of Shen mean curvature in all
directions `v` is equivalent to vanishing along `surfaceNormalCross (jacobianMatrix φ x)`. -/
theorem forall_minkowskiShenMeanCurvatureOfDensity_eq_zero_iff_normal
    {ℱ₀ : Matrix (Fin 3) (Fin 2) ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hgl : ∀ᶠ w in 𝓝 (jacobianMatrix φ x), IsRightGLEquivariantAt ℱ₀ w)
    (hℱ₀ : ContDiffAt ℝ 2 ℱ₀ (jacobianMatrix φ x)) (hφ_cd : ContDiffAt ℝ 2 φ x)
    (hφ_imm : IsImmersionAt φ x) :
    (∀ v, minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x v = 0) ↔
      minkowskiShenMeanCurvatureOfDensity ℱ₀ φ x (surfaceNormalCross (jacobianMatrix φ x)) = 0 := by
  refine ⟨fun h ↦ h _, fun hN v ↦ ?_⟩
  obtain ⟨c₀, c₁, c₂, rfl⟩ := exists_surfaceNormalCross_decomp
    ((injective_fderiv_iff_injective_mulVec_jacobianMatrix φ x).mp hφ_imm.2) v
  rw [minkowskiShenMeanCurvatureOfDensity_add, minkowskiShenMeanCurvatureOfDensity_add,
    minkowskiShenMeanCurvatureOfDensity_smul, minkowskiShenMeanCurvatureOfDensity_smul,
    minkowskiShenMeanCurvatureOfDensity_smul,
    minkowskiShenMeanCurvatureOfDensity_col_eq_zero hgl hℱ₀ hφ_cd 0,
    minkowskiShenMeanCurvatureOfDensity_col_eq_zero hgl hℱ₀ hφ_cd 1, hN]; ring

/-- Normal reduction criterion for `IsShenMinimalImmersionAt` in a 3D Minkowski space. -/
theorem isShenMinimalImmersionAt_const_base_iff_normal {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hℱ : ContDiffAt ℝ 2 (minkowskiBHJetDensity F₀) (jacobianMatrix φ x))
    (hφ_cd : ContDiffAt ℝ 2 φ x) (hφ_imm : IsImmersionAt φ x) :
    IsShenMinimalImmersionAt (fun _ ↦ F₀) φ x ↔
      shenMeanCurvature (fun _ ↦ F₀) φ x (surfaceNormalCross (jacobianMatrix φ x)) = 0 := by
  rw [isShenMinimalImmersionAt_iff, and_iff_right (isImmersionAt_iff.mp hφ_imm)]
  simp_rw [shenMeanCurvature_const_base]
  exact forall_minkowskiShenMeanCurvatureOfDensity_eq_zero_iff_normal
    (Eventually.of_forall (isRightGLEquivariant_minkowskiBHJetDensity F₀)) hℱ hφ_cd hφ_imm

/-! ### 5. Non-Vacuity and Negative Witnesses -/

/-- Every affine map `y ↦ p₀ + L y` has identically vanishing second coordinate partials. -/
theorem partialDeriv2_affine_eq_zero (p₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin m) (ε η : Fin n) : partialDeriv2 (fun y ↦ p₀ + L y) x j ε η = 0 := by
  have h1 : fderiv ℝ (fun y ↦ (p₀ + L y) j) = fun _ ↦ (EuclideanSpace.proj j).comp L := by
    ext y v; exact DFunLike.congr_fun
      (((EuclideanSpace.proj j).comp L).hasFDerivAt.const_add (p₀ j)).fderiv v
  rw [partialDeriv2_apply, h1]; simp

/-- Every affine map has vanishing `minkowskiShenMeanCurvatureOfDensity` for every jet density. -/
theorem minkowskiShenMeanCurvatureOfDensity_affine (ℱ₀ : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m)) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    minkowskiShenMeanCurvatureOfDensity ℱ₀ (fun y ↦ p₀ + L y) x v = 0 := by
  simp only [minkowskiShenMeanCurvatureOfDensity_def, partialDeriv2_affine_eq_zero, mul_zero,
    Finset.sum_const_zero, zero_mul]

/-- **Positive Witness.** Every injective affine map is a global Shen minimal immersion in any
Minkowski space `(ℝᵐ, F₀)`. -/
theorem isShenMinimalImmersionOn_affine (F₀ : EuclideanSpace ℝ (Fin m) → ℝ)
    (p₀ : EuclideanSpace ℝ (Fin m)) {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hL : Function.Injective L) :
    IsShenMinimalImmersionOn (fun _ ↦ F₀) (fun y ↦ p₀ + L y) Set.univ := fun x _ ↦ by
  have hd : HasFDerivAt (fun y ↦ p₀ + L y) L x := L.hasFDerivAt.const_add p₀
  refine ⟨⟨hd.differentiableAt, by rwa [hd.fderiv]⟩, fun v ↦ ?_⟩
  rw [shenMeanCurvature_const_base]
  exact minkowskiShenMeanCurvatureOfDensity_affine (minkowskiBHJetDensity F₀) p₀ L x v

/-- The standard elliptic paraboloid `φ(x, y) = (x, y, x² + y²)` in `ℝ³`. -/
def paraboloidMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ match i with
    | ⟨0, _⟩ => x 0 | ⟨1, _⟩ => x 1 | ⟨2, _⟩ => x 0 ^ 2 + x 1 ^ 2

theorem paraboloidMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    paraboloidMap x = WithLp.toLp 2 (fun i : Fin 3 ↦ match i with
      | ⟨0, _⟩ => x 0 | ⟨1, _⟩ => x 1 | ⟨2, _⟩ => x 0 ^ 2 + x 1 ^ 2) := rfl

private def stdHorizJet : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i ε ↦ if i.val = ε.val then 1 else 0

private lemma stdHorizJet_inj : Function.Injective stdHorizJet.mulVec := by
  intro u v huv; have h0 := congrFun huv 0; have h1 := congrFun huv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stdHorizJet, Matrix.of_apply,
    Fin.val_zero, Fin.val_one] at h0 h1
  norm_num at h0 h1; ext ε; fin_cases ε <;> assumption

private lemma jacobianMatrix_paraboloidMap_zero :
    jacobianMatrix paraboloidMap 0 = stdHorizJet := by
  let p (k : Fin 2) := EuclideanSpace.proj (𝕜 := ℝ) k
  have hsq (k : Fin 2) :
      HasFDerivAt (fun x ↦ p k x * p k x) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa [p] using ((p k).hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))).fun_mul
      (p k).hasFDerivAt
  have h2 : HasFDerivAt (fun x ↦ p 0 x * p 0 x + p 1 x * p 1 x)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa only [add_zero] using (hsq 0).fun_add (hsq 1)
  have hd : HasFDerivAt paraboloidMap ((p 0).smulRight (EuclideanSpace.single 0 1) +
      (p 1).smulRight (EuclideanSpace.single 1 1) +
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)) 0 := by
    rw [show paraboloidMap = fun x ↦ p 0 x • EuclideanSpace.single 0 1 +
      p 1 x • EuclideanSpace.single 1 1 + (p 0 x * p 0 x + p 1 x * p 1 x) •
        EuclideanSpace.single 2 1 by
      ext x i; fin_cases i <;> simp [paraboloidMap, p, EuclideanSpace.single, sq]]
    exact (((p 0).hasFDerivAt.smul_const _).fun_add ((p 1).hasFDerivAt.smul_const _)).fun_add
      (h2.smul_const _)
  ext i ε; rw [jacobianMatrix_apply, hd.fderiv]
  fin_cases i <;> fin_cases ε <;> simp [stdHorizJet, p, EuclideanSpace.single]

private lemma partialDeriv2_paraboloidMap_zero (j : Fin 3) (ε η : Fin 2) :
    partialDeriv2 paraboloidMap 0 j ε η = if j = 2 ∧ ε = η then 2 else 0 := by
  let p (k : Fin 2) := EuclideanSpace.proj (𝕜 := ℝ) k
  fin_cases j
  · change fderiv ℝ (fderiv ℝ (p 0)) 0 _ _ = _
    rw [show fderiv ℝ (p 0) = fun _ ↦ p 0 from funext fun _ ↦ (p 0).fderiv]; simp
  · change fderiv ℝ (fderiv ℝ (p 1)) 0 _ _ = _
    rw [show fderiv ℝ (p 1) = fun _ ↦ p 1 from funext fun _ ↦ (p 1).fderiv]; simp
  · change fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ paraboloidMap y 2)) 0
        (EuclideanSpace.single ε 1) (EuclideanSpace.single η 1) =
        if (2 : Fin 3) = 2 ∧ ε = η then 2 else 0
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ paraboloidMap y 2) =
      fun y ↦ p 0 y * p 0 y + p 1 y * p 1 y from funext fun y ↦ by simp [paraboloidMap, p, sq]]
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      ((2 : ℝ) • p 0).smulRight (p 0) + ((2 : ℝ) • p 1).smulRight (p 1)
    have hf : fderiv ℝ (fun y ↦ p 0 y * p 0 y + p 1 y * p 1 y) = L := by
      ext y v; rw [(((p 0).hasFDerivAt.fun_mul (p 0).hasFDerivAt).fun_add
        ((p 1).hasFDerivAt.fun_mul (p 1).hasFDerivAt)).fderiv]
      change (p 0 y * p 0 v + p 0 y * p 0 v) + (p 1 y * p 1 v + p 1 y * p 1 v) =
        (2 * p 0 y) * p 0 v + (2 * p 1 y) * p 1 v; ring
    rw [hf, L.fderiv]; fin_cases ε <;> fin_cases η <;> simp [L, p, EuclideanSpace.single]

private lemma jetAreaElement_stdHorizJet_line (ε : Fin 2) (t : ℝ) :
    jetAreaElement (stdHorizJet + t • Matrix.single 2 ε (1 : ℝ)) = Real.sqrt (1 + t ^ 2) := by
  rw [jetAreaElement_def, Matrix.det_fin_two]; congr 1
  fin_cases ε <;> (
    simp only [jetGramMatrix_apply, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
      stdHorizJet, Matrix.of_apply, Matrix.single_apply, smul_eq_mul]
    norm_num; ring)

private lemma jetPartialDeriv2_jetAreaElement_stdHorizJet (ε : Fin 2) :
    jetPartialDeriv2 (jetAreaElement : Matrix (Fin 3) (Fin 2) ℝ → ℝ) stdHorizJet 2 ε 2 ε = 1 := by
  rw [jetPartialDeriv2_eq_deriv_line ((contDiffAt_jetAreaElement stdHorizJet_inj).of_le (by simp))]
  have hfun : (fun t : ℝ ↦ jetPartialDeriv (jetAreaElement : Matrix (Fin 3) (Fin 2) ℝ → ℝ)
      (stdHorizJet + t • Matrix.single 2 ε (1 : ℝ)) 2 ε) = fun t ↦ t / Real.sqrt (1 + t ^ 2) := by
    ext t
    have hinj : Function.Injective (stdHorizJet + t • Matrix.single 2 ε (1 : ℝ)).mulVec := by
      rw [← det_jetGramMatrix_pos_iff]
      have hsq := sq_jetAreaElement (stdHorizJet + t • Matrix.single 2 ε (1 : ℝ))
      rw [jetAreaElement_stdHorizJet_line, Real.sq_sqrt (by positivity)] at hsq
      linarith [sq_nonneg t]
    rw [jetPartialDeriv_eq_deriv_line (((contDiffAt_jetAreaElement hinj).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt one_ne_zero),
      show (fun s : ℝ ↦ jetAreaElement
        (stdHorizJet + t • Matrix.single 2 ε (1 : ℝ) + s • Matrix.single 2 ε (1 : ℝ))) =
        fun s ↦ Real.sqrt (1 + (t + s) ^ 2) from funext fun s ↦ by
          rw [add_assoc, ← add_smul, jetAreaElement_stdHorizJet_line]]
    have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + (t + s) ^ 2) (2 * t) 0 := by
      simpa using (((hasDerivAt_id' 0).const_add t).pow 2).const_add 1
    rw [(hpoly.sqrt (by positivity : (1 : ℝ) + (t + 0) ^ 2 ≠ 0)).deriv]; simp only [add_zero]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + t ^ 2)).ne']
  rw [hfun]
  have hden : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) 0 0 := by
    simpa using (show HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 0 by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)
  simpa using ((hasDerivAt_id' (0 : ℝ)).fun_div hden (by norm_num)).deriv

/-- **Negative Witness.** `paraboloidMap` in `ℝ³` has Euclidean Shen mean curvature `4` at `0`. -/
theorem paraboloid_minkowskiShenMeanCurvature_eq_four :
    minkowskiShenMeanCurvatureOfDensity (jetAreaElement : Matrix (Fin 3) (Fin 2) ℝ → ℝ)
      paraboloidMap 0 (EuclideanSpace.single 2 1) = 4 := by
  rw [minkowskiShenMeanCurvatureOfDensity_def, jacobianMatrix_paraboloidMap_zero,
    show jetAreaElement stdHorizJet = 1 by simpa using jetAreaElement_stdHorizJet_line 0 0,
    inv_one, one_mul, Fin.sum_univ_three]
  have he : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = 0 ∧
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = 0 ∧
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp [EuclideanSpace.single]
  rw [he.1, he.2.1, he.2.2, mul_zero, mul_zero, zero_add, zero_add, mul_one]
  simp_rw [partialDeriv2_paraboloidMap_zero]; rw [Fin.sum_univ_three]
  simp only [Fin.reduceEq, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add,
    true_and, Fin.sum_univ_two, add_zero, jetPartialDeriv2_jetAreaElement_stdHorizJet]; norm_num

/-- **Negative Witness.** `paraboloidMap` has nonzero Euclidean Shen mean curvature at `0`. -/
theorem paraboloid_minkowskiShenMeanCurvature_ne_zero :
    minkowskiShenMeanCurvatureOfDensity (jetAreaElement : Matrix (Fin 3) (Fin 2) ℝ → ℝ)
      paraboloidMap 0 (EuclideanSpace.single 2 1) ≠ 0 := by
  rw [paraboloid_minkowskiShenMeanCurvature_eq_four]; norm_num

/-- **Sharpness Witness.** Pointwise `IsRightGLEquivariantAt ℱ z` alone does not imply
`sum_jetPartialDeriv2_mul_eq`: `ℱ(a, b) = a + b * (a - 1)` at `(1, 0)ᵀ` gives `1 ≠ 0`. -/
theorem exists_pointwise_equivariant_not_second_euler :
    ∃ (ℱ : Matrix (Fin 2) (Fin 1) ℝ → ℝ) (z : Matrix (Fin 2) (Fin 1) ℝ),
      ContDiffAt ℝ 2 ℱ z ∧ IsRightGLEquivariantAt ℱ z ∧
      ∑ i : Fin 2, jetPartialDeriv2 ℱ z i 0 1 0 * z i 0 ≠
        (if (0 : Fin 1) = 0 then jetPartialDeriv ℱ z 1 0 else 0) -
          (if (0 : Fin 1) = 0 then jetPartialDeriv ℱ z 1 0 else 0) := by
  let ℱ : Matrix (Fin 2) (Fin 1) ℝ → ℝ :=
    fun w ↦ entryCLM 0 0 w + entryCLM 1 0 w * (entryCLM 0 0 w - 1)
  let z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.single 0 0 1
  refine ⟨ℱ, z, ((entryCLM 0 0).contDiff.add
    ((entryCLM 1 0).contDiff.mul ((entryCLM 0 0).contDiff.sub contDiff_const))).contDiffAt, ?_, ?_⟩
  · intro M _; simp only [ℱ, z, entryCLM_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.single_apply, Matrix.det_unique, Fin.default_eq_zero]; norm_num
  · have hdiff (w : Matrix (Fin 2) (Fin 1) ℝ) : jetPartialDeriv ℱ w 0 0 = 1 + w 1 0 := by
      have h0 := (hasFDerivAt_entry 0 0 w).differentiableAt
      have h1 := (hasFDerivAt_entry 1 0 w).differentiableAt
      rw [show ℱ = fun u ↦ u 0 0 + u 1 0 * (u 0 0 - 1) from rfl,
        jetPartialDeriv_add h0 (h1.fun_mul (h0.fun_sub (differentiableAt_const 1))),
        jetPartialDeriv_mul h1 (h0.fun_sub (differentiableAt_const 1)),
        jetPartialDeriv_sub h0 (differentiableAt_const 1),
        jetPartialDeriv_entry, jetPartialDeriv_entry, jetPartialDeriv_const]; norm_num
    have h2 : jetPartialDeriv2 ℱ z 0 0 1 0 = 1 := by
      change jetPartialDeriv (fun w ↦ jetPartialDeriv ℱ w 0 0) z 1 0 = 1
      rw [show (fun w ↦ jetPartialDeriv ℱ w 0 0) = fun w ↦ 1 + w 1 0 from funext hdiff,
        jetPartialDeriv_add (differentiableAt_const 1) (hasFDerivAt_entry 1 0 z).differentiableAt,
        jetPartialDeriv_const, jetPartialDeriv_entry]; norm_num
    simp only [sub_self, Fin.sum_univ_two, z, Matrix.single_apply, true_and, ↓reduceIte,
      Fin.reduceEq, false_and, mul_one, mul_zero, add_zero, h2]; norm_num

end FinslerGeometry
