module

public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Constitutive
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Planar Partial Derivatives, Linearized Strain, Cauchy Stress, and the Lamé–Navier System

Differential calculus and field-operator foundations of planar isotropic linear elasticity on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℂ (Fin 2)`:
1. Coordinate partial derivatives (`Elasticity.planarPartial`) with calculus rules, conjugation
   equivariance, Schwarz symmetry (`ContDiffAt.planarPartial_comm`), and Euclidean `Fin 2`
   constructors (`Elasticity.planarVecMk`, `Elasticity.planarRealVecMk`);
2. Planar gradient, Laplacians, Jacobian, strain, divergence, Cauchy stress, conormal traction,
   Lamé–Navier and Kupradze–Navier operators (`Elasticity.lameNavierOp`,
   `Elasticity.kupradzeNavierOp`), and the pointwise stress-divergence identity.

## Main declarations

- `Elasticity.planarBasis`, `Elasticity.planarPartial`, `ContDiffAt.planarPartial_comm`,
  `Elasticity.planarVecMk`, `Elasticity.planarRealVecMk`: planar Euclidean partial-derivative and
  `Fin 2` coordinate API.
- `Elasticity.planarGrad`, `Elasticity.planarScalarLaplacian`, `Elasticity.dispJacobian`,
  `Elasticity.strainTensor`, `Elasticity.planarDiv`, `Elasticity.cauchyStress`,
  `Elasticity.conjPlanarVec`, `Elasticity.conormalTraction`, `Elasticity.planarVecLaplacian`,
  `Elasticity.lameNavierOp`, `Elasticity.kupradzeNavierOp`,
  `Elasticity.sum_planarPartial_cauchyStress_eq_lameNavierOp`: planar kinematic/stress operators,
  Lamé–Navier and Kupradze–Navier operators, and the stress-divergence theorem.

## References

* Evripides Georgiades, Michael J. S. Lowe, Richard V. Craster, *Computing leaky Lamb waves for
  waveguides between elastic half-spaces using spectral collocation*, arXiv:2306.10064 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Elasticity

open Filter InnerProductSpace Matrix
open scoped ContDiff Topology

/-! ### Planar Partial Derivatives and Euclidean `Fin 2` Coordinate API -/

section PlanarCalculus

/-- Standard orthonormal coordinate basis vector `e_i` of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarBasis (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1

/-- Definitional unfolding of `planarBasis`. -/
lemma planarBasis_def (i : Fin 2) : planarBasis i = EuclideanSpace.single i 1 := rfl

/-- Coordinate evaluation of the planar standard basis vector `planarBasis i`. -/
@[simp, grind =] lemma planarBasis_apply (i j : Fin 2) :
    planarBasis i j = if j = i then 1 else 0 := by simp [planarBasis, PiLp.single_apply]

/-- Directional coordinate partial derivative `∂_j f(x) = Df(x)(e_j)` of a complex-valued function
`f : EuclideanSpace ℝ (Fin 2) → ℂ`. -/
noncomputable def planarPartial (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ := fderiv ℝ f x (planarBasis j)

/-- Definitional unfolding of `planarPartial`. -/
lemma planarPartial_def (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarPartial j f x = fderiv ℝ f x (planarBasis j) := rfl

/-- Evaluating `planarPartial j f x` from a Fréchet derivative witness `HasFDerivAt f f' x`. -/
lemma _root_.HasFDerivAt.planarPartial {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f f' x) (j : Fin 2) : planarPartial j f x = f' (planarBasis j) := by
  rw [planarPartial_def, hf.fderiv]

/-- The coordinate partial derivative of a constant function vanishes. -/
@[simp] lemma planarPartial_const (j : Fin 2) (c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun _ ↦ c) x = 0 := by simp [planarPartial]

/-- The coordinate partial derivative of the zero function vanishes. -/
@[simp, grind =] lemma planarPartial_zero (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 := by simp [planarPartial]

/-- Functions agreeing in a neighborhood of `x` have the same planar partial derivatives at `x`. -/
lemma planarPartial_congr_nhds (j : Fin 2) {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : f₁ =ᶠ[𝓝 x] f₂) :
    planarPartial j f₁ x = planarPartial j f₂ x := by
  rw [planarPartial_def, planarPartial_def, h.fderiv_eq]

/-- Negation commutes with `planarPartial`. -/
@[simp] lemma planarPartial_neg (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun y ↦ -f y) x = -planarPartial j f x := by
  have heq : (fun y ↦ -f y) = -f := rfl
  rw [planarPartial_def, planarPartial_def, heq, fderiv_neg]; rfl

/-- Left multiplication by a constant commutes with `planarPartial`. -/
@[simp] lemma planarPartial_const_mul (j : Fin 2) (c : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun y ↦ c * f y) x = c * planarPartial j f x := by
  have heq : (fun y ↦ c * f y) = c • f := rfl
  rw [planarPartial_def, planarPartial_def, heq]
  have h := congr_fun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) x
  simpa using congr_arg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ ↦ L (planarBasis j)) h

/-- Right multiplication by a constant commutes with `planarPartial`. -/
lemma planarPartial_mul_const (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (c : ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun y ↦ f y * c) x = planarPartial j f x * c := by
  simp_rw [mul_comm (f _) c, mul_comm (planarPartial j f x) c]
  exact planarPartial_const_mul j c f x

/-- Additivity of `planarPartial` for functions differentiable at `x`. -/
lemma planarPartial_add (j : Fin 2) {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    planarPartial j (fun y ↦ f y + g y) x = planarPartial j f x + planarPartial j g x := by
  rw [planarPartial_def, planarPartial_def, planarPartial_def, fderiv_fun_add hf hg]; rfl

/-- Subtractivity of `planarPartial` for functions differentiable at `x`. -/
lemma planarPartial_sub (j : Fin 2) {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    planarPartial j (fun y ↦ f y - g y) x = planarPartial j f x - planarPartial j g x := by
  rw [planarPartial_def, planarPartial_def, planarPartial_def, fderiv_fun_sub hf hg]; rfl

/-- Finite-sum linearity of `planarPartial` for functions differentiable at `x`. -/
lemma planarPartial_sum {ι : Type*} (s : Finset ι) (j : Fin 2)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    planarPartial j (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, planarPartial j (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [planarPartial_add j (hf a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Leibniz product rule for `planarPartial` at a point of differentiability. -/
lemma planarPartial_mul (j : Fin 2) {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    planarPartial j (fun y ↦ f y * g y) x =
      f x * planarPartial j g x + planarPartial j f x * g x := by
  rw [planarPartial_def, planarPartial_def, planarPartial_def, fderiv_fun_mul hf hg]
  change f x * fderiv ℝ g x (planarBasis j) + g x * fderiv ℝ f x (planarBasis j) = _
  ring

/-- Complex conjugation commutes unconditionally with `planarPartial` via `Complex.conjCLE`. -/
lemma planarPartial_star (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun y ↦ star (f y)) x = star (planarPartial j f x) := by
  rw [planarPartial_def, planarPartial_def]
  have h := ContinuousLinearEquiv.comp_fderiv (x := x) Complex.conjCLE (f := f)
  simpa [Function.comp_def] using
    congr_arg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ ↦ L (planarBasis j)) h

/-- Complex conjugation (`starRingEnd ℂ`) commutes unconditionally with `planarPartial`. -/
@[simp] lemma planarPartial_conj (j : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial j (fun y ↦ (starRingEnd ℂ) (f y)) x =
      (starRingEnd ℂ) (planarPartial j f x) := planarPartial_star j f x

/-- First partial derivatives of a function that is `C^2` at `x` are differentiable at `x`. -/
lemma _root_.ContDiffAt.differentiableAt_planarPartial {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) (j : Fin 2) :
    DifferentiableAt ℝ (planarPartial j f) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).differentiableAt.comp x hdf

/-- Pointwise Schwarz symmetry of mixed planar partial derivatives at a `C^2` point, proved via
`ContDiffAt.isSymmSndFDerivAt`. -/
theorem _root_.ContDiffAt.planarPartial_comm_gen {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 2) :
    planarPartial i (planarPartial j f) x = planarPartial j (planarPartial i f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heval : ∀ k : Fin 2, fderiv ℝ (planarPartial k f) x =
      (ContinuousLinearMap.apply ℝ ℂ (planarBasis k)).comp (fderiv ℝ (fderiv ℝ f) x) := fun k ↦
    ((ContinuousLinearMap.apply ℝ ℂ (planarBasis k)).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
  rw [planarPartial_def, planarPartial_def, heval j, heval i]
  simpa using hsymm.eq (planarBasis i) (planarBasis j)

/-- Pointwise Schwarz symmetry `∂_0 (∂_1 f)(x) = ∂_1 (∂_0 f)(x)` at a `C^2` point. -/
theorem _root_.ContDiffAt.planarPartial_comm {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    planarPartial 0 (planarPartial 1 f) x = planarPartial 1 (planarPartial 0 f) x :=
  hf.planarPartial_comm_gen 0 1

/-- Global Schwarz symmetry `∂_0 (∂_1 f)(x) = ∂_1 (∂_0 f)(x)` for `C^2` scalar functions. -/
theorem _root_.ContDiff.planarPartial_comm {n : ℕ∞ω} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContDiff ℝ n f) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial 0 (planarPartial 1 f) x = planarPartial 1 (planarPartial 0 f) x :=
  (hf.contDiffAt.of_le hn).planarPartial_comm

/-- Open-domain Schwarz symmetry `∂_0 (∂_1 f)(x) = ∂_1 (∂_0 f)(x)` on `Ω` for `C^2` functions. -/
theorem _root_.ContDiffOn.planarPartial_comm {n : ℕ∞ω} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hf : ContDiffOn ℝ n f Ω) (hΩ : IsOpen Ω)
    (hn : 2 ≤ n) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarPartial 0 (planarPartial 1 f) x = planarPartial 1 (planarPartial 0 f) x :=
  ((hf.contDiffAt (hΩ.mem_nhds hx)).of_le hn).planarPartial_comm

/-- Two-component constructor for `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def planarVecMk (z₀ z₁ : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm ![z₀, z₁]

/-- Definitional unfolding of `planarVecMk`. -/
lemma planarVecMk_def (z₀ z₁ : ℂ) :
    planarVecMk z₀ z₁ = (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm ![z₀, z₁] := rfl

/-- Two-component constructor for `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRealVecMk (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ![x₀, x₁]

/-- Definitional unfolding of `planarRealVecMk`. -/
lemma planarRealVecMk_def (x₀ x₁ : ℝ) :
    planarRealVecMk x₀ x₁ =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ![x₀, x₁] := rfl

/-- Zeroth coordinate of `planarVecMk z₀ z₁`. -/
@[simp, grind =] lemma planarVecMk_zero_apply (z₀ z₁ : ℂ) : planarVecMk z₀ z₁ 0 = z₀ := rfl

/-- First coordinate of `planarVecMk z₀ z₁`. -/
@[simp, grind =] lemma planarVecMk_one_apply (z₀ z₁ : ℂ) : planarVecMk z₀ z₁ 1 = z₁ := rfl

/-- Zeroth coordinate of `planarRealVecMk x₀ x₁`. -/
@[simp, grind =] lemma planarRealVecMk_zero_apply (x₀ x₁ : ℝ) : planarRealVecMk x₀ x₁ 0 = x₀ := rfl

/-- First coordinate of `planarRealVecMk x₀ x₁`. -/
@[simp, grind =] lemma planarRealVecMk_one_apply (x₀ x₁ : ℝ) : planarRealVecMk x₀ x₁ 1 = x₁ := rfl

/-- Two-coordinate extensionality helper on `EuclideanSpace ℂ (Fin 2)`. -/
lemma euclideanFinTwo_ext {u v : EuclideanSpace ℂ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

/-- Two-coordinate extensionality helper on `EuclideanSpace ℝ (Fin 2)`. -/
lemma euclideanRealFinTwo_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext i; fin_cases i <;> assumption

/-- Eta reduction for `planarVecMk`. -/
@[simp, grind =] lemma planarVecMk_eta (v : EuclideanSpace ℂ (Fin 2)) :
    planarVecMk (v 0) (v 1) = v := euclideanFinTwo_ext rfl rfl

/-- Eta reduction for `planarRealVecMk`. -/
@[simp, grind =] lemma planarRealVecMk_eta (x : EuclideanSpace ℝ (Fin 2)) :
    planarRealVecMk (x 0) (x 1) = x := euclideanRealFinTwo_ext rfl rfl

/-- Constructing the zero vector in `EuclideanSpace ℂ (Fin 2)` via `planarVecMk`. -/
@[simp, grind =] lemma planarVecMk_zero_zero : planarVecMk 0 0 = 0 := euclideanFinTwo_ext rfl rfl

/-- Constructing the zero vector in `EuclideanSpace ℝ (Fin 2)` via `planarRealVecMk`. -/
@[simp, grind =] lemma planarRealVecMk_zero_zero : planarRealVecMk 0 0 = 0 :=
  euclideanRealFinTwo_ext rfl rfl

/-- Additivity of `planarVecMk`. -/
@[simp, grind =] lemma planarVecMk_add (z₀ z₁ w₀ w₁ : ℂ) :
    planarVecMk (z₀ + w₀) (z₁ + w₁) = planarVecMk z₀ z₁ + planarVecMk w₀ w₁ :=
  euclideanFinTwo_ext rfl rfl

/-- Subtractivity of `planarVecMk`. -/
@[simp, grind =] lemma planarVecMk_sub (z₀ z₁ w₀ w₁ : ℂ) :
    planarVecMk (z₀ - w₀) (z₁ - w₁) = planarVecMk z₀ z₁ - planarVecMk w₀ w₁ :=
  euclideanFinTwo_ext rfl rfl

/-- Negation under `planarVecMk`. -/
@[simp, grind =] lemma planarVecMk_neg (z₀ z₁ : ℂ) :
    planarVecMk (-z₀) (-z₁) = -planarVecMk z₀ z₁ := euclideanFinTwo_ext rfl rfl

/-- Scalar multiplication under `planarVecMk`. -/
@[simp, grind =] lemma planarVecMk_smul (c : ℂ) (z₀ z₁ : ℂ) :
    planarVecMk (c * z₀) (c * z₁) = c • planarVecMk z₀ z₁ := euclideanFinTwo_ext rfl rfl

/-- Additivity of `planarRealVecMk`. -/
@[simp, grind =] lemma planarRealVecMk_add (x₀ x₁ y₀ y₁ : ℝ) :
    planarRealVecMk (x₀ + y₀) (x₁ + y₁) = planarRealVecMk x₀ x₁ + planarRealVecMk y₀ y₁ :=
  euclideanRealFinTwo_ext rfl rfl

/-- Scalar multiplication under `planarRealVecMk`. -/
@[simp, grind =] lemma planarRealVecMk_smul (c x₀ x₁ : ℝ) :
    planarRealVecMk (c * x₀) (c * x₁) = c • planarRealVecMk x₀ x₁ := euclideanRealFinTwo_ext rfl rfl

/-- Squared Euclidean norm of `planarVecMk z₀ z₁`. -/
@[simp, grind =] lemma norm_sq_planarVecMk (z₀ z₁ : ℂ) :
    ‖planarVecMk z₀ z₁‖ ^ 2 = ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl

/-- Squared Euclidean norm of `planarRealVecMk x₀ x₁`. -/
@[simp, grind =] lemma norm_sq_planarRealVecMk (x₀ x₁ : ℝ) :
    ‖planarRealVecMk x₀ x₁‖ ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

/-- Hermitian inner product of two vectors constructed via `planarVecMk`. -/
@[simp, grind =] lemma inner_planarVecMk (z₀ z₁ w₀ w₁ : ℂ) :
    ⟪planarVecMk z₀ z₁, planarVecMk w₀ w₁⟫_ℂ = star z₀ * w₀ + star z₁ * w₁ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Real inner product of two vectors constructed via `planarRealVecMk`. -/
@[simp, grind =] lemma inner_planarRealVecMk (x₀ x₁ y₀ y₁ : ℝ) :
    ⟪planarRealVecMk x₀ x₁, planarRealVecMk y₀ y₁⟫_ℝ = x₀ * y₀ + x₁ * y₁ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Coordinate projection preserves `ContDiffAt` for a `EuclideanSpace ℂ (Fin 2)`-valued map. -/
lemma _root_.ContDiffAt.coord {n : ℕ∞ω} {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ n u x) (i : Fin 2) :
    ContDiffAt ℝ n (fun y ↦ u y i) x :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) i).contDiff.contDiffAt.comp x hu

/-- Coordinate projection preserves `DifferentiableAt` for a `EuclideanSpace ℂ (Fin 2)`-valued
map. -/
lemma _root_.DifferentiableAt.coord {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) i).differentiableAt.comp x hu

end PlanarCalculus

/-! ### Strain, Stress, Conormal Traction, and the Lamé–Navier Differential System -/

section LameNavierSystem

/-- Planar gradient `∇f(x) = (∂_0 f(x), ∂_1 f(x)) ∈ EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def planarGrad (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk (planarPartial 0 f x) (planarPartial 1 f x)

/-- Definitional unfolding of `planarGrad`. -/
lemma planarGrad_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarGrad f x = planarVecMk (planarPartial 0 f x) (planarPartial 1 f x) := rfl

/-- Coordinate evaluation of the planar gradient `planarGrad f x`. -/
@[simp, grind =] lemma planarGrad_apply (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : planarGrad f x i = planarPartial i f x := by
  fin_cases i <;> rfl

/-- Planar scalar Laplacian `Δf(x) = ∂_0 (∂_0 f)(x) + ∂_1 (∂_1 f)(x)`. -/
noncomputable def planarScalarLaplacian (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  planarPartial 0 (planarPartial 0 f) x + planarPartial 1 (planarPartial 1 f) x

/-- Definitional unfolding of `planarScalarLaplacian`. -/
lemma planarScalarLaplacian_def (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarScalarLaplacian f x =
      planarPartial 0 (planarPartial 0 f) x + planarPartial 1 (planarPartial 1 f) x := rfl

/-- Bridge expressing `planarScalarLaplacian f x` as `∑ j : Fin 2, ∂_j (∂_j f)(x)`. -/
lemma planarScalarLaplacian_eq_sum (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarScalarLaplacian f x = ∑ j : Fin 2, planarPartial j (planarPartial j f) x := by
  rw [Fin.sum_univ_two, planarScalarLaplacian_def]

/-- `2 × 2` displacement Jacobian matrix `(Du(x))_{ij} = ∂_j u_i(x)` of `u`. -/
noncomputable def dispJacobian (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ planarPartial j (fun y ↦ u y i) x

/-- Definitional unfolding of `dispJacobian`. -/
lemma dispJacobian_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    dispJacobian u x = Matrix.of fun i j ↦ planarPartial j (fun y ↦ u y i) x := rfl

/-- Entrywise evaluation of the displacement Jacobian `dispJacobian u x`. -/
@[simp, grind =] lemma dispJacobian_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    dispJacobian u x i j = planarPartial j (fun y ↦ u y i) x := rfl

/-- Linearized symmetric `2 × 2` strain tensor `ε(u)(x) = symPart (dispJacobian u x)`. -/
noncomputable def strainTensor (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ := symPart (dispJacobian u x)

/-- Definitional unfolding of `strainTensor`. -/
lemma strainTensor_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : strainTensor u x = symPart (dispJacobian u x) := rfl

/-- Entrywise evaluation of the linearized strain tensor `strainTensor u x`. -/
@[simp, grind =] lemma strainTensor_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : strainTensor u x i j =
      (2 : ℂ)⁻¹ * (planarPartial j (fun y ↦ u y i) x + planarPartial i (fun y ↦ u y j) x) := by
  simp [strainTensor_def, symPart_apply]

/-- The linearized strain tensor `strainTensor u x` is symmetric. -/
@[simp] lemma isSymm_strainTensor (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : (strainTensor u x).IsSymm := isSymm_symPart (dispJacobian u x)

/-- Planar divergence `div u(x) = ∂_0 u_0(x) + ∂_1 u_1(x)` of a displacement field `u`. -/
noncomputable def planarDiv (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  planarPartial 0 (fun y ↦ u y 0) x + planarPartial 1 (fun y ↦ u y 1) x

/-- Definitional unfolding of `planarDiv`. -/
lemma planarDiv_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv u x = planarPartial 0 (fun y ↦ u y 0) x + planarPartial 1 (fun y ↦ u y 1) x := rfl

/-- Bridge expressing `planarDiv u x` as `∑ j : Fin 2, ∂_j u_j(x)`. -/
lemma planarDiv_eq_sum (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiv u x = ∑ j : Fin 2, planarPartial j (fun y ↦ u y j) x := by
  rw [Fin.sum_univ_two, planarDiv_def]

/-- The planar divergence equals the trace of the displacement Jacobian `dispJacobian u x`. -/
@[simp, grind =] lemma planarDiv_eq_trace_dispJacobian
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : (dispJacobian u x).trace = planarDiv u x := by
  rw [Matrix.trace_fin_two, planarDiv_def]; rfl

/-- The planar divergence equals the trace of the linearized strain tensor `strainTensor u x`. -/
@[simp, grind =] lemma planarDiv_eq_trace_strainTensor
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : (strainTensor u x).trace = planarDiv u x := by
  rw [strainTensor_def, trace_symPart, planarDiv_eq_trace_dispJacobian]

/-- Planar Cauchy stress tensor `σ_{λ,μ}(u)(x) = hookeTensor lam mu (dispJacobian u x)`. -/
noncomputable def cauchyStress (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  hookeTensor lam mu (dispJacobian u x)

/-- Definitional unfolding of `cauchyStress`. -/
lemma cauchyStress_def (lam mu : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStress lam mu u x = hookeTensor lam mu (dispJacobian u x) := rfl

/-- Constitutive decomposition `σ_{λ,μ}(u) = λ (div u) I + 2 μ ε(u)` of the Cauchy stress. -/
lemma cauchyStress_eq_div_add_strain (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStress lam mu u x =
      ((lam : ℂ) * planarDiv u x) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (2 * mu : ℂ) • strainTensor u x := by
  rw [cauchyStress_def, hookeTensor_def, planarDiv_eq_trace_dispJacobian, strainTensor_def]

/-- Entrywise evaluation of the planar Cauchy stress tensor `cauchyStress lam mu u x`. -/
@[simp, grind =] lemma cauchyStress_apply (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    cauchyStress lam mu u x i j =
      (lam : ℂ) * planarDiv u x * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        (mu : ℂ) * (planarPartial j (fun y ↦ u y i) x + planarPartial i (fun y ↦ u y j) x) := by
  rw [cauchyStress_def, hookeTensor_apply, planarDiv_eq_trace_dispJacobian, symPart_apply,
    dispJacobian_apply, dispJacobian_apply]
  ring

/-- The Cauchy stress tensor `cauchyStress lam mu u x` is symmetric. -/
@[simp] lemma isSymm_cauchyStress (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : (cauchyStress lam mu u x).IsSymm :=
  isSymm_hookeTensor lam mu (dispJacobian u x)

/-- Transposing the Cauchy stress tensor leaves it unchanged. -/
@[simp, grind =] lemma transpose_cauchyStress (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (cauchyStress lam mu u x).transpose = cauchyStress lam mu u x := isSymm_cauchyStress lam mu u x

/-- Coordinatewise complex conjugation of a planar displacement vector `v ∈ ℂ^2`. -/
noncomputable def conjPlanarVec (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk (star (v 0)) (star (v 1))

/-- Coordinate evaluation of `conjPlanarVec v`. -/
@[simp, grind =] lemma conjPlanarVec_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    conjPlanarVec v i = star (v i) := by fin_cases i <;> rfl

/-- Complex conjugation equivariance of the Cauchy stress tensor: for real Lamé parameters
`λ, μ ∈ ℝ`, the stress of the coordinatewise conjugate field `y ↦ (star (u y 0), star (u y 1))`
equals the entrywise conjugate of `cauchyStress lam mu u x`. -/
theorem cauchyStress_conj (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    cauchyStress lam mu (fun y ↦ planarVecMk (star (u y 0)) (star (u y 1))) x =
      (cauchyStress lam mu u x).map star := by
  have hjac : dispJacobian (fun y ↦ planarVecMk (star (u y 0)) (star (u y 1))) x =
      (dispJacobian u x).map star := by
    ext i j; fin_cases i <;> simp [dispJacobian_apply]
  rw [cauchyStress_def, hjac, hookeTensor_map_star, ← cauchyStress_def]

/-- Conormal boundary traction vector `T_{λ,μ}(u, ν)(x) = σ_{λ,μ}(u)(x) ν` along a real normal
vector `ν : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def conormalTraction (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (nu : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk (∑ j : Fin 2, cauchyStress lam mu u x 0 j * (nu j : ℂ))
    (∑ j : Fin 2, cauchyStress lam mu u x 1 j * (nu j : ℂ))

/-- Definitional unfolding of `conormalTraction`. -/
lemma conormalTraction_def (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (nu : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    conormalTraction lam mu u nu x =
      planarVecMk (∑ j : Fin 2, cauchyStress lam mu u x 0 j * (nu j : ℂ))
        (∑ j : Fin 2, cauchyStress lam mu u x 1 j * (nu j : ℂ)) := rfl

/-- Coordinate evaluation of the conormal boundary traction `conormalTraction lam mu u nu x`. -/
@[simp, grind =] lemma conormalTraction_apply (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (nu : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    conormalTraction lam mu u nu x i = ∑ j : Fin 2, cauchyStress lam mu u x i j * (nu j : ℂ) := by
  fin_cases i <;> rfl

/-- Expanded divergence-and-strain formula for the `i`-th component of `conormalTraction`. -/
lemma conormalTraction_apply_eq_div_add_strain (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (nu : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    conormalTraction lam mu u nu x i =
      (lam : ℂ) * planarDiv u x * (nu i : ℂ) +
        (mu : ℂ) * ∑ j : Fin 2,
          (planarPartial j (fun y ↦ u y i) x + planarPartial i (fun y ↦ u y j) x) * (nu j : ℂ) := by
  rw [conormalTraction_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> simp [cauchyStress_apply] <;> ring

/-- Componentwise planar vector Laplacian `Δu(x) = (Δu_0(x), Δu_1(x))`. -/
noncomputable def planarVecLaplacian (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk (planarScalarLaplacian (fun y ↦ u y 0) x)
    (planarScalarLaplacian (fun y ↦ u y 1) x)

/-- Definitional unfolding of `planarVecLaplacian`. -/
lemma planarVecLaplacian_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : planarVecLaplacian u x =
      planarVecMk (planarScalarLaplacian (fun y ↦ u y 0) x)
        (planarScalarLaplacian (fun y ↦ u y 1) x) := rfl

/-- Coordinate evaluation of the planar vector Laplacian `planarVecLaplacian u x`. -/
@[simp, grind =] lemma planarVecLaplacian_apply
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarVecLaplacian u x i = planarScalarLaplacian (fun y ↦ u y i) x := by fin_cases i <;> rfl

/-- Planar Lamé–Navier second-order differential operator
`L_{λ,μ} u(x) = μ Δu(x) + (λ + μ) ∇(div u)(x)`. -/
noncomputable def lameNavierOp (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (mu : ℂ) • planarVecLaplacian u x + ((lam + mu : ℝ) : ℂ) • planarGrad (planarDiv u) x

/-- Definitional unfolding of `lameNavierOp`. -/
lemma lameNavierOp_def (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    lameNavierOp lam mu u x =
      (mu : ℂ) • planarVecLaplacian u x + ((lam + mu : ℝ) : ℂ) • planarGrad (planarDiv u) x := rfl

/-- Coordinate evaluation of the planar Lamé–Navier operator `lameNavierOp lam mu u x`. -/
@[simp, grind =] lemma lameNavierOp_apply (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    lameNavierOp lam mu u x i =
      (mu : ℂ) * planarScalarLaplacian (fun y ↦ u y i) x +
        ((lam + mu : ℝ) : ℂ) * planarPartial i (planarDiv u) x := by simp [lameNavierOp_def]

/-- Time-harmonic Kupradze–Navier elastodynamic operator
`K_{λ,μ,ρ,ω} u(x) = L_{λ,μ} u(x) + ρ ω^2 u(x)`. -/
noncomputable def kupradzeNavierOp (lam mu rho omega : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  lameNavierOp lam mu u x + ((rho * omega ^ 2 : ℝ) : ℂ) • u x

/-- Definitional unfolding of `kupradzeNavierOp`. -/
lemma kupradzeNavierOp_def (lam mu rho omega : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    kupradzeNavierOp lam mu rho omega u x =
      lameNavierOp lam mu u x + ((rho * omega ^ 2 : ℝ) : ℂ) • u x := rfl

/-- Coordinate evaluation of the Kupradze–Navier operator `kupradzeNavierOp`. -/
@[simp, grind =] lemma kupradzeNavierOp_apply (lam mu rho omega : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    kupradzeNavierOp lam mu rho omega u x i =
      lameNavierOp lam mu u x i + ((rho * omega ^ 2 : ℝ) : ℂ) * u x i := by
  simp [kupradzeNavierOp_def]

/-- Pointwise stress-divergence identity: for any vector field `u` that is `C^2` at `x`, the
row-wise divergence of `cauchyStress lam mu u` at `x` equals `lameNavierOp lam mu u x`. -/
theorem sum_planarPartial_cauchyStress_eq_lameNavierOp (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (i : Fin 2) :
    ∑ j : Fin 2, planarPartial j (fun y ↦ cauchyStress lam mu u y i j) x =
      lameNavierOp lam mu u x i := by
  have hu0 : ContDiffAt ℝ 2 (fun y ↦ u y 0) x := hu.coord 0
  have hu1 : ContDiffAt ℝ 2 (fun y ↦ u y 1) x := hu.coord 1
  have hd00 := hu0.differentiableAt_planarPartial 0
  have hd10 := hu0.differentiableAt_planarPartial 1
  have hd01 := hu1.differentiableAt_planarPartial 0
  have hd11 := hu1.differentiableAt_planarPartial 1
  have hdiv_diff : DifferentiableAt ℝ (planarDiv u) x := hd00.add hd11
  fin_cases i
  · change ∑ j : Fin 2, planarPartial j (fun y ↦ cauchyStress lam mu u y 0 j) x =
      lameNavierOp lam mu u x 0
    rw [Fin.sum_univ_two, lameNavierOp_apply, planarScalarLaplacian_def]
    have hs00 : (fun y ↦ cauchyStress lam mu u y 0 0) =
        fun y ↦ (lam : ℂ) * planarDiv u y + (2 * (mu : ℂ)) * planarPartial 0 (fun z ↦ u z 0) y := by
      ext y; simp [cauchyStress_apply]; ring
    have hs01 : (fun y ↦ cauchyStress lam mu u y 0 1) =
        fun y ↦ (mu : ℂ) * (planarPartial 1 (fun z ↦ u z 0) y +
          planarPartial 0 (fun z ↦ u z 1) y) := by ext y; simp [cauchyStress_apply]
    have hdiv0 : planarPartial 0 (planarDiv u) x =
        planarPartial 0 (planarPartial 0 (fun y ↦ u y 0)) x +
          planarPartial 0 (planarPartial 1 (fun y ↦ u y 1)) x := planarPartial_add 0 hd00 hd11
    rw [hs00, hs01, planarPartial_add 0 (hdiv_diff.const_mul _) (hd00.const_mul _),
      planarPartial_const_mul, planarPartial_const_mul, planarPartial_const_mul,
      planarPartial_add 1 hd10 hd01, hdiv0, ← hu1.planarPartial_comm]
    push_cast; ring
  · change ∑ j : Fin 2, planarPartial j (fun y ↦ cauchyStress lam mu u y 1 j) x =
      lameNavierOp lam mu u x 1
    rw [Fin.sum_univ_two, lameNavierOp_apply, planarScalarLaplacian_def]
    have hs10 : (fun y ↦ cauchyStress lam mu u y 1 0) =
        fun y ↦ (mu : ℂ) * (planarPartial 0 (fun z ↦ u z 1) y +
          planarPartial 1 (fun z ↦ u z 0) y) := by ext y; simp [cauchyStress_apply]
    have hs11 : (fun y ↦ cauchyStress lam mu u y 1 1) =
        fun y ↦ (lam : ℂ) * planarDiv u y + (2 * (mu : ℂ)) * planarPartial 1 (fun z ↦ u z 1) y := by
      ext y; simp [cauchyStress_apply]; ring
    have hdiv1 : planarPartial 1 (planarDiv u) x =
        planarPartial 1 (planarPartial 0 (fun y ↦ u y 0)) x +
          planarPartial 1 (planarPartial 1 (fun y ↦ u y 1)) x := planarPartial_add 1 hd00 hd11
    rw [hs10, hs11, planarPartial_const_mul, planarPartial_add 0 hd01 hd10,
      planarPartial_add 1 (hdiv_diff.const_mul _) (hd11.const_mul _),
      planarPartial_const_mul, planarPartial_const_mul, hdiv1, hu0.planarPartial_comm]
    push_cast; ring

/-- Global `C^2` specialization of the stress-divergence identity
`∑ j, ∂_j (σ_{λ,μ}(u))_{ij}(x) = (L_{λ,μ} u)_i(x)`. -/
theorem sum_planarPartial_cauchyStress_eq_lameNavierOp_of_contDiff (lam mu : ℝ)
    {n : ℕ∞ω} {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hu : ContDiff ℝ n u) (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ∑ j : Fin 2, planarPartial j (fun y ↦ cauchyStress lam mu u y i j) x =
      lameNavierOp lam mu u x i :=
  sum_planarPartial_cauchyStress_eq_lameNavierOp lam mu (hu.contDiffAt.of_le hn) i

end LameNavierSystem

end Elasticity
