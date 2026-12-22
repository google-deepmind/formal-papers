module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

/-!
# Three-Dimensional Laplace Boundary Integral Kernels and Surface Layer Potentials

This module develops three-dimensional boundary integral kernels and surface layer potentials for
the Laplace operator on `EuclideanSpace ℝ (Fin 3)`, bridged directly to `TauCeti.newtonianKernel`.

In three dimensions, the fundamental solution `greenKernel3D x = -(4π ‖x‖)⁻¹` satisfies
`greenKernel3D x = -TauCeti.newtonianKernel 3 x` and solves `Δ G = 0` away from the origin.
Its directional Fréchet derivatives yield the double-layer kernel `doubleLayerKernel3D`, the
adjoint double-layer kernel `adjointDoubleLayerKernel3D`, and the modified adjoint double-layer
kernel `modifiedAdjointKernel3D` used for singularity cancellation on smooth closed surfaces.
The corresponding surface layer potentials are defined as Bochner integrals over `2`-dimensional
Euclidean Hausdorff measure `μHE[2]`, together with concrete geometric evaluations on the unit
sphere `Metric.sphere (0 : ℝ³) 1`.

## Main declarations

* **3D Laplace Green's function**: `BoundaryElement.greenKernel3D`,
  `BoundaryElement.greenKernel3D_def`, `BoundaryElement.greenKernel3D_zero`,
  `BoundaryElement.greenKernel3D_neg`, `BoundaryElement.greenKernel3D_sub_comm`,
  `BoundaryElement.greenKernel3D_eq_neg_newtonianKernel_three`,
  `BoundaryElement.greenKernel3D_neg_of_ne_zero`,
  `BoundaryElement.contDiffAt_greenKernel3D`, `BoundaryElement.laplacian_greenKernel3D`,
  `BoundaryElement.hasFDerivAt_greenKernel3D`, `BoundaryElement.fderiv_greenKernel3D_apply`,
  `BoundaryElement.hasFDerivAt_greenKernel3D_sub_right`,
  `BoundaryElement.fderiv_greenKernel3D_sub_right_apply`.
* **3D boundary integral kernels**: `BoundaryElement.doubleLayerKernel3D`,
  `BoundaryElement.doubleLayerKernel3D_def`, `BoundaryElement.doubleLayerKernel3D_self`,
  `BoundaryElement.doubleLayerKernel3D_eq_fderiv_greenKernel3D`,
  `BoundaryElement.adjointDoubleLayerKernel3D`,
  `BoundaryElement.adjointDoubleLayerKernel3D_def`,
  `BoundaryElement.adjointDoubleLayerKernel3D_self`,
  `BoundaryElement.adjointDoubleLayerKernel3D_eq_doubleLayerKernel3D_swap`,
  `BoundaryElement.adjointDoubleLayerKernel3D_eq_fderiv_greenKernel3D`,
  `BoundaryElement.modifiedAdjointKernel3D`, `BoundaryElement.modifiedAdjointKernel3D_def`,
  `BoundaryElement.modifiedAdjointKernel3D_self`,
  `BoundaryElement.modifiedAdjointKernel3D_eq_split`,
  `BoundaryElement.adjointDoubleLayerKernel3D_mul_eq_modified_add_doubleLayer`.
* **3D surface layer potentials**: `BoundaryElement.singleLayerPotential3D`,
  `BoundaryElement.singleLayerPotential3D_def`, `BoundaryElement.doubleLayerPotential3D`,
  `BoundaryElement.doubleLayerPotential3D_def`,
  `BoundaryElement.adjointDoubleLayerPotential3D`,
  `BoundaryElement.adjointDoubleLayerPotential3D_def`,
  `BoundaryElement.doubleLayerPotential3D_eq_sub_add`,
  `BoundaryElement.doubleLayerPotential3D_eq_sub_add_half`,
  `BoundaryElement.adjointDoubleLayerPotential3D_eq_modified_add`,
  `BoundaryElement.adjointDoubleLayerPotential3D_eq_modified_add_half`.
* **Unit-sphere geometric evaluations**: `BoundaryElement.inner_sub_of_mem_unitSphere`,
  `BoundaryElement.inner_add_sub_of_mem_unitSphere`,
  `BoundaryElement.doubleLayerKernel3D_unitSphere`,
  `BoundaryElement.adjointDoubleLayerKernel3D_unitSphere`,
  `BoundaryElement.modifiedAdjointKernel3D_unitSphere`.

## References

* J. Thomas Beale, Michael Storm, Svetlana Tlupova, *The adjoint double layer potential on
  smooth surfaces in $\mathbb{R}^3$ and the Neumann problem*, arXiv:2310.00188 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace BoundaryElement

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: 3D Laplace Green's Function -/

section GreenKernel3D

/-- The three-dimensional Laplace Green's function
$G(x) = -\frac{1}{4\pi \|x\|}$ on `EuclideanSpace ℝ (Fin 3)`.
At the origin `x = 0`, Lean's convention `0⁻¹ = 0` assigns the value `0`. -/
@[expose]
def greenKernel3D (x : ℝ³) : ℝ :=
  -(4 * Real.pi * ‖x‖)⁻¹

/-- Definitional expansion of `BoundaryElement.greenKernel3D`. -/
theorem greenKernel3D_def (x : ℝ³) : greenKernel3D x = -(4 * Real.pi * ‖x‖)⁻¹ := rfl

/-- At the origin, `greenKernel3D 0 = 0` (by Lean's totalization `0⁻¹ = 0`). -/
@[simp, grind =]
theorem greenKernel3D_zero : greenKernel3D 0 = 0 := by
  simp [greenKernel3D]

/-- The 3D Laplace Green's function is even: $G(-x) = G(x)$. -/
@[simp, grind =]
theorem greenKernel3D_neg (x : ℝ³) : greenKernel3D (-x) = greenKernel3D x := by
  simp [greenKernel3D]

/-- Symmetry of the translated 3D Laplace Green's function: $G(x - y) = G(y - x)$. -/
theorem greenKernel3D_sub_comm (x y : ℝ³) : greenKernel3D (x - y) = greenKernel3D (y - x) := by
  simp [greenKernel3D, norm_sub_rev]

/-- Bridge identifying `BoundaryElement.greenKernel3D` with `-TauCeti.newtonianKernel 3`. -/
theorem greenKernel3D_eq_neg_newtonianKernel_three (x : ℝ³) :
    greenKernel3D x = -TauCeti.newtonianKernel 3 x := by
  rw [greenKernel3D_def, TauCeti.newtonianKernel_three]

/-- Away from the origin, the 3D Laplace Green's function is strictly negative. -/
theorem greenKernel3D_neg_of_ne_zero {x : ℝ³} (hx : x ≠ 0) : greenKernel3D x < 0 := by
  rw [greenKernel3D_eq_neg_newtonianKernel_three, neg_lt_zero]
  exact TauCeti.newtonianKernel_pos 3 le_rfl hx

/-- Away from the origin, `greenKernel3D` is twice continuously differentiable. -/
theorem contDiffAt_greenKernel3D {x : ℝ³} (hx : x ≠ 0) : ContDiffAt ℝ 2 greenKernel3D x := by
  have hfun : greenKernel3D = -TauCeti.newtonianKernel 3 :=
    funext greenKernel3D_eq_neg_newtonianKernel_three
  rw [hfun]
  exact (TauCeti.contDiffAt_newtonianKernel 3 hx).neg

/-- Away from the origin, `greenKernel3D` solves the homogeneous Laplace equation `Δ G(x) = 0`. -/
@[simp]
theorem laplacian_greenKernel3D {x : ℝ³} (hx : x ≠ 0) :
    Laplacian.laplacian greenKernel3D x = 0 := by
  have hfun : greenKernel3D = -TauCeti.newtonianKernel 3 :=
    funext greenKernel3D_eq_neg_newtonianKernel_three
  rw [hfun, InnerProductSpace.laplacian_neg, Pi.neg_apply,
    TauCeti.laplacian_newtonianKernel 3 hx, neg_zero]

private lemma volume_real_unitBall_three :
    volume.real (Metric.ball (0 : ℝ³) 1) = Real.pi * 4 / 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Fréchet derivative of `greenKernel3D` away from the origin:
$DG(x)(v) = \frac{\langle x, v \rangle}{4\pi \|x\|^3}$. -/
theorem hasFDerivAt_greenKernel3D {x : ℝ³} (hx : x ≠ 0) :
    HasFDerivAt greenKernel3D ((4 * Real.pi * ‖x‖ ^ 3)⁻¹ • innerSL ℝ x) x := by
  have hfun : greenKernel3D = fun y ↦ -TauCeti.newtonianKernel 3 y :=
    funext greenKernel3D_eq_neg_newtonianKernel_three
  rw [hfun]
  refine (TauCeti.hasFDerivAt_newtonianKernel 3 (by norm_num) hx).neg.congr_fderiv ?_
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hrpow : ‖x‖ ^ (-(3 : ℝ)) = (‖x‖ ^ 3)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg x), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ext v
  simp only [neg_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, volume_real_unitBall_three]
  rw [show (-(3 : ℕ) : ℝ) = -(3 : ℝ) by norm_num, hrpow]
  field_simp [Real.pi_ne_zero, hnorm]
  ring

/-- Directional Fréchet derivative of `greenKernel3D` away from the origin. -/
theorem fderiv_greenKernel3D_apply {x : ℝ³} (hx : x ≠ 0) (v : ℝ³) :
    fderiv ℝ greenKernel3D x v = ⟪x, v⟫_ℝ / (4 * Real.pi * ‖x‖ ^ 3) := by
  rw [(hasFDerivAt_greenKernel3D hx).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, div_eq_inv_mul]

/-- Fréchet derivative of $z \mapsto G(x - z)$ at $y \ne x$:
$D_z(G(x - z))(y)(v) = \frac{\langle y - x, v \rangle}{4\pi \|x - y\|^3}$. -/
theorem hasFDerivAt_greenKernel3D_sub_right {x y : ℝ³} (hxy : x ≠ y) :
    HasFDerivAt (fun z ↦ greenKernel3D (x - z))
      ((4 * Real.pi * ‖x - y‖ ^ 3)⁻¹ • innerSL ℝ (y - x)) y := by
  have hsub : HasFDerivAt (fun z : ℝ³ ↦ x - z) (-ContinuousLinearMap.id ℝ ℝ³) y :=
    (hasFDerivAt_id y).const_sub x
  have hcomp := (hasFDerivAt_greenKernel3D (sub_ne_zero.mpr hxy)).comp y hsub
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, inner_neg_right, ← inner_neg_left, neg_sub]

/-- Directional Fréchet derivative of $z \mapsto G(x - z)$ at $y \ne x$. -/
theorem fderiv_greenKernel3D_sub_right_apply {x y : ℝ³} (hxy : x ≠ y) (v : ℝ³) :
    fderiv ℝ (fun z ↦ greenKernel3D (x - z)) y v =
      ⟪v, y - x⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 3) := by
  rw [(hasFDerivAt_greenKernel3D_sub_right hxy).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm, div_eq_inv_mul]

end GreenKernel3D

/-! ### Section 2: 3D Double-Layer, Adjoint Double-Layer, and Modified Adjoint Kernels -/

section LayerKernels3D

/-- The 3D Laplace double-layer kernel
$K(x, y; n_x) = \frac{\langle n_x, x - y \rangle}{4\pi \|x - y\|^3}$
with normal vector $n_x$ at the source point $x$.
On the diagonal `x = y`, Lean's division-by-zero convention assigns the value `0`. -/
@[expose]
def doubleLayerKernel3D (x y n_x : ℝ³) : ℝ :=
  ⟪n_x, x - y⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 3)

/-- Definitional expansion of `BoundaryElement.doubleLayerKernel3D`. -/
theorem doubleLayerKernel3D_def (x y n_x : ℝ³) :
    doubleLayerKernel3D x y n_x = ⟪n_x, x - y⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 3) := rfl

/-- On the diagonal, `doubleLayerKernel3D x x n_x = 0`. -/
@[simp, grind =]
theorem doubleLayerKernel3D_self (x n_x : ℝ³) : doubleLayerKernel3D x x n_x = 0 := by
  simp [doubleLayerKernel3D]

/-- Fréchet derivative bridge: for $x \ne y$, `doubleLayerKernel3D x y n_x` equals the
directional derivative of $z \mapsto G(z - y)$ at $x$ in the direction $n_x$. -/
theorem doubleLayerKernel3D_eq_fderiv_greenKernel3D {x y : ℝ³} (hxy : x ≠ y) (n_x : ℝ³) :
    doubleLayerKernel3D x y n_x = fderiv ℝ (fun z ↦ greenKernel3D (z - y)) x n_x := by
  have hsub : HasFDerivAt (fun z : ℝ³ ↦ z - y) (ContinuousLinearMap.id ℝ ℝ³) x :=
    (hasFDerivAt_id x).sub_const y
  have hcomp := (hasFDerivAt_greenKernel3D (sub_ne_zero.mpr hxy)).comp x hsub
  change doubleLayerKernel3D x y n_x = fderiv ℝ (greenKernel3D ∘ fun z ↦ z - y) x n_x
  rw [hcomp.fderiv, doubleLayerKernel3D_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    smul_eq_mul, innerSL_apply_apply, real_inner_comm, div_eq_inv_mul]

/-- The 3D Laplace adjoint double-layer kernel
$K'(x, y; n_y) = \frac{\langle n_y, y - x \rangle}{4\pi \|x - y\|^3}$
with normal vector $n_y$ at the target point $y$.
On the diagonal `x = y`, Lean's division-by-zero convention assigns the value `0`. -/
@[expose]
def adjointDoubleLayerKernel3D (x y n_y : ℝ³) : ℝ :=
  ⟪n_y, y - x⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 3)

/-- Definitional expansion of `BoundaryElement.adjointDoubleLayerKernel3D`. -/
theorem adjointDoubleLayerKernel3D_def (x y n_y : ℝ³) :
    adjointDoubleLayerKernel3D x y n_y = ⟪n_y, y - x⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 3) := rfl

/-- On the diagonal, `adjointDoubleLayerKernel3D x x n_y = 0`. -/
@[simp, grind =]
theorem adjointDoubleLayerKernel3D_self (x n_y : ℝ³) :
    adjointDoubleLayerKernel3D x x n_y = 0 := by
  simp [adjointDoubleLayerKernel3D]

/-- Adjoint duality: `adjointDoubleLayerKernel3D x y n_y = doubleLayerKernel3D y x n_y`. -/
theorem adjointDoubleLayerKernel3D_eq_doubleLayerKernel3D_swap (x y n_y : ℝ³) :
    adjointDoubleLayerKernel3D x y n_y = doubleLayerKernel3D y x n_y := by
  rw [adjointDoubleLayerKernel3D_def, doubleLayerKernel3D_def, norm_sub_rev]

/-- Fréchet derivative bridge: for $x \ne y$, `adjointDoubleLayerKernel3D x y n_y` equals the
directional derivative of $z \mapsto G(x - z)$ at $y$ in the direction $n_y$. -/
theorem adjointDoubleLayerKernel3D_eq_fderiv_greenKernel3D {x y : ℝ³} (hxy : x ≠ y) (n_y : ℝ³) :
    adjointDoubleLayerKernel3D x y n_y = fderiv ℝ (fun z ↦ greenKernel3D (x - z)) y n_y := by
  rw [adjointDoubleLayerKernel3D_def, fderiv_greenKernel3D_sub_right_apply hxy]

/-- The modified adjoint double-layer kernel
$K'_{\mathrm{mod}}(f, n; x, y) = \langle f(x) n(y) + f(y) n(x),\, y - x \rangle /
(4\pi \|x - y\|^3)$
obtained by subtracting $f(y)\, K(x, y; n(x))$ from $K'(x, y; n(y))\, f(x)$.
On the diagonal `x = y`, Lean's division-by-zero convention assigns the value `0`. -/
@[expose]
def modifiedAdjointKernel3D (f : ℝ³ → ℝ) (n : ℝ³ → ℝ³) (x y : ℝ³) : ℝ :=
  ⟪f x • n y + f y • n x, y - x⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 3)

/-- Definitional expansion of `BoundaryElement.modifiedAdjointKernel3D`. -/
theorem modifiedAdjointKernel3D_def (f : ℝ³ → ℝ) (n : ℝ³ → ℝ³) (x y : ℝ³) :
    modifiedAdjointKernel3D f n x y =
      ⟪f x • n y + f y • n x, y - x⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 3) := rfl

/-- On the diagonal, `modifiedAdjointKernel3D f n x x = 0`. -/
@[simp, grind =]
theorem modifiedAdjointKernel3D_self (f : ℝ³ → ℝ) (n : ℝ³ → ℝ³) (x : ℝ³) :
    modifiedAdjointKernel3D f n x x = 0 := by
  simp [modifiedAdjointKernel3D]

/-- Splitting identity for the modified adjoint kernel separating the normal-sum geometric term
from the density-difference double-layer term:
$K'_{\mathrm{mod}}(f, n; x, y) = \frac{f(x)\langle n(y) + n(x), y - x \rangle}{4\pi\|x-y\|^3}
  + (f(x) - f(y))\, K(x, y; n(x))$. -/
theorem modifiedAdjointKernel3D_eq_split (f : ℝ³ → ℝ) (n : ℝ³ → ℝ³) (x y : ℝ³) :
    modifiedAdjointKernel3D f n x y =
      f x * ⟪n y + n x, y - x⟫_ℝ / (4 * Real.pi * ‖x - y‖ ^ 3) +
        (f x - f y) * doubleLayerKernel3D x y (n x) := by
  rw [modifiedAdjointKernel3D_def, doubleLayerKernel3D_def, inner_add_left, inner_add_left,
    inner_smul_left, inner_smul_left, ← neg_sub y x, inner_neg_right]
  simp only [RCLike.conj_to_real]
  ring

/-- Pointwise algebraic identity relating the weighted adjoint double-layer kernel to the modified
adjoint kernel and the double-layer kernel:
$K'(x, y; n(y))\, f(x) = K'_{\mathrm{mod}}(f, n; x, y) + f(y)\, K(x, y; n(x))$. -/
theorem adjointDoubleLayerKernel3D_mul_eq_modified_add_doubleLayer
    (f : ℝ³ → ℝ) (n : ℝ³ → ℝ³) (x y : ℝ³) :
    adjointDoubleLayerKernel3D x y (n y) * f x =
      modifiedAdjointKernel3D f n x y + f y * doubleLayerKernel3D x y (n x) := by
  rw [adjointDoubleLayerKernel3D_def, modifiedAdjointKernel3D_def, doubleLayerKernel3D_def,
    inner_add_left, inner_smul_left, inner_smul_left, ← neg_sub y x, inner_neg_right]
  simp only [RCLike.conj_to_real]
  ring

end LayerKernels3D

/-! ### Section 3: 3D Surface Layer Potentials -/

section SurfacePotentials3D

/-- The 3D Laplace single-layer surface potential
$\mathcal{S}_S[f](y) = \int_S G(x - y)\, f(x)\, \mathrm{d}\mathcal{H}^2(x)$
integrated over `S ⊆ ℝ³` with respect to `2`-dimensional Euclidean Hausdorff measure `μHE[2]`. -/
@[expose]
def singleLayerPotential3D (S : Set ℝ³) (f : ℝ³ → ℝ) (y : ℝ³) : ℝ :=
  ∫ x in S, greenKernel3D (x - y) * f x ∂μHE[2]

/-- Definitional expansion of `BoundaryElement.singleLayerPotential3D`. -/
theorem singleLayerPotential3D_def (S : Set ℝ³) (f : ℝ³ → ℝ) (y : ℝ³) :
    singleLayerPotential3D S f y = ∫ x in S, greenKernel3D (x - y) * f x ∂μHE[2] := rfl

/-- The 3D Laplace double-layer surface potential
$\mathcal{D}_S[f](y) = \int_S K(x, y; n(x))\, f(x)\, \mathrm{d}\mathcal{H}^2(x)$
integrated over `S ⊆ ℝ³` with respect to `2`-dimensional Euclidean Hausdorff measure `μHE[2]`. -/
@[expose]
def doubleLayerPotential3D (S : Set ℝ³) (n : ℝ³ → ℝ³) (f : ℝ³ → ℝ) (y : ℝ³) : ℝ :=
  ∫ x in S, doubleLayerKernel3D x y (n x) * f x ∂μHE[2]

/-- Definitional expansion of `BoundaryElement.doubleLayerPotential3D`. -/
theorem doubleLayerPotential3D_def (S : Set ℝ³) (n : ℝ³ → ℝ³) (f : ℝ³ → ℝ) (y : ℝ³) :
    doubleLayerPotential3D S n f y =
      ∫ x in S, doubleLayerKernel3D x y (n x) * f x ∂μHE[2] := rfl

/-- The 3D Laplace adjoint double-layer surface potential
$\mathcal{D}'_S[f](y) = \int_S K'(x, y; n(y))\, f(x)\, \mathrm{d}\mathcal{H}^2(x)$
integrated over `S ⊆ ℝ³` with respect to `2`-dimensional Euclidean Hausdorff measure `μHE[2]`. -/
@[expose]
def adjointDoubleLayerPotential3D (S : Set ℝ³) (n : ℝ³ → ℝ³) (f : ℝ³ → ℝ) (y : ℝ³) : ℝ :=
  ∫ x in S, adjointDoubleLayerKernel3D x y (n y) * f x ∂μHE[2]

/-- Definitional expansion of `BoundaryElement.adjointDoubleLayerPotential3D`. -/
theorem adjointDoubleLayerPotential3D_def (S : Set ℝ³) (n : ℝ³ → ℝ³) (f : ℝ³ → ℝ) (y : ℝ³) :
    adjointDoubleLayerPotential3D S n f y =
      ∫ x in S, adjointDoubleLayerKernel3D x y (n y) * f x ∂μHE[2] := rfl

/-- Singularity-subtracted representation of the 3D double-layer surface potential: under
integrability and a Gauss double-layer integral
$\int_S K(x, y; n(x))\, \mathrm{d}\mathcal{H}^2(x) = c$,
$\mathcal{D}_S[f](y) = \int_S K(x, y; n(x))(f(x) - f(y))\, \mathrm{d}\mathcal{H}^2(x)
  + c\, f(y)$. -/
theorem doubleLayerPotential3D_eq_sub_add
    {S : Set ℝ³} {n : ℝ³ → ℝ³} {f : ℝ³ → ℝ} {y : ℝ³} {c : ℝ}
    (hint_sub : IntegrableOn (fun x ↦ doubleLayerKernel3D x y (n x) * (f x - f y)) S μHE[2])
    (hint_ker : IntegrableOn (fun x ↦ doubleLayerKernel3D x y (n x)) S μHE[2])
    (hgauss : ∫ x in S, doubleLayerKernel3D x y (n x) ∂μHE[2] = c) :
    doubleLayerPotential3D S n f y =
      (∫ x in S, doubleLayerKernel3D x y (n x) * (f x - f y) ∂μHE[2]) + c * f y := by
  rw [doubleLayerPotential3D_def]
  have hsplit : (fun x ↦ doubleLayerKernel3D x y (n x) * f x) =
      fun x ↦ doubleLayerKernel3D x y (n x) * (f x - f y) +
        doubleLayerKernel3D x y (n x) * f y := by
    funext x
    ring
  rw [hsplit, integral_add hint_sub (hint_ker.mul_const (f y)), integral_mul_const, hgauss]

/-- Singularity-subtracted representation of the 3D double-layer surface potential: under
integrability and the boundary Gauss double-layer identity
$\int_S K(x, y; n(x))\, \mathrm{d}\mathcal{H}^2(x) = \frac{1}{2}$,
$\mathcal{D}_S[f](y) = \int_S K(x, y; n(x))(f(x) - f(y))\, \mathrm{d}\mathcal{H}^2(x)
  + \frac{1}{2} f(y)$. -/
theorem doubleLayerPotential3D_eq_sub_add_half {S : Set ℝ³} {n : ℝ³ → ℝ³} {f : ℝ³ → ℝ} {y : ℝ³}
    (hint_sub : IntegrableOn (fun x ↦ doubleLayerKernel3D x y (n x) * (f x - f y)) S μHE[2])
    (hint_ker : IntegrableOn (fun x ↦ doubleLayerKernel3D x y (n x)) S μHE[2])
    (hgauss : ∫ x in S, doubleLayerKernel3D x y (n x) ∂μHE[2] = 1 / 2) :
    doubleLayerPotential3D S n f y =
      (∫ x in S, doubleLayerKernel3D x y (n x) * (f x - f y) ∂μHE[2]) + (1 / 2) * f y :=
  doubleLayerPotential3D_eq_sub_add hint_sub hint_ker hgauss

/-- Singularity-subtracted representation of the 3D adjoint double-layer surface potential via the
modified adjoint kernel: under integrability and a Gauss double-layer integral
$\int_S K(x, y; n(x))\, \mathrm{d}\mathcal{H}^2(x) = c$,
$\mathcal{D}'_S[f](y) = \int_S K'_{\mathrm{mod}}(f, n; x, y)\, \mathrm{d}\mathcal{H}^2(x)
  + c\, f(y)$. -/
theorem adjointDoubleLayerPotential3D_eq_modified_add
    {S : Set ℝ³} {n : ℝ³ → ℝ³} {f : ℝ³ → ℝ} {y : ℝ³} {c : ℝ}
    (hint_mod : IntegrableOn (fun x ↦ modifiedAdjointKernel3D f n x y) S μHE[2])
    (hint_ker : IntegrableOn (fun x ↦ doubleLayerKernel3D x y (n x)) S μHE[2])
    (hgauss : ∫ x in S, doubleLayerKernel3D x y (n x) ∂μHE[2] = c) :
    adjointDoubleLayerPotential3D S n f y =
      (∫ x in S, modifiedAdjointKernel3D f n x y ∂μHE[2]) + c * f y := by
  rw [adjointDoubleLayerPotential3D_def]
  have hsplit : (fun x ↦ adjointDoubleLayerKernel3D x y (n y) * f x) =
      fun x ↦ modifiedAdjointKernel3D f n x y + f y * doubleLayerKernel3D x y (n x) :=
    funext fun x ↦ adjointDoubleLayerKernel3D_mul_eq_modified_add_doubleLayer f n x y
  rw [hsplit, integral_add hint_mod (hint_ker.const_mul (f y)), integral_const_mul, hgauss,
    mul_comm]

/-- Singularity-subtracted representation of the 3D adjoint double-layer surface potential via the
modified adjoint kernel: under integrability and the boundary Gauss double-layer identity
$\int_S K(x, y; n(x))\, \mathrm{d}\mathcal{H}^2(x) = \frac{1}{2}$,
$\mathcal{D}'_S[f](y) = \int_S K'_{\mathrm{mod}}(f, n; x, y)\, \mathrm{d}\mathcal{H}^2(x)
  + \frac{1}{2} f(y)$. -/
theorem adjointDoubleLayerPotential3D_eq_modified_add_half
    {S : Set ℝ³} {n : ℝ³ → ℝ³} {f : ℝ³ → ℝ} {y : ℝ³}
    (hint_mod : IntegrableOn (fun x ↦ modifiedAdjointKernel3D f n x y) S μHE[2])
    (hint_ker : IntegrableOn (fun x ↦ doubleLayerKernel3D x y (n x)) S μHE[2])
    (hgauss : ∫ x in S, doubleLayerKernel3D x y (n x) ∂μHE[2] = 1 / 2) :
    adjointDoubleLayerPotential3D S n f y =
      (∫ x in S, modifiedAdjointKernel3D f n x y ∂μHE[2]) + (1 / 2) * f y :=
  adjointDoubleLayerPotential3D_eq_modified_add hint_mod hint_ker hgauss

end SurfacePotentials3D

/-! ### Section 4: Concrete Unit-Sphere Geometric Evaluations -/

section UnitSphereEvaluations

/-- Chord-normal identity on the unit sphere in $\mathbb{R}^3$: for $x, y \in S^2$,
$\langle x, x - y \rangle = \frac{1}{2} \|x - y\|^2$. -/
theorem inner_sub_of_mem_unitSphere {x y : ℝ³}
    (hx : x ∈ Metric.sphere (0 : ℝ³) 1) (hy : y ∈ Metric.sphere (0 : ℝ³) 1) :
    ⟪x, x - y⟫_ℝ = ‖x - y‖ ^ 2 / 2 := by
  have hxn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  have hyn : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  have hsq : ‖x - y‖ ^ 2 = 2 - 2 * ⟪x, y⟫_ℝ := by
    rw [norm_sub_sq_real, hxn, hyn]
    ring
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hxn, hsq]
  ring

/-- Orthogonality of sum and difference on the unit sphere in $\mathbb{R}^3$: for $x, y \in S^2$,
$\langle x + y, y - x \rangle = 0$. -/
theorem inner_add_sub_of_mem_unitSphere {x y : ℝ³}
    (hx : x ∈ Metric.sphere (0 : ℝ³) 1) (hy : y ∈ Metric.sphere (0 : ℝ³) 1) :
    ⟪x + y, y - x⟫_ℝ = 0 := by
  have hxn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  have hyn : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm y x, hxn, hyn]
  ring

/-- Concrete evaluation of `doubleLayerKernel3D` on the unit sphere with outward unit normal `id`:
$K(x, y; x) = (8\pi \|x - y\|)^{-1}$ for distinct $x, y \in S^2$. -/
theorem doubleLayerKernel3D_unitSphere {x y : ℝ³}
    (hx : x ∈ Metric.sphere (0 : ℝ³) 1) (hy : y ∈ Metric.sphere (0 : ℝ³) 1) (hxy : x ≠ y) :
    doubleLayerKernel3D x y x = (8 * Real.pi * ‖x - y‖)⁻¹ := by
  have hnorm : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  rw [doubleLayerKernel3D_def, inner_sub_of_mem_unitSphere hx hy]
  field_simp [Real.pi_ne_zero, hnorm]
  ring

/-- Concrete evaluation of `adjointDoubleLayerKernel3D` on the unit sphere with outward unit normal
`id`: $K'(x, y; y) = (8\pi \|x - y\|)^{-1}$ for distinct $x, y \in S^2$. -/
theorem adjointDoubleLayerKernel3D_unitSphere {x y : ℝ³}
    (hx : x ∈ Metric.sphere (0 : ℝ³) 1) (hy : y ∈ Metric.sphere (0 : ℝ³) 1) (hxy : x ≠ y) :
    adjointDoubleLayerKernel3D x y y = (8 * Real.pi * ‖x - y‖)⁻¹ := by
  rw [adjointDoubleLayerKernel3D_eq_doubleLayerKernel3D_swap,
    doubleLayerKernel3D_unitSphere hy hx hxy.symm, norm_sub_rev]

/-- Concrete evaluation of `modifiedAdjointKernel3D` on the unit sphere with outward unit normal
`id`: the geometric sum term vanishes identically and
$K'_{\mathrm{mod}}(f, \mathrm{id}; x, y) = \frac{f(x) - f(y)}{8\pi \|x - y\|}$
for distinct $x, y \in S^2$. -/
theorem modifiedAdjointKernel3D_unitSphere (f : ℝ³ → ℝ) {x y : ℝ³}
    (hx : x ∈ Metric.sphere (0 : ℝ³) 1) (hy : y ∈ Metric.sphere (0 : ℝ³) 1) (hxy : x ≠ y) :
    modifiedAdjointKernel3D f id x y = (f x - f y) / (8 * Real.pi * ‖x - y‖) := by
  rw [modifiedAdjointKernel3D_eq_split]
  simp only [id_eq]
  rw [add_comm y x, inner_add_sub_of_mem_unitSphere hx hy, doubleLayerKernel3D_unitSphere hx hy hxy]
  simp [div_eq_mul_inv]

end UnitSphereEvaluations

end BoundaryElement

end
