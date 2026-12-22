module

public import PaperLib.Geometry.Complex.Norden.Basic
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Geometry.PseudoRiemannian.Conformal.LanczosIdentity

/-!
# Curvature Tensors, Kulkarni–Nomizu Operators, Weyl and Bochner Tensors on Norden Manifolds

Pointwise algebraic theory of curvature-like and Kähler curvature-like `(0, 4)`-tensors, hybrid
bilinear forms, Kulkarni–Nomizu operators `ψ₁`, `ψ₂`, `π₁`, `π₂`, `π₃`, algebraic Weyl and
Kähler–Norden Bochner curvature tensors, and the smooth curvature infrastructure on almost complex
manifolds with Norden metric `(M, J, g)` (`Manifold.NordenStructure`): holomorphic and totally
real 2-planes, the 12-term Djelepov–Gribachev operator `djelepovLHS`, the lowered `(0, 4)`-curvature
tensor `curv` (via `ContMDiffNondegenerateMetric.riemannTensor`), Ricci tensor `ricci`, scalar
curvatures `τ` (`scalarCurv`), `τ*` (`associatedScalarCurv`), and `τ**`
(`secondAssociatedScalarCurv`), the indefinite conformal Weyl tensor `weylTensor` (via
`ContMDiffNondegenerateMetric.weylTensor`), and the Bochner tensor `bochnerTensor`.

## Main declarations

- **Pointwise tensors (`Norden`)**: `IsCurvatureLikeTensor`, `IsKahlerCurvatureLikeTensor`,
  `IsHybridBilin`, `psi1`, `psi2`, `pi1`, `pi2`, `pi3`, `curvRicci`, `curvScalar`,
  `curvScalarStar`, `weylTensor`, `bochnerTensor`, and trace/vanishing/scaling theorems plus
  `SmoothBridge` identities (`curvRicci_riemannTensor`, `curvScalar_riemannTensor`,
  `weylTensor_riemannTensor`).
- **Kulkarni–Nomizu & 2-planes (`Manifold.NordenStructure`)**: `psi1`, `psi2`, `pi1`, `pi2`, `pi3`,
  `IsHolomorphicPlane`, `isHolomorphicPlane_span_self_J`, `isNonDegenerateHolomorphic_self_J`,
  `IsTotallyRealPair`, `isTotallyRealPair_iff_forall_mem_span`, `djelepovLHS`, `djelepovLHS_pi1`.
- **Smooth curvature & conformal tensors (`Manifold.NordenStructure`)**: `curv`, `ricci`,
  `scalarCurv`, `associatedScalarCurv`, `secondAssociatedScalarCurv`, `weylTensor` (via
  `ContMDiffNondegenerateMetric.weylTensor`), `bochnerTensor`, and dual-basis / pseudo-orthonormal
  trace formulas.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Pointwise Curvature-Like Tensors, Kulkarni–Nomizu Operators, Weyl and Bochner Tensors -/

namespace Norden

section Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A multilinear `(0, 4)`-tensor `L` on `V` is **curvature-like** if it is antisymmetric in the
first two slots, antisymmetric in the last two slots, and satisfies the first Bianchi identity. -/
@[expose] def IsCurvatureLikeTensor (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y z u : V, L x y z u = -L y x z u) ∧
  (∀ x y z u : V, L x y z u = -L x y u z) ∧
  (∀ x y z u : V, L x y z u + L y z x u + L z x y u = 0)

theorem isCurvatureLikeTensor_def (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsCurvatureLikeTensor L =
      ((∀ x y z u : V, L x y z u = -L y x z u) ∧
       (∀ x y z u : V, L x y z u = -L x y u z) ∧
       (∀ x y z u : V, L x y z u + L y z x u + L z x y u = 0)) := rfl

@[simp, grind =] theorem isCurvatureLikeTensor_iff
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsCurvatureLikeTensor L ↔
      (∀ x y z u : V, L x y z u = -L y x z u) ∧
      (∀ x y z u : V, L x y z u = -L x y u z) ∧
      (∀ x y z u : V, L x y z u + L y z x u + L z x y u = 0) := Iff.rfl

namespace IsCurvatureLikeTensor

variable {L L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

theorem antisymm_left (hL : IsCurvatureLikeTensor L) (x y z u : V) :
    L x y z u = -L y x z u := hL.1 x y z u
theorem antisymm_right (hL : IsCurvatureLikeTensor L) (x y z u : V) :
    L x y z u = -L x y u z := hL.2.1 x y z u
theorem bianchi (hL : IsCurvatureLikeTensor L) (x y z u : V) :
    L x y z u + L y z x u + L z x y u = 0 := hL.2.2 x y z u

/-- Every curvature-like tensor satisfies pair-interchange symmetry `L(x, y, z, u) = L(z, u, x, y)`.
-/
theorem swap_pairs (hL : IsCurvatureLikeTensor L) (x y z u : V) : L x y z u = L z u x y := by
  have h₁ := hL.bianchi x y z u; have h₂ := hL.bianchi y x u z
  have h₃ := hL.bianchi z u x y; have h₄ := hL.bianchi y z u x
  rw [hL.antisymm_left y x u z, hL.antisymm_right x y u z] at h₂
  rw [hL.antisymm_right u x z y, hL.antisymm_left u x y z,
    hL.antisymm_left x z u y, hL.antisymm_right z x u y] at h₃
  rw [hL.antisymm_right y z u x, hL.antisymm_right z u y x, hL.antisymm_right u y z x] at h₄
  linarith

theorem add (h₁ : IsCurvatureLikeTensor L₁) (h₂ : IsCurvatureLikeTensor L₂) :
    IsCurvatureLikeTensor (L₁ + L₂) :=
  ⟨fun x y z u ↦ by simp [h₁.1 x y z u, h₂.1 x y z u]; ring,
   fun x y z u ↦ by simp [h₁.2.1 x y z u, h₂.2.1 x y z u]; ring,
   fun x y z u ↦ by simp only [LinearMap.add_apply]; linarith [h₁.2.2 x y z u, h₂.2.2 x y z u]⟩

theorem smul (c : ℝ) (hL : IsCurvatureLikeTensor L) : IsCurvatureLikeTensor (c • L) :=
  ⟨fun x y z u ↦ by simp [hL.1 x y z u], fun x y z u ↦ by simp [hL.2.1 x y z u],
   fun x y z u ↦ by
     simp only [LinearMap.smul_apply, smul_eq_mul]; linear_combination c * hL.2.2 x y z u⟩

theorem neg (hL : IsCurvatureLikeTensor L) : IsCurvatureLikeTensor (-L) :=
  ⟨fun x y z u ↦ by simp [hL.1 x y z u], fun x y z u ↦ by simp [hL.2.1 x y z u],
   fun x y z u ↦ by simp only [LinearMap.neg_apply]; linarith [hL.2.2 x y z u]⟩

theorem sub (h₁ : IsCurvatureLikeTensor L₁) (h₂ : IsCurvatureLikeTensor L₂) :
    IsCurvatureLikeTensor (L₁ - L₂) :=
  ⟨fun x y z u ↦ by simp [h₁.1 x y z u, h₂.1 x y z u]; ring,
   fun x y z u ↦ by simp [h₁.2.1 x y z u, h₂.2.1 x y z u]; ring,
   fun x y z u ↦ by simp only [LinearMap.sub_apply]; linarith [h₁.2.2 x y z u, h₂.2.2 x y z u]⟩

end IsCurvatureLikeTensor

theorem isCurvatureLikeTensor_zero :
    IsCurvatureLikeTensor (0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

/-- A `(0, 4)`-tensor `L` on `(V, J)` is **Kähler curvature-like** if it is curvature-like and
satisfies `L(x, y, J z, J u) = -L(x, y, z, u)`. -/
@[expose] def IsKahlerCurvatureLikeTensor (J : AlmostComplexStructure V)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop :=
  IsCurvatureLikeTensor L ∧ ∀ x y z u : V, L x y (J z) (J u) = -L x y z u

theorem isKahlerCurvatureLikeTensor_def (J : AlmostComplexStructure V)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsKahlerCurvatureLikeTensor J L =
      (IsCurvatureLikeTensor L ∧ ∀ x y z u : V, L x y (J z) (J u) = -L x y z u) := rfl

@[simp, grind =] theorem isKahlerCurvatureLikeTensor_iff (J : AlmostComplexStructure V)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    IsKahlerCurvatureLikeTensor J L ↔
      IsCurvatureLikeTensor L ∧ ∀ x y z u : V, L x y (J z) (J u) = -L x y z u := Iff.rfl

namespace IsKahlerCurvatureLikeTensor

variable {J : AlmostComplexStructure V} {L L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

theorem isCurvatureLikeTensor (hL : IsKahlerCurvatureLikeTensor J L) :
    IsCurvatureLikeTensor L := hL.1
theorem apply_J_J_right (hL : IsKahlerCurvatureLikeTensor J L) (x y z u : V) :
    L x y (J z) (J u) = -L x y z u := hL.2 x y z u
theorem apply_J_J_left (hL : IsKahlerCurvatureLikeTensor J L) (x y z u : V) :
    L (J x) (J y) z u = -L x y z u := by
  rw [hL.1.swap_pairs (J x) (J y) z u, hL.2 z u x y, hL.1.swap_pairs z u x y]
theorem apply_J_right (hL : IsKahlerCurvatureLikeTensor J L) (x y z u : V) :
    L x y (J z) u = L x y z (J u) := by
  have h := hL.2 x y z (J u); rw [J.apply_apply, map_neg, neg_eq_iff_eq_neg] at h; linarith
theorem add (h₁ : IsKahlerCurvatureLikeTensor J L₁) (h₂ : IsKahlerCurvatureLikeTensor J L₂) :
    IsKahlerCurvatureLikeTensor J (L₁ + L₂) :=
  ⟨h₁.1.add h₂.1, fun x y z u ↦ by simp [h₁.2 x y z u, h₂.2 x y z u]; ring⟩
theorem smul (c : ℝ) (hL : IsKahlerCurvatureLikeTensor J L) :
    IsKahlerCurvatureLikeTensor J (c • L) := ⟨hL.1.smul c, fun x y z u ↦ by simp [hL.2 x y z u]⟩
theorem neg (hL : IsKahlerCurvatureLikeTensor J L) : IsKahlerCurvatureLikeTensor J (-L) :=
  ⟨hL.1.neg, fun x y z u ↦ by simp [hL.2 x y z u]⟩
theorem sub (h₁ : IsKahlerCurvatureLikeTensor J L₁) (h₂ : IsKahlerCurvatureLikeTensor J L₂) :
    IsKahlerCurvatureLikeTensor J (L₁ - L₂) :=
  ⟨h₁.1.sub h₂.1, fun x y z u ↦ by simp [h₁.2 x y z u, h₂.2 x y z u]; ring⟩

end IsKahlerCurvatureLikeTensor

theorem isKahlerCurvatureLikeTensor_zero (J : AlmostComplexStructure V) :
    IsKahlerCurvatureLikeTensor J (0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  ⟨isCurvatureLikeTensor_zero, fun _ _ _ _ ↦ by simp⟩

/-- A bilinear form `S` on `(V, J)` is **hybrid** with respect to `J` if `S(x, J y) = S(y, J x)`
for all `x, y ∈ V`. -/
@[expose] def IsHybridBilin (J : AlmostComplexStructure V) (S : LinearMap.BilinForm ℝ V) : Prop :=
  ∀ x y : V, S x (J y) = S y (J x)

theorem isHybridBilin_def (J : AlmostComplexStructure V) (S : LinearMap.BilinForm ℝ V) :
    IsHybridBilin J S = ∀ x y : V, S x (J y) = S y (J x) := rfl

@[simp, grind =] theorem isHybridBilin_iff (J : AlmostComplexStructure V)
    (S : LinearMap.BilinForm ℝ V) :
    IsHybridBilin J S ↔ ∀ x y : V, S x (J y) = S y (J x) := Iff.rfl

theorem isHybridBilin_iff_apply_J_J {J : AlmostComplexStructure V}
    {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm) :
    IsHybridBilin J S ↔ ∀ x y : V, S (J x) (J y) = -S x y := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have h1 := h (J x) y
    rw [hS.eq y (J (J x)), J.apply_apply, map_neg, LinearMap.neg_apply] at h1; exact h1
  · have h1 := h (J x) y
    rw [J.apply_apply, map_neg, LinearMap.neg_apply, neg_inj] at h1; rw [h1, hS.eq (J x) y]

namespace IsHybridBilin

variable {J : AlmostComplexStructure V} {S S₁ S₂ : LinearMap.BilinForm ℝ V}

theorem apply_J_comm (hS : IsHybridBilin J S) (x y : V) : S x (J y) = S y (J x) := hS x y
theorem apply_J_left (hS : IsHybridBilin J S) (hSym : S.IsSymm) (x y : V) :
    S (J x) y = S x (J y) := by rw [hSym.eq (J x) y, hS y x, hSym.eq x (J y)]
theorem apply_J_J (hS : IsHybridBilin J S) (hSym : S.IsSymm) (x y : V) :
    S (J x) (J y) = -S x y := (isHybridBilin_iff_apply_J_J hSym).mp hS x y
theorem add (h₁ : IsHybridBilin J S₁) (h₂ : IsHybridBilin J S₂) : IsHybridBilin J (S₁ + S₂) :=
  fun x y ↦ by simp [h₁ x y, h₂ x y]
theorem smul (c : ℝ) (hS : IsHybridBilin J S) : IsHybridBilin J (c • S) :=
  fun x y ↦ by simp [hS x y]
theorem neg (hS : IsHybridBilin J S) : IsHybridBilin J (-S) := fun x y ↦ by simp [hS x y]
theorem sub (h₁ : IsHybridBilin J S₁) (h₂ : IsHybridBilin J S₂) : IsHybridBilin J (S₁ - S₂) :=
  fun x y ↦ by simp [h₁ x y, h₂ x y]

end IsHybridBilin

theorem isHybridBilin_zero (J : AlmostComplexStructure V) : IsHybridBilin J 0 :=
  fun _ _ ↦ by simp

private def curvSlice (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (y z : V) :
    LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v ↦ L u y z v)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

private theorem curvSlice_add_l (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (y₁ y₂ z : V) :
    curvSlice L (y₁ + y₂) z = curvSlice L y₁ z + curvSlice L y₂ z := by ext; simp [curvSlice]
private theorem curvSlice_smul_l (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : ℝ) (y z : V) :
    curvSlice L (c • y) z = c • curvSlice L y z := by ext; simp [curvSlice]
private theorem curvSlice_add_r (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (y z₁ z₂ : V) :
    curvSlice L y (z₁ + z₂) = curvSlice L y z₁ + curvSlice L y z₂ := by ext; simp [curvSlice]
private theorem curvSlice_smul_r (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : ℝ) (y z : V) :
    curvSlice L y (c • z) = c • curvSlice L y z := by ext; simp [curvSlice]
private theorem compRight_add (A B : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V) :
    (A + B).compRight T = A.compRight T + B.compRight T := by ext; simp
private theorem compRight_sub (A B : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V) :
    (A - B).compRight T = A.compRight T - B.compRight T := by ext; simp
private theorem compRight_smul (c : ℝ) (A : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V) :
    (c • A).compRight T = c • A.compRight T := by ext; simp

/-- The first Kulkarni–Nomizu tensor
`ψ₁(g, S)(x, y, z, u) = g(y, z) S(x, u) - g(x, z) S(y, u) + g(x, u) S(y, z) - g(y, u) S(x, z)`,
defined directly via `LinearMap.BilinForm.kulkarniNomizu`. -/
@[expose] def psi1 (g S : LinearMap.BilinForm ℝ V) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.BilinForm.kulkarniNomizu g S

theorem psi1_def (g S : LinearMap.BilinForm ℝ V) :
    psi1 g S = LinearMap.BilinForm.kulkarniNomizu g S := rfl
@[simp, grind =] theorem psi1_apply (g S : LinearMap.BilinForm ℝ V) (x y z u : V) :
    psi1 g S x y z u = g y z * S x u - g x z * S y u + g x u * S y z - g y u * S x z := by
  rw [psi1_def, LinearMap.BilinForm.kulkarniNomizu_apply]; ring

/-- The second Kulkarni–Nomizu tensor
`ψ₂(J, g, S)(x, y, z, u) = g(y, J z) S(x, J u) - g(x, J z) S(y, J u) +`
`g(x, J u) S(y, J z) - g(y, J u) S(x, J z)`, defined via `kulkarniNomizu` on `g(·, J·)` and
`S(·, J·)`. -/
@[expose] def psi2 (J : AlmostComplexStructure V) (g S : LinearMap.BilinForm ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.BilinForm.kulkarniNomizu (g.compRight J.toLinearMap) (S.compRight J.toLinearMap)

theorem psi2_def (J : AlmostComplexStructure V) (g S : LinearMap.BilinForm ℝ V) :
    psi2 J g S =
      LinearMap.BilinForm.kulkarniNomizu (g.compRight J.toLinearMap) (S.compRight J.toLinearMap) :=
  rfl
@[simp, grind =] theorem psi2_apply (J : AlmostComplexStructure V) (g S : LinearMap.BilinForm ℝ V)
    (x y z u : V) :
    psi2 J g S x y z u =
      g y (J z) * S x (J u) - g x (J z) * S y (J u) +
        g x (J u) * S y (J z) - g y (J u) * S x (J z) := by
  rw [psi2_def, LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [LinearMap.BilinForm.compRight_apply]; ring

/-- The basic constant-curvature tensor `π₁(g) = (1/2) ψ₁(g, g)`. -/
@[expose] def pi1 (g : LinearMap.BilinForm ℝ V) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • psi1 g g

theorem pi1_def (g : LinearMap.BilinForm ℝ V) : pi1 g = (1 / 2 : ℝ) • psi1 g g := rfl
@[simp, grind =] theorem pi1_apply (g : LinearMap.BilinForm ℝ V) (x y z u : V) :
    pi1 g x y z u = g y z * g x u - g x z * g y u := by
  simp only [pi1_def, LinearMap.smul_apply, smul_eq_mul, psi1_apply]; ring

/-- The basic tensor `π₂(J, g) = (1/2) ψ₂(J, g, g)`. -/
@[expose] def pi2 (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) • psi2 J g g

theorem pi2_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    pi2 J g = (1 / 2 : ℝ) • psi2 J g g := rfl
@[simp, grind =] theorem pi2_apply (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (x y z u : V) :
    pi2 J g x y z u = g y (J z) * g x (J u) - g x (J z) * g y (J u) := by
  simp only [pi2_def, LinearMap.smul_apply, smul_eq_mul, psi2_apply]; ring

/-- The third basic Kähler tensor `π₃(J, g) = ψ₂(J, g, g̃)`. -/
@[expose] def pi3 (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  psi2 J g (J.associatedNordenMetric g)

theorem pi3_eq_associated (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    pi3 J g = psi2 J g (J.associatedNordenMetric g) := rfl
/-- On an almost complex space `(V, J)`, `π₃(J, g) = -ψ₁(g, g̃)`. -/
theorem pi3_eq_neg_psi1_associated (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    pi3 J g = -psi1 g (J.associatedNordenMetric g) := by
  ext x y z u
  simp only [pi3_eq_associated, psi2_apply, LinearMap.neg_apply, psi1_apply,
    AlmostComplexStructure.associatedNordenMetric_apply, J.apply_apply, map_neg]; ring

theorem psi1_add_right (g S₁ S₂ : LinearMap.BilinForm ℝ V) :
    psi1 g (S₁ + S₂) = psi1 g S₁ + psi1 g S₂ := by simp only [psi1_def, map_add]
theorem psi1_sub_right (g S₁ S₂ : LinearMap.BilinForm ℝ V) :
    psi1 g (S₁ - S₂) = psi1 g S₁ - psi1 g S₂ := by simp only [psi1_def, map_sub]
theorem psi1_smul_left (c : ℝ) (g S : LinearMap.BilinForm ℝ V) :
    psi1 (c • g) S = c • psi1 g S := by simp only [psi1_def, map_smul, LinearMap.smul_apply]
theorem psi1_smul_right (c : ℝ) (g S : LinearMap.BilinForm ℝ V) :
    psi1 g (c • S) = c • psi1 g S := by simp only [psi1_def, map_smul]
theorem psi2_add_right (J : AlmostComplexStructure V) (g S₁ S₂ : LinearMap.BilinForm ℝ V) :
    psi2 J g (S₁ + S₂) = psi2 J g S₁ + psi2 J g S₂ := by
  simp only [psi2_def, compRight_add, map_add]
theorem psi2_sub_right (J : AlmostComplexStructure V) (g S₁ S₂ : LinearMap.BilinForm ℝ V) :
    psi2 J g (S₁ - S₂) = psi2 J g S₁ - psi2 J g S₂ := by
  simp only [psi2_def, compRight_sub, map_sub]
theorem psi2_smul_left (J : AlmostComplexStructure V) (c : ℝ) (g S : LinearMap.BilinForm ℝ V) :
    psi2 J (c • g) S = c • psi2 J g S := by
  simp only [psi2_def, compRight_smul, map_smul, LinearMap.smul_apply]
theorem psi2_smul_right (J : AlmostComplexStructure V) (c : ℝ) (g S : LinearMap.BilinForm ℝ V) :
    psi2 J g (c • S) = c • psi2 J g S := by simp only [psi2_def, compRight_smul, map_smul]

theorem pi1_smul (c : ℝ) (g : LinearMap.BilinForm ℝ V) : pi1 (c • g) = (c ^ 2) • pi1 g := by
  ext; simp only [pi1_def, psi1_smul_left, psi1_smul_right, LinearMap.smul_apply, smul_eq_mul]; ring

theorem pi2_smul (J : AlmostComplexStructure V) (c : ℝ) (g : LinearMap.BilinForm ℝ V) :
    pi2 J (c • g) = (c ^ 2) • pi2 J g := by
  ext; simp only [pi2_def, psi2_smul_left, psi2_smul_right, LinearMap.smul_apply, smul_eq_mul]; ring

theorem pi3_smul (J : AlmostComplexStructure V) (c : ℝ) (g : LinearMap.BilinForm ℝ V) :
    pi3 J (c • g) = (c ^ 2) • pi3 J g := by
  have hassoc : J.associatedNordenMetric (c • g) = c • J.associatedNordenMetric g := by
    ext; simp [AlmostComplexStructure.associatedNordenMetric_apply]
  ext; simp only [pi3_eq_associated, hassoc, psi2_smul_left, psi2_smul_right,
    LinearMap.smul_apply, smul_eq_mul]; ring

theorem psi1_sub_psi2_associated' (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    psi1 g (J.associatedNordenMetric g) - psi2 J g (J.associatedNordenMetric g) =
      (-2 : ℝ) • pi3 J g := by
  rw [← pi3_eq_associated, ← neg_neg (psi1 g (J.associatedNordenMetric g)),
    ← pi3_eq_neg_psi1_associated J g]
  ext; simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- When `g` and `S` are symmetric, `ψ₁(g, S)` is curvature-like. -/
theorem isCurvatureLikeTensor_psi1 {g S : LinearMap.BilinForm ℝ V} (hg : g.IsSymm)
    (hS : S.IsSymm) : IsCurvatureLikeTensor (psi1 g S) :=
  ⟨LinearMap.BilinForm.kulkarniNomizu_antisymm_first g S,
   LinearMap.BilinForm.kulkarniNomizu_antisymm_last g S, hg.kulkarniNomizu_cyclic_eq_zero hS⟩

/-- When `(V, J, g)` is a Norden space and `S` is hybrid, `ψ₂(J, g, S)` is curvature-like. -/
theorem isCurvatureLikeTensor_psi2_of_isNordenMetric {J : AlmostComplexStructure V}
    {g S : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) (hSh : IsHybridBilin J S) :
    IsCurvatureLikeTensor (psi2 J g S) := by
  have hgJ : g.compRight J.toLinearMap = J.associatedNordenMetric g := by
    ext; simp [AlmostComplexStructure.associatedNordenMetric_apply]
  refine ⟨LinearMap.BilinForm.kulkarniNomizu_antisymm_first _ _,
    LinearMap.BilinForm.kulkarniNomizu_antisymm_last _ _, ?_⟩
  have hSJ : (S.compRight J.toLinearMap).IsSymm := ⟨fun x y ↦ hSh x y⟩
  simpa only [psi2_def, hgJ] using
    hg.isSymm_associatedNordenMetric.kulkarniNomizu_cyclic_eq_zero hSJ

theorem psi1_apply_J_J (J : AlmostComplexStructure V) (g S : LinearMap.BilinForm ℝ V)
    (x y z u : V) : psi1 g S x y (J z) (J u) = psi2 J g S x y z u := by
  simp only [psi1_apply, psi2_apply]

/-- When `(V, J, g)` is a Norden space and `S` is symmetric and hybrid, `ψ₁(g, S) - ψ₂(J, g, S)` is
Kähler curvature-like. -/
theorem isKahlerCurvatureLikeTensor_psi1_sub_psi2_of_isNordenMetric {J : AlmostComplexStructure V}
    {g S : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) (hS : S.IsSymm)
    (hSh : IsHybridBilin J S) : IsKahlerCurvatureLikeTensor J (psi1 g S - psi2 J g S) := by
  refine ⟨(isCurvatureLikeTensor_psi1 hg.isSymm hS).sub
    (isCurvatureLikeTensor_psi2_of_isNordenMetric hg hSh), fun x y z u ↦ ?_⟩
  simp only [LinearMap.sub_apply, psi1_apply, psi2_apply, J.apply_apply, map_neg]; ring

theorem isCurvatureLikeTensor_pi1 {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) :
    IsCurvatureLikeTensor (pi1 g) := (isCurvatureLikeTensor_psi1 hg hg).smul _

theorem isCurvatureLikeTensor_pi2_of_isNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) : IsCurvatureLikeTensor (pi2 J g) :=
  (isCurvatureLikeTensor_psi2_of_isNordenMetric hg fun x y ↦ by
    rw [← hg.apply_J_left, hg.apply_comm]).smul _

theorem isKahlerCurvatureLikeTensor_pi1_sub_pi2_of_isNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) :
    IsKahlerCurvatureLikeTensor J (pi1 g - pi2 J g) := by
  have heq : pi1 g - pi2 J g = (1 / 2 : ℝ) • (psi1 g g - psi2 J g g) := by
    ext; simp [pi1_def, pi2_def]; ring
  rw [heq]
  exact (isKahlerCurvatureLikeTensor_psi1_sub_psi2_of_isNordenMetric hg hg.isSymm fun x y ↦ by
    rw [← hg.apply_J_left, hg.apply_comm]).smul _

theorem isKahlerCurvatureLikeTensor_pi3_of_isNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) :
    IsKahlerCurvatureLikeTensor J (pi3 J g) := by
  have heq : pi3 J g = (-1 / 2 : ℝ) •
      (psi1 g (J.associatedNordenMetric g) - psi2 J g (J.associatedNordenMetric g)) := by
    rw [psi1_sub_psi2_associated' J g, smul_smul]; norm_num
  have hassoc := hg.isNordenMetric_associatedNordenMetric
  rw [heq]
  exact (isKahlerCurvatureLikeTensor_psi1_sub_psi2_of_isNordenMetric hg
    hg.isSymm_associatedNordenMetric fun x y ↦ by
      rw [← hassoc.apply_J_left, hassoc.apply_comm]).smul _

section FiniteDim

variable [FiniteDimensional ℝ V]

private theorem metricTrace_associatedNordenMetric_g {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) :
    g.metricTrace hg.nondegenerate (J.associatedNordenMetric g) = 0 := by
  rw [hg.associatedNordenMetric_eq_compLeft, LinearMap.BilinForm.metricTrace_compLeft,
    J.trace_J_eq_zero]

/-- The **Ricci tensor** `ρ_g(L)(y, z) = tr_g((u, v) ↦ L(u, y, z, v))` of a `(0, 4)`-tensor `L`.
-/
@[expose] def curvRicci (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ
    (fun y z ↦ g.metricTrace hnd (LinearMap.mk₂ ℝ (fun u v ↦ L u y z v)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)))
    (fun y₁ y₂ z ↦ by rw [← LinearMap.BilinForm.metricTrace_add]; congr 1; ext; simp)
    (fun c y z ↦ by
      change g.metricTrace hnd _ = c * g.metricTrace hnd _
      rw [← LinearMap.BilinForm.metricTrace_smul]; congr 1; ext; simp)
    (fun y z₁ z₂ ↦ by rw [← LinearMap.BilinForm.metricTrace_add]; congr 1; ext; simp)
    (fun c y z ↦ by
      change g.metricTrace hnd _ = c * g.metricTrace hnd _
      rw [← LinearMap.BilinForm.metricTrace_smul]; congr 1; ext; simp)

private theorem curvRicci_eq_trace_slice (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (y z : V) :
    curvRicci g hnd L y z = g.metricTrace hnd (curvSlice L y z) := rfl

theorem curvRicci_def (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (y z : V) :
    curvRicci g hnd L y z = g.metricTrace hnd (LinearMap.mk₂ ℝ (fun u v ↦ L u y z v)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := rfl

@[simp, grind =] theorem curvRicci_apply (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (y z : V) :
    curvRicci g hnd L y z = g.metricTrace hnd (LinearMap.mk₂ ℝ (fun u v ↦ L u y z v)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := rfl

theorem curvRicci_add (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvRicci g hnd (L₁ + L₂) = curvRicci g hnd L₁ + curvRicci g hnd L₂ := by
  ext y z; have h : curvSlice (L₁ + L₂) y z = curvSlice L₁ y z + curvSlice L₂ y z := by
    ext; simp [curvSlice]
  rw [curvRicci_eq_trace_slice, h, LinearMap.BilinForm.metricTrace_add]; rfl

theorem curvRicci_sub (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvRicci g hnd (L₁ - L₂) = curvRicci g hnd L₁ - curvRicci g hnd L₂ := by
  ext y z; have h : curvSlice (L₁ - L₂) y z = curvSlice L₁ y z - curvSlice L₂ y z := by
    ext; simp [curvSlice]
  rw [curvRicci_eq_trace_slice, h, LinearMap.BilinForm.metricTrace_sub]; rfl

theorem curvRicci_smul (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) (c : ℝ)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvRicci g hnd (c • L) = c • curvRicci g hnd L := by
  ext y z; have h : curvSlice (c • L) y z = c • curvSlice L y z := by ext; simp [curvSlice]
  rw [curvRicci_eq_trace_slice, h, LinearMap.BilinForm.metricTrace_smul]; rfl

theorem curvRicci_neg (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvRicci g hnd (-L) = -curvRicci g hnd L := by
  rw [← neg_one_smul ℝ L, curvRicci_smul, neg_one_smul]

@[simp] theorem curvRicci_zero (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) :
    curvRicci g hnd 0 = 0 := by
  rw [← zero_smul ℝ (0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ), curvRicci_smul, zero_smul]

/-- The **scalar curvature** `τ_g(L) = tr_g(ρ_g(L))` of a `(0, 4)`-tensor `L`. -/
@[expose] def curvScalar (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ℝ := g.metricTrace hnd (curvRicci g hnd L)

theorem curvScalar_def (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalar g hnd L = g.metricTrace hnd (curvRicci g hnd L) := rfl
theorem curvScalar_add (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalar g hnd (L₁ + L₂) = curvScalar g hnd L₁ + curvScalar g hnd L₂ := by
  simp [curvScalar_def, curvRicci_add]
theorem curvScalar_sub (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalar g hnd (L₁ - L₂) = curvScalar g hnd L₁ - curvScalar g hnd L₂ := by
  simp [curvScalar_def, curvRicci_sub]
theorem curvScalar_smul (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) (c : ℝ)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalar g hnd (c • L) = c * curvScalar g hnd L := by simp [curvScalar_def, curvRicci_smul]
theorem curvScalar_neg (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalar g hnd (-L) = -curvScalar g hnd L := by simp [curvScalar_def, curvRicci_neg]
@[simp] theorem curvScalar_zero (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) :
    curvScalar g hnd 0 = 0 := by simp [curvScalar_def]

/-- The **associated scalar curvature** `τ*_{J, g}(L) = tr_g(ρ_g(L)(·, J·))` of a `(0, 4)`-tensor
`L`. -/
@[expose] def curvScalarStar (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ℝ :=
  g.metricTrace hnd ((curvRicci g hnd L).compRight J.toLinearMap)

theorem curvScalarStar_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalarStar J g hnd L =
      g.metricTrace hnd ((curvRicci g hnd L).compRight J.toLinearMap) := rfl
theorem curvScalarStar_add (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalarStar J g hnd (L₁ + L₂) = curvScalarStar J g hnd L₁ + curvScalarStar J g hnd L₂ := by
  simp [curvScalarStar_def, curvRicci_add, compRight_add]
theorem curvScalarStar_sub (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalarStar J g hnd (L₁ - L₂) = curvScalarStar J g hnd L₁ - curvScalarStar J g hnd L₂ := by
  simp [curvScalarStar_def, curvRicci_sub, compRight_sub]
theorem curvScalarStar_smul (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (c : ℝ) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalarStar J g hnd (c • L) = c * curvScalarStar J g hnd L := by
  simp [curvScalarStar_def, curvRicci_smul, compRight_smul]
theorem curvScalarStar_neg (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    curvScalarStar J g hnd (-L) = -curvScalarStar J g hnd L := by
  rw [← neg_one_smul ℝ L, curvScalarStar_smul]; ring
@[simp] theorem curvScalarStar_zero (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) : curvScalarStar J g hnd 0 = 0 := by
  rw [← zero_smul ℝ (0 : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ), curvScalarStar_smul, zero_mul]

/-- The Ricci tensor `ρ_g(L)` of a curvature-like tensor `L` with respect to symmetric
nondegenerate `g` is symmetric. -/
theorem curvRicci_isSymm {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (hnd : g.Nondegenerate)
    {L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hL : IsCurvatureLikeTensor L) :
    (curvRicci g hnd L).IsSymm := by
  refine ⟨fun y z ↦ ?_⟩
  rw [curvRicci_eq_trace_slice, curvRicci_eq_trace_slice,
    ← LinearMap.BilinForm.metricTrace_flip hg hnd (curvSlice L y z)]
  congr 1; ext u v
  simp only [LinearMap.BilinForm.flip_apply, curvSlice, LinearMap.mk₂_apply]
  rw [hL.swap_pairs v y z u, hL.antisymm_left z u v y, hL.antisymm_right u z v y]; ring

/-- The Ricci tensor `ρ_g(L)` of a Kähler curvature-like tensor `L` on a Norden space `(V, J, g)`
is hybrid with respect to `J`. -/
theorem IsKahlerCurvatureLikeTensor.curvRicci_isHybrid_of_isNordenMetric
    {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g)
    {L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hL : IsKahlerCurvatureLikeTensor J L) :
    IsHybridBilin J (curvRicci g hg.nondegenerate L) := by
  intro x y
  have hslice : (curvSlice L x (J y)).comp J.toLinearMap J.toLinearMap = -curvSlice L (J x) y := by
    ext u v; change L (J u) x (J y) (J v) = -L u (J x) y v
    rw [hL.apply_J_J_right (J u) x y v, hL.1.swap_pairs (J u) x y v, hL.apply_J_right y v u x,
      hL.1.swap_pairs y v u (J x)]
  rw [curvRicci_eq_trace_slice, ← neg_neg (g.metricTrace hg.nondegenerate (curvSlice L x (J y))),
    ← hg.metricTrace_comp_J_J, hslice, LinearMap.BilinForm.metricTrace_neg, neg_neg,
    ← curvRicci_eq_trace_slice, (curvRicci_isSymm hg.isSymm hg.nondegenerate hL.1).eq (J x) y]

/-- Scaling both `g` and `L` by `c ≠ 0` leaves the Ricci tensor invariant: `ρ_{c g}(c L) = ρ_g(L)`.
-/
theorem curvRicci_smul_metric (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hnd_c : (c • g).Nondegenerate) : curvRicci (c • g) hnd_c (c • L) = curvRicci g hnd L := by
  ext y z; have h : curvSlice (c • L) y z = c • curvSlice L y z := by ext; simp [curvSlice]
  rw [curvRicci_eq_trace_slice, h,
    LinearMap.BilinForm.metricTrace_smul_metric g hnd hc (hnd' := hnd_c),
    LinearMap.BilinForm.metricTrace_smul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul,
    curvRicci_eq_trace_slice]

/-- Scaling `(g, L) ↦ (c g, c L)` scales `τ` by `c⁻¹`. -/
theorem curvScalar_smul_metric (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hnd_c : (c • g).Nondegenerate) :
    curvScalar (c • g) hnd_c (c • L) = c⁻¹ * curvScalar g hnd L := by
  rw [curvScalar_def, curvRicci_smul_metric g hnd L hc hnd_c,
    LinearMap.BilinForm.metricTrace_smul_metric g hnd hc (hnd' := hnd_c), curvScalar_def]

/-- Scaling `(g, L) ↦ (c g, c L)` scales `τ*` by `c⁻¹`. -/
theorem curvScalarStar_smul_metric (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hnd_c : (c • g).Nondegenerate) :
    curvScalarStar J (c • g) hnd_c (c • L) = c⁻¹ * curvScalarStar J g hnd L := by
  rw [curvScalarStar_def, curvRicci_smul_metric g hnd L hc hnd_c,
    LinearMap.BilinForm.metricTrace_smul_metric g hnd hc (hnd' := hnd_c), curvScalarStar_def]

/-- Ricci trace of `ψ₁(g, S)`: `ρ_g(ψ₁(g, S)) = (dim_ℝ V - 2) S + tr_g(S) g`. -/
theorem curvRicci_psi1 {g : LinearMap.BilinForm ℝ V} (hnd : g.Nondegenerate)
    (S : LinearMap.BilinForm ℝ V) :
    curvRicci g hnd (psi1 g S) = ((Module.finrank ℝ V : ℝ) - 2) • S + g.metricTrace hnd S • g := by
  let b := Module.finBasis ℝ V; ext y z
  rw [curvRicci_apply, LinearMap.BilinForm.metricTrace_eq_sum_dualBasis g hnd _ b]
  simp only [LinearMap.mk₂_apply, psi1_def, LinearMap.BilinForm.kulkarniNomizu_comm g S,
    LinearMap.BilinForm.sum_kulkarniNomizu_dualBasis g hnd S b y z,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Ricci trace of `ψ₂(J, g, S)` on a Norden space when `S` is symmetric and hybrid:
`ρ_g(ψ₂(J, g, S)) = 2 S + tr_g(S(·, J·)) g̃`. -/
theorem curvRicci_psi2_of_isNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) {S : LinearMap.BilinForm ℝ V}
    (hS : S.IsSymm) (hSh : IsHybridBilin J S) :
    curvRicci g hg.nondegenerate (psi2 J g S) =
      (2 : ℝ) • S +
        g.metricTrace hg.nondegenerate (S.compRight J.toLinearMap) •
          J.associatedNordenMetric g := by
  ext y z
  have hdec : curvSlice (psi2 J g S) y z =
      g y (J z) • S.compRight J.toLinearMap -
        (g.toDual hg.nondegenerate (J z)).smulRight (S y ∘ₗ J.toLinearMap) +
        S y (J z) • J.associatedNordenMetric g -
        (S.flip (J z)).smulRight (g.toDual hg.nondegenerate (J y)) := by
    ext u v
    simp only [curvSlice, LinearMap.mk₂_apply, psi2_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.BilinForm.compRight_apply,
      LinearMap.smulRight_apply, AlmostComplexStructure.associatedNordenMetric_apply]
    change g y (J z) * S u (J v) - g u (J z) * S y (J v) + g u (J v) * S y (J z) -
        g y (J v) * S u (J z) =
      g y (J z) * S u (J v) - g (J z) u * S y (J v) + S y (J z) * g u (J v) -
        S u (J z) * g (J y) v
    rw [hg.apply_comm u (J z), hg.apply_J_left y v]; ring
  rw [curvRicci_eq_trace_slice, hdec, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    metricTrace_associatedNordenMetric_g hg, mul_zero,
    LinearMap.BilinForm.metricTrace_smulRight_symm hg.isSymm hg.nondegenerate,
    LinearMap.BilinForm.metricTrace_smulRight]
  simp only [LinearMap.BilinForm.metricSharp_toDual_apply, LinearMap.comp_apply,
    LinearMap.BilinForm.flip_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    AlmostComplexStructure.associatedNordenMetric_apply]
  have h1 : S y (J.toLinearMap (J.toLinearMap z)) = -S y z := by
    have hJJ : J.toLinearMap (J.toLinearMap z) = -z := J.apply_apply z; rw [hJJ, map_neg]
  rw [h1, hSh.apply_J_J hS y z]; ring

/-- Ricci trace of `(ψ₁ - ψ₂)(S)` on a Norden space when `S` is symmetric and hybrid. -/
theorem curvRicci_psi1_sub_psi2_of_isNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) {S : LinearMap.BilinForm ℝ V}
    (hS : S.IsSymm) (hSh : IsHybridBilin J S) :
    curvRicci g hg.nondegenerate (psi1 g S - psi2 J g S) =
      ((Module.finrank ℝ V : ℝ) - 4) • S + g.metricTrace hg.nondegenerate S • g -
        g.metricTrace hg.nondegenerate (S.compRight J.toLinearMap) •
          J.associatedNordenMetric g := by
  rw [curvRicci_sub, curvRicci_psi1 hg.nondegenerate S,
    curvRicci_psi2_of_isNordenMetric hg hS hSh]
  ext; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring

omit [FiniteDimensional ℝ V] in
private theorem finrank_real_eq_two_mul_half (J : AlmostComplexStructure V) :
    (Module.finrank ℝ V : ℝ) = 2 * ((Module.finrank ℝ V / 2 : ℕ) : ℝ) := by
  have heven : 2 * (Module.finrank ℝ V / 2) = Module.finrank ℝ V :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp J.even_finrank_real)
  exact_mod_cast heven.symm

/-- Scalar curvature `τ_g` of `(ψ₁ - ψ₂)(S)`:
`τ_g((ψ₁ - ψ₂)(S)) = 4 (n - 1) tr_g(S)` where `2n = dim_ℝ V`. -/
theorem curvScalar_psi1_sub_psi2_of_isNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) {S : LinearMap.BilinForm ℝ V}
    (hS : S.IsSymm) (hSh : IsHybridBilin J S) :
    curvScalar g hg.nondegenerate (psi1 g S - psi2 J g S) =
      4 * ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) * g.metricTrace hg.nondegenerate S := by
  rw [curvScalar_def, curvRicci_psi1_sub_psi2_of_isNordenMetric hg hS hSh,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    metricTrace_associatedNordenMetric_g hg, finrank_real_eq_two_mul_half J]; ring

/-- Associated scalar curvature `τ*_{J, g}` of `(ψ₁ - ψ₂)(S)`:
`τ*_{J, g}((ψ₁ - ψ₂)(S)) = 4 (n - 1) tr_g(S(·, J·))` where `2n = dim_ℝ V`. -/
theorem curvScalarStar_psi1_sub_psi2_of_isNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) {S : LinearMap.BilinForm ℝ V}
    (hS : S.IsSymm) (hSh : IsHybridBilin J S) :
    curvScalarStar J g hg.nondegenerate (psi1 g S - psi2 J g S) =
      4 * ((Module.finrank ℝ V / 2 : ℕ) - 1 : ℝ) *
        g.metricTrace hg.nondegenerate (S.compRight J.toLinearMap) := by
  have hassoc : (J.associatedNordenMetric g).compRight J.toLinearMap = -g := by
    ext u v
    simp only [LinearMap.BilinForm.compRight_apply,
      AlmostComplexStructure.associatedNordenMetric_apply, LinearMap.neg_apply]
    change g u (J (J v)) = -g u v; rw [J.apply_apply, map_neg]
  have hgJ : g.compRight J.toLinearMap = J.associatedNordenMetric g := by
    ext; simp [AlmostComplexStructure.associatedNordenMetric_apply]
  rw [curvScalarStar_def, curvRicci_psi1_sub_psi2_of_isNordenMetric hg hS hSh,
    compRight_sub, compRight_add, compRight_smul, compRight_smul, compRight_smul, hgJ, hassoc,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_neg,
    LinearMap.BilinForm.metricTrace_self, metricTrace_associatedNordenMetric_g hg,
    finrank_real_eq_two_mul_half J]; ring

/-- The pseudo-Riemannian **Weyl conformal curvature tensor** `W_g(L)` for `m = dim_ℝ V`:
`W_g(L) = L - (1 / (m - 2)) (ψ₁(g, ρ_g(L)) - (τ_g(L) / (m - 1)) π₁(g))`. -/
@[expose] def weylTensor (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  let m : ℝ := Module.finrank ℝ V
  L - (1 / (m - 2)) • (psi1 g (curvRicci g hnd L) - (curvScalar g hnd L / (m - 1)) • pi1 g)

theorem weylTensor_def (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylTensor g hnd L =
      L - (1 / ((Module.finrank ℝ V : ℝ) - 2)) •
        (psi1 g (curvRicci g hnd L) -
          (curvScalar g hnd L / ((Module.finrank ℝ V : ℝ) - 1)) • pi1 g) := rfl
theorem weylTensor_add (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylTensor g hnd (L₁ + L₂) = weylTensor g hnd L₁ + weylTensor g hnd L₂ := by
  ext; simp only [weylTensor_def, curvRicci_add, psi1_add_right, curvScalar_add,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
theorem weylTensor_sub (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylTensor g hnd (L₁ - L₂) = weylTensor g hnd L₁ - weylTensor g hnd L₂ := by
  ext; simp only [weylTensor_def, curvRicci_sub, psi1_sub_right, curvScalar_sub,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
theorem weylTensor_smul (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) (c : ℝ)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    weylTensor g hnd (c • L) = c • weylTensor g hnd L := by
  ext; simp only [weylTensor_def, curvRicci_smul, psi1_smul_right, curvScalar_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
@[simp] theorem weylTensor_zero (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate) :
    weylTensor g hnd 0 = 0 := by ext; simp [weylTensor_def]

/-- The Kähler–Norden **Bochner curvature tensor** `B_{J, g}(L)` for `n = dim_ℝ V / 2`:
`B_{J, g}(L) = L - (1 / (2(n - 2))) (ψ₁ - ψ₂)(ρ_g(L))` plus the scalar part
`(1 / (4(n - 1)(n - 2))) (τ_g(L)(π₁ - π₂) + τ*_{J, g}(L) π₃)`. -/
@[expose] def bochnerTensor (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  let n : ℝ := (Module.finrank ℝ V / 2 : ℕ)
  L - (1 / (2 * (n - 2))) • (psi1 g (curvRicci g hnd L) - psi2 J g (curvRicci g hnd L)) +
    (1 / (4 * (n - 1) * (n - 2))) •
      (curvScalar g hnd L • (pi1 g - pi2 J g) + curvScalarStar J g hnd L • pi3 J g)

theorem bochnerTensor_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    bochnerTensor J g hnd L =
      let n : ℝ := (Module.finrank ℝ V / 2 : ℕ)
      L - (1 / (2 * (n - 2))) • (psi1 g (curvRicci g hnd L) - psi2 J g (curvRicci g hnd L)) +
        (1 / (4 * (n - 1) * (n - 2))) •
          (curvScalar g hnd L • (pi1 g - pi2 J g) + curvScalarStar J g hnd L • pi3 J g) := rfl
theorem bochnerTensor_add (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    bochnerTensor J g hnd (L₁ + L₂) = bochnerTensor J g hnd L₁ + bochnerTensor J g hnd L₂ := by
  ext; simp only [bochnerTensor_def, curvRicci_add, psi1_add_right, psi2_add_right, curvScalar_add,
    curvScalarStar_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring
theorem bochnerTensor_sub (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L₁ L₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    bochnerTensor J g hnd (L₁ - L₂) = bochnerTensor J g hnd L₁ - bochnerTensor J g hnd L₂ := by
  ext; simp only [bochnerTensor_def, curvRicci_sub, psi1_sub_right, psi2_sub_right, curvScalar_sub,
    curvScalarStar_sub, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring
theorem bochnerTensor_smul (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (c : ℝ) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    bochnerTensor J g hnd (c • L) = c • bochnerTensor J g hnd L := by
  ext; simp only [bochnerTensor_def, curvRicci_smul, psi1_smul_right, psi2_smul_right,
    curvScalar_smul, curvScalarStar_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]; ring
@[simp] theorem bochnerTensor_zero (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) : bochnerTensor J g hnd 0 = 0 := by ext; simp [bochnerTensor_def]

/-- Vanishing of the Weyl tensor on `ψ₁(g, S)` for `dim_ℝ V ≥ 3`. -/
theorem weylTensor_psi1_eq_zero {g : LinearMap.BilinForm ℝ V} (hnd : g.Nondegenerate)
    (hdim : 3 ≤ Module.finrank ℝ V) (S : LinearMap.BilinForm ℝ V) :
    weylTensor g hnd (psi1 g S) = 0 := by
  have hm2 : (Module.finrank ℝ V : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hdim
    linarith
  have hm1 : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hdim
    linarith
  have htau : curvScalar g hnd (psi1 g S) =
      2 * ((Module.finrank ℝ V : ℝ) - 1) * g.metricTrace hnd S := by
    rw [curvScalar_def, curvRicci_psi1 hnd S, LinearMap.BilinForm.metricTrace_add,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_self]; ring
  ext
  simp only [weylTensor_def, curvRicci_psi1 hnd S, htau, psi1_add_right, psi1_smul_right,
    pi1_def, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply]
  field_simp [hm2, hm1]; ring

/-- Vanishing of the Bochner tensor on `(ψ₁ - ψ₂)(S)` for `dim_ℝ V ≥ 6` (`n ≥ 3`). -/
theorem bochnerTensor_psi1_sub_psi2_eq_zero_of_isNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) (hdim : 6 ≤ Module.finrank ℝ V)
    {S : LinearMap.BilinForm ℝ V} (hS : S.IsSymm) (hSh : IsHybridBilin J S) :
    bochnerTensor J g hg.nondegenerate (psi1 g S - psi2 J g S) = 0 := by
  have hn3 : 3 ≤ Module.finrank ℝ V / 2 := by omega
  have hn2 : ((Module.finrank ℝ V / 2 : ℕ) : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ ((Module.finrank ℝ V / 2 : ℕ) : ℝ) := by exact_mod_cast hn3
    linarith
  have hn1 : ((Module.finrank ℝ V / 2 : ℕ) : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ ((Module.finrank ℝ V / 2 : ℕ) : ℝ) := by exact_mod_cast hn3
    linarith
  have hpsi_g : psi1 g (J.associatedNordenMetric g) - psi2 J g (J.associatedNordenMetric g) =
      (-2 : ℝ) • pi3 J g := psi1_sub_psi2_associated' J g
  ext x y z u
  simp only [bochnerTensor_def, curvRicci_psi1_sub_psi2_of_isNordenMetric hg hS hSh,
    curvScalar_psi1_sub_psi2_of_isNordenMetric hg hS hSh,
    curvScalarStar_psi1_sub_psi2_of_isNordenMetric hg hS hSh, psi1_sub_right, psi1_add_right,
    psi1_smul_right, psi2_sub_right, psi2_add_right, psi2_smul_right, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
  have hpi3 : psi1 g (J.associatedNordenMetric g) x y z u -
      psi2 J g (J.associatedNordenMetric g) x y z u = (-2 : ℝ) * pi3 J g x y z u := by
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] using
      congrArg (fun (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) ↦ T x y z u) hpsi_g
  have hpi12 : pi1 g x y z u - pi2 J g x y z u =
      (1 / 2 : ℝ) * (psi1 g g x y z u - psi2 J g g x y z u) := by simp [pi1_def, pi2_def]; ring
  rw [hpi12, finrank_real_eq_two_mul_half J, show psi1 g (J.associatedNordenMetric g) x y z u =
    psi2 J g (J.associatedNordenMetric g) x y z u - 2 * pi3 J g x y z u by linarith]
  field_simp [hn2, hn1]; ring

/-- Vanishing of the Bochner tensor on `π₁ - π₂` for `dim_ℝ V ≥ 6`. -/
theorem bochnerTensor_pi1_sub_pi2_eq_zero_of_isNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) (hdim : 6 ≤ Module.finrank ℝ V) :
    bochnerTensor J g hg.nondegenerate (pi1 g - pi2 J g) = 0 := by
  have heq : pi1 g - pi2 J g = (1 / 2 : ℝ) • (psi1 g g - psi2 J g g) := by
    ext; simp [pi1_def, pi2_def]; ring
  rw [heq, bochnerTensor_smul,
    bochnerTensor_psi1_sub_psi2_eq_zero_of_isNordenMetric hg hdim hg.isSymm fun x y ↦ by
      rw [← hg.apply_J_left, hg.apply_comm], smul_zero]

/-- Vanishing of the Bochner tensor on `π₃` for `dim_ℝ V ≥ 6`. -/
theorem bochnerTensor_pi3_eq_zero_of_isNordenMetric {J : AlmostComplexStructure V}
    {g : LinearMap.BilinForm ℝ V} (hg : J.IsNordenMetric g) (hdim : 6 ≤ Module.finrank ℝ V) :
    bochnerTensor J g hg.nondegenerate (pi3 J g) = 0 := by
  have heq : pi3 J g = (-1 / 2 : ℝ) •
      (psi1 g (J.associatedNordenMetric g) - psi2 J g (J.associatedNordenMetric g)) := by
    rw [psi1_sub_psi2_associated' J g, smul_smul]; norm_num
  have hassoc := hg.isNordenMetric_associatedNordenMetric
  rw [heq, bochnerTensor_smul,
    bochnerTensor_psi1_sub_psi2_eq_zero_of_isNordenMetric hg hdim
      hg.isSymm_associatedNordenMetric fun x y ↦ by
        rw [← hassoc.apply_J_left, hassoc.apply_comm], smul_zero]

/-- Conformal rescaling `(g, L) ↦ (c g, c L)` scales the Weyl tensor by `c`. -/
theorem weylTensor_smul_metric (g : LinearMap.BilinForm ℝ V) (hnd : g.Nondegenerate)
    (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hnd_c : (c • g).Nondegenerate) :
    weylTensor (c • g) hnd_c (c • L) = c • weylTensor g hnd L := by
  ext
  simp only [weylTensor_def, curvRicci_smul_metric g hnd L hc hnd_c,
    curvScalar_smul_metric g hnd L hc hnd_c, psi1_smul_left, pi1_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp [hc]

/-- Conformal rescaling `(g, L) ↦ (c g, c L)` scales the Bochner tensor by `c`. -/
theorem bochnerTensor_smul_metric (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V)
    (hnd : g.Nondegenerate) (L : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hnd_c : (c • g).Nondegenerate) :
    bochnerTensor J (c • g) hnd_c (c • L) = c • bochnerTensor J g hnd L := by
  ext
  simp only [bochnerTensor_def, curvRicci_smul_metric g hnd L hc hnd_c,
    curvScalar_smul_metric g hnd L hc hnd_c, curvScalarStar_smul_metric J g hnd L hc hnd_c,
    psi1_smul_left, psi2_smul_left, pi1_smul, pi2_smul, pi3_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp [hc]

end FiniteDim

end Pointwise

section SmoothBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The algebraic Ricci tensor `curvRicci` of `g.riemannTensor cov'` coincides with
`cov'.ricciTensor`. -/
theorem curvRicci_riemannTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov'.ContMDiffCovariantDerivative ∞] (x : M) :
    curvRicci (g x).toBilinForm (g.nondegenerate x) (g.riemannTensor cov' x) =
      cov'.ricciTensor x := by
  let b := Module.finBasis ℝ (TangentSpace I x); ext y z
  rw [curvRicci_apply, LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
    g.ricciTensor_eq_sum_riemannTensor_dualBasis cov' x b y z]; rfl

/-- The algebraic scalar curvature `curvScalar` of `g.riemannTensor cov'` coincides with
`g.scalarCurvature cov'`. -/
theorem curvScalar_riemannTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov'.ContMDiffCovariantDerivative ∞] (x : M) :
    curvScalar (g x).toBilinForm (g.nondegenerate x) (g.riemannTensor cov' x) =
      g.scalarCurvature cov' x := by
  rw [curvScalar_def, curvRicci_riemannTensor, g.scalarCurvature_def]

/-- The algebraic Weyl tensor `Norden.weylTensor` evaluated on `g.riemannTensor cov'` coincides
with `ContMDiffNondegenerateMetric.weylTensor`. -/
theorem weylTensor_riemannTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov'.ContMDiffCovariantDerivative ∞] (x : M) :
    weylTensor (g x).toBilinForm (g.nondegenerate x) (g.riemannTensor cov' x) =
      g.weylTensor cov' x := by
  ext
  simp only [weylTensor_def, g.weylTensor_def, curvRicci_riemannTensor, curvScalar_riemannTensor,
    psi1_def, pi1_def, LinearMap.BilinForm.kulkarniNomizu_comm (g x).toBilinForm,
    g.schoutenTensor_def, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

end SmoothBridge

end Norden

namespace TauCeti.AlmostComplexStructure.IsNordenMetric

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}

theorem isHybridBilin (hg : J.IsNordenMetric g) : Norden.IsHybridBilin J g :=
  fun x y ↦ by rw [← hg.apply_J_left, hg.apply_comm]

theorem isHybridBilin_associatedNordenMetric (hg : J.IsNordenMetric g) :
    Norden.IsHybridBilin J (J.associatedNordenMetric g) :=
  hg.isNordenMetric_associatedNordenMetric.isHybridBilin

end TauCeti.AlmostComplexStructure.IsNordenMetric

namespace Manifold.NordenStructure

/-! ### 2. Kulkarni–Nomizu Operators, Holomorphic and Totally Real 2-Planes -/

section Algebraic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : NordenStructure I M)

/-- The Kulkarni–Nomizu curvature-like operator `ψ₁(T)` of a bilinear form `T` against `g`:
`ψ₁(T)(u, v, w, z) = g(v, w) T(u, z) - g(u, w) T(v, z) + g(u, z) T(v, w) - g(v, z) T(u, w)`. -/
@[expose] def psi1 (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := Norden.psi1 T (S.metric x).toBilinForm

theorem psi1_eq_kulkarniNomizu (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    S.psi1 x T = LinearMap.BilinForm.kulkarniNomizu T (S.metric x).toBilinForm := rfl

@[simp, grind =] theorem psi1_apply (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u v w z : TangentSpace I x) :
    S.psi1 x T u v w z =
      S.metric x v w * T u z - S.metric x u w * T v z +
        S.metric x u z * T v w - S.metric x v z * T u w := by
  rw [psi1_eq_kulkarniNomizu, LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [ContinuousLinearMap.toBilinForm_apply]; ring

theorem psi1_antisymm_first (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u v w z : TangentSpace I x) :
    S.psi1 x T u v w z = -S.psi1 x T v u w z := by simp only [psi1_apply]; ring
theorem psi1_antisymm_last (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u v w z : TangentSpace I x) :
    S.psi1 x T u v w z = -S.psi1 x T u v z w := by simp only [psi1_apply]; ring
theorem psi1_swap_pairs (x : M) {T : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hT : T.IsSymm) (u v w z : TangentSpace I x) : S.psi1 x T u v w z = S.psi1 x T w z u v :=
  hT.kulkarniNomizu_swap_pairs (S.metric.symm x) u v w z
theorem psi1_cyclic_eq_zero (x : M) {T : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hT : T.IsSymm) (u v w z : TangentSpace I x) :
    S.psi1 x T u v w z + S.psi1 x T v w u z + S.psi1 x T w u v z = 0 :=
  hT.kulkarniNomizu_cyclic_eq_zero (S.metric.symm x) u v w z

/-- The second Kulkarni–Nomizu operator `ψ₂(T)` of a bilinear form `T` against `g` and `J`. -/
@[expose] def psi2 (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  Norden.psi2 (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm T

@[simp, grind =] theorem psi2_apply (x : M) (T : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u v w z : TangentSpace I x) :
    S.psi2 x T u v w z =
      S.metric x v (S.J x w) * T u (S.J x z) - S.metric x u (S.J x w) * T v (S.J x z) +
        S.metric x u (S.J x z) * T v (S.J x w) - S.metric x v (S.J x z) * T u (S.J x w) := by
  simp only [psi2, Norden.psi2_apply, ContinuousLinearMap.toBilinForm_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, J_apply]

/-- The canonical constant-curvature tensor `π₁ = (1 / 2) • ψ₁(g)` on `T_x M`:
`π₁(u, v, w, z) = g(v, w) g(u, z) - g(u, w) g(v, z)`. -/
@[expose] def pi1 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := Norden.pi1 (S.metric x).toBilinForm

theorem pi1_def (x : M) :
    S.pi1 x = LinearMap.BilinForm.kulkarniNomizu
      ((1 / 2 : ℝ) • (S.metric x).toBilinForm) (S.metric x).toBilinForm := by
  ext; simp [pi1, Norden.pi1_apply, LinearMap.BilinForm.kulkarniNomizu_apply]; ring

@[simp, grind =] theorem pi1_apply (x : M) (u v w z : TangentSpace I x) :
    S.pi1 x u v w z = S.metric x v w * S.metric x u z - S.metric x u w * S.metric x v z := by
  simp only [pi1, Norden.pi1_apply, ContinuousLinearMap.toBilinForm_apply]

theorem pi1_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    S.pi1 x u v w z = -S.pi1 x v u w z := by simp only [pi1_apply]; ring
theorem pi1_antisymm_last (x : M) (u v w z : TangentSpace I x) :
    S.pi1 x u v w z = -S.pi1 x u v z w := by simp only [pi1_apply]; ring
theorem pi1_swap_pairs (x : M) (u v w z : TangentSpace I x) :
    S.pi1 x u v w z = S.pi1 x w z u v := by simp only [pi1_apply, S.metric.apply_comm x]; ring
theorem pi1_cyclic_eq_zero (x : M) (u v w z : TangentSpace I x) :
    S.pi1 x u v w z + S.pi1 x v w u z + S.pi1 x w u v z = 0 := by
  simp only [pi1_apply, S.metric.apply_comm x]; ring
theorem pi1_self_left (x : M) (u w z : TangentSpace I x) : S.pi1 x u u w z = 0 := by
  simp only [pi1_apply]; ring
theorem pi1_self_right (x : M) (u v w : TangentSpace I x) : S.pi1 x u v w w = 0 := by
  simp only [pi1_apply]; ring
theorem pi1_apply_swap_mid (x : M) (u v : TangentSpace I x) :
    S.pi1 x u v v u = S.metric.planeDisc x u v := by
  rw [pi1_apply, ContMDiffNondegenerateMetric.planeDisc_def, S.metric.apply_comm x v u]; ring

/-- Gram discriminant of a holomorphic pair `(u, J_x u)`:
`π₁(u, J u, J u, u) = -(g(u, u)² + g(u, J u)²)`. -/
theorem pi1_self_J (x : M) (u : TangentSpace I x) :
    S.pi1 x u (S.J x u) (S.J x u) u = -(S.metric x u u ^ 2 + S.metric x u (S.J x u) ^ 2) := by
  rw [pi1_apply, S.metric_J_J, S.metric.apply_comm x (S.J x u) u]; ring

theorem isNonDegeneratePlane_self_J_iff (x : M) (u : TangentSpace I x) :
    S.metric.IsNonDegeneratePlane x u (S.J x u) ↔
      S.metric x u u ^ 2 + S.metric x u (S.J x u) ^ 2 ≠ 0 := by
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff, ← S.pi1_apply_swap_mid,
    S.pi1_self_J, neg_ne_zero]

/-- The twin constant-curvature tensor `π₂`:
`π₂(u, v, w, z) = g(v, J w) g(u, J z) - g(u, J w) g(v, J z)`. -/
@[expose] def pi2 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  Norden.pi2 (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm

theorem pi2_def (x : M) :
    S.pi2 x =
      LinearMap.BilinForm.kulkarniNomizu
        ((1 / 2 : ℝ) • (S.metric x).toBilinForm.compRight (S.J x).toLinearMap)
        ((S.metric x).toBilinForm.compRight (S.J x).toLinearMap) := by
  ext; simp [pi2, Norden.pi2_apply, LinearMap.BilinForm.kulkarniNomizu_apply, J_apply]; ring

@[simp, grind =] theorem pi2_apply (x : M) (u v w z : TangentSpace I x) :
    S.pi2 x u v w z =
      S.metric x v (S.J x w) * S.metric x u (S.J x z) -
        S.metric x u (S.J x w) * S.metric x v (S.J x z) := by
  simp only [pi2, Norden.pi2_apply, ContinuousLinearMap.toBilinForm_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, J_apply]

theorem pi2_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    S.pi2 x u v w z = -S.pi2 x v u w z := by simp only [pi2_apply]; ring
theorem pi2_antisymm_last (x : M) (u v w z : TangentSpace I x) :
    S.pi2 x u v w z = -S.pi2 x u v z w := by simp only [pi2_apply]; ring
theorem pi2_swap_pairs (x : M) (u v w z : TangentSpace I x) :
    S.pi2 x u v w z = S.pi2 x w z u v := by
  simp only [pi2_apply]
  rw [S.metric.apply_comm x v (S.J x w), S.metric_J_apply x w v,
    S.metric.apply_comm x u (S.J x z), S.metric_J_apply x z u,
    S.metric.apply_comm x u (S.J x w), S.metric_J_apply x w u,
    S.metric.apply_comm x v (S.J x z), S.metric_J_apply x z v]; ring
theorem pi2_cyclic_eq_zero (x : M) (u v w z : TangentSpace I x) :
    S.pi2 x u v w z + S.pi2 x v w u z + S.pi2 x w u v z = 0 := by
  simp only [pi2_apply]
  rw [S.metric.apply_comm x w (S.J x u), S.metric_J_apply x u w,
    S.metric.apply_comm x v (S.J x u), S.metric_J_apply x u v,
    S.metric.apply_comm x w (S.J x v), S.metric_J_apply x v w]; ring
theorem pi2_self_left (x : M) (u w z : TangentSpace I x) : S.pi2 x u u w z = 0 := by
  simp only [pi2_apply]; ring
theorem pi2_self_right (x : M) (u v w : TangentSpace I x) : S.pi2 x u v w w = 0 := by
  simp only [pi2_apply]; ring
theorem pi2_self_J (x : M) (u : TangentSpace I x) :
    S.pi2 x u (S.J x u) (S.J x u) u = S.pi1 x u (S.J x u) (S.J x u) u := by
  rw [pi2_apply, S.pi1_self_J, S.J_apply_J, S.metric_J_J]
  have h1 : S.metric x (S.J x u) (-u) = -S.metric x u (S.J x u) := by
    rw [map_neg, S.metric.apply_comm x (S.J x u) u]
  have h2 : S.metric x u (-u) = -S.metric x u u := map_neg (S.metric x u) u
  rw [h1, h2]; ring

/-- The third basic Kähler–Norden curvature tensor `π₃ = ψ₂(g, g̃)` on `T_x M`. -/
@[expose] def pi3 (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  Norden.pi3 (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm

theorem pi3_eq_neg_psi1 (x : M) : S.pi3 x = -S.psi1 x (S.associatedMetric x).toBilinForm := by
  rw [pi3, Norden.pi3_eq_neg_psi1_associated, S.associatedMetric_toBilinForm, psi1,
    Norden.psi1_def, Norden.psi1_def, LinearMap.BilinForm.kulkarniNomizu_comm]

/-- A `2`-plane `p ≤ T_x M` is **holomorphic** if `dim p = 2` and `p` is `J_x`-invariant. -/
@[expose] def IsHolomorphicPlane (x : M) (p : Submodule ℝ (TangentSpace I x)) : Prop :=
  Module.finrank ℝ p = 2 ∧ ∀ v ∈ p, S.J x v ∈ p

theorem isHolomorphicPlane_def (x : M) (p : Submodule ℝ (TangentSpace I x)) :
    S.IsHolomorphicPlane x p ↔ Module.finrank ℝ p = 2 ∧ ∀ v ∈ p, S.J x v ∈ p := Iff.rfl
@[simp, grind =] theorem isHolomorphicPlane_iff (x : M) (p : Submodule ℝ (TangentSpace I x)) :
    S.IsHolomorphicPlane x p ↔ Module.finrank ℝ p = 2 ∧ ∀ v ∈ p, S.J x v ∈ p := Iff.rfl

/-- For any nonzero tangent vector `u`, `span{u, J_x u}` is a holomorphic `2`-plane. -/
theorem isHolomorphicPlane_span_self_J (x : M) {u : TangentSpace I x} (hu : u ≠ 0) :
    S.IsHolomorphicPlane x (Submodule.span ℝ {u, S.J x u}) := by
  have hli : LinearIndependent ℝ ![u, S.J x u] := by
    simpa only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      J_apply] using (S.toAlmostComplex.almostComplexStructureAt x).linearIndependent_pair hu
  have hdim : Module.finrank ℝ (Submodule.span ℝ {u, S.J x u}) = 2 := by
    have hset : Set.range ![u, S.J x u] = ({u, S.J x u} : Set (TangentSpace I x)) := by
      ext y; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, J_def]; tauto
    rw [← hset, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hdim, fun v hv ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hv
  have hJu : S.J x (a • u + b • S.J x u) = (-b) • u + a • S.J x u := by
    rw [map_add, map_smul, map_smul, S.J_apply_J, smul_neg, neg_smul, add_comm]
  rw [hJu]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u rfl)))

/-- If `(u, J_x u)` spans a non-degenerate plane, then `span{u, J_x u}` is a holomorphic
`2`-plane. -/
theorem isNonDegenerateHolomorphic_self_J (x : M) {u : TangentSpace I x}
    (hnd : S.metric.IsNonDegeneratePlane x u (S.J x u)) :
    S.IsHolomorphicPlane x (Submodule.span ℝ {u, S.J x u}) :=
  S.isHolomorphicPlane_span_self_J x (by rintro rfl; simp at hnd)

/-- A tangent pair `(u, v)` is **totally real** if `J_x(span{u, v}) ⊥_{g_x} span{u, v}`,
equivalently `g(u, J u) = 0`, `g(u, J v) = 0`, and `g(v, J v) = 0`. -/
@[expose] def IsTotallyRealPair (x : M) (u v : TangentSpace I x) : Prop :=
  S.metric x u (S.J x u) = 0 ∧ S.metric x u (S.J x v) = 0 ∧ S.metric x v (S.J x v) = 0

theorem isTotallyRealPair_def (x : M) (u v : TangentSpace I x) :
    S.IsTotallyRealPair x u v ↔
      S.metric x u (S.J x u) = 0 ∧ S.metric x u (S.J x v) = 0 ∧ S.metric x v (S.J x v) = 0 :=
  Iff.rfl
@[simp, grind =] theorem isTotallyRealPair_iff (x : M) (u v : TangentSpace I x) :
    S.IsTotallyRealPair x u v ↔
      S.metric x u (S.J x u) = 0 ∧ S.metric x u (S.J x v) = 0 ∧ S.metric x v (S.J x v) = 0 :=
  Iff.rfl

theorem isTotallyRealPair_comm (x : M) (u v : TangentSpace I x) :
    S.IsTotallyRealPair x u v ↔ S.IsTotallyRealPair x v u := by
  have hsym : S.metric x v (S.J x u) = S.metric x u (S.J x v) := by
    rw [S.metric.apply_comm x v (S.J x u), S.metric_J_apply]
  simp only [isTotallyRealPair_iff, hsym]; tauto

theorem isTotallyRealPair_iff_forall_mem_span (x : M) (u v : TangentSpace I x) :
    S.IsTotallyRealPair x u v ↔
      ∀ a ∈ Submodule.span ℝ {u, v}, ∀ b ∈ Submodule.span ℝ {u, v},
        S.metric x a (S.J x b) = 0 := by
  constructor
  · rintro ⟨huu, huv, hvv⟩ a ha b hb
    obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.1 ha
    obtain ⟨d₁, d₂, rfl⟩ := Submodule.mem_span_pair.1 hb
    have hvu : S.metric x v (S.J x u) = 0 := by
      rw [S.metric.apply_comm x v (S.J x u), S.metric_J_apply]; exact huv
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, huu, huv, hvu, hvv]; ring
  · intro h
    have hu : u ∈ Submodule.span ℝ ({u, v} : Set (TangentSpace I x)) :=
      Submodule.subset_span (Set.mem_insert u _)
    have hv : v ∈ Submodule.span ℝ ({u, v} : Set (TangentSpace I x)) :=
      Submodule.subset_span (Set.mem_insert_of_mem u rfl)
    exact ⟨h u hu u hu, h u hu v hv, h v hv v hv⟩

theorem pi2_eq_zero_of_isTotallyRealPair (x : M) {u v : TangentSpace I x}
    (h : S.IsTotallyRealPair x u v) : S.pi2 x u v v u = 0 := by
  rcases h with ⟨huu, huv, hvv⟩
  have hvu : S.metric x v (S.J x u) = 0 := by
    rw [S.metric.apply_comm x v (S.J x u), S.metric_J_apply]; exact huv
  rw [pi2_apply, hvv, huu, huv, hvu]; ring

/-- The 12-term Djelepov–Gribachev linear operator `ℒ(T)` acting on any quadrilinear form `T` on
`T_x M`. -/
@[expose] def djelepovLHS (x : M)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (u v w z : TangentSpace I x) : ℝ :=
  3 * (T u v w z + T u v (S.J x w) (S.J x z) +
      T (S.J x u) (S.J x v) w z + T (S.J x u) (S.J x v) (S.J x w) (S.J x z)) -
    T (S.J x v) (S.J x w) u z + T (S.J x u) (S.J x w) v z -
    T v w (S.J x u) (S.J x z) + T u w (S.J x v) (S.J x z) -
    T (S.J x u) w v (S.J x z) + T (S.J x v) w u (S.J x z) -
    T u (S.J x w) (S.J x v) z + T v (S.J x w) (S.J x u) z

theorem djelepovLHS_def (x : M)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (u v w z : TangentSpace I x) :
    S.djelepovLHS x T u v w z =
      3 * (T u v w z + T u v (S.J x w) (S.J x z) +
          T (S.J x u) (S.J x v) w z + T (S.J x u) (S.J x v) (S.J x w) (S.J x z)) -
        T (S.J x v) (S.J x w) u z + T (S.J x u) (S.J x w) v z -
        T v w (S.J x u) (S.J x z) + T u w (S.J x v) (S.J x z) -
        T (S.J x u) w v (S.J x z) + T (S.J x v) w u (S.J x z) -
        T u (S.J x w) (S.J x v) z + T v (S.J x w) (S.J x u) z := rfl

theorem djelepovLHS_sub (x : M)
    (T₁ T₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (u v w z : TangentSpace I x) :
    S.djelepovLHS x (T₁ - T₂) u v w z =
      S.djelepovLHS x T₁ u v w z - S.djelepovLHS x T₂ u v w z := by
  simp only [djelepovLHS_def, LinearMap.sub_apply]; ring

theorem djelepovLHS_smul (x : M) (c : ℝ)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ)
    (u v w z : TangentSpace I x) :
    S.djelepovLHS x (c • T) u v w z = c * S.djelepovLHS x T u v w z := by
  simp only [djelepovLHS_def, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Exact identity `ℒ(π₁) = 8 * (π₁ + π₂)`. -/
theorem djelepovLHS_pi1 (x : M) (u v w z : TangentSpace I x) :
    S.djelepovLHS x (S.pi1 x) u v w z = 8 * (S.pi1 x u v w z + S.pi2 x u v w z) := by
  simp only [djelepovLHS_def, pi1_apply, pi2_apply]
  have h1 (a b : TangentSpace I x) : S.metric x (S.J x a) (S.J x b) = -S.metric x a b :=
    S.metric_J_J x a b
  have h2 (a b : TangentSpace I x) : S.metric x (S.J x a) b = S.metric x a (S.J x b) :=
    S.metric_J_apply x a b
  have h3 (a b : TangentSpace I x) : S.metric x b (S.J x a) = S.metric x a (S.J x b) := by
    rw [S.metric.apply_comm x b (S.J x a), S.metric_J_apply]
  have hs (a b : TangentSpace I x) : S.metric x a b = S.metric x b a := S.metric.apply_comm x a b
  simp_rw [h1, h2]
  rw [hs w v, hs w u, h3 u w, h3 w u, h3 u v, h3 v u, h3 z w, h3 v w, h3 z v, h3 w v]; ring

end Algebraic

/-! ### 3. Lowered Curvature, Ricci, Scalar Curvatures, Weyl and Bochner Tensors -/

section Curvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (S : NordenStructure I M)

/-- The metric-lowered `(0, 4)`-curvature tensor `R(u, v, w, z) = g(R(u, v)w, z)` of `S`,
defined directly via `ContMDiffNondegenerateMetric.riemannTensor`. -/
@[expose] def curv (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := S.metric.riemannTensor S.cov x

theorem curv_eq_riemannTensor (x : M) : S.curv x = S.metric.riemannTensor S.cov x := rfl
theorem curv_def (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z = S.metric x (S.cov.curvatureTensor x u v w) z := by
  rw [curv_eq_riemannTensor, ContMDiffNondegenerateMetric.riemannTensor_apply]
@[simp, grind =] theorem curv_apply (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z = S.metric x (S.cov.curvatureTensor x u v w) z := S.curv_def x u v w z
theorem curv_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z = -S.curv x v u w z := S.metric.riemannTensor_antisymm_first S.cov x u v w z
theorem curv_antisymm_last (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z = -S.curv x u v z w := by
  simpa only [curv_apply, S.metric.apply_comm x] using
    S.isLeviCivitaConnection.apply_curvatureTensor_eq_neg x u v w z
theorem curv_swap_pairs (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z = S.curv x w z u v := by
  simpa only [curv_apply] using S.isLeviCivitaConnection.apply_curvatureTensor_swap_pairs x u v w z
theorem curv_cyclic_eq_zero (x : M) (u v w z : TangentSpace I x) :
    S.curv x u v w z + S.curv x v w u z + S.curv x w u v z = 0 :=
  S.metric.riemannTensor_cyclic_eq_zero S.cov S.isLeviCivitaConnection.torsion x u v w z
theorem isCurvatureLikeTensor_curv (x : M) : Norden.IsCurvatureLikeTensor (S.curv x) :=
  ⟨S.curv_antisymm_first x, S.curv_antisymm_last x, S.curv_cyclic_eq_zero x⟩
theorem curv_self_left (x : M) (u w z : TangentSpace I x) : S.curv x u u w z = 0 := by
  simp only [curv_apply, S.cov.curvatureTensor_self, LinearMap.zero_apply, map_zero, zero_apply]
theorem curv_self_right (x : M) (u v w : TangentSpace I x) : S.curv x u v w w = 0 := by
  linarith [S.curv_antisymm_last x u v w w]

/-- The **Ricci tensor** `ρ(v, w) = tr_g((u, z) ↦ R(u, v, w, z))` of `S`. -/
@[expose] def ricci (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) := S.cov.ricciTensor x

theorem ricci_def (x : M) : S.ricci x = S.cov.ricciTensor x := rfl
theorem ricci_eq_curvRicci (x : M) :
    S.ricci x = Norden.curvRicci (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curv x) :=
  (Norden.curvRicci_riemannTensor S.metric S.cov x).symm
theorem ricci_eq_metricTrace (x : M) (u v : TangentSpace I x) :
    S.ricci x u v =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        ((S.metric x).toBilinForm.compLeft (((S.cov.curvatureTensor x).flip u).flip v)) :=
  S.metric.ricciTensor_eq_metricTrace S.cov x u v
theorem ricci_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    S.ricci x u v =
      ∑ i, S.curv x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        u v (b i) := by
  rw [ricci_eq_metricTrace,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (S.metric.nondegenerate x) _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [LinearMap.BilinForm.compLeft_apply, LinearMap.flip_apply,
    ContinuousLinearMap.toBilinForm_apply, curv_apply]
theorem ricci_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0)
    (u v : TangentSpace I x) :
    S.ricci x u v = ∑ i, ε i * S.curv x (b i) u v (b i) := by
  rw [ricci_def]
  simpa only [curv_apply] using
    S.metric.ricciTensor_eq_sum_pseudoOrthonormal S.cov x b ε hε hb u v
theorem ricci_comm (x : M) (u v : TangentSpace I x) : S.ricci x u v = S.ricci x v u :=
  S.isLeviCivitaConnection.ricciTensor_comm x u v
theorem ricci_isSymm (x : M) : (S.ricci x).IsSymm := ⟨S.ricci_comm x⟩

/-- The **scalar curvature** `τ = tr_g(ρ)` of `S`. -/
@[expose] def scalarCurv (x : M) : ℝ := S.metric.scalarCurvature S.cov x

theorem scalarCurv_def (x : M) : S.scalarCurv x = S.metric.scalarCurvature S.cov x := rfl
theorem scalarCurv_eq_curvScalar (x : M) :
    S.scalarCurv x =
      Norden.curvScalar (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curv x) :=
  (Norden.curvScalar_riemannTensor S.metric S.cov x).symm
theorem scalarCurv_eq_metricTrace (x : M) :
    S.scalarCurv x =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.ricci x) := by
  rw [scalarCurv_def, ricci_def, ContMDiffNondegenerateMetric.scalarCurvature_def]
theorem scalarCurv_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    S.scalarCurv x =
      ∑ i, S.ricci x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (b i) := by
  rw [scalarCurv_eq_metricTrace]
  exact LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
    (S.metric.nondegenerate x) (S.ricci x) b
theorem scalarCurv_eq_double_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    S.scalarCurv x =
      ∑ i, ∑ j, S.curv x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b j) (b j) (b i) := by
  rw [S.scalarCurv_eq_sum_dualBasis x b]; simp_rw [S.ricci_eq_sum_dualBasis x b]
  exact Finset.sum_comm
theorem scalarCurv_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) :
    S.scalarCurv x = ∑ i, ε i * S.ricci x (b i) (b i) :=
  S.metric.scalarCurvature_eq_sum_pseudoOrthonormal S.cov x b ε hε hb

/-- The **associated scalar curvature** `τ* = tr_g(ρ(·, J ·)) = g^{ij} ρ(eᵢ, J eⱼ)` of `S`. -/
@[expose] def associatedScalarCurv (x : M) : ℝ :=
  (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (LinearMap.BilinForm.compRight (S.cov.ricciTensor x) (S.J x).toLinearMap)

theorem associatedScalarCurv_def (x : M) :
    S.associatedScalarCurv x =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        (LinearMap.BilinForm.compRight (S.ricci x) (S.J x).toLinearMap) := rfl
theorem associatedScalarCurv_eq_curvScalarStar (x : M) :
    S.associatedScalarCurv x =
      Norden.curvScalarStar (S.toAlmostComplex.almostComplexStructureAt x)
        (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curv x) := by
  rw [associatedScalarCurv_def, Norden.curvScalarStar_def, ricci_eq_curvRicci]
  congr 1; ext; simp [J_apply]
theorem associatedScalarCurv_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    S.associatedScalarCurv x =
      ∑ i, S.ricci x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        (S.J x (b i)) := by
  rw [associatedScalarCurv_def]
  exact LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
    (S.metric.nondegenerate x) _ b
theorem associatedScalarCurv_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) :
    S.associatedScalarCurv x = ∑ i, ε i * S.ricci x (b i) (S.J x (b i)) := by
  rw [associatedScalarCurv_def]
  exact LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal (S.metric x).toBilinForm
    (S.metric.nondegenerate x) _ b ε hε
    (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)

private def secondAssociatedPair (x : M) (u v : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.BilinForm.compRight
    ((S.curv x u).compr₂ (LinearMap.applyₗ (S.J x v))) (S.J x).toLinearMap

private def secondAssociatedBilin (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (S.secondAssociatedPair x u v))
    (fun u₁ u₂ v ↦ by
      rw [show S.secondAssociatedPair x (u₁ + u₂) v =
        S.secondAssociatedPair x u₁ v + S.secondAssociatedPair x u₂ v from by
          ext; simp [secondAssociatedPair], LinearMap.BilinForm.metricTrace_add])
    (fun c u v ↦ by
      rw [show S.secondAssociatedPair x (c • u) v = c • S.secondAssociatedPair x u v from by
          ext; simp [secondAssociatedPair], LinearMap.BilinForm.metricTrace_smul]; rfl)
    (fun u v₁ v₂ ↦ by
      rw [show S.secondAssociatedPair x u (v₁ + v₂) =
        S.secondAssociatedPair x u v₁ + S.secondAssociatedPair x u v₂ from by
          ext; simp [secondAssociatedPair], LinearMap.BilinForm.metricTrace_add])
    (fun c u v ↦ by
      rw [show S.secondAssociatedPair x u (c • v) = c • S.secondAssociatedPair x u v from by
          ext; simp [secondAssociatedPair], LinearMap.BilinForm.metricTrace_smul]; rfl)

/-- The **second associated scalar curvature**
`τ** = g^{il} g^{jk} R(eᵢ, eⱼ, J eₖ, J eₗ)`, defined basis-freely by iterated metric trace. -/
def secondAssociatedScalarCurv (x : M) : ℝ :=
  (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) (S.secondAssociatedBilin x)

theorem secondAssociatedScalarCurv_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) :
    S.secondAssociatedScalarCurv x =
      ∑ i, ∑ j, S.curv x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b j)
        (S.J x (b j)) (S.J x (b i)) := by
  rw [secondAssociatedScalarCurv, LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ _ _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (S.secondAssociatedPair x _ _) = _
  rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ _ _ b]; rfl

theorem secondAssociatedScalarCurv_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) :
    S.secondAssociatedScalarCurv x =
      ∑ i, ∑ j, ε i * ε j * S.curv x (b i) (b j) (S.J x (b j)) (S.J x (b i)) := by
  have hm : ∀ i j, (S.metric x).toBilinForm (b i) (b j) = if i = j then ε i else 0 :=
    fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j
  rw [secondAssociatedScalarCurv,
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ _ _ b ε hε hm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ε i * (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (S.secondAssociatedPair x (b i) (b i)) = _
  rw [LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ _ _ b ε hε hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ε i * (ε j * S.curv x (b i) (b j) (S.J x (b j)) (S.J x (b i))) = _; ring

/-- The **indefinite Weyl conformal curvature tensor** `W(R)` in real dimension `d = 2 * halfDim`,
defined directly via `ContMDiffNondegenerateMetric.weylTensor`. -/
@[expose] def weylTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ := S.metric.weylTensor S.cov x

theorem weylTensor_eq_metric_weylTensor (x : M) :
    S.weylTensor x = S.metric.weylTensor S.cov x := rfl
theorem weylTensor_eq_norden_weylTensor (x : M) :
    S.weylTensor x =
      Norden.weylTensor (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curv x) :=
  (Norden.weylTensor_riemannTensor S.metric S.cov x).symm

theorem weylTensor_apply (x : M) (u v w z : TangentSpace I x) :
    S.weylTensor x u v w z =
      S.curv x u v w z -
        (1 / (2 * (S.halfDim : ℝ) - 2)) *
          (S.psi1 x (S.ricci x) u v w z -
            (S.scalarCurv x / (2 * (S.halfDim : ℝ) - 1)) * S.pi1 x u v w z) := by
  have : Nonempty M := ⟨x⟩
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) := by
    rw [show Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim from S.finrank_eq_two_mul_halfDim]
    push_cast; rfl
  simp only [S.weylTensor_eq_norden_weylTensor x, Norden.weylTensor_def, hdim,
    ← S.ricci_eq_curvRicci x, ← S.scalarCurv_eq_curvScalar x, S.psi1_eq_kulkarniNomizu,
    Norden.psi1_def, LinearMap.BilinForm.kulkarniNomizu_comm (S.metric x).toBilinForm,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; rfl

theorem weylTensor_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    S.weylTensor x u v w z = -S.weylTensor x v u w z :=
  S.metric.weylTensor_antisymm_first S.cov x u v w z
theorem weylTensor_antisymm_last (x : M) (u v w z : TangentSpace I x) :
    S.weylTensor x u v w z = -S.weylTensor x u v z w := by
  rw [weylTensor_apply, weylTensor_apply, S.curv_antisymm_last x u v w z,
    S.psi1_antisymm_last x (S.ricci x) u v w z, S.pi1_antisymm_last x u v w z]; ring
theorem weylTensor_swap_pairs (x : M) (u v w z : TangentSpace I x) :
    S.weylTensor x u v w z = S.weylTensor x w z u v := by
  rw [weylTensor_apply, weylTensor_apply, S.curv_swap_pairs x u v w z,
    S.psi1_swap_pairs x (S.ricci_isSymm x) u v w z, S.pi1_swap_pairs x u v w z]
theorem weylTensor_cyclic_eq_zero (x : M) (u v w z : TangentSpace I x) :
    S.weylTensor x u v w z + S.weylTensor x v w u z + S.weylTensor x w u v z = 0 := by
  have hR := S.curv_cyclic_eq_zero x u v w z
  have hP := S.psi1_cyclic_eq_zero x (S.ricci_isSymm x) u v w z
  have h1 := S.pi1_cyclic_eq_zero x u v w z
  simp only [weylTensor_apply]
  linear_combination hR - (1 / (2 * (S.halfDim : ℝ) - 2)) * hP +
    (1 / (2 * (S.halfDim : ℝ) - 2)) * (S.scalarCurv x / (2 * (S.halfDim : ℝ) - 1)) * h1

/-- In dimension `2 n ≥ 4` (i.e. `1 < halfDim`), contracting the first and fourth slots of
`weylTensor` against any dual basis vanishes identically. -/
theorem sum_dualBasis_weylTensor_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (hn : 1 < S.halfDim) (b : Module.Basis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    ∑ i, S.weylTensor x
      ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) v w (b i) = 0 := by
  have : Nonempty M := ⟨x⟩
  have hne : Module.finrank ℝ (TangentSpace I x) ≠ 2 := by
    rw [show Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim from S.finrank_eq_two_mul_halfDim]
    omega
  exact S.metric.sum_weylTensor_dualBasis_eq_zero S.cov x hne b v w

/-- Basis-free trace-freeness of `weylTensor` in dimension `2 n ≥ 4` (`1 < halfDim`). -/
theorem metricTrace_weylTensor_eq_zero (x : M) (hn : 1 < S.halfDim) (v w : TangentSpace I x) :
    (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      ((LinearMap.applyₗ w).comp ((S.weylTensor x).flip v)) = 0 := by
  have : Nonempty M := ⟨x⟩
  have hne : Module.finrank ℝ (TangentSpace I x) ≠ 2 := by
    rw [show Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim from S.finrank_eq_two_mul_halfDim]
    omega
  exact S.metric.metricTrace_weylTensor_eq_zero S.cov x hne v w

/-- The Kähler–Norden **Bochner curvature tensor** `B(R)` of `S` at `x : M`. -/
@[expose] def bochnerTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  Norden.bochnerTensor (S.toAlmostComplex.almostComplexStructureAt x)
    (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curv x)

theorem bochnerTensor_def (x : M) :
    S.bochnerTensor x =
      Norden.bochnerTensor (S.toAlmostComplex.almostComplexStructureAt x)
        (S.metric x).toBilinForm (S.metric.nondegenerate x) (S.curv x) := rfl

end Curvature

end Manifold.NordenStructure

end
