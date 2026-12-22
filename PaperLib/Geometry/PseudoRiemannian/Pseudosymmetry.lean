module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.Riemannian.Pseudosymmetry

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Indefinite `(0, 4)` Pseudosymmetry, Concircular and Conharmonic Curvature, and Roter Spaces

Algebraic and pseudo-Riemannian theory of endomorphism derivations and Tachibana tensors on
`(0, 4)` tensors, Mantica–Molinari tensor compatibility, Yano's concircular curvature, Ishii's
conharmonic curvature, lowered `(0, 4)` projective curvature, Deszcz pseudosymmetry inheritance,
iterated Ricci powers, generalized Einstein conditions (`Ein(2)`, `m`-quasi-Einstein, Chaki and
orthogonal generalized quasi-Einstein), and Roter / generalized Roter spaces, over smooth
nondegenerate metrics of arbitrary signature without `[RiemannianBundle]`.

## Main declarations

- `LinearMap.endoDeriv04`, `LinearMap.endoDeriv04_kulkarniNomizu`,
  `LinearMap.endoDeriv04_eq_of_skew`: derivation action on `(0, 4)` tensors, Kulkarni–Nomizu
  Leibniz rule, and lowering compatibility with `endoDeriv13`.
- `LinearMap.BilinForm.tachibana04`, `tachibana04_kulkarniNomizu_self`, `IsPseudosymmetric04`,
  `isPseudosymmetric04_iff_isPseudosymmetric13`, `IsCompatibleEndo04`,
  `IsFirstPairCompatibleEndo04`, `isCompatibleEndo04_iff_isFirstPairCompatibleEndo04`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.concircularEndo`, `concircularTensor`,
  `conharmonicTensor`, `conharmonicEndo`, `projectiveTensor`, and `(0, 4)` pseudosymmetry
  inheritance (`isPseudosymmetric04_weylTensor`, `isPseudosymmetric04_concircularTensor`,
  `isPseudosymmetric04_conharmonicTensor`, `isPseudosymmetric04_projectiveTensor`).
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.ricciPower`, `IsEin2`, `IsRoterType`,
  `IsGeneralizedRoterType`, `IsMQuasiEinstein`, `IsQuasiEinstein`,
  `IsChakiGeneralizedQuasiEinstein`, `IsOrthogonalGeneralizedQuasiEinstein`,
  `IsCompatibleBilin04`, `IsFirstPairCompatibleBilin04`, and 3D Minkowski witnesses.

## References

* Absos Ali Shaikh, Faizuddin Ahmed, Biswa Ranjan Datta, *Geometrical Properties of a Point-like
  Global Monopole Spacetime*, arXiv:2301.04897 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold
open LinearMap (BilinForm)
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Endomorphism Derivation Action on `(0, 4)` Tensors -/

namespace LinearMap
section EndoDeriv04
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- Derivation action of `A : V →ₗ[R] V` on a `(0, 4)` tensor `Z`, acting by
`(A · Z)(u₁, u₂, u₃, u₄) = -Z (A u₁) u₂ u₃ u₄ - Z u₁ (A u₂) u₃ u₄
  - Z u₁ u₂ (A u₃) u₄ - Z u₁ u₂ u₃ (A u₄)`. -/
def endoDeriv04 (A : V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R :=
  -(Z ∘ₗ A) - (Z.flip ∘ₗ A).flip -
    Z.compr₂ ((LinearMap.llcomp R V V (V →ₗ[R] R)).flip A) -
    Z.compr₂ (LinearMap.llcomp R V (V →ₗ[R] R) (V →ₗ[R] R)
      ((LinearMap.llcomp R V V R).flip A))

theorem endoDeriv04_def (A : V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    endoDeriv04 A Z =
      -(Z ∘ₗ A) - (Z.flip ∘ₗ A).flip -
        Z.compr₂ ((LinearMap.llcomp R V V (V →ₗ[R] R)).flip A) -
        Z.compr₂ (LinearMap.llcomp R V (V →ₗ[R] R) (V →ₗ[R] R)
          ((LinearMap.llcomp R V V R).flip A)) := by rfl

@[simp, grind =] theorem endoDeriv04_apply (A : V →ₗ[R] V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (u₁ u₂ u₃ u₄ : V) :
    endoDeriv04 A Z u₁ u₂ u₃ u₄ =
      -Z (A u₁) u₂ u₃ u₄ - Z u₁ (A u₂) u₃ u₄ - Z u₁ u₂ (A u₃) u₄ - Z u₁ u₂ u₃ (A u₄) := by rfl

@[simp, grind =] theorem endoDeriv04_zero_left (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    endoDeriv04 (0 : V →ₗ[R] V) Z = 0 := by ext; simp

@[simp, grind =] theorem endoDeriv04_zero_right (A : V →ₗ[R] V) :
    endoDeriv04 A (0 : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) = 0 := by ext; simp

@[simp, grind =] theorem endoDeriv04_neg_left (A : V →ₗ[R] V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    endoDeriv04 (-A) Z = -endoDeriv04 A Z := by ext; simp; ring

@[simp, grind =] theorem endoDeriv04_neg_right (A : V →ₗ[R] V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    endoDeriv04 A (-Z) = -endoDeriv04 A Z := by ext; simp; ring

/-- Left additivity of `endoDeriv04`. -/
theorem endoDeriv04_add_left (A₁ A₂ : V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    endoDeriv04 (A₁ + A₂) Z = endoDeriv04 A₁ Z + endoDeriv04 A₂ Z := by ext; simp; ring

/-- Right additivity of `endoDeriv04`. -/
theorem endoDeriv04_add_right (A : V →ₗ[R] V)
    (Z₁ Z₂ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    endoDeriv04 A (Z₁ + Z₂) = endoDeriv04 A Z₁ + endoDeriv04 A Z₂ := by ext; simp; ring

/-- Left subtraction law for `endoDeriv04`. -/
theorem endoDeriv04_sub_left (A₁ A₂ : V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    endoDeriv04 (A₁ - A₂) Z = endoDeriv04 A₁ Z - endoDeriv04 A₂ Z := by ext; simp; ring

/-- Right subtraction law for `endoDeriv04`. -/
theorem endoDeriv04_sub_right (A : V →ₗ[R] V)
    (Z₁ Z₂ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    endoDeriv04 A (Z₁ - Z₂) = endoDeriv04 A Z₁ - endoDeriv04 A Z₂ := by ext; simp; ring

@[simp, grind =] theorem endoDeriv04_smul_left (c : R) (A : V →ₗ[R] V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    endoDeriv04 (c • A) Z = c • endoDeriv04 A Z := by
  ext; simp only [endoDeriv04_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]; ring

@[simp, grind =] theorem endoDeriv04_smul_right (c : R) (A : V →ₗ[R] V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    endoDeriv04 A (c • Z) = c • endoDeriv04 A Z := by
  ext; simp only [endoDeriv04_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- **Leibniz rule for `endoDeriv04` over the Kulkarni–Nomizu product**:
`A · (h ⊙ k) = (A · h) ⊙ k + h ⊙ (A · k)`. -/
theorem endoDeriv04_kulkarniNomizu (A : V →ₗ[R] V) (h k : BilinForm R V) :
    endoDeriv04 A (BilinForm.kulkarniNomizu h k) =
      BilinForm.kulkarniNomizu (endoDeriv02 A h) k +
        BilinForm.kulkarniNomizu h (endoDeriv02 A k) := by
  ext u₁ u₂ u₃ u₄
  simp only [endoDeriv04_apply, LinearMap.add_apply, BilinForm.kulkarniNomizu_apply,
    endoDeriv02_apply]
  ring

/-- **Metric-lowering compatibility of `(1, 3)` and `(0, 4)` derivations** for a `g`-skew-adjoint
endomorphism `A`. -/
theorem endoDeriv04_eq_of_skew {g : BilinForm R V} {A : V →ₗ[R] V}
    (hA : ∀ u v, g (A u) v + g u (A v) = 0)
    (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R)
    (hZ : ∀ u₁ u₂ u₃ u₄, Z u₁ u₂ u₃ u₄ = g (T u₁ u₂ u₃) u₄) (u₁ u₂ u₃ u₄ : V) :
    endoDeriv04 A Z u₁ u₂ u₃ u₄ = g (endoDeriv13 A T u₁ u₂ u₃) u₄ := by
  have hskew := hA (T u₁ u₂ u₃) u₄
  simp only [endoDeriv04_apply, endoDeriv13_apply, hZ, map_sub, LinearMap.sub_apply]
  linear_combination -hskew

end EndoDeriv04
end LinearMap

/-! ### 2. `(0, 4)` Tachibana Tensors, Pseudosymmetry, and Mantica–Molinari Compatibility -/

namespace LinearMap.BilinForm
section Tachibana04
variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- The `(0, 4)` Tachibana tensor `Q(ν, Z)(u₁, u₂, u₃, u₄; x, y) = ((x ∧_ν y) · Z)(u₁, u₂, u₃, u₄)`.
-/
def tachibana04 (ν : BilinForm R V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (x y : V) :
    V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R :=
  LinearMap.endoDeriv04 (ν.wedgeEndo x y) Z

theorem tachibana04_def (ν : BilinForm R V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (x y : V) :
    ν.tachibana04 Z x y = LinearMap.endoDeriv04 (ν.wedgeEndo x y) Z := by rfl

@[simp, grind =] theorem tachibana04_apply (ν : BilinForm R V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (x y u₁ u₂ u₃ u₄ : V) :
    ν.tachibana04 Z x y u₁ u₂ u₃ u₄ =
      (ν x u₁ * Z y u₂ u₃ u₄ - ν y u₁ * Z x u₂ u₃ u₄) +
        (ν x u₂ * Z u₁ y u₃ u₄ - ν y u₂ * Z u₁ x u₃ u₄) +
        (ν x u₃ * Z u₁ u₂ y u₄ - ν y u₃ * Z u₁ u₂ x u₄) +
        (ν x u₄ * Z u₁ u₂ u₃ y - ν y u₄ * Z u₁ u₂ u₃ x) := by
  simp only [tachibana04_def, LinearMap.endoDeriv04_apply, wedgeEndo_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem tachibana04_self (ν : BilinForm R V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (x : V) :
    ν.tachibana04 Z x x = 0 := by
  rw [tachibana04_def, wedgeEndo_self, LinearMap.endoDeriv04_zero_left]

/-- Skew-symmetry of `tachibana04` in `x` and `y`. -/
theorem tachibana04_swap (ν : BilinForm R V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (x y : V) :
    ν.tachibana04 Z y x = -ν.tachibana04 Z x y := by
  rw [tachibana04_def, wedgeEndo_swap, LinearMap.endoDeriv04_neg_left, ← tachibana04_def]

@[simp, grind =] theorem tachibana04_zero_right (ν : BilinForm R V) (x y : V) :
    ν.tachibana04 0 x y = 0 := by rw [tachibana04_def, LinearMap.endoDeriv04_zero_right]

/-- Additivity of `tachibana04` in the `(0, 4)` tensor `Z`. -/
theorem tachibana04_add_right (ν : BilinForm R V)
    (Z₁ Z₂ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (x y : V) :
    ν.tachibana04 (Z₁ + Z₂) x y = ν.tachibana04 Z₁ x y + ν.tachibana04 Z₂ x y := by
  rw [tachibana04_def, LinearMap.endoDeriv04_add_right, ← tachibana04_def, ← tachibana04_def]

/-- Subtraction law of `tachibana04` in the `(0, 4)` tensor `Z`. -/
theorem tachibana04_sub_right (ν : BilinForm R V)
    (Z₁ Z₂ : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (x y : V) :
    ν.tachibana04 (Z₁ - Z₂) x y = ν.tachibana04 Z₁ x y - ν.tachibana04 Z₂ x y := by
  rw [tachibana04_def, LinearMap.endoDeriv04_sub_right, ← tachibana04_def, ← tachibana04_def]

@[simp, grind =] theorem tachibana04_smul_right (ν : BilinForm R V) (c : R)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (x y : V) :
    ν.tachibana04 (c • Z) x y = c • ν.tachibana04 Z x y := by
  rw [tachibana04_def, LinearMap.endoDeriv04_smul_right, ← tachibana04_def]

/-- Leibniz expansion of `tachibana04` on a Kulkarni–Nomizu product `h ⊙ k`. -/
theorem tachibana04_kulkarniNomizu (ν h k : BilinForm R V) (x y : V) :
    ν.tachibana04 (kulkarniNomizu h k) x y =
      kulkarniNomizu (ν.tachibana02 h x y) k + kulkarniNomizu h (ν.tachibana02 k x y) := by
  rw [tachibana04_def, tachibana02_def, tachibana02_def,
    LinearMap.endoDeriv04_kulkarniNomizu]

/-- When `g` is symmetric, the `(0, 4)` Tachibana tensor `Q(g, g ⊙ g)` vanishes identically. -/
theorem tachibana04_kulkarniNomizu_self {g : BilinForm R V} (hg : g.IsSymm) (x y : V) :
    g.tachibana04 (kulkarniNomizu g g) x y = 0 := by
  rw [tachibana04_kulkarniNomizu, tachibana02_self_right hg]; simp

/-- When `g` is symmetric and `Z` lowers the fourth slot of `T` via `g`, `Q(g, Z)` lowers the
fourth slot of `Q(g, T)` via `g`. -/
theorem tachibana04_eq_of_isSymm {g : BilinForm R V} (hg : g.IsSymm)
    (T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R)
    (hZ : ∀ u₁ u₂ u₃ u₄, Z u₁ u₂ u₃ u₄ = g (T u₁ u₂ u₃) u₄) (x y u₁ u₂ u₃ u₄ : V) :
    g.tachibana04 Z x y u₁ u₂ u₃ u₄ = g (g.tachibana13 T x y u₁ u₂ u₃) u₄ := by
  rw [tachibana04_def, tachibana13_def]
  exact LinearMap.endoDeriv04_eq_of_skew (hg.wedgeEndo_skew x y) T Z hZ u₁ u₂ u₃ u₄

/-- Pointwise `(0, 4)` Deszcz pseudosymmetry of `Z` due to `I` with respect to `ν` and `L`:
`I(x, y) · Z = L • Q(ν, Z)(·; x, y)` for all `x, y : V`. -/
def IsPseudosymmetric04 (ν : BilinForm R V) (I : V →ₗ[R] V →ₗ[R] V →ₗ[R] V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (L : R) : Prop :=
  ∀ x y : V, LinearMap.endoDeriv04 (I x y) Z = L • ν.tachibana04 Z x y

theorem isPseudosymmetric04_def (ν : BilinForm R V) (I : V →ₗ[R] V →ₗ[R] V →ₗ[R] V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (L : R) :
    ν.IsPseudosymmetric04 I Z L ↔
      ∀ x y : V, LinearMap.endoDeriv04 (I x y) Z = L • ν.tachibana04 Z x y := by rfl

@[simp, grind =] theorem isPseudosymmetric04_iff (ν : BilinForm R V)
    (I : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) (L : R) :
    ν.IsPseudosymmetric04 I Z L ↔
      ∀ x y : V, LinearMap.endoDeriv04 (I x y) Z = L • ν.tachibana04 Z x y := by rfl

/-- The zero `(0, 4)` tensor is `(0, 4)`-pseudosymmetric for every `ν`, `I`, and `L`. -/
theorem isPseudosymmetric04_zero (ν : BilinForm R V) (I : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (L : R) :
    ν.IsPseudosymmetric04 I 0 L := fun _ _ ↦ by simp

/-- For symmetric nondegenerate `g` and `g`-skew-adjoint endomorphisms `I(x, y)`, `(0, 4)`
pseudosymmetry of the lowered tensor `Z` is equivalent to `(1, 3)` pseudosymmetry of `T`. -/
theorem isPseudosymmetric04_iff_isPseudosymmetric13 {g : BilinForm R V} (hg : g.IsSymm)
    (hnd : g.Nondegenerate) {I : V →ₗ[R] V →ₗ[R] V →ₗ[R] V}
    (hI : ∀ x y u v, g (I x y u) v + g u (I x y v) = 0)
    {T : V →ₗ[R] V →ₗ[R] V →ₗ[R] V} {Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R}
    (hZ : ∀ u₁ u₂ u₃ u₄, Z u₁ u₂ u₃ u₄ = g (T u₁ u₂ u₃) u₄) (L : R) :
    g.IsPseudosymmetric04 I Z L ↔ g.IsPseudosymmetric13 I T L := by
  rw [isPseudosymmetric04_iff, isPseudosymmetric13_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · ext u₁ u₂ u₃; rw [← sub_eq_zero]
    refine hnd.1 _ fun u₄ ↦ ?_
    have hxy := congr($(h x y) u₁ u₂ u₃ u₄)
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.endoDeriv04_eq_of_skew (hI x y) T Z hZ,
      tachibana04_eq_of_isSymm hg T Z hZ] at hxy
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination hxy
  · ext u₁ u₂ u₃ u₄
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.endoDeriv04_eq_of_skew (hI x y) T Z hZ,
      tachibana04_eq_of_isSymm hg T Z hZ, h x y, map_smul]

/-- **Mantica–Molinari `(0, 4)` compatibility**: `L` is `Z`-compatible if
`Z (L u₁) w u₂ u₃ + Z (L u₂) w u₃ u₁ + Z (L u₃) w u₁ u₂ = 0` for all `u₁, w, u₂, u₃ : V`. -/
def IsCompatibleEndo04 (L : V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) : Prop :=
  ∀ u₁ w u₂ u₃ : V, Z (L u₁) w u₂ u₃ + Z (L u₂) w u₃ u₁ + Z (L u₃) w u₁ u₂ = 0

theorem isCompatibleEndo04_def (L : V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    IsCompatibleEndo04 L Z ↔
      ∀ u₁ w u₂ u₃ : V, Z (L u₁) w u₂ u₃ + Z (L u₂) w u₃ u₁ + Z (L u₃) w u₁ u₂ = 0 := by rfl

@[simp, grind =] theorem isCompatibleEndo04_iff (L : V →ₗ[R] V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    IsCompatibleEndo04 L Z ↔
      ∀ u₁ w u₂ u₃ : V, Z (L u₁) w u₂ u₃ + Z (L u₂) w u₃ u₁ + Z (L u₃) w u₁ u₂ = 0 := by rfl

/-- First-pair variant of Mantica–Molinari `(0, 4)` compatibility:
`Z u₂ u₃ (L u₁) w + Z u₃ u₁ (L u₂) w + Z u₁ u₂ (L u₃) w = 0` for all `u₁, w, u₂, u₃ : V`. -/
def IsFirstPairCompatibleEndo04 (L : V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) : Prop :=
  ∀ u₁ w u₂ u₃ : V, Z u₂ u₃ (L u₁) w + Z u₃ u₁ (L u₂) w + Z u₁ u₂ (L u₃) w = 0

theorem isFirstPairCompatibleEndo04_def (L : V →ₗ[R] V) (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    IsFirstPairCompatibleEndo04 L Z ↔
      ∀ u₁ w u₂ u₃ : V, Z u₂ u₃ (L u₁) w + Z u₃ u₁ (L u₂) w + Z u₁ u₂ (L u₃) w = 0 := by rfl

@[simp, grind =] theorem isFirstPairCompatibleEndo04_iff (L : V →ₗ[R] V)
    (Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R) :
    IsFirstPairCompatibleEndo04 L Z ↔
      ∀ u₁ w u₂ u₃ : V, Z u₂ u₃ (L u₁) w + Z u₃ u₁ (L u₂) w + Z u₁ u₂ (L u₃) w = 0 := by rfl

/-- When `Z` is invariant under pair interchange `(a, b) ↔ (c, d)`, `IsCompatibleEndo04 L Z` and
`IsFirstPairCompatibleEndo04 L Z` coincide. -/
theorem isCompatibleEndo04_iff_isFirstPairCompatibleEndo04
    {Z : V →ₗ[R] V →ₗ[R] V →ₗ[R] V →ₗ[R] R} (hpair : ∀ a b c d, Z a b c d = Z c d a b)
    (L : V →ₗ[R] V) : IsCompatibleEndo04 L Z ↔ IsFirstPairCompatibleEndo04 L Z :=
  ⟨fun h u₁ w u₂ u₃ ↦ by rw [← hpair (L u₁), ← hpair (L u₂), ← hpair (L u₃)]; exact h u₁ w u₂ u₃,
   fun h u₁ w u₂ u₃ ↦ by rw [hpair (L u₁), hpair (L u₂), hpair (L u₃)]; exact h u₁ w u₂ u₃⟩

end Tachibana04
end LinearMap.BilinForm

/-! ### 3. Indefinite Concircular, Conharmonic, and Lowered Projective Curvature Tensors -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section IndefiniteCurvatureTensors
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

section DefinitionsAndBasicAPI
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- **Yano's `(1, 3)` concircular curvature endomorphism**
`W(u, v) w = R(u, v) w - (Scal / (n (n - 1))) (u ∧_g v) w` of `(g, cov)`. -/
def concircularEndo (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  cov.curvatureTensor x -
    (g.scalarCurvature cov x /
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) *
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
      (g x).toBilinForm.wedgeEndoBilin

theorem concircularEndo_def (x : M) :
    g.concircularEndo cov x =
      cov.curvatureTensor x -
        (g.scalarCurvature cov x /
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) *
            ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
          (g x).toBilinForm.wedgeEndoBilin := by rfl

/-- Explicit wedge-endomorphism formula for `concircularEndo`. -/
theorem concircularEndo_apply (x : M) (u v w : TangentSpace I x) :
    g.concircularEndo cov x u v w =
      cov.curvatureTensor x u v w -
        (g.scalarCurvature cov x /
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) *
            ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
          (g x v w • u - g x u w • v) := by
  rw [concircularEndo_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, wedgeEndoBilin_apply, wedgeEndo_apply,
    ContinuousLinearMap.toBilinForm_apply]

/-- **Yano's lowered `(0, 4)` concircular curvature tensor**
`W = Rm - (Scal / (2 n (n - 1))) (g ⊙ g)` of `(g, cov)`. -/
def concircularTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  g.riemannTensor cov x -
    (g.scalarCurvature cov x /
      (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
      kulkarniNomizu (g x).toBilinForm (g x).toBilinForm

theorem concircularTensor_def (x : M) :
    g.concircularTensor cov x =
      g.riemannTensor cov x -
        (g.scalarCurvature cov x /
          (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
            ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
          kulkarniNomizu (g x).toBilinForm (g x).toBilinForm := by rfl

@[simp, grind =] theorem concircularTensor_apply (x : M) (u v w z : TangentSpace I x) :
    g.concircularTensor cov x u v w z =
      g.riemannTensor cov x u v w z -
        (g.scalarCurvature cov x /
          (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
            ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) *
          kulkarniNomizu (g x).toBilinForm (g x).toBilinForm u v w z := by rfl

@[simp, grind =] theorem apply_concircularEndo_eq_concircularTensor (x : M)
    (u v w z : TangentSpace I x) :
    g x (g.concircularEndo cov x u v w) z = g.concircularTensor cov x u v w z := by
  have hk : kulkarniNomizu (g x).toBilinForm (g x).toBilinForm u v w z =
      2 * (g x v w * g x u z - g x u w * g x v z) := by
    simp only [kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply]; ring
  simp only [concircularEndo_apply, concircularTensor_apply, riemannTensor_apply, map_sub,
    map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hk]
  set n : ℝ := (Module.finrank ℝ (TangentSpace I x) : ℝ)
  by_cases hn : n * (n - 1) = 0
  · have h2 : 2 * n * (n - 1) = 0 := by linear_combination 2 * hn
    rw [hn, h2]; simp
  · have h2 : 2 * n * (n - 1) ≠ 0 := fun h0 ↦ hn (by linarith)
    field_simp

@[simp] theorem concircularTensor_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : g.concircularTensor cov x = 0 := by ext; simp [h]

/-- `concircularEndo` vanishes at `x` iff `concircularTensor` vanishes at `x`. -/
theorem concircularEndo_eq_zero_iff_concircularTensor_eq_zero (x : M) :
    g.concircularEndo cov x = 0 ↔ g.concircularTensor cov x = 0 :=
  ⟨fun h ↦ by
     ext u v w z
     rw [← g.apply_concircularEndo_eq_concircularTensor cov x u v w z, h]; simp,
   fun h ↦ by
     ext u v w; refine (g.nondegenerate x).1 _ fun z ↦ ?_
     rw [ContinuousLinearMap.toBilinForm_apply, apply_concircularEndo_eq_concircularTensor, h]
     simp⟩

/-- First-pair antisymmetry of `concircularTensor`. -/
theorem concircularTensor_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    g.concircularTensor cov x u v w z = -g.concircularTensor cov x v u w z := by
  rw [concircularTensor_apply, concircularTensor_apply, g.riemannTensor_antisymm_first cov x u v,
    kulkarniNomizu_antisymm_first]; ring

/-- Algebraic first Bianchi identity for `concircularTensor` when `cov` is torsion-free. -/
theorem concircularTensor_cyclic_eq_zero (ht : cov.torsion = 0) (x : M)
    (u v w z : TangentSpace I x) :
    g.concircularTensor cov x u v w z + g.concircularTensor cov x v w u z +
      g.concircularTensor cov x w u v z = 0 := by
  have hR := g.riemannTensor_cyclic_eq_zero cov ht x u v w z
  have hK := (g.symm x).kulkarniNomizu_cyclic_eq_zero (g.symm x) u v w z
  simp only [concircularTensor_apply]
  linear_combination hR - (g.scalarCurvature cov x /
    (2 * (Module.finrank ℝ (TangentSpace I x) : ℝ) *
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) * hK

/-- `concircularTensor` pairs four vector fields `C^∞` at `x` to a function `C^∞` at `x`. -/
theorem contMDiffAt_concircularTensor_apply {σ τ ρ ζ : Π x : M, TangentSpace I x} {x : M}
    (hσ : CMDiffAt ∞ (T% σ) x) (hτ : CMDiffAt ∞ (T% τ) x)
    (hρ : CMDiffAt ∞ (T% ρ) x) (hζ : CMDiffAt ∞ (T% ζ) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g.concircularTensor cov y (σ y) (τ y) (ρ y) (ζ y)) x := by
  have hg {A B : Π y : M, TangentSpace I y} (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g y (A y) (B y)) x := by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ hA hB)).2
  simp only [concircularTensor_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    TauCeti.finrank_tangentSpace, div_eq_mul_inv]
  exact (g.contMDiffAt_riemannTensor_apply cov hσ hτ hρ hζ).sub
    (((g.contMDiff_scalarCurvature cov).contMDiffAt.mul contMDiffAt_const).mul
      (((((hg hσ hζ).mul (hg hτ hρ)).add ((hg hτ hρ).mul (hg hσ hζ))).sub
        ((hg hσ hρ).mul (hg hτ hζ))).sub ((hg hτ hζ).mul (hg hσ hρ))))

/-- `concircularTensor` pairs four vector fields differentiable at `x` to a function differentiable
at `x`. -/
theorem mdifferentiableAt_concircularTensor_apply {σ τ ρ ζ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (hρ : MDiffAt (T% ρ) x) (hζ : MDiffAt (T% ζ) x) :
    MDiffAt (fun y ↦ g.concircularTensor cov y (σ y) (τ y) (ρ y) (ζ y)) x := by
  have hg {A B : Π y : M, TangentSpace I y} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :=
    g.mdifferentiableAt_apply (by simp) hA hB
  have hS := (g.contMDiff_scalarCurvature cov).mdifferentiableAt (by simp) (x := x)
  simp only [concircularTensor_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    TauCeti.finrank_tangentSpace, div_eq_mul_inv]
  exact (g.mdifferentiableAt_riemannTensor_apply cov hσ hτ hρ hζ).sub
    ((hS.mul mdifferentiableAt_const).mul
      (((((hg hσ hζ).mul (hg hτ hρ)).add ((hg hτ hρ).mul (hg hσ hζ))).sub
        ((hg hσ hρ).mul (hg hτ hζ))).sub ((hg hτ hζ).mul (hg hσ hρ))))

/-- **Ishii's lowered `(0, 4)` conharmonic curvature tensor**
`K = Rm - (n - 2)⁻¹ (Ric ⊙ g)` of `(g, cov)`. -/
def conharmonicTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  g.riemannTensor cov x -
    ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ •
      kulkarniNomizu (cov.ricciTensor x) (g x).toBilinForm

theorem conharmonicTensor_def (x : M) :
    g.conharmonicTensor cov x =
      g.riemannTensor cov x -
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ •
          kulkarniNomizu (cov.ricciTensor x) (g x).toBilinForm := by rfl

@[simp, grind =] theorem conharmonicTensor_apply (x : M) (u v w z : TangentSpace I x) :
    g.conharmonicTensor cov x u v w z =
      g.riemannTensor cov x u v w z -
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ *
          kulkarniNomizu (cov.ricciTensor x) (g x).toBilinForm u v w z := by rfl

@[simp] theorem conharmonicTensor_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : g.conharmonicTensor cov x = 0 := by ext; simp [h]

/-- First-pair antisymmetry of `conharmonicTensor`. -/
theorem conharmonicTensor_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    g.conharmonicTensor cov x u v w z = -g.conharmonicTensor cov x v u w z := by
  rw [conharmonicTensor_apply, conharmonicTensor_apply, g.riemannTensor_antisymm_first cov x u v,
    kulkarniNomizu_antisymm_first]; ring

/-- `conharmonicTensor` pairs four vector fields `C^∞` at `x` to a function `C^∞` at `x`. -/
theorem contMDiffAt_conharmonicTensor_apply {σ τ ρ ζ : Π x : M, TangentSpace I x} {x : M}
    (hσ : CMDiffAt ∞ (T% σ) x) (hτ : CMDiffAt ∞ (T% τ) x)
    (hρ : CMDiffAt ∞ (T% ρ) x) (hζ : CMDiffAt ∞ (T% ζ) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g.conharmonicTensor cov y (σ y) (τ y) (ρ y) (ζ y)) x := by
  have hg {A B : Π y : M, TangentSpace I y} (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g y (A y) (B y)) x := by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ hA hB)).2
  have hR {A B : Π y : M, TangentSpace I y} (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x) :=
    cov.contMDiffAt_ricciTensor_apply hA hB
  simp only [conharmonicTensor_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    TauCeti.finrank_tangentSpace]
  exact (g.contMDiffAt_riemannTensor_apply cov hσ hτ hρ hζ).sub
    (contMDiffAt_const.mul
      (((((hR hσ hζ).mul (hg hτ hρ)).add ((hR hτ hρ).mul (hg hσ hζ))).sub
        ((hR hσ hρ).mul (hg hτ hζ))).sub ((hR hτ hζ).mul (hg hσ hρ))))

/-- `conharmonicTensor` pairs four vector fields differentiable at `x` to a function differentiable
at `x`. -/
theorem mdifferentiableAt_conharmonicTensor_apply {σ τ ρ ζ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (hρ : MDiffAt (T% ρ) x) (hζ : MDiffAt (T% ζ) x) :
    MDiffAt (fun y ↦ g.conharmonicTensor cov y (σ y) (τ y) (ρ y) (ζ y)) x := by
  have hg {A B : Π y : M, TangentSpace I y} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :=
    g.mdifferentiableAt_apply (by simp) hA hB
  have hR {A B : Π y : M, TangentSpace I y} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :=
    cov.mdifferentiableAt_ricciTensor_apply hA hB
  simp only [conharmonicTensor_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    TauCeti.finrank_tangentSpace]
  exact (g.mdifferentiableAt_riemannTensor_apply cov hσ hτ hρ hζ).sub
    (mdifferentiableAt_const.mul
      (((((hR hσ hζ).mul (hg hτ hρ)).add ((hR hτ hρ).mul (hg hσ hζ))).sub
        ((hR hσ hρ).mul (hg hτ hζ))).sub ((hR hτ hζ).mul (hg hσ hρ))))

/-- **Ishii's `(1, 3)` conharmonic curvature endomorphism**, raising the fourth slot of
`conharmonicTensor` via `metricSharp`. -/
def conharmonicEndo (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (g.conharmonicTensor cov x).compr₂
    (LinearMap.llcomp ℝ (TangentSpace I x) (Module.Dual ℝ (TangentSpace I x)) (TangentSpace I x)
      ((g x).toBilinForm.metricSharp (g.nondegenerate x)).toLinearMap)

theorem conharmonicEndo_def (x : M) (u v w : TangentSpace I x) :
    g.conharmonicEndo cov x u v w =
      (g x).toBilinForm.metricSharp (g.nondegenerate x) (g.conharmonicTensor cov x u v w) := by rfl

@[simp, grind =] theorem apply_conharmonicEndo_eq_conharmonicTensor (x : M)
    (u v w z : TangentSpace I x) :
    g x (g.conharmonicEndo cov x u v w) z = g.conharmonicTensor cov x u v w z := by
  rw [conharmonicEndo_def]
  exact LinearMap.BilinForm.apply_metricSharp_apply
    (g x).toBilinForm (g.nondegenerate x) (g.conharmonicTensor cov x u v w) z

/-- Explicit wedge-endomorphism formula for `conharmonicEndo`:
`conharmonicEndo u v w = R(u, v) w - (n - 2)⁻¹ • ((Q u ∧_g v) w + (u ∧_g Q v) w)`. -/
theorem conharmonicEndo_apply (x : M) (u v w : TangentSpace I x) :
    g.conharmonicEndo cov x u v w =
      cov.curvatureTensor x u v w -
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ •
          ((g x).toBilinForm.wedgeEndo (g.ricciOp cov x u) v w +
            (g x).toBilinForm.wedgeEndo u (g.ricciOp cov x v) w) := by
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun z ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply]
  simp only [map_sub, map_add, map_smul, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, apply_conharmonicEndo_eq_conharmonicTensor, conharmonicTensor_apply,
    riemannTensor_apply, kulkarniNomizu_apply, wedgeEndo_apply,
    ContinuousLinearMap.toBilinForm_apply, g.apply_ricciOp_apply cov x]; ring

/-- First-pair antisymmetry of `conharmonicEndo`. -/
theorem conharmonicEndo_antisymm_first (x : M) (u v w : TangentSpace I x) :
    g.conharmonicEndo cov x u v w = -g.conharmonicEndo cov x v u w := by
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun z ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply]
  simp only [map_sub, map_neg, _root_.sub_apply, _root_.neg_apply,
    apply_conharmonicEndo_eq_conharmonicTensor, g.conharmonicTensor_antisymm_first cov x u v w z]
  ring

/-- `conharmonicEndo` vanishes at `x` iff `conharmonicTensor` vanishes at `x`. -/
theorem conharmonicEndo_eq_zero_iff_conharmonicTensor_eq_zero (x : M) :
    g.conharmonicEndo cov x = 0 ↔ g.conharmonicTensor cov x = 0 :=
  ⟨fun h ↦ by
     ext u v w z; rw [← g.apply_conharmonicEndo_eq_conharmonicTensor cov x u v w z, h]; simp,
   fun h ↦ by ext u v w; rw [conharmonicEndo_def, h]; simp⟩

/-- **Lowered `(0, 4)` Weyl projective curvature tensor**
`P(u, v, w, z) = g(cov.projectiveCurvature x u v w, z)` of `(g, cov)`. -/
def projectiveTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ (g x).toBilinForm.compLeft (cov.projectiveCurvature x u v))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

theorem projectiveTensor_def (x : M) :
    g.projectiveTensor cov x =
      LinearMap.mk₂ ℝ (fun u v ↦ (g x).toBilinForm.compLeft (cov.projectiveCurvature x u v))
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) := by rfl

/-- Pairing `cov.projectiveCurvature` against `g x` yields `g.projectiveTensor cov x`. -/
theorem apply_projectiveCurvature_eq_projectiveTensor (x : M) (u v w z : TangentSpace I x) :
    g x (cov.projectiveCurvature x u v w) z = g.projectiveTensor cov x u v w z := by rfl

@[simp, grind =] theorem projectiveTensor_apply (x : M) (u v w z : TangentSpace I x) :
    g.projectiveTensor cov x u v w z =
      g.riemannTensor cov x u v w z -
        ((Module.finrank ℝ E : ℝ) - 1)⁻¹ *
          (cov.ricciTensor x v w * g x u z - cov.ricciTensor x u w * g x v z) := by
  change g x (cov.projectiveCurvature x u v w) z = _
  rw [cov.projectiveCurvature_apply, riemannTensor_apply]
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]

@[simp] theorem projectiveTensor_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : g.projectiveTensor cov x = 0 := by ext; simp [h]

/-- `projectiveTensor` vanishes at `x` iff `cov.projectiveCurvature` vanishes at `x`. -/
theorem projectiveTensor_eq_zero_iff_projectiveCurvature_eq_zero (x : M) :
    g.projectiveTensor cov x = 0 ↔ cov.projectiveCurvature x = 0 :=
  ⟨fun h ↦ by
     ext u v w; refine (g.nondegenerate x).1 _ fun z ↦ ?_
     rw [ContinuousLinearMap.toBilinForm_apply, apply_projectiveCurvature_eq_projectiveTensor, h]
     simp,
   fun h ↦ by ext u v w z; rw [← apply_projectiveCurvature_eq_projectiveTensor, h]; simp⟩

/-- First-pair antisymmetry of `projectiveTensor`. -/
theorem projectiveTensor_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    g.projectiveTensor cov x u v w z = -g.projectiveTensor cov x v u w z := by
  rw [← apply_projectiveCurvature_eq_projectiveTensor,
    ← apply_projectiveCurvature_eq_projectiveTensor, cov.projectiveCurvature_swap x v u,
    LinearMap.neg_apply, map_neg, _root_.neg_apply]

/-- `projectiveTensor` pairs four vector fields `C^∞` at `x` to a function `C^∞` at `x`. -/
theorem contMDiffAt_projectiveTensor_apply {σ τ ρ ζ : Π x : M, TangentSpace I x} {x : M}
    (hσ : CMDiffAt ∞ (T% σ) x) (hτ : CMDiffAt ∞ (T% τ) x)
    (hρ : CMDiffAt ∞ (T% ρ) x) (hζ : CMDiffAt ∞ (T% ζ) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g.projectiveTensor cov y (σ y) (τ y) (ρ y) (ζ y)) x := by
  have hg {A B : Π y : M, TangentSpace I y} (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g y (A y) (B y)) x := by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ hA hB)).2
  have hR {A B : Π y : M, TangentSpace I y} (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x) :=
    cov.contMDiffAt_ricciTensor_apply hA hB
  simp only [projectiveTensor_apply]
  exact (g.contMDiffAt_riemannTensor_apply cov hσ hτ hρ hζ).sub
    (contMDiffAt_const.mul (((hR hτ hρ).mul (hg hσ hζ)).sub ((hR hσ hρ).mul (hg hτ hζ))))

/-- `projectiveTensor` pairs four vector fields differentiable at `x` to a function differentiable
at `x`. -/
theorem mdifferentiableAt_projectiveTensor_apply {σ τ ρ ζ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (hρ : MDiffAt (T% ρ) x) (hζ : MDiffAt (T% ζ) x) :
    MDiffAt (fun y ↦ g.projectiveTensor cov y (σ y) (τ y) (ρ y) (ζ y)) x := by
  have hg {A B : Π y : M, TangentSpace I y} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :=
    g.mdifferentiableAt_apply (by simp) hA hB
  have hR {A B : Π y : M, TangentSpace I y} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :=
    cov.mdifferentiableAt_ricciTensor_apply hA hB
  simp only [projectiveTensor_apply]
  exact (g.mdifferentiableAt_riemannTensor_apply cov hσ hτ hρ hζ).sub
    (mdifferentiableAt_const.mul (((hR hτ hρ).mul (hg hσ hζ)).sub ((hR hσ hρ).mul (hg hτ hζ))))

end DefinitionsAndBasicAPI

section MetricCompatibleSymmetries
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Last-pair antisymmetry of `concircularTensor` for a `g`-compatible connection. -/
theorem IsMetricCompatible.concircularTensor_antisymm_last (hcov : g.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    g.concircularTensor cov x u v w z = -g.concircularTensor cov x u v z w := by
  rw [concircularTensor_apply, concircularTensor_apply, hcov.riemannTensor_antisymm_last x u v w z,
    kulkarniNomizu_antisymm_last]; ring

/-- Pair-interchange symmetry of `concircularTensor` for a torsion-free `g`-compatible connection.
-/
theorem IsMetricCompatible.concircularTensor_swap_pairs (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    g.concircularTensor cov x u v w z = g.concircularTensor cov x w z u v := by
  rw [concircularTensor_apply, concircularTensor_apply,
    hcov.riemannTensor_swap_pairs ht x u v w z,
    (g.symm x).kulkarniNomizu_swap_pairs (g.symm x)]

/-- Last-pair antisymmetry of `conharmonicTensor` for a `g`-compatible connection. -/
theorem IsMetricCompatible.conharmonicTensor_antisymm_last (hcov : g.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    g.conharmonicTensor cov x u v w z = -g.conharmonicTensor cov x u v z w := by
  rw [conharmonicTensor_apply, conharmonicTensor_apply, hcov.riemannTensor_antisymm_last x u v w z,
    kulkarniNomizu_antisymm_last]; ring

/-- Pair-interchange symmetry of `conharmonicTensor` for a torsion-free `g`-compatible connection.
-/
theorem IsMetricCompatible.conharmonicTensor_swap_pairs (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    g.conharmonicTensor cov x u v w z = g.conharmonicTensor cov x w z u v := by
  have hRic : BilinForm.IsSymm (cov.ricciTensor x) := ⟨hcov.ricciTensor_comm ht x⟩
  rw [conharmonicTensor_apply, conharmonicTensor_apply,
    hcov.riemannTensor_swap_pairs ht x u v w z, hRic.kulkarniNomizu_swap_pairs (g.symm x)]

/-- First Bianchi identity for `conharmonicTensor` when `cov` is torsion-free and `g`-compatible. -/
theorem IsMetricCompatible.conharmonicTensor_cyclic_eq_zero (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    g.conharmonicTensor cov x u v w z + g.conharmonicTensor cov x v w u z +
      g.conharmonicTensor cov x w u v z = 0 := by
  have hRic : BilinForm.IsSymm (cov.ricciTensor x) := ⟨hcov.ricciTensor_comm ht x⟩
  have hR := g.riemannTensor_cyclic_eq_zero cov ht x u v w z
  have hK := hRic.kulkarniNomizu_cyclic_eq_zero (g.symm x) u v w z
  simp only [conharmonicTensor_apply]
  linear_combination hR - ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ * hK

/-- First Bianchi identity for `conharmonicEndo` when `cov` is torsion-free and `g`-compatible. -/
theorem IsMetricCompatible.conharmonicEndo_cyclic_eq_zero (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w : TangentSpace I x) :
    g.conharmonicEndo cov x u v w + g.conharmonicEndo cov x v w u +
      g.conharmonicEndo cov x w u v = 0 := by
  refine (g.nondegenerate x).1 _ fun z ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply]
  simpa only [map_add, _root_.add_apply, apply_conharmonicEndo_eq_conharmonicTensor] using
    hcov.conharmonicTensor_cyclic_eq_zero ht x u v w z

/-- First Bianchi identity for `cov.projectiveCurvature` on an indefinite metric manifold when
`cov` is torsion-free and `g`-compatible. -/
theorem IsMetricCompatible.projectiveCurvature_cyclic_eq_zero (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w : TangentSpace I x) :
    cov.projectiveCurvature x u v w + cov.projectiveCurvature x v w u +
      cov.projectiveCurvature x w u v = 0 := by
  simp only [cov.projectiveCurvature_def]
  exact LinearMap.projectiveCurvature_cyclic_eq_zero _ (cov.curvatureTensor_cyclic_eq_zero ht x)
    ⟨hcov.ricciTensor_comm ht x⟩ u v w

/-- First Bianchi identity for `projectiveTensor` when `cov` is torsion-free and `g`-compatible. -/
theorem IsMetricCompatible.projectiveTensor_cyclic_eq_zero (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    g.projectiveTensor cov x u v w z + g.projectiveTensor cov x v w u z +
      g.projectiveTensor cov x w u v z = 0 := by
  simpa only [← apply_projectiveCurvature_eq_projectiveTensor, map_add, _root_.add_apply, map_zero,
    _root_.zero_apply] using
    congrArg (fun q ↦ g x q z) (hcov.projectiveCurvature_cyclic_eq_zero ht x u v w)

end MetricCompatibleSymmetries

/-! ### 4. Pointwise `(0, 4)` Pseudosymmetry Inheritance for Indefinite Curvature Tensors -/

section PseudosymmetryInheritance
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- Equivalence of `(0, 4)` pseudosymmetry of `riemannTensor` and `(1, 3)` pseudosymmetry of
`curvatureTensor` for any `g x`-skew-adjoint endomorphism family `J`. -/
theorem isPseudosymmetric04_riemannTensor_iff (x : M)
    {J : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hJ : ∀ a b u v, g x (J a b u) v + g x u (J a b v) = 0) (L : ℝ) :
    (g x).toBilinForm.IsPseudosymmetric04 J (g.riemannTensor cov x) L ↔
      (g x).toBilinForm.IsPseudosymmetric13 J (cov.curvatureTensor x) L :=
  isPseudosymmetric04_iff_isPseudosymmetric13 (g.symm x) (g.nondegenerate x) hJ
    (g.riemannTensor_apply cov x) L

/-- If `cov.ricciTensor x` is `(0, 2)`-pseudosymmetric due to a `g x`-skew-adjoint family `J` with
factor `L`, then `g.schoutenTensor cov x` is also `(0, 2)`-pseudosymmetric with factor `L`. -/
theorem isPseudosymmetric02_schoutenTensor (x : M)
    {J : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hJ : ∀ a b u v, g x (J a b u) v + g x u (J a b v) = 0) {L : ℝ}
    (hRic : (g x).toBilinForm.IsPseudosymmetric02 J (cov.ricciTensor x) L) :
    (g x).toBilinForm.IsPseudosymmetric02 J (g.schoutenTensor cov x) L := by
  rw [isPseudosymmetric02_iff] at hRic ⊢
  intro a b
  have hJg : LinearMap.endoDeriv02 (J a b) (g x).toBilinForm = 0 :=
    LinearMap.endoDeriv02_eq_zero_of_skew (g := (g x).toBilinForm) (hJ a b)
  rw [schoutenTensor_def, LinearMap.endoDeriv02_smul_right, LinearMap.endoDeriv02_sub_right,
    LinearMap.endoDeriv02_smul_right, hJg, smul_zero, sub_zero, tachibana02_smul_right,
    tachibana02_def, LinearMap.endoDeriv02_sub_right,
    LinearMap.endoDeriv02_smul_eq_zero_of_skew ((g.symm x).wedgeEndo_skew a b), sub_zero,
    ← tachibana02_def, hRic a b, smul_comm]

/-- `(1, 3)` pseudosymmetry of `curvatureTensor` due to `g x`-skew-adjoint `J` implies `(0, 4)`
pseudosymmetry of `weylTensor` with the same factor `L`. -/
theorem isPseudosymmetric04_weylTensor (x : M)
    {J : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hJ : ∀ a b u v, g x (J a b u) v + g x u (J a b v) = 0) {L : ℝ}
    (hR : (g x).toBilinForm.IsPseudosymmetric13 J (cov.curvatureTensor x) L) :
    (g x).toBilinForm.IsPseudosymmetric04 J (g.weylTensor cov x) L := by
  have hRm := (g.isPseudosymmetric04_riemannTensor_iff cov x hJ L).mpr hR
  have hRic := hR.isPseudosymmetric02_of_trace (cov.ricciTensor x) (cov.ricciTensor_apply x)
  have hP := (isPseudosymmetric02_iff ..).mp (g.isPseudosymmetric02_schoutenTensor cov x hJ hRic)
  intro a b
  have hJg : LinearMap.endoDeriv02 (J a b) (g x).toBilinForm = 0 :=
    LinearMap.endoDeriv02_eq_zero_of_skew (g := (g x).toBilinForm) (hJ a b)
  rw [weylTensor_def, LinearMap.endoDeriv04_sub_right, LinearMap.endoDeriv04_kulkarniNomizu, hJg,
    map_zero, add_zero, hRm a b, hP a b, tachibana04_sub_right, tachibana04_kulkarniNomizu,
    tachibana02_self_right (g.symm x), map_zero, add_zero, map_smul, LinearMap.smul_apply]
  ext; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- `(1, 3)` pseudosymmetry of `curvatureTensor` due to `g x`-skew-adjoint `J` implies `(0, 4)`
pseudosymmetry of `concircularTensor` with the same factor `L`. -/
theorem isPseudosymmetric04_concircularTensor (x : M)
    {J : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hJ : ∀ a b u v, g x (J a b u) v + g x u (J a b v) = 0) {L : ℝ}
    (hR : (g x).toBilinForm.IsPseudosymmetric13 J (cov.curvatureTensor x) L) :
    (g x).toBilinForm.IsPseudosymmetric04 J (g.concircularTensor cov x) L := by
  have hRm := (g.isPseudosymmetric04_riemannTensor_iff cov x hJ L).mpr hR
  intro a b
  have hJg : LinearMap.endoDeriv02 (J a b) (g x).toBilinForm = 0 :=
    LinearMap.endoDeriv02_eq_zero_of_skew (g := (g x).toBilinForm) (hJ a b)
  rw [concircularTensor_def, LinearMap.endoDeriv04_sub_right, LinearMap.endoDeriv04_smul_right,
    LinearMap.endoDeriv04_kulkarniNomizu, hJg, tachibana04_sub_right, tachibana04_smul_right,
    tachibana04_kulkarniNomizu_self (g.symm x), hRm a b]
  ext; simp

/-- `(1, 3)` pseudosymmetry of `curvatureTensor` due to `g x`-skew-adjoint `J` implies `(0, 4)`
pseudosymmetry of `conharmonicTensor` with the same factor `L`. -/
theorem isPseudosymmetric04_conharmonicTensor (x : M)
    {J : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hJ : ∀ a b u v, g x (J a b u) v + g x u (J a b v) = 0) {L : ℝ}
    (hR : (g x).toBilinForm.IsPseudosymmetric13 J (cov.curvatureTensor x) L) :
    (g x).toBilinForm.IsPseudosymmetric04 J (g.conharmonicTensor cov x) L := by
  have hRm := (g.isPseudosymmetric04_riemannTensor_iff cov x hJ L).mpr hR
  have hRic := (isPseudosymmetric02_iff ..).mp
    (hR.isPseudosymmetric02_of_trace (cov.ricciTensor x) (cov.ricciTensor_apply x))
  intro a b
  have hJg : LinearMap.endoDeriv02 (J a b) (g x).toBilinForm = 0 :=
    LinearMap.endoDeriv02_eq_zero_of_skew (g := (g x).toBilinForm) (hJ a b)
  rw [conharmonicTensor_def, LinearMap.endoDeriv04_sub_right, LinearMap.endoDeriv04_smul_right,
    LinearMap.endoDeriv04_kulkarniNomizu, hJg, map_zero, add_zero, hRm a b, hRic a b,
    tachibana04_sub_right, tachibana04_smul_right, tachibana04_kulkarniNomizu,
    tachibana02_self_right (g.symm x), map_zero, add_zero, map_smul, LinearMap.smul_apply]
  ext; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- `(1, 3)` pseudosymmetry of `curvatureTensor` due to `g x`-skew-adjoint `J` implies `(0, 4)`
pseudosymmetry of `projectiveTensor` with the same factor `L`. -/
theorem isPseudosymmetric04_projectiveTensor (x : M)
    {J : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hJ : ∀ a b u v, g x (J a b u) v + g x u (J a b v) = 0) {L : ℝ}
    (hR : (g x).toBilinForm.IsPseudosymmetric13 J (cov.curvatureTensor x) L) :
    (g x).toBilinForm.IsPseudosymmetric04 J (g.projectiveTensor cov x) L := by
  have hRic := (isPseudosymmetric02_iff ..).mp
    (hR.isPseudosymmetric02_of_trace (cov.ricciTensor x) (cov.ricciTensor_apply x))
  refine (isPseudosymmetric04_iff_isPseudosymmetric13 (g.symm x) (g.nondegenerate x) hJ
    (fun u v w z ↦ (g.apply_projectiveCurvature_eq_projectiveTensor cov x u v w z).symm) L).mpr ?_
  rw [isPseudosymmetric13_iff] at hR ⊢
  intro a b
  rw [cov.projectiveCurvature_def, LinearMap.endoDeriv13_projectiveCurvature, hR a b, hRic a b,
    tachibana13_def, tachibana13_def, tachibana02_def, LinearMap.endoDeriv13_projectiveCurvature,
    wedgeEndoBilin_smul, smul_sub, smul_comm L]

end PseudosymmetryInheritance

/-! ### 5. Iterated Ricci Powers, Generalized Einstein Spaces, and Roter Spaces -/

section RicciPowersAndGeneralizedEinstein
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- **Iterated Ricci bilinear forms** `S^k` of `(g, cov)`: `S^0 = g`, `S^1 = Ric`, and
`S^{k + 2}(u, v) = S^{k + 1}(u, Q v)` for `Q = g.ricciOp cov`. -/
def ricciPower : ℕ → (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)
  | 0, x => (g x).toBilinForm
  | 1, x => cov.ricciTensor x
  | k + 2, x => LinearMap.BilinForm.compRight (ricciPower k.succ x) (g.ricciOp cov x)

@[simp, grind =] theorem ricciPower_zero (x : M) :
    g.ricciPower cov 0 x = (g x).toBilinForm := by rfl

@[simp, grind =] theorem ricciPower_one (x : M) :
    g.ricciPower cov 1 x = cov.ricciTensor x := by rfl

@[simp, grind =] theorem ricciPower_succ_succ (k : ℕ) (x : M) :
    g.ricciPower cov (k + 2) x =
      LinearMap.BilinForm.compRight (g.ricciPower cov (k + 1) x) (g.ricciOp cov x) := by rfl

/-- Explicit formula for `ricciPower 2`: `S^2 = Ric.compRight Q`. -/
theorem ricciPower_two (x : M) :
    g.ricciPower cov 2 x =
      LinearMap.BilinForm.compRight (cov.ricciTensor x) (g.ricciOp cov x) := by rfl

/-- Evaluation of `ricciPower 2`: `S^2(u, v) = g(Q u, Q v)`. -/
theorem ricciPower_two_apply (x : M) (u v : TangentSpace I x) :
    g.ricciPower cov 2 x u v = g x (g.ricciOp cov x u) (g.ricciOp cov x v) :=
  (g.apply_ricciOp_apply cov x u (g.ricciOp cov x v)).symm

/-- `(M, g, cov)` is an **`Ein(2)` manifold** (Besse 1987) if `c₁ g + c₂ Ric + S^2 = 0` on `M`. -/
def IsEin2 : Prop :=
  ∃ c₁ c₂ : M → ℝ, ∀ x : M,
    c₁ x • (g x).toBilinForm + c₂ x • cov.ricciTensor x + g.ricciPower cov 2 x = 0

theorem isEin2_def : g.IsEin2 cov ↔ ∃ c₁ c₂ : M → ℝ, ∀ x : M,
    c₁ x • (g x).toBilinForm + c₂ x • cov.ricciTensor x + g.ricciPower cov 2 x = 0 := by rfl

@[simp, grind =] theorem isEin2_iff : g.IsEin2 cov ↔ ∃ c₁ c₂ : M → ℝ, ∀ x : M,
    c₁ x • (g x).toBilinForm + c₂ x • cov.ricciTensor x + g.ricciPower cov 2 x = 0 := by rfl

/-- `(M, g, cov)` is of **Roter type** (Deszcz 2003) if `Rm` is a pointwise linear combination of
`Ric ⊙ Ric`, `g ⊙ Ric`, and `g ⊙ g`. -/
def IsRoterType : Prop :=
  ∃ b₁ b₂ b₃ : M → ℝ, ∀ x : M, g.riemannTensor cov x =
    b₁ x • kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x) +
      b₂ x • kulkarniNomizu (g x).toBilinForm (cov.ricciTensor x) +
      b₃ x • kulkarniNomizu (g x).toBilinForm (g x).toBilinForm

theorem isRoterType_def : g.IsRoterType cov ↔ ∃ b₁ b₂ b₃ : M → ℝ, ∀ x : M,
    g.riemannTensor cov x =
      b₁ x • kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x) +
        b₂ x • kulkarniNomizu (g x).toBilinForm (cov.ricciTensor x) +
        b₃ x • kulkarniNomizu (g x).toBilinForm (g x).toBilinForm := by rfl

@[simp, grind =] theorem isRoterType_iff : g.IsRoterType cov ↔ ∃ b₁ b₂ b₃ : M → ℝ, ∀ x : M,
    g.riemannTensor cov x =
      b₁ x • kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x) +
        b₂ x • kulkarniNomizu (g x).toBilinForm (cov.ricciTensor x) +
        b₃ x • kulkarniNomizu (g x).toBilinForm (g x).toBilinForm := by rfl

/-- `(M, g, cov)` is of **generalized Roter type** if `Rm` is a pointwise linear combination of
`S^2 ⊙ S^2`, `Ric ⊙ S^2`, `g ⊙ S^2`, `Ric ⊙ Ric`, `g ⊙ Ric`, and `g ⊙ g`. -/
def IsGeneralizedRoterType : Prop :=
  ∃ b₁ b₂ b₃ b₄ b₅ b₆ : M → ℝ, ∀ x : M, g.riemannTensor cov x =
    b₁ x • kulkarniNomizu (g.ricciPower cov 2 x) (g.ricciPower cov 2 x) +
      b₂ x • kulkarniNomizu (cov.ricciTensor x) (g.ricciPower cov 2 x) +
      b₃ x • kulkarniNomizu (g x).toBilinForm (g.ricciPower cov 2 x) +
      b₄ x • kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x) +
      b₅ x • kulkarniNomizu (g x).toBilinForm (cov.ricciTensor x) +
      b₆ x • kulkarniNomizu (g x).toBilinForm (g x).toBilinForm

theorem isGeneralizedRoterType_def :
    g.IsGeneralizedRoterType cov ↔ ∃ b₁ b₂ b₃ b₄ b₅ b₆ : M → ℝ, ∀ x : M,
      g.riemannTensor cov x =
        b₁ x • kulkarniNomizu (g.ricciPower cov 2 x) (g.ricciPower cov 2 x) +
          b₂ x • kulkarniNomizu (cov.ricciTensor x) (g.ricciPower cov 2 x) +
          b₃ x • kulkarniNomizu (g x).toBilinForm (g.ricciPower cov 2 x) +
          b₄ x • kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x) +
          b₅ x • kulkarniNomizu (g x).toBilinForm (cov.ricciTensor x) +
          b₆ x • kulkarniNomizu (g x).toBilinForm (g x).toBilinForm := by rfl

@[simp, grind =] theorem isGeneralizedRoterType_iff :
    g.IsGeneralizedRoterType cov ↔ ∃ b₁ b₂ b₃ b₄ b₅ b₆ : M → ℝ, ∀ x : M,
      g.riemannTensor cov x =
        b₁ x • kulkarniNomizu (g.ricciPower cov 2 x) (g.ricciPower cov 2 x) +
          b₂ x • kulkarniNomizu (cov.ricciTensor x) (g.ricciPower cov 2 x) +
          b₃ x • kulkarniNomizu (g x).toBilinForm (g.ricciPower cov 2 x) +
          b₄ x • kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x) +
          b₅ x • kulkarniNomizu (g x).toBilinForm (cov.ricciTensor x) +
          b₆ x • kulkarniNomizu (g x).toBilinForm (g x).toBilinForm := by rfl

/-- `(M, g, cov)` is **`m`-quasi-Einstein** if `Ric - α g` has constant rank `m` on `M`. -/
def IsMQuasiEinstein (m : ℕ) : Prop :=
  ∃ α : M → ℝ, ∀ x : M,
    Module.finrank ℝ (LinearMap.range (cov.ricciTensor x - α x • (g x).toBilinForm)) = m

theorem isMQuasiEinstein_def (m : ℕ) : g.IsMQuasiEinstein cov m ↔ ∃ α : M → ℝ, ∀ x : M,
    Module.finrank ℝ (LinearMap.range (cov.ricciTensor x - α x • (g x).toBilinForm)) = m := by rfl

@[simp, grind =] theorem isMQuasiEinstein_iff (m : ℕ) :
    g.IsMQuasiEinstein cov m ↔ ∃ α : M → ℝ, ∀ x : M,
      Module.finrank ℝ (LinearMap.range (cov.ricciTensor x - α x • (g x).toBilinForm)) = m := by
  rfl

/-- `(M, g, cov)` is **quasi-Einstein** if `Ric = α g + β (Γ ⊗ Γ)` on `M`. -/
def IsQuasiEinstein : Prop :=
  ∃ α β : M → ℝ, ∃ Γ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
    ∀ x : M, cov.ricciTensor x = α x • (g x).toBilinForm + β x • (Γ x).smulRight (Γ x)

theorem isQuasiEinstein_def : g.IsQuasiEinstein cov ↔
    ∃ α β : M → ℝ, ∃ Γ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
      ∀ x : M, cov.ricciTensor x = α x • (g x).toBilinForm + β x • (Γ x).smulRight (Γ x) := by rfl

@[simp, grind =] theorem isQuasiEinstein_iff : g.IsQuasiEinstein cov ↔
    ∃ α β : M → ℝ, ∃ Γ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
      ∀ x : M, cov.ricciTensor x = α x • (g x).toBilinForm + β x • (Γ x).smulRight (Γ x) := by rfl

/-- `(M, g, cov)` is **Chaki generalized quasi-Einstein** (Chaki 2001) if
`Ric = α g + β (Θ ⊗ Θ) + γ (Θ ⊗ Ω + Ω ⊗ Θ)` on `M` for `g`-orthogonal 1-forms `Θ` and `Ω`. -/
def IsChakiGeneralizedQuasiEinstein : Prop :=
  ∃ α β γ : M → ℝ, ∃ Θ Ω : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
    (∀ x, g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Θ x))
      ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Ω x)) = 0) ∧
    ∀ x : M, cov.ricciTensor x =
      α x • (g x).toBilinForm + β x • (Θ x).smulRight (Θ x) +
        γ x • ((Θ x).smulRight (Ω x) + (Ω x).smulRight (Θ x))

theorem isChakiGeneralizedQuasiEinstein_def : g.IsChakiGeneralizedQuasiEinstein cov ↔
    ∃ α β γ : M → ℝ, ∃ Θ Ω : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
      (∀ x, g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Θ x))
        ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Ω x)) = 0) ∧
      ∀ x : M, cov.ricciTensor x =
        α x • (g x).toBilinForm + β x • (Θ x).smulRight (Θ x) +
          γ x • ((Θ x).smulRight (Ω x) + (Ω x).smulRight (Θ x)) := by rfl

@[simp, grind =] theorem isChakiGeneralizedQuasiEinstein_iff :
    g.IsChakiGeneralizedQuasiEinstein cov ↔
      ∃ α β γ : M → ℝ, ∃ Θ Ω : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
        (∀ x, g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Θ x))
          ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Ω x)) = 0) ∧
        ∀ x : M, cov.ricciTensor x =
          α x • (g x).toBilinForm + β x • (Θ x).smulRight (Θ x) +
            γ x • ((Θ x).smulRight (Ω x) + (Ω x).smulRight (Θ x)) := by rfl

/-- `(M, g, cov)` is **orthogonal generalized quasi-Einstein** (Shaikh 2009) if
`Ric = α g + β (Θ ⊗ Θ) + γ (Ω ⊗ Ω)` on `M` for `g`-orthogonal 1-forms `Θ` and `Ω`. -/
def IsOrthogonalGeneralizedQuasiEinstein : Prop :=
  ∃ α β γ : M → ℝ, ∃ Θ Ω : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
    (∀ x, g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Θ x))
      ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Ω x)) = 0) ∧
    ∀ x : M, cov.ricciTensor x =
      α x • (g x).toBilinForm + β x • (Θ x).smulRight (Θ x) + γ x • (Ω x).smulRight (Ω x)

theorem isOrthogonalGeneralizedQuasiEinstein_def : g.IsOrthogonalGeneralizedQuasiEinstein cov ↔
    ∃ α β γ : M → ℝ, ∃ Θ Ω : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
      (∀ x, g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Θ x))
        ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Ω x)) = 0) ∧
      ∀ x : M, cov.ricciTensor x =
        α x • (g x).toBilinForm + β x • (Θ x).smulRight (Θ x) + γ x • (Ω x).smulRight (Ω x) := by
  rfl

@[simp, grind =] theorem isOrthogonalGeneralizedQuasiEinstein_iff :
    g.IsOrthogonalGeneralizedQuasiEinstein cov ↔
      ∃ α β γ : M → ℝ, ∃ Θ Ω : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
        (∀ x, g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Θ x))
          ((g x).toBilinForm.metricSharp (g.nondegenerate x) (Ω x)) = 0) ∧
        ∀ x : M, cov.ricciTensor x =
          α x • (g x).toBilinForm + β x • (Θ x).smulRight (Θ x) +
            γ x • (Ω x).smulRight (Ω x) := by rfl

end RicciPowersAndGeneralizedEinstein

section RicciRoterImplications
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- For a torsion-free `g`-compatible connection, `ricciPower (k + 1) = (ricciPower k).compRight Q`
for every `k : ℕ` (including `k = 0`). -/
theorem IsMetricCompatible.ricciPower_succ (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (k : ℕ) (x : M) :
    g.ricciPower cov (k + 1) x =
      LinearMap.BilinForm.compRight (g.ricciPower cov k x) (g.ricciOp cov x) := by
  cases k with
  | zero =>
    ext u v
    change cov.ricciTensor x u v = g x u (g.ricciOp cov x v)
    rw [g.apply_comm x u, g.apply_ricciOp_apply cov x v u, hcov.ricciTensor_comm ht x v u]
  | succ k => rfl

/-- For a torsion-free `g`-compatible connection, every `ricciPower k` is symmetric. -/
theorem IsMetricCompatible.ricciPower_isSymm (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) : ∀ (k : ℕ) (x : M), BilinForm.IsSymm (g.ricciPower cov k x)
  | 0, x => g.symm x
  | 1, x => ⟨hcov.ricciTensor_comm ht x⟩
  | k + 2, x => by
    have ih := hcov.ricciPower_isSymm ht (k + 1) x
    have hQ : ∀ (m : ℕ) (a b : TangentSpace I x),
        g.ricciPower cov m x (g.ricciOp cov x a) b =
          g.ricciPower cov m x a (g.ricciOp cov x b) := by
      intro m; induction m with
      | zero =>
        intro a b
        simp only [ricciPower_zero, ContinuousLinearMap.toBilinForm_apply, g.ricciOp_def]
        exact LinearMap.BilinForm.apply_metricOp_comm (g.symm x) (g.nondegenerate x)
          ⟨hcov.ricciTensor_comm ht x⟩ a b
      | succ m ihm =>
        intro a b; rw [hcov.ricciPower_succ ht m x]
        exact ihm a (g.ricciOp cov x b)
    exact ⟨fun u v ↦ by
      rw [ricciPower_succ_succ, LinearMap.BilinForm.compRight_apply,
        LinearMap.BilinForm.compRight_apply, ih.eq u, hQ (k + 1) v u]⟩

/-- Every Einstein space `(g, cov)` with constant `c` is an `Ein(2)` space. -/
theorem IsEinsteinWith.isEin2 {c : ℝ} (hc : g.IsEinsteinWith cov c) : g.IsEin2 cov := by
  rw [isEinsteinWith_iff] at hc
  refine ⟨fun _ ↦ 0, fun _ ↦ -c, fun x ↦ ?_⟩
  have hQ : g.ricciOp cov x = c • LinearMap.id := by
    rw [g.ricciOp_def, hc x, LinearMap.BilinForm.metricOp_smul, LinearMap.BilinForm.metricOp_self]
  ext u v
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    g.ricciPower_two_apply cov x u v, hc x, hQ]
  simp only [LinearMap.smul_apply, LinearMap.zero_apply, LinearMap.id_apply, map_smul,
    _root_.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]; ring

/-- Every Roter-type manifold is of generalized Roter type. -/
theorem IsRoterType.isGeneralizedRoterType (h : g.IsRoterType cov) :
    g.IsGeneralizedRoterType cov := by
  obtain ⟨b₁, b₂, b₃, hb⟩ := h
  exact ⟨0, 0, 0, b₁, b₂, b₃, fun x ↦ by simp [hb x]⟩

/-- Every quasi-Einstein manifold is Chaki generalized quasi-Einstein. -/
theorem IsQuasiEinstein.isChakiGeneralizedQuasiEinstein (h : g.IsQuasiEinstein cov) :
    g.IsChakiGeneralizedQuasiEinstein cov := by
  obtain ⟨α, β, Γ, hΓ⟩ := h
  exact ⟨α, β, 0, Γ, fun _ ↦ 0, fun x ↦ by simp, fun x ↦ by simp [hΓ x]⟩

/-- Every quasi-Einstein manifold is orthogonal generalized quasi-Einstein. -/
theorem IsQuasiEinstein.isOrthogonalGeneralizedQuasiEinstein (h : g.IsQuasiEinstein cov) :
    g.IsOrthogonalGeneralizedQuasiEinstein cov := by
  obtain ⟨α, β, Γ, hΓ⟩ := h
  exact ⟨α, β, 0, Γ, fun _ ↦ 0, fun x ↦ by simp, fun x ↦ by simp [hΓ x]⟩

end RicciRoterImplications
end IndefiniteCurvatureTensors

section BilinCompatibility
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Global Mantica–Molinari compatibility of a `(0, 2)` field `ν` with a `(0, 4)` field `Z`. -/
def IsCompatibleBilin04 (ν : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ x : M, LinearMap.BilinForm.IsCompatibleEndo04
    ((g x).toBilinForm.metricOp (g.nondegenerate x) (ν x)) (Z x)

theorem isCompatibleBilin04_def (ν : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    g.IsCompatibleBilin04 ν Z ↔ ∀ x : M, LinearMap.BilinForm.IsCompatibleEndo04
      ((g x).toBilinForm.metricOp (g.nondegenerate x) (ν x)) (Z x) := by rfl

@[simp, grind =] theorem isCompatibleBilin04_iff
    (ν : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    g.IsCompatibleBilin04 ν Z ↔ ∀ x : M, LinearMap.BilinForm.IsCompatibleEndo04
      ((g x).toBilinForm.metricOp (g.nondegenerate x) (ν x)) (Z x) := by rfl

/-- First-pair global Mantica–Molinari compatibility of `ν` with `Z`. -/
def IsFirstPairCompatibleBilin04 (ν : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ x : M, LinearMap.BilinForm.IsFirstPairCompatibleEndo04
    ((g x).toBilinForm.metricOp (g.nondegenerate x) (ν x)) (Z x)

theorem isFirstPairCompatibleBilin04_def (ν : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    g.IsFirstPairCompatibleBilin04 ν Z ↔ ∀ x : M, LinearMap.BilinForm.IsFirstPairCompatibleEndo04
      ((g x).toBilinForm.metricOp (g.nondegenerate x) (ν x)) (Z x) := by rfl

@[simp, grind =] theorem isFirstPairCompatibleBilin04_iff
    (ν : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    g.IsFirstPairCompatibleBilin04 ν Z ↔ ∀ x : M, LinearMap.BilinForm.IsFirstPairCompatibleEndo04
      ((g x).toBilinForm.metricOp (g.nondegenerate x) (ν x)) (Z x) := by rfl

/-- Equivalence of `IsCompatibleBilin04` and `IsFirstPairCompatibleBilin04` under pair interchange.
-/
theorem isCompatibleBilin04_iff_isFirstPairCompatibleBilin04
    {Z : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ}
    (hpair : ∀ x a b c d, Z x a b c d = Z x c d a b)
    (ν : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    g.IsCompatibleBilin04 ν Z ↔ g.IsFirstPairCompatibleBilin04 ν Z :=
  forall_congr' fun x ↦
    LinearMap.BilinForm.isCompatibleEndo04_iff_isFirstPairCompatibleEndo04 (hpair x) _

end BilinCompatibility

/-! ### 6. Non-Vacuity Benchmarks on 3D Minkowski Space -/

section MinkowskiPseudosymmetryWitnesses
open TauCeti.Manifold

private lemma curvatureTensor_minkowskiMetric3 (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiMetric3.leviCivitaConnection.curvatureTensor x = 0 := by
  let cov₀ := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  have hflat : minkowskiMetric3.IsLeviCivitaConnection cov₀ :=
    ⟨isMetricCompatible_iff_derivBilinearTensor_eq_zero.2
      ((isParallelBilin_iff_derivBilinearTensor_eq_zero _ _).1
        minkowskiMetric3_parallelBilin_witnesses.1),
      torsion_leviCivitaConnection_eq_zero _⟩
  have hlc := minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection
  have hcurv : minkowskiMetric3.leviCivitaConnection.curvatureTensor x =
      cov₀.curvatureTensor x := by
    ext u v w
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞ u
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞ v
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) ∞ w
    rw [minkowskiMetric3.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
      cov₀.curvatureTensor_apply x hX hY hZ, curvatureOperator_apply, curvatureOperator_apply]
    have hYZ := funext fun y ↦ hlc.uniqueness hflat (hZ.mdifferentiableAt (by simp)) (Y y)
    have hXZ := funext fun y ↦ hlc.uniqueness hflat (hZ.mdifferentiableAt (by simp)) (X y)
    rw [hYZ, hXZ,
      hlc.uniqueness hflat ((cov₀.contMDiff_apply hY hZ).mdifferentiableAt (by simp)) (X x),
      hlc.uniqueness hflat ((cov₀.contMDiff_apply hX hZ).mdifferentiableAt (by simp)) (Y x),
      hlc.uniqueness hflat (hZ.mdifferentiableAt (by simp)) (VectorField.mlieBracket _ X Y x)]
  rw [hcurv]; exact curvatureTensor_leviCivitaConnection_model_space x

/-- Flat 3D Minkowski space has identically vanishing `concircularTensor`. -/
@[simp] theorem concircularTensor_minkowskiMetric3 (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiMetric3.concircularTensor minkowskiMetric3.leviCivitaConnection x = 0 :=
  minkowskiMetric3.concircularTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_minkowskiMetric3 x)

/-- Flat 3D Minkowski space has identically vanishing `conharmonicTensor`. -/
@[simp] theorem conharmonicTensor_minkowskiMetric3 (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiMetric3.conharmonicTensor minkowskiMetric3.leviCivitaConnection x = 0 :=
  minkowskiMetric3.conharmonicTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_minkowskiMetric3 x)

/-- Flat 3D Minkowski space has identically vanishing lowered `projectiveTensor`. -/
@[simp] theorem projectiveTensor_minkowskiMetric3 (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiMetric3.projectiveTensor minkowskiMetric3.leviCivitaConnection x = 0 :=
  minkowskiMetric3.projectiveTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_minkowskiMetric3 x)

/-- Flat 3D Minkowski space is an `Ein(2)` pseudo-Riemannian manifold. -/
theorem isEin2_minkowskiMetric3 :
    minkowskiMetric3.IsEin2 minkowskiMetric3.leviCivitaConnection :=
  isEinsteinWith_minkowskiMetric3.isEin2

/-- Flat 3D Minkowski space is a Roter-type pseudo-Riemannian manifold. -/
theorem isRoterType_minkowskiMetric3 :
    minkowskiMetric3.IsRoterType minkowskiMetric3.leviCivitaConnection :=
  ⟨0, 0, 0, fun x ↦ by ext; simp [curvatureTensor_minkowskiMetric3 x]⟩

end MinkowskiPseudosymmetryWitnesses
end TauCeti.Manifold.ContMDiffNondegenerateMetric
