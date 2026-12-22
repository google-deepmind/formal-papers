module

public import PaperLib.Algebra.NonAssociative.JacobiJordan.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Low-Degree Zigzag Cohomology and Antiderivations of Jacobi–Jordan Algebras

This module formalizes the low-degree zigzag cochain complex of Baklouti, Benayadi, Makhlouf, and
Mansour for a Jacobi–Jordan `R`-algebra `A` with coefficients in a representation `(V, ρ)`:

1. **Zigzag differentials in degrees `0`, `1`, and `2`**: `d⁰`, `δ⁰ : V →ₗ[R] (A →ₗ[R] V)`,
   `d¹`, `δ¹ : (A →ₗ[R] V) →ₗ[R] (A →ₗ[R] A →ₗ[R] V)`, and
   `d² : (A →ₗ[R] A →ₗ[R] V) →ₗ[R] (A →ₗ[R] A →ₗ[R] A →ₗ[R] V)`, together with symmetry of
   `d¹ f` and `δ¹ g` and the cochain identities `d¹ ∘ δ⁰ = 0` and `d² ∘ δ¹ = 0`.
2. **Antiderivations and inner antiderivations**: `JacobiJordan.IsAntiderivation`
   (`η (x * y) = -ρ x (η y) - ρ y (η x)`), the inner antiderivation map
   `JacobiJordan.innerAntiderivation v = (x ↦ ρ x v)`, and the cocycle/coboundary submodules
   `zigzagCocycleZero`, `zigzagCocycleOne`, `zigzagCoboundaryOne`, `ZigzagHZero`, and `ZigzagHOne`.

## Main declarations

- `JacobiJordan.zigzagD0`, `JacobiJordan.zigzagDelta0`, `JacobiJordan.zigzagD1`,
  `JacobiJordan.zigzagDelta1`, `JacobiJordan.zigzagD2`
- `JacobiJordan.zigzagD1_comp_zigzagDelta0`, `JacobiJordan.zigzagD2_comp_zigzagDelta1`
- `JacobiJordan.IsAntiderivation`, `JacobiJordan.innerAntiderivation`,
  `JacobiJordan.isAntiderivation_innerAntiderivation`
- `JacobiJordan.zigzagCocycleZero`, `JacobiJordan.zigzagCocycleOne`,
  `JacobiJordan.zigzagCoboundaryOne`, `JacobiJordan.ZigzagHZero`, `JacobiJordan.ZigzagHOne`

## References

* Jules Anitchéou, Sylvain Attan, *Representations of weighted Rota-Baxter Jacobi-Jordan
  algebras*, arXiv:2508.09394 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace JacobiJordan

section Differentials

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Degree-`0` differential `d⁰ : V →ₗ[R] (A →ₗ[R] V)` given by `d⁰(v)(x) = ρ(x)(v)`. -/
@[expose] def zigzagD0 (ρ : A →ₗ[R] Module.End R V) : V →ₗ[R] (A →ₗ[R] V) where
  toFun v :=
    { toFun := fun x ↦ ρ x v
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  map_add' v w := by ext x; simp
  map_smul' r v := by ext x; simp

@[simp, grind =]
theorem zigzagD0_apply (ρ : A →ₗ[R] Module.End R V) (v : V) (x : A) :
    zigzagD0 ρ v x = ρ x v :=
  rfl

/-- Degree-`0` alternating differential `δ⁰ : V →ₗ[R] (A →ₗ[R] V)` given by `δ⁰(v)(x) = ρ(x)(v)`. -/
@[expose] def zigzagDelta0 (ρ : A →ₗ[R] Module.End R V) : V →ₗ[R] (A →ₗ[R] V) :=
  zigzagD0 ρ

@[simp, grind =]
theorem zigzagDelta0_apply (ρ : A →ₗ[R] Module.End R V) (v : V) (x : A) :
    zigzagDelta0 ρ v x = ρ x v :=
  rfl

section HigherDifferentials

variable [SMulCommClass R A A] [IsScalarTower R A A]

/-- Degree-`1` symmetric differential `d¹ : (A →ₗ[R] V) →ₗ[R] (A →ₗ[R] A →ₗ[R] V)` given by
`d¹(f)(x, y) = ρ(x)(f y) + ρ(y)(f x) + f(x * y)`. -/
@[expose] def zigzagD1 (ρ : A →ₗ[R] Module.End R V) : (A →ₗ[R] V) →ₗ[R] (A →ₗ[R] A →ₗ[R] V) where
  toFun f := LinearMap.mk₂ R (fun x y ↦ ρ x (f y) + ρ y (f x) + f (x * y))
    (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply, add_mul]; abel)
    (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_add])
    (fun x y₁ y₂ ↦ by simp only [map_add, LinearMap.add_apply, mul_add]; abel)
    (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_add])
  map_add' f g := by ext x y; simp only [LinearMap.add_apply, LinearMap.mk₂_apply, map_add]; abel
  map_smul' r f := by
    ext x y
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, map_smul, smul_add, RingHom.id_apply]

@[simp, grind =]
theorem zigzagD1_apply (ρ : A →ₗ[R] Module.End R V) (f : A →ₗ[R] V) (x y : A) :
    zigzagD1 ρ f x y = ρ x (f y) + ρ y (f x) + f (x * y) :=
  rfl

/-- Symmetry of `zigzagD1 ρ f` in its two arguments. -/
theorem zigzagD1_symm (ρ : A →ₗ[R] Module.End R V) (f : A →ₗ[R] V) (x y : A) :
    zigzagD1 ρ f x y = zigzagD1 ρ f y x := by
  simp only [zigzagD1_apply, mul_comm x y]
  abel

/-- Degree-`1` alternating differential `δ¹ : (A →ₗ[R] V) →ₗ[R] (A →ₗ[R] A →ₗ[R] V)` given by
`δ¹(g)(x, y) = ρ(x)(g y) + ρ(y)(g x) - g(x * y)`. -/
@[expose] def zigzagDelta1 (ρ : A →ₗ[R] Module.End R V) :
    (A →ₗ[R] V) →ₗ[R] (A →ₗ[R] A →ₗ[R] V) where
  toFun g := LinearMap.mk₂ R (fun x y ↦ ρ x (g y) + ρ y (g x) - g (x * y))
    (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply, add_mul]; abel)
    (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_add, smul_sub])
    (fun x y₁ y₂ ↦ by simp only [map_add, LinearMap.add_apply, mul_add]; abel)
    (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_add, smul_sub])
  map_add' f g := by ext x y; simp only [LinearMap.add_apply, LinearMap.mk₂_apply, map_add]; abel
  map_smul' r f := by
    ext x y
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, map_smul, smul_add, smul_sub,
      RingHom.id_apply]

@[simp, grind =]
theorem zigzagDelta1_apply (ρ : A →ₗ[R] Module.End R V) (g : A →ₗ[R] V) (x y : A) :
    zigzagDelta1 ρ g x y = ρ x (g y) + ρ y (g x) - g (x * y) :=
  rfl

/-- Symmetry of `zigzagDelta1 ρ g` in its two arguments. -/
theorem zigzagDelta1_symm (ρ : A →ₗ[R] Module.End R V) (g : A →ₗ[R] V) (x y : A) :
    zigzagDelta1 ρ g x y = zigzagDelta1 ρ g y x := by
  simp only [zigzagDelta1_apply, mul_comm x y]
  abel

/-- Degree-`2` zigzag differential `d²` mapping 2-cochains to 3-cochains. -/
@[expose] def zigzagD2 (ρ : A →ₗ[R] Module.End R V) :
    (A →ₗ[R] A →ₗ[R] V) →ₗ[R] (A →ₗ[R] A →ₗ[R] A →ₗ[R] V) where
  toFun f :=
    { toFun := fun x ↦ LinearMap.mk₂ R
        (fun y z ↦ ρ x (f y z) + ρ y (f x z) + ρ z (f x y) +
          f (x * y) z + f (x * z) y + f (y * z) x)
        (fun y₁ y₂ z ↦ by
          simp only [map_add, LinearMap.add_apply, add_mul, mul_add]
          abel)
        (fun r y z ↦ by
          simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc, smul_add])
        (fun y z₁ z₂ ↦ by
          simp only [map_add, LinearMap.add_apply, mul_add]
          abel)
        (fun r y z ↦ by
          simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_add])
      map_add' := fun x₁ x₂ ↦ by
        ext y z
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, map_add, add_mul]
        abel
      map_smul' := fun r x ↦ by
        ext y z
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, map_smul, smul_mul_assoc, smul_add,
          RingHom.id_apply] }
  map_add' f g := by
    ext x y z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, LinearMap.add_apply, map_add]
    abel
  map_smul' r f := by
    ext x y z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, LinearMap.smul_apply,
      map_smul, smul_add, RingHom.id_apply]

@[simp, grind =]
theorem zigzagD2_apply (ρ : A →ₗ[R] Module.End R V) (f : A →ₗ[R] A →ₗ[R] V) (x y z : A) :
    zigzagD2 ρ f x y z =
      ρ x (f y z) + ρ y (f x z) + ρ z (f x y) +
        f (x * y) z + f (x * z) y + f (y * z) x :=
  rfl

/-- Zigzag complex identity `d¹ ∘ δ⁰ = 0` for any representation `(V, ρ)` of `A`. -/
theorem zigzagD1_comp_zigzagDelta0 {ρ : A →ₗ[R] Module.End R V} (hρ : IsRep ρ) :
    (zigzagD1 ρ).comp (zigzagDelta0 ρ) = 0 := by
  ext v x y
  simp only [LinearMap.comp_apply, zigzagD1_apply, zigzagDelta0_apply, LinearMap.zero_apply]
  have hxy := (isRep_iff ρ).mp hρ x y v
  rw [hxy]
  abel

/-- Zigzag complex identity `d¹ ∘ d⁰ = 0` for any representation `(V, ρ)` of `A`. -/
theorem zigzagD1_comp_zigzagD0 {ρ : A →ₗ[R] Module.End R V} (hρ : IsRep ρ) :
    (zigzagD1 ρ).comp (zigzagD0 ρ) = 0 :=
  zigzagD1_comp_zigzagDelta0 hρ

/-- Zigzag complex identity `d² ∘ δ¹ = 0` for any representation `(V, ρ)` of a Jacobi–Jordan
algebra `A`. -/
theorem zigzagD2_comp_zigzagDelta1 [IsJacobiJordan A] {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsRep ρ) : (zigzagD2 ρ).comp (zigzagDelta1 ρ) = 0 := by
  ext g x y z
  simp only [LinearMap.comp_apply, zigzagD2_apply, zigzagDelta1_apply, map_add, map_sub,
    LinearMap.zero_apply]
  have hrep := (isRep_iff ρ).mp hρ
  have hxy := hrep x y (g z)
  have hxz := hrep x z (g y)
  have hyz := hrep y z (g x)
  have hjac : g ((x * y) * z + (y * z) * x + (z * x) * y) = 0 := by
    rw [IsJacobiJordan.jacobi x y z, map_zero]
  simp only [map_add] at hjac
  have hzx : z * x = x * z := mul_comm z x
  rw [hzx] at hjac
  calc ρ x (ρ y (g z)) + ρ x (ρ z (g y)) - ρ x (g (y * z)) +
        (ρ y (ρ x (g z)) + ρ y (ρ z (g x)) - ρ y (g (x * z))) +
        (ρ z (ρ x (g y)) + ρ z (ρ y (g x)) - ρ z (g (x * y))) +
        (ρ (x * y) (g z) + ρ z (g (x * y)) - g ((x * y) * z)) +
        (ρ (x * z) (g y) + ρ y (g (x * z)) - g ((x * z) * y)) +
        (ρ (y * z) (g x) + ρ x (g (y * z)) - g ((y * z) * x))
      = (ρ (x * y) (g z) + ρ x (ρ y (g z)) + ρ y (ρ x (g z))) +
        (ρ (x * z) (g y) + ρ x (ρ z (g y)) + ρ z (ρ x (g y))) +
        (ρ (y * z) (g x) + ρ y (ρ z (g x)) + ρ z (ρ y (g x))) -
        (g ((x * y) * z) + g ((y * z) * x) + g ((x * z) * y)) := by abel
    _ = 0 := by rw [hxy, hxz, hyz, hjac]; abel

end HigherDifferentials

end Differentials

/-! ### 2. Antiderivations, cocycles, coboundaries, and low-degree cohomology -/

section Antiderivations

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- An `R`-linear map `η : A →ₗ[R] V` is an *antiderivation* of `A` with values in `(V, ρ)` if
`η (x * y) = -ρ x (η y) - ρ y (η x)` for all `x, y ∈ A`. -/
@[expose] def IsAntiderivation (ρ : A →ₗ[R] Module.End R V) (η : A →ₗ[R] V) : Prop :=
  ∀ x y : A, η (x * y) = -ρ x (η y) - ρ y (η x)

/-- Characterizing equivalence for `JacobiJordan.IsAntiderivation`. -/
theorem isAntiderivation_def (ρ : A →ₗ[R] Module.End R V) (η : A →ₗ[R] V) :
    IsAntiderivation ρ η ↔ ∀ x y : A, η (x * y) = -ρ x (η y) - ρ y (η x) :=
  Iff.rfl

/-- An `R`-linear map `η : A →ₗ[R] V` is an antiderivation if and only if `zigzagD1 ρ η = 0`. -/
theorem isAntiderivation_iff_zigzagD1_eq_zero [SMulCommClass R A A] [IsScalarTower R A A]
    (ρ : A →ₗ[R] Module.End R V) (η : A →ₗ[R] V) :
    IsAntiderivation ρ η ↔ zigzagD1 ρ η = 0 := by
  refine ⟨fun h ↦ LinearMap.ext₂ fun x y ↦ ?_, fun h x y ↦ ?_⟩
  · simp only [zigzagD1_apply, h x y, LinearMap.zero_apply]
    abel
  · have hxy := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    simp only [zigzagD1_apply, LinearMap.zero_apply] at hxy
    calc η (x * y)
        = (ρ x (η y) + ρ y (η x) + η (x * y)) - ρ x (η y) - ρ y (η x) := by abel
      _ = -ρ x (η y) - ρ y (η x) := by rw [hxy]; abel

/-- The inner antiderivation `x ↦ ρ x v` associated to `v ∈ V`. -/
@[expose] def innerAntiderivation (ρ : A →ₗ[R] Module.End R V) (v : V) : A →ₗ[R] V :=
  zigzagDelta0 ρ v

@[simp, grind =]
theorem innerAntiderivation_apply (ρ : A →ₗ[R] Module.End R V) (v : V) (x : A) :
    innerAntiderivation ρ v x = ρ x v :=
  rfl

/-- Every inner antiderivation `innerAntiderivation ρ v` is an antiderivation when `(V, ρ)` is a
representation of `A`. -/
theorem isAntiderivation_innerAntiderivation {ρ : A →ₗ[R] Module.End R V} (hρ : IsRep ρ)
    (v : V) : IsAntiderivation ρ (innerAntiderivation ρ v) :=
  fun x y ↦ (isRep_iff ρ).mp hρ x y v

/-- The `0`-cocycle submodule `Z⁰(A, V) = ker(d⁰)`. -/
@[expose] def zigzagCocycleZero (ρ : A →ₗ[R] Module.End R V) : Submodule R V :=
  LinearMap.ker (zigzagD0 ρ)

/-- The `1`-cocycle submodule `Z¹(A, V) = ker(d¹)` of antiderivations. -/
@[expose] def zigzagCocycleOne [SMulCommClass R A A] [IsScalarTower R A A]
    (ρ : A →ₗ[R] Module.End R V) : Submodule R (A →ₗ[R] V) :=
  LinearMap.ker (zigzagD1 ρ)

/-- Membership in `zigzagCocycleOne ρ` is equivalent to `IsAntiderivation ρ`. -/
@[simp, grind =]
theorem mem_zigzagCocycleOne_iff [SMulCommClass R A A] [IsScalarTower R A A]
    (ρ : A →ₗ[R] Module.End R V) (η : A →ₗ[R] V) :
    η ∈ zigzagCocycleOne ρ ↔ IsAntiderivation ρ η := by
  simp [zigzagCocycleOne, isAntiderivation_iff_zigzagD1_eq_zero]

/-- The `1`-coboundary submodule `B¹(A, V) = range(δ⁰)` of inner antiderivations. -/
@[expose] def zigzagCoboundaryOne (ρ : A →ₗ[R] Module.End R V) : Submodule R (A →ₗ[R] V) :=
  LinearMap.range (zigzagDelta0 ρ)

/-- Every `1`-coboundary is a `1`-cocycle when `(V, ρ)` is a representation of `A`. -/
theorem zigzagCoboundaryOne_le_zigzagCocycleOne [SMulCommClass R A A] [IsScalarTower R A A]
    {ρ : A →ₗ[R] Module.End R V} (hρ : IsRep ρ) :
    zigzagCoboundaryOne ρ ≤ zigzagCocycleOne ρ := by
  rintro _ ⟨v, rfl⟩
  exact (mem_zigzagCocycleOne_iff ρ _).mpr (isAntiderivation_innerAntiderivation hρ v)

/-- Degree-`0` zigzag cohomology `H⁰(A, V) = ker(d⁰)`. -/
abbrev ZigzagHZero (ρ : A →ₗ[R] Module.End R V) : Type _ :=
  zigzagCocycleZero ρ

/-- Degree-`1` zigzag cohomology `H¹(A, V) = Z¹(A, V) / B¹(A, V)`. -/
abbrev ZigzagHOne [SMulCommClass R A A] [IsScalarTower R A A]
    (ρ : A →ₗ[R] Module.End R V) : Type _ :=
  (zigzagCocycleOne ρ) ⧸ (Submodule.comap (zigzagCocycleOne ρ).subtype (zigzagCoboundaryOne ρ))

end Antiderivations

end JacobiJordan
