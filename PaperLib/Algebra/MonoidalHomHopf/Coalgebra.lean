module

public import PaperLib.Algebra.MonoidalHomHopf.Basic

/-!
# Monoidal Hom-Coalgebras and Hom-Linear Convolution

Foundational theory of monoidal Hom-coalgebras and convolution of Hom-linear maps over a
commutative ring `R`, following Caenepeel–Goyvaerts ("Monoidal Hom-Hopf algebras", 2011):

1. **Monoidal Hom-coalgebras (`MonoidalHomCoalgebra`)**: Hom-modules `(C, γ)` equipped with
   Hom-linear comultiplication `comul` and counit `counit` satisfying shifted Hom-coassociativity
   `(twistInv ⊗ comul) ∘ comul = assoc ∘ (comul ⊗ twistInv) ∘ comul` and shifted counitality
   `(ε ⊗ id) ∘ comul = twistInv = (id ⊗ ε) ∘ comul`, the kernel Hom-submodule `LinearMap.ker
   counit`, base Hom-coalgebra `R`, and tensor product `C ⊗[R] D`.
2. **Convolution (`convMul`, `convOne`, `convMul_assoc_hom`)**: the convolution Hom-algebra on
   `C →ₗ[R] A` for a Hom-coalgebra `C` and Hom-algebra `A`, including associativity and uniqueness
   of two-sided convolution inverses for Hom-linear maps (`eq_of_convMul_eq_convOne`).

## Main declarations

- `MonoidalHom.MonoidalHomCoalgebra`, `MonoidalHom.comul`, `MonoidalHom.counit`,
  `MonoidalHom.isHomMap_comul`, `MonoidalHom.isHomMap_counit`,
  `MonoidalHom.isHomSubmodule_kerCounit`, `MonoidalHom.instMonoidalHomCoalgebraBase`,
  `MonoidalHom.instMonoidalHomCoalgebraTensorProduct`.
- `MonoidalHom.convMul`, `MonoidalHom.convOne`, `MonoidalHom.convTwist`,
  `MonoidalHom.convMul_convOne_left`, `MonoidalHom.convMul_convOne_right`,
  `MonoidalHom.convMul_assoc_hom`, `MonoidalHom.eq_of_convMul_eq_convOne`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace MonoidalHom

/-! ### 1. Monoidal Hom-coalgebras -/

/-- A monoidal Hom-coalgebra over `R` is a Hom-module `(C, γ)` equipped with `comul` and
`counit` forming a comonoid object in the monoidal category of Hom-modules. -/
class MonoidalHomCoalgebra (R : Type*) [CommRing R] (C : Type*) [AddCommGroup C] [Module R C]
    extends HomModule R C where
  /-- The Hom-comultiplication `C →ₗ[R] C ⊗[R] C`. -/
  comul : C →ₗ[R] C ⊗[R] C
  /-- The Hom-counit `C →ₗ[R] R`. -/
  counit : C →ₗ[R] R
  /-- Compatibility of `comul` with `twist`. -/
  comul_twist :
    comul.comp (HomModule.twist (R := R) (M := C)).toLinearMap =
      (TensorProduct.map (HomModule.twist (R := R) (M := C)).toLinearMap
        (HomModule.twist (R := R) (M := C)).toLinearMap).comp comul
  /-- Invariance of `counit` under `twist`. -/
  counit_twist : counit.comp (HomModule.twist (R := R) (M := C)).toLinearMap = counit
  /-- Shifted Hom-coassociativity:
  `(twistInv ⊗ comul) ∘ comul = assoc ∘ (comul ⊗ twistInv) ∘ comul`. -/
  hom_coassoc :
    (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap comul).comp comul =
      (TensorProduct.assoc R C C C).toLinearMap.comp
        ((TensorProduct.map comul (twistInv (R := R) (M := C)).toLinearMap).comp comul)
  /-- Left Hom-counitality: `(counit ⊗ id) ∘ comul = twistInv`. -/
  counit_comul_left :
    (TensorProduct.lid R C).toLinearMap.comp
        ((TensorProduct.map counit (LinearMap.id (R := R) (M := C))).comp comul) =
      (twistInv (R := R) (M := C)).toLinearMap
  /-- Right Hom-counitality: `(id ⊗ counit) ∘ comul = twistInv`. -/
  counit_comul_right :
    (TensorProduct.rid R C).toLinearMap.comp
        ((TensorProduct.map (LinearMap.id (R := R) (M := C)) counit).comp comul) =
      (twistInv (R := R) (M := C)).toLinearMap

export MonoidalHomCoalgebra (comul counit)

section MonoidalHomCoalgebraSingle

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]

/-- The comultiplication `comul` is a Hom-linear map. -/
theorem isHomMap_comul : IsHomMap (comul (R := R) (C := C)) :=
  MonoidalHomCoalgebra.comul_twist

/-- `comul` commutes with `twistInv`. -/
theorem comul_twistInv :
    (comul (R := R) (C := C)).comp (twistInv (R := R) (M := C)).toLinearMap =
      (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap
        (twistInv (R := R) (M := C)).toLinearMap).comp (comul (R := R) (C := C)) :=
  isHomMap_twistInv isHomMap_comul

/-- The counit `counit` is a Hom-linear map (since `twist` on `R` is `id`). -/
theorem isHomMap_counit : IsHomMap (counit (R := R) (C := C)) :=
  MonoidalHomCoalgebra.counit_twist

@[simp]
theorem counit_twist_apply (c : C) : counit (R := R) (twist (R := R) c) = counit (R := R) c :=
  DFunLike.congr_fun (MonoidalHomCoalgebra.counit_twist (R := R) (C := C)) c

@[simp]
theorem counit_twistInv_apply (c : C) :
    counit (R := R) (twistInv (R := R) c) = counit (R := R) c :=
  (isHomMap_counit (R := R) (C := C)).map_twistInv c

/-- The kernel `LinearMap.ker (counit (R := R) (C := C))` is a Hom-submodule of `C`. -/
instance isHomSubmodule_kerCounit : IsHomSubmodule R (LinearMap.ker (counit (R := R) (C := C))) :=
  isHomSubmodule_ker (isHomMap_counit (R := R) (C := C))

/-- Elementwise Hom-coassociativity. -/
theorem hom_coassoc_apply (c : C) :
    (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap (comul (R := R))).comp
        (comul (R := R)) c =
      (TensorProduct.assoc R C C C).toLinearMap
        ((TensorProduct.map (comul (R := R)) (twistInv (R := R) (M := C)).toLinearMap)
          (comul (R := R) c)) :=
  DFunLike.congr_fun (MonoidalHomCoalgebra.hom_coassoc (R := R) (C := C)) c

end MonoidalHomCoalgebraSingle

section MonoidalHomCoalgebraBase

variable {R : Type*} [CommRing R]

/-- The base ring `R` as a monoidal Hom-coalgebra (`comul r = 1 ⊗ₜ r`, `counit = id`). -/
instance instMonoidalHomCoalgebraBase : MonoidalHomCoalgebra R R where
  comul := TensorProduct.mk R R R 1
  counit := LinearMap.id
  comul_twist := by ext; simp
  counit_twist := rfl
  hom_coassoc := by ext; simp
  counit_comul_left := by ext; simp
  counit_comul_right := by ext; simp

@[simp]
theorem comul_base (r : R) : comul (R := R) r = (1 : R) ⊗ₜ[R] r := rfl

@[simp]
theorem counit_base (r : R) : counit (R := R) r = r := rfl

end MonoidalHomCoalgebraBase

section MonoidalHomCoalgebraTensor

variable {R C D : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
  [AddCommGroup D] [Module R D] [MonoidalHomCoalgebra R D]

/-- Tensor product of two monoidal Hom-coalgebras `(C, γ)` and `(D, δ)`. -/
instance instMonoidalHomCoalgebraTensorProduct : MonoidalHomCoalgebra R (C ⊗[R] D) where
  comul := (TensorProduct.tensorTensorTensorComm R C C D D).toLinearMap.comp
    (TensorProduct.map (comul (R := R) (C := C)) (comul (R := R) (C := D)))
  counit := (TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map (counit (R := R) (C := C)) (counit (R := R) (C := D)))
  comul_twist := by
    apply TensorProduct.ext'
    intro c d
    have hc := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := C)) c
    have hd := DFunLike.congr_fun (MonoidalHomCoalgebra.comul_twist (R := R) (C := D)) d
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, twist_tmul,
        TensorProduct.map_tmul]
      at hc hd ⊢
    rw [hc, hd]
    have h_comm :
        (TensorProduct.tensorTensorTensorComm R C C D D).toLinearMap.comp
          (TensorProduct.map (TensorProduct.map (twist (R := R) (M := C)).toLinearMap
              (twist (R := R) (M := C)).toLinearMap)
            (TensorProduct.map (twist (R := R) (M := D)).toLinearMap
              (twist (R := R) (M := D)).toLinearMap)) =
          (TensorProduct.map
              (TensorProduct.map (twist (R := R) (M := C)).toLinearMap
                (twist (R := R) (M := D)).toLinearMap)
              (TensorProduct.map (twist (R := R) (M := C)).toLinearMap
                (twist (R := R) (M := D)).toLinearMap)).comp
            (TensorProduct.tensorTensorTensorComm R C C D D).toLinearMap := by
      apply TensorProduct.ext'
      intro cc dd
      induction cc using TensorProduct.inductionOn with
      | tmul c₁ c₂ =>
        induction dd using TensorProduct.inductionOn with
        | tmul d₁ d₂ => rfl
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [TensorProduct.tmul_add, map_add] at hy₁ hy₂ ⊢
          rw [hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [TensorProduct.add_tmul, map_add] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]
    exact DFunLike.congr_fun h_comm (comul (R := R) c ⊗ₜ[R] comul (R := R) d)
  counit_twist := by
    apply TensorProduct.ext'
    intro c d
    simp
  hom_coassoc := by
    apply TensorProduct.ext'
    intro c d
    have hc := DFunLike.congr_fun (MonoidalHomCoalgebra.hom_coassoc (R := R) (C := C)) c
    have hd := DFunLike.congr_fun (MonoidalHomCoalgebra.hom_coassoc (R := R) (C := D)) d
    let T4 := (TensorProduct.tensorTensorTensorComm R C C D D).toLinearMap
    let ΔCD := T4.comp (TensorProduct.map (comul (R := R) (C := C)) (comul (R := R) (C := D)))
    let S₁ : (C ⊗[R] (C ⊗[R] C)) ⊗[R] (D ⊗[R] (D ⊗[R] D)) →ₗ[R]
        (C ⊗[R] D) ⊗[R] ((C ⊗[R] D) ⊗[R] (C ⊗[R] D)) :=
      (TensorProduct.map LinearMap.id T4).comp
        (TensorProduct.tensorTensorTensorComm R C (C ⊗[R] C) D (D ⊗[R] D)).toLinearMap
    let L₀ : (C ⊗[R] C) ⊗[R] (D ⊗[R] D) →ₗ[R]
        (C ⊗[R] D) ⊗[R] ((C ⊗[R] D) ⊗[R] (C ⊗[R] D)) :=
      (TensorProduct.map (twistInv (R := R) (M := C ⊗[R] D)).toLinearMap ΔCD).comp T4
    let R₀ : (C ⊗[R] C) ⊗[R] (D ⊗[R] D) →ₗ[R]
        (C ⊗[R] D) ⊗[R] ((C ⊗[R] D) ⊗[R] (C ⊗[R] D)) :=
      (TensorProduct.assoc R (C ⊗[R] D) (C ⊗[R] D) (C ⊗[R] D)).toLinearMap.comp
        ((TensorProduct.map ΔCD (twistInv (R := R) (M := C ⊗[R] D)).toLinearMap).comp T4)
    have hL₀ : L₀ = S₁.comp (TensorProduct.map
        (TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap (comul (R := R) (C := C)))
        (TensorProduct.map (twistInv (R := R) (M := D)).toLinearMap
          (comul (R := R) (C := D)))) := by
      apply TensorProduct.ext'
      intro cc dd
      induction cc using TensorProduct.inductionOn with
      | tmul c₁ c₂ =>
        induction dd using TensorProduct.inductionOn with
        | tmul d₁ d₂ =>
          simp only [L₀, S₁, ΔCD, T4, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, twistInv_tmul]
          generalize comul (R := R) c₂ = cc₂
          generalize comul (R := R) d₂ = dd₂
          induction cc₂ using TensorProduct.inductionOn with
          | tmul c₂₁ c₂₂ =>
            induction dd₂ using TensorProduct.inductionOn with
            | tmul d₂₁ d₂₂ => rfl
            | add z₁ z₂ hz₁ hz₂ =>
              simp only [TensorProduct.tmul_add, map_add] at hz₁ hz₂ ⊢
              rw [hz₁, hz₂]
          | add w₁ w₂ hw₁ hw₂ =>
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] at hw₁ hw₂ ⊢
            rw [hw₁, hw₂]
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [TensorProduct.tmul_add, map_add] at hy₁ hy₂ ⊢
          rw [hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [TensorProduct.add_tmul, map_add] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]
    have hR₀ : R₀ = S₁.comp (TensorProduct.map
        ((TensorProduct.assoc R C C C).toLinearMap.comp
          (TensorProduct.map (comul (R := R) (C := C)) (twistInv (R := R) (M := C)).toLinearMap))
        ((TensorProduct.assoc R D D D).toLinearMap.comp
          (TensorProduct.map (comul (R := R) (C := D))
            (twistInv (R := R) (M := D)).toLinearMap))) := by
      apply TensorProduct.ext'
      intro cc dd
      induction cc using TensorProduct.inductionOn with
      | tmul c₁ c₂ =>
        induction dd using TensorProduct.inductionOn with
        | tmul d₁ d₂ =>
          simp only [R₀, S₁, ΔCD, T4, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, twistInv_tmul]
          generalize comul (R := R) c₁ = cc₁
          generalize comul (R := R) d₁ = dd₁
          induction cc₁ using TensorProduct.inductionOn with
          | tmul c₁₁ c₁₂ =>
            induction dd₁ using TensorProduct.inductionOn with
            | tmul d₁₁ d₁₂ => rfl
            | add z₁ z₂ hz₁ hz₂ =>
              simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add] at hz₁ hz₂ ⊢
              rw [hz₁, hz₂]
          | add w₁ w₂ hw₁ hw₂ =>
            simp only [TensorProduct.add_tmul, map_add] at hw₁ hw₂ ⊢
            rw [hw₁, hw₂]
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [TensorProduct.tmul_add, map_add] at hy₁ hy₂ ⊢
          rw [hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [TensorProduct.add_tmul, map_add] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]
    change L₀ (comul (R := R) c ⊗ₜ[R] comul (R := R) d) =
      R₀ (comul (R := R) c ⊗ₜ[R] comul (R := R) d)
    rw [hL₀, hR₀]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
    change S₁ (_ ⊗ₜ[R] _) = S₁ (_ ⊗ₜ[R] _)
    simp only [LinearMap.comp_apply] at hc hd
    rw [hc, hd]
  counit_comul_left := by
    apply TensorProduct.ext'
    intro c d
    have hc := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := C)) c
    have hd := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := D)) d
    let L₁ : (C ⊗[R] C) ⊗[R] (D ⊗[R] D) →ₗ[R] C ⊗[R] D :=
      (TensorProduct.lid R (C ⊗[R] D)).toLinearMap.comp
        ((TensorProduct.map
            ((TensorProduct.lid R R).toLinearMap.comp
              (TensorProduct.map (counit (R := R)) (counit (R := R))))
            LinearMap.id).comp
          (TensorProduct.tensorTensorTensorComm R C C D D).toLinearMap)
    have hL₁ : L₁ = TensorProduct.map
        ((TensorProduct.lid R C).toLinearMap.comp
          (TensorProduct.map (counit (R := R)) (LinearMap.id (R := R) (M := C))))
        ((TensorProduct.lid R D).toLinearMap.comp
          (TensorProduct.map (counit (R := R)) (LinearMap.id (R := R) (M := D)))) := by
      apply TensorProduct.ext'
      intro cc dd
      induction cc using TensorProduct.inductionOn with
      | tmul c₁ c₂ =>
        induction dd using TensorProduct.inductionOn with
        | tmul d₁ d₂ =>
          simp only [L₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
            TensorProduct.lid_tmul, LinearMap.id_apply, smul_eq_mul, mul_smul,
            TensorProduct.smul_tmul', TensorProduct.tmul_smul]
          rw [smul_comm]
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [TensorProduct.tmul_add, map_add] at hy₁ hy₂ ⊢
          rw [hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [TensorProduct.add_tmul, map_add] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]
    change L₁ (comul (R := R) c ⊗ₜ[R] comul (R := R) d) =
      twistInv (R := R) c ⊗ₜ[R] twistInv (R := R) d
    rw [hL₁, TensorProduct.map_tmul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc hd ⊢
    rw [hc, hd]
  counit_comul_right := by
    apply TensorProduct.ext'
    intro c d
    have hc := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := C)) c
    have hd := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := D)) d
    let R₁ : (C ⊗[R] C) ⊗[R] (D ⊗[R] D) →ₗ[R] C ⊗[R] D :=
      (TensorProduct.rid R (C ⊗[R] D)).toLinearMap.comp
        ((TensorProduct.map LinearMap.id
            ((TensorProduct.lid R R).toLinearMap.comp
              (TensorProduct.map (counit (R := R)) (counit (R := R))))).comp
          (TensorProduct.tensorTensorTensorComm R C C D D).toLinearMap)
    have hR₁ : R₁ = TensorProduct.map
        ((TensorProduct.rid R C).toLinearMap.comp
          (TensorProduct.map (LinearMap.id (R := R) (M := C)) (counit (R := R))))
        ((TensorProduct.rid R D).toLinearMap.comp
          (TensorProduct.map (LinearMap.id (R := R) (M := D)) (counit (R := R)))) := by
      apply TensorProduct.ext'
      intro cc dd
      induction cc using TensorProduct.inductionOn with
      | tmul c₁ c₂ =>
        induction dd using TensorProduct.inductionOn with
        | tmul d₁ d₂ =>
          simp only [R₁, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
            TensorProduct.rid_tmul, TensorProduct.lid_tmul, LinearMap.id_apply, smul_eq_mul,
            mul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
          rw [smul_comm]
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [TensorProduct.tmul_add, map_add] at hy₁ hy₂ ⊢
          rw [hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [TensorProduct.add_tmul, map_add] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]
    change R₁ (comul (R := R) c ⊗ₜ[R] comul (R := R) d) =
      twistInv (R := R) c ⊗ₜ[R] twistInv (R := R) d
    rw [hR₁, TensorProduct.map_tmul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc hd ⊢
    rw [hc, hd]

end MonoidalHomCoalgebraTensor

/-! ### 2. Convolution on Hom-linear maps -/

section ConvolutionDefs

/-- Convolution product `convMul R f g := mul ∘ (f ⊗ g) ∘ comul` on `C →ₗ[R] A`. -/
def convMul (R : Type*) {C A : Type*} [CommRing R]
    [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]
    (f g : C →ₗ[R] A) : C →ₗ[R] A :=
  (mul (R := R) (A := A)).comp ((TensorProduct.map f g).comp (comul (R := R) (C := C)))

/-- Convolution unit `convOne R := η ∘ ε` on `C →ₗ[R] A`. -/
def convOne (R C A : Type*) [CommRing R]
    [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
    [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A] : C →ₗ[R] A :=
  (LinearMap.toSpanSingleton R A (one (R := R) (A := A))).comp (counit (R := R) (C := C))

/-- The twist automorphism on `C →ₗ[R] A`: `convTwist f = twist ∘ f ∘ twistInv`. -/
def convTwist (R : Type*) {C A : Type*} [CommRing R]
    [AddCommGroup C] [Module R C] [HomModule R C]
    [AddCommGroup A] [Module R A] [HomModule R A]
    (f : C →ₗ[R] A) : C →ₗ[R] A :=
  (twist (R := R) (M := A)).toLinearMap.comp (f.comp (twistInv (R := R) (M := C)).toLinearMap)

end ConvolutionDefs

section Convolution

variable {R C A : Type*} [CommRing R]
  [AddCommGroup C] [Module R C] [MonoidalHomCoalgebra R C]
  [AddCommGroup A] [Module R A] [MonoidalHomAlgebra R A]

/-- Definitional unfolding of `convMul`. -/
theorem convMul_def (f g : C →ₗ[R] A) :
    convMul R f g =
      (mul (R := R) (A := A)).comp ((TensorProduct.map f g).comp (comul (R := R) (C := C))) :=
  rfl

@[simp]
theorem convMul_apply (f g : C →ₗ[R] A) (c : C) :
    convMul R f g c =
      (mul (R := R) (A := A)) ((TensorProduct.map f g) (comul (R := R) (C := C) c)) :=
  rfl

/-- Definitional unfolding of `convOne`. -/
theorem convOne_def :
    convOne R C A =
      (LinearMap.toSpanSingleton R A (one (R := R) (A := A))).comp (counit (R := R) (C := C)) :=
  rfl

@[simp]
theorem convOne_apply (c : C) : convOne R C A c = counit (R := R) c • one (R := R) := rfl

@[simp]
theorem convTwist_apply (f : C →ₗ[R] A) (c : C) :
    convTwist R f c = twist (R := R) (f (twistInv (R := R) c)) := rfl

theorem convTwist_convOne : convTwist R (convOne R C A) = convOne R C A := by
  ext c; simp

/-- Left convolution identity: `(e * f) c = twist (f (twistInv c))`. -/
theorem convMul_convOne_left (f : C →ₗ[R] A) :
    convMul R (convOne R C A) f =
      (twist (R := R) (M := A)).toLinearMap.comp
        (f.comp (twistInv (R := R) (M := C)).toLinearMap) := by
  ext c
  have hc := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_left (R := R) (C := C)) c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
  simp only [convMul, convOne, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have h1 : (mul (R := R) (A := A))
      ((TensorProduct.map ((LinearMap.toSpanSingleton R A (one (R := R))).comp (counit (R := R))) f)
        (comul (R := R) c)) =
      (twist (R := R) (M := A)) (f ((TensorProduct.lid R C)
        ((TensorProduct.map (counit (R := R)) (LinearMap.id (R := R) (M := C)))
          (comul (R := R) c)))) := by
    generalize comul (R := R) c = cc
    induction cc using TensorProduct.inductionOn with
    | tmul c₁ c₂ => simp [LinearMap.toSpanSingleton_apply, ← hmul_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h1, hc]

/-- Right convolution identity: `(f * e) c = twist (f (twistInv c))`. -/
theorem convMul_convOne_right (f : C →ₗ[R] A) :
    convMul R f (convOne R C A) =
      (twist (R := R) (M := A)).toLinearMap.comp
        (f.comp (twistInv (R := R) (M := C)).toLinearMap) := by
  ext c
  have hc := DFunLike.congr_fun (MonoidalHomCoalgebra.counit_comul_right (R := R) (C := C)) c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc
  simp only [convMul, convOne, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have h1 : (mul (R := R) (A := A))
      ((TensorProduct.map f ((LinearMap.toSpanSingleton R A (one (R := R))).comp (counit (R := R))))
        (comul (R := R) c)) =
      (twist (R := R) (M := A)) (f ((TensorProduct.rid R C)
        ((TensorProduct.map (LinearMap.id (R := R) (M := C)) (counit (R := R)))
          (comul (R := R) c)))) := by
    generalize comul (R := R) c = cc
    induction cc using TensorProduct.inductionOn with
    | tmul c₁ c₂ => simp [LinearMap.toSpanSingleton_apply, ← hmul_def]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h1, hc]

/-- Convolution Hom-associativity:
`convMul R (convTwist R f) (convMul R g h) = convMul R (convMul R f g) (convTwist R h)`. -/
theorem convMul_assoc_hom (f g h : C →ₗ[R] A) :
    convMul R (convTwist R f) (convMul R g h) = convMul R (convMul R f g) (convTwist R h) := by
  ext c
  have hco := DFunLike.congr_fun (MonoidalHomCoalgebra.hom_coassoc (R := R) (C := C)) c
  let L : C ⊗[R] (C ⊗[R] C) →ₗ[R] A :=
    (mul (R := R)).comp ((TensorProduct.map ((twist (R := R) (M := A)).toLinearMap.comp f)
      ((mul (R := R)).comp (TensorProduct.map g h))))
  let K : (C ⊗[R] C) ⊗[R] C →ₗ[R] A :=
    (mul (R := R)).comp ((TensorProduct.map ((mul (R := R)).comp (TensorProduct.map f g))
      ((twist (R := R) (M := A)).toLinearMap.comp h)))
  have hL : convMul R (convTwist R f) (convMul R g h) c =
      L ((TensorProduct.map (twistInv (R := R) (M := C)).toLinearMap (comul (R := R)))
        (comul (R := R) c)) := by
    change (mul (R := R)) ((TensorProduct.map
        ((twist (R := R) (M := A)).toLinearMap.comp
          (f.comp (twistInv (R := R) (M := C)).toLinearMap))
        ((mul (R := R)).comp ((TensorProduct.map g h).comp (comul (R := R)))))
      (comul (R := R) c)) = _
    generalize comul (R := R) c = cc
    induction cc using TensorProduct.inductionOn with
    | tmul c₁ c₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      generalize comul (R := R) c₂ = cc₂
      induction cc₂ using TensorProduct.inductionOn with
      | tmul c₂₁ c₂₂ => rfl
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [TensorProduct.tmul_add, map_add] at hy₁ hy₂ ⊢
        rw [hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add] at hx₁ hx₂ ⊢
      rw [hx₁, hx₂]
  have hK : convMul R (convMul R f g) (convTwist R h) c =
      K ((TensorProduct.map (comul (R := R)) (twistInv (R := R) (M := C)).toLinearMap)
        (comul (R := R) c)) := by
    change (mul (R := R)) ((TensorProduct.map
        ((mul (R := R)).comp ((TensorProduct.map f g).comp (comul (R := R))))
        ((twist (R := R) (M := A)).toLinearMap.comp
          (h.comp (twistInv (R := R) (M := C)).toLinearMap)))
      (comul (R := R) c)) = _
    generalize comul (R := R) c = cc
    induction cc using TensorProduct.inductionOn with
    | tmul c₁ c₂ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      generalize comul (R := R) c₁ = cc₁
      induction cc₁ using TensorProduct.inductionOn with
      | tmul c₁₁ c₁₂ => rfl
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [TensorProduct.add_tmul, map_add] at hy₁ hy₂ ⊢
        rw [hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add] at hx₁ hx₂ ⊢
      rw [hx₁, hx₂]
  have hLK : L.comp (TensorProduct.assoc R C C C).toLinearMap = K := by
    apply TensorProduct.ext_threefold
    intro x y z
    simp only [L, K, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
      TensorProduct.map_tmul, ← hmul_def]
    exact hom_assoc (f x) (g y) (h z)
  rw [hL, hK]
  simp only [LinearMap.comp_apply] at hco
  rw [hco, ← LinearMap.comp_apply L (TensorProduct.assoc R C C C).toLinearMap, hLK]

/-- Uniqueness of two-sided convolution inverses for Hom-linear maps (`IsHomMap`). -/
theorem eq_of_convMul_eq_convOne {p f g : C →ₗ[R] A}
    (hp : IsHomMap p) (hg : IsHomMap g)
    (hpf : convMul R p f = convOne R C A) (hfg : convMul R f g = convOne R C A) : p = g := by
  have hp_tw : convTwist R p = p := by
    ext c; simp [convTwist_apply, hp.map_twistInv]
  have hg_tw : convTwist R g = g := by
    ext c; simp [convTwist_apply, hg.map_twistInv]
  have h1 :
      (twist (R := R) (M := A)).toLinearMap.comp (p.comp (twistInv (R := R) (M := C)).toLinearMap) =
      (twist (R := R) (M := A)).toLinearMap.comp
        (g.comp (twistInv (R := R) (M := C)).toLinearMap) := by
    calc
      (twist (R := R) (M := A)).toLinearMap.comp (p.comp (twistInv (R := R) (M := C)).toLinearMap)
          = convMul R p (convOne R C A) := (convMul_convOne_right p).symm
      _ = convMul R p (convMul R f g) := by rw [hfg]
      _ = convMul R (convTwist R p) (convMul R f g) := by rw [hp_tw]
      _ = convMul R (convMul R p f) (convTwist R g) := convMul_assoc_hom p f g
      _ = convMul R (convOne R C A) g := by rw [hpf, hg_tw]
      _ = (twist (R := R) (M := A)).toLinearMap.comp
          (g.comp (twistInv (R := R) (M := C)).toLinearMap) :=
        convMul_convOne_left g
  ext c
  have h2 := DFunLike.congr_fun h1 (twist (R := R) c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, twistInv_twist] at h2
  exact (twist (R := R) (M := A)).injective h2

end Convolution

end MonoidalHom
