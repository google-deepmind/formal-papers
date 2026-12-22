module

public import PaperLib.Algebra.Superalgebra.Defs
public import Mathlib.LinearAlgebra.Projection

/-!
# Basic Structure Theory of Superspaces, Parity Involutions, and Internal Hom Gradings

This module develops the foundational linear and multiplicative properties of internally
`ZMod 2`-graded modules (superspaces) and `ZMod 2`-graded algebras (superalgebras) built on the
definitions in `PaperLib.Algebra.Superalgebra.Defs`.

Specifically, we establish:
1. Complementary submodule structure `IsCompl (ℳ 0) (ℳ 1)` and homogeneous linear-map
   extensionality for superspaces.
2. The algebraic calculus of parity twists `parityTwist ℳ d` and the parity involution
   `parityInvolution ℳ`, culminating in the involutive linear automorphism
   `parityInvolutionLinearEquiv` and superalgebra automorphism `parityInvolutionAlgEquiv`.
3. Canonical superspace and superalgebra constructions from purely even gradings, complementary
   submodule pairs (`complGrading`), and linear equivalences (`comapGrading`).
4. The bijection between `ZMod 2`-gradings and linear involutions via `±1`-eigenspaces
   (`involutionGrading`) when `2` is invertible in the base ring.
5. The canonical internal Hom superspace decomposition (`homogeneousPart`,
   `instDecompositionHomogeneousSubmodule`), the endomorphism superalgebra instance
   (`instGradedAlgebraHomogeneousSubmodule`), and parity-involution intertwining of homogeneous
   linear maps.
6. Explicit nontriviality and homogeneity/non-homogeneity witnesses on the binary product
   superspace `R × R`.

## Main declarations

- `Superalgebra.isCompl`, `Superalgebra.inf_eq_bot`, `Superalgebra.sup_eq_top`: complementary
  submodule structure of the even and odd pieces of a superspace.
- `Superalgebra.linearMap_ext`, `Superalgebra.linearMap_eq_iff`,
  `Superalgebra.linearMap_ext_of_mem`: extensionality of linear maps out of a superspace from
  their restrictions to homogeneous pieces.
- `Superalgebra.parityInvolutionLinearEquiv`, `Superalgebra.parityInvolutionAlgEquiv`: the parity
  involution bundled as an involutive linear equivalence and superalgebra equivalence.
- `Superalgebra.instGradedAlgebraPurelyEvenGrading`: purely even `R`-superalgebra structure on any
  `R`-algebra.
- `Superalgebra.complGrading`, `Superalgebra.decompositionComplGrading`: internal superspace
  grading induced by a pair of complementary submodules.
- `Superalgebra.comapGrading`, `Superalgebra.instDecompositionComapGrading`: pullback superspace
  grading along a linear equivalence.
- `Superalgebra.involutionGrading`, `Superalgebra.decompositionInvolutionGrading`: eigenspace
  grading associated to a linear involution when `2` is invertible.
- `Superalgebra.homogeneousPart`, `Superalgebra.instDecompositionHomogeneousSubmodule`,
  `Superalgebra.instGradedAlgebraHomogeneousSubmodule`: internal Hom superspace decomposition and
  endomorphism superalgebra structure.
- `Superalgebra.fst_one_prod_ne_zero`, `Superalgebra.prodComm_ne_zero`,
  `Superalgebra.nonHomogeneousProdMap`, `Superalgebra.not_isHomogeneous_nonHomogeneousProdMap`:
  nontriviality and homogeneity witnesses on `R × R`.

## References

* N. Nandi, R. N. Padhan, K. C. Pati, *Isoclinism and factor set in regular Hom-Lie
  Superalgebras*, arXiv:2209.05175 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Superalgebra

/-! ### Superspace complement and linear-map extensionality -/

section ComplementAndExt
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- The even and odd submodules `ℳ 0` and `ℳ 1` of an `R`-superspace are complementary. -/
theorem isCompl : IsCompl (ℳ 0) (ℳ 1) := by
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rintro x ⟨hx0, hx1⟩
    rw [Submodule.mem_bot, ← proj_of_mem_same ℳ hx0, proj_of_mem_ne ℳ hx1 (by decide)]
  · intro x _
    rw [← proj_zero_add_proj_one ℳ x]
    exact Submodule.add_mem_sup (proj_mem ℳ 0 x) (proj_mem ℳ 1 x)

/-- The even and odd submodules of an `R`-superspace intersect trivially. -/
theorem inf_eq_bot : ℳ 0 ⊓ ℳ 1 = ⊥ := (isCompl ℳ).inf_eq_bot

/-- The even and odd submodules of an `R`-superspace span the ambient module. -/
theorem sup_eq_top : ℳ 0 ⊔ ℳ 1 = ⊤ := (isCompl ℳ).sup_eq_top

/-- Two `R`-linear maps out of an `R`-superspace coincide if they agree on `ℳ 0` and `ℳ 1`. -/
theorem linearMap_ext {P : Type*} [AddCommMonoid P] [Module R P] {f g : M →ₗ[R] P}
    (h0 : ∀ x ∈ ℳ 0, f x = g x) (h1 : ∀ x ∈ ℳ 1, f x = g x) : f = g :=
  LinearMap.ext fun x ↦ by
    rw [← proj_zero_add_proj_one ℳ x, map_add, map_add, h0 _ (proj_mem ℳ 0 x),
      h1 _ (proj_mem ℳ 1 x)]

/-- Two `R`-linear maps out of an `R`-superspace are equal if and only if they agree on both `ℳ 0`
and `ℳ 1`. -/
theorem linearMap_eq_iff {P : Type*} [AddCommMonoid P] [Module R P] {f g : M →ₗ[R] P} :
    f = g ↔ (∀ x ∈ ℳ 0, f x = g x) ∧ (∀ x ∈ ℳ 1, f x = g x) :=
  ⟨fun h ↦ ⟨fun _ _ ↦ by rw [h], fun _ _ ↦ by rw [h]⟩, fun ⟨h0, h1⟩ ↦ linearMap_ext ℳ h0 h1⟩

/-- Two `R`-linear maps out of an `R`-superspace coincide if they agree on all homogeneous pieces
`ℳ i`. -/
theorem linearMap_ext_of_mem {P : Type*} [AddCommMonoid P] [Module R P] {f g : M →ₗ[R] P}
    (h : ∀ (i : ZMod 2), ∀ x ∈ ℳ i, f x = g x) : f = g :=
  linearMap_ext ℳ (h 0) (h 1)

end ComplementAndExt

/-! ### Parity twist and parity involution algebra -/

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) :
    f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mul_units_smul {A : Type*} [Ring A] (u v : ℤˣ) (a b : A) :
    (u • a) * (v • b) = (u * v) • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> simp

section ParityTwistModule
variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- At even parity `0`, the parity twist is the identity endomorphism. -/
@[simp, grind =]
theorem parityTwist_zero : parityTwist ℳ 0 = LinearMap.id :=
  LinearMap.ext fun x ↦ by
    rw [parityTwist_apply, koszulSign_zero_right, one_smul, proj_zero_add_proj_one,
      LinearMap.id_apply]

/-- At parity `1`, the parity twist coincides with the parity involution. -/
theorem parityTwist_one : parityTwist ℳ 1 = parityInvolution ℳ :=
  (parityInvolution_def ℳ).symm

/-- On a homogeneous element `x ∈ ℳ i`, the parity twist `parityTwist ℳ d` acts as multiplication
by `koszulSign i d`. -/
theorem parityTwist_apply_of_mem (d : ZMod 2) {i : ZMod 2} {x : M} (hx : x ∈ ℳ i) :
    parityTwist ℳ d x = koszulSign i d • x := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [parityTwist_apply, proj_of_mem_same ℳ hx, proj_of_mem_ne ℳ hx (by decide),
      smul_zero, add_zero, koszulSign_zero_left, one_smul]
  · rw [parityTwist_apply, proj_of_mem_ne ℳ hx (by decide), proj_of_mem_same ℳ hx, zero_add]

/-- Every parity twist preserves each homogeneous submodule `ℳ i`. -/
theorem parityTwist_mem (d : ZMod 2) {i : ZMod 2} {x : M} (hx : x ∈ ℳ i) :
    parityTwist ℳ d x ∈ ℳ i := by
  rw [parityTwist_apply_of_mem ℳ d hx, koszulSign_smul_eq_ite]
  split_ifs
  · exact (mem_iff_proj_eq_self ℳ).mpr (by rw [map_neg, proj_of_mem_same ℳ hx])
  · exact hx

/-- Every parity twist is an even (degree-`0`) `R`-linear endomorphism. -/
theorem isHomogeneous_parityTwist (d : ZMod 2) :
    LinearMap.IsHomogeneous (parityTwist ℳ d) ℳ ℳ 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [add_zero]
    exact parityTwist_mem ℳ d hx

/-- Composing parity twists adds their parity parameters in `ZMod 2`. -/
@[simp, grind =]
theorem parityTwist_comp (d₁ d₂ : ZMod 2) :
    (parityTwist ℳ d₁).comp (parityTwist ℳ d₂) = parityTwist ℳ (d₁ + d₂) :=
  linearMap_ext_of_mem ℳ fun i x hx ↦ by
    have hx₂ : koszulSign i d₂ • x ∈ ℳ i := by
      rw [← parityTwist_apply_of_mem ℳ d₂ hx]
      exact parityTwist_mem ℳ d₂ hx
    rw [LinearMap.comp_apply, parityTwist_apply_of_mem ℳ d₂ hx, parityTwist_apply_of_mem ℳ d₁ hx₂,
      smul_smul, ← koszulSign_add_right, add_comm d₁ d₂,
      parityTwist_apply_of_mem ℳ (d₂ + d₁) hx]

/-- Applying `parityTwist ℳ d₁` after `parityTwist ℳ d₂` equals `parityTwist ℳ (d₁ + d₂)`. -/
@[grind =]
theorem parityTwist_parityTwist (d₁ d₂ : ZMod 2) (x : M) :
    parityTwist ℳ d₁ (parityTwist ℳ d₂ x) = parityTwist ℳ (d₁ + d₂) x :=
  LinearMap.congr_fun (parityTwist_comp ℳ d₁ d₂) x

/-- The parity involution fixes every even element `x ∈ ℳ 0`. -/
theorem parityInvolution_of_mem_zero {x : M} (hx : x ∈ ℳ 0) : parityInvolution ℳ x = x := by
  rw [← parityTwist_one ℳ, parityTwist_apply_of_mem ℳ 1 hx, koszulSign_zero_left, one_smul]

/-- The parity involution negates every odd element `x ∈ ℳ 1`. -/
theorem parityInvolution_of_mem_one {x : M} (hx : x ∈ ℳ 1) : parityInvolution ℳ x = -x := by
  rw [← parityTwist_one ℳ, parityTwist_apply_of_mem ℳ 1 hx, koszulSign_one_one, Units.neg_smul,
    one_smul]

/-- The parity involution is an even (degree-`0`) `R`-linear endomorphism. -/
theorem isHomogeneous_parityInvolution :
    LinearMap.IsHomogeneous (parityInvolution ℳ) ℳ ℳ 0 :=
  parityTwist_one ℳ ▸ isHomogeneous_parityTwist ℳ 1

/-- The parity involution squares to the identity under linear-map composition. -/
@[simp, grind =]
theorem parityInvolution_comp_self :
    (parityInvolution ℳ).comp (parityInvolution ℳ) = LinearMap.id := by
  rw [← parityTwist_one ℳ, parityTwist_comp, show (1 : ZMod 2) + 1 = 0 by decide, parityTwist_zero]

/-- Pointwise involutivity of the parity involution on an `R`-superspace. -/
@[grind =]
theorem parityInvolution_involutive (x : M) :
    parityInvolution ℳ (parityInvolution ℳ x) = x :=
  LinearMap.congr_fun (parityInvolution_comp_self ℳ) x

/-- The parity involution bundled as an involutive `R`-linear automorphism `M ≃ₗ[R] M`. -/
def parityInvolutionLinearEquiv : M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (parityInvolution ℳ) (parityInvolution ℳ)
    (parityInvolution_comp_self ℳ) (parityInvolution_comp_self ℳ)

/-- Definitional unfolding of `parityInvolutionLinearEquiv ℳ`. -/
theorem parityInvolutionLinearEquiv_def :
    parityInvolutionLinearEquiv ℳ =
      LinearEquiv.ofLinearMap (parityInvolution ℳ) (parityInvolution ℳ)
        (parityInvolution_comp_self ℳ) (parityInvolution_comp_self ℳ) := rfl

/-- Pointwise evaluation of `parityInvolutionLinearEquiv ℳ` as `parityInvolution ℳ`. -/
@[simp, grind =]
theorem parityInvolutionLinearEquiv_apply (x : M) :
    parityInvolutionLinearEquiv ℳ x = parityInvolution ℳ x := rfl

/-- `parityInvolutionLinearEquiv ℳ` is its own inverse. -/
@[simp, grind =]
theorem parityInvolutionLinearEquiv_symm :
    (parityInvolutionLinearEquiv ℳ).symm = parityInvolutionLinearEquiv ℳ := rfl

end ParityTwistModule

section ParityTwistAlgebra
variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- Every parity twist on an `R`-superalgebra fixes the multiplicative identity `1`. -/
@[grind =]
theorem parityTwist_one_elem (d : ZMod 2) : parityTwist 𝒜 d 1 = 1 := by
  rw [parityTwist_apply_of_mem 𝒜 d (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0),
    koszulSign_zero_left, one_smul]

/-- Every parity twist on an `R`-superalgebra preserves multiplication. -/
theorem parityTwist_mul (d : ZMod 2) (x y : A) :
    parityTwist 𝒜 d (x * y) = parityTwist 𝒜 d x * parityTwist 𝒜 d y := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i a =>
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous j b =>
      rw [parityTwist_apply_of_mem 𝒜 d (SetLike.GradedMul.mul_mem a.property b.property),
        parityTwist_apply_of_mem 𝒜 d a.property, parityTwist_apply_of_mem 𝒜 d b.property,
        units_smul_mul_units_smul, koszulSign_add_left]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul]

/-- The parity involution on an `R`-superalgebra fixes the multiplicative identity `1`. -/
@[grind =]
theorem parityInvolution_one : parityInvolution 𝒜 1 = 1 := by
  rw [← parityTwist_one 𝒜, parityTwist_one_elem]

/-- The parity involution on an `R`-superalgebra preserves multiplication. -/
theorem parityInvolution_mul (x y : A) :
    parityInvolution 𝒜 (x * y) = parityInvolution 𝒜 x * parityInvolution 𝒜 y := by
  rw [← parityTwist_one 𝒜, parityTwist_mul]

/-- The parity involution on an `R`-superalgebra bundled as an involutive `R`-algebra automorphism
`A ≃ₐ[R] A`. -/
def parityInvolutionAlgEquiv : A ≃ₐ[R] A :=
  AlgEquiv.ofAlgHom
    (AlgHom.ofLinearMap (parityInvolution 𝒜) (parityInvolution_one 𝒜) (parityInvolution_mul 𝒜))
    (AlgHom.ofLinearMap (parityInvolution 𝒜) (parityInvolution_one 𝒜) (parityInvolution_mul 𝒜))
    (AlgHom.ext (parityInvolution_involutive 𝒜))
    (AlgHom.ext (parityInvolution_involutive 𝒜))

/-- Definitional unfolding of `parityInvolutionAlgEquiv 𝒜`. -/
theorem parityInvolutionAlgEquiv_def :
    parityInvolutionAlgEquiv 𝒜 =
      AlgEquiv.ofAlgHom
        (AlgHom.ofLinearMap (parityInvolution 𝒜) (parityInvolution_one 𝒜) (parityInvolution_mul 𝒜))
        (AlgHom.ofLinearMap (parityInvolution 𝒜) (parityInvolution_one 𝒜) (parityInvolution_mul 𝒜))
        (AlgHom.ext (parityInvolution_involutive 𝒜))
        (AlgHom.ext (parityInvolution_involutive 𝒜)) := rfl

/-- Pointwise evaluation of `parityInvolutionAlgEquiv 𝒜` as `parityInvolution 𝒜`. -/
@[simp, grind =]
theorem parityInvolutionAlgEquiv_apply (x : A) :
    parityInvolutionAlgEquiv 𝒜 x = parityInvolution 𝒜 x := rfl

/-- `parityInvolutionAlgEquiv 𝒜` is its own inverse. -/
@[simp, grind =]
theorem parityInvolutionAlgEquiv_symm :
    (parityInvolutionAlgEquiv 𝒜).symm = parityInvolutionAlgEquiv 𝒜 := rfl

end ParityTwistAlgebra

/-! ### Canonical superspace and superalgebra constructions -/

/-- Every `R`-algebra carries a computable `R`-superalgebra structure via its purely even grading
`A ⊕ {0}`. -/
instance instGradedAlgebraPurelyEvenGrading (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] : GradedAlgebra (purelyEvenGrading R A) :=
  { instDecompositionPurelyEvenGrading R A with
    one_mem := mem_purelyEvenGrading_zero R A 1
    mul_mem := fun {i j a b} ha hb ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · exact mem_purelyEvenGrading_zero R A (a * b)
      · rw [(mem_purelyEvenGrading_one_iff R A).mp hb, mul_zero]; exact zero_mem _
      · rw [(mem_purelyEvenGrading_one_iff R A).mp ha, zero_mul]; exact zero_mem _
      · exact mem_purelyEvenGrading_zero R A (a * b) }

section ComplGradingDefs
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The `ZMod 2`-indexed family of submodules sending `0 ↦ M₀` and `1 ↦ M₁`. -/
def complGrading (M₀ M₁ : Submodule R M) (i : ZMod 2) : Submodule R M :=
  if i = 0 then M₀ else M₁

/-- Definitional unfolding of `complGrading M₀ M₁`. -/
theorem complGrading_def (M₀ M₁ : Submodule R M) (i : ZMod 2) :
    complGrading M₀ M₁ i = if i = 0 then M₀ else M₁ := rfl

/-- The even submodule of `complGrading M₀ M₁` is `M₀`. -/
@[simp, grind =]
theorem complGrading_zero (M₀ M₁ : Submodule R M) : complGrading M₀ M₁ 0 = M₀ := rfl

/-- The odd submodule of `complGrading M₀ M₁` is `M₁`. -/
@[simp, grind =]
theorem complGrading_one (M₀ M₁ : Submodule R M) : complGrading M₀ M₁ 1 = M₁ := by
  simp [complGrading_def]

end ComplGradingDefs

section ComplGradingDecomposition
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Any pair of complementary submodules `IsCompl M₀ M₁` induces an internal `R`-superspace
decomposition `M = M₀ ⊕ M₁`. -/
@[instance_reducible]
noncomputable def decompositionComplGrading {M₀ M₁ : Submodule R M} (h : IsCompl M₀ M₁) :
    DirectSum.Decomposition (complGrading M₀ M₁) :=
  let p₀ : M →ₗ[R] ↥(complGrading M₀ M₁ 0) :=
    (M₀.projection M₁ h).codRestrict (complGrading M₀ M₁ 0) fun x ↦ by
      rw [complGrading_zero]; exact M₀.projection_apply_mem h x
  let p₁ : M →ₗ[R] ↥(complGrading M₀ M₁ 1) :=
    (M₁.projection M₀ h.symm).codRestrict (complGrading M₀ M₁ 1) fun x ↦ by
      rw [complGrading_one]; exact M₁.projection_apply_mem h.symm x
  DirectSum.Decomposition.ofLinearMap (complGrading M₀ M₁)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(complGrading M₀ M₁ i)) 0).comp p₀ +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(complGrading M₀ M₁ i)) 1).comp p₁)
    (LinearMap.ext fun x ↦ by
      simp only [p₀, p₁, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply,
        M₀.projection_add_projection_eq_self h])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : (y : M) ∈ M₀ := by simpa using y.property
        have h0 : p₀ (y : M) = y := Subtype.ext (M₀.projection_apply_of_mem_left h hy)
        have h1 : p₁ (y : M) = 0 := Subtype.ext (M₁.projection_apply_of_mem_right h.symm hy)
        rw [h0, h1, map_zero, add_zero]
      · have hy : (y : M) ∈ M₁ := by simpa using y.property
        have h0 : p₀ (y : M) = 0 := Subtype.ext (M₀.projection_apply_of_mem_right h hy)
        have h1 : p₁ (y : M) = y := Subtype.ext (M₁.projection_apply_of_mem_left h.symm hy)
        rw [h0, h1, map_zero, zero_add])

end ComplGradingDecomposition

section ComapGrading
variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Pullback of a `ZMod 2`-grading `ℳ` on `M` along an `R`-linear equivalence `e : N ≃ₗ[R] M`. -/
def comapGrading (ℳ : ZMod 2 → Submodule R M) (e : N ≃ₗ[R] M) (i : ZMod 2) : Submodule R N :=
  (ℳ i).comap e.toLinearMap

/-- Definitional unfolding of the pullback grading `comapGrading ℳ e`. -/
theorem comapGrading_def (ℳ : ZMod 2 → Submodule R M) (e : N ≃ₗ[R] M) (i : ZMod 2) :
    comapGrading ℳ e i = (ℳ i).comap e.toLinearMap := rfl

/-- Membership in `comapGrading ℳ e i` is equivalent to `e x ∈ ℳ i`. -/
@[simp, grind =]
theorem mem_comapGrading_iff {ℳ : ZMod 2 → Submodule R M} {e : N ≃ₗ[R] M} {i : ZMod 2} {x : N} :
    x ∈ comapGrading ℳ e i ↔ e x ∈ ℳ i := Iff.rfl

/-- Relative to the pullback grading `comapGrading ℳ e`, the linear equivalence `e` is homogeneous
of degree `0`. -/
theorem isHomogeneous_comapGrading (ℳ : ZMod 2 → Submodule R M) (e : N ≃ₗ[R] M) :
    LinearMap.IsHomogeneous e.toLinearMap (comapGrading ℳ e) ℳ 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    rw [add_zero]
    exact mem_comapGrading_iff.mp hx

/-- Computable internal `R`-superspace decomposition on `N` pulled back from `ℳ` along `e`. -/
instance instDecompositionComapGrading (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (e : N ≃ₗ[R] M) : DirectSum.Decomposition (comapGrading ℳ e) :=
  let p₀ : N →ₗ[R] ↥(comapGrading ℳ e 0) :=
    (e.symm.toLinearMap.comp ((proj ℳ 0).comp e.toLinearMap)).codRestrict
      (comapGrading ℳ e 0) fun x ↦ by simp [proj_mem]
  let p₁ : N →ₗ[R] ↥(comapGrading ℳ e 1) :=
    (e.symm.toLinearMap.comp ((proj ℳ 1).comp e.toLinearMap)).codRestrict
      (comapGrading ℳ e 1) fun x ↦ by simp [proj_mem]
  DirectSum.Decomposition.ofLinearMap (comapGrading ℳ e)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(comapGrading ℳ e i)) 0).comp p₀ +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(comapGrading ℳ e i)) 1).comp p₁)
    (LinearMap.ext fun x ↦ by
      simp only [p₀, p₁, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.id_apply, ← e.symm.map_add, proj_zero_add_proj_one, e.symm_apply_apply])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : e (y : N) ∈ ℳ 0 := mem_comapGrading_iff.mp y.property
        have h0 : p₀ (y : N) = y := Subtype.ext <| by
          change e.symm (proj ℳ 0 (e y)) = y
          rw [proj_of_mem_same ℳ hy, e.symm_apply_apply]
        have h1 : p₁ (y : N) = 0 := Subtype.ext <| by
          change e.symm (proj ℳ 1 (e y)) = 0
          rw [proj_of_mem_ne ℳ hy (by decide), map_zero]
        rw [h0, h1, map_zero, add_zero]
      · have hy : e (y : N) ∈ ℳ 1 := mem_comapGrading_iff.mp y.property
        have h0 : p₀ (y : N) = 0 := Subtype.ext <| by
          change e.symm (proj ℳ 0 (e y)) = 0
          rw [proj_of_mem_ne ℳ hy (by decide), map_zero]
        have h1 : p₁ (y : N) = y := Subtype.ext <| by
          change e.symm (proj ℳ 1 (e y)) = y
          rw [proj_of_mem_same ℳ hy, e.symm_apply_apply]
        rw [h0, h1, map_zero, zero_add])

/-- Homogeneous projections for `comapGrading ℳ e` conjugate `proj ℳ i` by `e`. -/
@[simp, grind =]
theorem proj_comapGrading_apply (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (e : N ≃ₗ[R] M) (i : ZMod 2) (x : N) :
    proj (comapGrading ℳ e) i x = e.symm (proj ℳ i (e x)) := by
  have hx : e.symm (proj ℳ 0 (e x)) + e.symm (proj ℳ 1 (e x)) = x := by
    rw [← map_add, proj_zero_add_proj_one, e.symm_apply_apply]
  have h0 : e.symm (proj ℳ 0 (e x)) ∈ comapGrading ℳ e 0 := by simp [proj_mem]
  have h1 : e.symm (proj ℳ 1 (e x)) ∈ comapGrading ℳ e 1 := by simp [proj_mem]
  conv_lhs => rw [← hx]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

end ComapGrading

/-! ### Involution eigenspaces and grading from an involution when `2` is invertible -/

private lemma eq_zero_of_add_self_eq_zero (R : Type*) {M : Type*} [Ring R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {y : M} (hy : y + y = 0) : y = 0 := by
  have h2 : (2 : R) • y = 0 := by rwa [two_smul]
  rw [← one_smul R y, ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]

section ParityInvolutionEigenspaces
variable {R M : Type*} [Ring R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- When `2` is invertible in `R`, the even submodule `ℳ 0` is the `+1`-eigenspace of
`parityInvolution ℳ`. -/
theorem mem_zero_iff_parityInvolution_eq_self {x : M} :
    x ∈ ℳ 0 ↔ parityInvolution ℳ x = x := by
  refine ⟨parityInvolution_of_mem_zero ℳ, fun h ↦ ?_⟩
  have hdouble : proj ℳ 1 x + proj ℳ 1 x = 0 :=
    calc proj ℳ 1 x + proj ℳ 1 x
        = (proj ℳ 0 x + proj ℳ 1 x) - (proj ℳ 0 x - proj ℳ 1 x) := by
          rw [sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left]
      _ = x - parityInvolution ℳ x := by rw [proj_zero_add_proj_one, parityInvolution_apply]
      _ = 0 := by rw [h, sub_self]
  have h1 : proj ℳ 1 x = 0 := eq_zero_of_add_self_eq_zero R hdouble
  rw [← proj_zero_add_proj_one ℳ x, h1, add_zero]
  exact proj_mem ℳ 0 x

/-- When `2` is invertible in `R`, the odd submodule `ℳ 1` is the `-1`-eigenspace of
`parityInvolution ℳ`. -/
theorem mem_one_iff_parityInvolution_eq_neg {x : M} :
    x ∈ ℳ 1 ↔ parityInvolution ℳ x = -x := by
  refine ⟨parityInvolution_of_mem_one ℳ, fun h ↦ ?_⟩
  have hdouble : proj ℳ 0 x + proj ℳ 0 x = 0 :=
    calc proj ℳ 0 x + proj ℳ 0 x
        = (proj ℳ 0 x + proj ℳ 1 x) + (proj ℳ 0 x - proj ℳ 1 x) := by
          rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
      _ = x + parityInvolution ℳ x := by rw [proj_zero_add_proj_one, parityInvolution_apply]
      _ = 0 := by rw [h, add_neg_cancel]
  have h0 : proj ℳ 0 x = 0 := eq_zero_of_add_self_eq_zero R hdouble
  rw [← proj_zero_add_proj_one ℳ x, h0, zero_add]
  exact proj_mem ℳ 1 x

end ParityInvolutionEigenspaces

section InvolutionGradingDefs
variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- The `±1`-eigenspace submodules of an `R`-linear endomorphism `s : M →ₗ[R] M`, sending
`0 ↦ ker (s - id)` and `1 ↦ ker (s + id)`. -/
def involutionGrading (s : M →ₗ[R] M) (i : ZMod 2) : Submodule R M :=
  if i = 0 then LinearMap.ker (s - LinearMap.id) else LinearMap.ker (s + LinearMap.id)

/-- Definitional unfolding of the eigenspace grading `involutionGrading s`. -/
theorem involutionGrading_def (s : M →ₗ[R] M) (i : ZMod 2) :
    involutionGrading s i =
      if i = 0 then LinearMap.ker (s - LinearMap.id) else LinearMap.ker (s + LinearMap.id) := rfl

/-- The even submodule of `involutionGrading s` is `LinearMap.ker (s - LinearMap.id)`. -/
@[grind =]
theorem involutionGrading_zero (s : M →ₗ[R] M) :
    involutionGrading s 0 = LinearMap.ker (s - LinearMap.id) := rfl

/-- The odd submodule of `involutionGrading s` is `LinearMap.ker (s + LinearMap.id)`. -/
@[grind =]
theorem involutionGrading_one (s : M →ₗ[R] M) :
    involutionGrading s 1 = LinearMap.ker (s + LinearMap.id) := by
  simp [involutionGrading_def]

/-- Membership in `involutionGrading s 0` is equivalent to `s x = x`. -/
@[simp, grind =]
theorem mem_involutionGrading_zero_iff {s : M →ₗ[R] M} {x : M} :
    x ∈ involutionGrading s 0 ↔ s x = x := by
  rw [involutionGrading_zero, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]

/-- Membership in `involutionGrading s 1` is equivalent to `s x = -x`. -/
@[simp, grind =]
theorem mem_involutionGrading_one_iff {s : M →ₗ[R] M} {x : M} :
    x ∈ involutionGrading s 1 ↔ s x = -x := by
  rw [involutionGrading_one, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

end InvolutionGradingDefs

section InvolutionGradingDecomposition
variable {R M : Type*} [Ring R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- When `2` is invertible in `R`, any `R`-linear involution `s` (`s.comp s = LinearMap.id`)
induces a computable internal `R`-superspace decomposition into its `±1`-eigenspaces. -/
@[instance_reducible]
def decompositionInvolutionGrading {s : M →ₗ[R] M} (hs : s.comp s = LinearMap.id) :
    DirectSum.Decomposition (involutionGrading s) :=
  let half : M →ₗ[R] M :=
    { toFun := fun x ↦ ⅟(2 : R) • x
      map_add' := fun x y ↦ smul_add (⅟(2 : R)) x y
      map_smul' := fun r x ↦ by
        have htwo : Commute (2 : R) r := by
          rw [← one_add_one_eq_two]
          exact (Commute.one_left r).add_left (Commute.one_left r)
        rw [RingHom.id_apply, smul_smul, htwo.invOf_left.eq, smul_smul] }
  let p₀ : M →ₗ[R] ↥(involutionGrading s 0) :=
    (half.comp (LinearMap.id + s)).codRestrict (involutionGrading s 0) fun x ↦ by
      have hsx : s (s x) = x := LinearMap.congr_fun hs x
      rw [mem_involutionGrading_zero_iff]
      change s (⅟(2 : R) • (x + s x)) = ⅟(2 : R) • (x + s x)
      rw [map_smul, map_add, hsx, add_comm]
  let p₁ : M →ₗ[R] ↥(involutionGrading s 1) :=
    (half.comp (LinearMap.id - s)).codRestrict (involutionGrading s 1) fun x ↦ by
      have hsx : s (s x) = x := LinearMap.congr_fun hs x
      rw [mem_involutionGrading_one_iff]
      change s (⅟(2 : R) • (x - s x)) = -(⅟(2 : R) • (x - s x))
      rw [map_smul, map_sub, hsx, ← smul_neg, neg_sub]
  DirectSum.Decomposition.ofLinearMap (involutionGrading s)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(involutionGrading s i)) 0).comp p₀ +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(involutionGrading s i)) 1).comp p₁)
    (LinearMap.ext fun x ↦ by
      simp only [p₀, p₁, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply,
        LinearMap.sub_apply]
      change ⅟(2 : R) • x + ⅟(2 : R) • s x + ⅟(2 : R) • (x - s x) = x
      rw [← smul_add, ← smul_add, add_add_sub_cancel, ← two_smul R x, smul_smul, invOf_mul_self,
        one_smul])
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : s (y : M) = y := mem_involutionGrading_zero_iff.mp y.property
        have h0 : p₀ (y : M) = y := Subtype.ext <| by
          change ⅟(2 : R) • ((y : M) + s y) = y
          rw [hy, ← two_smul R (y : M), smul_smul, invOf_mul_self, one_smul]
        have h1 : p₁ (y : M) = 0 := Subtype.ext <| by
          change ⅟(2 : R) • ((y : M) - s y) = 0
          rw [hy, sub_self, smul_zero]
        rw [h0, h1, map_zero, add_zero]
      · have hy : s (y : M) = -y := mem_involutionGrading_one_iff.mp y.property
        have h0 : p₀ (y : M) = 0 := Subtype.ext <| by
          change ⅟(2 : R) • ((y : M) + s y) = 0
          rw [hy, add_neg_cancel, smul_zero]
        have h1 : p₁ (y : M) = y := Subtype.ext <| by
          change ⅟(2 : R) • ((y : M) - s y) = y
          rw [hy, sub_neg_eq_add, ← two_smul R (y : M), smul_smul, invOf_mul_self, one_smul]
        rw [h0, h1, map_zero, zero_add])

/-- Explicit formula `⅟2 • (x + s x)` for the even projection associated to a linear involution
`s`. -/
theorem proj_involutionGrading_zero_apply {s : M →ₗ[R] M} (hs : s.comp s = LinearMap.id) (x : M) :
    let _ := decompositionInvolutionGrading hs
    proj (involutionGrading s) 0 x = ⅟(2 : R) • (x + s x) := by
  let _ := decompositionInvolutionGrading hs
  have hsx : s (s x) = x := LinearMap.congr_fun hs x
  have hx : ⅟(2 : R) • (x + s x) + ⅟(2 : R) • (x - s x) = x := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul R x, smul_smul, invOf_mul_self, one_smul]
  have h0 : ⅟(2 : R) • (x + s x) ∈ involutionGrading s 0 := by
    rw [mem_involutionGrading_zero_iff, map_smul, map_add, hsx, add_comm]
  have h1 : ⅟(2 : R) • (x - s x) ∈ involutionGrading s 1 := by
    rw [mem_involutionGrading_one_iff, map_smul, map_sub, hsx, ← smul_neg, neg_sub]
  dsimp only
  conv_lhs => rw [← hx]
  rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]

/-- Explicit formula `⅟2 • (x - s x)` for the odd projection associated to a linear involution
`s`. -/
theorem proj_involutionGrading_one_apply {s : M →ₗ[R] M} (hs : s.comp s = LinearMap.id) (x : M) :
    let _ := decompositionInvolutionGrading hs
    proj (involutionGrading s) 1 x = ⅟(2 : R) • (x - s x) := by
  let _ := decompositionInvolutionGrading hs
  have hsx : s (s x) = x := LinearMap.congr_fun hs x
  have hx : ⅟(2 : R) • (x + s x) + ⅟(2 : R) • (x - s x) = x := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul R x, smul_smul, invOf_mul_self, one_smul]
  have h0 : ⅟(2 : R) • (x + s x) ∈ involutionGrading s 0 := by
    rw [mem_involutionGrading_zero_iff, map_smul, map_add, hsx, add_comm]
  have h1 : ⅟(2 : R) • (x - s x) ∈ involutionGrading s 1 := by
    rw [mem_involutionGrading_one_iff, map_smul, map_sub, hsx, ← smul_neg, neg_sub]
  dsimp only
  conv_lhs => rw [← hx]
  rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

/-- The parity involution of `involutionGrading s` recovers the original involution `s`. -/
theorem parityInvolution_involutionGrading_eq {s : M →ₗ[R] M} (hs : s.comp s = LinearMap.id) :
    let _ := decompositionInvolutionGrading hs
    parityInvolution (involutionGrading s) = s := by
  let _ := decompositionInvolutionGrading hs
  ext x
  rw [parityInvolution_apply, proj_involutionGrading_zero_apply hs,
    proj_involutionGrading_one_apply hs, ← smul_sub, add_sub_sub_cancel, ← two_smul R (s x),
    smul_smul, invOf_mul_self, one_smul]

end InvolutionGradingDecomposition

/-! ### Internal Hom superspace decomposition and endomorphism superalgebra -/

section HomogeneousPart
variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]
variable (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- The degree-`d` homogeneous component `π₀ᴺ ∘ f ∘ π_{-d}ᴹ + π₁ᴺ ∘ f ∘ π_{1-d}ᴹ` of an `R`-linear
map `f : M →ₗ[R] N` between `R`-superspaces. -/
def homogeneousPart (d : ZMod 2) (f : M →ₗ[R] N) : M →ₗ[R] N :=
  (proj 𝒩 0).comp (f.comp (proj ℳ (-d))) + (proj 𝒩 1).comp (f.comp (proj ℳ (1 - d)))

/-- Definitional unfolding of the degree-`d` homogeneous component `homogeneousPart ℳ 𝒩 d f`. -/
theorem homogeneousPart_def (d : ZMod 2) (f : M →ₗ[R] N) :
    homogeneousPart ℳ 𝒩 d f =
      (proj 𝒩 0).comp (f.comp (proj ℳ (-d))) + (proj 𝒩 1).comp (f.comp (proj ℳ (1 - d))) := rfl

/-- On a homogeneous input `x ∈ ℳ i`, the degree-`d` part of `f` evaluates to
`proj 𝒩 (i + d) (f x)`. -/
theorem homogeneousPart_apply_of_mem (d : ZMod 2) (f : M →ₗ[R] N) {i : ZMod 2} {x : M}
    (hx : x ∈ ℳ i) :
    homogeneousPart ℳ 𝒩 d f x = proj 𝒩 (i + d) (f x) := by
  rw [homogeneousPart_def, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [neg_zero, sub_zero, zero_add, proj_of_mem_same ℳ hx,
      proj_of_mem_ne ℳ hx (by decide), map_zero, map_zero, add_zero]
  · rw [show -(1 : ZMod 2) = 1 by decide, sub_self, zero_add,
      proj_of_mem_ne ℳ hx (by decide), proj_of_mem_same ℳ hx, map_zero, map_zero, zero_add]
  · rw [neg_zero, sub_zero, add_zero, proj_of_mem_ne ℳ hx (by decide),
      proj_of_mem_same ℳ hx, map_zero, map_zero, zero_add]
  · rw [show -(1 : ZMod 2) = 1 by decide, sub_self, show (1 : ZMod 2) + 1 = 0 by decide,
      proj_of_mem_same ℳ hx, proj_of_mem_ne ℳ hx (by decide), map_zero, map_zero, add_zero]

/-- For every `f : M →ₗ[R] N`, `homogeneousPart ℳ 𝒩 d f` is homogeneous of degree `d`. -/
theorem isHomogeneous_homogeneousPart (d : ZMod 2) (f : M →ₗ[R] N) :
    LinearMap.IsHomogeneous (homogeneousPart ℳ 𝒩 d f) ℳ 𝒩 d :=
  LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
    rw [homogeneousPart_apply_of_mem ℳ 𝒩 d f hx]
    exact proj_mem 𝒩 (i + d) (f x)

/-- Taking the degree-`d` homogeneous part of a degree-`d` homogeneous map leaves it unchanged. -/
@[simp, grind =]
theorem homogeneousPart_of_isHomogeneous {d : ZMod 2} {f : M →ₗ[R] N}
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 d) :
    homogeneousPart ℳ 𝒩 d f = f :=
  linearMap_ext_of_mem ℳ fun i x hx ↦ by
    rw [homogeneousPart_apply_of_mem ℳ 𝒩 d f hx, proj_of_mem_same 𝒩 (hf.map_mem hx)]

/-- A degree-`d₁` homogeneous linear map has vanishing degree-`d₂` part whenever `d₁ ≠ d₂`. -/
theorem homogeneousPart_eq_zero_of_isHomogeneous_ne {d₁ d₂ : ZMod 2} {f : M →ₗ[R] N}
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 d₁) (hne : d₁ ≠ d₂) :
    homogeneousPart ℳ 𝒩 d₂ f = 0 :=
  linearMap_ext_of_mem ℳ fun i x hx ↦ by
    rw [homogeneousPart_apply_of_mem ℳ 𝒩 d₂ f hx, LinearMap.zero_apply]
    exact proj_of_mem_ne 𝒩 (hf.map_mem hx) fun h ↦ hne (add_left_cancel h)

/-- Every `R`-linear map between superspaces is the sum of its even and odd homogeneous parts. -/
@[simp, grind =]
theorem homogeneousPart_zero_add_homogeneousPart_one (f : M →ₗ[R] N) :
    homogeneousPart ℳ 𝒩 0 f + homogeneousPart ℳ 𝒩 1 f = f :=
  linearMap_ext_of_mem ℳ fun i x hx ↦ by
    rw [LinearMap.add_apply, homogeneousPart_apply_of_mem ℳ 𝒩 0 f hx,
      homogeneousPart_apply_of_mem ℳ 𝒩 1 f hx]
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [zero_add]
      exact proj_zero_add_proj_one 𝒩 (f x)
    · rw [add_zero, show (1 : ZMod 2) + 1 = 0 by decide, add_comm]
      exact proj_zero_add_proj_one 𝒩 (f x)

end HomogeneousPart

section HomDecomposition
variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]
variable (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- Computable internal `R`-superspace decomposition of `M →ₗ[R] N` into even and odd `R`-linear
maps. -/
instance instDecompositionHomogeneousSubmodule :
    DirectSum.Decomposition (LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ 𝒩) :=
  let mkPart (d : ZMod 2) :
      (M →ₗ[R] N) →ₗ[R] ↥(LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ 𝒩 d) :=
    ({ toFun := homogeneousPart ℳ 𝒩 d
       map_add' := fun f g ↦ LinearMap.ext fun x ↦ by
         simp only [homogeneousPart_def, LinearMap.add_apply, LinearMap.comp_apply, map_add]
         exact add_add_add_comm _ _ _ _
       map_smul' := fun r f ↦ LinearMap.ext fun x ↦ by
         simp only [homogeneousPart_def, LinearMap.add_apply, LinearMap.comp_apply,
           LinearMap.smul_apply, map_smul, smul_add, RingHom.id_apply] } :
      (M →ₗ[R] N) →ₗ[R] (M →ₗ[R] N)).codRestrict
      (LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ 𝒩 d) fun f ↦
        LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_homogeneousPart ℳ 𝒩 d f)
  DirectSum.Decomposition.ofLinearMap
    (LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ 𝒩)
    ((DirectSum.lof R (ZMod 2)
        (fun d ↦ ↥(LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ 𝒩 d)) 0).comp
        (mkPart 0) +
      (DirectSum.lof R (ZMod 2)
        (fun d ↦ ↥(LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ 𝒩 d)) 1).comp
        (mkPart 1))
    (LinearMap.ext fun f ↦ by
      simp only [mkPart, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.codRestrict_apply, LinearMap.id_apply]
      exact homogeneousPart_zero_add_homogeneousPart_one ℳ 𝒩 f)
    (DirectSum.linearMap_ext R fun d ↦ LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one d with rfl | rfl
      · have hf : LinearMap.IsHomogeneous (f : M →ₗ[R] N) ℳ 𝒩 0 :=
          LinearMap.mem_homogeneousSubmodule.mp f.property
        have h0 : mkPart 0 (f : M →ₗ[R] N) = f :=
          Subtype.ext (homogeneousPart_of_isHomogeneous ℳ 𝒩 hf)
        have h1 : mkPart 1 (f : M →ₗ[R] N) = 0 :=
          Subtype.ext (homogeneousPart_eq_zero_of_isHomogeneous_ne ℳ 𝒩 hf (by decide))
        rw [h0, h1, map_zero, add_zero]
      · have hf : LinearMap.IsHomogeneous (f : M →ₗ[R] N) ℳ 𝒩 1 :=
          LinearMap.mem_homogeneousSubmodule.mp f.property
        have h0 : mkPart 0 (f : M →ₗ[R] N) = 0 :=
          Subtype.ext (homogeneousPart_eq_zero_of_isHomogeneous_ne ℳ 𝒩 hf (by decide))
        have h1 : mkPart 1 (f : M →ₗ[R] N) = f :=
          Subtype.ext (homogeneousPart_of_isHomogeneous ℳ 𝒩 hf)
        rw [h0, h1, map_zero, zero_add])

/-- On the internal Hom superspace `M →ₗ[R] N`, `proj _ d` coincides with `homogeneousPart`. -/
@[simp, grind =]
theorem proj_homogeneousSubmodule_apply (d : ZMod 2) (f : M →ₗ[R] N) :
    proj (LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ 𝒩) d f =
      homogeneousPart ℳ 𝒩 d f := by
  have hf : homogeneousPart ℳ 𝒩 0 f + homogeneousPart ℳ 𝒩 1 f = f :=
    homogeneousPart_zero_add_homogeneousPart_one ℳ 𝒩 f
  have h0 :
      homogeneousPart ℳ 𝒩 0 f ∈
        LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ 𝒩 0 :=
    LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_homogeneousPart ℳ 𝒩 0 f)
  have h1 :
      homogeneousPart ℳ 𝒩 1 f ∈
        LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ 𝒩 1 :=
    LinearMap.mem_homogeneousSubmodule.mpr (isHomogeneous_homogeneousPart ℳ 𝒩 1 f)
  conv_lhs => rw [← hf]
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

/-- Computable `R`-superalgebra structure on the endomorphism algebra `M →ₗ[R] M` of an
`R`-superspace `M`. -/
instance instGradedAlgebraHomogeneousSubmodule :
    GradedAlgebra (LinearMap.homogeneousSubmodule (R := R) (S := R) ℳ ℳ) :=
  { instDecompositionHomogeneousSubmodule ℳ ℳ with
    one_mem := LinearMap.mem_homogeneousSubmodule.mpr
      (LinearMap.isHomogeneous_id ℳ)
    mul_mem := fun {d₁ d₂ f g} hf hg ↦ LinearMap.mem_homogeneousSubmodule.mpr <| by
      rw [add_comm]
      exact (LinearMap.mem_homogeneousSubmodule.mp hf).comp
        (LinearMap.mem_homogeneousSubmodule.mp hg) }

end HomDecomposition

section HomParityIntertwining
variable {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
variable (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- Any homogeneous `R`-linear map `f : M →ₗ[R] N` of degree `d` intertwines the parity involutions
up to `koszulSign 1 d`. -/
theorem parityInvolution_comp_of_isHomogeneous {d : ZMod 2} {f : M →ₗ[R] N}
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 d) :
    (parityInvolution 𝒩).comp f = koszulSign 1 d • (f.comp (parityInvolution ℳ)) :=
  linearMap_ext_of_mem ℳ fun i x hx ↦ by
    rw [LinearMap.comp_apply, ← parityTwist_one 𝒩, parityTwist_apply_of_mem 𝒩 1 (hf.map_mem hx),
      units_smul_linearMap_apply, LinearMap.comp_apply, ← parityTwist_one ℳ,
      parityTwist_apply_of_mem ℳ 1 hx, map_units_smul, smul_smul, koszulSign_add_left,
      koszulSign_comm 1 d, mul_comm]

end HomParityIntertwining

section HomParityIntertwiningIff
variable {R M N : Type*} [Ring R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
variable (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)
variable [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]

/-- When `2` is invertible in `R`, an `R`-linear map `f : M →ₗ[R] N` has homogeneous degree `d` if
and only if it intertwines the parity involutions up to `koszulSign 1 d`. -/
theorem isHomogeneous_iff_parityInvolution_comp {d : ZMod 2} {f : M →ₗ[R] N} :
    LinearMap.IsHomogeneous f ℳ 𝒩 d ↔
      (parityInvolution 𝒩).comp f = koszulSign 1 d • (f.comp (parityInvolution ℳ)) := by
  refine ⟨parityInvolution_comp_of_isHomogeneous ℳ 𝒩, fun h ↦ ?_⟩
  refine LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_
  have hx' := LinearMap.congr_fun h x
  rw [LinearMap.comp_apply, units_smul_linearMap_apply, LinearMap.comp_apply,
    ← parityTwist_one ℳ, parityTwist_apply_of_mem ℳ 1 hx, map_units_smul, smul_smul,
    koszulSign_comm 1 d, mul_comm, ← koszulSign_add_left] at hx'
  rcases eq_zero_or_eq_one (i + d) with hid | hid
  · rw [hid] at hx' ⊢
    rw [koszulSign_zero_left, one_smul] at hx'
    exact (mem_zero_iff_parityInvolution_eq_self 𝒩).mpr hx'
  · rw [hid] at hx' ⊢
    rw [koszulSign_one_one, Units.neg_smul, one_smul] at hx'
    exact (mem_one_iff_parityInvolution_eq_neg 𝒩).mpr hx'

end HomParityIntertwiningIff

/-! ### Homogeneity witnesses on `R × R` -/

section ProdWitnesses
variable (R : Type*) [Semiring R]

/-- Over a nontrivial semiring `R`, the pair `(1, 0) : R × R` is nonzero. -/
theorem fst_one_prod_ne_zero [Nontrivial R] : ((1 : R), (0 : R)) ≠ 0 := fun h ↦
  one_ne_zero (congrArg Prod.fst h)

/-- The pair `(1, 0)` belongs to the even submodule `(R × R)₀`. -/
theorem fst_one_mem_prodGrading_zero : ((1 : R), (0 : R)) ∈ prodGrading R R R 0 := by
  rw [mem_prodGrading_zero_iff]

/-- Over a nontrivial semiring `R`, `(1, 0)` does not belong to the odd submodule `(R × R)₁`. -/
theorem fst_one_notMem_prodGrading_one [Nontrivial R] :
    ((1 : R), (0 : R)) ∉ prodGrading R R R 1 := by
  rw [mem_prodGrading_one_iff]
  exact one_ne_zero

/-- Over a nontrivial semiring `R`, `(1, 1) : R × R` is not homogeneous of any parity `i`. -/
theorem one_one_notMem_prodGrading [Nontrivial R] (i : ZMod 2) :
    ((1 : R), (1 : R)) ∉ prodGrading R R R i := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [mem_prodGrading_zero_iff]; exact one_ne_zero
  · rw [mem_prodGrading_one_iff]; exact one_ne_zero

/-- Over a nontrivial semiring `R`, the even projection on `R × R` is nonzero. -/
theorem proj_prodGrading_zero_ne_zero [Nontrivial R] :
    proj (prodGrading R R R) 0 ≠ 0 := fun h ↦ by
  have h10 := LinearMap.congr_fun h (1, 0)
  rw [proj_prodGrading_zero, LinearMap.zero_apply] at h10
  exact fst_one_prod_ne_zero R h10

/-- The even projection `proj (prodGrading R R R) 0` is homogeneous of degree `0`. -/
theorem isHomogeneous_zero_proj_prodGrading_zero :
    LinearMap.IsHomogeneous (proj (prodGrading R R R) 0)
      (prodGrading R R R) (prodGrading R R R) 0 :=
  LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [add_zero, proj_of_mem_same _ hx]; exact hx
    · rw [add_zero, proj_of_mem_ne _ hx (by decide)]; exact zero_mem _

/-- Over a nontrivial semiring `R`, the even projection on `R × R` is not homogeneous of degree
`1`. -/
theorem not_isHomogeneous_one_proj_prodGrading_zero [Nontrivial R] :
    ¬ LinearMap.IsHomogeneous (proj (prodGrading R R R) 0)
        (prodGrading R R R) (prodGrading R R R) 1 := fun h ↦ by
  have hmem := h.map_mem (fst_one_mem_prodGrading_zero R)
  rw [zero_add, proj_prodGrading_zero] at hmem
  exact fst_one_notMem_prodGrading_one R hmem

/-- Over a nontrivial semiring `R`, the coordinate-swap map on `R × R` is nonzero. -/
theorem prodComm_ne_zero [Nontrivial R] :
    (LinearEquiv.prodComm R R R).toLinearMap ≠ 0 := fun h ↦ by
  have h10 := LinearMap.congr_fun h (1, 0)
  exact one_ne_zero (congrArg Prod.snd h10)

/-- The coordinate-swap linear map on `R × R` is homogeneous of odd degree `1`. -/
theorem isHomogeneous_one_prodComm :
    LinearMap.IsHomogeneous (LinearEquiv.prodComm R R R).toLinearMap
      (prodGrading R R R) (prodGrading R R R) 1 :=
  LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [zero_add, LinearEquiv.coe_toLinearMap, LinearEquiv.prodComm_apply,
        mem_prodGrading_one_iff, Prod.fst_swap]
      exact (mem_prodGrading_zero_iff R R R).mp hx
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, LinearEquiv.coe_toLinearMap,
        LinearEquiv.prodComm_apply, mem_prodGrading_zero_iff, Prod.snd_swap]
      exact (mem_prodGrading_one_iff R R R).mp hx

/-- Over a nontrivial semiring `R`, the coordinate-swap linear map on `R × R` is not homogeneous of
even degree `0`. -/
theorem not_isHomogeneous_zero_prodComm [Nontrivial R] :
    ¬ LinearMap.IsHomogeneous (LinearEquiv.prodComm R R R).toLinearMap
        (prodGrading R R R) (prodGrading R R R) 0 := fun h ↦ by
  have hmem := h.map_mem (fst_one_mem_prodGrading_zero R)
  rw [add_zero, LinearEquiv.coe_toLinearMap, LinearEquiv.prodComm_apply,
    mem_prodGrading_zero_iff] at hmem
  exact one_ne_zero hmem

/-- The `R`-linear endomorphism `(x, y) ↦ (x + y, 0)` on `R × R`, which mixes even and odd inputs
into the even summand. -/
def nonHomogeneousProdMap : (R × R) →ₗ[R] (R × R) :=
  (LinearMap.inl R R R).comp (LinearMap.fst R R R + LinearMap.snd R R R)

/-- Definitional unfolding of `nonHomogeneousProdMap R`. -/
theorem nonHomogeneousProdMap_def :
    nonHomogeneousProdMap R =
      (LinearMap.inl R R R).comp (LinearMap.fst R R R + LinearMap.snd R R R) := rfl

/-- Pointwise evaluation of `nonHomogeneousProdMap R` as `(x.1 + x.2, 0)`. -/
@[simp, grind =]
theorem nonHomogeneousProdMap_apply (x : R × R) :
    nonHomogeneousProdMap R x = (x.1 + x.2, 0) := rfl

/-- Over a nontrivial semiring `R`, `nonHomogeneousProdMap R` is not homogeneous of any degree
`d`. -/
theorem not_isHomogeneous_nonHomogeneousProdMap [Nontrivial R] (d : ZMod 2) :
    ¬ LinearMap.IsHomogeneous (nonHomogeneousProdMap R)
        (prodGrading R R R) (prodGrading R R R) d := fun hd ↦ by
  rcases eq_zero_or_eq_one d with rfl | rfl
  · have h01 : ((0 : R), (1 : R)) ∈ prodGrading R R R 1 := by rw [mem_prodGrading_one_iff]
    have himg := hd.map_mem h01
    rw [add_zero, nonHomogeneousProdMap_apply, zero_add, mem_prodGrading_one_iff] at himg
    exact one_ne_zero himg
  · have himg := hd.map_mem (fst_one_mem_prodGrading_zero R)
    rw [zero_add, nonHomogeneousProdMap_apply, add_zero, mem_prodGrading_one_iff] at himg
    exact one_ne_zero himg

end ProdWitnesses

end Superalgebra
