module

public import Mathlib.RingTheory.Coalgebra.MulOpposite
public import TauCeti.Algebra.Lie.AffineLine

/-!
# Lie Coalgebras, Coideals, Quotient Factorizations, and Dual Lie Algebras

This module develops Lie coalgebras over a commutative ring `R`: cyclic permutations on threefold
tensor powers and equivalence of left/right co-Jacobi identities (`TensorProduct.cyclicPerm`,
`TensorProduct.cyclicPermRight`), Lie coalgebras (`LieCoalgebra`) and characteristic-free
alternating cobrackets (`LieCoalgebra.IsAlternating`), bundled homomorphisms (`LieCoalgHom`,
`C →ₗ⁅R⁆ᶜ D`) and equivalences (`LieCoalgEquiv`, `C ≃ₗ⁅R⁆ᶜ D`), Lie coideals
(`Submodule.IsLieCoideal`) and universal quotient factorizations (`LieCoalgebra.Quotient`), the
dual Lie algebra on `Module.Dual R C` and `LieCoalgebra.Dual R C`, canonical constructions (`Cᵐᵒᵖ`,
`LieCoalgebra.ofZero`, `LieCoalgebra.ofLinearEquiv`, `Finsupp.lieCoalgebraOfBasis`), and concrete
`[Nontrivial R]` witnesses (`LieCoalgebra.AffineLineDual`, `LieCoalgebra.heisenbergLieCoalgebra`,
`LieCoalgebra.diagCobracketMap`, `LieCoalgebra.nonCoJacobiMap`).

## Main declarations

* `TensorProduct.cyclicPerm`, `TensorProduct.cyclicPermRight`, `TensorProduct.cyclicSum`,
  `TensorProduct.cyclicSumRight`, `LieCoalgebraStruct`, `LieCoalgebra`,
  `LieCoalgebra.IsAlternating`, `LieCoalgebra.IsAbelian`, `LieCoalgHom`, `LieCoalgEquiv`,
  `Submodule.IsLieCoideal`, `LieCoalgebra.Quotient`, `LieCoalgebra.dualBracket`,
  `LieCoalgebra.Dual`, `LieCoalgebra.ofLinearEquiv`, `Finsupp.lieCoalgebraOfBasis`,
  `LieCoalgebra.AffineLineDual`, `LieCoalgebra.heisenbergLieCoalgebra`.
-/

public section

universe u v w w₁

open scoped TensorProduct

/-! ### 1. Cyclic permutations on threefold tensor powers and co-Jacobi equivalence -/

namespace TensorProduct

section CyclicPerm

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The cyclic permutation `(x ⊗ₜ y) ⊗ₜ z ↦ (z ⊗ₜ x) ⊗ₜ y` of order `3` on `(M ⊗[R] M) ⊗[R] M`. -/
def cyclicPerm : M ⊗[R] M ⊗[R] M ≃ₗ[R] M ⊗[R] M ⊗[R] M :=
  TensorProduct.comm R (M ⊗[R] M) M ≪≫ₗ (TensorProduct.assoc R M M M).symm

/-- The cyclic permutation `x ⊗ₜ (y ⊗ₜ z) ↦ z ⊗ₜ (x ⊗ₜ y)` of order `3` on `M ⊗[R] (M ⊗[R] M)`. -/
def cyclicPermRight : M ⊗[R] (M ⊗[R] M) ≃ₗ[R] M ⊗[R] (M ⊗[R] M) :=
  (TensorProduct.assoc R M M M).symm ≪≫ₗ TensorProduct.comm R (M ⊗[R] M) M

/-- The threefold cyclic sum `1 + τ + τ²` on `(M ⊗[R] M) ⊗[R] M`. -/
def cyclicSum : M ⊗[R] M ⊗[R] M →ₗ[R] M ⊗[R] M ⊗[R] M :=
  LinearMap.id + (cyclicPerm R M).toLinearMap +
    (cyclicPerm R M).toLinearMap ∘ₗ (cyclicPerm R M).toLinearMap

/-- The threefold cyclic sum `1 + τ + τ²` on `M ⊗[R] (M ⊗[R] M)`. -/
def cyclicSumRight : M ⊗[R] (M ⊗[R] M) →ₗ[R] M ⊗[R] (M ⊗[R] M) :=
  LinearMap.id + (cyclicPermRight R M).toLinearMap +
    (cyclicPermRight R M).toLinearMap ∘ₗ (cyclicPermRight R M).toLinearMap

variable {R M}

theorem cyclicPerm_def :
    cyclicPerm R M =
      TensorProduct.comm R (M ⊗[R] M) M ≪≫ₗ (TensorProduct.assoc R M M M).symm := by rfl
theorem cyclicPermRight_def :
    cyclicPermRight R M =
      (TensorProduct.assoc R M M M).symm ≪≫ₗ TensorProduct.comm R (M ⊗[R] M) M := by rfl
theorem cyclicSum_def :
    cyclicSum R M = LinearMap.id + (cyclicPerm R M).toLinearMap +
      (cyclicPerm R M).toLinearMap ∘ₗ (cyclicPerm R M).toLinearMap := by rfl
theorem cyclicSumRight_def :
    cyclicSumRight R M = LinearMap.id + (cyclicPermRight R M).toLinearMap +
      (cyclicPermRight R M).toLinearMap ∘ₗ (cyclicPermRight R M).toLinearMap := by rfl

@[simp, grind =] theorem cyclicPerm_tmul (x y z : M) :
    cyclicPerm R M ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = (z ⊗ₜ[R] x) ⊗ₜ[R] y := by rfl
@[simp, grind =] theorem cyclicPerm_symm_tmul (x y z : M) :
    (cyclicPerm R M).symm ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = (y ⊗ₜ[R] z) ⊗ₜ[R] x := by rfl
@[simp, grind =] theorem cyclicPermRight_tmul (x y z : M) :
    cyclicPermRight R M (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = z ⊗ₜ[R] (x ⊗ₜ[R] y) := by rfl
@[simp, grind =] theorem cyclicPermRight_symm_tmul (x y z : M) :
    (cyclicPermRight R M).symm (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (z ⊗ₜ[R] x) := by rfl

@[simp] theorem cyclicPerm_cyclicPerm_cyclicPerm (t : M ⊗[R] M ⊗[R] M) :
    cyclicPerm R M (cyclicPerm R M (cyclicPerm R M t)) = t := by
  have h : (cyclicPerm R M ≪≫ₗ cyclicPerm R M ≪≫ₗ cyclicPerm R M).toLinearMap = LinearMap.id :=
    TensorProduct.ext_threefold fun _ _ _ ↦ rfl
  exact congr($h t)

@[simp] theorem cyclicPermRight_cyclicPermRight_cyclicPermRight (t : M ⊗[R] (M ⊗[R] M)) :
    cyclicPermRight R M (cyclicPermRight R M (cyclicPermRight R M t)) = t := by
  have h : (cyclicPermRight R M ≪≫ₗ cyclicPermRight R M ≪≫ₗ cyclicPermRight R M).toLinearMap =
      LinearMap.id := TensorProduct.ext_threefold' fun _ _ _ ↦ rfl
  exact congr($h t)

/-- `TensorProduct.assoc` intertwines `cyclicPerm` with `cyclicPermRight`. -/
@[simp] theorem assoc_cyclicPerm (t : M ⊗[R] M ⊗[R] M) :
    TensorProduct.assoc R M M M (cyclicPerm R M t) =
      cyclicPermRight R M (TensorProduct.assoc R M M M t) := by
  have h : (TensorProduct.assoc R M M M).toLinearMap ∘ₗ (cyclicPerm R M).toLinearMap =
      (cyclicPermRight R M).toLinearMap ∘ₗ (TensorProduct.assoc R M M M).toLinearMap :=
    TensorProduct.ext_threefold fun _ _ _ ↦ rfl
  exact congr($h t)

/-- `(TensorProduct.assoc).symm` intertwines `cyclicPermRight` with `cyclicPerm`. -/
@[simp] theorem assoc_symm_cyclicPermRight (t : M ⊗[R] (M ⊗[R] M)) :
    (TensorProduct.assoc R M M M).symm (cyclicPermRight R M t) =
      cyclicPerm R M ((TensorProduct.assoc R M M M).symm t) := by
  apply (TensorProduct.assoc R M M M).injective
  rw [LinearEquiv.apply_symm_apply, assoc_cyclicPerm, LinearEquiv.apply_symm_apply]

/-- Naturality of `TensorProduct.cyclicPerm` under `TensorProduct.map (map f f) f`. -/
theorem cyclicPerm_map {N : Type w} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N)
    (t : M ⊗[R] M ⊗[R] M) :
    cyclicPerm R N (TensorProduct.map (TensorProduct.map f f) f t) =
      TensorProduct.map (TensorProduct.map f f) f (cyclicPerm R M t) := by
  have h : (cyclicPerm R N).toLinearMap ∘ₗ TensorProduct.map (TensorProduct.map f f) f =
      TensorProduct.map (TensorProduct.map f f) f ∘ₗ (cyclicPerm R M).toLinearMap :=
    TensorProduct.ext_threefold fun _ _ _ ↦ rfl
  exact congr($h t)

@[simp, grind =] theorem cyclicSum_apply (t : M ⊗[R] M ⊗[R] M) :
    cyclicSum R M t = t + cyclicPerm R M t + cyclicPerm R M (cyclicPerm R M t) := by rfl
@[simp, grind =] theorem cyclicSumRight_apply (t : M ⊗[R] (M ⊗[R] M)) :
    cyclicSumRight R M t =
      t + cyclicPermRight R M t + cyclicPermRight R M (cyclicPermRight R M t) := by rfl
theorem assoc_cyclicSum (t : M ⊗[R] M ⊗[R] M) :
    TensorProduct.assoc R M M M (cyclicSum R M t) =
      cyclicSumRight R M (TensorProduct.assoc R M M M t) := by
  simp [cyclicSum_apply, cyclicSumRight_apply]
theorem assoc_symm_cyclicSumRight (t : M ⊗[R] (M ⊗[R] M)) :
    (TensorProduct.assoc R M M M).symm (cyclicSumRight R M t) =
      cyclicSum R M ((TensorProduct.assoc R M M M).symm t) := by
  simp [cyclicSum_apply, cyclicSumRight_apply]

/-- Naturality of `TensorProduct.cyclicSum` under `TensorProduct.map (map f f) f`. -/
theorem cyclicSum_map {N : Type w} [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N)
    (t : M ⊗[R] M ⊗[R] M) :
    cyclicSum R N (TensorProduct.map (TensorProduct.map f f) f t) =
      TensorProduct.map (TensorProduct.map f f) f (cyclicSum R M t) := by
  simp [cyclicSum_apply, cyclicPerm_map]

theorem cyclicSum_cyclicPerm (t : M ⊗[R] M ⊗[R] M) :
    cyclicSum R M (cyclicPerm R M t) = cyclicSum R M t := by
  simp only [cyclicSum_apply, cyclicPerm_cyclicPerm_cyclicPerm]; rw [add_comm _ t, ← add_assoc]

/-- Universal tensor identity relating `rTensor` after `comm` with `lTensor` up to `cyclicPerm`
and `assoc.symm`, with no symmetry assumptions on `δ`. -/
theorem cyclicPerm_rTensor_comm {N : Type w} [AddCommMonoid N] [Module R N]
    (δ : N →ₗ[R] M ⊗[R] M) (w : M ⊗[R] N) :
    cyclicPerm R M (δ.rTensor M (TensorProduct.comm R M N w)) =
      (TensorProduct.assoc R M M M).symm (δ.lTensor M w) := by
  have h : (cyclicPerm R M).toLinearMap ∘ₗ δ.rTensor M ∘ₗ (TensorProduct.comm R M N).toLinearMap =
      (TensorProduct.assoc R M M M).symm.toLinearMap ∘ₗ δ.lTensor M :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact congr($h w)

end CyclicPerm

section CoJacobiEquivalence

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

/-- For any coskew `R`-linear map `δ : C →ₗ[R] C ⊗[R] C` (`comm ∘ δ = -δ`), the left-associated
co-Jacobi cyclic sum `(1 + τ + τ²)((δ ⊗ id)(δ x))` is the negative image under `assoc.symm` of
the right-associated co-Jacobi cyclic sum `(1 + τ + τ²)((id ⊗ δ)(δ x))`. -/
theorem cyclicSum_rTensor_eq_neg_assoc_symm_cyclicSumRight_lTensor
    {δ : C →ₗ[R] C ⊗[R] C} (hskew : ∀ x : C, TensorProduct.comm R C C (δ x) = -δ x) (x : C) :
    cyclicSum R C (δ.rTensor C (δ x)) =
      -(TensorProduct.assoc R C C C).symm (cyclicSumRight R C (δ.lTensor C (δ x))) := by
  have h1 : cyclicPerm R C (δ.rTensor C (δ x)) =
      -(TensorProduct.assoc R C C C).symm (δ.lTensor C (δ x)) := by
    have hdx : δ x = -TensorProduct.comm R C C (δ x) := by rw [hskew x, neg_neg]
    conv_lhs => rw [hdx]; rw [map_neg, map_neg, cyclicPerm_rTensor_comm]
  rw [← cyclicSum_cyclicPerm, h1, map_neg, assoc_symm_cyclicSumRight]

/-- Equivalence of the left-iterated `(δ ⊗ id) ∘ δ` and right-iterated `(id ⊗ δ) ∘ δ` co-Jacobi
identities for any coskew linear map `δ : C →ₗ[R] C ⊗[R] C`. -/
theorem cyclicSum_rTensor_eq_zero_iff_cyclicSumRight_lTensor_eq_zero
    {δ : C →ₗ[R] C ⊗[R] C} (hskew : ∀ x : C, TensorProduct.comm R C C (δ x) = -δ x) (x : C) :
    cyclicSum R C (δ.rTensor C (δ x)) = 0 ↔
      cyclicSumRight R C (δ.lTensor C (δ x)) = 0 := by
  rw [cyclicSum_rTensor_eq_neg_assoc_symm_cyclicSumRight_lTensor hskew x, neg_eq_zero,
    LinearEquiv.map_eq_zero_iff]

end CoJacobiEquivalence

end TensorProduct

/-! ### 2. Lie coalgebras, alternating cobrackets, homomorphisms, and equivalences -/

/-- Underlying cobracket data `δ : C →ₗ[R] C ⊗[R] C` on an `R`-module `C`. -/
class LieCoalgebraStruct (R : Type u) (C : Type v) [CommSemiring R]
    [AddCommMonoid C] [Module R C] where
  /-- The Lie cobracket `δ : C →ₗ[R] C ⊗[R] C`. -/
  cobracket : C →ₗ[R] C ⊗[R] C

/-- A *Lie coalgebra* over a commutative ring `R` is an `R`-module `C` equipped with an `R`-linear
cobracket `cobracket : C →ₗ[R] C ⊗[R] C` satisfying coskewness (`comm ∘ cobracket = -cobracket`)
and the co-Jacobi identity (`(1 + τ + τ²) ∘ (cobracket ⊗ id) ∘ cobracket = 0`). -/
class LieCoalgebra (R : Type u) (C : Type v) [CommRing R] [AddCommGroup C] [Module R C]
    extends LieCoalgebraStruct R C where
  /-- Coskewness (antisymmetry) of the Lie cobracket: `σ(δ(x)) = -δ(x)`. -/
  coskew : ∀ x : C, TensorProduct.comm R C C (cobracket x) = -cobracket x
  /-- Co-Jacobi identity: `(1 + τ + τ²)((δ ⊗ id)(δ(x))) = 0`. -/
  cojacobi : ∀ x : C, TensorProduct.cyclicSum R C (cobracket.rTensor C (cobracket x)) = 0

namespace LieCoalgebra

export LieCoalgebraStruct (cobracket)

/-- Characteristic-free alternating property of a Lie cobracket: every symmetric diagonal pairing
`mul' ∘ (f ⊗ f)` vanishes on `cobracket x`. This holds automatically whenever `cobracket x` is an
`R`-linear combination of `a ⊗ₜ b - b ⊗ₜ a` (such as Turaev's cobracket) and holds over any
`2`-torsion-free ring by coskewness alone. -/
class IsAlternating (R : Type u) (C : Type v) [CommSemiring R] [AddCommMonoid C] [Module R C]
    [LieCoalgebraStruct R C] : Prop where
  /-- Every linear functional `f : Module.Dual R C` satisfies `(f ⊗ f)(δ(x)) = 0`. -/
  mul_map_self_cobracket :
    ∀ (f : Module.Dual R C) (x : C), LinearMap.mul' R R (TensorProduct.map f f (cobracket x)) = 0

/-- A Lie coalgebra (or `LieCoalgebraStruct`) is *abelian* if its cobracket vanishes identically. -/
class IsAbelian (R : Type u) (C : Type v) [CommSemiring R] [AddCommMonoid C] [Module R C]
    [LieCoalgebraStruct R C] : Prop where
  /-- Every element has zero cobracket. -/
  cobracket_eq_zero : ∀ x : C, cobracket (R := R) x = 0

section BasicLaws

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

theorem isAbelian_iff [LieCoalgebraStruct R C] :
    IsAbelian R C ↔ cobracket (R := R) (C := C) = 0 :=
  ⟨fun h ↦ LinearMap.ext h.cobracket_eq_zero, fun h ↦ ⟨fun x ↦ by simp [h]⟩⟩

@[simp] theorem cobracket_eq_zero_of_isAbelian [LieCoalgebraStruct R C] [IsAbelian R C] (x : C) :
    cobracket (R := R) x = 0 := IsAbelian.cobracket_eq_zero x
instance instIsAbelianOfSubsingleton [LieCoalgebraStruct R C] [Subsingleton C] :
    IsAbelian R C := ⟨fun x ↦ by rw [Subsingleton.elim x 0, map_zero]⟩
instance instIsAlternatingOfIsAbelian [LieCoalgebraStruct R C] [IsAbelian R C] :
    IsAlternating R C := ⟨fun _ _ ↦ by simp⟩

@[simp] theorem mul_map_self_cobracket_eq_zero [LieCoalgebraStruct R C] [IsAlternating R C]
    (f : Module.Dual R C) (x : C) :
    LinearMap.mul' R R (TensorProduct.map f f (cobracket x)) = 0 :=
  IsAlternating.mul_map_self_cobracket f x

/-- Criterion for `LieCoalgebra.IsAlternating` on alternating pure differences `a ⊗ₜ b - b ⊗ₜ a`. -/
theorem mul_map_self_tmul_sub_tmul (f : Module.Dual R C) (a b : C) :
    LinearMap.mul' R R (TensorProduct.map f f (a ⊗ₜ[R] b - b ⊗ₜ[R] a)) = 0 := by simp [mul_comm]

variable [LieCoalgebra R C]

@[simp, grind =] theorem comm_cobracket (x : C) :
    TensorProduct.comm R C C (cobracket x) = -cobracket x := LieCoalgebra.coskew x
theorem comm_comp_cobracket :
    (TensorProduct.comm R C C).toLinearMap ∘ₗ cobracket (R := R) (C := C) = -cobracket :=
  LinearMap.ext comm_cobracket
theorem add_comm_cobracket (x : C) :
    cobracket x + TensorProduct.comm R C C (cobracket x) = 0 := by
  rw [comm_cobracket, add_neg_cancel]

/-- Pointwise left-associated co-Jacobi identity `(1 + τ + τ²)((δ ⊗ id)(δ x)) = 0`. -/
theorem cyclicSum_rTensor_cobracket (x : C) :
    TensorProduct.cyclicSum R C ((cobracket (R := R)).rTensor C (cobracket x)) = 0 :=
  LieCoalgebra.cojacobi x
@[simp] theorem cojacobi_apply (x : C) :
    (cobracket (R := R)).rTensor C (cobracket x) +
      TensorProduct.cyclicPerm R C ((cobracket (R := R)).rTensor C (cobracket x)) +
      TensorProduct.cyclicPerm R C
        (TensorProduct.cyclicPerm R C ((cobracket (R := R)).rTensor C (cobracket x))) = 0 :=
  LieCoalgebra.cojacobi x
theorem cyclicSum_comp_rTensor_cobracket :
    TensorProduct.cyclicSum R C ∘ₗ (cobracket (R := R) (C := C)).rTensor C ∘ₗ cobracket = 0 :=
  LinearMap.ext cyclicSum_rTensor_cobracket

/-- Pointwise right-associated co-Jacobi identity `(1 + τ + τ²)((id ⊗ δ)(δ x)) = 0`, matching
`(τ² + τ + 1) ∘ (Id ⊗ δ) ∘ δ = 0` verbatim. -/
theorem cojacobi_right (x : C) :
    TensorProduct.cyclicSumRight R C ((cobracket (R := R)).lTensor C (cobracket x)) = 0 :=
  (TensorProduct.cyclicSum_rTensor_eq_zero_iff_cyclicSumRight_lTensor_eq_zero
    comm_cobracket x).mp (cyclicSum_rTensor_cobracket x)
@[simp] theorem cojacobi_right_apply (x : C) :
    (cobracket (R := R)).lTensor C (cobracket x) +
      TensorProduct.cyclicPermRight R C ((cobracket (R := R)).lTensor C (cobracket x)) +
      TensorProduct.cyclicPermRight R C
        (TensorProduct.cyclicPermRight R C ((cobracket (R := R)).lTensor C (cobracket x))) = 0 :=
  cojacobi_right x
theorem cyclicSumRight_comp_lTensor_cobracket :
    TensorProduct.cyclicSumRight R C ∘ₗ (cobracket (R := R) (C := C)).lTensor C ∘ₗ cobracket = 0 :=
  LinearMap.ext cojacobi_right

/-- Over any `2`-torsion-free ring (`[NoZeroSMulDivisors ℕ R]`), every `LieCoalgebra R C` is
automatically `IsAlternating R C`. -/
theorem isAlternating_of_noZeroSMulDivisors [NoZeroSMulDivisors ℕ R] : IsAlternating R C where
  mul_map_self_cobracket f x := by
    set a := LinearMap.mul' R R (TensorProduct.map f f (cobracket x))
    have hcomm : LinearMap.mul' R R
        (TensorProduct.map f f (TensorProduct.comm R C C (cobracket x))) = a := by
      have heq : LinearMap.mul' R R ∘ₗ TensorProduct.map f f ∘ₗ
          (TensorProduct.comm R C C).toLinearMap = LinearMap.mul' R R ∘ₗ TensorProduct.map f f :=
        TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
      exact congr($heq (cobracket x))
    rw [comm_cobracket, map_neg, map_neg] at hcomm
    have h2 : (2 : ℕ) • a = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hcomm.symm
    exact (eq_zero_or_eq_zero_of_smul_eq_zero h2).resolve_left (by decide)

end BasicLaws

end LieCoalgebra

/-- Bundled homomorphism `C →ₗ⁅R⁆ᶜ D` of `R`-Lie coalgebras: an `R`-linear map `f : C →ₗ[R] D`
satisfying `cobracket (f x) = TensorProduct.map f f (cobracket x)` for all `x : C`. -/
structure LieCoalgHom (R : Type u) (C : Type v) (D : Type w) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
    [LieCoalgebraStruct R C] [LieCoalgebraStruct R D] extends C →ₗ[R] D where
  /-- Compatibility with the Lie cobracket: `δ_D (f x) = (f ⊗ f) (δ_C x)`. -/
  map_cobracket' :
    ∀ x : C, LieCoalgebra.cobracket (toLinearMap x) =
      TensorProduct.map toLinearMap toLinearMap (LieCoalgebra.cobracket x)

/-- Notation `C →ₗ⁅R⁆ᶜ D` for `R`-Lie coalgebra homomorphisms. -/
scoped[LieCoalgebra] notation:25 C " →ₗ⁅" R:25 "⁆ᶜ " D:0 => LieCoalgHom R C D

open scoped LieCoalgebra

/-- Class of bundled `R`-Lie coalgebra homomorphisms `F` from `C` to `D`. -/
class LieCoalgHomClass (F : Type*) (R C D : outParam Type*) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
    [LieCoalgebraStruct R C] [LieCoalgebraStruct R D] [FunLike F C D] : Prop
    extends LinearMapClass F R C D where
  /-- Every morphism in `F` intertwines `LieCoalgebra.cobracket` with `TensorProduct.map`. -/
  map_cobracket (f : F) (x : C) :
    LieCoalgebra.cobracket (f x) =
      TensorProduct.map (f : C →ₗ[R] D) (f : C →ₗ[R] D) (LieCoalgebra.cobracket x)

namespace LieCoalgHom

variable {R : Type u} {C : Type v} {D : Type w} {E : Type w₁} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] [AddCommMonoid E] [Module R E]
  [LieCoalgebraStruct R C] [LieCoalgebraStruct R D] [LieCoalgebraStruct R E]

instance instFunLike : FunLike (C →ₗ⁅R⁆ᶜ D) C D where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨⟨_, _⟩, _⟩, _⟩; rcases g with ⟨⟨⟨_, _⟩, _⟩, _⟩; congr

instance instLieCoalgHomClass : LieCoalgHomClass (C →ₗ⁅R⁆ᶜ D) R C D where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'
  map_cobracket f := f.map_cobracket'

attribute [coe] LieCoalgHom.toLinearMap
instance instCoeToLinearMap : Coe (C →ₗ⁅R⁆ᶜ D) (C →ₗ[R] D) := ⟨LieCoalgHom.toLinearMap⟩

@[simp, norm_cast] theorem coe_toLinearMap (f : C →ₗ⁅R⁆ᶜ D) : ⇑(f : C →ₗ[R] D) = f := by rfl
@[simp] theorem coe_mk (f : C →ₗ[R] D) (hf) : ⇑(⟨f, hf⟩ : C →ₗ⁅R⁆ᶜ D) = f := by rfl
@[simp, norm_cast] theorem toLinearMap_mk (f : C →ₗ[R] D) (hf) :
    ((⟨f, hf⟩ : C →ₗ⁅R⁆ᶜ D) : C →ₗ[R] D) = f := by rfl
theorem toLinearMap_injective : Function.Injective ((↑) : (C →ₗ⁅R⁆ᶜ D) → C →ₗ[R] D) :=
  fun _ _ h ↦ DFunLike.coe_injective (congrArg (fun φ : C →ₗ[R] D ↦ ⇑φ) h)
@[ext] theorem ext {f g : C →ₗ⁅R⁆ᶜ D} (h : ∀ x : C, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_cobracket (f : C →ₗ⁅R⁆ᶜ D) (x : C) :
    LieCoalgebra.cobracket (f x) =
      TensorProduct.map (f : C →ₗ[R] D) (f : C →ₗ[R] D) (LieCoalgebra.cobracket x) :=
  f.map_cobracket' x
theorem cobracket_comp_toLinearMap (f : C →ₗ⁅R⁆ᶜ D) :
    LieCoalgebra.cobracket ∘ₗ (f : C →ₗ[R] D) =
      TensorProduct.map (f : C →ₗ[R] D) (f : C →ₗ[R] D) ∘ₗ LieCoalgebra.cobracket :=
  LinearMap.ext f.map_cobracket

variable (R C) in
/-- Identity homomorphism of an `R`-Lie coalgebra. -/
protected def id : C →ₗ⁅R⁆ᶜ C := { toLinearMap := LinearMap.id, map_cobracket' := fun _ ↦ by simp }

@[simp, grind =] theorem id_apply (x : C) : LieCoalgHom.id R C x = x := by rfl
@[simp, norm_cast] theorem toLinearMap_id : ((LieCoalgHom.id R C) : C →ₗ[R] C) = LinearMap.id := by
  rfl

instance instZero : Zero (C →ₗ⁅R⁆ᶜ D) := ⟨{ toLinearMap := 0, map_cobracket' := fun _ ↦ by simp }⟩
instance instInhabited : Inhabited (C →ₗ⁅R⁆ᶜ D) := ⟨0⟩
@[simp, grind =] theorem zero_apply (x : C) : (0 : C →ₗ⁅R⁆ᶜ D) x = 0 := by rfl
@[simp, norm_cast] theorem toLinearMap_zero : ((0 : C →ₗ⁅R⁆ᶜ D) : C →ₗ[R] D) = 0 := by rfl

/-- Composition of `R`-Lie coalgebra homomorphisms. -/
def comp (g : D →ₗ⁅R⁆ᶜ E) (f : C →ₗ⁅R⁆ᶜ D) : C →ₗ⁅R⁆ᶜ E where
  toLinearMap := (g : D →ₗ[R] E) ∘ₗ (f : C →ₗ[R] D)
  map_cobracket' x := by simp [map_cobracket, TensorProduct.map_map]

theorem comp_def (g : D →ₗ⁅R⁆ᶜ E) (f : C →ₗ⁅R⁆ᶜ D) :
    (g.comp f : C →ₗ[R] E) = (g : D →ₗ[R] E) ∘ₗ (f : C →ₗ[R] D) := by rfl
@[simp, grind =] theorem comp_apply (g : D →ₗ⁅R⁆ᶜ E) (f : C →ₗ⁅R⁆ᶜ D) (x : C) :
    g.comp f x = g (f x) := by rfl
@[simp, norm_cast] theorem toLinearMap_comp (g : D →ₗ⁅R⁆ᶜ E) (f : C →ₗ⁅R⁆ᶜ D) :
    (g.comp f : C →ₗ[R] E) = (g : D →ₗ[R] E) ∘ₗ (f : C →ₗ[R] D) := by rfl
@[simp] theorem comp_id (f : C →ₗ⁅R⁆ᶜ D) : f.comp (LieCoalgHom.id R C) = f := ext fun _ ↦ rfl
@[simp] theorem id_comp (f : C →ₗ⁅R⁆ᶜ D) : (LieCoalgHom.id R D).comp f = f := ext fun _ ↦ rfl
theorem comp_assoc {F : Type*} [AddCommMonoid F] [Module R F] [LieCoalgebraStruct R F]
    (h : E →ₗ⁅R⁆ᶜ F) (g : D →ₗ⁅R⁆ᶜ E) (f : C →ₗ⁅R⁆ᶜ D) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

/-- The kernel `R`-submodule of a Lie coalgebra homomorphism `f : C →ₗ⁅R⁆ᶜ D`. -/
@[expose] def ker (f : C →ₗ⁅R⁆ᶜ D) : Submodule R C := LinearMap.ker (f : C →ₗ[R] D)
theorem ker_def (f : C →ₗ⁅R⁆ᶜ D) : f.ker = LinearMap.ker (f : C →ₗ[R] D) := by rfl
@[simp, grind =] theorem mem_ker {f : C →ₗ⁅R⁆ᶜ D} {x : C} : x ∈ f.ker ↔ f x = 0 := LinearMap.mem_ker

end LieCoalgHom

/-- Bundled isomorphism (equivalence) `C ≃ₗ⁅R⁆ᶜ D` of `R`-Lie coalgebras: a linear equivalence
that is also a Lie coalgebra homomorphism. -/
structure LieCoalgEquiv (R : Type u) (C : Type v) (D : Type w) [CommSemiring R]
    [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D]
    [LieCoalgebraStruct R C] [LieCoalgebraStruct R D] extends C →ₗ⁅R⁆ᶜ D, C ≃ₗ[R] D

attribute [nolint docBlame] LieCoalgEquiv.toLieCoalgHom LieCoalgEquiv.toLinearEquiv

/-- Notation `C ≃ₗ⁅R⁆ᶜ D` for `R`-Lie coalgebra isomorphisms. -/
scoped[LieCoalgebra] notation:50 C " ≃ₗ⁅" R:50 "⁆ᶜ " D:50 => LieCoalgEquiv R C D

namespace LieCoalgEquiv

variable {R : Type u} {C : Type v} {D : Type w} {E : Type w₁} [CommSemiring R]
  [AddCommMonoid C] [Module R C] [AddCommMonoid D] [Module R D] [AddCommMonoid E] [Module R E]
  [LieCoalgebraStruct R C] [LieCoalgebraStruct R D] [LieCoalgebraStruct R E]

instance instEquivLike : EquivLike (C ≃ₗ⁅R⁆ᶜ D) C D where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ _ _ := by
    rcases e₁ with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _, _, _⟩; rcases e₂ with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _, _, _⟩; congr

instance instLieCoalgHomClass : LieCoalgHomClass (C ≃ₗ⁅R⁆ᶜ D) R C D where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'
  map_cobracket e := e.map_cobracket'

instance instLinearEquivClass : LinearEquivClass (C ≃ₗ⁅R⁆ᶜ D) R C D where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

attribute [coe] LieCoalgEquiv.toLieCoalgHom LieCoalgEquiv.toLinearEquiv
instance instCoeToLieCoalgHom : Coe (C ≃ₗ⁅R⁆ᶜ D) (C →ₗ⁅R⁆ᶜ D) := ⟨toLieCoalgHom⟩
instance instCoeToLinearEquiv : CoeOut (C ≃ₗ⁅R⁆ᶜ D) (C ≃ₗ[R] D) := ⟨toLinearEquiv⟩

@[simp, norm_cast] theorem coe_toLieCoalgHom (e : C ≃ₗ⁅R⁆ᶜ D) : ⇑(e : C →ₗ⁅R⁆ᶜ D) = e := by rfl
@[norm_cast] theorem coe_toLinearEquiv (e : C ≃ₗ⁅R⁆ᶜ D) : ⇑(e : C ≃ₗ[R] D) = e := by rfl
@[ext] theorem ext {e₁ e₂ : C ≃ₗ⁅R⁆ᶜ D} (h : ∀ x : C, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem map_cobracket (e : C ≃ₗ⁅R⁆ᶜ D) (x : C) :
    LieCoalgebra.cobracket (e x) =
      TensorProduct.map (e : C ≃ₗ[R] D).toLinearMap (e : C ≃ₗ[R] D).toLinearMap
        (LieCoalgebra.cobracket x) := e.map_cobracket' x

/-- Construct a `LieCoalgEquiv` from a `LinearEquiv` preserving `LieCoalgebra.cobracket`. -/
def ofLinearEquiv (e : C ≃ₗ[R] D)
    (he : ∀ x : C, LieCoalgebra.cobracket (e x) =
      TensorProduct.map e.toLinearMap e.toLinearMap (LieCoalgebra.cobracket x)) : C ≃ₗ⁅R⁆ᶜ D :=
  { e with map_cobracket' := he }

theorem ofLinearEquiv_def (e : C ≃ₗ[R] D) (he) : (ofLinearEquiv e he : C ≃ₗ[R] D) = e := by rfl
@[simp, grind =] theorem ofLinearEquiv_apply (e : C ≃ₗ[R] D) (he) (x : C) :
    ofLinearEquiv e he x = e x := by rfl

/-- Construct a `LieCoalgEquiv` from mutually inverse `LieCoalgHom`s. -/
def ofLieCoalgHom (f : C →ₗ⁅R⁆ᶜ D) (g : D →ₗ⁅R⁆ᶜ C)
    (hfg : f.comp g = LieCoalgHom.id R D) (hgf : g.comp f = LieCoalgHom.id R C) : C ≃ₗ⁅R⁆ᶜ D :=
  { f with invFun := g, left_inv := DFunLike.congr_fun hgf, right_inv := DFunLike.congr_fun hfg }

@[simp, grind =] theorem ofLieCoalgHom_apply (f : C →ₗ⁅R⁆ᶜ D) (g : D →ₗ⁅R⁆ᶜ C) (hfg hgf) (x : C) :
    ofLieCoalgHom f g hfg hgf x = f x := by rfl

variable (R C) in
/-- Reflexive Lie coalgebra equivalence `C ≃ₗ⁅R⁆ᶜ C`. -/
@[refl] def refl : C ≃ₗ⁅R⁆ᶜ C := { LieCoalgHom.id R C, LinearEquiv.refl R C with }

@[simp, grind =] theorem refl_apply (x : C) : refl R C x = x := by rfl
@[simp] theorem refl_toLieCoalgHom : (refl R C : C →ₗ⁅R⁆ᶜ C) = LieCoalgHom.id R C := by rfl
@[simp] theorem refl_toLinearEquiv : (refl R C : C ≃ₗ[R] C) = LinearEquiv.refl R C := by rfl

/-- Inverse of a Lie coalgebra equivalence `e : C ≃ₗ⁅R⁆ᶜ D`. -/
@[symm] def symm (e : C ≃ₗ⁅R⁆ᶜ D) : D ≃ₗ⁅R⁆ᶜ C :=
  ofLinearEquiv e.toLinearEquiv.symm fun y ↦ by
    set eL : C ≃ₗ[R] D := e.toLinearEquiv
    apply (TensorProduct.congr eL eL).injective
    have hy : LieCoalgebra.cobracket (eL (eL.symm y)) =
        TensorProduct.map eL.toLinearMap eL.toLinearMap
          (LieCoalgebra.cobracket (eL.symm y)) := e.map_cobracket (eL.symm y)
    rw [eL.apply_symm_apply] at hy
    change TensorProduct.map eL.toLinearMap eL.toLinearMap
        (LieCoalgebra.cobracket (eL.symm y)) =
      TensorProduct.map eL.toLinearMap eL.toLinearMap
        (TensorProduct.map eL.symm.toLinearMap eL.symm.toLinearMap (LieCoalgebra.cobracket y))
    rw [← hy, TensorProduct.map_map, eL.comp_symm, TensorProduct.map_id, LinearMap.id_apply]

@[simp] theorem symm_toLinearEquiv (e : C ≃ₗ⁅R⁆ᶜ D) :
    (e.symm : D ≃ₗ[R] C) = (e : C ≃ₗ[R] D).symm := by rfl
@[simp, grind =] theorem symm_apply_apply (e : C ≃ₗ⁅R⁆ᶜ D) (x : C) : e.symm (e x) = x :=
  (e : C ≃ₗ[R] D).symm_apply_apply x
@[simp, grind =] theorem apply_symm_apply (e : C ≃ₗ⁅R⁆ᶜ D) (y : D) : e (e.symm y) = y :=
  (e : C ≃ₗ[R] D).apply_symm_apply y
@[simp] theorem symm_symm (e : C ≃ₗ⁅R⁆ᶜ D) : e.symm.symm = e := ext fun _ ↦ rfl
@[simp, grind =] theorem ofLinearEquiv_symm_apply (e : C ≃ₗ[R] D) (he) (y : D) :
    (ofLinearEquiv e he).symm y = e.symm y := by rfl
@[simp, grind =] theorem ofLieCoalgHom_symm_apply (f : C →ₗ⁅R⁆ᶜ D) (g : D →ₗ⁅R⁆ᶜ C) (hfg hgf)
    (y : D) : (ofLieCoalgHom f g hfg hgf).symm y = g y := by rfl

/-- Transitive composition of Lie coalgebra equivalences. -/
@[trans] def trans (e₁ : C ≃ₗ⁅R⁆ᶜ D) (e₂ : D ≃ₗ⁅R⁆ᶜ E) : C ≃ₗ⁅R⁆ᶜ E :=
  { (e₂ : D →ₗ⁅R⁆ᶜ E).comp (e₁ : C →ₗ⁅R⁆ᶜ D), (e₁ : C ≃ₗ[R] D) ≪≫ₗ (e₂ : D ≃ₗ[R] E) with }

@[simp, grind =] theorem trans_apply (e₁ : C ≃ₗ⁅R⁆ᶜ D) (e₂ : D ≃ₗ⁅R⁆ᶜ E) (x : C) :
    e₁.trans e₂ x = e₂ (e₁ x) := by rfl
@[simp] theorem trans_toLieCoalgHom (e₁ : C ≃ₗ⁅R⁆ᶜ D) (e₂ : D ≃ₗ⁅R⁆ᶜ E) :
    (e₁.trans e₂ : C →ₗ⁅R⁆ᶜ E) = (e₂ : D →ₗ⁅R⁆ᶜ E).comp (e₁ : C →ₗ⁅R⁆ᶜ D) := by rfl
@[simp] theorem self_trans_symm (e : C ≃ₗ⁅R⁆ᶜ D) : e.trans e.symm = refl R C :=
  ext e.symm_apply_apply
@[simp] theorem symm_trans_self (e : C ≃ₗ⁅R⁆ᶜ D) : e.symm.trans e = refl R D :=
  ext e.apply_symm_apply

/-- Promote a bijective `LieCoalgHom` to a `LieCoalgEquiv`. -/
noncomputable def ofBijective {f : C →ₗ⁅R⁆ᶜ D} (hf : Function.Bijective f) : C ≃ₗ⁅R⁆ᶜ D :=
  ofLinearEquiv (LinearEquiv.ofBijective (f : C →ₗ[R] D) hf) f.map_cobracket
@[simp, grind =] theorem ofBijective_apply {f : C →ₗ⁅R⁆ᶜ D} (hf : Function.Bijective f) (x : C) :
    ofBijective hf x = f x := by rfl

end LieCoalgEquiv

namespace LieCoalgebra

section Transport

variable {R : Type u} {C : Type v} {D : Type w} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [LieCoalgebra R C]

/-- Transport a `LieCoalgebra R C` structure across an `R`-linear equivalence `e : C ≃ₗ[R] D`,
setting `δ_D(y) = (e ⊗ e)(δ_C(e⁻¹(y)))`. -/
@[expose, instance_reducible]
def ofLinearEquiv (e : C ≃ₗ[R] D) : LieCoalgebra R D where
  cobracket := TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ cobracket ∘ₗ e.symm.toLinearMap
  coskew y := by
    have hcomm :
        (TensorProduct.comm R D D).toLinearMap ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap =
          TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
            (TensorProduct.comm R C C).toLinearMap := TensorProduct.ext' fun _ _ ↦ rfl
    change ((TensorProduct.comm R D D).toLinearMap ∘ₗ
      TensorProduct.map e.toLinearMap e.toLinearMap) (cobracket (e.symm y)) = _
    rw [hcomm, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, comm_cobracket, map_neg]; rfl
  cojacobi y := by
    set δD : D →ₗ[R] D ⊗[R] D :=
      TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ cobracket ∘ₗ e.symm.toLinearMap
    have hr : δD.rTensor D (δD y) =
        TensorProduct.map (TensorProduct.map e.toLinearMap e.toLinearMap) e.toLinearMap
          ((cobracket (R := R)).rTensor C (cobracket (e.symm y))) := by
      have heq : δD.rTensor D ∘ₗ TensorProduct.map e.toLinearMap e.toLinearMap =
          TensorProduct.map (TensorProduct.map e.toLinearMap e.toLinearMap) e.toLinearMap ∘ₗ
            (cobracket (R := R)).rTensor C := TensorProduct.ext' fun _ _ ↦ by simp [δD]
      exact congr($heq (cobracket (e.symm y)))
    change TensorProduct.cyclicSum R D (δD.rTensor D (δD y)) = 0
    rw [hr, TensorProduct.cyclicSum_map, cyclicSum_rTensor_cobracket, map_zero]

theorem cobracket_ofLinearEquiv (e : C ≃ₗ[R] D) (y : D) :
    @cobracket R D _ _ _ (ofLinearEquiv e).toLieCoalgebraStruct y =
      TensorProduct.map e.toLinearMap e.toLinearMap (cobracket (e.symm y)) := by rfl

/-- When `D` carries `LieCoalgebra.ofLinearEquiv e`, `e` upgrades canonically to a Lie coalgebra
isomorphism `C ≃ₗ⁅R⁆ᶜ D`. -/
def equivOfLinearEquiv (e : C ≃ₗ[R] D) :
    @LieCoalgEquiv R C D _ _ _ _ _ _ (ofLinearEquiv e).toLieCoalgebraStruct :=
  @LieCoalgEquiv.ofLinearEquiv R C D _ _ _ _ _ _ (ofLinearEquiv e).toLieCoalgebraStruct e fun x ↦ by
    change TensorProduct.map e.toLinearMap e.toLinearMap (cobracket (e.symm (e x))) =
      TensorProduct.map e.toLinearMap e.toLinearMap (cobracket x)
    rw [e.symm_apply_apply]

end Transport

end LieCoalgebra

/-! ### 3. Lie coideals, quotient Lie coalgebras, and first isomorphism theorem -/

section LieCoideal

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

/-- An `R`-submodule `I` of a Lie coalgebra `C` is a *Lie coideal* if `(mkQ ⊗ mkQ)(cobracket x) = 0`
for every `x ∈ I`, i.e. `cobracket(I) ⊆ ker(mkQ ⊗ mkQ) = im(I ⊗ C → C ⊗ C) + im(C ⊗ I → C ⊗ C)`. -/
@[mk_iff]
class Submodule.IsLieCoideal [LieCoalgebraStruct R C] (I : Submodule R C) : Prop where
  /-- The cobracket of every element of `I` vanishes in `(C ⧸ I) ⊗[R] (C ⧸ I)`. -/
  map_mkQ_cobracket_eq_zero :
    ∀ ⦃x : C⦄, x ∈ I → TensorProduct.map I.mkQ I.mkQ (LieCoalgebra.cobracket x) = 0

/-- Textbook characterization of a Lie coideal: `I` is a Lie coideal if and only if for every
`x ∈ I`, `cobracket x` lies in `im(I ⊗ C → C ⊗ C) ⊔ im(C ⊗ I → C ⊗ C)`. -/
theorem Submodule.isLieCoideal_iff_cobracket_mem [LieCoalgebraStruct R C] (I : Submodule R C) :
    I.IsLieCoideal ↔
      ∀ x ∈ I, LieCoalgebra.cobracket x ∈
        LinearMap.range (LinearMap.lTensor C I.subtype) ⊔
          LinearMap.range (LinearMap.rTensor C I.subtype) := by
  simp_rw [I.isLieCoideal_iff, ← LinearMap.mem_ker,
    TensorProduct.map_ker (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective
      (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective]

namespace Submodule.IsLieCoideal

variable [LieCoalgebraStruct R C]

instance instBot : (⊥ : Submodule R C).IsLieCoideal :=
  ⟨fun x hx ↦ by have hx0 : x = 0 := hx; rw [hx0, map_zero, map_zero]⟩
instance instTop : (⊤ : Submodule R C).IsLieCoideal := ⟨fun _ _ ↦ Subsingleton.elim _ _⟩
instance instOfIsAbelian [LieCoalgebra.IsAbelian R C] (I : Submodule R C) : I.IsLieCoideal :=
  ⟨fun _ _ ↦ by simp⟩

instance instSup (I J : Submodule R C) [I.IsLieCoideal] [J.IsLieCoideal] :
    (I ⊔ J).IsLieCoideal where
  map_mkQ_cobracket_eq_zero x hx := by
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    rw [map_add, map_add]
    have hI : (I ⊔ J).mkQ = (Submodule.factor le_sup_left) ∘ₗ I.mkQ := rfl
    have hJ : (I ⊔ J).mkQ = (Submodule.factor le_sup_right) ∘ₗ J.mkQ := rfl
    have hy0 : TensorProduct.map (I ⊔ J).mkQ (I ⊔ J).mkQ (LieCoalgebra.cobracket y) = 0 := by
      rw [hI, ← TensorProduct.map_map, map_mkQ_cobracket_eq_zero hy, map_zero]
    have hz0 : TensorProduct.map (I ⊔ J).mkQ (I ⊔ J).mkQ (LieCoalgebra.cobracket z) = 0 := by
      rw [hJ, ← TensorProduct.map_map, map_mkQ_cobracket_eq_zero hz, map_zero]
    rw [hy0, hz0, add_zero]

end Submodule.IsLieCoideal

namespace LieCoalgebra.Quotient

section Struct

variable [LieCoalgebraStruct R C] (I : Submodule R C) [I.IsLieCoideal]

instance instLieCoalgebraStruct : LieCoalgebraStruct R (C ⧸ I) where
  cobracket :=
    I.liftQ (TensorProduct.map I.mkQ I.mkQ ∘ₗ LieCoalgebra.cobracket)
      Submodule.IsLieCoideal.map_mkQ_cobracket_eq_zero

theorem cobracket_comp_mkQ :
    LieCoalgebra.cobracket ∘ₗ I.mkQ =
      TensorProduct.map I.mkQ I.mkQ ∘ₗ LieCoalgebra.cobracket (R := R) (C := C) := by rfl
@[simp, grind =] theorem cobracket_mk (x : C) :
    LieCoalgebra.cobracket (Submodule.Quotient.mk (p := I) x) =
      TensorProduct.map I.mkQ I.mkQ (LieCoalgebra.cobracket x) := by rfl
theorem cobracket_mkQ (x : C) :
    LieCoalgebra.cobracket (I.mkQ x) =
      TensorProduct.map I.mkQ I.mkQ (LieCoalgebra.cobracket x) := by rfl

/-- The canonical quotient projection `I.mkQ : C →ₗ[R] C ⧸ I` bundled as a `LieCoalgHom`. -/
def mkQ : C →ₗ⁅R⁆ᶜ C ⧸ I := { toLinearMap := I.mkQ, map_cobracket' := fun _ ↦ rfl }

theorem mkQ_def : ((mkQ I : C →ₗ⁅R⁆ᶜ C ⧸ I) : C →ₗ[R] C ⧸ I) = I.mkQ := by rfl
@[simp, grind =] theorem mkQ_apply (x : C) : mkQ (R := R) I x = Submodule.Quotient.mk x := by rfl
theorem mkQ_surjective : Function.Surjective (mkQ (R := R) I) := I.mkQ_surjective
@[simp, grind =] theorem ker_mkQ : (mkQ (R := R) I).ker = I := I.ker_mkQ
theorem mkQ_eq_zero_iff {x : C} : mkQ (R := R) I x = 0 ↔ x ∈ I :=
  Submodule.Quotient.mk_eq_zero I

@[ext high] theorem hom_ext {D : Type w} [AddCommGroup D] [Module R D] [LieCoalgebraStruct R D]
    {g₁ g₂ : (C ⧸ I) →ₗ⁅R⁆ᶜ D} (h : ∀ x : C, g₁ (mkQ I x) = g₂ (mkQ I x)) : g₁ = g₂ := by
  ext q; obtain ⟨x, rfl⟩ := mkQ_surjective I q; exact h x

/-- Universal descent of a Lie coalgebra homomorphism `f : C →ₗ⁅R⁆ᶜ D` vanishing on a Lie coideal
`I` to `(C ⧸ I) →ₗ⁅R⁆ᶜ D`. -/
def liftQ {D : Type w} [AddCommGroup D] [Module R D] [LieCoalgebraStruct R D]
    (f : C →ₗ⁅R⁆ᶜ D) (hf : I ≤ f.ker) : (C ⧸ I) →ₗ⁅R⁆ᶜ D where
  toLinearMap := I.liftQ (f : C →ₗ[R] D) hf
  map_cobracket' q := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    have hcomp : I.liftQ (f : C →ₗ[R] D) hf ∘ₗ I.mkQ = (f : C →ₗ[R] D) := I.liftQ_mkQ _ hf
    have hmk : I.liftQ (f : C →ₗ[R] D) hf (I.mkQ x) = f x := I.liftQ_apply (f : C →ₗ[R] D) x
    rw [hmk, f.map_cobracket, cobracket_mkQ, TensorProduct.map_map, hcomp]

theorem liftQ_def {D : Type w} [AddCommGroup D] [Module R D] [LieCoalgebraStruct R D]
    (f : C →ₗ⁅R⁆ᶜ D) (hf : I ≤ f.ker) :
    (liftQ I f hf : (C ⧸ I) →ₗ[R] D) = I.liftQ (f : C →ₗ[R] D) hf := by rfl
@[simp, grind =] theorem liftQ_mk {D : Type w} [AddCommGroup D] [Module R D]
    [LieCoalgebraStruct R D] (f : C →ₗ⁅R⁆ᶜ D) (hf : I ≤ f.ker) (x : C) :
    liftQ I f hf (Submodule.Quotient.mk x) = f x := I.liftQ_apply (f : C →ₗ[R] D) x
theorem liftQ_mkQ {D : Type w} [AddCommGroup D] [Module R D]
    [LieCoalgebraStruct R D] (f : C →ₗ⁅R⁆ᶜ D) (hf : I ≤ f.ker) (x : C) :
    liftQ I f hf (mkQ I x) = f x := I.liftQ_apply (f : C →ₗ[R] D) x
@[simp] theorem liftQ_comp_mkQ {D : Type w} [AddCommGroup D] [Module R D] [LieCoalgebraStruct R D]
    (f : C →ₗ⁅R⁆ᶜ D) (hf : I ≤ f.ker) :
    (liftQ I f hf).comp (mkQ I) = f := LieCoalgHom.ext (liftQ_mkQ I f hf)
theorem liftQ_unique {D : Type w} [AddCommGroup D] [Module R D] [LieCoalgebraStruct R D]
    {f : C →ₗ⁅R⁆ᶜ D} {hf : I ≤ f.ker} {g : (C ⧸ I) →ₗ⁅R⁆ᶜ D}
    (hg : g.comp (mkQ I) = f) : g = liftQ I f hf :=
  hom_ext I fun x ↦ (DFunLike.congr_fun hg x).trans (liftQ_mkQ I f hf x).symm

/-- Universal bijection between Lie coalgebra homomorphisms `(C ⧸ I) →ₗ⁅R⁆ᶜ D` and homomorphisms
`f : C →ₗ⁅R⁆ᶜ D` with `I ≤ f.ker`. -/
def homEquiv (D : Type w) [AddCommGroup D] [Module R D] [LieCoalgebraStruct R D] :
    ((C ⧸ I) →ₗ⁅R⁆ᶜ D) ≃ { f : C →ₗ⁅R⁆ᶜ D // I ≤ f.ker } where
  toFun g := ⟨g.comp (mkQ I), fun x hx ↦ by
    rw [LieCoalgHom.mem_ker, LieCoalgHom.comp_apply, (mkQ_eq_zero_iff I).mpr hx, map_zero]⟩
  invFun f := liftQ I f.val f.property
  left_inv _ := (liftQ_unique I rfl).symm
  right_inv f := Subtype.ext (liftQ_comp_mkQ I f.val f.property)

@[simp, grind =] theorem homEquiv_apply {D : Type w} [AddCommGroup D] [Module R D]
    [LieCoalgebraStruct R D] (g : (C ⧸ I) →ₗ⁅R⁆ᶜ D) :
    (homEquiv I D g : C →ₗ⁅R⁆ᶜ D) = g.comp (mkQ I) := by rfl
@[simp, grind =] theorem homEquiv_symm_apply {D : Type w} [AddCommGroup D] [Module R D]
    [LieCoalgebraStruct R D] (f : { f : C →ₗ⁅R⁆ᶜ D // I ≤ f.ker }) :
    (homEquiv I D).symm f = liftQ I f.val f.property := by rfl

instance instIsAlternating [LieCoalgebra.IsAlternating R C] :
    LieCoalgebra.IsAlternating R (C ⧸ I) where
  mul_map_self_cobracket f q := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    rw [cobracket_mkQ, TensorProduct.map_map]
    exact LieCoalgebra.mul_map_self_cobracket_eq_zero (f ∘ₗ I.mkQ) x

instance instIsAbelian [LieCoalgebra.IsAbelian R C] : LieCoalgebra.IsAbelian R (C ⧸ I) :=
  ⟨fun q ↦ by obtain ⟨x, rfl⟩ := I.mkQ_surjective q; simp⟩

end Struct

section Coalgebra

variable [LieCoalgebra R C] (I : Submodule R C) [I.IsLieCoideal]

/-- Canonical quotient `LieCoalgebra R (C ⧸ I)` by a Lie coideal `I : Submodule R C`. -/
instance instLieCoalgebra : LieCoalgebra R (C ⧸ I) where
  coskew q := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    have hcomm :
        (TensorProduct.comm R (C ⧸ I) (C ⧸ I)).toLinearMap ∘ₗ TensorProduct.map I.mkQ I.mkQ =
          TensorProduct.map I.mkQ I.mkQ ∘ₗ (TensorProduct.comm R C C).toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ rfl
    rw [cobracket_mkQ]; exact (congr($hcomm (LieCoalgebra.cobracket x))).trans (by simp)
  cojacobi q := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    have hr :
        (LieCoalgebra.cobracket (R := R) (C := C ⧸ I)).rTensor (C ⧸ I)
          (TensorProduct.map I.mkQ I.mkQ (LieCoalgebra.cobracket x)) =
        TensorProduct.map (TensorProduct.map I.mkQ I.mkQ) I.mkQ
          ((LieCoalgebra.cobracket (R := R) (C := C)).rTensor C (LieCoalgebra.cobracket x)) := by
      have heq :
          (LieCoalgebra.cobracket (R := R) (C := C ⧸ I)).rTensor (C ⧸ I) ∘ₗ
              TensorProduct.map I.mkQ I.mkQ =
            TensorProduct.map (TensorProduct.map I.mkQ I.mkQ) I.mkQ ∘ₗ
              (LieCoalgebra.cobracket (R := R) (C := C)).rTensor C :=
        TensorProduct.ext' fun _ _ ↦ rfl
      exact congr($heq (LieCoalgebra.cobracket x))
    rw [cobracket_mkQ, hr, TensorProduct.cyclicSum_map,
      LieCoalgebra.cyclicSum_rTensor_cobracket, map_zero]

end Coalgebra

end LieCoalgebra.Quotient

end LieCoideal

namespace LieCoalgHom

section FirstIso

variable {R : Type u} {C : Type v} {D : Type w} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [LieCoalgebraStruct R C] [LieCoalgebraStruct R D]

/-- The kernel of any surjective Lie coalgebra homomorphism `f : C →ₗ⁅R⁆ᶜ D` is a Lie coideal. -/
theorem isLieCoideal_ker_of_surjective {f : C →ₗ⁅R⁆ᶜ D} (hf : Function.Surjective f) :
    f.ker.IsLieCoideal := by
  let e : (C ⧸ f.ker) ≃ₗ[R] D := (f : C →ₗ[R] D).quotKerEquivOfSurjective hf
  have he : e.toLinearMap ∘ₗ f.ker.mkQ = (f : C →ₗ[R] D) := by ext; rfl
  refine ⟨fun x hx ↦ (TensorProduct.congr e e).injective ?_⟩
  rw [map_zero]
  change TensorProduct.map e.toLinearMap e.toLinearMap
    (TensorProduct.map f.ker.mkQ f.ker.mkQ (LieCoalgebra.cobracket x)) = 0
  rw [TensorProduct.map_map, he, ← f.map_cobracket, mem_ker.mp hx, map_zero]

/-- First isomorphism theorem for surjective Lie coalgebra homomorphisms: `(C ⧸ f.ker) ≃ₗ⁅R⁆ᶜ D`. -/
noncomputable def quotientKerEquivOfSurjective (f : C →ₗ⁅R⁆ᶜ D) (hf : Function.Surjective f)
    [f.ker.IsLieCoideal] : (C ⧸ f.ker) ≃ₗ⁅R⁆ᶜ D :=
  LieCoalgEquiv.ofBijective (f := LieCoalgebra.Quotient.liftQ f.ker f le_rfl)
    ((f : C →ₗ[R] D).quotKerEquivOfSurjective hf).bijective

@[simp, grind =] theorem quotientKerEquivOfSurjective_mk (f : C →ₗ⁅R⁆ᶜ D)
    (hf : Function.Surjective f) [f.ker.IsLieCoideal] (x : C) :
    quotientKerEquivOfSurjective f hf (Submodule.Quotient.mk x) = f x :=
  LieCoalgebra.Quotient.liftQ_mk f.ker f le_rfl x

theorem quotientKerEquivOfSurjective_mkQ (f : C →ₗ⁅R⁆ᶜ D)
    (hf : Function.Surjective f) [f.ker.IsLieCoideal] (x : C) :
    quotientKerEquivOfSurjective f hf (LieCoalgebra.Quotient.mkQ f.ker x) = f x :=
  LieCoalgebra.Quotient.liftQ_mkQ f.ker f le_rfl x

end FirstIso

end LieCoalgHom

/-! ### 4. Dual Lie algebra on `Module.Dual R C` and contravariant functoriality -/

namespace LieCoalgebra

section DualBracket

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

private def dualPair (f g : Module.Dual R C) : C ⊗[R] C →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map f g
@[simp] private theorem dualPair_tmul (f g : Module.Dual R C) (x y : C) :
    dualPair f g (x ⊗ₜ[R] y) = f x * g y := rfl

private theorem dualPair_comm (f g : Module.Dual R C) (t : C ⊗[R] C) :
    dualPair f g (TensorProduct.comm R C C t) = dualPair g f t := by
  have h : dualPair f g ∘ₗ (TensorProduct.comm R C C).toLinearMap = dualPair g f :=
    TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  exact congr($h t)

private def dualPair3 (f g h : Module.Dual R C) : (C ⊗[R] C) ⊗[R] C →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (dualPair f g) h
@[simp] private theorem dualPair3_tmul (f g h : Module.Dual R C) (x y z : C) :
    dualPair3 f g h ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = f x * g y * h z := rfl

private theorem dualPair3_cyclicPerm (f g h : Module.Dual R C) (t : C ⊗[R] C ⊗[R] C) :
    dualPair3 f g h (TensorProduct.cyclicPerm R C t) = dualPair3 g h f t := by
  have heq : dualPair3 f g h ∘ₗ (TensorProduct.cyclicPerm R C).toLinearMap = dualPair3 g h f :=
    TensorProduct.ext_threefold fun _ _ _ ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.cyclicPerm_tmul,
        dualPair3_tmul]; ring
  exact congr($heq t)

private theorem dualPair3_rTensor (f g h : Module.Dual R C) (δ : C →ₗ[R] C ⊗[R] C)
    (w : C ⊗[R] C) :
    dualPair3 f g h (δ.rTensor C w) = dualPair (dualPair f g ∘ₗ δ) h w := by
  have heq : dualPair3 f g h ∘ₗ δ.rTensor C = dualPair (dualPair f g ∘ₗ δ) h :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact congr($heq w)

variable [LieCoalgebraStruct R C]

variable (R C) in
/-- The convolution cobracket bilinear bracket on `Module.Dual R C`:
`dualBracket R C f g x = (mul' ∘ (f ⊗ g))(cobracket x)`. -/
def dualBracket : Module.Dual R C →ₗ[R] Module.Dual R C →ₗ[R] Module.Dual R C where
  toFun f :=
    { toFun := fun g ↦ LinearMap.mul' R R ∘ₗ TensorProduct.map f g ∘ₗ cobracket
      map_add' := fun _ _ ↦ by ext; simp [TensorProduct.map_add_right]
      map_smul' := fun _ _ ↦ by ext; simp [TensorProduct.map_smul_right] }
  map_add' _ _ := by ext; simp [TensorProduct.map_add_left]
  map_smul' _ _ := by ext; simp [TensorProduct.map_smul_left]

theorem dualBracket_def (f g : Module.Dual R C) :
    dualBracket R C f g = LinearMap.mul' R R ∘ₗ TensorProduct.map f g ∘ₗ cobracket := by rfl
@[simp, grind =] theorem dualBracket_apply (f g : Module.Dual R C) (x : C) :
    dualBracket R C f g x = LinearMap.mul' R R (TensorProduct.map f g (cobracket x)) := by rfl

theorem dualBracket_apply_of_cobracket_eq_tmul (f g : Module.Dual R C) {x a b : C}
    (hx : cobracket (R := R) x = a ⊗ₜ[R] b) :
    dualBracket R C f g x = f a * g b := by rw [dualBracket_apply, hx]; rfl

theorem dualBracket_apply_of_cobracket_eq_tmul_sub_tmul (f g : Module.Dual R C) {x a b : C}
    (hx : cobracket (R := R) x = a ⊗ₜ[R] b - b ⊗ₜ[R] a) :
    dualBracket R C f g x = f a * g b - f b * g a := by
  rw [dualBracket_apply, hx, map_sub, map_sub]; rfl

@[simp] theorem dualBracket_self_of_isAlternating [IsAlternating R C] (f : Module.Dual R C) :
    dualBracket R C f f = 0 := LinearMap.ext (mul_map_self_cobracket_eq_zero f)

end DualBracket

section DualLieLaws

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C] [LieCoalgebra R C]

/-- Unconditional antisymmetry of `dualBracket`: `dualBracket g f = -dualBracket f g`. -/
theorem dualBracket_swap (f g : Module.Dual R C) :
    dualBracket R C g f = -dualBracket R C f g := by
  ext x; change dualPair g f (cobracket x) = -dualPair f g (cobracket x)
  rw [← dualPair_comm f g (cobracket x), comm_cobracket, map_neg]

/-- Over a `2`-torsion-free ring (`[NoZeroSMulDivisors ℕ R]`), `dualBracket f f = 0` for every
`LieCoalgebra R C`. -/
theorem dualBracket_self_of_noZeroSMulDivisors [NoZeroSMulDivisors ℕ R] (f : Module.Dual R C) :
    dualBracket R C f f = 0 := by
  have := isAlternating_of_noZeroSMulDivisors (R := R) (C := C)
  exact dualBracket_self_of_isAlternating f

/-- Unconditional cyclic Jacobi identity for `dualBracket` over any commutative ring `R`:
`[[f, g], h] + [[g, h], f] + [[h, f], g] = 0`. -/
theorem dualBracket_jacobi (f g h : Module.Dual R C) :
    dualBracket R C (dualBracket R C f g) h +
      dualBracket R C (dualBracket R C g h) f +
      dualBracket R C (dualBracket R C h f) g = 0 := by
  ext x
  have hc := congrArg (dualPair3 f g h) (cyclicSum_rTensor_cobracket (R := R) x)
  rw [map_zero, TensorProduct.cyclicSum_apply, map_add, map_add,
    dualPair3_cyclicPerm, dualPair3_cyclicPerm, dualPair3_cyclicPerm,
    dualPair3_rTensor, dualPair3_rTensor, dualPair3_rTensor] at hc
  exact hc

/-- Unconditional Leibniz form of the Jacobi identity for `dualBracket` over any commutative ring:
`[f, [g, h]] = [[f, g], h] + [g, [f, h]]`. -/
theorem dualBracket_leibniz (f g h : Module.Dual R C) :
    dualBracket R C f (dualBracket R C g h) =
      dualBracket R C (dualBracket R C f g) h +
        dualBracket R C g (dualBracket R C f h) := by
  have hj := dualBracket_jacobi f g h
  have h1 : dualBracket R C (dualBracket R C g h) f = -dualBracket R C f (dualBracket R C g h) :=
    dualBracket_swap f (dualBracket R C g h)
  have h2 : dualBracket R C (dualBracket R C h f) g = dualBracket R C g (dualBracket R C f h) := by
    rw [dualBracket_swap g _, dualBracket_swap f h, map_neg, neg_neg]
  rw [h1, h2] at hj
  exact eq_of_sub_eq_zero (by
    calc
      dualBracket R C f (dualBracket R C g h) -
          (dualBracket R C (dualBracket R C f g) h + dualBracket R C g (dualBracket R C f h))
        = -(dualBracket R C (dualBracket R C f g) h +
            -dualBracket R C f (dualBracket R C g h) +
            dualBracket R C g (dualBracket R C f h)) := by abel
      _ = 0 := by rw [hj, neg_zero])

end DualLieLaws

end LieCoalgebra

/-- Canonical `LieRing` structure on `Module.Dual R C` for any alternating Lie coalgebra `C` over
an arbitrary commutative ring `R` (characteristic-free). -/
instance Module.Dual.instLieRingOfLieCoalgebra {R : Type u} {C : Type v} [CommRing R]
    [AddCommGroup C] [Module R C] [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C] :
    LieRing (Module.Dual R C) where
  bracket f g := LieCoalgebra.dualBracket R C f g
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self := LieCoalgebra.dualBracket_self_of_isAlternating
  leibniz_lie := LieCoalgebra.dualBracket_leibniz

/-- Canonical `LieAlgebra R` structure on `Module.Dual R C` for any alternating Lie coalgebra `C`
over an arbitrary commutative ring `R` (characteristic-free). -/
instance Module.Dual.instLieAlgebraOfLieCoalgebra {R : Type u} {C : Type v} [CommRing R]
    [AddCommGroup C] [Module R C] [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C] :
    LieAlgebra R (Module.Dual R C) where
  lie_smul r f g := map_smul (LieCoalgebra.dualBracket R C f) r g

@[simp, grind =] theorem Module.Dual.lie_def {R : Type u} {C : Type v} [CommRing R]
    [AddCommGroup C] [Module R C] [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C]
    (f g : Module.Dual R C) : ⁅f, g⁆ = LieCoalgebra.dualBracket R C f g := by rfl

theorem Module.Dual.lie_cobracket_apply {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C]
    [Module R C] [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C]
    (f g : Module.Dual R C) (x : C) :
    ⁅f, g⁆ x = LinearMap.mul' R R (TensorProduct.map f g (LieCoalgebra.cobracket x)) := by rfl

namespace LieCoalgebra

/-- Type wrapper `LieCoalgebra.Dual R C` around `Module.Dual R C` carrying the dual Lie algebra
structure for any `LieCoalgebra R C` over a `2`-torsion-free base ring `[NoZeroSMulDivisors ℕ R]`
without requiring `[IsAlternating R C]`. -/
@[ext] structure Dual (R : Type u) (C : Type v) [CommSemiring R] [AddCommMonoid C] [Module R C]
    where
  /-- Underlying `R`-linear functional `C →ₗ[R] R`. -/
  ofDual : Module.Dual R C

namespace Dual

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

instance instFunLike : FunLike (Dual R C) C R where
  coe f := f.ofDual
  coe_injective _ _ h := Dual.ext (DFunLike.coe_injective h)

instance instLinearMapClass : LinearMapClass (Dual R C) R C R where
  map_add f := f.ofDual.map_add
  map_smulₛₗ f := f.ofDual.map_smul

instance : Zero (Dual R C) := ⟨⟨0⟩⟩
instance : Add (Dual R C) := ⟨fun f g ↦ ⟨f.ofDual + g.ofDual⟩⟩
instance : Neg (Dual R C) := ⟨fun f ↦ ⟨-f.ofDual⟩⟩
instance : Sub (Dual R C) := ⟨fun f g ↦ ⟨f.ofDual - g.ofDual⟩⟩
instance : SMul ℕ (Dual R C) := ⟨fun n f ↦ ⟨n • f.ofDual⟩⟩
instance : SMul ℤ (Dual R C) := ⟨fun z f ↦ ⟨z • f.ofDual⟩⟩
instance : SMul R (Dual R C) := ⟨fun r f ↦ ⟨r • f.ofDual⟩⟩
instance : Inhabited (Dual R C) := ⟨0⟩

instance instAddCommGroup : AddCommGroup (Dual R C) :=
  Function.Injective.addCommGroup ofDual (fun _ _ ↦ Dual.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModule : Module R (Dual R C) :=
  Function.Injective.module R ⟨⟨ofDual, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ Dual.ext) fun _ _ ↦ rfl

@[simp, grind =] theorem coe_mk (f : Module.Dual R C) : ⇑(⟨f⟩ : Dual R C) = f := by rfl
@[simp, grind =] theorem ofDual_zero : (0 : Dual R C).ofDual = 0 := by rfl
@[simp, grind =] theorem ofDual_add (f g : Dual R C) : (f + g).ofDual = f.ofDual + g.ofDual := by
  rfl
@[simp, grind =] theorem ofDual_neg (f : Dual R C) : (-f).ofDual = -f.ofDual := by rfl
@[simp, grind =] theorem ofDual_sub (f g : Dual R C) : (f - g).ofDual = f.ofDual - g.ofDual := by
  rfl
@[simp, grind =] theorem ofDual_smul (r : R) (f : Dual R C) : (r • f).ofDual = r • f.ofDual := by
  rfl

variable (R C) in
/-- Canonical `R`-linear equivalence `LieCoalgebra.Dual R C ≃ₗ[R] Module.Dual R C`. -/
def toModuleDual : Dual R C ≃ₗ[R] Module.Dual R C :=
  { toFun := ofDual, invFun := fun f ↦ ⟨f⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem toModuleDual_apply (f : Dual R C) : toModuleDual R C f = f.ofDual := by rfl
@[simp, grind =] theorem toModuleDual_symm_apply (f : Module.Dual R C) :
    (toModuleDual R C).symm f = ⟨f⟩ := by rfl

instance instBracket [LieCoalgebraStruct R C] : Bracket (Dual R C) (Dual R C) :=
  ⟨fun f g ↦ ⟨dualBracket R C f.ofDual g.ofDual⟩⟩
@[simp, grind =] theorem ofDual_lie [LieCoalgebraStruct R C] (f g : Dual R C) :
    ⁅f, g⁆.ofDual = dualBracket R C f.ofDual g.ofDual := by rfl
@[simp, grind =] theorem lie_apply [LieCoalgebraStruct R C] (f g : Dual R C) (x : C) :
    ⁅f, g⁆ x = LinearMap.mul' R R (TensorProduct.map f.ofDual g.ofDual (cobracket x)) := by rfl

/-- Over any `2`-torsion-free commutative ring (`[NoZeroSMulDivisors ℕ R]`), `LieCoalgebra.Dual R C`
is a `LieRing` for every `LieCoalgebra R C`. -/
instance instLieRing [NoZeroSMulDivisors ℕ R] [LieCoalgebra R C] : LieRing (Dual R C) where
  add_lie _ _ _ := Dual.ext (by simp)
  lie_add _ _ _ := Dual.ext (by simp)
  lie_self f := Dual.ext (dualBracket_self_of_noZeroSMulDivisors f.ofDual)
  leibniz_lie f g h := Dual.ext (dualBracket_leibniz f.ofDual g.ofDual h.ofDual)

/-- Over any `2`-torsion-free commutative ring (`[NoZeroSMulDivisors ℕ R]`), `LieCoalgebra.Dual R C`
is an `R`-Lie algebra for every `LieCoalgebra R C`. -/
instance instLieAlgebra [NoZeroSMulDivisors ℕ R] [LieCoalgebra R C] : LieAlgebra R (Dual R C) where
  lie_smul r f g := Dual.ext (map_smul (dualBracket R C f.ofDual) r g.ofDual)

/-- When `C` is both alternating and over `[NoZeroSMulDivisors ℕ R]`, `toModuleDual` is an `R`-Lie
algebra isomorphism `LieCoalgebra.Dual R C ≃ₗ⁅R⁆ Module.Dual R C`. -/
def toModuleDualLieEquiv [NoZeroSMulDivisors ℕ R] [LieCoalgebra R C] [IsAlternating R C] :
    Dual R C ≃ₗ⁅R⁆ Module.Dual R C := { toModuleDual R C with map_lie' := rfl }
@[simp, grind =] theorem toModuleDualLieEquiv_apply [NoZeroSMulDivisors ℕ R] [LieCoalgebra R C]
    [IsAlternating R C] (f : Dual R C) : toModuleDualLieEquiv f = f.ofDual := by rfl

end Dual

section DualAbelian

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

theorem dualIsLieAbelian_iff [LieCoalgebra R C] [IsAlternating R C] :
    IsLieAbelian (Module.Dual R C) ↔ dualBracket R C = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_,
    fun h ↦ ⟨fun f g ↦ by simp [Module.Dual.lie_def, h]⟩⟩
  simpa [Module.Dual.lie_def] using trivial_lie_zero (Module.Dual R C) (Module.Dual R C) f g

instance instIsLieAbelianDualOfIsAbelian [LieCoalgebra R C] [IsAbelian R C] :
    IsLieAbelian (Module.Dual R C) := ⟨fun _ _ ↦ by ext; simp⟩

end DualAbelian

end LieCoalgebra

namespace LieCoalgHom

variable {R : Type u} {C : Type v} {D : Type w} {E : Type w₁} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]

/-- Every Lie coalgebra homomorphism `φ : C →ₗ⁅R⁆ᶜ D` intertwines `LieCoalgebra.dualBracket`
under contravariant precomposition `f ↦ f ∘ₗ φ`. -/
theorem dualBracket_comp [LieCoalgebraStruct R C] [LieCoalgebraStruct R D]
    (φ : C →ₗ⁅R⁆ᶜ D) (f g : Module.Dual R D) :
    LieCoalgebra.dualBracket R C (f ∘ₗ (φ : C →ₗ[R] D)) (g ∘ₗ (φ : C →ₗ[R] D)) =
      (LieCoalgebra.dualBracket R D f g) ∘ₗ (φ : C →ₗ[R] D) := by
  ext x
  rw [LinearMap.comp_apply, LieCoalgebra.dualBracket_apply, LieCoalgebra.dualBracket_apply,
    coe_toLinearMap, φ.map_cobracket, TensorProduct.map_map]

/-- Contravariant dual Lie algebra homomorphism `Module.Dual R D →ₗ⁅R⁆ Module.Dual R C` induced by
a Lie coalgebra homomorphism `φ : C →ₗ⁅R⁆ᶜ D` between alternating Lie coalgebras. -/
def dualMap [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C]
    [LieCoalgebra R D] [LieCoalgebra.IsAlternating R D] (φ : C →ₗ⁅R⁆ᶜ D) :
    Module.Dual R D →ₗ⁅R⁆ Module.Dual R C :=
  { LinearMap.lcomp R R (φ : C →ₗ[R] D) with map_lie' := fun {f g} ↦ (φ.dualBracket_comp f g).symm }

theorem dualMap_def [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C]
    [LieCoalgebra R D] [LieCoalgebra.IsAlternating R D] (φ : C →ₗ⁅R⁆ᶜ D) (f : Module.Dual R D) :
    φ.dualMap f = f ∘ₗ (φ : C →ₗ[R] D) := by rfl
@[simp, grind =] theorem dualMap_apply [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C]
    [LieCoalgebra R D] [LieCoalgebra.IsAlternating R D]
    (φ : C →ₗ⁅R⁆ᶜ D) (f : Module.Dual R D) (x : C) : φ.dualMap f x = f (φ x) := by rfl
@[simp] theorem dualMap_id [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C] :
    (LieCoalgHom.id R C).dualMap = LieHom.id := by ext; rfl
theorem dualMap_comp [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C]
    [LieCoalgebra R D] [LieCoalgebra.IsAlternating R D]
    [LieCoalgebra R E] [LieCoalgebra.IsAlternating R E]
    (ψ : D →ₗ⁅R⁆ᶜ E) (φ : C →ₗ⁅R⁆ᶜ D) :
    (ψ.comp φ).dualMap = φ.dualMap.comp ψ.dualMap := by ext; rfl

/-- Contravariant dual Lie algebra homomorphism on `LieCoalgebra.Dual` over any `2`-torsion-free
ring `[NoZeroSMulDivisors ℕ R]`. -/
def dualWrapperMap [NoZeroSMulDivisors ℕ R] [LieCoalgebra R C] [LieCoalgebra R D]
    (φ : C →ₗ⁅R⁆ᶜ D) : LieCoalgebra.Dual R D →ₗ⁅R⁆ LieCoalgebra.Dual R C where
  toFun f := ⟨f.ofDual ∘ₗ (φ : C →ₗ[R] D)⟩
  map_add' _ _ := LieCoalgebra.Dual.ext rfl
  map_smul' _ _ := LieCoalgebra.Dual.ext rfl
  map_lie' {f g} := LieCoalgebra.Dual.ext (φ.dualBracket_comp f.ofDual g.ofDual).symm

@[simp, grind =] theorem dualWrapperMap_apply [NoZeroSMulDivisors ℕ R] [LieCoalgebra R C]
    [LieCoalgebra R D] (φ : C →ₗ⁅R⁆ᶜ D) (f : LieCoalgebra.Dual R D) (x : C) :
    φ.dualWrapperMap f x = f (φ x) := by rfl

end LieCoalgHom

namespace LieCoalgEquiv

variable {R : Type u} {C : Type v} {D : Type w} [CommRing R]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- A Lie coalgebra isomorphism `e : C ≃ₗ⁅R⁆ᶜ D` between alternating Lie coalgebras induces an
`R`-Lie algebra isomorphism `Module.Dual R C ≃ₗ⁅R⁆ Module.Dual R D` via `f ↦ f ∘ₗ e.symm`. -/
def dualCongr [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C]
    [LieCoalgebra R D] [LieCoalgebra.IsAlternating R D] (e : C ≃ₗ⁅R⁆ᶜ D) :
    Module.Dual R C ≃ₗ⁅R⁆ Module.Dual R D where
  __ := (e.symm : D →ₗ⁅R⁆ᶜ C).dualMap
  invFun := (e : C →ₗ⁅R⁆ᶜ D).dualMap
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp

@[simp, grind =] theorem dualCongr_apply [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C]
    [LieCoalgebra R D] [LieCoalgebra.IsAlternating R D]
    (e : C ≃ₗ⁅R⁆ᶜ D) (f : Module.Dual R C) (y : D) : e.dualCongr f y = f (e.symm y) := by rfl
@[simp, grind =] theorem dualCongr_symm_apply [LieCoalgebra R C] [LieCoalgebra.IsAlternating R C]
    [LieCoalgebra R D] [LieCoalgebra.IsAlternating R D]
    (e : C ≃ₗ⁅R⁆ᶜ D) (g : Module.Dual R D) (x : C) : e.dualCongr.symm g x = g (e x) := by rfl

end LieCoalgEquiv

/-! ### 5. Canonical constructions and concrete `[Nontrivial R]` witnesses -/

/-- Trivial (abelian) `LieCoalgebra` structure `cobracket = 0` on any `R`-module `M`. -/
@[expose, instance_reducible]
def LieCoalgebra.ofZero (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    LieCoalgebra R M := { cobracket := 0, coskew := fun _ ↦ by simp, cojacobi := fun _ ↦ by simp }

namespace MulOpposite

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C]

noncomputable instance instLieCoalgebraStruct [LieCoalgebraStruct R C] :
    LieCoalgebraStruct R Cᵐᵒᵖ where
  cobracket :=
    -(TensorProduct.map (opLinearEquiv R (M := C)).toLinearMap
        (opLinearEquiv R (M := C)).toLinearMap ∘ₗ
      LieCoalgebra.cobracket ∘ₗ (opLinearEquiv R (M := C)).symm.toLinearMap)

@[simp, grind =] theorem cobracket_op [LieCoalgebraStruct R C] (x : C) :
    LieCoalgebra.cobracket (R := R) (op x) =
      -TensorProduct.map (opLinearEquiv R (M := C)).toLinearMap
        (opLinearEquiv R (M := C)).toLinearMap (LieCoalgebra.cobracket x) := by rfl

instance instIsAlternatingLieCoalgebra [LieCoalgebraStruct R C] [LieCoalgebra.IsAlternating R C] :
    LieCoalgebra.IsAlternating R Cᵐᵒᵖ where
  mul_map_self_cobracket f x := by
    induction x using MulOpposite.rec' with | h x =>
    rw [cobracket_op, map_neg, map_neg, TensorProduct.map_map,
      LieCoalgebra.mul_map_self_cobracket_eq_zero, neg_zero]

/-- Canonical opposite `LieCoalgebra` instance on `Cᵐᵒᵖ` with cobracket `-δ = comm ∘ δ`. -/
noncomputable instance instLieCoalgebra [LieCoalgebra R C] : LieCoalgebra R Cᵐᵒᵖ where
  coskew x := by
    induction x using MulOpposite.rec' with | h x =>
    have hcomm :
        (TensorProduct.comm R Cᵐᵒᵖ Cᵐᵒᵖ).toLinearMap ∘ₗ
          TensorProduct.map (opLinearEquiv R (M := C)).toLinearMap
            (opLinearEquiv R (M := C)).toLinearMap =
        TensorProduct.map (opLinearEquiv R (M := C)).toLinearMap
          (opLinearEquiv R (M := C)).toLinearMap ∘ₗ
          (TensorProduct.comm R C C).toLinearMap := TensorProduct.ext' fun _ _ ↦ rfl
    rw [cobracket_op, map_neg, neg_neg]
    exact (congrArg Neg.neg (congr($hcomm (LieCoalgebra.cobracket x)))).trans (by simp)
  cojacobi x := by
    induction x using MulOpposite.rec' with | h x =>
    let ι : C →ₗ[R] Cᵐᵒᵖ := (opLinearEquiv R).toLinearMap
    have hr :
        (LieCoalgebra.cobracket (R := R) (C := Cᵐᵒᵖ)).rTensor Cᵐᵒᵖ
          (LieCoalgebra.cobracket (op x)) =
        TensorProduct.map (TensorProduct.map ι ι) ι
          ((LieCoalgebra.cobracket (R := R) (C := C)).rTensor C (LieCoalgebra.cobracket x)) := by
      have heq :
          (LieCoalgebra.cobracket (R := R) (C := Cᵐᵒᵖ)).rTensor Cᵐᵒᵖ ∘ₗ TensorProduct.map ι ι =
            -(TensorProduct.map (TensorProduct.map ι ι) ι ∘ₗ
              (LieCoalgebra.cobracket (R := R) (C := C)).rTensor C) :=
        TensorProduct.ext' fun _ _ ↦ by simp [ι, cobracket_op, TensorProduct.neg_tmul]
      have happ := congrArg Neg.neg (congr($heq (LieCoalgebra.cobracket x)))
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, neg_neg] at happ
      rw [cobracket_op, map_neg]; exact happ
    rw [hr, TensorProduct.cyclicSum_map, LieCoalgebra.cyclicSum_rTensor_cobracket, map_zero]

variable (R C) in
/-- Negation `x ↦ op (-x)` is a canonical Lie coalgebra isomorphism `C ≃ₗ⁅R⁆ᶜ Cᵐᵒᵖ`. -/
noncomputable def negLieCoalgEquiv [LieCoalgebraStruct R C] : C ≃ₗ⁅R⁆ᶜ Cᵐᵒᵖ :=
  LieCoalgEquiv.ofLinearEquiv (LinearEquiv.neg R ≪≫ₗ opLinearEquiv R) fun x ↦ by
    let ι : C →ₗ[R] Cᵐᵒᵖ := (opLinearEquiv R).toLinearMap
    have hmap : TensorProduct.map (-ι) (-ι) = TensorProduct.map ι ι :=
      TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    change LieCoalgebra.cobracket (op (-x)) = TensorProduct.map (-ι) (-ι) (LieCoalgebra.cobracket x)
    rw [cobracket_op, map_neg, map_neg, neg_neg, hmap]

@[simp, grind =] theorem negLieCoalgEquiv_apply [LieCoalgebraStruct R C] (x : C) :
    negLieCoalgEquiv R C x = op (-x) := by rfl

end MulOpposite

/-- Universal basis constructor for a Lie coalgebra on the free `R`-module `X →₀ R` (such as
Turaev's cobracket on free homotopy classes of curves): any family `d : X → (X →₀ R) ⊗[R] (X →₀ R)`
whose values on basis elements are coskew and satisfy the co-Jacobi identity extends uniquely by
`R`-linearity to a `LieCoalgebra R (X →₀ R)`. -/
@[expose, instance_reducible]
noncomputable def Finsupp.lieCoalgebraOfBasis {R : Type u} {X : Type v} [CommRing R]
    (d : X → (X →₀ R) ⊗[R] (X →₀ R))
    (hd_skew : ∀ x : X, TensorProduct.comm R (X →₀ R) (X →₀ R) (d x) = -d x)
    (hd_jacobi : ∀ x : X,
      TensorProduct.cyclicSum R (X →₀ R) ((Finsupp.linearCombination R d).rTensor (X →₀ R) (d x)) =
        0) :
    LieCoalgebra R (X →₀ R) where
  cobracket := Finsupp.linearCombination R d
  coskew := by
    have h : (TensorProduct.comm R (X →₀ R) (X →₀ R)).toLinearMap ∘ₗ Finsupp.linearCombination R d =
        -Finsupp.linearCombination R d :=
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| by simp [hd_skew x]
    exact fun f ↦ congr($h f)
  cojacobi := by
    have h : TensorProduct.cyclicSum R (X →₀ R) ∘ₗ
        (Finsupp.linearCombination R d).rTensor (X →₀ R) ∘ₗ Finsupp.linearCombination R d = 0 :=
      Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| by simp [hd_jacobi x]
    exact fun f ↦ congr($h f)

theorem Finsupp.cobracket_lieCoalgebraOfBasis_single {R : Type u} {X : Type v} [CommRing R]
    (d : X → (X →₀ R) ⊗[R] (X →₀ R)) (hd_skew) (hd_jacobi) (x : X) (r : R) :
    @LieCoalgebraStruct.cobracket R (X →₀ R) _ _ _
      (Finsupp.lieCoalgebraOfBasis d hd_skew hd_jacobi).toLieCoalgebraStruct
      (Finsupp.single x r) = r • d x :=
  Finsupp.linearCombination_single (R := R) (v := d) r x

namespace LieCoalgebra

/-- The `2`-dimensional non-abelian Lie coalgebra `AffineLineDual R` on `R × R` over any
commutative ring `R`, with basis `e₀ = (1, 0)` and `e₁ = (0, 1)` and cobracket
`δ(a, b) = b • (e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀)`, dual to `TauCeti.LieAlgebra.AffineLine R`. -/
@[expose, reducible] def AffineLineDual (R : Type u) : Type u := R × R

namespace AffineLineDual

variable {R : Type u}

@[ext] theorem ext {x y : AffineLineDual R} (h₁ : x.1 = y.1) (h₂ : x.2 = y.2) : x = y :=
  Prod.ext h₁ h₂

variable [CommRing R]

instance instAddCommGroup : AddCommGroup (AffineLineDual R) :=
  inferInstanceAs (AddCommGroup (R × R))
instance instModule : Module R (AffineLineDual R) :=
  inferInstanceAs (Module R (R × R))
instance instNontrivial [Nontrivial R] : Nontrivial (AffineLineDual R) :=
  inferInstanceAs (Nontrivial (R × R))

variable (R) in
/-- First basis vector `e₀ = (1, 0)` of `AffineLineDual R`. -/
def e₀ : AffineLineDual R := (1, 0)
variable (R) in
/-- Second basis vector `e₁ = (0, 1)` of `AffineLineDual R`. -/
def e₁ : AffineLineDual R := (0, 1)

@[simp, grind =] theorem fst_e₀ : (e₀ R).1 = 1 := by rfl
@[simp, grind =] theorem snd_e₀ : (e₀ R).2 = 0 := by rfl
@[simp, grind =] theorem fst_e₁ : (e₁ R).1 = 0 := by rfl
@[simp, grind =] theorem snd_e₁ : (e₁ R).2 = 1 := by rfl

instance instLieCoalgebraStruct : LieCoalgebraStruct R (AffineLineDual R) where
  cobracket :=
    LinearMap.toSpanSingleton R _ (e₀ R ⊗ₜ[R] e₁ R - e₁ R ⊗ₜ[R] e₀ R) ∘ₗ LinearMap.snd R R R

@[simp, grind =] theorem cobracket_apply (x : AffineLineDual R) :
    cobracket (R := R) x = x.2 • (e₀ R ⊗ₜ[R] e₁ R - e₁ R ⊗ₜ[R] e₀ R) := by rfl
private lemma cobracket_e₀ : cobracket (R := R) (e₀ R) = 0 := by simp
private lemma cobracket_e₁ :
    cobracket (R := R) (e₁ R) = e₀ R ⊗ₜ[R] e₁ R - e₁ R ⊗ₜ[R] e₀ R := by simp

instance instLieCoalgebra : LieCoalgebra R (AffineLineDual R) where
  coskew x := by
    rw [cobracket_apply, map_smul, map_sub, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
      smul_sub, smul_sub]; abel
  cojacobi x := by
    rw [cobracket_apply, map_smul, map_smul]
    refine smul_eq_zero_of_right x.2 ?_
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, cobracket_e₀, cobracket_e₁,
      TensorProduct.zero_tmul, zero_sub, TensorProduct.sub_tmul, map_neg, neg_eq_zero, map_sub,
      TensorProduct.cyclicSum_apply, TensorProduct.cyclicSum_apply]
    simp only [TensorProduct.cyclicPerm_tmul]; abel

instance instIsAlternating : IsAlternating R (AffineLineDual R) where
  mul_map_self_cobracket f x := by
    rw [cobracket_apply, map_smul, map_smul, mul_map_self_tmul_sub_tmul, smul_zero]

/-- Over any nontrivial commutative ring `R`, `AffineLineDual R` has non-zero cobracket. -/
theorem cobracket_ne_zero [Nontrivial R] :
    cobracket (R := R) (C := AffineLineDual R) ≠ 0 := by
  intro h0
  have h1 : dualBracket R (AffineLineDual R) (LinearMap.fst R R R) (LinearMap.snd R R R)
      (e₁ R) = 0 := by rw [dualBracket_apply, h0, LinearMap.zero_apply, map_zero, map_zero]
  rw [dualBracket_apply_of_cobracket_eq_tmul_sub_tmul _ _ cobracket_e₁] at h1; simp at h1

theorem not_isAbelian [Nontrivial R] : ¬ IsAbelian R (AffineLineDual R) :=
  fun h ↦ cobracket_ne_zero (isAbelian_iff.mp h)

variable (R) in
/-- Canonical `R`-Lie algebra isomorphism identifying `Module.Dual R (AffineLineDual R)` with
`TauCeti.LieAlgebra.AffineLine R` via `f ↦ (f e₀, f e₁)`. -/
def dualLieEquiv :
    Module.Dual R (AffineLineDual R) ≃ₗ⁅R⁆ TauCeti.LieAlgebra.AffineLine R where
  toFun f := (f (e₀ R), f (e₁ R))
  invFun p := p.1 • LinearMap.fst R R R + p.2 • LinearMap.snd R R R
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {f g} := by
    ext
    · change dualBracket R (AffineLineDual R) f g (e₀ R) = 0
      rw [dualBracket_apply, cobracket_e₀, map_zero, map_zero]
    · change dualBracket R (AffineLineDual R) f g (e₁ R) =
        f (e₀ R) * g (e₁ R) - f (e₁ R) * g (e₀ R)
      exact dualBracket_apply_of_cobracket_eq_tmul_sub_tmul f g cobracket_e₁
  left_inv f := by ext <;> simp [e₀, e₁]
  right_inv p := by ext <;> simp

@[simp, grind =] theorem dualLieEquiv_apply (f : Module.Dual R (AffineLineDual R)) :
    dualLieEquiv R f = (f (e₀ R), f (e₁ R)) := by rfl
@[simp, grind =] theorem dualLieEquiv_symm_apply (p : TauCeti.LieAlgebra.AffineLine R)
    (x : AffineLineDual R) :
    (dualLieEquiv R).symm p x = p.1 * x.1 + p.2 * x.2 := by rfl

variable (R) in
/-- Proper submodule `ker (LinearMap.snd) = R ∙ e₀` of `AffineLineDual R`. -/
def fstSubmodule : Submodule R (AffineLineDual R) := LinearMap.ker (LinearMap.snd R R R)

instance instIsLieCoidealFstSubmodule : (fstSubmodule R).IsLieCoideal where
  map_mkQ_cobracket_eq_zero x hx := by
    have h0 : x.2 = 0 := hx; rw [cobracket_apply, h0, zero_smul, map_zero]

end AffineLineDual

section NegativeWitnesses

variable {R : Type u} [CommRing R]

variable (R) in
/-- Diagonal linear map `(Fin 2 → R) →ₗ[R] (Fin 2 → R) ⊗[R] (Fin 2 → R)` sending `x` to
`x 0 • (e₀ ⊗ₜ e₀)`. -/
def diagCobracketMap : (Fin 2 → R) →ₗ[R] (Fin 2 → R) ⊗[R] (Fin 2 → R) :=
  LinearMap.toSpanSingleton R _ ((Pi.single (0 : Fin 2) (1 : R)) ⊗ₜ[R] Pi.single 0 1) ∘ₗ
    LinearMap.proj (0 : Fin 2)

/-- Over any ring where `(2 : R) ≠ 0`, `diagCobracketMap R` violates coskewness. -/
theorem not_coskew_diagMap (h2 : (2 : R) ≠ 0) :
    ¬ ∀ x : Fin 2 → R,
      TensorProduct.comm R (Fin 2 → R) (Fin 2 → R) (diagCobracketMap R x) =
        -diagCobracketMap R x := by
  intro h
  let v₀ : Fin 2 → R := Pi.single 0 1
  have hv := h v₀
  have hd : diagCobracketMap R v₀ = v₀ ⊗ₜ[R] v₀ := by simp [diagCobracketMap, v₀]
  rw [hd, TensorProduct.comm_tmul] at hv
  let p₀ : Module.Dual R (Fin 2 → R) := LinearMap.proj 0
  have hp := congrArg (fun t ↦ LinearMap.mul' R R (TensorProduct.map p₀ p₀ t)) hv
  simp only [map_neg, TensorProduct.map_tmul, LinearMap.mul'_apply, p₀, v₀,
    LinearMap.proj_apply, Pi.single_eq_same, mul_one] at hp
  exact h2 (one_add_one_eq_two.symm.trans (add_eq_zero_iff_eq_neg.mpr hp))

variable (R) in
/-- Coskew cobracket on `Fin 3 → R` with `e₀ ↦ e₁ ⊗ e₂ - e₂ ⊗ e₁`, `e₁ ↦ e₀ ⊗ e₁ - e₁ ⊗ e₀`,
and `e₂ ↦ 0`, which is coskew over every `CommRing R` yet fails co-Jacobi when `[Nontrivial R]`. -/
def nonCoJacobiMap : (Fin 3 → R) →ₗ[R] (Fin 3 → R) ⊗[R] (Fin 3 → R) :=
  let e : Fin 3 → (Fin 3 → R) := fun i ↦ Pi.single i 1
  LinearMap.toSpanSingleton R _ (e 1 ⊗ₜ[R] e 2 - e 2 ⊗ₜ[R] e 1) ∘ₗ LinearMap.proj 0 +
    LinearMap.toSpanSingleton R _ (e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0) ∘ₗ LinearMap.proj 1

/-- `nonCoJacobiMap R` satisfies coskewness over every commutative ring `R`. -/
theorem coskew_nonCoJacobiMap (x : Fin 3 → R) :
    TensorProduct.comm R (Fin 3 → R) (Fin 3 → R) (nonCoJacobiMap R x) =
      -nonCoJacobiMap R x := by
  simp only [nonCoJacobiMap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.toSpanSingleton_apply, map_add, map_smul, map_sub, TensorProduct.comm_tmul, smul_sub]
  abel

/-- Over any `[Nontrivial R]`, `nonCoJacobiMap R` violates the co-Jacobi identity at `e₀`. -/
theorem not_cojacobi_nonCoJacobiMap [Nontrivial R] :
    ¬ ∀ x : Fin 3 → R,
      TensorProduct.cyclicSum R (Fin 3 → R) ((nonCoJacobiMap R).rTensor (Fin 3 → R)
        (nonCoJacobiMap R x)) = 0 := by
  intro h
  let e : Fin 3 → (Fin 3 → R) := fun i ↦ Pi.single i 1
  have he0 : nonCoJacobiMap R (e 0) = e 1 ⊗ₜ[R] e 2 - e 2 ⊗ₜ[R] e 1 := by simp [nonCoJacobiMap, e]
  have he1 : nonCoJacobiMap R (e 1) = e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0 := by simp [nonCoJacobiMap, e]
  have he2 : nonCoJacobiMap R (e 2) = 0 := by simp [nonCoJacobiMap, e]
  have hj := h (e 0)
  rw [he0, map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, he1, he2,
    TensorProduct.zero_tmul, sub_zero, TensorProduct.sub_tmul, map_sub,
    TensorProduct.cyclicSum_apply, TensorProduct.cyclicSum_apply] at hj
  simp only [TensorProduct.cyclicPerm_tmul] at hj
  let p : Fin 3 → Module.Dual R (Fin 3 → R) := fun i ↦ LinearMap.proj i
  let pair2 : (Fin 3 → R) ⊗[R] (Fin 3 → R) →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ TensorProduct.map (p 0) (p 1)
  let pair3 : ((Fin 3 → R) ⊗[R] (Fin 3 → R)) ⊗[R] (Fin 3 → R) →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ TensorProduct.map pair2 (p 2)
  have hp := congrArg pair3 hj
  simp [pair3, pair2, p, e] at hp

variable (R) in
/-- Heisenberg Lie coalgebra on `Fin 3 → R` with `δ(e₀) = 0`, `δ(e₁) = 0`, and
`δ(e₂) = e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀`, dual to the `3`-dimensional Heisenberg Lie algebra. -/
@[expose, instance_reducible]
def heisenbergLieCoalgebra : LieCoalgebra R (Fin 3 → R) where
  cobracket :=
    let e : Fin 3 → (Fin 3 → R) := fun i ↦ Pi.single i 1
    LinearMap.toSpanSingleton R _ (e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0) ∘ₗ LinearMap.proj 2
  coskew _ := by
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply,
      map_smul, map_sub, TensorProduct.comm_tmul, smul_sub]; abel
  cojacobi x := by
    let e : Fin 3 → (Fin 3 → R) := fun i ↦ Pi.single i 1
    let δ : (Fin 3 → R) →ₗ[R] (Fin 3 → R) ⊗[R] (Fin 3 → R) :=
      LinearMap.toSpanSingleton R _ (e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0) ∘ₗ LinearMap.proj 2
    have he0 : δ (e 0) = 0 := by simp [δ, e]
    have he1 : δ (e 1) = 0 := by simp [δ, e]
    change TensorProduct.cyclicSum R (Fin 3 → R) (δ.rTensor (Fin 3 → R) (δ x)) = 0
    have hdx : δ x = x 2 • (e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0) := rfl
    rw [hdx, map_smul, map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      he0, he1, TensorProduct.zero_tmul, TensorProduct.zero_tmul, sub_zero, smul_zero, map_zero]

/-- In the Heisenberg Lie coalgebra `heisenbergLieCoalgebra R` over `[Nontrivial R]`, the line
`R ∙ e₂` is *not* a Lie coideal (`δ(e₂) = e₀ ⊗ e₁ - e₁ ⊗ e₀ ∉ I ⊗ C + C ⊗ I`). -/
theorem not_isLieCoideal_span_e2_heisenberg [Nontrivial R] :
    ¬ @Submodule.IsLieCoideal R (Fin 3 → R) _ _ _
        (heisenbergLieCoalgebra R).toLieCoalgebraStruct
        (R ∙ (Pi.single (2 : Fin 3) (1 : R) : Fin 3 → R)) := by
  let _ : LieCoalgebra R (Fin 3 → R) := heisenbergLieCoalgebra R
  intro hI
  let e : Fin 3 → (Fin 3 → R) := fun i ↦ Pi.single i 1
  let I : Submodule R (Fin 3 → R) := R ∙ e 2
  have hzero := hI.map_mkQ_cobracket_eq_zero (Submodule.mem_span_singleton_self _)
  let f₀ : Module.Dual R (Fin 3 → R) := LinearMap.proj 0
  let f₁ : Module.Dual R (Fin 3 → R) := LinearMap.proj 1
  have hf₀ : I ≤ LinearMap.ker f₀ := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; simp [f₀, e]
  have hf₁ : I ≤ LinearMap.ker f₁ := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; simp [f₁, e]
  have hp := congrArg
    (fun t ↦ LinearMap.mul' R R (TensorProduct.map (I.liftQ f₀ hf₀) (I.liftQ f₁ hf₁) t)) hzero
  rw [TensorProduct.map_map, I.liftQ_mkQ f₀ hf₀, I.liftQ_mkQ f₁ hf₁] at hp
  change LinearMap.mul' R R (TensorProduct.map f₀ f₁ (cobracket (R := R) (e 2))) = 0 at hp
  have hc : cobracket (R := R) (e 2) = e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0 := by
    change (e 2 2) • (e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0) = e 0 ⊗ₜ[R] e 1 - e 1 ⊗ₜ[R] e 0; simp [e]
  rw [hc] at hp; simp [f₀, f₁, e] at hp

end NegativeWitnesses

end LieCoalgebra

end
