module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.RingTheory.PolynomialLaw.Homogeneous

/-!
# Constant Polynomial Laws, Linear Congruence, and Binary Products

This file develops foundational functorial, universal, and homogeneous degree-zero constructions for
polynomial laws `M →ₚₗ[R] N` over a commutative semiring `R`, bridging
`Mathlib.RingTheory.PolynomialLaw.Basic` with
`TauCeti.RingTheory.PolynomialLaw.{Basic,Homogeneous}`.

## Main declarations

* `PolynomialLaw.compRightLinearMap`, `LinearEquiv.congrPolynomialLaw`:
  right-composition linear maps and linear equivalences of
  polynomial-law modules induced by module isomorphisms.
* `PolynomialLaw.const`, `PolynomialLaw.constLinearMap`: constant polynomial laws `M →ₚₗ[R] N` and
  their `R`-linear embedding.
* `PolynomialLaw.IsHomogeneousOfDegree.eq_zero_of_ne`: polynomial laws simultaneously homogeneous of
  two distinct degrees vanish, over any commutative semiring.
* `PolynomialLaw.IsHomogeneousOfDegree.eq_const_ground_zero`,
  `PolynomialLaw.isHomogeneousOfDegree_zero_iff`, `PolynomialLaw.homogeneousSubmoduleZeroEquiv`:
  classification of degree-zero homogeneous polynomial laws as constant laws.
* `PolynomialLaw.prod`, `PolynomialLaw.prodRightEquiv`, `PolynomialLaw.prodMap`,
  `PolynomialLaw.homogeneousSubmoduleProdEquiv`: binary products of polynomial laws and
  compatibility with homogeneity.

## References

* Francesca Balestrieri, *Degrees of closed points on hypersurfaces*, arXiv:2304.04562 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u

open TensorProduct

namespace PolynomialLaw

/-! ### Ground map, identity, zero evaluation, and composition calculus -/

section GroundAndComp

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]
  {P : Type*} [AddCommMonoid P] [Module R P]

/-- The component of the identity polynomial law at an `R`-algebra in any universe is the
identity map. -/
@[simp, grind =]
theorem toFun_id (S : Type*) [CommSemiring S] [Algebra R S] :
    (id : M →ₚₗ[R] M).toFun S = _root_.id := by
  ext x
  rw [← LinearMap.toPolynomialLaw_id, LinearMap.toPolynomialLaw_toFun, LinearMap.baseChange_id,
    LinearMap.id_apply, id_eq]

@[grind =]
theorem toFun_id_apply (S : Type*) [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    (id : M →ₚₗ[R] M).toFun S x = x := by
  rw [toFun_id, id_eq]

/-- Evaluating a polynomial law at `0 : S ⊗[R] M` in any universe yields `1 ⊗ₜ[R] f.ground 0`. -/
@[simp, grind =]
theorem toFun_apply_zero (f : M →ₚₗ[R] N) (S : Type*) [CommSemiring S] [Algebra R S] :
    f.toFun S 0 = 1 ⊗ₜ[R] f.ground 0 := by
  simpa using (one_tmul_ground f S 0).symm

/-- Evaluating `f.toFun' S` at `0 : S ⊗[R] M` for a commutative `R`-algebra `S : Type u` yields
`1 ⊗ₜ[R] f.ground 0`. -/
@[grind =]
theorem toFun'_apply_zero (f : M →ₚₗ[R] N) (S : Type u) [CommSemiring S] [Algebra R S] :
    f.toFun' S 0 = 1 ⊗ₜ[R] f.ground 0 := by
  rw [toFun'_eq_toFun, toFun_apply_zero]

@[simp, grind =]
theorem ground_zero : (0 : M →ₚₗ[R] N).ground = 0 :=
  (lground : (M →ₚₗ[R] N) →ₗ[R] (M → N)).map_zero

@[simp, grind =]
theorem ground_add (f g : M →ₚₗ[R] N) : (f + g).ground = f.ground + g.ground :=
  (lground : (M →ₚₗ[R] N) →ₗ[R] (M → N)).map_add f g

@[simp, grind =]
theorem ground_smul (r : R) (f : M →ₚₗ[R] N) : (r • f).ground = r • f.ground :=
  (lground : (M →ₚₗ[R] N) →ₗ[R] (M → N)).map_smul r f

@[simp, grind =]
theorem ground_sum {ι : Type*} (s : Finset ι) (f : ι → M →ₚₗ[R] N) :
    (∑ i ∈ s, f i).ground = ∑ i ∈ s, (f i).ground :=
  map_sum (lground : (M →ₚₗ[R] N) →ₗ[R] (M → N)) f s

@[simp, grind =]
theorem zero_comp (f : M →ₚₗ[R] N) : (0 : N →ₚₗ[R] P).comp f = 0 := by
  ext
  rfl

@[simp, grind =]
theorem add_comp (g₁ g₂ : N →ₚₗ[R] P) (f : M →ₚₗ[R] N) :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := by
  ext
  rfl

@[simp, grind =]
theorem smul_comp (r : R) (g : N →ₚₗ[R] P) (f : M →ₚₗ[R] N) :
    (r • g).comp f = r • g.comp f := by
  ext
  rfl

variable (R M P) in
/-- Precomposition with a fixed polynomial law `f : M →ₚₗ[R] N`, bundled as an `R`-linear map. -/
def compRightLinearMap (f : M →ₚₗ[R] N) : (N →ₚₗ[R] P) →ₗ[R] (M →ₚₗ[R] P) where
  toFun g := g.comp f
  map_add' g₁ g₂ := add_comp g₁ g₂ f
  map_smul' r g := smul_comp r g f

@[simp, grind =]
theorem compRightLinearMap_apply (f : M →ₚₗ[R] N) (g : N →ₚₗ[R] P) :
    compRightLinearMap R M P f g = g.comp f :=
  (rfl)

end GroundAndComp

section GroundAndCompRing

variable {R : Type u} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {P : Type*} [AddCommGroup P] [Module R P]

@[simp, grind =]
theorem ground_neg (f : M →ₚₗ[R] N) : (-f).ground = -f.ground :=
  (lground : (M →ₚₗ[R] N) →ₗ[R] (M → N)).map_neg f

@[simp, grind =]
theorem ground_sub (f g : M →ₚₗ[R] N) : (f - g).ground = f.ground - g.ground :=
  (lground : (M →ₚₗ[R] N) →ₗ[R] (M → N)).map_sub f g

@[simp, grind =]
theorem neg_comp (g : N →ₚₗ[R] P) (f : M →ₚₗ[R] N) : (-g).comp f = -(g.comp f) := by
  ext
  rfl

@[simp, grind =]
theorem sub_comp (g₁ g₂ : N →ₚₗ[R] P) (f : M →ₚₗ[R] N) :
    (g₁ - g₂).comp f = g₁.comp f - g₂.comp f := by
  rw [sub_eq_add_neg, add_comp, neg_comp, ← sub_eq_add_neg]

end GroundAndCompRing

end PolynomialLaw

namespace LinearMap

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]
  {P : Type*} [AddCommMonoid P] [Module R P]

@[simp, grind =]
theorem toPolynomialLaw_comp_zero (u : N →ₗ[R] P) :
    u.toPolynomialLaw.comp (0 : M →ₚₗ[R] N) = 0 := by
  ext S _ _ x
  rw [PolynomialLaw.comp_toFun', Function.comp_apply, toPolynomialLaw_toFun',
    PolynomialLaw.zero_def, Pi.zero_apply, map_zero, PolynomialLaw.zero_def, Pi.zero_apply]

@[simp, grind =]
theorem toPolynomialLaw_comp_add (u : N →ₗ[R] P) (f₁ f₂ : M →ₚₗ[R] N) :
    u.toPolynomialLaw.comp (f₁ + f₂) =
      u.toPolynomialLaw.comp f₁ + u.toPolynomialLaw.comp f₂ := by
  ext S _ _ x
  rw [PolynomialLaw.add_def, Pi.add_apply, PolynomialLaw.comp_toFun', Function.comp_apply,
    toPolynomialLaw_toFun', PolynomialLaw.add_def, Pi.add_apply, map_add,
    PolynomialLaw.comp_toFun', Function.comp_apply, toPolynomialLaw_toFun',
    PolynomialLaw.comp_toFun', Function.comp_apply, toPolynomialLaw_toFun']

@[simp, grind =]
theorem toPolynomialLaw_comp_smul (u : N →ₗ[R] P) (r : R) (f : M →ₚₗ[R] N) :
    u.toPolynomialLaw.comp (r • f) = r • u.toPolynomialLaw.comp f := by
  ext S _ _ x
  rw [PolynomialLaw.comp_toFun', Function.comp_apply, toPolynomialLaw_toFun',
    PolynomialLaw.smul_def, Pi.smul_apply, map_smul_of_tower, PolynomialLaw.smul_def,
    Pi.smul_apply, PolynomialLaw.comp_toFun', Function.comp_apply, toPolynomialLaw_toFun']

end LinearMap

namespace LinearEquiv

variable {R : Type u} [CommSemiring R]
  {M M' M'' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  [AddCommMonoid M''] [Module R M'']
  {N N' N'' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
  [AddCommMonoid N''] [Module R N'']

/-- Linear equivalences `e₁ : M ≃ₗ[R] M'` and `e₂ : N ≃ₗ[R] N'` transport polynomial laws by
`f ↦ e₂ ∘ f ∘ e₁⁻¹` as an `R`-linear equivalence `(M →ₚₗ[R] N) ≃ₗ[R] (M' →ₚₗ[R] N')`. -/
def congrPolynomialLaw (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N') :
    (M →ₚₗ[R] N) ≃ₗ[R] (M' →ₚₗ[R] N') where
  toFun f := (e₂.toLinearMap.toPolynomialLaw.comp f).comp e₁.symm.toLinearMap.toPolynomialLaw
  invFun g := (e₂.symm.toLinearMap.toPolynomialLaw.comp g).comp e₁.toLinearMap.toPolynomialLaw
  map_add' f₁ f₂ := by
    rw [e₂.toLinearMap.toPolynomialLaw_comp_add, PolynomialLaw.add_comp]
  map_smul' r f := by
    rw [e₂.toLinearMap.toPolynomialLaw_comp_smul, PolynomialLaw.smul_comp, RingHom.id_apply]
  left_inv f := by
    dsimp only
    have h₁ : e₁.symm.toLinearMap ∘ₗ e₁.toLinearMap = LinearMap.id :=
      LinearMap.ext e₁.symm_apply_apply
    have h₂ : e₂.symm.toLinearMap ∘ₗ e₂.toLinearMap = LinearMap.id :=
      LinearMap.ext e₂.symm_apply_apply
    simp only [PolynomialLaw.comp_assoc]
    rw [← LinearMap.toPolynomialLaw_comp, h₂, LinearMap.toPolynomialLaw_id, PolynomialLaw.id_comp,
      ← PolynomialLaw.comp_assoc, ← LinearMap.toPolynomialLaw_comp, h₁,
      LinearMap.toPolynomialLaw_id, PolynomialLaw.comp_id]
  right_inv g := by
    dsimp only
    have h₁ : e₁.toLinearMap ∘ₗ e₁.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e₁.apply_symm_apply
    have h₂ : e₂.toLinearMap ∘ₗ e₂.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e₂.apply_symm_apply
    simp only [PolynomialLaw.comp_assoc]
    rw [← LinearMap.toPolynomialLaw_comp, h₂, LinearMap.toPolynomialLaw_id, PolynomialLaw.id_comp,
      ← PolynomialLaw.comp_assoc, ← LinearMap.toPolynomialLaw_comp, h₁,
      LinearMap.toPolynomialLaw_id, PolynomialLaw.comp_id]

theorem congrPolynomialLaw_def (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N') :
    ⇑(e₁.congrPolynomialLaw e₂) =
      fun f ↦ (e₂.toLinearMap.toPolynomialLaw.comp f).comp e₁.symm.toLinearMap.toPolynomialLaw :=
  (rfl)

@[simp, grind =]
theorem congrPolynomialLaw_apply (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N') (f : M →ₚₗ[R] N) :
    e₁.congrPolynomialLaw e₂ f =
      (e₂.toLinearMap.toPolynomialLaw.comp f).comp e₁.symm.toLinearMap.toPolynomialLaw :=
  (rfl)

@[simp, grind =]
theorem congrPolynomialLaw_symm_apply (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N') (g : M' →ₚₗ[R] N') :
    (e₁.congrPolynomialLaw e₂).symm g =
      (e₂.symm.toLinearMap.toPolynomialLaw.comp g).comp e₁.toLinearMap.toPolynomialLaw :=
  (rfl)

@[simp, grind =]
theorem congrPolynomialLaw_refl :
    (LinearEquiv.refl R M).congrPolynomialLaw (LinearEquiv.refl R N) =
      LinearEquiv.refl R (M →ₚₗ[R] N) := by
  ext f S _ _ x
  simp [congrPolynomialLaw_apply]

/-- Transport of polynomial laws along composites of linear equivalences is the composite of the
transports. -/
theorem congrPolynomialLaw_trans (e₁ : M ≃ₗ[R] M') (e₁' : M' ≃ₗ[R] M'')
    (e₂ : N ≃ₗ[R] N') (e₂' : N' ≃ₗ[R] N'') :
    (e₁.trans e₁').congrPolynomialLaw (e₂.trans e₂') =
      (e₁.congrPolynomialLaw e₂).trans (e₁'.congrPolynomialLaw e₂') := by
  ext f
  have h₁ : (e₁.trans e₁').symm.toLinearMap = e₁.symm.toLinearMap ∘ₗ e₁'.symm.toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  have h₂ : (e₂.trans e₂').toLinearMap = e₂'.toLinearMap ∘ₗ e₂.toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  rw [congrPolynomialLaw_apply, LinearEquiv.trans_apply, congrPolynomialLaw_apply,
    congrPolynomialLaw_apply, h₁, h₂, LinearMap.toPolynomialLaw_comp,
    LinearMap.toPolynomialLaw_comp]
  simp only [PolynomialLaw.comp_assoc]

private theorem isHomogeneousOfDegree_congrPolynomialLaw (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    {d : ℕ} {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree d) :
    (e₁.congrPolynomialLaw e₂ f).IsHomogeneousOfDegree d := by
  have h := (e₂.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw.comp hf).comp
    e₁.symm.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw
  rwa [mul_one, one_mul] at h

/-- Transporting a polynomial law along module isomorphisms preserves homogeneity of every
degree. -/
@[grind =]
theorem isHomogeneousOfDegree_congrPolynomialLaw_iff (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    {d : ℕ} {f : M →ₚₗ[R] N} :
    (e₁.congrPolynomialLaw e₂ f).IsHomogeneousOfDegree d ↔ f.IsHomogeneousOfDegree d := by
  refine ⟨fun h ↦ ?_, isHomogeneousOfDegree_congrPolynomialLaw e₁ e₂⟩
  have h' := isHomogeneousOfDegree_congrPolynomialLaw e₁.symm e₂.symm h
  rwa [show e₁.symm.congrPolynomialLaw e₂.symm (e₁.congrPolynomialLaw e₂ f) = f from
    (e₁.congrPolynomialLaw e₂).symm_apply_apply f] at h'

end LinearEquiv

namespace PolynomialLaw

/-! ### Constant polynomial laws and classification of degree-zero laws -/

section Const

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]
  {P : Type*} [AddCommMonoid P] [Module R P]

variable (R M) in
/-- The constant polynomial law `M →ₚₗ[R] N` with value `n : N`, sending every element of
`S ⊗[R] M` to `(1 : S) ⊗ₜ[R] n`. -/
def const (n : N) : M →ₚₗ[R] N where
  toFun' S _ _ _ := (1 : S) ⊗ₜ[R] n
  isCompat' φ := by
    ext x
    simp

theorem const_def (n : N) (S : Type u) [CommSemiring S] [Algebra R S] :
    (const R M n).toFun' S = Function.const (S ⊗[R] M) ((1 : S) ⊗ₜ[R] n) :=
  (rfl)

/-- The component of `const R M n` at a commutative `R`-algebra `S : Type u` sends every element to
`(1 : S) ⊗ₜ[R] n`. -/
@[grind =]
theorem const_toFun' (n : N) (S : Type u) [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    (const R M n).toFun' S x = (1 : S) ⊗ₜ[R] n :=
  (rfl)

/-- The component of `const R M n` at an `R`-algebra in any universe sends every element to
`(1 : S) ⊗ₜ[R] n`. -/
@[simp, grind =]
theorem const_toFun (n : N) (S : Type*) [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    (const R M n).toFun S x = (1 : S) ⊗ₜ[R] n := by
  obtain ⟨k, ψ, p, rfl⟩ := exists_lift x
  rw [← isCompat_apply, ← toFun'_eq_toFun, const_toFun', LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, map_one]

@[simp, grind =]
theorem ground_const (n : N) (m : M) : (const R M n).ground m = n := by
  rw [ground_apply, const_toFun', TensorProduct.lid_tmul, _root_.one_smul]

/-- Constant polynomial laws determine their value uniquely. -/
theorem const_injective : Function.Injective (const R M (N := N)) := fun n₁ n₂ h ↦ by
  simpa using congr((PolynomialLaw.ground $h) (0 : M))

@[simp, grind =]
theorem const_inj {n₁ n₂ : N} : const R M n₁ = const R M n₂ ↔ n₁ = n₂ :=
  const_injective.eq_iff

@[simp, grind =]
theorem const_zero : const R M (0 : N) = 0 := by
  ext S _ _ x
  simp [const_toFun']

@[simp, grind =]
theorem const_add (n₁ n₂ : N) : const R M (n₁ + n₂) = const R M n₁ + const R M n₂ := by
  ext S _ _ x
  simp [const_toFun', tmul_add]

@[simp, grind =]
theorem const_smul (r : R) (n : N) : const R M (r • n) = r • const R M n := by
  ext S _ _ x
  rw [smul_def, Pi.smul_apply, const_toFun', const_toFun', smul_tmul', smul_tmul]

@[simp, grind =]
theorem const_comp (p : P) (f : M →ₚₗ[R] N) : (const R N p).comp f = const R M p := by
  ext
  rfl

@[simp, grind =]
theorem comp_const (g : N →ₚₗ[R] P) (n : N) :
    g.comp (const R M n) = const R M (g.ground n) := by
  ext S _ _ x
  rw [comp_toFun', Function.comp_apply, const_toFun', const_toFun', ← one_tmul_ground_apply']

variable (R M N) in
/-- `PolynomialLaw.const`, bundled as an injective `R`-linear map `N →ₗ[R] (M →ₚₗ[R] N)`. -/
def constLinearMap : N →ₗ[R] (M →ₚₗ[R] N) where
  toFun := const R M
  map_add' := const_add
  map_smul' := const_smul

@[simp, grind =]
theorem constLinearMap_apply (n : N) : constLinearMap R M N n = const R M n :=
  (rfl)

/-- The linear embedding `constLinearMap R M N` is injective. -/
theorem constLinearMap_injective : Function.Injective (constLinearMap R M N) :=
  const_injective

/-- Every constant polynomial law is homogeneous of degree `0`. -/
theorem isHomogeneousOfDegree_const (n : N) : (const R M n).IsHomogeneousOfDegree 0 := by
  rw [isHomogeneousOfDegree_iff]
  intro S _ _ s x
  rw [const_toFun', const_toFun', pow_zero, _root_.one_smul]

end Const

section ConstRing

variable {R : Type u} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

@[simp, grind =]
theorem const_neg (n : N) : const R M (-n) = -const R M n := by
  rw [← neg_one_smul R n, const_smul, neg_one_smul]

@[simp, grind =]
theorem const_sub (n₁ n₂ : N) : const R M (n₁ - n₂) = const R M n₁ - const R M n₂ := by
  rw [sub_eq_add_neg, const_add, const_neg, ← sub_eq_add_neg]

end ConstRing

end PolynomialLaw

namespace LinearMap

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]
  {P : Type*} [AddCommMonoid P] [Module R P]

/-- Composing the polynomial law of a linear map `u` with a constant law `const R M n` yields the
constant law `const R M (u n)`. -/
theorem toPolynomialLaw_comp_const (u : N →ₗ[R] P) (n : N) :
    u.toPolynomialLaw.comp (PolynomialLaw.const R M n) = PolynomialLaw.const R M (u n) := by
  rw [PolynomialLaw.comp_const, ground_toPolynomialLaw]

end LinearMap

namespace PolynomialLaw

section DegreeZero

variable {R : Type u} [CommSemiring R]
  {M : Type*} [AddCommMonoid M] [Module R M]
  {N : Type*} [AddCommMonoid N] [Module R N]

private theorem rTensor_lcoeff_X_pow_smul {S : Type u} [CommSemiring S] [Algebra R S]
    (d k : ℕ) (t : S ⊗[R] N) :
    ((Polynomial.lcoeff S d).restrictScalars R).rTensor N
      ((Polynomial.X : Polynomial S) ^ k •
        (IsScalarTower.toAlgHom R S (Polynomial S)).toLinearMap.rTensor N t) =
      if d = k then t else 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul s n =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply,
      Polynomial.algebraMap_eq, TensorProduct.smul_tmul', smul_eq_mul,
      LinearMap.coe_restrictScalars, Polynomial.lcoeff_apply, Polynomial.coeff_mul_C,
      Polynomial.coeff_X_pow]
    split_ifs <;> simp
  | add x y hx hy =>
    simp only [map_add, smul_add, hx, hy]
    split_ifs <;> simp

namespace IsHomogeneousOfDegree

/-- A polynomial law homogeneous of nonzero degree vanishes at `0` after every scalar
extension. -/
theorem toFun_zero_of_ne_zero {d : ℕ} {f : M →ₚₗ[R] N}
    (hf : f.IsHomogeneousOfDegree d) (hd : d ≠ 0)
    (S : Type*) [CommSemiring S] [Algebra R S] :
    f.toFun S 0 = 0 := by
  have h := hf.toFun_smul (0 : S) (0 : S ⊗[R] M)
  rwa [smul_zero, zero_pow hd, _root_.zero_smul] at h

/-- The ground map of a polynomial law homogeneous of nonzero degree vanishes at `0`. -/
theorem ground_zero_of_ne_zero {d : ℕ} {f : M →ₚₗ[R] N}
    (hf : f.IsHomogeneousOfDegree d) (hd : d ≠ 0) :
    f.ground 0 = 0 := by
  have h := hf.ground_smul 0 0
  rwa [smul_zero, zero_pow hd, _root_.zero_smul] at h

/-- Over any commutative semiring `R`, a polynomial law simultaneously homogeneous of two distinct
degrees `d₁ ≠ d₂` is the zero law. -/
theorem eq_zero_of_ne {d₁ d₂ : ℕ} {f : M →ₚₗ[R] N}
    (hf₁ : f.IsHomogeneousOfDegree d₁) (hf₂ : f.IsHomogeneousOfDegree d₂) (hne : d₁ ≠ d₂) :
    f = 0 := by
  ext S _ _ x
  let j : S →ₐ[R] Polynomial S := IsScalarTower.toAlgHom R S (Polynomial S)
  let c : Polynomial S →ₗ[R] S := (Polynomial.lcoeff S d₁).restrictScalars R
  have hw₁ : c.rTensor N
      (f.toFun' (Polynomial S) ((Polynomial.X : Polynomial S) • j.toLinearMap.rTensor M x)) =
      f.toFun' S x := by
    rw [hf₁.toFun'_smul, ← isCompat_apply', rTensor_lcoeff_X_pow_smul]
    simp
  have hw₂ : c.rTensor N
      (f.toFun' (Polynomial S) ((Polynomial.X : Polynomial S) • j.toLinearMap.rTensor M x)) =
      0 := by
    rw [hf₂.toFun'_smul, ← isCompat_apply', rTensor_lcoeff_X_pow_smul]
    simp [hne]
  exact hw₁.symm.trans hw₂

/-- A polynomial law homogeneous of degree `0` coincides with the constant law of its value at
`0`. -/
theorem eq_const_ground_zero {f : M →ₚₗ[R] N} (hf : f.IsHomogeneousOfDegree 0) :
    const R M (f.ground 0) = f := by
  ext S _ _ x
  have h := hf.toFun'_smul (0 : S) x
  rw [_root_.zero_smul, pow_zero, _root_.one_smul, toFun'_apply_zero] at h
  exact (const_toFun' (f.ground 0) S x).trans h

end IsHomogeneousOfDegree

/-- A polynomial law is homogeneous of degree `0` if and only if it is a constant polynomial
law. -/
theorem isHomogeneousOfDegree_zero_iff {f : M →ₚₗ[R] N} :
    f.IsHomogeneousOfDegree 0 ↔ ∃ n : N, const R M n = f :=
  ⟨fun hf ↦ ⟨f.ground 0, hf.eq_const_ground_zero⟩,
    fun ⟨n, hn⟩ ↦ hn ▸ isHomogeneousOfDegree_const n⟩

variable (R M N) in
/-- The submodule of polynomial laws homogeneous of degree `0` is the range of
`constLinearMap R M N`. -/
theorem range_constLinearMap :
    LinearMap.range (constLinearMap R M N) = homogeneousSubmodule R M N 0 := by
  ext f
  simp [isHomogeneousOfDegree_zero_iff]

variable (R M N) in
/-- The `R`-module `N` is canonically isomorphic to the submodule of degree-zero homogeneous
polynomial laws `M →ₚₗ[R] N` via `PolynomialLaw.const` and evaluation at `0`. -/
def homogeneousSubmoduleZeroEquiv : N ≃ₗ[R] homogeneousSubmodule R M N 0 where
  toFun n := ⟨const R M n, mem_homogeneousSubmodule.mpr (isHomogeneousOfDegree_const n)⟩
  invFun f := f.val.ground 0
  map_add' n₁ n₂ := Subtype.ext (const_add n₁ n₂)
  map_smul' r n := Subtype.ext (const_smul r n)
  left_inv n := ground_const n 0
  right_inv f := Subtype.ext (mem_homogeneousSubmodule.mp f.property).eq_const_ground_zero

@[simp, grind =]
theorem coe_homogeneousSubmoduleZeroEquiv_apply (n : N) :
    (homogeneousSubmoduleZeroEquiv R M N n : M →ₚₗ[R] N) = const R M n :=
  (rfl)

@[simp, grind =]
theorem homogeneousSubmoduleZeroEquiv_symm_apply (f : homogeneousSubmodule R M N 0) :
    (homogeneousSubmoduleZeroEquiv R M N).symm f = f.val.ground 0 :=
  (rfl)

end DegreeZero

/-! ### Binary products of polynomial laws -/

section Prod

variable {R : Type u} [CommSemiring R]
  {M M₁ M₂ : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  {N N₁ N₂ : Type*} [AddCommMonoid N] [Module R N]
  [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
  {P₁ P₂ : Type*} [AddCommMonoid P₁] [Module R P₁] [AddCommMonoid P₂] [Module R P₂]

private theorem prodRight_rTensor {S : Type*} [CommSemiring S] [Algebra R S]
    {S' : Type*} [CommSemiring S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (z : S ⊗[R] (N₁ × N₂)) :
    TensorProduct.prodRight R S' S' N₁ N₂ (φ.toLinearMap.rTensor (N₁ × N₂) z) =
      (φ.toLinearMap.rTensor N₁ (TensorProduct.prodRight R S S N₁ N₂ z).1,
        φ.toLinearMap.rTensor N₂ (TensorProduct.prodRight R S S N₁ N₂ z).2) := by
  induction z using TensorProduct.inductionOn with
  | tmul s n => simp
  | add u v hu hv => simp_all

private theorem rTensor_prodRight_symm {S : Type*} [CommSemiring S] [Algebra R S]
    {S' : Type*} [CommSemiring S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (y₁ : S ⊗[R] N₁) (y₂ : S ⊗[R] N₂) :
    φ.toLinearMap.rTensor (N₁ × N₂) ((TensorProduct.prodRight R S S N₁ N₂).symm (y₁, y₂)) =
      (TensorProduct.prodRight R S' S' N₁ N₂).symm
        (φ.toLinearMap.rTensor N₁ y₁, φ.toLinearMap.rTensor N₂ y₂) := by
  apply (TensorProduct.prodRight R S' S' N₁ N₂).injective
  rw [prodRight_rTensor, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem prodRight_eq_baseChange_fst_snd {S : Type*} [CommSemiring S] [Algebra R S]
    (z : S ⊗[R] (N₁ × N₂)) :
    TensorProduct.prodRight R S S N₁ N₂ z =
      ((LinearMap.fst R N₁ N₂).baseChange S z, (LinearMap.snd R N₁ N₂).baseChange S z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s n => simp
  | add u v hu hv => simp_all

/-- The product `M →ₚₗ[R] N₁ × N₂` of two polynomial laws `f₁ : M →ₚₗ[R] N₁` and
`f₂ : M →ₚₗ[R] N₂` via `TensorProduct.prodRight`. -/
def prod (f₁ : M →ₚₗ[R] N₁) (f₂ : M →ₚₗ[R] N₂) : M →ₚₗ[R] N₁ × N₂ where
  toFun' S _ _ x := (TensorProduct.prodRight R S S N₁ N₂).symm (f₁.toFun' S x, f₂.toFun' S x)
  isCompat' φ := by
    ext x
    simp only [Function.comp_apply, rTensor_prodRight_symm, isCompat_apply']

theorem prod_def (f₁ : M →ₚₗ[R] N₁) (f₂ : M →ₚₗ[R] N₂)
    (S : Type u) [CommSemiring S] [Algebra R S] :
    (f₁.prod f₂).toFun' S =
      fun x ↦ (TensorProduct.prodRight R S S N₁ N₂).symm (f₁.toFun' S x, f₂.toFun' S x) :=
  (rfl)

/-- The component of `f₁.prod f₂` at a commutative `R`-algebra `S : Type u` is given by
`(TensorProduct.prodRight R S S N₁ N₂).symm`. -/
@[grind =]
theorem prod_toFun' (f₁ : M →ₚₗ[R] N₁) (f₂ : M →ₚₗ[R] N₂)
    (S : Type u) [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    (f₁.prod f₂).toFun' S x =
      (TensorProduct.prodRight R S S N₁ N₂).symm (f₁.toFun' S x, f₂.toFun' S x) :=
  (rfl)

/-- The component of `f₁.prod f₂` at an `R`-algebra in any universe is given by
`(TensorProduct.prodRight R S S N₁ N₂).symm`. -/
@[simp, grind =]
theorem prod_toFun (f₁ : M →ₚₗ[R] N₁) (f₂ : M →ₚₗ[R] N₂)
    (S : Type*) [CommSemiring S] [Algebra R S] (x : S ⊗[R] M) :
    (f₁.prod f₂).toFun S x =
      (TensorProduct.prodRight R S S N₁ N₂).symm (f₁.toFun S x, f₂.toFun S x) := by
  obtain ⟨k, ψ, p, rfl⟩ := exists_lift x
  rw [← isCompat_apply, ← toFun'_eq_toFun, prod_toFun', rTensor_prodRight_symm,
    toFun'_eq_toFun, isCompat_apply, toFun'_eq_toFun, isCompat_apply]

@[simp, grind =]
theorem fst_comp_prod (f₁ : M →ₚₗ[R] N₁) (f₂ : M →ₚₗ[R] N₂) :
    (LinearMap.fst R N₁ N₂).toPolynomialLaw.comp (f₁.prod f₂) = f₁ := by
  ext S _ _ x
  rw [comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun', prod_toFun']
  have h := prodRight_eq_baseChange_fst_snd
    ((TensorProduct.prodRight R S S N₁ N₂).symm (f₁.toFun' S x, f₂.toFun' S x))
  rw [LinearEquiv.apply_symm_apply] at h
  exact (congrArg Prod.fst h).symm

@[simp, grind =]
theorem snd_comp_prod (f₁ : M →ₚₗ[R] N₁) (f₂ : M →ₚₗ[R] N₂) :
    (LinearMap.snd R N₁ N₂).toPolynomialLaw.comp (f₁.prod f₂) = f₂ := by
  ext S _ _ x
  rw [comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun', prod_toFun']
  have h := prodRight_eq_baseChange_fst_snd
    ((TensorProduct.prodRight R S S N₁ N₂).symm (f₁.toFun' S x, f₂.toFun' S x))
  rw [LinearEquiv.apply_symm_apply] at h
  exact (congrArg Prod.snd h).symm

@[simp, grind =]
theorem prod_fst_snd (f : M →ₚₗ[R] N₁ × N₂) :
    ((LinearMap.fst R N₁ N₂).toPolynomialLaw.comp f).prod
      ((LinearMap.snd R N₁ N₂).toPolynomialLaw.comp f) = f := by
  ext S _ _ x
  rw [prod_toFun', comp_toFun', comp_toFun', Function.comp_apply, Function.comp_apply,
    LinearMap.toPolynomialLaw_toFun', LinearMap.toPolynomialLaw_toFun',
    ← prodRight_eq_baseChange_fst_snd, LinearEquiv.symm_apply_apply]

@[simp, grind =]
theorem ground_prod (f₁ : M →ₚₗ[R] N₁) (f₂ : M →ₚₗ[R] N₂) (m : M) :
    (f₁.prod f₂).ground m = (f₁.ground m, f₂.ground m) := by
  ext
  · have h := ground_comp (LinearMap.fst R N₁ N₂).toPolynomialLaw (f₁.prod f₂) m
    rw [fst_comp_prod, LinearMap.ground_toPolynomialLaw] at h
    exact h.symm
  · have h := ground_comp (LinearMap.snd R N₁ N₂).toPolynomialLaw (f₁.prod f₂) m
    rw [snd_comp_prod, LinearMap.ground_toPolynomialLaw] at h
    exact h.symm

/-- Right-distributivity of `PolynomialLaw.prod` over composition. -/
theorem prod_comp (f₁ : N →ₚₗ[R] P₁) (f₂ : N →ₚₗ[R] P₂) (g : M →ₚₗ[R] N) :
    (f₁.prod f₂).comp g = (f₁.comp g).prod (f₂.comp g) := by
  ext
  rfl

variable (R M N₁ N₂) in
/-- Universal property of binary products of modules for polynomial laws: laws into `N₁ × N₂` are
linearly equivalent to pairs of laws into `N₁` and `N₂`. -/
def prodRightEquiv :
    (M →ₚₗ[R] N₁ × N₂) ≃ₗ[R] (M →ₚₗ[R] N₁) × (M →ₚₗ[R] N₂) where
  toFun f :=
    ((LinearMap.fst R N₁ N₂).toPolynomialLaw.comp f,
      (LinearMap.snd R N₁ N₂).toPolynomialLaw.comp f)
  invFun fg := fg.1.prod fg.2
  map_add' f g :=
    Prod.ext ((LinearMap.fst R N₁ N₂).toPolynomialLaw_comp_add f g)
      ((LinearMap.snd R N₁ N₂).toPolynomialLaw_comp_add f g)
  map_smul' r f :=
    Prod.ext ((LinearMap.fst R N₁ N₂).toPolynomialLaw_comp_smul r f)
      ((LinearMap.snd R N₁ N₂).toPolynomialLaw_comp_smul r f)
  left_inv := prod_fst_snd
  right_inv fg := Prod.ext (fst_comp_prod fg.1 fg.2) (snd_comp_prod fg.1 fg.2)

@[simp, grind =]
theorem prodRightEquiv_apply (f : M →ₚₗ[R] N₁ × N₂) :
    prodRightEquiv R M N₁ N₂ f =
      ((LinearMap.fst R N₁ N₂).toPolynomialLaw.comp f,
        (LinearMap.snd R N₁ N₂).toPolynomialLaw.comp f) :=
  (rfl)

@[simp, grind =]
theorem prodRightEquiv_symm_apply (fg : (M →ₚₗ[R] N₁) × (M →ₚₗ[R] N₂)) :
    (prodRightEquiv R M N₁ N₂).symm fg = fg.1.prod fg.2 :=
  (rfl)

/-- Cartesian product `M₁ × M₂ →ₚₗ[R] N₁ × N₂` of two polynomial laws `f₁ : M₁ →ₚₗ[R] N₁` and
`f₂ : M₂ →ₚₗ[R] N₂`. -/
def prodMap (f₁ : M₁ →ₚₗ[R] N₁) (f₂ : M₂ →ₚₗ[R] N₂) : M₁ × M₂ →ₚₗ[R] N₁ × N₂ :=
  (f₁.comp (LinearMap.fst R M₁ M₂).toPolynomialLaw).prod
    (f₂.comp (LinearMap.snd R M₁ M₂).toPolynomialLaw)

theorem prodMap_def (f₁ : M₁ →ₚₗ[R] N₁) (f₂ : M₂ →ₚₗ[R] N₂) :
    f₁.prodMap f₂ =
      (f₁.comp (LinearMap.fst R M₁ M₂).toPolynomialLaw).prod
        (f₂.comp (LinearMap.snd R M₁ M₂).toPolynomialLaw) :=
  (rfl)

@[simp, grind =]
theorem ground_prodMap (f₁ : M₁ →ₚₗ[R] N₁) (f₂ : M₂ →ₚₗ[R] N₂) (x : M₁ × M₂) :
    (f₁.prodMap f₂).ground x = (f₁.ground x.1, f₂.ground x.2) := by
  simp [prodMap_def]

@[simp, grind =]
theorem prodMap_id : (id : M₁ →ₚₗ[R] M₁).prodMap (id : M₂ →ₚₗ[R] M₂) = id := by
  rw [prodMap_def, id_comp, id_comp, ← comp_id (LinearMap.fst R M₁ M₂).toPolynomialLaw,
    ← comp_id (LinearMap.snd R M₁ M₂).toPolynomialLaw, prod_fst_snd]

/-- Functoriality of `PolynomialLaw.prodMap` with respect to composition. -/
theorem prodMap_comp (g₁ : N₁ →ₚₗ[R] P₁) (g₂ : N₂ →ₚₗ[R] P₂)
    (f₁ : M₁ →ₚₗ[R] N₁) (f₂ : M₂ →ₚₗ[R] N₂) :
    (g₁.prodMap g₂).comp (f₁.prodMap f₂) = (g₁.comp f₁).prodMap (g₂.comp f₂) := by
  rw [prodMap_def g₁ g₂, prod_comp, prodMap_def f₁ f₂, ← comp_assoc, fst_comp_prod,
    ← comp_assoc, snd_comp_prod, comp_assoc, comp_assoc, ← prodMap_def]

/-- A binary product `f₁.prod f₂` is homogeneous of degree `d` if and only if both `f₁` and `f₂`
are homogeneous of degree `d`. -/
@[simp, grind =]
theorem isHomogeneousOfDegree_prod_iff {d : ℕ} {f₁ : M →ₚₗ[R] N₁} {f₂ : M →ₚₗ[R] N₂} :
    (f₁.prod f₂).IsHomogeneousOfDegree d ↔
      f₁.IsHomogeneousOfDegree d ∧ f₂.IsHomogeneousOfDegree d := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf₁, hf₂⟩ ↦ ?_⟩
  · have h₁ := (LinearMap.fst R N₁ N₂).isHomogeneousOfDegree_toPolynomialLaw.comp h
    rwa [mul_one, fst_comp_prod] at h₁
  · have h₂ := (LinearMap.snd R N₁ N₂).isHomogeneousOfDegree_toPolynomialLaw.comp h
    rwa [mul_one, snd_comp_prod] at h₂
  · rw [isHomogeneousOfDegree_iff]
    intro S _ _ s x
    rw [prod_toFun', prod_toFun', hf₁.toFun'_smul, hf₂.toFun'_smul, ← Prod.smul_mk, map_smul]

variable (R M N₁ N₂) in
/-- Degree-`d` homogeneous polynomial laws into `N₁ × N₂` decompose linearly as pairs of degree-`d`
homogeneous polynomial laws into `N₁` and `N₂`. -/
def homogeneousSubmoduleProdEquiv (d : ℕ) :
    homogeneousSubmodule R M (N₁ × N₂) d ≃ₗ[R]
      homogeneousSubmodule R M N₁ d × homogeneousSubmodule R M N₂ d where
  toFun f :=
    (⟨(LinearMap.fst R N₁ N₂).toPolynomialLaw.comp f.val, mem_homogeneousSubmodule.mpr <| by
        have h := (LinearMap.fst R N₁ N₂).isHomogeneousOfDegree_toPolynomialLaw.comp
          (mem_homogeneousSubmodule.mp f.property)
        rwa [mul_one] at h⟩,
      ⟨(LinearMap.snd R N₁ N₂).toPolynomialLaw.comp f.val, mem_homogeneousSubmodule.mpr <| by
        have h := (LinearMap.snd R N₁ N₂).isHomogeneousOfDegree_toPolynomialLaw.comp
          (mem_homogeneousSubmodule.mp f.property)
        rwa [mul_one] at h⟩)
  invFun fg :=
    ⟨fg.1.val.prod fg.2.val,
      mem_homogeneousSubmodule.mpr <|
        isHomogeneousOfDegree_prod_iff.mpr
          ⟨mem_homogeneousSubmodule.mp fg.1.property, mem_homogeneousSubmodule.mp fg.2.property⟩⟩
  map_add' f g :=
    Prod.ext (Subtype.ext ((LinearMap.fst R N₁ N₂).toPolynomialLaw_comp_add f.val g.val))
      (Subtype.ext ((LinearMap.snd R N₁ N₂).toPolynomialLaw_comp_add f.val g.val))
  map_smul' r f :=
    Prod.ext (Subtype.ext ((LinearMap.fst R N₁ N₂).toPolynomialLaw_comp_smul r f.val))
      (Subtype.ext ((LinearMap.snd R N₁ N₂).toPolynomialLaw_comp_smul r f.val))
  left_inv f := Subtype.ext (prod_fst_snd f.val)
  right_inv fg :=
    Prod.ext (Subtype.ext (fst_comp_prod fg.1.val fg.2.val))
      (Subtype.ext (snd_comp_prod fg.1.val fg.2.val))

@[simp, grind =]
theorem homogeneousSubmoduleProdEquiv_symm_apply (d : ℕ)
    (fg : homogeneousSubmodule R M N₁ d × homogeneousSubmodule R M N₂ d) :
    ((homogeneousSubmoduleProdEquiv R M N₁ N₂ d).symm fg : M →ₚₗ[R] N₁ × N₂) =
      fg.1.val.prod fg.2.val :=
  (rfl)

@[simp, grind =]
theorem fst_homogeneousSubmoduleProdEquiv_apply (d : ℕ)
    (f : homogeneousSubmodule R M (N₁ × N₂) d) :
    ((homogeneousSubmoduleProdEquiv R M N₁ N₂ d f).1 : M →ₚₗ[R] N₁) =
      (LinearMap.fst R N₁ N₂).toPolynomialLaw.comp f.val :=
  (rfl)

@[simp, grind =]
theorem snd_homogeneousSubmoduleProdEquiv_apply (d : ℕ)
    (f : homogeneousSubmodule R M (N₁ × N₂) d) :
    ((homogeneousSubmoduleProdEquiv R M N₁ N₂ d f).2 : M →ₚₗ[R] N₂) =
      (LinearMap.snd R N₁ N₂).toPolynomialLaw.comp f.val :=
  (rfl)

end Prod

end PolynomialLaw

namespace LinearMap

variable {R : Type u} [CommSemiring R]
  {M₁ M₂ N₁ N₂ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]

/-- The polynomial law of a Cartesian product of linear maps `u₁.prodMap u₂` is the Cartesian
product of their polynomial laws. -/
@[simp, grind =]
theorem toPolynomialLaw_prodMap (u₁ : M₁ →ₗ[R] N₁) (u₂ : M₂ →ₗ[R] N₂) :
    (u₁.prodMap u₂).toPolynomialLaw = u₁.toPolynomialLaw.prodMap u₂.toPolynomialLaw := by
  apply (PolynomialLaw.prodRightEquiv R (M₁ × M₂) N₁ N₂).injective
  have h₁ : LinearMap.fst R N₁ N₂ ∘ₗ u₁.prodMap u₂ = u₁ ∘ₗ LinearMap.fst R M₁ M₂ :=
    LinearMap.ext fun _ ↦ rfl
  have h₂ : LinearMap.snd R N₁ N₂ ∘ₗ u₁.prodMap u₂ = u₂ ∘ₗ LinearMap.snd R M₁ M₂ :=
    LinearMap.ext fun _ ↦ rfl
  refine Prod.ext ?_ ?_
  · simp [PolynomialLaw.prodMap_def, ← LinearMap.toPolynomialLaw_comp, h₁]
  · simp [PolynomialLaw.prodMap_def, ← LinearMap.toPolynomialLaw_comp, h₂]

end LinearMap

namespace PolynomialLaw

/-- Non-vacuity witness on `ℤ × ℤ`: `const ℤ (ℤ × ℤ) 1` is nonzero, homogeneous of degree `0`,
and not homogeneous of degree `1`. -/
theorem exists_const_isHomogeneousOfDegree_zero_and_not_one_int :
    ∃ f : ℤ × ℤ →ₚₗ[ℤ] ℤ, f ≠ 0 ∧ f.IsHomogeneousOfDegree 0 ∧ ¬ f.IsHomogeneousOfDegree 1 := by
  have h10 : const ℤ (ℤ × ℤ) (1 : ℤ) ≠ 0 := fun h ↦
    one_ne_zero ((ground_const (R := ℤ) (M := ℤ × ℤ) (1 : ℤ) (0, 0)).symm.trans
      (by rw [h, ground_zero, Pi.zero_apply]))
  refine ⟨const ℤ (ℤ × ℤ) 1, h10, isHomogeneousOfDegree_const 1, fun h1 ↦ ?_⟩
  exact h10 (h1.eq_zero_of_ne (isHomogeneousOfDegree_const 1) one_ne_zero)

end PolynomialLaw
