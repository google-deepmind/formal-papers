module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.Alternating.RestrictScalars

/-!
# Base change and universal lifting of alternating maps

Given a commutative ring `R`, a commutative `R`-algebra `A`, and `R`-modules `M`, `P`, we construct
both the lifted scalar extension and the tensor-codomain scalar extension of `n`-ary alternating
maps indexed by `Fin n`:

1. When the codomain `N` is an `A`-module equipped with a compatible `R`-scalar action, we upgrade
   the universal property `exteriorPower.alternatingMapLinearEquiv` of `⋀[R]^n M` to an `A`-linear
   equivalence `exteriorPower.alternatingMapLinearEquivOfAlgebra`. Composing with
   `LinearMap.liftBaseChangeEquiv` and Mathlib's exterior-power base-change isomorphism
   `exteriorPower.baseChangeEquiv` yields the universal `A`-linear equivalence
   `AlternatingMap.liftBaseChangeEquiv` between `M [⋀^Fin n]→ₗ[R] N` and
   `(A ⊗[R] M) [⋀^Fin n]→ₗ[A] N`, together with its underlying map
   `AlternatingMap.liftBaseChange`.
2. For an arbitrary `R`-module codomain `P`, pushing `f : M [⋀^Fin n]→ₗ[R] P` forward along
   `TensorProduct.mk R A P 1` and lifting gives the scalar extension
   `AlternatingMap.baseChange A f : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] P)` and its `R`-linear
   bundling `AlternatingMap.baseChangeLinearMap`.
3. Both constructions commute with interior products (`AlternatingMap.curryLeft`) on pure tensors
   and carry the determinant `b.det` of an `R`-basis `b : Module.Basis (Fin n) R M` to the
   determinant `(b.baseChange A).det` of the base-changed `A`-basis.

## Main declarations

* `exteriorPower.alternatingMapLinearEquivOfAlgebra`,
  `exteriorPower.alternatingMapLinearEquivOfAlgebra_def`,
  `exteriorPower.alternatingMapLinearEquivOfAlgebra_apply`,
  `exteriorPower.alternatingMapLinearEquivOfAlgebra_symm_apply`,
  `exteriorPower.alternatingMapLinearEquivOfAlgebra_apply_ιMulti`: `A`-linear universal property of
  exterior powers for `A`-module codomains.
* `AlternatingMap.liftBaseChangeEquiv`, `AlternatingMap.liftBaseChange`,
  `AlternatingMap.liftBaseChange_tmul`, `AlternatingMap.liftBaseChange_one_tmul`,
  `AlternatingMap.liftBaseChange_unique`, `AlternatingMap.eq_liftBaseChange_iff`,
  `AlternatingMap.ext_tmul_one`: universal `A`-linear base-change equivalence, lifted scalar
  extension, pure-tensor evaluation, and uniqueness on unit pure tensors.
* `AlternatingMap.liftBaseChange_compLinearMap`,
  `AlternatingMap.compAlternatingMap_liftBaseChange`,
  `AlternatingMap.domDomCongr_liftBaseChange`, `AlternatingMap.liftBaseChange_self`: naturality and
  base-ring identity comparison for `AlternatingMap.liftBaseChange`.
* `AlternatingMap.baseChange`, `AlternatingMap.baseChangeLinearMap`,
  `AlternatingMap.baseChange_tmul`, `AlternatingMap.baseChange_one_tmul`,
  `AlternatingMap.baseChange_compLinearMap`, `AlternatingMap.baseChange_compAlternatingMap`,
  `AlternatingMap.liftBaseChange_id_compAlternatingMap_baseChange`,
  `AlternatingMap.lid_compAlternatingMap_baseChange_self`: scalar extension of arbitrary-codomain
  alternating maps, functoriality, factorization of `AlternatingMap.liftBaseChange`, and base-ring
  unit comparison along `TensorProduct.lid`.
* `AlternatingMap.curryLeft_liftBaseChange_tmul`, `AlternatingMap.curryLeft_baseChange_tmul`:
  compatibility of lifted and tensor-codomain base change with interior products.
* `AlternatingMap.liftBaseChange_algebraMap_compAlternatingMap_det`,
  `AlternatingMap.rid_compAlternatingMap_det_baseChange`,
  `AlternatingMap.algebraTensorModule_rid_compAlternatingMap_det_baseChange`,
  `AlternatingMap.baseChange_det_tmul`: compatibility of base change with `Module.Basis.det`.
* `AlternatingMap.exists_liftBaseChange_ne_zero`, `AlternatingMap.exists_baseChange_ne_zero`:
  non-vacuity witnesses extending the 2D integer determinant from `ℤ × ℤ` along `Polynomial ℤ`.
-/

public section

open scoped TensorProduct

namespace exteriorPower

/-- Upgrade `exteriorPower.alternatingMapLinearEquiv` from an `R`-linear equivalence to an
`A`-linear equivalence when the codomain `N` is an `A`-module equipped with a compatible
`R`-scalar action. -/
noncomputable def alternatingMapLinearEquivOfAlgebra (R A M N : Type*) [CommRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module A N] [IsScalarTower R A N] (n : ℕ) :
    (M [⋀^Fin n]→ₗ[R] N) ≃ₗ[A] ((⋀[R]^n M) →ₗ[R] N) where
  __ := alternatingMapLinearEquiv (R := R) (M := M) (N := N) (n := n)
  map_smul' a f := by
    ext m
    simp

section AlgebraAPI

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N] {n : ℕ}

/-- Restricting scalars of `exteriorPower.alternatingMapLinearEquivOfAlgebra` from `A` to `R`
recovers `exteriorPower.alternatingMapLinearEquiv`. -/
theorem alternatingMapLinearEquivOfAlgebra_def :
    (alternatingMapLinearEquivOfAlgebra R A M N n).restrictScalars R =
      alternatingMapLinearEquiv := by
  rfl

/-- Forward evaluation of `exteriorPower.alternatingMapLinearEquivOfAlgebra` coincides with
`exteriorPower.alternatingMapLinearEquiv`. -/
@[simp]
theorem alternatingMapLinearEquivOfAlgebra_apply (f : M [⋀^Fin n]→ₗ[R] N) :
    alternatingMapLinearEquivOfAlgebra R A M N n f = alternatingMapLinearEquiv f := by
  rfl

/-- Inverse evaluation of `exteriorPower.alternatingMapLinearEquivOfAlgebra` coincides with
`exteriorPower.alternatingMapLinearEquiv.symm`. -/
@[simp]
theorem alternatingMapLinearEquivOfAlgebra_symm_apply (F : (⋀[R]^n M) →ₗ[R] N) :
    (alternatingMapLinearEquivOfAlgebra R A M N n).symm F =
      alternatingMapLinearEquiv.symm F := by
  rfl

/-- Evaluating `exteriorPower.alternatingMapLinearEquivOfAlgebra` on a wedge product
`exteriorPower.ιMulti R n m` recovers `f m`. -/
theorem alternatingMapLinearEquivOfAlgebra_apply_ιMulti
    (f : M [⋀^Fin n]→ₗ[R] N) (m : Fin n → M) :
    alternatingMapLinearEquivOfAlgebra R A M N n f (ιMulti R n m) = f m := by
  simp

/-- Precomposing `exteriorPower.alternatingMapLinearEquivOfAlgebra R A M N n f` with
`exteriorPower.ιMulti R n` recovers `f`. -/
theorem alternatingMapLinearEquivOfAlgebra_comp_ιMulti (f : M [⋀^Fin n]→ₗ[R] N) :
    (alternatingMapLinearEquivOfAlgebra R A M N n f).compAlternatingMap (ιMulti R n) = f := by
  simp

end AlgebraAPI

end exteriorPower

namespace AlternatingMap

section LiftBaseChange

/-- The universal `A`-linear equivalence between `n`-ary `R`-alternating maps `M [⋀^Fin n]→ₗ[R] N`
into an `A`-module `N` and `n`-ary `A`-alternating maps `(A ⊗[R] M) [⋀^Fin n]→ₗ[A] N`, obtained
by composing the `A`-linear universal property of `⋀[R]^n M` with `LinearMap.liftBaseChangeEquiv`
and Mathlib's `exteriorPower.baseChangeEquiv`. -/
noncomputable def liftBaseChangeEquiv (R A M N : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] (n : ℕ) :
    (M [⋀^Fin n]→ₗ[R] N) ≃ₗ[A] ((A ⊗[R] M) [⋀^Fin n]→ₗ[A] N) :=
  (exteriorPower.alternatingMapLinearEquivOfAlgebra R A M N n).trans <|
    (LinearMap.liftBaseChangeEquiv A).trans <|
      ((exteriorPower.baseChangeEquiv R M A n).arrowCongr (LinearEquiv.refl A N)).trans <|
        (exteriorPower.alternatingMapLinearEquiv (R := A) (n := n)).symm

variable {R : Type*} [CommRing R]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {n : ℕ}

/-- Explicit formula for `AlternatingMap.liftBaseChangeEquiv` as the composite of
`exteriorPower.alternatingMapLinearEquivOfAlgebra`, `LinearMap.liftBaseChangeEquiv`,
`exteriorPower.baseChangeEquiv`, and `exteriorPower.alternatingMapLinearEquiv`. -/
theorem liftBaseChangeEquiv_def (A : Type*) [CommRing A] [Algebra R A] [Module A N]
    [IsScalarTower R A N] :
    liftBaseChangeEquiv R A M N n =
      (exteriorPower.alternatingMapLinearEquivOfAlgebra R A M N n).trans
        ((LinearMap.liftBaseChangeEquiv A).trans
          (((exteriorPower.baseChangeEquiv R M A n).arrowCongr
            (LinearEquiv.refl A N)).trans
              (exteriorPower.alternatingMapLinearEquiv (R := A) (n := n)).symm)) := by
  rfl

/-- Lift an `n`-ary `R`-alternating map `f : M [⋀^Fin n]→ₗ[R] N` with values in an `A`-module `N`
to an `A`-alternating map `(A ⊗[R] M) [⋀^Fin n]→ₗ[A] N`. -/
noncomputable def liftBaseChange (A : Type*) [CommRing A] [Algebra R A] [Module A N]
    [IsScalarTower R A N] (f : M [⋀^Fin n]→ₗ[R] N) :
    (A ⊗[R] M) [⋀^Fin n]→ₗ[A] N :=
  liftBaseChangeEquiv R A M N n f

variable {A : Type*} [CommRing A] [Algebra R A] [Module A N] [IsScalarTower R A N]

/-- Explicit definition of `AlternatingMap.liftBaseChange` via
`AlternatingMap.liftBaseChangeEquiv`. -/
theorem liftBaseChange_def (f : M [⋀^Fin n]→ₗ[R] N) :
    f.liftBaseChange A = liftBaseChangeEquiv R A M N n f := by
  rfl

/-- Applying `AlternatingMap.liftBaseChangeEquiv` to `f` yields `f.liftBaseChange A`. -/
@[simp]
theorem liftBaseChangeEquiv_apply (f : M [⋀^Fin n]→ₗ[R] N) :
    liftBaseChangeEquiv R A M N n f = f.liftBaseChange A := by
  rfl

/-- On pure tensors `i ↦ a i ⊗ₜ m i`, `f.liftBaseChange A` evaluates to `(∏ i, a i) • f m`. -/
@[simp]
theorem liftBaseChange_tmul (f : M [⋀^Fin n]→ₗ[R] N) (a : Fin n → A) (m : Fin n → M) :
    f.liftBaseChange A (fun i ↦ a i ⊗ₜ[R] m i) = (∏ i, a i) • f m := by
  simp [liftBaseChange, liftBaseChangeEquiv]

/-- On unit pure tensors `i ↦ 1 ⊗ₜ m i`, `f.liftBaseChange A` agrees with `f m`. -/
theorem liftBaseChange_one_tmul (f : M [⋀^Fin n]→ₗ[R] N) (m : Fin n → M) :
    f.liftBaseChange A (fun i ↦ 1 ⊗ₜ[R] m i) = f m := by
  simp

/-- The inverse of `AlternatingMap.liftBaseChangeEquiv` restricts an `A`-alternating map on
`A ⊗[R] M` to tuples of unit pure tensors `i ↦ 1 ⊗ₜ v i`. -/
@[simp]
theorem liftBaseChangeEquiv_symm_apply
    (F : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] N) (v : Fin n → M) :
    (liftBaseChangeEquiv R A M N n).symm F v = F (fun i ↦ 1 ⊗ₜ[R] v i) := by
  simp [liftBaseChangeEquiv]

/-- Under `exteriorPower.alternatingMapLinearEquiv`, `f.liftBaseChange A` corresponds to
`(exteriorPower.alternatingMapLinearEquiv f).liftBaseChange A` precomposed with
`(exteriorPower.baseChangeEquiv R M A n).symm`. -/
theorem alternatingMapLinearEquiv_liftBaseChange (f : M [⋀^Fin n]→ₗ[R] N) :
    exteriorPower.alternatingMapLinearEquiv (f.liftBaseChange A) =
      LinearMap.liftBaseChange A (exteriorPower.alternatingMapLinearEquiv f) ∘ₗ
        (exteriorPower.baseChangeEquiv R M A n).symm.toLinearMap := by
  ext x
  simp [liftBaseChange, liftBaseChangeEquiv]

/-- Lifting the zero alternating map yields the zero map on `A ⊗[R] M`. -/
@[simp]
theorem liftBaseChange_zero : (0 : M [⋀^Fin n]→ₗ[R] N).liftBaseChange A = 0 :=
  _root_.map_zero (liftBaseChangeEquiv R A M N n)

/-- `AlternatingMap.liftBaseChange` preserves addition of alternating maps. -/
@[simp]
theorem liftBaseChange_add (f₁ f₂ : M [⋀^Fin n]→ₗ[R] N) :
    (f₁ + f₂).liftBaseChange A = f₁.liftBaseChange A + f₂.liftBaseChange A :=
  map_add (liftBaseChangeEquiv R A M N n) f₁ f₂

/-- `AlternatingMap.liftBaseChange` preserves negation of alternating maps. -/
@[simp]
theorem liftBaseChange_neg (f : M [⋀^Fin n]→ₗ[R] N) :
    (-f).liftBaseChange A = -f.liftBaseChange A :=
  map_neg (liftBaseChangeEquiv R A M N n) f

/-- `AlternatingMap.liftBaseChange` preserves subtraction of alternating maps. -/
@[simp]
theorem liftBaseChange_sub (f₁ f₂ : M [⋀^Fin n]→ₗ[R] N) :
    (f₁ - f₂).liftBaseChange A = f₁.liftBaseChange A - f₂.liftBaseChange A :=
  map_sub (liftBaseChangeEquiv R A M N n) f₁ f₂

/-- `AlternatingMap.liftBaseChange` commutes with `A`-scalar multiplication. -/
@[simp]
theorem liftBaseChange_smul (a : A) (f : M [⋀^Fin n]→ₗ[R] N) :
    (a • f).liftBaseChange A = a • f.liftBaseChange A :=
  map_smul (liftBaseChangeEquiv R A M N n) a f

/-- `AlternatingMap.liftBaseChange` commutes with `R`-scalar multiplication via the scalar tower
`IsScalarTower R A N`. -/
theorem liftBaseChange_smul_of_tower (r : R) (f : M [⋀^Fin n]→ₗ[R] N) :
    (r • f).liftBaseChange A = r • f.liftBaseChange A := by
  rw [← algebraMap_smul A r f, liftBaseChange_smul, algebraMap_smul]

/-- A lifted alternating map `f.liftBaseChange A` vanishes if and only if `f = 0`. -/
@[simp]
theorem liftBaseChange_eq_zero_iff (f : M [⋀^Fin n]→ₗ[R] N) :
    f.liftBaseChange A = 0 ↔ f = 0 :=
  (liftBaseChangeEquiv R A M N n).map_eq_zero_iff

/-- `AlternatingMap.liftBaseChange A` is injective because restricting back to unit pure tensors
recovers the original `R`-alternating map. -/
theorem liftBaseChange_injective :
    Function.Injective
      (liftBaseChange A : (M [⋀^Fin n]→ₗ[R] N) → ((A ⊗[R] M) [⋀^Fin n]→ₗ[A] N)) :=
  (liftBaseChangeEquiv R A M N n).injective

/-- Uniqueness of `AlternatingMap.liftBaseChange`: any `A`-alternating map
`F : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] N` agreeing with `f` on tuples of unit pure tensors
`i ↦ 1 ⊗ₜ m i` equals `f.liftBaseChange A`. -/
theorem liftBaseChange_unique {F : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] N} {f : M [⋀^Fin n]→ₗ[R] N}
    (h : ∀ m : Fin n → M, F (fun i ↦ 1 ⊗ₜ[R] m i) = f m) :
    F = f.liftBaseChange A := by
  apply (liftBaseChangeEquiv R A M N n).symm.injective
  rw [liftBaseChange_def, LinearEquiv.symm_apply_apply]
  ext m
  exact (liftBaseChangeEquiv_symm_apply F m).trans (h m)

/-- An `A`-alternating map `F` on `A ⊗[R] M` equals `f.liftBaseChange A` if and only if
`F (fun i ↦ 1 ⊗ₜ m i) = f m` for all `m : Fin n → M`. -/
theorem eq_liftBaseChange_iff {F : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] N} {f : M [⋀^Fin n]→ₗ[R] N} :
    F = f.liftBaseChange A ↔ ∀ m : Fin n → M, F (fun i ↦ 1 ⊗ₜ[R] m i) = f m :=
  ⟨fun h m ↦ by simp [h], liftBaseChange_unique⟩

/-- Two `A`-alternating maps on `A ⊗[R] M` are equal whenever they agree on all tuples of unit
pure tensors `i ↦ 1 ⊗ₜ m i`. -/
theorem ext_tmul_one {F₁ F₂ : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] N}
    (h : ∀ m : Fin n → M, F₁ (fun i ↦ 1 ⊗ₜ[R] m i) = F₂ (fun i ↦ 1 ⊗ₜ[R] m i)) :
    F₁ = F₂ :=
  (liftBaseChangeEquiv R A M N n).symm.injective <| ext fun m ↦ by simpa using h m

/-- Domain naturality of `AlternatingMap.liftBaseChange` with respect to `R`-linear maps. -/
@[simp]
theorem liftBaseChange_compLinearMap {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M [⋀^Fin n]→ₗ[R] N) (g : M' →ₗ[R] M) :
    (f.liftBaseChange A).compLinearMap (g.baseChange A) = (f.compLinearMap g).liftBaseChange A :=
  liftBaseChange_unique fun m ↦ by simp

/-- Postcomposing `f.liftBaseChange A` with an `A`-linear map `h : N →ₗ[A] N'` agrees with lifting
`(h.restrictScalars R).compAlternatingMap f`. -/
theorem compAlternatingMap_liftBaseChange {N' : Type*} [AddCommGroup N'] [Module R N']
    [Module A N'] [IsScalarTower R A N'] (h : N →ₗ[A] N') (f : M [⋀^Fin n]→ₗ[R] N) :
    h.compAlternatingMap (f.liftBaseChange A) =
      ((h.restrictScalars R).compAlternatingMap f).liftBaseChange A :=
  liftBaseChange_unique fun m ↦ by simp

/-- `AlternatingMap.liftBaseChange` commutes with reindexing arguments along an equivalence
`σ : Fin n ≃ Fin m`. -/
theorem domDomCongr_liftBaseChange {m : ℕ} (σ : Fin n ≃ Fin m) (f : M [⋀^Fin n]→ₗ[R] N) :
    (f.liftBaseChange A).domDomCongr σ = (f.domDomCongr σ).liftBaseChange A :=
  liftBaseChange_unique fun v ↦ by simp [Function.comp_def]

/-- Over the base ring `R` itself, `f.liftBaseChange R` agrees with `f` precomposed with the left
unit isomorphism `TensorProduct.lid R M : R ⊗[R] M ≃ₗ[R] M`. -/
theorem liftBaseChange_self (f : M [⋀^Fin n]→ₗ[R] N) :
    f.liftBaseChange R = f.compLinearMap (TensorProduct.lid R M).toLinearMap :=
  (liftBaseChange_unique fun m ↦ by simp).symm

/-- Pulling `f.liftBaseChange R` back along `(TensorProduct.lid R M).symm` recovers `f`. -/
@[simp]
theorem liftBaseChange_self_compLinearMap_lid_symm (f : M [⋀^Fin n]→ₗ[R] N) :
    (f.liftBaseChange R).compLinearMap (TensorProduct.lid R M).symm.toLinearMap = f := by
  ext m
  simp

end LiftBaseChange

section BaseChange

variable {R : Type*} [CommRing R]
variable {A : Type*} [CommRing A] [Algebra R A]
variable {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
variable {n : ℕ}

variable (A) in
/-- Scalar extension of an `n`-ary `R`-alternating map `f : M [⋀^Fin n]→ₗ[R] P` along a
commutative `R`-algebra `A`, producing an `A`-alternating map
`(A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] P)`. -/
noncomputable def baseChange (f : M [⋀^Fin n]→ₗ[R] P) :
    (A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] P) :=
  liftBaseChange A ((TensorProduct.mk R A P 1).compAlternatingMap f)

/-- Explicit definition of `AlternatingMap.baseChange` via `AlternatingMap.liftBaseChange` and
`TensorProduct.mk R A P 1`. -/
theorem baseChange_def (f : M [⋀^Fin n]→ₗ[R] P) :
    f.baseChange A = liftBaseChange A ((TensorProduct.mk R A P 1).compAlternatingMap f) := by
  rfl

/-- On pure tensors `i ↦ a i ⊗ₜ m i`, `f.baseChange A` evaluates to `(∏ i, a i) ⊗ₜ f m`. -/
@[simp]
theorem baseChange_tmul (f : M [⋀^Fin n]→ₗ[R] P) (a : Fin n → A) (m : Fin n → M) :
    f.baseChange A (fun i ↦ a i ⊗ₜ[R] m i) = (∏ i, a i) ⊗ₜ[R] f m := by
  simp [baseChange, TensorProduct.smul_tmul']

/-- On unit pure tensors `i ↦ 1 ⊗ₜ m i`, `f.baseChange A` evaluates to `1 ⊗ₜ f m`. -/
theorem baseChange_one_tmul (f : M [⋀^Fin n]→ₗ[R] P) (m : Fin n → M) :
    f.baseChange A (fun i ↦ 1 ⊗ₜ[R] m i) = 1 ⊗ₜ[R] f m := by
  simp

/-- Uniqueness of `AlternatingMap.baseChange`: any `A`-alternating map
`F : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] P)` sending `i ↦ 1 ⊗ₜ m i` to `1 ⊗ₜ f m` equals
`f.baseChange A`. -/
theorem baseChange_unique {F : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] P)} {f : M [⋀^Fin n]→ₗ[R] P}
    (h : ∀ m : Fin n → M, F (fun i ↦ 1 ⊗ₜ[R] m i) = 1 ⊗ₜ[R] f m) :
    F = f.baseChange A :=
  liftBaseChange_unique h

/-- An `A`-alternating map `F : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] P)` equals `f.baseChange A` if
and only if `F (fun i ↦ 1 ⊗ₜ m i) = 1 ⊗ₜ f m` for all `m : Fin n → M`. -/
theorem eq_baseChange_iff {F : (A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] P)} {f : M [⋀^Fin n]→ₗ[R] P} :
    F = f.baseChange A ↔ ∀ m : Fin n → M, F (fun i ↦ 1 ⊗ₜ[R] m i) = 1 ⊗ₜ[R] f m :=
  ⟨fun h m ↦ by simp [h], baseChange_unique⟩

/-- Scalar extension of the zero alternating map is zero. -/
@[simp]
theorem baseChange_zero : (0 : M [⋀^Fin n]→ₗ[R] P).baseChange A = 0 := by
  simp [baseChange]

/-- Scalar extension preserves addition of alternating maps. -/
@[simp]
theorem baseChange_add (f₁ f₂ : M [⋀^Fin n]→ₗ[R] P) :
    (f₁ + f₂).baseChange A = f₁.baseChange A + f₂.baseChange A := by
  simp [baseChange]

/-- Scalar extension preserves negation of alternating maps. -/
@[simp]
theorem baseChange_neg (f : M [⋀^Fin n]→ₗ[R] P) :
    (-f).baseChange A = -f.baseChange A :=
  ext_tmul_one fun m ↦ by simp [TensorProduct.tmul_neg]

/-- Scalar extension preserves subtraction of alternating maps. -/
@[simp]
theorem baseChange_sub (f₁ f₂ : M [⋀^Fin n]→ₗ[R] P) :
    (f₁ - f₂).baseChange A = f₁.baseChange A - f₂.baseChange A :=
  ext_tmul_one fun m ↦ by simp [TensorProduct.tmul_sub]

/-- Scalar extension commutes with `R`-scalar multiplication. -/
@[simp]
theorem baseChange_smul (r : R) (f : M [⋀^Fin n]→ₗ[R] P) :
    (r • f).baseChange A = r • f.baseChange A :=
  ext_tmul_one fun m ↦ by simp [TensorProduct.tmul_smul]

variable (R A M P n) in
/-- `AlternatingMap.baseChange` bundled as an `R`-linear map from `M [⋀^Fin n]→ₗ[R] P` to
`(A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] P)`. -/
noncomputable def baseChangeLinearMap :
    (M [⋀^Fin n]→ₗ[R] P) →ₗ[R] ((A ⊗[R] M) [⋀^Fin n]→ₗ[A] (A ⊗[R] P)) where
  toFun := baseChange A
  map_add' := baseChange_add
  map_smul' := baseChange_smul

/-- Applying `AlternatingMap.baseChangeLinearMap` to `f` yields `f.baseChange A`. -/
@[simp]
theorem baseChangeLinearMap_apply (f : M [⋀^Fin n]→ₗ[R] P) :
    baseChangeLinearMap R A M P n f = f.baseChange A := by
  rfl

/-- Domain functoriality: scalar extension of alternating maps commutes with scalar extension of
`R`-linear precomposition maps. -/
@[simp]
theorem baseChange_compLinearMap {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : M [⋀^Fin n]→ₗ[R] P) (g : M' →ₗ[R] M) :
    (f.baseChange A).compLinearMap (g.baseChange A) = (f.compLinearMap g).baseChange A :=
  ext_tmul_one fun m ↦ by simp

/-- Codomain functoriality: scalar extension of alternating maps commutes with scalar extension of
`R`-linear postcomposition maps. -/
@[simp]
theorem baseChange_compAlternatingMap {P' : Type*} [AddCommGroup P'] [Module R P']
    (h : P →ₗ[R] P') (f : M [⋀^Fin n]→ₗ[R] P) :
    (h.baseChange A).compAlternatingMap (f.baseChange A) = (h.compAlternatingMap f).baseChange A :=
  ext_tmul_one fun m ↦ by simp

/-- `AlternatingMap.baseChange` commutes with reindexing arguments along `σ : Fin n ≃ Fin m`. -/
theorem domDomCongr_baseChange {m : ℕ} (σ : Fin n ≃ Fin m) (f : M [⋀^Fin n]→ₗ[R] P) :
    (f.baseChange A).domDomCongr σ = (f.domDomCongr σ).baseChange A :=
  ext_tmul_one fun v ↦ by simp [Function.comp_def]

/-- The inverse exterior-power comparison `(exteriorPower.baseChangeEquiv R M A n).symm` carries the
universal `A`-alternating map `exteriorPower.ιMulti A n` to `(exteriorPower.ιMulti R n).baseChange
A`. -/
theorem baseChangeEquiv_symm_compAlternatingMap_ιMulti :
    (exteriorPower.baseChangeEquiv R M A n).symm.toLinearMap.compAlternatingMap
      (exteriorPower.ιMulti A n (M := A ⊗[R] M)) =
        (exteriorPower.ιMulti R n (M := M)).baseChange A :=
  baseChange_unique fun m ↦ by simp

/-- Under `exteriorPower.alternatingMapLinearEquiv`, `f.baseChange A` corresponds to the base
change `(exteriorPower.alternatingMapLinearEquiv f).baseChange A` precomposed with
`(exteriorPower.baseChangeEquiv R M A n).symm`. -/
theorem alternatingMapLinearEquiv_baseChange (f : M [⋀^Fin n]→ₗ[R] P) :
    exteriorPower.alternatingMapLinearEquiv (f.baseChange A) =
      (exteriorPower.alternatingMapLinearEquiv f).baseChange A ∘ₗ
        (exteriorPower.baseChangeEquiv R M A n).symm.toLinearMap := by
  have hmap :
      (exteriorPower.alternatingMapLinearEquiv f).baseChange A =
        LinearMap.liftBaseChange A
          (TensorProduct.mk R A P 1 ∘ₗ exteriorPower.alternatingMapLinearEquiv f) := by
    ext x
    simp
  rw [baseChange_def, alternatingMapLinearEquiv_liftBaseChange,
    exteriorPower.alternatingMapLinearEquiv_comp, hmap]

/-- Factorization of lifted base change: for an `A`-module codomain `N`, `f.liftBaseChange A`
factors as `f.baseChange A` followed by the `A`-scalar multiplication map
`LinearMap.liftBaseChange A LinearMap.id : A ⊗[R] N →ₗ[A] N`. -/
theorem liftBaseChange_id_compAlternatingMap_baseChange {N : Type*} [AddCommGroup N] [Module R N]
    [Module A N] [IsScalarTower R A N] (f : M [⋀^Fin n]→ₗ[R] N) :
    (LinearMap.liftBaseChange A LinearMap.id).compAlternatingMap (f.baseChange A) =
      f.liftBaseChange A :=
  liftBaseChange_unique fun m ↦ by simp

/-- Base-ring identity comparison: `f.baseChange R` intertwines the left-unit isomorphisms
`TensorProduct.lid R M` and `TensorProduct.lid R P`. -/
theorem lid_compAlternatingMap_baseChange_self (f : M [⋀^Fin n]→ₗ[R] P) :
    (TensorProduct.lid R P).toLinearMap.compAlternatingMap (f.baseChange R) =
      f.compLinearMap (TensorProduct.lid R M).toLinearMap :=
  ext_tmul_one fun m ↦ by simp

/-- Explicit formula for `f.baseChange R` over the base ring `R` via `TensorProduct.lid R M` and
`(TensorProduct.lid R P).symm`. -/
theorem baseChange_self (f : M [⋀^Fin n]→ₗ[R] P) :
    f.baseChange R =
      (TensorProduct.lid R P).symm.toLinearMap.compAlternatingMap
        (f.compLinearMap (TensorProduct.lid R M).toLinearMap) :=
  (baseChange_unique fun m ↦ by simp).symm

end BaseChange

section CurryAndDet

variable {R : Type*} [CommRing R]
variable {A : Type*} [CommRing A] [Algebra R A]
variable {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  [AddCommGroup P] [Module R P]
variable {n : ℕ}

/-- Interior product of `f.liftBaseChange A` with a pure tensor `a ⊗ₜ m` equals `a` times the
lifted base change of `f.curryLeft m`. -/
@[simp]
theorem curryLeft_liftBaseChange_tmul (f : M [⋀^Fin (n + 1)]→ₗ[R] N) (a : A) (m : M) :
    (f.liftBaseChange A).curryLeft (a ⊗ₜ[R] m) = a • (f.curryLeft m).liftBaseChange A := by
  rw [← liftBaseChange_smul]
  refine liftBaseChange_unique fun v ↦ ?_
  have hcons :
      Matrix.vecCons (a ⊗ₜ[R] m) (fun i ↦ (1 : A) ⊗ₜ[R] v i) =
        fun j ↦ Matrix.vecCons a (fun _ ↦ (1 : A)) j ⊗ₜ[R] Matrix.vecCons m v j := by
    ext j
    cases j using Fin.cases <;> rfl
  rw [curryLeft_apply_apply, hcons, liftBaseChange_tmul, Fin.prod_univ_succ]
  simp

/-- Interior product of `f.liftBaseChange A` with `1 ⊗ₜ m` equals
`(f.curryLeft m).liftBaseChange A`. -/
theorem curryLeft_liftBaseChange_one_tmul (f : M [⋀^Fin (n + 1)]→ₗ[R] N) (m : M) :
    (f.liftBaseChange A).curryLeft (1 ⊗ₜ[R] m) = (f.curryLeft m).liftBaseChange A := by
  simp

/-- Interior product of `f.baseChange A` with a pure tensor `a ⊗ₜ m` equals `a` times the scalar
extension `(f.curryLeft m).baseChange A`. -/
@[simp]
theorem curryLeft_baseChange_tmul (f : M [⋀^Fin (n + 1)]→ₗ[R] P) (a : A) (m : M) :
    (f.baseChange A).curryLeft (a ⊗ₜ[R] m) = a • (f.curryLeft m).baseChange A := by
  rw [baseChange_def, curryLeft_liftBaseChange_tmul, curryLeft_compAlternatingMap,
    ← baseChange_def]

/-- Interior product of `f.baseChange A` with `1 ⊗ₜ m` equals `(f.curryLeft m).baseChange A`. -/
theorem curryLeft_baseChange_one_tmul (f : M [⋀^Fin (n + 1)]→ₗ[R] P) (m : M) :
    (f.baseChange A).curryLeft (1 ⊗ₜ[R] m) = (f.curryLeft m).baseChange A := by
  simp

/-- Lifting the scalar-valued basis determinant `b.det` of `b : Module.Basis (Fin n) R M` along
`Algebra.linearMap R A` yields the determinant `(b.baseChange A).det` of the base-changed
`A`-basis. -/
theorem liftBaseChange_algebraMap_compAlternatingMap_det (b : Module.Basis (Fin n) R M) :
    liftBaseChange A ((Algebra.linearMap R A).compAlternatingMap b.det) =
      (b.baseChange A).det := by
  set F := liftBaseChange A ((Algebra.linearMap R A).compAlternatingMap b.det)
  rw [F.eq_smul_basis_det (b.baseChange A)]
  have hval : F (b.baseChange A) = 1 := by
    have hb : (b.baseChange A : Fin n → A ⊗[R] M) = fun i ↦ 1 ⊗ₜ[R] b i := by
      ext i
      exact b.baseChange_apply A i
    rw [hb]
    simp [F, b.det_self]
  rw [hval, one_smul]

/-- Postcomposing `b.det.baseChange A` with the canonical `A`-algebra right-unit isomorphism
`Algebra.TensorProduct.rid R A A : A ⊗[R] R ≃ₐ[A] A` recovers `(b.baseChange A).det`. -/
theorem rid_compAlternatingMap_det_baseChange (b : Module.Basis (Fin n) R M) :
    (Algebra.TensorProduct.rid R A A).toLinearMap.compAlternatingMap (b.det.baseChange A) =
      (b.baseChange A).det := by
  rw [← liftBaseChange_algebraMap_compAlternatingMap_det (A := A) b]
  refine liftBaseChange_unique fun m ↦ ?_
  simp [Algebra.algebraMap_eq_smul_one]

/-- Postcomposing `b.det.baseChange A` with the module right-unit `A`-linear equivalence
`TensorProduct.AlgebraTensorModule.rid R A A : A ⊗[R] R ≃ₗ[A] A` recovers `(b.baseChange A).det`. -/
theorem algebraTensorModule_rid_compAlternatingMap_det_baseChange
    (b : Module.Basis (Fin n) R M) :
    (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap.compAlternatingMap
      (b.det.baseChange A) = (b.baseChange A).det := by
  rw [← liftBaseChange_algebraMap_compAlternatingMap_det (A := A) b]
  refine liftBaseChange_unique fun m ↦ ?_
  simp [Algebra.algebraMap_eq_smul_one]

/-- On pure tensors `i ↦ a i ⊗ₜ m i`, the determinant `(b.baseChange A).det` of a base-changed
basis evaluates to `(∏ i, a i) * algebraMap R A (b.det m)`. -/
theorem baseChange_det_tmul (b : Module.Basis (Fin n) R M) (a : Fin n → A) (m : Fin n → M) :
    (b.baseChange A).det (fun i ↦ a i ⊗ₜ[R] m i) = (∏ i, a i) * algebraMap R A (b.det m) := by
  rw [← liftBaseChange_algebraMap_compAlternatingMap_det (A := A) b, liftBaseChange_tmul]
  simp

end CurryAndDet

section Witnesses

/-- Non-vacuity witness: extending the 2D integer determinant on `ℤ × ℤ` along `Polynomial ℤ` via
`AlternatingMap.liftBaseChange` yields a nonzero `Polynomial ℤ`-alternating map taking the value
`Polynomial.X * (Polynomial.X + 1)` on `(X ⊗ₜ (1, 0), (X + 1) ⊗ₜ (0, 1))`. -/
theorem exists_liftBaseChange_ne_zero :
    ∃ f : (ℤ × ℤ) [⋀^Fin 2]→ₗ[ℤ] Polynomial ℤ,
      f.liftBaseChange (Polynomial ℤ)
        ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
          (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
          Polynomial.X * (Polynomial.X + 1) ∧
        f.liftBaseChange (Polynomial ℤ) ≠ 0 := by
  let b : Module.Basis (Fin 2) ℤ (ℤ × ℤ) :=
    (Pi.basisFun ℤ (Fin 2)).map (LinearEquiv.finTwoArrow ℤ ℤ)
  let f : (ℤ × ℤ) [⋀^Fin 2]→ₗ[ℤ] Polynomial ℤ :=
    (Algebra.linearMap ℤ (Polynomial ℤ)).compAlternatingMap b.det
  let a : Fin 2 → Polynomial ℤ := ![Polynomial.X, Polynomial.X + 1]
  have hvec :
      ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
          (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
        fun i ↦ a i ⊗ₜ[ℤ] b i := by
    ext i
    fin_cases i <;> simp [a, b]
  have hval :
      f.liftBaseChange (Polynomial ℤ)
        ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
          (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
        Polynomial.X * (Polynomial.X + 1) := by
    rw [hvec, liftBaseChange_tmul]
    simp [a, f, b.det_self, Fin.prod_univ_two]
  refine ⟨f, hval, fun hzero ↦ ?_⟩
  rw [hzero, zero_apply] at hval
  have heval := congrArg (Polynomial.eval 1) hval
  norm_num at heval

/-- Non-vacuity witness: extending the 2D integer determinant on `ℤ × ℤ` along `Polynomial ℤ` via
`AlternatingMap.baseChange` yields a nonzero `Polynomial ℤ`-alternating map taking the value
`(Polynomial.X * (Polynomial.X + 1)) ⊗ₜ 1` on `(X ⊗ₜ (1, 0), (X + 1) ⊗ₜ (0, 1))`. -/
theorem exists_baseChange_ne_zero :
    ∃ d : (ℤ × ℤ) [⋀^Fin 2]→ₗ[ℤ] ℤ,
      d.baseChange (Polynomial ℤ)
        ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
          (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
          (Polynomial.X * (Polynomial.X + 1)) ⊗ₜ[ℤ] (1 : ℤ) ∧
        d.baseChange (Polynomial ℤ) ≠ 0 := by
  let b : Module.Basis (Fin 2) ℤ (ℤ × ℤ) :=
    (Pi.basisFun ℤ (Fin 2)).map (LinearEquiv.finTwoArrow ℤ ℤ)
  let a : Fin 2 → Polynomial ℤ := ![Polynomial.X, Polynomial.X + 1]
  have hvec :
      ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
          (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
        fun i ↦ a i ⊗ₜ[ℤ] b i := by
    ext i
    fin_cases i <;> simp [a, b]
  have hval :
      b.det.baseChange (Polynomial ℤ)
        ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
          (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
        (Polynomial.X * (Polynomial.X + 1)) ⊗ₜ[ℤ] (1 : ℤ) := by
    rw [hvec, baseChange_tmul]
    simp [a, b.det_self, Fin.prod_univ_two]
  refine ⟨b.det, hval, fun hzero ↦ ?_⟩
  rw [hzero, zero_apply] at hval
  have hrid :=
    congrArg (Algebra.TensorProduct.rid ℤ (Polynomial ℤ) (Polynomial ℤ)).toLinearMap hval
  rw [_root_.map_zero, AlgEquiv.toLinearMap_apply, Algebra.TensorProduct.rid_tmul, one_smul]
    at hrid
  have heval := congrArg (Polynomial.eval 1) hrid
  norm_num at heval

end Witnesses

end AlternatingMap
