module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.PiTensorProduct.Equiv
public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul

import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Factorwise Morphisms, Equivariance, and Low-Arity Bridges for Indexed Algebra Tensor Products

For a commutative semiring `R` and an arbitrary index type `ι`, this module upgrades Mathlib's
linear factorwise map `PiTensorProduct.map` and congruence `PiTensorProduct.congr` to `R`-algebra
homomorphisms (`PaperLib.PiTensorProduct.mapAlgHom`) and complements `PiTensorProduct.congrAlgEquiv`
from `TauCeti.RingTheory.PiTensorProduct.Equiv` on indexed algebra tensor products `⨂[R] i, A i`.
Specializing to constant families yields the diagonal tensor-power extensions
`PaperLib.AlgHom.piTensor`, `PaperLib.AlgEquiv.piTensor`, and the automorphism-group homomorphism
`PaperLib.AlgEquiv.piTensorHom`. All results are proved unconditionally under standard Lean axioms.

We establish functoriality, pure-tensor and factor-inclusion evaluation laws, naturality under
`PiTensorProduct.reindexAlgEquiv`, symmetric-group equivariance with `PiTensorProduct.permAlgEquiv`,
compatibility with `PiTensorProduct.mulAlgHom` on finite tensor powers of commutative algebras, and
explicit low-arity algebra equivalences (`PaperLib.PiTensorProduct.uniqueAlgEquiv`,
`PaperLib.PiTensorProduct.uniqueConstAlgEquiv`, `PaperLib.PiTensorProduct.finTwoAlgEquiv`, and
`PaperLib.PiTensorProduct.finThreeAlgEquiv`) identifying indexed tensor products over singleton,
`Fin 2`, and `Fin 3` index types with `A default`, `A 0 ⊗[R] A 1`, and `A 0 ⊗[R] (A 1 ⊗[R] A 2)`.

## Main definitions

- `PaperLib.PiTensorProduct.mapAlgHom`: factorwise `R`-algebra homomorphism
  `(⨂[R] i, A i) →ₐ[R] ⨂[R] i, B i` induced by `f : ∀ i, A i →ₐ[R] B i` (with
  `PiTensorProduct.congrAlgEquiv` imported from `TauCeti.RingTheory.PiTensorProduct.Equiv`).
- `PaperLib.AlgHom.piTensor`, `PaperLib.AlgEquiv.piTensor`, `PaperLib.AlgEquiv.piTensorHom`:
  diagonal indexed tensor-power extensions of algebra morphisms and equivalences, bundled as an
  automorphism-group homomorphism.
- `PaperLib.PiTensorProduct.uniqueAlgEquiv`, `PaperLib.PiTensorProduct.uniqueConstAlgEquiv`,
  `PaperLib.PiTensorProduct.finTwoAlgEquiv`, `PaperLib.PiTensorProduct.finThreeAlgEquiv`:
  canonical `R`-algebra equivalences for `[Unique ι]`, `Fin 2`, and `Fin 3` index types.

## Main results

- `PaperLib.PiTensorProduct.mapAlgHom_id`, `PaperLib.PiTensorProduct.mapAlgHom_comp`,
  `PaperLib.PiTensorProduct.congrAlgEquiv_symm`, `PaperLib.PiTensorProduct.congrAlgEquiv_trans`,
  `PaperLib.AlgEquiv.piTensor_pow`, `PaperLib.AlgEquiv.piTensor_zpow`: functoriality and
  automorphism-group power laws.
- `PaperLib.PiTensorProduct.reindexAlgEquiv_comp_mapAlgHom`,
  `PaperLib.PiTensorProduct.permAlgEquiv_comp_piTensor`,
  `PaperLib.AlgEquiv.commute_permAlgEquiv_piTensor`,
  `PaperLib.PiTensorProduct.mulAlgHom_comp_piTensor`: naturality, `Equiv.Perm ι`-equivariance, and
  commutative multiplication bridges.
- `PaperLib.PiTensorProduct.uniqueAlgEquiv_comp_mapAlgHom`,
  `PaperLib.PiTensorProduct.finTwoAlgEquiv_comp_mapAlgHom`,
  `PaperLib.PiTensorProduct.finThreeAlgEquiv_comp_mapAlgHom`: naturality of low-arity bridges.
- `PaperLib.AlgEquiv.exists_nontrivial_piTensor_fin_two_ne_one`: non-vacuity witness exhibiting an
  automorphism `S : Polynomial ℤ ≃ₐ[ℤ] Polynomial ℤ` with
  `PaperLib.AlgEquiv.piTensor (Fin 2) S ≠ 1`.

## References

* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.
* [S. Lang, *Algebra*][lang-2002] (2002), Springer, New York, doi:10.1007/978-1-4613-0041-0.

## Tags

tensor product, indexed tensor product, algebra homomorphism, algebra equivalence, equivariance
-/

public section

open scoped TensorProduct

namespace PaperLib.PiTensorProduct

open _root_.PiTensorProduct

section FactorwiseMaps

variable {R ι : Type*} [CommSemiring R]

section MapAlgHom

variable {A B C : ι → Type*}
  [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
  [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
  [∀ i, Semiring (C i)] [∀ i, Algebra R (C i)]

/-- Factorwise `R`-algebra homomorphism `(⨂[R] i, A i) →ₐ[R] ⨂[R] i, B i` induced by a family of
`R`-algebra homomorphisms `f : ∀ i, A i →ₐ[R] B i`, sending `⨂ₜ[R] i, x i` to
`⨂ₜ[R] i, f i (x i)`. -/
@[expose]
def mapAlgHom (f : ∀ i, A i →ₐ[R] B i) : (⨂[R] i, A i) →ₐ[R] ⨂[R] i, B i :=
  liftAlgHom ((tprod R).compLinearMap fun i ↦ (f i).toLinearMap)
    (by
      simp only [MultilinearMap.compLinearMap_apply, AlgHom.toLinearMap_apply, Pi.one_apply,
        map_one]
      rfl)
    (fun x y ↦ by
      simp only [MultilinearMap.compLinearMap_apply, AlgHom.toLinearMap_apply, Pi.mul_apply,
        map_mul]
      exact (tprodMonoidHom R).map_mul (fun i ↦ f i (x i)) (fun i ↦ f i (y i)))

/-- Defining formula for `PaperLib.PiTensorProduct.mapAlgHom` via `PiTensorProduct.liftAlgHom`. -/
theorem mapAlgHom_def (f : ∀ i, A i →ₐ[R] B i) :
    mapAlgHom f =
      liftAlgHom ((tprod R).compLinearMap fun i ↦ (f i).toLinearMap)
        (by
          simp only [MultilinearMap.compLinearMap_apply, AlgHom.toLinearMap_apply, Pi.one_apply,
            map_one]
          rfl)
        (fun x y ↦ by
          simp only [MultilinearMap.compLinearMap_apply, AlgHom.toLinearMap_apply, Pi.mul_apply,
            map_mul]
          exact (tprodMonoidHom R).map_mul (fun i ↦ f i (x i)) (fun i ↦ f i (y i))) :=
  rfl

/-- The underlying `R`-linear map of `PaperLib.PiTensorProduct.mapAlgHom` coincides with
`PiTensorProduct.map` on the underlying linear maps. -/
@[simp, grind =]
theorem toLinearMap_mapAlgHom (f : ∀ i, A i →ₐ[R] B i) :
    (mapAlgHom f).toLinearMap = _root_.PiTensorProduct.map fun i ↦ (f i).toLinearMap :=
  rfl

/-- Evaluation of `PaperLib.PiTensorProduct.mapAlgHom` agrees with `PiTensorProduct.map` on
underlying linear maps. -/
theorem mapAlgHom_apply (f : ∀ i, A i →ₐ[R] B i) (x : ⨂[R] i, A i) :
    mapAlgHom f x = _root_.PiTensorProduct.map (fun i ↦ (f i).toLinearMap) x :=
  rfl

/-- Evaluating `PaperLib.PiTensorProduct.mapAlgHom` on a pure tensor `tprod R x` applies `f i`
coordinatewise. -/
@[simp, grind =]
theorem mapAlgHom_tprod (f : ∀ i, A i →ₐ[R] B i) (x : ∀ i, A i) :
    mapAlgHom f (tprod R x) = tprod R fun i ↦ f i (x i) :=
  map_tprod (fun i ↦ (f i).toLinearMap) x

/-- Pre-simp compatibility of `PaperLib.PiTensorProduct.mapAlgHom` with
`PiTensorProduct.singleAlgHom` on elements (`simp↓` fires before `singleAlgHom_apply`). -/
@[simp↓, grind =]
theorem mapAlgHom_singleAlgHom [DecidableEq ι] (f : ∀ i, A i →ₐ[R] B i) (i : ι) (a : A i) :
    mapAlgHom f (singleAlgHom i a) = singleAlgHom i (f i a) := by
  rw [singleAlgHom_apply, singleAlgHom_apply, mapAlgHom_tprod]
  congr 1
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.mulSingle_eq_of_ne h]

/-- Composing `PaperLib.PiTensorProduct.mapAlgHom` with `PiTensorProduct.singleAlgHom` intertwines
the `i`-th factor morphism `f i`. -/
@[simp, grind =]
theorem mapAlgHom_comp_singleAlgHom [DecidableEq ι] (f : ∀ i, A i →ₐ[R] B i) (i : ι) :
    (mapAlgHom f).comp (singleAlgHom i) = (singleAlgHom i).comp (f i) :=
  AlgHom.ext (mapAlgHom_singleAlgHom f i)

/-- Factorwise identity homomorphisms induce the identity `R`-algebra homomorphism on
`⨂[R] i, A i`. -/
@[simp, grind =]
theorem mapAlgHom_id :
    mapAlgHom (fun i ↦ AlgHom.id R (A i)) = AlgHom.id R (⨂[R] i, A i) :=
  AlgHom.toLinearMap_injective _root_.PiTensorProduct.map_id

/-- Pointwise evaluation of `PaperLib.PiTensorProduct.mapAlgHom` on identity homomorphisms acts as
the identity. -/
theorem mapAlgHom_id_apply (x : ⨂[R] i, A i) :
    mapAlgHom (fun i ↦ AlgHom.id R (A i)) x = x :=
  DFunLike.congr_fun mapAlgHom_id x

/-- Composition of two `PaperLib.PiTensorProduct.mapAlgHom` morphisms equals `mapAlgHom` of the
factorwise composites. -/
@[simp, grind =]
theorem mapAlgHom_comp (g : ∀ i, B i →ₐ[R] C i) (f : ∀ i, A i →ₐ[R] B i) :
    (mapAlgHom g).comp (mapAlgHom f) = mapAlgHom fun i ↦ (g i).comp (f i) :=
  AlgHom.toLinearMap_injective
    (_root_.PiTensorProduct.map_comp (fun i ↦ (g i).toLinearMap)
      (fun i ↦ (f i).toLinearMap)).symm

/-- Pointwise evaluation of the composite of two `PaperLib.PiTensorProduct.mapAlgHom` morphisms
equals `mapAlgHom` of the factorwise composites. -/
theorem mapAlgHom_comp_apply (g : ∀ i, B i →ₐ[R] C i) (f : ∀ i, A i →ₐ[R] B i)
    (x : ⨂[R] i, A i) :
    mapAlgHom g (mapAlgHom f x) = mapAlgHom (fun i ↦ (g i).comp (f i)) x :=
  DFunLike.congr_fun (mapAlgHom_comp g f) x

end MapAlgHom

section CongrAlgEquiv

variable {A B C : ι → Type*}
  [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
  [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
  [∀ i, Semiring (C i)] [∀ i, Algebra R (C i)]

/-- Coercing `PiTensorProduct.congrAlgEquiv` to an `R`-algebra homomorphism yields
`PaperLib.PiTensorProduct.mapAlgHom` on the underlying homomorphisms. -/
@[simp, grind =]
theorem toAlgHom_congrAlgEquiv (e : ∀ i, A i ≃ₐ[R] B i) :
    (congrAlgEquiv e).toAlgHom = mapAlgHom fun i ↦ (e i).toAlgHom := by
  apply AlgHom.toLinearMap_injective
  ext x
  simp

/-- Defining formula for `PiTensorProduct.congrAlgEquiv` in terms of
`PaperLib.PiTensorProduct.mapAlgHom`. -/
theorem congrAlgEquiv_def (e : ∀ i, A i ≃ₐ[R] B i) :
    congrAlgEquiv e =
      AlgEquiv.ofAlgHom
        (mapAlgHom fun i ↦ (e i).toAlgHom)
        (mapAlgHom fun i ↦ (e i).symm.toAlgHom)
        (by
          rw [mapAlgHom_comp]
          convert mapAlgHom_id (R := R) (A := B) with i
          ext b
          exact (e i).apply_symm_apply b)
        (by
          rw [mapAlgHom_comp]
          convert mapAlgHom_id (R := R) (A := A) with i
          ext a
          exact (e i).symm_apply_apply a) :=
  AlgEquiv.coe_toAlgHom_injective (toAlgHom_congrAlgEquiv e)

/-- Applying `PiTensorProduct.congrAlgEquiv` agrees with `PaperLib.PiTensorProduct.mapAlgHom`. -/
theorem congrAlgEquiv_apply (e : ∀ i, A i ≃ₐ[R] B i) (x : ⨂[R] i, A i) :
    congrAlgEquiv e x = mapAlgHom (fun i ↦ (e i).toAlgHom) x :=
  DFunLike.congr_fun (toAlgHom_congrAlgEquiv e) x

/-- Coercing `PiTensorProduct.congrAlgEquiv` to an `R`-linear equivalence yields
`PiTensorProduct.congr` on the underlying linear equivalences. -/
@[grind =]
theorem toLinearEquiv_congrAlgEquiv (e : ∀ i, A i ≃ₐ[R] B i) :
    (congrAlgEquiv e).toLinearEquiv = _root_.PiTensorProduct.congr fun i ↦ (e i).toLinearEquiv :=
  congrAlgEquiv_toLinearEquiv e

/-- The inverse of `PiTensorProduct.congrAlgEquiv` is `congrAlgEquiv` of the factorwise
inverses. -/
@[simp, grind =]
theorem congrAlgEquiv_symm (e : ∀ i, A i ≃ₐ[R] B i) :
    (congrAlgEquiv e).symm = congrAlgEquiv fun i ↦ (e i).symm := by
  apply AlgEquiv.coe_toAlgHom_injective
  rw [toAlgHom_congrAlgEquiv]
  apply AlgHom.toLinearMap_injective
  ext x
  simp

/-- Evaluating the inverse of `PiTensorProduct.congrAlgEquiv` on a pure tensor `tprod R y`
applies `(e i).symm` coordinatewise. -/
@[grind =]
theorem congrAlgEquiv_symm_tprod (e : ∀ i, A i ≃ₐ[R] B i) (y : ∀ i, B i) :
    (congrAlgEquiv e).symm (tprod R y) = tprod R fun i ↦ (e i).symm (y i) := by
  rw [congrAlgEquiv_symm, congrAlgEquiv_tprod]

/-- Factorwise reflexivity equivalences induce `AlgEquiv.refl` on `⨂[R] i, A i`. -/
@[simp, grind =]
theorem congrAlgEquiv_refl :
    congrAlgEquiv (fun i ↦ AlgEquiv.refl (R := R) (A₁ := A i)) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective ((toAlgHom_congrAlgEquiv _).trans mapAlgHom_id)

/-- Transitivity of two `PiTensorProduct.congrAlgEquiv` equivalences equals `congrAlgEquiv` of
the factorwise compositions. -/
@[simp, grind =]
theorem congrAlgEquiv_trans (e₁ : ∀ i, A i ≃ₐ[R] B i) (e₂ : ∀ i, B i ≃ₐ[R] C i) :
    (congrAlgEquiv e₁).trans (congrAlgEquiv e₂) = congrAlgEquiv fun i ↦ (e₁ i).trans (e₂ i) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.toLinearMap_injective
  ext x
  simp

end CongrAlgEquiv

end FactorwiseMaps

end PaperLib.PiTensorProduct

namespace PaperLib.AlgHom

section PiTensor

variable {R : Type*} [CommSemiring R] (ι : Type*)
  {U V W : Type*} [Semiring U] [Algebra R U] [Semiring V] [Algebra R V] [Semiring W] [Algebra R W]

/-- Diagonal indexed tensor-power extension `(⨂[R] _ : ι, V) →ₐ[R] ⨂[R] _ : ι, W` of an
`R`-algebra homomorphism `f : V →ₐ[R] W`. -/
@[expose]
def piTensor (f : V →ₐ[R] W) : (⨂[R] _ : ι, V) →ₐ[R] ⨂[R] _ : ι, W :=
  PaperLib.PiTensorProduct.mapAlgHom fun _ ↦ f

variable {ι}

/-- Defining equation for `PaperLib.AlgHom.piTensor` via `PaperLib.PiTensorProduct.mapAlgHom`. -/
theorem piTensor_def (f : V →ₐ[R] W) :
    piTensor ι f = PaperLib.PiTensorProduct.mapAlgHom fun _ ↦ f :=
  rfl

/-- Pointwise evaluation of `PaperLib.AlgHom.piTensor` via `PaperLib.PiTensorProduct.mapAlgHom`. -/
theorem piTensor_apply (f : V →ₐ[R] W) (x : ⨂[R] _ : ι, V) :
    piTensor ι f x = PaperLib.PiTensorProduct.mapAlgHom (fun _ ↦ f) x :=
  rfl

/-- The underlying `R`-linear map of `PaperLib.AlgHom.piTensor` coincides with the diagonal
`PiTensorProduct.map` of `f.toLinearMap`. -/
@[simp, grind =]
theorem toLinearMap_piTensor (f : V →ₐ[R] W) :
    (piTensor ι f).toLinearMap = _root_.PiTensorProduct.map fun _ ↦ f.toLinearMap :=
  rfl

/-- Evaluating `PaperLib.AlgHom.piTensor` on a pure tensor `tprod R x` applies `f` to every
factor. -/
@[simp, grind =]
theorem piTensor_tprod (f : V →ₐ[R] W) (x : ι → V) :
    piTensor ι f (_root_.PiTensorProduct.tprod R x) =
      _root_.PiTensorProduct.tprod R fun i ↦ f (x i) :=
  PaperLib.PiTensorProduct.mapAlgHom_tprod (fun _ ↦ f) x

/-- Pre-simp compatibility of `PaperLib.AlgHom.piTensor` with `PiTensorProduct.singleAlgHom` on
elements (`simp↓` fires before `singleAlgHom_apply`). -/
@[simp↓, grind =]
theorem piTensor_singleAlgHom [DecidableEq ι] (f : V →ₐ[R] W) (i : ι) (v : V) :
    piTensor ι f (_root_.PiTensorProduct.singleAlgHom i v) =
      _root_.PiTensorProduct.singleAlgHom i (f v) :=
  PaperLib.PiTensorProduct.mapAlgHom_singleAlgHom (fun _ ↦ f) i v

/-- Composing `PaperLib.AlgHom.piTensor` with `PiTensorProduct.singleAlgHom` intertwines `f`. -/
@[simp, grind =]
theorem piTensor_comp_singleAlgHom [DecidableEq ι] (f : V →ₐ[R] W) (i : ι) :
    (piTensor ι f).comp (_root_.PiTensorProduct.singleAlgHom i) =
      (_root_.PiTensorProduct.singleAlgHom i).comp f :=
  PaperLib.PiTensorProduct.mapAlgHom_comp_singleAlgHom (fun _ ↦ f) i

/-- Diagonal tensor-power extension of `AlgHom.id` is the identity on `⨂[R] _ : ι, V`. -/
@[simp, grind =]
theorem piTensor_id :
    piTensor ι (_root_.AlgHom.id R V) = _root_.AlgHom.id R (⨂[R] _ : ι, V) :=
  PaperLib.PiTensorProduct.mapAlgHom_id

/-- Pointwise evaluation of `PaperLib.AlgHom.piTensor` on `AlgHom.id` acts as the identity. -/
theorem piTensor_id_apply (x : ⨂[R] _ : ι, V) :
    piTensor ι (_root_.AlgHom.id R V) x = x :=
  PaperLib.PiTensorProduct.mapAlgHom_id_apply x

/-- Composition of two `PaperLib.AlgHom.piTensor` extensions equals `PaperLib.AlgHom.piTensor` of
their composite. -/
@[simp, grind =]
theorem piTensor_comp (g : V →ₐ[R] W) (f : U →ₐ[R] V) :
    (piTensor ι g).comp (piTensor ι f) = piTensor ι (g.comp f) :=
  PaperLib.PiTensorProduct.mapAlgHom_comp (fun _ ↦ g) (fun _ ↦ f)

/-- Pointwise evaluation of `piTensor ι g (piTensor ι f x)` equals `piTensor ι (g.comp f) x`. -/
theorem piTensor_comp_apply (g : V →ₐ[R] W) (f : U →ₐ[R] V) (x : ⨂[R] _ : ι, U) :
    piTensor ι g (piTensor ι f x) = piTensor ι (g.comp f) x :=
  PaperLib.PiTensorProduct.mapAlgHom_comp_apply (fun _ ↦ g) (fun _ ↦ f) x

end PiTensor

end PaperLib.AlgHom

namespace PaperLib.AlgEquiv

section PiTensor

variable {R : Type*} [CommSemiring R] (ι : Type*)
  {U V W : Type*} [Semiring U] [Algebra R U] [Semiring V] [Algebra R V] [Semiring W] [Algebra R W]

/-- Diagonal indexed tensor-power extension `(⨂[R] _ : ι, V) ≃ₐ[R] ⨂[R] _ : ι, W` of an
`R`-algebra equivalence `S : V ≃ₐ[R] W`. -/
@[expose]
noncomputable def piTensor (S : V ≃ₐ[R] W) : (⨂[R] _ : ι, V) ≃ₐ[R] ⨂[R] _ : ι, W :=
  _root_.PiTensorProduct.congrAlgEquiv fun _ ↦ S

variable {ι}

/-- Defining equation for `PaperLib.AlgEquiv.piTensor` via `PiTensorProduct.congrAlgEquiv`. -/
theorem piTensor_def (S : V ≃ₐ[R] W) :
    piTensor ι S = _root_.PiTensorProduct.congrAlgEquiv fun _ ↦ S :=
  rfl

/-- Pointwise evaluation of `PaperLib.AlgEquiv.piTensor` agrees with `PaperLib.AlgHom.piTensor` on
`S.toAlgHom`. -/
theorem piTensor_apply (S : V ≃ₐ[R] W) (x : ⨂[R] _ : ι, V) :
    piTensor ι S x = PaperLib.AlgHom.piTensor ι S.toAlgHom x :=
  PaperLib.PiTensorProduct.congrAlgEquiv_apply (fun _ ↦ S) x

/-- Coercing `PaperLib.AlgEquiv.piTensor` to an `R`-algebra homomorphism yields
`PaperLib.AlgHom.piTensor` on `S.toAlgHom`. -/
@[simp, grind =]
theorem toAlgHom_piTensor (S : V ≃ₐ[R] W) :
    (piTensor ι S).toAlgHom = PaperLib.AlgHom.piTensor ι S.toAlgHom :=
  PaperLib.PiTensorProduct.toAlgHom_congrAlgEquiv fun _ ↦ S

/-- Coercing `PaperLib.AlgEquiv.piTensor` to an `R`-linear equivalence yields the diagonal
`PiTensorProduct.congr` of `S.toLinearEquiv`. -/
@[simp, grind =]
theorem toLinearEquiv_piTensor (S : V ≃ₐ[R] W) :
    (piTensor ι S).toLinearEquiv = _root_.PiTensorProduct.congr fun _ ↦ S.toLinearEquiv :=
  PaperLib.PiTensorProduct.toLinearEquiv_congrAlgEquiv fun _ ↦ S

/-- Evaluating `PaperLib.AlgEquiv.piTensor` on a pure tensor `tprod R x` applies `S` to every
factor. -/
@[simp, grind =]
theorem piTensor_tprod (S : V ≃ₐ[R] W) (x : ι → V) :
    piTensor ι S (_root_.PiTensorProduct.tprod R x) =
      _root_.PiTensorProduct.tprod R fun i ↦ S (x i) :=
  _root_.PiTensorProduct.congrAlgEquiv_tprod (fun _ ↦ S) x

/-- The inverse of `PaperLib.AlgEquiv.piTensor` is `PaperLib.AlgEquiv.piTensor` of `S.symm`. -/
@[simp, grind =]
theorem piTensor_symm (S : V ≃ₐ[R] W) :
    (piTensor ι S).symm = piTensor ι S.symm :=
  PaperLib.PiTensorProduct.congrAlgEquiv_symm fun _ ↦ S

/-- Evaluating the inverse of `PaperLib.AlgEquiv.piTensor` on a pure tensor `tprod R y` applies
`S.symm` to every factor. -/
@[grind =]
theorem piTensor_symm_tprod (S : V ≃ₐ[R] W) (y : ι → W) :
    (piTensor ι S).symm (_root_.PiTensorProduct.tprod R y) =
      _root_.PiTensorProduct.tprod R fun i ↦ S.symm (y i) :=
  PaperLib.PiTensorProduct.congrAlgEquiv_symm_tprod (fun _ ↦ S) y

/-- Diagonal tensor-power extension of `AlgEquiv.refl` is `AlgEquiv.refl`. -/
@[simp, grind =]
theorem piTensor_refl :
    piTensor ι (_root_.AlgEquiv.refl : V ≃ₐ[R] V) = _root_.AlgEquiv.refl :=
  PaperLib.PiTensorProduct.congrAlgEquiv_refl

/-- Transitivity of two `PaperLib.AlgEquiv.piTensor` equivalences equals
`PaperLib.AlgEquiv.piTensor` of their composite. -/
@[simp, grind =]
theorem piTensor_trans (S₁ : U ≃ₐ[R] V) (S₂ : V ≃ₐ[R] W) :
    (piTensor ι S₁).trans (piTensor ι S₂) = piTensor ι (S₁.trans S₂) :=
  PaperLib.PiTensorProduct.congrAlgEquiv_trans (fun _ ↦ S₁) (fun _ ↦ S₂)

/-- Diagonal tensor-power extension sends the identity automorphism `1` to `1`. -/
@[simp, grind =]
theorem piTensor_one :
    piTensor ι (1 : V ≃ₐ[R] V) = 1 :=
  piTensor_refl

/-- Diagonal tensor-power extension preserves multiplication in the automorphism group. -/
@[simp, grind =]
theorem piTensor_mul (S₁ S₂ : V ≃ₐ[R] V) :
    piTensor ι (S₁ * S₂) = piTensor ι S₁ * piTensor ι S₂ :=
  (piTensor_trans S₂ S₁).symm

variable (R ι V) in
/-- Diagonal indexed tensor-power action of `V ≃ₐ[R] V` on `⨂[R] _ : ι, V`, bundled as a group
homomorphism. -/
@[expose]
noncomputable def piTensorHom :
    (V ≃ₐ[R] V) →* ((⨂[R] _ : ι, V) ≃ₐ[R] ⨂[R] _ : ι, V) where
  toFun S := piTensor ι S
  map_one' := piTensor_one
  map_mul' := piTensor_mul

variable (R ι V) in
/-- Defining formula for `PaperLib.AlgEquiv.piTensorHom`. -/
theorem piTensorHom_def :
    piTensorHom R ι V =
      { toFun := fun S ↦ piTensor ι S
        map_one' := piTensor_one
        map_mul' := piTensor_mul } :=
  rfl

/-- Evaluating `PaperLib.AlgEquiv.piTensorHom` at an automorphism `S` yields `piTensor ι S`. -/
@[simp, grind =]
theorem piTensorHom_apply (S : V ≃ₐ[R] V) :
    piTensorHom R ι V S = piTensor ι S :=
  rfl

/-- Diagonal tensor-power extension commutes with group inversion in the automorphism group. -/
@[simp, grind =]
theorem piTensor_inv (S : V ≃ₐ[R] V) :
    piTensor ι S⁻¹ = (piTensor ι S)⁻¹ :=
  map_inv (piTensorHom R ι V) S

/-- Diagonal tensor-power extension commutes with natural powers in the automorphism group. -/
@[simp, grind =]
theorem piTensor_pow (S : V ≃ₐ[R] V) (n : ℕ) :
    piTensor ι (S ^ n) = piTensor ι S ^ n :=
  map_pow (piTensorHom R ι V) S n

/-- Diagonal tensor-power extension commutes with integer powers in the automorphism group. -/
@[simp, grind =]
theorem piTensor_zpow (S : V ≃ₐ[R] V) (n : ℤ) :
    piTensor ι (S ^ n) = piTensor ι S ^ n :=
  map_zpow (piTensorHom R ι V) S n

/-- Action of `(piTensor ι S) ^ n` (`n : ℕ`) on a pure tensor `tprod R x` applies `S ^ n` to
every factor. -/
@[simp, grind =]
theorem piTensor_pow_tprod (S : V ≃ₐ[R] V) (n : ℕ) (x : ι → V) :
    (piTensor ι S ^ n) (_root_.PiTensorProduct.tprod R x) =
      _root_.PiTensorProduct.tprod R fun i ↦ (S ^ n) (x i) := by
  rw [← piTensor_pow, piTensor_tprod]

/-- Action of `(piTensor ι S) ^ n` (`n : ℤ`) on a pure tensor `tprod R x` applies `S ^ n` to
every factor. -/
@[simp, grind =]
theorem piTensor_zpow_tprod (S : V ≃ₐ[R] V) (n : ℤ) (x : ι → V) :
    (piTensor ι S ^ n) (_root_.PiTensorProduct.tprod R x) =
      _root_.PiTensorProduct.tprod R fun i ↦ (S ^ n) (x i) := by
  rw [← piTensor_zpow, piTensor_tprod]

end PiTensor

end PaperLib.AlgEquiv

namespace PaperLib.PiTensorProduct

open _root_.PiTensorProduct

section Equivariance

variable {R ι κ : Type*} [CommSemiring R]

/-- Naturality of `PiTensorProduct.reindexAlgEquiv` with respect to
`PaperLib.PiTensorProduct.mapAlgHom`. -/
theorem reindexAlgEquiv_comp_mapAlgHom {A B : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A i →ₐ[R] B i) (σ : ι ≃ κ) :
    (reindexAlgEquiv B σ).toAlgHom.comp (mapAlgHom f) =
      (mapAlgHom fun j ↦ f (σ.symm j)).comp (reindexAlgEquiv A σ).toAlgHom := by
  apply _root_.AlgHom.toLinearMap_injective
  ext x
  simp

/-- Pointwise naturality of `PiTensorProduct.reindexAlgEquiv` with
`PaperLib.PiTensorProduct.mapAlgHom`. -/
theorem reindexAlgEquiv_mapAlgHom_apply {A B : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A i →ₐ[R] B i) (σ : ι ≃ κ) (x : ⨂[R] i, A i) :
    reindexAlgEquiv B σ (mapAlgHom f x) =
      mapAlgHom (fun j ↦ f (σ.symm j)) (reindexAlgEquiv A σ x) :=
  DFunLike.congr_fun (reindexAlgEquiv_comp_mapAlgHom f σ) x

/-- Symmetric-group equivariance of `PaperLib.AlgHom.piTensor` with
`PiTensorProduct.permAlgEquiv`. -/
theorem permAlgEquiv_comp_piTensor {V W : Type*} [Semiring V] [Algebra R V]
    [Semiring W] [Algebra R W] (f : V →ₐ[R] W) (σ : Equiv.Perm ι) :
    (permAlgEquiv W σ).toAlgHom.comp (PaperLib.AlgHom.piTensor ι f) =
      (PaperLib.AlgHom.piTensor ι f).comp (permAlgEquiv V σ).toAlgHom := by
  apply _root_.AlgHom.toLinearMap_injective
  ext x
  simp

/-- Pointwise symmetric-group equivariance of `PaperLib.AlgHom.piTensor` with
`PiTensorProduct.permAlgEquiv`. -/
theorem permAlgEquiv_piTensor_apply {V W : Type*} [Semiring V] [Algebra R V]
    [Semiring W] [Algebra R W] (f : V →ₐ[R] W) (σ : Equiv.Perm ι) (x : ⨂[R] _ : ι, V) :
    permAlgEquiv W σ (PaperLib.AlgHom.piTensor ι f x) =
      PaperLib.AlgHom.piTensor ι f (permAlgEquiv V σ x) :=
  DFunLike.congr_fun (permAlgEquiv_comp_piTensor f σ) x

/-- Compatibility of `PiTensorProduct.mulAlgHom` on a finite tensor power of a commutative algebra
with `PaperLib.AlgHom.piTensor`. -/
theorem mulAlgHom_comp_piTensor [Fintype ι] {A B : Type*}
    [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B] (f : A →ₐ[R] B) :
    (mulAlgHom (R := R) (σ := ι) (B := B)).comp (PaperLib.AlgHom.piTensor ι f) =
      f.comp (mulAlgHom (R := R) (σ := ι) (B := A)) := by
  apply _root_.AlgHom.toLinearMap_injective
  ext x
  simp [map_prod]

/-- Pointwise compatibility of `PiTensorProduct.mulAlgHom` on a finite tensor power of commutative
`R`-algebras with `PaperLib.AlgHom.piTensor`. -/
@[simp, grind =]
theorem mulAlgHom_piTensor_apply [Fintype ι] {A B : Type*}
    [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]
    (f : A →ₐ[R] B) (x : ⨂[R] _ : ι, A) :
    mulAlgHom (R := R) (σ := ι) (B := B) (PaperLib.AlgHom.piTensor ι f x) =
      f (mulAlgHom (R := R) (σ := ι) (B := A) x) :=
  DFunLike.congr_fun (mulAlgHom_comp_piTensor f) x

end Equivariance

end PaperLib.PiTensorProduct

namespace PaperLib.AlgEquiv

section Equivariance

variable {R ι : Type*} [CommSemiring R]

/-- Every diagonal tensor-power automorphism `PaperLib.AlgEquiv.piTensor ι S` commutes in the
automorphism group of `⨂[R] _ : ι, V` with every factor permutation
`PiTensorProduct.permAlgEquiv V σ`. -/
theorem commute_permAlgEquiv_piTensor {V : Type*} [Semiring V] [Algebra R V]
    (S : V ≃ₐ[R] V) (σ : Equiv.Perm ι) :
    Commute (_root_.PiTensorProduct.permAlgEquiv (R := R) V σ) (piTensor ι S) := by
  ext x
  simp only [_root_.AlgEquiv.mul_apply, piTensor_apply]
  exact PaperLib.PiTensorProduct.permAlgEquiv_piTensor_apply S.toAlgHom σ x

end Equivariance

end PaperLib.AlgEquiv

namespace PaperLib.PiTensorProduct

open _root_.PiTensorProduct

section LowArityBridges

section Unique

variable (R : Type*) [CommSemiring R] {ι : Type*} [Unique ι]

/-- Canonical `R`-algebra equivalence `(⨂[R] i, A i) ≃ₐ[R] A default` over a `[Unique ι]` index
type, upgrading `PiTensorProduct.subsingletonEquiv`. -/
@[expose]
def uniqueAlgEquiv (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    (⨂[R] i, A i) ≃ₐ[R] A default :=
  _root_.AlgEquiv.ofLinearEquiv
    (subsingletonEquiv (R := R) (s := A) default)
    (LinearMap.map_mul_iff _ |>.mpr <| by
      ext x y
      simp [tprod_mul_tprod])

variable {R}

/-- Defining formula for `PaperLib.PiTensorProduct.uniqueAlgEquiv` via
`PiTensorProduct.subsingletonEquiv`. -/
theorem uniqueAlgEquiv_def (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    uniqueAlgEquiv R A =
      _root_.AlgEquiv.ofLinearEquiv
        (subsingletonEquiv (R := R) (s := A) default)
        (LinearMap.map_mul_iff _ |>.mpr <| by
          ext x y
          simp [tprod_mul_tprod]) :=
  rfl

/-- The underlying `R`-linear equivalence of `PaperLib.PiTensorProduct.uniqueAlgEquiv` is
`PiTensorProduct.subsingletonEquiv`. -/
@[simp, grind =]
theorem toLinearEquiv_uniqueAlgEquiv (A : ι → Type*)
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    (uniqueAlgEquiv R A).toLinearEquiv = subsingletonEquiv (R := R) (s := A) default :=
  rfl

/-- Evaluating `PaperLib.PiTensorProduct.uniqueAlgEquiv` on a pure tensor `tprod R x` extracts
`x default`. -/
@[simp, grind =]
theorem uniqueAlgEquiv_tprod {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    (x : ∀ i, A i) :
    uniqueAlgEquiv R A (tprod R x) = x default :=
  subsingletonEquiv_apply_tprod default x

/-- The inverse of `PaperLib.PiTensorProduct.uniqueAlgEquiv` sends `a : A default` to the pure
tensor transported along `Subsingleton.elim default i`. -/
@[simp, grind =]
theorem uniqueAlgEquiv_symm_apply {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    (a : A default) :
    (uniqueAlgEquiv R A).symm a =
      tprod R fun i ↦ Eq.recOn (Subsingleton.elim default i) a := by
  apply (uniqueAlgEquiv R A).injective
  simp

variable (R ι) in
/-- Canonical `R`-algebra equivalence `(⨂[R] _ : ι, V) ≃ₐ[R] V` for a constant algebra family over
a `[Unique ι]` index type. -/
@[expose]
def uniqueConstAlgEquiv (V : Type*) [Semiring V] [Algebra R V] :
    (⨂[R] _ : ι, V) ≃ₐ[R] V :=
  uniqueAlgEquiv R (fun _ : ι ↦ V)

variable (R ι) in
/-- Defining equation for `PaperLib.PiTensorProduct.uniqueConstAlgEquiv`. -/
theorem uniqueConstAlgEquiv_def (V : Type*) [Semiring V] [Algebra R V] :
    uniqueConstAlgEquiv R ι V = uniqueAlgEquiv R (fun _ : ι ↦ V) :=
  rfl

/-- Evaluating `PaperLib.PiTensorProduct.uniqueConstAlgEquiv` on `tprod R x` extracts
`x default`. -/
@[simp, grind =]
theorem uniqueConstAlgEquiv_tprod {V : Type*} [Semiring V] [Algebra R V] (x : ι → V) :
    uniqueConstAlgEquiv R ι V (tprod R x) = x default :=
  uniqueAlgEquiv_tprod x

/-- The inverse of `PaperLib.PiTensorProduct.uniqueConstAlgEquiv` sends `v : V` to the constant
pure tensor `tprod R fun _ ↦ v`. -/
@[simp, grind =]
theorem uniqueConstAlgEquiv_symm_apply {V : Type*} [Semiring V] [Algebra R V] (v : V) :
    (uniqueConstAlgEquiv R ι V).symm v = tprod R fun _ ↦ v := by
  apply (uniqueConstAlgEquiv R ι V).injective
  simp

/-- Naturality of `PaperLib.PiTensorProduct.uniqueAlgEquiv` with respect to
`PaperLib.PiTensorProduct.mapAlgHom`. -/
theorem uniqueAlgEquiv_comp_mapAlgHom {A B : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A i →ₐ[R] B i) :
    (uniqueAlgEquiv R B).toAlgHom.comp (mapAlgHom f) =
      (f default).comp (uniqueAlgEquiv R A).toAlgHom := by
  apply _root_.AlgHom.toLinearMap_injective
  ext x
  simp

/-- Pointwise naturality of `PaperLib.PiTensorProduct.uniqueAlgEquiv` with respect to
`PaperLib.PiTensorProduct.mapAlgHom`. -/
theorem uniqueAlgEquiv_mapAlgHom_apply {A B : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A i →ₐ[R] B i) (x : ⨂[R] i, A i) :
    uniqueAlgEquiv R B (mapAlgHom f x) = f default (uniqueAlgEquiv R A x) :=
  DFunLike.congr_fun (uniqueAlgEquiv_comp_mapAlgHom f) x

/-- Naturality of `PaperLib.PiTensorProduct.uniqueConstAlgEquiv` with respect to
`PaperLib.AlgHom.piTensor`. -/
theorem uniqueConstAlgEquiv_comp_piTensor {V W : Type*}
    [Semiring V] [Algebra R V] [Semiring W] [Algebra R W] (f : V →ₐ[R] W) :
    (uniqueConstAlgEquiv R ι W).toAlgHom.comp (PaperLib.AlgHom.piTensor ι f) =
      f.comp (uniqueConstAlgEquiv R ι V).toAlgHom :=
  uniqueAlgEquiv_comp_mapAlgHom fun _ ↦ f

/-- Pointwise naturality of `PaperLib.PiTensorProduct.uniqueConstAlgEquiv` with respect to
`PaperLib.AlgHom.piTensor`. -/
theorem uniqueConstAlgEquiv_piTensor_apply {V W : Type*}
    [Semiring V] [Algebra R V] [Semiring W] [Algebra R W]
    (f : V →ₐ[R] W) (x : ⨂[R] _ : ι, V) :
    uniqueConstAlgEquiv R ι W (PaperLib.AlgHom.piTensor ι f x) = f (uniqueConstAlgEquiv R ι V x) :=
  DFunLike.congr_fun (uniqueConstAlgEquiv_comp_piTensor f) x

end Unique

section FinTwo

variable (R : Type*) [CommSemiring R]

private theorem commute_singleAlgHom_fin_two {A : Fin 2 → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (a₀ : A 0) (a₁ : A 1) :
    Commute (singleAlgHom (R := R) (A := A) 0 a₀) (singleAlgHom 1 a₁) := by
  rw [singleAlgHom_apply, singleAlgHom_apply]
  refine Commute.tprod ?_
  ext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i <;> simp

/-- Canonical `R`-algebra equivalence `(⨂[R] i : Fin 2, A i) ≃ₐ[R] A 0 ⊗[R] A 1` sending
`⨂ₜ[R] i, x i` to `x 0 ⊗ₜ[R] x 1`, for arbitrary (not necessarily commutative) `R`-algebras. -/
@[expose]
def finTwoAlgEquiv (A : Fin 2 → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    (⨂[R] i, A i) ≃ₐ[R] A 0 ⊗[R] A 1 :=
  _root_.AlgEquiv.ofAlgHom
    (liftAlgHom
      { toFun x := x 0 ⊗ₜ[R] x 1
        map_update_add' := by
          intro _ m i x y
          revert x y
          refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i <;>
            intro x y <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
        map_update_smul' := by
          intro _ m i c x
          revert x
          refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i <;>
            intro x <;> simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul] }
      (by exact Algebra.TensorProduct.one_def.symm)
      (by intro x y; simp))
    (Algebra.TensorProduct.lift (singleAlgHom 0) (singleAlgHom 1)
      (by exact commute_singleAlgHom_fin_two R))
    (by
      refine Algebra.TensorProduct.ext (_root_.AlgHom.ext fun a₀ ↦ ?_)
        (_root_.AlgHom.ext fun a₁ ↦ ?_) <;> simp)
    (by
      refine algHom_ext fun i ↦
        Fin.cases (_root_.AlgHom.ext fun a₀ ↦ ?_)
          (fun j ↦ Fin.cases (_root_.AlgHom.ext fun a₁ ↦ ?_) (fun k ↦ k.elim0) j) i <;> simp)

variable {R}

/-- Evaluating `PaperLib.PiTensorProduct.finTwoAlgEquiv` on a pure tensor `tprod R x` yields
`x 0 ⊗ₜ[R] x 1`. -/
@[simp, grind =]
theorem finTwoAlgEquiv_tprod {A : Fin 2 → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    (x : ∀ i, A i) :
    finTwoAlgEquiv R A (tprod R x) = x 0 ⊗ₜ[R] x 1 := by
  simp [finTwoAlgEquiv]

/-- The inverse of `PaperLib.PiTensorProduct.finTwoAlgEquiv` sends `a₀ ⊗ₜ[R] a₁` to the pure
tensor of `![a₀, a₁]`. -/
@[simp, grind =]
theorem finTwoAlgEquiv_symm_tmul {A : Fin 2 → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    (a₀ : A 0) (a₁ : A 1) :
    (finTwoAlgEquiv R A).symm (a₀ ⊗ₜ[R] a₁) = tprod R (Fin.cons a₀ (Fin.cons a₁ finZeroElim)) := by
  apply (finTwoAlgEquiv R A).injective
  simp

/-- Naturality of `PaperLib.PiTensorProduct.finTwoAlgEquiv` with respect to
`PaperLib.PiTensorProduct.mapAlgHom` and `Algebra.TensorProduct.map`. -/
theorem finTwoAlgEquiv_comp_mapAlgHom {A B : Fin 2 → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A i →ₐ[R] B i) :
    (finTwoAlgEquiv R B).toAlgHom.comp (mapAlgHom f) =
      (Algebra.TensorProduct.map (f 0) (f 1)).comp (finTwoAlgEquiv R A).toAlgHom := by
  apply _root_.AlgHom.toLinearMap_injective
  ext x
  simp

/-- Pointwise naturality of `PaperLib.PiTensorProduct.finTwoAlgEquiv` with respect to
`PaperLib.PiTensorProduct.mapAlgHom` and `Algebra.TensorProduct.map`. -/
theorem finTwoAlgEquiv_mapAlgHom_apply {A B : Fin 2 → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A i →ₐ[R] B i) (x : ⨂[R] i, A i) :
    finTwoAlgEquiv R B (mapAlgHom f x) =
      Algebra.TensorProduct.map (f 0) (f 1) (finTwoAlgEquiv R A x) :=
  DFunLike.congr_fun (finTwoAlgEquiv_comp_mapAlgHom f) x

/-- Specialization of `PaperLib.PiTensorProduct.finTwoAlgEquiv_comp_mapAlgHom` to
`PaperLib.AlgHom.piTensor (Fin 2)`. -/
theorem finTwoAlgEquiv_comp_piTensor {V W : Type*}
    [Semiring V] [Algebra R V] [Semiring W] [Algebra R W] (f : V →ₐ[R] W) :
    (finTwoAlgEquiv R (fun _ ↦ W)).toAlgHom.comp (PaperLib.AlgHom.piTensor (Fin 2) f) =
      (Algebra.TensorProduct.map f f).comp (finTwoAlgEquiv R (fun _ ↦ V)).toAlgHom :=
  finTwoAlgEquiv_comp_mapAlgHom fun _ ↦ f

/-- Pointwise naturality of `PaperLib.PiTensorProduct.finTwoAlgEquiv` with respect to
`PaperLib.AlgHom.piTensor (Fin 2)`. -/
theorem finTwoAlgEquiv_piTensor_apply {V W : Type*}
    [Semiring V] [Algebra R V] [Semiring W] [Algebra R W]
    (f : V →ₐ[R] W) (x : ⨂[R] _ : Fin 2, V) :
    finTwoAlgEquiv R (fun _ ↦ W) (PaperLib.AlgHom.piTensor (Fin 2) f x) =
      Algebra.TensorProduct.map f f (finTwoAlgEquiv R (fun _ ↦ V) x) :=
  DFunLike.congr_fun (finTwoAlgEquiv_comp_piTensor f) x

end FinTwo

section FinThree

variable (R : Type*) [CommSemiring R]

private theorem commute_singleAlgHom_fin_three {A : Fin 3 → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] {i j : Fin 3} (hij : i ≠ j) (a : A i) (b : A j) :
    Commute (singleAlgHom (R := R) (A := A) i a) (singleAlgHom j b) := by
  rw [singleAlgHom_apply, singleAlgHom_apply]
  refine Commute.tprod ?_
  ext k
  by_cases hki : k = i
  · subst hki
    simp [Pi.mulSingle_eq_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [Pi.mulSingle_eq_of_ne hki]
    · simp [Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne hkj]

/-- Canonical `R`-algebra equivalence `(⨂[R] i : Fin 3, A i) ≃ₐ[R] A 0 ⊗[R] (A 1 ⊗[R] A 2)`
sending `⨂ₜ[R] i, x i` to `x 0 ⊗ₜ[R] (x 1 ⊗ₜ[R] x 2)`, for arbitrary `R`-algebras. -/
@[expose]
def finThreeAlgEquiv (A : Fin 3 → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] :
    (⨂[R] i, A i) ≃ₐ[R] A 0 ⊗[R] (A 1 ⊗[R] A 2) :=
  let g₁₂ : A 1 ⊗[R] A 2 →ₐ[R] ⨂[R] i, A i :=
    Algebra.TensorProduct.lift (singleAlgHom 1) (singleAlgHom 2)
      (by exact commute_singleAlgHom_fin_three R (by decide))
  let g : A 0 ⊗[R] (A 1 ⊗[R] A 2) →ₐ[R] ⨂[R] i, A i :=
    Algebra.TensorProduct.lift (singleAlgHom 0) g₁₂ (by
      intro a₀ z
      induction z using TensorProduct.inductionOn with
      | tmul a₁ a₂ =>
        simpa [g₁₂] using
          (commute_singleAlgHom_fin_three R (by decide : (0 : Fin 3) ≠ 1) a₀ a₁).mul_right
            (commute_singleAlgHom_fin_three R (by decide : (0 : Fin 3) ≠ 2) a₀ a₂)
      | add x y hx hy =>
        rw [map_add]
        exact hx.add_right hy)
  _root_.AlgEquiv.ofAlgHom
    (liftAlgHom
      { toFun x := x 0 ⊗ₜ[R] (x 1 ⊗ₜ[R] x 2)
        map_update_add' := by
          intro dec m i x y
          rw [Subsingleton.elim dec (instDecidableEqFin 3)]
          clear dec
          revert x y
          refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun l ↦ l.elim0) k) j) i
            <;> intro x y
          · simp [TensorProduct.add_tmul]
          · simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
          · simp [TensorProduct.tmul_add]
        map_update_smul' := by
          intro dec m i c x
          rw [Subsingleton.elim dec (instDecidableEqFin 3)]
          clear dec
          revert x
          refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun l ↦ l.elim0) k) j) i
            <;> intro x
          · simp [TensorProduct.smul_tmul']
          · simp only [Fin.succ_zero_eq_one, Function.update_self]
            rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
            simp [TensorProduct.smul_tmul']
          · simp [TensorProduct.tmul_smul] }
      (by simp [Algebra.TensorProduct.one_def])
      (by intro x y; simp))
    g
    (by
      refine Algebra.TensorProduct.ext (_root_.AlgHom.ext fun a₀ ↦ ?_)
        (Algebra.TensorProduct.ext (_root_.AlgHom.ext fun a₁ ↦ ?_)
          (_root_.AlgHom.ext fun a₂ ↦ ?_)) <;>
        simp [g, g₁₂, Algebra.TensorProduct.one_def])
    (by
      refine algHom_ext fun i ↦
        Fin.cases (_root_.AlgHom.ext fun a₀ ↦ ?_)
          (fun j ↦ Fin.cases (_root_.AlgHom.ext fun a₁ ↦ ?_)
            (fun k ↦ Fin.cases (_root_.AlgHom.ext fun a₂ ↦ ?_) (fun l ↦ l.elim0) k) j) i <;>
        simp [g, g₁₂])

variable {R}

/-- Evaluating `PaperLib.PiTensorProduct.finThreeAlgEquiv` on a pure tensor `tprod R x` yields
`x 0 ⊗ₜ[R] (x 1 ⊗ₜ[R] x 2)`. -/
@[simp, grind =]
theorem finThreeAlgEquiv_tprod {A : Fin 3 → Type*} [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    (x : ∀ i, A i) :
    finThreeAlgEquiv R A (tprod R x) = x 0 ⊗ₜ[R] (x 1 ⊗ₜ[R] x 2) := by
  simp [finThreeAlgEquiv]

/-- The inverse of `PaperLib.PiTensorProduct.finThreeAlgEquiv` sends `a₀ ⊗ₜ[R] (a₁ ⊗ₜ[R] a₂)` to
the pure tensor of `(a₀, a₁, a₂)`. -/
@[simp, grind =]
theorem finThreeAlgEquiv_symm_tmul {A : Fin 3 → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (a₀ : A 0) (a₁ : A 1) (a₂ : A 2) :
    (finThreeAlgEquiv R A).symm (a₀ ⊗ₜ[R] (a₁ ⊗ₜ[R] a₂)) =
      tprod R (Fin.cons a₀ (Fin.cons a₁ (Fin.cons a₂ finZeroElim))) := by
  have h2 : Fin.cons a₀ (Fin.cons a₁ (Fin.cons a₂ finZeroElim)) 2 = a₂ :=
    (Fin.cons_succ a₀ (Fin.cons a₁ (Fin.cons a₂ finZeroElim)) 1).trans (by simp)
  rw [_root_.AlgEquiv.symm_apply_eq, eq_comm, finThreeAlgEquiv_tprod, Fin.cons_zero, Fin.cons_one,
    Fin.cons_zero, h2]

/-- Naturality of `PaperLib.PiTensorProduct.finThreeAlgEquiv` with respect to
`PaperLib.PiTensorProduct.mapAlgHom` and `Algebra.TensorProduct.map`. -/
theorem finThreeAlgEquiv_comp_mapAlgHom {A B : Fin 3 → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A i →ₐ[R] B i) :
    (finThreeAlgEquiv R B).toAlgHom.comp (mapAlgHom f) =
      (Algebra.TensorProduct.map (f 0) (Algebra.TensorProduct.map (f 1) (f 2))).comp
        (finThreeAlgEquiv R A).toAlgHom := by
  apply _root_.AlgHom.toLinearMap_injective
  ext x
  simp

/-- Pointwise naturality of `PaperLib.PiTensorProduct.finThreeAlgEquiv` with respect to
`PaperLib.PiTensorProduct.mapAlgHom` and `Algebra.TensorProduct.map`. -/
theorem finThreeAlgEquiv_mapAlgHom_apply {A B : Fin 3 → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Semiring (B i)] [∀ i, Algebra R (B i)]
    (f : ∀ i, A i →ₐ[R] B i) (x : ⨂[R] i, A i) :
    finThreeAlgEquiv R B (mapAlgHom f x) =
      Algebra.TensorProduct.map (f 0) (Algebra.TensorProduct.map (f 1) (f 2))
        (finThreeAlgEquiv R A x) :=
  DFunLike.congr_fun (finThreeAlgEquiv_comp_mapAlgHom f) x

/-- Specialization of `PaperLib.PiTensorProduct.finThreeAlgEquiv_comp_mapAlgHom` to
`PaperLib.AlgHom.piTensor (Fin 3)`. -/
theorem finThreeAlgEquiv_comp_piTensor {V W : Type*}
    [Semiring V] [Algebra R V] [Semiring W] [Algebra R W] (f : V →ₐ[R] W) :
    (finThreeAlgEquiv R (fun _ ↦ W)).toAlgHom.comp (PaperLib.AlgHom.piTensor (Fin 3) f) =
      (Algebra.TensorProduct.map f (Algebra.TensorProduct.map f f)).comp
        (finThreeAlgEquiv R (fun _ ↦ V)).toAlgHom :=
  finThreeAlgEquiv_comp_mapAlgHom fun _ ↦ f

/-- Pointwise naturality of `PaperLib.PiTensorProduct.finThreeAlgEquiv` with respect to
`PaperLib.AlgHom.piTensor (Fin 3)`. -/
theorem finThreeAlgEquiv_piTensor_apply {V W : Type*}
    [Semiring V] [Algebra R V] [Semiring W] [Algebra R W]
    (f : V →ₐ[R] W) (x : ⨂[R] _ : Fin 3, V) :
    finThreeAlgEquiv R (fun _ ↦ W) (PaperLib.AlgHom.piTensor (Fin 3) f x) =
      Algebra.TensorProduct.map f (Algebra.TensorProduct.map f f)
        (finThreeAlgEquiv R (fun _ ↦ V) x) :=
  DFunLike.congr_fun (finThreeAlgEquiv_comp_piTensor f) x

end FinThree

end LowArityBridges

end PaperLib.PiTensorProduct

namespace PaperLib.AlgEquiv

/-- Non-vacuity witness on a nontrivial `ℤ`-algebra: there exists an automorphism
`S : Polynomial ℤ ≃ₐ[ℤ] Polynomial ℤ` whose diagonal binary tensor-power extension
`PaperLib.AlgEquiv.piTensor (Fin 2) S` is distinct from the identity automorphism `1`. -/
theorem exists_nontrivial_piTensor_fin_two_ne_one :
    ∃ S : Polynomial ℤ ≃ₐ[ℤ] Polynomial ℤ, piTensor (Fin 2) S ≠ 1 := by
  let S : Polynomial ℤ ≃ₐ[ℤ] Polynomial ℤ := Polynomial.algEquivAevalXAddC (1 : ℤ)
  refine ⟨S, fun h ↦ ?_⟩
  let x : Fin 2 → Polynomial ℤ := fun _ ↦ Polynomial.X
  have h1 : _root_.PiTensorProduct.tprod ℤ x =
      _root_.PiTensorProduct.tprod ℤ (fun i ↦ S (x i)) :=
    (_root_.AlgEquiv.one_apply (_root_.PiTensorProduct.tprod ℤ x)).symm.trans
      ((DFunLike.congr_fun h.symm (_root_.PiTensorProduct.tprod ℤ x)).trans
        (piTensor_tprod S x))
  have h2 : (Polynomial.X : Polynomial ℤ) ⊗ₜ[ℤ] Polynomial.X =
      S Polynomial.X ⊗ₜ[ℤ] S Polynomial.X :=
    (PaperLib.PiTensorProduct.finTwoAlgEquiv_tprod x).symm.trans
      ((congrArg (PaperLib.PiTensorProduct.finTwoAlgEquiv ℤ (fun _ ↦ Polynomial ℤ)) h1).trans
        (PaperLib.PiTensorProduct.finTwoAlgEquiv_tprod (fun i ↦ S (x i))))
  have hm : (Polynomial.X : Polynomial ℤ) * Polynomial.X = S Polynomial.X * S Polynomial.X :=
    congrArg (Algebra.TensorProduct.lmul' ℤ) h2
  have heval := congrArg (Polynomial.eval 0) hm
  simp [S] at heval

end PaperLib.AlgEquiv
