module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Star.Free
public import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Word-Basis Coordinates, Reversal Duality, and Functoriality for Free Algebras

Given a commutative semiring `R` and a generator alphabet `X`, the free unital associative
`R`-algebra `FreeAlgebra R X` carries the word basis `FreeAlgebra.basisFreeMonoid R X` indexed by
`FreeMonoid X` (`TauCeti.basisFreeMonoid_apply`). This module defines the word-coordinate
functional `FreeAlgebra.coeff` and its deconcatenation product rule `FreeAlgebra.coeff_mul`, and
develops `toList`-based coordinate simplification lemmas, word-reversal duality, and covariant
functoriality along alphabet maps:

1. **Word-basis coordinates and reversal duality**: the coordinate functional `FreeAlgebra.coeff`,
   extensionality (`FreeAlgebra.ext_coeff`, `FreeAlgebra.exists_coeff_ne_zero`,
   `FreeAlgebra.coeff_iff`), monomial/scalar/unit/generator formulas (`FreeAlgebra.coeff_lift_ι`,
   `FreeAlgebra.coeff_ι`, `FreeAlgebra.coeff_one`, `FreeAlgebra.coeff_algebraMap`,
   `FreeAlgebra.coeff_list_prod_map_ι`, `FreeAlgebra.coeff_basisFreeMonoid`,
   `FreeAlgebra.coeff_algebraMap_eq_ite`, `FreeAlgebra.coeff_one_eq_ite`,
   `FreeAlgebra.coeff_ι_eq_ite`), antidiagonal and deconcatenation product decompositions
   (`FreeAlgebra.coeff_mul_antidiag`, `FreeAlgebra.coeff_mul`), and intertwining with Mathlib's
   word-reversal involution `star` (`FreeAlgebra.star_basisFreeMonoid`, `FreeAlgebra.coeff_star`,
   `FreeAlgebra.reverseLinearEquiv`).
2. **Covariant functoriality**: `FreeAlgebra.map` and `FreeAlgebra.mapEquiv` lift maps and
   equivalences of generator alphabets to `R`-algebra homomorphisms and equivalences, compatible
   with word-basis vectors, word reversal, and contravariant coordinate pullback
   (`FreeAlgebra.coeff_map_equiv`).

## Main declarations

- `FreeAlgebra.coeff`, `FreeAlgebra.coeff_def`, `FreeAlgebra.ext_coeff`,
  `FreeAlgebra.exists_coeff_ne_zero`, `FreeAlgebra.basisFreeMonoid_apply`,
  `FreeAlgebra.coeff_lift_ι`, `FreeAlgebra.coeff_ι`, `FreeAlgebra.coeff_one`,
  `FreeAlgebra.coeff_algebraMap`, `FreeAlgebra.coeff_mul`.
- `FreeAlgebra.repr_basisFreeMonoid_apply`, `FreeAlgebra.coeff_eq_monoidAlgebra_coeff`,
  `FreeAlgebra.coeff_list_prod_map_ι`, `FreeAlgebra.coeff_basisFreeMonoid`,
  `FreeAlgebra.coeff_iff`, `FreeAlgebra.coeff_algebraMap_eq_ite`, `FreeAlgebra.coeff_one_eq_ite`,
  `FreeAlgebra.coeff_ι_eq_ite`, `FreeAlgebra.coeff_mul_antidiag`.
- `FreeAlgebra.star_list_prod_map_ι`, `FreeAlgebra.star_basisFreeMonoid`,
  `FreeAlgebra.reverseLinearEquiv`, `FreeAlgebra.coeff_star`.
- `FreeAlgebra.map`, `FreeAlgebra.map_def`, `FreeAlgebra.map_ι`, `FreeAlgebra.map_id`,
  `FreeAlgebra.map_comp`, `FreeAlgebra.map_basisFreeMonoid`, `FreeAlgebra.star_map`,
  `FreeAlgebra.mapEquiv`, `FreeAlgebra.mapEquiv_def`, `FreeAlgebra.coeff_map_equiv`.

## References

* Alexander Mikhailov, *Finite dimensional reductions of integrable differential-difference
  equations*, arXiv:2609.13769 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FreeAlgebra

/-! ### 1. Word-basis coordinates and reversal duality -/

section CoreCoordinates

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- The coefficient of the word `w` in `a : FreeAlgebra R X` with respect to the word basis
`FreeAlgebra.basisFreeMonoid R X`. -/
noncomputable def coeff (w : FreeMonoid X) : FreeAlgebra R X →ₗ[R] R :=
  (basisFreeMonoid R X).coord w

/-- `FreeAlgebra.coeff` reads the coefficient through `FreeAlgebra.equivMonoidAlgebraFreeMonoid`. -/
theorem coeff_def (w : FreeMonoid X) (a : FreeAlgebra R X) :
    coeff w a = (equivMonoidAlgebraFreeMonoid a).coeff w :=
  rfl

/-- Two elements of `FreeAlgebra R X` with the same word-basis coefficients are equal. -/
theorem ext_coeff {a b : FreeAlgebra R X} (h : ∀ w, coeff w a = coeff w b) : a = b :=
  (basisFreeMonoid R X).ext_elem h

/-- A nonzero element of `FreeAlgebra R X` has a word with a nonzero coefficient. -/
theorem exists_coeff_ne_zero {a : FreeAlgebra R X} (ha : a ≠ 0) : ∃ w, coeff w a ≠ 0 := by
  by_contra h
  push Not at h
  exact ha (ext_coeff fun w ↦ by rw [h w, map_zero])

/-- The word-basis vector `basisFreeMonoid R X w` is the monoid lift `FreeMonoid.lift (ι R) w`. -/
theorem basisFreeMonoid_apply (w : FreeMonoid X) :
    basisFreeMonoid R X w = FreeMonoid.lift (ι R) w := by
  rw [TauCeti.basisFreeMonoid_apply, FreeMonoid.lift_apply]

/-- The word-basis coefficients of a monomial `FreeMonoid.lift (ι R) w'`. -/
theorem coeff_lift_ι (w w' : FreeMonoid X) :
    coeff w (FreeMonoid.lift (ι R) w' : FreeAlgebra R X) = Finsupp.single w' (1 : R) w := by
  rw [← basisFreeMonoid_apply, coeff, Module.Basis.coord_apply, Module.Basis.repr_self]

/-- The word-basis coefficients of a generator `ι R x`. -/
theorem coeff_ι (w : FreeMonoid X) (x : X) :
    coeff w (ι R x) = Finsupp.single (FreeMonoid.of x) (1 : R) w := by
  rw [← coeff_lift_ι, FreeMonoid.lift_eval_of]

/-- The word-basis coefficients of `1 : FreeAlgebra R X`. -/
theorem coeff_one (w : FreeMonoid X) :
    coeff w (1 : FreeAlgebra R X) = Finsupp.single 1 (1 : R) w := by
  have h := coeff_lift_ι (R := R) w 1
  rwa [map_one] at h

/-- The word-basis coefficients of a scalar `algebraMap R (FreeAlgebra R X) r`. -/
theorem coeff_algebraMap (w : FreeMonoid X) (r : R) :
    coeff w (algebraMap R (FreeAlgebra R X) r) = Finsupp.single 1 r w := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, coeff_one, smul_eq_mul]
  by_cases hw : w = 1
  · subst hw
    simp
  · simp [Ne.symm hw]

/-- Deconcatenation product formula: the `w`-coordinate of `a * b` is the sum over all
prefix-suffix splittings of `w`. -/
theorem coeff_mul (w : FreeMonoid X) (a b : FreeAlgebra R X) :
    coeff w (a * b) = ∑ i ∈ Finset.range (w.toList.length + 1),
      coeff (FreeMonoid.ofList (w.toList.take i)) a *
        coeff (FreeMonoid.ofList (w.toList.drop i)) b := by
  classical
  let split : ℕ → FreeMonoid X × FreeMonoid X := fun i ↦
    (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i))
  have hinj : Set.InjOn split (Finset.range (w.toList.length + 1)) := by
    intro i hi j hj hij
    have h := congrArg (fun p ↦ p.1.toList.length) hij
    simp only [split, List.length_take] at h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    omega
  rw [coeff_def, map_mul, MonoidAlgebra.coeff_mul_antidiag _ _ _
    ((Finset.range (w.toList.length + 1)).image split), Finset.sum_image hinj]
  · rfl
  · rintro ⟨p, q⟩
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq, split]
    constructor
    · rintro ⟨i, -, rfl, rfl⟩
      exact congrArg FreeMonoid.ofList (List.take_append_drop i w.toList)
    · rintro rfl
      refine ⟨p.toList.length, ?_, ?_, ?_⟩
      · rw [FreeMonoid.toList_mul, List.length_append]
        omega
      · simp
      · simp

end CoreCoordinates

section WordCoordinates

variable {R X : Type*} [CommSemiring R]

@[grind =]
theorem repr_basisFreeMonoid_apply (w : FreeMonoid X) (x : FreeAlgebra R X) :
    ((basisFreeMonoid R X).repr x) w = coeff w x := by
  rw [coeff_def]
  simp [basisFreeMonoid]

/-- Under `FreeAlgebra.equivMonoidAlgebraFreeMonoid`, `FreeAlgebra.coeff w` agrees with
`MonoidAlgebra.coeff` at `w`. -/
theorem coeff_eq_monoidAlgebra_coeff (w : FreeMonoid X) (x : FreeAlgebra R X) :
    coeff w x = (equivMonoidAlgebraFreeMonoid x).coeff w :=
  coeff_def w x

/-- Coordinate evaluation of an ordered generator product `(l.map (ι R)).prod` against a word `w`.
Because `TauCeti.basisFreeMonoid_apply` normalizes `basisFreeMonoid R X v` to
`(v.toList.map (ι R)).prod`, this serves as the `simp`-normal form of word-basis orthogonality. -/
@[simp, grind =]
theorem coeff_list_prod_map_ι [DecidableEq X] (w : FreeMonoid X) (l : List X) :
    coeff w (l.map (ι R)).prod = if l = w.toList then 1 else 0 := by
  let _ : DecidableEq (FreeMonoid X) := FreeMonoid.toListEquiv.decidableEq
  have hprod : (l.map (ι R)).prod = FreeMonoid.lift (ι R) (FreeMonoid.ofList l) := by
    simp [FreeMonoid.lift_apply]
  rw [hprod, coeff_lift_ι, Finsupp.single_apply]
  congr 1
  exact propext ⟨fun h ↦ (congrArg FreeMonoid.toList h).symm, fun h ↦ FreeMonoid.ext h.symm⟩

/-- Orthogonality of `FreeAlgebra.coeff` on word-basis vectors `basisFreeMonoid R X v`. -/
@[grind =]
theorem coeff_basisFreeMonoid [DecidableEq X] (w v : FreeMonoid X) :
    coeff w (basisFreeMonoid R X v) = if v.toList = w.toList then 1 else 0 := by
  simp

/-- The `w`-coordinate of the basis vector `basisFreeMonoid R X w` is `1`. -/
theorem coeff_basisFreeMonoid_self (w : FreeMonoid X) :
    coeff w (basisFreeMonoid R X w) = 1 := by
  classical simp

/-- The `w`-coordinate of `basisFreeMonoid R X v` vanishes whenever `v ≠ w`. -/
theorem coeff_basisFreeMonoid_of_ne {w v : FreeMonoid X} (h : v ≠ w) :
    coeff w (basisFreeMonoid R X v) = 0 := by
  classical simp [show v.toList ≠ w.toList from fun heq ↦ h (FreeMonoid.ext heq)]

/-- Two elements of `FreeAlgebra R X` are equal if and only if all of their word-basis coordinates
agree. -/
theorem coeff_iff {x y : FreeAlgebra R X} :
    x = y ↔ ∀ w : FreeMonoid X, coeff w x = coeff w y :=
  ⟨fun h _ ↦ h ▸ rfl, ext_coeff⟩

/-- Word-basis coordinates of a scalar `algebraMap R (FreeAlgebra R X) r` in `if`-form. -/
@[simp, grind =]
theorem coeff_algebraMap_eq_ite (w : FreeMonoid X) (r : R) :
    coeff w (algebraMap R (FreeAlgebra R X) r) = if w.toList = [] then r else 0 := by
  classical
  rw [coeff_algebraMap, Finsupp.single_apply]
  by_cases hw : w.toList = []
  · simp [FreeMonoid.ext hw]
  · simp [hw, show w ≠ 1 from fun h ↦ hw (by simp [h])]

@[grind =]
theorem coeff_one_algebraMap (r : R) :
    coeff (1 : FreeMonoid X) (algebraMap R (FreeAlgebra R X) r) = r := by
  simp

/-- Word-basis coordinates of `1 : FreeAlgebra R X` in `if`-form. -/
@[simp, grind =]
theorem coeff_one_eq_ite (w : FreeMonoid X) :
    coeff w (1 : FreeAlgebra R X) = if w.toList = [] then 1 else 0 := by
  simpa using coeff_algebraMap_eq_ite (R := R) w 1

@[grind =]
theorem coeff_one_one :
    coeff (1 : FreeMonoid X) (1 : FreeAlgebra R X) = 1 := by
  simp

/-- Word-basis coordinates of a generator `ι R a` in `if`-form. -/
@[simp, grind =]
theorem coeff_ι_eq_ite [DecidableEq X] (w : FreeMonoid X) (a : X) :
    coeff w (ι R a) = if w.toList = [a] then 1 else 0 := by
  have ha : ι R a = (([a] : List X).map (ι R)).prod := by simp
  rw [ha, coeff_list_prod_map_ι]
  by_cases hw : w.toList = [a] <;> simp [hw, Ne.symm]

@[simp, grind =]
theorem coeff_of_ι_self (a : X) :
    coeff (FreeMonoid.of a) (ι R a) = 1 := by
  classical simp

/-- Antidiagonal decomposition of `coeff w (x * y)` over any finite set of factorizations
`u * v = w` in `FreeMonoid X`. -/
theorem coeff_mul_antidiag (w : FreeMonoid X) (x y : FreeAlgebra R X)
    (s : Finset (FreeMonoid X × FreeMonoid X))
    (hs : ∀ {p : FreeMonoid X × FreeMonoid X}, p ∈ s ↔ p.1 * p.2 = w) :
    coeff w (x * y) = ∑ p ∈ s, coeff p.1 x * coeff p.2 y := by
  simp only [coeff_def, map_mul]
  exact MonoidAlgebra.coeff_mul_antidiag _ _ w s hs

@[simp, grind =]
theorem star_list_prod_map_ι (l : List X) :
    star (l.map (ι R)).prod = (l.reverse.map (ι R)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Word-reversal equivariance of `FreeAlgebra.basisFreeMonoid` with respect to `star` on
`FreeAlgebra R X` and `FreeMonoid X`. -/
@[grind =]
theorem star_basisFreeMonoid (w : FreeMonoid X) :
    star (basisFreeMonoid R X w) = basisFreeMonoid R X (star w) := by
  have hstar : (star w).toList = w.toList.reverse := rfl
  simp [hstar]

variable (R X) in
/-- The involutive `R`-linear word-reversal equivalence `FreeAlgebra R X ≃ₗ[R] FreeAlgebra R X`
induced by Mathlib's `star` operation on `FreeAlgebra R X`. -/
def reverseLinearEquiv : FreeAlgebra R X ≃ₗ[R] FreeAlgebra R X where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    rw [Algebra.smul_def, star_mul, star_algebraMap, ← Algebra.commutes, ← Algebra.smul_def]

@[simp, grind =]
theorem reverseLinearEquiv_apply (x : FreeAlgebra R X) :
    reverseLinearEquiv R X x = star x :=
  rfl

@[simp]
theorem reverseLinearEquiv_symm :
    (reverseLinearEquiv R X).symm = reverseLinearEquiv R X :=
  rfl

@[simp]
theorem reverseLinearEquiv_trans_self :
    (reverseLinearEquiv R X).trans (reverseLinearEquiv R X) = LinearEquiv.refl R _ := by
  ext x; exact star_star x

/-- Word-basis coordinates intertwine `star` on `FreeAlgebra R X` with word reversal `star` on
`FreeMonoid X`. -/
@[simp, grind =]
theorem coeff_star (w : FreeMonoid X) (x : FreeAlgebra R X) :
    coeff w (star x) = coeff (star w) x := by
  classical
  refine LinearMap.congr_fun (f := (coeff w).comp (reverseLinearEquiv R X).toLinearMap)
    (g := coeff (star w)) ((basisFreeMonoid R X).ext fun v ↦ ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reverseLinearEquiv_apply,
    star_basisFreeMonoid, coeff_basisFreeMonoid]
  have heq : ((star v).toList = w.toList) ↔ (v.toList = (star w).toList) := by
    change v.toList.reverse = w.toList ↔ v.toList = w.toList.reverse
    exact ⟨fun h ↦ by rw [← h, List.reverse_reverse], fun h ↦ by rw [h, List.reverse_reverse]⟩
  simp [heq]

end WordCoordinates

/-! ### 2. Covariant functoriality along alphabet maps -/

section Functoriality

variable {R X Y Z : Type*} [CommSemiring R]

variable (R) in
/-- The functorial `R`-algebra homomorphism `FreeAlgebra R X →ₐ[R] FreeAlgebra R Y` induced by a
map of generator alphabets `f : X → Y`. -/
def map (f : X → Y) : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y :=
  lift R (ι R ∘ f)

theorem map_def (f : X → Y) :
    map R f = lift R (ι R ∘ f) :=
  rfl

@[simp, grind =]
theorem map_ι (f : X → Y) (x : X) :
    map R f (ι R x) = ι R (f x) :=
  lift_ι_apply _ x

@[simp]
theorem map_id :
    map R (id : X → X) = AlgHom.id R (FreeAlgebra R X) := by
  ext x; simp

/-- Functoriality of `FreeAlgebra.map` under composition of alphabet maps. -/
theorem map_comp (g : Y → Z) (f : X → Y) :
    (map R g).comp (map R f) = map R (g ∘ f) := by
  ext x; simp

@[simp, grind =]
theorem map_apply_map (g : Y → Z) (f : X → Y) (x : FreeAlgebra R X) :
    map R g (map R f x) = map R (g ∘ f) x :=
  AlgHom.congr_fun (map_comp g f) x

@[simp, grind =]
theorem map_list_prod_map_ι (f : X → Y) (l : List X) :
    map R f (l.map (ι R)).prod = ((l.map f).map (ι R)).prod := by
  rw [map_list_prod, List.map_map, List.map_map, map_def, ι_comp_lift]

/-- `FreeAlgebra.map R f` sends the word-basis vector `basisFreeMonoid R X w` to
`basisFreeMonoid R Y (FreeMonoid.map f w)`. -/
@[grind =]
theorem map_basisFreeMonoid (f : X → Y) (w : FreeMonoid X) :
    map R f (basisFreeMonoid R X w) = basisFreeMonoid R Y (FreeMonoid.map f w) := by
  simp

@[simp, grind =]
theorem star_map (f : X → Y) (x : FreeAlgebra R X) :
    star (map R f x) = map R f (star x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 a => simp
  | mul u v ihu ihv => simp [ihu, ihv]
  | add u v ihu ihv => simp [ihu, ihv]

variable (R) in
/-- The `R`-algebra equivalence `FreeAlgebra R X ≃ₐ[R] FreeAlgebra R Y` induced by an equivalence
of generator alphabets `e : X ≃ Y`. -/
def mapEquiv (e : X ≃ Y) : FreeAlgebra R X ≃ₐ[R] FreeAlgebra R Y :=
  AlgEquiv.ofAlgHom (map R e) (map R e.symm)
    ((map_comp e e.symm).trans <| by rw [e.self_comp_symm, map_id])
    ((map_comp e.symm e).trans <| by rw [e.symm_comp_self, map_id])

theorem mapEquiv_def (e : X ≃ Y) :
    mapEquiv R e = AlgEquiv.ofAlgHom (map R e) (map R e.symm)
      ((map_comp e e.symm).trans <| by rw [e.self_comp_symm, map_id])
      ((map_comp e.symm e).trans <| by rw [e.symm_comp_self, map_id]) :=
  rfl

@[simp, grind =]
theorem mapEquiv_apply (e : X ≃ Y) (x : FreeAlgebra R X) :
    mapEquiv R e x = map R e x :=
  rfl

@[simp, grind =]
theorem mapEquiv_symm_apply (e : X ≃ Y) (y : FreeAlgebra R Y) :
    (mapEquiv R e).symm y = map R e.symm y :=
  rfl

@[simp]
theorem mapEquiv_refl :
    mapEquiv R (Equiv.refl X) = AlgEquiv.refl := by
  ext x; simp

@[simp]
theorem mapEquiv_trans (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    (mapEquiv R e₁).trans (mapEquiv R e₂) = mapEquiv R (e₁.trans e₂) := by
  ext x; simp [Function.comp_def]

/-- Coordinates transform contravariantly along `FreeAlgebra.map` applied to an equivalence. -/
@[simp, grind =]
theorem coeff_map_equiv (e : X ≃ Y) (w : FreeMonoid Y) (x : FreeAlgebra R X) :
    coeff w (map R e x) = coeff (FreeMonoid.map e.symm w) x := by
  classical
  refine LinearMap.congr_fun (f := (coeff w).comp (map R e).toLinearMap)
    (g := coeff (FreeMonoid.map e.symm w)) ((basisFreeMonoid R X).ext fun v ↦ ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_basisFreeMonoid,
    coeff_basisFreeMonoid]
  have heq : ((FreeMonoid.map e v).toList = w.toList) =
      (v.toList = (FreeMonoid.map e.symm w).toList) := propext <| by
    simp only [FreeMonoid.toList_map]
    exact ⟨fun h ↦ by rw [← h, List.map_map]; simp [Function.comp_def],
      fun h ↦ by rw [h, List.map_map]; simp [Function.comp_def]⟩
  congr 1

end Functoriality

end FreeAlgebra
