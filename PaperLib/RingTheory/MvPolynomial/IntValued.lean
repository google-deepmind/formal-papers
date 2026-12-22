module

public import PaperLib.Algebra.MvPolynomial.Taylor
public import PaperLib.RingTheory.Polynomial.IntValued

/-!
# Multivariate Integer-Valued Polynomials, Substitution, and Coordinate Forward Differences

Given a commutative semiring `R`, an arbitrary variable index type `σ`, and a commutative
`R`-algebra `S`, this module defines the `R`-subalgebra `MvPolynomial.mvIntValued R σ S` of
`MvPolynomial σ S` consisting of all multivariate polynomials mapping `(algebraMap R S) ∘ x` into
`Set.range (algebraMap R S)` for every `x: σ → R`, together with its classical specialization
`MvPolynomial.mvIntValuedInt σ:= MvPolynomial.mvIntValued ℤ σ ℚ`.

Building on `PaperLib.RingTheory.Polynomial.IntValued` and
`PaperLib.Algebra.MvPolynomial.Taylor`, we establish:

1. **Scalar extension and point evaluation (
 (a))**: scalar polynomial extension
   `MvPolynomial.toMvIntValuedAlgHom` and surjective `R`-algebra point evaluation
   `MvPolynomial.mvIntValuedEvalAlgHom` under `Function.Injective (algebraMap R S)`.
2. **Multivariate substitution, variable renaming, and univariate retracts
   ( (b))**: closure under multivariate polynomial substitution
   `MvPolynomial.aeval_mem_mvIntValued`, functorial variable renaming
   `MvPolynomial.mvIntValuedRenameAlgHom`, and split coordinate embedding and retraction
   `MvPolynomial.coordEmbedIntValuedAlgHom` and `MvPolynomial.coordRetractIntValuedAlgHom` with
   univariate `Polynomial.intValued R S`.
3. **Taylor shifts and multi-index coordinate forward differences
   ( (c))**: invariance under `MvPolynomial.taylor` and
   `MvPolynomial.fwdDiff`, the multi-index iterated unit coordinate forward-difference operator
   `MvPolynomial.iterCoordFwdDiff`, additivity in the multi-index, total-degree drop, stability of
   `mvIntValued R σ S`, and non-negative integer grid preservation.
4. **Non-vacuity witnesses**: concrete positive and negative
   membership witnesses in `mvIntValuedInt σ` (`C (2⁻¹: ℚ) ∉ mvIntValuedInt σ`).

## Main declarations

* `MvPolynomial.mvIntValued`: `R`-subalgebra of multivariate `R`-valued polynomials in
  `MvPolynomial σ S`.
* `MvPolynomial.mvIntValuedInt`: classical subalgebra `mvIntValued ℤ σ ℚ`.
* `MvPolynomial.toMvIntValuedAlgHom`, `MvPolynomial.mvIntValuedEvalAlgHom`,
  `MvPolynomial.mvIntValuedRenameAlgHom`, `MvPolynomial.coordEmbedIntValuedAlgHom`,
  `MvPolynomial.coordRetractIntValuedAlgHom`: canonical scalar, evaluation, renaming, and univariate
  retract `R`-algebra homomorphisms.
* `MvPolynomial.iterCoordFwdDiff`: multi-index iterated unit coordinate forward-difference
  endomorphism on `MvPolynomial σ S`.
-/

@[expose] public section

namespace MvPolynomial

open Finset

/-! ### Subalgebra of multivariate `R`-valued polynomials, substitution, and evaluation -/

section CommSemiring

variable (R σ S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- The `R`-subalgebra of `MvPolynomial σ S` consisting of all multivariate polynomials mapping
`algebraMap R S ∘ x` into `Set.range (algebraMap R S)` for every `x : σ → R`. -/
def mvIntValued : Subalgebra R (MvPolynomial σ S) where
  carrier := {f : MvPolynomial σ S |
    ∀ x : σ → R, eval (algebraMap R S ∘ x) f ∈ Set.range (algebraMap R S)}
  add_mem' {f g} hf hg x :=
    let ⟨a, ha⟩ := hf x; let ⟨b, hb⟩ := hg x
    ⟨a + b, by rw [eval_add, ← ha, ← hb, map_add]⟩
  mul_mem' {f g} hf hg x :=
    let ⟨a, ha⟩ := hf x; let ⟨b, hb⟩ := hg x
    ⟨a * b, by rw [eval_mul, ← ha, ← hb, map_mul]⟩
  algebraMap_mem' c x := ⟨c, by rw [algebraMap_apply, eval_C]⟩

variable {R σ S}

/-- Membership characterization of `MvPolynomial.mvIntValued R σ S`. -/
@[grind =]
theorem mem_mvIntValued_iff {f : MvPolynomial σ S} :
    f ∈ mvIntValued R σ S ↔
      ∀ x : σ → R, eval (algebraMap R S ∘ x) f ∈ Set.range (algebraMap R S) :=
  Iff.rfl

/-- Carrier characterization of `MvPolynomial.mvIntValued R σ S` as a set of polynomials in
`MvPolynomial σ S`. -/
@[simp]
theorem coe_mvIntValued : (mvIntValued R σ S : Set (MvPolynomial σ S)) =
    {f : MvPolynomial σ S |
      ∀ x : σ → R, eval (algebraMap R S ∘ x) f ∈ Set.range (algebraMap R S)} :=
  rfl

/-- Evaluating `f ∈ mvIntValued R σ S` on `algebraMap R S ∘ x` lands in
`Set.range (algebraMap R S)`. -/
theorem eval_algebraMap_mem_range_of_mem_mvIntValued {f : MvPolynomial σ S}
    (hf : f ∈ mvIntValued R σ S) (x : σ → R) :
    eval (algebraMap R S ∘ x) f ∈ Set.range (algebraMap R S) :=
  hf x

/-- Every coordinate variable `X i` belongs to `mvIntValued R σ S`. -/
theorem X_mem_mvIntValued (i : σ) : (X i : MvPolynomial σ S) ∈ mvIntValued R σ S :=
  fun x ↦ ⟨x i, by simp⟩

/-- Every scalar constant `C (algebraMap R S a)` belongs to `mvIntValued R σ S`. -/
theorem C_algebraMap_mem_mvIntValued (a : R) :
    (C (algebraMap R S a) : MvPolynomial σ S) ∈ mvIntValued R σ S :=
  (mvIntValued R σ S).algebraMap_mem a

/-- Every polynomial pushed forward from `MvPolynomial σ R` along `algebraMap R S` belongs to
`mvIntValued R σ S`. -/
theorem map_algebraMap_mem_mvIntValued (p : MvPolynomial σ R) :
    map (algebraMap R S) p ∈ mvIntValued R σ S :=
  fun x ↦ ⟨eval x p, map_eval (algebraMap R S) x p⟩

variable (R σ S) in
/-- Canonical `R`-algebra homomorphism `MvPolynomial σ R →ₐ[R] mvIntValued R σ S` factoring
coefficientwise scalar extension through `mvIntValued R σ S`. -/
noncomputable def toMvIntValuedAlgHom : MvPolynomial σ R →ₐ[R] mvIntValued R σ S :=
  (mapAlgHom (Algebra.ofId R S)).codRestrict (mvIntValued R σ S) map_algebraMap_mem_mvIntValued

/-- Definitional unfolding of `MvPolynomial.toMvIntValuedAlgHom`. -/
theorem toMvIntValuedAlgHom_def :
    toMvIntValuedAlgHom R σ S =
      (mapAlgHom (Algebra.ofId R S)).codRestrict (mvIntValued R σ S)
        map_algebraMap_mem_mvIntValued :=
  rfl

/-- Coercion of `toMvIntValuedAlgHom R σ S p` to `MvPolynomial σ S` is `map (algebraMap R S) p`. -/
@[simp, grind =]
theorem coe_toMvIntValuedAlgHom (p : MvPolynomial σ R) :
    (toMvIntValuedAlgHom R σ S p : MvPolynomial σ S) = map (algebraMap R S) p :=
  rfl

/-- When `algebraMap R S` is injective, for each `x : σ → R` and `f ∈ mvIntValued R σ S` there is a
unique `y : R` satisfying `algebraMap R S y = eval (algebraMap R S ∘ x) f`. -/
theorem existsUnique_algebraMap_eq_eval_of_mem_mvIntValued
    (hinj : Function.Injective (algebraMap R S)) (x : σ → R) {f : MvPolynomial σ S}
    (hf : f ∈ mvIntValued R σ S) :
    ∃! y : R, algebraMap R S y = eval (algebraMap R S ∘ x) f := by
  obtain ⟨y, hy⟩ := hf x
  exact ⟨y, hy, fun z hz ↦ hinj (hz.trans hy.symm)⟩

/-- When `algebraMap R S` is injective, point evaluation at `x : σ → R` defines a surjective
`R`-algebra homomorphism `mvIntValued R σ S →ₐ[R] R`. -/
noncomputable def mvIntValuedEvalAlgHom (hinj : Function.Injective (algebraMap R S))
    (x : σ → R) :
    mvIntValued R σ S →ₐ[R] R where
  toFun f := Classical.choose (f.property x)
  map_one' := hinj <| by
    rw [Classical.choose_spec ((1 : mvIntValued R σ S).property x), map_one, Subalgebra.coe_one,
      map_one]
  map_mul' f g := hinj <| by
    rw [Classical.choose_spec ((f * g).property x), map_mul, Classical.choose_spec (f.property x),
      Classical.choose_spec (g.property x), Subalgebra.coe_mul, map_mul]
  map_zero' := hinj <| by
    rw [Classical.choose_spec ((0 : mvIntValued R σ S).property x), map_zero, Subalgebra.coe_zero,
      map_zero]
  map_add' f g := hinj <| by
    rw [Classical.choose_spec ((f + g).property x), map_add, Classical.choose_spec (f.property x),
      Classical.choose_spec (g.property x), Subalgebra.coe_add, map_add]
  commutes' c := hinj <| by
    rw [Classical.choose_spec ((algebraMap R (mvIntValued R σ S) c).property x),
      Algebra.algebraMap_self, RingHom.id_apply]
    have hc : ((algebraMap R (mvIntValued R σ S) c : mvIntValued R σ S) : MvPolynomial σ S) =
        C (algebraMap R S c) := rfl
    rw [hc, eval_C]

/-- Definitional unfolding of `MvPolynomial.mvIntValuedEvalAlgHom`. -/
theorem mvIntValuedEvalAlgHom_def (hinj : Function.Injective (algebraMap R S)) (x : σ → R)
    (f : mvIntValued R σ S) :
    mvIntValuedEvalAlgHom hinj x f = Classical.choose (f.property x) :=
  rfl

/-- Applying `algebraMap R S` to `mvIntValuedEvalAlgHom hinj x f` recovers
`eval (algebraMap R S ∘ x) f`. -/
@[simp, grind =]
theorem algebraMap_mvIntValuedEvalAlgHom (hinj : Function.Injective (algebraMap R S)) (x : σ → R)
    (f : mvIntValued R σ S) :
    algebraMap R S (mvIntValuedEvalAlgHom hinj x f) =
      eval (algebraMap R S ∘ x) (f : MvPolynomial σ S) :=
  Classical.choose_spec (f.property x)

/-- Point evaluation of `toMvIntValuedAlgHom R σ S p` at `x : σ → R` equals `eval x p`. -/
@[simp, grind =]
theorem mvIntValuedEvalAlgHom_toMvIntValuedAlgHom (hinj : Function.Injective (algebraMap R S))
    (x : σ → R) (p : MvPolynomial σ R) :
    mvIntValuedEvalAlgHom hinj x (toMvIntValuedAlgHom R σ S p) = eval x p :=
  hinj <| by
    rw [algebraMap_mvIntValuedEvalAlgHom, coe_toMvIntValuedAlgHom, ← map_eval]

/-- Point evaluation `mvIntValuedEvalAlgHom hinj x` is surjective onto `R`. -/
theorem mvIntValuedEvalAlgHom_surjective (hinj : Function.Injective (algebraMap R S)) (x : σ → R) :
    Function.Surjective (mvIntValuedEvalAlgHom (σ := σ) hinj x) :=
  fun c ↦ ⟨algebraMap R (mvIntValued R σ S) c, (mvIntValuedEvalAlgHom hinj x).commutes c⟩

/-- Multivariate polynomial substitution preserves `R`-valued polynomials: when
`f ∈ mvIntValued R τ S`
and `g j ∈ mvIntValued R σ S` for every `j : τ`, then `aeval g f ∈ mvIntValued R σ S`. -/
theorem aeval_mem_mvIntValued {τ : Type*} {f : MvPolynomial τ S} (hf : f ∈ mvIntValued R τ S)
    {g : τ → MvPolynomial σ S} (hg : ∀ j : τ, g j ∈ mvIntValued R σ S) :
    aeval g f ∈ mvIntValued R σ S := by
  intro x
  let y : τ → R := fun j ↦ Classical.choose (hg j x)
  have hy : (fun j ↦ eval (algebraMap R S ∘ x) (g j)) = algebraMap R S ∘ y := by
    funext j
    exact (Classical.choose_spec (hg j x)).symm
  have hev : eval (algebraMap R S ∘ x) (aeval g f) = eval (algebraMap R S ∘ y) f := by
    simpa [hy] using comp_aeval_apply (f := g) (aeval (algebraMap R S ∘ x)) f
  rw [hev]
  exact hf y

/-- Variable renaming along `e : τ → σ` maps `mvIntValued R τ S` into `mvIntValued R σ S`. -/
theorem rename_mem_mvIntValued {τ : Type*} (e : τ → σ) {f : MvPolynomial τ S}
    (hf : f ∈ mvIntValued R τ S) : rename e f ∈ mvIntValued R σ S := by
  rw [rename_eq_aeval]
  exact aeval_mem_mvIntValued hf fun j ↦ X_mem_mvIntValued (e j)

variable (R S) in
/-- Variable renaming `R`-algebra homomorphism `mvIntValued R τ S →ₐ[R] mvIntValued R σ S`. -/
noncomputable def mvIntValuedRenameAlgHom {τ : Type*} (e : τ → σ) :
    mvIntValued R τ S →ₐ[R] mvIntValued R σ S where
  toFun f := ⟨rename e (f : MvPolynomial τ S), rename_mem_mvIntValued e f.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext (by
    change rename e (C (algebraMap R S c)) = C (algebraMap R S c)
    exact rename_C e _)

/-- Definitional unfolding of `MvPolynomial.mvIntValuedRenameAlgHom`. -/
theorem mvIntValuedRenameAlgHom_def {τ : Type*} (e : τ → σ) (f : mvIntValued R τ S) :
    mvIntValuedRenameAlgHom R S e f =
      ⟨rename e (f : MvPolynomial τ S), rename_mem_mvIntValued e f.property⟩ :=
  rfl

/-- Coercion of `mvIntValuedRenameAlgHom R S e f` to `MvPolynomial σ S` is `rename e f`. -/
@[simp, grind =]
theorem coe_mvIntValuedRenameAlgHom {τ : Type*} (e : τ → σ) (f : mvIntValued R τ S) :
    (mvIntValuedRenameAlgHom R S e f : MvPolynomial σ S) = rename e (f : MvPolynomial τ S) :=
  rfl

/-- When `e : τ → σ` is injective, `mvIntValuedRenameAlgHom R S e` is injective. -/
theorem mvIntValuedRenameAlgHom_injective {τ : Type*} {e : τ → σ} (he : Function.Injective e) :
    Function.Injective (mvIntValuedRenameAlgHom R S e) := fun _ _ hfg ↦
  Subtype.ext (rename_injective e he (congrArg Subtype.val hfg))

/-- Evaluating a univariate `R`-valued polynomial `p ∈ Polynomial.intValued R S` at `X i` lands in
`mvIntValued R σ S`. -/
theorem aeval_X_mem_mvIntValued (i : σ) {p : Polynomial S} (hp : p ∈ Polynomial.intValued R S) :
    Polynomial.aeval (X i : MvPolynomial σ S) p ∈ mvIntValued R σ S := by
  intro x
  have hev : eval (algebraMap R S ∘ x) (Polynomial.aeval (X i : MvPolynomial σ S) p) =
      p.eval (algebraMap R S (x i)) := by
    simpa using (Polynomial.aeval_algHom_apply (aeval (algebraMap R S ∘ x))
      (X i : MvPolynomial σ S) p).symm
  rw [hev]
  exact Polynomial.mem_intValued_iff.mp hp (x i)

/-- Specializing `X i ↦ Polynomial.X` and `X j ↦ 0` (`j ≠ i`) maps `mvIntValued R σ S` into
univariate `Polynomial.intValued R S`. -/
theorem aeval_single_X_mem_intValued [DecidableEq σ] (i : σ) {f : MvPolynomial σ S}
    (hf : f ∈ mvIntValued R σ S) :
    aeval (Pi.single i (Polynomial.X : Polynomial S)) f ∈ Polynomial.intValued R S := by
  rw [Polynomial.mem_intValued_iff]
  intro r
  have hcomp : (Polynomial.aeval (algebraMap R S r)).comp
      (aeval (Pi.single i (Polynomial.X : Polynomial S))) =
      aeval (algebraMap R S ∘ Pi.single i r) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hji : j = i
    · subst hji
      simp [Pi.single_eq_same]
    · simp [Pi.single_eq_of_ne hji]
  have hev : (aeval (Pi.single i (Polynomial.X : Polynomial S)) f).eval (algebraMap R S r) =
      eval (algebraMap R S ∘ Pi.single i r) f :=
    congr($hcomp f)
  rw [hev]
  exact hf (Pi.single i r)

variable (R S) in
/-- Coordinate embedding `Polynomial.intValued R S →ₐ[R] mvIntValued R σ S` sending `X ↦ X i`. -/
noncomputable def coordEmbedIntValuedAlgHom (i : σ) :
    Polynomial.intValued R S →ₐ[R] mvIntValued R σ S where
  toFun p := ⟨Polynomial.aeval (X i : MvPolynomial σ S) (p : Polynomial S),
    aeval_X_mem_mvIntValued i p.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext (by
    change Polynomial.aeval (X i : MvPolynomial σ S) (Polynomial.C (algebraMap R S c)) =
      C (algebraMap R S c)
    exact Polynomial.aeval_C _ _)

/-- Definitional unfolding of `MvPolynomial.coordEmbedIntValuedAlgHom`. -/
theorem coordEmbedIntValuedAlgHom_def (i : σ) (p : Polynomial.intValued R S) :
    coordEmbedIntValuedAlgHom R S i p =
      ⟨Polynomial.aeval (X i : MvPolynomial σ S) (p : Polynomial S),
        aeval_X_mem_mvIntValued i p.property⟩ :=
  rfl

/-- Coercion of `coordEmbedIntValuedAlgHom R S i p` to `MvPolynomial σ S` is
`Polynomial.aeval (X i) p`. -/
@[simp, grind =]
theorem coe_coordEmbedIntValuedAlgHom (i : σ) (p : Polynomial.intValued R S) :
    (coordEmbedIntValuedAlgHom R S i p : MvPolynomial σ S) =
      Polynomial.aeval (X i : MvPolynomial σ S) (p : Polynomial S) :=
  rfl

variable (R S) in
/-- Coordinate specialization retraction `mvIntValued R σ S →ₐ[R] Polynomial.intValued R S`
evaluating `X i ↦ Polynomial.X` and all other variables at `0`. -/
noncomputable def coordRetractIntValuedAlgHom (i : σ) :
    mvIntValued R σ S →ₐ[R] Polynomial.intValued R S := by
  classical
  exact
    { toFun := fun f ↦ ⟨aeval (Pi.single i (Polynomial.X : Polynomial S)) (f : MvPolynomial σ S),
        aeval_single_X_mem_intValued i f.property⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun c ↦ Subtype.ext (by
        change aeval (Pi.single i (Polynomial.X : Polynomial S)) (C (algebraMap R S c)) =
          Polynomial.C (algebraMap R S c)
        exact aeval_C _ _) }

/-- Coercion of `coordRetractIntValuedAlgHom R S i f` to `Polynomial S` evaluates `X i` at
`Polynomial.X` and every other variable at `0`. -/
@[simp, grind =]
theorem coe_coordRetractIntValuedAlgHom [DecidableEq σ] (i : σ) (f : mvIntValued R σ S) :
    (coordRetractIntValuedAlgHom R S i f : Polynomial S) =
      aeval (Pi.single i (Polynomial.X : Polynomial S)) (f : MvPolynomial σ S) := by
  let d₀ : DecidableEq σ := ‹DecidableEq σ›
  let d₁ : DecidableEq σ := Classical.decEq σ
  have hfn : @Pi.single σ (fun _ ↦ Polynomial S) _ d₁ i Polynomial.X =
      @Pi.single σ (fun _ ↦ Polynomial S) _ d₀ i Polynomial.X := by
    funext j
    by_cases hji : j = i <;> simp [Pi.single, Function.update, hji]
  change aeval (@Pi.single σ (fun _ ↦ Polynomial S) _ d₁ i Polynomial.X) (f : MvPolynomial σ S) = _
  rw [hfn]

/-- `coordRetractIntValuedAlgHom` is a left inverse to `coordEmbedIntValuedAlgHom`, exhibiting
`Polynomial.intValued R S` as an `R`-algebra retract of `mvIntValued R σ S` along any `i : σ`. -/
@[simp]
theorem coordRetract_comp_coordEmbed (i : σ) :
    (coordRetractIntValuedAlgHom R S i).comp (coordEmbedIntValuedAlgHom R S i) = AlgHom.id R _ := by
  classical
  ext p : 1
  apply Subtype.ext
  rw [AlgHom.comp_apply, AlgHom.id_apply, coe_coordRetractIntValuedAlgHom,
    coe_coordEmbedIntValuedAlgHom]
  have hcomp : (aeval (Pi.single i (Polynomial.X : Polynomial S))).comp
      (Polynomial.aeval (X i : MvPolynomial σ S)) = AlgHom.id S (Polynomial S) := by
    apply Polynomial.algHom_ext
    simp [Pi.single_eq_same]
  exact congr($hcomp (p : Polynomial S))

/-- Underlying polynomial characterization of `MvPolynomial.coordRetractIntValuedAlgHom`. -/
theorem coordRetractIntValuedAlgHom_def [DecidableEq σ] (i : σ) (f : mvIntValued R σ S) :
    coordRetractIntValuedAlgHom R S i f =
      ⟨aeval (Pi.single i (Polynomial.X : Polynomial S)) (f : MvPolynomial σ S),
        aeval_single_X_mem_intValued i f.property⟩ :=
  Subtype.ext (coe_coordRetractIntValuedAlgHom i f)

/-- Coordinate embedding `coordEmbedIntValuedAlgHom R S i` is injective for every `i : σ`. -/
theorem coordEmbedIntValuedAlgHom_injective (i : σ) :
    Function.Injective (coordEmbedIntValuedAlgHom (σ := σ) R S i) :=
  Function.LeftInverse.injective (g := coordRetractIntValuedAlgHom R S i)
    (fun p ↦ congr($((coordRetract_comp_coordEmbed (R := R) (S := S) i)) p))

/-- Consequently, `coordRetractIntValuedAlgHom R S i` is surjective for every `i : σ`. -/
theorem coordRetractIntValuedAlgHom_surjective (i : σ) :
    Function.Surjective (coordRetractIntValuedAlgHom R S i) :=
  Function.LeftInverse.surjective
    (fun p ↦ congr($((coordRetract_comp_coordEmbed (R := R) (S := S) i)) p))

/-- Translating variables by `algebraMap R S ∘ a` (`a : σ → R`) preserves `mvIntValued R σ S`. -/
theorem taylor_algebraMap_mem_mvIntValued (a : σ → R) {f : MvPolynomial σ S}
    (hf : f ∈ mvIntValued R σ S) :
    taylor (algebraMap R S ∘ a) f ∈ mvIntValued R σ S := by
  intro x
  rw [eval_taylor]
  have hadd : (algebraMap R S ∘ x) + (algebraMap R S ∘ a) = algebraMap R S ∘ (x + a) := by
    funext i
    simp [Pi.add_apply, map_add]
  rw [hadd]
  exact hf (x + a)

end CommSemiring

/-- The classical subalgebra `Int(ℤ^σ) = Int(ℤ^σ, ℚ)` of multivariate integer-valued polynomials in
`MvPolynomial σ ℚ`. -/
abbrev mvIntValuedInt (σ : Type*) : Subalgebra ℤ (MvPolynomial σ ℚ) := mvIntValued ℤ σ ℚ

/-! ### Directional and multi-index coordinate forward differences -/

section ForwardDiff

variable {σ S : Type*} [CommRing S]

/-- Over commutative rings, `mvIntValued R σ S` is closed under directional forward differences
`fwdDiff (algebraMap R S ∘ a)`. -/
theorem fwdDiff_algebraMap_mem_mvIntValued {R : Type*} [CommRing R] [Algebra R S] (a : σ → R)
    {f : MvPolynomial σ S} (hf : f ∈ mvIntValued R σ S) :
    fwdDiff (algebraMap R S ∘ a) f ∈ mvIntValued R σ S := by
  rw [fwdDiff_apply]
  exact (mvIntValued R σ S).sub_mem (taylor_algebraMap_mem_mvIntValued a hf) hf

variable (S) in
private noncomputable def coordStepEnd (i : σ) :
    Module.End S (MvPolynomial σ S) := by
  classical
  exact fwdDiff (Pi.single i (1 : S))

private lemma coordStepEnd_eq [DecidableEq σ] (i : σ) :
    coordStepEnd S i = fwdDiff (Pi.single i (1 : S)) := by
  change fwdDiff (@Pi.single σ (fun _ ↦ S) _ (Classical.decEq σ) i (1 : S)) =
    fwdDiff (Pi.single i (1 : S))
  congr 1
  funext j
  by_cases hji : j = i <;> simp [Pi.single, Function.update, hji]

private lemma coordStepEnd_comm (i j : σ) :
    Commute (coordStepEnd S i) (coordStepEnd S j) := by
  classical
  rw [coordStepEnd_eq, coordStepEnd_eq]
  exact fwdDiff_comp_comm _ _

private noncomputable def finsetCoordProd (s : Finset σ) (g : σ → ℕ) :
    Module.End S (MvPolynomial σ S) :=
  s.noncommProd (fun i ↦ (coordStepEnd S i) ^ (g i))
    (fun i _ j _ _ ↦ (coordStepEnd_comm i j).pow_pow (g i) (g j))

private lemma finsetCoordProd_empty (g : σ → ℕ) :
    finsetCoordProd (S := S) (∅ : Finset σ) g = 1 :=
  Finset.noncommProd_empty _ _

private lemma finsetCoordProd_insert [DecidableEq σ] {a : σ} {s : Finset σ} (ha : a ∉ s)
    (g : σ → ℕ) :
    finsetCoordProd (S := S) (insert a s) g =
      ((coordStepEnd S a) ^ (g a)) * finsetCoordProd (S := S) s g :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ ha

private lemma finsetCoordProd_commute (s : Finset σ) (g : σ → ℕ) (a : σ) (k : ℕ) :
    Commute (finsetCoordProd (S := S) s g) ((coordStepEnd S a) ^ k) :=
  (Finset.noncommProd_commute _ _ _ _ fun i _ ↦
    (coordStepEnd_comm a i).pow_pow k (g i)).symm

private lemma finsetCoordProd_subset {s₁ s₂ : Finset σ} (hsub : s₁ ⊆ s₂)
    (g : σ → ℕ) (hg : ∀ i ∈ s₂, i ∉ s₁ → g i = 0) :
    finsetCoordProd (S := S) s₁ g = finsetCoordProd (S := S) s₂ g := by
  classical
  induction s₂ using Finset.induction_on generalizing s₁ with
  | empty =>
    rw [Finset.subset_empty.mp hsub]
  | insert a s₂ ha ih =>
    by_cases has₁ : a ∈ s₁
    · have hsub' : s₁.erase a ⊆ s₂ := fun x hx ↦
        Finset.mem_of_mem_insert_of_ne (hsub (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx)
      have hins : insert a (s₁.erase a) = s₁ := Finset.insert_erase has₁
      rw [← hins, finsetCoordProd_insert (S := S) (Finset.notMem_erase a s₁),
        finsetCoordProd_insert (S := S) ha]
      congr 1
      refine ih hsub' fun i hi₂ hi₁ ↦ hg i (Finset.mem_insert_of_mem hi₂) ?_
      intro his₁
      exact hi₁ (Finset.mem_erase.mpr ⟨fun hia ↦ ha (hia ▸ hi₂), his₁⟩)
    · have hsub' : s₁ ⊆ s₂ := fun x hx ↦
        Finset.mem_of_mem_insert_of_ne (hsub hx) (fun hxa ↦ has₁ (hxa ▸ hx))
      have hga : g a = 0 := hg a (Finset.mem_insert_self a s₂) has₁
      rw [finsetCoordProd_insert (S := S) ha, hga, pow_zero, one_mul]
      exact ih hsub' fun i hi₂ hi₁ ↦ hg i (Finset.mem_insert_of_mem hi₂) hi₁

private lemma finsetCoordProd_add (s : Finset σ) (g₁ g₂ : σ → ℕ) :
    finsetCoordProd (S := S) s (fun i ↦ g₁ i + g₂ i) =
      finsetCoordProd (S := S) s g₁ * finsetCoordProd (S := S) s g₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetCoordProd_empty]
  | insert a s ha ih =>
    rw [finsetCoordProd_insert (S := S) ha, finsetCoordProd_insert (S := S) ha,
      finsetCoordProd_insert (S := S) ha,
      pow_add, ih]
    have hcomm := finsetCoordProd_commute (S := S) s g₁ a (g₂ a)
    calc
      ((coordStepEnd S a) ^ g₁ a * (coordStepEnd S a) ^ g₂ a) *
          (finsetCoordProd s g₁ * finsetCoordProd s g₂)
          = (coordStepEnd S a) ^ g₁ a *
              ((coordStepEnd S a) ^ g₂ a * finsetCoordProd s g₁) *
                finsetCoordProd s g₂ := by simp only [mul_assoc]
      _ = (coordStepEnd S a) ^ g₁ a *
            (finsetCoordProd s g₁ * (coordStepEnd S a) ^ g₂ a) *
              finsetCoordProd s g₂ := by rw [hcomm.symm.eq]
      _ = ((coordStepEnd S a) ^ g₁ a * finsetCoordProd s g₁) *
            ((coordStepEnd S a) ^ g₂ a * finsetCoordProd s g₂) := by
          simp only [mul_assoc]

variable (σ S) in
/-- The multi-index iterated unit coordinate forward-difference `S`-linear endomorphism
`Δ^m` on `MvPolynomial σ S`, constructed as the composition of `(fwdDiff (Pi.single i 1)) ^ (m i)`
across `i ∈ m.support`. -/
noncomputable def iterCoordFwdDiff (m : σ →₀ ℕ) : MvPolynomial σ S →ₗ[S] MvPolynomial σ S :=
  m.support.noncommProd
    (fun i ↦ (by classical exact fwdDiff (Pi.single i (1 : S))) ^ (m i))
    (fun i _ j _ _ ↦ by
      classical
      exact (show Commute (fwdDiff (Pi.single i (1 : S))) (fwdDiff (Pi.single j (1 : S))) from
        fwdDiff_comp_comm _ _).pow_pow (m i) (m j))

private lemma iterCoordFwdDiff_eq_finsetCoordProd (m : σ →₀ ℕ) :
    iterCoordFwdDiff σ S m = finsetCoordProd (S := S) m.support m := rfl

/-- Explicit `Finset.noncommProd` presentation of `MvPolynomial.iterCoordFwdDiff`. -/
theorem iterCoordFwdDiff_def [DecidableEq σ] (m : σ →₀ ℕ) :
    iterCoordFwdDiff σ S m =
      m.support.noncommProd (fun i ↦ (fwdDiff (Pi.single i (1 : S))) ^ (m i))
        (fun i _ j _ _ ↦
          (show Commute (fwdDiff (Pi.single i (1 : S))) (fwdDiff (Pi.single j (1 : S))) from
            fwdDiff_comp_comm _ _).pow_pow (m i) (m j)) := by
  change m.support.noncommProd (fun i ↦ (coordStepEnd S i) ^ (m i)) _ = _
  refine Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _
  rw [coordStepEnd_eq]

/-- The zero multi-index iterated coordinate forward difference is the identity linear map. -/
@[simp]
theorem iterCoordFwdDiff_zero :
    iterCoordFwdDiff σ S (0 : σ →₀ ℕ) = LinearMap.id := by
  rw [iterCoordFwdDiff_eq_finsetCoordProd]
  simp [finsetCoordProd_empty]
  rfl

/-- On a single coordinate multi-index `Finsupp.single i k`, `iterCoordFwdDiff` equals the `k`-th
power of `fwdDiff (Pi.single i 1)`. -/
theorem iterCoordFwdDiff_single [DecidableEq σ] (i : σ) (k : ℕ) :
    iterCoordFwdDiff σ S (Finsupp.single i k) = (fwdDiff (Pi.single i (1 : S))) ^ k := by
  rw [iterCoordFwdDiff_eq_finsetCoordProd,
    finsetCoordProd_subset Finsupp.support_single_subset (Finsupp.single i k)
      (fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj),
    show ({i} : Finset σ) = insert i ∅ from rfl,
    finsetCoordProd_insert (Finset.notMem_empty i), finsetCoordProd_empty, mul_one,
    Finsupp.single_eq_same, coordStepEnd_eq]

/-- Pointwise evaluation of `iterCoordFwdDiff σ S (Finsupp.single i k)` as the `k`-fold iterate of
`fwdDiff (Pi.single i 1)`. -/
theorem iterCoordFwdDiff_single_apply [DecidableEq σ] (i : σ) (k : ℕ) (f : MvPolynomial σ S) :
    iterCoordFwdDiff σ S (Finsupp.single i k) f = (fwdDiff (Pi.single i (1 : S)))^[k] f := by
  rw [iterCoordFwdDiff_single]
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']

/-- Iterated coordinate forward differences convert multi-index addition into composition of
endomorphisms. -/
theorem iterCoordFwdDiff_add (m₁ m₂ : σ →₀ ℕ) :
    iterCoordFwdDiff σ S (m₁ + m₂) =
      (iterCoordFwdDiff σ S m₁).comp (iterCoordFwdDiff σ S m₂) := by
  classical
  let s : Finset σ := m₁.support ∪ m₂.support
  rw [iterCoordFwdDiff_eq_finsetCoordProd, iterCoordFwdDiff_eq_finsetCoordProd,
    iterCoordFwdDiff_eq_finsetCoordProd,
    finsetCoordProd_subset (s₂ := s) Finsupp.support_add ⇑(m₁ + m₂)
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    finsetCoordProd_subset (s₂ := s) Finset.subset_union_left ⇑m₁
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    finsetCoordProd_subset (s₂ := s) Finset.subset_union_right ⇑m₂
      (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    ← Module.End.mul_eq_comp]
  have hfun : (⇑(m₁ + m₂) : σ → ℕ) = fun i ↦ m₁ i + m₂ i := by
    funext i
    exact add_apply m₁ m₂ i
  rw [hfun]
  exact finsetCoordProd_add s m₁ m₂

/-- Pointwise evaluation of `iterCoordFwdDiff σ S (m₁ + m₂)` as successive application of
`iterCoordFwdDiff σ S m₁` and `iterCoordFwdDiff σ S m₂`. -/
@[simp]
theorem iterCoordFwdDiff_add_apply (m₁ m₂ : σ →₀ ℕ) (f : MvPolynomial σ S) :
    iterCoordFwdDiff σ S (m₁ + m₂) f =
      iterCoordFwdDiff σ S m₁ (iterCoordFwdDiff σ S m₂ f) := by
  rw [iterCoordFwdDiff_add, LinearMap.comp_apply]

/-- Applying `iterCoordFwdDiff σ S m` lowers total degree by at least `m.degree`. -/
theorem totalDegree_iterCoordFwdDiff_le (m : σ →₀ ℕ) (p : MvPolynomial σ S) :
    (iterCoordFwdDiff σ S m p).totalDegree ≤ p.totalDegree - m.degree := by
  classical
  induction m using Finsupp.induction_linear generalizing p with
  | zero => simp
  | add m₁ m₂ ih₁ ih₂ =>
    rw [iterCoordFwdDiff_add_apply, map_add]
    exact (ih₁ (iterCoordFwdDiff σ S m₂ p)).trans
      ((Nat.sub_le_sub_right (ih₂ p) m₁.degree).trans (by omega))
  | single i k =>
    rw [iterCoordFwdDiff_single_apply, Finsupp.degree_single]
    exact totalDegree_iterate_fwdDiff_le (Pi.single i (1 : S)) k p

/-- If `p.totalDegree < m.degree`, then `iterCoordFwdDiff σ S m p = 0`. -/
theorem iterCoordFwdDiff_eq_zero_of_totalDegree_lt {m : σ →₀ ℕ} {p : MvPolynomial σ S}
    (hdeg : p.totalDegree < m.degree) : iterCoordFwdDiff σ S m p = 0 := by
  classical
  induction m using Finsupp.induction_linear generalizing p with
  | zero => simp at hdeg
  | add m₁ m₂ ih₁ ih₂ =>
    rw [map_add] at hdeg
    by_cases hm₁ : m₁ = 0
    · subst hm₁
      rw [map_zero, zero_add] at hdeg
      rw [zero_add]
      exact ih₂ hdeg
    · have hm₁_pos : 0 < m₁.degree :=
        Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff m₁).mp hm₁)
      rw [iterCoordFwdDiff_add_apply]
      refine ih₁ ?_
      have hle := totalDegree_iterCoordFwdDiff_le m₂ p
      omega
  | single i k =>
    rw [Finsupp.degree_single] at hdeg
    rw [iterCoordFwdDiff_single_apply]
    exact iterate_fwdDiff_eq_zero_of_totalDegree_lt (Pi.single i (1 : S)) hdeg

/-- Over commutative rings, `mvIntValued R σ S` is closed under `iterCoordFwdDiff σ S m` for every
multi-index `m : σ →₀ ℕ`. -/
theorem iterCoordFwdDiff_mem_mvIntValued {R : Type*} [CommRing R] [Algebra R S] (m : σ →₀ ℕ)
    {f : MvPolynomial σ S} (hf : f ∈ mvIntValued R σ S) :
    iterCoordFwdDiff σ S m f ∈ mvIntValued R σ S := by
  classical
  induction m using Finsupp.induction_linear generalizing f with
  | zero => simpa using hf
  | add m₁ m₂ ih₁ ih₂ =>
    rw [iterCoordFwdDiff_add_apply]
    exact ih₁ (ih₂ hf)
  | single i k =>
    rw [iterCoordFwdDiff_single_apply]
    induction k generalizing f with
    | zero => exact hf
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have h1 : Pi.single i (1 : S) = algebraMap R S ∘ Pi.single i (1 : R) := by
        funext j
        by_cases hji : j = i <;> simp [hji]
      refine ih ?_
      rw [h1]
      exact fwdDiff_algebraMap_mem_mvIntValued (Pi.single i (1 : R)) hf

/-- If `f` takes `ℤ`-values on all non-negative integer grid points `u : σ → ℕ`, then so does every
iterated coordinate difference `iterCoordFwdDiff σ K m f` (and in particular its evaluation at `0`
lies in `Set.range (Int.cast : ℤ → K)`). -/
theorem eval_zero_iterCoordFwdDiff_mem_intRange {K : Type*} [CommRing K] {f : MvPolynomial σ K}
    (hu : ∀ u : σ → ℕ, eval (fun i ↦ (u i : K)) f ∈ Set.range (Int.cast : ℤ → K))
    (m : σ →₀ ℕ) :
    eval 0 (iterCoordFwdDiff σ K m f) ∈ Set.range (Int.cast : ℤ → K) := by
  classical
  have hall : ∀ (m : σ →₀ ℕ) (p : MvPolynomial σ K),
      (∀ u : σ → ℕ, eval (fun i ↦ (u i : K)) p ∈ Set.range (Int.cast : ℤ → K)) →
      ∀ u : σ → ℕ, eval (fun i ↦ (u i : K)) (iterCoordFwdDiff σ K m p) ∈
        Set.range (Int.cast : ℤ → K) := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero =>
      intro p hp u
      simpa using hp u
    | add m₁ m₂ ih₁ ih₂ =>
      intro p hp u
      rw [iterCoordFwdDiff_add_apply]
      exact ih₁ _ (ih₂ p hp) u
    | single i k =>
      intro p hp
      induction k generalizing p with
      | zero =>
        intro u
        simpa [iterCoordFwdDiff_single_apply] using hp u
      | succ k ih =>
        intro u
        rw [iterCoordFwdDiff_single_apply, Function.iterate_succ_apply,
          ← iterCoordFwdDiff_single_apply]
        refine ih (fwdDiff (Pi.single i (1 : K)) p) (fun v ↦ ?_) u
        rw [fwdDiff_apply, map_sub, eval_taylor]
        let v' : σ → ℕ := v + Pi.single i (1 : ℕ)
        have hshift : (fun j ↦ (v j : K)) + Pi.single i (1 : K) =
            fun j ↦ (v' j : K) := by
          funext j
          by_cases hji : j = i <;> simp [v', hji, Pi.add_apply]
        rw [hshift]
        obtain ⟨z₁, hz₁⟩ := hp v'
        obtain ⟨z₂, hz₂⟩ := hp v
        exact ⟨z₁ - z₂, by rw [Int.cast_sub, hz₁, hz₂]⟩
  have h0 : (fun i : σ ↦ ((0 : σ → ℕ) i : K)) = (0 : σ → K) := by
    funext i
    simp
  simpa [h0] using hall m f hu 0

end ForwardDiff

/-- Negative membership witness: the constant polynomial `C (2⁻¹ : ℚ)` does not belong to
`mvIntValuedInt σ`. -/
theorem C_inv_two_notMem_mvIntValued (σ : Type*) :
    (C (2⁻¹ : ℚ) : MvPolynomial σ ℚ) ∉ mvIntValuedInt σ := fun h ↦ by
  obtain ⟨z, hz⟩ := h 0
  rw [eval_C, eq_intCast] at hz
  have hzInt : 2 * z = 1 := by exact_mod_cast (show 2 * (z : ℚ) = 1 by rw [hz]; norm_num)
  omega

/-- Concrete non-vacuity witness: there exists a polynomial in `MvPolynomial σ ℚ` belonging to
`mvIntValuedInt σ`. -/
theorem exists_mem_mvIntValuedInt (σ : Type*) :
    ∃ f : MvPolynomial σ ℚ, f ∈ mvIntValuedInt σ :=
  ⟨1, (mvIntValuedInt σ).one_mem⟩

/-- Concrete non-tautology witness: there exists a polynomial in `MvPolynomial σ ℚ` not belonging
to `mvIntValuedInt σ`. -/
theorem exists_notMem_mvIntValuedInt (σ : Type*) :
    ∃ f : MvPolynomial σ ℚ, f ∉ mvIntValuedInt σ :=
  ⟨C (2⁻¹ : ℚ), C_inv_two_notMem_mvIntValued σ⟩

end MvPolynomial
