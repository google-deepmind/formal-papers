module

public import PaperLib.Algebra.PolynomialIdentity.Defs.Variety
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.InvariantBasisNumber

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Non-Unital Polynomial Identities and Ordinary Codimensions

This module develops the foundations of polynomial identities for non-unital associative algebras
over commutative semirings and rings, ordinary verbal $T$-ideals, the multilinear space $P_n$, and
the ordinary codimension sequence $c_n(A)$:

1. **Non-unital free associative algebras (`NonUnitalFreeAlgebra`)**: realized directly as
   `MonoidAlgebra R (FreeSemigroup X)` with generator insertion `NonUnitalFreeAlgebra.of`,
   universal evaluation `NonUnitalFreeAlgebra.eval`, functorial variable renaming
   `NonUnitalFreeAlgebra.rename`, and coefficient preservation under injective renaming.
2. **Non-unital polynomial satisfaction, `PI`-algebras, and ordinary $T$-ideals**:
   `NonUnitalAlgebra.SatisfiesPoly`, `NonUnitalAlgebra.HasUnitWordCoeff`, `NonUnitalAlgebra.IsPI`,
   closure under algebraic operations, endomorphisms, surjective pushforward, and injective
   reflection, the unital-to-non-unital bridge `NonUnitalAlgebra.isPI_of_algebra_isPI`, `PI`
   theorems for commutative, nilpotent, and subsingleton non-unital algebras, and
   `NonUnitalAlgebra.ordinaryTIdeal`.
3. **Ordinary multilinear spaces and codimensions**: `FreeSemigroup.ofFin`, permutation words
   `NonUnitalFreeAlgebra.permWord`, permutation monomials `NonUnitalFreeAlgebra.permMonomial`, the
   multilinear submodule `NonUnitalFreeAlgebra.multilinearSubmodule` with canonical basis
   `NonUnitalFreeAlgebra.multilinearBasis` of rank `n!`, `NonUnitalAlgebra.codim` with the upper
   bound `codim F A n ≤ n!`, and separating `[Nontrivial]` witnesses over `ℚ`.

## Main declarations

- `NonUnitalFreeAlgebra`, `NonUnitalFreeAlgebra.of`, `NonUnitalFreeAlgebra.hom_ext`,
  `NonUnitalFreeAlgebra.eval`, `NonUnitalFreeAlgebra.comp_eval`, `NonUnitalFreeAlgebra.rename`,
  `NonUnitalFreeAlgebra.coeff_rename_of_injective`.
- `NonUnitalAlgebra.SatisfiesPoly`, `NonUnitalAlgebra.HasUnitWordCoeff`,
  `NonUnitalAlgebra.hasUnitWordCoeff_iff_ne_zero`, `NonUnitalAlgebra.IsPI`,
  `NonUnitalAlgebra.isPI_of_algebra_isPI`, `NonUnitalAlgebra.isPI_iff_exists_ne_zero`,
  `NonUnitalAlgebra.isPI_of_nonUnitalCommRing`, `NonUnitalAlgebra.isPI_of_subsingleton`,
  `NonUnitalAlgebra.isPI_of_nilpotent`, `NonUnitalAlgebra.ordinaryTIdeal`.
- `FreeSemigroup.ofFin`, `NonUnitalFreeAlgebra.permWord`, `NonUnitalFreeAlgebra.permMonomial`,
  `NonUnitalFreeAlgebra.multilinearSubmodule`, `NonUnitalFreeAlgebra.multilinearBasis`,
  `NonUnitalFreeAlgebra.finrank_multilinearSubmodule`, `NonUnitalAlgebra.codim`,
  `NonUnitalAlgebra.codim_zero`, `NonUnitalAlgebra.codim_le_factorial`.
- `NonUnitalAlgebra.isPI_rat`, `NonUnitalAlgebra.not_isPI_nonUnitalFreeAlgebra`,
  `NonUnitalAlgebra.not_isPI_nonUnitalFreeAlgebra_rat`, `NonUnitalAlgebra.codim_rat_eq_one`,
  `NonUnitalAlgebra.codim_nonUnitalFreeAlgebra_eq_factorial`.
-/

@[expose] public section

/-! ### 1. Non-unital free associative algebras, evaluation, and renaming -/

/-- The non-unital free associative algebra $R\langle X\rangle_+$ over a commutative semiring `R`
on an alphabet `X`, realized directly as the semigroup algebra `MonoidAlgebra R (FreeSemigroup X)`
of nonempty words in `X`. -/
abbrev NonUnitalFreeAlgebra (R X : Type*) [CommSemiring R] :=
  MonoidAlgebra R (FreeSemigroup X)

namespace NonUnitalFreeAlgebra

section GeneratorAndExt

variable {R X A : Type*} [CommSemiring R]

/-- The canonical generator insertion `x ↦ x` into `NonUnitalFreeAlgebra R X`. -/
noncomputable def of (x : X) : NonUnitalFreeAlgebra R X :=
  MonoidAlgebra.single (FreeSemigroup.of x) 1

/-- Definitional formula for `NonUnitalFreeAlgebra.of`. -/
theorem of_def (x : X) :
    of (R := R) x = MonoidAlgebra.single (FreeSemigroup.of x) 1 := rfl

@[simp, grind =]
theorem coeff_of [DecidableEq X] (x : X) (w : FreeSemigroup X) :
    (of (R := R) x).coeff w = if FreeSemigroup.of x = w then 1 else 0 := by
  simp only [of_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

@[simp, grind =]
theorem coeff_of_self (x : X) :
    (of (R := R) x).coeff (FreeSemigroup.of x) = 1 := by
  classical simp

/-- Two non-unital `R`-algebra homomorphisms out of `NonUnitalFreeAlgebra R X` are equal if they
agree on every generator `of x`. -/
@[ext high]
theorem hom_ext [NonUnitalNonAssocSemiring A] [DistribMulAction R A]
    {φ₁ φ₂ : NonUnitalFreeAlgebra R X →ₙₐ[R] A}
    (h : ∀ x : X, φ₁ (of x) = φ₂ (of x)) : φ₁ = φ₂ := by
  refine MonoidAlgebra.nonUnitalAlgHom_ext R fun w ↦ ?_
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => exact h x
  | ih2 x u _ hu =>
    have hmul : MonoidAlgebra.single (FreeSemigroup.of x * u) (1 : R) =
        of x * MonoidAlgebra.single u 1 := by
      rw [of_def, MonoidAlgebra.single_mul_single, one_mul]
    rw [hmul, map_mul, map_mul, h x, hu]

end GeneratorAndExt

section EvalAndRename

variable {R X Y Z A B : Type*} [CommSemiring R]
  [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

/-- Universal non-unital `R`-algebra evaluation homomorphism
`NonUnitalFreeAlgebra R X →ₙₐ[R] A` extending a valuation `v : X → A`. -/
noncomputable def eval (v : X → A) : NonUnitalFreeAlgebra R X →ₙₐ[R] A :=
  MonoidAlgebra.liftMagma R (FreeSemigroup.lift v)

/-- Definitional formula for `NonUnitalFreeAlgebra.eval` via `MonoidAlgebra.liftMagma`. -/
theorem eval_def (v : X → A) :
    eval (R := R) v = MonoidAlgebra.liftMagma R (FreeSemigroup.lift v) := rfl

@[simp, grind =]
theorem eval_of (v : X → A) (x : X) : eval (R := R) v (of x) = v x := by
  simp [eval_def, of_def]

@[simp, grind =]
theorem eval_single (v : X → A) (w : FreeSemigroup X) (r : R) :
    eval (R := R) v (MonoidAlgebra.single w r) = r • FreeSemigroup.lift v w := by
  have h1 : MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : R) := by
    ext u; simp [MonoidAlgebra.coeff_single]
  rw [h1, map_smul, eval_def]; simp

@[simp, grind =]
theorem eval_mul (v : X → A) (f g : NonUnitalFreeAlgebra R X) :
    eval (R := R) v (f * g) = eval (R := R) v f * eval (R := R) v g :=
  map_mul (eval v) f g

@[simp, grind =]
theorem eval_add (v : X → A) (f g : NonUnitalFreeAlgebra R X) :
    eval (R := R) v (f + g) = eval (R := R) v f + eval (R := R) v g :=
  map_add (eval v) f g

@[grind =]
theorem eval_smul (v : X → A) (r : R) (f : NonUnitalFreeAlgebra R X) :
    eval (R := R) v (r • f) = r • eval (R := R) v f :=
  map_smul (eval v) r f

/-- Post-composing `eval v` with a non-unital `R`-algebra homomorphism `ψ : A →ₙₐ[R] B` equals
`eval (ψ ∘ v)`. -/
theorem comp_eval (ψ : A →ₙₐ[R] B) (v : X → A) :
    ψ.comp (eval (R := R) v) = eval (R := R) (ψ ∘ v) := by
  ext x; simp

/-- Functorial variable renaming `NonUnitalFreeAlgebra R X →ₙₐ[R] NonUnitalFreeAlgebra R Y`
induced by `e : X → Y`. -/
noncomputable def rename (e : X → Y) :
    NonUnitalFreeAlgebra R X →ₙₐ[R] NonUnitalFreeAlgebra R Y :=
  eval (of ∘ e)

/-- Definitional formula for `NonUnitalFreeAlgebra.rename`. -/
theorem rename_def (e : X → Y) : rename (R := R) e = eval (of ∘ e) := rfl

@[simp, grind =]
theorem rename_of (e : X → Y) (x : X) : rename (R := R) e (of x) = of (e x) := by
  simp [rename_def]

@[simp]
theorem rename_id :
    rename (R := R) (@id X) = NonUnitalAlgHom.id R (NonUnitalFreeAlgebra R X) := by
  ext x; simp

@[simp]
theorem rename_comp (g : Y → Z) (e : X → Y) :
    (rename (R := R) g).comp (rename (R := R) e) = rename (R := R) (g ∘ e) := by
  ext x; simp

@[simp]
theorem rename_rename (g : Y → Z) (e : X → Y) (f : NonUnitalFreeAlgebra R X) :
    rename (R := R) g (rename (R := R) e f) = rename (R := R) (g ∘ e) f :=
  DFunLike.congr_fun (rename_comp g e) f

@[simp]
theorem eval_comp_rename (v : Y → A) (e : X → Y) :
    (eval (R := R) v).comp (rename (R := R) e) = eval (R := R) (v ∘ e) := by
  ext x; simp

@[simp]
theorem eval_rename_apply (v : Y → A) (e : X → Y) (f : NonUnitalFreeAlgebra R X) :
    eval (R := R) v (rename (R := R) e f) = eval (R := R) (v ∘ e) f :=
  DFunLike.congr_fun (eval_comp_rename v e) f

/-- `NonUnitalFreeAlgebra.rename e` agrees with `MonoidAlgebra.mapDomain (FreeSemigroup.map e)`. -/
theorem rename_eq_mapDomain (e : X → Y) (f : NonUnitalFreeAlgebra R X) :
    rename (R := R) e f = MonoidAlgebra.mapDomain (FreeSemigroup.map e) f := by
  have h : rename (R := R) e =
      MonoidAlgebra.mapDomainNonUnitalAlgHom R R (FreeSemigroup.map e) := by
    apply hom_ext; intro x
    change rename e (of x) = MonoidAlgebra.mapDomain (FreeSemigroup.map e) (of x)
    rw [rename_of, of_def x, of_def (e x), MonoidAlgebra.mapDomain_single, FreeSemigroup.map_of]
  exact DFunLike.congr_fun h f

@[simp, grind =]
theorem rename_single (e : X → Y) (w : FreeSemigroup X) (r : R) :
    rename (R := R) e (MonoidAlgebra.single w r) =
      MonoidAlgebra.single (FreeSemigroup.map e w) r := by
  rw [rename_eq_mapDomain, MonoidAlgebra.mapDomain_single]

/-- Injective variable renaming preserves word coefficients along `FreeSemigroup.map e`. -/
theorem coeff_rename_of_injective {e : X → Y} (he : Function.Injective e)
    (f : NonUnitalFreeAlgebra R X) (w : FreeSemigroup X) :
    (rename (R := R) e f).coeff (FreeSemigroup.map e w) = f.coeff w := by
  have hcomm : ∀ u : FreeSemigroup X,
      FreeSemigroup.toFreeMonoid (FreeSemigroup.map e u) =
        FreeMonoid.map e (FreeSemigroup.toFreeMonoid u) := fun u ↦ by
    induction u using FreeSemigroup.recOnMul with
    | ih1 x => rfl
    | ih2 x v _ ih => simp [ih]
  have hmap : Function.Injective (FreeSemigroup.map e) := fun ⟨a, as⟩ ⟨b, bs⟩ hab ↦ by
    have hto := congrArg FreeSemigroup.toFreeMonoid hab
    rw [hcomm, hcomm] at hto
    have hlist : (a :: as).map e = (b :: bs).map e := by
      simpa [FreeSemigroup.toFreeMonoid_mk_eq_cons] using congrArg FreeMonoid.toList hto
    have habs := List.map_injective_iff.mpr he hlist
    simp only [List.cons.injEq] at habs
    exact FreeSemigroup.ext habs.1 habs.2
  rw [rename_eq_mapDomain, MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.mapDomain_apply_of_injective hmap]

end EvalAndRename

end NonUnitalFreeAlgebra

/-! ### 2. Non-unital polynomial satisfaction, PI-algebras, and ordinary T-ideals -/

namespace NonUnitalAlgebra

/-- A non-unital `R`-algebra `A` **satisfies** a non-unital polynomial
`f : NonUnitalFreeAlgebra R X` if `NonUnitalFreeAlgebra.eval v f = 0` for every valuation
`v : X → A`. -/
def SatisfiesPoly (R A : Type*) [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] {X : Type*}
    (f : NonUnitalFreeAlgebra R X) : Prop :=
  ∀ v : X → A, NonUnitalFreeAlgebra.eval v f = 0

section SatisfiesPolySemiring

variable {R X Y A B : Type*} [CommSemiring R]
  [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

/-- Definitional formula for `NonUnitalAlgebra.SatisfiesPoly`. -/
theorem satisfiesPoly_def (f : NonUnitalFreeAlgebra R X) :
    SatisfiesPoly R A f = ∀ v : X → A, NonUnitalFreeAlgebra.eval v f = 0 := rfl

@[grind =]
theorem satisfiesPoly_iff {f : NonUnitalFreeAlgebra R X} :
    SatisfiesPoly R A f ↔ ∀ v : X → A, NonUnitalFreeAlgebra.eval v f = 0 := Iff.rfl

@[simp]
theorem satisfiesPoly_zero : SatisfiesPoly R A (0 : NonUnitalFreeAlgebra R X) :=
  fun _ ↦ map_zero _

/-- Non-unital polynomial identities of `A` are closed under addition. -/
theorem SatisfiesPoly.add {f g : NonUnitalFreeAlgebra R X}
    (hf : SatisfiesPoly R A f) (hg : SatisfiesPoly R A g) : SatisfiesPoly R A (f + g) :=
  fun v ↦ by rw [map_add, hf v, hg v, add_zero]

/-- Non-unital polynomial identities of `A` are closed under `R`-scalar multiplication. -/
theorem SatisfiesPoly.smul (r : R) {f : NonUnitalFreeAlgebra R X}
    (hf : SatisfiesPoly R A f) : SatisfiesPoly R A (r • f) :=
  fun v ↦ by rw [map_smul, hf v, smul_zero]

/-- Non-unital polynomial identities of `A` absorb multiplication on the left. -/
theorem SatisfiesPoly.mul_left (g : NonUnitalFreeAlgebra R X) {f : NonUnitalFreeAlgebra R X}
    (hf : SatisfiesPoly R A f) : SatisfiesPoly R A (g * f) :=
  fun v ↦ by rw [map_mul, hf v, mul_zero]

/-- Non-unital polynomial identities of `A` absorb multiplication on the right. -/
theorem SatisfiesPoly.mul_right {f : NonUnitalFreeAlgebra R X}
    (hf : SatisfiesPoly R A f) (g : NonUnitalFreeAlgebra R X) : SatisfiesPoly R A (f * g) :=
  fun v ↦ by rw [map_mul, hf v, zero_mul]

/-- Non-unital polynomial identities of `A` are closed under every non-unital `R`-algebra
homomorphism `φ : NonUnitalFreeAlgebra R X →ₙₐ[R] NonUnitalFreeAlgebra R Y`. -/
theorem SatisfiesPoly.comp_nonUnitalAlgHom
    (φ : NonUnitalFreeAlgebra R X →ₙₐ[R] NonUnitalFreeAlgebra R Y)
    {f : NonUnitalFreeAlgebra R X} (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R A (φ f) := fun v ↦ by
  have hcomp : (NonUnitalFreeAlgebra.eval v).comp φ =
      NonUnitalFreeAlgebra.eval (NonUnitalFreeAlgebra.eval v ∘ φ ∘ NonUnitalFreeAlgebra.of) := by
    ext x; simp
  rw [← NonUnitalAlgHom.comp_apply, hcomp]
  exact hf _

/-- Non-unital polynomial identities of `A` are closed under variable renaming. -/
theorem SatisfiesPoly.rename (e : X → Y) {f : NonUnitalFreeAlgebra R X}
    (hf : SatisfiesPoly R A f) : SatisfiesPoly R A (NonUnitalFreeAlgebra.rename e f) :=
  hf.comp_nonUnitalAlgHom (NonUnitalFreeAlgebra.rename e)

/-- Surjective `NonUnitalAlgHom` pushforward of non-unital polynomial satisfaction. -/
theorem SatisfiesPoly.of_surjective (φ : A →ₙₐ[R] B) (hφ : Function.Surjective φ)
    {f : NonUnitalFreeAlgebra R X} (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R B f := fun vB ↦ by
  choose vA hvA using fun x ↦ hφ (vB x)
  have hcomp : φ.comp (NonUnitalFreeAlgebra.eval vA) = NonUnitalFreeAlgebra.eval vB := by
    ext x; simpa using hvA x
  rw [← hcomp, NonUnitalAlgHom.comp_apply, hf vA, map_zero]

/-- Injective `NonUnitalAlgHom` reflection of non-unital polynomial satisfaction. -/
theorem SatisfiesPoly.of_injective (φ : A →ₙₐ[R] B) (hφ : Function.Injective φ)
    {f : NonUnitalFreeAlgebra R X} (hf : SatisfiesPoly R B f) :
    SatisfiesPoly R A f := fun vA ↦ hφ <| by
  rw [map_zero, ← NonUnitalAlgHom.comp_apply, NonUnitalFreeAlgebra.comp_eval]
  exact hf (φ ∘ vA)

end SatisfiesPolySemiring

section SatisfiesPolyRing

variable {R X A : Type*} [CommRing R]
  [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- Non-unital polynomial identities of a ring `A` are closed under negation. -/
theorem SatisfiesPoly.neg {f : NonUnitalFreeAlgebra R X} (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R A (-f) := fun v ↦ by rw [map_neg, hf v, neg_zero]

/-- Non-unital polynomial identities of a ring `A` are closed under subtraction. -/
theorem SatisfiesPoly.sub {f g : NonUnitalFreeAlgebra R X}
    (hf : SatisfiesPoly R A f) (hg : SatisfiesPoly R A g) : SatisfiesPoly R A (f - g) :=
  fun v ↦ by rw [map_sub, hf v, hg v, sub_zero]

end SatisfiesPolyRing

section HasUnitWordCoeffAndIsPI

variable {R X : Type*} [CommSemiring R]

/-- A non-unital polynomial `f : NonUnitalFreeAlgebra R X` has a **unit word coefficient** if some
nonempty word `w : FreeSemigroup X` appears in `f` with invertible scalar coefficient
`IsUnit (f.coeff w)`. -/
def HasUnitWordCoeff (f : NonUnitalFreeAlgebra R X) : Prop :=
  ∃ w : FreeSemigroup X, IsUnit (f.coeff w)

/-- Definitional formula for `NonUnitalAlgebra.HasUnitWordCoeff`. -/
theorem hasUnitWordCoeff_def (f : NonUnitalFreeAlgebra R X) :
    HasUnitWordCoeff f = ∃ w : FreeSemigroup X, IsUnit (f.coeff w) := rfl

@[grind =]
theorem hasUnitWordCoeff_iff {f : NonUnitalFreeAlgebra R X} :
    HasUnitWordCoeff f ↔ ∃ w : FreeSemigroup X, IsUnit (f.coeff w) := Iff.rfl

/-- Over a nontrivial semiring `R`, any polynomial with a unit word coefficient is nonzero. -/
theorem HasUnitWordCoeff.ne_zero [Nontrivial R] {f : NonUnitalFreeAlgebra R X}
    (hf : HasUnitWordCoeff f) : f ≠ 0 := by
  rintro rfl; obtain ⟨_, hw⟩ := hf; exact hw.ne_zero rfl

@[simp]
theorem not_hasUnitWordCoeff_zero [Nontrivial R] :
    ¬ HasUnitWordCoeff (0 : NonUnitalFreeAlgebra R X) := fun h ↦ h.ne_zero rfl

/-- Injective variable renaming preserves `HasUnitWordCoeff`. -/
theorem HasUnitWordCoeff.rename_of_injective {Y : Type*} {e : X → Y}
    (he : Function.Injective e) {f : NonUnitalFreeAlgebra R X} (hf : HasUnitWordCoeff f) :
    HasUnitWordCoeff (NonUnitalFreeAlgebra.rename e f) := by
  obtain ⟨w, hw⟩ := hf
  exact ⟨FreeSemigroup.map e w, by rwa [NonUnitalFreeAlgebra.coeff_rename_of_injective he]⟩

end HasUnitWordCoeffAndIsPI

section HasUnitWordCoeffField

variable {F X : Type*} [Field F]

/-- Over a field `F`, a non-unital polynomial has a unit word coefficient if and only if it is
nonzero. -/
@[simp]
theorem hasUnitWordCoeff_iff_ne_zero {f : NonUnitalFreeAlgebra F X} :
    HasUnitWordCoeff f ↔ f ≠ 0 := by
  refine ⟨HasUnitWordCoeff.ne_zero, fun hf ↦ ?_⟩
  obtain ⟨w, hw⟩ := Finsupp.ne_iff.mp (show f.coeff ≠ 0 by simpa using hf)
  exact ⟨w, hw.isUnit⟩

end HasUnitWordCoeffField

section IsPI

/-- A non-unital `R`-algebra `A` is a **polynomial identity (`PI`) algebra** if it satisfies some
non-unital polynomial `f : NonUnitalFreeAlgebra R (Fin d)` having at least one unit word
coefficient. -/
def IsPI (R A : Type*) [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : Prop :=
  ∃ (d : ℕ) (f : NonUnitalFreeAlgebra R (Fin d)),
    HasUnitWordCoeff f ∧ SatisfiesPoly R A f

section Semiring

variable {R A B : Type*} [CommSemiring R]
  [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]

/-- Definitional formula for `NonUnitalAlgebra.IsPI`. -/
theorem isPI_def :
    IsPI R A = ∃ (d : ℕ) (f : NonUnitalFreeAlgebra R (Fin d)),
      HasUnitWordCoeff f ∧ SatisfiesPoly R A f := rfl

@[grind =]
theorem isPI_iff :
    IsPI R A ↔ ∃ (d : ℕ) (f : NonUnitalFreeAlgebra R (Fin d)),
      HasUnitWordCoeff f ∧ SatisfiesPoly R A f := Iff.rfl

/-- Surjective pushforward of the non-unital `PI` property along `NonUnitalAlgHom`. -/
theorem IsPI.of_surjective (hA : IsPI R A) (φ : A →ₙₐ[R] B) (hφ : Function.Surjective φ) :
    IsPI R B := by
  obtain ⟨d, f, hunit, hsat⟩ := hA; exact ⟨d, f, hunit, hsat.of_surjective φ hφ⟩

/-- Injective reflection of the non-unital `PI` property along `NonUnitalAlgHom`. -/
theorem IsPI.of_injective (hB : IsPI R B) (φ : A →ₙₐ[R] B) (hφ : Function.Injective φ) :
    IsPI R A := by
  obtain ⟨d, f, hunit, hsat⟩ := hB; exact ⟨d, f, hunit, hsat.of_injective φ hφ⟩

/-- Every subsingleton non-unital `R`-algebra `A` is a non-unital `PI`-algebra over `R`,
satisfying the degree-one monic polynomial `of 0`. -/
theorem isPI_of_subsingleton [Subsingleton A] : IsPI R A :=
  ⟨1, NonUnitalFreeAlgebra.of 0, ⟨FreeSemigroup.of 0, by simp⟩,
    fun _ ↦ Subsingleton.elim _ _⟩

/-- Bridge theorem: every unital `R`-algebra `U` satisfying `Algebra.IsPI R U` also satisfies
`NonUnitalAlgebra.IsPI R U` when viewed as a non-unital `R`-algebra. -/
theorem isPI_of_algebra_isPI {U : Type*} [Semiring U] [Algebra R U] [Algebra.IsPI R U] :
    IsPI R U := by
  obtain ⟨d, f, ⟨w₀, hw₀⟩, hsat⟩ :=
    Algebra.isPI_iff_exists_fin.mp (inferInstance : Algebra.IsPI R U)
  let tailGen : FreeSemigroup (Fin (d + 1)) := FreeSemigroup.of (Fin.last d)
  let shiftWord : FreeMonoid (Fin d) → FreeSemigroup (Fin (d + 1)) := fun u ↦
    match u.toList with
    | [] => tailGen
    | y :: ys => ⟨y.castSucc, ys.map Fin.castSucc⟩ * tailGen
  have hform : ∀ u : FreeMonoid (Fin d),
      (FreeSemigroup.toFreeMonoid (shiftWord u)).toList =
        u.toList.map Fin.castSucc ++ [Fin.last d] := fun u ↦ by
    cases hu : u.toList with
    | nil => simp [shiftWord, hu, tailGen]
    | cons y ys => simp [shiftWord, hu, tailGen, FreeSemigroup.toFreeMonoid_mk_eq_cons]
  have hshift_inj : Function.Injective shiftWord := fun u₁ u₂ h ↦ by
    have hlist : u₁.toList.map Fin.castSucc ++ [Fin.last d] =
        u₂.toList.map Fin.castSucc ++ [Fin.last d] := by
      simpa [hform] using congrArg (FreeMonoid.toList ∘ FreeSemigroup.toFreeMonoid) h
    exact FreeMonoid.ext <| List.map_injective_iff.mpr (Fin.castSucc_injective d)
      (List.append_cancel_right hlist)
  let g : NonUnitalFreeAlgebra R (Fin (d + 1)) :=
    MonoidAlgebra.mapDomain shiftWord (FreeAlgebra.equivMonoidAlgebraFreeMonoid f)
  have hg_coeff : g.coeff (shiftWord w₀) = FreeAlgebra.wordCoeff f w₀ := by
    rw [FreeAlgebra.wordCoeff_def]
    simp [g, MonoidAlgebra.mapDomain, Finsupp.mapDomain_apply_of_injective hshift_inj]
  refine ⟨d + 1, g, ⟨shiftWord w₀, hg_coeff ▸ hw₀⟩, fun v ↦ ?_⟩
  have heval_shift : ∀ u : FreeMonoid (Fin d),
      FreeSemigroup.lift v (shiftWord u) =
        FreeMonoid.lift (v ∘ Fin.castSucc) u * v (Fin.last d) := fun u ↦ by
    induction u using FreeMonoid.inductionOn' with
    | one => simp [shiftWord, tailGen]
    | of_mul a u ih =>
      have hmul_shift : shiftWord (FreeMonoid.of a * u) =
          FreeSemigroup.of a.castSucc * shiftWord u := by
        cases hu : u.toList with
        | nil =>
          obtain rfl : u = 1 := FreeMonoid.ext hu
          simp [shiftWord, tailGen]; rfl
        | cons b bs =>
          have hcons : (FreeMonoid.of a * u).toList = a :: b :: bs := by
            rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, hu]; rfl
          simp only [shiftWord, hcons, hu, List.map_cons]; rfl
      rw [hmul_shift, map_mul, FreeSemigroup.lift_of, ih, map_mul, FreeMonoid.lift_eval_of,
        Function.comp_apply, mul_assoc]
  have hlin : ∀ m : MonoidAlgebra R (FreeMonoid (Fin d)),
      NonUnitalFreeAlgebra.eval v (MonoidAlgebra.mapDomain shiftWord m) =
        MonoidAlgebra.lift R U (FreeMonoid (Fin d))
          (FreeMonoid.lift (v ∘ Fin.castSucc)) m * v (Fin.last d) := fun m ↦ by
    induction m using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, add_mul, hx, hy]
    | single u r =>
      rw [MonoidAlgebra.mapDomain_single, NonUnitalFreeAlgebra.eval_single,
        MonoidAlgebra.lift_single, heval_shift, smul_mul_assoc]
  have hlift_eq : (MonoidAlgebra.lift R U (FreeMonoid (Fin d))
      (FreeMonoid.lift (v ∘ Fin.castSucc))).comp
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom =
      FreeAlgebra.lift R (v ∘ Fin.castSucc) := by
    ext x; simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  rw [show g = MonoidAlgebra.mapDomain shiftWord _ from rfl, hlin,
    show MonoidAlgebra.lift R U (FreeMonoid (Fin d)) (FreeMonoid.lift (v ∘ Fin.castSucc))
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid f) = FreeAlgebra.lift R (v ∘ Fin.castSucc) f
      from DFunLike.congr_fun hlift_eq f,
    hsat (v ∘ Fin.castSucc), zero_mul]

end Semiring

section CommAndNilpotent

/-- Every commutative non-unital `R`-algebra over a commutative ring `R` satisfies the
non-unital commutator identity $x_0 x_1 - x_1 x_0 = 0$ and is therefore a non-unital
`PI`-algebra. -/
theorem isPI_of_nonUnitalCommRing {R A : Type*} [CommRing R] [NonUnitalCommRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : IsPI R A := by
  let c : NonUnitalFreeAlgebra R (Fin 2) :=
    NonUnitalFreeAlgebra.of 0 * NonUnitalFreeAlgebra.of 1 -
      NonUnitalFreeAlgebra.of 1 * NonUnitalFreeAlgebra.of 0
  have hword : c.coeff (FreeSemigroup.of 0 * FreeSemigroup.of 1) = 1 := by
    simp only [c, NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_sub, sub_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hne : FreeSemigroup.of (0 : Fin 2) * FreeSemigroup.of 1 ≠
        FreeSemigroup.of (1 : Fin 2) * FreeSemigroup.of 0 := by
      intro h
      have hhd := congrArg FreeSemigroup.head h
      exact absurd hhd (by decide)
    simp [hne]
  refine ⟨2, c, ⟨FreeSemigroup.of 0 * FreeSemigroup.of 1, hword ▸ isUnit_one⟩, fun v ↦ ?_⟩
  simp [c, mul_comm]

end CommAndNilpotent

section Field

variable {F A : Type*} [Field F]
  [NonUnitalSemiring A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]

/-- Over a field `F`, a non-unital `F`-algebra `A` is a `PI`-algebra if and only if it satisfies
some nonzero polynomial in `NonUnitalFreeAlgebra F (Fin d)`. -/
theorem isPI_iff_exists_ne_zero :
    IsPI F A ↔ ∃ (d : ℕ) (f : NonUnitalFreeAlgebra F (Fin d)),
      f ≠ 0 ∧ SatisfiesPoly F A f := by
  simp [isPI_iff]

end Field

end IsPI

section OrdinaryTIdeal

variable (R A X : Type*) [CommRing R]
  [NonUnitalRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- The **ordinary $T$-ideal** $\mathrm{Id}_R^+(A) \subseteq R\langle X\rangle_+$ of a non-unital
`R`-algebra `A` on alphabet `X`, defined as the `R`-submodule of all non-unital polynomials
satisfied by `A`. -/
def ordinaryTIdeal : Submodule R (NonUnitalFreeAlgebra R X) where
  carrier := {f | SatisfiesPoly R A f}
  zero_mem' := satisfiesPoly_zero
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

variable {R A X}

@[simp, grind =]
theorem mem_ordinaryTIdeal_iff {f : NonUnitalFreeAlgebra R X} :
    f ∈ ordinaryTIdeal R A X ↔ SatisfiesPoly R A f := Iff.rfl

/-- Left ideal absorption for `ordinaryTIdeal`. -/
theorem ordinaryTIdeal_mul_left (g : NonUnitalFreeAlgebra R X)
    {f : NonUnitalFreeAlgebra R X} (hf : f ∈ ordinaryTIdeal R A X) :
    g * f ∈ ordinaryTIdeal R A X := hf.mul_left g

/-- Right ideal absorption for `ordinaryTIdeal`. -/
theorem ordinaryTIdeal_mul_right {f : NonUnitalFreeAlgebra R X}
    (hf : f ∈ ordinaryTIdeal R A X) (g : NonUnitalFreeAlgebra R X) :
    f * g ∈ ordinaryTIdeal R A X := hf.mul_right g

/-- Endomorphism and substitution closure for `ordinaryTIdeal`. -/
theorem ordinaryTIdeal_comp_nonUnitalAlgHom {Y : Type*}
    (φ : NonUnitalFreeAlgebra R X →ₙₐ[R] NonUnitalFreeAlgebra R Y)
    {f : NonUnitalFreeAlgebra R X} (hf : f ∈ ordinaryTIdeal R A X) :
    φ f ∈ ordinaryTIdeal R A Y := hf.comp_nonUnitalAlgHom φ

end OrdinaryTIdeal

end NonUnitalAlgebra

/-! ### 3. Ordinary multilinear spaces, permutation bases, and codimensions -/

namespace FreeSemigroup

section OfFin

variable {X Y : Type*}

/-- The nonempty word `v 0 * v 1 * ⋯ * v (n - 1)` in `FreeSemigroup X` built from a tuple
`v : Fin n → X` for `0 < n`. -/
def ofFin {n : ℕ} (hn : 0 < n) (v : Fin n → X) : FreeSemigroup X :=
  ⟨v ⟨0, hn⟩, List.ofFn fun i : Fin (n - 1) ↦ v ⟨i.val + 1, by omega⟩⟩

/-- Definitional formula for `FreeSemigroup.ofFin`. -/
theorem ofFin_def {n : ℕ} (hn : 0 < n) (v : Fin n → X) :
    ofFin hn v = ⟨v ⟨0, hn⟩, List.ofFn fun i : Fin (n - 1) ↦ v ⟨i.val + 1, by omega⟩⟩ := rfl

@[simp]
theorem ofFin_one (v : Fin 1 → X) :
    ofFin Nat.zero_lt_one v = FreeSemigroup.of (v 0) := by
  simp [ofFin_def, FreeSemigroup.of]

@[simp]
theorem length_ofFin {n : ℕ} (hn : 0 < n) (v : Fin n → X) :
    (ofFin hn v).length = n := by
  simp only [ofFin_def, FreeSemigroup.length, List.length_ofFn]; omega

/-- Under `FreeSemigroup.toFreeMonoid`, `ofFin hn v` embeds as `FreeMonoid.ofList (List.ofFn v)`. -/
@[simp, grind =]
theorem toFreeMonoid_ofFin {n : ℕ} (hn : 0 < n) (v : Fin n → X) :
    toFreeMonoid (ofFin hn v) = FreeMonoid.ofList (List.ofFn v) := by
  rcases n with _ | m
  · omega
  · rw [ofFin_def, toFreeMonoid_mk_eq_cons]; congr 1; rw [List.ofFn_succ]; rfl

/-- `FreeSemigroup.ofFin hn` is injective on tuples `Fin n → X`. -/
theorem ofFin_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (ofFin (X := X) hn) := fun v₁ v₂ h ↦ by
  have hlist : List.ofFn v₁ = List.ofFn v₂ := by
    simpa [toFreeMonoid_ofFin] using congrArg (FreeMonoid.toList ∘ toFreeMonoid) h
  ext i
  simpa using congrArg (fun l : List X ↦ l[i.val]?) hlist

@[simp]
theorem ofFin_inj {n : ℕ} (hn : 0 < n) {v₁ v₂ : Fin n → X} :
    ofFin hn v₁ = ofFin hn v₂ ↔ v₁ = v₂ := (ofFin_injective hn).eq_iff

@[simp, grind =]
theorem map_ofFin (e : X → Y) {n : ℕ} (hn : 0 < n) (v : Fin n → X) :
    FreeSemigroup.map e (ofFin hn v) = ofFin hn (e ∘ v) := by
  apply toFreeMonoid_injective
  have hcomm : ∀ u : FreeSemigroup X,
      toFreeMonoid (FreeSemigroup.map e u) = FreeMonoid.map e (toFreeMonoid u) := fun u ↦ by
    induction u using FreeSemigroup.recOnMul with
    | ih1 x => rfl
    | ih2 x w _ ih => simp [ih]
  rw [hcomm, toFreeMonoid_ofFin, toFreeMonoid_ofFin]; ext1; simp [List.map_ofFn]

/-- Evaluating `FreeSemigroup.lift g` on `ofFin hn v` in a monoid `M` agrees with
`(List.ofFn (g ∘ v)).prod`. -/
theorem lift_ofFin_eq_prod {M : Type*} [Monoid M] (g : X → M) {n : ℕ} (hn : 0 < n)
    (v : Fin n → X) :
    FreeSemigroup.lift g (ofFin hn v) = (List.ofFn fun i : Fin n ↦ g (v i)).prod := by
  have hhom : FreeSemigroup.lift g = (FreeMonoid.lift g).toMulHom.comp toFreeMonoid :=
    FreeSemigroup.hom_ext (funext fun x ↦ by simp)
  have happ := DFunLike.congr_fun hhom (ofFin hn v)
  change FreeSemigroup.lift g (ofFin hn v) = FreeMonoid.lift g (toFreeMonoid (ofFin hn v)) at happ
  rw [happ, toFreeMonoid_ofFin]
  have hl : ∀ l : List X, FreeMonoid.lift g (FreeMonoid.ofList l) = (l.map g).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons a as ih => rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, ih]; simp
  rw [hl, List.map_ofFn]; rfl

/-- Concatenation formula for `FreeSemigroup.ofFin` along `Fin.append`. -/
theorem ofFin_mul_ofFin {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : Fin m → X) (v : Fin n → X) :
    ofFin hm u * ofFin hn v = ofFin (Nat.add_pos_left hm n) (Fin.append u v) := by
  apply toFreeMonoid_injective
  rw [map_mul, toFreeMonoid_ofFin, toFreeMonoid_ofFin, toFreeMonoid_ofFin,
    ← FreeMonoid.ofList_append, List.ofFn_fin_append]

/-- Step formula `ofFin (Nat.succ_pos n) v = of (v 0) * ofFin hn (v ∘ Fin.succ)` for `0 < n`. -/
theorem ofFin_succ {n : ℕ} (hn : 0 < n) (v : Fin (n + 1) → X) :
    ofFin (Nat.succ_pos n) v = FreeSemigroup.of (v 0) * ofFin hn (v ∘ Fin.succ) := by
  apply toFreeMonoid_injective
  rw [map_mul, toFreeMonoid_of, toFreeMonoid_ofFin, toFreeMonoid_ofFin, List.ofFn_succ,
    FreeMonoid.ofList_cons]
  rfl

/-- Evaluating `FreeSemigroup.lift g` on `ofFin (Nat.succ_pos n) v` in any semigroup `S` splits off
the first factor `g (v 0)`. -/
theorem lift_ofFin_succ {S : Type*} [Semigroup S] (g : X → S) {n : ℕ} (hn : 0 < n)
    (v : Fin (n + 1) → X) :
    FreeSemigroup.lift g (ofFin (Nat.succ_pos n) v) =
      g (v 0) * FreeSemigroup.lift g (ofFin hn (v ∘ Fin.succ)) := by
  rw [ofFin_succ hn v, map_mul, FreeSemigroup.lift_of]

end OfFin

end FreeSemigroup

namespace NonUnitalFreeAlgebra

section MultilinearSpace

/-- The multilinear permutation word $x_{\sigma(0)} x_{\sigma(1)} \cdots x_{\sigma(n-1)}$ in
`FreeSemigroup (Fin n)` for `0 < n` and `σ : Equiv.Perm (Fin n)`. -/
def permWord {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : FreeSemigroup (Fin n) :=
  FreeSemigroup.ofFin hn σ

/-- Definitional formula for `NonUnitalFreeAlgebra.permWord`. -/
theorem permWord_def {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    permWord hn σ = FreeSemigroup.ofFin hn σ := rfl

/-- Injectivity of `permWord hn` on permutations `Equiv.Perm (Fin n)`. -/
theorem permWord_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (permWord hn) := fun _ _ h ↦
  Equiv.ext fun i ↦ congrFun (FreeSemigroup.ofFin_injective hn h) i

@[simp]
theorem permWord_inj {n : ℕ} (hn : 0 < n) {σ τ : Equiv.Perm (Fin n)} :
    permWord hn σ = permWord hn τ ↔ σ = τ := (permWord_injective hn).eq_iff

@[simp, grind =]
theorem map_perm_permWord {n : ℕ} (hn : 0 < n) (σ τ : Equiv.Perm (Fin n)) :
    FreeSemigroup.map σ (permWord hn τ) = permWord hn (σ * τ) := by
  rw [permWord_def, FreeSemigroup.map_ofFin, permWord_def]; rfl

/-- The monic multilinear permutation monomial
$x_{\sigma(0)} x_{\sigma(1)} \cdots x_{\sigma(n-1)} \in R\langle x_0, \dots, x_{n-1}\rangle_+$
for `0 < n` and `σ : Equiv.Perm (Fin n)`. -/
noncomputable def permMonomial {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) : NonUnitalFreeAlgebra R (Fin n) :=
  MonoidAlgebra.single (permWord hn σ) 1

/-- Definitional formula for `NonUnitalFreeAlgebra.permMonomial`. -/
theorem permMonomial_def {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) :
    permMonomial (R := R) hn σ = MonoidAlgebra.single (permWord hn σ) 1 := rfl

@[simp, grind =]
theorem coeff_permMonomial {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (w : FreeSemigroup (Fin n)) :
    (permMonomial (R := R) hn σ).coeff w = if permWord hn σ = w then 1 else 0 := by
  simp only [permMonomial_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

@[grind =]
theorem coeff_permMonomial_permWord {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (σ τ : Equiv.Perm (Fin n)) :
    (permMonomial (R := R) hn σ).coeff (permWord hn τ) = if σ = τ then 1 else 0 := by simp

theorem coeff_sum_permMonomial {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (c : Equiv.Perm (Fin n) → R) (σ : Equiv.Perm (Fin n)) :
    (∑ τ : Equiv.Perm (Fin n), c τ • permMonomial (R := R) hn τ).coeff (permWord hn σ) = c σ := by
  rw [MonoidAlgebra.coeff_sum, sum_apply,
    Finset.sum_eq_single σ (fun τ _ hτσ ↦ by simp [MonoidAlgebra.coeff_smul, hτσ])
      (fun hσ ↦ absurd (Finset.mem_univ σ) hσ)]
  simp

@[simp, grind =]
theorem rename_perm_permMonomial {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (σ τ : Equiv.Perm (Fin n)) :
    rename (R := R) σ (permMonomial hn τ) = permMonomial hn (σ * τ) := by
  rw [permMonomial_def, rename_single, map_perm_permWord, permMonomial_def]

@[simp, grind =]
theorem eval_permMonomial {R A : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (v : Fin n → A) :
    eval (R := R) v (permMonomial hn σ) = FreeSemigroup.lift v (permWord hn σ) := by
  simp [permMonomial_def]

/-- The **ordinary multilinear space** $P_n(R) \subseteq R\langle x_0, \dots, x_{n-1}\rangle_+$
of degree `n`: spanned by all permutation monomials `permMonomial hn σ` when `0 < n`, and `⊥` at
`n = 0` (since `NonUnitalFreeAlgebra` has no empty word). -/
noncomputable def multilinearSubmodule (R : Type*) [CommSemiring R] (n : ℕ) :
    Submodule R (NonUnitalFreeAlgebra R (Fin n)) :=
  if hn : 0 < n then Submodule.span R (Set.range (permMonomial (R := R) hn)) else ⊥

/-- Definitional formula for `NonUnitalFreeAlgebra.multilinearSubmodule`. -/
theorem multilinearSubmodule_def (R : Type*) [CommSemiring R] (n : ℕ) :
    multilinearSubmodule R n =
      if hn : 0 < n then Submodule.span R (Set.range (permMonomial (R := R) hn)) else ⊥ := rfl

@[simp]
theorem multilinearSubmodule_zero (R : Type*) [CommSemiring R] :
    multilinearSubmodule R 0 = ⊥ := by simp [multilinearSubmodule_def]

/-- For `0 < n`, `multilinearSubmodule R n` is the `R`-span of `Set.range (permMonomial hn)`. -/
theorem multilinearSubmodule_pos (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n) :
    multilinearSubmodule R n = Submodule.span R (Set.range (permMonomial (R := R) hn)) := by
  simp [multilinearSubmodule_def, hn]

/-- Every permutation monomial `permMonomial hn σ` lies in `multilinearSubmodule R n`. -/
theorem permMonomial_mem_multilinearSubmodule {R : Type*} [CommSemiring R] {n : ℕ}
    (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    permMonomial (R := R) hn σ ∈ multilinearSubmodule R n := by
  rw [multilinearSubmodule_pos R hn]; exact Submodule.subset_span ⟨σ, rfl⟩

/-- Expansion formula: `f ∈ multilinearSubmodule R n` (`0 < n`) if and only if `f` equals the sum of
its permutation-word coefficients against `permMonomial hn σ`. -/
theorem mem_multilinearSubmodule_iff {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n)
    {f : NonUnitalFreeAlgebra R (Fin n)} :
    f ∈ multilinearSubmodule R n ↔
      f = ∑ σ : Equiv.Perm (Fin n), f.coeff (permWord hn σ) • permMonomial hn σ := by
  rw [multilinearSubmodule_pos R hn]
  refine ⟨fun hf ↦ Submodule.span_induction
    (p := fun (g : NonUnitalFreeAlgebra R (Fin n)) _ ↦
      g = ∑ σ : Equiv.Perm (Fin n), g.coeff (permWord hn σ) • permMonomial hn σ)
    ?_ (by simp) ?_ ?_ hf, fun hf ↦ ?_⟩
  · rintro _ ⟨τ, rfl⟩
    rw [Finset.sum_eq_single τ (fun σ _ hστ ↦ by simp [Ne.symm hστ])
      (fun hτ ↦ absurd (Finset.mem_univ τ) hτ)]
    simp
  · intro g₁ g₂ _ _ hg₁ hg₂
    simp [MonoidAlgebra.coeff_add, add_apply, add_smul, Finset.sum_add_distrib,
      ← hg₁, ← hg₂]
  · intro r g _ hg
    simp [MonoidAlgebra.coeff_smul, smul_apply, mul_smul, ← Finset.smul_sum, ← hg]
  · rw [hf]
    exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

/-- Outside `{permWord hn σ | σ}`, every word coefficient of `f ∈ multilinearSubmodule R n`
vanishes. -/
theorem coeff_eq_zero_of_mem_multilinearSubmodule {R : Type*} [CommSemiring R] {n : ℕ}
    (hn : 0 < n) {f : NonUnitalFreeAlgebra R (Fin n)} (hf : f ∈ multilinearSubmodule R n)
    {w : FreeSemigroup (Fin n)} (hw : ∀ σ : Equiv.Perm (Fin n), w ≠ permWord hn σ) :
    f.coeff w = 0 := by
  rw [(mem_multilinearSubmodule_iff hn).mp hf, MonoidAlgebra.coeff_sum, sum_apply]
  exact Finset.sum_eq_zero fun σ _ ↦ by simp [MonoidAlgebra.coeff_smul, Ne.symm (hw σ)]

/-- Canonical `R`-basis of `multilinearSubmodule R n` indexed by `Equiv.Perm (Fin n)` for
`0 < n`. -/
noncomputable def multilinearBasis (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n) :
    Module.Basis (Equiv.Perm (Fin n)) R (multilinearSubmodule R n) :=
  Module.Basis.ofRepr
    { toFun := fun f ↦ Finsupp.equivFunOnFinite.symm fun σ ↦ f.val.coeff (permWord hn σ)
      invFun := fun c ↦
        ⟨∑ σ : Equiv.Perm (Fin n), c σ • permMonomial hn σ,
          Submodule.sum_mem _ fun σ _ ↦
            Submodule.smul_mem _ _ (permMonomial_mem_multilinearSubmodule hn σ)⟩
      left_inv := fun ⟨_, hf⟩ ↦
        Subtype.ext (by simpa using ((mem_multilinearSubmodule_iff hn).mp hf).symm)
      right_inv := fun c ↦ Finsupp.ext fun σ ↦ by simp
      map_add' := fun f g ↦ Finsupp.ext fun σ ↦ by simp
      map_smul' := fun r f ↦ Finsupp.ext fun σ ↦ by simp }

@[simp]
theorem coe_multilinearBasis_apply {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) :
    (multilinearBasis R hn σ : NonUnitalFreeAlgebra R (Fin n)) = permMonomial hn σ := by
  change (∑ τ : Equiv.Perm (Fin n),
    (Finsupp.single σ (1 : R) : Equiv.Perm (Fin n) →₀ R) τ • permMonomial hn τ) = permMonomial hn σ
  rw [Finset.sum_eq_single σ (fun τ _ hτσ ↦ by simp [Ne.symm hτσ])
    (fun hσ ↦ absurd (Finset.mem_univ σ) hσ)]
  simp

@[simp]
theorem multilinearBasis_repr_apply {R : Type*} [CommSemiring R] {n : ℕ} (hn : 0 < n)
    (f : multilinearSubmodule R n) (σ : Equiv.Perm (Fin n)) :
    (multilinearBasis R hn).repr f σ = f.val.coeff (permWord hn σ) := rfl

instance instModuleFreeMultilinearSubmodule (R : Type*) [CommSemiring R] (n : ℕ) :
    Module.Free R (multilinearSubmodule R n) := by
  by_cases hn : 0 < n
  · exact Module.Free.of_basis (multilinearBasis R hn)
  · obtain rfl : n = 0 := by omega
    rw [multilinearSubmodule_zero]; infer_instance

instance instModuleFiniteMultilinearSubmodule (R : Type*) [CommSemiring R] (n : ℕ) :
    Module.Finite R (multilinearSubmodule R n) := by
  by_cases hn : 0 < n
  · exact Module.Finite.of_basis (multilinearBasis R hn)
  · obtain rfl : n = 0 := by omega
    rw [multilinearSubmodule_zero]; infer_instance

/-- For `1 ≤ n` over any commutative semiring with strong rank condition, the `R`-rank of
`multilinearSubmodule R n` equals `n.factorial`. -/
@[simp]
theorem finrank_multilinearSubmodule_pos (R : Type*) [CommSemiring R] [StrongRankCondition R]
    {n : ℕ} (hn : 0 < n) :
    Module.finrank R (multilinearSubmodule R n) = n.factorial := by
  rw [Module.finrank_eq_card_basis (multilinearBasis R hn), Fintype.card_perm, Fintype.card_fin]

/-- At `n = 0`, `multilinearSubmodule R 0 = ⊥` has `finrank` `0`. -/
theorem finrank_multilinearSubmodule_zero (R : Type*) [CommSemiring R] [StrongRankCondition R] :
    Module.finrank R (multilinearSubmodule R 0) = 0 := by
  rw [multilinearSubmodule_zero]; exact finrank_bot R _

/-- The `R`-rank of `multilinearSubmodule R n` equals `n.factorial` for `0 < n` and `0` at `n = 0`.
-/
theorem finrank_multilinearSubmodule (R : Type*) [CommSemiring R] [StrongRankCondition R]
    (n : ℕ) :
    Module.finrank R (multilinearSubmodule R n) = if 0 < n then n.factorial else 0 := by
  split_ifs with hn
  · exact finrank_multilinearSubmodule_pos R hn
  · obtain rfl : n = 0 := by omega
    exact finrank_multilinearSubmodule_zero R

end MultilinearSpace

end NonUnitalFreeAlgebra

namespace NonUnitalAlgebra

section Codimension

variable (F A : Type*) [Field F]
  [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]

/-- The **ordinary $n$-th codimension** $c_n(A) := \dim_F\bigl(P_n(F) / (P_n(F) \cap
\mathrm{Id}_F^+(A))\bigr)$ of a non-unital `F`-algebra `A` over a field `F`. -/
noncomputable def codim (n : ℕ) : ℕ :=
  Module.finrank F
    ((NonUnitalFreeAlgebra.multilinearSubmodule F n) ⧸
      ((ordinaryTIdeal F A (Fin n)).comap
        (NonUnitalFreeAlgebra.multilinearSubmodule F n).subtype))

/-- Definitional formula for `NonUnitalAlgebra.codim`. -/
theorem codim_def (n : ℕ) :
    codim F A n =
      Module.finrank F
        ((NonUnitalFreeAlgebra.multilinearSubmodule F n) ⧸
          ((ordinaryTIdeal F A (Fin n)).comap
            (NonUnitalFreeAlgebra.multilinearSubmodule F n).subtype)) := rfl

@[simp]
theorem codim_zero : codim F A 0 = 0 := by
  have hle := Submodule.finrank_quotient_le
    ((ordinaryTIdeal F A (Fin 0)).comap
      (NonUnitalFreeAlgebra.multilinearSubmodule F 0).subtype)
  rw [NonUnitalFreeAlgebra.finrank_multilinearSubmodule_zero] at hle
  rw [codim_def]; omega

/-- Trivial upper bound $c_n(A) \le n!$ for all `n : ℕ` (with $c_0(A) = 0 \le 0! = 1$). -/
theorem codim_le_factorial (n : ℕ) : codim F A n ≤ n.factorial := by
  by_cases hn : 0 < n
  · exact (Submodule.finrank_quotient_le _).trans_eq
      (NonUnitalFreeAlgebra.finrank_multilinearSubmodule_pos F hn)
  · obtain rfl : n = 0 := by omega
    simp

/-- Every `k`-nilpotent non-unital `R`-algebra (`0 < k`, with every `k`-fold product vanishing) is
a non-unital `PI`-algebra over `R`. -/
theorem isPI_of_nilpotent {R B : Type*} [CommSemiring R]
    [NonUnitalSemiring B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    {k : ℕ} (hk : 0 < k)
    (hnilp : ∀ v : Fin k → B, FreeSemigroup.lift v (NonUnitalFreeAlgebra.permWord hk 1) = 0) :
    IsPI R B := by
  refine ⟨k, NonUnitalFreeAlgebra.permMonomial hk 1,
    ⟨NonUnitalFreeAlgebra.permWord hk 1, by simp⟩, fun v ↦ ?_⟩
  simp [hnilp v]

end Codimension

section Witnesses

/-- Over `ℚ`, the ground field `ℚ` is a nontrivial non-unital `PI`-algebra. -/
theorem isPI_rat : IsPI ℚ ℚ :=
  isPI_of_nonUnitalCommRing

/-- Over any nontrivial commutative semiring `R`, the countably infinitely generated non-unital
free associative algebra `NonUnitalFreeAlgebra R ℕ` is not a non-unital `PI`-algebra. -/
theorem not_isPI_nonUnitalFreeAlgebra {R : Type*} [CommSemiring R] [Nontrivial R] :
    ¬ IsPI R (NonUnitalFreeAlgebra R ℕ) := by
  rintro ⟨d, f, ⟨w₀, hw₀⟩, hsat⟩
  have heval : NonUnitalFreeAlgebra.eval (fun i : Fin d ↦ NonUnitalFreeAlgebra.of (R :=
      R) i.val) f =
      0 := hsat _
  have hren : NonUnitalFreeAlgebra.rename (Fin.val : Fin d → ℕ) f = 0 := heval
  have h0 : f.coeff w₀ = 0 := by
    rw [← NonUnitalFreeAlgebra.coeff_rename_of_injective Fin.val_injective f w₀, hren]
    simp
  exact hw₀.ne_zero h0

/-- Over `ℚ`, the countably infinitely generated non-unital free associative algebra
`NonUnitalFreeAlgebra ℚ ℕ` is not a non-unital `PI`-algebra. -/
theorem not_isPI_nonUnitalFreeAlgebra_rat : ¬ IsPI ℚ (NonUnitalFreeAlgebra ℚ ℕ) :=
  not_isPI_nonUnitalFreeAlgebra

/-- For every `1 ≤ n`, the ordinary `n`-th codimension of `ℚ` over `ℚ` equals `1`. -/
theorem codim_rat_eq_one {n : ℕ} (hn : 0 < n) : codim ℚ ℚ n = 1 := by
  classical
  let M := NonUnitalFreeAlgebra.multilinearSubmodule ℚ n
  let K := (ordinaryTIdeal ℚ ℚ (Fin n)).comap M.subtype
  let m₁ : M := ⟨NonUnitalFreeAlgebra.permMonomial hn 1,
    NonUnitalFreeAlgebra.permMonomial_mem_multilinearSubmodule hn 1⟩
  have hsame : ∀ σ : Equiv.Perm (Fin n),
      NonUnitalFreeAlgebra.permMonomial (R := ℚ) hn σ -
        NonUnitalFreeAlgebra.permMonomial (R := ℚ) hn 1 ∈ ordinaryTIdeal ℚ ℚ (Fin n) := by
    intro σ v
    rw [map_sub, NonUnitalFreeAlgebra.eval_permMonomial, NonUnitalFreeAlgebra.eval_permMonomial,
      NonUnitalFreeAlgebra.permWord_def, NonUnitalFreeAlgebra.permWord_def,
      FreeSemigroup.lift_ofFin_eq_prod, FreeSemigroup.lift_ofFin_eq_prod,
      List.prod_ofFn, List.prod_ofFn]
    have hprod : (∏ i : Fin n, v (σ i)) = ∏ i : Fin n, v i :=
      Equiv.prod_comp σ v
    simp [hprod]
  have hspan_top : Submodule.span ℚ (Set.range fun _ : Unit ↦ K.mkQ m₁) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro q
    obtain ⟨m, rfl⟩ := K.mkQ_surjective q
    have hm : (m : NonUnitalFreeAlgebra ℚ (Fin n)) =
        ∑ σ : Equiv.Perm (Fin n), (m : NonUnitalFreeAlgebra ℚ (Fin n)).coeff
          (NonUnitalFreeAlgebra.permWord hn σ) • NonUnitalFreeAlgebra.permMonomial hn σ :=
      (NonUnitalFreeAlgebra.mem_multilinearSubmodule_iff hn).mp m.property
    let c : ℚ := ∑ σ : Equiv.Perm (Fin n), (m : NonUnitalFreeAlgebra ℚ (Fin n)).coeff
      (NonUnitalFreeAlgebra.permWord hn σ)
    have hdiff_mem : m - c • m₁ ∈ K := by
      change (m : NonUnitalFreeAlgebra ℚ (Fin n)) - c • m₁.val ∈ ordinaryTIdeal ℚ ℚ (Fin n)
      have hsum_eq : (m : NonUnitalFreeAlgebra ℚ (Fin n)) - c • m₁.val =
          ∑ σ : Equiv.Perm (Fin n), (m : NonUnitalFreeAlgebra ℚ (Fin n)).coeff
            (NonUnitalFreeAlgebra.permWord hn σ) •
            (NonUnitalFreeAlgebra.permMonomial (R := ℚ) hn σ -
              NonUnitalFreeAlgebra.permMonomial (R := ℚ) hn 1) := by
        conv_lhs => arg 1; rw [hm]
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun σ _ ↦ (smul_sub _ _ _).symm
      rw [hsum_eq]
      exact Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ (hsame σ)
    have hmk : K.mkQ m = c • K.mkQ m₁ := by
      have h0 : K.mkQ (m - c • m₁) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hdiff_mem
      rwa [map_sub, map_smul, sub_eq_zero] at h0
    rw [hmk]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  have hle : codim ℚ ℚ n ≤ 1 := by
    rw [codim_def]
    exact (finrank_le_of_span_eq_top hspan_top).trans_eq Fintype.card_unit
  have hne : K.mkQ m₁ ≠ 0 := fun h0 ↦ by
    have hsat : SatisfiesPoly ℚ ℚ (NonUnitalFreeAlgebra.permMonomial (R := ℚ) hn 1) :=
      (Submodule.Quotient.mk_eq_zero K).mp h0
    have hev := hsat (fun _ ↦ 1)
    rw [NonUnitalFreeAlgebra.eval_permMonomial, NonUnitalFreeAlgebra.permWord_def,
      FreeSemigroup.lift_ofFin_eq_prod, List.prod_ofFn] at hev
    simp at hev
  have hpos : codim ℚ ℚ n ≠ 0 := by
    rw [codim_def, ne_eq, Module.finrank_eq_zero_iff]
    push Not
    refine ⟨K.mkQ m₁, fun a ha hsm ↦ hne ?_⟩
    simpa [ha] using congrArg (a⁻¹ • ·) hsm
  omega

/-- Over any field `F`, the ordinary `n`-th codimension of `NonUnitalFreeAlgebra F ℕ` equals `n!`
for all `1 ≤ n`. -/
theorem codim_nonUnitalFreeAlgebra_eq_factorial (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    codim F (NonUnitalFreeAlgebra F ℕ) n = n.factorial := by
  let M := NonUnitalFreeAlgebra.multilinearSubmodule F n
  let K := (ordinaryTIdeal F (NonUnitalFreeAlgebra F ℕ) (Fin n)).comap M.subtype
  have hbot : K = ⊥ := by
    rw [eq_bot_iff]
    intro m hm
    have hsat : SatisfiesPoly F (NonUnitalFreeAlgebra F ℕ) (m : NonUnitalFreeAlgebra F (Fin n)) :=
      hm
    have hren : NonUnitalFreeAlgebra.rename (Fin.val : Fin n → ℕ)
        (m : NonUnitalFreeAlgebra F (Fin n)) = 0 :=
      hsat (fun i ↦ NonUnitalFreeAlgebra.of i.val)
    apply Subtype.ext; ext w
    rw [← NonUnitalFreeAlgebra.coeff_rename_of_injective Fin.val_injective
      (m : NonUnitalFreeAlgebra F (Fin n)) w, hren]
    simp
  rw [codim_def, (Submodule.quotEquivOfEqBot K hbot).finrank_eq,
    NonUnitalFreeAlgebra.finrank_multilinearSubmodule_pos F hn]

end Witnesses

end NonUnitalAlgebra
