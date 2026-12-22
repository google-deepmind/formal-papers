module

public import PaperLib.Algebra.PolynomialIdentity.Defs.FreePoly
public import Mathlib.Algebra.Algebra.Pi

import Mathlib.Data.Fin.VecNotation

/-!
# Polynomial Satisfaction, PI-Algebras, and Birkhoff Variety Permanence

This module develops polynomial satisfaction (`Algebra.SatisfiesPoly`), polynomial identity (`PI`)
algebras (`Algebra.IsPI`), finite- and arbitrary-alphabet reductions, field nonzero-polynomial
equivalence, and Birkhoff variety permanence over commutative semirings and commutative rings:

1. **Polynomial satisfaction and variety closure (`Algebra.SatisfiesPoly`)**: universal vanishing
   under `FreeAlgebra.lift`, closure under algebraic operations and arbitrary endomorphism
   substitution, surjective pushforward, injective reflection, subalgebra inheritance, `AlgEquiv`
   invariance, opposite-algebra duality, binary and indexed product characterizations, and the
   commutator characterization of commutative rings.
2. **PI-algebras, alphabet reductions, and permanence (`Algebra.IsPI`)**: finite-alphabet (`Fin d`)
   and universe-polymorphic arbitrary-alphabet reductions via finite generator-support compression,
   nonzero-polynomial equivalence over fields, Birkhoff variety permanence (subalgebras, injective
   reflection, surjective pushforward, isomorphisms, opposite algebras `Aᵐᵒᵖ`, binary products
   `A × B`, finite indexed products `∀ i : ι, C i`, commutative rings, and subsingletons), and
   separating positive/negative witnesses (`Algebra.isPI_int_self` and
   `Algebra.not_isPI_freeAlgebra_nat`).

## Main declarations

- `Algebra.SatisfiesPoly`, `Algebra.SatisfiesPoly.comp_algHom`,
  `Algebra.SatisfiesPoly.of_injective`, `Algebra.SatisfiesPoly.of_surjective`,
  `Algebra.SatisfiesPoly.subalgebra`, `AlgEquiv.satisfiesPoly_iff`,
  `Algebra.satisfiesPoly_mulOpposite_iff`, `Algebra.satisfiesPoly_prod_iff`,
  `Algebra.satisfiesPoly_pi_iff`, `Algebra.satisfiesPoly_commutatorPoly_iff`.
- `Algebra.IsPI`, `Algebra.IsPI.of_satisfiesPoly_fin`, `Algebra.IsPI.of_satisfiesPoly`,
  `Algebra.isPI_iff_exists_fin`, `Algebra.isPI_iff_exists_ne_zero`.
- `Algebra.IsPI.of_surjective`, `Algebra.IsPI.of_injective`, `Algebra.instIsPISubalgebra`,
  `AlgEquiv.isPI_iff`, `Algebra.isPI_mulOpposite_iff`, `Algebra.instIsPIMulOpposite`,
  `Algebra.instIsPISubsingleton`, `Algebra.instIsPIProd`, `Algebra.instIsPIPi`,
  `Algebra.instIsPICommRing`, `Algebra.not_isPI_freeAlgebra_nat`, `Algebra.isPI_int_self`.
-/

@[expose] public section

/-! ### 1. Polynomial satisfaction and variety closure -/

namespace Algebra

/-- An `R`-algebra `A` **satisfies** a noncommutative polynomial `f : FreeAlgebra R X` if
`FreeAlgebra.lift R v f = 0` for every evaluation `v : X → A`. -/
def SatisfiesPoly (R : Type*) {X : Type*} (A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    (f : FreeAlgebra R X) : Prop :=
  ∀ v : X → A, FreeAlgebra.lift R v f = 0

section SatisfiesPolySemiring

variable {R X Y A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Definitional equality expanding `Algebra.SatisfiesPoly`. -/
theorem satisfiesPoly_def (f : FreeAlgebra R X) :
    SatisfiesPoly R A f = ∀ v : X → A, FreeAlgebra.lift R v f = 0 := rfl

/-- Characterization of `Algebra.SatisfiesPoly` as universal vanishing under `FreeAlgebra.lift`. -/
@[grind =]
theorem satisfiesPoly_iff {f : FreeAlgebra R X} :
    SatisfiesPoly R A f ↔ ∀ v : X → A, FreeAlgebra.lift R v f = 0 := Iff.rfl

/-- Every `R`-algebra satisfies the zero polynomial. -/
@[simp]
theorem satisfiesPoly_zero : SatisfiesPoly R A (0 : FreeAlgebra R X) := fun _ ↦ map_zero _

/-- Polynomial identities of `A` are closed under addition. -/
theorem SatisfiesPoly.add {f g : FreeAlgebra R X}
    (hf : SatisfiesPoly R A f) (hg : SatisfiesPoly R A g) :
    SatisfiesPoly R A (f + g) := fun v ↦ by rw [map_add, hf v, hg v, add_zero]

/-- Polynomial identities of `A` are closed under `R`-scalar multiplication. -/
theorem SatisfiesPoly.smul (r : R) {f : FreeAlgebra R X} (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R A (r • f) := fun v ↦ by rw [map_smul, hf v, smul_zero]

/-- Polynomial identities of `A` absorb multiplication on the left. -/
theorem SatisfiesPoly.mul_left (g : FreeAlgebra R X) {f : FreeAlgebra R X}
    (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R A (g * f) := fun v ↦ by rw [map_mul, hf v, mul_zero]

/-- Polynomial identities of `A` absorb multiplication on the right. -/
theorem SatisfiesPoly.mul_right {f : FreeAlgebra R X} (hf : SatisfiesPoly R A f)
    (g : FreeAlgebra R X) :
    SatisfiesPoly R A (f * g) := fun v ↦ by rw [map_mul, hf v, zero_mul]

/-- Polynomial identities of `A` are closed under every `R`-algebra homomorphism
`φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y` (arbitrary polynomial substitution). -/
theorem SatisfiesPoly.comp_algHom (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y)
    {f : FreeAlgebra R X} (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R A (φ f) := fun v ↦ by
  have hcomp : (FreeAlgebra.lift R v).comp φ =
      FreeAlgebra.lift R ((FreeAlgebra.lift R v) ∘ φ ∘ FreeAlgebra.ι R) := by ext x; simp
  rw [← AlgHom.comp_apply, hcomp]
  exact hf _

/-- Polynomial satisfaction is preserved under variable renaming `FreeAlgebra.rename e`. -/
theorem SatisfiesPoly.rename (e : X → Y) {f : FreeAlgebra R X} (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R A (FreeAlgebra.rename e f) :=
  hf.comp_algHom (FreeAlgebra.rename e)

/-- Surjective `AlgHom` pushforward of polynomial satisfaction. -/
theorem SatisfiesPoly.of_surjective (φ : A →ₐ[R] B) (hφ : Function.Surjective φ)
    {f : FreeAlgebra R X} (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R B f := fun vB ↦ by
  choose vA hvA using fun x ↦ hφ (vB x)
  have hcomp : φ.comp (FreeAlgebra.lift R vA) = FreeAlgebra.lift R vB := by
    ext x; simpa using hvA x
  rw [← hcomp, AlgHom.comp_apply, hf vA, map_zero]

/-- Injective `AlgHom` reflection of polynomial satisfaction. -/
theorem SatisfiesPoly.of_injective (φ : A →ₐ[R] B) (hφ : Function.Injective φ)
    {f : FreeAlgebra R X} (hf : SatisfiesPoly R B f) :
    SatisfiesPoly R A f := fun vA ↦ hφ <| by
  have hcomp : φ.comp (FreeAlgebra.lift R vA) = FreeAlgebra.lift R (φ ∘ vA) := by ext x; simp
  rw [map_zero, ← AlgHom.comp_apply, hcomp]
  exact hf (φ ∘ vA)

/-- Every `R`-subalgebra `S : Subalgebra R A` inherits all polynomial identities of `A`. -/
theorem SatisfiesPoly.subalgebra (S : Subalgebra R A) {f : FreeAlgebra R X}
    (hf : SatisfiesPoly R A f) : SatisfiesPoly R S f :=
  hf.of_injective S.val Subtype.val_injective

/-- Polynomial satisfaction is invariant under `R`-algebra isomorphism. -/
theorem _root_.AlgEquiv.satisfiesPoly_iff (e : A ≃ₐ[R] B) {f : FreeAlgebra R X} :
    SatisfiesPoly R A f ↔ SatisfiesPoly R B f :=
  ⟨fun h ↦ h.of_surjective e.toAlgHom e.surjective,
   fun h ↦ h.of_injective e.toAlgHom e.injective⟩

private theorem lift_op_comp_eq (v : X → A) (f : FreeAlgebra R X) :
    FreeAlgebra.lift R (MulOpposite.op ∘ v) f =
      MulOpposite.op (FreeAlgebra.lift R v (FreeAlgebra.reverseOpEquiv R X f).unop) := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    have hr : (FreeAlgebra.reverseOpEquiv R X (algebraMap R (FreeAlgebra R X) r)).unop =
        algebraMap R (FreeAlgebra R X) r := by simp [AlgEquiv.commutes]
    rw [hr]; simp [AlgHom.commutes]
  | grade1 x => simp
  | mul a b ha hb =>
    rw [map_mul, ha, hb, map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]
  | add a b ha hb =>
    rw [map_add, ha, hb, map_add, MulOpposite.unop_add, map_add, MulOpposite.op_add]

/-- Opposite-algebra duality for polynomial satisfaction: `Aᵐᵒᵖ` satisfies `f` if and only if `A`
satisfies `(FreeAlgebra.reverseOpEquiv R X f).unop`. -/
theorem satisfiesPoly_mulOpposite_iff {f : FreeAlgebra R X} :
    SatisfiesPoly R Aᵐᵒᵖ f ↔ SatisfiesPoly R A (FreeAlgebra.reverseOpEquiv R X f).unop := by
  constructor
  · exact fun hf v ↦ MulOpposite.op_injective
      (by simpa [lift_op_comp_eq] using hf (MulOpposite.op ∘ v))
  · intro hf vOp
    let v : X → A := MulOpposite.unop ∘ vOp
    have hvOp : vOp = MulOpposite.op ∘ v := funext fun x ↦ (MulOpposite.op_unop (vOp x)).symm
    rw [hvOp, lift_op_comp_eq, hf v, MulOpposite.op_zero]

/-- Binary product characterization of polynomial satisfaction. -/
@[simp]
theorem satisfiesPoly_prod_iff {f : FreeAlgebra R X} :
    SatisfiesPoly R (A × B) f ↔ SatisfiesPoly R A f ∧ SatisfiesPoly R B f := by
  refine ⟨fun h ↦ ⟨h.of_surjective (AlgHom.fst R A B) Prod.fst_surjective,
      h.of_surjective (AlgHom.snd R A B) Prod.snd_surjective⟩, fun ⟨hA, hB⟩ v ↦ ?_⟩
  have hfst : (AlgHom.fst R A B).comp (FreeAlgebra.lift R v) = FreeAlgebra.lift R (Prod.fst ∘ v) :=
    by ext x; simp
  have hsnd : (AlgHom.snd R A B).comp (FreeAlgebra.lift R v) = FreeAlgebra.lift R (Prod.snd ∘ v) :=
    by ext x; simp
  exact Prod.ext ((DFunLike.congr_fun hfst f).trans (hA _))
    ((DFunLike.congr_fun hsnd f).trans (hB _))

/-- Indexed product characterization of polynomial satisfaction: `∀ i : ι, C i` satisfies `f` if
and only if each factor `C i` satisfies `f`. -/
@[simp]
theorem satisfiesPoly_pi_iff {ι : Type*} {C : ι → Type*} [∀ i, Semiring (C i)]
    [∀ i, Algebra R (C i)] {f : FreeAlgebra R X} :
    SatisfiesPoly R (∀ i, C i) f ↔ ∀ i : ι, SatisfiesPoly R (C i) f := by
  constructor
  · intro h i v
    classical
    let w : X → ∀ j, C j := fun x j ↦ if hij : j = i then hij ▸ v x else 0
    have hproj : (Pi.evalAlgHom R C i).comp (FreeAlgebra.lift R w) = FreeAlgebra.lift R v := by
      ext x; simp [w]
    rw [← DFunLike.congr_fun hproj f, AlgHom.comp_apply, h w, map_zero]
  · intro h v
    ext i
    have hproj : (Pi.evalAlgHom R C i).comp (FreeAlgebra.lift R v) =
        FreeAlgebra.lift R (fun x ↦ v x i) := by ext x; simp
    exact (DFunLike.congr_fun hproj f).trans (h i _)

end SatisfiesPolySemiring

section SatisfiesPolyRing

variable {R X A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Polynomial identities of a ring `A` are closed under negation. -/
theorem SatisfiesPoly.neg {f : FreeAlgebra R X} (hf : SatisfiesPoly R A f) :
    SatisfiesPoly R A (-f) := fun v ↦ by rw [map_neg, hf v, neg_zero]

/-- Polynomial identities of a ring `A` are closed under subtraction. -/
theorem SatisfiesPoly.sub {f g : FreeAlgebra R X}
    (hf : SatisfiesPoly R A f) (hg : SatisfiesPoly R A g) :
    SatisfiesPoly R A (f - g) := fun v ↦ by rw [map_sub, hf v, hg v, sub_zero]

/-- An associative unital `R`-algebra `A` over a commutative ring `R` satisfies the commutator
polynomial $X_0 X_1 - X_1 X_0$ if and only if multiplication in `A` is commutative. -/
theorem satisfiesPoly_commutatorPoly_iff :
    SatisfiesPoly R A (FreeAlgebra.commutatorPoly R) ↔ ∀ a b : A, a * b = b * a := by
  refine ⟨fun h a b ↦ ?_, fun h v ↦ by
    rw [FreeAlgebra.lift_commutatorPoly, h (v 0) (v 1), sub_self]⟩
  have hab := h ![a, b]
  simpa [FreeAlgebra.lift_commutatorPoly, sub_eq_zero] using hab

end SatisfiesPolyRing

/-! ### 2. PI-algebras, alphabet reductions, and Birkhoff variety permanence -/

/-- An `R`-algebra `A` is a **polynomial identity (`PI`) algebra** if it satisfies some
noncommutative polynomial `f : FreeAlgebra R ℕ` having at least one unit word coefficient. -/
class IsPI (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Prop where
  /-- Existence of a unit-coefficient polynomial identity in `FreeAlgebra R ℕ`. -/
  exists_satisfiesPoly : ∃ f : FreeAlgebra R ℕ, f.HasUnitWordCoeff ∧ SatisfiesPoly R A f

section IsPISemiring

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- Characterization of `Algebra.IsPI R A` as existence of a unit-coefficient polynomial in
`FreeAlgebra R ℕ` satisfied by `A`. -/
@[grind =]
theorem isPI_iff :
    IsPI R A ↔ ∃ f : FreeAlgebra R ℕ, f.HasUnitWordCoeff ∧ SatisfiesPoly R A f :=
  ⟨fun h ↦ h.exists_satisfiesPoly, fun h ↦ ⟨h⟩⟩

/-- Any polynomial identity with a unit word coefficient on `Fin d` witnesses `Algebra.IsPI R A`. -/
theorem IsPI.of_satisfiesPoly_fin {d : ℕ} {f : FreeAlgebra R (Fin d)}
    (hunit : f.HasUnitWordCoeff) (hsat : SatisfiesPoly R A f) : IsPI R A :=
  ⟨⟨FreeAlgebra.rename Fin.val f, hunit.rename_of_injective Fin.val_injective,
    hsat.rename Fin.val⟩⟩

private theorem exists_finset_generator_support {X : Type*}
    (f : FreeAlgebra R X) :
    ∃ S : Finset X,
      ∀ w : FreeMonoid X, FreeAlgebra.wordCoeff f w ≠ 0 → ∀ x ∈ w.toList, x ∈ S := by
  classical
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨∅, fun w hw x hx ↦ ?_⟩
    rw [FreeAlgebra.wordCoeff_algebraMap] at hw
    by_cases hnil : w.toList = [] <;> simp_all
  | grade1 x₀ =>
    refine ⟨{x₀}, fun w hw x hx ↦ ?_⟩
    rw [FreeAlgebra.wordCoeff_ι] at hw
    by_cases hsingle : w.toList = [x₀] <;> simp_all
  | add a b ha hb =>
    obtain ⟨Sa, hSa⟩ := ha; obtain ⟨Sb, hSb⟩ := hb
    refine ⟨Sa ∪ Sb, fun w hw x hx ↦ ?_⟩
    rw [FreeAlgebra.wordCoeff_add] at hw
    by_cases hwa : FreeAlgebra.wordCoeff a w = 0
    · exact Finset.mem_union_right _
        (hSb w (fun h0 ↦ hw (by rw [hwa, h0, add_zero])) x hx)
    · exact Finset.mem_union_left _ (hSa w hwa x hx)
  | mul a b ha hb =>
    obtain ⟨Sa, hSa⟩ := ha; obtain ⟨Sb, hSb⟩ := hb
    refine ⟨Sa ∪ Sb, fun w hw x hx ↦ ?_⟩
    let _ : DecidableEq (FreeMonoid X) := FreeMonoid.toListEquiv.decidableEq
    rw [FreeAlgebra.wordCoeff_def, map_mul FreeAlgebra.equivMonoidAlgebraFreeMonoid a b,
      MonoidAlgebra.coeff_mul, Finsupp.sum] at hw
    obtain ⟨u, hu_mem, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [Finsupp.sum] at hsum_ne
    obtain ⟨v, hv_mem, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have huv : u * v = w := by by_contra hne; simp [hne] at hterm_ne
    have hx_uv : x ∈ u.toList ++ v.toList := by rwa [← FreeMonoid.toList_mul, huv]
    rcases List.mem_append.mp hx_uv with hxu | hxv
    · exact Finset.mem_union_left _
        (hSa u (by simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hu_mem) x hxu)
    · exact Finset.mem_union_right _
        (hSb v (by simpa [FreeAlgebra.wordCoeff_def] using Finsupp.mem_support_iff.mp hv_mem) x hxv)

private theorem list_eq_of_map_eq_on_finset {X Y : Type*} {S : Finset X} {e : X → Y}
    (he : ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → e a = e b → a = b) :
    ∀ {l₁ l₂ : List X}, (∀ x ∈ l₁, x ∈ S) → (∀ x ∈ l₂, x ∈ S) →
      l₁.map e = l₂.map e → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, b :: bs, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases h with ⟨hab, htail⟩
    rw [he (h₁ a List.mem_cons_self) (h₂ b List.mem_cons_self) hab,
      list_eq_of_map_eq_on_finset he (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ h₂ x (List.mem_cons_of_mem _ hx)) htail]

private theorem exists_fin_compression {X : Type*} {f : FreeAlgebra R X}
    (hunit : f.HasUnitWordCoeff) (hsat : SatisfiesPoly R A f) :
    ∃ (d : ℕ) (g : FreeAlgebra R (Fin d)), g.HasUnitWordCoeff ∧ SatisfiesPoly R A g := by
  classical
  by_cases hR : Subsingleton R
  · have : Subsingleton A := Module.subsingleton R A
    exact ⟨0, 1, ⟨1, by simp⟩, fun _ ↦ Subsingleton.elim _ _⟩
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    obtain ⟨S, hS_supp⟩ := exists_finset_generator_support f
    obtain ⟨w, hw⟩ := hunit
    have hw_ne : FreeAlgebra.wordCoeff f w ≠ 0 := hw.ne_zero
    let eS : ↥S ≃ Fin S.card := S.equivFin
    let e : X → Fin (S.card + 1) := fun x ↦
      if hx : x ∈ S then (eS ⟨x, hx⟩).succ else 0
    have he_inj : ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → e a = e b → a = b := by
      intro a ha b hb hab
      simp only [e, ha, hb, ↓reduceDIte, Fin.succ_inj] at hab
      exact congrArg Subtype.val (eS.injective hab)
    refine ⟨S.card + 1, FreeAlgebra.rename e f, ⟨FreeMonoid.map e w, ?_⟩, hsat.rename e⟩
    suffices hcoeff :
        FreeAlgebra.wordCoeff (FreeAlgebra.rename e f) (FreeMonoid.map e w) =
          FreeAlgebra.wordCoeff f w by rwa [hcoeff]
    rw [FreeAlgebra.wordCoeff_def, FreeAlgebra.equivMonoidAlgebraFreeMonoid_rename,
      MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff, Finsupp.mapDomain_apply,
      Finsupp.sum_eq_single w]
    · simp [FreeAlgebra.wordCoeff_def]
    · intro u hu_ne_raw huw
      have hmap_ne : FreeMonoid.map e u ≠ FreeMonoid.map e w := fun hmap_eq ↦ huw <|
        FreeMonoid.ext <| list_eq_of_map_eq_on_finset he_inj (hS_supp u hu_ne_raw)
          (hS_supp w hw_ne) (by simpa using congrArg FreeMonoid.toList hmap_eq)
      simp [hmap_ne]
    · exact fun hw_zero ↦ absurd hw_zero hw_ne

/-- Universe-polymorphic alphabet reduction: satisfying a unit-coefficient polynomial identity in
`FreeAlgebra R X` over **any** generator type `X` implies `Algebra.IsPI R A`. -/
theorem IsPI.of_satisfiesPoly {X : Type*} {f : FreeAlgebra R X}
    (hunit : f.HasUnitWordCoeff) (hsat : SatisfiesPoly R A f) : IsPI R A := by
  obtain ⟨_, _, hg_unit, hg_sat⟩ := exists_fin_compression hunit hsat
  exact .of_satisfiesPoly_fin hg_unit hg_sat

/-- Finite-alphabet characterization of `Algebra.IsPI`: `A` is a `PI`-algebra if and only if it
satisfies a unit-coefficient polynomial identity in `FreeAlgebra R (Fin d)` for some `d : ℕ`. -/
theorem isPI_iff_exists_fin :
    IsPI R A ↔ ∃ (d : ℕ) (f : FreeAlgebra R (Fin d)), f.HasUnitWordCoeff ∧ SatisfiesPoly R A f :=
  ⟨fun ⟨⟨_, hunit, hsat⟩⟩ ↦ exists_fin_compression hunit hsat,
   fun ⟨_, _, hunit, hsat⟩ ↦ .of_satisfiesPoly_fin hunit hsat⟩

/-- Surjective `AlgHom` pushforward of `Algebra.IsPI`. -/
theorem IsPI.of_surjective [IsPI R A] (φ : A →ₐ[R] B) (hφ : Function.Surjective φ) :
    IsPI R B := by
  obtain ⟨f, hunit, hsat⟩ := IsPI.exists_satisfiesPoly (R := R) (A := A)
  exact ⟨⟨f, hunit, hsat.of_surjective φ hφ⟩⟩

/-- Injective `AlgHom` reflection of `Algebra.IsPI`. -/
theorem IsPI.of_injective [IsPI R B] (φ : A →ₐ[R] B) (hφ : Function.Injective φ) :
    IsPI R A := by
  obtain ⟨f, hunit, hsat⟩ := IsPI.exists_satisfiesPoly (R := R) (A := B)
  exact ⟨⟨f, hunit, hsat.of_injective φ hφ⟩⟩

/-- Every `R`-subalgebra of a `PI`-algebra is a `PI`-algebra. -/
instance instIsPISubalgebra [IsPI R A] (S : Subalgebra R A) : IsPI R S :=
  IsPI.of_injective S.val Subtype.val_injective

/-- `Algebra.IsPI` is invariant under `R`-algebra isomorphism. -/
theorem _root_.AlgEquiv.isPI_iff (e : A ≃ₐ[R] B) : IsPI R A ↔ IsPI R B :=
  ⟨fun _ ↦ IsPI.of_surjective e.toAlgHom e.surjective,
   fun _ ↦ IsPI.of_injective e.toAlgHom e.injective⟩

/-- Opposite-algebra invariance: `Aᵐᵒᵖ` is a `PI`-algebra if and only if `A` is a `PI`-algebra. -/
theorem isPI_mulOpposite_iff : IsPI R Aᵐᵒᵖ ↔ IsPI R A := by
  constructor
  · rintro ⟨⟨f, hunit, hsat⟩⟩
    exact ⟨⟨(FreeAlgebra.reverseOpEquiv R ℕ f).unop,
      FreeAlgebra.hasUnitWordCoeff_unop_reverseOpEquiv_iff.mpr hunit,
      satisfiesPoly_mulOpposite_iff.mp hsat⟩⟩
  · rintro ⟨⟨f, hunit, hsat⟩⟩
    refine ⟨⟨(FreeAlgebra.reverseOpEquiv R ℕ f).unop,
      FreeAlgebra.hasUnitWordCoeff_unop_reverseOpEquiv_iff.mpr hunit, ?_⟩⟩
    rw [satisfiesPoly_mulOpposite_iff, FreeAlgebra.unop_reverseOpEquiv_unop_reverseOpEquiv]
    exact hsat

/-- The opposite algebra `Aᵐᵒᵖ` of a `PI`-algebra `A` is a `PI`-algebra. -/
instance instIsPIMulOpposite [IsPI R A] : IsPI R Aᵐᵒᵖ := isPI_mulOpposite_iff.mpr ‹_›

/-- Every subsingleton `R`-algebra is a `PI`-algebra (satisfying $X_0 = 0$). -/
instance instIsPISubsingleton [Subsingleton A] : IsPI R A :=
  IsPI.of_satisfiesPoly_fin (d := 1) (f := FreeAlgebra.ι R 0)
    ⟨FreeMonoid.of 0, by simp⟩ (fun _ ↦ Subsingleton.elim _ _)

/-- Binary direct product of `PI`-algebras is a `PI`-algebra via disjoint-alphabet polynomial
multiplication $f(X_1,\dots,X_m)\,g(X_{m+1},\dots,X_{m+n})$. -/
instance instIsPIProd [IsPI R A] [IsPI R B] : IsPI R (A × B) := by
  obtain ⟨m, f, hf_unit, hf_sat⟩ := isPI_iff_exists_fin.mp (inferInstance : IsPI R A)
  obtain ⟨n, g, hg_unit, hg_sat⟩ := isPI_iff_exists_fin.mp (inferInstance : IsPI R B)
  refine IsPI.of_satisfiesPoly_fin (hf_unit.rename_castAdd_mul_rename_natAdd hg_unit) ?_
  rw [satisfiesPoly_prod_iff]
  exact ⟨(hf_sat.rename (Fin.castAdd n)).mul_right _,
    (hg_sat.rename (Fin.natAdd m)).mul_left _⟩

/-- Finite indexed product of `PI`-algebras is a `PI`-algebra. -/
instance instIsPIPi {ι : Type*} [Finite ι] {C : ι → Type*} [∀ i, Semiring (C i)]
    [∀ i, Algebra R (C i)] [∀ i, IsPI R (C i)] : IsPI R (∀ i, C i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have hD : IsPI R (∀ j, C (e j)) := ih
    exact (AlgEquiv.piCongrLeft R C e).isPI_iff.mp hD
  | h_empty => infer_instance
  | @h_option α _ ih =>
    have hα : IsPI R (∀ a : α, C (some a)) := ih
    let ψ : (C none × ∀ a : α, C (some a)) ≃ₐ[R] (∀ o : Option α, C o) :=
      { toFun := fun p o ↦ Option.casesOn o p.1 p.2
        invFun := fun f ↦ (f none, fun a ↦ f (some a))
        left_inv := fun p ↦ by simp
        right_inv := fun f ↦ by ext o; cases o <;> rfl
        map_mul' := fun _ _ ↦ by ext o; cases o <;> rfl
        map_add' := fun _ _ ↦ by ext o; cases o <;> rfl
        map_smul' := fun _ _ ↦ by ext o; cases o <;> rfl }
    exact ψ.isPI_iff.mp inferInstance

/-- Non-vacuity / negative witness: the countably-generated free associative algebra
`FreeAlgebra R ℕ` over a nontrivial commutative semiring `R` is **not** a `PI`-algebra. -/
theorem not_isPI_freeAlgebra_nat [Nontrivial R] : ¬ IsPI R (FreeAlgebra R ℕ) := by
  rintro ⟨⟨f, ⟨w, hw⟩, hsat⟩⟩
  have hid : FreeAlgebra.lift R (FreeAlgebra.ι R) f = f := by
    change (FreeAlgebra.lift R (AlgHom.id R (FreeAlgebra R ℕ) ∘ FreeAlgebra.ι R)) f = f
    rw [FreeAlgebra.lift_comp_ι]; rfl
  have hf0 : f = 0 := hid.symm.trans (hsat (FreeAlgebra.ι R))
  subst hf0
  exact hw.ne_zero (FreeAlgebra.wordCoeff_zero w)

end IsPISemiring

section IsPIFieldAndCommRing

/-- Over a field `K`, an algebra `A` is `PI` if and only if it satisfies a nonzero polynomial in
`FreeAlgebra K ℕ`. -/
theorem isPI_iff_exists_ne_zero {K A : Type*} [Field K] [Semiring A] [Algebra K A] :
    IsPI K A ↔ ∃ f : FreeAlgebra K ℕ, f ≠ 0 ∧ SatisfiesPoly K A f := by
  simp [isPI_iff]

/-- Every commutative ring `A` over a commutative ring `R` satisfies the commutator identity
$X_0 X_1 - X_1 X_0$ and is therefore a `PI`-algebra. -/
instance instIsPICommRing {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] : IsPI R A :=
  IsPI.of_satisfiesPoly_fin FreeAlgebra.hasUnitWordCoeff_commutatorPoly
    (satisfiesPoly_commutatorPoly_iff.mpr mul_comm)

/-- Positive `PI` witness on a nontrivial base ring: `ℤ` is a `PI`-algebra over `ℤ`, contrasting
with `Algebra.not_isPI_freeAlgebra_nat : ¬ Algebra.IsPI ℤ (FreeAlgebra ℤ ℕ)`. -/
theorem isPI_int_self : IsPI ℤ ℤ := inferInstance

end IsPIFieldAndCommRing

end Algebra
