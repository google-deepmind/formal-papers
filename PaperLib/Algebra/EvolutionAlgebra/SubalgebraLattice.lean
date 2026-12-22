module

public import PaperLib.Algebra.EvolutionAlgebra.Support
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Atoms
public import Mathlib.Order.ModularLattice

import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Ring

/-!
# Subalgebra Lattices, Semimodularity, and Basic Ideals of Evolution Algebras

Theory of quotients of non-associative algebras by two-sided ideal submodules, the subalgebra
lattice correspondence theorem, upper and lower semimodularity criteria for finite-dimensional
solvable and supersolvable non-associative algebras (Towers, Anquela, Siciliano–Towers, Barnes),
solvability indices, annihilator characterization, and basic (coordinate) ideals of evolution
algebras and their quotients.

## Main declarations

- **Quotients by two-sided ideals** (`NonAssocAlgebra`): `IdealQuotient`, `idealQuotientMk`,
  `idealQuotientMk_surjective`, `idealQuotientMk_eq_zero_iff`, `idealQuotientMk_eq_iff`,
  `toLinearMap_idealQuotientMk`, `ker_toLinearMap_idealQuotientMk`, `idealSubalgebra`,
  `subalgebraQuotientOrderIso`, `isUpperModular_subalgebra_idealQuotient_iff`,
  `IsUpperModularLattice.subalgebra_idealQuotient`
- **Semimodularity, modularity, and supersolvability** (`NonAssocAlgebra`): `IsQuasiIdeal`,
  `IsJAlgebra`, `IsSupersolvable`, `isModularLattice_subalgebra_tfae`,
  `isLowerModularLattice_subalgebra_iff_isJAlgebra`,
  `IsSupersolvable.isLowerModularLattice_subalgebra`
- **Solvability index and basic ideals** (`NonAssocAlgebra`, `EvolutionAlgebra`):
  `NonAssocAlgebra.IsSolvableOfIndex`,
  `EvolutionAlgebra.annihilator_eq_span_basis_mul_self_eq_zero`,
  `EvolutionAlgebra.IsBasicIdeal`, `EvolutionAlgebra.isTwoSidedIdealSubmodule_span_image_of_closed`,
  `EvolutionAlgebra.isBasicIdeal_span_image_of_closed`,
  `EvolutionAlgebra.isEvolutionAlgebra_idealQuotient`, `EvolutionAlgebra.quotientNaturalBasis`,
  `EvolutionAlgebra.isNaturalBasis_quotientNaturalBasis`,
  `EvolutionAlgebra.isBasicIdeal_quotient_iff`

## References

* Manuel Ladra, Pilar Páez-Guillán, Andrés Pérez-Rodríguez, *On the subalgebra lattice of
  solvable evolution algebras*, arXiv:2502.05619 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace NonAssocAlgebra

/-! ### 1. Quotients by two-sided ideals and subalgebra lattice correspondence -/

section
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  {I : Submodule R A}

/-- The quotient `A ⧸ I` of a non-associative `R`-algebra `A` by a two-sided ideal submodule `I`. -/
abbrev IdealQuotient (_hI : IsTwoSidedIdealSubmodule R I) : Type _ := A ⧸ I

instance instNonUnitalNonAssocRingIdealQuotient (hI : IsTwoSidedIdealSubmodule R I) :
    NonUnitalNonAssocRing (IdealQuotient hI) :=
  { (inferInstance : AddCommGroup (A ⧸ I)) with
    mul := Quotient.lift₂ (s₁ := Submodule.quotientRel I) (s₂ := Submodule.quotientRel I)
      (fun x y : A ↦ (Submodule.Quotient.mk (x * y) : A ⧸ I))
      fun x₁ y₁ x₂ y₂ hx hy ↦ by
        have hx' : x₁ - x₂ ∈ I := (Submodule.Quotient.eq (p := I)).mp (Quotient.sound hx)
        have hy' : y₁ - y₂ ∈ I := (Submodule.Quotient.eq (p := I)).mp (Quotient.sound hy)
        rw [Submodule.Quotient.eq,
          show x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) by rw [sub_mul, mul_sub]; abel]
        exact I.add_mem (hI.2 (x₁ - x₂) hx' y₁) (hI.1 x₂ (y₁ - y₂) hy')
    left_distrib := fun a b c ↦ Quotient.inductionOn₃ (s₁ := Submodule.quotientRel I)
      (s₂ := Submodule.quotientRel I) (s₃ := Submodule.quotientRel I) a b c fun x y z ↦
        congrArg (Submodule.Quotient.mk (p := I)) (left_distrib x y z)
    right_distrib := fun a b c ↦ Quotient.inductionOn₃ (s₁ := Submodule.quotientRel I)
      (s₂ := Submodule.quotientRel I) (s₃ := Submodule.quotientRel I) a b c fun x y z ↦
        congrArg (Submodule.Quotient.mk (p := I)) (right_distrib x y z)
    zero_mul := fun a ↦ Quotient.inductionOn (s := Submodule.quotientRel I) a fun x ↦
      congrArg (Submodule.Quotient.mk (p := I)) (zero_mul x)
    mul_zero := fun a ↦ Quotient.inductionOn (s := Submodule.quotientRel I) a fun x ↦
      congrArg (Submodule.Quotient.mk (p := I)) (mul_zero x) }

instance instNonUnitalNonAssocSemiringIdealQuotient (hI : IsTwoSidedIdealSubmodule R I) :
    NonUnitalNonAssocSemiring (IdealQuotient hI) :=
  (instNonUnitalNonAssocRingIdealQuotient hI).toNonUnitalNonAssocSemiring

instance instIsScalarTowerIdealQuotient [IsScalarTower R A A]
    (hI : IsTwoSidedIdealSubmodule R I) :
    IsScalarTower R (IdealQuotient hI) (IdealQuotient hI) where
  smul_assoc r a b := Quotient.inductionOn₂ (s₁ := Submodule.quotientRel I)
    (s₂ := Submodule.quotientRel I) a b fun x y ↦
      congrArg (Submodule.Quotient.mk (p := I)) (smul_assoc r x y)

instance instSMulCommClassIdealQuotient [SMulCommClass R A A]
    (hI : IsTwoSidedIdealSubmodule R I) :
    SMulCommClass R (IdealQuotient hI) (IdealQuotient hI) where
  smul_comm r a b := Quotient.inductionOn₂ (s₁ := Submodule.quotientRel I)
    (s₂ := Submodule.quotientRel I) a b fun x y ↦
      congrArg (Submodule.Quotient.mk (p := I)) (smul_comm r x y)

/-- The canonical surjective non-unital `R`-algebra homomorphism `A →ₙₐ[R] IdealQuotient hI`. -/
@[expose] def idealQuotientMk (hI : IsTwoSidedIdealSubmodule R I) : A →ₙₐ[R] IdealQuotient hI where
  toFun := Submodule.Quotient.mk
  map_add' _ _ := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_smul' _ _ := rfl

theorem idealQuotientMk_surjective (hI : IsTwoSidedIdealSubmodule R I) :
    Function.Surjective (idealQuotientMk hI) := Submodule.Quotient.mk_surjective I

@[simp, grind =] theorem idealQuotientMk_eq_zero_iff (hI : IsTwoSidedIdealSubmodule R I) (x : A) :
    idealQuotientMk hI x = 0 ↔ x ∈ I := Submodule.Quotient.mk_eq_zero I

@[simp, grind =] theorem idealQuotientMk_eq_iff (hI : IsTwoSidedIdealSubmodule R I) (x y : A) :
    idealQuotientMk hI x = idealQuotientMk hI y ↔ x - y ∈ I := Submodule.Quotient.eq (p := I)

theorem toLinearMap_idealQuotientMk (hI : IsTwoSidedIdealSubmodule R I) :
    (idealQuotientMk hI : A →ₗ[R] IdealQuotient hI) = I.mkQ := rfl

@[simp, grind =] theorem ker_toLinearMap_idealQuotientMk (hI : IsTwoSidedIdealSubmodule R I) :
    LinearMap.ker (idealQuotientMk hI : A →ₗ[R] IdealQuotient hI) = I := Submodule.ker_mkQ I

end

section
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  {I : Submodule R A}

/-- A two-sided ideal submodule `I` viewed as a non-unital subalgebra of `A`. -/
@[expose] def idealSubalgebra (hI : IsTwoSidedIdealSubmodule R I) : NonUnitalSubalgebra R A :=
  I.toNonUnitalSubalgebra fun x y hx _ ↦ hI.2 x hx y

theorem idealSubalgebra_def (hI : IsTwoSidedIdealSubmodule R I) :
    idealSubalgebra hI = I.toNonUnitalSubalgebra fun x y hx _ ↦ hI.2 x hx y := rfl

@[simp, grind =] theorem mem_idealSubalgebra_iff (hI : IsTwoSidedIdealSubmodule R I) {x : A} :
    x ∈ idealSubalgebra hI ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem toSubmodule_idealSubalgebra (hI : IsTwoSidedIdealSubmodule R I) :
    (idealSubalgebra hI).toSubmodule = I := SetLike.coe_injective rfl

end

section
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] {I : Submodule R A}

/-- **Subalgebra lattice correspondence theorem**: the subalgebra lattice of `IdealQuotient hI` is
order-isomorphic to the upper interval `Set.Ici (idealSubalgebra hI)` in
`NonUnitalSubalgebra R A`. -/
def subalgebraQuotientOrderIso (hI : IsTwoSidedIdealSubmodule R I) :
    NonUnitalSubalgebra R (IdealQuotient hI) ≃o Set.Ici (idealSubalgebra hI) where
  toFun U := ⟨U.comap (idealQuotientMk hI), fun x hx ↦ by
    change idealQuotientMk hI x ∈ U
    rw [(idealQuotientMk_eq_zero_iff hI x).mpr hx]; exact zero_mem U⟩
  invFun S := S.val.map (idealQuotientMk hI)
  left_inv U := by
    ext q; obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI q
    simp only [NonUnitalSubalgebra.mem_map, NonUnitalSubalgebra.mem_comap]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx], fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv S := Subtype.ext <| by
    ext x; simp only [NonUnitalSubalgebra.mem_comap, NonUnitalSubalgebra.mem_map]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [show x = (x - y) + y from (sub_add_cancel x y).symm]
    exact add_mem (S.property ((idealQuotientMk_eq_iff hI x y).mp hyx.symm)) hy
  map_rel_iff' {U V} := ⟨fun h q hq ↦ by
    obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI q; exact h hq, fun h _ hx ↦ h hx⟩

omit [IsScalarTower R A A] [SMulCommClass R A A] in
@[simp, grind =] theorem subalgebraQuotientOrderIso_apply (hI : IsTwoSidedIdealSubmodule R I)
    (U : NonUnitalSubalgebra R (IdealQuotient hI)) :
    ((subalgebraQuotientOrderIso hI U : Set.Ici (idealSubalgebra hI)) : NonUnitalSubalgebra R A) =
      U.comap (idealQuotientMk hI) := by rfl

omit [IsScalarTower R A A] [SMulCommClass R A A] in
@[simp, grind =] theorem subalgebraQuotientOrderIso_symm_apply (hI : IsTwoSidedIdealSubmodule R I)
    (S : Set.Ici (idealSubalgebra hI)) :
    (subalgebraQuotientOrderIso hI).symm S = S.val.map (idealQuotientMk hI) := by rfl

private theorem orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) {x y : α} : e x ⋖ e y ↔ x ⋖ y :=
  ⟨fun ⟨hlt, hno⟩ ↦ ⟨e.lt_iff_lt.mp hlt, fun _ hxz hzy ↦
      hno (e.lt_iff_lt.mpr hxz) (e.lt_iff_lt.mpr hzy)⟩,
   fun ⟨hlt, hno⟩ ↦ ⟨e.lt_iff_lt.mpr hlt, fun z hxz hzy ↦ by
      obtain ⟨w, rfl⟩ := e.surjective z
      exact hno (e.lt_iff_lt.mp hxz) (e.lt_iff_lt.mp hzy)⟩⟩

private theorem ici_covBy_iff {α : Type*} [PartialOrder α] {a : α} {x y : Set.Ici a} :
    x ⋖ y ↔ (x : α) ⋖ (y : α) :=
  ⟨fun ⟨hlt, hno⟩ ↦ ⟨hlt, fun z hxz hzy ↦ hno (c := ⟨z, le_trans x.property hxz.le⟩) hxz hzy⟩,
   fun ⟨hlt, hno⟩ ↦ ⟨hlt, fun _ hxz hzy ↦ hno hxz hzy⟩⟩

private theorem iic_covBy_iff {α : Type*} [PartialOrder α] {a : α} {x y : Set.Iic a} :
    x ⋖ y ↔ (x : α) ⋖ (y : α) :=
  ⟨fun ⟨hlt, hno⟩ ↦ ⟨hlt, fun z hxz hzy ↦ hno (c := ⟨z, le_trans hzy.le y.property⟩) hxz hzy⟩,
   fun ⟨hlt, hno⟩ ↦ ⟨hlt, fun _ hxz hzy ↦ hno hxz hzy⟩⟩

private theorem covBy_quotient_top_of_covBy (hI : IsTwoSidedIdealSubmodule R I)
    {M : NonUnitalSubalgebra R A} (hJM : idealSubalgebra hI ≤ M) (hM : M ⋖ ⊤) :
    (subalgebraQuotientOrderIso hI).symm ⟨M, hJM⟩ ⋖ ⊤ := by
  let eQ := subalgebraQuotientOrderIso hI
  have htop_eq : eQ (⊤ : NonUnitalSubalgebra R (IdealQuotient hI)) =
      ⟨(⊤ : NonUnitalSubalgebra R A), fun _ _ ↦ trivial⟩ :=
    Subtype.ext (SetLike.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩)
  rw [← orderIso_covBy_iff eQ, htop_eq, OrderIso.apply_symm_apply]; exact ici_covBy_iff.mpr hM

/-- **Towers (1986), Lemma 1.2**: `NonUnitalSubalgebra R (IdealQuotient hI)` is upper modular if
and only if upper semimodularity holds for all pairs of subalgebras of `A` containing `I`. -/
theorem isUpperModular_subalgebra_idealQuotient_iff (hI : IsTwoSidedIdealSubmodule R I) :
    IsUpperModularLattice (NonUnitalSubalgebra R (IdealQuotient hI)) ↔
      ∀ U V : NonUnitalSubalgebra R A,
        idealSubalgebra hI ≤ U → idealSubalgebra hI ≤ V → U ⊓ V ⋖ U → V ⋖ U ⊔ V := by
  let e := subalgebraQuotientOrderIso hI
  refine ⟨fun _ U V hU hV hcov ↦ ?_, fun h ↦ ⟨fun {U V} hcov ↦ ?_⟩⟩
  · have hcov' : e.symm ⟨U, hU⟩ ⊓ e.symm ⟨V, hV⟩ ⋖ e.symm ⟨U, hU⟩ := by
      rw [← map_inf e.symm, orderIso_covBy_iff]; exact ici_covBy_iff.mpr hcov
    have hsup' := covBy_sup_of_inf_covBy_left hcov'
    rw [← map_sup e.symm, orderIso_covBy_iff] at hsup'; exact ici_covBy_iff.mp hsup'
  · rw [← orderIso_covBy_iff e, map_inf e] at hcov; rw [← orderIso_covBy_iff e, map_sup e]
    exact ici_covBy_iff.mpr (h (e U).val (e V).val (e U).property (e V).property
        (ici_covBy_iff.mp hcov))

/-- **Towers (1986), Lemma 1.2 (quotient preservation)**: if `NonUnitalSubalgebra R A` is upper
modular, then so is `NonUnitalSubalgebra R (IdealQuotient hI)` for every two-sided ideal `I`. -/
theorem IsUpperModularLattice.subalgebra_idealQuotient
    (hI : IsTwoSidedIdealSubmodule R I) [IsUpperModularLattice (NonUnitalSubalgebra R A)] :
    IsUpperModularLattice (NonUnitalSubalgebra R (IdealQuotient hI)) :=
  (isUpperModular_subalgebra_idealQuotient_iff hI).mpr fun _ _ _ _ hcov ↦
    covBy_sup_of_inf_covBy_left hcov

end

/-! ### 2. Semimodularity, modularity, and supersolvability -/

section

/-- A non-unital subalgebra `U` of `A` is a *quasi-ideal* if `(U ⊔ V).toSubmodule =
U.toSubmodule ⊔ V.toSubmodule` for every non-unital subalgebra `V` of `A`. -/
@[expose] def IsQuasiIdeal (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (U : NonUnitalSubalgebra R A) : Prop :=
  ∀ V : NonUnitalSubalgebra R A, (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule

theorem isQuasiIdeal_def (R : Type*) {A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (U : NonUnitalSubalgebra R A) :
    IsQuasiIdeal R U =
      (∀ V : NonUnitalSubalgebra R A, (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule) := rfl

@[simp, grind =] theorem isQuasiIdeal_iff (R : Type*) {A : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (U : NonUnitalSubalgebra R A) :
    IsQuasiIdeal R U ↔
      ∀ V : NonUnitalSubalgebra R A, (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := Iff.rfl

/-- A non-associative algebra `A` is a *J-algebra* (Jordan–Dedekind subalgebra lattice) if for
every `U < V` in `NonUnitalSubalgebra R A`, a maximal chain from `U` to `V` exists and all
maximal chains from `U` to `V` have the same length. -/
@[expose] def IsJAlgebra (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] : Prop :=
  ∀ U V : NonUnitalSubalgebra R A, U < V →
    (∃ c : List (NonUnitalSubalgebra R A),
      c.IsChain (· ⋖ ·) ∧ c.head? = some U ∧ c.getLast? = some V) ∧
    (∀ c₁ c₂ : List (NonUnitalSubalgebra R A),
      c₁.IsChain (· ⋖ ·) → c₁.head? = some U → c₁.getLast? = some V →
      c₂.IsChain (· ⋖ ·) → c₂.head? = some U → c₂.getLast? = some V → c₁.length = c₂.length)

theorem isJAlgebra_def (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] :
    IsJAlgebra R A = (∀ U V : NonUnitalSubalgebra R A, U < V →
      (∃ c : List (NonUnitalSubalgebra R A),
        c.IsChain (· ⋖ ·) ∧ c.head? = some U ∧ c.getLast? = some V) ∧
      (∀ c₁ c₂ : List (NonUnitalSubalgebra R A),
        c₁.IsChain (· ⋖ ·) → c₁.head? = some U → c₁.getLast? = some V →
        c₂.IsChain (· ⋖ ·) → c₂.head? = some U → c₂.getLast? = some V →
        c₁.length = c₂.length)) := rfl

@[simp, grind =] theorem isJAlgebra_iff (R A : Type*) [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] :
    IsJAlgebra R A ↔ ∀ U V : NonUnitalSubalgebra R A, U < V →
      (∃ c : List (NonUnitalSubalgebra R A),
        c.IsChain (· ⋖ ·) ∧ c.head? = some U ∧ c.getLast? = some V) ∧
      (∀ c₁ c₂ : List (NonUnitalSubalgebra R A),
        c₁.IsChain (· ⋖ ·) → c₁.head? = some U → c₁.getLast? = some V →
        c₂.IsChain (· ⋖ ·) → c₂.head? = some U → c₂.getLast? = some V →
        c₁.length = c₂.length) := Iff.rfl

/-- A non-associative algebra `A` over a field `R` is *supersolvable* if it admits a flag of
two-sided ideals `⊥ = I₀ < I₁ < ⋯ < Iₙ = ⊤` with one-dimensional successive quotients. -/
@[expose] def IsSupersolvable (R A : Type*) [Field R] [NonUnitalNonAssocRing A] [Module R A] :
    Prop :=
  ∃ (n : ℕ) (I : Fin (n + 1) → Submodule R A),
    I 0 = ⊥ ∧ I ⟨n, Nat.lt_succ_self n⟩ = ⊤ ∧
      (∀ k : Fin n, I k.castSucc < I k.succ ∧
        Module.finrank R (I k.succ) = Module.finrank R (I k.castSucc) + 1) ∧
      (∀ k : Fin (n + 1), IsTwoSidedIdealSubmodule R (I k))

theorem isSupersolvable_def (R A : Type*) [Field R] [NonUnitalNonAssocRing A] [Module R A] :
    IsSupersolvable R A = (∃ (n : ℕ) (I : Fin (n + 1) → Submodule R A),
      I 0 = ⊥ ∧ I ⟨n, Nat.lt_succ_self n⟩ = ⊤ ∧
        (∀ k : Fin n, I k.castSucc < I k.succ ∧
          Module.finrank R (I k.succ) = Module.finrank R (I k.castSucc) + 1) ∧
        (∀ k : Fin (n + 1), IsTwoSidedIdealSubmodule R (I k))) := rfl

@[simp, grind =] theorem isSupersolvable_iff (R A : Type*) [Field R]
    [NonUnitalNonAssocRing A] [Module R A] :
    IsSupersolvable R A ↔ ∃ (n : ℕ) (I : Fin (n + 1) → Submodule R A),
      I 0 = ⊥ ∧ I ⟨n, Nat.lt_succ_self n⟩ = ⊤ ∧
        (∀ k : Fin n, I k.castSucc < I k.succ ∧
          Module.finrank R (I k.succ) = Module.finrank R (I k.castSucc) + 1) ∧
        (∀ k : Fin (n + 1), IsTwoSidedIdealSubmodule R (I k)) := Iff.rfl

end

section
variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem isTwoSidedIdealSubmodule_squareSubmodule :
    IsTwoSidedIdealSubmodule K (squareSubmodule K A) :=
  ⟨fun a x _ ↦ mul_mem_squareSubmodule a x, fun x _ a ↦ mul_mem_squareSubmodule x a⟩

private theorem sup_toSubmodule_eq_of_isTwoSidedIdealSubmodule
    (U : NonUnitalSubalgebra K A) {I : Submodule K A} (hI : IsTwoSidedIdealSubmodule K I) :
    (U ⊔ idealSubalgebra hI).toSubmodule = U.toSubmodule ⊔ I := by
  let S : NonUnitalSubalgebra K A :=
    { carrier := (U.toSubmodule ⊔ I : Submodule K A)
      add_mem' := Submodule.add_mem _, zero_mem' := Submodule.zero_mem _
      smul_mem' := fun r _ hx ↦ (U.toSubmodule ⊔ I).smul_mem r hx
      mul_mem' := fun {x y} hx hy ↦ by
        rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, i₁, hi₁, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, i₂, hi₂, rfl⟩
        rw [show (u₁ + i₁) * (u₂ + i₂) = u₁ * u₂ + (u₁ * i₂ + i₁ * u₂ + i₁ * i₂) by
          rw [add_mul, mul_add, mul_add]; abel]
        exact Submodule.mem_sup.mpr ⟨u₁ * u₂, U.mul_mem hu₁ hu₂, u₁ * i₂ + i₁ * u₂ + i₁ * i₂,
          I.add_mem (I.add_mem (hI.1 u₁ i₂ hi₂) (hI.2 i₁ hi₁ u₂)) (hI.2 i₁ hi₁ i₂), rfl⟩ }
  exact le_antisymm (fun _ hx ↦ (sup_le (fun _ h ↦ Submodule.mem_sup_left h)
    (fun _ h ↦ Submodule.mem_sup_right h) : U ⊔ idealSubalgebra hI ≤ S) hx)
    (sup_le (fun _ h ↦ NonUnitalAlgebra.mem_sup_left h)
      (fun _ h ↦ NonUnitalAlgebra.mem_sup_right h))

private def subalgebraOrderIsoIic (W : NonUnitalSubalgebra K A) :
    NonUnitalSubalgebra K W ≃o Set.Iic W where
  toFun S := ⟨S.map (NonUnitalSubalgebraClass.subtype W), fun _ hx ↦ by
    rcases NonUnitalSubalgebra.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property⟩
  invFun T := T.val.comap (NonUnitalSubalgebraClass.subtype W)
  left_inv S := by
    ext x; simp only [NonUnitalSubalgebra.mem_comap, NonUnitalSubalgebra.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv T := Subtype.ext <| by
    ext x; simp only [NonUnitalSubalgebra.mem_map, NonUnitalSubalgebra.mem_comap]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, T.property hx⟩, hx, rfl⟩⟩
  map_rel_iff' {S₁ S₂} := ⟨fun h x hx ↦ by
    rcases NonUnitalSubalgebra.mem_map.mp (h (NonUnitalSubalgebra.mem_map.mpr ⟨x, hx, rfl⟩))
      with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy, fun h ↦ NonUnitalSubalgebra.map_mono h⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem subalgebraOrderIsoIic_symm_apply (W : NonUnitalSubalgebra K A) (T : Set.Iic W) :
    (subalgebraOrderIsoIic W).symm T = T.val.comap (NonUnitalSubalgebraClass.subtype W) := rfl

private theorem subalgebraOrderIsoIic_top (W : NonUnitalSubalgebra K A) :
    subalgebraOrderIsoIic W ⊤ = (⊤ : Set.Iic W) :=
  Subtype.ext (le_antisymm (subalgebraOrderIsoIic W ⊤).property fun x hx ↦
    NonUnitalSubalgebra.mem_map.mpr ⟨⟨x, hx⟩, trivial, rfl⟩)

private theorem covBy_Iic_symm_top_iff {W U : NonUnitalSubalgebra K A} (hUW : U ≤ W) :
    (subalgebraOrderIsoIic W).symm ⟨U, hUW⟩ ⋖ ⊤ ↔ U ⋖ W := by
  let e := subalgebraOrderIsoIic W; rw [← orderIso_covBy_iff e, OrderIso.apply_symm_apply,
    subalgebraOrderIsoIic_top]
  exact iic_covBy_iff (x := (⟨U, hUW⟩ : Set.Iic W)) (y := (⊤ : Set.Iic W))

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem comap_subtype_toSubmodule_map {W U : NonUnitalSubalgebra K A} (hUW : U ≤ W) :
    (U.comap (NonUnitalSubalgebraClass.subtype W)).toSubmodule.map W.toSubmodule.subtype =
      U.toSubmodule := by
  ext x; simp only [Submodule.mem_map, NonUnitalSubalgebra.mem_toSubmodule,
    NonUnitalSubalgebra.mem_comap, Submodule.coe_subtype]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hUW hx⟩, hx, rfl⟩⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem finrank_comap_subtype {W U : NonUnitalSubalgebra K A} (hUW : U ≤ W) :
    Module.finrank K (U.comap (NonUnitalSubalgebraClass.subtype W)) = Module.finrank K U := by
  have h1 := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.toSubmodule.subtype
    Subtype.val_injective (U.comap (NonUnitalSubalgebraClass.subtype W)).toSubmodule)
  rw [comap_subtype_toSubmodule_map hUW] at h1; exact h1

private theorem isUpperModularLattice_of_subalgebra
    [IsUpperModularLattice (NonUnitalSubalgebra K A)] (W : NonUnitalSubalgebra K A) :
    IsUpperModularLattice (NonUnitalSubalgebra K W) := by
  let e := subalgebraOrderIsoIic W; refine ⟨fun {S₁ S₂} hcov ↦ ?_⟩
  rw [← orderIso_covBy_iff e, map_inf e] at hcov; rw [← orderIso_covBy_iff e, map_sup e]
  have hsupA := covBy_sup_of_inf_covBy_left
    (⟨hcov.1, fun Z h1 h2 ↦ hcov.2 (c := ⟨Z, le_trans h2.le (e S₁).property⟩) h1 h2⟩ :
      (e S₁).val ⊓ (e S₂).val ⋖ (e S₁).val)
  exact ⟨hsupA.1, fun Z h1 h2 ↦ hsupA.2 h1 h2⟩

private theorem isModularLattice_subalgebra_of_sup_eq
    (hsup : ∀ U V : NonUnitalSubalgebra K A, (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule) :
    IsModularLattice (NonUnitalSubalgebra K A) :=
  ⟨fun {U} V {W} hUW ↦ by
    change ((U ⊔ V) ⊓ W).toSubmodule ≤ (U ⊔ V ⊓ W).toSubmodule
    rw [NonUnitalAlgebra.inf_toSubmodule, hsup U V, hsup U (V ⊓ W),
      NonUnitalAlgebra.inf_toSubmodule]
    exact sup_inf_le_assoc_of_le V.toSubmodule hUW⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem isSolvable_of_subalgebra (hsolv : IsSolvable K A) (W : NonUnitalSubalgebra K A) :
    IsSolvable K W := by
  rcases hsolv with ⟨m, hm⟩
  refine ⟨m, le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr (Subtype.ext ?_)⟩
  have hmap : ∀ k : ℕ,
      (derivedSeries K W k).map W.toSubmodule.subtype ≤ derivedSeries K A k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [derivedSeries_succ, derivedSeries_succ, Submodule.map_le_iff_le_comap,
        mulSubmodule_le_iff]
      intro u hu v hv; rw [Submodule.mem_comap, Submodule.coe_subtype]
      exact mul_mem_mulSubmodule (ih ⟨u, hu, rfl⟩) (ih ⟨v, hv, rfl⟩)
  exact (Submodule.mem_bot K).mp (hm ▸ hmap m ⟨x, hx, rfl⟩)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem squareSubmodule_lt_top_of_isSolvable [Nontrivial A] (hsolv : IsSolvable K A) :
    squareSubmodule K A < ⊤ := by
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  have hall : ∀ m : ℕ, derivedSeries K A m = ⊤ := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [derivedSeries_succ, ih, ← squareSubmodule_def, htop]
  rcases hsolv with ⟨m, hm⟩; rw [hall m] at hm; exact top_ne_bot hm

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem finrank_subalgebra_lt_of_lt {U V : NonUnitalSubalgebra K A}
    [FiniteDimensional K A] (hUV : U < V) : Module.finrank K ↥U < Module.finrank K ↥V :=
  Submodule.finrank_lt_finrank_of_lt (s := U.toSubmodule) (t := V.toSubmodule) hUV

private theorem finrank_subalgebra_bot :
    Module.finrank K ↥(⊥ : NonUnitalSubalgebra K A) = 0 :=
  (LinearEquiv.finrank_eq
    (LinearEquiv.ofEq (⊥ : NonUnitalSubalgebra K A).toSubmodule ⊥
      (SetLike.ext fun _ ↦ NonUnitalAlgebra.mem_bot))).trans (finrank_bot K A)

private theorem finrank_subalgebra_top :
    Module.finrank K ↥(⊤ : NonUnitalSubalgebra K A) = Module.finrank K A :=
  (LinearEquiv.finrank_eq
    (LinearEquiv.ofEq (⊤ : NonUnitalSubalgebra K A).toSubmodule ⊤
      NonUnitalAlgebra.top_toSubmodule)).trans (finrank_top K A)

private theorem finrank_subalgebra_lt_top {W : NonUnitalSubalgebra K A}
    [FiniteDimensional K A] (hW : W < ⊤) : Module.finrank K ↥W < Module.finrank K A := by
  have h := finrank_subalgebra_lt_of_lt hW; rw [finrank_subalgebra_top] at h; exact h

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem finrank_subalgebra_mono {U V : NonUnitalSubalgebra K A}
    [FiniteDimensional K A] (hUV : U ≤ V) : Module.finrank K ↥U ≤ Module.finrank K ↥V :=
  Submodule.finrank_mono (s := U.toSubmodule) (t := V.toSubmodule) hUV

private theorem finrank_sup_sub_add_inf (U V : NonUnitalSubalgebra K A) [FiniteDimensional K A] :
    Module.finrank K ↥(U.toSubmodule ⊔ V.toSubmodule) + Module.finrank K ↥(U ⊓ V) =
      Module.finrank K ↥U + Module.finrank K ↥V :=
  Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule V.toSubmodule

private theorem append_singleton_chain {α : Type*} {R : α → α → Prop} {c : List α} {x y : α}
    (hc : c.IsChain R) (hlast : c.getLast? = some x) (hxy : R x y) :
    (c ++ [y]).IsChain R :=
  hc.append (List.isChain_singleton y) fun a ha b hb ↦ by
    rw [hlast, Option.mem_def, Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst ha hb; exact hxy

private theorem exists_hyperplane_subalgebra {C : NonUnitalSubalgebra K A}
    [FiniteDimensional K A] (hIC : squareSubmodule K A ≤ C.toSubmodule) (hC : C < ⊤) :
    ∃ H : NonUnitalSubalgebra K A,
      C ≤ H ∧ H < ⊤ ∧ Module.finrank K ↥H + 1 = Module.finrank K A := by
  have hCsub_lt : C.toSubmodule < ⊤ := lt_of_le_of_ne le_top fun heq ↦
    hC.ne (SetLike.ext fun x ↦ by simpa using SetLike.ext_iff.mp heq x)
  have hq_pos : 0 < Module.finrank K (A ⧸ C.toSubmodule) := by
    have hadd := Submodule.finrank_quotient_add_finrank C.toSubmodule
    have hlt' := Submodule.finrank_lt_finrank_of_lt hCsub_lt; rw [finrank_top] at hlt'; omega
  obtain ⟨v, hv0⟩ : ∃ v : A ⧸ C.toSubmodule, v ≠ 0 := by
    by_contra h0; push Not at h0
    have : Subsingleton (A ⧸ C.toSubmodule) := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
    have := Module.finrank_zero_of_subsingleton (R := K) (M := A ⧸ C.toSubmodule); omega
  obtain ⟨H₀, hH₀⟩ := Submodule.exists_isCompl (Submodule.span K {v})
  have hH₀_dim : Module.finrank K H₀ + 1 = Module.finrank K (A ⧸ C.toSubmodule) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {v}) H₀
    rw [hH₀.codisjoint.eq_top, hH₀.disjoint.eq_bot, finrank_top, finrank_bot,
      finrank_span_singleton hv0] at hsum; omega
  let Hsub : Submodule K A := H₀.comap C.toSubmodule.mkQ
  have hCH : C.toSubmodule ≤ Hsub := fun x hx ↦ by
    simp only [Hsub, Submodule.mem_comap, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero C.toSubmodule).mpr hx]; exact zero_mem H₀
  have hH_dim : Module.finrank K Hsub = Module.finrank K H₀ + Module.finrank K C.toSubmodule := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (C.toSubmodule.mkQ.domRestrict Hsub)
    have hrng : LinearMap.range (C.toSubmodule.mkQ.domRestrict Hsub) = H₀ := by
      ext q; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
        Subtype.exists, Submodule.mem_comap, Hsub, exists_prop]
      refine ⟨fun ⟨y, hy, hyq⟩ ↦ hyq ▸ hy, fun hq ↦ ?_⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective C.toSubmodule q; exact ⟨y, hq, rfl⟩
    have hker' : Module.finrank K
        (LinearMap.ker (C.toSubmodule.mkQ.domRestrict Hsub)) = Module.finrank K C.toSubmodule := by
      have : LinearMap.ker (C.toSubmodule.mkQ.domRestrict Hsub) =
          C.toSubmodule.comap Hsub.subtype := by ext x; simp [Submodule.mem_comap]
      rw [this]; exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hCH)
    rw [hrng, hker'] at hrk; exact hrk.symm
  let H : NonUnitalSubalgebra K A := Hsub.toNonUnitalSubalgebra fun x y _ _ ↦
    hCH (hIC (mul_mem_squareSubmodule x y))
  have htot := Submodule.finrank_quotient_add_finrank C.toSubmodule
  have hH_lt : H < ⊤ := lt_of_le_of_ne le_top fun heq ↦ by
    have h1 : Hsub = ⊤ := by
      rw [← NonUnitalAlgebra.top_toSubmodule]; exact congrArg NonUnitalSubalgebra.toSubmodule heq
    rw [h1, finrank_top] at hH_dim; omega
  refine ⟨H, hCH, hH_lt, ?_⟩; change Module.finrank K Hsub + 1 = Module.finrank K A; omega

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem exists_covBy_of_lt {U V : NonUnitalSubalgebra K A}
    [FiniteDimensional K A] (hUV : U < V) : ∃ W : NonUnitalSubalgebra K A, U ≤ W ∧ W ⋖ V := by
  let P : ℕ → Prop := fun k ↦ k < Module.finrank K ↥V ∧
    ∃ W : NonUnitalSubalgebra K A, U ≤ W ∧ W < V ∧
      Module.finrank K ↥W = Module.finrank K ↥V - 1 - k
  have hex : ∃ k : ℕ, P k := by
    have hlt := finrank_subalgebra_lt_of_lt hUV
    exact ⟨Module.finrank K ↥V - 1 - Module.finrank K ↥U, by omega, U, le_rfl, hUV, by omega⟩
  classical
  obtain ⟨_, W, hUW, hWV, _⟩ := Nat.find_spec hex
  refine ⟨W, hUW, hWV, fun Z hWZ hZV ↦ ?_⟩
  have h1 := finrank_subalgebra_lt_of_lt hWZ; have h2 := finrank_subalgebra_lt_of_lt hZV
  exact Nat.find_min hex (m := Module.finrank K ↥V - 1 - Module.finrank K ↥Z) (by omega)
    ⟨by omega, Z, le_trans hUW hWZ.le, hZV, by omega⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem exists_covBy_gt_of_lt {U V : NonUnitalSubalgebra K A}
    [FiniteDimensional K A] (hUV : U < V) : ∃ W : NonUnitalSubalgebra K A, U ⋖ W ∧ W ≤ V := by
  let P : ℕ → Prop := fun k ↦ ∃ W : NonUnitalSubalgebra K A,
    U < W ∧ W ≤ V ∧ Module.finrank K ↥W - Module.finrank K ↥U = k
  have hex : ∃ k : ℕ, P k := ⟨_, V, hUV, le_rfl, rfl⟩
  classical
  obtain ⟨W, hUW, hWV, _⟩ := Nat.find_spec hex
  refine ⟨W, ⟨hUW, fun Z hUZ hZW ↦ ?_⟩, hWV⟩
  have h1 := finrank_subalgebra_lt_of_lt hUZ; have h2 := finrank_subalgebra_lt_of_lt hZW
  exact Nat.find_min hex (m := Module.finrank K ↥Z - Module.finrank K ↥U) (by omega)
    ⟨Z, hUZ, le_trans hZW.le hWV, rfl⟩

private theorem subalgebra_eq_bot_of_finrank_zero [FiniteDimensional K A]
    {W : NonUnitalSubalgebra K A} (h : Module.finrank K ↥W = 0) : W = ⊥ := by
  have : FiniteDimensional K ↥W := inferInstanceAs (FiniteDimensional K ↥W.toSubmodule)
  have hsub : Subsingleton ↥W := (Module.finrank_zero_iff (R := K)).mp h
  exact le_bot_iff.mp (fun x (hx : x ∈ W) ↦
    NonUnitalAlgebra.mem_bot.mpr (congrArg Subtype.val (@Subsingleton.elim ↥W hsub ⟨x, hx⟩ 0)) :
      W ≤ ⊥)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem finrank_submodule_pos_of_ne_bot [FiniteDimensional K A]
    {J : Submodule K A} (hJ : J ≠ ⊥) : 0 < Module.finrank K ↥J := by
  by_contra h0
  have hsub : Subsingleton ↥J := (Module.finrank_zero_iff (R := K)).mp (by omega)
  exact hJ (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr
    (congrArg Subtype.val (@Subsingleton.elim ↥J hsub ⟨x, hx⟩ 0)))

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem finrank_map_mkQ_add [FiniteDimensional K A]
    {J S : Submodule K A} (hJS : J ≤ S) :
    Module.finrank K ↥(S.map J.mkQ) + Module.finrank K ↥J = Module.finrank K ↥S := by
  let f := J.mkQ.domRestrict S
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hrng : LinearMap.range f = S.map J.mkQ := by ext q; simp [f, Submodule.mem_map]
  have hker : Module.finrank K (LinearMap.ker f) = Module.finrank K ↥J := by
    have hker_eq : LinearMap.ker f = J.comap S.subtype := by ext x; simp [f, Submodule.mem_comap]
    rw [hker_eq, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hJS)]
  rw [hrng, hker] at hrk; exact hrk

end

section

private theorem finrank_covBy_top_of_isUpperModular
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hsolv : IsSolvable K A) [IsUpperModularLattice (NonUnitalSubalgebra K A)]
    {C : NonUnitalSubalgebra K A} (hC : C ⋖ ⊤) :
    Module.finrank K A = Module.finrank K ↥C + 1 := by
  induction hn : Module.finrank K A using Nat.strong_induction_on generalizing A C with
  | ind n ih =>
    rw [← hn]
    have : Nontrivial A := by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hC.ne (Subsingleton.elim C ⊤)
    let hS := isTwoSidedIdealSubmodule_squareSubmodule (K := K) (A := A)
    obtain ⟨H, hSH, hH_lt, hH_dim⟩ := exists_hyperplane_subalgebra
      (C := idealSubalgebra hS) le_rfl (squareSubmodule_lt_top_of_isSolvable hsolv)
    by_cases hHC : H ≤ C
    · have hC_dim := finrank_subalgebra_lt_top hC.lt; have hHC_dim := finrank_subalgebra_mono hHC
      omega
    · have hCH_top : C ⊔ H = ⊤ :=
        (hC.eq_or_eq le_sup_left le_top).resolve_left fun heq ↦ hHC (heq ▸ le_sup_right)
      have hH_ideal : IsTwoSidedIdealSubmodule K H.toSubmodule :=
        ⟨fun a x _ ↦ hSH (mul_mem_squareSubmodule a x),
         fun x _ a ↦ hSH (mul_mem_squareSubmodule x a)⟩
      have hCH_sub : C.toSubmodule ⊔ H.toSubmodule = ⊤ := by
        have h := sup_toSubmodule_eq_of_isTwoSidedIdealSubmodule C hH_ideal
        change (C ⊔ H).toSubmodule = C.toSubmodule ⊔ H.toSubmodule at h
        rw [hCH_top, NonUnitalAlgebra.top_toSubmodule] at h; exact h.symm
      have hgrass := finrank_sup_sub_add_inf C H
      rw [hCH_sub, finrank_top] at hgrass
      have hCH_cov_C : C ⊓ H ⋖ C :=
        ⟨lt_of_le_of_ne inf_le_left fun heq ↦ by
          have := congrArg (fun S : NonUnitalSubalgebra K A ↦ Module.finrank K ↥S) heq; omega,
         fun Z h1 h2 ↦ by
          have := finrank_subalgebra_lt_of_lt h1; have := finrank_subalgebra_lt_of_lt h2; omega⟩
      have hCH_cov_H : C ⊓ H ⋖ H := by
        refine ⟨lt_of_le_of_ne inf_le_right fun heq ↦ hHC (inf_eq_right.mp heq), fun W h1 h2 ↦ ?_⟩
        obtain ⟨W₀, hUW₀, hW₀W⟩ := exists_covBy_gt_of_lt h1
        have hCW₀ : C ⊓ W₀ = C ⊓ H :=
          le_antisymm (inf_le_inf_left C (le_trans hW₀W h2.le)) (le_inf inf_le_left hUW₀.le)
        have hCW₀_top : C ⊔ W₀ = ⊤ :=
          (hC.eq_or_eq le_sup_left le_top).resolve_left fun heq ↦
            hUW₀.ne (hCW₀.symm.trans (inf_eq_right.mpr (sup_eq_left.mp heq)))
        have hW₀_top : W₀ ⋖ ⊤ := by
          have h := covBy_sup_of_inf_covBy_left (hCW₀.symm ▸ hCH_cov_C)
          rwa [hCW₀_top] at h
        exact hW₀_top.2 (lt_of_le_of_lt hW₀W h2) hH_lt
      have : FiniteDimensional K ↥H := inferInstanceAs (FiniteDimensional K ↥H.toSubmodule)
      have : IsUpperModularLattice (NonUnitalSubalgebra K ↥H) :=
        isUpperModularLattice_of_subalgebra H
      have hH_step := ih (Module.finrank K ↥H) (hn ▸ finrank_subalgebra_lt_top hH_lt)
        (isSolvable_of_subalgebra hsolv H) ((covBy_Iic_symm_top_iff inf_le_right).mpr hCH_cov_H) rfl
      rw [subalgebraOrderIsoIic_symm_apply, finrank_comap_subtype inf_le_right] at hH_step
      dsimp only at hH_step; omega

private theorem exists_complete_flag_of_isSolvable
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hsolv : IsSolvable K A) :
    ∃ c : List (NonUnitalSubalgebra K A), c.IsChain (· ⋖ ·) ∧ c.head? = some ⊥ ∧
      c.getLast? = some ⊤ ∧ c.length = Module.finrank K A + 1 := by
  induction hn : Module.finrank K A using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases n with _ | k
    · have hsub : Subsingleton A := Module.finrank_zero_iff.mp hn
      exact ⟨[⊥], List.isChain_singleton ⊥, rfl,
        by simp [Subsingleton.elim (⊥ : NonUnitalSubalgebra K A) ⊤], rfl⟩
    · have : Nontrivial A := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K A)
      obtain ⟨Halg, _, hH_lt, hHdim⟩ := exists_hyperplane_subalgebra
        (C := idealSubalgebra (isTwoSidedIdealSubmodule_squareSubmodule (K := K) (A := A)))
        le_rfl (squareSubmodule_lt_top_of_isSolvable hsolv)
      have hH_cov : Halg ⋖ ⊤ := ⟨hH_lt, fun Z hHZ hZT ↦ by
        have h1 := finrank_subalgebra_lt_of_lt hHZ; have h2 := finrank_subalgebra_lt_top hZT; omega⟩
      have : FiniteDimensional K ↥Halg := inferInstanceAs (FiniteDimensional K ↥Halg.toSubmodule)
      obtain ⟨c₀, hc₀, hhead₀, hlast₀, hlen₀⟩ := ih k (by omega)
        (isSolvable_of_subalgebra hsolv Halg) (by omega)
      let eH := subalgebraOrderIsoIic Halg
      let c₁ : List (NonUnitalSubalgebra K A) := c₀.map fun X ↦ (eH X).val
      have hc₁ : c₁.IsChain (· ⋖ ·) := by
        rw [List.isChain_map]
        exact hc₀.imp fun _ _ h ↦ iic_covBy_iff.mp ((orderIso_covBy_iff eH).mpr h)
      have hlast₁ : c₁.getLast? = some Halg := by
        rw [List.getLast?_map, hlast₀]
        exact congrArg some (Subtype.ext_iff.mp (subalgebraOrderIsoIic_top Halg))
      refine ⟨c₁ ++ [⊤], append_singleton_chain hc₁ hlast₁ hH_cov, ?_, by simp, by simp [c₁, hlen₀]⟩
      have hbot : (eH (⊥ : NonUnitalSubalgebra K ↥Halg)).val = ⊥ :=
        le_antisymm (fun x hx ↦ by
          rcases NonUnitalSubalgebra.mem_map.mp hx with ⟨y, hy, rfl⟩
          rw [NonUnitalAlgebra.mem_bot.mp hy, map_zero]; exact zero_mem _) bot_le
      rw [List.head?_append, List.head?_map, hhead₀, Option.map_some, hbot]; rfl

private theorem isSupersolvable_of_subalgebra
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A] [FiniteDimensional K A]
    (hsuper : IsSupersolvable K A) (W : NonUnitalSubalgebra K A) : IsSupersolvable K W := by
  classical
  rcases hsuper with ⟨n, I, h0, htop, hstep, hideal⟩
  have hprefix : ∀ k : ℕ, (hk : k ≤ n) → ∃ (r : ℕ) (F : Fin (r + 1) → Submodule K ↥W),
      F 0 = ⊥ ∧
      F ⟨r, Nat.lt_succ_self r⟩ = (I ⟨k, Nat.lt_succ_of_le hk⟩).comap W.toSubmodule.subtype ∧
      (∀ i : Fin r, F i.castSucc < F i.succ ∧
        Module.finrank K ↥(F i.succ) = Module.finrank K ↥(F i.castSucc) + 1) ∧
      (∀ i : Fin (r + 1), IsTwoSidedIdealSubmodule K (F i)) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨0, fun _ ↦ ⊥, rfl, ?_, fun i ↦ Fin.elim0 i,
        fun _ ↦ isTwoSidedIdealSubmodule_bot K⟩
      change ⊥ = Submodule.comap W.toSubmodule.subtype (I 0); rw [h0]; ext x; simp
    | succ k ih =>
      intro hk; obtain ⟨r, F, hF0, hFr, hFstep, hFideal⟩ := ih (Nat.le_of_succ_le hk)
      let P := (I ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).comap W.toSubmodule.subtype
      let Q := (I ⟨k + 1, Nat.lt_succ_of_le hk⟩).comap W.toSubmodule.subtype
      have hPQ : P ≤ Q := fun x hx ↦ (hstep ⟨k, hk⟩).1.le hx
      by_cases heq : P = Q
      · exact ⟨r, F, hF0, hFr.trans heq, hFstep, hFideal⟩
      · have hdim_lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hPQ heq)
        have hsup_le : Q.map W.toSubmodule.subtype ⊔
            I ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ ≤ I ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
          sup_le (by rintro _ ⟨x, hx, rfl⟩; exact hx) (hstep ⟨k, hk⟩).1.le
        have hinf_eq : Q.map W.toSubmodule.subtype ⊓
            I ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ = P.map W.toSubmodule.subtype := by
          ext x; simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_comap,
            Submodule.coe_subtype, P, Q]
          exact ⟨fun ⟨⟨y, _, hyx⟩, hy⟩ ↦ ⟨y, hyx ▸ hy, hyx⟩,
            fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, (hstep ⟨k, hk⟩).1.le hy, hyx⟩, hyx ▸ hy⟩⟩
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
          (Q.map W.toSubmodule.subtype) (I ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)
        rw [hinf_eq] at hgrass
        have hp_dim : Module.finrank K ↥(P.map W.toSubmodule.subtype) = Module.finrank K ↥P :=
          (LinearEquiv.finrank_eq
            (Submodule.equivMapOfInjective W.toSubmodule.subtype Subtype.val_injective P)).symm
        have hq_dim : Module.finrank K ↥(Q.map W.toSubmodule.subtype) = Module.finrank K ↥Q :=
          (LinearEquiv.finrank_eq
            (Submodule.equivMapOfInjective W.toSubmodule.subtype Subtype.val_injective Q)).symm
        have hsup_dim := Submodule.finrank_mono hsup_le
        have hstep_dim := (hstep ⟨k, hk⟩).2
        rw [show (⟨k, hk⟩ : Fin n).castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ from
          Fin.ext rfl, show (⟨k, hk⟩ : Fin n).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ from
          Fin.ext rfl] at hstep_dim
        have hdim_succ : Module.finrank K ↥Q = Module.finrank K ↥P + 1 := by omega
        let F' : Fin (r + 2) → Submodule K ↥W := fun i ↦
          if h : i.val < r + 1 then F ⟨i.val, h⟩ else Q
        refine ⟨r + 1, F', by simp [F', hF0], dite_eq_right (Nat.lt_irrefl _),
          fun i ↦ ?_, fun i ↦ ?_⟩
        · rw [show F' i.castSucc = F i from dite_eq_left i.isLt]
          by_cases hi : i.val + 1 < r + 1
          · rw [show F' i.succ = F ⟨i.val + 1, hi⟩ from dite_eq_left hi]
            exact hFstep ⟨i.val, by omega⟩
          · have hFi : F i = P :=
              (congrArg F (Fin.ext (by change (i : ℕ) = r; have := i.isLt; omega))).trans hFr
            rw [show F' i.succ = Q from dite_eq_right hi, hFi]
            exact ⟨lt_of_le_of_ne hPQ heq, hdim_succ⟩
        · dsimp only [F']; split_ifs
          · exact hFideal _
          · exact ⟨fun a x hx ↦ (hideal _).1 (a : A) (x : A) hx,
              fun x hx a ↦ (hideal _).2 (x : A) hx (a : A)⟩
  obtain ⟨r, F, hF0, hFr, hFstep, hFideal⟩ := hprefix n le_rfl
  refine ⟨r, F, hF0, ?_, hFstep, hFideal⟩; rw [hFr, htop]; ext x; simp

private theorem finrank_covBy_top_of_isSupersolvable
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A] :
    ∀ (n : ℕ) (I : Fin (n + 1) → Submodule K A),
      I 0 = ⊥ → I ⟨n, Nat.lt_succ_self n⟩ = ⊤ →
      (∀ k : Fin n, I k.castSucc < I k.succ ∧
        Module.finrank K ↥(I k.succ) = Module.finrank K ↥(I k.castSucc) + 1) →
      (∀ k : Fin (n + 1), IsTwoSidedIdealSubmodule K (I k)) →
      ∀ {M : NonUnitalSubalgebra K A}, M ⋖ ⊤ → Module.finrank K A = Module.finrank K ↥M + 1
  | 0, I, h0, htop, _, _, M, hM => by
    exfalso; have : Subsingleton A := ⟨fun x y ↦ by
      have hx : x ∈ I 0 := htop ▸ Submodule.mem_top; have hy : y ∈ I 0 := htop ▸ Submodule.mem_top
      rw [h0, Submodule.mem_bot] at hx hy; rw [hx, hy]⟩
    exact hM.ne (Subsingleton.elim M ⊤)
  | m + 1, I, h0, htop, hstep, hideal, M, hM => by
    let I₁ := I ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
    have hI₁_ideal : IsTwoSidedIdealSubmodule K I₁ :=
      hideal ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
    have hI₁_dim : Module.finrank K ↥I₁ = 1 := by
      have h := (hstep 0).2; rw [show I (0 : Fin (m + 1)).castSucc = ⊥ from h0, finrank_bot] at h
      exact h
    let J₁ := idealSubalgebra hI₁_ideal
    by_cases hJM : J₁ ≤ M
    · let Q := IdealQuotient hI₁_ideal; let π := idealQuotientMk hI₁_ideal
      have : FiniteDimensional K Q :=
        Module.Finite.of_surjective (π : A →ₗ[K] Q) (idealQuotientMk_surjective hI₁_ideal)
      let Iq : Fin (m + 1) → Submodule K Q := fun k ↦ (I k.succ).map (π : A →ₗ[K] Q)
      have hIq0 : Iq 0 = ⊥ := by
        simp only [Iq, Fin.succ_zero_eq_one']; ext q
        obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI₁_ideal q
        simp only [Submodule.mem_map, Submodule.mem_bot]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ (idealQuotientMk_eq_zero_iff hI₁_ideal x).mpr
          (by simpa using I₁.add_mem ((idealQuotientMk_eq_iff hI₁_ideal x y).mp hyx.symm) hy),
          fun hx ↦ ⟨x, (idealQuotientMk_eq_zero_iff hI₁_ideal x).mp hx, rfl⟩⟩
      have hIq_top : Iq ⟨m, Nat.lt_succ_self m⟩ = ⊤ := by
        dsimp only [Iq]; rw [Fin.succ_mk, htop, Submodule.map_top, LinearMap.range_eq_top]
        exact idealQuotientMk_surjective hI₁_ideal
      have hI₁_le : ∀ k : Fin (m + 1), I₁ ≤ I k.succ := fun ⟨kv, hkv⟩ ↦ by
        induction kv with | zero => exact le_rfl | succ kv ihkv =>
          exact le_trans (ihkv (by omega)) (hstep ⟨kv + 1, by omega⟩).1.le
      have hIq_dim : ∀ k : Fin (m + 1),
          Module.finrank K ↥(Iq k) + 1 = Module.finrank K ↥(I k.succ) := fun k ↦ by
        have h := finrank_map_mkQ_add (hI₁_le k); rw [hI₁_dim] at h; exact h
      have hIq_step : ∀ k : Fin m, Iq k.castSucc < Iq k.succ ∧
          Module.finrank K ↥(Iq k.succ) = Module.finrank K ↥(Iq k.castSucc) + 1 := fun k ↦ by
        have hle := Submodule.map_mono (f := (π : A →ₗ[K] Q)) (hstep k.succ).1.le
        have hd0 := hIq_dim k.castSucc; have hd1 := hIq_dim k.succ; have hs := (hstep k.succ).2
        rw [show k.castSucc.succ = k.succ.castSucc from Fin.ext rfl] at hd0
        refine ⟨lt_of_le_of_ne hle fun heq ↦ ?_, by omega⟩
        have := congrArg (fun S : Submodule K Q ↦ Module.finrank K ↥S) heq; omega
      have hIq_ideal : ∀ k : Fin (m + 1), IsTwoSidedIdealSubmodule K (Iq k) := fun k ↦
        ⟨fun a q hq ↦ by
          obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI₁_ideal a
          rcases Submodule.mem_map.mp hq with ⟨y, hy, rfl⟩
          exact Submodule.mem_map.mpr ⟨x * y, (hideal k.succ).1 x y hy, map_mul π x y⟩,
         fun q hq a ↦ by
          obtain ⟨x, rfl⟩ := idealQuotientMk_surjective hI₁_ideal a
          rcases Submodule.mem_map.mp hq with ⟨y, hy, rfl⟩
          exact Submodule.mem_map.mpr ⟨y * x, (hideal k.succ).2 y hy x, map_mul π y x⟩⟩
      have hQ_dim := finrank_covBy_top_of_isSupersolvable m Iq hIq0 hIq_top hIq_step hIq_ideal
        (covBy_quotient_top_of_covBy hI₁_ideal hJM hM)
      have hQ_tot := Submodule.finrank_quotient_add_finrank I₁
      have hM_tot := finrank_map_mkQ_add (show I₁ ≤ M.toSubmodule from hJM)
      change Module.finrank K ↥((subalgebraQuotientOrderIso hI₁_ideal).symm ⟨M, hJM⟩) +
        Module.finrank K ↥I₁ = Module.finrank K ↥M at hM_tot
      change Module.finrank K Q + Module.finrank K ↥I₁ = Module.finrank K A at hQ_tot
      dsimp only [Q] at hQ_dim hQ_tot; omega
    · have hMJ_top : M ⊔ J₁ = ⊤ :=
        (hM.eq_or_eq le_sup_left le_top).resolve_left fun heq ↦ hJM (heq ▸ le_sup_right)
      have hsup_sub : M.toSubmodule ⊔ I₁ = ⊤ := by
        have h1 := sup_toSubmodule_eq_of_isTwoSidedIdealSubmodule M hI₁_ideal
        rw [hMJ_top, NonUnitalAlgebra.top_toSubmodule] at h1; exact h1.symm
      have hinf_bot : M.toSubmodule ⊓ I₁ = ⊥ := by
        by_contra hne
        have hpos := finrank_submodule_pos_of_ne_bot hne
        have hle_dim := Submodule.finrank_mono (s := M.toSubmodule ⊓ I₁) (t := I₁) inf_le_right
        have heq_I₁ :=
          Submodule.eq_of_le_of_finrank_le (inf_le_right : M.toSubmodule ⊓ I₁ ≤ I₁) (by omega)
        exact hJM fun x (hx : x ∈ I₁) ↦ ((heq_I₁.symm ▸ hx : x ∈ M.toSubmodule ⊓ I₁)).1
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule I₁
      rw [hsup_sub, hinf_bot, finrank_top, finrank_bot, hI₁_dim] at hgrass
      change Module.finrank K A + 0 = Module.finrank K ↥M + 1 at hgrass; omega

end

section
variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private theorem isQuasiIdeal_of_isUpperModular_aux [FiniteDimensional K A]
    (hsolv : IsSolvable K A) [IsUpperModularLattice (NonUnitalSubalgebra K A)] :
    ∀ U : NonUnitalSubalgebra K A, IsQuasiIdeal K U := by
  induction hn : Module.finrank K A using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    have hsub_QI : ∀ (W U V : NonUnitalSubalgebra K A), W < ⊤ → U ≤ W → V ≤ W →
        (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := by
      intro W U V hW hUW hVW
      have : IsUpperModularLattice (NonUnitalSubalgebra K ↥W) :=
        isUpperModularLattice_of_subalgebra W
      have : FiniteDimensional K ↥W := inferInstanceAs (FiniteDimensional K ↥W.toSubmodule)
      let e := subalgebraOrderIsoIic W
      have hmod := ih (Module.finrank K ↥W) (hn ▸ finrank_subalgebra_lt_top hW)
        W (isSolvable_of_subalgebra hsolv W) rfl
        (e.symm (⟨U, hUW⟩ : Set.Iic W)) (e.symm (⟨V, hVW⟩ : Set.Iic W))
      rw [← map_sup e.symm (⟨U, hUW⟩ : Set.Iic W) (⟨V, hVW⟩ : Set.Iic W)] at hmod
      have hmap := congrArg (Submodule.map W.toSubmodule.subtype) hmod
      rw [subalgebraOrderIsoIic_symm_apply, subalgebraOrderIsoIic_symm_apply,
        subalgebraOrderIsoIic_symm_apply,
        show ((⟨U, hUW⟩ : Set.Iic W) ⊔ ⟨V, hVW⟩).val = U ⊔ V from rfl,
        comap_subtype_toSubmodule_map (sup_le hUW hVW), Submodule.map_sup,
        comap_subtype_toSubmodule_map hUW, comap_subtype_toSubmodule_map hVW] at hmap
      exact hmap
    by_contra hnot; push Not at hnot
    obtain ⟨U₀, hU₀⟩ := hnot; rw [isQuasiIdeal_iff] at hU₀; push Not at hU₀
    obtain ⟨V₀, hne₀⟩ := hU₀
    have hP₀ : U₀ ⊔ V₀ = ⊤ ∧ U₀.toSubmodule ⊔ V₀.toSubmodule < ⊤ := by
      have htop : U₀ ⊔ V₀ = ⊤ := by
        by_contra hntop
        exact hne₀ (hsub_QI (U₀ ⊔ V₀) U₀ V₀ (lt_of_le_of_ne le_top hntop) le_sup_left le_sup_right)
      refine ⟨htop, lt_of_le_of_ne le_top fun heq ↦ hne₀ ?_⟩
      rw [htop, NonUnitalAlgebra.top_toSubmodule, heq]
    let Q : ℕ → Prop := fun k ↦ k ≤ Module.finrank K A ∧
      ∃ U V : NonUnitalSubalgebra K A, U ⊔ V = ⊤ ∧ U.toSubmodule ⊔ V.toSubmodule < ⊤ ∧
        Module.finrank K ↥(U ⊓ V) = Module.finrank K A - k
    have hexQ : ∃ k : ℕ, Q k := ⟨Module.finrank K A - Module.finrank K ↥(U₀ ⊓ V₀),
      Nat.sub_le _ _, U₀, V₀, hP₀.1, hP₀.2,
      by have hle := Submodule.finrank_le (U₀ ⊓ V₀).toSubmodule
         change Module.finrank K ↥(U₀ ⊓ V₀) ≤ Module.finrank K A at hle; omega⟩
    classical
    let k_min := Nat.find hexQ
    let R : ℕ → Prop := fun s ↦ ∃ U V : NonUnitalSubalgebra K A,
      U ⊔ V = ⊤ ∧ U.toSubmodule ⊔ V.toSubmodule < ⊤ ∧
        Module.finrank K ↥(U ⊓ V) = Module.finrank K A - k_min ∧
        Module.finrank K ↥U + Module.finrank K ↥V = s
    have hexR : ∃ s : ℕ, R s := by
      obtain ⟨_, U₁, V₁, h1, h2, h3⟩ := Nat.find_spec hexQ
      exact ⟨Module.finrank K ↥U₁ + Module.finrank K ↥V₁, U₁, V₁, h1, h2, h3, rfl⟩
    let s_min := Nat.find hexR
    obtain ⟨U, V, hUV_top, hUV_lt, hUV_inf_dim, hUV_sum_dim⟩ := Nat.find_spec hexR
    have hcov_step : ∀ A₁ B₁ : NonUnitalSubalgebra K A,
        A₁ ⊔ B₁ = ⊤ → A₁.toSubmodule ⊔ B₁.toSubmodule < ⊤ →
        Module.finrank K ↥(A₁ ⊓ B₁) = Module.finrank K A - k_min →
        Module.finrank K ↥A₁ + Module.finrank K ↥B₁ = s_min → A₁ ⊓ B₁ ⋖ A₁ := by
      intro A₁ B₁ hAB_top hAB_lt hAB_inf_dim hAB_sum_dim
      have hinf_lt : A₁ ⊓ B₁ < A₁ := lt_of_le_of_ne inf_le_left fun heq ↦ by
        have hAB_top' := hAB_top; rw [sup_eq_right.mpr (inf_eq_left.mp heq)] at hAB_top'
        rw [hAB_top', NonUnitalAlgebra.top_toSubmodule, sup_top_eq] at hAB_lt
        exact (lt_irrefl (⊤ : Submodule K A)) hAB_lt
      refine ⟨hinf_lt, fun X hinfX hXA ↦ ?_⟩
      by_cases hXB_top : X ⊔ B₁ = ⊤
      · have hXB_inf : X ⊓ B₁ = A₁ ⊓ B₁ :=
          le_antisymm (inf_le_inf_right B₁ hXA.le) (le_inf hinfX.le inf_le_right)
        have hXB_lt : X.toSubmodule ⊔ B₁.toSubmodule < ⊤ :=
          lt_of_le_of_lt (sup_le (le_trans hXA.le le_sup_left) le_sup_right) hAB_lt
        have hX_dim := finrank_subalgebra_lt_of_lt hXA
        exact Nat.find_min hexR (by omega : Module.finrank K ↥X + Module.finrank K ↥B₁ < s_min)
          ⟨X, B₁, hXB_top, hXB_lt, hXB_inf ▸ hAB_inf_dim, rfl⟩
      · have hAXB_top : A₁ ⊔ (X ⊔ B₁) = ⊤ := by
          rw [← sup_assoc, sup_eq_left.mpr hXA.le, hAB_top]
        have hinf_gt : Module.finrank K ↥(A₁ ⊓ B₁) < Module.finrank K ↥(A₁ ⊓ (X ⊔ B₁)) :=
          lt_of_lt_of_le (finrank_subalgebra_lt_of_lt hinfX)
            (finrank_subalgebra_mono (le_inf hXA.le le_sup_left))
        have hAXB_eq_top : A₁.toSubmodule ⊔ (X ⊔ B₁).toSubmodule = ⊤ := by
          by_contra hne
          have hlt' : A₁.toSubmodule ⊔ (X ⊔ B₁).toSubmodule < ⊤ := lt_of_le_of_ne le_top hne
          have hleA : Module.finrank K ↥(A₁ ⊓ (X ⊔ B₁)) ≤ Module.finrank K A := by
            have := Submodule.finrank_le (A₁ ⊓ (X ⊔ B₁)).toSubmodule
            change Module.finrank K ↥(A₁ ⊓ (X ⊔ B₁)) ≤ Module.finrank K A at this; exact this
          exact Nat.find_min hexQ (m := Module.finrank K A - Module.finrank K ↥(A₁ ⊓ (X ⊔ B₁)))
            (by omega) ⟨Nat.sub_le _ _, A₁, X ⊔ B₁, hAXB_top, hlt', by omega⟩
        rw [hsub_QI (X ⊔ B₁) X B₁ (lt_of_le_of_ne le_top hXB_top) le_sup_left le_sup_right,
          ← sup_assoc, sup_eq_left.mpr (show X.toSubmodule ≤ A₁.toSubmodule from hXA.le)]
          at hAXB_eq_top
        exact hAB_lt.ne hAXB_eq_top
    have hcov_U : U ⊓ V ⋖ U := hcov_step U V hUV_top hUV_lt hUV_inf_dim hUV_sum_dim
    have hcov_V : U ⊓ V ⋖ V := by
      have h := hcov_step V U (sup_comm U V ▸ hUV_top)
        (sup_comm U.toSubmodule V.toSubmodule ▸ hUV_lt)
        (inf_comm U V ▸ hUV_inf_dim) (Nat.add_comm _ _ ▸ hUV_sum_dim)
      rwa [inf_comm] at h
    have hU_top : U ⋖ ⊤ := by have h := covBy_sup_of_inf_covBy_right hcov_V; rwa [hUV_top] at h
    have hV_top : V ⋖ ⊤ := by have h := covBy_sup_of_inf_covBy_left hcov_U; rwa [hUV_top] at h
    let hI := isTwoSidedIdealSubmodule_squareSubmodule (K := K) (A := A)
    let I := idealSubalgebra hI
    have hgrass := finrank_sup_sub_add_inf U V
    have hlt_dim : Module.finrank K ↥(U.toSubmodule ⊔ V.toSubmodule) < Module.finrank K A := by
      simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt hUV_lt
    have hU_dim := finrank_covBy_top_of_isUpperModular hsolv hU_top
    have hV_dim := finrank_covBy_top_of_isUpperModular hsolv hV_top
    have hnot_IU : ¬ (I ≤ U) := fun _ ↦ by
      have hV_lt' := finrank_subalgebra_lt_of_lt hcov_V.lt; omega
    have hUI_top : (U ⊔ I : NonUnitalSubalgebra K A) = ⊤ :=
      (hU_top.eq_or_eq le_sup_left le_top).resolve_left fun heq ↦ hnot_IU (heq ▸ le_sup_right)
    let M : NonUnitalSubalgebra K A := (U ⊓ V) ⊔ I
    by_cases hM_top : M = ⊤
    · have : FiniteDimensional K ↥U := inferInstanceAs (FiniteDimensional K ↥U.toSubmodule)
      have : IsUpperModularLattice (NonUnitalSubalgebra K ↥U) :=
        isUpperModularLattice_of_subalgebra U
      have hinf_dim : Module.finrank K ↥U = Module.finrank K ↥(U ⊓ V) + 1 := by
        have h := finrank_covBy_top_of_isUpperModular (A := U) (isSolvable_of_subalgebra hsolv U)
          (covBy_Iic_symm_top_iff inf_le_left |>.mpr hcov_U)
        rwa [subalgebraOrderIsoIic_symm_apply, finrank_comap_subtype inf_le_left] at h
      omega
    · have hM_lt : M < ⊤ := lt_of_le_of_ne le_top hM_top
      have : FiniteDimensional K ↥M := inferInstanceAs (FiniteDimensional K ↥M.toSubmodule)
      have : IsUpperModularLattice (NonUnitalSubalgebra K ↥M) :=
        isUpperModularLattice_of_subalgebra M
      have hUM_inf : U ⊓ M = U ⊓ V := by
        refine (hcov_U.eq_or_eq (le_inf inf_le_left le_sup_left) inf_le_left).resolve_right
          fun heq ↦ ?_
        have hUM_sup : U ⊔ M = ⊤ := by
          have : U ⊔ (U ⊓ V) = U := sup_eq_left.mpr inf_le_left
          rw [show U ⊔ M = (U ⊔ (U ⊓ V)) ⊔ I from (sup_assoc U (U ⊓ V) I).symm, this, hUI_top]
        exact hM_lt.ne ((sup_eq_right.mpr (inf_eq_left.mp heq)).symm.trans hUM_sup)
      have hinf_cov_M : U ⊓ V ⋖ M := by
        refine ⟨lt_of_le_of_ne le_sup_left fun heq ↦
          hnot_IU fun x hx ↦
            (show x ∈ U ⊓ V from heq ▸ ((le_sup_right : I ≤ (U ⊓ V) ⊔ I) hx)).1,
          fun W hinfW hWM ↦ ?_⟩
        have hUW_inf : U ⊓ W = U ⊓ V :=
          le_antisymm (hUM_inf ▸ inf_le_inf_left U hWM.le) (le_inf inf_le_left hinfW.le)
        have hW_cov_top : W ⋖ ⊤ := by
          have h := covBy_sup_of_inf_covBy_left (hUW_inf.symm ▸ hcov_U)
          have hUW_top : U ⊔ W = ⊤ :=
            (hU_top.eq_or_eq le_sup_left le_top).resolve_left fun heq ↦
              hinfW.not_ge (hUM_inf ▸ le_inf (sup_eq_left.mp heq) hWM.le)
          rwa [hUW_top] at h
        exact hW_cov_top.2 hWM hM_lt
      have hM_dim : Module.finrank K ↥M = Module.finrank K ↥(U ⊓ V) + 1 := by
        have h := finrank_covBy_top_of_isUpperModular (A := M) (isSolvable_of_subalgebra hsolv M)
          (covBy_Iic_symm_top_iff le_sup_left |>.mpr hinf_cov_M)
        rwa [subalgebraOrderIsoIic_symm_apply, finrank_comap_subtype le_sup_left] at h
      have hM_lt_dim := finrank_subalgebra_lt_top hM_lt; omega

/-- **Anquela (1994), Theorem 2.2**: for a finite-dimensional solvable non-associative algebra `A`
over a field `K`, modularity of `NonUnitalSubalgebra K A`, upper semimodularity of
`NonUnitalSubalgebra K A`, and every subalgebra of `A` being a quasi-ideal are equivalent. -/
theorem isModularLattice_subalgebra_tfae [FiniteDimensional K A] (hsolv : IsSolvable K A) :
    List.TFAE [IsModularLattice (NonUnitalSubalgebra K A),
      IsUpperModularLattice (NonUnitalSubalgebra K A),
      ∀ U : NonUnitalSubalgebra K A, IsQuasiIdeal K U] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ isQuasiIdeal_of_isUpperModular_aux K A hsolv
  tfae_have 3 → 1 := fun hQI ↦ isModularLattice_subalgebra_of_sup_eq fun U V ↦ hQI U V
  tfae_finish

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem chain_le_and_length_le [FiniteDimensional K A] :
    ∀ (c : List (NonUnitalSubalgebra K A)) {U V : NonUnitalSubalgebra K A},
      c.IsChain (· ⋖ ·) → c.head? = some U → c.getLast? = some V →
      U ≤ V ∧ c.length ≤ Module.finrank K ↥V - Module.finrank K ↥U + 1
  | [], _, _, _, hhead, _ => by simp at hhead
  | [X], U, V, _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hhead hlast; simp
  | X :: Y :: rest, U, V, hchain, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    have hXY : X ⋖ Y := hchain.rel_head? rfl
    obtain ⟨hYV, hlen⟩ := chain_le_and_length_le (Y :: rest) hchain.tail rfl (by simpa using hlast)
    have hdimXY := finrank_subalgebra_lt_of_lt hXY.lt; have hdimYV := finrank_subalgebra_mono hYV
    exact ⟨le_trans hXY.le hYV, by simp only [List.length_cons] at hlen ⊢; omega⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
private theorem exists_maximal_chain [FiniteDimensional K A] :
    ∀ (n : ℕ) {U V : NonUnitalSubalgebra K A},
      Module.finrank K ↥V - Module.finrank K ↥U = n → U < V →
      ∃ c : List (NonUnitalSubalgebra K A),
        c.IsChain (· ⋖ ·) ∧ c.head? = some U ∧ c.getLast? = some V := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U V hdiff hUV
    obtain ⟨W, hUW, hWV⟩ := exists_covBy_of_lt hUV
    by_cases hWU : U = W
    · subst hWU; exact ⟨[U, V], List.isChain_pair.mpr hWV, rfl, rfl⟩
    · have hlt : U < W := lt_of_le_of_ne hUW hWU
      have hdimUW := finrank_subalgebra_lt_of_lt hlt
      have hdimWV := finrank_subalgebra_lt_of_lt hWV.lt
      obtain ⟨c₀, hc₀, hhead₀, hlast₀⟩ := ih (Module.finrank K ↥W - Module.finrank K ↥U)
        (by omega) rfl hlt
      refine ⟨c₀ ++ [V], append_singleton_chain hc₀ hlast₀ hWV, ?_, by simp⟩
      cases c₀ with | nil => simp at hhead₀ | cons _ _ => simpa using hhead₀

private theorem isLowerModular_of_covBy_finrank [FiniteDimensional K A]
    (hcov_dim : ∀ {X Y : NonUnitalSubalgebra K A}, X ⋖ Y →
      Module.finrank K ↥Y = Module.finrank K ↥X + 1) :
    IsLowerModularLattice (NonUnitalSubalgebra K A) := by
  refine ⟨fun {U V} hcov ↦ ?_⟩
  have hsup_dim := hcov_dim hcov
  change Module.finrank K ↥(U ⊔ V).toSubmodule = Module.finrank K ↥U.toSubmodule + 1 at hsup_dim
  have hnot_le : ¬ (V ≤ U) := fun hVU ↦ hcov.ne (sup_eq_left.mpr hVU).symm
  have hsub_lt : U.toSubmodule < U.toSubmodule ⊔ V.toSubmodule :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hnot_le fun x hx ↦ by
      have hx' : x ∈ U.toSubmodule ⊔ V.toSubmodule := Submodule.mem_sup_right hx; rwa [← heq] at hx'
  have h1 := Submodule.finrank_lt_finrank_of_lt hsub_lt
  have h2 := Submodule.finrank_mono
    (sup_le (fun _ hx ↦ NonUnitalAlgebra.mem_sup_left hx)
      (fun _ hx ↦ NonUnitalAlgebra.mem_sup_right hx) :
        U.toSubmodule ⊔ V.toSubmodule ≤ (U ⊔ V).toSubmodule)
  have hgrass := finrank_sup_sub_add_inf U V
  change Module.finrank K ↥(U.toSubmodule ⊔ V.toSubmodule) + Module.finrank K ↥(U ⊓ V) =
    Module.finrank K ↥U.toSubmodule + Module.finrank K ↥V at hgrass
  refine ⟨lt_of_le_of_ne inf_le_right fun heq ↦ hnot_le (inf_eq_right.mp heq), fun Z hinfZ hZV ↦ ?_⟩
  have hZ1 := finrank_subalgebra_lt_of_lt hinfZ; have hZ2 := finrank_subalgebra_lt_of_lt hZV; omega

/-- **Siciliano–Towers (2022), Theorem 5.1**: for a finite-dimensional solvable non-associative
algebra `A` over a field `K`, `NonUnitalSubalgebra K A` is lower modular if and only if `A` is a
J-algebra. -/
theorem isLowerModularLattice_subalgebra_iff_isJAlgebra [FiniteDimensional K A]
    (hsolv : IsSolvable K A) :
    IsLowerModularLattice (NonUnitalSubalgebra K A) ↔ IsJAlgebra K A := by
  constructor
  · intro _
    have huniq : ∀ (m : ℕ) (U V : NonUnitalSubalgebra K A)
        (c₁ c₂ : List (NonUnitalSubalgebra K A)),
        c₁.length = m → c₁.IsChain (· ⋖ ·) → c₁.head? = some U → c₁.getLast? = some V →
        c₂.IsChain (· ⋖ ·) → c₂.head? = some U → c₂.getLast? = some V →
        c₁.length = c₂.length := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro U V c₁ c₂ hm hc₁ hh₁ hl₁ hc₂ hh₂ hl₂
        rcases c₁ with _ | ⟨x₁, _ | ⟨y₁, r₁⟩⟩
        · simp at hh₁
        · simp only [List.head?_cons, Option.some.injEq] at hh₁; cases hh₁
          simp only [List.getLast?_singleton, Option.some.injEq] at hl₁; cases hl₁
          rcases c₂ with _ | ⟨x₂, _ | ⟨y₂, r₂⟩⟩
          · simp at hh₂
          · rfl
          · exfalso; simp only [List.head?_cons, Option.some.injEq] at hh₂; cases hh₂
            exact (lt_of_lt_of_le (hc₂.rel_head? rfl).lt
              (chain_le_and_length_le K A (y₂ :: r₂) hc₂.tail rfl (by simpa using hl₂)).1).ne rfl
        · simp only [List.head?_cons, Option.some.injEq] at hh₁; cases hh₁
          have hne₁ : (U :: y₁ :: r₁) ≠ [] := List.cons_ne_nil _ _
          have hne₁' : (U :: y₁ :: r₁).dropLast ≠ [] := by simp
          let X₁ := (U :: y₁ :: r₁).dropLast.getLast hne₁'
          have hX₁V : X₁ ⋖ V :=
            Option.some.inj ((List.getLast?_eq_some_getLast hne₁).symm.trans hl₁) ▸
              hc₁.rel_getLast_dropLast hne₁'
          rcases c₂ with _ | ⟨x₂, _ | ⟨y₂, r₂⟩⟩
          · simp at hh₂
          · exfalso; simp only [List.head?_cons, Option.some.injEq] at hh₂
            simp only [List.getLast?_singleton, Option.some.injEq] at hl₂; cases hh₂; cases hl₂
            exact (lt_of_lt_of_le (hc₁.rel_head? rfl).lt
              (chain_le_and_length_le K A (y₁ :: r₁) hc₁.tail rfl (by simpa using hl₁)).1).ne rfl
          · have hne₂ : (x₂ :: y₂ :: r₂) ≠ [] := List.cons_ne_nil _ _
            have hne₂' : (x₂ :: y₂ :: r₂).dropLast ≠ [] := by simp
            let X₂ := (x₂ :: y₂ :: r₂).dropLast.getLast hne₂'
            have hX₂V : X₂ ⋖ V := Option.some.inj
              ((List.getLast?_eq_some_getLast hne₂).symm.trans hl₂) ▸ hc₂.rel_getLast_dropLast hne₂'
            have hm2 : 2 ≤ m := by simp at hm; omega
            have hdl₁_len : (U :: y₁ :: r₁).dropLast.length = m - 1 := by simp [← hm]
            have hdl₁_head : (U :: y₁ :: r₁).dropLast.head? = some U := rfl
            have hdl₁_last : (U :: y₁ :: r₁).dropLast.getLast? = some X₁ :=
              List.getLast?_eq_some_getLast hne₁'
            have hdl₂_head : (x₂ :: y₂ :: r₂).dropLast.head? = some U := by simpa using hh₂
            have hdl₂_last : (x₂ :: y₂ :: r₂).dropLast.getLast? = some X₂ :=
              List.getLast?_eq_some_getLast hne₂'
            by_cases hXeq : X₁ = X₂
            · have heq_dl := ih (m - 1) (by omega) U X₁ (U :: y₁ :: r₁).dropLast
                (x₂ :: y₂ :: r₂).dropLast hdl₁_len hc₁.dropLast hdl₁_head hdl₁_last
                hc₂.dropLast hdl₂_head (hXeq ▸ hdl₂_last)
              have hlen₂ : (x₂ :: y₂ :: r₂).length = (x₂ :: y₂ :: r₂).dropLast.length + 1 := by simp
              rw [hm, hlen₂, ← heq_dl, hdl₁_len]; omega
            · have hsupV : X₁ ⊔ X₂ = V :=
                (hX₁V.eq_or_eq le_sup_left (sup_le hX₁V.le hX₂V.le)).resolve_left fun heq ↦
                  (hX₂V.eq_or_eq ((le_sup_right : X₂ ≤ X₁ ⊔ X₂).trans (le_of_eq heq)) hX₁V.le).elim
                    hXeq hX₁V.ne
              have hinf₁ : X₁ ⊓ X₂ ⋖ X₁ := inf_covBy_of_covBy_sup_right (hsupV.symm ▸ hX₂V)
              have hinf₂ : X₁ ⊓ X₂ ⋖ X₂ := inf_covBy_of_covBy_sup_left (hsupV.symm ▸ hX₁V)
              have hU_le_inf : U ≤ X₁ ⊓ X₂ := le_inf
                (chain_le_and_length_le K A _ hc₁.dropLast hdl₁_head hdl₁_last).1
                (chain_le_and_length_le K A _ hc₂.dropLast hdl₂_head hdl₂_last).1
              obtain ⟨c₀, hc₀, hh₀, hl₀⟩ : ∃ c₀ : List (NonUnitalSubalgebra K A),
                  c₀.IsChain (· ⋖ ·) ∧ c₀.head? = some U ∧ c₀.getLast? = some (X₁ ⊓ X₂) := by
                by_cases hUinf : U = X₁ ⊓ X₂
                · exact ⟨[U], List.isChain_singleton U, rfl, hUinf ▸ rfl⟩
                · exact exists_maximal_chain K A
                    (Module.finrank K ↥(X₁ ⊓ X₂) - Module.finrank K ↥U) rfl
                    (lt_of_le_of_ne hU_le_inf hUinf)
              have hh₀' : (c₀ ++ [X₁]).head? = some U := by
                cases c₀ with | nil => simp at hh₀ | cons _ _ => simpa using hh₀
              have hh₀'' : (c₀ ++ [X₂]).head? = some U := by
                cases c₀ with | nil => simp at hh₀ | cons _ _ => simpa using hh₀
              have heq₁ := ih (m - 1) (by omega) U X₁ (U :: y₁ :: r₁).dropLast (c₀ ++ [X₁])
                hdl₁_len hc₁.dropLast hdl₁_head hdl₁_last (append_singleton_chain hc₀ hl₀ hinf₁)
                hh₀' (by simp)
              have heq₂ : (c₀ ++ [X₂]).length = (x₂ :: y₂ :: r₂).dropLast.length :=
                ih (c₀ ++ [X₂]).length (by
                  have : (c₀ ++ [X₂]).length = (c₀ ++ [X₁]).length := by simp
                  rw [this, ← heq₁, hdl₁_len]; omega)
                  U X₂ (c₀ ++ [X₂]) (x₂ :: y₂ :: r₂).dropLast rfl
                  (append_singleton_chain hc₀ hl₀ hinf₂) hh₀'' (by simp)
                  hc₂.dropLast hdl₂_head hdl₂_last
              have hlen₂ : (x₂ :: y₂ :: r₂).length = (x₂ :: y₂ :: r₂).dropLast.length + 1 := by simp
              simp only [List.length_append, List.length_singleton] at heq₁ heq₂; omega
    intro U V hUV
    exact ⟨exists_maximal_chain K A (Module.finrank K ↥V - Module.finrank K ↥U) rfl hUV,
      fun c₁ c₂ hc₁ hh₁ hl₁ hc₂ hh₂ hl₂ ↦ huniq c₁.length U V c₁ c₂ rfl hc₁ hh₁ hl₁ hc₂ hh₂ hl₂⟩
  · intro hJ
    obtain ⟨c_flag, hc_flag, hh_flag, hl_flag, hlen_flag⟩ :=
      exists_complete_flag_of_isSolvable hsolv
    refine isLowerModular_of_covBy_finrank K A fun {X Y} hXY ↦ ?_
    obtain ⟨c₁, hc₁, hh₁, hl₁⟩ : ∃ c₁ : List (NonUnitalSubalgebra K A),
        c₁.IsChain (· ⋖ ·) ∧ c₁.head? = some ⊥ ∧ c₁.getLast? = some X := by
      by_cases hbotX : (⊥ : NonUnitalSubalgebra K A) = X
      · subst hbotX; exact ⟨[⊥], List.isChain_singleton ⊥, rfl, rfl⟩
      · exact (hJ ⊥ X (lt_of_le_of_ne bot_le hbotX)).1
    obtain ⟨c₂, hc₂, hh₂, hl₂⟩ : ∃ c₂ : List (NonUnitalSubalgebra K A),
        c₂.IsChain (· ⋖ ·) ∧ c₂.head? = some Y ∧ c₂.getLast? = some ⊤ := by
      by_cases hYtop : Y = ⊤
      · subst hYtop; exact ⟨[⊤], List.isChain_singleton ⊤, rfl, rfl⟩
      · exact (hJ Y ⊤ (lt_of_le_of_ne le_top hYtop)).1
    let c := c₁ ++ c₂
    have hc : c.IsChain (· ⋖ ·) := hc₁.append hc₂ fun x hx y hy ↦ by
      rw [hl₁, Option.mem_def, Option.some.injEq] at hx
      rw [hh₂, Option.mem_def, Option.some.injEq] at hy; subst hx hy; exact hXY
    have hhc : c.head? = some ⊥ := by
      cases c₁ with | nil => simp at hh₁ | cons _ _ => simpa [c] using hh₁
    have hlc : c.getLast? = some ⊤ := by
      cases c₂ with | nil => simp at hl₂ | cons _ _ => simpa [c] using hl₂
    have htot_eq : c.length = Module.finrank K A + 1 := by
      by_cases hbot_top : (⊥ : NonUnitalSubalgebra K A) = ⊤
      · exfalso; exact hXY.ne ((le_bot_iff.mp (hbot_top ▸ le_top)).trans
          (le_bot_iff.mp (hbot_top ▸ le_top)).symm)
      · exact ((hJ ⊥ ⊤ (lt_of_le_of_ne bot_le hbot_top)).2 c c_flag hc hhc hlc
          hc_flag hh_flag hl_flag).trans hlen_flag
    obtain ⟨_, hlen₁⟩ := chain_le_and_length_le K A c₁ hc₁ hh₁ hl₁
    obtain ⟨_, hlen₂⟩ := chain_le_and_length_le K A c₂ hc₂ hh₂ hl₂
    have hdimXY := finrank_subalgebra_lt_of_lt hXY.lt
    have hdimY := finrank_subalgebra_mono (le_top : Y ≤ ⊤)
    rw [finrank_subalgebra_bot, Nat.sub_zero] at hlen₁
    rw [finrank_subalgebra_top] at hlen₂ hdimY
    simp only [c, List.length_append] at htot_eq; omega

/-- **Barnes (1967)**: every finite-dimensional supersolvable non-associative algebra over a field
has a lower modular subalgebra lattice. -/
theorem IsSupersolvable.isLowerModularLattice_subalgebra [FiniteDimensional K A]
    (hsuper : IsSupersolvable K A) :
    IsLowerModularLattice (NonUnitalSubalgebra K A) := by
  refine isLowerModular_of_covBy_finrank K A fun {X Y} hXY ↦ ?_
  have : FiniteDimensional K ↥Y := inferInstanceAs (FiniteDimensional K ↥Y.toSubmodule)
  obtain ⟨n, I, h0, htop, hstep, hideal⟩ := isSupersolvable_of_subalgebra hsuper Y
  have hdim := finrank_covBy_top_of_isSupersolvable n I h0 htop hstep hideal
    (covBy_Iic_symm_top_iff hXY.le |>.mpr hXY)
  rwa [subalgebraOrderIsoIic_symm_apply, finrank_comap_subtype hXY.le] at hdim

end

/-! ### 3. Solvability index -/

section
variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- A non-associative `R`-algebra `A` is *solvable of index `n`* (`1 ≤ n`) if `A^{(n - 1)} = ⊥` and
(when `2 ≤ n`) `A^{(n - 2)} ≠ ⊥` (matching `A^{(n)} = 0` under 1-based derived series indexing). -/
@[expose] def IsSolvableOfIndex (n : ℕ) : Prop :=
  1 ≤ n ∧ derivedSeries R A (n - 1) = ⊥ ∧ (2 ≤ n → derivedSeries R A (n - 2) ≠ ⊥)

theorem isSolvableOfIndex_def (n : ℕ) : IsSolvableOfIndex R A n =
    (1 ≤ n ∧ derivedSeries R A (n - 1) = ⊥ ∧ (2 ≤ n → derivedSeries R A (n - 2) ≠ ⊥)) := rfl

@[simp, grind =] theorem isSolvableOfIndex_iff (n : ℕ) : IsSolvableOfIndex R A n ↔
    1 ≤ n ∧ derivedSeries R A (n - 1) = ⊥ ∧ (2 ≤ n → derivedSeries R A (n - 2) ≠ ⊥) := Iff.rfl

variable {R A} in
theorem IsSolvableOfIndex.isSolvable {n : ℕ} (h : IsSolvableOfIndex R A n) : IsSolvable R A :=
  ⟨n - 1, h.2.1⟩

private theorem derivedSeries_antitone {m k : ℕ} (hmk : m ≤ k) :
    derivedSeries R A k ≤ derivedSeries R A m := by
  have hstep : ∀ d : ℕ, derivedSeries R A (d + 1) ≤ derivedSeries R A d := fun d ↦ by
    induction d with | zero => simp [derivedSeries_succ, derivedSeries_zero] | succ d ih =>
      rw [derivedSeries_succ (R := R) (A := A) (d + 1), derivedSeries_succ (R := R) (A := A) d]
      exact mulSubmodule_mono ih ih
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction r with | zero => exact le_rfl | succ r ihr => exact le_trans (hstep _) (ihr (by omega))

variable {R A} in
/-- The solvability index of a solvable non-associative algebra is unique. -/
theorem IsSolvableOfIndex.unique {m n : ℕ} (hm : IsSolvableOfIndex R A m)
    (hn : IsSolvableOfIndex R A n) : m = n := by
  have hm1 := hm.1; have hn1 := hn.1; by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hn.2.2 (by omega)
      (le_bot_iff.mp (hm.2.1 ▸ derivedSeries_antitone R A (by omega : m - 1 ≤ n - 2)))
  · exact hm.2.2 (by omega)
      (le_bot_iff.mp (hn.2.1 ▸ derivedSeries_antitone R A (by omega : n - 1 ≤ m - 2)))

end
end NonAssocAlgebra

/-! ### 4. Annihilator, basic ideals, and quotients of evolution algebras -/

namespace EvolutionAlgebra

section
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A submodule `I` of an evolution algebra `A` with natural basis `b` is a *basic ideal* if it is
a two-sided ideal submodule spanned by a subset of `b`. -/
@[expose] def IsBasicIdeal (b : Module.Basis ι K A) (I : Submodule K A) : Prop :=
  NonAssocAlgebra.IsTwoSidedIdealSubmodule K I ∧ ∃ S : Set ι, I = Submodule.span K (b '' S)

theorem isBasicIdeal_def (b : Module.Basis ι K A) (I : Submodule K A) : IsBasicIdeal b I =
    (NonAssocAlgebra.IsTwoSidedIdealSubmodule K I ∧ ∃ S : Set ι, I = Submodule.span K (b '' S)) :=
  rfl

@[simp, grind =] theorem isBasicIdeal_iff (b : Module.Basis ι K A) (I : Submodule K A) :
    IsBasicIdeal b I ↔
      NonAssocAlgebra.IsTwoSidedIdealSubmodule K I ∧ ∃ S : Set ι, I = Submodule.span K (b '' S) :=
  Iff.rfl

end

section
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- **Cabrera Casado (2016), Proposition 1.5.3**: in an evolution algebra `A` over a field `K` with
natural basis `b`, the two-sided annihilator of `A` equals `span_K {b_i | b_i² = 0}`. -/
theorem annihilator_eq_span_basis_mul_self_eq_zero (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) :
    NonAssocAlgebra.annihilator K A = Submodule.span K {x : A | ∃ i, x = b i ∧ b i * b i = 0} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [← sum_support_smul_basis b x]
    refine Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl, ?_⟩)
    have hmul0 : x * b i = 0 := (NonAssocAlgebra.mem_annihilator_iff.mp hx (b i)).1
    rw [hb.mul_basis_eq_smul_mul_self x i, smul_eq_zero] at hmul0
    exact hmul0.resolve_left (mem_support_iff.mp hi)
  · rintro _ ⟨i, rfl, hsq⟩
    change b i ∈ NonAssocAlgebra.annihilator K A; rw [NonAssocAlgebra.mem_annihilator_iff]; intro y
    have h1 : b i * y = 0 := by rw [hb.comm, hb.mul_basis_eq_smul_mul_self y i, hsq, smul_zero]
    exact ⟨h1, by rw [hb.comm, h1]⟩

/-- If `b` is a natural basis and `span_K (b '' S)` contains `b i * b i` for every `i ∈ S`, then
`span_K (b '' S)` is a two-sided ideal submodule of `A`. -/
theorem isTwoSidedIdealSubmodule_span_image_of_closed (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) {S : Set ι} (hclosed : ∀ i ∈ S, b i * b i ∈ Submodule.span K (b '' S)) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule K (Submodule.span K (b '' S)) := by
  rw [hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule,
    NonAssocAlgebra.isRightIdealSubmodule_iff]
  intro x hx a; rw [hb.mul_eq_sum_support]
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
  exact hclosed i ((mem_span_image_iff_support_subset b S x).mp hx (Finset.mem_coe.mpr hi))

/-- Any multiplicatively closed coordinate span `span_K (b '' S)` in an evolution algebra over a
field is a basic ideal. -/
theorem isBasicIdeal_span_image_of_closed (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    {S : Set ι} (hclosed : ∀ i ∈ S, b i * b i ∈ Submodule.span K (b '' S)) :
    IsBasicIdeal b (Submodule.span K (b '' S)) :=
  ⟨isTwoSidedIdealSubmodule_span_image_of_closed b hb hclosed, ⟨S, rfl⟩⟩

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- **Cabrera Casado (2016), Lemma 1.4.11**: the quotient of an evolution algebra over a field by
any two-sided ideal submodule is an evolution algebra. -/
theorem isEvolutionAlgebra_idealQuotient (hEvo : IsEvolutionAlgebra K A)
    {I : Submodule K A} (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I) :
    IsEvolutionAlgebra K (NonAssocAlgebra.IdealQuotient hI) := by
  obtain ⟨s, b, hb⟩ := hEvo; let π := NonAssocAlgebra.idealQuotientMk hI
  let v : s → NonAssocAlgebra.IdealQuotient hI := fun i ↦ π (b i)
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro q _; obtain ⟨x, rfl⟩ := NonAssocAlgebra.idealQuotientMk_surjective hI q
    rw [← sum_support_smul_basis b x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, htsub, htop_t, hli_t⟩ := exists_linearIndependent K (Set.range v)
  have hspan_t :
      ⊤ ≤ Submodule.span K (Set.range (fun x : t ↦ (x : NonAssocAlgebra.IdealQuotient hI))) := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq]; exact hspan.trans (le_of_eq htop_t.symm)
  let c : Module.Basis t K (NonAssocAlgebra.IdealQuotient hI) := Module.Basis.mk hli_t hspan_t
  refine IsEvolutionAlgebra.of_basis c fun u w huw ↦ ?_
  rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
  obtain ⟨i, hi⟩ := htsub u.property; obtain ⟨j, hj⟩ := htsub w.property; rw [← hi, ← hj]
  have hij : i ≠ j := fun heq ↦ huw (Subtype.ext (hi.symm.trans ((congrArg v heq).trans hj)))
  change π (b i) * π (b j) = 0; rw [← map_mul π, hb i j hij, map_zero]

/-- The induced natural basis `(π (b i))_{i ∉ S}` of `A ⧸ span_K (b '' S)` for a basic ideal
`I = span_K (b '' S)`. -/
@[expose] noncomputable def quotientNaturalBasis (b : Module.Basis ι K A) {S : Set ι}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (Submodule.span K (b '' S))) :
    Module.Basis {i : ι // i ∉ S} K (NonAssocAlgebra.IdealQuotient hI) := by
  classical
  let π := NonAssocAlgebra.idealQuotientMk hI
  exact Module.Basis.mk (v := fun j : {i : ι // i ∉ S} ↦ π (b j.val))
    (by
      rw [linearIndependent_iff]; intro l hl; ext j
      have hmap0 : π (∑ u ∈ l.support, l u • b u.val) = 0 := by
        rw [map_sum]; simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
      have hsupp := (mem_span_image_iff_support_subset b S _).mp
        ((NonAssocAlgebra.idealQuotientMk_eq_zero_iff hI _).mp hmap0)
      by_contra hlj
      have hcoord : b.coord j.val (∑ u ∈ l.support, l u • b u.val) = l j := by
        rw [map_sum]; by_cases hj_supp : j ∈ l.support
        · rw [Finset.sum_eq_single j]
          · simp [b.coord_apply, b.repr_self]
          · intro u _ huj
            simp [b.coord_apply, b.repr_self, show u.val ≠ j.val from fun h ↦ huj (Subtype.ext h)]
          · intro hni; exact (hni hj_supp).elim
        · rw [Finsupp.notMem_support_iff.mp hj_supp]
          exact Finset.sum_eq_zero fun u hu ↦ by
            simp [b.coord_apply, b.repr_self,
              show u.val ≠ j.val from fun h ↦ hj_supp (Subtype.ext h ▸ hu)]
      exact j.property (hsupp (Finset.mem_coe.mpr
        (mem_support_iff.mpr (by rw [← b.coord_apply, hcoord]; exact hlj)))))
    (by
      intro q _; obtain ⟨x, rfl⟩ := NonAssocAlgebra.idealQuotientMk_surjective hI q
      rw [← sum_support_smul_basis b x, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]; refine Submodule.smul_mem _ _ ?_
      by_cases hiS : i ∈ S
      · rw [(NonAssocAlgebra.idealQuotientMk_eq_zero_iff hI (b i)).mpr
          (Submodule.subset_span ⟨i, hiS, rfl⟩)]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, hiS⟩, rfl⟩)

omit [IsScalarTower K A A] [SMulCommClass K A A] in
@[simp, grind =] theorem quotientNaturalBasis_apply (b : Module.Basis ι K A) {S : Set ι}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (Submodule.span K (b '' S)))
    (j : {i : ι // i ∉ S}) :
    quotientNaturalBasis b hI j = NonAssocAlgebra.idealQuotientMk hI (b j.val) := by
  rw [quotientNaturalBasis, Module.Basis.mk_apply]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- `quotientNaturalBasis b hI` is a natural basis of `IdealQuotient hI`. -/
theorem isNaturalBasis_quotientNaturalBasis (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    {S : Set ι} (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (Submodule.span K (b '' S))) :
    IsNaturalBasis (quotientNaturalBasis b hI) := by
  intro j₁ j₂ hne
  rw [quotientNaturalBasis_apply, quotientNaturalBasis_apply, ← map_mul,
    hb j₁.val j₂.val (fun h ↦ hne (Subtype.ext h)), map_zero]

omit [IsScalarTower K A A] [SMulCommClass K A A] in
/-- **Remark 2.1 (basic ideal correspondence in quotients)**: for a basic ideal
`I = span_K (b '' S)` and a subalgebra `U ≥ I`, the image of `U` in `A ⧸ I` is a basic ideal
with respect to `quotientNaturalBasis b hI` iff `U` is a basic ideal of `A` with respect to `b`. -/
theorem isBasicIdeal_quotient_iff (b : Module.Basis ι K A) {S : Set ι}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (Submodule.span K (b '' S)))
    {U : NonUnitalSubalgebra K A} (hIU : NonAssocAlgebra.idealSubalgebra hI ≤ U) :
    IsBasicIdeal (quotientNaturalBasis b hI)
        (U.toSubmodule.map
          (NonAssocAlgebra.idealQuotientMk hI : A →ₗ[K] NonAssocAlgebra.IdealQuotient hI)) ↔
      IsBasicIdeal b U.toSubmodule := by
  let π := NonAssocAlgebra.idealQuotientMk hI
  let f : A →ₗ[K] NonAssocAlgebra.IdealQuotient hI := π
  have hideal_iff : NonAssocAlgebra.IsTwoSidedIdealSubmodule K (U.toSubmodule.map f) ↔
      NonAssocAlgebra.IsTwoSidedIdealSubmodule K U.toSubmodule := by
    refine ⟨fun hU_map ↦ ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩,
      fun hU ↦ ⟨fun q₁ q₂ hq₂ ↦ ?_, fun q₁ hq₁ q₂ ↦ ?_⟩⟩
    · rcases Submodule.mem_map.mp
        (map_mul π a x ▸ hU_map.1 (π a) (π x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
        with ⟨y, hy, hyx⟩
      rw [show a * x = (a * x - y) + y from (sub_add_cancel (a * x) y).symm]
      exact U.add_mem (hIU ((NonAssocAlgebra.idealQuotientMk_eq_iff hI (a * x) y).mp hyx.symm)) hy
    · rcases Submodule.mem_map.mp
        (map_mul π x a ▸ hU_map.2 (π x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩) (π a))
        with ⟨y, hy, hyx⟩
      rw [show x * a = (x * a - y) + y from (sub_add_cancel (x * a) y).symm]
      exact U.add_mem (hIU ((NonAssocAlgebra.idealQuotientMk_eq_iff hI (x * a) y).mp hyx.symm)) hy
    · obtain ⟨a, rfl⟩ := NonAssocAlgebra.idealQuotientMk_surjective hI q₁
      rcases Submodule.mem_map.mp hq₂ with ⟨x, hx, rfl⟩
      exact Submodule.mem_map.mpr ⟨a * x, hU.1 a x hx, map_mul π a x⟩
    · obtain ⟨a, rfl⟩ := NonAssocAlgebra.idealQuotientMk_surjective hI q₂
      rcases Submodule.mem_map.mp hq₁ with ⟨x, hx, rfl⟩
      exact Submodule.mem_map.mpr ⟨x * a, hU.2 x hx a, map_mul π x a⟩
  rw [isBasicIdeal_iff, isBasicIdeal_iff, hideal_iff]; refine and_congr_right fun _ ↦ ?_
  have hspan_map : ∀ T : Set {i : ι // i ∉ S},
      (Submodule.span K (b '' (S ∪ Subtype.val '' T))).map f =
        Submodule.span K (quotientNaturalBasis b hI '' T) := by
    intro T; rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨i, hiS | ⟨j, hjT, rfl⟩, rfl⟩, rfl⟩
      · rw [show f (b i) = 0 from (NonAssocAlgebra.idealQuotientMk_eq_zero_iff hI (b i)).mpr
          (Submodule.subset_span ⟨i, hiS, rfl⟩)]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨j, hjT, quotientNaturalBasis_apply b hI j⟩
    · rintro _ ⟨j, hjT, rfl⟩
      exact Submodule.subset_span ⟨b j.val, ⟨j.val, Or.inr ⟨j, hjT, rfl⟩, rfl⟩,
        (quotientNaturalBasis_apply b hI j).symm⟩
  have hker_le : ∀ P Q : Submodule K A,
      Submodule.span K (b '' S) ≤ Q → P.map f = Q.map f → P ≤ Q := by
    intro P Q hSQ hmap x hx
    rcases Submodule.mem_map.mp (hmap ▸ Submodule.mem_map.mpr ⟨x, hx, rfl⟩) with ⟨y, hy, hyx⟩
    simpa using Q.add_mem (hSQ ((NonAssocAlgebra.idealQuotientMk_eq_iff hI x y).mp hyx.symm)) hy
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨S ∪ Subtype.val '' T, le_antisymm
      (hker_le _ _ (Submodule.span_mono (Set.image_mono Set.subset_union_left))
        (hT.trans (hspan_map T).symm))
      (hker_le _ _ hIU (hT.trans (hspan_map T).symm).symm)⟩, fun ⟨R, hR⟩ ↦ ?_⟩
  let T : Set {i : ι // i ∉ S} := {j | j.val ∈ R}
  have hSR : S ⊆ R := fun i hiS ↦ by
    have hsupp := (mem_span_image_iff_support_subset b R (b i)).mp
      (hR ▸ hIU (Submodule.subset_span ⟨i, hiS, rfl⟩))
    rw [support_basis] at hsupp; exact hsupp (by simp)
  have hReq : R = S ∪ Subtype.val '' T := by
    ext i; simp only [Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right, Set.mem_ofPred_eq, T]
    by_cases hiS : i ∈ S
    · exact ⟨fun _ ↦ Or.inl hiS, fun _ ↦ hSR hiS⟩
    · exact ⟨fun hiR ↦ Or.inr ⟨hiS, hiR⟩, fun h ↦ h.elim (fun h1 ↦ (hiS h1).elim) (fun h2 ↦ h2.2)⟩
  exact ⟨T, by rw [hR, hReq, hspan_map T]⟩

end
end EvolutionAlgebra
end
