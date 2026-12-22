module

public import PaperLib.Algebra.NonAssociative.Ideal
public import Mathlib.Order.Atoms

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Frattini Theory and Dually Atomistic Non-Associative Algebras

General Frattini theory and dually atomistic subalgebra lattices for non-unital
non-associative algebras over commutative rings and fields (`NonAssocAlgebra`).

## Main declarations

- **Maximal subalgebras, Frattini subalgebra, Frattini ideal, and dually atomistic algebras**:
  `NonAssocAlgebra.IsMaximalSubalgebra`, `NonAssocAlgebra.exists_isMaximalSubalgebra_of_lt_top`,
  `NonAssocAlgebra.isCoatomic_nonUnitalSubalgebra`, `NonAssocAlgebra.frattiniSubalgebra`,
  `NonAssocAlgebra.frattiniSubalgebra_nongenerating`,
  `NonAssocAlgebra.mem_frattiniSubalgebra_iff_nongenerator`,
  `NonAssocAlgebra.frattiniIdeal`, `NonAssocAlgebra.IsPhiFree`,
  `NonAssocAlgebra.IsDuallyAtomistic`, `NonAssocAlgebra.isDuallyAtomistic_iff_isCoatomistic`,
  `NonAssocAlgebra.IsDuallyAtomistic.quotient`,
  `NonAssocAlgebra.IsDuallyAtomistic.frattiniSubalgebra_eq_bot`,
  `NonAssocAlgebra.IsDuallyAtomistic.isPhiFree`.
- **Classical non-associative Frattini theorems**:
  `NonAssocAlgebra.squareIdeal`,
  `NonAssocAlgebra.frattiniSubalgebra_le_squareSubmodule` (Marshall),
  `NonAssocAlgebra.squareSubmodule_le_frattiniSubalgebra_of_isNilpotent`,
  `NonAssocAlgebra.frattiniSubalgebra_eq_squareSubmodule_of_isNilpotent`, and
  `NonAssocAlgebra.frattiniIdeal_eq_squareIdeal_of_isNilpotent` (Towers),
  `NonAssocAlgebra.ideal_le_frattiniSubalgebra_of_le_subalgebra` and
  `NonAssocAlgebra.ideal_le_frattiniIdeal_of_le_subalgebra` (Towers Lemma 4.1),
  `NonAssocAlgebra.exists_compl_subalgebra_of_inf_frattiniIdeal_eq_bot` (Towers Lemma 7.2).
- **Products and orthogonal direct sums**:
  `NonAssocAlgebra.IsMaximalSubalgebra.prod_top`,
  `NonAssocAlgebra.IsMaximalSubalgebra.top_prod`,
  `NonAssocAlgebra.frattiniSubalgebra_prod_le`,
  `NonAssocAlgebra.IsPhiFree.prod`, `NonAssocAlgebra.IsPhiFree.orthogonalSum`.

## References

* Manuel Ladra, Andrés Pérez-Rodríguez, *A Frattini theory for evolution algebras*,
  arXiv:2507.01935 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped NonUnitalAlgEquiv

namespace NonAssocAlgebra

/-! ### 1. Maximal subalgebras, Frattini subalgebra, and Frattini ideal -/

section MaximalSubalgebras

variable {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- A non-unital `R`-subalgebra `M` of `A` is maximal if it is a coatom in
`NonUnitalSubalgebra R A`. -/
@[expose] def IsMaximalSubalgebra (M : NonUnitalSubalgebra R A) : Prop := IsCoatom M

/-- Unfolding characterization of `IsMaximalSubalgebra`. -/
theorem isMaximalSubalgebra_def (M : NonUnitalSubalgebra R A) :
    IsMaximalSubalgebra M = IsCoatom M := rfl

@[simp, grind =] theorem isMaximalSubalgebra_iff (M : NonUnitalSubalgebra R A) :
    IsMaximalSubalgebra M ↔ M ≠ ⊤ ∧ ∀ S : NonUnitalSubalgebra R A, M < S → S = ⊤ := .rfl

/-- Every maximal subalgebra is strictly proper (`M ≠ ⊤`). -/
theorem IsMaximalSubalgebra.ne_top {M : NonUnitalSubalgebra R A} (hM : IsMaximalSubalgebra M) :
    M ≠ ⊤ := hM.1

/-- Every maximal subalgebra satisfies `M < ⊤`. -/
theorem IsMaximalSubalgebra.lt_top {M : NonUnitalSubalgebra R A} (hM : IsMaximalSubalgebra M) :
    M < ⊤ := lt_top_iff_ne_top.mpr hM.1

/-- Transport of maximal subalgebras along a non-unital algebra equivalence. -/
theorem isMaximalSubalgebra_map_iff [NonUnitalNonAssocSemiring B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] (e : A ≃ₙₐ[R] B)
    (M : NonUnitalSubalgebra R A) :
    IsMaximalSubalgebra (M.map e.toNonUnitalAlgHom) ↔ IsMaximalSubalgebra M := by
  have hbot : M.map e.toNonUnitalAlgHom = ⊤ ↔ M = ⊤ := by
    constructor
    · intro h
      refine NonUnitalAlgebra.eq_top_iff.mpr fun a ↦ ?_
      have ha : e a ∈ M.map e.toNonUnitalAlgHom := by rw [h]; exact NonUnitalAlgebra.mem_top
      obtain ⟨x, hx, hxe⟩ := NonUnitalSubalgebra.mem_map.mp ha
      exact e.injective hxe ▸ hx
    · intro h
      refine NonUnitalAlgebra.eq_top_iff.mpr fun b ↦ ?_
      obtain ⟨a, rfl⟩ := e.surjective b
      exact NonUnitalSubalgebra.mem_map.mpr ⟨a, h ▸ NonUnitalAlgebra.mem_top, rfl⟩
  constructor
  · rintro ⟨hne, hmax⟩
    refine ⟨fun h ↦ hne (hbot.mpr h), fun S hMS ↦ ?_⟩
    have hlt : M.map e.toNonUnitalAlgHom < S.map e.toNonUnitalAlgHom := by
      refine lt_of_le_of_ne (NonUnitalSubalgebra.map_mono hMS.le) fun heq ↦ hMS.ne ?_
      exact NonUnitalSubalgebra.map_injective e.injective heq
    have htop := hmax _ hlt
    refine NonUnitalAlgebra.eq_top_iff.mpr fun a ↦ ?_
    have ha : e a ∈ S.map e.toNonUnitalAlgHom := by rw [htop]; exact NonUnitalAlgebra.mem_top
    obtain ⟨x, hx, hxe⟩ := NonUnitalSubalgebra.mem_map.mp ha
    exact e.injective hxe ▸ hx
  · rintro ⟨hne, hmax⟩
    refine ⟨fun h ↦ hne (hbot.mp h), fun T hMT ↦ ?_⟩
    · have hlt : M < T.comap e.toNonUnitalAlgHom := by
        refine lt_of_le_of_ne (NonUnitalSubalgebra.map_le.mp hMT.le) fun heq ↦ hMT.ne ?_
        refine SetLike.ext fun y ↦ ?_; obtain ⟨x, rfl⟩ := e.surjective y
        refine ⟨fun hy ↦ hMT.le hy, fun hy ↦ ?_⟩
        rw [NonUnitalSubalgebra.mem_map]
        have hx : x ∈ T.comap e.toNonUnitalAlgHom := (NonUnitalSubalgebra.mem_comap ..).mpr hy
        exact ⟨x, heq ▸ hx, rfl⟩
      have htop := hmax _ hlt
      refine NonUnitalAlgebra.eq_top_iff.mpr fun y ↦ ?_
      obtain ⟨x, rfl⟩ := e.surjective y
      have hx : x ∈ T.comap e.toNonUnitalAlgHom := by rw [htop]; exact NonUnitalAlgebra.mem_top
      exact (NonUnitalSubalgebra.mem_comap ..).mp hx

end MaximalSubalgebras

section FrattiniDefs

variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The Frattini subalgebra `F(A)` of `A`: the intersection of all maximal non-unital
`R`-subalgebras of `A` (equal to `⊤` when `A` has no maximal subalgebras). -/
@[expose] def frattiniSubalgebra : NonUnitalSubalgebra R A := sInf {M | IsMaximalSubalgebra M}

/-- Unfolding characterization of `frattiniSubalgebra`. -/
theorem frattiniSubalgebra_def :
    frattiniSubalgebra R A = sInf {M : NonUnitalSubalgebra R A | IsMaximalSubalgebra M} := rfl

variable {R A} in
/-- `frattiniSubalgebra R A` is contained in every maximal subalgebra `M`. -/
theorem frattiniSubalgebra_le_of_isMaximal {M : NonUnitalSubalgebra R A}
    (hM : IsMaximalSubalgebra M) : frattiniSubalgebra R A ≤ M := sInf_le hM

variable {R A} in
@[simp, grind =] theorem le_frattiniSubalgebra_iff {S : NonUnitalSubalgebra R A} :
    S ≤ frattiniSubalgebra R A ↔ ∀ M : NonUnitalSubalgebra R A, IsMaximalSubalgebra M → S ≤ M :=
  le_sInf_iff

variable {R A} in
@[simp, grind =] theorem mem_frattiniSubalgebra_iff {x : A} :
    x ∈ frattiniSubalgebra R A ↔ ∀ M : NonUnitalSubalgebra R A, IsMaximalSubalgebra M → x ∈ M := by
  rw [frattiniSubalgebra_def, NonUnitalAlgebra.mem_sInf]; rfl

/-- The Frattini ideal `φ(A)` of `A`: the largest two-sided `R`-algebra ideal contained in
`frattiniSubalgebra R A`. -/
@[expose] def frattiniIdeal : Ideal R A :=
  sSup {I : Ideal R A | I.toNonUnitalSubalgebra ≤ frattiniSubalgebra R A}

/-- Unfolding characterization of `frattiniIdeal`. -/
theorem frattiniIdeal_def :
    frattiniIdeal R A =
      sSup {I : Ideal R A | I.toNonUnitalSubalgebra ≤ frattiniSubalgebra R A} := rfl

/-- The underlying non-unital subalgebra of `frattiniIdeal R A` is contained in
`frattiniSubalgebra R A`. -/
theorem frattiniIdeal_toNonUnitalSubalgebra_le :
    (frattiniIdeal R A).toNonUnitalSubalgebra ≤ frattiniSubalgebra R A := by
  have hsub : (frattiniIdeal R A).toSubmodule ≤ (frattiniSubalgebra R A).toSubmodule := by
    rw [frattiniIdeal_def, Ideal.toSubmodule_sSup]
    exact iSup₂_le fun I hI _ h ↦ hI h
  exact fun _ hx ↦ hsub hx


variable {R A} in
@[simp, grind =] theorem le_frattiniIdeal_iff {I : Ideal R A} :
    I ≤ frattiniIdeal R A ↔ I.toNonUnitalSubalgebra ≤ frattiniSubalgebra R A :=
  ⟨fun h _ hx ↦ frattiniIdeal_toNonUnitalSubalgebra_le R A (h hx), fun h ↦ le_sSup h⟩

variable {R A} in
@[simp, grind =] theorem mem_frattiniIdeal_iff {x : A} :
    x ∈ frattiniIdeal R A ↔
      ∃ I : Ideal R A, I.toNonUnitalSubalgebra ≤ frattiniSubalgebra R A ∧ x ∈ I := by
  refine ⟨fun hx ↦ ⟨frattiniIdeal R A, frattiniIdeal_toNonUnitalSubalgebra_le R A, hx⟩, ?_⟩
  rintro ⟨I, hI, hx⟩
  exact (le_frattiniIdeal_iff.mpr hI) hx

/-- `A` is `φ`-free if its Frattini ideal vanishes (`frattiniIdeal R A = ⊥`). -/
@[expose] def IsPhiFree : Prop := frattiniIdeal R A = ⊥

/-- Unfolding characterization of `IsPhiFree`. -/
theorem isPhiFree_def : IsPhiFree R A = (frattiniIdeal R A = ⊥) := rfl

@[simp, grind =] theorem isPhiFree_iff : IsPhiFree R A ↔ frattiniIdeal R A = ⊥ := .rfl

/-- `A` is dually atomistic if every proper non-unital `R`-subalgebra of `A` is an intersection
of maximal subalgebras of `A`. -/
@[expose] def IsDuallyAtomistic : Prop :=
  ∀ U : NonUnitalSubalgebra R A, U ≠ ⊤ →
    ∃ S : Set (NonUnitalSubalgebra R A), (∀ M ∈ S, IsMaximalSubalgebra M) ∧ U = sInf S

/-- Unfolding characterization of `IsDuallyAtomistic`. -/
theorem isDuallyAtomistic_def :
    IsDuallyAtomistic R A =
      (∀ U : NonUnitalSubalgebra R A, U ≠ ⊤ →
        ∃ S : Set (NonUnitalSubalgebra R A), (∀ M ∈ S, IsMaximalSubalgebra M) ∧ U = sInf S) := rfl

@[simp, grind =] theorem isDuallyAtomistic_iff :
    IsDuallyAtomistic R A ↔
      ∀ U : NonUnitalSubalgebra R A, U ≠ ⊤ →
        sInf {M : NonUnitalSubalgebra R A | IsMaximalSubalgebra M ∧ U ≤ M} = U := by
  refine ⟨fun h U hU ↦ ?_,
    fun h U hU ↦ ⟨{M : NonUnitalSubalgebra R A | IsMaximalSubalgebra M ∧ U ≤ M},
      fun _ hM ↦ hM.1, (h U hU).symm⟩⟩
  obtain ⟨S, hS, rfl⟩ := h U hU
  exact le_antisymm (sInf_le_sInf fun M hM ↦ ⟨hS M hM, sInf_le hM⟩) (le_sInf fun _ hM ↦ hM.2)

/-- `IsDuallyAtomistic R A` is equivalent to Mathlib's `IsCoatomistic (NonUnitalSubalgebra R A)`.
-/
theorem isDuallyAtomistic_iff_isCoatomistic :
    IsDuallyAtomistic R A ↔ IsCoatomistic (NonUnitalSubalgebra R A) := by
  rw [CompleteLattice.isCoatomistic_iff]
  refine ⟨fun h U ↦ ?_, fun h U _ ↦ ?_⟩
  · by_cases hU : U = ⊤
    · exact ⟨∅, hU ▸ sInf_empty.symm, fun _ hM ↦ hM.elim⟩
    · obtain ⟨S, hS, rfl⟩ := h U hU
      exact ⟨S, rfl, hS⟩
  · obtain ⟨S, hEq, hS⟩ := h U
    exact ⟨S, hS, hEq⟩

variable {R A} in
/-- Every dually atomistic algebra with at least one proper subalgebra has trivial Frattini
subalgebra (`⊥`). -/
theorem IsDuallyAtomistic.frattiniSubalgebra_eq_bot (h : IsDuallyAtomistic R A)
    (hnt : Nontrivial A) : frattiniSubalgebra R A = ⊥ := by
  have hbot : (⊥ : NonUnitalSubalgebra R A) ≠ ⊤ := by
    intro heq
    obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
    have hx : x = 0 := NonUnitalAlgebra.mem_bot.mp (heq ▸ NonUnitalAlgebra.mem_top)
    have hy : y = 0 := NonUnitalAlgebra.mem_bot.mp (heq ▸ NonUnitalAlgebra.mem_top)
    exact hxy (hx.trans hy.symm)
  obtain ⟨S, hS, hEq⟩ := h ⊥ hbot
  refine le_bot_iff.mp (hEq ▸ le_sInf fun M hM ↦ frattiniSubalgebra_le_of_isMaximal (hS M hM))

variable {R A} in
/-- Every nontrivial dually atomistic algebra is `φ`-free. -/
theorem IsDuallyAtomistic.isPhiFree [Nontrivial A] (h : IsDuallyAtomistic R A) :
    IsPhiFree R A := by
  rw [isPhiFree_iff, ← le_bot_iff]
  intro x hx
  have hxF : x ∈ frattiniSubalgebra R A := frattiniIdeal_toNonUnitalSubalgebra_le R A hx
  rw [h.frattiniSubalgebra_eq_bot ‹Nontrivial A›] at hxF
  exact (Ideal.mem_bot).mpr (NonUnitalAlgebra.mem_bot.mp hxF)

end FrattiniDefs

section FrattiniTransport

variable {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A]
  [NonUnitalNonAssocSemiring B] [Module R A] [Module R B] [IsScalarTower R A A]
  [SMulCommClass R A A] [IsScalarTower R B B] [SMulCommClass R B B]

/-- Maximal subalgebra invariance gives isomorphism transport of `frattiniSubalgebra`. -/
theorem frattiniSubalgebra_map (e : A ≃ₙₐ[R] B) :
    (frattiniSubalgebra R A).map e.toNonUnitalAlgHom = frattiniSubalgebra R B := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [NonUnitalSubalgebra.mem_map, mem_frattiniSubalgebra_iff]
  constructor
  · rintro ⟨x', hx', hx'e⟩ N hN
    rw [← e.injective hx'e]
    have hM : IsMaximalSubalgebra (N.comap e.toNonUnitalAlgHom) := by
      rw [← isMaximalSubalgebra_map_iff e]
      have hmap : (N.comap e.toNonUnitalAlgHom).map e.toNonUnitalAlgHom = N := by
        ext b; obtain ⟨a, rfl⟩ := e.surjective b
        simp only [NonUnitalSubalgebra.mem_map, NonUnitalSubalgebra.mem_comap]
        exact ⟨fun ⟨c, hc, hce⟩ ↦ e.injective hce ▸ hc, fun ha ↦ ⟨a, ha, rfl⟩⟩
      rwa [hmap]
    exact (NonUnitalSubalgebra.mem_comap ..).mp (hx' _ hM)
  · intro hx
    refine ⟨x, fun M hM ↦ ?_, rfl⟩
    have hMe : IsMaximalSubalgebra (M.map e.toNonUnitalAlgHom) :=
      (isMaximalSubalgebra_map_iff e M).mpr hM
    obtain ⟨z, hz, hzx⟩ := NonUnitalSubalgebra.mem_map.mp (hx _ hMe)
    exact e.injective hzx ▸ hz

/-- `frattiniIdeal` transports functorially along non-unital algebra equivalences. -/
theorem frattiniIdeal_map (e : A ≃ₙₐ[R] B) :
    (frattiniIdeal R A).mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective =
      frattiniIdeal R B := by
  have he : Function.Surjective e.toNonUnitalAlgHom := e.surjective
  change (frattiniIdeal R A).mapOfSurjective he = frattiniIdeal R B
  refine SetLike.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Ideal.mem_mapOfSurjective, mem_frattiniIdeal_iff]
  constructor
  · rintro ⟨x', hx', hxx'⟩
    rw [mem_frattiniIdeal_iff] at hx'
    rcases hx' with ⟨I, hI, hx'I⟩
    refine ⟨I.mapOfSurjective he, ?_, x', hx'I, hxx'⟩
    intro b hb
    rw [Ideal.mem_toNonUnitalSubalgebra] at hb
    rcases (Ideal.mem_mapOfSurjective (hf := he)).mp hb with ⟨a, haI, rfl⟩
    rw [← frattiniSubalgebra_map e]
    exact NonUnitalSubalgebra.mem_map.mpr ⟨a, hI haI, rfl⟩
  · rintro ⟨J, hJ, hxJ⟩
    refine ⟨x, ?_, rfl⟩
    rw [mem_frattiniIdeal_iff]
    refine ⟨J.comap e.toNonUnitalAlgHom, ?_, hxJ⟩
    intro a ha
    have hea : e a ∈ frattiniSubalgebra R B := hJ ha
    rw [← frattiniSubalgebra_map e, NonUnitalSubalgebra.mem_map] at hea
    obtain ⟨c, hc, hca⟩ := hea
    exact e.injective hca ▸ hc

/-- `IsPhiFree` is invariant under non-unital algebra equivalence. -/
theorem isPhiFree_congr (e : A ≃ₙₐ[R] B) : IsPhiFree R A ↔ IsPhiFree R B := by
  rw [isPhiFree_iff, isPhiFree_iff, ← frattiniIdeal_map e]
  have he : Function.Surjective e.toNonUnitalAlgHom := e.surjective
  change frattiniIdeal R A = ⊥ ↔ (frattiniIdeal R A).mapOfSurjective he = ⊥
  constructor
  · intro hbot
    rw [hbot]
    refine SetLike.ext fun y ↦ ?_
    rw [Ideal.mem_mapOfSurjective, Ideal.mem_bot]
    exact ⟨fun ⟨a, ha, ha0⟩ ↦ ha0 ▸ (Ideal.mem_bot.mp ha).symm ▸ map_zero e,
      fun hy ↦ ⟨0, (⊥ : Ideal R A).zero_mem, hy ▸ map_zero e⟩⟩
  · intro hbot
    refine SetLike.ext fun x ↦ ?_
    rw [Ideal.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (frattiniIdeal R A).zero_mem⟩
    have hex : e x ∈ (frattiniIdeal R A).mapOfSurjective he :=
      Ideal.mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩
    rw [hbot, Ideal.mem_bot] at hex
    exact e.injective (hex.trans (map_zero e).symm)

/-- `IsDuallyAtomistic` is invariant under non-unital algebra equivalence. -/
theorem isDuallyAtomistic_congr (e : A ≃ₙₐ[R] B) :
    IsDuallyAtomistic R A ↔ IsDuallyAtomistic R B := by
  rw [isDuallyAtomistic_iff_isCoatomistic, isDuallyAtomistic_iff_isCoatomistic]
  have iso : NonUnitalSubalgebra R A ≃o NonUnitalSubalgebra R B :=
    { toFun := NonUnitalSubalgebra.map e.toNonUnitalAlgHom
      invFun := NonUnitalSubalgebra.map e.symm.toNonUnitalAlgHom
      left_inv := fun S ↦ SetLike.coe_injective <| by ext a; simp
      right_inv := fun T ↦ SetLike.coe_injective <| by ext b; simp
      map_rel_iff' := fun {S₁ S₂} ↦ by
        refine ⟨fun h a ha ↦ ?_, NonUnitalSubalgebra.map_mono⟩
        obtain ⟨x, hx, hxa⟩ := NonUnitalSubalgebra.mem_map.mp
          (h (NonUnitalSubalgebra.mem_map.mpr ⟨a, ha, rfl⟩))
        exact e.injective hxa ▸ hx }
  rw [CompleteLattice.isCoatomistic_iff, CompleteLattice.isCoatomistic_iff]
  constructor
  · intro h T
    obtain ⟨S, hEq, hS⟩ := h (iso.symm T)
    refine ⟨iso '' S, ?_, fun M ⟨N, hNS, hNM⟩ ↦ hNM ▸ (iso.isCoatom_iff N).mpr (hS N hNS)⟩
    have h1 : iso (iso.symm T) = iso (sInf S) := congrArg iso hEq
    rw [iso.apply_symm_apply, OrderIso.map_sInf, ← sInf_image] at h1
    exact h1
  · intro h S
    obtain ⟨T, hEq, hT⟩ := h (iso S)
    refine ⟨iso.symm '' T, ?_, fun M ⟨N, hNT, hNM⟩ ↦ hNM ▸ (iso.symm.isCoatom_iff N).mpr (hT N hNT)⟩
    have h1 : iso.symm (iso S) = iso.symm (sInf T) := congrArg iso.symm hEq
    rw [iso.symm_apply_apply, OrderIso.map_sInf, ← sInf_image] at h1
    exact h1

end FrattiniTransport

section DuallyAtomisticQuotient

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Every quotient algebra `A ⧸ I` of a dually atomistic algebra `A` is dually atomistic. -/
theorem IsDuallyAtomistic.quotient (h : IsDuallyAtomistic R A) (I : Ideal R A) :
    IsDuallyAtomistic R (A ⧸ I) := by
  intro V hV
  let U : NonUnitalSubalgebra R A := V.comap I.mkQ
  have hU_ne : U ≠ ⊤ := by
    intro htop; apply hV; refine NonUnitalAlgebra.eq_top_iff.mpr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := I.mkQ_surjective y
    have hx : x ∈ U := by rw [htop]; exact NonUnitalAlgebra.mem_top
    exact (NonUnitalSubalgebra.mem_comap ..).mp hx
  obtain ⟨S, hS, hEq⟩ := h U hU_ne
  have hI_le : ∀ M ∈ S, I.toNonUnitalSubalgebra ≤ M := fun M hM x hx ↦
    (hEq ▸ (NonUnitalSubalgebra.mem_comap ..).mpr
      (by rw [Ideal.mkQ_eq_zero_iff.mpr hx]; exact V.zero_mem) : x ∈ sInf S)
      |> fun hmem ↦ NonUnitalAlgebra.mem_sInf.mp hmem M hM
  refine ⟨(fun M ↦ M.map I.mkQ) '' S, ?_, ?_⟩
  · rintro _ ⟨M, hMS, rfl⟩
    refine ⟨fun htop ↦ (hS M hMS).1 ?_, fun T hMT ↦ ?_⟩
    · refine NonUnitalAlgebra.eq_top_iff.mpr fun x ↦ ?_
      have hx : I.mkQ x ∈ NonUnitalSubalgebra.map I.mkQ M := by
        dsimp only at htop; rw [htop]; exact NonUnitalAlgebra.mem_top
      obtain ⟨z, hz, hzx⟩ := NonUnitalSubalgebra.mem_map.mp hx
      have hxz : x - z ∈ I := Ideal.mkQ_eq_zero_iff.mp (by rw [map_sub, hzx, sub_self])
      simpa only [sub_add_cancel] using add_mem (hI_le M hMS hxz) hz
    · have hlt : M < T.comap I.mkQ := by
        refine lt_of_le_of_ne (fun x hx ↦ ?_) fun heq ↦ hMT.ne ?_
        · exact (NonUnitalSubalgebra.mem_comap ..).mpr
            (hMT.le (NonUnitalSubalgebra.mem_map.mpr ⟨x, hx, rfl⟩))
        · refine SetLike.ext fun y ↦ ?_; obtain ⟨x, rfl⟩ := I.mkQ_surjective y
          refine ⟨fun hy ↦ hMT.le hy, fun hy ↦ ?_⟩
          rw [NonUnitalSubalgebra.mem_map]
          have hx : x ∈ T.comap I.mkQ := (NonUnitalSubalgebra.mem_comap ..).mpr hy
          exact ⟨x, heq ▸ hx, rfl⟩
      have htop := (hS M hMS).2 _ hlt
      refine NonUnitalAlgebra.eq_top_iff.mpr fun y ↦ ?_
      obtain ⟨x, rfl⟩ := I.mkQ_surjective y
      exact (NonUnitalSubalgebra.mem_comap ..).mp (htop ▸ NonUnitalAlgebra.mem_top)
  · refine SetLike.ext fun y ↦ ?_; obtain ⟨x, rfl⟩ := I.mkQ_surjective y
    rw [NonUnitalAlgebra.mem_sInf]
    constructor
    · rintro hx _ ⟨M, hMS, rfl⟩
      refine NonUnitalSubalgebra.mem_map.mpr ⟨x, ?_, rfl⟩
      exact NonUnitalAlgebra.mem_sInf.mp (hEq ▸ (NonUnitalSubalgebra.mem_comap ..).mpr hx) M hMS
    · intro hx
      have hxU : x ∈ U := by
        rw [hEq, NonUnitalAlgebra.mem_sInf]
        intro M hMS
        obtain ⟨z, hz, hzx⟩ := NonUnitalSubalgebra.mem_map.mp (hx _ ⟨M, hMS, rfl⟩)
        have hxz : x - z ∈ I := Ideal.mkQ_eq_zero_iff.mp (by rw [map_sub, hzx, sub_self])
        simpa only [sub_add_cancel] using add_mem (hI_le M hMS hxz) hz
      exact (NonUnitalSubalgebra.mem_comap ..).mp hxU

end DuallyAtomisticQuotient

/-! ### 2. Finite-dimensional Frattini theory: Marshall and Towers theorems -/

section NonGeneratorsAndFiniteDim

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma exists_isMaximalSubalgebra_aux [FiniteDimensional K A] :
    ∀ d : ℕ, ∀ U : NonUnitalSubalgebra K A, U < ⊤ →
      Module.finrank K A - Module.finrank K U.toSubmodule ≤ d →
      ∃ M : NonUnitalSubalgebra K A, IsMaximalSubalgebra M ∧ U ≤ M := by
  intro d
  induction d with
  | zero =>
    intro U hU hd
    exfalso
    have hlt : Module.finrank K U.toSubmodule < Module.finrank K A := by
      simpa only [finrank_top] using
        Submodule.finrank_lt_finrank_of_lt (show U.toSubmodule < ⊤ from hU)
    omega
  | succ d ih =>
    intro U hU hd
    by_cases hmax : ∀ S : NonUnitalSubalgebra K A, U < S → S = ⊤
    · exact ⟨U, ⟨hU.ne, hmax⟩, le_rfl⟩
    · push Not at hmax
      obtain ⟨S, hUS, hSne⟩ := hmax
      have hltU : Module.finrank K U.toSubmodule < Module.finrank K S.toSubmodule :=
        Submodule.finrank_lt_finrank_of_lt (show U.toSubmodule < S.toSubmodule from hUS)
      have hleS : Module.finrank K S.toSubmodule ≤ Module.finrank K A :=
        Submodule.finrank_le S.toSubmodule
      obtain ⟨M, hM, hSM⟩ := ih S (lt_top_iff_ne_top.mpr hSne) (by omega)
      exact ⟨M, hM, hUS.le.trans hSM⟩

/-- Every proper subalgebra of a finite-dimensional non-associative `K`-algebra is contained in a
maximal subalgebra. -/
theorem exists_isMaximalSubalgebra_of_lt_top [FiniteDimensional K A]
    {U : NonUnitalSubalgebra K A} (hU : U < ⊤) :
    ∃ M : NonUnitalSubalgebra K A, IsMaximalSubalgebra M ∧ U ≤ M :=
  exists_isMaximalSubalgebra_aux (Module.finrank K A - Module.finrank K U.toSubmodule) U hU le_rfl

/-- In finite dimension over a field, `NonUnitalSubalgebra K A` is coatomic. -/
theorem isCoatomic_nonUnitalSubalgebra [FiniteDimensional K A] :
    IsCoatomic (NonUnitalSubalgebra K A) :=
  ⟨fun U ↦ by
    by_cases hU : U = ⊤
    · exact Or.inl hU
    · obtain ⟨M, hM, hUM⟩ := exists_isMaximalSubalgebra_of_lt_top (lt_top_iff_ne_top.mpr hU)
      exact Or.inr ⟨M, hM, hUM⟩⟩

/-- **Non-generator property (Towers)**: if `U ⊔ frattiniSubalgebra K A = ⊤` in a
finite-dimensional algebra, then `U = ⊤`. -/
theorem frattiniSubalgebra_nongenerating [FiniteDimensional K A]
    {U : NonUnitalSubalgebra K A} (h : U ⊔ frattiniSubalgebra K A = ⊤) : U = ⊤ := by
  by_contra hU
  obtain ⟨M, hM, hUM⟩ := exists_isMaximalSubalgebra_of_lt_top (lt_top_iff_ne_top.mpr hU)
  have htop : (⊤ : NonUnitalSubalgebra K A) ≤ M :=
    h ▸ sup_le hUM (frattiniSubalgebra_le_of_isMaximal hM)
  exact hM.ne_top (top_le_iff.mp htop)

/-- **Characterization of `frattiniSubalgebra` as non-generators**: `x ∈ F(A)` iff removing `x`
from any generating set of `A` leaves a generating set. -/
theorem mem_frattiniSubalgebra_iff_nongenerator [FiniteDimensional K A] (x : A) :
    x ∈ frattiniSubalgebra K A ↔
      ∀ S : Set A, NonUnitalAlgebra.adjoin K (insert x S) = ⊤ →
        NonUnitalAlgebra.adjoin K S = ⊤ := by
  constructor
  · intro hx S htop
    refine frattiniSubalgebra_nongenerating (top_le_iff.mp ?_)
    rw [← htop, NonUnitalAlgebra.adjoin_le_iff, Set.insert_subset_iff]
    refine ⟨NonUnitalAlgebra.mem_sup_right hx, fun y hy ↦ ?_⟩
    exact NonUnitalAlgebra.mem_sup_left (NonUnitalAlgebra.subset_adjoin K hy)
  · intro hng
    rw [mem_frattiniSubalgebra_iff]
    intro M hM
    by_contra hxM
    have hlt : M < NonUnitalAlgebra.adjoin K (insert x (M : Set A)) := by
      refine lt_of_le_of_ne (fun _ hy ↦
        NonUnitalAlgebra.subset_adjoin K (Set.mem_insert_of_mem x hy)) ?_
      intro heq
      exact hxM (heq.symm ▸ NonUnitalAlgebra.subset_adjoin K (Set.mem_insert x (M : Set A)))
    have htop : NonUnitalAlgebra.adjoin K (insert x (M : Set A)) = ⊤ := hM.2 _ hlt
    have hMtop := hng (M : Set A) htop
    rw [NonUnitalAlgebra.adjoin_eq] at hMtop
    exact hM.ne_top hMtop

end NonGeneratorsAndFiniteDim

section SquareIdeal

variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- The square submodule `A²` is always a two-sided `R`-algebra ideal (`squareIdeal R A`). -/
@[expose] def squareIdeal : Ideal R A :=
  Ideal.ofMulMem (squareSubmodule R A)
    (fun a x _ ↦ mul_mem_squareSubmodule a x)
    (fun x _ a ↦ mul_mem_squareSubmodule x a)

/-- Unfolding characterization of `squareIdeal`. -/
theorem squareIdeal_def :
    (squareIdeal R A).toSubmodule = squareSubmodule R A := rfl

variable {R A} in
@[simp, grind =] theorem mem_squareIdeal_iff {x : A} :
    x ∈ squareIdeal R A ↔ x ∈ squareSubmodule R A := .rfl

end SquareIdeal

section MarshallAndTowers

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- **Towers nilpotent lower bound**: in any nilpotent non-associative `R`-algebra,
`squareSubmodule R A ≤ (frattiniSubalgebra R A).toSubmodule`. -/
theorem squareSubmodule_le_frattiniSubalgebra_of_isNilpotent (h : IsNilpotent R A) :
    squareSubmodule R A ≤ (frattiniSubalgebra R A).toSubmodule := by
  intro z hz
  rw [NonUnitalSubalgebra.mem_toSubmodule, mem_frattiniSubalgebra_iff]
  intro M hM
  obtain ⟨N, hN1, hNbot⟩ := h
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hN : N = 1 := by omega
    subst hN
    rw [lowerPower_one] at hNbot
    have htop : M = ⊤ := NonUnitalAlgebra.eq_top_iff.mpr fun a ↦ by
      have ha : a = 0 := (Submodule.mem_bot R).mp (hNbot ▸ Submodule.mem_top)
      exact ha ▸ M.zero_mem
    exact hM.ne_top htop
  by_cases h2 : lowerPower R A 2 ≤ M.toSubmodule
  · rw [lowerPower_two] at h2; exact h2 hz
  · classical
    have hex : ∃ m : ℕ, 2 ≤ m ∧ lowerPower R A m ≤ M.toSubmodule := ⟨N, hN2, hNbot ▸ bot_le⟩
    let m₀ := Nat.find hex
    have hm₀ : 2 ≤ m₀ ∧ lowerPower R A m₀ ≤ M.toSubmodule := Nat.find_spec hex
    have hm₀_gt : 2 < m₀ := by
      refine lt_of_le_of_ne hm₀.1 fun heq ↦ h2 (heq ▸ hm₀.2)
    let k := m₀ - 1
    have hk2 : 2 ≤ k := by omega
    have hk_lt : ¬ (lowerPower R A k ≤ M.toSubmodule) := fun hle ↦
      Nat.find_min hex (by omega) ⟨hk2, hle⟩
    have hk_succ : lowerPower R A (k + 1) ≤ M.toSubmodule := by
      rw [show k + 1 = m₀ by omega]; exact hm₀.2
    rw [not_le_iff_exists_mem_notMem] at hk_lt
    obtain ⟨x, hxk, hxM⟩ := hk_lt
    let S₀ : Submodule R A := M.toSubmodule ⊔ Submodule.span R {x}
    have hmul_S₀ : ∀ u v : A, u ∈ S₀ → v ∈ S₀ → u * v ∈ M.toSubmodule := by
      intro u v hu hv
      rcases Submodule.mem_sup.mp hu with ⟨m₁, hm₁, y₁, hy₁, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨m₂, hm₂, y₂, hy₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy₁ with ⟨c₁, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy₂ with ⟨c₂, rfl⟩
      rw [add_mul, mul_add, mul_add]
      refine M.toSubmodule.add_mem (M.toSubmodule.add_mem (M.mul_mem hm₁ hm₂) ?_)
        (M.toSubmodule.add_mem ?_ ?_)
      · rw [mul_smul_comm]
        have h1 : m₁ * x ∈ lowerPower R A (1 + k) :=
          mul_mem_lowerPower (i := 1) (j := k) (by omega) (by omega)
            (by rw [lowerPower_one]; exact Submodule.mem_top) hxk
        rw [Nat.add_comm 1 k] at h1
        exact M.toSubmodule.smul_mem c₂ (hk_succ h1)
      · rw [smul_mul_assoc]
        have h2 : x * m₂ ∈ lowerPower R A (k + 1) :=
          mul_mem_lowerPower (i := k) (j := 1) (by omega) (by omega)
            hxk (by rw [lowerPower_one]; exact Submodule.mem_top)
        exact M.toSubmodule.smul_mem c₁ (hk_succ h2)
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        have hkk : lowerPower R A (k + k) ≤ lowerPower R A (k + 1) :=
          lowerPower_antitone R A (by omega) (by omega)
        exact M.toSubmodule.smul_mem (c₁ * c₂) (hk_succ (hkk (mul_mem_lowerPower (i := k) (j := k)
          (by omega) (by omega) hxk hxk)))
    let S : NonUnitalSubalgebra R A :=
      S₀.toNonUnitalSubalgebra fun u v hu hv ↦ Submodule.mem_sup_left (hmul_S₀ u v hu hv)
    have hlt : M < S := by
      refine lt_of_le_of_ne (fun y hy ↦ Submodule.mem_sup_left hy) fun heq ↦ hxM ?_
      have hxS : x ∈ S := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
      exact heq ▸ hxS
    have hStop : S = ⊤ := hM.2 S hlt
    have hsq : squareSubmodule R A ≤ M.toSubmodule := by
      rw [squareSubmodule_def, mulSubmodule_le_iff]
      intro u _ v _
      have hu : u ∈ S₀ := show u ∈ S from hStop ▸ NonUnitalAlgebra.mem_top
      have hv : v ∈ S₀ := show v ∈ S from hStop ▸ NonUnitalAlgebra.mem_top
      exact hmul_S₀ u v hu hv
    exact hsq hz

end MarshallAndTowers

section MarshallFieldAndTowersLemmas

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- **Marshall's theorem**: over a field `K`, `(frattiniSubalgebra K A).toSubmodule ≤
squareSubmodule K A`. -/
theorem frattiniSubalgebra_le_squareSubmodule :
    (frattiniSubalgebra K A).toSubmodule ≤ squareSubmodule K A := by
  intro x hx
  by_contra hnx
  let P : Submodule K A := squareSubmodule K A ⊔ Submodule.span K {x}
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl P
  let M₀ : Submodule K A := squareSubmodule K A ⊔ C
  have hmul : ∀ u v : A, u ∈ M₀ → v ∈ M₀ → u * v ∈ M₀ := fun u v _ _ ↦
    Submodule.mem_sup_left (mul_mem_squareSubmodule u v)
  let M : NonUnitalSubalgebra K A := M₀.toNonUnitalSubalgebra hmul
  have hxM : x ∉ M := by
    intro hx0
    rcases Submodule.mem_sup.mp hx0 with ⟨a, ha, c, hc, hac⟩
    have hcP : c ∈ P := by
      rw [show c = x - a from eq_sub_of_add_eq' hac]
      exact P.sub_mem (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))
        (Submodule.mem_sup_left ha)
    have hc0 : c = 0 := (Submodule.mem_bot K).mp (hcompl.disjoint.le_bot ⟨hcP, hc⟩)
    rw [hc0, add_zero] at hac
    exact hnx (hac ▸ ha)
  have hM0_top : M₀ ⊔ Submodule.span K {x} = ⊤ := by
    have hsup := hcompl.sup_eq_top
    rw [sup_assoc, sup_comm C (Submodule.span K {x}), ← sup_assoc]
    exact hsup
  have hmax : IsMaximalSubalgebra M := by
    refine ⟨fun htop ↦ hxM (htop ▸ NonUnitalAlgebra.mem_top), fun S hMS ↦ ?_⟩
    rw [lt_iff_le_and_exists_mem_notMem] at hMS
    obtain ⟨hMS_le, y, hyS, hyM⟩ := hMS
    have hy_top : y ∈ M₀ ⊔ Submodule.span K {x} := hM0_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hy_top with ⟨m, hm, z, hz, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hyM
      exact hyM hm
    have hxS : x ∈ S := by
      have hrx : r • x ∈ S := by
        simpa using S.sub_mem hyS (hMS_le hm)
      simpa [inv_smul_smul₀ hr0] using S.smul_mem r⁻¹ hrx
    refine NonUnitalAlgebra.eq_top_iff.mpr fun w ↦ ?_
    have hw_top : w ∈ M₀ ⊔ Submodule.span K {x} := hM0_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hw_top with ⟨m', hm', z', hz', rfl⟩
    rcases Submodule.mem_span_singleton.mp hz' with ⟨s, rfl⟩
    exact S.add_mem (hMS_le hm') (S.smul_mem s hxS)
  exact hxM ((le_frattiniSubalgebra_iff.mp le_rfl M hmax) hx)

/-- **Towers nilpotent Frattini equality (subalgebra)**: in any nilpotent non-associative
`K`-algebra, `(frattiniSubalgebra K A).toSubmodule = squareSubmodule K A`. -/
theorem frattiniSubalgebra_eq_squareSubmodule_of_isNilpotent (h : IsNilpotent K A) :
    (frattiniSubalgebra K A).toSubmodule = squareSubmodule K A :=
  le_antisymm frattiniSubalgebra_le_squareSubmodule
    (squareSubmodule_le_frattiniSubalgebra_of_isNilpotent h)

/-- **Towers nilpotent Frattini equality (ideal)**: in any nilpotent non-associative `K`-algebra,
`frattiniIdeal K A = squareIdeal K A`. -/
theorem frattiniIdeal_eq_squareIdeal_of_isNilpotent (h : IsNilpotent K A) :
    frattiniIdeal K A = squareIdeal K A := by
  refine le_antisymm ?_ (le_frattiniIdeal_iff.mpr ?_)
  · intro x hx
    have hxF : x ∈ frattiniSubalgebra K A := frattiniIdeal_toNonUnitalSubalgebra_le K A hx
    exact (mem_squareIdeal_iff).mpr (frattiniSubalgebra_le_squareSubmodule hxF)
  · intro x hx
    exact (squareSubmodule_le_frattiniSubalgebra_of_isNilpotent h) hx

/-- **Towers Lemma 4.1**: in a finite-dimensional algebra `A`, if an ideal `I` is contained in
the image of `frattiniSubalgebra K ↥U` for a subalgebra `U`, then `I` lies in
`frattiniSubalgebra K A` (and hence in `frattiniIdeal K A`). -/
theorem ideal_le_frattiniSubalgebra_of_le_subalgebra [FiniteDimensional K A]
    (U : NonUnitalSubalgebra K A) (I : Ideal K A)
    (hI : I.toNonUnitalSubalgebra ≤
      (frattiniSubalgebra K U).map (NonUnitalSubalgebraClass.subtype U)) :
    I.toNonUnitalSubalgebra ≤ frattiniSubalgebra K A := by
  rw [le_frattiniSubalgebra_iff]
  intro M hM
  by_contra hIM
  let S₀ : Submodule K A := M.toSubmodule ⊔ I.toSubmodule
  have hmul : ∀ x y : A, x ∈ S₀ → y ∈ S₀ → x * y ∈ S₀ := by
    intro x y hx hy
    rcases Submodule.mem_sup.mp hx with ⟨m₁, hm₁, i₁, hi₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨m₂, hm₂, i₂, hi₂, rfl⟩
    rw [add_mul, mul_add, mul_add]
    exact Submodule.mem_sup.mpr ⟨m₁ * m₂, M.mul_mem hm₁ hm₂,
      m₁ * i₂ + (i₁ * m₂ + i₁ * i₂),
      I.add_mem (I.mul_mem_left m₁ hi₂)
        (I.add_mem (I.mul_mem_right hi₁ m₂) (I.mul_mem_right hi₁ i₂)),
      by simp [add_assoc]⟩
  let S : NonUnitalSubalgebra K A := S₀.toNonUnitalSubalgebra hmul
  have hlt : M < S := by
    refine lt_of_le_of_ne (fun x hx ↦ Submodule.mem_sup_left hx) fun heq ↦ hIM ?_
    exact fun x hxI ↦ heq ▸ Submodule.mem_sup_right hxI
  have hStop : S = ⊤ := hM.2 S hlt
  have hI_le_U : I.toNonUnitalSubalgebra ≤ U := fun x hx ↦ by
    obtain ⟨y, _, rfl⟩ := NonUnitalSubalgebra.mem_map.mp (hI hx)
    exact y.property
  let N₀ : NonUnitalSubalgebra K U := M.comap (NonUnitalSubalgebraClass.subtype U)
  have hN₀_lt : N₀ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hIM
    intro x hxI
    have hxU : (⟨x, hI_le_U hxI⟩ : U) ∈ N₀ := by rw [htop]; exact NonUnitalAlgebra.mem_top
    exact (NonUnitalSubalgebra.mem_comap ..).mp hxU
  have : FiniteDimensional K U := inferInstanceAs (FiniteDimensional K U.toSubmodule)
  obtain ⟨M₀, hM₀, hN₀M₀⟩ := exists_isMaximalSubalgebra_of_lt_top hN₀_lt
  have hI_le_M₀ : ∀ x : U, (x : A) ∈ I → x ∈ M₀ := fun x hx ↦ by
    obtain ⟨y, hyF, hyx⟩ := NonUnitalSubalgebra.mem_map.mp (hI hx)
    have hyEq : y = x := Subtype.ext hyx
    subst hyEq
    exact frattiniSubalgebra_le_of_isMaximal hM₀ hyF
  have hM₀_top : M₀ = ⊤ := by
    refine NonUnitalAlgebra.eq_top_iff.mpr fun u ↦ ?_
    have hu_top : (u : A) ∈ S₀ := show (u : A) ∈ S from hStop ▸ NonUnitalAlgebra.mem_top
    rcases Submodule.mem_sup.mp hu_top with ⟨m, hm, i, hi, hmi⟩
    have hm_U : m ∈ U := by
      have hsub : m = (u : A) - i := eq_sub_of_add_eq hmi
      rw [hsub]
      exact U.sub_mem u.property (hI_le_U hi)
    have hm_M₀ : (⟨m, hm_U⟩ : U) ∈ M₀ := hN₀M₀ ((NonUnitalSubalgebra.mem_comap ..).mpr hm)
    have hi_M₀ : (⟨i, hI_le_U hi⟩ : U) ∈ M₀ := hI_le_M₀ ⟨i, hI_le_U hi⟩ hi
    have hu_eq : u = ⟨m, hm_U⟩ + ⟨i, hI_le_U hi⟩ := Subtype.ext hmi.symm
    rw [hu_eq]
    exact M₀.add_mem hm_M₀ hi_M₀
  exact hM₀.ne_top hM₀_top

/-- Ideal-valued consequence of **Towers Lemma 4.1**: under the hypotheses of
`ideal_le_frattiniSubalgebra_of_le_subalgebra`, `I ≤ frattiniIdeal K A`. -/
theorem ideal_le_frattiniIdeal_of_le_subalgebra [FiniteDimensional K A]
    (U : NonUnitalSubalgebra K A) (I : Ideal K A)
    (hI : I.toNonUnitalSubalgebra ≤
      (frattiniSubalgebra K U).map (NonUnitalSubalgebraClass.subtype U)) :
    I ≤ frattiniIdeal K A :=
  le_frattiniIdeal_iff.mpr (ideal_le_frattiniSubalgebra_of_le_subalgebra U I hI)

/-- **Towers Lemma 7.2**: if `I` is an abelian ideal of a finite-dimensional algebra `A` such that
`frattiniIdeal K A ⊓ I = ⊥`, then `A` splits over `I`, i.e., there exists a subalgebra `U`
satisfying `IsCompl U.toSubmodule I.toSubmodule`. -/
theorem exists_compl_subalgebra_of_inf_frattiniIdeal_eq_bot [FiniteDimensional K A]
    (I : Ideal K A) (hIab : ∀ x ∈ I, ∀ y ∈ I, x * y = 0)
    (hinf : frattiniIdeal K A ⊓ I = ⊥) :
    ∃ U : NonUnitalSubalgebra K A, IsCompl U.toSubmodule I.toSubmodule := by
  let S : Set (NonUnitalSubalgebra K A) := {U | U.toSubmodule ⊔ I.toSubmodule = ⊤}
  let F : Set ℕ := (fun U : NonUnitalSubalgebra K A ↦ Module.finrank K U.toSubmodule) '' S
  have htopS : (⊤ : NonUnitalSubalgebra K A) ∈ S := by simp [S]
  have hFne : F.Nonempty := ⟨_, ⊤, htopS, rfl⟩
  obtain ⟨U, hUS, hUrank⟩ := Nat.sInf_mem hFne
  refine ⟨U, ⟨?_, codisjoint_iff.mpr hUS⟩⟩
  rw [Submodule.disjoint_def]
  by_contra hnot
  push Not at hnot
  obtain ⟨z₀, hz₀U, hz₀I, hz₀_ne⟩ := hnot
  let J₀ : Submodule K A := U.toSubmodule ⊓ I.toSubmodule
  have hJ_ideal : IsTwoSidedIdealSubmodule K J₀ := by
    refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
    · have ha : a ∈ U.toSubmodule ⊔ I.toSubmodule := hUS ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp ha with ⟨u, hu, i, hi, rfl⟩
      rw [add_mul, hIab i hi x hx.2, add_zero]
      exact ⟨U.mul_mem hu hx.1, I.mul_mem_left u hx.2⟩
    · have ha : a ∈ U.toSubmodule ⊔ I.toSubmodule := hUS ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp ha with ⟨u, hu, i, hi, rfl⟩
      rw [mul_add, hIab x hx.2 i hi, add_zero]
      exact ⟨U.mul_mem hx.1 hu, I.mul_mem_right hx.2 u⟩
  let J : Ideal K A := ⟨J₀, hJ_ideal⟩
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    have hz₀J : z₀ ∈ J := ⟨hz₀U, hz₀I⟩
    rw [hbot, Ideal.mem_bot] at hz₀J
    exact hz₀_ne hz₀J
  have hJ_le_I : J ≤ I := fun _ hx ↦ hx.2
  have hnot_F : ¬ (J.toNonUnitalSubalgebra ≤ frattiniSubalgebra K A) := by
    intro hle
    have hJ_phi : J ≤ frattiniIdeal K A := le_frattiniIdeal_iff.mpr hle
    have hJ_inf : J ≤ frattiniIdeal K A ⊓ I := le_inf hJ_phi hJ_le_I
    rw [hinf, le_bot_iff] at hJ_inf
    exact hJ_ne hJ_inf
  rw [le_frattiniSubalgebra_iff] at hnot_F
  push Not at hnot_F
  obtain ⟨M, hM, hJM⟩ := hnot_F
  let U' : NonUnitalSubalgebra K A := U ⊓ M
  have hU'_lt : U' < U := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ hJM ?_
    intro x hxJ
    have hxU : x ∈ U := hxJ.1
    rw [← heq] at hxU
    exact hxU.2
  have hM_J_top : M.toSubmodule ⊔ J₀ = ⊤ := by
    let T₀ : Submodule K A := M.toSubmodule ⊔ J₀
    have hmul : ∀ x y : A, x ∈ T₀ → y ∈ T₀ → x * y ∈ T₀ := by
      intro x y hx hy
      rcases Submodule.mem_sup.mp hx with ⟨m₁, hm₁, j₁, hj₁, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨m₂, hm₂, j₂, hj₂, rfl⟩
      rw [add_mul, mul_add, mul_add]
      exact Submodule.mem_sup.mpr ⟨m₁ * m₂, M.mul_mem hm₁ hm₂,
        m₁ * j₂ + (j₁ * m₂ + j₁ * j₂),
        J.add_mem (J.mul_mem_left m₁ hj₂)
          (J.add_mem (J.mul_mem_right hj₁ m₂) (J.mul_mem_right hj₁ j₂)),
        by simp [add_assoc]⟩
    let T : NonUnitalSubalgebra K A := T₀.toNonUnitalSubalgebra hmul
    have hMT : M < T := lt_of_le_of_ne (fun _ h ↦ Submodule.mem_sup_left h) fun heq ↦
      hJM fun _ hx ↦ heq ▸ Submodule.mem_sup_right hx
    have hTtop := hM.2 T hMT
    exact congrArg NonUnitalSubalgebra.toSubmodule hTtop
  have hU'_sup : U' ∈ S := by
    change U'.toSubmodule ⊔ I.toSubmodule = ⊤
    rw [eq_top_iff]
    intro a _
    have ha : a ∈ U.toSubmodule ⊔ I.toSubmodule := hUS ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp ha with ⟨u, hu, i, hi, rfl⟩
    have huMJ : u ∈ M.toSubmodule ⊔ J₀ := hM_J_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp huMJ with ⟨m, hm, j, hj, rfl⟩
    have hmU : m ∈ U := by
      simpa using U.sub_mem hu hj.1
    exact Submodule.mem_sup.mpr ⟨m, ⟨hmU, hm⟩, j + i, I.add_mem hj.2 hi, by rw [add_assoc]⟩
  have hlt_rank : Module.finrank K U'.toSubmodule < Module.finrank K U.toSubmodule :=
    Submodule.finrank_lt_finrank_of_lt (show U'.toSubmodule < U.toSubmodule from hU'_lt)
  have hle_sInf : Module.finrank K U.toSubmodule ≤ Module.finrank K U'.toSubmodule := by
    have hmem : Module.finrank K U'.toSubmodule ∈ F := ⟨U', hU'_sup, rfl⟩
    dsimp only at hUrank
    rw [hUrank]
    exact Nat.sInf_le hmem
  omega

end MarshallFieldAndTowersLemmas

section ProductAndOrthogonalSum

variable {R A B : Type*} [CommRing R] [NonUnitalNonAssocRing A] [NonUnitalNonAssocRing B]
  [Module R A] [Module R B] [IsScalarTower R A A] [SMulCommClass R A A]
  [IsScalarTower R B B] [SMulCommClass R B B]

/-- Maximal subalgebras lift to `M.prod ⊤` in a product algebra `A × B`. -/
theorem IsMaximalSubalgebra.prod_top {M : NonUnitalSubalgebra R A}
    (hM : IsMaximalSubalgebra M) : IsMaximalSubalgebra (M.prod (⊤ : NonUnitalSubalgebra R B)) := by
  refine ⟨fun htop ↦ hM.ne_top ?_, fun S hMS ↦ ?_⟩
  · refine NonUnitalAlgebra.eq_top_iff.mpr fun a ↦ ?_
    have ha : (a, (0 : B)) ∈ M.prod (⊤ : NonUnitalSubalgebra R B) := by
      rw [htop]; exact NonUnitalAlgebra.mem_top
    exact ha.1
  · rw [lt_iff_le_and_exists_mem_notMem] at hMS
    obtain ⟨hMS_le, ⟨a, b⟩, habS, habM⟩ := hMS
    have haM : a ∉ M := fun ha ↦ habM ⟨ha, NonUnitalAlgebra.mem_top⟩
    have hbS : ((0 : A), b) ∈ S := hMS_le ⟨M.zero_mem, NonUnitalAlgebra.mem_top⟩
    have ha0S : (a, (0 : B)) ∈ S := by
      simpa using S.sub_mem habS hbS
    let K := S.comap (NonUnitalAlgHom.inl R A B)
    have hMK : M < K := lt_of_le_of_ne
      (fun x hx ↦ (NonUnitalSubalgebra.mem_comap ..).mpr (hMS_le ⟨hx, NonUnitalAlgebra.mem_top⟩))
      fun heq ↦ haM (heq ▸ (NonUnitalSubalgebra.mem_comap ..).mpr ha0S)
    have hKtop : K = ⊤ := hM.2 K hMK
    refine NonUnitalAlgebra.eq_top_iff.mpr fun ⟨x, y⟩ ↦ ?_
    have hxS : (x, (0 : B)) ∈ S :=
      (NonUnitalSubalgebra.mem_comap ..).mp (hKtop ▸ NonUnitalAlgebra.mem_top)
    have hyS : ((0 : A), y) ∈ S := hMS_le ⟨M.zero_mem, NonUnitalAlgebra.mem_top⟩
    simpa using S.add_mem hxS hyS

/-- Maximal subalgebras lift to `⊤.prod N` in a product algebra `A × B`. -/
theorem IsMaximalSubalgebra.top_prod {N : NonUnitalSubalgebra R B}
    (hN : IsMaximalSubalgebra N) : IsMaximalSubalgebra ((⊤ : NonUnitalSubalgebra R A).prod N) := by
  refine ⟨fun htop ↦ hN.ne_top ?_, fun S hNS ↦ ?_⟩
  · refine NonUnitalAlgebra.eq_top_iff.mpr fun b ↦ ?_
    have hb : ((0 : A), b) ∈ (⊤ : NonUnitalSubalgebra R A).prod N := by
      rw [htop]; exact NonUnitalAlgebra.mem_top
    exact hb.2
  · rw [lt_iff_le_and_exists_mem_notMem] at hNS
    obtain ⟨hNS_le, ⟨a, b⟩, habS, habN⟩ := hNS
    have hbN : b ∉ N := fun hb ↦ habN ⟨NonUnitalAlgebra.mem_top, hb⟩
    have haS : (a, (0 : B)) ∈ S := hNS_le ⟨NonUnitalAlgebra.mem_top, N.zero_mem⟩
    have h0bS : ((0 : A), b) ∈ S := by
      simpa using S.sub_mem habS haS
    let K := S.comap (NonUnitalAlgHom.inr R A B)
    have hNK : N < K := lt_of_le_of_ne
      (fun y hy ↦ (NonUnitalSubalgebra.mem_comap ..).mpr (hNS_le ⟨NonUnitalAlgebra.mem_top, hy⟩))
      fun heq ↦ hbN (heq ▸ (NonUnitalSubalgebra.mem_comap ..).mpr h0bS)
    have hKtop : K = ⊤ := hN.2 K hNK
    refine NonUnitalAlgebra.eq_top_iff.mpr fun ⟨x, y⟩ ↦ ?_
    have hyS : ((0 : A), y) ∈ S :=
      (NonUnitalSubalgebra.mem_comap ..).mp (hKtop ▸ NonUnitalAlgebra.mem_top)
    have hxS : (x, (0 : B)) ∈ S := hNS_le ⟨NonUnitalAlgebra.mem_top, N.zero_mem⟩
    simpa using S.add_mem hxS hyS

/-- The Frattini subalgebra of a product `A × B` is contained in `(F(A)).prod (F(B))`. -/
theorem frattiniSubalgebra_prod_le :
    frattiniSubalgebra R (A × B) ≤ (frattiniSubalgebra R A).prod (frattiniSubalgebra R B) := by
  rintro ⟨x, y⟩ hxy
  rw [mem_frattiniSubalgebra_iff] at hxy
  refine ⟨(mem_frattiniSubalgebra_iff).mpr fun M hM ↦ ?_,
    (mem_frattiniSubalgebra_iff).mpr fun N hN ↦ ?_⟩
  · exact (hxy _ hM.prod_top).1
  · exact (hxy _ hN.top_prod).2

/-- A binary product of `φ`-free non-associative algebras is `φ`-free. -/
theorem IsPhiFree.prod (hA : IsPhiFree R A) (hB : IsPhiFree R B) : IsPhiFree R (A × B) := by
  rw [isPhiFree_iff, ← le_bot_iff]
  intro ⟨x, y⟩ hxy
  have hf : Function.Surjective (NonUnitalAlgHom.fst R A B) := fun a ↦ ⟨(a, 0), rfl⟩
  have hg : Function.Surjective (NonUnitalAlgHom.snd R A B) := fun b ↦ ⟨(0, b), rfl⟩
  have hφA : (frattiniIdeal R (A × B)).mapOfSurjective hf ≤ frattiniIdeal R A := by
    rw [le_frattiniIdeal_iff, le_frattiniSubalgebra_iff]
    rintro M hM _ ha
    rw [Ideal.mem_toNonUnitalSubalgebra, Ideal.mem_mapOfSurjective] at ha
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := ha
    exact (frattiniSubalgebra_prod_le (frattiniIdeal_toNonUnitalSubalgebra_le R (A × B) huv)).1 |>
      fun huF ↦ frattiniSubalgebra_le_of_isMaximal hM huF
  have hφB : (frattiniIdeal R (A × B)).mapOfSurjective hg ≤ frattiniIdeal R B := by
    rw [le_frattiniIdeal_iff, le_frattiniSubalgebra_iff]
    rintro N hN _ hb
    rw [Ideal.mem_toNonUnitalSubalgebra, Ideal.mem_mapOfSurjective] at hb
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := hb
    exact (frattiniSubalgebra_prod_le (frattiniIdeal_toNonUnitalSubalgebra_le R (A × B) huv)).2 |>
      fun hvF ↦ frattiniSubalgebra_le_of_isMaximal hN hvF
  have hx0 : x = 0 := Ideal.mem_bot.mp <|
    (isPhiFree_iff R A).mp hA ▸ hφA (Ideal.mem_mapOfSurjective.mpr ⟨(x, y), hxy, rfl⟩)
  have hy0 : y = 0 := Ideal.mem_bot.mp <|
    (isPhiFree_iff R B).mp hB ▸ hφB (Ideal.mem_mapOfSurjective.mpr ⟨(x, y), hxy, rfl⟩)
  subst hx0 hy0
  rfl

/-- Coordinate projection along `OrthogonalSum.eval R c` turns every `φ`-free summand
into a zero component of `frattiniIdeal R (OrthogonalSum C F)`: an orthogonal direct sum of
`φ`-free non-associative algebras is `φ`-free. -/
theorem IsPhiFree.orthogonalSum {C : Type*} {F : C → Type*}
    [∀ c, NonUnitalNonAssocRing (F c)] [∀ c, Module R (F c)]
    [∀ c, IsScalarTower R (F c) (F c)] [∀ c, SMulCommClass R (F c) (F c)]
    (hF : ∀ c : C, IsPhiFree R (F c)) :
    IsPhiFree R (OrthogonalSum C F) := by
  classical
  rw [isPhiFree_iff, ← le_bot_iff]
  intro x hx
  ext c
  change OrthogonalSum.eval R c x = 0
  let ev : OrthogonalSum C F →ₙₐ[R] F c := OrthogonalSum.eval R c
  have hev : Function.Surjective ev := OrthogonalSum.eval_surjective c
  have hle : (frattiniIdeal R (OrthogonalSum C F)).mapOfSurjective hev ≤ frattiniIdeal R (F c) := by
    rw [le_frattiniIdeal_iff, le_frattiniSubalgebra_iff]
    intro M hM y hy
    rw [Ideal.mem_toNonUnitalSubalgebra, Ideal.mem_mapOfSurjective] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzF := frattiniIdeal_toNonUnitalSubalgebra_le R (OrthogonalSum C F) hz
    have hM_comap : IsMaximalSubalgebra (M.comap ev) := by
      refine ⟨fun htop ↦ hM.ne_top ?_, fun S hMS ↦ ?_⟩
      · refine NonUnitalAlgebra.eq_top_iff.mpr fun a ↦ ?_
        have ha : OrthogonalSum.single R c a ∈ M.comap ev := by
          rw [htop]; exact NonUnitalAlgebra.mem_top
        have heva : ev (OrthogonalSum.single R c a) = a := DFinsupp.single_eq_same
        exact heva ▸ (NonUnitalSubalgebra.mem_comap ..).mp ha
      · rw [lt_iff_le_and_exists_mem_notMem] at hMS
        obtain ⟨hMS_le, u, huS, huM⟩ := hMS
        have hu_diff : u - OrthogonalSum.single R c (ev u) ∈ M.comap ev := by
          rw [NonUnitalSubalgebra.mem_comap, map_sub]
          have hevu : ev (OrthogonalSum.single R c (ev u)) = ev u := DFinsupp.single_eq_same
          rw [hevu, sub_self]
          exact M.zero_mem
        have hsingS : OrthogonalSum.single R c (ev u) ∈ S := by
          have := S.sub_mem huS (hMS_le hu_diff)
          simpa using this
        have hK : M < S.comap (OrthogonalSum.single R c) := lt_of_le_of_ne
          (fun a ha ↦ (NonUnitalSubalgebra.mem_comap ..).mpr <| hMS_le <|
            by simpa [ev, OrthogonalSum.eval_apply, OrthogonalSum.toDFinsupp_single,
              DFinsupp.single_eq_same] using ha)
          fun heq ↦ huM <| (NonUnitalSubalgebra.mem_comap ..).mpr <| by
            have := heq ▸ (NonUnitalSubalgebra.mem_comap ..).mpr hsingS
            exact this
        have hKtop : S.comap (OrthogonalSum.single R c) = ⊤ := hM.2 _ hK
        refine NonUnitalAlgebra.eq_top_iff.mpr fun w ↦ ?_
        have hsingW : OrthogonalSum.single R c (ev w) ∈ S :=
          (NonUnitalSubalgebra.mem_comap ..).mp (hKtop ▸ NonUnitalAlgebra.mem_top)
        have hw_diff : w - OrthogonalSum.single R c (ev w) ∈ M.comap ev := by
          rw [NonUnitalSubalgebra.mem_comap, map_sub]
          have hevw : ev (OrthogonalSum.single R c (ev w)) = ev w := DFinsupp.single_eq_same
          rw [hevw, sub_self]
          exact M.zero_mem
        simpa using S.add_mem hsingW (hMS_le hw_diff)
    exact (NonUnitalSubalgebra.mem_comap ..).mp (frattiniSubalgebra_le_of_isMaximal hM_comap hzF)
  have hmem : ev x ∈ frattiniIdeal R (F c) := hle (Ideal.mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩)
  rw [(isPhiFree_iff R (F c)).mp (hF c), Ideal.mem_bot] at hmem
  exact hmem

end ProductAndOrthogonalSum

end NonAssocAlgebra
