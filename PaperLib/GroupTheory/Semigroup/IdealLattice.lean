/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Ideal
public import Mathlib.RingTheory.Ideal.Nonunits

/-!
# Algebraic Lattice Structure and Intersection Stability of Semigroup Ideals

This module develops the order-theoretic structure of the complete lattice `SemigroupIdeal M` of
(left) semigroup ideals of a magma, semigroup, or monoid `M` (where the bottom element `⊥` is the
empty ideal), together with exact criteria governing maximal ideals and intersections of nonempty
ideals. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `SemigroupIdeal.nonunitsIdeal`: the proper semigroup ideal of non-units of a commutative monoid.

## Main results

- **Algebraic lattice structure (`[Mul M]`)**: carrier and membership formulas for `⊥`, `⊤`, `⊔`,
  `⊓`, `sSup`, and `sInf`; complete join-primeness and compactness of principal ideals
  (`SemigroupIdeal.closure_singleton_le_sSup_iff`,
  `SemigroupIdeal.isCompactElement_closure_singleton`); characterization of compact elements as
  finitely generated ideals (`SemigroupIdeal.isCompactElement_iff_fg`); and compact generation of
  `SemigroupIdeal M` (`SemigroupIdeal.instIsCompactlyGenerated`).
- **Monoid ideals, Krull coatomicity, and the non-units ideal (`[Monoid M]`, `[CommMonoid M]`)**:
  properness via `1 ∉ I` (`SemigroupIdeal.eq_top_iff_one_mem`,
  `SemigroupIdeal.ne_top_iff_one_notMem`), compactness of `⊤`
  (`SemigroupIdeal.isCompactElement_top`), Krull coatomicity (`SemigroupIdeal.isCoatomic`),
  join-primeness of `⊤` (`SemigroupIdeal.iSup_eq_top_iff_exists_eq_top`), and proof that
  `SemigroupIdeal.nonunitsIdeal` is the greatest proper ideal and unique coatom
  (`SemigroupIdeal.isGreatest_proper_nonunitsIdeal`, `SemigroupIdeal.isCoatom_nonunitsIdeal`).
- **Intersection stability and the semigroup kernel**: closure of nonempty ideals under finite
  nonempty intersections in commutative semigroups (`SemigroupIdeal.nonempty_inf`,
  `SemigroupIdeal.nonempty_biInf_of_finite`); equivalence between closure under arbitrary nonempty
  intersections and existence of a least nonempty ideal
  (`SemigroupIdeal.nonempty_sInf_forall_iff_nonempty_iInf_nonempty`,
  `SemigroupIdeal.nonempty_sInf_forall_iff_exists_least_nonempty`); and unconditional closure in
  monoids with zero (`SemigroupIdeal.nonempty_sInf_of_monoidWithZero`).
- **Concrete positive and negative examples**: arbitrary intersection stability and nontriviality of
  the non-units ideal in `ℕ` (`SemigroupIdeal.nat_nonempty_sInf`,
  `SemigroupIdeal.nat_nonunitsIdeal_nonempty`), contrasted with the empty intersection of descending
  principal ideals and nonexistence of a kernel in `Multiplicative ℕ`
  (`SemigroupIdeal.multiplicativeNat_iInf_eq_bot`,
  `SemigroupIdeal.multiplicativeNat_not_exists_least_nonempty`).

## References

- A. H. Clifford, *Semigroups Containing Minimal Ideals*, American Journal of Mathematics (1948),
  doi:10.2307/2372195.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume I*, American
  Mathematical Society, Providence, RI (1961), ISBN 978-0-8218-0271-7, doi:10.1090/surv/007.1.
- P. A. Grillet, *Commutative Semigroups*, Kluwer Academic Publishers, Dordrecht (2001),
  ISBN 978-1-4757-3389-1, doi:10.1007/978-1-4757-3389-1.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995),
  ISBN 0-19-851194-9, doi:10.1093/oso/9780198511946.001.0001.
- D. Rees, *On semi-groups*, Mathematical Proceedings of the Cambridge Philosophical Society (1940),
  doi:10.1017/s0305004100017436.
* Amartya Goswami, *Spectrality and monoids*, arXiv:2407.04644 (2024) (source licensed under CC
  BY 4.0).

## Tags

semigroup ideal, algebraic lattice, compactly generated lattice, coatomic lattice, non-units ideal,
semigroup kernel
-/

public section

namespace SemigroupIdeal

/-! ### 1. Carrier Operations and Algebraic Lattice Structure -/

section Mul

variable {M : Type*} [Mul M]

/-- The carrier of the bottom semigroup ideal `⊥` is the empty set. -/
@[simp]
theorem coe_bot : ((⊥ : SemigroupIdeal M) : Set M) = ∅ :=
  rfl

/-- The carrier of the top semigroup ideal `⊤` is `Set.univ`. -/
@[simp]
theorem coe_top : ((⊤ : SemigroupIdeal M) : Set M) = Set.univ :=
  rfl

/-- The carrier of the supremum `I ⊔ J` of two semigroup ideals is their union. -/
@[simp]
theorem coe_sup (I J : SemigroupIdeal M) :
    ((I ⊔ J : SemigroupIdeal M) : Set M) = (I : Set M) ∪ (J : Set M) :=
  rfl

/-- The carrier of the infimum `I ⊓ J` of two semigroup ideals is their intersection. -/
@[simp]
theorem coe_inf (I J : SemigroupIdeal M) :
    ((I ⊓ J : SemigroupIdeal M) : Set M) = (I : Set M) ∩ (J : Set M) :=
  rfl

/-- The carrier of `sSup S` in `SemigroupIdeal M` is the union of the carriers in `S`. -/
@[simp]
theorem coe_sSup (S : Set (SemigroupIdeal M)) :
    ((sSup S : SemigroupIdeal M) : Set M) = ⋃ I ∈ S, (I : Set M) :=
  rfl

/-- The carrier of `sInf S` in `SemigroupIdeal M` is the intersection of the carriers in `S`. -/
@[simp]
theorem coe_sInf (S : Set (SemigroupIdeal M)) :
    ((sInf S : SemigroupIdeal M) : Set M) = ⋂ I ∈ S, (I : Set M) :=
  rfl

/-- An element belongs to `sSup S` if and only if it belongs to some ideal in `S`. -/
@[simp]
theorem mem_sSup {S : Set (SemigroupIdeal M)} {x : M} :
    x ∈ sSup S ↔ ∃ I ∈ S, x ∈ I := by
  change x ∈ ⋃ I ∈ S, (I : Set M) ↔ _
  simp

/-- An element belongs to `sInf S` if and only if it belongs to every ideal in `S`. -/
@[simp]
theorem mem_sInf {S : Set (SemigroupIdeal M)} {x : M} :
    x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  change x ∈ ⋂ I ∈ S, (I : Set M) ↔ _
  simp

/-- The principal ideal `closure {a}` is contained in `I` if and only if `a ∈ I`. -/
@[simp]
theorem closure_singleton_le_iff {a : M} {I : SemigroupIdeal M} :
    closure ({a} : Set M) ≤ I ↔ a ∈ I := by
  rw [closure_le, Set.singleton_subset_iff]
  rfl

/-- Principal semigroup ideals are completely join-prime in `SemigroupIdeal M`. -/
theorem closure_singleton_le_sSup_iff {a : M} {S : Set (SemigroupIdeal M)} :
    closure ({a} : Set M) ≤ sSup S ↔ ∃ I ∈ S, closure ({a} : Set M) ≤ I := by
  simp only [closure_singleton_le_iff, mem_sSup]

/-- Every principal semigroup ideal `closure {a}` is a compact element of `SemigroupIdeal M`. -/
theorem isCompactElement_closure_singleton (a : M) :
    IsCompactElement (closure ({a} : Set M)) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro S _ _ hle
  exact closure_singleton_le_sSup_iff.mp hle

/-- Every semigroup ideal is the supremum of the principal ideals generated by its elements. -/
theorem iSup_closure_singleton (I : SemigroupIdeal M) :
    (⨆ a ∈ I, closure ({a} : Set M)) = I := by
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun a ha ↦ closure_singleton_le_iff.mpr ha
  · intro x hx
    exact (le_iSup₂ (f := fun a (_ : a ∈ I) ↦ closure ({a} : Set M)) x hx)
      (mem_closure_of_mem (Set.mem_singleton x))

/-- Every finitely generated semigroup ideal is a compact element of `SemigroupIdeal M`. -/
theorem isCompactElement_of_fg {I : SemigroupIdeal M} (hI : I.FG) :
    IsCompactElement I := by
  obtain ⟨s, hs, rfl⟩ := hI
  have hcl : closure s = ⨆ a ∈ s, closure ({a} : Set M) := by
    refine le_antisymm ?_ ?_
    · rw [closure_le]
      intro a ha
      exact (le_iSup₂ (f := fun b (_ : b ∈ s) ↦ closure ({b} : Set M)) a ha)
        (mem_closure_of_mem (Set.mem_singleton a))
    · exact iSup₂_le fun a ha ↦ closure_mono (Set.singleton_subset_iff.mpr ha)
  rw [hcl]
  exact IsCompactElement.biSup hs fun a _ ↦ isCompactElement_closure_singleton a

/-- An element of `SemigroupIdeal M` is compact if and only if it is finitely generated. -/
theorem isCompactElement_iff_fg {I : SemigroupIdeal M} :
    IsCompactElement I ↔ I.FG := by
  refine ⟨fun hI ↦ ?_, isCompactElement_of_fg⟩
  have hle : I ≤ sSup (closure '' (Set.singleton '' (I : Set M))) := by
    calc I = ⨆ a ∈ I, closure ({a} : Set M) := (iSup_closure_singleton I).symm
      _ ≤ sSup (closure '' (Set.singleton '' (I : Set M))) := by
        refine iSup₂_le fun a ha ↦ le_sSup ?_
        exact ⟨{a}, ⟨a, ha, rfl⟩, rfl⟩
  obtain ⟨t, ht, hIt⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup I).mp hI _ hle
  have hchoose : ∀ J : t, ∃ a ∈ I, J.val = closure ({a} : Set M) := by
    intro J
    obtain ⟨_, ⟨a, ha, rfl⟩, hJ⟩ := ht J.property
    exact ⟨a, ha, hJ.symm⟩
  choose f hfI hf using hchoose
  refine ⟨Set.range f, Set.finite_range f, le_antisymm ?_ ?_⟩
  · refine hIt.trans (Finset.sup_le fun J hJ ↦ ?_)
    have hJf : J = closure ({f ⟨J, hJ⟩} : Set M) := hf ⟨J, hJ⟩
    rw [id_eq, hJf]
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _))
  · rw [closure_le]
    rintro _ ⟨J, rfl⟩
    exact hfI J

/-- The complete lattice `SemigroupIdeal M` is compactly generated (algebraic). -/
instance instIsCompactlyGenerated : IsCompactlyGenerated (SemigroupIdeal M) where
  exists_isLUB I := by
    refine ⟨(fun a : M ↦ closure ({a} : Set M)) '' (I : Set M), ?_, ?_⟩
    · rintro _ ⟨a, -, rfl⟩
      exact isCompactElement_closure_singleton a
    · rw [isLUB_iff_sSup_eq, sSup_image]
      exact iSup_closure_singleton I

end Mul

/-! ### 2. Monoid Ideals, Krull Coatomicity, and the Non-Units Ideal -/

section Monoid

variable {M : Type*} [Monoid M]

/-- A left ideal of a monoid equals `⊤` if and only if it contains `1`. -/
theorem eq_top_iff_one_mem (I : SemigroupIdeal M) : I = ⊤ ↔ (1 : M) ∈ I := by
  refine ⟨fun h ↦ h ▸ Set.mem_univ 1, fun h1 ↦ le_antisymm le_top fun x _ ↦ ?_⟩
  simpa only [mul_one] using I.mul_mem x h1

/-- A left ideal of a monoid is proper if and only if it does not contain `1`. -/
theorem ne_top_iff_one_notMem (I : SemigroupIdeal M) : I ≠ ⊤ ↔ (1 : M) ∉ I :=
  not_congr (eq_top_iff_one_mem I)

/-- The principal ideal generated by `1` in a monoid is `⊤`. -/
@[simp]
theorem closure_singleton_one : closure ({(1 : M)} : Set M) = ⊤ :=
  (eq_top_iff_one_mem _).mpr (mem_closure_of_mem (Set.mem_singleton 1))

/-- In any monoid, the top ideal `⊤` is a compact element of `SemigroupIdeal M`. -/
theorem isCompactElement_top : IsCompactElement (⊤ : SemigroupIdeal M) := by
  rw [← closure_singleton_one]
  exact isCompactElement_closure_singleton (1 : M)

/-- Krull's theorem for monoid ideals: every proper left ideal of a monoid is contained in a
maximal proper left ideal. -/
instance isCoatomic : IsCoatomic (SemigroupIdeal M) :=
  CompleteLattice.coatomic_of_top_compact isCompactElement_top

/-- A supremum of left ideals in a monoid equals `⊤` if and only if some member equals `⊤`. -/
theorem iSup_eq_top_iff_exists_eq_top {ι : Type*} (I : ι → SemigroupIdeal M) :
    (⨆ i, I i = ⊤) ↔ ∃ i, I i = ⊤ := by
  simp only [eq_top_iff_one_mem, SubMulAction.mem_iSup]

/-- If a supremum of left ideals in a monoid equals `⊤`, then at least one ideal equals `⊤`. -/
theorem exists_mem_of_iSup_eq_top {ι : Type*} (I : ι → SemigroupIdeal M) (h : ⨆ i, I i = ⊤) :
    ∃ i, I i = ⊤ :=
  (iSup_eq_top_iff_exists_eq_top I).mp h

end Monoid

section CommMonoid

/-- In a commutative monoid `M`, the set of non-units forms a (proper) semigroup ideal. -/
@[expose] def nonunitsIdeal (M : Type*) [CommMonoid M] : SemigroupIdeal M where
  carrier := nonunits M
  smul_mem' _ _ hy := mul_mem_nonunits_right hy

variable {M : Type*} [CommMonoid M]

/-- The carrier of `nonunitsIdeal M` is `nonunits M`. -/
@[simp]
theorem coe_nonunitsIdeal : ((nonunitsIdeal M : SemigroupIdeal M) : Set M) = nonunits M :=
  rfl

/-- An element of a commutative monoid belongs to `nonunitsIdeal M` if and only if it is not a
unit. -/
@[simp]
theorem mem_nonunitsIdeal_iff {x : M} : x ∈ nonunitsIdeal M ↔ ¬IsUnit x :=
  Iff.rfl

/-- The non-units ideal of a commutative monoid is always proper. -/
theorem nonunitsIdeal_ne_top : nonunitsIdeal M ≠ ⊤ := by
  rw [ne_top_iff_one_notMem, mem_nonunitsIdeal_iff]
  exact not_not.mpr isUnit_one

/-- An ideal of a commutative monoid is proper if and only if it is contained in `nonunitsIdeal`. -/
theorem le_nonunitsIdeal_iff_ne_top {I : SemigroupIdeal M} :
    I ≤ nonunitsIdeal M ↔ I ≠ ⊤ := by
  refine ⟨fun h htop ↦ nonunitsIdeal_ne_top (le_antisymm le_top (htop ▸ h)), fun h x hx hu ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hu
  apply (ne_top_iff_one_notMem I).mp h
  simpa only [Units.inv_mul] using I.mul_mem (↑u⁻¹ : M) hx

/-- `nonunitsIdeal M` is the greatest element of the set of proper ideals of `M`. -/
theorem isGreatest_proper_nonunitsIdeal :
    IsGreatest {I : SemigroupIdeal M | I ≠ ⊤} (nonunitsIdeal M) :=
  ⟨nonunitsIdeal_ne_top, fun _ hI ↦ le_nonunitsIdeal_iff_ne_top.mpr hI⟩

/-- `nonunitsIdeal M` is a coatom (maximal proper ideal) of `SemigroupIdeal M`; in fact it is the
unique coatom. -/
theorem isCoatom_nonunitsIdeal : IsCoatom (nonunitsIdeal M) := by
  refine ⟨nonunitsIdeal_ne_top, fun J hJ ↦ ?_⟩
  by_contra hne
  exact not_le_of_gt hJ (le_nonunitsIdeal_iff_ne_top.mpr hne)

end CommMonoid

/-! ### 3. Nonempty Ideals, Intersection Stability, and the Semigroup Kernel -/

section CommSemigroup

variable {M : Type*} [CommSemigroup M]

/-- The intersection of two nonempty ideals in a commutative semigroup is nonempty. -/
theorem nonempty_inf {I J : SemigroupIdeal M}
    (hI : (I : Set M).Nonempty) (hJ : (J : Set M).Nonempty) :
    ((I ⊓ J : SemigroupIdeal M) : Set M).Nonempty := by
  obtain ⟨a, ha⟩ := hI
  obtain ⟨b, hb⟩ := hJ
  refine ⟨a * b, ?_, ?_⟩
  · rw [mul_comm]
    exact I.mul_mem b ha
  · exact J.mul_mem a hb

/-- The intersection of a finite nonempty family of nonempty ideals in a commutative semigroup is
nonempty. -/
theorem nonempty_biInf_of_finite {ι : Type*} {s : Set ι} (hs : s.Finite) (hne : s.Nonempty)
    (I : ι → SemigroupIdeal M) (hI : ∀ i ∈ s, (I i : Set M).Nonempty) :
    ((⨅ i ∈ s, I i : SemigroupIdeal M) : Set M).Nonempty := by
  classical
  have hEq : (⨅ i ∈ s, I i) = ⨅ i ∈ hs.toFinset, I i := by
    simp only [hs.mem_toFinset]
  rw [hEq]
  have hne' : hs.toFinset.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, hs.mem_toFinset.mpr hi⟩
  have hI' : ∀ i ∈ hs.toFinset, (I i : Set M).Nonempty := fun i hi ↦
    hI i (hs.mem_toFinset.mp hi)
  generalize hs.toFinset = u at hne' hI' ⊢
  induction u using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne')
  | insert a t hat ih =>
    by_cases htne : t.Nonempty
    · have hIns : (⨅ i ∈ insert a t, I i) = I a ⊓ ⨅ i ∈ t, I i := by
        simp only [Finset.mem_insert, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
      rw [hIns]
      exact nonempty_inf (hI' a (Finset.mem_insert_self a t))
        (ih htne fun i hi ↦ hI' i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp htne]
      simpa using hI' a (Finset.mem_insert_self a t)

end CommSemigroup

section Kernel

variable {M : Type*} [Mul M] [Nonempty M]

/-- Closure of nonempty ideals under arbitrary nonempty intersections is equivalent to the
nonemptiness of the intersection of all nonempty ideals. -/
theorem nonempty_sInf_forall_iff_nonempty_iInf_nonempty :
    (∀ S : Set (SemigroupIdeal M), S.Nonempty → (∀ I ∈ S, (I : Set M).Nonempty) →
        ((sInf S : SemigroupIdeal M) : Set M).Nonempty) ↔
      ((⨅ I : {I : SemigroupIdeal M // (I : Set M).Nonempty}, I.val : SemigroupIdeal M) :
        Set M).Nonempty := by
  constructor
  · intro h
    let S : Set (SemigroupIdeal M) := {I : SemigroupIdeal M | (I : Set M).Nonempty}
    have hSne : S.Nonempty := ⟨⊤, Set.univ_nonempty⟩
    have hEq : (⨅ I : {I : SemigroupIdeal M // (I : Set M).Nonempty}, I.val) = sInf S := by
      refine le_antisymm ?_ ?_
      · exact le_sInf fun I hI ↦ iInf_le (fun J : {J : SemigroupIdeal M // (J : Set M).Nonempty} ↦
          J.val) ⟨I, hI⟩
      · exact le_iInf fun I ↦ sInf_le I.property
    rw [hEq]
    exact h S hSne fun _ hI ↦ hI
  · intro hK S _ hS
    obtain ⟨x, hx⟩ := hK
    refine ⟨x, mem_sInf.mpr fun I hI ↦ ?_⟩
    exact (SubMulAction.mem_iInf.mp hx) ⟨I, hS I hI⟩

/-- Closure of nonempty ideals under arbitrary nonempty intersections is equivalent to the
existence of a least nonempty ideal (the semigroup kernel). -/
theorem nonempty_sInf_forall_iff_exists_least_nonempty :
    (∀ S : Set (SemigroupIdeal M), S.Nonempty → (∀ I ∈ S, (I : Set M).Nonempty) →
        ((sInf S : SemigroupIdeal M) : Set M).Nonempty) ↔
      ∃ K : SemigroupIdeal M, (K : Set M).Nonempty ∧
        ∀ I : SemigroupIdeal M, (I : Set M).Nonempty → K ≤ I := by
  rw [nonempty_sInf_forall_iff_nonempty_iInf_nonempty]
  constructor
  · intro hK
    refine ⟨⨅ I : {I : SemigroupIdeal M // (I : Set M).Nonempty}, I.val, hK, fun I hI ↦ ?_⟩
    exact iInf_le (fun J : {J : SemigroupIdeal M // (J : Set M).Nonempty} ↦ J.val) ⟨I, hI⟩
  · rintro ⟨K, ⟨x, hx⟩, hKmin⟩
    exact ⟨x, SubMulAction.mem_iInf.mpr fun I ↦ hKmin I.val I.property hx⟩

end Kernel

section MonoidWithZero

variable {M : Type*} [MonoidWithZero M]

/-- Every nonempty left ideal of a monoid with zero contains `0`. -/
theorem zero_mem_of_nonempty {I : SemigroupIdeal M} (hI : (I : Set M).Nonempty) :
    (0 : M) ∈ I := by
  obtain ⟨a, ha⟩ := hI
  simpa only [zero_mul] using I.mul_mem 0 ha

/-- In a monoid with zero, `closure {0}` is contained in every nonempty left ideal. -/
theorem closure_singleton_zero_le_of_nonempty {I : SemigroupIdeal M} (hI : (I : Set M).Nonempty) :
    closure ({(0 : M)} : Set M) ≤ I :=
  closure_singleton_le_iff.mpr (zero_mem_of_nonempty hI)

/-- In a monoid with zero, every family of nonempty left ideals has nonempty intersection. -/
theorem nonempty_sInf_of_monoidWithZero {S : Set (SemigroupIdeal M)}
    (hS : ∀ I ∈ S, (I : Set M).Nonempty) :
    ((sInf S : SemigroupIdeal M) : Set M).Nonempty :=
  ⟨0, mem_sInf.mpr fun I hI ↦ zero_mem_of_nonempty (hS I hI)⟩

end MonoidWithZero

/-! ### 4. Concrete Positive and Negative Witnesses -/

/-- Positive witness: in `(ℕ, *, 1, 0)`, every family of nonempty semigroup ideals has nonempty
intersection (containing `0`). -/
theorem nat_nonempty_sInf {S : Set (SemigroupIdeal ℕ)}
    (hS : ∀ I ∈ S, (I : Set ℕ).Nonempty) :
    ((sInf S : SemigroupIdeal ℕ) : Set ℕ).Nonempty :=
  nonempty_sInf_of_monoidWithZero hS

/-- Positive witness: the non-units ideal of `(ℕ, *, 1)` is nonempty (containing `2`), hence a
nontrivial maximal proper ideal. -/
theorem nat_nonunitsIdeal_nonempty : ((nonunitsIdeal ℕ : SemigroupIdeal ℕ) : Set ℕ).Nonempty := by
  refine ⟨2, ?_⟩
  rw [SetLike.mem_coe, mem_nonunitsIdeal_iff, Nat.isUnit_iff]
  decide

/-- Negative witness: in the commutative monoid `Multiplicative ℕ`, the principal ideals generated
by `Multiplicative.ofAdd n` are all nonempty, yet their intersection is `⊥` (empty). -/
theorem multiplicativeNat_iInf_eq_bot :
    (⨅ n : ℕ, closure ({Multiplicative.ofAdd n} : Set (Multiplicative ℕ))) = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [SubMulAction.mem_iInf] at hx
  have hmem := hx (Multiplicative.toAdd x + 1)
  rw [mem_closure''] at hmem
  obtain ⟨y, z, hz, hyz⟩ := hmem
  rw [Set.mem_singleton_iff] at hz
  subst hz
  have hadd : Multiplicative.toAdd y + (Multiplicative.toAdd x + 1) = Multiplicative.toAdd x := by
    have htoAdd := congrArg Multiplicative.toAdd hyz
    simpa only [toAdd_mul, toAdd_ofAdd] using htoAdd
  omega

/-- Negative witness: the commutative monoid `Multiplicative ℕ` admits no least nonempty ideal, so
its nonempty ideals are not closed under arbitrary intersections. -/
theorem multiplicativeNat_not_exists_least_nonempty :
    ¬ ∃ K : SemigroupIdeal (Multiplicative ℕ), (K : Set (Multiplicative ℕ)).Nonempty ∧
      ∀ I : SemigroupIdeal (Multiplicative ℕ), (I : Set (Multiplicative ℕ)).Nonempty → K ≤ I := by
  rintro ⟨K, ⟨x, hx⟩, hKmin⟩
  have hle : K ≤ ⨅ n : ℕ, closure ({Multiplicative.ofAdd n} : Set (Multiplicative ℕ)) :=
    le_iInf fun n ↦ hKmin _ ⟨Multiplicative.ofAdd n, mem_closure_of_mem (Set.mem_singleton _)⟩
  rw [multiplicativeNat_iInf_eq_bot] at hle
  exact hle hx

end SemigroupIdeal
