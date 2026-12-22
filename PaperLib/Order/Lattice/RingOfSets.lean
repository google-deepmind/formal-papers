/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Lattice.Pi
public import PaperLib.Order.Lattice.ForbiddenSublattice

import PaperLib.Logic.NonClassical.ModalAlgebra

/-!
# Stone–Birkhoff Ring-of-Sets Representation and Non-Empty Finite Distributivity

This module develops the Stone–Birkhoff representation of arbitrary (not necessarily bounded)
distributive lattices as rings of sets — that is, sublattices of power sets `Set X` — together with
finite distributive laws for non-empty indexed meets and joins in unbounded distributive lattices.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `DistribLattice.toRingOfSetsHom`: canonical lattice homomorphism from a distributive lattice `L`
  into the power-set lattice `Set {P : Order.PFilter L // P.IsPrime}`, sending `a : L` to
  `{P | a ∈ P.1}`.
- `DistribLattice.primeFilterSublattice`: the canonical prime-filter ring of sets
  `Sublattice (Set {P : Order.PFilter L // P.IsPrime})` obtained as the range of
  `DistribLattice.toRingOfSetsHom L`.
- `DistribLattice.orderIsoPrimeFilterSublattice`: canonical order isomorphism
  `L ≃o DistribLattice.primeFilterSublattice L`.

## Main results

- `Finset.inf'_sup'`, `Finset.inf'_sup'_const`, `Finset.sup'_inf'`, `Finset.sup'_inf'_const`:
  dependent and constant-fiber non-empty finite distributivity of `Finset.inf'` and
  `Finset.sup'` in an arbitrary `DistribLattice` without `BoundedOrder` hypotheses.
- `DistribLattice.toRingOfSetsHom_le_iff`, `DistribLattice.toRingOfSetsHom_injective`,
  `DistribLattice.toRingOfSetsHom_bot`, `DistribLattice.toRingOfSetsHom_top`: order reflection,
  injectivity, and preservation of optional bounds for `DistribLattice.toRingOfSetsHom`.
- `Order.isDistribLattice_iff_exists_sublattice_set`: Stone–Birkhoff theorem characterizing
  distributive lattices as those lattices order-isomorphic to a sublattice of `Set X`.
- `Order.isDistribLattice_int`, `Order.nonempty_int_orderIso_primeFilterSublattice`,
  `Order.not_exists_sublattice_set_pentagonN5`: concrete unbounded positive (`ℤ`) and non-modular
  negative (`PentagonN5`) witnesses.

## References

- Garrett Birkhoff, *Rings of sets*, Duke Math. J. **3** (1937), 443–454,
  `doi:10.1215/s0012-7094-37-00334-x`.
- Marshall H. Stone, *Topological representations of distributive lattices and Brouwerian logics*,
  Časopis pro pěstování matematiky a fysiky **67** (1938), 1–25,
  `doi:10.21136/cpmf.1938.124080`.
- Garrett Birkhoff, *Lattice Theory*, AMS Colloquium Publications **25**, American Mathematical
  Society, 1940 (3rd ed., 1967), `doi:10.1090/coll/025`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order* (2nd ed.), Cambridge
  University Press, New York, 2002, ISBN `0-521-78451-4`, `doi:10.1017/cbo9780511809088`,
  MR1902334.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011, ISBN `978-3-0348-0018-1`,
  `doi:10.1007/978-3-0348-0018-1`, MR2768581.
* Robert Ghrist, Julian Gould, Miguel Lopez, *Lattice-Valued Bottleneck Duality*,
  arXiv:2410.00315 (2024) (source licensed under CC BY 4.0).

## Tags

distributive lattice, ring of sets, Stone-Birkhoff representation, prime filter,
finite distributivity
-/

public section

open PaperLib (IsDistribLattice)

/-! ### 1. Non-Empty Finite Distributivity in Unbounded Distributive Lattices -/

namespace Finset

section NonemptyDistrib

variable {α ι κ : Type*} [DistribLattice α] [DecidableEq ι]

private lemma attach_insert_inf' {β : Type*} [SemilatticeInf β] {i₀ : ι} {s : Finset ι}
    (hs' : s.Nonempty) (u : {x // x ∈ insert i₀ s} → β) :
    ((insert i₀ s).attach.inf' (insert_nonempty i₀ s).attach u) =
      u ⟨i₀, mem_insert_self i₀ s⟩ ⊓
        s.attach.inf' hs'.attach fun j ↦ u ⟨j.val, mem_insert_of_mem j.property⟩ := by
  refine le_antisymm ?_ ?_
  · exact le_inf (inf'_le _ (mem_attach _ ⟨i₀, mem_insert_self i₀ s⟩))
      (le_inf' hs'.attach _ fun j _ ↦
        inf'_le _ (mem_attach _ ⟨j.val, mem_insert_of_mem j.property⟩))
  · refine le_inf' (insert_nonempty i₀ s).attach _ fun x _ ↦ ?_
    rcases mem_insert.mp x.property with hxi | hxs
    · have hx : x = ⟨i₀, mem_insert_self i₀ s⟩ := Subtype.ext hxi
      rw [hx]
      exact inf_le_left
    · have hx : x = ⟨x.val, mem_insert_of_mem hxs⟩ := Subtype.ext rfl
      rw [hx]
      exact inf_le_of_right_le
        (inf'_le (f := fun j : {x // x ∈ s} ↦ u ⟨j.val, mem_insert_of_mem j.property⟩)
          (mem_attach s ⟨x.val, hxs⟩))

/-- Non-empty finite distributivity of `Finset.inf'` over `Finset.sup'` in a (not necessarily
bounded) distributive lattice: for a non-empty index finset `s : Finset ι` and non-empty fiber
finsets `t i` (`i ∈ s`), the meet over `i ∈ s` of the joins over `j ∈ t i` equals the join over
choice functions `g ∈ s.pi t` of the meets `⨅ i ∈ s, f i (g i hi)`. -/
theorem inf'_sup' {κ : ι → Type*} {s : Finset ι} (hs : s.Nonempty) {t : ∀ i, Finset (κ i)}
    (ht : ∀ i ∈ s, (t i).Nonempty) (f : ∀ i, κ i → α) :
    (s.attach.inf' hs.attach fun i ↦ (t i.val).sup' (ht i.val i.property) (f i.val)) =
      (s.pi t).sup' (Finset.pi_nonempty.mpr ht) fun g ↦
        s.attach.inf' hs.attach fun i ↦ f i.val (g i.val i.property) := by
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert i₀ s hi₀ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · -- Step 1: Base case when `insert i₀ s = {i₀}` is a singleton.
      have hattach : (insert i₀ (∅ : Finset ι)).attach = {⟨i₀, mem_insert_self i₀ ∅⟩} := by
        ext ⟨j, hj⟩
        simp only [mem_attach, mem_singleton, Subtype.mk.injEq, true_iff]
        simpa using hj
      refine eq_of_forall_ge_iff fun c ↦ ?_
      simp only [hattach, inf'_singleton, sup'_le_iff, mem_pi]
      refine ⟨fun h g hg ↦ h (g i₀ (mem_insert_self i₀ ∅)) (hg i₀ (mem_insert_self i₀ ∅)),
        fun h b hb ↦
          h (fun j hj ↦ cast (congrArg κ (by simpa using hj : j = i₀).symm) b)
            (fun j hj ↦ by
              have hji : j = i₀ := by simpa using hj
              subst hji
              exact hb)⟩
    · -- Step 2: Inductive step when `s` is nonempty, splitting `i₀` off via `sup'_inf_sup'`.
      have ht₀ : (t i₀).Nonempty := ht i₀ (mem_insert_self i₀ s)
      have hts : ∀ j ∈ s, (t j).Nonempty := fun j hj ↦ ht j (mem_insert_of_mem hj)
      rw [attach_insert_inf' hs', ih hs' hts, sup'_inf_sup']
      refine eq_of_forall_ge_iff fun c ↦ ?_
      simp only [sup'_le_iff, mem_product, mem_pi, and_imp, Prod.forall]
      refine ⟨fun h g hg ↦ by
          rw [attach_insert_inf' hs']
          exact h (g i₀ (mem_insert_self i₀ s)) (fun j hj ↦ g j (mem_insert_of_mem hj))
            (hg i₀ (mem_insert_self i₀ s)) (fun j hj ↦ hg j (mem_insert_of_mem hj)),
        fun h a g ha hg ↦ ?_⟩
      let g' : ∀ j ∈ insert i₀ s, κ j := fun j hj ↦
        if hji : j = i₀ then cast (congrArg κ hji.symm) a
        else g j (mem_of_mem_insert_of_ne hj hji)
      have hg' : ∀ j (hj : j ∈ insert i₀ s), g' j hj ∈ t j := by
        intro j hj
        rcases mem_insert.mp hj with rfl | hjs
        · simpa [g'] using ha
        · simp [g', ne_of_mem_of_not_mem hjs hi₀, hg j hjs]
      have hstep := h g' hg'
      rw [attach_insert_inf' hs'] at hstep
      have hhead : f i₀ (g' i₀ (mem_insert_self i₀ s)) = f i₀ a := by simp [g']
      have htail :
          (s.attach.inf' hs'.attach fun j ↦ f j.val (g' j.val (mem_insert_of_mem j.property))) =
            s.attach.inf' hs'.attach fun j ↦ f j.val (g j.val j.property) := by
        refine inf'_congr _ rfl fun j _ ↦ ?_
        simp [g', ne_of_mem_of_not_mem j.property hi₀]
      rwa [hhead, htail] at hstep

/-- Non-dependent specialization of `Finset.inf'_sup'` for a constant fiber finset `t : Finset κ`
in a (not necessarily bounded) distributive lattice. -/
theorem inf'_sup'_const {s : Finset ι} (hs : s.Nonempty) {t : Finset κ} (ht : t.Nonempty)
    (f : ι → κ → α) :
    (s.inf' hs fun i ↦ t.sup' ht (f i)) =
      (s.pi fun _ ↦ t).sup' (Finset.pi_nonempty.mpr fun _ _ ↦ ht) fun g ↦
        s.attach.inf' hs.attach fun i ↦ f i.val (g i.val i.property) := by
  have hattach :
      (s.inf' hs fun i ↦ t.sup' ht (f i)) =
        s.attach.inf' hs.attach fun i ↦ t.sup' ht (f i.val) :=
    le_antisymm
      (le_inf' hs.attach _ fun i _ ↦ inf'_le _ i.property)
      (le_inf' hs _ fun i hi ↦
        inf'_le (s := s.attach) (f := fun j ↦ t.sup' ht (f j.val)) (mem_attach s ⟨i, hi⟩))
  rw [hattach]
  exact inf'_sup' hs (fun _ _ ↦ ht) f

/-- Non-empty finite distributivity of `Finset.sup'` over `Finset.inf'` in a (not necessarily
bounded) distributive lattice, dual to `Finset.inf'_sup'`. -/
theorem sup'_inf' {κ : ι → Type*} {s : Finset ι} (hs : s.Nonempty) {t : ∀ i, Finset (κ i)}
    (ht : ∀ i ∈ s, (t i).Nonempty) (f : ∀ i, κ i → α) :
    (s.attach.sup' hs.attach fun i ↦ (t i.val).inf' (ht i.val i.property) (f i.val)) =
      (s.pi t).inf' (Finset.pi_nonempty.mpr ht) fun g ↦
        s.attach.sup' hs.attach fun i ↦ f i.val (g i.val i.property) :=
  @inf'_sup' αᵒᵈ ι _ _ κ s hs t ht f

/-- Non-dependent specialization of `Finset.sup'_inf'` for a constant fiber finset `t : Finset κ`
in a (not necessarily bounded) distributive lattice. -/
theorem sup'_inf'_const {s : Finset ι} (hs : s.Nonempty) {t : Finset κ} (ht : t.Nonempty)
    (f : ι → κ → α) :
    (s.sup' hs fun i ↦ t.inf' ht (f i)) =
      (s.pi fun _ ↦ t).inf' (Finset.pi_nonempty.mpr fun _ _ ↦ ht) fun g ↦
        s.attach.sup' hs.attach fun i ↦ f i.val (g i.val i.property) :=
  @inf'_sup'_const αᵒᵈ ι κ _ _ s hs t ht f

end NonemptyDistrib

end Finset

/-! ### 2. Canonical Ring-of-Sets Representation via Prime Order Filters -/

namespace DistribLattice

universe u

section Representation

variable (L : Type u) [DistribLattice L]

/-- The Stone–Birkhoff lattice homomorphism from a distributive lattice `L` into the power-set
lattice `Set {P : Order.PFilter L // P.IsPrime}`, sending `a : L` to `{P | a ∈ P.1}`. -/
def toRingOfSetsHom : LatticeHom L (Set {P : Order.PFilter L // P.IsPrime}) where
  toFun a := {P : {P : Order.PFilter L // P.IsPrime} | a ∈ P.val}
  map_sup' a b := by
    ext P
    exact @Order.PFilter.sup_mem_iff L _ P.val P.property a b
  map_inf' a b := by
    ext P
    exact P.val.inf_mem_iff

/-- Functional characterization of `DistribLattice.toRingOfSetsHom`. -/
theorem toRingOfSetsHom_def :
    ⇑(toRingOfSetsHom L) = fun a : L ↦ {P : {P : Order.PFilter L // P.IsPrime} | a ∈ P.val} := by
  rfl

/-- Pointwise evaluation formula for `DistribLattice.toRingOfSetsHom`. -/
theorem toRingOfSetsHom_apply (a : L) :
    toRingOfSetsHom L a = {P : {P : Order.PFilter L // P.IsPrime} | a ∈ P.val} := by
  rfl

variable {L}

/-- Membership characterization for the Stone–Birkhoff set image `toRingOfSetsHom L a`. -/
@[simp, grind =]
theorem mem_toRingOfSetsHom_iff {a : L} {P : {P : Order.PFilter L // P.IsPrime}} :
    P ∈ toRingOfSetsHom L a ↔ a ∈ P.val := by
  rfl

/-- The prime-filter set map reflects and preserves order: `toRingOfSetsHom L a ≤
toRingOfSetsHom L b` iff `a ≤ b`. -/
@[simp]
theorem toRingOfSetsHom_le_iff {a b : L} :
    toRingOfSetsHom L a ≤ toRingOfSetsHom L b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun hab P ha ↦ ?_⟩
  · by_contra hab
    obtain ⟨P, hP, ha, hb⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hab
    have ha' : (⟨P, hP⟩ : {P : Order.PFilter L // P.IsPrime}) ∈ toRingOfSetsHom L a :=
      mem_toRingOfSetsHom_iff.mpr ha
    exact hb (mem_toRingOfSetsHom_iff.mp (h ha'))
  · exact mem_toRingOfSetsHom_iff.mpr (P.val.mem_of_le hab (mem_toRingOfSetsHom_iff.mp ha))

variable (L)

/-- In a distributive lattice `L`, the prime-filter representation `toRingOfSetsHom L` is
injective. -/
theorem toRingOfSetsHom_injective : Function.Injective (toRingOfSetsHom L) :=
  fun _ _ h ↦ le_antisymm (toRingOfSetsHom_le_iff.mp h.le) (toRingOfSetsHom_le_iff.mp h.ge)

/-- In a distributive lattice `M` with a least element `⊥`, `toRingOfSetsHom M ⊥ = ∅`. -/
@[simp]
theorem toRingOfSetsHom_bot {M : Type u} [DistribLattice M] [OrderBot M] :
    toRingOfSetsHom M ⊥ = ∅ := by
  ext P
  simp only [mem_toRingOfSetsHom_iff, Set.mem_empty_iff_false, iff_false]
  exact @Order.PFilter.bot_notMem M _ _ P.val P.property

/-- In a distributive lattice `M` with a greatest element `⊤`, `toRingOfSetsHom M ⊤ = Set.univ`. -/
@[simp]
theorem toRingOfSetsHom_top {M : Type u} [DistribLattice M] [OrderTop M] :
    toRingOfSetsHom M ⊤ = Set.univ := by
  ext P
  simp only [mem_toRingOfSetsHom_iff, Set.mem_univ, iff_true]
  exact P.val.top_mem

/-- The canonical ring of sets (sublattice of `Set {P : Order.PFilter L // P.IsPrime}`)
representing a distributive lattice `L`, defined as the range of `toRingOfSetsHom L`. -/
def primeFilterSublattice : Sublattice (Set {P : Order.PFilter L // P.IsPrime}) :=
  Sublattice.LatticeHom.range (toRingOfSetsHom L)

/-- The underlying set of `primeFilterSublattice L` equals `Set.range (toRingOfSetsHom L)`. -/
@[simp]
theorem coe_primeFilterSublattice :
    (primeFilterSublattice L : Set (Set {P : Order.PFilter L // P.IsPrime})) =
      Set.range (toRingOfSetsHom L) := by
  rfl

/-- Membership characterization for the canonical ring of sets `primeFilterSublattice M`. -/
@[simp, grind =]
theorem mem_primeFilterSublattice_iff {M : Type u} [DistribLattice M]
    {U : Set {P : Order.PFilter M // P.IsPrime}} :
    U ∈ primeFilterSublattice M ↔ ∃ a : M, toRingOfSetsHom M a = U := by
  rw [← SetLike.mem_coe, coe_primeFilterSublattice, Set.mem_range]

/-- Canonical order isomorphism from a distributive lattice `L` onto the ring of sets
`primeFilterSublattice L ⊆ Set {P : Order.PFilter L // P.IsPrime}`. -/
noncomputable def orderIsoPrimeFilterSublattice : L ≃o primeFilterSublattice L :=
  OrderIso.ofRelIsoLT
    { toEquiv := Equiv.ofBijective
        (fun a : L ↦ (⟨toRingOfSetsHom L a, mem_primeFilterSublattice_iff.mpr ⟨a, rfl⟩⟩ :
          primeFilterSublattice L))
        ⟨fun _ _ h ↦ toRingOfSetsHom_injective L (Subtype.ext_iff.mp h),
          fun ⟨_, hU⟩ ↦
            let ⟨a, ha⟩ := mem_primeFilterSublattice_iff.mp hU
            ⟨a, Subtype.ext ha⟩⟩
      map_rel_iff' := fun {a b} ↦ by
        change (⟨toRingOfSetsHom L a, _⟩ : primeFilterSublattice L) <
            ⟨toRingOfSetsHom L b, _⟩ ↔ a < b
        rw [Subtype.mk_lt_mk, lt_iff_le_not_ge, lt_iff_le_not_ge,
          toRingOfSetsHom_le_iff, toRingOfSetsHom_le_iff] }

/-- Set coercion of `orderIsoPrimeFilterSublattice L a` equals `toRingOfSetsHom L a`. -/
@[simp]
theorem coe_orderIsoPrimeFilterSublattice_apply (a : L) :
    ((orderIsoPrimeFilterSublattice L a : primeFilterSublattice L) :
      Set {P : Order.PFilter L // P.IsPrime}) = toRingOfSetsHom L a := by
  rfl

/-- Inverse evaluation `(orderIsoPrimeFilterSublattice L).symm` recovers `a` from the image
of `toRingOfSetsHom L a`. -/
@[simp]
theorem orderIsoPrimeFilterSublattice_symm_apply (a : L) :
    (orderIsoPrimeFilterSublattice L).symm
      ⟨toRingOfSetsHom L a, mem_primeFilterSublattice_iff.mpr ⟨a, rfl⟩⟩ = a := by
  have h :
      (⟨toRingOfSetsHom L a, mem_primeFilterSublattice_iff.mpr ⟨a, rfl⟩⟩ :
        primeFilterSublattice L) = orderIsoPrimeFilterSublattice L a :=
    Subtype.ext (coe_orderIsoPrimeFilterSublattice_apply L a).symm
  rw [h, OrderIso.symm_apply_apply]

/-- Applying `toRingOfSetsHom L` after `(orderIsoPrimeFilterSublattice L).symm` recovers the
underlying set of `U : primeFilterSublattice L`. -/
@[simp]
theorem orderIsoPrimeFilterSublattice_apply_symm_apply (U : primeFilterSublattice L) :
    toRingOfSetsHom L ((orderIsoPrimeFilterSublattice L).symm U) =
      (U : Set {P : Order.PFilter L // P.IsPrime}) := by
  rw [← coe_orderIsoPrimeFilterSublattice_apply, OrderIso.apply_symm_apply]

end Representation

end DistribLattice

/-! ### 3. Stone–Birkhoff Characterization and Non-Vacuity Benchmarks -/

namespace Order

universe u

/-- **Stone–Birkhoff Ring-of-Sets Representation Theorem**: an arbitrary lattice `L : Type u` is
distributive if and only if it is order-isomorphic to a sublattice (ring of sets) of the power-set
lattice `Set X` for some carrier `X : Type u`. -/
theorem isDistribLattice_iff_exists_sublattice_set {L : Type u} [Lattice L] :
    IsDistribLattice L ↔ ∃ (X : Type u) (R : Sublattice (Set X)), Nonempty (L ≃o R) := by
  constructor
  · intro hL
    let _ : DistribLattice L := @IsDistribLattice.toDistribLattice L _ hL
    exact ⟨{P : Order.PFilter L // P.IsPrime}, DistribLattice.primeFilterSublattice L,
      ⟨DistribLattice.orderIsoPrimeFilterSublattice L⟩⟩
  · rintro ⟨X, R, ⟨e⟩⟩
    exact PaperLib.OrderIso.isDistribLattice e.symm

/-- Concrete unbounded positive witness: the unbounded chain `ℤ` satisfies `IsDistribLattice ℤ`. -/
theorem isDistribLattice_int : IsDistribLattice ℤ :=
  inferInstance

/-- Concrete unbounded ring-of-sets witness: `ℤ` is order-isomorphic to its prime-filter ring of
sets `DistribLattice.primeFilterSublattice ℤ`. -/
theorem nonempty_int_orderIso_primeFilterSublattice :
    Nonempty (ℤ ≃o DistribLattice.primeFilterSublattice ℤ) :=
  ⟨DistribLattice.orderIsoPrimeFilterSublattice ℤ⟩

/-- Concrete negative witness: the five-element non-modular pentagon lattice `PentagonN5` admits no
order isomorphism onto any ring of sets `Sublattice (Set X)`. -/
theorem not_exists_sublattice_set_pentagonN5 :
    ¬ ∃ (X : Type u) (R : Sublattice (Set X)), Nonempty (PentagonN5 ≃o R) := by
  rintro ⟨X, R, ⟨e⟩⟩
  exact PentagonN5.not_isDistribLattice (PaperLib.OrderIso.isDistribLattice e.symm)

end Order
