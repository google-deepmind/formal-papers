/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Frame.Regular
public import PaperLib.Order.Lattice.PrimeLattice.Basic
public import PaperLib.Order.CompleteLattice.WedgeBelow

import PaperLib.Topology.Order.ScottLawson

/-!
# Completely Distributive Lattices, Prime-Continuity, and the Hofmann--Lawson Lemma

This module builds on Raney's wedge-below relation `PaperLib.Order.WedgeBelow` ($\triangleleft$,
imported from `PaperLib.Order.CompleteLattice.WedgeBelow`) to formalize prime-continuous complete
lattices `PaperLib.Order.IsPrimeContinuous`, bridge `PaperLib.Order.WedgeBelow` to `Order.WayBelow`
and join-prime elements, develop the sup-prime density predicate
`PaperLib.Order.HasEnoughSupPrimes` alongside the `sInf` characterization of
`PaperLib.Order.HasEnoughInfPrimes` (reused from `PaperLib.Order.Lattice.PrimeLattice.Basic`),
prove filter/ideal characterizations of `InfPrime` and `SupPrime`, establish the Hofmann--Lawson
lemma producing enough meet-primes (and dually enough join-primes) from continuity and
distributivity, and assemble the
four-way characterization `PaperLib.Order.completelyDistribLattice_tfae` of completely distributive
lattices together with concrete `[Nontrivial]` separating witnesses (including `PaperLib.Order.M3`
from `PaperLib.Order.CompleteLattice.WedgeBelow`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Order.IsPrimeContinuous`: prime-continuous complete lattices
  (`x = sSup {y | WedgeBelow y x}`).
- `PaperLib.Order.completelyDistribLatticeOfIsPrimeContinuous`: canonical
  `CompletelyDistribLattice` structure on a prime-continuous complete lattice.
- `PaperLib.Order.HasEnoughSupPrimes`: complete lattices in which every element is the supremum of
  the join-prime (`SupPrime`) elements below it.

## Main results

- `PaperLib.Order.WedgeBelow.wayBelow`, `PaperLib.Order.wedgeBelow_of_supPrime_of_wayBelow`:
  bridges between `PaperLib.Order.WedgeBelow`, `Order.WayBelow`, and join-prime elements in a
  complete lattice.
- `PaperLib.Order.isPrimeContinuous_def`, `PaperLib.Order.isPrimeContinuous_iff`,
  `PaperLib.Order.sSup_wedgeBelow_eq_of_isPrimeContinuous`,
  `PaperLib.Order.instIsPrimeContinuousOfCompletelyDistribLattice`,
  `PaperLib.Order.isPrimeContinuous_iff_nonempty_completelyDistribLattice`,
  `PaperLib.Order.isPrimeContinuous_iff_iInf_iSup_eq`: API and Raney characterizations equating
  prime-continuity with `CompletelyDistribLattice`.
- `PaperLib.Order.hasEnoughSupPrimes_def`, `PaperLib.Order.hasEnoughSupPrimes_iff`,
  `PaperLib.Order.hasEnoughSupPrimes_iff_forall_not_le`,
  `PaperLib.Order.hasEnoughInfPrimes_iff_sInf`, `PaperLib.Order.hasEnoughInfPrimes_orderDual_iff`,
  `PaperLib.Order.hasEnoughSupPrimes_orderDual_iff`, `PaperLib.Order.infPrime_iff_compl_Iic_filter`,
  `PaperLib.Order.supPrime_iff_compl_Ici_ideal`, `PaperLib.Order.sSup_bot_or_supPrime_eq`:
  sup-prime and inf-prime density, order-dual bridges, filter/ideal characterizations of primes, and
  bottom-absorption for sup-prime joins.
- `PaperLib.Order.hasEnoughInfPrimes_of_isContinuousPreorder_distrib`,
  `PaperLib.Order.hasEnoughInfPrimes_of_isContinuousPreorder_frame`,
  `PaperLib.Order.hasEnoughSupPrimes_of_isContinuousPreorder_dual_distrib`,
  `PaperLib.Order.hasEnoughSupPrimes_of_isContinuousPreorder_dual_frame`: the Hofmann--Lawson lemma
  and its dual.
- `PaperLib.Order.isContinuousPreorder_of_isPrimeContinuous`,
  `PaperLib.Order.isPrimeContinuous_of_isContinuousPreorder_hasEnoughSupPrimes`,
  `PaperLib.Order.completelyDistribLattice_tfae`,
  `PaperLib.Order.completelyDistribLattice_tfae_of_frame`,
  `PaperLib.Order.isPrimeContinuous_iff_isContinuous_and_dual`: the GHK four-way characterization of
  completely distributive lattices and its frame specialization.
- `PaperLib.Order.isPrimeContinuous_bool`, `PaperLib.Order.isPrimeContinuous_set_nat`,
  `PaperLib.Order.M3.isContinuousPreorder`, `PaperLib.Order.M3.isContinuousPreorder_dual`,
  `PaperLib.Order.M3.not_distrib`, `PaperLib.Order.M3.not_isPrimeContinuous`,
  `PaperLib.Order.M3.not_hasEnoughSupPrimes`: positive `[Nontrivial]` witnesses on `Bool` and
  `Set ℕ`, and negative sharpness witnesses on `PaperLib.Order.M3`.

## References

- G. N. Raney, *Completely distributive complete lattices*, Proc. Amer. Math. Soc. **3** (1952),
  677–680, `doi:10.1090/s0002-9939-1952-0052392-3`.
- G. N. Raney, *Tight Galois connections and complete distributivity*, Trans. Amer. Math. Soc.
  **97** (1960), 418–426, `doi:10.1090/s0002-9947-1960-0120171-3`.
- K. H. Hofmann and J. D. Lawson, *The spectral theory of distributive continuous lattices*,
  Trans. Amer. Math. Soc. **246** (1978), 285–310, `doi:10.1090/s0002-9947-1978-0515540-7`.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  `doi:10.1007/978-3-642-67678-9`, `ISBN 3-540-10111-X`, `MR614752`.
- J. Picado and A. Pultr, *Frames and Locales: Topology Without Points*, Frontiers in
  Mathematics, Birkhäuser, Basel, 2011, `doi:10.1007/978-3-0348-0154-6`,
  `ISBN 978-3-0348-0153-9`.
* Yinglong Song, Jinbo Yang, *Strongly Continuous Domains*, arXiv:2211.07163 (2022) (source
  licensed under CC BY 4.0).

## Tags

completely distributive lattice, prime-continuous lattice, wedge-below, way-below, Hofmann-Lawson
-/

public section

universe u

open OrderDual Set Order

namespace PaperLib.Order

/-! ### Way-below and co-prime bridges for `PaperLib.Order.WedgeBelow` and prime-continuity -/

section WedgeBelowBridges

variable {L : Type*} [CompleteLattice L]

/-- In any complete lattice, `PaperLib.Order.WedgeBelow x y` implies `Order.WayBelow x y`. -/
theorem WedgeBelow.wayBelow {x y : L} (h : WedgeBelow x y) : WayBelow x y :=
  wayBelow_iff_sSup.mpr fun S _ _ hyS ↦ h S hyS

/-- For a join-prime (`SupPrime`) element `p` of a complete lattice, `Order.WayBelow p x` implies
`PaperLib.Order.WedgeBelow p x`. -/
theorem wedgeBelow_of_supPrime_of_wayBelow {p x : L} (hp : SupPrime p)
    (hpx : WayBelow p x) : WedgeBelow p x := by
  classical
  intro S hxS
  let D : Set L := {u : L | ∃ F : Finset L, (F : Set L) ⊆ S ∧ u = F.sup id}
  have hDne : D.Nonempty := ⟨⊥, ∅, by simp, by simp⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    refine ⟨(F₁ ∪ F₂).sup id, ⟨F₁ ∪ F₂, ?_, rfl⟩,
      Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
    rw [Finset.coe_union]
    exact union_subset hF₁ hF₂
  have hxD : x ≤ sSup D := by
    refine hxS.trans (sSup_le fun s hs ↦ le_sSup ?_)
    exact ⟨{s}, by simpa using hs, by simp⟩
  obtain ⟨_, ⟨F, hFS, rfl⟩, hpF⟩ := (wayBelow_iff_sSup.mp hpx) hDne hDdir hxD
  obtain ⟨s, hsF, hps⟩ := hp.le_finset_sup.mp hpF
  exact ⟨s, hFS hsF, hps⟩

end WedgeBelowBridges

section PrimeContinuous

/-- A complete lattice `L` is *prime-continuous* (equivalently, satisfies Raney's wedge-below
approximation property) if every element `x : L` is the supremum of
`{y : L | PaperLib.Order.WedgeBelow y x}`. -/
class IsPrimeContinuous (L : Type*) [CompleteLattice L] : Prop where
  /-- Every element equals the join of all elements wedge-below it. -/
  eq_sSup_wedgeBelow : ∀ x : L, x = sSup {y : L | WedgeBelow y x}

/-- Definitional unfolding of `PaperLib.Order.IsPrimeContinuous`. -/
theorem isPrimeContinuous_def (L : Type*) [CompleteLattice L] :
    IsPrimeContinuous L ↔ ∀ x : L, x = sSup {y : L | WedgeBelow y x} :=
  ⟨fun h ↦ h.eq_sSup_wedgeBelow, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `PaperLib.Order.IsPrimeContinuous`. -/
@[grind =]
theorem isPrimeContinuous_iff {L : Type*} [CompleteLattice L] :
    IsPrimeContinuous L ↔ ∀ x : L, x = sSup {y : L | WedgeBelow y x} :=
  isPrimeContinuous_def L

/-- In a prime-continuous complete lattice, every element equals the supremum of its wedge-below
approximants. -/
theorem sSup_wedgeBelow_eq_of_isPrimeContinuous {L : Type*} [CompleteLattice L]
    [IsPrimeContinuous L] (x : L) :
    sSup {y : L | WedgeBelow y x} = x :=
  (IsPrimeContinuous.eq_sSup_wedgeBelow x).symm

/-- **Raney's Theorem (sufficiency)**: every prime-continuous complete lattice is completely
distributive, with the same underlying `CompleteLattice` structure. -/
@[expose, instance_reducible]
noncomputable def completelyDistribLatticeOfIsPrimeContinuous {L : Type u} [CompleteLattice L]
    [IsPrimeContinuous L] : CompletelyDistribLattice L :=
  completelyDistribLatticeOfWedgeBelow fun x ↦ (IsPrimeContinuous.eq_sSup_wedgeBelow x).symm

/-- **Raney's Theorem (necessity)**: every completely distributive lattice is prime-continuous. -/
instance instIsPrimeContinuousOfCompletelyDistribLattice {L : Type u}
    [CompletelyDistribLattice L] : IsPrimeContinuous L where
  eq_sSup_wedgeBelow x := (sSup_wedgeBelow_eq x).symm

/-- **Raney's Theorem (existence of a compatible `CompletelyDistribLattice` structure)**: a complete
lattice `L` is prime-continuous if and only if its complete lattice structure extends to a
`CompletelyDistribLattice L`. -/
theorem isPrimeContinuous_iff_nonempty_completelyDistribLattice {L : Type u}
    [inst : CompleteLattice L] :
    IsPrimeContinuous L ↔
      ∃ cd : CompletelyDistribLattice L, cd.toCompleteLattice = inst := by
  rw [isPrimeContinuous_iff]
  constructor
  · intro h
    obtain ⟨⟨cd, hcd⟩⟩ :=
      nonempty_completelyDistribLattice_iff_forall_eq_sSup_wedgeBelow.mpr fun x ↦ (h x).symm
    exact ⟨cd, hcd⟩
  · rintro ⟨cd, hcd⟩ x
    exact (nonempty_completelyDistribLattice_iff_forall_eq_sSup_wedgeBelow.mp
      ⟨⟨cd, hcd⟩⟩ x).symm

/-- **Raney's Theorem (equational characterization)**: a complete lattice `L` is prime-continuous
if and only if it satisfies the complete distributivity law
`(⨅ a, ⨆ b, f a b) = ⨆ g, ⨅ a, f a (g a)` for all `L`-small indexed families. -/
theorem isPrimeContinuous_iff_iInf_iSup_eq {L : Type u} [CompleteLattice L] :
    IsPrimeContinuous L ↔
      ∀ {ι : Type u} {κ : ι → Type u} (f : ∀ a, κ a → L),
        (⨅ a, ⨆ b, f a b) = ⨆ g : ∀ a, κ a, ⨅ a, f a (g a) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let _ : CompletelyDistribLattice L :=
      @completelyDistribLatticeOfIsPrimeContinuous L _ h
    exact fun {_ _} _ ↦ iInf_iSup_eq
  · let _ : CompletelyDistribLattice L :=
      CompletelyDistribLattice.ofMinimalAxioms { iInf_iSup_eq := h }
    exact instIsPrimeContinuousOfCompletelyDistribLattice

end PrimeContinuous

/-! ### Sup-prime and inf-prime density and filter/ideal characterizations -/

section EnoughPrimes

/-- A complete lattice `L` has *enough sup-primes* (co-primes) if every element `x : L` is the
supremum of the join-prime elements below `x`. -/
def HasEnoughSupPrimes (L : Type*) [CompleteLattice L] : Prop :=
  ∀ x : L, x = sSup {p : L | SupPrime p ∧ p ≤ x}

/-- Definitional unfolding of `PaperLib.Order.HasEnoughSupPrimes`. -/
theorem hasEnoughSupPrimes_def (L : Type*) [CompleteLattice L] :
    HasEnoughSupPrimes L = (∀ x : L, x = sSup {p : L | SupPrime p ∧ p ≤ x}) := by rfl

variable {L : Type*} [CompleteLattice L]

/-- Definitional equivalence for `PaperLib.Order.HasEnoughSupPrimes`. -/
@[grind =]
theorem hasEnoughSupPrimes_iff :
    HasEnoughSupPrimes L ↔ ∀ x : L, x = sSup {p : L | SupPrime p ∧ p ≤ x} := Iff.rfl

/-- Order-separation characterization of `PaperLib.Order.HasEnoughSupPrimes`: `L` has enough
sup-primes iff whenever `¬ a ≤ b` there exists a sup-prime `p ≤ a` with `¬ p ≤ b`. -/
theorem hasEnoughSupPrimes_iff_forall_not_le :
    HasEnoughSupPrimes L ↔ ∀ ⦃a b : L⦄, ¬ a ≤ b → ∃ p : L, SupPrime p ∧ p ≤ a ∧ ¬ p ≤ b := by
  refine ⟨fun h a b hab ↦ ?_, fun h x ↦ le_antisymm ?_ (sSup_le fun _ hp ↦ hp.2)⟩
  · by_contra! hall
    apply hab
    rw [h a]
    exact sSup_le fun p hp ↦ hall p hp.1 hp.2
  · by_contra hnot
    obtain ⟨p, hp, hpx, hnotp⟩ := h hnot
    exact hnotp (le_sSup ⟨hp, hpx⟩)

/-- In a complete lattice `L`, `Order.HasEnoughInfPrimes L` holds if and only if every element
`x : L` is the infimum of all meet-prime elements `p ≥ x`. -/
theorem hasEnoughInfPrimes_iff_sInf :
    HasEnoughInfPrimes L ↔ ∀ x : L, x = sInf {p : L | InfPrime p ∧ x ≤ p} := by
  rw [hasEnoughInfPrimes_iff]
  refine ⟨fun h x ↦ le_antisymm (le_sInf fun _ hp ↦ hp.2) ?_, fun h a b hab ↦ ?_⟩
  · by_contra hnot
    obtain ⟨p, hp, hxp, hnotp⟩ := h hnot
    exact hnotp (sInf_le ⟨hp, hxp⟩)
  · by_contra! hall
    apply hab
    rw [h b]
    exact le_sInf fun p hp ↦ hall p hp.1 hp.2

/-- Passing to the order dual `Lᵒᵈ` equates `HasEnoughInfPrimes Lᵒᵈ` with `HasEnoughSupPrimes L`. -/
@[simp]
theorem hasEnoughInfPrimes_orderDual_iff :
    HasEnoughInfPrimes Lᵒᵈ ↔ HasEnoughSupPrimes L := by
  rw [hasEnoughInfPrimes_iff, hasEnoughSupPrimes_iff_forall_not_le]
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · obtain ⟨p, hp, hpa, hnpb⟩ := h (a := toDual b) (b := toDual a) hab
    exact ⟨ofDual p, supPrime_ofDual.mpr hp, hpa, hnpb⟩
  · obtain ⟨p, hp, hpb, hnpa⟩ := h (a := ofDual b) (b := ofDual a) hab
    exact ⟨toDual p, infPrime_toDual.mpr hp, hpb, hnpa⟩

/-- Passing to the order dual `Lᵒᵈ` equates `HasEnoughSupPrimes Lᵒᵈ` with `HasEnoughInfPrimes L`. -/
@[simp]
theorem hasEnoughSupPrimes_orderDual_iff :
    HasEnoughSupPrimes Lᵒᵈ ↔ HasEnoughInfPrimes L := by
  rw [hasEnoughSupPrimes_iff_forall_not_le, hasEnoughInfPrimes_iff]
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · obtain ⟨p, hp, hbp, hnap⟩ := h (a := toDual b) (b := toDual a) hab
    exact ⟨ofDual p, infPrime_ofDual.mpr hp, hbp, hnap⟩
  · obtain ⟨p, hp, hap, hnbp⟩ := h (a := ofDual b) (b := ofDual a) hab
    exact ⟨toDual p, supPrime_toDual.mpr hp, hap, hnbp⟩

/-- An element `p` of a complete lattice `L` is meet-prime (`InfPrime p`) if and only if
`p ≠ ⊤` and the complement `(Set.Iic p)ᶜ` is a filter (nonempty, upper set, and closed under
binary meets). -/
theorem infPrime_iff_compl_Iic_filter {p : L} :
    InfPrime p ↔
      p ≠ ⊤ ∧ (Iic p)ᶜ.Nonempty ∧ IsUpperSet (Iic p)ᶜ ∧
        ∀ ⦃a b : L⦄, a ∈ (Iic p)ᶜ → b ∈ (Iic p)ᶜ → a ⊓ b ∈ (Iic p)ᶜ := by
  rw [InfPrime, isMax_iff_eq_top]
  refine ⟨fun ⟨hne, hinf⟩ ↦ ⟨hne, ⟨⊤, fun htop ↦ hne (top_unique htop)⟩,
    fun _ _ hab ha hbp ↦ ha (hab.trans hbp), fun a b ha hb hab ↦ (hinf hab).elim ha hb⟩,
    fun ⟨hne, _, _, hmeet⟩ ↦ ⟨hne, fun a b hab ↦ ?_⟩⟩
  by_contra! h
  exact hmeet h.1 h.2 hab

/-- An element `p` of a complete lattice `L` is join-prime (`SupPrime p`) if and only if
`p ≠ ⊥` and the complement `(Set.Ici p)ᶜ` is an ideal (nonempty, lower set, and closed under
binary joins). -/
theorem supPrime_iff_compl_Ici_ideal {p : L} :
    SupPrime p ↔
      p ≠ ⊥ ∧ (Ici p)ᶜ.Nonempty ∧ IsLowerSet (Ici p)ᶜ ∧
        ∀ ⦃a b : L⦄, a ∈ (Ici p)ᶜ → b ∈ (Ici p)ᶜ → a ⊔ b ∈ (Ici p)ᶜ := by
  rw [SupPrime, isMin_iff_eq_bot]
  refine ⟨fun ⟨hne, hsup⟩ ↦ ⟨hne, ⟨⊥, fun hbot ↦ hne (bot_unique hbot)⟩,
    fun _ _ hab ha hpb ↦ ha (hpb.trans hab), fun a b ha hb hab ↦ (hsup hab).elim ha hb⟩,
    fun ⟨hne, _, _, hjoin⟩ ↦ ⟨hne, fun a b hab ↦ ?_⟩⟩
  by_contra! h
  exact hjoin h.1 h.2 hab

/-- Adjoining `⊥` to the set of sup-primes below `x` does not change its supremum. -/
theorem sSup_bot_or_supPrime_eq (x : L) :
    sSup {p : L | (p = ⊥ ∨ SupPrime p) ∧ p ≤ x} = sSup {p : L | SupPrime p ∧ p ≤ x} := by
  refine le_antisymm (sSup_le fun p hp ↦ ?_) (sSup_le_sSup fun p hp ↦ ⟨Or.inr hp.1, hp.2⟩)
  rcases hp.1 with rfl | hsp
  · exact bot_le
  · exact le_sSup ⟨hsp, hp.2⟩

end EnoughPrimes

/-! ### The Hofmann--Lawson lemma -/

section HofmannLawson

/-- Auxiliary recursive construction for the Hofmann--Lawson lemma: in a continuous complete
lattice, if `¬ a ≤ b`, we build a descending way-below sequence `x : ℕ → L` with `x 0 = a`,
`¬ x n ≤ b`, and `WayBelow (x (n + 1)) (x n)`. -/
private theorem exists_wayBelow_seq_not_le {L : Type*} [CompleteLattice L] [IsContinuousPreorder L]
    {a b : L} (hab : ¬ a ≤ b) :
    ∃ x : ℕ → L, x 0 = a ∧ (∀ n, ¬ x n ≤ b) ∧ ∀ n, WayBelow (x (n + 1)) (x n) := by
  have hstep : ∀ y : L, ¬ y ≤ b → ∃ z : L, WayBelow z y ∧ ¬ z ≤ b := by
    intro y hyb
    by_contra! hall
    apply hyb
    rw [← sSup_wayBelow_eq y]
    exact sSup_le hall
  choose f hf_wb hf_notle using fun s : {y : L // ¬ y ≤ b} ↦ hstep s.val s.property
  let seq : ℕ → {y : L // ¬ y ≤ b} :=
    Nat.rec ⟨a, hab⟩ fun _ s ↦ ⟨f s, hf_notle s⟩
  refine ⟨fun n ↦ (seq n).val, rfl, fun n ↦ (seq n).property, fun n ↦ hf_wb (seq n)⟩

/-- Binary meet-over-join distributivity implies binary join-over-meet distributivity in any
lattice. -/
private lemma sup_inf_left_of_inf_sup_left {L : Type*} [Lattice L]
    (hdist : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) (x y z : L) :
    x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) := by
  calc x ⊔ (y ⊓ z)
    _ = (x ⊔ (x ⊓ z)) ⊔ (y ⊓ z) := by rw [sup_inf_self]
    _ = x ⊔ ((z ⊓ x) ⊔ (z ⊓ y)) := by rw [sup_assoc, inf_comm x z, inf_comm y z]
    _ = x ⊔ ((x ⊔ y) ⊓ z) := by rw [← hdist z x y, inf_comm z (x ⊔ y)]
    _ = ((x ⊔ y) ⊓ x) ⊔ ((x ⊔ y) ⊓ z) := by rw [inf_comm (x ⊔ y) x, inf_sup_self]
    _ = (x ⊔ y) ⊓ (x ⊔ z) := (hdist (x ⊔ y) x z).symm

/-- **Hofmann--Lawson Lemma**: every distributive continuous complete lattice has enough
meet-prime (`InfPrime`) elements. -/
theorem hasEnoughInfPrimes_of_isContinuousPreorder_distrib {L : Type*} [CompleteLattice L]
    (hdist : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) [IsContinuousPreorder L] :
    HasEnoughInfPrimes L := by
  rw [hasEnoughInfPrimes_iff]
  intro a b hab
  -- Step 1: Construct a descending way-below sequence starting at `a` avoiding `Iic b`.
  obtain ⟨x, hx0, hx_notle, hx_wb⟩ := exists_wayBelow_seq_not_le hab
  have hx_antitone : ∀ m n : ℕ, m ≤ n → x n ≤ x m := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact (hx_wb _).le.trans ih
  -- Step 2: Form the Scott-open filter `U` generated by `{x n | n : ℕ}`.
  let U : Set L := ⋃ n : ℕ, wayBelowIoi (x n)
  have haU : a ∈ U := mem_iUnion.mpr ⟨1, hx0 ▸ hx_wb 0⟩
  have hbU : b ∉ U := by
    intro hb
    obtain ⟨n, hnb⟩ := mem_iUnion.mp hb
    exact hx_notle n (mem_wayBelowIoi_iff.mp hnb).le
  have hU_up : IsUpperSet U := by
    intro y z hyz hy
    obtain ⟨n, hny⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨n, (mem_wayBelowIoi_iff.mp hny).mono le_rfl hyz⟩
  have hU_inf : ∀ ⦃y z : L⦄, y ∈ U → z ∈ U → y ⊓ z ∈ U := by
    intro y z hy hz
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hy
    obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hz
    let m := max n₁ n₂
    have hmy : WayBelow (x m) y :=
      (mem_wayBelowIoi_iff.mp hn₁).mono (hx_antitone n₁ m (le_max_left n₁ n₂)) le_rfl
    have hmz : WayBelow (x m) z :=
      (mem_wayBelowIoi_iff.mp hn₂).mono (hx_antitone n₂ m (le_max_right n₁ n₂)) le_rfl
    have hm1 : WayBelow (x (m + 1)) (x m) := hx_wb m
    have hle : x m ≤ y ⊓ z := le_inf hmy.le hmz.le
    exact mem_iUnion.mpr ⟨m + 1, hm1.mono le_rfl hle⟩
  have hU_dir : ∀ ⦃D : Set L⦄, D.Nonempty → DirectedOn (· ≤ ·) D → sSup D ∈ U →
      ∃ d ∈ D, d ∈ U := by
    intro D hDne hDdir hsup
    obtain ⟨n, hn⟩ := mem_iUnion.mp hsup
    obtain ⟨w, hnw, hws⟩ := (mem_wayBelowIoi_iff.mp hn).exists_between
    obtain ⟨d, hdD, hwd⟩ := (wayBelow_iff_sSup.mp hws) hDne hDdir le_rfl
    exact ⟨d, hdD, mem_iUnion.mpr ⟨n, hnw.mono le_rfl hwd⟩⟩
  -- Step 3: Apply Zorn's lemma to find a maximal element `p ≥ b` outside `U`.
  let 𝒮 : Set L := {p : L | b ≤ p ∧ p ∉ U}
  have hbS : b ∈ 𝒮 := ⟨le_rfl, hbU⟩
  have hzorn : ∃ p, b ≤ p ∧ Maximal (· ∈ 𝒮) p := by
    refine zorn_le_nonempty₀ 𝒮 (fun C hCS hCchain y hyC ↦ ?_) b hbS
    have hCne : C.Nonempty := ⟨y, hyC⟩
    have hCdir : DirectedOn (· ≤ ·) C := hCchain.directedOn
    have hsupS : sSup C ∈ 𝒮 := by
      refine ⟨(hCS hyC).1.trans (le_sSup hyC), fun hsupU ↦ ?_⟩
      obtain ⟨d, hdC, hdU⟩ := hU_dir hCne hCdir hsupU
      exact (hCS hdC).2 hdU
    exact ⟨sSup C, hsupS, fun z hzC ↦ le_sSup hzC⟩
  obtain ⟨p, hbp, hpmax⟩ := hzorn
  have hpS : p ∈ 𝒮 := hpmax.prop
  have hnot_ap : ¬ a ≤ p := fun hap ↦ hpS.2 (hU_up hap haU)
  have hp_ne_top : p ≠ ⊤ := fun htop ↦ hnot_ap (htop ▸ le_top)
  -- Step 4: Use maximality and distributivity to verify that `p` is meet-prime.
  have hp_prime : InfPrime p := by
    refine ⟨isMax_iff_eq_top.not.mpr hp_ne_top, fun y z hyz ↦ ?_⟩
    by_contra! hnot
    rcases hnot with ⟨hny, hnz⟩
    have hpy_U : p ⊔ y ∈ U := by
      by_contra hpy_notU
      have hpy_mem : p ⊔ y ∈ 𝒮 := ⟨hbp.trans le_sup_left, hpy_notU⟩
      exact hny (le_sup_right.trans (hpmax.le_of_ge hpy_mem le_sup_left))
    have hpz_U : p ⊔ z ∈ U := by
      by_contra hpz_notU
      have hpz_mem : p ⊔ z ∈ 𝒮 := ⟨hbp.trans le_sup_left, hpz_notU⟩
      exact hnz (le_sup_right.trans (hpmax.le_of_ge hpz_mem le_sup_left))
    have hsup_dist : (p ⊔ y) ⊓ (p ⊔ z) = p ⊔ (y ⊓ z) :=
      (sup_inf_left_of_inf_sup_left hdist p y z).symm
    have hp_in_U : p ∈ U := by
      have hinfU : (p ⊔ y) ⊓ (p ⊔ z) ∈ U := hU_inf hpy_U hpz_U
      rw [hsup_dist, sup_eq_left.mpr hyz] at hinfU
      exact hinfU
    exact hpS.2 hp_in_U
  exact ⟨p, hp_prime, hbp, hnot_ap⟩

/-- Convenience specialization of the Hofmann--Lawson lemma to continuous frames. -/
theorem hasEnoughInfPrimes_of_isContinuousPreorder_frame {L : Type*} [_root_.Order.Frame L]
    [IsContinuousPreorder L] : HasEnoughInfPrimes L :=
  hasEnoughInfPrimes_of_isContinuousPreorder_distrib inf_sup_left

/-- **Dual Hofmann--Lawson Lemma**: if a complete lattice `L` is distributive and its order dual
`Lᵒᵈ` is continuous (`IsContinuousPreorder Lᵒᵈ`), then `L` has enough join-prime (`SupPrime`)
elements. -/
theorem hasEnoughSupPrimes_of_isContinuousPreorder_dual_distrib {L : Type*} [CompleteLattice L]
    (hdist : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) [IsContinuousPreorder Lᵒᵈ] :
    HasEnoughSupPrimes L := by
  have hdist_dual : ∀ a b c : Lᵒᵈ, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) :=
    fun a b c ↦ sup_inf_left_of_inf_sup_left hdist (ofDual a) (ofDual b) (ofDual c)
  exact hasEnoughInfPrimes_orderDual_iff.mp
    (hasEnoughInfPrimes_of_isContinuousPreorder_distrib hdist_dual)

/-- Convenience specialization of the dual Hofmann--Lawson lemma to frames whose dual is
continuous. -/
theorem hasEnoughSupPrimes_of_isContinuousPreorder_dual_frame {L : Type*} [_root_.Order.Frame L]
    [IsContinuousPreorder Lᵒᵈ] : HasEnoughSupPrimes L :=
  hasEnoughSupPrimes_of_isContinuousPreorder_dual_distrib inf_sup_left

end HofmannLawson

/-! ### Complete distributivity characterization (GHK Theorem I-3.16 / VII-2.9) -/

section CompleteDistributivityTFAE

/-- Every prime-continuous complete lattice is a continuous preorder. -/
theorem isContinuousPreorder_of_isPrimeContinuous {L : Type*} [CompleteLattice L]
    [IsPrimeContinuous L] : IsContinuousPreorder L where
  nonempty_wayBelow a := ⟨⊥, bot_wayBelow a⟩
  directedOn_wayBelow a _ hx _ hy := ⟨_, hx.sup_left hy, le_sup_left, le_sup_right⟩
  isLUB_wayBelow a :=
    ⟨fun _ hx ↦ hx.le, fun b hb ↦ by
      rw [IsPrimeContinuous.eq_sSup_wedgeBelow a]
      exact sSup_le fun y hy ↦ hb hy.wayBelow⟩

/-- A continuous complete lattice with enough sup-primes is prime-continuous. -/
theorem isPrimeContinuous_of_isContinuousPreorder_hasEnoughSupPrimes {L : Type*}
    [CompleteLattice L] [IsContinuousPreorder L] (hsp : HasEnoughSupPrimes L) :
    IsPrimeContinuous L where
  eq_sSup_wedgeBelow x := by
    refine le_antisymm ?_ (sSup_le fun _ hy ↦ hy.le)
    calc x = sSup {y : L | WayBelow y x} := (sSup_wayBelow_eq x).symm
      _ ≤ sSup {y : L | WedgeBelow y x} := by
        refine sSup_le fun y hy ↦ ?_
        rw [hsp y]
        refine sSup_le fun p hp ↦ le_sSup ?_
        exact wedgeBelow_of_supPrime_of_wayBelow hp.1 (hy.mono hp.2 le_rfl)

/-- **GHK Complete Distributivity Characterization Theorem**: for any complete lattice `L`, the
following four properties are equivalent:
1. `L` admits a compatible `CompletelyDistribLattice L` structure;
2. `L` is prime-continuous (`IsPrimeContinuous L`);
3. `L` is distributive and both `L` and `Lᵒᵈ` are continuous preorders;
4. `L` is a continuous preorder and has enough sup-primes (`HasEnoughSupPrimes L`). -/
theorem completelyDistribLattice_tfae (L : Type u) [inst : CompleteLattice L] :
    List.TFAE
      [ ∃ cd : CompletelyDistribLattice L, cd.toCompleteLattice = inst,
        IsPrimeContinuous L,
        (∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
          IsContinuousPreorder L ∧ IsContinuousPreorder Lᵒᵈ,
        IsContinuousPreorder L ∧ HasEnoughSupPrimes L ] := by
  tfae_have 1 ↔ 2 := isPrimeContinuous_iff_nonempty_completelyDistribLattice.symm
  tfae_have 2 → 3 := fun h ↦ by
    let cd : CompletelyDistribLattice L :=
      @completelyDistribLatticeOfIsPrimeContinuous L inst h
    have hdist : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) :=
      @inf_sup_left L cd.toDistribLattice
    have hcont : IsContinuousPreorder L :=
      @isContinuousPreorder_of_isPrimeContinuous L inst h
    have hdual_pc : IsPrimeContinuous Lᵒᵈ :=
      @instIsPrimeContinuousOfCompletelyDistribLattice Lᵒᵈ
        (@OrderDual.instCompletelyDistribLattice L cd)
    have hdual_cont : IsContinuousPreorder Lᵒᵈ :=
      @isContinuousPreorder_of_isPrimeContinuous Lᵒᵈ _ hdual_pc
    exact ⟨hdist, hcont, hdual_cont⟩
  tfae_have 3 → 4 := fun ⟨hdist, hcont, hdual⟩ ↦
    ⟨hcont, @hasEnoughSupPrimes_of_isContinuousPreorder_dual_distrib L inst hdist hdual⟩
  tfae_have 4 → 2 := fun ⟨hcont, hsp⟩ ↦
    @isPrimeContinuous_of_isContinuousPreorder_hasEnoughSupPrimes L inst hcont hsp
  tfae_finish

/-- Frame specialization of `PaperLib.Order.completelyDistribLattice_tfae`: for a frame `L`,
complete distributivity is equivalent to prime-continuity, to simultaneous continuity of `L` and
`Lᵒᵈ`, and to continuity of `L` with enough sup-primes. -/
theorem completelyDistribLattice_tfae_of_frame (L : Type u) [F : _root_.Order.Frame L] :
    List.TFAE
      [ ∃ cd : CompletelyDistribLattice L, cd.toCompleteLattice = F.toCompleteLattice,
        IsPrimeContinuous L,
        IsContinuousPreorder L ∧ IsContinuousPreorder Lᵒᵈ,
        IsContinuousPreorder L ∧ HasEnoughSupPrimes L ] := by
  have ht := completelyDistribLattice_tfae L
  have h12 := ht.out 1 2
  have h23 := ht.out 2 3
  have h24 := ht.out 2 4
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 :=
    ⟨fun h ↦ (h23.mp h).2, fun ⟨h1, h2⟩ ↦ h23.mpr ⟨inf_sup_left, h1, h2⟩⟩
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- A frame `L` is prime-continuous (equivalently, completely distributive) if and only if both `L`
and its order dual `Lᵒᵈ` are continuous preorders. -/
theorem isPrimeContinuous_iff_isContinuous_and_dual (L : Type u) [_root_.Order.Frame L] :
    IsPrimeContinuous L ↔ IsContinuousPreorder L ∧ IsContinuousPreorder Lᵒᵈ :=
  (completelyDistribLattice_tfae_of_frame L).out 2 3

end CompleteDistributivityTFAE

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: the two-element complete lattice `Bool` is prime-continuous. -/
theorem isPrimeContinuous_bool : IsPrimeContinuous Bool := inferInstance

/-- Positive `[Nontrivial]` witness: the power-set complete lattice `Set ℕ` is prime-continuous. -/
theorem isPrimeContinuous_set_nat : IsPrimeContinuous (Set ℕ) := inferInstance

namespace M3

/-- Every element of `PaperLib.Order.M3` is compact, so `PaperLib.Order.M3` is a continuous
preorder. -/
theorem isContinuousPreorder : IsContinuousPreorder M3 := by
  have : IsCompactlyGenerated M3 := IsCompactlyGenerated.of_wellFoundedGT
  exact instIsContinuousPreorderOfIsCompactlyGenerated

/-- The order dual `M3ᵒᵈ` is also finite, hence a continuous preorder. -/
theorem isContinuousPreorder_dual : IsContinuousPreorder M3ᵒᵈ := by
  have : IsCompactlyGenerated M3ᵒᵈ := IsCompactlyGenerated.of_wellFoundedGT
  exact instIsContinuousPreorderOfIsCompactlyGenerated

/-- Distributivity fails on `PaperLib.Order.M3`:
`atomA ⊓ (atomB ⊔ atomC) = atomA ≠ bot = (atomA ⊓ atomB) ⊔ (atomA ⊓ atomC)`. -/
theorem not_distrib : ¬ ∀ x y z : M3, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := fun h ↦ by
  have h1 := h .atomA .atomB .atomC
  have hL : (M3.atomA ⊓ (M3.atomB ⊔ M3.atomC)) = M3.atomA := rfl
  have hR : ((M3.atomA ⊓ M3.atomB) ⊔ (M3.atomA ⊓ M3.atomC)) = M3.bot := rfl
  rw [hL, hR] at h1
  exact nomatch h1

/-- Negative `[Nontrivial]` witness: `PaperLib.Order.M3` is not prime-continuous (and hence not
completely distributive), even though both `M3` and `M3ᵒᵈ` are continuous complete lattices. -/
theorem not_isPrimeContinuous : ¬ IsPrimeContinuous M3 := fun h ↦ by
  have h23 := (completelyDistribLattice_tfae M3).out 2 3
  exact not_distrib (h23.mp h).1

/-- Negative `[Nontrivial]` witness: `PaperLib.Order.M3` does not have enough sup-primes (indeed,
it has no sup-prime elements at all). -/
theorem not_hasEnoughSupPrimes : ¬ HasEnoughSupPrimes M3 := fun h ↦ by
  have h24 := (completelyDistribLattice_tfae M3).out 2 4
  exact not_isPrimeContinuous (h24.mpr ⟨isContinuousPreorder, h⟩)

end M3

end Witnesses

end PaperLib.Order
