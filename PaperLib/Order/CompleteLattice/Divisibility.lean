/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Irreducible
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.Data.Nat.Factorization.Basic

/-!
# The Divisibility Complete Lattice on the Natural Numbers

This module equips the natural numbers (including `0`) with the divisibility relation `m ∣ n` via
the wrapper type `Nat.DvdOrder`, constructing its computable `DistribLattice` and `BoundedOrder`
instances (`⊥ = 1`, `⊤ = 0`, `⊓ = Nat.gcd`, `⊔ = Nat.lcm`) together with its `CompleteLattice`
structure. We construct the canonical order isomorphism `Nat.dvdOrderIsoIdealIntDual` onto the dual
ideal lattice `(Ideal ℤ)ᵒᵈ`, characterize disjointness via coprimality, atoms via prime numbers, and
join-prime (`SupPrime`) elements via `0` and prime powers `p ^ k` (`k ≥ 1`), establish join-density
of join-prime elements, and prove that `Nat.DvdOrder` fails the infinite-distributive frame law on
the odd primes. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Nat.DvdOrder`: natural numbers ordered by divisibility `x.val ∣ y.val`, equipped with
  `DistribLattice`, `BoundedOrder`, and `CompleteLattice` instances.
- `Nat.DvdOrder.equivNat`: canonical bijection `Nat.DvdOrder ≃ ℕ`.
- `Nat.dvdOrderIsoIdealIntDual`: canonical order isomorphism `Nat.DvdOrder ≃o (Ideal ℤ)ᵒᵈ` sending
  `x` to `OrderDual.toDual (Ideal.span {(x.val : ℤ)})`.

## Main results

- `Nat.DvdOrder.le_iff_dvd`, `Nat.DvdOrder.lt_iff_dvd_and_ne`, `Nat.DvdOrder.inf_val`,
  `Nat.DvdOrder.sup_val`, `Nat.DvdOrder.dvd_sInf_val_iff`, `Nat.DvdOrder.sSup_val_dvd_iff`,
  `Nat.DvdOrder.sInf_eq_top_iff`, `Nat.DvdOrder.sSup_val_of_finite`,
  `Nat.DvdOrder.sSup_ne_top_iff`, `Nat.DvdOrder.sSup_eq_top_iff`: order and complete-lattice API
  for `Nat.DvdOrder`.
- `Nat.ideal_span_gcd_int`, `Nat.ideal_span_lcm_int`: ideal sum and intersection formulas over `ℤ`
  induced by `Nat.dvdOrderIsoIdealIntDual`.
- `Nat.DvdOrder.disjoint_iff_coprime`, `Nat.DvdOrder.isAtom_iff_prime`: characterizations of
  lattice disjointness as `Nat.Coprime` and atoms as `Nat.Prime`.
- `Nat.DvdOrder.supPrime_iff_disjoint`, `Nat.DvdOrder.supPrime_iff_eq_top_or_prime_pow`,
  `Nat.DvdOrder.sSup_supPrime_le_eq`, `Nat.DvdOrder.exists_subset_supPrime_sSup_eq`,
  `Nat.DvdOrder.exists_subset_top_or_prime_pow_sSup_eq`: characterizations and join-density of
  join-prime elements in `Nat.DvdOrder`.
- `Nat.DvdOrder.sSup_primes_eq_top`, `Nat.DvdOrder.sSup_odd_primes_eq_top`,
  `Nat.DvdOrder.ofNat_two_inf_sSup_odd_primes_ne_biSup_inf`, `Nat.DvdOrder.isEmpty_frame`:
  suprema of primes and odd primes equal `⊤` (`0`), refuting the frame infinite-distributive law.

## References

- Garrett Birkhoff, *Lattice Theory*, American Mathematical Society Colloquium Publications,
  Vol. 25, 1940.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002. `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`, `MR1902334`.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011.
  `doi:10.1007/978-3-0348-0018-1`, `ISBN 978-3-0348-0018-1`, `MR2768581`.
- Jorge Picado and Aleš Pultr, *Frames and Locales: Topology Without Points*, Frontiers in
  Mathematics, Birkhäuser, Basel, 2011. `doi:10.1007/978-3-0348-0154-6`,
  `ISBN 978-3-0348-0153-9`.
* Jean F. Du Plessis, Zurab Janelidze, Bernardus A. Wessels, *What is Connectivity?*,
  arXiv:2501.19226 (2025) (source licensed under CC BY 4.0).

## Tags

divisibility lattice, complete lattice, distributive lattice, join-prime, frame
-/

public section

open OrderDual Set

namespace Nat

/-- Natural numbers equipped with the divisibility relation `m ∣ n` as a complete distributive
lattice, with least element `1`, greatest element `0`, meet `Nat.gcd`, and join `Nat.lcm`. -/
@[ext]
structure DvdOrder : Type where
  /-- Wrap a natural number into the divisibility order `Nat.DvdOrder`. -/
  ofNat ::
  /-- Underlying natural number. -/
  val : ℕ

namespace DvdOrder

/-! ### Basic wrapper API and partial order -/

/-- Decidable equality on `Nat.DvdOrder` inherited from `ℕ`. -/
instance instDecidableEq : DecidableEq DvdOrder :=
  fun x y ↦ decidable_of_iff (x.val = y.val) DvdOrder.ext_iff.symm

/-- Default inhabitant of `Nat.DvdOrder`, chosen to be the divisibility-least element `1`. -/
instance instInhabited : Inhabited DvdOrder := ⟨ofNat 1⟩

/-- Wrapping the underlying natural number of `x : Nat.DvdOrder` recovers `x`. -/
@[simp, grind =]
theorem ofNat_val (x : DvdOrder) : ofNat x.val = x := rfl

/-- The constructor `Nat.DvdOrder.ofNat` is injective. -/
@[grind =]
theorem ofNat_inj {m n : ℕ} : ofNat m = ofNat n ↔ m = n := DvdOrder.ext_iff

/-- Canonical bijection between `Nat.DvdOrder` and `ℕ`. -/
@[expose] def equivNat : DvdOrder ≃ ℕ where
  toFun := val
  invFun := ofNat
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Nat.DvdOrder.equivNat`. -/
theorem equivNat_def (x : DvdOrder) : equivNat x = x.val := rfl

/-- Evaluation of `Nat.DvdOrder.equivNat` on an element of `Nat.DvdOrder`. -/
@[simp, grind =]
theorem equivNat_apply (x : DvdOrder) : equivNat x = x.val := rfl

/-- Evaluation of `Nat.DvdOrder.equivNat.symm` on a natural number. -/
@[simp, grind =]
theorem equivNat_symm_apply (n : ℕ) : equivNat.symm n = ofNat n := rfl

/-- Divisibility partial order on `Nat.DvdOrder`, given by `x ≤ y ↔ x.val ∣ y.val`. -/
instance instPartialOrder : PartialOrder DvdOrder where
  le x y := x.val ∣ y.val
  le_refl x := dvd_refl x.val
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ hxy hyx := DvdOrder.ext (Nat.dvd_antisymm hxy hyx)

/-- Decidable divisibility relation on `Nat.DvdOrder`. -/
instance instDecidableLE : DecidableLE DvdOrder :=
  fun x y ↦ Nat.decidable_dvd x.val y.val

/-- Inequality in `Nat.DvdOrder` is divisibility of underlying natural numbers. -/
@[simp, grind =]
theorem le_iff_dvd {x y : DvdOrder} : x ≤ y ↔ x.val ∣ y.val := Iff.rfl

/-- Strict inequality in `Nat.DvdOrder` corresponds to proper divisibility. -/
theorem lt_iff_dvd_and_ne {x y : DvdOrder} : x < y ↔ x.val ∣ y.val ∧ x.val ≠ y.val := by
  rw [lt_iff_le_not_ge, le_iff_dvd, le_iff_dvd]
  exact ⟨fun ⟨hxy, hyx⟩ ↦ ⟨hxy, fun hEq ↦ hyx (hEq ▸ dvd_rfl)⟩,
    fun ⟨hxy, hne⟩ ↦ ⟨hxy, fun hyx ↦ hne (Nat.dvd_antisymm hxy hyx)⟩⟩

/-! ### Bounded distributive lattice structure -/

/-- Bounded order structure on `Nat.DvdOrder` with least element `1` and greatest element `0`. -/
instance instBoundedOrder : BoundedOrder DvdOrder where
  top := ofNat 0
  le_top x := dvd_zero x.val
  bot := ofNat 1
  bot_le x := one_dvd x.val

/-- The least element `⊥` of `Nat.DvdOrder` has underlying natural number `1`. -/
@[simp, grind =]
theorem bot_val : (⊥ : DvdOrder).val = 1 := rfl

/-- The greatest element `⊤` of `Nat.DvdOrder` has underlying natural number `0`. -/
@[simp, grind =]
theorem top_val : (⊤ : DvdOrder).val = 0 := rfl

/-- Wrapping `1 : ℕ` yields `⊥ : Nat.DvdOrder`. -/
@[simp, grind =]
theorem ofNat_one : ofNat 1 = (⊥ : DvdOrder) := rfl

/-- Wrapping `0 : ℕ` yields `⊤ : Nat.DvdOrder`. -/
@[simp, grind =]
theorem ofNat_zero : ofNat 0 = (⊤ : DvdOrder) := rfl

/-- The default element of `Nat.DvdOrder` is `⊥` (`1`). -/
@[simp, grind =]
theorem default_eq_bot : (default : DvdOrder) = ⊥ := rfl

/-- An element of `Nat.DvdOrder` equals `⊥` if and only if its underlying natural number is `1`. -/
@[simp]
theorem eq_bot_iff {x : DvdOrder} : x = ⊥ ↔ x.val = 1 := DvdOrder.ext_iff

/-- An element of `Nat.DvdOrder` is non-bottom if and only if its underlying natural number is not
`1`. -/
theorem ne_bot_iff {x : DvdOrder} : x ≠ ⊥ ↔ x.val ≠ 1 := eq_bot_iff.not

/-- An element of `Nat.DvdOrder` equals `⊤` if and only if its underlying natural number is `0`. -/
@[simp]
theorem eq_top_iff {x : DvdOrder} : x = ⊤ ↔ x.val = 0 := DvdOrder.ext_iff

/-- An element of `Nat.DvdOrder` is non-top if and only if its underlying natural number is
nonzero. -/
theorem ne_top_iff {x : DvdOrder} : x ≠ ⊤ ↔ x.val ≠ 0 := eq_top_iff.not

private lemma dvd_lcm_gcd_of_nat (x y z : ℕ) :
    (x.lcm y).gcd (x.lcm z) ∣ x.lcm (y.gcd z) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hxy : x.lcm y ≠ 0 := lcm_ne_zero hx hy
  have hxz : x.lcm z ≠ 0 := lcm_ne_zero hx hz
  have hyz : y.gcd z ≠ 0 := Nat.gcd_ne_zero_left hy
  have hlhs : (x.lcm y).gcd (x.lcm z) ≠ 0 := Nat.gcd_ne_zero_left hxy
  have hrhs : x.lcm (y.gcd z) ≠ 0 := lcm_ne_zero hx hyz
  rw [← Nat.factorization_le_iff_dvd hlhs hrhs,
    Nat.factorization_gcd hxy hxz, Nat.factorization_lcm hx hy,
    Nat.factorization_lcm hx hz, Nat.factorization_lcm hx hyz,
    Nat.factorization_gcd hy hz, Finsupp.le_def]
  intro p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

/-- Distributive lattice structure on `Nat.DvdOrder` with binary join `Nat.lcm` and binary meet
`Nat.gcd`. -/
instance instDistribLattice : DistribLattice DvdOrder where
  sup x y := ofNat (x.val.lcm y.val)
  le_sup_left x y := Nat.dvd_lcm_left x.val y.val
  le_sup_right x y := Nat.dvd_lcm_right x.val y.val
  sup_le _ _ _ := Nat.lcm_dvd
  inf x y := ofNat (x.val.gcd y.val)
  inf_le_left x y := Nat.gcd_dvd_left x.val y.val
  inf_le_right x y := Nat.gcd_dvd_right x.val y.val
  le_inf _ _ _ := Nat.dvd_gcd
  le_sup_inf x y z := by exact dvd_lcm_gcd_of_nat x.val y.val z.val

/-- Binary meet in `Nat.DvdOrder` computes the greatest common divisor `Nat.gcd`. -/
@[simp, grind =]
theorem inf_val (x y : DvdOrder) : (x ⊓ y).val = x.val.gcd y.val := rfl

/-- Binary join in `Nat.DvdOrder` computes the least common multiple `Nat.lcm`. -/
@[simp, grind =]
theorem sup_val (x y : DvdOrder) : (x ⊔ y).val = x.val.lcm y.val := rfl

/-! ### Complete lattice structure and characterizations of `sInf` and `sSup` -/

/-- Arbitrary suprema in `Nat.DvdOrder`: least common multiple when bounded above by a nonzero
common multiple, and `0` (`⊤`) otherwise. -/
noncomputable instance instSupSet : SupSet DvdOrder where
  sSup S :=
    @dite DvdOrder (∃ m : ℕ, 0 < m ∧ ∀ s ∈ S, s.val ∣ m) (Classical.propDecidable _)
      (fun h ↦ ofNat (@Nat.find (fun m : ℕ ↦ 0 < m ∧ ∀ s ∈ S, s.val ∣ m)
        (Classical.decPred _) h))
      (fun _ ↦ ofNat 0)

/-- Arbitrary infima in `Nat.DvdOrder`: greatest common divisor of a subset, equal to `0` (`⊤`) on
subsets of `{⊤}`. -/
noncomputable instance instInfSet : InfSet DvdOrder where
  sInf S := sSup (lowerBounds S)

private lemma isLUB_sSup_dvdOrder (S : Set DvdOrder) : IsLUB S (sSup S) := by
  refine ⟨fun s hs ↦ ?_, fun b hb ↦ ?_⟩
  · dsimp only [sSup]
    split_ifs with h
    · exact (@Nat.find_spec (fun m : ℕ ↦ 0 < m ∧ ∀ t ∈ S, t.val ∣ m)
        (Classical.decPred _) h).2 s hs
    · exact dvd_zero s.val
  · change (sSup S).val ∣ b.val
    rcases eq_or_ne b.val 0 with hb0 | hb0
    · rw [hb0]
      exact dvd_zero _
    · have hex : ∃ m : ℕ, 0 < m ∧ ∀ t ∈ S, t.val ∣ m :=
        ⟨b.val, Nat.pos_of_ne_zero hb0, fun t ht ↦ hb ht⟩
      dsimp only [sSup]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      set u := @Nat.find (fun m : ℕ ↦ 0 < m ∧ ∀ t ∈ S, t.val ∣ m) (Classical.decPred _) hex
      have hu_spec : 0 < u ∧ ∀ t ∈ S, t.val ∣ u :=
        @Nat.find_spec (fun m : ℕ ↦ 0 < m ∧ ∀ t ∈ S, t.val ∣ m) (Classical.decPred _) hex
      have hg_pos : 0 < u.gcd b.val := Nat.gcd_pos_of_pos_left b.val hu_spec.1
      have hg_ub : ∀ t ∈ S, t.val ∣ u.gcd b.val :=
        fun t ht ↦ Nat.dvd_gcd (hu_spec.2 t ht) (hb ht)
      have hu_le : u ≤ u.gcd b.val :=
        @Nat.find_min' (fun m : ℕ ↦ 0 < m ∧ ∀ t ∈ S, t.val ∣ m) (Classical.decPred _) hex
          (u.gcd b.val) ⟨hg_pos, hg_ub⟩
      have hg_le : u.gcd b.val ≤ u := Nat.le_of_dvd hu_spec.1 (Nat.gcd_dvd_left u b.val)
      have hg_eq : u.gcd b.val = u := le_antisymm hg_le hu_le
      exact hg_eq ▸ Nat.gcd_dvd_right u b.val

/-- Complete lattice structure on `Nat.DvdOrder` ordered by divisibility. -/
noncomputable instance instCompleteLattice : CompleteLattice DvdOrder where
  __ := instDistribLattice.toLattice
  __ := instBoundedOrder
  __ := instSupSet
  __ := instInfSet
  isLUB_sSup S := by exact isLUB_sSup_dvdOrder S
  isGLB_sInf S := by exact isLUB_lowerBounds.mp (isLUB_sSup_dvdOrder (lowerBounds S))

/-- A natural number `d` divides `(sInf S).val` if and only if `d` divides `x.val` for every
`x ∈ S`. -/
theorem dvd_sInf_val_iff {d : ℕ} {S : Set DvdOrder} :
    d ∣ (sInf S).val ↔ ∀ x ∈ S, d ∣ x.val :=
  le_sInf_iff (a := ofNat d)

/-- The underlying natural number `(sSup S).val` divides `m` if and only if `x.val` divides `m` for
every `x ∈ S`. -/
theorem sSup_val_dvd_iff {m : ℕ} {S : Set DvdOrder} :
    (sSup S).val ∣ m ↔ ∀ x ∈ S, x.val ∣ m :=
  sSup_le_iff (a := ofNat m)

/-- The infimum of `S` in `Nat.DvdOrder` equals `⊤` (`0`) if and only if `S ⊆ {⊤}`. -/
theorem sInf_eq_top_iff {S : Set DvdOrder} : sInf S = ⊤ ↔ S ⊆ {⊤} :=
  sInf_eq_top

/-- For any finite subset `S` of `Nat.DvdOrder`, `(sSup S).val` equals the finite least common
multiple of `S`. -/
theorem sSup_val_of_finite {S : Set DvdOrder} (hS : S.Finite) :
    (sSup S).val = hS.toFinset.lcm val := by
  apply Nat.dvd_antisymm
  · rw [sSup_val_dvd_iff]
    intro x hx
    exact Finset.dvd_lcm (hS.mem_toFinset.mpr hx)
  · rw [Finset.lcm_dvd_iff]
    intro x hx
    exact le_sSup (hS.mem_toFinset.mp hx)

/-- The supremum of `S` in `Nat.DvdOrder` is non-top (a nonzero multiple) if and only if `S` is
finite and `⊤ ∉ S`. -/
theorem sSup_ne_top_iff {S : Set DvdOrder} : sSup S ≠ ⊤ ↔ S.Finite ∧ ⊤ ∉ S := by
  refine ⟨fun hne ↦ ?_, fun ⟨hfin, hnot_top⟩ ↦ ?_⟩
  · have hm : 0 < (sSup S).val := Nat.pos_of_ne_zero (ne_top_iff.mp hne)
    refine ⟨((Set.finite_le_nat (sSup S).val).preimage equivNat.injective.injOn).subset ?_, ?_⟩
    · intro x hx
      have hxdvd : x.val ∣ (sSup S).val := le_sSup hx
      exact Nat.le_of_dvd hm hxdvd
    · intro htop
      exact hne (top_le_iff.mp (le_sSup htop))
  · rw [ne_top_iff, sSup_val_of_finite hfin, ne_eq, Finset.lcm_eq_zero_iff]
    rintro ⟨x, hx, hx0⟩
    exact hnot_top (eq_top_iff.mpr hx0 ▸ hfin.mem_toFinset.mp hx)

/-- The supremum of `S` in `Nat.DvdOrder` equals `⊤` (`0`) if and only if `S` is infinite or
`⊤ ∈ S`. -/
theorem sSup_eq_top_iff {S : Set DvdOrder} : sSup S = ⊤ ↔ S.Infinite ∨ ⊤ ∈ S := by
  rw [← not_iff_not, not_or, Set.not_infinite]
  exact sSup_ne_top_iff

end DvdOrder

/-! ### Canonical order isomorphism with `(Ideal ℤ)ᵒᵈ` -/

/-- Canonical order isomorphism from the divisibility complete lattice `Nat.DvdOrder` onto the
order dual `(Ideal ℤ)ᵒᵈ` of the lattice of ideals of `ℤ`, sending `n` to the principal ideal
`Ideal.span {(n : ℤ)}`. -/
@[expose] noncomputable def dvdOrderIsoIdealIntDual : DvdOrder ≃o (Ideal ℤ)ᵒᵈ where
  toFun x := toDual (Ideal.span {(x.val : ℤ)})
  invFun J := DvdOrder.ofNat (Submodule.IsPrincipal.generator (ofDual J)).natAbs
  left_inv x := by
    apply DvdOrder.ext
    have h : Ideal.span {(((Submodule.IsPrincipal.generator
        (Ideal.span {(x.val : ℤ)})).natAbs : ℕ) : ℤ)} = Ideal.span {(x.val : ℤ)} := by
      rw [Int.span_natAbs, Ideal.span_singleton_generator]
    exact Nat.dvd_antisymm
      (Int.natCast_dvd_natCast.mp (Ideal.span_singleton_le_span_singleton.mp h.ge))
      (Int.natCast_dvd_natCast.mp (Ideal.span_singleton_le_span_singleton.mp h.le))
  right_inv J := by
    change toDual (Ideal.span
      {(((Submodule.IsPrincipal.generator (ofDual J)).natAbs : ℕ) : ℤ)}) = J
    rw [Int.span_natAbs, Ideal.span_singleton_generator, toDual_ofDual]
  map_rel_iff' {x y} := by
    change toDual (Ideal.span {(x.val : ℤ)}) ≤ toDual (Ideal.span {(y.val : ℤ)}) ↔ x ≤ y
    rw [toDual_le_toDual, Ideal.span_singleton_le_span_singleton, Int.natCast_dvd_natCast,
      DvdOrder.le_iff_dvd]

/-- Definitional unfolding of `Nat.dvdOrderIsoIdealIntDual`. -/
theorem dvdOrderIsoIdealIntDual_def (x : DvdOrder) :
    dvdOrderIsoIdealIntDual x = toDual (Ideal.span {(x.val : ℤ)}) := rfl

/-- Evaluation of `Nat.dvdOrderIsoIdealIntDual` on `x : Nat.DvdOrder`. -/
@[simp, grind =]
theorem dvdOrderIsoIdealIntDual_apply (x : DvdOrder) :
    dvdOrderIsoIdealIntDual x = toDual (Ideal.span {(x.val : ℤ)}) := rfl

/-- Definitional unfolding of `Nat.dvdOrderIsoIdealIntDual.symm`. -/
theorem dvdOrderIsoIdealIntDual_symm_def (J : (Ideal ℤ)ᵒᵈ) :
    dvdOrderIsoIdealIntDual.symm J =
      DvdOrder.ofNat (Submodule.IsPrincipal.generator (ofDual J)).natAbs := rfl

/-- The inverse of `Nat.dvdOrderIsoIdealIntDual` maps the dual of any principal ideal
`Ideal.span {z}` in `ℤ` to `z.natAbs`. -/
@[simp, grind =]
theorem dvdOrderIsoIdealIntDual_symm_toDual_span (z : ℤ) :
    dvdOrderIsoIdealIntDual.symm (toDual (Ideal.span {z})) = DvdOrder.ofNat z.natAbs := by
  apply dvdOrderIsoIdealIntDual.injective
  rw [OrderIso.apply_symm_apply, dvdOrderIsoIdealIntDual_apply, Int.span_natAbs]

/-- Under `Nat.dvdOrderIsoIdealIntDual`, `⊥` (`1`) corresponds to the unit ideal `⊤ : Ideal ℤ`. -/
theorem ofDual_dvdOrderIsoIdealIntDual_bot :
    ofDual (dvdOrderIsoIdealIntDual ⊥) = ⊤ :=
  congrArg ofDual dvdOrderIsoIdealIntDual.map_bot

/-- Under `Nat.dvdOrderIsoIdealIntDual`, `⊤` (`0`) corresponds to the zero ideal `⊥ : Ideal ℤ`. -/
theorem ofDual_dvdOrderIsoIdealIntDual_top :
    ofDual (dvdOrderIsoIdealIntDual ⊤) = ⊥ :=
  congrArg ofDual dvdOrderIsoIdealIntDual.map_top

/-- The principal ideal generated by `m.gcd n` in `ℤ` equals the sum (supremum) of the principal
ideals generated by `m` and `n`. -/
theorem ideal_span_gcd_int (m n : ℕ) :
    Ideal.span ({((m.gcd n : ℕ) : ℤ)} : Set ℤ) =
      Ideal.span {(m : ℤ)} ⊔ Ideal.span {(n : ℤ)} :=
  congrArg ofDual (dvdOrderIsoIdealIntDual.map_inf (DvdOrder.ofNat m) (DvdOrder.ofNat n))

/-- The principal ideal generated by `m.lcm n` in `ℤ` equals the intersection (infimum) of the
principal ideals generated by `m` and `n`. -/
theorem ideal_span_lcm_int (m n : ℕ) :
    Ideal.span ({((m.lcm n : ℕ) : ℤ)} : Set ℤ) =
      Ideal.span {(m : ℤ)} ⊓ Ideal.span {(n : ℤ)} :=
  congrArg ofDual (dvdOrderIsoIdealIntDual.map_sup (DvdOrder.ofNat m) (DvdOrder.ofNat n))

namespace DvdOrder

/-! ### Disjointness, atoms, join-prime elements, and failure of the frame law -/

/-- Lattice disjointness in `Nat.DvdOrder` coincides with coprimality of underlying natural
numbers. -/
@[simp, grind =]
theorem disjoint_iff_coprime {x y : DvdOrder} : Disjoint x y ↔ x.val.Coprime y.val := by
  rw [disjoint_iff, DvdOrder.ext_iff, inf_val, bot_val, Nat.coprime_iff_gcd_eq_one]

/-- Atoms of `Nat.DvdOrder` coincide with prime natural numbers. -/
@[simp, grind =]
theorem isAtom_iff_prime {x : DvdOrder} : IsAtom x ↔ x.val.Prime := by
  refine ⟨fun hx ↦ ?_, fun hp ↦ ?_⟩
  · have hx1 : x.val ≠ 1 := ne_bot_iff.mp hx.ne_bot
    have hx0 : x.val ≠ 0 := by
      intro h0
      have hlt : ofNat 2 < x :=
        lt_iff_dvd_and_ne.mpr ⟨h0 ▸ dvd_zero 2, show 2 ≠ x.val by omega⟩
      have hbot : ofNat 2 = ⊥ := hx.2 (ofNat 2) hlt
      exact absurd (eq_bot_iff.mp hbot) (by decide)
    rw [Nat.prime_def]
    refine ⟨by omega, fun m hm ↦ ?_⟩
    rcases eq_or_ne m x.val with rfl | hne
    · exact Or.inr rfl
    · exact Or.inl (eq_bot_iff.mp (hx.2 (ofNat m) (lt_iff_dvd_and_ne.mpr ⟨hm, hne⟩)))
  · refine ⟨ne_bot_iff.mpr hp.ne_one, fun b hbx ↦ ?_⟩
    obtain ⟨hdvd, hne⟩ := lt_iff_dvd_and_ne.mp hbx
    exact eq_bot_iff.mpr ((hp.eq_one_or_self_of_dvd b.val hdvd).resolve_right hne)

private lemma eq_top_or_prime_pow_of_disjoint_sup_imp {a : DvdOrder} (ha : a ≠ ⊥)
    (h : ∀ x y : DvdOrder, a ≤ x ⊔ y → Disjoint x y → a ≤ x ∨ a ≤ y) :
    a = ⊤ ∨ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ a.val = p ^ k := by
  rcases eq_or_ne a.val 0 with ha0 | ha0
  · exact Or.inl (eq_top_iff.mpr ha0)
  · right
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (ne_bot_iff.mp ha)
    set k := a.val.factorization p
    have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization ha0).mp hpdvd
    have hcop : (p ^ k).Coprime (ordCompl[p] a.val) :=
      (Nat.coprime_ordCompl hp ha0).pow_left k
    have hlcm : (p ^ k).lcm (ordCompl[p] a.val) = a.val := by
      rw [hcop.lcm_eq_mul]
      exact Nat.ordProj_mul_ordCompl_eq_self a.val p
    have hle : a ≤ ofNat (p ^ k) ⊔ ofNat (ordCompl[p] a.val) := by
      rw [le_iff_dvd, sup_val, hlcm]
    have hdisj : Disjoint (ofNat (p ^ k)) (ofNat (ordCompl[p] a.val)) :=
      disjoint_iff_coprime.mpr hcop
    rcases h (ofNat (p ^ k)) (ofNat (ordCompl[p] a.val)) hle hdisj with hleft | hright
    · exact ⟨p, k, hp, hk, Nat.dvd_antisymm hleft (Nat.ordProj_dvd a.val p)⟩
    · exact False.elim (Nat.not_dvd_ordCompl hp ha0 (dvd_trans hpdvd hright))

private lemma supPrime_of_eq_top_or_prime_pow {a : DvdOrder}
    (ha : a = ⊤ ∨ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ a.val = p ^ k) : SupPrime a := by
  rcases ha with rfl | ⟨p, k, hp, hk, hval⟩
  · refine ⟨by simp [isMin_iff_eq_bot], fun b c hbc ↦ ?_⟩
    rw [le_iff_dvd, top_val, sup_val, zero_dvd_iff, lcm_eq_zero_iff] at hbc
    rcases hbc with hb0 | hc0
    · exact Or.inl (top_le_iff.mpr (eq_top_iff.mpr hb0))
    · exact Or.inr (top_le_iff.mpr (eq_top_iff.mpr hc0))
  · have hne1 : a.val ≠ 1 := by
      rw [hval]
      exact (Nat.one_lt_pow (by omega) hp.one_lt).ne'
    refine ⟨isMin_iff_eq_bot.not.mpr (ne_bot_iff.mpr hne1), fun b c hbc ↦ ?_⟩
    rw [le_iff_dvd, sup_val, hval] at hbc
    rcases eq_or_ne b.val 0 with hb0 | hb0
    · exact Or.inl (le_iff_dvd.mpr (hb0 ▸ dvd_zero a.val))
    rcases eq_or_ne c.val 0 with hc0 | hc0
    · exact Or.inr (le_iff_dvd.mpr (hc0 ▸ dvd_zero a.val))
    have hlcm0 : b.val.lcm c.val ≠ 0 := lcm_ne_zero hb0 hc0
    rw [hp.pow_dvd_iff_le_factorization hlcm0, Nat.factorization_lcm hb0 hc0,
      Finsupp.sup_apply, le_sup_iff, ← hp.pow_dvd_iff_le_factorization hb0,
      ← hp.pow_dvd_iff_le_factorization hc0] at hbc
    exact hbc.imp (fun h ↦ le_iff_dvd.mpr (hval ▸ h)) (fun h ↦ le_iff_dvd.mpr (hval ▸ h))

/-- An element `a` of `Nat.DvdOrder` is join-prime (`SupPrime`) if and only if `a ≠ ⊥` and `a`
divides at least one factor whenever `a` divides the join (`lcm`) of two disjoint (coprime)
elements. -/
theorem supPrime_iff_disjoint {a : DvdOrder} :
    SupPrime a ↔
      (a ≠ ⊥ ∧ ∀ x y : DvdOrder, a ≤ x ⊔ y → Disjoint x y → a ≤ x ∨ a ≤ y) :=
  ⟨fun ha ↦ ⟨ha.ne_bot, fun _ _ hle ↦ imp_intro (ha.2 hle)⟩,
    fun ⟨hne, hdisj⟩ ↦ supPrime_of_eq_top_or_prime_pow
      (eq_top_or_prime_pow_of_disjoint_sup_imp hne hdisj)⟩

/-- An element `a` of `Nat.DvdOrder` is join-prime (`SupPrime`) if and only if `a = ⊤` (`0`) or
`a.val = p ^ k` for some prime `p` and exponent `1 ≤ k`. -/
theorem supPrime_iff_eq_top_or_prime_pow {a : DvdOrder} :
    SupPrime a ↔ a = ⊤ ∨ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ a.val = p ^ k :=
  ⟨fun ha ↦ eq_top_or_prime_pow_of_disjoint_sup_imp ha.ne_bot
      (fun _ _ hle ↦ imp_intro (ha.2 hle)),
    supPrime_of_eq_top_or_prime_pow⟩

/-- Every element of `Nat.DvdOrder` equals the supremum of the join-prime elements below it. -/
theorem sSup_supPrime_le_eq (x : DvdOrder) :
    sSup {s : DvdOrder | SupPrime s ∧ s ≤ x} = x := by
  refine le_antisymm (sSup_le fun _ hs ↦ hs.2) ?_
  rcases eq_or_ne x.val 0 with hx0 | hx0
  · have htop : x = ⊤ := eq_top_iff.mpr hx0
    rw [htop]
    exact le_sSup ⟨supPrime_iff_eq_top_or_prime_pow.mpr (Or.inl rfl), le_rfl⟩
  · set S : Set DvdOrder := {s : DvdOrder | SupPrime s ∧ s ≤ x}
    have hu_dvd_x : (sSup S).val ∣ x.val := le_iff_dvd.mp (sSup_le (s := S) fun _ hs ↦ hs.2)
    have hu0 : (sSup S).val ≠ 0 := ne_zero_of_dvd_ne_zero hx0 hu_dvd_x
    rw [le_iff_dvd, ← Nat.factorization_le_iff_dvd hx0 hu0, Finsupp.le_def]
    intro p
    rcases eq_or_ne (x.val.factorization p) 0 with hp0 | hp0
    · omega
    · have hp : p.Prime := by
        by_contra hnp
        exact hp0 (Nat.factorization_eq_zero_of_not_prime x.val hnp)
      have hk : 1 ≤ x.val.factorization p := Nat.one_le_iff_ne_zero.mpr hp0
      have hmem : ofNat (p ^ x.val.factorization p) ∈ S :=
        ⟨supPrime_iff_eq_top_or_prime_pow.mpr (Or.inr ⟨p, x.val.factorization p, hp, hk, rfl⟩),
          Nat.ordProj_dvd x.val p⟩
      have hdvd : p ^ x.val.factorization p ∣ (sSup S).val := le_sSup hmem
      exact (hp.pow_dvd_iff_le_factorization hu0).mp hdvd

/-- Every element of `Nat.DvdOrder` is the supremum of a set of join-prime (`SupPrime`)
elements. -/
theorem exists_subset_supPrime_sSup_eq (x : DvdOrder) :
    ∃ S : Set DvdOrder, (∀ s ∈ S, SupPrime s) ∧ x = sSup S :=
  ⟨{s : DvdOrder | SupPrime s ∧ s ≤ x},
    fun _ (hs : SupPrime _ ∧ _) ↦ hs.1, (sSup_supPrime_le_eq x).symm⟩

/-- Every element of `Nat.DvdOrder` is the supremum of a subset of
`{⊤} ∪ {p ^ k | p.Prime ∧ 1 ≤ k}`. -/
theorem exists_subset_top_or_prime_pow_sSup_eq (x : DvdOrder) :
    ∃ S : Set DvdOrder,
      (∀ s ∈ S, s = ⊤ ∨ ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ s.val = p ^ k) ∧ x = sSup S := by
  obtain ⟨S, hS, hx⟩ := exists_subset_supPrime_sSup_eq x
  exact ⟨S, fun s hs ↦ supPrime_iff_eq_top_or_prime_pow.mp (hS s hs), hx⟩

/-- The supremum of the odd primes in `Nat.DvdOrder` is `⊤` (`0`). -/
@[simp, grind =]
theorem sSup_odd_primes_eq_top : sSup {x : DvdOrder | x.val.Prime ∧ x.val ≠ 2} = ⊤ := by
  by_contra hne
  have hm0 : 0 < (sSup {x : DvdOrder | x.val.Prime ∧ x.val ≠ 2}).val :=
    Nat.pos_of_ne_zero (ne_top_iff.mp hne)
  obtain ⟨p, hge, hp⟩ :=
    Nat.exists_infinite_primes ((sSup {x : DvdOrder | x.val.Prime ∧ x.val ≠ 2}).val + 3)
  have hp_mem : ofNat p ∈ {x : DvdOrder | x.val.Prime ∧ x.val ≠ 2} :=
    ⟨hp, show p ≠ 2 by omega⟩
  have hle : p ≤ (sSup {x : DvdOrder | x.val.Prime ∧ x.val ≠ 2}).val :=
    Nat.le_of_dvd hm0 (le_sSup hp_mem)
  omega

/-- The supremum of all primes in `Nat.DvdOrder` is `⊤` (`0`). -/
@[simp, grind =]
theorem sSup_primes_eq_top : sSup {x : DvdOrder | x.val.Prime} = ⊤ :=
  top_le_iff.mp (sSup_odd_primes_eq_top ▸ sSup_le_sSup fun _ hx ↦ hx.1)

/-- Meeting `2` pointwise with every odd prime in `Nat.DvdOrder` and taking the supremum gives `⊥`
(`1`). -/
theorem biSup_ofNat_two_inf_odd_primes :
    (⨆ x ∈ {x : DvdOrder | x.val.Prime ∧ x.val ≠ 2}, (ofNat 2) ⊓ x) = ⊥ := by
  refine le_antisymm (iSup₂_le fun x ⟨hp, hne2⟩ ↦ ?_) bot_le
  have hcop : (2 : ℕ).Coprime x.val :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
      hne2 ((hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)).symm
  exact (disjoint_iff_coprime.mpr hcop).eq_bot.le

/-- Failure of the frame infinite-distributive law in `Nat.DvdOrder` witnessed by `2` and the set
of odd primes: `2 ⊓ sSup {p | odd prime} = 2 ≠ 1 = ⨆ p ∈ {odd primes}, 2 ⊓ p`. -/
theorem ofNat_two_inf_sSup_odd_primes_ne_biSup_inf :
    (ofNat 2) ⊓ sSup {x : DvdOrder | x.val.Prime ∧ x.val ≠ 2} ≠
      ⨆ x ∈ {x : DvdOrder | x.val.Prime ∧ x.val ≠ 2}, (ofNat 2) ⊓ x := by
  rw [sSup_odd_primes_eq_top, inf_top_eq, biSup_ofNat_two_inf_odd_primes, ne_bot_iff]
  decide

/-- No `Order.Frame` structure on `Nat.DvdOrder` is compatible with its `CompleteLattice`
instance. -/
theorem isEmpty_frame :
    IsEmpty {inst : Order.Frame DvdOrder //
      inst.toCompleteLattice = (inferInstance : CompleteLattice DvdOrder)} := by
  refine ⟨fun ⟨inst, hCL⟩ ↦ ofNat_two_inf_sSup_odd_primes_ne_biSup_inf ?_⟩
  have hframe := @inf_sSup_eq DvdOrder inst {x : DvdOrder | x.val.Prime ∧ x.val ≠ 2} (ofNat 2)
  rw [hCL] at hframe
  exact hframe

end DvdOrder

end Nat
