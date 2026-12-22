/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.CompleteLattice.FormalConcept
public import PaperLib.Order.Lattice.CanonicalExtension.Basic
public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.Order.Atoms
public import Mathlib.Order.CompleteBooleanAlgebra

import PaperLib.Logic.NonClassical.ModalAlgebra

/-!
# Canonical Extensions of Distributive Lattices, Complete Irreducibles, and Bi-Heyting Structure

This module develops the structural properties of `Order.CanonicalExtension A` when `A` is
a distributive lattice (`DistribLattice A`), established unconditionally under standard Lean axioms:
prime-filter/prime-ideal separation and complete join/meet-primeness of prime filter/ideal
elements, join-density of `CompleteSupIrred` (`J^∞(A^δ)`) and meet-density of `CompleteInfIrred`
(`M^∞(A^δ)`), classification of complete join/meet-irreducible elements as prime filter/ideal
concepts, the order isomorphism `kappaOrderIso : J^∞(A^δ) ≃o M^∞(A^δ)` satisfying
`u ≤ kappa j ↔ ¬ j ≤ u`, the `CompletelyDistribLattice` (and hence `BiheytingAlgebra`, `Frame`,
and `Coframe`) instance on `Order.CanonicalExtension A`, and canonical preservation of Heyting
implication, co-Heyting subtraction, and Boolean complementation.

## Main definitions

- `Order.CanonicalExtension.primeFilterOfCompleteSupIrred`,
  `Order.CanonicalExtension.primeFilterOrderIsoCompleteSupIrred`,
  `Order.CanonicalExtension.primeIdealOfCompleteInfIrred`: Priestley prime-filter and prime-ideal
  correspondences for complete irreducibles in `A^δ`.
- `Order.CanonicalExtension.kappa`, `Order.CanonicalExtension.kappaOrderIso`,
  `Order.CanonicalExtension.orderIsoConceptCompleteIrred`: canonical `κ`-pairing isomorphism
  `J^∞(A^δ) ≃o M^∞(A^δ)` and Wille concept reconstruction for `A^δ`.
- `Order.CanonicalExtension.primeRep`,
  `Order.CanonicalExtension.instCompletelyDistribLattice`: prime-filter representation embedding
  and `CompletelyDistribLattice` structure on `Order.CanonicalExtension A`.

## Main results

- `Order.CanonicalExtension.closedOfFilter_le_iff_not_le_complIdeal`,
  `Order.CanonicalExtension.le_openOfIdeal_iff_not_complFilter_le`,
  `Order.CanonicalExtension.completelyJoinPrime_closedOfFilter`,
  `Order.CanonicalExtension.completelyMeetPrime_openOfIdeal`: join/meet-primeness of prime filter
  and prime ideal elements in `A^δ`.
- `Order.CanonicalExtension.exists_isPrime_closedOfFilter_le_not_le`,
  `Order.CanonicalExtension.exists_isPrime_le_openOfIdeal_not_le`,
  `Order.CanonicalExtension.isSupDense_completeSupIrred`,
  `Order.CanonicalExtension.isInfDense_completeInfIrred`: prime separation and join/meet-density
  of `J^∞(A^δ)` and `M^∞(A^δ)`.
- `Order.CanonicalExtension.completeSupIrred_iff_exists_isPrime`,
  `Order.CanonicalExtension.completeInfIrred_iff_exists_isPrime`,
  `Order.CanonicalExtension.le_kappa_iff_not_le`,
  `Order.CanonicalExtension.completeInfIrred_kappa`: characterization of complete irreducibles and
  separation equivalence for `kappa`.
- `Order.CanonicalExtension.primeRep_le_iff`, `Order.CanonicalExtension.primeRep_injective`,
  `Order.CanonicalExtension.primeRep_sSup`, `Order.CanonicalExtension.primeRep_sInf`,
  `Order.CanonicalExtension.iInf_iSup_eq`: complete distributivity via `primeRep`.
- `Order.CanonicalExtension.toCE_himp`, `Order.CanonicalExtension.toCE_sdiff`,
  `Order.CanonicalExtension.sdiff_toCE_eq_iInf`, `Order.CanonicalExtension.isClosed_sdiff_toCE`,
  `Order.CanonicalExtension.closedOfFilter_isPrime_le_iff`,
  `Order.CanonicalExtension.isAtom_closedOfFilter_of_isPrime`,
  `Order.CanonicalExtension.sup_compl_eq_top`, `Order.CanonicalExtension.toCE_compl`: preservation
  of Heyting implication, co-Heyting subtraction, and Boolean complementation, together with
  prime-filter atoms.

## References

- M. Gehrke and B. Jónsson, *Bounded distributive lattice expansions*, Math. Scand. **94** (2004),
  13–45, `doi:10.7146/math.scand.a-14428`.
- M. Gehrke and J. Harding, *Bounded lattice expansions*, J. Algebra **238** (2001), 345–371,
  `doi:10.1006/jabr.2000.8622`.
- H. A. Priestley, *Representation of distributive lattices by means of ordered Stone spaces*,
  Bull. London Math. Soc. **2** (1970), 186–190, `doi:10.1112/blms/2.2.186`.
- B. Jónsson and A. Tarski, *Boolean algebras with operators. Part I*, Amer. J. Math. **73**
  (1951), 891–939, `doi:10.2307/2372123`.
- G. N. Raney, *Completely distributive complete lattices*, Proc. Amer. Math. Soc. **3** (1952),
  677–680, `doi:10.1090/s0002-9939-1952-0052392-3`.
- G. Birkhoff, *Rings of sets*, Duke Math. J. **3** (1937), 443–454,
  `doi:10.1215/s0012-7094-37-00334-x`.
* Andrea De Domenico, Ali Farjami, Krishna Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
  et al., *Obligations and permissions, algebraically*, arXiv:2403.03148 (2024) (source licensed
  under CC BY 4.0).

## Tags

canonical extension, distributive lattice, complete irreducible, completely distributive lattice,
bi-Heyting algebra, Priestley duality
-/

public section

universe u

open Set OrderDual

namespace Order.CanonicalExtension

/-! ### Prime filter/ideal elements and complete irreducibles -/

section PrimeIrred

variable {A : Type u} [DistribLattice A]

private lemma mem_symm_primeComplEquiv_iff (P : {P : Order.PFilter A // P.IsPrime}) (a : A) :
    a ∈ ((Order.Ideal.primeComplEquiv A).symm P).val ↔ a ∉ P.val := by
  rw [← SetLike.mem_coe, Order.Ideal.coe_primeComplEquiv_symm_apply]
  rfl

/-- For any prime filter `P` of `A` and any `x : CanonicalExtension A`,
`closedOfFilter P ≤ x ↔ ¬ (x ≤ openOfIdeal (A \ P))`. -/
theorem closedOfFilter_le_iff_not_le_complIdeal (P : {P : Order.PFilter A // P.IsPrime})
    (x : CanonicalExtension A) :
    closedOfFilter P.val ≤ x ↔ ¬ x ≤ openOfIdeal ((Order.Ideal.primeComplEquiv A).symm P).val := by
  refine ⟨fun hPx hxJ ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨c, hcP, hcJ⟩ := closedOfFilter_le_openOfIdeal_iff.mp (hPx.trans hxJ)
    exact ((mem_symm_primeComplEquiv_iff P c).mp hcJ) hcP
  · rw [closedOfFilter_le_iff]
    by_contra hmem
    rw [← lowerPolar_intent] at hmem
    simp only [mem_lowerPolar_iff, not_forall] at hmem
    obtain ⟨I, hIx, hnotpol⟩ := hmem
    have hIJ : I ≤ ((Order.Ideal.primeComplEquiv A).symm P).val := fun a haI ↦
      (mem_symm_primeComplEquiv_iff P a).mpr fun haP ↦ hnotpol ⟨a, haP, haI⟩
    exact hnot ((le_openOfIdeal_iff.mpr hIx).trans (openOfIdeal_mono hIJ))

/-- For any prime ideal `J` of `A` and any `x : CanonicalExtension A`,
`x ≤ openOfIdeal J ↔ ¬ (closedOfFilter (A \ J) ≤ x)`. -/
theorem le_openOfIdeal_iff_not_complFilter_le (J : {J : Order.Ideal A // J.IsPrime})
    (x : CanonicalExtension A) :
    x ≤ openOfIdeal J.val ↔ ¬ closedOfFilter (Order.Ideal.primeComplEquiv A J).val ≤ x := by
  let P : {P : Order.PFilter A // P.IsPrime} := Order.Ideal.primeComplEquiv A J
  have hJP : ((Order.Ideal.primeComplEquiv A).symm P).val = J.val :=
    congrArg Subtype.val ((Order.Ideal.primeComplEquiv A).symm_apply_apply J)
  have h := closedOfFilter_le_iff_not_le_complIdeal P x
  rw [hJP] at h
  exact iff_not_comm.mp h

/-- Every prime filter element `closedOfFilter P.val` is completely join-prime in
`Order.CanonicalExtension A`. -/
theorem completelyJoinPrime_closedOfFilter (P : {P : Order.PFilter A // P.IsPrime})
    {S : Set (CanonicalExtension A)} (h : closedOfFilter P.val ≤ sSup S) :
    ∃ x ∈ S, closedOfFilter P.val ≤ x := by
  by_contra! hnone
  have hle : sSup S ≤ openOfIdeal ((Order.Ideal.primeComplEquiv A).symm P).val :=
    sSup_le fun x hxS ↦ by_contra fun hnot ↦
      hnone x hxS ((closedOfFilter_le_iff_not_le_complIdeal P x).mpr hnot)
  exact (closedOfFilter_le_iff_not_le_complIdeal P (sSup S)).mp h hle

/-- Every prime ideal element `openOfIdeal J.val` is completely meet-prime in
`Order.CanonicalExtension A`. -/
theorem completelyMeetPrime_openOfIdeal (J : {J : Order.Ideal A // J.IsPrime})
    {S : Set (CanonicalExtension A)} (h : sInf S ≤ openOfIdeal J.val) :
    ∃ x ∈ S, x ≤ openOfIdeal J.val := by
  by_contra! hnone
  have hle : closedOfFilter (Order.Ideal.primeComplEquiv A J).val ≤ sInf S :=
    le_sInf fun x hxS ↦ by
      by_contra hnot
      exact hnone x hxS ((le_openOfIdeal_iff_not_complFilter_le J x).mpr hnot)
  exact (le_openOfIdeal_iff_not_complFilter_le J (sInf S)).mp h hle

/-- Every prime filter element `closedOfFilter P.val` is completely join-irreducible. -/
theorem completeSupIrred_closedOfFilter (P : {P : Order.PFilter A // P.IsPrime}) :
    CompleteSupIrred (closedOfFilter P.val) := by
  intro S hS
  obtain ⟨x, hxS, hPx⟩ := completelyJoinPrime_closedOfFilter P (le_of_eq hS)
  exact le_antisymm (hS ▸ le_sSup hxS) hPx ▸ hxS

/-- Every prime ideal element `openOfIdeal J.val` is completely meet-irreducible. -/
theorem completeInfIrred_openOfIdeal (J : {J : Order.Ideal A // J.IsPrime}) :
    CompleteInfIrred (openOfIdeal J.val) := by
  intro S hS
  obtain ⟨x, hxS, hxJ⟩ := completelyMeetPrime_openOfIdeal J (le_of_eq hS.symm)
  exact le_antisymm hxJ (hS ▸ sInf_le hxS) ▸ hxS

/-- Prime separation in `CanonicalExtension A`: if `¬ u ≤ v`, there exists a prime filter `P`
of `A` such that `closedOfFilter P.val ≤ u` and `¬ closedOfFilter P.val ≤ v`. -/
theorem exists_isPrime_closedOfFilter_le_not_le {u v : CanonicalExtension A} (huv : ¬ u ≤ v) :
    ∃ P : {P : Order.PFilter A // P.IsPrime},
      closedOfFilter P.val ≤ u ∧ ¬ closedOfFilter P.val ≤ v := by
  have hex : ∃ F ∈ u.extent, ∃ I ∈ v.intent, ¬ closedOfFilter F ≤ openOfIdeal I := by
    by_contra! hall
    refine huv ?_
    rw [eq_sSup_closedOfFilter u, eq_sInf_openOfIdeal v]
    refine sSup_le ?_
    rintro _ ⟨F, hFu, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨I, hIv, rfl⟩
    exact hall F hFu I hIv
  obtain ⟨F, hFu, I, hIv, hFI⟩ := hex
  have hdisj : Disjoint (F : Set A) (I : Set A) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun hne ↦ hFI (closedOfFilter_le_openOfIdeal_iff.mpr hne)
  obtain ⟨P, hPprime, hFP, hPI⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨P, hPprime⟩, (closedOfFilter_anti hFP).trans (closedOfFilter_le_iff.mpr hFu), ?_⟩
  intro hPv
  have hP_le_I := hPv.trans (le_openOfIdeal_iff.mpr hIv)
  obtain ⟨c, hcP, hcI⟩ := closedOfFilter_le_openOfIdeal_iff.mp hP_le_I
  exact Set.disjoint_left.mp hPI hcP hcI

/-- Dual prime separation in `CanonicalExtension A`: if `¬ u ≤ v`, there exists a prime ideal
`J` of `A` such that `v ≤ openOfIdeal J.val` and `¬ u ≤ openOfIdeal J.val`. -/
theorem exists_isPrime_le_openOfIdeal_not_le {u v : CanonicalExtension A} (huv : ¬ u ≤ v) :
    ∃ J : {J : Order.Ideal A // J.IsPrime}, v ≤ openOfIdeal J.val ∧ ¬ u ≤ openOfIdeal J.val := by
  obtain ⟨P, hPu, hPv⟩ := exists_isPrime_closedOfFilter_le_not_le huv
  let J : {J : Order.Ideal A // J.IsPrime} := (Order.Ideal.primeComplEquiv A).symm P
  refine ⟨J, by_contra fun hnot ↦ hPv ((closedOfFilter_le_iff_not_le_complIdeal P v).mpr hnot),
    fun huJ ↦ (closedOfFilter_le_iff_not_le_complIdeal P u).mp hPu huJ⟩

/-- Join-density of `CompleteSupIrred` elements (`J^∞(A^δ)`) in `Order.CanonicalExtension A`. -/
theorem isSupDense_completeSupIrred :
    IsSupDense {x : CanonicalExtension A | CompleteSupIrred x} := by
  rw [isSupDense_iff_eq_sSup]
  intro u
  refine le_antisymm ?_ (sSup_le fun _ hx ↦ hx.2)
  by_contra hnot
  obtain ⟨P, hPu, hPnot⟩ := exists_isPrime_closedOfFilter_le_not_le hnot
  exact hPnot (le_sSup ⟨completeSupIrred_closedOfFilter P, hPu⟩)

/-- Meet-density of `CompleteInfIrred` elements (`M^∞(A^δ)`) in `Order.CanonicalExtension A`. -/
theorem isInfDense_completeInfIrred :
    IsInfDense {y : CanonicalExtension A | CompleteInfIrred y} := by
  rw [isInfDense_iff_eq_sInf]
  intro u
  refine le_antisymm (le_sInf fun _ hy ↦ hy.2) ?_
  by_contra hnot
  obtain ⟨J, hJu, hnotJ⟩ := exists_isPrime_le_openOfIdeal_not_le hnot
  exact hnotJ (sInf_le ⟨completeInfIrred_openOfIdeal J, hJu⟩)

/-- Characterization of completely join-irreducible elements of `Order.CanonicalExtension A` as
prime filter elements `closedOfFilter P`. -/
theorem completeSupIrred_iff_exists_isPrime {j : CanonicalExtension A} :
    CompleteSupIrred j ↔ ∃ P : Order.PFilter A, P.IsPrime ∧ j = closedOfFilter P := by
  refine ⟨fun hj ↦ ?_, fun ⟨P, hP, hj⟩ ↦ hj ▸ completeSupIrred_closedOfFilter ⟨P, hP⟩⟩
  let S : Set (CanonicalExtension A) :=
    {k | (∃ P : Order.PFilter A, P.IsPrime ∧ k = closedOfFilter P) ∧ k ≤ j}
  have hjS : j = sSup S := by
    refine le_antisymm ?_ (sSup_le fun _ hk ↦ hk.2)
    by_contra hnot
    obtain ⟨P, hPj, hPnot⟩ := exists_isPrime_closedOfFilter_le_not_le hnot
    exact hPnot (le_sSup ⟨⟨P.val, P.property, rfl⟩, hPj⟩)
  obtain ⟨⟨P, hP, rfl⟩, _⟩ := hj S hjS
  exact ⟨P, hP, rfl⟩

/-- Characterization of completely meet-irreducible elements of `Order.CanonicalExtension A` as
prime ideal elements `openOfIdeal J`. -/
theorem completeInfIrred_iff_exists_isPrime {m : CanonicalExtension A} :
    CompleteInfIrred m ↔ ∃ J : Order.Ideal A, J.IsPrime ∧ m = openOfIdeal J := by
  refine ⟨fun hm ↦ ?_, fun ⟨J, hJ, hm⟩ ↦ hm ▸ completeInfIrred_openOfIdeal ⟨J, hJ⟩⟩
  let S : Set (CanonicalExtension A) :=
    {o | (∃ J : Order.Ideal A, J.IsPrime ∧ o = openOfIdeal J) ∧ m ≤ o}
  have hmS : m = sInf S := by
    refine le_antisymm (le_sInf fun _ ho ↦ ho.2) ?_
    by_contra hnot
    obtain ⟨J, hmJ, hnotJ⟩ := exists_isPrime_le_openOfIdeal_not_le hnot
    exact hnotJ (sInf_le ⟨⟨J.val, J.property, rfl⟩, hmJ⟩)
  obtain ⟨⟨J, hJ, rfl⟩, _⟩ := hm S hmS
  exact ⟨J, hJ, rfl⟩

/-- Every completely join-irreducible element `j : CanonicalExtension A` is completely
join-prime. -/
theorem CompleteSupIrred.completelyJoinPrime {j : CanonicalExtension A} (hj : CompleteSupIrred j)
    {S : Set (CanonicalExtension A)} (h : j ≤ sSup S) :
    ∃ x ∈ S, j ≤ x := by
  obtain ⟨P, hP, rfl⟩ := completeSupIrred_iff_exists_isPrime.mp hj
  exact completelyJoinPrime_closedOfFilter ⟨P, hP⟩ h

/-- Every completely meet-irreducible element `m : CanonicalExtension A` is completely
meet-prime. -/
theorem CompleteInfIrred.completelyMeetPrime {m : CanonicalExtension A} (hm : CompleteInfIrred m)
    {S : Set (CanonicalExtension A)} (h : sInf S ≤ m) :
    ∃ x ∈ S, x ≤ m := by
  obtain ⟨J, hJ, rfl⟩ := completeInfIrred_iff_exists_isPrime.mp hm
  exact completelyMeetPrime_openOfIdeal ⟨J, hJ⟩ h

/-- The prime filter `P_j = {a : A | j ≤ toCE a}` associated with a completely join-irreducible
element `j : Order.CanonicalExtension A`. -/
@[expose]
def primeFilterOfCompleteSupIrred (j : CanonicalExtension A) (hj : CompleteSupIrred j) :
    {P : Order.PFilter A // P.IsPrime} :=
  let F : Order.PFilter A :=
    { dual :=
        { carrier := {a : Aᵒᵈ | j ≤ toCE (OrderDual.ofDual a)}
          lower' := fun {_ _} hab ha ↦
            ha.trans (toCE_mono (OrderDual.ofDual_le_ofDual.mpr hab))
          nonempty' := by
            obtain ⟨P, _, rfl⟩ := completeSupIrred_iff_exists_isPrime.mp hj
            obtain ⟨a, ha⟩ := P.nonempty
            exact ⟨OrderDual.toDual a, closedOfFilter_le_toCE_iff.mpr ha⟩
          directed' := fun a ha b hb ↦ by
            obtain ⟨P, _, rfl⟩ := completeSupIrred_iff_exists_isPrime.mp hj
            have ha' : OrderDual.ofDual a ∈ P := closedOfFilter_le_toCE_iff.mp ha
            have hb' : OrderDual.ofDual b ∈ P := closedOfFilter_le_toCE_iff.mp hb
            obtain ⟨c, hc, hca, hcb⟩ := P.directed _ ha' _ hb'
            exact ⟨OrderDual.toDual c, closedOfFilter_le_toCE_iff.mpr hc, hca, hcb⟩ } }
  ⟨F, by
    obtain ⟨P, hPprime, hjP⟩ := completeSupIrred_iff_exists_isPrime.mp hj
    have heq : F = P := by
      ext x
      rw [SetLike.mem_coe, SetLike.mem_coe]
      change j ≤ toCE x ↔ x ∈ P
      rw [hjP, closedOfFilter_le_toCE_iff]
    simpa only [heq] using hPprime⟩

@[simp, grind =]
theorem mem_primeFilterOfCompleteSupIrred_iff {j : CanonicalExtension A}
    (hj : CompleteSupIrred j) {a : A} :
    a ∈ (primeFilterOfCompleteSupIrred j hj).val ↔ j ≤ toCE a := Iff.rfl

@[simp]
theorem closedOfFilter_primeFilterOfCompleteSupIrred {j : CanonicalExtension A}
    (hj : CompleteSupIrred j) :
    closedOfFilter (primeFilterOfCompleteSupIrred j hj).val = j := by
  obtain ⟨P, _, rfl⟩ := completeSupIrred_iff_exists_isPrime.mp hj
  have heq : (primeFilterOfCompleteSupIrred (closedOfFilter P) hj).val = P := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_primeFilterOfCompleteSupIrred_iff hj,
      closedOfFilter_le_toCE_iff]
  rw [heq]

/-- Order isomorphism between the order-dual poset of prime filters of `A` and the poset of
completely join-irreducible elements `J^∞(A^δ)` of `Order.CanonicalExtension A`. -/
@[expose]
def primeFilterOrderIsoCompleteSupIrred :
    {P : Order.PFilter A // P.IsPrime}ᵒᵈ ≃o {j : CanonicalExtension A // CompleteSupIrred j} where
  toFun P := ⟨closedOfFilter (OrderDual.ofDual P).val,
    completeSupIrred_closedOfFilter (OrderDual.ofDual P)⟩
  invFun j := OrderDual.toDual (primeFilterOfCompleteSupIrred j.val j.property)
  left_inv P := by
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe]
    change closedOfFilter (OrderDual.ofDual P).val ≤ toCE x ↔ x ∈ (OrderDual.ofDual P).val
    exact closedOfFilter_le_toCE_iff
  right_inv j := Subtype.ext (closedOfFilter_primeFilterOfCompleteSupIrred j.property)
  map_rel_iff' {P Q} := by
    change closedOfFilter (OrderDual.ofDual P).val ≤ closedOfFilter (OrderDual.ofDual Q).val ↔
      P ≤ Q
    rw [closedOfFilter_le_closedOfFilter_iff]
    rfl

@[simp, grind =]
theorem primeFilterOrderIsoCompleteSupIrred_apply
    (P : {P : Order.PFilter A // P.IsPrime}ᵒᵈ) :
    (primeFilterOrderIsoCompleteSupIrred P).val = closedOfFilter (OrderDual.ofDual P).val := rfl

/-- The prime ideal `I_m = {a : A | toCE a ≤ m}` associated with a completely meet-irreducible
element `m : Order.CanonicalExtension A`. -/
@[expose]
def primeIdealOfCompleteInfIrred (m : CanonicalExtension A) (hm : CompleteInfIrred m) :
    {J : Order.Ideal A // J.IsPrime} :=
  let J₀ : Order.Ideal A :=
    { carrier := {a : A | toCE a ≤ m}
      lower' := fun {_ _} hab hb ↦ (toCE_mono hab).trans hb
      nonempty' := by
        obtain ⟨J, _, rfl⟩ := completeInfIrred_iff_exists_isPrime.mp hm
        obtain ⟨a, ha⟩ := J.nonempty
        exact ⟨a, toCE_le_openOfIdeal_iff.mpr ha⟩
      directed' := fun a ha b hb ↦ by
        obtain ⟨J, _, rfl⟩ := completeInfIrred_iff_exists_isPrime.mp hm
        obtain ⟨c, hc, hac, hbc⟩ := J.directed a (toCE_le_openOfIdeal_iff.mp ha) b
          (toCE_le_openOfIdeal_iff.mp hb)
        exact ⟨c, toCE_le_openOfIdeal_iff.mpr hc, hac, hbc⟩ }
  ⟨J₀, by
    obtain ⟨J, hJprime, hmJ⟩ := completeInfIrred_iff_exists_isPrime.mp hm
    have heq : J₀ = J := by
      ext x
      rw [SetLike.mem_coe, SetLike.mem_coe]
      change toCE x ≤ m ↔ x ∈ J
      rw [hmJ, toCE_le_openOfIdeal_iff]
    simpa only [heq] using hJprime⟩

@[simp, grind =]
theorem mem_primeIdealOfCompleteInfIrred_iff {m : CanonicalExtension A}
    (hm : CompleteInfIrred m) {a : A} :
    a ∈ (primeIdealOfCompleteInfIrred m hm).val ↔ toCE a ≤ m := Iff.rfl

@[simp]
theorem openOfIdeal_primeIdealOfCompleteInfIrred {m : CanonicalExtension A}
    (hm : CompleteInfIrred m) :
    openOfIdeal (primeIdealOfCompleteInfIrred m hm).val = m := by
  obtain ⟨J, _, rfl⟩ := completeInfIrred_iff_exists_isPrime.mp hm
  have heq : (primeIdealOfCompleteInfIrred (openOfIdeal J) hm).val = J := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_primeIdealOfCompleteInfIrred_iff hm,
      toCE_le_openOfIdeal_iff]
  rw [heq]

/-! ### Canonical `κ` map and Wille concept reconstruction -/

/-- Canonical pairing map `κ(j) := ⋁ {i' ∈ J^∞(A^δ) | ¬ (j ≤ i')}` on `Order.CanonicalExtension A`.
-/
@[expose]
def kappa (j : CanonicalExtension A) : CanonicalExtension A :=
  sSup {i' : CanonicalExtension A | CompleteSupIrred i' ∧ ¬ j ≤ i'}

/-- Definitional unfolding of `Order.CanonicalExtension.kappa`. -/
theorem kappa_def (j : CanonicalExtension A) :
    kappa j = sSup {i' : CanonicalExtension A | CompleteSupIrred i' ∧ ¬ j ≤ i'} := rfl

/-- Evaluation of `Order.CanonicalExtension.kappa` on a prime filter element `closedOfFilter P.val`
as `openOfIdeal (A \ P)`. -/
theorem kappa_closedOfFilter (P : {P : Order.PFilter A // P.IsPrime}) :
    kappa (closedOfFilter P.val) = openOfIdeal ((Order.Ideal.primeComplEquiv A).symm P).val := by
  rw [kappa_def]
  refine le_antisymm (sSup_le fun i' hi' ↦ ?_) ?_
  · exact by_contra fun hnot ↦ hi'.2 ((closedOfFilter_le_iff_not_le_complIdeal P i').mpr hnot)
  · have hsup := isSupDense_completeSupIrred.eq_sSup
      (openOfIdeal ((Order.Ideal.primeComplEquiv A).symm P).val)
    conv_lhs => rw [hsup]
    refine sSup_le fun i' hi' ↦ le_sSup ⟨hi'.1, fun hPi' ↦ ?_⟩
    exact (closedOfFilter_le_iff_not_le_complIdeal P i').mp hPi' hi'.2

/-- Fundamental separation equivalence for `kappa`: when `CompleteSupIrred j`,
`u ≤ kappa j ↔ ¬ j ≤ u`. -/
theorem le_kappa_iff_not_le {j : CanonicalExtension A} (hj : CompleteSupIrred j)
    (u : CanonicalExtension A) :
    u ≤ kappa j ↔ ¬ j ≤ u := by
  obtain ⟨P, hP, rfl⟩ := completeSupIrred_iff_exists_isPrime.mp hj
  rw [kappa_closedOfFilter ⟨P, hP⟩, closedOfFilter_le_iff_not_le_complIdeal ⟨P, hP⟩ u,
    not_not]

/-- When `j` is completely join-irreducible, `kappa j` is completely meet-irreducible. -/
theorem completeInfIrred_kappa {j : CanonicalExtension A} (hj : CompleteSupIrred j) :
    CompleteInfIrred (kappa j) := by
  obtain ⟨P, hP, rfl⟩ := completeSupIrred_iff_exists_isPrime.mp hj
  rw [kappa_closedOfFilter ⟨P, hP⟩]
  exact completeInfIrred_openOfIdeal ((Order.Ideal.primeComplEquiv A).symm ⟨P, hP⟩)

/-- Order isomorphism `κ : J^∞(A^δ) ≃o M^∞(A^δ)` between completely join-irreducible and
completely meet-irreducible elements of `Order.CanonicalExtension A`. -/
@[expose]
def kappaOrderIso :
    {j : CanonicalExtension A // CompleteSupIrred j} ≃o
      {m : CanonicalExtension A // CompleteInfIrred m} where
  toFun j := ⟨kappa j.val, completeInfIrred_kappa j.property⟩
  invFun m :=
    let P := Order.Ideal.primeComplEquiv A (primeIdealOfCompleteInfIrred m.val m.property)
    ⟨closedOfFilter P.val, completeSupIrred_closedOfFilter P⟩
  left_inv j := by
    apply Subtype.ext
    obtain ⟨P, hP, hj⟩ := completeSupIrred_iff_exists_isPrime.mp j.property
    have hm_eq : kappa j.val = openOfIdeal ((Order.Ideal.primeComplEquiv A).symm ⟨P, hP⟩).val := by
      rw [hj, kappa_closedOfFilter ⟨P, hP⟩]
    have hideal :
        (primeIdealOfCompleteInfIrred (kappa j.val) (completeInfIrred_kappa j.property)).val =
          ((Order.Ideal.primeComplEquiv A).symm ⟨P, hP⟩).val := by
      ext a
      rw [SetLike.mem_coe, SetLike.mem_coe,
        mem_primeIdealOfCompleteInfIrred_iff (completeInfIrred_kappa j.property), hm_eq,
        toCE_le_openOfIdeal_iff]
    have hPeq :
        Order.Ideal.primeComplEquiv A
            (primeIdealOfCompleteInfIrred (kappa j.val) (completeInfIrred_kappa j.property)) =
          ⟨P, hP⟩ := by
      apply Subtype.ext
      ext a
      rw [SetLike.mem_coe, SetLike.mem_coe, ← SetLike.mem_coe,
        Order.Ideal.coe_primeComplEquiv_apply, Set.mem_compl_iff, SetLike.mem_coe, hideal,
        mem_symm_primeComplEquiv_iff ⟨P, hP⟩, not_not]
    change closedOfFilter
      (Order.Ideal.primeComplEquiv A
        (primeIdealOfCompleteInfIrred (kappa j.val) (completeInfIrred_kappa j.property))).val =
      j.val
    rw [hPeq, ← hj]
  right_inv m := by
    apply Subtype.ext
    let J := primeIdealOfCompleteInfIrred m.val m.property
    let P := Order.Ideal.primeComplEquiv A J
    have hPJ : ((Order.Ideal.primeComplEquiv A).symm P).val = J.val :=
      congrArg Subtype.val ((Order.Ideal.primeComplEquiv A).symm_apply_apply J)
    change kappa (closedOfFilter P.val) = m.val
    rw [kappa_closedOfFilter P, hPJ, openOfIdeal_primeIdealOfCompleteInfIrred m.property]
  map_rel_iff' {j₁ j₂} := by
    change kappa j₁.val ≤ kappa j₂.val ↔ j₁.val ≤ j₂.val
    constructor
    · intro hkap
      by_contra hnot
      have hj₂le : j₂.val ≤ kappa j₁.val := (le_kappa_iff_not_le j₁.property j₂.val).mpr hnot
      have hj₂_not : ¬ j₂.val ≤ j₂.val :=
        (le_kappa_iff_not_le j₂.property j₂.val).mp (hj₂le.trans hkap)
      exact hj₂_not le_rfl
    · intro hj₁₂
      rw [le_kappa_iff_not_le j₂.property (kappa j₁.val)]
      intro hj₂_le
      have hj₁_le : j₁.val ≤ kappa j₁.val := hj₁₂.trans hj₂_le
      exact ((le_kappa_iff_not_le j₁.property j₁.val).mp hj₁_le) le_rfl

@[simp, grind =]
theorem kappaOrderIso_apply (j : {j : CanonicalExtension A // CompleteSupIrred j}) :
    (kappaOrderIso j).val = kappa j.val := rfl

/-- Wille reconstruction for `Order.CanonicalExtension A`: `A^δ` is order-isomorphic to the
concept lattice of `({j // CompleteSupIrred j}, {m // CompleteInfIrred m}, ≤)`. -/
@[expose]
def orderIsoConceptCompleteIrred :
    CanonicalExtension A ≃o
      Concept {j : CanonicalExtension A // CompleteSupIrred j}
        {m : CanonicalExtension A // CompleteInfIrred m}
        (fun j m ↦ (j : CanonicalExtension A) ≤ (m : CanonicalExtension A)) :=
  Concept.orderIsoOfCompleteIrred isSupDense_completeSupIrred isInfDense_completeInfIrred

end PrimeIrred

/-! ### Completely distributive bi-Heyting lattice structure and residual preservation -/

section CompletelyDistrib

/-- Prime-filter representation embedding `u ↦ {P | closedOfFilter P.1 ≤ u}` into
`Set {P : Order.PFilter A // P.IsPrime}`. -/
@[expose]
def primeRep {A : Type u} [DistribLattice A] (u : CanonicalExtension A) :
    Set {P : Order.PFilter A // P.IsPrime} :=
  {P | closedOfFilter P.val ≤ u}

/-- Definitional unfolding of `Order.CanonicalExtension.primeRep`. -/
theorem primeRep_def {A : Type u} [DistribLattice A] (u : CanonicalExtension A) :
    primeRep u = {P | closedOfFilter P.val ≤ u} := rfl

/-- The prime-filter representation `primeRep` reflects and preserves the order on
`CanonicalExtension A`. -/
@[simp, grind =]
theorem primeRep_le_iff {A : Type u} [DistribLattice A] {u v : CanonicalExtension A} :
    primeRep u ⊆ primeRep v ↔ u ≤ v := by
  refine ⟨fun hsub ↦ ?_, fun huv P hPu ↦ hPu.trans huv⟩
  by_contra hnot
  obtain ⟨P, hPu, hPv⟩ := exists_isPrime_closedOfFilter_le_not_le hnot
  exact hPv (hsub hPu)

/-- The prime-filter representation `primeRep` is injective. -/
theorem primeRep_injective {A : Type u} [DistribLattice A] :
    Function.Injective (primeRep (A := A)) :=
  fun _ _ h ↦ le_antisymm (primeRep_le_iff.mp h.subset) (primeRep_le_iff.mp h.symm.subset)

/-- `primeRep` preserves arbitrary suprema. -/
@[simp, grind =]
theorem primeRep_sSup {A : Type u} [DistribLattice A] (S : Set (CanonicalExtension A)) :
    primeRep (sSup S) = ⨆ x ∈ S, primeRep x := by
  ext P
  simp only [primeRep, Set.mem_ofPred_eq, Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop]
  exact ⟨completelyJoinPrime_closedOfFilter P, fun ⟨x, hxS, hPx⟩ ↦ hPx.trans (le_sSup hxS)⟩

/-- `primeRep` preserves arbitrary infima. -/
@[simp, grind =]
theorem primeRep_sInf {A : Type u} [DistribLattice A] (S : Set (CanonicalExtension A)) :
    primeRep (sInf S) = ⨅ x ∈ S, primeRep x := by
  ext P
  simp only [primeRep, Set.mem_ofPred_eq, Set.iInf_eq_iInter, Set.mem_iInter, le_sInf_iff]

/-- Complete distributivity law `(⨅ i, ⨆ j, f i j) = ⨆ g, ⨅ i, f i (g i)` on
`Order.CanonicalExtension A` when `A` is a distributive lattice. -/
theorem iInf_iSup_eq {A : Type u} [DistribLattice A]
    {ι : Type u} {κ : ι → Type u} (f : ∀ a, κ a → CanonicalExtension A) :
    ⨅ i, ⨆ j, f i j = ⨆ g : ∀ i, κ i, ⨅ i, f i (g i) :=
  (Function.Injective.completelyDistribLatticeMinimalAxioms
    CompletelyDistribLattice.MinimalAxioms.of
    primeRep primeRep_injective primeRep_sSup primeRep_sInf).iInf_iSup_eq f

/-- When `A` is a distributive lattice, `Order.CanonicalExtension A` is a
`CompletelyDistribLattice` (and in particular a `CompleteDistribLattice`, `BiheytingAlgebra`,
`Frame`, and `Coframe`). -/
@[instance_reducible]
instance instCompletelyDistribLattice (A : Type u) [DistribLattice A] :
    CompletelyDistribLattice (CanonicalExtension A) :=
  fast_instance% CompletelyDistribLattice.ofMinimalAxioms ⟨iInf_iSup_eq⟩

/-- Every prime filter element is finitely join-prime (`SupPrime`). -/
theorem supPrime_closedOfFilter {A : Type u} [DistribLattice A]
    (P : {P : Order.PFilter A // P.IsPrime}) :
    SupPrime (closedOfFilter P.val) :=
  (completeSupIrred_closedOfFilter P).supIrred.supPrime

/-- Every completely join-irreducible element `j : CanonicalExtension A` is finitely join-prime. -/
theorem CompleteSupIrred.supPrime {A : Type u} [DistribLattice A] {j : CanonicalExtension A}
    (hj : CompleteSupIrred j) :
    SupPrime j := by
  obtain ⟨P, hP, rfl⟩ := completeSupIrred_iff_exists_isPrime.mp hj
  exact supPrime_closedOfFilter ⟨P, hP⟩

end CompletelyDistrib

section ResidualPreservation

/-- For any Heyting algebra `A`, `toCE` preserves Heyting implication:
`toCE (a ⇨ b) = toCE a ⇨ toCE b`. -/
@[simp, grind =]
theorem toCE_himp {A : Type u} [HeytingAlgebra A] (a b : A) :
    toCE (a ⇨ b) = toCE a ⇨ toCE b := by
  refine le_antisymm ?_ ?_
  · rw [le_himp_iff, ← toCE_inf]
    exact toCE_mono himp_inf_le
  · rw [le_iff_forall_isClosed_le]
    intro k hk hkle
    rw [le_himp_iff] at hkle
    have hinf_le : k ⊓ toCE a ≤ toCE b := hkle
    obtain ⟨a₁, a₂, hka₁, haa₂, ha_inf⟩ :=
      inf_isClosed_le_isOpen_iff hk (isClosed_toCE a) (isOpen_toCE b) |>.mp hinf_le
    have hle_a₁ : a₁ ⊓ a ≤ b := by
      have haa₂' : a ≤ a₂ := toCE_le_toCE_iff.mp haa₂
      exact (inf_le_inf_left a₁ haa₂').trans (toCE_le_toCE_iff.mp ha_inf)
    exact hka₁.trans (toCE_mono (le_himp_iff.mpr hle_a₁))

/-- For any co-Heyting algebra `A`, `toCE` preserves co-Heyting subtraction:
`toCE (b \ a) = toCE b \ toCE a`. -/
@[simp, grind =]
theorem toCE_sdiff {A : Type u} [CoheytingAlgebra A] (b a : A) :
    toCE (b \ a) = toCE b \ toCE a := by
  refine le_antisymm ?_ ?_
  · rw [le_iff_forall_le_isOpen]
    intro o ho hle
    have hsup : toCE b ≤ o ⊔ toCE a := (sdiff_le_iff.mp hle).trans (by rw [sup_comm])
    obtain ⟨b₁, b₂, hb₁o, hb₂a, hsup'⟩ :=
      isClosed_le_sup_isOpen_iff (isClosed_toCE b) ho (isOpen_toCE a) |>.mp hsup
    have hble : b ≤ a ⊔ b₁ :=
      (toCE_le_toCE_iff.mp hsup').trans
        ((sup_le_sup_left (toCE_le_toCE_iff.mp hb₂a) b₁).trans (sup_comm b₁ a).le)
    exact (toCE_mono (sdiff_le_iff.mpr hble)).trans hb₁o
  · rw [sdiff_le_iff, ← toCE_sup]
    exact toCE_mono ((le_sdiff_sup).trans (sup_comm (b \ a) a).le)

/-- For any co-Heyting algebra `A`, closed element `k`, and `a : A`,
`k \ toCE a = ⨅ (b : A) (_ : k ≤ toCE b), toCE (b \ a)`. -/
theorem sdiff_toCE_eq_iInf {A : Type u} [CoheytingAlgebra A]
    {k : CanonicalExtension A} (hk : IsClosed k) (a : A) :
    k \ toCE a = ⨅ (b : A) (_ : k ≤ toCE b), toCE (b \ a) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun b hkb ↦ ?_
    rw [toCE_sdiff b a]
    exact sdiff_le_sdiff_right hkb
  · rw [le_iff_forall_le_isOpen]
    intro o ho hle
    have hsup : k ≤ o ⊔ toCE a := (sdiff_le_iff.mp hle).trans (by rw [sup_comm])
    obtain ⟨b₁, b₂, hb₁o, hb₂a, hsup'⟩ :=
      isClosed_le_sup_isOpen_iff hk ho (isOpen_toCE a) |>.mp hsup
    rcases hk with ⟨F, rfl⟩
    rw [closedOfFilter_eq_iInf F] at hsup'
    obtain ⟨d, hdF, hdb⟩ := (iInf_le_toCE_of_directed F.nonempty F.directed).mp hsup'
    have hda : d ≤ a ⊔ b₁ :=
      hdb.trans ((sup_le_sup_left (toCE_le_toCE_iff.mp hb₂a) b₁).trans (sup_comm b₁ a).le)
    have hds : toCE (d \ a) ≤ o := (toCE_mono (sdiff_le_iff.mpr hda)).trans hb₁o
    exact (iInf₂_le d (closedOfFilter_le_toCE_iff.mpr hdF)).trans hds

/-- For any co-Heyting algebra `A`, closed element `k`, and `a : A`, `k \ toCE a` is closed. -/
theorem isClosed_sdiff_toCE {A : Type u} [CoheytingAlgebra A]
    {k : CanonicalExtension A} (hk : IsClosed k) (a : A) :
    IsClosed (k \ toCE a) := by
  rw [sdiff_toCE_eq_iInf hk a]
  rcases hk with ⟨F, rfl⟩
  let D : Set A := (· \ a) '' (F : Set A)
  have hne : D.Nonempty := F.nonempty.image (· \ a)
  have hdir : DirectedOn (· ≥ ·) D := by
    rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩
    obtain ⟨c, hc, hcb₁, hcb₂⟩ := F.directed b₁ hb₁ b₂ hb₂
    exact ⟨c \ a, ⟨c, hc, rfl⟩, sdiff_le_sdiff_right hcb₁, sdiff_le_sdiff_right hcb₂⟩
  have heq : (⨅ (b : A) (_ : closedOfFilter F ≤ toCE b), toCE (b \ a)) =
      ⨅ x ∈ D, toCE x := by
    refine le_antisymm (le_iInf₂ ?_) (le_iInf₂ fun b hb ↦ ?_)
    · rintro _ ⟨b, hb, rfl⟩
      exact iInf₂_le b (closedOfFilter_le_toCE_iff.mpr hb)
    · exact iInf₂_le (b \ a) ⟨b, closedOfFilter_le_toCE_iff.mp hb, rfl⟩
  rw [heq]
  exact isClosed_iInf_of_directed hne hdir

end ResidualPreservation

section BooleanProperties

variable {A : Type u} [BooleanAlgebra A]

/-- For a Boolean algebra `A`, for any prime filters `P` and `Q`,
`closedOfFilter Q.val ≤ closedOfFilter P.val` iff `Q = P`. -/
theorem closedOfFilter_isPrime_le_iff {P Q : {P : Order.PFilter A // P.IsPrime}} :
    closedOfFilter Q.val ≤ closedOfFilter P.val ↔ Q = P := by
  refine ⟨fun hQP ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  rw [closedOfFilter_le_closedOfFilter_iff] at hQP
  apply Subtype.ext
  ext a
  rw [SetLike.mem_coe, SetLike.mem_coe]
  refine ⟨fun haQ ↦ ?_, fun haP ↦ hQP haP⟩
  by_contra haP
  have hcaP : aᶜ ∈ P.val := Order.PFilter.compl_mem_iff_notMem.mpr haP
  have hbot : a ⊓ aᶜ ∈ Q.val := Q.val.inf_mem haQ (hQP hcaP)
  rw [inf_compl_eq_bot] at hbot
  exact Q.val.bot_notMem hbot

/-- For a Boolean algebra `A`, every prime filter element `closedOfFilter P` is an atom of
`CanonicalExtension A`. -/
theorem isAtom_closedOfFilter_of_isPrime {P : Order.PFilter A} (hP : P.IsPrime) :
    IsAtom (closedOfFilter P) := by
  refine ⟨?_, fun x hlt ↦ ?_⟩
  · intro hbot
    have hmem : (⊥ : A) ∈ P := by
      rw [← closedOfFilter_le_toCE_iff, hbot, toCE_bot]
    exact P.bot_notMem hmem
  · by_contra hne_bot
    have hnle : ¬ x ≤ ⊥ := fun hle ↦ hne_bot (le_antisymm hle bot_le)
    obtain ⟨Q, hQx, _⟩ := exists_isPrime_closedOfFilter_le_not_le hnle
    have hQP : closedOfFilter Q.val ≤ closedOfFilter P := hQx.trans hlt.le
    have hQeq : Q = ⟨P, hP⟩ := (closedOfFilter_isPrime_le_iff (P := ⟨P, hP⟩) (Q := Q)).mp hQP
    have hPx : closedOfFilter P ≤ x := by simpa [hQeq] using hQx
    exact hlt.not_ge hPx

/-- In the canonical extension of a Boolean algebra `A`, every element satisfies `u ⊔ uᶜ = ⊤`. -/
theorem sup_compl_eq_top (u : CanonicalExtension A) : u ⊔ uᶜ = ⊤ := by
  refine le_antisymm le_top ?_
  by_contra hnot
  obtain ⟨P, -, hPnot⟩ := exists_isPrime_closedOfFilter_le_not_le hnot
  have hPu : ¬ closedOfFilter P.val ≤ u := fun h ↦ hPnot (h.trans le_sup_left)
  have hPdisj : closedOfFilter P.val ⊓ u ≤ ⊥ := by
    by_contra hnotbot
    obtain ⟨Q, hQinf, _⟩ := exists_isPrime_closedOfFilter_le_not_le hnotbot
    have hQP : closedOfFilter Q.val ≤ closedOfFilter P.val := hQinf.trans inf_le_left
    have heq := closedOfFilter_isPrime_le_iff.mp hQP
    exact hPu (heq ▸ hQinf.trans inf_le_right)
  have hPc : closedOfFilter P.val ≤ uᶜ := le_compl_iff_disjoint_right.mpr
    (disjoint_iff.mpr (bot_unique (inf_comm u (closedOfFilter P.val) ▸ hPdisj)))
  exact hPnot (hPc.trans le_sup_right)

/-- In the canonical extension of a Boolean algebra `A`, `toCE` preserves complements:
`toCE aᶜ = (toCE a)ᶜ`. -/
@[simp, grind =]
theorem toCE_compl (a : A) : toCE aᶜ = (toCE a)ᶜ := by
  refine le_antisymm ?_ ?_
  · rw [le_compl_iff_disjoint_right, disjoint_iff, ← toCE_inf, compl_inf_eq_bot, toCE_bot]
  · calc (toCE a)ᶜ
        = (toCE a)ᶜ ⊓ ⊤ := (inf_top_eq _).symm
      _ = (toCE a)ᶜ ⊓ (toCE a ⊔ toCE aᶜ) := by
          rw [← toCE_sup, _root_.sup_compl_eq_top, toCE_top]
      _ = ((toCE a)ᶜ ⊓ toCE a) ⊔ ((toCE a)ᶜ ⊓ toCE aᶜ) := inf_sup_left _ _ _
      _ = ⊥ ⊔ ((toCE a)ᶜ ⊓ toCE aᶜ) := by rw [compl_inf_self]
      _ = (toCE a)ᶜ ⊓ toCE aᶜ := bot_sup_eq _
      _ ≤ toCE aᶜ := inf_le_right

end BooleanProperties

end Order.CanonicalExtension
