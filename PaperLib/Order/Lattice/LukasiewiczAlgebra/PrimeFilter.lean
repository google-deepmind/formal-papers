/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.LukasiewiczAlgebra.Basic
public import PaperLib.Topology.Spectral.QuantifierAlgebra
import PaperLib.Logic.NonClassical.ModalAlgebra

/-!
# Prime Filters of De Morgan, Kleene, and Three-Valued Łukasiewicz Algebras

This module develops the prime-filter duality, Białynicki-Birula–Rasiowa involution, chain
decomposition, and Stone order-embedding for De Morgan algebras, Kleene lattices, and three-valued
Łukasiewicz algebras.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `InvolutionLattice.DeMorganAlgebra.PrimeFilter`: the partially ordered type of prime order
  filters on a De Morgan algebra, equipped with `SetLike` and inclusion order.
* `InvolutionLattice.DeMorganAlgebra.bbrInvPFilter`, `InvolutionLattice.DeMorganAlgebra.bbrInv`,
  `InvolutionLattice.DeMorganAlgebra.bbrInvOrderIso`: the Białynicki-Birula–Rasiowa
  order-reversing involution $g(P) = \{x \in L \mid x' \notin P\}$ on prime filters.
* `Order.ThreeValuedLukasiewiczAlgebra.chainRel`: the comparability equivalence relation
  $P \sim Q \iff P \le Q \lor Q \le P$ on prime filters of a three-valued Łukasiewicz algebra.
* `Order.ThreeValuedLukasiewiczAlgebra.stoneSet`, `Order.ThreeValuedLukasiewiczAlgebra.stoneHom`:
  the Stone representation map $x \mapsto \{P \mid x \in P\}$ bundled as a `BoundedLatticeHom`.
* `KleeneThreeChain.midPrimeFilter`, `KleeneThreeChain.topPrimeFilter`,
  `DeMorganDiamond.firstTruePrimeFilter`: concrete prime-filter positive and sharpness witnesses.

## Main results

* `InvolutionLattice.DeMorganAlgebra.bbrInv_antitone`,
  `InvolutionLattice.DeMorganAlgebra.bbrInv_bbrInv`,
  `InvolutionLattice.DeMorganAlgebra.bbrInv_le_iff_le_bbrInv`: order-reversing involution laws for
  the Białynicki-Birula–Rasiowa map.
* `InvolutionLattice.DeMorganAlgebra.bbrInv_comparable_of_kleene`,
  `Order.ThreeValuedLukasiewiczAlgebra.bbrInv_comparable`: in every Kleene lattice (and hence every
  three-valued Łukasiewicz algebra), every prime filter is comparable with its conjugate.
* `Order.ThreeValuedLukasiewiczAlgebra.eq_of_bbrInv_le_of_le`,
  `Order.ThreeValuedLukasiewiczAlgebra.eq_of_le_bbrInv_of_le`,
  `Order.ThreeValuedLukasiewiczAlgebra.comparable_iff_eq_or_eq_bbrInv`,
  `Order.ThreeValuedLukasiewiczAlgebra.instIsEquivChainRel`: maximality/minimality and
  decomposition of the prime-filter spectrum into disjoint chains of cardinality at most $2$.
* `Order.ThreeValuedLukasiewiczAlgebra.stoneSet_le_iff`,
  `Order.ThreeValuedLukasiewiczAlgebra.stoneSet_injective`,
  `Order.ThreeValuedLukasiewiczAlgebra.inv_nabla_mem_iff_not_nabla_mem`,
  `Order.ThreeValuedLukasiewiczAlgebra.inv_delta_mem_iff_not_delta_mem`: Stone order-embedding and
  modal prime-filter complementation.
* `Order.ThreeValuedLukasiewiczAlgebra.exists_nontrivial_nonBoolean_chain_primeFilter`,
  `InvolutionLattice.DeMorganAlgebra.exists_deMorganAlgebra_not_bbrInv_comparable`: non-Boolean
  two-element chain witness on `KleeneThreeChain` and Kleene-regularity sharpness witness on
  `DeMorganDiamond`.

## References

* [A. Białynicki-Birula and H. Rasiowa, *On the Representation of Quasi-Boolean Algebras*][bbr1957]
  (1957), Bull. Acad. Polon. Sci. Cl. III 5, 259–261.
* [J. A. Kalman, *Lattices with Involution*][kalman1958] (1958), Trans. Amer. Math. Soc. 87,
  485–491, doi:10.1090/S0002-9947-1958-0095135-X.
* [A. Monteiro, *Sur les algèbres de Heyting symétriques*][monteiro1980] (1980), Portugaliae
  Mathematica 39, 1–237.
* [R. Cignoli and M. S. De Gallego, *Dualities for some De Morgan algebras with operators and
  Lukasiewicz algebras*][cdg1983] (1983), J. Austral. Math. Soc. (Ser. A) 34(3), 377–393,
  doi:10.1017/S1446788700023806.
* [M. H. Stone, *Topological representations of distributive lattices and Brouwerian
  logics*][stone1938] (1938), Časopis Pěst. Mat. Fys. 67, 1–25, doi:10.21136/cpmf.1938.124080.
* [H. A. Priestley, *Representation of Distributive Lattices by means of ordered Stone
  Spaces*][priestley1970] (1970), Bull. London Math. Soc. 2(2), 186–190,
  doi:10.1112/blms/2.2.186.
* Luisa Iturrioz, *Rough sets and three-valued structures*, arXiv:1905.09926 (2019) (source
  licensed under CC0 1.0).

## Tags

De Morgan algebra, Kleene lattice, three-valued Łukasiewicz algebra, prime filter,
Białynicki-Birula–Rasiowa involution, Stone representation
-/

public section

open scoped SetRel

namespace InvolutionLattice.DeMorganAlgebra

section PrimeFilterType

/-- A prime order filter on a De Morgan algebra `L`. -/
@[expose] def PrimeFilter (L : Type*) [InvolutionLattice.DeMorganAlgebra L] : Type _ :=
  {P : Order.PFilter L // P.IsPrime}

namespace PrimeFilter

variable {L : Type*} [InvolutionLattice.DeMorganAlgebra L]

/-- Underlying `Order.PFilter` of a `PrimeFilter`. -/
@[expose, coe] def toPFilter (P : PrimeFilter L) : Order.PFilter L := P.val

/-- Definitional unfolding of `PrimeFilter.toPFilter`. -/
theorem toPFilter_def (P : PrimeFilter L) : P.toPFilter = P.val := rfl

/-- The coercion `PrimeFilter.toPFilter` is injective. -/
theorem toPFilter_injective : Function.Injective (toPFilter (L := L)) := Subtype.coe_injective

/-- Coercion from `PrimeFilter L` to `Order.PFilter L`. -/
instance instCoeOut : CoeOut (PrimeFilter L) (Order.PFilter L) := ⟨toPFilter⟩

/-- `SetLike` instance viewing a `PrimeFilter L` as a subset of `L`. -/
instance instSetLike : SetLike (PrimeFilter L) L where
  coe P := (P.toPFilter : Set L)
  coe_injective _ _ h := toPFilter_injective (SetLike.ext' h)

/-- Inclusion order on `PrimeFilter L` inherited from `Set L`. -/
instance instPartialOrder : PartialOrder (PrimeFilter L) := .ofSetLike (PrimeFilter L)

/-- Two prime filters are equal iff they have the same elements. -/
@[ext] theorem ext {P Q : PrimeFilter L} (h : ∀ x : L, x ∈ P ↔ x ∈ Q) : P = Q :=
  SetLike.ext h

/-- The underlying `Order.PFilter` of any `P : PrimeFilter L` is prime. -/
instance instIsPrime (P : PrimeFilter L) : (P : Order.PFilter L).IsPrime := P.property

@[simp] theorem coe_toPFilter (P : PrimeFilter L) :
    ((P : Order.PFilter L) : Set L) = (P : Set L) := rfl

@[simp, norm_cast] theorem toPFilter_inj {P Q : PrimeFilter L} :
    (P : Order.PFilter L) = Q ↔ P = Q := toPFilter_injective.eq_iff

@[simp, norm_cast] theorem toPFilter_le_toPFilter {P Q : PrimeFilter L} :
    (P : Order.PFilter L) ≤ Q ↔ P ≤ Q := Iff.rfl

/-- Inclusion on `PrimeFilter L` coincides with subset inclusion on underlying sets. -/
theorem le_iff_subset {P Q : PrimeFilter L} : P ≤ Q ↔ (P : Set L) ⊆ Q := Iff.rfl

@[simp] theorem top_mem (P : PrimeFilter L) : (⊤ : L) ∈ P := P.toPFilter.top_mem

@[simp] theorem bot_notMem (P : PrimeFilter L) : (⊥ : L) ∉ P :=
  Order.PFilter.bot_notMem P.toPFilter

@[simp, grind =] theorem inf_mem_iff {P : PrimeFilter L} {x y : L} :
    x ⊓ y ∈ P ↔ x ∈ P ∧ y ∈ P := Order.PFilter.inf_mem_iff

@[simp, grind =] theorem sup_mem_iff {P : PrimeFilter L} {x y : L} :
    x ⊔ y ∈ P ↔ x ∈ P ∨ y ∈ P := Order.PFilter.sup_mem_iff

/-- Prime filters are upward closed. -/
theorem mem_of_le {P : PrimeFilter L} {x y : L} (h : x ≤ y) (hx : x ∈ P) : y ∈ P :=
  P.toPFilter.mem_of_le h hx

/-- Prime filters are closed under binary meets. -/
theorem inf_mem {P : PrimeFilter L} {x y : L} (hx : x ∈ P) (hy : y ∈ P) : x ⊓ y ∈ P :=
  P.toPFilter.inf_mem hx hy

end PrimeFilter

end PrimeFilterType

section BBRInvolution

variable {L : Type*} [InvolutionLattice.DeMorganAlgebra L]

/-- The Białynicki-Birula–Rasiowa conjugate filter `{x : L | x' ∉ P}` of a prime filter `P` on a
De Morgan algebra. -/
@[expose] def bbrInvPFilter (P : Order.PFilter L) [P.IsPrime] : Order.PFilter L :=
  (Order.IsPFilter.of_def (F := {x : L | InvolutionLattice.inv x ∉ P})
    ⟨⊤, fun h ↦ by
      rw [InvolutionLattice.inv_top] at h
      exact Order.PFilter.bot_notMem P h⟩
    (fun x hx y hy ↦ ⟨x ⊓ y, fun hxy ↦ by
      rw [InvolutionLattice.inv_inf, Order.PFilter.sup_mem_iff] at hxy
      exact hxy.elim hx hy, inf_le_left, inf_le_right⟩)
    (fun hxy hx hy ↦ hx (P.mem_of_le (InvolutionLattice.inv_antitone hxy) hy))).toPFilter

/-- Carrier-set unfolding of `bbrInvPFilter`. -/
theorem bbrInvPFilter_def (P : Order.PFilter L) [P.IsPrime] :
    (bbrInvPFilter P : Set L) = {x : L | InvolutionLattice.inv x ∉ P} := rfl

@[simp, grind =] theorem mem_bbrInvPFilter_iff {P : Order.PFilter L} [P.IsPrime] {x : L} :
    x ∈ bbrInvPFilter P ↔ InvolutionLattice.inv x ∉ P := Iff.rfl

/-- The Białynicki-Birula–Rasiowa conjugate of a prime filter is prime. -/
instance instIsPrimeBbrInvPFilter (P : Order.PFilter L) [P.IsPrime] :
    (bbrInvPFilter P).IsPrime where
  compl_ideal :=
    { IsLowerSet := fun _ _ hxy hy hx ↦ hy ((bbrInvPFilter P).mem_of_le hxy hx)
      Nonempty := ⟨⊥, fun h ↦ by
        have h' : InvolutionLattice.inv (⊥ : L) ∉ P := h
        rw [InvolutionLattice.inv_bot] at h'
        exact h' P.top_mem⟩
      Directed := fun x hx y hy ↦ ⟨x ⊔ y, fun hxy ↦ by
        classical
        have hx' : InvolutionLattice.inv x ∈ P := not_not.mp hx
        have hy' : InvolutionLattice.inv y ∈ P := not_not.mp hy
        have hxy' : InvolutionLattice.inv (x ⊔ y) ∉ P := hxy
        rw [InvolutionLattice.inv_sup] at hxy'
        exact hxy' (P.inf_mem hx' hy'), le_sup_left, le_sup_right⟩ }

/-- The Białynicki-Birula–Rasiowa involution $P \mapsto \{x \in L \mid x' \notin P\}$ on prime
filters of a De Morgan algebra. -/
@[expose] def bbrInv (P : PrimeFilter L) : PrimeFilter L :=
  ⟨bbrInvPFilter P.toPFilter, inferInstance⟩

/-- Definitional unfolding of `bbrInv`. -/
theorem bbrInv_def (P : PrimeFilter L) :
    bbrInv P = ⟨bbrInvPFilter P.toPFilter, inferInstance⟩ := rfl

/-- Membership characterization for `bbrInv P`: $x \in g(P) \iff x' \notin P$. -/
@[simp, grind =] theorem mem_bbrInv_iff {P : PrimeFilter L} {x : L} :
    x ∈ bbrInv P ↔ InvolutionLattice.inv x ∉ P := Iff.rfl

/-- Set-theoretic representation $(g(P)) = ((\cdot')'' P)^c$. -/
theorem coe_bbrInv_eq_compl_image_inv (P : PrimeFilter L) :
    (bbrInv P : Set L) = (InvolutionLattice.inv '' (P : Set L))ᶜ := by
  ext x
  simp only [SetLike.mem_coe, mem_bbrInv_iff, Set.mem_compl_iff, Set.mem_image, not_exists,
    not_and]
  refine ⟨fun h y hy hyx ↦ h ?_, fun h hx ↦ h (InvolutionLattice.inv x) hx
    (InvolutionLattice.inv_inv x)⟩
  rw [← hyx, InvolutionLattice.inv_inv]
  exact hy

/-- The Białynicki-Birula–Rasiowa involution is antitone: $P \le Q \implies g(Q) \le g(P)$. -/
theorem bbrInv_antitone : Antitone (bbrInv (L := L)) := by
  intro P Q hPQ x hx
  simp only [mem_bbrInv_iff] at hx ⊢
  exact fun h ↦ hx (hPQ h)

/-- The Białynicki-Birula–Rasiowa involution is an involution: $g(g(P)) = P$. -/
@[simp, grind =] theorem bbrInv_bbrInv (P : PrimeFilter L) : bbrInv (bbrInv P) = P := by
  ext x
  classical
  simp only [mem_bbrInv_iff, InvolutionLattice.inv_inv, not_not]

/-- Galois-like anti-equivalence: $g(P) \le Q \iff g(Q) \le P$. -/
theorem bbrInv_le_iff_le_bbrInv {P Q : PrimeFilter L} : bbrInv P ≤ Q ↔ bbrInv Q ≤ P :=
  ⟨fun h ↦ by simpa only [bbrInv_bbrInv] using bbrInv_antitone h,
    fun h ↦ by simpa only [bbrInv_bbrInv] using bbrInv_antitone h⟩

/-- Dual Galois-like anti-equivalence: $P \le g(Q) \iff Q \le g(P)$. -/
theorem le_bbrInv_iff_bbrInv_le {P Q : PrimeFilter L} : P ≤ bbrInv Q ↔ Q ≤ bbrInv P :=
  ⟨fun h ↦ by simpa only [bbrInv_bbrInv] using bbrInv_antitone h,
    fun h ↦ by simpa only [bbrInv_bbrInv] using bbrInv_antitone h⟩

/-- `bbrInv` reverses inclusion: $g(P) \le g(Q) \iff Q \le P$. -/
@[simp] theorem bbrInv_le_bbrInv_iff {P Q : PrimeFilter L} : bbrInv P ≤ bbrInv Q ↔ Q ≤ P :=
  bbrInv_le_iff_le_bbrInv.trans (by rw [bbrInv_bbrInv])

/-- The Białynicki-Birula–Rasiowa involution is injective. -/
theorem bbrInv_injective : Function.Injective (bbrInv (L := L)) :=
  Function.Involutive.injective bbrInv_bbrInv

/-- The Białynicki-Birula–Rasiowa involution is surjective. -/
theorem bbrInv_surjective : Function.Surjective (bbrInv (L := L)) :=
  Function.Involutive.surjective bbrInv_bbrInv

/-- The Białynicki-Birula–Rasiowa involution bundled as an order isomorphism
`PrimeFilter L ≃o (PrimeFilter L)ᵒᵈ`. -/
@[expose] def bbrInvOrderIso : PrimeFilter L ≃o (PrimeFilter L)ᵒᵈ where
  toFun P := OrderDual.toDual (bbrInv P)
  invFun P := bbrInv (OrderDual.ofDual P)
  left_inv := bbrInv_bbrInv
  right_inv P := congrArg OrderDual.toDual (bbrInv_bbrInv (OrderDual.ofDual P))
  map_rel_iff' {_ _} := bbrInv_le_bbrInv_iff

@[simp, grind =] theorem bbrInvOrderIso_apply (P : PrimeFilter L) :
    bbrInvOrderIso P = OrderDual.toDual (bbrInv P) := rfl

@[simp, grind =] theorem bbrInvOrderIso_symm_apply (P : (PrimeFilter L)ᵒᵈ) :
    (bbrInvOrderIso (L := L)).symm P = bbrInv (OrderDual.ofDual P) := rfl

end BBRInvolution

section KleeneComparability

/-- In any Kleene lattice, every prime filter is comparable with its Białynicki-Birula–Rasiowa
conjugate: $P \le g(P)$ or $g(P) \le P$. -/
theorem bbrInv_comparable_of_kleene {L : Type*} [KleeneLattice L] (P : PrimeFilter L) :
    P ≤ bbrInv P ∨ bbrInv P ≤ P := by
  classical
  rw [or_iff_not_imp_left]
  intro hnot
  obtain ⟨a, haP, han⟩ := Set.not_subset.mp hnot
  simp only [SetLike.mem_coe, mem_bbrInv_iff, not_not] at han
  intro b hb
  simp only [mem_bbrInv_iff] at hb ⊢
  by_contra hbP
  have hsup : b ⊔ InvolutionLattice.inv b ∉ P := by
    rw [PrimeFilter.sup_mem_iff]
    exact fun h ↦ h.elim hbP hb
  exact hsup (P.mem_of_le (PseudoKleeneAlgebra.inf_inv_le_sup_inv a b) (P.inf_mem haP han))

end KleeneComparability

end InvolutionLattice.DeMorganAlgebra

namespace InvolutionLattice

export InvolutionLattice.DeMorganAlgebra (PrimeFilter)

end InvolutionLattice

namespace Order.ThreeValuedLukasiewiczAlgebra

open InvolutionLattice InvolutionLattice.DeMorganAlgebra

export InvolutionLattice.DeMorganAlgebra (PrimeFilter)

section PrimeFilterChains

variable {A : Type*} [Order.ThreeValuedLukasiewiczAlgebra A]

/-- In any three-valued Łukasiewicz algebra, every prime filter is comparable with its
Białynicki-Birula–Rasiowa conjugate: $P \le g(P)$ or $g(P) \le P$. -/
theorem bbrInv_comparable (P : PrimeFilter A) : P ≤ bbrInv P ∨ bbrInv P ≤ P :=
  @bbrInv_comparable_of_kleene A (toKleeneLattice A) P

/-- If $g(P) \le P$ and $\nabla x \in P$, then $x \in P$. -/
theorem mem_of_nabla_mem_of_bbrInv_le {P : PrimeFilter A} (hP : bbrInv P ≤ P) {x : A}
    (hx : nabla x ∈ P) : x ∈ P := by
  by_contra hxnot
  have hinvbbr : inv x ∈ bbrInv P := by
    rw [mem_bbrInv_iff, InvolutionLattice.inv_inv]
    exact hxnot
  have hinvP : inv x ∈ P := hP hinvbbr
  have hmeet : x ⊓ inv x ∈ P := by
    rw [inf_inv_eq_inv_inf_nabla]
    exact P.inf_mem hinvP hx
  exact hxnot (PrimeFilter.inf_mem_iff.mp hmeet).1

/-- If $g(P) \le P$ and $x \in g(P)$, then $\Delta x \in g(P)$. -/
theorem delta_mem_of_bbrInv_le {P : PrimeFilter A} (hP : bbrInv P ≤ P) {x : A}
    (hx : x ∈ bbrInv P) : delta x ∈ bbrInv P := by
  rw [mem_bbrInv_iff, inv_delta]
  intro hnabla
  rw [mem_bbrInv_iff] at hx
  exact hx (mem_of_nabla_mem_of_bbrInv_le hP hnabla)

private theorem delta_mem_of_le_bbrInv {P : PrimeFilter A} (hP : P ≤ bbrInv P) {x : A}
    (hx : x ∈ P) : delta x ∈ P := by
  have hP' : bbrInv (bbrInv P) ≤ bbrInv P := by simpa only [bbrInv_bbrInv] using hP
  have hx' : x ∈ bbrInv (bbrInv P) := by simpa only [bbrInv_bbrInv] using hx
  simpa only [bbrInv_bbrInv] using delta_mem_of_bbrInv_le hP' hx'

/-- Any prime filter $P$ with $g(P) \le P$ is maximal among prime filters: $P \le Q \implies Q = P$.
-/
theorem eq_of_bbrInv_le_of_le {P Q : PrimeFilter A} (hP : bbrInv P ≤ P) (hPQ : P ≤ Q) :
    Q = P := by
  apply le_antisymm _ hPQ
  intro x hxQ
  have htop : nabla x ⊔ inv (nabla x) ∈ P := by
    rw [sup_inv_nabla]
    exact P.top_mem
  rcases PrimeFilter.sup_mem_iff.mp htop with hnabla | hinv
  · exact mem_of_nabla_mem_of_bbrInv_le hP hnabla
  · exfalso
    have hbot : x ⊓ inv (nabla x) ∈ Q := Q.inf_mem hxQ (hPQ hinv)
    rw [inf_inv_nabla_eq_bot] at hbot
    exact Q.bot_notMem hbot

/-- Dual minimality: any prime filter $P$ with $P \le g(P)$ is minimal among prime filters:
$Q \le P \implies Q = P$. -/
theorem eq_of_le_bbrInv_of_le {P Q : PrimeFilter A} (hP : P ≤ bbrInv P) (hQP : Q ≤ P) :
    Q = P := by
  apply bbrInv_injective
  have hP' : bbrInv (bbrInv P) ≤ bbrInv P := by simpa only [bbrInv_bbrInv] using hP
  exact eq_of_bbrInv_le_of_le hP' (bbrInv_antitone hQP)

private theorem eq_bbrInv_of_bbrInv_le_of_le_bbrInv {P Q : PrimeFilter A}
    (hP : bbrInv P ≤ P) (hQ : Q ≤ bbrInv Q) (hQP : Q ≤ P) : Q = bbrInv P := by
  have hQbbrP : Q ≤ bbrInv P := by
    intro x hxQ
    simp only [mem_bbrInv_iff]
    intro hinvxP
    have hdeltaP : delta x ∈ P := hQP (delta_mem_of_le_bbrInv hQ hxQ)
    have hinvDeltaP : inv (delta x) ∈ P := by
      rw [inv_delta]
      exact P.mem_of_le (le_nabla (inv x)) hinvxP
    have hbot : delta x ⊓ inv (delta x) ∈ P := P.inf_mem hdeltaP hinvDeltaP
    rw [delta_inf_inv_delta] at hbot
    exact P.bot_notMem hbot
  have hbbrP : bbrInv P ≤ bbrInv (bbrInv P) := by simpa only [bbrInv_bbrInv] using hP
  exact eq_of_le_bbrInv_of_le hbbrP hQbbrP

private theorem eq_or_eq_bbrInv_of_le {P Q : PrimeFilter A} (hPQ : P ≤ Q) :
    Q = P ∨ Q = bbrInv P := by
  rcases bbrInv_comparable P with hP | hP
  · rcases bbrInv_comparable Q with hQ | hQ
    · exact Or.inl (eq_of_le_bbrInv_of_le hQ hPQ).symm
    · have hPb : P = bbrInv Q := eq_bbrInv_of_bbrInv_le_of_le_bbrInv hQ hP hPQ
      exact Or.inr (by rw [hPb, bbrInv_bbrInv])
  · exact Or.inl (eq_of_bbrInv_le_of_le hP hPQ)

/-- In a three-valued Łukasiewicz algebra, two prime filters are comparable iff they coincide or
are Białynicki-Birula–Rasiowa conjugates of each other. -/
theorem comparable_iff_eq_or_eq_bbrInv {P Q : PrimeFilter A} :
    (P ≤ Q ∨ Q ≤ P) ↔ Q = P ∨ Q = bbrInv P := by
  constructor
  · rintro (hPQ | hQP)
    · exact eq_or_eq_bbrInv_of_le hPQ
    · rcases eq_or_eq_bbrInv_of_le hQP with rfl | hEq
      · exact Or.inl rfl
      · exact Or.inr (by rw [hEq, bbrInv_bbrInv])
  · rintro (rfl | rfl)
    · exact Or.inl le_rfl
    · exact bbrInv_comparable P

variable (A) in
/-- Comparability relation on `PrimeFilter A`: $P \sim Q \iff P \le Q \vee Q \le P$. -/
@[expose] def chainRel : SetRel (PrimeFilter A) (PrimeFilter A) := {p | p.1 ≤ p.2 ∨ p.2 ≤ p.1}

/-- Definitional unfolding of `chainRel A`. -/
theorem chainRel_def : chainRel A = {p | p.1 ≤ p.2 ∨ p.2 ≤ p.1} := rfl

/-- Membership characterization for `chainRel A`. -/
@[simp, grind =] theorem mem_chainRel_iff {P Q : PrimeFilter A} :
    P ~[chainRel A] Q ↔ P ≤ Q ∨ Q ≤ P := Iff.rfl

/-- Characterization of `chainRel A` via the Białynicki-Birula–Rasiowa involution. -/
theorem chainRel_iff_eq_or_eq_bbrInv {P Q : PrimeFilter A} :
    P ~[chainRel A] Q ↔ Q = P ∨ Q = bbrInv P := comparable_iff_eq_or_eq_bbrInv

/-- `chainRel A` is an equivalence relation on `PrimeFilter A` whose equivalence classes have
cardinality at most $2$. -/
instance instIsEquivChainRel : (chainRel A).IsEquiv :=
  SetRel.IsEquiv.of_equivalence
    { refl := fun _ ↦ Or.inl le_rfl
      symm := fun {_ _} h ↦ h.symm
      trans := fun {P Q R} hPQ hQR ↦ by
        rw [chainRel_iff_eq_or_eq_bbrInv] at hPQ hQR ⊢
        rcases hPQ with rfl | rfl
        · exact hQR
        · rcases hQR with rfl | rfl
          · exact Or.inr rfl
          · rw [bbrInv_bbrInv]
            exact Or.inl rfl }

/-- The Białynicki-Birula–Rasiowa involution preserves `chainRel A`. -/
theorem chainRel_bbrInv {P Q : PrimeFilter A} (h : P ~[chainRel A] Q) :
    bbrInv P ~[chainRel A] bbrInv Q :=
  h.elim (fun hPQ ↦ Or.inr (bbrInv_antitone hPQ)) (fun hQP ↦ Or.inl (bbrInv_antitone hQP))

/-- Membership in the relational image `(chainRel A).image X`. -/
theorem chainRel_image_mem_iff {X : Set (PrimeFilter A)} {P : PrimeFilter A} :
    P ∈ (chainRel A).image X ↔ P ∈ X ∨ bbrInv P ∈ X := by
  simp only [SetRel.mem_image]
  constructor
  · rintro ⟨Q, hQX, hQP⟩
    rw [chainRel_iff_eq_or_eq_bbrInv] at hQP
    rcases hQP with rfl | rfl
    · exact Or.inl hQX
    · rw [bbrInv_bbrInv]
      exact Or.inr hQX
  · rintro (hPX | hbPX)
    · exact ⟨P, hPX, Or.inl le_rfl⟩
    · exact ⟨bbrInv P, hbPX, (bbrInv_comparable P).symm⟩

/-- Membership in the relational core `((chainRel A).image Xᶜ)ᶜ`. -/
theorem chainRel_compl_image_compl_mem_iff {X : Set (PrimeFilter A)} {P : PrimeFilter A} :
    P ∈ ((chainRel A).image Xᶜ)ᶜ ↔ P ∈ X ∧ bbrInv P ∈ X := by
  simp only [Set.mem_compl_iff, chainRel_image_mem_iff, not_or, not_not]

end PrimeFilterChains

section StoneMapIdentities

section DeMorganStone

variable {A : Type*} [InvolutionLattice.DeMorganAlgebra A]

/-- Stone map sending $x \in A$ to the set $\{P \in \mathrm{Spec}(A) \mid x \in P\}$ of prime
filters containing $x$. -/
@[expose] def stoneSet (x : A) : Set (PrimeFilter A) := {P | x ∈ P}

/-- Definitional unfolding of `stoneSet`. -/
theorem stoneSet_def (x : A) : stoneSet x = {P | x ∈ P} := rfl

/-- Membership characterization for the Stone set `stoneSet x`. -/
@[simp, grind =] theorem mem_stoneSet_iff {P : PrimeFilter A} {x : A} :
    P ∈ stoneSet x ↔ x ∈ P := Iff.rfl

/-- The Stone map sends `⊥` to `∅`. -/
@[simp, grind =] theorem stoneSet_bot : stoneSet (⊥ : A) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun P ↦ P.bot_notMem

/-- The Stone map sends `⊤` to `Set.univ`. -/
@[simp, grind =] theorem stoneSet_top : stoneSet (⊤ : A) = Set.univ :=
  Set.eq_univ_of_forall fun P ↦ P.top_mem

/-- The Stone map preserves binary meets as intersections. -/
@[simp, grind =] theorem stoneSet_inf (x y : A) :
    stoneSet (x ⊓ y) = stoneSet x ∩ stoneSet y := by
  ext P; simp

/-- The Stone map preserves binary joins as unions. -/
@[simp, grind =] theorem stoneSet_sup (x y : A) :
    stoneSet (x ⊔ y) = stoneSet x ∪ stoneSet y := by
  ext P; simp

variable (A) in
/-- Stone representation homomorphism $A \to \mathcal{P}(\mathrm{Spec}(A))$ as a
`BoundedLatticeHom`. -/
@[expose] def stoneHom : BoundedLatticeHom A (Set (PrimeFilter A)) where
  toFun := stoneSet
  map_sup' := stoneSet_sup
  map_inf' := stoneSet_inf
  map_top' := stoneSet_top
  map_bot' := stoneSet_bot

/-- Underlying function of `stoneHom A` is `stoneSet`. -/
theorem coe_stoneHom : ⇑(stoneHom A) = stoneSet := rfl

@[simp, grind =] theorem stoneHom_apply (x : A) : stoneHom A x = stoneSet x := rfl

/-- The Stone map `stoneSet` preserves and reflects the partial order. -/
theorem stoneSet_le_iff {x y : A} : stoneSet x ⊆ stoneSet y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h P hx ↦ P.mem_of_le h hx⟩
  by_contra hnot
  obtain ⟨P₀, hP₀, hx, hy⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
  exact hy (@h ⟨P₀, hP₀⟩ hx)

/-- Injectivity of the Stone map `stoneSet` on any De Morgan algebra. -/
theorem stoneSet_injective : Function.Injective (stoneSet (A := A)) :=
  fun _ _ h ↦ le_antisymm (stoneSet_le_iff.mp h.subset) (stoneSet_le_iff.mp h.symm.subset)

end DeMorganStone

section LukasiewiczStoneComplementation

variable {A : Type*} [Order.ThreeValuedLukasiewiczAlgebra A]

private theorem mem_right_iff_notMem_left_of_isCompl {P : PrimeFilter A} {x y : A}
    (h : IsCompl x y) : y ∈ P ↔ x ∉ P :=
  ⟨fun hy hx ↦ P.bot_notMem (h.inf_eq_bot ▸ P.inf_mem hx hy),
    fun hx ↦ (PrimeFilter.sup_mem_iff.mp (h.sup_eq_top.symm ▸ P.top_mem)).resolve_left hx⟩

/-- In any prime filter $P$, $(\nabla x)' \in P \iff \nabla x \notin P$. -/
theorem inv_nabla_mem_iff_not_nabla_mem {P : PrimeFilter A} {x : A} :
    inv (nabla x) ∈ P ↔ nabla x ∉ P :=
  mem_right_iff_notMem_left_of_isCompl (isCompl_nabla_inv x)

/-- In any prime filter $P$, $(\Delta x)' \in P \iff \Delta x \notin P$. -/
theorem inv_delta_mem_iff_not_delta_mem {P : PrimeFilter A} {x : A} :
    inv (delta x) ∈ P ↔ delta x ∉ P :=
  mem_right_iff_notMem_left_of_isCompl (isCompl_delta_inv x)

end LukasiewiczStoneComplementation

end StoneMapIdentities

end Order.ThreeValuedLukasiewiczAlgebra

section ConcreteWitnesses

namespace KleeneThreeChain

open InvolutionLattice.DeMorganAlgebra Order.ThreeValuedLukasiewiczAlgebra

/-- The prime filter `{.mid, .top}` of `KleeneThreeChain`. -/
@[expose] def midPrimeFilter : PrimeFilter KleeneThreeChain :=
  ⟨Order.PFilter.principal (.mid : KleeneThreeChain),
    Order.PFilter.IsProper.isPrime
      (Order.PFilter.isProper_principal_iff.mpr (by decide))⟩

/-- Definitional unfolding of `KleeneThreeChain.midPrimeFilter`. -/
theorem midPrimeFilter_def :
    midPrimeFilter =
      ⟨Order.PFilter.principal (.mid : KleeneThreeChain),
        Order.PFilter.IsProper.isPrime
          (Order.PFilter.isProper_principal_iff.mpr (by decide))⟩ := rfl

@[simp, grind =] theorem mem_midPrimeFilter_iff {x : KleeneThreeChain} :
    x ∈ midPrimeFilter ↔ x = .mid ∨ x = .top := by
  change (.mid : KleeneThreeChain) ≤ x ↔ x = .mid ∨ x = .top
  cases x <;> decide

/-- Explicit carrier set `{.mid, .top}` of `KleeneThreeChain.midPrimeFilter`. -/
theorem coe_midPrimeFilter :
    (midPrimeFilter : Set KleeneThreeChain) = {.mid, .top} := by
  ext x; simp

/-- The prime filter `{.top}` of `KleeneThreeChain`. -/
@[expose] def topPrimeFilter : PrimeFilter KleeneThreeChain :=
  ⟨Order.PFilter.principal (.top : KleeneThreeChain),
    Order.PFilter.IsProper.isPrime
      (Order.PFilter.isProper_principal_iff.mpr (by decide))⟩

/-- Definitional unfolding of `KleeneThreeChain.topPrimeFilter`. -/
theorem topPrimeFilter_def :
    topPrimeFilter =
      ⟨Order.PFilter.principal (.top : KleeneThreeChain),
        Order.PFilter.IsProper.isPrime
          (Order.PFilter.isProper_principal_iff.mpr (by decide))⟩ := rfl

@[simp, grind =] theorem mem_topPrimeFilter_iff {x : KleeneThreeChain} :
    x ∈ topPrimeFilter ↔ x = .top := by
  change (.top : KleeneThreeChain) ≤ x ↔ x = .top
  cases x <;> decide

/-- Explicit carrier set `{.top}` of `KleeneThreeChain.topPrimeFilter`. -/
theorem coe_topPrimeFilter :
    (topPrimeFilter : Set KleeneThreeChain) = {.top} := by
  ext x; simp

/-- Strict inclusion `topPrimeFilter < midPrimeFilter` in `PrimeFilter KleeneThreeChain`. -/
theorem topPrimeFilter_lt_midPrimeFilter : topPrimeFilter < midPrimeFilter := by
  refine lt_of_le_not_ge (fun x hx ↦ ?_) (fun h ↦ ?_)
  · simp only [mem_topPrimeFilter_iff, mem_midPrimeFilter_iff] at hx ⊢
    exact Or.inr hx
  · have hmem : (.mid : KleeneThreeChain) ∈ topPrimeFilter :=
      h (mem_midPrimeFilter_iff.mpr (Or.inl rfl))
    rw [mem_topPrimeFilter_iff] at hmem
    cases hmem

/-- `bbrInv` maps `midPrimeFilter` to `topPrimeFilter`. -/
theorem bbrInv_midPrimeFilter : bbrInv midPrimeFilter = topPrimeFilter := by
  ext x
  rw [mem_bbrInv_iff, mem_midPrimeFilter_iff, mem_topPrimeFilter_iff]
  cases x <;> decide

/-- `bbrInv` maps `topPrimeFilter` to `midPrimeFilter`. -/
theorem bbrInv_topPrimeFilter : bbrInv topPrimeFilter = midPrimeFilter := by
  rw [← bbrInv_midPrimeFilter, bbrInv_bbrInv]

/-- The two prime filters of `KleeneThreeChain` belong to the same `chainRel` equivalence class. -/
theorem midPrimeFilter_chainRel_topPrimeFilter :
    midPrimeFilter ~[chainRel KleeneThreeChain] topPrimeFilter :=
  Or.inr topPrimeFilter_lt_midPrimeFilter.le

end KleeneThreeChain

/-- Positive non-vacuity witness: `KleeneThreeChain` is a nontrivial non-Boolean three-valued
Łukasiewicz algebra possessing a strict 2-element chain of prime filters swapped by `bbrInv`. -/
theorem Order.ThreeValuedLukasiewiczAlgebra.exists_nontrivial_nonBoolean_chain_primeFilter :
    ∃ (A : Type) (_ : Nontrivial A) (_ : Order.ThreeValuedLukasiewiczAlgebra A)
      (_ : IsEmpty (BooleanAlgebra A))
      (P Q : InvolutionLattice.DeMorganAlgebra.PrimeFilter A),
      Q < P ∧ InvolutionLattice.DeMorganAlgebra.bbrInv P = Q ∧
        InvolutionLattice.DeMorganAlgebra.bbrInv Q = P ∧
        P ~[Order.ThreeValuedLukasiewiczAlgebra.chainRel A] Q :=
  ⟨KleeneThreeChain, inferInstance, inferInstance, KleeneThreeChain.isEmpty_booleanAlgebra,
    KleeneThreeChain.midPrimeFilter, KleeneThreeChain.topPrimeFilter,
    KleeneThreeChain.topPrimeFilter_lt_midPrimeFilter,
    KleeneThreeChain.bbrInv_midPrimeFilter,
    KleeneThreeChain.bbrInv_topPrimeFilter,
    KleeneThreeChain.midPrimeFilter_chainRel_topPrimeFilter⟩

namespace DeMorganDiamond

open InvolutionLattice.DeMorganAlgebra

/-- The prime filter `{⟨true, false⟩, ⟨true, true⟩}` of `DeMorganDiamond`. -/
@[expose] def firstTruePrimeFilter : PrimeFilter DeMorganDiamond :=
  ⟨Order.PFilter.principal (⟨true, false⟩ : DeMorganDiamond),
    { compl_ideal :=
        { IsLowerSet := fun x y hxy hy hx ↦ hy ((Order.PFilter.principal _).mem_of_le hxy hx)
          Nonempty := ⟨⟨false, false⟩, by
            simp only [Set.mem_compl_iff, SetLike.mem_coe, Order.PFilter.mem_principal]
            decide⟩
          Directed := fun x hx y hy ↦ by
            simp only [Set.mem_compl_iff, SetLike.mem_coe, Order.PFilter.mem_principal] at hx hy ⊢
            refine ⟨x ⊔ y, ?_, le_sup_left, le_sup_right⟩
            rcases x with ⟨x₁, x₂⟩
            rcases y with ⟨y₁, y₂⟩
            cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
              revert hx hy <;> decide } }⟩

/-- Definitional unfolding of `DeMorganDiamond.firstTruePrimeFilter`. -/
theorem firstTruePrimeFilter_def :
    (firstTruePrimeFilter : Order.PFilter DeMorganDiamond) =
      Order.PFilter.principal (⟨true, false⟩ : DeMorganDiamond) := rfl

@[simp, grind =] theorem mem_firstTruePrimeFilter_iff {x : DeMorganDiamond} :
    x ∈ firstTruePrimeFilter ↔ x.fst = true := by
  change (⟨true, false⟩ : DeMorganDiamond) ≤ x ↔ x.fst = true
  rcases x with ⟨x₁, x₂⟩
  cases x₁ <;> cases x₂ <;> decide

/-- Explicit carrier set `{⟨true, false⟩, ⟨true, true⟩}` of `firstTruePrimeFilter`. -/
theorem coe_firstTruePrimeFilter :
    (firstTruePrimeFilter : Set DeMorganDiamond) = {⟨true, false⟩, ⟨true, true⟩} := by
  ext ⟨x₁, x₂⟩
  cases x₁ <;> cases x₂ <;> simp

/-- `DeMorganDiamond`'s canonical De Morgan algebra admits no `KleeneLattice` expansion. -/
theorem isEmpty_kleeneLattice :
    IsEmpty { K : KleeneLattice DeMorganDiamond //
      K.toDeMorganAlgebra = DeMorganDiamond.instDeMorganAlgebra } := by
  refine ⟨fun ⟨K, hK⟩ ↦ DeMorganDiamond.not_isKleeneRegular ?_⟩
  have hk : @InvolutionLattice.IsKleeneRegular DeMorganDiamond K.toInvolutionLattice :=
    @PseudoKleeneAlgebra.isKleeneRegular DeMorganDiamond K.toPseudoKleeneAlgebra
  have hinv : K.toInvolutionLattice = DeMorganDiamond.instDeMorganAlgebra.toInvolutionLattice :=
    congrArg (·.toInvolutionLattice) hK
  rwa [hinv] at hk

/-- Sharpness witness: on `DeMorganDiamond`, `firstTruePrimeFilter` is incomparable with its
Białynicki-Birula–Rasiowa conjugate `bbrInv firstTruePrimeFilter`. -/
theorem not_comparable_firstTruePrimeFilter :
    ¬ (firstTruePrimeFilter ≤ bbrInv firstTruePrimeFilter) ∧
      ¬ (bbrInv firstTruePrimeFilter ≤ firstTruePrimeFilter) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ha : (⟨true, false⟩ : DeMorganDiamond) ∈ bbrInv firstTruePrimeFilter :=
      h (mem_firstTruePrimeFilter_iff.mpr rfl)
    rw [mem_bbrInv_iff, mem_firstTruePrimeFilter_iff] at ha
    exact ha rfl
  · have hb : (⟨false, true⟩ : DeMorganDiamond) ∈ bbrInv firstTruePrimeFilter := by
      rw [mem_bbrInv_iff, mem_firstTruePrimeFilter_iff]
      decide
    have hb' : (⟨false, true⟩ : DeMorganDiamond) ∈ firstTruePrimeFilter := h hb
    rw [mem_firstTruePrimeFilter_iff] at hb'
    exact Bool.false_ne_true hb'

end DeMorganDiamond

/-- Sharpness witness: Kleene regularity cannot be dropped from `bbrInv_comparable_of_kleene` —
`DeMorganDiamond` is a nontrivial De Morgan algebra with a prime filter incomparable with its
Białynicki-Birula–Rasiowa conjugate. -/
theorem InvolutionLattice.DeMorganAlgebra.exists_deMorganAlgebra_not_bbrInv_comparable :
    ∃ (L : Type) (_ : Nontrivial L) (_ : InvolutionLattice.DeMorganAlgebra L)
      (P : InvolutionLattice.DeMorganAlgebra.PrimeFilter L),
      ¬ InvolutionLattice.IsKleeneRegular L ∧
        ¬ (P ≤ InvolutionLattice.DeMorganAlgebra.bbrInv P) ∧
        ¬ (InvolutionLattice.DeMorganAlgebra.bbrInv P ≤ P) :=
  ⟨DeMorganDiamond, inferInstance, inferInstance, DeMorganDiamond.firstTruePrimeFilter,
    DeMorganDiamond.not_isKleeneRegular,
    DeMorganDiamond.not_comparable_firstTruePrimeFilter.1,
    DeMorganDiamond.not_comparable_firstTruePrimeFilter.2⟩

end ConcreteWitnesses
