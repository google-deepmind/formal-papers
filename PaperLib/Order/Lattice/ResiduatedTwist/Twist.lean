/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Prod
public import PaperLib.Order.Lattice.ResiduatedTwist.Involutive

/-!
# Full and Localized Residuated Twist Structures, Maximal Loci, and Finite Models

This module formalizes Kalman's twist lattice, the Tsinakis–Wille full twist structure
$\mathrm{Tw}(L)$ over residuated lattice-ordered semigroups, the localized twist structure
$\mathrm{Tw}(L, i)$ over arbitrary residuated lattices via double-division localization at $(1, i)$,
the coordinatewise downset and maximal-locus decomposition of $\mathrm{Tw}(L, i)$ in $L \times L$,
and finite benchmark twist algebras. All results are proved unconditionally under standard Lean
axioms:

1. **Full twist structures (`Order.FullTwist`)**: Kalman's twist order and lattice operations on
   $L \times L^{\mathrm{op}}$ (`Order.FullTwist.orderIsoProdDual`), involution
   ${\sim}(a, b) = (b, a)$, `InvolutiveResiduatedSemigroup` over `ResiduatedLatticeSemigroup`,
   and topped unital `(1, ⊤)`.
2. **Double-division localization at $(1, i)$ (`Order.FullTwist.unitPair`)**: positive idempotence
   of $(1, i)$, $\delta_{(1, i)}(a, b) = (a \sqcap (i / b) \sqcap (b \backslash i),\, b)$, and
   fixed-point criterion $\delta_{(1, i)}(a, b) = (a, b) \iff a \cdot b \sqcup b \cdot a \le i$.
3. **Localized twist structures (`Order.Twist`)**: `InvolutiveResiduatedLattice` on
   $\mathrm{Tw}(L, i)$ with unit $(1, i)$, `Order.Twist.equivDoubleDivImage`, and preservation of
   commutativity, distributivity, oddness at $i = 1$, integrality
   (`Order.Twist.equivFullTwistOfIntegral`), and bounds.
4. **Coordinatewise downset and maximal locus (`ResiduatedLattice.twistPolar`,
   `ResiduatedLattice.twistPairSet`, `ResiduatedLattice.twistMaximalLocus`)**: antitone polarity
   $\sigma_i(x)$, downset structure, $\mathrm{Tw}(L, i) = {\downarrow} M_i$, and cyclic witnesses.
5. **Finite twist benchmarks**: `Order.Twist Bool true` ($4$), `Order.Twist Bool false` ($3$),
   `Order.Twist Order.LukasiewiczThree ⟨0⟩` ($6$), and `Order.Twist (Fin 3) 0` ($5$).

## Main definitions

* `Order.FullTwist`, `Order.FullTwist.equivProd`, `Order.FullTwist.orderIsoProdDual`,
  `Order.FullTwist.instInvolutiveResiduatedSemigroup`,
  `Order.FullTwist.instInvolutiveResiduatedLattice`: Kalman's twist lattice and the
  Tsinakis–Wille full twist structure $\mathrm{Tw}(L)$.
* `Order.FullTwist.unitPair`, `Order.Twist`, `Order.Twist.mkOfCyclic`, `Order.Twist.mkOfComm`,
  `Order.Twist.instInvolutiveResiduatedLattice`, `Order.Twist.equivDoubleDivImage`,
  `Order.Twist.toCommResiduatedLattice`, `Order.Twist.equivFullTwistOfIntegral`,
  `Order.Twist.instBoundedOrder`: localized twist structures $\mathrm{Tw}(L, i)$ and algebraic
  instances.
* `ResiduatedLattice.twistPolar`, `ResiduatedLattice.twistPairSet`,
  `ResiduatedLattice.twistMaximalLocus`: twist polarity $\sigma_i$, underlying pair set, and
  maximal locus $M_i$.
* `Order.LukasiewiczThree`: the three-element Łukasiewicz–Wajsberg chain $\mathbf{L}_3$.

## Main results

* `Order.FullTwist.isPositiveIdempotent_unitPair`, `Order.FullTwist.doubleDiv_unitPair`,
  `Order.FullTwist.doubleDiv_unitPair_eq_self_iff`,
  `Order.FullTwist.mem_doubleDivImage_unitPair_iff`: localization of `FullTwist L` at $(1, i)$
  onto `Twist L i`.
* `Order.Twist.isComm`, `Order.Twist.instDistribLattice`, `Order.Twist.isOdd_iff`,
  `Order.Twist.isOdd_one`: commutativity, distributivity, and oddness characterizations for
  $\mathrm{Tw}(L, i)$.
* `ResiduatedLattice.twistPolar_antitone`, `ResiduatedLattice.le_twistPolar_iff`,
  `ResiduatedLattice.le_twistPolar_twistPolar`, `ResiduatedLattice.twistPolar_idem_three`,
  `ResiduatedLattice.isLowerSet_twistPairSet`,
  `ResiduatedLattice.twistPairSet_eq_downClosure_twistMaximalLocus`,
  `ResiduatedLattice.maximal_twistPairSet_iff`: downset and maximal-locus generation of
  $\mathrm{Tw}(L, i)$.
* `Order.Twist.card_bool_true`, `Order.Twist.card_bool_false`,
  `Order.Twist.card_lukasiewiczThree_zero`, `Order.Twist.card_fin3_zero`: finite benchmark twist
  algebras over $\mathbf{2}$, $\mathbf{L}_3$, and $\mathbf{G}_3$.

## References

* J. A. Kalman, *Lattices with involution*, Trans. Amer. Math. Soc. **87** (1958), 485–491,
  doi:10.1090/s0002-9947-1958-0095135-x.
* C. Tsinakis and A. M. Wille, *Minimal varieties of involutive residuated lattices*, Studia
  Logica **83** (2006), 407–423, doi:10.1007/s11225-006-8311-7.
* N. Galatos and P. Jipsen, *The structure of generalized BI-algebras and weakening relation
  algebras*, Algebra Universalis **81** (2020), doi:10.1007/s00012-020-00663-9.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Stud. Logic Found. Math. **151**, Elsevier, Amsterdam, 2007,
  doi:10.1016/s0049-237x(07)x8002-9.
* Manuela Busaniche, Nikolaos Galatos, Miguel Andrés Marcos, *Twist structures and Nelson
  conuclei*, arXiv:2107.14198 (2021) (source licensed under CC BY 4.0).

## Tags

residuated lattice, twist structure, Kalman lattice, double-division conucleus, maximal locus
-/

public section

open Order

section ResiduatedHelpers

namespace ResiduatedLattice

/-- `Prop`-valued mixin asserting $(x \sqcup y) \sqcap (x \sqcup z) \le x \sqcup (y \sqcap z)$,
avoiding duplicate `Lattice` binders on `ResiduatedLattice` carriers. -/
class IsDistrib (A : Type*) [Lattice A] : Prop where
  /-- Join-over-meet distributive inequality. -/
  le_sup_inf : ∀ x y z : A, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)

/-- Characterization of `ResiduatedLattice.IsDistrib` via the join-over-meet inequality. -/
@[simp, grind =]
lemma isDistrib_iff {A : Type*} [Lattice A] :
    IsDistrib A ↔ ∀ x y z : A, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) :=
  ⟨fun h ↦ h.le_sup_inf, fun h ↦ ⟨h⟩⟩

/-- Upgrade `[Lattice A] [ResiduatedLattice.IsDistrib A]` to a bundled `DistribLattice A`. -/
@[expose, instance_reducible]
def IsDistrib.toDistribLattice {A : Type*} [Lattice A] [IsDistrib A] : DistribLattice A where
  le_sup_inf := IsDistrib.le_sup_inf

/-- Every `DistribLattice` canonically satisfies `ResiduatedLattice.IsDistrib`. -/
instance (priority := 100) instIsDistribOfDistribLattice {A : Type*}
    [DistribLattice A] : IsDistrib A := ⟨fun _ _ _ ↦ le_sup_inf⟩

/-- Every integral algebra with `ResiduatedLatticeOps` carries an `OrderTop` with `⊤ = 1`. -/
@[expose, instance_reducible]
def IsIntegral.orderTop {A : Type*} [ResiduatedLatticeOps A] (h : IsIntegral A) : OrderTop A where
  top := 1
  le_top := h

/-- The top element of `h.orderTop` equals `1`. -/
lemma IsIntegral.orderTop_top {A : Type*} [ResiduatedLatticeOps A] (h : IsIntegral A) :
    @Top.top A h.orderTop.toTop = 1 := rfl

section ToppedResiduals

variable {A : Type*} [ResiduatedLattice A] [OrderTop A]

/-- Left division into the greatest element yields `⊤`: $x \backslash \top = \top$. -/
@[simp, grind =]
theorem ldiv_top_right (x : A) : ldiv x (⊤ : A) = ⊤ :=
  eq_top_iff.mpr (le_ldiv_iff.mpr le_top)

/-- Right division of the greatest element yields `⊤`: $\top / x = \top$. -/
@[simp, grind =]
theorem rdiv_top_left (x : A) : rdiv (⊤ : A) x = ⊤ :=
  eq_top_iff.mpr (le_rdiv_iff.mpr le_top)

end ToppedResiduals

end ResiduatedLattice

end ResiduatedHelpers

section FullTwistSection

namespace Order

/-- The full twist carrier $\mathrm{Tw}(L) = L \times L^{\mathrm{op}}$ of a type $L$, consisting of
pairs `(fst, snd)` ordered positively in `fst` and dually in `snd`. -/
@[ext]
structure FullTwist (L : Type*) where
  /-- Positive (assertive) coordinate $a \in L$. -/
  fst : L
  /-- Negative (refutative) coordinate $b \in L$. -/
  snd : L
  deriving DecidableEq

namespace FullTwist

section CarrierAPI

variable {L : Type*}

/-- Canonical bijection between `FullTwist L` and the Cartesian product `L × L`. -/
@[expose]
def equivProd : FullTwist L ≃ L × L :=
  ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

lemma equivProd_def : (equivProd : FullTwist L ≃ L × L) =
    ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ := rfl

@[simp, grind =]
lemma equivProd_apply (x : FullTwist L) : equivProd x = (x.fst, x.snd) := rfl

@[simp, grind =]
lemma equivProd_symm_apply (p : L × L) : equivProd.symm p = ⟨p.1, p.2⟩ := rfl

/-- `Fintype` structure on `FullTwist L` transferred from `L × L`. -/
instance instFintype [Fintype L] : Fintype (FullTwist L) :=
  Fintype.ofEquiv (L × L) equivProd.symm

/-- Cardinality of `FullTwist L` for finite `L`: $|\mathrm{Tw}(L)| = |L|^2$. -/
theorem card_eq [Fintype L] : Fintype.card (FullTwist L) = Fintype.card L * Fintype.card L := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod]

/-- `Inhabited` instance on `FullTwist L`. -/
instance instInhabited [Inhabited L] : Inhabited (FullTwist L) := ⟨⟨default, default⟩⟩

/-- `Nontrivial` instance on `FullTwist L` induced by `Nontrivial L`. -/
instance instNontrivial [Nontrivial L] : Nontrivial (FullTwist L) :=
  equivProd.symm.injective.nontrivial

end CarrierAPI

section PartialOrderAPI

variable {L : Type*} [PartialOrder L]

/-- Kalman twist partial order on `FullTwist L`:
$(a, b) \le (a', b') \iff a \le a' \wedge b' \le b$. -/
instance instPartialOrder : PartialOrder (FullTwist L) where
  le x y := x.fst ≤ y.fst ∧ y.snd ≤ x.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hxy hyz := ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩
  le_antisymm _ _ hxy hyx := FullTwist.ext (le_antisymm hxy.1 hyx.1) (le_antisymm hyx.2 hxy.2)

@[simp, grind =]
lemma le_iff {x y : FullTwist L} : x ≤ y ↔ x.fst ≤ y.fst ∧ y.snd ≤ x.snd :=
  Iff.rfl

@[grind =]
lemma mk_le_mk {a a' b b' : L} :
    (⟨a, b⟩ : FullTwist L) ≤ ⟨a', b'⟩ ↔ a ≤ a' ∧ b' ≤ b := Iff.rfl

variable (L) in
/-- Canonical order isomorphism `FullTwist L ≃o L × Lᵒᵈ`. -/
@[expose]
def orderIsoProdDual : FullTwist L ≃o L × Lᵒᵈ :=
  ⟨⟨fun x ↦ (x.fst, OrderDual.toDual x.snd), fun p ↦ ⟨p.1, OrderDual.ofDual p.2⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩

lemma orderIsoProdDual_def : (orderIsoProdDual L).toEquiv =
    ⟨fun x ↦ (x.fst, OrderDual.toDual x.snd), fun p ↦ ⟨p.1, OrderDual.ofDual p.2⟩,
      fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ := rfl

@[simp, grind =]
lemma orderIsoProdDual_apply (x : FullTwist L) :
    orderIsoProdDual L x = (x.fst, OrderDual.toDual x.snd) := rfl

@[simp, grind =]
lemma orderIsoProdDual_symm_apply (p : L × Lᵒᵈ) :
    (orderIsoProdDual L).symm p = ⟨p.1, OrderDual.ofDual p.2⟩ := rfl

end PartialOrderAPI

section LatticeAPI

variable {L : Type*} [Lattice L]

/-- Kalman twist lattice structure on `FullTwist L`:
$(a, b) \sqcup (a', b') = (a \sqcup a',\, b \sqcap b')$ and
$(a, b) \sqcap (a', b') = (a \sqcap a',\, b \sqcup b')$. -/
instance instLattice : Lattice (FullTwist L) where
  sup x y := ⟨x.fst ⊔ y.fst, x.snd ⊓ y.snd⟩
  le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩
  le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ hxz hyz := ⟨sup_le hxz.1 hyz.1, le_inf hxz.2 hyz.2⟩
  inf x y := ⟨x.fst ⊓ y.fst, x.snd ⊔ y.snd⟩
  inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ hxy hxz := ⟨le_inf hxy.1 hxz.1, sup_le hxy.2 hxz.2⟩

@[simp, grind =]
lemma fst_sup (x y : FullTwist L) : (x ⊔ y).fst = x.fst ⊔ y.fst := rfl

@[simp, grind =]
lemma snd_sup (x y : FullTwist L) : (x ⊔ y).snd = x.snd ⊓ y.snd := rfl

@[simp, grind =]
lemma fst_inf (x y : FullTwist L) : (x ⊓ y).fst = x.fst ⊓ y.fst := rfl

@[simp, grind =]
lemma snd_inf (x y : FullTwist L) : (x ⊓ y).snd = x.snd ⊔ y.snd := rfl

/-- Natural Kalman twist involution ${\sim}(a, b) = (b, a)$ on `FullTwist L`. -/
instance instInvolutionLattice : InvolutionLattice (FullTwist L) where
  inv x := ⟨x.snd, x.fst⟩
  inv_antitone _ _ h := ⟨h.2, h.1⟩
  inv_inv _ := rfl

@[simp, grind =]
lemma fst_inv (x : FullTwist L) : (InvolutionLattice.inv x).fst = x.snd := rfl

@[simp, grind =]
lemma snd_inv (x : FullTwist L) : (InvolutionLattice.inv x).snd = x.fst := rfl

@[simp, grind =]
lemma inv_mk (a b : L) :
    InvolutionLattice.inv (⟨a, b⟩ : FullTwist L) = ⟨b, a⟩ := rfl

/-- `ResiduatedLattice.IsDistrib` transfers from `L` to `FullTwist L`. -/
instance instIsDistrib [ResiduatedLattice.IsDistrib L] :
    ResiduatedLattice.IsDistrib (FullTwist L) where
  le_sup_inf x y z :=
    let _ : DistribLattice L := ResiduatedLattice.IsDistrib.toDistribLattice
    ⟨le_sup_inf, (inf_sup_left x.snd y.snd z.snd).le⟩

end LatticeAPI

/-- `DistribLattice` structure on `FullTwist L` over a distributive lattice `L`. -/
instance instDistribLattice {L : Type*} [DistribLattice L] : DistribLattice (FullTwist L) where
  le_sup_inf := ResiduatedLattice.IsDistrib.le_sup_inf

section ResiduatedLatticeSemigroup

variable {L : Type*} [ResiduatedLatticeSemigroup L]

/-- Tsinakis–Wille full twist structure: over any residuated lattice-ordered semigroup $L$,
`FullTwist L` forms an `InvolutiveResiduatedSemigroup` with multiplication
$(a, b) \cdot (a', b') = (a \cdot a',\, (b' / a) \sqcap (a' \backslash b))$ and residuals
$(a, b) \backslash (a', b') = ((a \backslash a') \sqcap (b / b'),\, b' \cdot a)$ and
$(a', b') / (a, b) = ((a' / a) \sqcap (b' \backslash b),\, a \cdot b')$. -/
instance instInvolutiveResiduatedSemigroup : InvolutiveResiduatedSemigroup (FullTwist L) :=
  { instInvolutionLattice with
    mul x y := ⟨x.fst * y.fst,
      ResiduatedSemigroup.rdiv y.snd x.fst ⊓ ResiduatedSemigroup.ldiv y.fst x.snd⟩
    mul_assoc x y z := FullTwist.ext (mul_assoc x.fst y.fst z.fst) <| by
      change ResiduatedSemigroup.rdiv z.snd (x.fst * y.fst) ⊓ ResiduatedSemigroup.ldiv z.fst
          (ResiduatedSemigroup.rdiv y.snd x.fst ⊓ ResiduatedSemigroup.ldiv y.fst x.snd) = _
      rw [ResiduatedLatticeSemigroup.ldiv_inf, ← ResiduatedSemigroup.rdiv_rdiv,
        ← ResiduatedSemigroup.rdiv_ldiv_comm, ResiduatedSemigroup.ldiv_ldiv, ← inf_assoc,
        ← ResiduatedLatticeSemigroup.rdiv_inf]; rfl
    ldiv x y := ⟨ResiduatedSemigroup.ldiv x.fst y.fst ⊓ ResiduatedSemigroup.rdiv x.snd y.snd,
      y.snd * x.fst⟩
    rdiv y x := ⟨ResiduatedSemigroup.rdiv y.fst x.fst ⊓ ResiduatedSemigroup.ldiv y.snd x.snd,
      x.fst * y.snd⟩
    mul_le_iff_le_rdiv x y z := by
      change x.fst * y.fst ≤ z.fst ∧ z.snd ≤ _ ⊓ _ ↔ x.fst ≤ _ ⊓ _ ∧ y.fst * z.snd ≤ x.snd
      rw [le_inf_iff, le_inf_iff, ResiduatedSemigroup.le_rdiv_iff, ResiduatedSemigroup.le_ldiv_iff,
        ResiduatedSemigroup.le_rdiv_iff, ResiduatedSemigroup.le_ldiv_iff, and_assoc]
    mul_le_iff_le_ldiv x y z := by
      change x.fst * y.fst ≤ z.fst ∧ z.snd ≤ _ ⊓ _ ↔ y.fst ≤ _ ⊓ _ ∧ z.snd * x.fst ≤ y.snd
      rw [le_inf_iff, le_inf_iff, ResiduatedSemigroup.le_rdiv_iff, ResiduatedSemigroup.le_ldiv_iff,
        ResiduatedSemigroup.le_ldiv_iff, ResiduatedSemigroup.le_rdiv_iff]
      exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₃⟩, h₂⟩, fun ⟨⟨h₁, h₃⟩, h₂⟩ ↦ ⟨h₁, h₂, h₃⟩⟩
    ldiv_eq_inv_mul x y := FullTwist.ext (inf_comm _ _) rfl
    rdiv_eq_inv_mul _ _ := rfl }

@[simp, grind =]
lemma fst_mul (x y : FullTwist L) : (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =]
lemma snd_mul (x y : FullTwist L) :
    (x * y).snd = ResiduatedSemigroup.rdiv y.snd x.fst ⊓ ResiduatedSemigroup.ldiv y.fst x.snd :=
  rfl

@[grind =]
lemma fst_ldiv_semigroup (x y : FullTwist L) :
    (ResiduatedSemigroup.ldiv x y).fst =
      ResiduatedSemigroup.ldiv x.fst y.fst ⊓ ResiduatedSemigroup.rdiv x.snd y.snd := rfl

@[grind =]
lemma snd_ldiv_semigroup (x y : FullTwist L) :
    (ResiduatedSemigroup.ldiv x y).snd = y.snd * x.fst := rfl

@[grind =]
lemma fst_rdiv_semigroup (y x : FullTwist L) :
    (ResiduatedSemigroup.rdiv y x).fst =
      ResiduatedSemigroup.rdiv y.fst x.fst ⊓ ResiduatedSemigroup.ldiv y.snd x.snd := rfl

@[grind =]
lemma snd_rdiv_semigroup (y x : FullTwist L) :
    (ResiduatedSemigroup.rdiv y x).snd = x.fst * y.snd := rfl

/-- If multiplication on `L` is commutative, then multiplication on `FullTwist L` is commutative. -/
theorem mul_comm_of_comm (hcomm : ∀ a b : L, a * b = b * a) (x y : FullTwist L) :
    x * y = y * x := by
  have hdiv : ∀ a b : L, ResiduatedSemigroup.ldiv a b = ResiduatedSemigroup.rdiv b a := fun a b ↦
    ResiduatedSemigroup.ldiv_eq_of_forall_le_iff fun z ↦ by
      rw [hcomm a z, ResiduatedSemigroup.mul_le_iff_le_rdiv]
  exact FullTwist.ext (hcomm x.fst y.fst) (by simp only [snd_mul, ← hdiv, inf_comm])

end ResiduatedLatticeSemigroup

section ToppedResiduatedLattice

variable {L : Type*} [ResiduatedLattice L] [OrderTop L]

/-- Topped Tsinakis–Wille specialization: when `L` is a residuated lattice with greatest element
`⊤`, `FullTwist L` forms an `InvolutiveResiduatedLattice` with unit `(1, ⊤)` and cyclic dualizing
constant `(⊤, 1)`. -/
instance instInvolutiveResiduatedLattice : InvolutiveResiduatedLattice (FullTwist L) :=
  InvolutiveResiduatedSemigroup.toInvolutiveResiduatedLatticeOfUnit ⟨1, ⊤⟩
    (fun x ↦ FullTwist.ext (one_mul x.fst) (by simp))
    (fun x ↦ FullTwist.ext (mul_one x.fst) (by simp))

@[simp, grind =]
lemma fst_one : (1 : FullTwist L).fst = 1 := rfl

@[simp, grind =]
lemma snd_one : (1 : FullTwist L).snd = ⊤ := rfl

@[simp, grind =]
lemma fst_ldiv (x y : FullTwist L) :
    (ResiduatedLatticeOps.ldiv x y).fst =
      ResiduatedLatticeOps.ldiv x.fst y.fst ⊓ ResiduatedLatticeOps.rdiv x.snd y.snd := rfl

@[simp, grind =]
lemma snd_ldiv (x y : FullTwist L) :
    (ResiduatedLatticeOps.ldiv x y).snd = y.snd * x.fst := rfl

@[simp, grind =]
lemma fst_rdiv (y x : FullTwist L) :
    (ResiduatedLatticeOps.rdiv y x).fst =
      ResiduatedLatticeOps.rdiv y.fst x.fst ⊓ ResiduatedLatticeOps.ldiv y.snd x.snd := rfl

@[simp, grind =]
lemma snd_rdiv (y x : FullTwist L) :
    (ResiduatedLatticeOps.rdiv y x).snd = x.fst * y.snd := rfl

@[simp, grind =]
lemma fst_inv_lattice (x : FullTwist L) :
    (InvolutiveResiduatedLattice.inv x).fst = x.snd := rfl

@[simp, grind =]
lemma snd_inv_lattice (x : FullTwist L) :
    (InvolutiveResiduatedLattice.inv x).snd = x.fst := rfl

/-- The cyclic dualizing constant ${\sim}1$ of `FullTwist L` is `(⊤, 1)`. -/
@[simp, grind =]
theorem inv_one : InvolutiveResiduatedLattice.inv (1 : FullTwist L) = ⟨⊤, 1⟩ := rfl

/-- Commutativity transfers from `L` to the topped full twist residuated lattice `FullTwist L`. -/
theorem isComm (hcomm : ResiduatedLattice.IsComm L) : ResiduatedLattice.IsComm (FullTwist L) :=
  mul_comm_of_comm hcomm

-- Definitional diamond checks across `InvolutionLattice` and `InvolutiveResiduatedSemigroup`.
example : (InvolutiveResiduatedLattice.toInvolutionLattice : InvolutionLattice (FullTwist L)) =
    instInvolutionLattice := rfl

example :
    (InvolutiveResiduatedLattice.toInvolutiveResiduatedSemigroup :
      InvolutiveResiduatedSemigroup (FullTwist L)) = instInvolutiveResiduatedSemigroup := rfl

end ToppedResiduatedLattice

end FullTwist

end Order

end FullTwistSection

section UnitPairLocalization

namespace Order.FullTwist

variable {L : Type*} [ResiduatedLattice L]

/-- The localizing pair $p_i = (1, i) \in \mathrm{Tw}(L)$ associated with an element $i \in L$. -/
@[expose]
def unitPair (i : L) : FullTwist L := ⟨1, i⟩

lemma unitPair_def (i : L) : unitPair i = ⟨1, i⟩ := rfl

@[simp, grind =]
lemma fst_unitPair (i : L) : (unitPair i).fst = 1 := rfl

@[simp, grind =]
lemma snd_unitPair (i : L) : (unitPair i).snd = i := rfl

/-- Left multiplication by `(1, i)`: $(1, i) \cdot (a, b) = (a,\, b \sqcap (a \backslash i))$. -/
@[simp, grind =]
theorem unitPair_mul (i : L) (x : FullTwist L) :
    unitPair i * x = ⟨x.fst, x.snd ⊓ ResiduatedLatticeOps.ldiv x.fst i⟩ :=
  FullTwist.ext (one_mul x.fst) (by simp)

/-- Right multiplication by `(1, i)`: $(a, b) \cdot (1, i) = (a,\, (i / a) \sqcap b)$. -/
@[simp, grind =]
theorem mul_unitPair (i : L) (x : FullTwist L) :
    x * unitPair i = ⟨x.fst, ResiduatedLatticeOps.rdiv i x.fst ⊓ x.snd⟩ :=
  FullTwist.ext (mul_one x.fst) (by simp)

/-- Left division by `(1, i)`: $(1, i) \backslash (a, b) = (a \sqcap (i / b),\, b)$. -/
theorem ldiv_unitPair_left (i : L) (x : FullTwist L) :
    ResiduatedSemigroup.ldiv (unitPair i) x = ⟨x.fst ⊓ ResiduatedLatticeOps.rdiv i x.snd, x.snd⟩ :=
  FullTwist.ext (by simp [fst_ldiv_semigroup]) (by simp [snd_ldiv_semigroup])

/-- Right division by `(1, i)`: $(a, b) / (1, i) = (a \sqcap (b \backslash i),\, b)$. -/
theorem rdiv_unitPair_right (i : L) (x : FullTwist L) :
    ResiduatedSemigroup.rdiv x (unitPair i) = ⟨x.fst ⊓ ResiduatedLatticeOps.ldiv x.snd i, x.snd⟩ :=
  FullTwist.ext (by simp [fst_rdiv_semigroup]) (by simp [snd_rdiv_semigroup])

/-- `(1, i)` is idempotent in `FullTwist L`: $(1, i) \cdot (1, i) = (1, i)$. -/
theorem unitPair_mul_self (i : L) : unitPair i * unitPair i = unitPair i :=
  FullTwist.ext (one_mul 1) (by simp)

/-- `(1, i)` is a positive element of `FullTwist L`. -/
theorem isPositiveElement_unitPair (i : L) :
    ResiduatedLatticeSemigroup.IsPositiveElement (unitPair i) :=
  fun x ↦ by
    rw [ldiv_unitPair_left, rdiv_unitPair_right, unitPair_mul, mul_unitPair]
    exact ⟨⟨inf_le_left, le_rfl⟩, ⟨inf_le_left, le_rfl⟩,
      ⟨le_rfl, inf_le_left⟩, ⟨le_rfl, inf_le_right⟩⟩

/-- For every $i \in L$, `unitPair i = (1, i)` is a positive idempotent of `FullTwist L`. -/
theorem isPositiveIdempotent_unitPair (i : L) :
    ResiduatedLatticeSemigroup.IsPositiveIdempotent (unitPair i) :=
  ⟨unitPair_mul_self i, isPositiveElement_unitPair i⟩

/-- Explicit action of the Galatos–Jipsen double-division operator at `(1, i)` on `FullTwist L`:
$\delta_{(1, i)}(a, b) = (a \sqcap (i / b) \sqcap (b \backslash i),\, b)$. -/
theorem doubleDiv_unitPair (i : L) (x : FullTwist L) :
    ResiduatedLatticeSemigroup.doubleDiv (unitPair i) x =
      ⟨x.fst ⊓ ResiduatedLatticeOps.rdiv i x.snd ⊓ ResiduatedLatticeOps.ldiv x.snd i, x.snd⟩ := by
  rw [ResiduatedLatticeSemigroup.doubleDiv_def, ldiv_unitPair_left, rdiv_unitPair_right]

/-- Fixed-point characterization of $\delta_{(1, i)}$ on `FullTwist L`:
$\delta_{(1, i)}(a, b) = (a, b) \iff a \cdot b \sqcup b \cdot a \le i$. -/
theorem doubleDiv_unitPair_eq_self_iff {i : L} {x : FullTwist L} :
    ResiduatedLatticeSemigroup.doubleDiv (unitPair i) x = x ↔
      x.fst * x.snd ⊔ x.snd * x.fst ≤ i := by
  rw [doubleDiv_unitPair, FullTwist.ext_iff, and_iff_left rfl, inf_assoc, inf_eq_left, le_inf_iff,
    ResiduatedLattice.le_rdiv_iff, ResiduatedLattice.le_ldiv_iff, sup_le_iff]

/-- Membership in `DoubleDivImage (unitPair i)` is equivalent to
$a \cdot b \sqcup b \cdot a \le i$. -/
theorem mem_doubleDivImage_unitPair_iff {i : L} {x : FullTwist L} :
    (x * unitPair i = x ∧ unitPair i * x = x) ↔ x.fst * x.snd ⊔ x.snd * x.fst ≤ i := by
  rw [← (isPositiveIdempotent_unitPair i).doubleDiv_eq_self_iff, doubleDiv_unitPair_eq_self_iff]

/-- Canonical `InvolutiveResiduatedLattice` instance on
`DoubleDivImage (FullTwist.unitPair i)`. -/
instance instInvolutiveResiduatedLatticeDoubleDivImageUnitPair (i : L) :
    InvolutiveResiduatedLattice (ResiduatedLatticeSemigroup.DoubleDivImage (unitPair i)) :=
  ResiduatedLatticeSemigroup.DoubleDivImage.instInvolutiveResiduatedLattice
    (isPositiveIdempotent_unitPair i)

end Order.FullTwist

end UnitPairLocalization

section LocalizedTwist

namespace Order

/-- The localized twist structure
$\mathrm{Tw}(L, i) = \{(a, b) \in L \times L \mid a \cdot b \sqcup b \cdot a \le i\}$. -/
@[ext]
structure Twist (L : Type*) [Mul L] [Max L] [LE L] (i : L) where
  /-- Positive (assertive) coordinate $a \in L$. -/
  fst : L
  /-- Negative (refutative) coordinate $b \in L$. -/
  snd : L
  /-- Twist compatibility bound $a \cdot b \sqcup b \cdot a \le i$. -/
  mul_sup_mul_le : fst * snd ⊔ snd * fst ≤ i

namespace Twist

section CarrierAPI

variable {L : Type*} [Mul L] [Max L] [LE L]

/-- Forgetful inclusion from `Twist L i` into the ambient `FullTwist L`. -/
@[expose]
def toFullTwist {i : L} (x : Twist L i) : FullTwist L := ⟨x.fst, x.snd⟩

lemma toFullTwist_def {i : L} (x : Twist L i) : x.toFullTwist = ⟨x.fst, x.snd⟩ := rfl

@[simp, grind =]
lemma fst_toFullTwist {i : L} (x : Twist L i) : x.toFullTwist.fst = x.fst := rfl

@[simp, grind =]
lemma snd_toFullTwist {i : L} (x : Twist L i) : x.toFullTwist.snd = x.snd := rfl

/-- `Twist.toFullTwist` is injective. -/
theorem toFullTwist_injective {i : L} :
    Function.Injective (toFullTwist : Twist L i → FullTwist L) :=
  fun _ _ h ↦ Twist.ext (congrArg FullTwist.fst h) (congrArg FullTwist.snd h)

@[simp, grind =]
lemma toFullTwist_inj {i : L} {x y : Twist L i} :
    x.toFullTwist = y.toFullTwist ↔ x = y := toFullTwist_injective.eq_iff

/-- Decidable equality on `Twist L i` inherited from `DecidableEq L`. -/
instance instDecidableEq [DecidableEq L] {i : L} : DecidableEq (Twist L i) :=
  fun x y ↦ decidable_of_iff (x.toFullTwist = y.toFullTwist) toFullTwist_inj

/-- Canonical equivalence between `Twist L i` and
`{p : L × L // p.1 * p.2 ⊔ p.2 * p.1 ≤ i}`. -/
@[expose]
def equivSubtype (i : L) : Twist L i ≃ {p : L × L // p.1 * p.2 ⊔ p.2 * p.1 ≤ i} :=
  ⟨fun x ↦ ⟨(x.fst, x.snd), x.mul_sup_mul_le⟩, fun p ↦ ⟨p.val.1, p.val.2, p.property⟩,
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

lemma equivSubtype_def (i : L) : equivSubtype i =
    ⟨fun x ↦ ⟨(x.fst, x.snd), x.mul_sup_mul_le⟩, fun p ↦ ⟨p.val.1, p.val.2, p.property⟩,
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩ := rfl

@[simp, grind =]
lemma equivSubtype_apply {i : L} (x : Twist L i) :
    (equivSubtype i x).val = (x.fst, x.snd) := rfl

@[simp, grind =]
lemma fst_equivSubtype_symm {i : L}
    (p : {p : L × L // p.1 * p.2 ⊔ p.2 * p.1 ≤ i}) : ((equivSubtype i).symm p).fst = p.val.1 := rfl

@[simp, grind =]
lemma snd_equivSubtype_symm {i : L}
    (p : {p : L × L // p.1 * p.2 ⊔ p.2 * p.1 ≤ i}) : ((equivSubtype i).symm p).snd = p.val.2 := rfl

/-- `Fintype` structure on `Twist L i` when `L` is finite with a decidable order relation. -/
instance instFintype [Fintype L] [DecidableRel (· ≤ · : L → L → Prop)] (i : L) :
    Fintype (Twist L i) := Fintype.ofEquiv _ (equivSubtype i).symm

end CarrierAPI

section ConstructorsAndOrder

/-- Left product bound $a \cdot b \le i$ for $(a, b) \in \mathrm{Tw}(L, i)$. -/
theorem mul_le_left {L : Type*} [SemilatticeSup L] [Mul L] {i : L} (x : Twist L i) :
    x.fst * x.snd ≤ i := le_sup_left.trans x.mul_sup_mul_le

/-- Right product bound $b \cdot a \le i$ for $(a, b) \in \mathrm{Tw}(L, i)$. -/
theorem mul_le_right {L : Type*} [SemilatticeSup L] [Mul L] {i : L} (x : Twist L i) :
    x.snd * x.fst ≤ i := le_sup_right.trans x.mul_sup_mul_le

/-- Induced Kalman twist partial order on `Twist L i`. -/
instance instPartialOrder {L : Type*} [Mul L] [Max L] [PartialOrder L] (i : L) :
    PartialOrder (Twist L i) where
  le x y := x.fst ≤ y.fst ∧ y.snd ≤ x.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hxy hyz := ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩
  le_antisymm _ _ hxy hyx := Twist.ext (le_antisymm hxy.1 hyx.1) (le_antisymm hyx.2 hxy.2)

@[simp, grind =]
theorem le_iff {L : Type*} [Mul L] [Max L] [PartialOrder L] {i : L}
    {x y : Twist L i} : x ≤ y ↔ x.fst ≤ y.fst ∧ y.snd ≤ x.snd := Iff.rfl

@[grind =]
lemma toFullTwist_le_toFullTwist_iff {L : Type*} [Mul L] [Max L] [PartialOrder L]
    {i : L} {x y : Twist L i} : x.toFullTwist ≤ y.toFullTwist ↔ x ≤ y := Iff.rfl

end ConstructorsAndOrder

section InvolutiveResiduatedLattice

variable {L : Type*} [ResiduatedLattice L]

/-- Construct an element of `Twist L i` from $a \cdot b \le i$ when $i$ is cyclic. -/
@[expose]
def mkOfCyclic {i : L} (hi : ResiduatedLattice.IsCyclicElement i) (a b : L) (hab : a * b ≤ i) :
    Twist L i := ⟨a, b, hi.mul_sup_mul_le_iff_mul_le.mpr hab⟩

lemma mkOfCyclic_def {i : L} (hi : ResiduatedLattice.IsCyclicElement i) (a b : L)
    (hab : a * b ≤ i) : mkOfCyclic hi a b hab = ⟨a, b, hi.mul_sup_mul_le_iff_mul_le.mpr hab⟩ := rfl

@[simp, grind =]
lemma fst_mkOfCyclic {i : L} (hi : ResiduatedLattice.IsCyclicElement i) (a b : L)
    (hab : a * b ≤ i) : (mkOfCyclic hi a b hab).fst = a := rfl

@[simp, grind =]
lemma snd_mkOfCyclic {i : L} (hi : ResiduatedLattice.IsCyclicElement i) (a b : L)
    (hab : a * b ≤ i) : (mkOfCyclic hi a b hab).snd = b := rfl

/-- Every element of `Twist L i` maps into `DoubleDivImage (FullTwist.unitPair i)`. -/
theorem toFullTwist_mem_doubleDivImage {i : L} (x : Twist L i) :
    x.toFullTwist * FullTwist.unitPair i = x.toFullTwist ∧
      FullTwist.unitPair i * x.toFullTwist = x.toFullTwist :=
  FullTwist.mem_doubleDivImage_unitPair_iff.mpr x.mul_sup_mul_le

/-- Localized twist residuated lattice theorem: for every residuated lattice $L$ and $i \in L$,
`Twist L i` forms an `InvolutiveResiduatedLattice` with unit `(1, i)` and dualizing constant
`(i, 1)`. -/
instance instInvolutiveResiduatedLattice (i : L) : InvolutiveResiduatedLattice (Twist L i) :=
  { instPartialOrder i with
    sup x y := ⟨x.fst ⊔ y.fst, x.snd ⊓ y.snd, FullTwist.mem_doubleDivImage_unitPair_iff.mp
      (ResiduatedLatticeSemigroup.DoubleDivImage.sup_mem
        (toFullTwist_mem_doubleDivImage x) (toFullTwist_mem_doubleDivImage y))⟩
    le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩
    le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
    sup_le _ _ _ hxz hyz := ⟨sup_le hxz.1 hyz.1, le_inf hxz.2 hyz.2⟩
    inf x y := ⟨x.fst ⊓ y.fst, x.snd ⊔ y.snd, FullTwist.mem_doubleDivImage_unitPair_iff.mp
      (ResiduatedLatticeSemigroup.DoubleDivImage.inf_mem (FullTwist.isPositiveElement_unitPair i)
        (toFullTwist_mem_doubleDivImage x) (toFullTwist_mem_doubleDivImage y))⟩
    inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
    inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
    le_inf _ _ _ hxy hxz := ⟨le_inf hxy.1 hxz.1, sup_le hxy.2 hxz.2⟩
    mul x y := ⟨x.fst * y.fst,
      ResiduatedLatticeOps.rdiv y.snd x.fst ⊓ ResiduatedLatticeOps.ldiv y.fst x.snd,
      FullTwist.mem_doubleDivImage_unitPair_iff.mp
        (ResiduatedLatticeSemigroup.DoubleDivImage.mul_mem
          (toFullTwist_mem_doubleDivImage x) (toFullTwist_mem_doubleDivImage y))⟩
    one := ⟨1, i, by rw [one_mul, mul_one, sup_idem]⟩
    mul_assoc x y z := toFullTwist_injective (mul_assoc x.toFullTwist y.toFullTwist z.toFullTwist)
    one_mul x := toFullTwist_injective (toFullTwist_mem_doubleDivImage x).2
    mul_one x := toFullTwist_injective (toFullTwist_mem_doubleDivImage x).1
    ldiv x y := ⟨ResiduatedLatticeOps.ldiv x.fst y.fst ⊓ ResiduatedLatticeOps.rdiv x.snd y.snd,
      y.snd * x.fst, FullTwist.mem_doubleDivImage_unitPair_iff.mp
        (ResiduatedLatticeSemigroup.DoubleDivImage.ldiv_mem (FullTwist.isPositiveElement_unitPair i)
          (toFullTwist_mem_doubleDivImage x) (toFullTwist_mem_doubleDivImage y))⟩
    rdiv y x := ⟨ResiduatedLatticeOps.rdiv y.fst x.fst ⊓ ResiduatedLatticeOps.ldiv y.snd x.snd,
      x.fst * y.snd, FullTwist.mem_doubleDivImage_unitPair_iff.mp
        (ResiduatedLatticeSemigroup.DoubleDivImage.rdiv_mem (FullTwist.isPositiveElement_unitPair i)
          (toFullTwist_mem_doubleDivImage x) (toFullTwist_mem_doubleDivImage y))⟩
    mul_le_iff_le_rdiv x y z :=
      ResiduatedSemigroup.mul_le_iff_le_rdiv x.toFullTwist y.toFullTwist z.toFullTwist
    mul_le_iff_le_ldiv x y z :=
      ResiduatedSemigroup.mul_le_iff_le_ldiv x.toFullTwist y.toFullTwist z.toFullTwist
    inv x := ⟨x.snd, x.fst, by rw [sup_comm]; exact x.mul_sup_mul_le⟩
    inv_inv _ := Twist.ext rfl rfl
    ldiv_inv_eq_rdiv_inv x y := toFullTwist_injective
      (InvolutiveResiduatedSemigroup.ldiv_inv_eq_rdiv_inv x.toFullTwist y.toFullTwist) }

section SimpAPI

variable {i : L}

@[simp, grind =]
theorem fst_one : (1 : Twist L i).fst = 1 := rfl

@[simp, grind =]
theorem snd_one : (1 : Twist L i).snd = i := rfl

@[simp, grind =]
theorem fst_sup (x y : Twist L i) : (x ⊔ y).fst = x.fst ⊔ y.fst := rfl

@[simp, grind =]
theorem snd_sup (x y : Twist L i) : (x ⊔ y).snd = x.snd ⊓ y.snd := rfl

@[simp, grind =]
theorem fst_inf (x y : Twist L i) : (x ⊓ y).fst = x.fst ⊓ y.fst := rfl

@[simp, grind =]
theorem snd_inf (x y : Twist L i) : (x ⊓ y).snd = x.snd ⊔ y.snd := rfl

@[simp, grind =]
theorem fst_mul (x y : Twist L i) : (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =]
theorem snd_mul (x y : Twist L i) :
    (x * y).snd = ResiduatedLatticeOps.rdiv y.snd x.fst ⊓ ResiduatedLatticeOps.ldiv y.fst x.snd :=
  rfl

@[simp, grind =]
theorem fst_ldiv (x y : Twist L i) :
    (ResiduatedLatticeOps.ldiv x y).fst =
      ResiduatedLatticeOps.ldiv x.fst y.fst ⊓ ResiduatedLatticeOps.rdiv x.snd y.snd := rfl

@[simp, grind =]
theorem snd_ldiv (x y : Twist L i) :
    (ResiduatedLatticeOps.ldiv x y).snd = y.snd * x.fst := rfl

@[simp, grind =]
theorem fst_rdiv (y x : Twist L i) :
    (ResiduatedLatticeOps.rdiv y x).fst =
      ResiduatedLatticeOps.rdiv y.fst x.fst ⊓ ResiduatedLatticeOps.ldiv y.snd x.snd := rfl

@[simp, grind =]
theorem snd_rdiv (y x : Twist L i) :
    (ResiduatedLatticeOps.rdiv y x).snd = x.fst * y.snd := rfl

@[simp, grind =]
theorem fst_inv (x : Twist L i) :
    (InvolutiveResiduatedLattice.inv x).fst = x.snd := rfl

@[simp, grind =]
theorem snd_inv (x : Twist L i) :
    (InvolutiveResiduatedLattice.inv x).snd = x.fst := rfl

@[simp, grind =]
lemma toFullTwist_one : (1 : Twist L i).toFullTwist = FullTwist.unitPair i := rfl

@[simp, grind =]
lemma toFullTwist_sup (x y : Twist L i) :
    (x ⊔ y).toFullTwist = x.toFullTwist ⊔ y.toFullTwist := rfl

@[simp, grind =]
lemma toFullTwist_inf (x y : Twist L i) :
    (x ⊓ y).toFullTwist = x.toFullTwist ⊓ y.toFullTwist := rfl

@[simp, grind =]
lemma toFullTwist_mul (x y : Twist L i) :
    (x * y).toFullTwist = x.toFullTwist * y.toFullTwist := rfl

@[simp, grind =]
lemma toFullTwist_ldiv (x y : Twist L i) :
    (ResiduatedLatticeOps.ldiv x y).toFullTwist =
      ResiduatedSemigroup.ldiv x.toFullTwist y.toFullTwist := rfl

@[simp, grind =]
lemma toFullTwist_rdiv (y x : Twist L i) :
    (ResiduatedLatticeOps.rdiv y x).toFullTwist =
      ResiduatedSemigroup.rdiv y.toFullTwist x.toFullTwist := rfl

@[simp, grind =]
lemma toFullTwist_inv (x : Twist L i) :
    (InvolutiveResiduatedLattice.inv x).toFullTwist = InvolutionLattice.inv x.toFullTwist := rfl

/-- The cyclic dualizing constant ${\sim}1$ of `Twist L i` has coordinates `(i, 1)`. -/
theorem inv_one_eq (i : L) :
    InvolutiveResiduatedLattice.inv (1 : Twist L i) = ⟨i, 1, by rw [mul_one, one_mul, sup_idem]⟩ :=
  rfl

end SimpAPI

/-- Canonical bundled isomorphism of involutive residuated lattices between `Twist L i` and the
Galatos–Jipsen double-division localization `DoubleDivImage (FullTwist.unitPair i)`. -/
@[expose]
def equivDoubleDivImage (i : L) :
    InvolutiveResiduatedLatticeEquiv (Twist L i)
      (ResiduatedLatticeSemigroup.DoubleDivImage (FullTwist.unitPair i)) :=
  InvolutiveResiduatedLatticeEquiv.ofMulInvEquiv
    ⟨fun x ↦ ⟨x.toFullTwist, toFullTwist_mem_doubleDivImage x⟩,
      fun y ↦ ⟨y.val.fst, y.val.snd, FullTwist.mem_doubleDivImage_unitPair_iff.mp y.property⟩,
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl)

lemma equivDoubleDivImage_def (i : L) (x : Twist L i) :
    (equivDoubleDivImage i x).val = x.toFullTwist := rfl

@[simp, grind =]
lemma equivDoubleDivImage_apply_coe (i : L) (x : Twist L i) :
    (equivDoubleDivImage i x).val = x.toFullTwist := rfl

@[simp, grind =]
lemma fst_equivDoubleDivImage_symm (i : L)
    (y : ResiduatedLatticeSemigroup.DoubleDivImage (FullTwist.unitPair i)) :
    ((equivDoubleDivImage i).symm y).fst = y.val.fst := rfl

@[simp, grind =]
lemma snd_equivDoubleDivImage_symm (i : L)
    (y : ResiduatedLatticeSemigroup.DoubleDivImage (FullTwist.unitPair i)) :
    ((equivDoubleDivImage i).symm y).snd = y.val.snd := rfl

end InvolutiveResiduatedLattice

section InheritedProperties

section OverResiduatedLattice

variable {L : Type*} [ResiduatedLattice L]

/-- If `L` is commutative (`ResiduatedLattice.IsComm L`), then `Twist L i` is commutative. -/
theorem isComm (hcomm : ResiduatedLattice.IsComm L) (i : L) :
    ResiduatedLattice.IsComm (Twist L i) :=
  fun x y ↦ toFullTwist_injective (FullTwist.mul_comm_of_comm hcomm x.toFullTwist y.toFullTwist)

/-- `ResiduatedLattice.IsDistrib` transfers from `L` to `Twist L i`. -/
instance instIsDistrib [ResiduatedLattice.IsDistrib L] (i : L) :
    ResiduatedLattice.IsDistrib (Twist L i) where
  le_sup_inf x y z :=
    show ((x ⊔ y) ⊓ (x ⊔ z)).toFullTwist ≤ (x ⊔ (y ⊓ z)).toFullTwist from
      ResiduatedLattice.IsDistrib.le_sup_inf x.toFullTwist y.toFullTwist z.toFullTwist

/-- Whenever the underlying lattice of `L` is distributive (`[ResiduatedLattice.IsDistrib L]`,
automatically synthesized from `[DistribLattice L]`), `Twist L i` is a distributive lattice. -/
instance instDistribLattice [ResiduatedLattice.IsDistrib L] (i : L) :
    DistribLattice (Twist L i) where
  le_sup_inf := ResiduatedLattice.IsDistrib.le_sup_inf

/-- Characterization of oddness: `Twist L i` satisfies `IsOdd` iff $i = 1$. -/
@[grind =]
theorem isOdd_iff {i : L} :
    InvolutiveResiduatedLattice.IsOdd (Twist L i) ↔ i = 1 :=
  ⟨fun h ↦ congrArg fst h, fun h ↦ Twist.ext h h.symm⟩

/-- At $i = 1$, `Twist L 1` is an odd involutive residuated lattice. -/
theorem isOdd_one : InvolutiveResiduatedLattice.IsOdd (Twist L 1) := isOdd_iff.mpr rfl

/-- When $L$ is an integral residuated lattice ($x \le 1$ for all $x \in L$), `Twist L 1` is
canonically isomorphic to `FullTwist L` equipped with unit `(1, 1)` via `h.orderTop`. -/
@[expose]
def equivFullTwistOfIntegral (h : ResiduatedLattice.IsIntegral L) :
    @InvolutiveResiduatedLatticeEquiv (Twist L 1) (FullTwist L) inferInstance
      (@FullTwist.instInvolutiveResiduatedLattice L _ h.orderTop) :=
  let instFT := @FullTwist.instInvolutiveResiduatedLattice L _ h.orderTop
  @InvolutiveResiduatedLatticeEquiv.ofMulInvEquiv (Twist L 1) (FullTwist L) inferInstance instFT
    ⟨toFullTwist, fun x ↦ ⟨x.fst, x.snd, sup_le
      ((ResiduatedLattice.mul_le_mul (h x.fst) (h x.snd)).trans_eq (mul_one 1))
      ((ResiduatedLattice.mul_le_mul (h x.snd) (h x.fst)).trans_eq (mul_one 1))⟩,
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl)

@[simp, grind =]
lemma equivFullTwistOfIntegral_apply (h : ResiduatedLattice.IsIntegral L)
    (x : Twist L 1) : equivFullTwistOfIntegral h x = x.toFullTwist := rfl

@[simp, grind =]
lemma equivFullTwistOfIntegral_symm_toFullTwist
    (h : ResiduatedLattice.IsIntegral L) (x : FullTwist L) :
    ((@InvolutiveResiduatedLatticeEquiv.symm _ _ _
      (@FullTwist.instInvolutiveResiduatedLattice L _ h.orderTop)
      (equivFullTwistOfIntegral h)) x).toFullTwist = x := rfl

section Bounded

variable [OrderBot L]

/-- Over any lower-bounded residuated lattice `L`, `Twist L i` is a bounded lattice with least
element $(\bot, \bot \backslash \bot)$ and greatest element $(\bot \backslash \bot, \bot)$. -/
instance instBoundedOrder (i : L) : BoundedOrder (Twist L i) where
  bot := ⟨⊥, ResiduatedLatticeOps.ldiv ⊥ ⊥, by
    rw [ResiduatedLatticeSemigroup.bot_mul, ResiduatedLatticeSemigroup.mul_bot, sup_idem]
    exact bot_le⟩
  bot_le x := ⟨bot_le, ResiduatedLatticeSemigroup.le_ldiv_bot_bot x.snd⟩
  top := ⟨ResiduatedLatticeOps.ldiv ⊥ ⊥, ⊥, by
    rw [ResiduatedLatticeSemigroup.mul_bot, ResiduatedLatticeSemigroup.bot_mul, sup_idem]
    exact bot_le⟩
  le_top x := ⟨ResiduatedLatticeSemigroup.le_ldiv_bot_bot x.fst, bot_le⟩

@[simp, grind =]
theorem fst_bot {i : L} : (⊥ : Twist L i).fst = ⊥ := rfl

@[simp, grind =]
theorem snd_bot {i : L} :
    (⊥ : Twist L i).snd = ResiduatedLatticeOps.ldiv ⊥ ⊥ := rfl

@[simp, grind =]
theorem fst_top {i : L} :
    (⊤ : Twist L i).fst = ResiduatedLatticeOps.ldiv ⊥ ⊥ := rfl

@[simp, grind =]
theorem snd_top {i : L} : (⊤ : Twist L i).snd = ⊥ := rfl

/-- Bounded involution lattice structure on `Twist L i` over a lower-bounded residuated lattice. -/
instance instBoundedInvolutionLattice (i : L) : BoundedInvolutionLattice (Twist L i) where

/-- De Morgan algebra structure on `Twist L i` over a lower-bounded distributive residuated
lattice. -/
instance instDeMorganAlgebra [ResiduatedLattice.IsDistrib L] (i : L) :
    InvolutionLattice.DeMorganAlgebra (Twist L i) where

/-- In `Twist L i` over a lower-bounded residuated lattice, ${\sim}\bot = \top$. -/
@[simp, grind =]
theorem inv_bot {i : L} :
    InvolutiveResiduatedLattice.inv (⊥ : Twist L i) = ⊤ := Twist.ext rfl rfl

/-- In `Twist L i` over a lower-bounded residuated lattice, ${\sim}\top = \bot$. -/
@[simp, grind =]
theorem inv_top {i : L} :
    InvolutiveResiduatedLattice.inv (⊤ : Twist L i) = ⊥ := Twist.ext rfl rfl

end Bounded

end OverResiduatedLattice

section OverCommResiduatedLattice

variable {L : Type*} [CommResiduatedLattice L]

/-- Construct an element of `Twist L i` over a `CommResiduatedLattice` from $a \cdot b \le i$. -/
@[expose]
def mkOfComm {i : L} (a b : L) (hab : a * b ≤ i) : Twist L i :=
  mkOfCyclic (CommResiduatedLattice.isCyclicElement i) a b hab

lemma mkOfComm_def {i : L} (a b : L) (hab : a * b ≤ i) :
    mkOfComm a b hab = mkOfCyclic (CommResiduatedLattice.isCyclicElement i) a b hab := rfl

@[simp, grind =]
lemma fst_mkOfComm {i : L} (a b : L) (hab : a * b ≤ i) :
    (mkOfComm a b hab).fst = a := rfl

@[simp, grind =]
lemma snd_mkOfComm {i : L} (a b : L) (hab : a * b ≤ i) :
    (mkOfComm a b hab).snd = b := rfl

/-- Upgrade `Twist L i` over a `CommResiduatedLattice L` to a `CommResiduatedLattice` with
implication `x ⇨ y = ldiv x y` (provided as `@[instance_reducible] def` so `rdiv` never forms a
non-definitional diamond with `Twist.instInvolutiveResiduatedLattice`). -/
@[expose, instance_reducible]
def toCommResiduatedLattice (i : L) : CommResiduatedLattice (Twist L i) where
  mul_comm := isComm (fun a b ↦ mul_comm a b) i
  himp := ResiduatedLatticeOps.ldiv
  mul_le_iff_le_himp := ResiduatedLattice.mul_le_iff_le_ldiv _ _ _

lemma toCommResiduatedLattice_himp (i : L) (x y : Twist L i) :
    @HImp.himp (Twist L i) (toCommResiduatedLattice i).toHImp x y =
      ResiduatedLatticeOps.ldiv x y := rfl

end OverCommResiduatedLattice

end InheritedProperties

end Twist

end Order

end LocalizedTwist

section TwistDownsetAndMaximalLocus

namespace ResiduatedLattice

variable {L : Type*} [ResiduatedLattice L]

/-- The symmetric twist polarity $\sigma_i(x) = (i / x) \sqcap (x \backslash i)$ associated with
an element $i \in L$ of a residuated lattice. -/
@[expose]
def twistPolar (i x : L) : L := rdiv i x ⊓ ldiv x i

lemma twistPolar_def (i x : L) : twistPolar i x = rdiv i x ⊓ ldiv x i := rfl

/-- Evaluating `twistPolar i` at `1` yields `i`. -/
@[simp, grind =]
theorem twistPolar_one (i : L) : twistPolar i 1 = i := by
  rw [twistPolar_def, rdiv_one_right, ldiv_one_left, inf_idem]

/-- The twist polarity $\sigma_i$ reverses the lattice order on $L$. -/
theorem twistPolar_antitone (i : L) : Antitone (twistPolar i) :=
  fun _ _ h ↦ inf_le_inf (rdiv_anti_right i h) (ldiv_anti_left h i)

/-- Residuation characterization of $x \le \sigma_i(y)$ via $x \cdot y \sqcup y \cdot x \le i$. -/
theorem le_twistPolar_iff_mul_sup_mul_le {i x y : L} :
    x ≤ twistPolar i y ↔ x * y ⊔ y * x ≤ i := by
  rw [twistPolar_def, le_inf_iff, le_rdiv_iff, le_ldiv_iff, sup_le_iff]

/-- Self-adjoint Galois symmetry of `twistPolar i`: $x \le \sigma_i(y) \iff y \le \sigma_i(x)$. -/
theorem le_twistPolar_iff {i x y : L} : x ≤ twistPolar i y ↔ y ≤ twistPolar i x := by
  rw [le_twistPolar_iff_mul_sup_mul_le, le_twistPolar_iff_mul_sup_mul_le, sup_comm]

/-- Galois closure inequality $x \le \sigma_i(\sigma_i(x))$ for the twist polarity. -/
theorem le_twistPolar_twistPolar {i : L} (x : L) : x ≤ twistPolar i (twistPolar i x) :=
  le_twistPolar_iff.mp le_rfl

/-- Triple-application stabilization $\sigma_i(\sigma_i(\sigma_i(x))) = \sigma_i(x)$. -/
@[simp, grind =]
theorem twistPolar_idem_three {i : L} (x : L) :
    twistPolar i (twistPolar i (twistPolar i x)) = twistPolar i x :=
  le_antisymm (twistPolar_antitone i (le_twistPolar_twistPolar x))
    (le_twistPolar_twistPolar (twistPolar i x))

/-- When $i$ is cyclic, $\sigma_i(x)$ simplifies to $x \backslash i$. -/
theorem IsCyclicElement.twistPolar_eq_ldiv {i : L} (hi : IsCyclicElement i) (x : L) :
    twistPolar i x = ldiv x i := by
  rw [twistPolar_def, ← hi x, inf_idem]

/-- When $i$ is cyclic, $\sigma_i(x)$ also equals $i / x$. -/
theorem IsCyclicElement.twistPolar_eq_rdiv {i : L} (hi : IsCyclicElement i) (x : L) :
    twistPolar i x = rdiv i x := by
  rw [hi.twistPolar_eq_ldiv, hi x]

/-- The underlying pair set $\{(a, b) \in L \times L \mid a \cdot b \sqcup b \cdot a \le i\}$ of
`Twist L i` inside $L \times L$. -/
@[expose]
def twistPairSet (i : L) : Set (L × L) := {p : L × L | p.1 * p.2 ⊔ p.2 * p.1 ≤ i}

lemma twistPairSet_def (i : L) : twistPairSet i = {p : L × L | p.1 * p.2 ⊔ p.2 * p.1 ≤ i} := rfl

@[simp, grind =]
lemma mem_twistPairSet_iff {i : L} {p : L × L} :
    p ∈ twistPairSet i ↔ p.1 * p.2 ⊔ p.2 * p.1 ≤ i := Iff.rfl

/-- The maximal locus
$M_i = \{(a, b) \in L \times L \mid a = \sigma_i(b) \wedge b = \sigma_i(a)\}$ of `twistPairSet i`
in the coordinatewise product order on $L \times L$. -/
@[expose]
def twistMaximalLocus (i : L) : Set (L × L) :=
  {p : L × L | p.1 = twistPolar i p.2 ∧ p.2 = twistPolar i p.1}

lemma twistMaximalLocus_def (i : L) :
    twistMaximalLocus i = {p : L × L | p.1 = twistPolar i p.2 ∧ p.2 = twistPolar i p.1} := rfl

@[simp, grind =]
lemma mem_twistMaximalLocus_iff {i : L} {p : L × L} :
    p ∈ twistMaximalLocus i ↔ p.1 = twistPolar i p.2 ∧ p.2 = twistPolar i p.1 := Iff.rfl

/-- First polar description:
$\mathrm{Tw}(L, i) = \{(a, b) \in L \times L \mid a \le \sigma_i(b)\}$. -/
theorem twistPairSet_eq_le_twistPolar_snd (i : L) :
    twistPairSet i = {p : L × L | p.1 ≤ twistPolar i p.2} :=
  Set.ext fun _ ↦ le_twistPolar_iff_mul_sup_mul_le.symm

/-- Second polar description:
$\mathrm{Tw}(L, i) = \{(a, b) \in L \times L \mid b \le \sigma_i(a)\}$. -/
theorem twistPairSet_eq_le_twistPolar_fst (i : L) :
    twistPairSet i = {p : L × L | p.2 ≤ twistPolar i p.1} :=
  Set.ext fun _ ↦ le_twistPolar_iff_mul_sup_mul_le.symm.trans le_twistPolar_iff

/-- `twistPairSet i` is a lower set (downset) in the coordinatewise product poset $L \times L$. -/
theorem isLowerSet_twistPairSet (i : L) : IsLowerSet (twistPairSet i) :=
  fun _ _ hqp hp ↦ (sup_le (mul_le_mul hqp.1 hqp.2 |>.trans le_sup_left)
    (mul_le_mul hqp.2 hqp.1 |>.trans le_sup_right)).trans hp

/-- Every pair in `twistMaximalLocus i` belongs to `twistPairSet i`. -/
theorem twistMaximalLocus_subset_twistPairSet (i : L) : twistMaximalLocus i ⊆ twistPairSet i :=
  fun _ hp ↦ le_twistPolar_iff_mul_sup_mul_le.mp hp.1.le

/-- Every pair in `twistMaximalLocus i` is maximal in `twistPairSet i` under the coordinatewise
product order on $L \times L$. -/
theorem maximal_of_mem_twistMaximalLocus {i : L} {p : L × L} (hp : p ∈ twistMaximalLocus i) :
    Maximal (· ∈ twistPairSet i) p := by
  refine ⟨twistMaximalLocus_subset_twistPairSet i hp, fun q hq hpq ↦ ⟨?_, ?_⟩⟩
  · calc q.1 ≤ twistPolar i q.2 := le_twistPolar_iff_mul_sup_mul_le.mpr hq
      _ ≤ twistPolar i p.2 := twistPolar_antitone i hpq.2
      _ = p.1 := hp.1.symm
  · calc q.2 ≤ twistPolar i q.1 := le_twistPolar_iff.mp (le_twistPolar_iff_mul_sup_mul_le.mpr hq)
      _ ≤ twistPolar i p.1 := twistPolar_antitone i hpq.1
      _ = p.2 := hp.2.symm

/-- First canonical maximal-locus witness $(\sigma_i(\sigma_i(c)), \sigma_i(c)) \in M_i$. -/
theorem mem_twistMaximalLocus_polar_fst (i c : L) :
    (twistPolar i (twistPolar i c), twistPolar i c) ∈ twistMaximalLocus i :=
  ⟨rfl, (twistPolar_idem_three c).symm⟩

/-- Second canonical maximal-locus witness $(\sigma_i(d), \sigma_i(\sigma_i(d))) \in M_i$. -/
theorem mem_twistMaximalLocus_polar_snd (i d : L) :
    (twistPolar i d, twistPolar i (twistPolar i d)) ∈ twistMaximalLocus i :=
  ⟨(twistPolar_idem_three d).symm, rfl⟩

/-- Downward-closure generation theorem: `twistPairSet i` equals the coordinatewise downward
closure ${\downarrow_{L \times L}} M_i$ of `twistMaximalLocus i`. -/
theorem twistPairSet_eq_downClosure_twistMaximalLocus (i : L) :
    twistPairSet i = {p : L × L | ∃ m ∈ twistMaximalLocus i, p ≤ m} := by
  refine Set.ext fun p ↦ ⟨fun hp ↦ ?_, fun ⟨m, hm, hpm⟩ ↦
    isLowerSet_twistPairSet i hpm (twistMaximalLocus_subset_twistPairSet i hm)⟩
  exact ⟨(twistPolar i (twistPolar i p.1), twistPolar i p.1),
    mem_twistMaximalLocus_polar_fst i p.1, le_twistPolar_twistPolar p.1,
    le_twistPolar_iff.mp (le_twistPolar_iff_mul_sup_mul_le.mpr hp)⟩

/-- Exact characterization of coordinatewise maximal elements: $p \in L \times L$ is maximal in
`twistPairSet i` if and only if $p \in M_i$. -/
theorem maximal_twistPairSet_iff {i : L} {p : L × L} :
    Maximal (· ∈ twistPairSet i) p ↔ p ∈ twistMaximalLocus i := by
  refine ⟨fun hmax ↦ ?_, maximal_of_mem_twistMaximalLocus⟩
  have hp : p ∈ {q : L × L | ∃ m ∈ twistMaximalLocus i, q ≤ m} := by
    rw [← twistPairSet_eq_downClosure_twistMaximalLocus]; exact hmax.prop
  obtain ⟨m, hm, hpm⟩ := hp
  rwa [le_antisymm hpm (hmax.le_of_ge (twistMaximalLocus_subset_twistPairSet i hm) hpm)]

/-- Simplified description of `twistMaximalLocus i` when $i$ is cyclic:
$M_i = \{(a, b) \in L \times L \mid a = b \backslash i \wedge b = a \backslash i\}$. -/
theorem IsCyclicElement.twistMaximalLocus_eq {i : L} (hi : IsCyclicElement i) :
    twistMaximalLocus i = {p : L × L | p.1 = ldiv p.2 i ∧ p.2 = ldiv p.1 i} := by
  ext p
  rw [mem_twistMaximalLocus_iff, hi.twistPolar_eq_ldiv, hi.twistPolar_eq_ldiv]
  rfl

/-- First cyclic maximal witness $((c \backslash i) \backslash i,\, c \backslash i) \in M_i$. -/
theorem IsCyclicElement.mem_twistMaximalLocus_ldiv_fst {i : L} (hi : IsCyclicElement i) (c : L) :
    (ldiv (ldiv c i) i, ldiv c i) ∈ twistMaximalLocus i := by
  simpa only [hi.twistPolar_eq_ldiv] using mem_twistMaximalLocus_polar_fst i c

/-- Second cyclic maximal witness $(d \backslash i,\, (d \backslash i) \backslash i) \in M_i$. -/
theorem IsCyclicElement.mem_twistMaximalLocus_ldiv_snd {i : L} (hi : IsCyclicElement i) (d : L) :
    (ldiv d i, ldiv (ldiv d i) i) ∈ twistMaximalLocus i := by
  simpa only [hi.twistPolar_eq_ldiv] using mem_twistMaximalLocus_polar_snd i d

/-- Explicit cyclic domination: for cyclic $i$ and any $(c, d) \in \mathrm{Tw}(L, i)$, both
$((c \backslash i) \backslash i,\, c \backslash i)$ and
$(d \backslash i,\, (d \backslash i) \backslash i)$ lie in $M_i$ above $(c, d)$. -/
theorem IsCyclicElement.le_ldiv_witnesses_of_mem_twistPairSet {i : L} (hi : IsCyclicElement i)
    {c d : L} (hcd : (c, d) ∈ twistPairSet i) :
    (c, d) ≤ (ldiv (ldiv c i) i, ldiv c i) ∧
      (ldiv (ldiv c i) i, ldiv c i) ∈ twistMaximalLocus i ∧
      (c, d) ≤ (ldiv d i, ldiv (ldiv d i) i) ∧
      (ldiv d i, ldiv (ldiv d i) i) ∈ twistMaximalLocus i :=
  ⟨⟨hi.le_ldiv_ldiv c, le_ldiv_iff.mpr (le_sup_left.trans hcd)⟩,
    hi.mem_twistMaximalLocus_ldiv_fst c,
    ⟨le_ldiv_iff.mpr (le_sup_right.trans hcd), hi.le_ldiv_ldiv d⟩,
    hi.mem_twistMaximalLocus_ldiv_snd d⟩

end ResiduatedLattice

namespace CommResiduatedLattice

/-- Over a `CommResiduatedLattice`, $(a, b) \in M_i \iff a = b \Rightarrow i \wedge b = a
\Rightarrow i$. -/
@[grind =]
theorem mem_twistMaximalLocus_iff {A : Type*}
    [CommResiduatedLattice A] {i : A} {p : A × A} :
    p ∈ ResiduatedLattice.twistMaximalLocus i ↔ p.1 = p.2 ⇨ i ∧ p.2 = p.1 ⇨ i := by
  rw [ResiduatedLattice.mem_twistMaximalLocus_iff,
    (CommResiduatedLattice.isCyclicElement i).twistPolar_eq_ldiv,
    (CommResiduatedLattice.isCyclicElement i).twistPolar_eq_ldiv, ldiv_eq_himp, ldiv_eq_himp]

end CommResiduatedLattice

end TwistDownsetAndMaximalLocus

section FiniteBenchmarks

section BoolAndGodelBenchmarks

attribute [local instance] GeneralizedHeytingAlgebra.toCommResiduatedLattice

/-- Over `Bool` ($x \cdot y = x \sqcap y$), `Twist Bool true` is the $4$-element Belnap–Dunn
diamond. -/
theorem Order.Twist.card_bool_true : Fintype.card (Twist Bool true) = 4 := by decide

/-- `Twist Bool true` is an odd involutive residuated lattice with fixed point `(true, true)`. -/
theorem Order.Twist.isOdd_bool_true : InvolutiveResiduatedLattice.IsOdd (Twist Bool true) :=
  Twist.isOdd_one

/-- `Twist Bool true` (the Belnap–Dunn diamond) is not Kleene regular. -/
theorem Order.Twist.not_isKleeneRegular_bool_true :
    ¬ InvolutionLattice.IsKleeneRegular (Twist Bool true) := by
  rw [InvolutionLattice.isKleeneRegular_iff]; intro h
  exact absurd (h ⟨true, true, by decide⟩ ⟨false, false, by decide⟩).1 (by decide)

/-- The maximal locus $M_1$ of `Twist Bool true` in `Bool × Bool` is `{(true, true)}`. -/
theorem ResiduatedLattice.twistMaximalLocus_bool_true :
    ResiduatedLattice.twistMaximalLocus (true : Bool) = {(true, true)} := by
  ext ⟨a, b⟩; rw [CommResiduatedLattice.mem_twistMaximalLocus_iff, Set.mem_singleton_iff]
  revert a b; decide

/-- Over `Bool`, `Twist Bool false` is the $3$-element Kleene–Nelson chain omitting
`(true, true)`. -/
theorem Order.Twist.card_bool_false : Fintype.card (Twist Bool false) = 3 := by decide

/-- `Twist Bool false` is not odd, since ${\sim}(1, 0) = (0, 1) \ne (1, 0)$. -/
theorem Order.Twist.not_isOdd_bool_false :
    ¬ InvolutiveResiduatedLattice.IsOdd (Twist Bool false) := by
  rw [Twist.isOdd_iff]; decide

/-- `Twist Bool false` (the three-element Kleene–Nelson chain) satisfies Kleene regularity. -/
theorem Order.Twist.isKleeneRegular_bool_false :
    InvolutionLattice.IsKleeneRegular (Twist Bool false) := by
  rw [InvolutionLattice.isKleeneRegular_iff]; rintro ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩; rw [Twist.le_iff]
  simp only [Twist.fst_inf, Twist.snd_inf, Twist.fst_sup, Twist.snd_sup,
    InvolutiveResiduatedLattice.involutionLattice_inv_eq, Twist.fst_inv, Twist.snd_inv]
  revert a₁ b₁ h₁ a₂ b₂ h₂; decide

/-- The maximal locus $M_0$ of `Twist Bool false` in `Bool × Bool` is
`{(true, false), (false, true)}`. -/
theorem ResiduatedLattice.twistMaximalLocus_bool_false :
    ResiduatedLattice.twistMaximalLocus (false : Bool) = {(true, false), (false, true)} := by
  ext ⟨a, b⟩; simp only [CommResiduatedLattice.mem_twistMaximalLocus_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert a b; decide

/-- Over the Gödel–Heyting $3$-chain $\mathbf{G}_3 = \mathrm{Fin}\,3$, `Twist (Fin 3) 0` has $5$
elements. -/
theorem Order.Twist.card_fin3_zero : Fintype.card (Twist (Fin 3) 0) = 5 := by decide

/-- On the Gödel–Heyting $3$-chain `Fin 3`, the maximal locus at `0` is `{(2, 0), (0, 2)}`. -/
theorem ResiduatedLattice.twistMaximalLocus_fin3_zero :
    ResiduatedLattice.twistMaximalLocus (0 : Fin 3) = {(2, 0), (0, 2)} := by
  ext ⟨a, b⟩; simp only [CommResiduatedLattice.mem_twistMaximalLocus_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert a b; decide

end BoolAndGodelBenchmarks

section LukasiewiczThreeBenchmark

namespace Order

/-- The three-element Łukasiewicz–Wajsberg chain $\mathbf{L}_3 = \{0 < 1 < 2\}$ with Łukasiewicz
t-norm $x \cdot y = \max(0, x + y - 2)$, unit $2$, and $x \Rightarrow y = \min(2, 2 - x + y)$. -/
@[ext]
structure LukasiewiczThree where
  /-- Underlying element of `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace LukasiewiczThree

/-- Bijection between `LukasiewiczThree` and `Fin 3`. -/
@[expose]
def equivFin3 : LukasiewiczThree ≃ Fin 3 :=
  ⟨LukasiewiczThree.val, LukasiewiczThree.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

lemma equivFin3_def : (equivFin3 : LukasiewiczThree ≃ Fin 3) =
    ⟨LukasiewiczThree.val, LukasiewiczThree.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
lemma equivFin3_apply (x : LukasiewiczThree) : equivFin3 x = x.val := rfl

@[simp, grind =]
lemma equivFin3_symm_apply (v : Fin 3) : equivFin3.symm v = ⟨v⟩ := rfl

/-- `Fintype` instance on `LukasiewiczThree`. -/
instance instFintype : Fintype LukasiewiczThree := Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- `CommResiduatedLattice` structure on `LukasiewiczThree` ($\mathbf{L}_3$). -/
instance instCommResiduatedLattice : CommResiduatedLattice LukasiewiczThree :=
  { equivFin3.lattice with
    mul x y := ⟨⟨(x.val.val + y.val.val) - 2, by omega⟩⟩
    mul_assoc x y z := by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩; revert x y z; decide
    one := ⟨2⟩
    one_mul x := by rcases x with ⟨x⟩; revert x; decide
    mul_one x := by rcases x with ⟨x⟩; revert x; decide
    mul_comm x y := by rcases x with ⟨x⟩; rcases y with ⟨y⟩; revert x y; decide
    himp x y := ⟨⟨min 2 (2 - x.val.val + y.val.val), by omega⟩⟩
    mul_le_iff_le_himp {x y z} := by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩; revert x y z; decide }

/-- Decidable order relation on `LukasiewiczThree`. -/
instance instDecidableLE : DecidableRel (· ≤ · : LukasiewiczThree → LukasiewiczThree → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x.val ≤ y.val))

end LukasiewiczThree

/-- Over the Łukasiewicz $3$-chain $\mathbf{L}_3$, `Twist LukasiewiczThree ⟨0⟩` has $6$ elements. -/
theorem Twist.card_lukasiewiczThree_zero :
    Fintype.card (Twist LukasiewiczThree ⟨0⟩) = 6 := by decide

end Order

/-- On $\mathbf{L}_3$, the maximal locus $M_0$ is `{(⟨2⟩, ⟨0⟩), (⟨1⟩, ⟨1⟩), (⟨0⟩, ⟨2⟩)}`. -/
theorem ResiduatedLattice.twistMaximalLocus_lukasiewiczThree_zero :
    ResiduatedLattice.twistMaximalLocus (⟨0⟩ : LukasiewiczThree) =
      {(⟨2⟩, ⟨0⟩), (⟨1⟩, ⟨1⟩), (⟨0⟩, ⟨2⟩)} := by
  ext ⟨⟨a⟩, ⟨b⟩⟩; simp only [CommResiduatedLattice.mem_twistMaximalLocus_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert a b; decide

end LukasiewiczThreeBenchmark

end FiniteBenchmarks
