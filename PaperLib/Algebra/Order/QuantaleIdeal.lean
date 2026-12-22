/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.FilterIdeal
public import PaperLib.Order.MultiplicativeLattice.Basic
public import PaperLib.RingTheory.Ideal.Colon

import PaperLib.Order.Domain.Algebraic

/-!
# Integral Commutative Quantales, Ideals, Multiplicative Spectrum, and Homomorphisms

This module develops ideal theory in integral commutative quantales (`[CommMonoid Q]`,
`[CompleteLattice Q]`, `[IsQuantale Q]`, `[MultiplicativeLattice.IsIntegral Q]`), including
compactness and suprema of `Order.Ideal P`, ideal product `qmul` and order ideal generation
`qspan`, multiplicative spectrum classes (`IsMulPrime`, `IsMulPrimary`, `IsMulRadical`,
`IsStronglyIrred`, `IsIrred`, `IsMinimalIdeal`, `IsMinimalPrime`), zero divisors and regular
ideals, the Jacobson radical and local quantales, finite generation and the ascending chain
condition (`WellFoundedGT (Order.Ideal Q)`), ideal pullback along
`MultiplicativeLattice.MulLatticeHom`, bundled `PaperLib.Quantale.IntegralHom`, and concrete
nontrivial witnesses. Following Mathlib's `Ideal.IsRadical`, `IsMulRadical` (along with
`IsStronglyIrred` and `IsIrred`) does not require properness, ensuring `⊤` is radical and radical
ideals are closed under arbitrary intersections; `IsMulPrime` and `IsMulPrimary` require properness.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Order.Frame.toCommMonoidOfInf`: non-instance commutative monoid on a frame with `⊓`
  and `⊤`.
* `PaperLib.Order.Ideal.ofSupClosed`: order ideal constructed from a nonempty lower join-closed set.
* `PaperLib.Quantale.qmul`, `PaperLib.Quantale.qspan`: ideal multiplication on join-semilattices
  with multiplication and bottom, and order ideal generation on join-semilattices with bottom.
* `PaperLib.Quantale.IsMulPrime`, `PaperLib.Quantale.IsMulPrimary`,
  `PaperLib.Quantale.IsMulRadical`, `PaperLib.Quantale.IsStronglyIrred`,
  `PaperLib.Quantale.IsIrred`, `PaperLib.Quantale.IsMinimalIdeal`,
  `PaperLib.Quantale.IsMinimalPrime`, `PaperLib.Quantale.IsZeroDivisor`,
  `PaperLib.Quantale.IsRegularElem`, `PaperLib.Quantale.IsRegularIdeal`: multiplicative ideal
  and regularity predicates.
* `PaperLib.Quantale.jacobsonRadical`, `PaperLib.Quantale.IsLocalQuantale`,
  `PaperLib.Quantale.IsFinitelyGenerated`: Jacobson radical, local quantales, and finitely
  generated order ideals.
* `PaperLib.MultiplicativeLattice.MulLatticeHom.preimageIdeal`,
  `PaperLib.MultiplicativeLattice.MulLatticeHom.kerSet`, `PaperLib.Quantale.IntegralHom`,
  `PaperLib.Quantale.IntegralHom.id`, `PaperLib.Quantale.IntegralHom.comp`,
  `PaperLib.Quantale.IntegralHom.ker`, `PaperLib.Quantale.IntegralHom.comap`: pullbacks, kernels,
  and bundled integral quantale homomorphisms.
* `PaperLib.Quantale.ChainThreeNil`: three-element nilpotent chain integral commutative quantale.

## Main results

* `PaperLib.Order.Ideal.mem_sSup_iff`, `PaperLib.Order.Ideal.instIsCompactlyGenerated`,
  `PaperLib.Order.Ideal.instNontrivial`: join-semilattice characterization of ideal suprema,
  algebraic completeness of `Order.Ideal P`, and nontriviality.
* `PaperLib.Ideal.instIsIntegral`, `PaperLib.Order.Frame.toIsQuantaleOfInf`,
  `PaperLib.Order.Frame.toIsIntegralOfInf`, `PaperLib.MultiplicativeLattice.OfFrame.instNontrivial`:
  scoped integral quantale structures for ring ideals over arbitrary semirings and frames.
* `PaperLib.Quantale.qmul_le_iff`, `PaperLib.Quantale.qmul_comm`, `PaperLib.Quantale.qmul_assoc`,
  `PaperLib.Quantale.qspan_le_iff`, `PaperLib.Quantale.qspan_eq_iSup_principal`: monoid, order, and
  unit laws for `qmul` and `qspan`.
* `PaperLib.Quantale.isMulRadical_top`, `PaperLib.Quantale.isMulRadical_sInf`,
  `PaperLib.Quantale.IsMulPrime.isMulRadical`, `PaperLib.Quantale.IsMulPrime.isMulPrimary`,
  `PaperLib.Quantale.IsMulPrime.isStronglyIrred`, `PaperLib.Quantale.IsStronglyIrred.isIrred`,
  `PaperLib.Order.Ideal.IsMaximal.isMulPrime`,
  `PaperLib.Quantale.IsLocalQuantale.isRegularElem_eq_top_of_forall_not_isRegularElem`,
  `PaperLib.Quantale.isFinitelyGenerated_iff_isPrincipal`,
  `PaperLib.Quantale.wellFoundedGT_ideal_iff_forall_isFinitelyGenerated`: ideal hierarchy, radical
  intersection closure, local regularity criterion, and Noetherian ascending chain condition
  equivalence.
* `PaperLib.Quantale.IntegralHom.comap_isProper`, `PaperLib.Quantale.IntegralHom.comap_isMulPrime`,
  `PaperLib.Quantale.IntegralHom.comap_isMulPrimary`,
  `PaperLib.Quantale.IntegralHom.comap_isMulRadical`: spectrum pullback preservation along integral
  homomorphisms.
* `PaperLib.Quantale.isIntegral_ideal_int`, `PaperLib.Quantale.ideal_span_two_mul_three_int`,
  `PaperLib.Quantale.isMulPrimary_bot_chainThreeNil`,
  `PaperLib.Quantale.not_isMulPrime_bot_chainThreeNil`,
  `PaperLib.Quantale.isMinimalPrime_bot_ofFrame_bool`,
  `PaperLib.Quantale.isMinimalPrime_bot_ideal_int`,
  `PaperLib.Quantale.isMinimalPrime_principal_mid_chainThreeNil`,
  `PaperLib.Quantale.not_isMinimalPrime_bot_chainThreeNil`,
  `PaperLib.Quantale.isMulRadical_top_ofFrame_bool`,
  `PaperLib.Quantale.not_isStronglyIrred_bot_boolProd`,
  `PaperLib.Quantale.not_isStronglyIrred_bot_ofFrame_boolProd`: nontrivial separating witnesses.

## References

* R. P. Dilworth, *Abstract commutative ideal theory*, Pacific J. Math. **12** (1962),
  481--498, `doi:10.2140/pjm.1962.12.481`.
* F. Borceux and G. van den Bossche, *Quantales and their sheaves*, Order **3** (1986),
  61--87, `doi:10.1007/bf00403411`.
* C. J. Mulvey and J. W. Pelletier, *On the quantisation of points*, J. Pure Appl. Algebra
  **159** (2001), 231--295, `doi:10.1016/s0022-4049(00)00059-1`.
* J. Picado and A. Pultr, *Frames and Locales*, Birkhäuser, Basel, 2011,
  `doi:10.1007/978-3-0348-0154-6`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, Cambridge University
  Press, 2002, `doi:10.1017/cbo9780511809088`.
* G. Birkhoff, *Lattice Theory*, Amer. Math. Soc. Colloq. Publ. **25**, 1940.
* Amartya Goswami, *On ideals in quantales, II*, arXiv:2308.06395 (2023) (source licensed under
  CC BY 4.0).

## Tags

quantale, integral quantale, multiplicative lattice, order ideal, primary ideal, local quantale
-/

public section

namespace PaperLib

/-! ### Order ideal suprema, compact generation, and nontriviality -/

namespace Order.Ideal

section SemilatticeSupOrderBot
variable {P : Type*} [SemilatticeSup P] [OrderBot P]

/-- The ideal generated by the union of a family `𝒮` of ideals in a join-semilattice with bottom,
consisting of elements bounded above by a finite join of elements from ideals in `𝒮`. -/
private def idealSpanUnion (𝒮 : Set (_root_.Order.Ideal P)) : _root_.Order.Ideal P where
  carrier := {x : P | ∃ s : Finset P, (∀ a ∈ s, ∃ I ∈ 𝒮, a ∈ I) ∧ x ≤ s.sup id}
  lower' := fun _ _ hyx ⟨s, hs, hxs⟩ ↦ ⟨s, hs, hyx.trans hxs⟩
  nonempty' := ⟨⊥, ∅, by simp, by simp⟩
  directed' := by
    classical
    rintro x ⟨s₁, hs₁, hx⟩ y ⟨s₂, hs₂, hy⟩
    refine ⟨x ⊔ y, ⟨s₁ ∪ s₂, ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · intro a ha
      exact (Finset.mem_union.mp ha).elim (hs₁ a) (hs₂ a)
    · rw [Finset.sup_union]
      exact sup_le_sup hx hy

private lemma sSup_eq_idealSpanUnion (𝒮 : Set (_root_.Order.Ideal P)) :
    sSup 𝒮 = idealSpanUnion 𝒮 := by
  refine le_antisymm (sSup_le fun I hI x hx ↦ ⟨{x}, ?_, by simp⟩) ?_
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨I, hI, hx⟩
  · rintro x ⟨s, hs, hxs⟩
    have hmem : s.sup id ∈ sSup 𝒮 := by
      rw [_root_.Order.Ideal.finsetSup_mem_iff]
      intro a ha
      obtain ⟨I, hI, haI⟩ := hs a ha
      exact le_sSup hI haI
    exact (sSup 𝒮).lower hxs hmem

/-- An element `x` belongs to the supremum `sSup 𝒮` of a set of ideals in a join-semilattice with
bottom if and only if `x` is bounded above by the join of a finite subset of `⋃₀ 𝒮`. -/
theorem mem_sSup_iff {𝒮 : Set (_root_.Order.Ideal P)} {x : P} :
    x ∈ sSup 𝒮 ↔ ∃ s : Finset P, (∀ a ∈ s, ∃ I ∈ 𝒮, a ∈ I) ∧ x ≤ s.sup id := by
  rw [sSup_eq_idealSpanUnion]
  rfl

/-- For any join-semilattice `P`, `Order.Ideal P` is compactly generated (algebraic),
as every ideal is the supremum of the principal ideals generated by its elements. -/
scoped instance instIsCompactlyGenerated : IsCompactlyGenerated (_root_.Order.Ideal P) where
  exists_isLUB I :=
    ⟨{_root_.Order.Ideal.principal p | p ∈ I},
      by rintro _ ⟨p, _, rfl⟩
         exact _root_.Order.Ideal.isCompactElement_principal_of_preorder p,
      ⟨by rintro _ ⟨p, hp, rfl⟩; exact _root_.Order.Ideal.principal_le_iff.mpr hp,
        fun J hJ x hx ↦ hJ ⟨x, hx, rfl⟩ _root_.Order.Ideal.mem_principal_self⟩⟩

end SemilatticeSupOrderBot

/-- For any nontrivial partial order `Q`, the ideal poset `Order.Ideal Q` is nontrivial because
distinct elements generate distinct principal ideals. -/
scoped instance instNontrivial {Q : Type*} [PartialOrder Q] [Nontrivial Q] :
    Nontrivial (_root_.Order.Ideal Q) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Q
  refine ⟨⟨_root_.Order.Ideal.principal a, _root_.Order.Ideal.principal b,
    fun h ↦ hab (le_antisymm ?_ ?_)⟩⟩
  · exact _root_.Order.Ideal.mem_principal.mp (h ▸ _root_.Order.Ideal.mem_principal_self)
  · exact _root_.Order.Ideal.mem_principal.mp (h.symm ▸ _root_.Order.Ideal.mem_principal_self)

end Order.Ideal

/-! ### Integral quantales, ring ideal quantales, and frame meet-quantales -/

namespace Ideal
/-- Over any semiring `R`, `Ideal R` forms an integral quantale (commutative when `R` is
commutative). -/
scoped instance instIsIntegral {R : Type*} [Semiring R] :
    MultiplicativeLattice.IsIntegral (_root_.Ideal R) where
  one_eq_top := _root_.Ideal.one_eq_top
end Ideal

namespace Order.Frame
/-- Non-instance commutative monoid on a frame `L` with multiplication `⊓` and unit `⊤`. -/
@[expose, instance_reducible]
def toCommMonoidOfInf (L : Type*) [_root_.Order.Frame L] : CommMonoid L where
  mul := (· ⊓ ·); mul_assoc := inf_assoc; one := ⊤
  one_mul := top_inf_eq; mul_one := inf_top_eq; mul_comm := inf_comm

section
attribute [local instance] toCommMonoidOfInf
/-- Non-instance quantale structure on a frame `L` under `toCommMonoidOfInf`. -/
theorem toIsQuantaleOfInf (L : Type*) [_root_.Order.Frame L] : IsQuantale L where
  mul_sSup_distrib _ _ := inf_sSup_eq
  sSup_mul_distrib _ _ := sSup_inf_eq

/-- Non-instance integral structure on a frame `L` under `toCommMonoidOfInf`. -/
theorem toIsIntegralOfInf (L : Type*) [_root_.Order.Frame L] :
    MultiplicativeLattice.IsIntegral L where
  one_eq_top := rfl
end
end Order.Frame

namespace MultiplicativeLattice.OfFrame
/-- Nontriviality transfers from `L` to `MultiplicativeLattice.OfFrame L`. -/
scoped instance instNontrivial {L : Type*} [Nontrivial L] :
    Nontrivial (_root_.MultiplicativeLattice.OfFrame L) :=
  Equiv.nontrivial _root_.MultiplicativeLattice.OfFrame.equiv
end MultiplicativeLattice.OfFrame

/-! ### Ideals, ideal product, and ideal generation in integral quantales -/

namespace Order.Ideal
/-- Construct an `Order.Ideal` in a join-semilattice from a nonempty, lower, join-closed set. -/
@[expose]
def ofSupClosed {P : Type*} [SemilatticeSup P] (s : Set P) (hne : s.Nonempty)
    (hlow : IsLowerSet s) (hsup : ∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s) : _root_.Order.Ideal P where
  toLowerSet := ⟨s, hlow⟩
  nonempty' := hne
  directed' x hx y hy := ⟨x ⊔ y, hsup x hx y hy, le_sup_left, le_sup_right⟩

/-- Definitional expansion of `PaperLib.Order.Ideal.ofSupClosed`. -/
theorem ofSupClosed_def {P : Type*} [SemilatticeSup P] (s : Set P) (hne : s.Nonempty)
    (hlow : IsLowerSet s) (hsup : ∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s) :
    ofSupClosed s hne hlow hsup = ⟨⟨s, hlow⟩, hne,
      fun x hx y hy ↦ ⟨x ⊔ y, hsup x hx y hy, le_sup_left, le_sup_right⟩⟩ := rfl

/-- Membership characterization for `PaperLib.Order.Ideal.ofSupClosed`. -/
@[simp, grind =] theorem mem_ofSupClosed {P : Type*} [SemilatticeSup P] {s : Set P}
    (hne : s.Nonempty) (hlow : IsLowerSet s) (hsup : ∀ x ∈ s, ∀ y ∈ s, x ⊔ y ∈ s) {x : P} :
    x ∈ ofSupClosed s hne hlow hsup ↔ x ∈ s := Iff.rfl
end Order.Ideal

namespace Quantale
section FinsetDistrib
variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

private lemma finsetSup_mul {ι : Type*} (s : Finset ι) (f : ι → Q) (b : Q) :
    s.sup f * b = s.sup (fun i ↦ f i * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, _root_.Quantale.sup_mul_distrib, ih]

private lemma mul_finsetSup {ι : Type*} (a : Q) (s : Finset ι) (f : ι → Q) :
    a * s.sup f = s.sup (fun i ↦ a * f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, _root_.Quantale.mul_sup_distrib, ih]
end FinsetDistrib

section QMulBasic
variable {Q : Type*} [Mul Q] [SemilatticeSup Q] [OrderBot Q]

/-- Product `qmul I J` of two order ideals `I` and `J` in a join-semilattice with bottom and
multiplication. -/
@[expose]
def qmul (I J : _root_.Order.Ideal Q) : _root_.Order.Ideal Q :=
  Order.Ideal.ofSupClosed
    {l : Q | ∃ s : Finset (Q × Q), (∀ p ∈ s, p.1 ∈ I ∧ p.2 ∈ J) ∧ l ≤ s.sup (fun p ↦ p.1 * p.2)}
    ⟨⊥, ∅, by simp⟩ (fun _ _ hxy ⟨s, hs, hle⟩ ↦ ⟨s, hs, hxy.trans hle⟩)
    (fun _ ⟨s₁, hs₁, h₁⟩ _ ⟨s₂, hs₂, h₂⟩ ↦ by
      classical
      refine ⟨s₁ ∪ s₂, fun p hp ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hp with hp | hp <;> [exact hs₁ p hp; exact hs₂ p hp]
      · rw [Finset.sup_union]; exact sup_le_sup h₁ h₂)

/-- Definitional carrier equation for `PaperLib.Quantale.qmul`. -/
theorem qmul_def (I J : _root_.Order.Ideal Q) : (qmul I J : Set Q) = {l : Q |
    ∃ s : Finset (Q × Q), (∀ p ∈ s, p.1 ∈ I ∧ p.2 ∈ J) ∧ l ≤ s.sup (fun p ↦ p.1 * p.2)} := rfl

/-- Membership characterization for `PaperLib.Quantale.qmul`. -/
@[grind =] theorem mem_qmul_iff {I J : _root_.Order.Ideal Q} {l : Q} : l ∈ qmul I J ↔
    ∃ s : Finset (Q × Q), (∀ p ∈ s, p.1 ∈ I ∧ p.2 ∈ J) ∧ l ≤ s.sup (fun p ↦ p.1 * p.2) := Iff.rfl

/-- Elements `x ∈ I` and `y ∈ J` multiply into `qmul I J`. -/
theorem mul_mem_qmul {I J : _root_.Order.Ideal Q} {x y : Q} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ qmul I J :=
  mem_qmul_iff.mpr ⟨{(x, y)}, fun p hp ↦ by
    rcases Finset.mem_singleton.mp hp with rfl; exact ⟨hx, hy⟩, by simp⟩

/-- Universal property of `qmul I J ≤ K`. -/
theorem qmul_le_iff {I J K : _root_.Order.Ideal Q} :
    qmul I J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K := by
  refine ⟨fun h x hx y hy ↦ h (mul_mem_qmul hx hy), fun h l hl ↦ ?_⟩
  obtain ⟨s, hs, hle⟩ := mem_qmul_iff.mp hl
  exact K.lower hle ((_root_.Order.Ideal.finsetSup_mem_iff K).mpr fun p hp ↦
    h p.1 (hs p hp).1 p.2 (hs p hp).2)

/-- Monotonicity of `PaperLib.Quantale.qmul`. -/
theorem qmul_mono {I₁ I₂ J₁ J₂ : _root_.Order.Ideal Q} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    qmul I₁ J₁ ≤ qmul I₂ J₂ := qmul_le_iff.mpr fun _ hx _ hy ↦ mul_mem_qmul (hI hx) (hJ hy)

end QMulBasic

section QMulComm
variable {Q : Type*} [CommMagma Q] [SemilatticeSup Q] [OrderBot Q]

/-- `PaperLib.Quantale.qmul` is commutative. -/
theorem qmul_comm (I J : _root_.Order.Ideal Q) : qmul I J = qmul J I := by
  refine le_antisymm ?_ ?_ <;> exact qmul_le_iff.mpr fun x hx y hy ↦ by
    rw [mul_comm]; exact mul_mem_qmul hy hx

end QMulComm

section QMulQuantale
variable {Q : Type*} [Semigroup Q] [CompleteLattice Q] [IsQuantale Q]

/-- `PaperLib.Quantale.qmul` is associative in a quantale. -/
theorem qmul_assoc (I J K : _root_.Order.Ideal Q) : qmul (qmul I J) K = qmul I (qmul J K) := by
  refine le_antisymm ?_ ?_
  · refine qmul_le_iff.mpr fun a ha k hk ↦ ?_
    obtain ⟨s, hs, hle⟩ := mem_qmul_iff.mp ha
    have hmul : a * k ≤ s.sup (fun p ↦ p.1 * (p.2 * k)) := by
      calc a * k ≤ s.sup (fun p ↦ p.1 * p.2) * k := mul_le_mul_left hle k
        _ = s.sup (fun p ↦ (p.1 * p.2) * k) := finsetSup_mul s _ k
        _ = s.sup (fun p ↦ p.1 * (p.2 * k)) := by simp_rw [mul_assoc]
    exact (qmul I (qmul J K)).lower hmul ((_root_.Order.Ideal.finsetSup_mem_iff _).mpr fun p hp ↦
      mul_mem_qmul (hs p hp).1 (mul_mem_qmul (hs p hp).2 hk))
  · refine qmul_le_iff.mpr fun i hi b hb ↦ ?_
    obtain ⟨s, hs, hle⟩ := mem_qmul_iff.mp hb
    have hmul : i * b ≤ s.sup (fun p ↦ (i * p.1) * p.2) := by
      calc i * b ≤ i * s.sup (fun p ↦ p.1 * p.2) := mul_le_mul_right hle i
        _ = s.sup (fun p ↦ i * (p.1 * p.2)) := mul_finsetSup i s _
        _ = s.sup (fun p ↦ (i * p.1) * p.2) := by simp_rw [mul_assoc]
    exact (qmul (qmul I J) K).lower hmul ((_root_.Order.Ideal.finsetSup_mem_iff _).mpr fun p hp ↦
      mul_mem_qmul (mul_mem_qmul hi (hs p hp).1) (hs p hp).2)

/-- Left annihilator law `qmul ⊥ J = ⊥`. -/
@[simp, grind =] theorem bot_qmul (J : _root_.Order.Ideal Q) : qmul ⊥ J = ⊥ :=
  le_antisymm (qmul_le_iff.mpr fun x hx _ _ ↦ by
    rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal, le_bot_iff] at hx
    rw [hx, _root_.Quantale.bot_mul]
    exact _root_.Order.Ideal.bot_mem _) bot_le

/-- Right annihilator law `qmul I ⊥ = ⊥`. -/
@[simp, grind =] theorem qmul_bot (I : _root_.Order.Ideal Q) : qmul I ⊥ = ⊥ :=
  le_antisymm (qmul_le_iff.mpr fun _ _ y hy ↦ by
    rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal, le_bot_iff] at hy
    rw [hy, _root_.Quantale.mul_bot]
    exact _root_.Order.Ideal.bot_mem _) bot_le

end QMulQuantale

section QMulIntegral

private lemma mul_le_left_of_integral {Q : Type*} [MulOneClass Q] [LE Q] [OrderTop Q]
    [MulLeftMono Q] [MultiplicativeLattice.IsIntegral Q] (x y : Q) : x * y ≤ x :=
  (mul_le_mul_right (le_top : y ≤ ⊤) x).trans_eq
    (by rw [← MultiplicativeLattice.one_eq_top, mul_one])

private lemma mul_le_right_of_integral {Q : Type*} [MulOneClass Q] [LE Q] [OrderTop Q]
    [MulRightMono Q] [MultiplicativeLattice.IsIntegral Q] (x y : Q) : x * y ≤ y :=
  (mul_le_mul_left (le_top : x ≤ ⊤) y).trans_eq
    (by rw [← MultiplicativeLattice.one_eq_top, one_mul])

/-- Ideal product is contained in the left factor. -/
theorem qmul_le_left {Q : Type*} [MulOneClass Q] [SemilatticeSup Q] [BoundedOrder Q]
    [MulLeftMono Q] [MultiplicativeLattice.IsIntegral Q]
    (I J : _root_.Order.Ideal Q) : qmul I J ≤ I :=
  qmul_le_iff.mpr fun _ hx _ _ ↦ I.lower (mul_le_left_of_integral _ _) hx

/-- Ideal product is contained in the right factor. -/
theorem qmul_le_right {Q : Type*} [MulOneClass Q] [SemilatticeSup Q] [BoundedOrder Q]
    [MulRightMono Q] [MultiplicativeLattice.IsIntegral Q]
    (I J : _root_.Order.Ideal Q) : qmul I J ≤ J :=
  qmul_le_iff.mpr fun _ _ _ hy ↦ J.lower (mul_le_right_of_integral _ _) hy

/-- Ideal product is contained in the meet `I ⊓ J`. -/
theorem qmul_le_inf {Q : Type*} [MulOneClass Q] [SemilatticeSup Q] [BoundedOrder Q]
    [MulLeftMono Q] [MulRightMono Q] [MultiplicativeLattice.IsIntegral Q]
    (I J : _root_.Order.Ideal Q) : qmul I J ≤ I ⊓ J :=
  le_inf (qmul_le_left I J) (qmul_le_right I J)

/-- Right identity law `qmul I ⊤ = I`. -/
@[simp, grind =] theorem qmul_top {Q : Type*} [MulOneClass Q] [SemilatticeSup Q] [BoundedOrder Q]
    [MulLeftMono Q] [MultiplicativeLattice.IsIntegral Q]
    (I : _root_.Order.Ideal Q) : qmul I ⊤ = I :=
  le_antisymm (qmul_le_left I ⊤) fun x hx ↦
    (show x * (⊤ : Q) = x by rw [← MultiplicativeLattice.one_eq_top, mul_one]) ▸
      mul_mem_qmul hx (show (⊤ : Q) ∈ (⊤ : _root_.Order.Ideal Q) from Set.mem_univ _)

/-- Left identity law `qmul ⊤ I = I`. -/
@[simp, grind =] theorem top_qmul {Q : Type*} [MulOneClass Q] [SemilatticeSup Q] [BoundedOrder Q]
    [MulRightMono Q] [MultiplicativeLattice.IsIntegral Q]
    (I : _root_.Order.Ideal Q) : qmul ⊤ I = I :=
  le_antisymm (qmul_le_right ⊤ I) fun x hx ↦
    (show (⊤ : Q) * x = x by rw [← MultiplicativeLattice.one_eq_top, one_mul]) ▸
      mul_mem_qmul (show (⊤ : Q) ∈ (⊤ : _root_.Order.Ideal Q) from Set.mem_univ _) hx

end QMulIntegral

section QSpan
variable {Q : Type*} [SemilatticeSup Q] [OrderBot Q]

/-- Order ideal `qspan S` generated by a subset `S : Set Q` in a join-semilattice with bottom. -/
@[expose]
def qspan (S : Set Q) : _root_.Order.Ideal Q :=
  Order.Ideal.ofSupClosed
    {x : Q | ∃ s : Finset Q, (∀ a ∈ s, a ∈ S) ∧ x ≤ s.sup id}
    ⟨⊥, ∅, by simp⟩ (fun _ _ hxy ⟨s, hs, hle⟩ ↦ ⟨s, hs, hxy.trans hle⟩)
    (fun _ ⟨s₁, hs₁, h₁⟩ _ ⟨s₂, hs₂, h₂⟩ ↦ by
      classical
      refine ⟨s₁ ∪ s₂, fun a ha ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp ha with ha | ha <;> [exact hs₁ a ha; exact hs₂ a ha]
      · rw [Finset.sup_union]; exact sup_le_sup h₁ h₂)

/-- Definitional carrier equation for `PaperLib.Quantale.qspan`. -/
theorem qspan_def (S : Set Q) : (qspan S : Set Q) =
    {x : Q | ∃ s : Finset Q, (∀ a ∈ s, a ∈ S) ∧ x ≤ s.sup id} := rfl

/-- Membership characterization for `PaperLib.Quantale.qspan`. -/
@[grind =] theorem mem_qspan_iff {S : Set Q} {x : Q} : x ∈ qspan S ↔
    ∃ s : Finset Q, (∀ a ∈ s, a ∈ S) ∧ x ≤ s.sup id := Iff.rfl

/-- Every generator in `S` belongs to `qspan S`. -/
theorem subset_qspan {S : Set Q} : S ⊆ qspan S := fun s hs ↦
  mem_qspan_iff.mpr ⟨{s}, fun a ha ↦ by
    rcases Finset.mem_singleton.mp ha with rfl; exact hs, by simp⟩

/-- A single element of `S` belongs to `qspan S`. -/
theorem mem_qspan_self {S : Set Q} {s : Q} (hs : s ∈ S) : s ∈ qspan S := subset_qspan hs

/-- Universal property of `PaperLib.Quantale.qspan`: `qspan S ≤ I ↔ S ⊆ I`. -/
theorem qspan_le_iff {S : Set Q} {I : _root_.Order.Ideal Q} : qspan S ≤ I ↔ S ⊆ I := by
  refine ⟨fun h ↦ subset_qspan.trans h, fun h x hx ↦ ?_⟩
  obtain ⟨s, hs, hle⟩ := mem_qspan_iff.mp hx
  exact I.lower hle ((_root_.Order.Ideal.finsetSup_mem_iff I).mpr fun a ha ↦ h (hs a ha))

/-- `qspan S` equals `⨆ s ∈ S, Order.Ideal.principal s`. -/
theorem qspan_eq_iSup_principal (S : Set Q) :
    qspan S = ⨆ s ∈ S, _root_.Order.Ideal.principal s := by
  refine le_antisymm ?_ ?_
  · rw [qspan_le_iff]
    intro s hs
    exact _root_.Order.Ideal.principal_le_iff.mp
      (le_iSup₂ (f := fun s _ ↦ _root_.Order.Ideal.principal s) s hs)
  · refine iSup₂_le fun s hs ↦ _root_.Order.Ideal.principal_le_iff.mpr (mem_qspan_self hs)

/-- The ideal generated by a singleton `{a}` is the principal ideal `Order.Ideal.principal a`. -/
@[simp, grind =] theorem qspan_singleton_eq_principal (a : Q) :
    qspan {a} = _root_.Order.Ideal.principal a :=
  le_antisymm
    (qspan_le_iff.mpr (Set.singleton_subset_iff.mpr _root_.Order.Ideal.mem_principal_self))
    (_root_.Order.Ideal.principal_le_iff.mpr (mem_qspan_self rfl))

/-- The ideal generated by the empty set is `⊥`. -/
@[simp, grind =] theorem qspan_empty : qspan (∅ : Set Q) = ⊥ :=
  le_antisymm (qspan_le_iff.mpr (Set.empty_subset _)) bot_le

/-- Monotonicity of `PaperLib.Quantale.qspan`. -/
theorem qspan_mono {S₁ S₂ : Set Q} (h : S₁ ⊆ S₂) : qspan S₁ ≤ qspan S₂ :=
  qspan_le_iff.mpr (h.trans subset_qspan)

end QSpan
end Quantale

/-! ### Multiplicative ideal classes, Jacobson radical, local quantales, and ACC -/

namespace Quantale

section IdealClasses

/-- `P` is *multiplicatively prime* if it is proper and `x * y ∈ P → x ∈ P ∨ y ∈ P`. -/
@[expose]
def IsMulPrime {Q : Type*} [LE Q] [Mul Q] (P : _root_.Order.Ideal Q) : Prop :=
  P.IsProper ∧ ∀ ⦃x y : Q⦄, x * y ∈ P → x ∈ P ∨ y ∈ P

/-- Characterization of `PaperLib.Quantale.IsMulPrime`. -/
@[grind =] theorem isMulPrime_iff {Q : Type*} [LE Q] [Mul Q] {P : _root_.Order.Ideal Q} :
    IsMulPrime P ↔ P.IsProper ∧ ∀ ⦃x y : Q⦄, x * y ∈ P → x ∈ P ∨ y ∈ P := Iff.rfl

/-- `I` is *multiplicatively primary* if proper and `x * y ∈ I → x ∈ I ∨ ∃ n ≥ 1, y^n ∈ I`. -/
@[expose]
def IsMulPrimary {Q : Type*} [Monoid Q] [LE Q] (I : _root_.Order.Ideal Q) : Prop :=
  I.IsProper ∧ ∀ ⦃x y : Q⦄, x * y ∈ I → x ∈ I ∨ ∃ n : ℕ, 1 ≤ n ∧ y ^ n ∈ I

/-- Characterization of `PaperLib.Quantale.IsMulPrimary`. -/
@[grind =] theorem isMulPrimary_iff {Q : Type*} [Monoid Q] [LE Q] {I : _root_.Order.Ideal Q} :
    IsMulPrimary I ↔ I.IsProper ∧ ∀ ⦃x y : Q⦄, x * y ∈ I → x ∈ I ∨ ∃ n : ℕ, 1 ≤ n ∧ y ^ n ∈ I :=
  Iff.rfl

/-- `I` is *multiplicatively radical* if `x ^ n ∈ I` (`1 ≤ n`) implies `x ∈ I`. -/
@[expose]
def IsMulRadical {Q : Type*} [Monoid Q] [LE Q] (I : _root_.Order.Ideal Q) : Prop :=
  ∀ ⦃x : Q⦄ ⦃n : ℕ⦄, 1 ≤ n → x ^ n ∈ I → x ∈ I

/-- Characterization of `PaperLib.Quantale.IsMulRadical`. -/
@[grind =] theorem isMulRadical_iff {Q : Type*} [Monoid Q] [LE Q] {I : _root_.Order.Ideal Q} :
    IsMulRadical I ↔ ∀ ⦃x : Q⦄ ⦃n : ℕ⦄, 1 ≤ n → x ^ n ∈ I → x ∈ I := Iff.rfl

/-- `I` is *strongly irreducible* if `J₁ ⊓ J₂ ≤ I` implies `J₁ ≤ I` or `J₂ ≤ I`. -/
@[expose]
def IsStronglyIrred {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    (I : _root_.Order.Ideal Q) : Prop :=
  ∀ ⦃J₁ J₂ : _root_.Order.Ideal Q⦄, J₁ ⊓ J₂ ≤ I → J₁ ≤ I ∨ J₂ ≤ I

/-- Characterization of `PaperLib.Quantale.IsStronglyIrred`. -/
@[grind =] theorem isStronglyIrred_iff {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    {I : _root_.Order.Ideal Q} :
    IsStronglyIrred I ↔ ∀ ⦃J₁ J₂ : _root_.Order.Ideal Q⦄, J₁ ⊓ J₂ ≤ I → J₁ ≤ I ∨ J₂ ≤ I := Iff.rfl

/-- `I` is *irreducible* if `J₁ ⊓ J₂ = I` implies `J₁ = I` or `J₂ = I`. -/
@[expose]
def IsIrred {Q : Type*} [SemilatticeSup Q] [OrderBot Q] (I : _root_.Order.Ideal Q) : Prop :=
  ∀ ⦃J₁ J₂ : _root_.Order.Ideal Q⦄, J₁ ⊓ J₂ = I → J₁ = I ∨ J₂ = I

/-- Characterization of `PaperLib.Quantale.IsIrred`. -/
@[grind =] theorem isIrred_iff {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    {I : _root_.Order.Ideal Q} :
    IsIrred I ↔ ∀ ⦃J₁ J₂ : _root_.Order.Ideal Q⦄, J₁ ⊓ J₂ = I → J₁ = I ∨ J₂ = I := Iff.rfl

/-- `I` is a *minimal ideal* if `I ≠ ⊥` and every `J ≤ I` equals `⊥` or `I`. -/
@[expose]
def IsMinimalIdeal {Q : Type*} [Preorder Q] [OrderBot Q] (I : _root_.Order.Ideal Q) : Prop :=
  I ≠ ⊥ ∧ ∀ ⦃J : _root_.Order.Ideal Q⦄, J ≤ I → J = ⊥ ∨ J = I

/-- Characterization of `PaperLib.Quantale.IsMinimalIdeal`. -/
@[grind =] theorem isMinimalIdeal_iff {Q : Type*} [Preorder Q] [OrderBot Q]
    {I : _root_.Order.Ideal Q} :
    IsMinimalIdeal I ↔ I ≠ ⊥ ∧ ∀ ⦃J : _root_.Order.Ideal Q⦄, J ≤ I → J = ⊥ ∨ J = I := Iff.rfl

/-- `P` is a *minimal prime* if it is minimal among multiplicatively prime ideals of `Q`
(`Minimal IsMulPrime P`). -/
@[expose]
def IsMinimalPrime {Q : Type*} [Preorder Q] [Mul Q] (P : _root_.Order.Ideal Q) : Prop :=
  Minimal IsMulPrime P

/-- Characterization of `PaperLib.Quantale.IsMinimalPrime`. -/
@[grind =] theorem isMinimalPrime_iff {Q : Type*} [Preorder Q] [Mul Q]
    {P : _root_.Order.Ideal Q} :
    IsMinimalPrime P ↔
      IsMulPrime P ∧ ∀ ⦃P' : _root_.Order.Ideal Q⦄, IsMulPrime P' → P' ≤ P → P' = P :=
  ⟨fun h ↦ ⟨h.prop, fun _ hP' hle ↦ le_antisymm hle (h.le_of_le hP' hle)⟩,
   fun ⟨hP, hmin⟩ ↦ ⟨hP, fun _ hP' hle ↦ (hmin hP' hle).ge⟩⟩

/-- Every minimal prime ideal is multiplicatively prime. -/
theorem IsMinimalPrime.isMulPrime {Q : Type*} [Preorder Q] [Mul Q] {P : _root_.Order.Ideal Q}
    (hP : IsMinimalPrime P) : IsMulPrime P := hP.prop

/-- Any multiplicatively prime ideal contained in a minimal prime `P` equals `P`. -/
theorem IsMinimalPrime.eq_of_le {Q : Type*} [Preorder Q] [Mul Q]
    {P P' : _root_.Order.Ideal Q} (hP : IsMinimalPrime P) (hP' : IsMulPrime P') (hle : P' ≤ P) :
    P' = P :=
  (isMinimalPrime_iff.mp hP).2 hP' hle

/-- If `⊥` is multiplicatively prime, then it is a minimal prime ideal. -/
theorem isMinimalPrime_bot {Q : Type*} [Preorder Q] [OrderBot Q] [Mul Q]
    (hbot : IsMulPrime (⊥ : _root_.Order.Ideal Q)) : IsMinimalPrime (⊥ : _root_.Order.Ideal Q) :=
  isMinimalPrime_iff.mpr ⟨hbot, fun _ _ hle ↦ le_bot_iff.mp hle⟩

/-- `x` is a *(left) zero divisor* if `x * y = ⊥` for some `y ≠ ⊥`. -/
@[expose]
def IsZeroDivisor {Q : Type*} [Mul Q] [Bot Q] (x : Q) : Prop := ∃ y : Q, y ≠ ⊥ ∧ x * y = ⊥

/-- Characterization of `PaperLib.Quantale.IsZeroDivisor`. -/
@[grind =] theorem isZeroDivisor_iff {Q : Type*} [Mul Q] [Bot Q] {x : Q} :
    IsZeroDivisor x ↔ ∃ y : Q, y ≠ ⊥ ∧ x * y = ⊥ := Iff.rfl

/-- `x` is *regular* if it is not a zero divisor. -/
@[expose]
def IsRegularElem {Q : Type*} [Mul Q] [Bot Q] (x : Q) : Prop := ¬ IsZeroDivisor x

/-- Equivalence between `PaperLib.Quantale.IsRegularElem x` and
`¬ PaperLib.Quantale.IsZeroDivisor x`. -/
theorem isRegularElem_iff_not_isZeroDivisor {Q : Type*} [Mul Q] [Bot Q] {x : Q} :
    IsRegularElem x ↔ ¬ IsZeroDivisor x := Iff.rfl

/-- Characterization of `PaperLib.Quantale.IsRegularElem` as left cancellation of `⊥`. -/
@[grind =] theorem isRegularElem_iff {Q : Type*} [Mul Q] [Bot Q] {x : Q} :
    IsRegularElem x ↔ ∀ y : Q, x * y = ⊥ → y = ⊥ := by
  simp [IsRegularElem, IsZeroDivisor, not_exists, not_and, not_imp_not]

/-- `I` is a *regular ideal* if it is proper and contains a regular element. -/
@[expose]
def IsRegularIdeal {Q : Type*} [LE Q] [Mul Q] [Bot Q] (I : _root_.Order.Ideal Q) : Prop :=
  I.IsProper ∧ ∃ x ∈ I, IsRegularElem x

/-- Characterization of `PaperLib.Quantale.IsRegularIdeal`. -/
@[grind =] theorem isRegularIdeal_iff {Q : Type*} [LE Q] [Mul Q] [Bot Q]
    {I : _root_.Order.Ideal Q} : IsRegularIdeal I ↔ I.IsProper ∧ ∃ x ∈ I, IsRegularElem x := Iff.rfl

/-- The top ideal `⊤` is multiplicatively radical. -/
theorem isMulRadical_top {Q : Type*} [Monoid Q] [LE Q] [OrderTop Q] :
    IsMulRadical (⊤ : _root_.Order.Ideal Q) :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- Arbitrary intersections of multiplicatively radical ideals are multiplicatively radical. -/
theorem isMulRadical_sInf {Q : Type*} [Monoid Q] [SemilatticeSup Q] [OrderBot Q]
    {𝒮 : Set (_root_.Order.Ideal Q)} (h𝒮 : ∀ I ∈ 𝒮, IsMulRadical I) :
    IsMulRadical (sInf 𝒮) :=
  fun _ _ hn hxn ↦ _root_.Order.Ideal.mem_sInf.mpr fun I hI ↦
    h𝒮 I hI hn (_root_.Order.Ideal.mem_sInf.mp hxn I hI)

/-- Binary meets of multiplicatively radical ideals are multiplicatively radical. -/
theorem isMulRadical_inf {Q : Type*} [Monoid Q] [SemilatticeSup Q] [OrderBot Q]
    {I J : _root_.Order.Ideal Q} (hI : IsMulRadical I) (hJ : IsMulRadical J) :
    IsMulRadical (I ⊓ J) :=
  fun _ _ hn hxn ↦ ⟨hI hn hxn.1, hJ hn hxn.2⟩

/-- Every multiplicatively prime ideal is multiplicatively radical. -/
theorem IsMulPrime.isMulRadical {Q : Type*} [Monoid Q] [LE Q] {P : _root_.Order.Ideal Q}
    (hP : IsMulPrime P) : IsMulRadical P := by
  intro x n hn hxn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => simpa using hxn
  | succ k ih => rw [pow_succ] at hxn; exact (hP.2 hxn).elim ih id

/-- Every multiplicatively prime ideal is multiplicatively primary. -/
theorem IsMulPrime.isMulPrimary {Q : Type*} [Monoid Q] [LE Q] {P : _root_.Order.Ideal Q}
    (hP : IsMulPrime P) : IsMulPrimary P :=
  ⟨hP.1, fun _ y hxy ↦ (hP.2 hxy).elim Or.inl fun hy ↦ Or.inr ⟨1, le_rfl, by simpa using hy⟩⟩

/-- Every multiplicatively prime ideal in an integral quantale is strongly irreducible. -/
theorem IsMulPrime.isStronglyIrred {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [MultiplicativeLattice.IsIntegral Q] {P : _root_.Order.Ideal Q} (hP : IsMulPrime P) :
    IsStronglyIrred P := by
  intro J₁ J₂ hle
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨x, hxJ₁, hxP⟩ := not_le_iff_exists_mem_notMem.mp hnot.1
  obtain ⟨y, hyJ₂, hyP⟩ := not_le_iff_exists_mem_notMem.mp hnot.2
  exact (hP.2 (hle ⟨J₁.lower (mul_le_left_of_integral x y) hxJ₁,
    J₂.lower (mul_le_right_of_integral x y) hyJ₂⟩)).elim hxP hyP

/-- Every strongly irreducible ideal is irreducible. -/
theorem IsStronglyIrred.isIrred {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    {I : _root_.Order.Ideal Q} (hI : IsStronglyIrred I) : IsIrred I := fun _ _ hEq ↦
  (hI hEq.le).imp (fun h ↦ le_antisymm h (hEq ▸ inf_le_left))
    fun h ↦ le_antisymm h (hEq ▸ inf_le_right)

end IdealClasses
end Quantale

namespace Order.Ideal
section MaximalImplications
variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
  [MultiplicativeLattice.IsIntegral Q]

/-- Every maximal ideal in an integral quantale is multiplicatively prime. -/
theorem IsMaximal.isMulPrime {M : _root_.Order.Ideal Q} (hM : M.IsMaximal) :
    Quantale.IsMulPrime M := by
  refine ⟨hM.toIsProper, fun x y hxy ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  -- Step 1: Use maximality of `M` to express `⊤ = a ⊔ x = c ⊔ y` with `a, c ∈ M`.
  have hMx : M ⊔ _root_.Order.Ideal.principal x = ⊤ :=
    _root_.Order.Ideal.ext
      (hM.maximal_proper (_root_.Order.Ideal.lt_sup_principal_of_notMem hnot.1))
  have hMy : M ⊔ _root_.Order.Ideal.principal y = ⊤ :=
    _root_.Order.Ideal.ext
      (hM.maximal_proper (_root_.Order.Ideal.lt_sup_principal_of_notMem hnot.2))
  obtain ⟨a, ha, b, hb, hab⟩ := _root_.Order.Ideal.mem_sup.mp
    (show (⊤ : Q) ∈ M ⊔ _root_.Order.Ideal.principal x from hMx ▸ Set.mem_univ _)
  obtain ⟨c, hc, d, hd, hcd⟩ := _root_.Order.Ideal.mem_sup.mp
    (show (⊤ : Q) ∈ M ⊔ _root_.Order.Ideal.principal y from hMy ▸ Set.mem_univ _)
  have hax : a ⊔ x = ⊤ :=
    top_unique (hab.trans (sup_le_sup_left (_root_.Order.Ideal.mem_principal.mp hb) a))
  have hcy : c ⊔ y = ⊤ :=
    top_unique (hcd.trans (sup_le_sup_left (_root_.Order.Ideal.mem_principal.mp hd) c))
  -- Step 2: Expand `(a ⊔ x) * (c ⊔ y) = ⊤` via quantale distributivity into `M`.
  have htop : (⊤ : Q) ∈ M := by
    have hmul : (a ⊔ x) * (c ⊔ y) = ⊤ := by
      rw [hax, hcy, ← MultiplicativeLattice.one_eq_top, one_mul]
    rw [_root_.Quantale.sup_mul_distrib, _root_.Quantale.mul_sup_distrib,
      _root_.Quantale.mul_sup_distrib] at hmul
    rw [← hmul]
    exact _root_.Order.Ideal.sup_mem
      (_root_.Order.Ideal.sup_mem (M.lower (Quantale.mul_le_left_of_integral a c) ha)
        (M.lower (Quantale.mul_le_left_of_integral a y) ha))
      (_root_.Order.Ideal.sup_mem (M.lower (Quantale.mul_le_right_of_integral x c) hc) hxy)
  exact hM.toIsProper.top_notMem htop

/-- Every maximal ideal in an integral quantale is multiplicatively radical. -/
theorem IsMaximal.isMulRadical {M : _root_.Order.Ideal Q} (hM : M.IsMaximal) :
    Quantale.IsMulRadical M := (IsMaximal.isMulPrime hM).isMulRadical

/-- Every maximal ideal in an integral quantale is multiplicatively primary. -/
theorem IsMaximal.isMulPrimary {M : _root_.Order.Ideal Q} (hM : M.IsMaximal) :
    Quantale.IsMulPrimary M := (IsMaximal.isMulPrime hM).isMulPrimary

/-- Every maximal ideal in an integral quantale is strongly irreducible. -/
theorem IsMaximal.isStronglyIrred {M : _root_.Order.Ideal Q} (hM : M.IsMaximal) :
    Quantale.IsStronglyIrred M := (IsMaximal.isMulPrime hM).isStronglyIrred

/-- Every maximal ideal in an integral quantale is irreducible. -/
theorem IsMaximal.isIrred {M : _root_.Order.Ideal Q} (hM : M.IsMaximal) :
    Quantale.IsIrred M := (IsMaximal.isStronglyIrred hM).isIrred

end MaximalImplications
end Order.Ideal

namespace Quantale
section JacobsonAndLocal

/-- The *Jacobson radical* of `Q`: the infimum of all maximal order ideals of `Q`. -/
@[expose]
def jacobsonRadical (Q : Type*) [SemilatticeSup Q] [OrderBot Q] : _root_.Order.Ideal Q :=
  sInf {M : _root_.Order.Ideal Q | M.IsMaximal}

/-- Definitional equation for `PaperLib.Quantale.jacobsonRadical`. -/
theorem jacobsonRadical_def (Q : Type*) [SemilatticeSup Q] [OrderBot Q] :
    jacobsonRadical Q = sInf {M : _root_.Order.Ideal Q | M.IsMaximal} := rfl

/-- Membership characterization for the Jacobson radical `PaperLib.Quantale.jacobsonRadical Q`. -/
@[grind =] theorem mem_jacobsonRadical_iff {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    {x : Q} : x ∈ jacobsonRadical Q ↔ ∀ M : _root_.Order.Ideal Q, M.IsMaximal → x ∈ M :=
  _root_.Order.Ideal.mem_sInf

/-- `Q` is a *local quantale* (in the order-ideal sense) if it has a unique maximal ideal. -/
@[expose]
def IsLocalQuantale (Q : Type*) [LE Q] : Prop :=
  ∃! M : _root_.Order.Ideal Q, M.IsMaximal

/-- Characterization of `PaperLib.Quantale.IsLocalQuantale`. -/
@[grind =] theorem isLocalQuantale_iff (Q : Type*) [LE Q] :
    IsLocalQuantale Q ↔ ∃! M : _root_.Order.Ideal Q, M.IsMaximal := Iff.rfl

/-- Every local quantale is nontrivial. -/
theorem IsLocalQuantale.nontrivial {Q : Type*} [LE Q] [OrderTop Q]
    (hloc : IsLocalQuantale Q) : Nontrivial Q := by
  obtain ⟨M, hM, -⟩ := hloc
  obtain ⟨x, hx⟩ := M.nonempty
  exact nontrivial_of_ne x ⊤ fun h ↦ hM.toIsProper.top_notMem (h ▸ hx)

/-- In a local quantale, every proper ideal is contained in the unique maximal ideal `M`. -/
theorem IsLocalQuantale.le_uniqueMaximal_of_isProper {Q : Type*} [LE Q] [OrderTop Q]
    (hloc : IsLocalQuantale Q) {M I : _root_.Order.Ideal Q} (hM : M.IsMaximal)
    (hI : I.IsProper) : I ≤ M := by
  obtain ⟨_, _, huniq⟩ := hloc
  obtain ⟨K, hIK, hK⟩ := hI.exists_le_maximal
  exact ((huniq K hK).trans (huniq M hM).symm) ▸ hIK

/-- In a local quantale, the Jacobson radical equals the unique maximal ideal `M`. -/
theorem IsLocalQuantale.jacobsonRadical_eq_of_isMaximal {Q : Type*} [SemilatticeSup Q]
    [OrderBot Q] (hloc : IsLocalQuantale Q) {M : _root_.Order.Ideal Q}
    (hM : M.IsMaximal) : jacobsonRadical Q = M := by
  refine le_antisymm (sInf_le hM) (le_sInf fun K hK ↦ ?_)
  obtain ⟨_, _, huniq⟩ := hloc
  exact ((huniq M hM).trans (huniq K hK).symm).le

/-- If the unique maximal ideal `M` of a local quantale has no regular elements, then every
regular element equals `⊤`. -/
theorem IsLocalQuantale.isRegularElem_eq_top_of_forall_not_isRegularElem {Q : Type*} [Mul Q]
    [PartialOrder Q] [Bot Q] [OrderTop Q] (hloc : IsLocalQuantale Q)
    {M : _root_.Order.Ideal Q} (hM : M.IsMaximal) (hno : ∀ x ∈ M, ¬ IsRegularElem x)
    {x : Q} (hx : IsRegularElem x) : x = ⊤ := by
  by_contra hne
  have hprin : (_root_.Order.Ideal.principal x).IsProper :=
    _root_.Order.Ideal.isProper_principal_iff.mpr hne
  exact hno x
    ((hloc.le_uniqueMaximal_of_isProper hM hprin) _root_.Order.Ideal.mem_principal_self) hx

/-- If the unique maximal ideal `M` of a local quantale has no regular elements, then `Q` has
no regular ideals. -/
theorem IsLocalQuantale.not_exists_isRegularIdeal_of_forall_not_isRegularElem {Q : Type*} [Mul Q]
    [LE Q] [Bot Q] [OrderTop Q] (hloc : IsLocalQuantale Q)
    {M : _root_.Order.Ideal Q} (hM : M.IsMaximal) (hno : ∀ x ∈ M, ¬ IsRegularElem x) :
    ¬ ∃ I : _root_.Order.Ideal Q, IsRegularIdeal I := by
  rintro ⟨I, hI, x, hxI, hxreg⟩
  exact hno x ((hloc.le_uniqueMaximal_of_isProper hM hI) hxI) hxreg

end JacobsonAndLocal

section FinitenessAndACC

/-- `I` is *finitely generated* if `I = qspan S` for some finite nonempty subset `S`. -/
@[expose]
def IsFinitelyGenerated {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    (I : _root_.Order.Ideal Q) : Prop :=
  ∃ S : Set Q, S.Finite ∧ S.Nonempty ∧ I = qspan S

/-- Characterization of `PaperLib.Quantale.IsFinitelyGenerated`. -/
@[grind =] theorem isFinitelyGenerated_iff {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    {I : _root_.Order.Ideal Q} :
    IsFinitelyGenerated I ↔ ∃ S : Set Q, S.Finite ∧ S.Nonempty ∧ I = qspan S := Iff.rfl

/-- In a join-semilattice with bottom, an order ideal is finitely generated iff principal. -/
theorem isFinitelyGenerated_iff_isPrincipal {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    {I : _root_.Order.Ideal Q} :
    IsFinitelyGenerated I ↔ _root_.Order.Ideal.IsPrincipal I := by
  constructor
  · rintro ⟨S, hfin, -, rfl⟩
    refine ⟨hfin.toFinset.sup id, le_antisymm ?_ ?_⟩
    · rw [qspan_le_iff]; intro s hs
      exact _root_.Order.Ideal.mem_principal.mpr
        (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hs))
    · rw [_root_.Order.Ideal.principal_le_iff]
      exact (_root_.Order.Ideal.finsetSup_mem_iff (qspan S)).mpr fun s hs ↦
        mem_qspan_self (hfin.mem_toFinset.mp hs)
  · rintro ⟨a, rfl⟩
    exact ⟨{a}, Set.finite_singleton a, Set.singleton_nonempty a,
      (qspan_singleton_eq_principal a).symm⟩

/-- `Order.Ideal Q` satisfies `WellFoundedGT` iff every order ideal of `Q` is principal. -/
theorem wellFoundedGT_ideal_iff_forall_isPrincipal {Q : Type*} [SemilatticeSup Q] [OrderBot Q] :
    WellFoundedGT (_root_.Order.Ideal Q) ↔
      ∀ I : _root_.Order.Ideal Q, _root_.Order.Ideal.IsPrincipal I := by
  constructor
  -- Step 1: Extract a maximal principal subideal inside `I` from `WellFoundedGT`.
  · intro hwf I
    let S : Set (_root_.Order.Ideal Q) :=
      {J : _root_.Order.Ideal Q | ∃ a ∈ I, J = _root_.Order.Ideal.principal a}
    obtain ⟨_, ⟨a, haI, rfl⟩, hmax⟩ :=
      hwf.has_min S ⟨_root_.Order.Ideal.principal ⊥, ⊥, I.bot_mem, rfl⟩
    refine ⟨a, le_antisymm (fun b hbI ↦ ?_) (_root_.Order.Ideal.principal_le_iff.mpr haI)⟩
    let J : _root_.Order.Ideal Q := _root_.Order.Ideal.principal (a ⊔ b)
    have hMJ : _root_.Order.Ideal.principal a ≤ J :=
      _root_.Order.Ideal.principal_le_iff.mpr (_root_.Order.Ideal.mem_principal.mpr le_sup_left)
    have hJM : J ≤ _root_.Order.Ideal.principal a :=
      (eq_of_le_of_not_lt hMJ (hmax J ⟨a ⊔ b, I.sup_mem haI hbI, rfl⟩)).ge
    exact _root_.Order.Ideal.mem_principal.mpr
      (le_sup_right.trans
        (_root_.Order.Ideal.mem_principal.mp (hJM _root_.Order.Ideal.mem_principal_self)))
  -- Step 2: Stabilize any monotone chain by taking a generator of its union ideal.
  · intro hprin
    rw [wellFoundedGT_iff_monotone_chain_condition]
    intro f
    let U : _root_.Order.Ideal Q := Order.Ideal.ofSupClosed {x : Q | ∃ n : ℕ, x ∈ f n}
      ⟨⊥, 0, (f 0).bot_mem⟩ (fun _ _ hxy ⟨n, hn⟩ ↦ ⟨n, (f n).lower hxy hn⟩)
      (fun _ ⟨m, hm⟩ _ ⟨n, hn⟩ ↦ ⟨max m n,
        (f (max m n)).sup_mem (f.mono (le_max_left m n) hm) (f.mono (le_max_right m n) hn)⟩)
    obtain ⟨a, ha⟩ := hprin U
    obtain ⟨N, hNa⟩ := show a ∈ U from ha ▸ _root_.Order.Ideal.mem_principal_self
    refine ⟨N, fun m hm ↦ le_antisymm (f.mono hm) ?_⟩
    intro x hxm
    have hxU : x ∈ U := ⟨m, hxm⟩
    rw [ha, _root_.Order.Ideal.mem_principal] at hxU
    exact (f N).lower hxU hNa

/-- `WellFoundedGT (Order.Ideal Q)` holds iff every order ideal of `Q` is finitely generated. -/
theorem wellFoundedGT_ideal_iff_forall_isFinitelyGenerated {Q : Type*} [SemilatticeSup Q]
    [OrderBot Q] :
    WellFoundedGT (_root_.Order.Ideal Q) ↔ ∀ I : _root_.Order.Ideal Q, IsFinitelyGenerated I :=
  wellFoundedGT_ideal_iff_forall_isPrincipal.trans
    (forall_congr' fun _ ↦ isFinitelyGenerated_iff_isPrincipal.symm)

end FinitenessAndACC
end Quantale

/-! ### Lattice-multiplicative and integral homomorphisms -/

namespace MultiplicativeLattice.MulLatticeHom
section IdealPullback
variable {Q Q' : Type*} [Lattice Q] [Mul Q] [Lattice Q'] [Mul Q']

scoped instance instMulHomClass :
    MulHomClass (_root_.MultiplicativeLattice.MulLatticeHom Q Q') Q Q' where
  map_mul φ := φ.map_mul'

/-- Preimage of an order ideal `J` along `φ : MulLatticeHom Q Q'` when `φ ⁻¹' J` is nonempty. -/
@[expose]
def preimageIdeal (φ : _root_.MultiplicativeLattice.MulLatticeHom Q Q') (J : _root_.Order.Ideal Q')
    (hne : (φ ⁻¹' (J : Set Q')).Nonempty) : _root_.Order.Ideal Q :=
  Order.Ideal.ofSupClosed (φ ⁻¹' (J : Set Q')) hne (fun _ _ hxy hy ↦ J.lower (φ.monotone hxy) hy)
    (fun x hx y hy ↦ by
      change φ (x ⊔ y) ∈ J; rw [map_sup]; exact _root_.Order.Ideal.sup_mem hx hy)

/-- Definitional carrier equation for
`PaperLib.MultiplicativeLattice.MulLatticeHom.preimageIdeal`. -/
theorem preimageIdeal_def (φ : _root_.MultiplicativeLattice.MulLatticeHom Q Q')
    (J : _root_.Order.Ideal Q') (hne : (φ ⁻¹' (J : Set Q')).Nonempty) :
    (preimageIdeal φ J hne : Set Q) = φ ⁻¹' (J : Set Q') := rfl

/-- Membership characterization for
`PaperLib.MultiplicativeLattice.MulLatticeHom.preimageIdeal`. -/
@[simp, grind =]
theorem mem_preimageIdeal_iff (φ : _root_.MultiplicativeLattice.MulLatticeHom Q Q')
    (J : _root_.Order.Ideal Q') (hne : (φ ⁻¹' (J : Set Q')).Nonempty) {x : Q} :
    x ∈ preimageIdeal φ J hne ↔ φ x ∈ J := Iff.rfl

/-- Kernel set `{x : Q | φ x = ⊥}` of a `MulLatticeHom`. -/
@[expose]
def kerSet (φ : _root_.MultiplicativeLattice.MulLatticeHom Q Q') [Bot Q'] : Set Q :=
  {x : Q | φ x = ⊥}

/-- Definitional equation for `PaperLib.MultiplicativeLattice.MulLatticeHom.kerSet`. -/
theorem kerSet_def (φ : _root_.MultiplicativeLattice.MulLatticeHom Q Q') [Bot Q'] :
    kerSet φ = {x : Q | φ x = ⊥} := rfl

/-- Membership characterization for `PaperLib.MultiplicativeLattice.MulLatticeHom.kerSet`. -/
@[simp, grind =]
theorem mem_kerSet_iff (φ : _root_.MultiplicativeLattice.MulLatticeHom Q Q') [Bot Q'] {x : Q} :
    x ∈ kerSet φ ↔ φ x = ⊥ := Iff.rfl

end IdealPullback
end MultiplicativeLattice.MulLatticeHom

namespace Quantale

/-- Bundled homomorphism between complete lattices with multiplication, preserving `⊔`, `⊓`, `*`,
`⊥`, and `⊤`. -/
structure IntegralHom (Q Q' : Type*) [CompleteLattice Q] [Mul Q] [CompleteLattice Q'] [Mul Q']
    extends _root_.MultiplicativeLattice.MulLatticeHom Q Q' where
  /-- Preservation of `⊥`. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of `⊤`. -/
  map_top' : toFun ⊤ = ⊤

namespace IntegralHom
section Basic
variable {Q Q' Q'' : Type*} [CompleteLattice Q] [Mul Q] [CompleteLattice Q'] [Mul Q']
  [CompleteLattice Q''] [Mul Q'']

instance instFunLike : FunLike (IntegralHom Q Q') Q Q' where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

instance instBoundedLatticeHomClass : BoundedLatticeHomClass (IntegralHom Q Q') Q Q' where
  map_sup φ := φ.map_sup'; map_inf φ := φ.map_inf'
  map_top φ := φ.map_top'; map_bot φ := φ.map_bot'

instance instMulHomClass : MulHomClass (IntegralHom Q Q') Q Q' where map_mul φ := φ.map_mul'

/-- Two `IntegralHom`s are equal if they agree pointwise. -/
@[ext] theorem ext {φ ψ : IntegralHom Q Q'} (h : ∀ x : Q, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Coercion to the underlying `MulLatticeHom` agrees with coercion to functions. -/
@[simp, grind =]
theorem coe_toMulLatticeHom (φ : IntegralHom Q Q') : ⇑φ.toMulLatticeHom = φ := rfl

/-- Evaluating a constructed `IntegralHom` agrees with the underlying `MulLatticeHom`. -/
@[simp, grind =]
theorem coe_mk (φ : _root_.MultiplicativeLattice.MulLatticeHom Q Q')
    (hbot : φ ⊥ = ⊥) (htop : φ ⊤ = ⊤) :
    ⇑(mk φ hbot htop) = φ := rfl

variable (Q) in
/-- Identity `IntegralHom` on `Q`. -/
@[expose]
protected def id : IntegralHom Q Q := ⟨_root_.MultiplicativeLattice.MulLatticeHom.id Q, rfl, rfl⟩

instance instInhabited : Inhabited (IntegralHom Q Q) := ⟨IntegralHom.id Q⟩

/-- Application of the identity `IntegralHom`. -/
@[simp, grind =] theorem id_apply (x : Q) : IntegralHom.id Q x = x := rfl

/-- Composition of `IntegralHom`s. -/
@[expose]
def comp (ψ : IntegralHom Q' Q'') (φ : IntegralHom Q Q') : IntegralHom Q Q'' where
  toMulLatticeHom := ψ.toMulLatticeHom.comp φ.toMulLatticeHom
  map_bot' := show ψ (φ ⊥) = ⊥ by rw [map_bot, map_bot]
  map_top' := show ψ (φ ⊤) = ⊤ by rw [map_top, map_top]

/-- Application of a composed `IntegralHom`. -/
@[simp, grind =] theorem comp_apply (ψ : IntegralHom Q' Q'') (φ : IntegralHom Q Q') (x : Q) :
    (ψ.comp φ) x = ψ (φ x) := rfl

/-- Composing on the right with `IntegralHom.id` is the identity. -/
@[simp, grind =] theorem comp_id (φ : IntegralHom Q Q') : φ.comp (IntegralHom.id Q) = φ := rfl

/-- Composing on the left with `IntegralHom.id` is the identity. -/
@[simp, grind =] theorem id_comp (φ : IntegralHom Q Q') : (IntegralHom.id Q').comp φ = φ := rfl

/-- Composition of `IntegralHom`s is associative. -/
theorem comp_assoc {Q''' : Type*} [CompleteLattice Q'''] [Mul Q''']
    (χ : IntegralHom Q'' Q''') (ψ : IntegralHom Q' Q'') (φ : IntegralHom Q Q') :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

/-- Every `IntegralHom` is monotone. -/
theorem monotone (φ : IntegralHom Q Q') : Monotone φ := OrderHomClass.mono φ

/-- Kernel ideal `{x : Q | φ x = ⊥}` of an `IntegralHom`. -/
@[expose]
def ker (φ : IntegralHom Q Q') : _root_.Order.Ideal Q :=
  Order.Ideal.ofSupClosed {x : Q | φ x = ⊥} ⟨⊥, map_bot φ⟩
    (fun _ _ hxy hy ↦ le_bot_iff.mp ((φ.monotone hxy).trans_eq hy))
    (fun x hx y hy ↦ by change φ (x ⊔ y) = ⊥; rw [map_sup, hx, hy, bot_sup_eq])

/-- Definitional carrier equation for `IntegralHom.ker`. -/
theorem ker_def (φ : IntegralHom Q Q') : (φ.ker : Set Q) = {x : Q | φ x = ⊥} := rfl

/-- Membership characterization for `IntegralHom.ker`. -/
@[simp, grind =] theorem mem_ker_iff (φ : IntegralHom Q Q') {x : Q} : x ∈ φ.ker ↔ φ x = ⊥ := Iff.rfl

/-- Preimage ideal `φ.comap J` of `J : Order.Ideal Q'` along `φ : IntegralHom Q Q'`. -/
@[expose]
def comap (φ : IntegralHom Q Q') (J : _root_.Order.Ideal Q') : _root_.Order.Ideal Q :=
  PaperLib.MultiplicativeLattice.MulLatticeHom.preimageIdeal φ.toMulLatticeHom J
    ⟨⊥, by change φ ⊥ ∈ J; rw [map_bot]; exact J.bot_mem⟩

/-- Definitional carrier equation for `IntegralHom.comap`. -/
theorem comap_def (φ : IntegralHom Q Q') (J : _root_.Order.Ideal Q') :
    (φ.comap J : Set Q) = φ ⁻¹' (J : Set Q') := rfl

/-- Membership characterization for `IntegralHom.comap`. -/
@[simp, grind =] theorem mem_comap_iff (φ : IntegralHom Q Q') (J : _root_.Order.Ideal Q') {x : Q} :
    x ∈ φ.comap J ↔ φ x ∈ J := Iff.rfl

/-- The kernel `φ.ker` coincides with `φ.comap ⊥`. -/
theorem ker_eq_comap_bot (φ : IntegralHom Q Q') : φ.ker = φ.comap ⊥ :=
  SetLike.ext fun _ ↦ by
    change φ _ = ⊥ ↔ φ _ ∈ (⊥ : _root_.Order.Ideal Q')
    rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal, le_bot_iff]

/-- Contractions of proper ideals along an `IntegralHom` are proper. -/
theorem comap_isProper (φ : IntegralHom Q Q') {J : _root_.Order.Ideal Q'} (hJ : J.IsProper) :
    (φ.comap J).IsProper :=
  _root_.Order.Ideal.isProper_iff_top_notMem.mpr fun htop ↦
    hJ.top_notMem (by simpa [mem_comap_iff, map_top] using htop)

/-- Contractions of multiplicatively prime ideals along an `IntegralHom` are prime. -/
theorem comap_isMulPrime (φ : IntegralHom Q Q') {P : _root_.Order.Ideal Q'}
    (hP : Quantale.IsMulPrime P) : Quantale.IsMulPrime (φ.comap P) := by
  refine ⟨φ.comap_isProper hP.1, fun x y hxy ↦ ?_⟩
  rw [mem_comap_iff, map_mul] at hxy; exact hP.2 hxy

end Basic

section MonoidPow
variable {Q Q' : Type*} [CompleteLattice Q] [Monoid Q] [CompleteLattice Q'] [Monoid Q']

private lemma map_pow_of_one_le (φ : IntegralHom Q Q') (x : Q) :
    ∀ {n : ℕ}, 1 ≤ n → φ (x ^ n) = φ x ^ n
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have hrec := map_pow_of_one_le φ x (Nat.succ_pos n)
    rw [pow_succ, map_mul, hrec, ← pow_succ]

/-- Contractions of multiplicatively primary ideals along an `IntegralHom` are primary. -/
theorem comap_isMulPrimary (φ : IntegralHom Q Q') {I : _root_.Order.Ideal Q'}
    (hI : Quantale.IsMulPrimary I) : Quantale.IsMulPrimary (φ.comap I) := by
  refine ⟨φ.comap_isProper hI.1, fun x y hxy ↦ ?_⟩
  rw [mem_comap_iff, map_mul] at hxy
  rcases hI.2 hxy with hx | ⟨n, hn, hyn⟩
  · exact Or.inl hx
  · exact Or.inr ⟨n, hn, by rwa [mem_comap_iff, map_pow_of_one_le φ y hn]⟩

/-- Contractions of multiplicatively radical ideals along an `IntegralHom` are radical. -/
theorem comap_isMulRadical (φ : IntegralHom Q Q') {I : _root_.Order.Ideal Q'}
    (hI : Quantale.IsMulRadical I) : Quantale.IsMulRadical (φ.comap I) := by
  intro x n hn hxn
  rw [mem_comap_iff, map_pow_of_one_le φ x hn] at hxn
  exact hI hn hxn

end MonoidPow
end IntegralHom

/-! ### Concrete nontrivial witnesses -/

/-- Three-element integral commutative quantale `⊥ < mid < ⊤` with `mid * mid = ⊥`. -/
inductive ChainThreeNil : Type
  /-- Bottom (zero) element. -/
  | bot : ChainThreeNil
  /-- Middle nilpotent element (`mid * mid = bot`). -/
  | mid : ChainThreeNil
  /-- Top (unit) element. -/
  | top : ChainThreeNil
  deriving DecidableEq, Repr

namespace ChainThreeNil

/-- Embedding of `ChainThreeNil` into `Fin 3`. -/
@[expose] def toFin : ChainThreeNil → Fin 3 | bot => 0 | mid => 1 | top => 2

/-- Inverse map from `Fin 3` to `ChainThreeNil`. -/
@[expose] def ofFin : Fin 3 → ChainThreeNil | ⟨0, _⟩ => bot | ⟨1, _⟩ => mid | ⟨2, _⟩ => top

/-- Equivalence between `ChainThreeNil` and `Fin 3`. -/
@[expose] def equivFinThree : ChainThreeNil ≃ Fin 3 :=
  ⟨toFin, ofFin, fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

instance instNontrivial : Nontrivial ChainThreeNil := ⟨⟨bot, top, fun h ↦ by cases h⟩⟩

instance instFintype : Fintype ChainThreeNil := Fintype.ofEquiv (Fin 3) equivFinThree.symm

instance instLE : LE ChainThreeNil := ⟨fun a b ↦ a.toFin ≤ b.toFin⟩

instance instDecidableLE : DecidableRel (· ≤ · : ChainThreeNil → ChainThreeNil → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.toFin ≤ b.toFin))

instance instLinearOrder : LinearOrder ChainThreeNil :=
  LinearOrder.lift' toFin fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl

instance instBoundedOrder : BoundedOrder ChainThreeNil where
  top := top; bot := bot
  le_top x := show x.toFin ≤ 2 from by cases x <;> decide
  bot_le x := show (0 : Fin 3) ≤ x.toFin from by cases x <;> decide

noncomputable instance instCompleteLattice : CompleteLattice ChainThreeNil :=
  Fintype.toCompleteLattice ChainThreeNil

/-- Multiplication on `ChainThreeNil`: `top` is unit, `bot` is zero, and `mid * mid = bot`. -/
@[expose]
def mulOp : ChainThreeNil → ChainThreeNil → ChainThreeNil
  | bot, _ | _, bot | mid, mid => bot
  | top, x | x, top => x

instance instCommMonoid : CommMonoid ChainThreeNil where
  mul := mulOp
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := top
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

private lemma mul_sSup_chain (a : ChainThreeNil) (s : Set ChainThreeNil) :
    a * sSup s = ⨆ y ∈ s, a * y := by
  classical
  have htop_eq : a * top = a := by cases a <;> rfl
  have hbot_eq : a * bot = bot := by cases a <;> rfl
  by_cases htop : top ∈ s
  · have hs : sSup s = top := le_antisymm (sSup_le fun y _ ↦ show y.toFin ≤ 2 from by
      cases y <;> decide) (le_sSup htop)
    rw [hs, htop_eq]
    refine le_antisymm (htop_eq.symm.le.trans (le_biSup (fun y ↦ a * y) htop))
      (iSup₂_le fun y _ ↦ by
        change (mulOp a y).toFin ≤ a.toFin; cases a <;> cases y <;> decide)
  · by_cases hmid : mid ∈ s
    · have hle : ∀ y ∈ s, y ≤ mid := fun y hy ↦ by
        cases y with | bot => exact bot_le | mid => exact le_rfl | top => exact absurd hy htop
      rw [le_antisymm (sSup_le hle) (le_sSup hmid)]
      refine le_antisymm (le_biSup (fun y ↦ a * y) hmid) (iSup₂_le fun y hy ↦ ?_)
      cases y with
      | bot => change (mulOp a bot).toFin ≤ (mulOp a mid).toFin; cases a <;> decide
      | mid => exact le_rfl
      | top => exact absurd hy htop
    · have hs : sSup s = bot := le_antisymm (sSup_le fun y hy ↦ by
        cases y with
        | bot => exact le_rfl
        | mid => exact absurd hy hmid
        | top => exact absurd hy htop) bot_le
      rw [hs, hbot_eq]
      refine le_antisymm bot_le (iSup₂_le fun y hy ↦ ?_)
      cases y with
      | bot => exact hbot_eq.le
      | mid => exact absurd hy hmid
      | top => exact absurd hy htop

noncomputable instance instIsQuantale : IsQuantale ChainThreeNil where
  mul_sSup_distrib := mul_sSup_chain
  sSup_mul_distrib s a := by simp_rw [mul_comm _ a]; exact mul_sSup_chain a s

instance instIsIntegral : MultiplicativeLattice.IsIntegral ChainThreeNil where
  one_eq_top := rfl

end ChainThreeNil

/-- `Ideal ℤ` is an integral multiplicative lattice. -/
theorem isIntegral_ideal_int : MultiplicativeLattice.IsIntegral (_root_.Ideal ℤ) :=
  PaperLib.Ideal.instIsIntegral

/-- In `Ideal ℤ`, multiplying `(2)` and `(3)` yields `(6)`. -/
theorem ideal_span_two_mul_three_int :
    (_root_.Ideal.span {(2 : ℤ)}) * (_root_.Ideal.span {(3 : ℤ)}) =
      _root_.Ideal.span {(6 : ℤ)} := by
  rw [_root_.Ideal.span_singleton_mul_span_singleton]; norm_num

private lemma not_mid_le_bot_chainThreeNil : ¬ ChainThreeNil.mid ≤ ChainThreeNil.bot :=
  show ¬ (1 : Fin 3) ≤ 0 from by decide

/-- In `ChainThreeNil`, the bottom ideal `⊥` is multiplicatively primary. -/
theorem isMulPrimary_bot_chainThreeNil : IsMulPrimary (⊥ : _root_.Order.Ideal ChainThreeNil) := by
  refine ⟨_root_.Order.Ideal.isProper_principal_iff.mpr bot_ne_top, fun x y hxy ↦ ?_⟩
  rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal, le_bot_iff] at hxy
  cases y with
  | bot => exact Or.inr ⟨1, le_rfl, _root_.Order.Ideal.bot_mem _⟩
  | mid =>
    refine Or.inr ⟨2, by norm_num, ?_⟩
    have hsq : ChainThreeNil.mid ^ 2 = ⊥ := by rw [sq]; rfl
    rw [hsq]; exact _root_.Order.Ideal.bot_mem _
  | top =>
    change x * ⊤ = ⊥ at hxy; rw [MultiplicativeLattice.mul_top] at hxy
    exact Or.inl (hxy ▸ _root_.Order.Ideal.bot_mem _)

/-- In `ChainThreeNil`, the bottom ideal `⊥` is not multiplicatively prime. -/
theorem not_isMulPrime_bot_chainThreeNil :
    ¬ IsMulPrime (⊥ : _root_.Order.Ideal ChainThreeNil) := by
  intro hP
  have hmem : ChainThreeNil.mid * ChainThreeNil.mid ∈ (⊥ : _root_.Order.Ideal ChainThreeNil) := by
    change ChainThreeNil.mulOp ChainThreeNil.mid ChainThreeNil.mid ∈
      (⊥ : _root_.Order.Ideal ChainThreeNil)
    exact _root_.Order.Ideal.bot_mem _
  rcases hP.2 hmem with h | h <;>
    exact not_mid_le_bot_chainThreeNil (_root_.Order.Ideal.mem_principal.mp h)

/-- In `MultiplicativeLattice.OfFrame Bool`, the bottom ideal `⊥` is a minimal prime ideal. -/
theorem isMinimalPrime_bot_ofFrame_bool :
    IsMinimalPrime (⊥ : _root_.Order.Ideal (_root_.MultiplicativeLattice.OfFrame Bool)) := by
  have : Nontrivial (_root_.MultiplicativeLattice.OfFrame Bool) :=
    PaperLib.MultiplicativeLattice.OfFrame.instNontrivial
  refine isMinimalPrime_bot ⟨_root_.Order.Ideal.isProper_principal_iff.mpr bot_ne_top,
    fun x y hxy ↦ ?_⟩
  rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal, le_bot_iff] at hxy
  rcases hxb : _root_.MultiplicativeLattice.OfFrame.of x with _ | _
  · refine Or.inl ?_
    have hxbot : x = ⊥ := le_bot_iff.mp
      ((_root_.MultiplicativeLattice.OfFrame.of_le_of).mp
        (by rw [_root_.MultiplicativeLattice.OfFrame.of_bot, hxb]; rfl))
    exact hxbot ▸ _root_.Order.Ideal.bot_mem _
  · rcases hyb : _root_.MultiplicativeLattice.OfFrame.of y with _ | _
    · refine Or.inr ?_
      have hybot : y = ⊥ := le_bot_iff.mp
        ((_root_.MultiplicativeLattice.OfFrame.of_le_of).mp
          (by rw [_root_.MultiplicativeLattice.OfFrame.of_bot, hyb]; rfl))
      exact hybot ▸ _root_.Order.Ideal.bot_mem _
    · have hxtop : x = ⊤ := top_unique
        ((_root_.MultiplicativeLattice.OfFrame.of_le_of).mp (hxb ▸ le_top))
      have hytop : y = ⊤ := top_unique
        ((_root_.MultiplicativeLattice.OfFrame.of_le_of).mp (hyb ▸ le_top))
      rw [hxtop, hytop, ← MultiplicativeLattice.one_eq_top, mul_one,
        MultiplicativeLattice.one_eq_top] at hxy
      exact absurd hxy top_ne_bot

/-- In `Ideal ℤ`, the bottom ideal `⊥` is a minimal prime ideal. -/
theorem isMinimalPrime_bot_ideal_int :
    IsMinimalPrime (⊥ : _root_.Order.Ideal (_root_.Ideal ℤ)) := by
  refine isMinimalPrime_bot ⟨_root_.Order.Ideal.isProper_principal_iff.mpr bot_ne_top,
    fun x y hxy ↦ ?_⟩
  rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal, le_bot_iff] at hxy
  rcases _root_.Ideal.mul_eq_bot.mp hxy with hx | hy
  · exact Or.inl (hx ▸ _root_.Order.Ideal.bot_mem _)
  · exact Or.inr (hy ▸ _root_.Order.Ideal.bot_mem _)

/-- In `ChainThreeNil`, the principal ideal `Order.Ideal.principal ChainThreeNil.mid` is a
minimal prime ideal (even though `⊥` is not prime). -/
theorem isMinimalPrime_principal_mid_chainThreeNil :
    IsMinimalPrime (_root_.Order.Ideal.principal ChainThreeNil.mid) := by
  let M : _root_.Order.Ideal ChainThreeNil := _root_.Order.Ideal.principal ChainThreeNil.mid
  have : M.IsProper := _root_.Order.Ideal.isProper_principal_iff.mpr (by decide)
  have hmax : M.IsMaximal := ⟨fun J hMJ ↦ by
    by_contra htop
    have htop_not : ChainThreeNil.top ∉ J := fun hmem ↦
      htop (Set.eq_univ_iff_forall.mpr fun x ↦ J.lower le_top hmem)
    have hJle : J ≤ M := fun x hx ↦ by
      cases x with
      | bot => exact _root_.Order.Ideal.mem_principal.mpr bot_le
      | mid => exact _root_.Order.Ideal.mem_principal_self
      | top => exact absurd hx htop_not
    exact hMJ.not_ge hJle⟩
  refine isMinimalPrime_iff.mpr ⟨PaperLib.Order.Ideal.IsMaximal.isMulPrime hmax,
    fun P' hP' hle ↦ le_antisymm hle (_root_.Order.Ideal.principal_le_iff.mpr ?_)⟩
  by_contra hmid
  have hbot : ChainThreeNil.mid * ChainThreeNil.mid ∈ P' := by
    change ChainThreeNil.bot ∈ P'; exact P'.bot_mem
  exact (hP'.2 hbot).elim hmid hmid

/-- In `ChainThreeNil`, the bottom ideal `⊥` is not a minimal prime ideal. -/
theorem not_isMinimalPrime_bot_chainThreeNil :
    ¬ IsMinimalPrime (⊥ : _root_.Order.Ideal ChainThreeNil) :=
  fun h ↦ not_isMulPrime_bot_chainThreeNil h.isMulPrime

/-- In `MultiplicativeLattice.OfFrame Bool`, the top ideal `⊤` is multiplicatively radical. -/
theorem isMulRadical_top_ofFrame_bool :
    IsMulRadical (⊤ : _root_.Order.Ideal (_root_.MultiplicativeLattice.OfFrame Bool)) :=
  isMulRadical_top

/-- In `Bool × Bool`, the bottom ideal `⊥` is not strongly irreducible. -/
theorem not_isStronglyIrred_bot_boolProd :
    ¬ IsStronglyIrred (⊥ : _root_.Order.Ideal (Bool × Bool)) := by
  intro hirr
  let J₁ : _root_.Order.Ideal (Bool × Bool) := _root_.Order.Ideal.principal (true, false)
  let J₂ : _root_.Order.Ideal (Bool × Bool) := _root_.Order.Ideal.principal (false, true)
  have hle : J₁ ⊓ J₂ ≤ (⊥ : _root_.Order.Ideal (Bool × Bool)) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := _root_.Order.Ideal.mem_inf.mp hab
    change (a, b) ≤ (true, false) at ha; change (a, b) ≤ (false, true) at hb
    change (a, b) ≤ (false, false); cases a <;> cases b <;> simp_all
  rcases hirr hle with h | h
  · exact (by decide : ¬ ((true, false) : Bool × Bool) ≤ (false, false))
      (_root_.Order.Ideal.mem_principal.mp (h _root_.Order.Ideal.mem_principal_self))
  · exact (by decide : ¬ ((false, true) : Bool × Bool) ≤ (false, false))
      (_root_.Order.Ideal.mem_principal.mp (h _root_.Order.Ideal.mem_principal_self))

/-- In `MultiplicativeLattice.OfFrame (Bool × Bool)`, the bottom ideal `⊥` is not strongly
irreducible. -/
theorem not_isStronglyIrred_bot_ofFrame_boolProd :
    ¬ IsStronglyIrred
      (⊥ : _root_.Order.Ideal (_root_.MultiplicativeLattice.OfFrame (Bool × Bool))) := by
  intro hirr
  let J₁ : _root_.Order.Ideal (_root_.MultiplicativeLattice.OfFrame (Bool × Bool)) :=
    _root_.Order.Ideal.principal (_root_.MultiplicativeLattice.OfFrame.toOfFrame (true, false))
  let J₂ : _root_.Order.Ideal (_root_.MultiplicativeLattice.OfFrame (Bool × Bool)) :=
    _root_.Order.Ideal.principal (_root_.MultiplicativeLattice.OfFrame.toOfFrame (false, true))
  have hle :
      J₁ ⊓ J₂ ≤ (⊥ : _root_.Order.Ideal (_root_.MultiplicativeLattice.OfFrame (Bool × Bool))) := by
    rintro ⟨⟨a, b⟩⟩ hx
    obtain ⟨hx1, hx2⟩ := _root_.Order.Ideal.mem_inf.mp hx
    change (a, b) ≤ (true, false) at hx1
    change (a, b) ≤ (false, true) at hx2
    rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal,
      ← _root_.MultiplicativeLattice.OfFrame.of_le_of,
      _root_.MultiplicativeLattice.OfFrame.of_bot]
    change (a, b) ≤ (false, false)
    cases a <;> cases b <;> simp_all
  rcases hirr hle with h | h
  · have hmem : _root_.MultiplicativeLattice.OfFrame.toOfFrame (true, false) ∈
        (⊥ : _root_.Order.Ideal (_root_.MultiplicativeLattice.OfFrame (Bool × Bool))) :=
      h _root_.Order.Ideal.mem_principal_self
    rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal,
      ← _root_.MultiplicativeLattice.OfFrame.of_le_of,
      _root_.MultiplicativeLattice.OfFrame.of_bot] at hmem
    exact (by decide : ¬ ((true, false) : Bool × Bool) ≤ (false, false)) hmem
  · have hmem : _root_.MultiplicativeLattice.OfFrame.toOfFrame (false, true) ∈
        (⊥ : _root_.Order.Ideal (_root_.MultiplicativeLattice.OfFrame (Bool × Bool))) :=
      h _root_.Order.Ideal.mem_principal_self
    rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal,
      ← _root_.MultiplicativeLattice.OfFrame.of_le_of,
      _root_.MultiplicativeLattice.OfFrame.of_bot] at hmem
    exact (by decide : ¬ ((false, true) : Bool × Bool) ≤ (false, false)) hmem

end Quantale

end PaperLib

end
