module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Rank

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Fintype.Perm
import TauCeti.Algebra.Group.Conj

/-!
# Bounded Conjugacy Classes, Relative Centralizer Indices, and Logarithmic Rank Bounds

This module develops the foundational theory of groups with bounded finite conjugacy classes
($n$-BFC and BFC groups), the BFC-number invariant, relative centralizer indices and iterated
Poincaré intersection bounds, logarithmic generating-rank and automorphism-order inequalities for
finite groups, logarithmic relative generation over finite-index subgroups, and the canonical open
centerless perfect BFC conjecture of Neumann and Vaughan-Lee (1977).

## Main declarations

- **$n$-BFC groups and closure properties**:
  `Group.IsNBFC`, `Group.isNBFC_iff`, `Group.isNBFC_iff_orbit`,
  `Group.isNBFC_iff_centralizer_index`, `Group.IsNBFC.finite_conjClass`,
  `Group.IsNBFC.ncard_conjClass_le`, `Group.IsNBFC.finite_conjClass_carrier`,
  `Group.IsNBFC.ncard_conjClass_carrier_le`, `Group.IsNBFC.finiteIndex_centralizer`,
  `Group.IsNBFC.index_centralizer_le`, `Group.not_isNBFC_zero`, `Group.IsNBFC.one_le`,
  `Group.IsNBFC.mono`, `Group.isNBFC_one_iff_isMulCommutative`,
  `Group.instIsNBFCOneOfIsMulCommutative`, `Group.IsNBFC.two_le_of_not_isMulCommutative`,
  `Group.IsNBFC.two_le_of_center_eq_bot`, `Group.isNBFC_natCard`, `MulEquiv.isNBFC_iff`,
  `Subgroup.instIsNBFC`, `QuotientGroup.instIsNBFC`, `Prod.instIsNBFC`.
- **Relative centralizer index and iterated Poincaré bounds**:
  `Subgroup.centralizerIndex`, `Subgroup.centralizerIndex_def`, `Subgroup.centralizerIndex_top`,
  `Subgroup.centralizerIndex_bot`, `Subgroup.centralizerIndex_one`,
  `Subgroup.instFiniteIndexCentralizerSubgroupOf`, `Subgroup.centralizerIndex_pos`,
  `Subgroup.centralizerIndex_le`, `Subgroup.finiteIndex_iInf_centralizer_finset`,
  `Subgroup.relIndex_iInf_centralizer_finset_le`, `Subgroup.finiteIndex_iInf_centralizer_range`,
  `Subgroup.relIndex_iInf_centralizer_range_le`, `Group.IsNBFC.finiteIndex_center`,
  `Group.IsNBFC.index_center_le_pow_rank`, `Group.IsNBFC.natCard_le_pow_rank_of_center_eq_bot`.
- **BFC groups and the BFC-number**:
  `Group.IsBFC`, `Group.isBFC_iff`, `Group.IsBFC.of_isNBFC`, `Group.instIsBFCOfFinite`,
  `Group.IsBFC.finiteIndex_centralizer`, `Group.bfcNumber`, `Group.bfcNumber_def`,
  `Group.isNBFC_bfcNumber`, `Group.instIsNBFCBfcNumber`, `Group.bfcNumber_le_iff`,
  `Group.ncard_conjClass_le_bfcNumber`, `Group.one_le_bfcNumber`, `Group.bfcNumber_eq_one_iff`,
  `Group.two_le_bfcNumber_of_not_isMulCommutative`, `Group.exists_ncard_conjClass_eq_bfcNumber`,
  `MulEquiv.bfcNumber_eq`, `Subgroup.instIsBFC`, `Subgroup.bfcNumber_le`,
  `QuotientGroup.instIsBFC`, `QuotientGroup.bfcNumber_le`, `Prod.instIsBFC`, `Prod.bfcNumber_le`.
- **Logarithmic rank, automorphism group order, and relative generation**:
  `Subgroup.exists_finset_sup_closure_eq_top_and_two_pow_le_index`,
  `Subgroup.exists_fin_sup_closure_eq_top_and_le_logb_index`,
  `Group.two_pow_rank_le_natCard`, `Group.rank_le_logb_natCard`,
  `MulAut.finite_of_finite`, `MulAut.natCard_le_pow_rank`, `MulAut.natCard_le_rpow_logb`,
  `MulAut.natCard_lt_pow_rank`, `MulAut.natCard_lt_rpow_logb`.
- **Non-degenerate benchmark witness and Neumann–Vaughan-Lee conjecture**:
  `Equiv.Perm.bfcNumber_fin_three`, `Group.NeumannVaughanLeeConjecture`,
  `Group.neumannVaughanLeeConjecture_def`, `Group.neumannVaughanLeeConjecture_iff`,
  `Group.neumannVaughanLeeConjecture_iff_isNBFC`, `Group.neumannVaughanLeeConjecture_univ_iff`,
  `Group.natCard_le_bfcNumber_sq_of_neumannVaughanLee`,
  `Group.natCard_le_sq_of_neumannVaughanLee`, `Group.natCard_le_bfcNumber_sq_of_subsingleton`.

## References

* Ilya Gorshkov, *On the order of a finite group with trivial centre and bounded conjugacy
  classes*, arXiv:2609.31387 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. $n$-BFC Groups and Closure Properties -/

namespace Group

/-- A group $G$ is an *$n$-BFC group* if every conjugacy class in $G$ is finite and has
cardinality at most $n$. -/
class IsNBFC (G : Type*) [Group G] (n : ℕ) : Prop where
  /-- Every conjugacy class of $G$ is finite and has cardinality at most $n$. -/
  conjClass_finite_and_ncard_le (g : G) :
    (ConjClasses.mk g).carrier.Finite ∧ (ConjClasses.mk g).carrier.ncard ≤ n

section IsNBFC

variable {G : Type*} [Group G] {m n : ℕ}

/-- Defining characterization of `Group.IsNBFC` in terms of conjugacy class finiteness and size.

Not tagged `@[simp]`: `Group.not_isNBFC_zero` and `Group.isNBFC_one_iff_isMulCommutative` simplify
`Group.IsNBFC G 0` and `Group.IsNBFC G 1`, and `Group.bfcNumber_le_iff` normalizes to
`Group.IsNBFC G n`. -/
@[grind =]
theorem isNBFC_iff :
    Group.IsNBFC G n ↔
      ∀ g : G, (ConjClasses.mk g).carrier.Finite ∧ (ConjClasses.mk g).carrier.ncard ≤ n :=
  ⟨fun h ↦ h.conjClass_finite_and_ncard_le, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Group.IsNBFC` in terms of conjugation-action orbits `ConjAct G`. -/
theorem isNBFC_iff_orbit :
    Group.IsNBFC G n ↔
      ∀ g : G, (MulAction.orbit (ConjAct G) g).Finite ∧
        Nat.card ↥(MulAction.orbit (ConjAct G) g) ≤ n := by
  rw [isNBFC_iff]
  refine forall_congr' fun g ↦ ?_
  rw [ConjAct.orbit_eq_carrier_conjClasses, Nat.card_coe_set_eq]

/-- Characterization of `Group.IsNBFC` via finite index and index bound of element centralizers. -/
theorem isNBFC_iff_centralizer_index :
    Group.IsNBFC G n ↔
      ∀ g : G, (Subgroup.centralizer ({g} : Set G)).FiniteIndex ∧
        (Subgroup.centralizer ({g} : Set G)).index ≤ n := by
  rw [isNBFC_iff]
  refine forall_congr' fun g ↦ ?_
  have hne : (ConjClasses.mk g).carrier.Nonempty := ⟨g, ConjClasses.mem_carrier_mk⟩
  rw [Subgroup.finiteIndex_iff, ← ConjClasses.ncard_carrier_mk]
  exact and_congr_left'
    ⟨fun hfin ↦ ((Set.ncard_pos hfin).mpr hne).ne',
      fun hncard ↦ Set.finite_of_ncard_ne_zero hncard⟩

namespace IsNBFC

/-- In an $n$-BFC group, the conjugacy class of any element $g$ is finite. -/
theorem finite_conjClass [Group.IsNBFC G n] (g : G) : (ConjClasses.mk g).carrier.Finite :=
  (conjClass_finite_and_ncard_le (n := n) g).1

/-- In an $n$-BFC group, the conjugacy class of any element $g$ has size at most $n$. -/
theorem ncard_conjClass_le [Group.IsNBFC G n] (g : G) : (ConjClasses.mk g).carrier.ncard ≤ n :=
  (conjClass_finite_and_ncard_le g).2

/-- In an $n$-BFC group, every conjugacy class has finite carrier. -/
theorem finite_conjClass_carrier [Group.IsNBFC G n] (c : ConjClasses G) : c.carrier.Finite := by
  obtain ⟨g, rfl⟩ := c.exists_rep
  exact finite_conjClass (n := n) g

/-- In an $n$-BFC group, every conjugacy class carrier has cardinality at most $n$. -/
theorem ncard_conjClass_carrier_le [Group.IsNBFC G n] (c : ConjClasses G) :
    c.carrier.ncard ≤ n := by
  obtain ⟨g, rfl⟩ := c.exists_rep
  exact ncard_conjClass_le g

/-- In an $n$-BFC group, the centralizer of every element has finite index in $G$. -/
theorem finiteIndex_centralizer [Group.IsNBFC G n] (g : G) :
    (Subgroup.centralizer ({g} : Set G)).FiniteIndex :=
  (isNBFC_iff_centralizer_index.mp ‹Group.IsNBFC G n› g).1

/-- In an $n$-BFC group, the index of the centralizer of any element $g$ is at most $n$. -/
theorem index_centralizer_le [Group.IsNBFC G n] (g : G) :
    (Subgroup.centralizer ({g} : Set G)).index ≤ n :=
  (isNBFC_iff_centralizer_index.mp ‹Group.IsNBFC G n› g).2

end IsNBFC

variable (G) in
/-- No group is $0$-BFC, since the conjugacy class of $1$ has cardinality $1$. -/
@[simp]
theorem not_isNBFC_zero : ¬ Group.IsNBFC G 0 := by
  intro h
  have hle := h.ncard_conjClass_le (1 : G)
  rw [ConjClasses.ncard_carrier_mk_of_mem_center (Submonoid.one_mem _)] at hle
  omega

/-- Every $n$-BFC group satisfies $1 \le n$. -/
theorem IsNBFC.one_le [Group.IsNBFC G n] : 1 ≤ n := by
  refine Nat.one_le_iff_ne_zero.mpr ?_
  rintro rfl
  exact not_isNBFC_zero G ‹_›

/-- Monotonicity of `Group.IsNBFC` in the bound $n$. -/
theorem IsNBFC.mono (hmn : m ≤ n) (h : Group.IsNBFC G m) : Group.IsNBFC G n :=
  ⟨fun g ↦ ⟨(h.conjClass_finite_and_ncard_le g).1, (h.conjClass_finite_and_ncard_le g).2.trans hmn⟩⟩

/-- A group is $1$-BFC if and only if it is commutative. -/
@[simp, grind =]
theorem isNBFC_one_iff_isMulCommutative : Group.IsNBFC G 1 ↔ IsMulCommutative G := by
  rw [isNBFC_iff_centralizer_index, ← Subgroup.center_eq_top_iff, Subgroup.eq_top_iff']
  refine forall_congr' fun g ↦ ?_
  have hcent : Subgroup.centralizer ({g} : Set G) = ⊤ ↔ g ∈ Subgroup.center G := by
    rw [Subgroup.centralizer_eq_top_iff_subset, Set.singleton_subset_iff, SetLike.mem_coe]
  rw [← hcent, ← Subgroup.index_eq_one]
  refine ⟨fun ⟨hfi, hle⟩ ↦ ?_, fun h1 ↦ ⟨⟨by omega⟩, by omega⟩⟩
  have hpos : 0 < (Subgroup.centralizer ({g} : Set G)).index := hfi.index_ne_zero.pos
  omega

variable (G) in
/-- Every commutative group is $1$-BFC. -/
instance instIsNBFCOneOfIsMulCommutative [IsMulCommutative G] : Group.IsNBFC G 1 :=
  isNBFC_one_iff_isMulCommutative.mpr ‹_›

/-- Every non-abelian $n$-BFC group satisfies $2 \le n$. -/
theorem IsNBFC.two_le_of_not_isMulCommutative [Group.IsNBFC G n] (hnc : ¬ IsMulCommutative G) :
    2 ≤ n := by
  have h1 : 1 ≤ n := IsNBFC.one_le (G := G)
  have hne1 : n ≠ 1 := by
    rintro rfl
    exact hnc (isNBFC_one_iff_isMulCommutative.mp ‹_›)
  omega

end IsNBFC

/-- Every nontrivial centerless $n$-BFC group satisfies $2 \le n$. -/
theorem IsNBFC.two_le_of_center_eq_bot {G : Type*} [Group G] [Nontrivial G] {n : ℕ}
    [Group.IsNBFC G n] (hz : Subgroup.center G = ⊥) : 2 ≤ n := by
  refine IsNBFC.two_le_of_not_isMulCommutative (G := G) fun hc ↦ ?_
  exact bot_ne_top (hz.symm.trans (Subgroup.center_eq_top_iff.mpr hc))

/-- Every finite group $G$ is $|G|$-BFC. -/
theorem isNBFC_natCard (G : Type*) [Group G] [Finite G] : Group.IsNBFC G (Nat.card G) := by
  refine ⟨fun g ↦ ⟨Set.toFinite _, ?_⟩⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (Set.ncard_univ G)

end Group

section ClosureProperties

private lemma mulEquiv_isNBFC_imp {G H : Type*} [Group G] [Group H] (e : G ≃* H) {n : ℕ}
    (hG : Group.IsNBFC G n) : Group.IsNBFC H n := by
  refine ⟨fun y ↦ ?_⟩
  have himg : (ConjClasses.mk y).carrier = e '' (ConjClasses.mk (e.symm y)).carrier := by
    ext z
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, Set.mem_image]
    refine ⟨fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩, ?_⟩
    · rwa [← e.isConj_apply_iff, e.apply_symm_apply, e.apply_symm_apply]
    · rintro ⟨x, hx, rfl⟩
      rw [← e.isConj_apply_iff, e.apply_symm_apply] at hx
      exact hx
  rw [himg]
  exact ⟨(hG.finite_conjClass (e.symm y)).image e,
    (Set.ncard_image_of_injective _ e.injective).trans_le (hG.ncard_conjClass_le (e.symm y))⟩

/-- Multiplicative equivalences preserve and reflect the $n$-BFC property. -/
theorem MulEquiv.isNBFC_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) {n : ℕ} :
    Group.IsNBFC G n ↔ Group.IsNBFC H n :=
  ⟨mulEquiv_isNBFC_imp e, mulEquiv_isNBFC_imp e.symm⟩

/-- Every subgroup of an $n$-BFC group is $n$-BFC. -/
instance Subgroup.instIsNBFC {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n] (H : Subgroup G) :
    Group.IsNBFC H n := by
  refine ⟨fun x ↦ ?_⟩
  have hsub : Subtype.val '' (ConjClasses.mk x).carrier ⊆ (ConjClasses.mk (x : G)).carrier := by
    rintro _ ⟨y, hy, rfl⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hy ⊢
    exact H.subtype.map_isConj hy
  have hfinG : (ConjClasses.mk (x : G)).carrier.Finite := Group.IsNBFC.finite_conjClass (n := n) _
  have hfinH : (ConjClasses.mk x).carrier.Finite :=
    (hfinG.subset hsub).of_finite_image Subtype.coe_injective.injOn
  refine ⟨hfinH, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.coe_injective]
  exact (Set.ncard_le_ncard hsub hfinG).trans (Group.IsNBFC.ncard_conjClass_le _)

/-- Every quotient of an $n$-BFC group by a normal subgroup is $n$-BFC. -/
instance QuotientGroup.instIsNBFC {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n]
    (N : Subgroup G) [N.Normal] : Group.IsNBFC (G ⧸ N) n := by
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  have hsub :
      (ConjClasses.mk (QuotientGroup.mk' N g)).carrier ⊆
        QuotientGroup.mk' N '' (ConjClasses.mk g).carrier := by
    intro y hy
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      isConj_iff] at hy
    obtain ⟨cbar, rfl⟩ := hy
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective N cbar
    refine ⟨c * g * c⁻¹, ?_, by simp⟩
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      isConj_iff]
    exact ⟨c, rfl⟩
  have hfinG : (ConjClasses.mk g).carrier.Finite := Group.IsNBFC.finite_conjClass (n := n) g
  have hfinImg : (QuotientGroup.mk' N '' (ConjClasses.mk g).carrier).Finite := hfinG.image _
  refine ⟨hfinImg.subset hsub, ?_⟩
  exact (Set.ncard_le_ncard hsub hfinImg).trans
    ((Set.ncard_image_le hfinG).trans (Group.IsNBFC.ncard_conjClass_le g))

/-- The direct product of an $m$-BFC group and an $n$-BFC group is $(m \cdot n)$-BFC. -/
instance Prod.instIsNBFC {G H : Type*} [Group G] [Group H] {m n : ℕ}
    [Group.IsNBFC G m] [Group.IsNBFC H n] : Group.IsNBFC (G × H) (m * n) := by
  refine ⟨fun p ↦ ?_⟩
  have hprod :
      (ConjClasses.mk p).carrier =
        (ConjClasses.mk p.1).carrier ×ˢ (ConjClasses.mk p.2).carrier := by
    ext ⟨x, y⟩
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
      Set.mem_prod, Prod.exists, Prod.mk_mul_mk, Prod.inv_mk]
    constructor
    · rintro ⟨a, b, hab⟩
      exact ⟨⟨a, congrArg Prod.fst hab⟩, ⟨b, congrArg Prod.snd hab⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨a, b, Prod.ext ha hb⟩
  rw [hprod]
  have hf1 : (ConjClasses.mk p.1).carrier.Finite := Group.IsNBFC.finite_conjClass (n := m) p.1
  have hf2 : (ConjClasses.mk p.2).carrier.Finite := Group.IsNBFC.finite_conjClass (n := n) p.2
  refine ⟨hf1.prod hf2, ?_⟩
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul (Group.IsNBFC.ncard_conjClass_le p.1) (Group.IsNBFC.ncard_conjClass_le p.2)

end ClosureProperties

/-! ### 2. Relative Centralizer Index and Iterated Poincaré Bounds -/

namespace Subgroup

section CentralizerIndex

variable {G : Type*} [Group G]

/-- The relative index $[H : C_H(g)]$ of the centralizer of $g \in G$ in a subgroup $H \le G$. -/
noncomputable def centralizerIndex (H : Subgroup G) (g : G) : ℕ :=
  (Subgroup.centralizer ({g} : Set G)).relIndex H

/-- Unfolding identity for `Subgroup.centralizerIndex`. -/
theorem centralizerIndex_def (H : Subgroup G) (g : G) :
    H.centralizerIndex g = (Subgroup.centralizer ({g} : Set G)).relIndex H := by
  rw [centralizerIndex]

/-- On the ambient group $\top$, `centralizerIndex` recovers $[G : C_G(g)]$. -/
@[simp, grind =]
theorem centralizerIndex_top (g : G) :
    (⊤ : Subgroup G).centralizerIndex g = (Subgroup.centralizer ({g} : Set G)).index := by
  rw [centralizerIndex_def, relIndex_top_right]

/-- On the trivial subgroup $\bot$, `centralizerIndex` equals $1$. -/
@[simp, grind =]
theorem centralizerIndex_bot (g : G) : (⊥ : Subgroup G).centralizerIndex g = 1 := by
  rw [centralizerIndex_def, relIndex_bot_right]

/-- At the identity element $1 \in G$, `centralizerIndex` equals $1$ for every subgroup $H$. -/
@[simp, grind =]
theorem centralizerIndex_one (H : Subgroup G) : H.centralizerIndex (1 : G) = 1 := by
  have htop : Subgroup.centralizer ({(1 : G)} : Set G) = ⊤ :=
    centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr (Subgroup.one_mem _))
  rw [centralizerIndex_def, htop, relIndex_top_left]

/-- In an $n$-BFC group, $C_H(g) = C_G(g) \cap H$ has finite index in $H$ for every $H \le G$. -/
theorem instFiniteIndexCentralizerSubgroupOf {n : ℕ} [Group.IsNBFC G n]
    (H : Subgroup G) (g : G) :
    ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).FiniteIndex :=
  have : (Subgroup.centralizer ({g} : Set G)).FiniteIndex :=
    Group.IsNBFC.finiteIndex_centralizer (n := n) g
  inferInstance

/-- In an $n$-BFC group, the relative centralizer index $[H : C_H(g)]$ is strictly positive. -/
theorem centralizerIndex_pos {n : ℕ} [Group.IsNBFC G n] (H : Subgroup G) (g : G) :
    0 < H.centralizerIndex g := by
  rw [centralizerIndex_def, relIndex]
  have : ((Subgroup.centralizer ({g} : Set G)).subgroupOf H).FiniteIndex :=
    instFiniteIndexCentralizerSubgroupOf (n := n) H g
  exact index_pos

/-- In an $n$-BFC group, the relative centralizer index $[H : C_H(g)]$ is at most $n$. -/
theorem centralizerIndex_le {n : ℕ} [Group.IsNBFC G n] (H : Subgroup G) (g : G) :
    H.centralizerIndex g ≤ n := by
  rw [centralizerIndex_def]
  have hfi : (Subgroup.centralizer ({g} : Set G)).FiniteIndex :=
    Group.IsNBFC.finiteIndex_centralizer (n := n) g
  have hne : (Subgroup.centralizer ({g} : Set G)).relIndex ⊤ ≠ 0 := by
    rw [relIndex_top_right]
    exact hfi.index_ne_zero
  exact (relIndex_le_of_le_right le_top hne).trans
    ((relIndex_top_right _).trans_le (Group.IsNBFC.index_centralizer_le g))

/-- **Iterated Poincaré finiteness (finset form)**: in an $n$-BFC group, the intersection of
centralizers over any finite subset $S \subseteq G$ has finite relative index in any $H \le G$. -/
theorem finiteIndex_iInf_centralizer_finset {n : ℕ} [Group.IsNBFC G n]
    (H : Subgroup G) (S : Finset G) :
    ((⨅ x ∈ S, Subgroup.centralizer ({x} : Set G)).subgroupOf H).FiniteIndex := by
  have : (⨅ x ∈ S, Subgroup.centralizer ({x} : Set G)).FiniteIndex :=
    finiteIndex_iInf' _ fun x _ ↦ Group.IsNBFC.finiteIndex_centralizer (n := n) x
  infer_instance

/-- **Iterated Poincaré bound (finset form)**: in an $n$-BFC group, for any subgroup $H \le G$ and
finite subset $S \subseteq G$, $[H : \bigcap_{x \in S} C_H(x)] \le n^{|S|}$. -/
theorem relIndex_iInf_centralizer_finset_le {n : ℕ} [Group.IsNBFC G n]
    (H : Subgroup G) (S : Finset G) :
    (⨅ x ∈ S, Subgroup.centralizer ({x} : Set G)).relIndex H ≤ n ^ S.card := by
  rw [iInf_subtype']
  calc (⨅ x : ↥S, Subgroup.centralizer ({(x : G)} : Set G)).relIndex H
      ≤ ∏ x : ↥S, (Subgroup.centralizer ({(x : G)} : Set G)).relIndex H :=
        relIndex_iInf_le (L := H) _
    _ ≤ ∏ _x : ↥S, n :=
        Finset.prod_le_prod fun x _ ↦
          (H.centralizerIndex_def x.val).symm.trans_le (H.centralizerIndex_le x.val)
    _ = n ^ S.card := by simp

/-- **Iterated Poincaré finiteness (indexed tuple form)**: in an $n$-BFC group, the intersection of
centralizers of $r$ elements has finite relative index in any subgroup $H \le G$. -/
theorem finiteIndex_iInf_centralizer_range {n : ℕ} [Group.IsNBFC G n]
    (H : Subgroup G) {r : ℕ} (x : Fin r → G) :
    ((⨅ i : Fin r, Subgroup.centralizer ({x i} : Set G)).subgroupOf H).FiniteIndex := by
  have : (⨅ i : Fin r, Subgroup.centralizer ({x i} : Set G)).FiniteIndex :=
    finiteIndex_iInf fun i ↦ Group.IsNBFC.finiteIndex_centralizer (n := n) (x i)
  infer_instance

/-- **Iterated Poincaré bound (indexed tuple form)**: in an $n$-BFC group, for any subgroup
$H \le G$ and family $x : \mathrm{Fin}\, r \to G$,
$[H : \bigcap_{i < r} C_H(x_i)] \le n^r$. -/
theorem relIndex_iInf_centralizer_range_le {n : ℕ} [Group.IsNBFC G n]
    (H : Subgroup G) {r : ℕ} (x : Fin r → G) :
    (⨅ i : Fin r, Subgroup.centralizer ({x i} : Set G)).relIndex H ≤ n ^ r := by
  calc (⨅ i : Fin r, Subgroup.centralizer ({x i} : Set G)).relIndex H
      ≤ ∏ i : Fin r, (Subgroup.centralizer ({x i} : Set G)).relIndex H :=
        relIndex_iInf_le (L := H) _
    _ ≤ ∏ _i : Fin r, n :=
        Finset.prod_le_prod fun i _ ↦
          (H.centralizerIndex_def (x i)).symm.trans_le (H.centralizerIndex_le (x i))
    _ = n ^ r := by simp

end CentralizerIndex

end Subgroup

namespace Group.IsNBFC

/-- In a finitely generated $n$-BFC group $G$, the center $Z(G)$ has finite index in $G$. -/
theorem finiteIndex_center {G : Type*} [Group G] [Group.FG G] {n : ℕ} [Group.IsNBFC G n] :
    (Subgroup.center G).FiniteIndex := by
  obtain ⟨S, -, hS⟩ := Group.rank_spec G
  rw [Subgroup.center_eq_iInf hS]
  exact Subgroup.finiteIndex_iInf' _ fun g _ ↦ finiteIndex_centralizer (n := n) g

/-- In a finitely generated $n$-BFC group $G$, $[G : Z(G)] \le n^{\mathrm{rank}(G)}$. -/
theorem index_center_le_pow_rank {G : Type*} [Group G] [Group.FG G] {n : ℕ} [Group.IsNBFC G n] :
    (Subgroup.center G).index ≤ n ^ Group.rank G := by
  obtain ⟨S, hcard, hS⟩ := Group.rank_spec G
  rw [← Subgroup.relIndex_top_right (Subgroup.center G), Subgroup.center_eq_iInf hS, ← hcard]
  simpa only [Finset.mem_coe] using Subgroup.relIndex_iInf_centralizer_finset_le (n := n) ⊤ S

/-- Every finite centerless $n$-BFC group $G$ has order $|G| \le n^{\mathrm{rank}(G)}$. -/
theorem natCard_le_pow_rank_of_center_eq_bot {G : Type*} [Group G] [Finite G] {n : ℕ}
    [Group.IsNBFC G n] (hz : Subgroup.center G = ⊥) :
    Nat.card G ≤ n ^ Group.rank G := by
  rw [← Subgroup.index_bot, ← hz]
  exact index_center_le_pow_rank

end Group.IsNBFC

/-! ### 3. BFC Groups and the BFC-Number -/

namespace Group

/-- A group $G$ is a *BFC group* if there exists $n \in \mathbb{N}$ such that every conjugacy
class in $G$ is finite of size at most $n$. -/
class IsBFC (G : Type*) [Group G] : Prop where
  /-- Existence of a uniform finite bound $n$ on conjugacy class sizes in $G$. -/
  exists_isNBFC : ∃ n : ℕ, Group.IsNBFC G n

/-- Defining characterization of `Group.IsBFC`. -/
@[simp, grind =]
theorem isBFC_iff {G : Type*} [Group G] : Group.IsBFC G ↔ ∃ n : ℕ, Group.IsNBFC G n :=
  ⟨fun h ↦ h.exists_isNBFC, fun h ↦ ⟨h⟩⟩

/-- Any $n$-BFC group is a BFC group. -/
theorem IsBFC.of_isNBFC {G : Type*} [Group G] {n : ℕ} [Group.IsNBFC G n] : Group.IsBFC G :=
  ⟨⟨n, ‹_›⟩⟩

/-- Every finite group is a BFC group. -/
instance instIsBFCOfFinite (G : Type*) [Group G] [Finite G] : Group.IsBFC G :=
  ⟨⟨Nat.card G, isNBFC_natCard G⟩⟩

/-- In a BFC group, the centralizer of every element has finite index in $G$. -/
theorem IsBFC.finiteIndex_centralizer {G : Type*} [Group G] [Group.IsBFC G] (g : G) :
    (Subgroup.centralizer ({g} : Set G)).FiniteIndex := by
  obtain ⟨n, hn⟩ := IsBFC.exists_isNBFC (G := G)
  exact hn.finiteIndex_centralizer g

/-- The *BFC-number* of a group $G$ is the minimum $n \in \mathbb{N}$ such that $G$ is $n$-BFC,
or $0$ if $G$ is not a BFC group. -/
noncomputable def bfcNumber (G : Type*) [Group G] : ℕ :=
  @dite _ (∃ n : ℕ, Group.IsNBFC G n) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Unfolding identity for `Group.bfcNumber`. -/
theorem bfcNumber_def (G : Type*) [Group G] :
    Group.bfcNumber G =
      @dite _ (∃ n : ℕ, Group.IsNBFC G n) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  rw [bfcNumber]

/-- Every BFC group $G$ is `(Group.bfcNumber G)`-BFC. -/
theorem isNBFC_bfcNumber (G : Type*) [Group G] [Group.IsBFC G] :
    Group.IsNBFC G (Group.bfcNumber G) := by
  simp only [bfcNumber_def, IsBFC.exists_isNBFC, ↓reduceDIte]
  exact @Nat.find_spec _ (Classical.decPred _) IsBFC.exists_isNBFC

/-- Canonical `Group.IsNBFC` instance at `Group.bfcNumber G` for a BFC group $G$. -/
instance instIsNBFCBfcNumber (G : Type*) [Group G] [Group.IsBFC G] :
    Group.IsNBFC G (Group.bfcNumber G) :=
  isNBFC_bfcNumber G

/-- For a BFC group $G$, `Group.bfcNumber G ≤ n` holds if and only if $G$ is $n$-BFC. -/
@[simp, grind =]
theorem bfcNumber_le_iff {G : Type*} [Group G] [Group.IsBFC G] {n : ℕ} :
    Group.bfcNumber G ≤ n ↔ Group.IsNBFC G n := by
  refine ⟨fun hle ↦ IsNBFC.mono hle (isNBFC_bfcNumber G), fun hn ↦ ?_⟩
  simp only [bfcNumber_def, IsBFC.exists_isNBFC, ↓reduceDIte]
  exact @Nat.find_le _ _ (Classical.decPred _) IsBFC.exists_isNBFC hn

/-- In a BFC group $G$, every conjugacy class has cardinality at most `Group.bfcNumber G`. -/
theorem ncard_conjClass_le_bfcNumber {G : Type*} [Group G] [Group.IsBFC G] (g : G) :
    (ConjClasses.mk g).carrier.ncard ≤ Group.bfcNumber G :=
  IsNBFC.ncard_conjClass_le g

/-- For every BFC group $G$, `1 ≤ Group.bfcNumber G`. -/
theorem one_le_bfcNumber (G : Type*) [Group G] [Group.IsBFC G] : 1 ≤ Group.bfcNumber G :=
  IsNBFC.one_le (G := G)

/-- A BFC group has BFC-number $1$ if and only if it is commutative. -/
@[simp]
theorem bfcNumber_eq_one_iff {G : Type*} [Group G] [Group.IsBFC G] :
    Group.bfcNumber G = 1 ↔ IsMulCommutative G := by
  have h1 : 1 ≤ Group.bfcNumber G := one_le_bfcNumber G
  rw [show (Group.bfcNumber G = 1 ↔ Group.bfcNumber G ≤ 1) by omega, bfcNumber_le_iff,
    isNBFC_one_iff_isMulCommutative]

/-- Every non-abelian BFC group satisfies `2 ≤ Group.bfcNumber G`. -/
theorem two_le_bfcNumber_of_not_isMulCommutative {G : Type*} [Group G] [Group.IsBFC G]
    (hnc : ¬ IsMulCommutative G) : 2 ≤ Group.bfcNumber G :=
  IsNBFC.two_le_of_not_isMulCommutative hnc

/-- Every BFC group $G$ has an element whose conjugacy class has size `Group.bfcNumber G`. -/
theorem exists_ncard_conjClass_eq_bfcNumber (G : Type*) [Group G] [Group.IsBFC G] :
    ∃ g : G, (ConjClasses.mk g).carrier.ncard = Group.bfcNumber G := by
  have hb : 1 ≤ Group.bfcNumber G := one_le_bfcNumber G
  have hnot : ¬ Group.IsNBFC G (Group.bfcNumber G - 1) := by
    rw [← bfcNumber_le_iff]
    omega
  rw [isNBFC_iff] at hnot
  push Not at hnot
  obtain ⟨g, hg⟩ := hnot
  have hlt : Group.bfcNumber G - 1 < (ConjClasses.mk g).carrier.ncard :=
    hg (IsNBFC.finite_conjClass (n := Group.bfcNumber G) g)
  have hle : (ConjClasses.mk g).carrier.ncard ≤ Group.bfcNumber G :=
    ncard_conjClass_le_bfcNumber g
  exact ⟨g, by omega⟩

end Group

/-- Multiplicative equivalences preserve `Group.bfcNumber` unconditionally. -/
theorem MulEquiv.bfcNumber_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.bfcNumber G = Group.bfcNumber H := by
  classical
  by_cases hG : Group.IsBFC G
  · have hH : Group.IsBFC H := by
      obtain ⟨n, hn⟩ := hG.exists_isNBFC
      exact ⟨⟨n, (e.isNBFC_iff).mp hn⟩⟩
    refine le_antisymm ?_ ?_
    · exact Group.bfcNumber_le_iff.mpr ((e.isNBFC_iff).mpr (Group.isNBFC_bfcNumber H))
    · exact Group.bfcNumber_le_iff.mpr ((e.isNBFC_iff).mp (Group.isNBFC_bfcNumber G))
  · have hG' : ¬ ∃ n : ℕ, Group.IsNBFC G n := fun h ↦ hG ⟨h⟩
    have hH' : ¬ ∃ n : ℕ, Group.IsNBFC H n := fun ⟨n, hn⟩ ↦ hG' ⟨n, (e.isNBFC_iff).mpr hn⟩
    simp only [Group.bfcNumber_def, hG', hH', ↓reduceDIte]

/-- Every subgroup of a BFC group is a BFC group. -/
instance Subgroup.instIsBFC {G : Type*} [Group G] [Group.IsBFC G] (H : Subgroup G) :
    Group.IsBFC H :=
  Group.IsBFC.of_isNBFC (n := Group.bfcNumber G)

/-- Monotonicity of `Group.bfcNumber` on subgroups: $\mathrm{bfc}(H) \le \mathrm{bfc}(G)$. -/
theorem Subgroup.bfcNumber_le {G : Type*} [Group G] [Group.IsBFC G] (H : Subgroup G) :
    Group.bfcNumber H ≤ Group.bfcNumber G :=
  Group.bfcNumber_le_iff.mpr inferInstance

/-- Every quotient of a BFC group by a normal subgroup is a BFC group. -/
instance QuotientGroup.instIsBFC {G : Type*} [Group G] [Group.IsBFC G]
    (N : Subgroup G) [N.Normal] : Group.IsBFC (G ⧸ N) :=
  Group.IsBFC.of_isNBFC (n := Group.bfcNumber G)

/-- Monotonicity of `Group.bfcNumber` on quotients: $\mathrm{bfc}(G / N) \le \mathrm{bfc}(G)$. -/
theorem QuotientGroup.bfcNumber_le {G : Type*} [Group G] [Group.IsBFC G]
    (N : Subgroup G) [N.Normal] : Group.bfcNumber (G ⧸ N) ≤ Group.bfcNumber G :=
  Group.bfcNumber_le_iff.mpr inferInstance

/-- The direct product of two BFC groups is a BFC group. -/
instance Prod.instIsBFC {G H : Type*} [Group G] [Group H] [Group.IsBFC G] [Group.IsBFC H] :
    Group.IsBFC (G × H) :=
  Group.IsBFC.of_isNBFC (n := Group.bfcNumber G * Group.bfcNumber H)

/-- Submultiplicativity of `Group.bfcNumber` on direct products. -/
theorem Prod.bfcNumber_le {G H : Type*} [Group G] [Group H] [Group.IsBFC G] [Group.IsBFC H] :
    Group.bfcNumber (G × H) ≤ Group.bfcNumber G * Group.bfcNumber H :=
  Group.bfcNumber_le_iff.mpr inferInstance

/-! ### 4. Logarithmic Rank, Automorphism Group Order, and Relative Subgroup Generation -/

namespace Subgroup

private lemma exists_finset_sup_closure_aux {C : Type*} [Group C] :
    ∀ (m : ℕ) (H : Subgroup C) [H.FiniteIndex], H.index ≤ m →
      ∃ S : Finset C, 2 ^ S.card ≤ H.index ∧ H ⊔ Subgroup.closure (S : Set C) = ⊤
  | m, H, _, hm => by
    classical
    by_cases htop : H = ⊤
    · refine ⟨∅, ?_, by simp [htop]⟩
      simp [htop]
    · have hnotall : ¬ ∀ x : C, x ∈ H := fun hall ↦ htop ((Subgroup.eq_top_iff' H).mpr hall)
      push Not at hnotall
      obtain ⟨x, hx⟩ := hnotall
      let K : Subgroup C := H ⊔ Subgroup.closure ({x} : Set C)
      have hHK_le : H ≤ K := le_sup_left
      have hRK_le : Subgroup.closure ({x} : Set C) ≤ K := le_sup_right
      have hxK : x ∈ K := hRK_le (Subgroup.subset_closure (Set.mem_singleton x))
      have hHK_lt : H < K := lt_of_le_not_ge hHK_le fun hKH ↦ hx (hKH hxK)
      have hK_fi : K.FiniteIndex := Subgroup.finiteIndex_of_le hHK_le
      have hsub_ne_top : H.subgroupOf K ≠ ⊤ := by
        rw [Ne, Subgroup.subgroupOf_eq_top]
        exact hHK_lt.not_ge
      have hrel_gt : 1 < H.relIndex K := Subgroup.one_lt_index_of_ne_top hsub_ne_top
      have hK_lt : K.index < H.index := Subgroup.index_strictAnti hHK_lt
      match m with
      | 0 =>
        have hpos : 0 < H.index := H.index_pos
        omega
      | m' + 1 =>
        obtain ⟨T, hTpow, hTsup⟩ :=
          exists_finset_sup_closure_aux m' K (by omega)
        refine ⟨insert x T, ?_, ?_⟩
        · calc 2 ^ (insert x T).card
              ≤ 2 ^ (T.card + 1) :=
                Nat.pow_le_pow_right Nat.zero_lt_two (Finset.card_insert_le x T)
            _ = 2 * 2 ^ T.card := pow_succ' 2 T.card
            _ ≤ H.relIndex K * K.index := Nat.mul_le_mul hrel_gt hTpow
            _ = H.index := Subgroup.relIndex_mul_index hHK_le
        · rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← sup_assoc]
          exact hTsup

/-- **Relative subgroup generation (power form)**: for any finite-index subgroup $H \le C$, there
exists a finite subset $S \subseteq C$ with $2^{|S|} \le [C : H]$ and $\langle H, S \rangle = C$. -/
theorem exists_finset_sup_closure_eq_top_and_two_pow_le_index {C : Type*} [Group C]
    (H : Subgroup C) [H.FiniteIndex] :
    ∃ S : Finset C, 2 ^ S.card ≤ H.index ∧ H ⊔ Subgroup.closure (S : Set C) = ⊤ :=
  exists_finset_sup_closure_aux H.index H le_rfl

/-- **Relative subgroup generation (logarithmic tuple form)**: for any finite-index subgroup
$H \le C$, there exist $s \in \mathbb{N}$ with $s \le \log_2 [C : H]$ and
$c : \mathrm{Fin}\, s \to C$ such that $\langle H, \mathrm{range}(c) \rangle = C$. -/
theorem exists_fin_sup_closure_eq_top_and_le_logb_index {C : Type*} [Group C]
    (H : Subgroup C) [H.FiniteIndex] :
    ∃ (s : ℕ) (c : Fin s → C),
      (s : ℝ) ≤ Real.logb 2 (H.index : ℝ) ∧ H ⊔ Subgroup.closure (Set.range c) = ⊤ := by
  obtain ⟨S, hpow, hsup⟩ := H.exists_finset_sup_closure_eq_top_and_two_pow_le_index
  refine ⟨S.card, fun i ↦ (S.equivFin.symm i : C), ?_, ?_⟩
  · rw [Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.mpr H.index_pos), Real.rpow_natCast]
    exact_mod_cast hpow
  · have hrng : Set.range (fun i : Fin S.card ↦ (S.equivFin.symm i : C)) = (S : Set C) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (S.equivFin.symm i).property,
        fun hx ↦ ⟨S.equivFin ⟨x, hx⟩, by simp⟩⟩
    rwa [hrng]

end Subgroup

namespace Group

/-- Every finite group $G$ satisfies $2^{\mathrm{rank}(G)} \le |G|$. -/
theorem two_pow_rank_le_natCard (G : Type*) [Group G] [Finite G] :
    2 ^ Group.rank G ≤ Nat.card G := by
  obtain ⟨S, hpow, hsup⟩ := (⊥ : Subgroup G).exists_finset_sup_closure_eq_top_and_two_pow_le_index
  rw [bot_sup_eq] at hsup
  rw [Subgroup.index_bot] at hpow
  exact (Nat.pow_le_pow_right Nat.zero_lt_two (Group.rank_le hsup)).trans hpow

/-- Every finite group $G$ has generating rank $\mathrm{rank}(G) \le \log_2 |G|$. -/
theorem rank_le_logb_natCard (G : Type*) [Group G] [Finite G] :
    (Group.rank G : ℝ) ≤ Real.logb 2 (Nat.card G : ℝ) := by
  rw [Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.mpr Nat.card_pos), Real.rpow_natCast]
  exact_mod_cast two_pow_rank_le_natCard G

end Group

namespace MulAut

private lemma evalGeneratingSet_injective {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    Function.Injective (fun (φ : MulAut G) (x : ↥S) ↦ φ x.val) := by
  intro φ ψ hEq
  have hle : (⊤ : Subgroup G) ≤ φ.toMonoidHom.eqLocus ψ.toMonoidHom := by
    rw [← hS, Subgroup.closure_le]
    intro x hx
    exact congrFun hEq ⟨x, hx⟩
  ext g
  exact hle (Subgroup.mem_top g)

/-- Every finite group has a finite automorphism group. -/
theorem finite_of_finite (G : Type*) [Group G] [Finite G] : Finite (MulAut G) :=
  Finite.of_injective (fun φ : MulAut G ↦ (φ : G → G)) DFunLike.coe_injective

/-- For any finite group $G$, $|\mathrm{Aut}(G)| \le |G|^{\mathrm{rank}(G)}$. -/
theorem natCard_le_pow_rank (G : Type*) [Group G] [Finite G] :
    Nat.card (MulAut G) ≤ Nat.card G ^ Group.rank G := by
  obtain ⟨S, hcard, hS⟩ := Group.rank_spec G
  let evalS : MulAut G → (↥S → G) := fun φ x ↦ φ x.val
  have hinj : Function.Injective evalS := evalGeneratingSet_injective hS
  calc Nat.card (MulAut G)
      ≤ Nat.card (↥S → G) := Nat.card_le_card_of_injective evalS hinj
    _ = Nat.card G ^ Nat.card ↥S := by rw [Nat.card_fun]
    _ = Nat.card G ^ Group.rank G := by simp [hcard]

/-- For any finite group $G$, $|\mathrm{Aut}(G)| \le |G|^{\log_2 |G|}$. -/
theorem natCard_le_rpow_logb (G : Type*) [Group G] [Finite G] :
    (Nat.card (MulAut G) : ℝ) ≤ (Nat.card G : ℝ) ^ Real.logb 2 (Nat.card G : ℝ) := by
  have h1 : (1 : ℝ) ≤ (Nat.card G : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  calc (Nat.card (MulAut G) : ℝ)
      ≤ ((Nat.card G ^ Group.rank G : ℕ) : ℝ) := by exact_mod_cast natCard_le_pow_rank G
    _ = (Nat.card G : ℝ) ^ (Group.rank G : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (Nat.card G : ℝ) ^ Real.logb 2 (Nat.card G : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (Group.rank_le_logb_natCard G)

/-- For any nontrivial finite group $G$, $|\mathrm{Aut}(G)| < |G|^{\mathrm{rank}(G)}$. -/
theorem natCard_lt_pow_rank (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    Nat.card (MulAut G) < Nat.card G ^ Group.rank G := by
  classical
  obtain ⟨S, hcard, hS⟩ := Group.rank_spec G
  let evalS : MulAut G → (↥S → G) := fun φ x ↦ φ x.val
  have hinj : Function.Injective evalS := evalGeneratingSet_injective hS
  have hnsurj : ¬ Function.Surjective evalS := by
    intro hsurj
    obtain ⟨φ, hφ⟩ := hsurj (fun _ ↦ 1)
    have hker : (⊤ : Subgroup G) ≤ φ.toMonoidHom.ker := by
      rw [← hS, Subgroup.closure_le]
      intro x hx
      exact congrFun hφ ⟨x, hx⟩
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hg1 : φ g = 1 := hker (Subgroup.mem_top g)
    exact hg (φ.injective (hg1.trans (map_one φ).symm))
  have hfinAut : Finite (MulAut G) := finite_of_finite G
  cases nonempty_fintype G
  cases nonempty_fintype (MulAut G)
  have hlt : Fintype.card (MulAut G) < Fintype.card (↥S → G) :=
    lt_of_le_of_ne (Fintype.card_le_of_injective evalS hinj) fun heq ↦
      hnsurj ((Fintype.bijective_iff_injective_and_card evalS).mpr ⟨hinj, heq⟩).2
  calc Nat.card (MulAut G)
      = Fintype.card (MulAut G) := Nat.card_eq_fintype_card
    _ < Fintype.card (↥S → G) := hlt
    _ = Nat.card (↥S → G) := Nat.card_eq_fintype_card.symm
    _ = Nat.card G ^ Nat.card ↥S := by rw [Nat.card_fun]
    _ = Nat.card G ^ Group.rank G := by simp [hcard]

/-- For any nontrivial finite group $G$, $|\mathrm{Aut}(G)| < |G|^{\log_2 |G|}$. -/
theorem natCard_lt_rpow_logb (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    (Nat.card (MulAut G) : ℝ) < (Nat.card G : ℝ) ^ Real.logb 2 (Nat.card G : ℝ) := by
  have h1 : (1 : ℝ) ≤ (Nat.card G : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  calc (Nat.card (MulAut G) : ℝ)
      < ((Nat.card G ^ Group.rank G : ℕ) : ℝ) := by exact_mod_cast natCard_lt_pow_rank G
    _ = (Nat.card G : ℝ) ^ (Group.rank G : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (Nat.card G : ℝ) ^ Real.logb 2 (Nat.card G : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (Group.rank_le_logb_natCard G)

end MulAut

/-! ### 5. Non-degenerate Benchmark Witness and Neumann–Vaughan-Lee Conjecture -/

/-- The symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ has BFC-number $3$, attained on its
conjugacy class of transpositions. -/
theorem Equiv.Perm.bfcNumber_fin_three : Group.bfcNumber (Equiv.Perm (Fin 3)) = 3 := by
  refine le_antisymm ?_ ?_
  · rw [Group.bfcNumber_le_iff, Group.isNBFC_iff]
    intro g
    refine ⟨Set.toFinite _, ?_⟩
    rw [ConjClasses.ncard_carrier_mk_eq_card_filter]
    revert g
    decide
  · calc 3 = (ConjClasses.mk (Equiv.swap (0 : Fin 3) 1)).carrier.ncard := by
          rw [ConjClasses.ncard_carrier_mk_eq_card_filter]
          decide
      _ ≤ Group.bfcNumber (Equiv.Perm (Fin 3)) :=
          Group.ncard_conjClass_le_bfcNumber (Equiv.swap (0 : Fin 3) 1)

namespace Group

private lemma mulEquiv_center_eq_bot {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hz : Subgroup.center G = ⊥) : Subgroup.center H = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Subgroup.mem_bot]
  apply e.symm.injective
  rw [map_one, ← Subgroup.mem_bot, ← hz, Subgroup.mem_center_iff]
  intro g
  apply e.injective
  rw [map_mul, map_mul, e.apply_symm_apply]
  exact Subgroup.mem_center_iff.mp hy (e g)

/-- **Neumann–Vaughan-Lee Conjecture** (P. M. Neumann and M. R. Vaughan-Lee, *Proc. London Math.
Soc.* (3) 35 (1977), 213–237, Section 6; *Kourovka Notebook*, Problem 20.30): every finite perfect
group $G$ with trivial center $Z(G) = \bot$ satisfies $|G| \le \mathrm{bfc}(G)^2$.

Stated on `G : Type` with universe-polymorphic equivalence
`Group.neumannVaughanLeeConjecture_univ_iff`. -/
def NeumannVaughanLeeConjecture : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsPerfect G],
    Subgroup.center G = ⊥ → Nat.card G ≤ Group.bfcNumber G ^ 2

/-- Unfolding identity for `Group.NeumannVaughanLeeConjecture`. -/
theorem neumannVaughanLeeConjecture_def :
    NeumannVaughanLeeConjecture =
      ∀ (G : Type) [Group G] [Finite G] [Group.IsPerfect G],
        Subgroup.center G = ⊥ → Nat.card G ≤ Group.bfcNumber G ^ 2 := by
  rw [NeumannVaughanLeeConjecture]

/-- Characterization of `Group.NeumannVaughanLeeConjecture`. -/
@[simp, grind =]
theorem neumannVaughanLeeConjecture_iff :
    NeumannVaughanLeeConjecture ↔
      ∀ (G : Type) [Group G] [Finite G] [Group.IsPerfect G],
        Subgroup.center G = ⊥ → Nat.card G ≤ Group.bfcNumber G ^ 2 := by
  rw [NeumannVaughanLeeConjecture]

/-- Equivalence between `Group.NeumannVaughanLeeConjecture` and the $n$-BFC bound $|G| \le n^2$
across all $n \in \mathbb{N}$. -/
theorem neumannVaughanLeeConjecture_iff_isNBFC :
    NeumannVaughanLeeConjecture ↔
      ∀ (G : Type) [Group G] [Finite G] [Group.IsPerfect G] (n : ℕ) [Group.IsNBFC G n],
        Subgroup.center G = ⊥ → Nat.card G ≤ n ^ 2 := by
  rw [neumannVaughanLeeConjecture_def]
  refine ⟨fun hNVL G _ _ _ n _ hz ↦ ?_, fun hn G _ _ _ hz ↦ ?_⟩
  · have hle : Group.bfcNumber G ≤ n := Group.bfcNumber_le_iff.mpr ‹_›
    exact (hNVL G hz).trans (Nat.pow_le_pow_left hle 2)
  · exact hn G (Group.bfcNumber G) hz

/-- Universe-polymorphic characterization of `Group.NeumannVaughanLeeConjecture`. -/
theorem neumannVaughanLeeConjecture_univ_iff.{u} :
    NeumannVaughanLeeConjecture ↔
      ∀ (G : Type u) [Group G] [Finite G] [Group.IsPerfect G],
        Subgroup.center G = ⊥ → Nat.card G ≤ Group.bfcNumber G ^ 2 := by
  rw [neumannVaughanLeeConjecture_def]
  refine ⟨fun hNVL G _ _ _ hz ↦ ?_, fun hU G _ _ _ hz ↦ ?_⟩
  · obtain ⟨G', _, _, ⟨φ⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} G
    have _ : Group.IsPerfect G' :=
      Group.IsPerfect.ofSurjective (f := φ.toMonoidHom) φ.surjective
    have hz' : Subgroup.center G' = ⊥ := mulEquiv_center_eq_bot φ hz
    have hcard : Nat.card G = Nat.card G' := Nat.card_congr φ.toEquiv
    have hbfc : Group.bfcNumber G = Group.bfcNumber G' := MulEquiv.bfcNumber_eq φ
    rw [hcard, hbfc]
    exact hNVL G' hz'
  · let φ : ULift.{u} G ≃* G := MulEquiv.ulift
    have _ : Finite (ULift.{u} G) := Finite.of_equiv G Equiv.ulift.symm
    have _ : Group.IsPerfect (ULift.{u} G) :=
      Group.IsPerfect.ofSurjective (f := φ.symm.toMonoidHom) φ.symm.surjective
    have hzU : Subgroup.center (ULift.{u} G) = ⊥ := mulEquiv_center_eq_bot φ.symm hz
    have hcard : Nat.card G = Nat.card (ULift.{u} G) := Nat.card_congr φ.symm.toEquiv
    have hbfc : Group.bfcNumber G = Group.bfcNumber (ULift.{u} G) :=
      MulEquiv.bfcNumber_eq φ.symm
    rw [hcard, hbfc]
    exact hU (ULift.{u} G) hzU

/-- Universe-polymorphic elimination of `Group.NeumannVaughanLeeConjecture` in terms of
`Group.bfcNumber G`. -/
theorem natCard_le_bfcNumber_sq_of_neumannVaughanLee {G : Type*} [Group G] [Finite G]
    [Group.IsPerfect G] (hNVL : NeumannVaughanLeeConjecture)
    (hz : Subgroup.center G = ⊥) :
    Nat.card G ≤ Group.bfcNumber G ^ 2 :=
  neumannVaughanLeeConjecture_univ_iff.mp hNVL G hz

/-- Universe-polymorphic elimination of `Group.NeumannVaughanLeeConjecture` in terms of an
arbitrary conjugacy bound $n$ with `Group.IsNBFC G n`. -/
theorem natCard_le_sq_of_neumannVaughanLee {G : Type*} [Group G] [Finite G]
    [Group.IsPerfect G] (n : ℕ) [Group.IsNBFC G n] (hNVL : NeumannVaughanLeeConjecture)
    (hz : Subgroup.center G = ⊥) :
    Nat.card G ≤ n ^ 2 := by
  have hle : Group.bfcNumber G ≤ n := Group.bfcNumber_le_iff.mpr ‹_›
  exact (natCard_le_bfcNumber_sq_of_neumannVaughanLee hNVL hz).trans (Nat.pow_le_pow_left hle 2)

/-- Unconditional subsingleton base case for the Neumann–Vaughan-Lee bound: every trivial group
satisfies $|G| = 1 \le \mathrm{bfc}(G)^2$. -/
theorem natCard_le_bfcNumber_sq_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    Nat.card G ≤ Group.bfcNumber G ^ 2 := by
  rw [Nat.card_unique]
  exact Nat.one_le_pow 2 _ (one_le_bfcNumber G)

end Group

end

