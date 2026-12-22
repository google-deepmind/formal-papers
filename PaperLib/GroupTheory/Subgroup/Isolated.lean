/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.GroupTheory.Subgroup.CyclicExtension
public import PaperLib.GroupTheory.Torsion.PiCoprimeDecomposition
public import Mathlib.GroupTheory.Subgroup.Saturated

import PaperLib.GroupTheory.ElementOrderSum.Basic
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries

/-!
# Isolated Subgroups, Coprime Product Rigidity, and Graph Subgroups

A subgroup `H : Subgroup G` is *isolated* (`Subgroup.IsIsolated`) if for every `x : G`, either
`x ∈ H` or `Subgroup.zpowers x ⊓ H = ⊥` (additively `AddSubgroup.IsIsolated`). Unlike power
saturation (`Submonoid.PowSaturated`), isolation permits powers of elements outside `H` to equal
`1`, making the theory rich on torsion and finite groups while agreeing with power saturation on
torsion-free groups:

1. **Power characterizations, relative return exponents, saturation, and closure laws**:
   characterizations via integer powers (`Subgroup.isIsolated_iff_zpow`), natural powers
   (`Subgroup.isIsolated_iff_pow`), and relative return exponents `H.relOrder x = orderOf x` on
   torsion groups (`Subgroup.isIsolated_iff_relOrder_eq_orderOf`); comparison with
   `Submonoid.PowSaturated` (`Submonoid.PowSaturated.isIsolated`,
   `Subgroup.isIsolated_iff_powSaturated`); and closure under binary and arbitrary intersections,
   subgroup restriction, injective preimages, group isomorphisms, and conjugation.
2. **Coprime direct-product and finite nilpotent rigidity**: unconditional product sufficiency
   (`Subgroup.isIsolated_pi_univ_of_forall`), full characterization under
   `ArePairwiseCoprimeMulTorsion` (`ArePairwiseCoprimeMulTorsion.isIsolated_pi_univ_iff`) and
   `AreCoprimeMulTorsion` (`AreCoprimeMulTorsion.isIsolated_prod_iff`), collapse to `{⊥, ⊤}` when
   at least two coprime torsion factors are nontrivial
   (`AreCoprimeMulTorsion.isIsolated_iff_eq_bot_or_eq_top`,
   `ArePairwiseCoprimeMulTorsion.isIsolated_iff_eq_bot_or_eq_top`), and Sylow rigidity on finite
   nilpotent groups with at least two prime divisors
   (`Group.IsNilpotent.isIsolated_iff_eq_bot_or_eq_top`).
3. **Graph subgroups and right-factor-disjoint Goursat bijection**: `Subgroup.graphSubgroup U φ`
   inside `B × A`, the isomorphism `Subgroup.graphSubgroupMulEquiv : U ≃* graphSubgroup U φ`, and
   the equivalence `Subgroup.disjointRightProdEquiv` between subgroups `H ≤ B × A` satisfying
   `H ⊓ Subgroup.prod ⊥ ⊤ = ⊥` and pairs `(U : Subgroup B) × (U →* A)`.
4. **Elementary abelian complements and intrinsic classification in finite abelian `p`-groups**:
   isolation and direct-factor complements for every subgroup of an elementary abelian `p`-group
   (`Subgroup.IsElemAbelian.isIsolated`, `Subgroup.IsElemAbelian.exists_isComplement'`), and for
   finite commutative `p`-groups the maximal-subgroup criterion
   (`IsPGroup.isElemAbelian_top_of_isCoatom_of_isIsolated`), strict containment in `(⊤).ohm p 1`
   (`IsPGroup.lt_top_ohm_one_of_ne_top_of_isIsolated`), exact characterization
   `H = ⊤ ∨ H ⊓ (⊤).agemo p 1 = ⊥` (`IsPGroup.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot`),
   and collapse when `(⊤).ohm p 1 ≤ (⊤).agemo p 1`
   (`IsPGroup.isIsolated_iff_eq_bot_or_eq_top_of_top_ohm_one_le_agemo_one`).
5. **Concrete `[Nontrivial]` separation witnesses**: explicit witnesses on
   `Multiplicative (ZMod 4)`, `Multiplicative (ZMod 2) × Multiplicative (ZMod 3)`,
   `Multiplicative (ZMod 2) × Multiplicative (ZMod 4)`, and `DihedralGroup 4`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Subgroup.IsIsolated`, `AddSubgroup.IsIsolated`: isolated subgroups (`x ∈ H ∨ zpowers x ⊓ H = ⊥`
  for all `x`, additively `x ∈ H ∨ zmultiples x ⊓ H = ⊥`).
- `Subgroup.graphSubgroup`, `Subgroup.graphSubgroupMulEquiv`: the graph subgroup
  `{(u, φ u) | u ∈ U} ≤ B × A` and canonical isomorphism `U ≃* graphSubgroup U φ`.
- `Subgroup.fstMulEquivOfInfProdBotTopEqBot`, `Subgroup.disjointRightProdEquiv`: Goursat
  bijection between subgroups `H ≤ B × A` with `H ⊓ (⊥ × ⊤) = ⊥` and pairs
  `(U : Subgroup B) × (U →* A)`.

## Main results

- `Subgroup.isIsolated_iff_zpow`, `Subgroup.isIsolated_iff_pow`,
  `Subgroup.isIsolated_iff_relOrder_eq_orderOf`, `Submonoid.PowSaturated.isIsolated`,
  `Subgroup.isIsolated_iff_powSaturated`: power, relative return exponent, and saturation criteria.
- `Subgroup.IsIsolated.inf`, `Subgroup.isIsolated_sInf`, `Subgroup.isIsolated_iInf`,
  `Subgroup.IsIsolated.subgroupOf`, `Subgroup.IsIsolated.comap_of_injective`,
  `Subgroup.isIsolated_map_mulEquiv_iff`, `Subgroup.IsIsolated.conj_smul`: permanence laws.
- `Subgroup.isIsolated_pi_univ_of_forall`, `ArePairwiseCoprimeMulTorsion.isIsolated_pi_univ_iff`,
  `AreCoprimeMulTorsion.isIsolated_prod_iff`,
  `AreCoprimeMulTorsion.isIsolated_prod_iff_eq_bot_or_eq_top`,
  `AreCoprimeMulTorsion.isIsolated_iff_eq_bot_or_eq_top`,
  `ArePairwiseCoprimeMulTorsion.isIsolated_iff_eq_bot_or_eq_top`,
  `Group.IsNilpotent.isIsolated_iff_eq_bot_or_eq_top`: coprime product and finite nilpotent
  rigidity.
- `Subgroup.natCard_graphSubgroup`, `Subgroup.map_fst_graphSubgroup`,
  `Subgroup.graphSubgroup_inf_prod_bot_top`, `Subgroup.natCard_eq_of_inf_prod_bot_top_eq_bot`:
  projection, disjointness, and cardinality identities for graph and right-disjoint subgroups.
- `Subgroup.IsElemAbelian.isIsolated`, `Subgroup.IsElemAbelian.exists_isComplement'`,
  `IsPGroup.lt_top_ohm_one_of_ne_top_of_isIsolated`,
  `IsPGroup.isElemAbelian_top_of_isCoatom_of_isIsolated`,
  `IsPGroup.exists_isComplement'_of_isCoatom_of_isIsolated`,
  `IsPGroup.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot`,
  `IsPGroup.isIsolated_iff_eq_bot_or_eq_top_of_top_ohm_one_le_agemo_one`: elementary abelian
  complements and classification in finite commutative `p`-groups.
- `Subgroup.not_isIsolated_zpowers_two_zmod_four`, `Subgroup.isIsolated_zmod_four_iff`,
  `Subgroup.not_isIsolated_prod_top_bot_zmod_two_three`,
  `Subgroup.isIsolated_zmod_two_prod_zmod_three_iff`,
  `Subgroup.zmod_two_prod_zmod_four_isolated_witness`,
  `Subgroup.dihedralGroup_four_isolated_witness`: separation witnesses.

## References

- A. G. Kurosh, *The Theory of Groups*, Chelsea Publishing Company, New York, 1955.
- G. Baumslag, *Some aspects of groups with unique roots*, Acta Math. 104 (1960), 217–303,
  `doi:10.1007/bf02546390`.
- M. Suzuki, *Group Theory II*, Grundlehren der mathematischen Wissenschaften 248, Springer,
  New York, 1986, `doi:10.1007/978-3-642-86885-6`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics 80,
  Springer, New York, 1996, `doi:10.1007/978-1-4419-8594-1`.
- L. Fuchs, *Abelian Groups*, Springer Monographs in Mathematics, Springer, Cham, 2015,
  `doi:10.1007/978-3-319-19422-6`.
* Marius Tărnăuceanu, *Isolated subgroups of finite abelian groups*, arXiv:2102.04598 (2021)
  (source licensed under CC BY 4.0).

## Tags

subgroup, isolated subgroup, pure subgroup, power saturation, coprime product, graph subgroup,
p-group, nilpotent group
-/

public section

open scoped Pointwise

/-! ### 1. Isolated Subgroups: Characterizations, Saturation, and Permanence -/

namespace Subgroup

section Basic
variable {G G' : Type*} [Group G] [Group G']

/-- A subgroup `H ≤ G` is *isolated* if for every `x : G`, `x ∈ H` or `zpowers x ⊓ H = ⊥`. -/
@[expose, to_additive
  /-- An additive subgroup `H ≤ G` is *isolated* if `x ∈ H` or `zmultiples x ⊓ H = ⊥`
  for every `x : G`. -/]
def IsIsolated (H : Subgroup G) : Prop := ∀ x : G, x ∈ H ∨ Subgroup.zpowers x ⊓ H = ⊥

/-- Definitional unfolding of `Subgroup.IsIsolated`. -/
@[to_additive /-- Definitional unfolding of `AddSubgroup.IsIsolated`. -/]
theorem isIsolated_def (H : Subgroup G) :
    H.IsIsolated = (∀ x : G, x ∈ H ∨ Subgroup.zpowers x ⊓ H = ⊥) := rfl

/-- Characterization of `Subgroup.IsIsolated` via cyclic intersection. -/
@[to_additive (attr := grind =)
  /-- Characterization of `AddSubgroup.IsIsolated` via cyclic intersection. -/]
theorem isIsolated_iff {H : Subgroup G} :
    H.IsIsolated ↔ ∀ x : G, x ∈ H ∨ Subgroup.zpowers x ⊓ H = ⊥ := Iff.rfl

/-- `H` is isolated iff every `x ∉ H` generates a cyclic subgroup meeting `H` trivially. -/
@[to_additive /-- `H` is isolated iff every `x ∉ H` generates a cyclic additive subgroup meeting
`H` trivially. -/]
theorem isIsolated_iff_inf_eq_bot_of_notMem {H : Subgroup G} :
    H.IsIsolated ↔ ∀ x : G, x ∉ H → Subgroup.zpowers x ⊓ H = ⊥ :=
  forall_congr' fun _ ↦ or_iff_not_imp_left

/-- Integer-power characterization: `x ^ n ∈ H → x ∈ H ∨ x ^ n = 1` for all `x : G`, `n : ℤ`. -/
@[to_additive /-- Integer-multiple characterization: `n • x ∈ H → x ∈ H ∨ n • x = 0` for all
`x : G`, `n : ℤ`. -/]
theorem isIsolated_iff_zpow {H : Subgroup G} :
    H.IsIsolated ↔ ∀ (x : G) (n : ℤ), x ^ n ∈ H → x ∈ H ∨ x ^ n = 1 := by
  rw [isIsolated_iff_inf_eq_bot_of_notMem]
  refine ⟨fun h x n hxn ↦ ?_, fun h x hx ↦ eq_bot_iff.mpr ?_⟩
  · by_cases hx : x ∈ H
    · exact Or.inl hx
    · exact Or.inr (mem_bot.mp ((h x hx) ▸ ⟨zpow_mem_zpowers x n, hxn⟩))
  · rintro g ⟨⟨n, rfl⟩, hgH⟩
    exact mem_bot.mpr ((h x n hgH).resolve_left hx)

/-- Natural-power characterization: `x ^ n ∈ H → x ∈ H ∨ x ^ n = 1` for all `x : G`, `n : ℕ`. -/
@[to_additive /-- Natural-multiple characterization: `n • x ∈ H → x ∈ H ∨ n • x = 0` for all
`x : G`, `n : ℕ`. -/]
theorem isIsolated_iff_pow {H : Subgroup G} :
    H.IsIsolated ↔ ∀ (x : G) (n : ℕ), x ^ n ∈ H → x ∈ H ∨ x ^ n = 1 := by
  rw [isIsolated_iff_zpow]
  refine ⟨fun h x n hxn ↦ by simpa only [zpow_natCast] using h x n (by simpa using hxn),
    fun h x z hxz ↦ ?_⟩
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · simpa only [zpow_natCast] using h x n (by simpa only [zpow_natCast] using hxz)
  · exact (h x n (by simpa only [zpow_neg, zpow_natCast, inv_mem_iff] using hxz)).imp_right
      fun h1 ↦ by simp [h1]

/-- In a torsion group `G`, `H ≤ G` is isolated iff `H.relOrder x = orderOf x` for all `x ∉ H`. -/
theorem isIsolated_iff_relOrder_eq_orderOf (hG : IsMulTorsion G) {H : Subgroup G} :
    H.IsIsolated ↔ ∀ x : G, x ∉ H → H.relOrder x = orderOf x := by
  rw [isIsolated_iff_pow]
  refine ⟨fun h x hx ↦ ?_, fun h x n hxn ↦ ?_⟩
  · have hpos : 0 < orderOf x := (hG x).orderOf_pos
    have hpow1 := (h x (H.relOrder x) (H.pow_relOrder_mem x)).resolve_left hx
    exact le_antisymm (Nat.le_of_dvd hpos (H.relOrder_dvd_orderOf x))
      (orderOf_le_of_pow_eq_one (Nat.pos_of_dvd_of_pos (H.relOrder_dvd_orderOf x) hpos) hpow1)
  · by_cases hx : x ∈ H
    · exact Or.inl hx
    · exact Or.inr (orderOf_dvd_iff_pow_eq_one.mp
        (h x hx ▸ (H.pow_mem_iff_relOrder_dvd x n).mp hxn))

/-- The trivial subgroup `⊥` is isolated in every group. -/
@[to_additive (attr := simp) /-- The trivial additive subgroup `⊥` is isolated in every group. -/]
theorem isIsolated_bot : (⊥ : Subgroup G).IsIsolated := fun _ ↦ Or.inr (inf_bot_eq _)

/-- The whole group `⊤` is isolated in every group. -/
@[to_additive (attr := simp) /-- The whole additive group `⊤` is isolated in every group. -/]
theorem isIsolated_top : (⊤ : Subgroup G).IsIsolated := fun x ↦ Or.inl (mem_top x)

/-- Binary intersection of isolated subgroups is isolated. -/
@[to_additive /-- Binary intersection of isolated additive subgroups is isolated. -/]
theorem IsIsolated.inf {H K : Subgroup G} (hH : H.IsIsolated) (hK : K.IsIsolated) :
    (H ⊓ K).IsIsolated := by
  rw [isIsolated_iff_pow] at hH hK ⊢
  exact fun x n hxn ↦ (hH x n hxn.1).elim
    (fun hxH ↦ (hK x n hxn.2).imp_left fun hxK ↦ ⟨hxH, hxK⟩) Or.inr

/-- Arbitrary set intersection of isolated subgroups is isolated. -/
@[to_additive /-- Arbitrary set intersection of isolated additive subgroups is isolated. -/]
theorem isIsolated_sInf {S : Set (Subgroup G)} (hS : ∀ H ∈ S, H.IsIsolated) :
    (sInf S).IsIsolated := by
  rw [isIsolated_iff_pow]
  intro x n hxn
  by_cases h1 : x ^ n = 1
  · exact Or.inr h1
  · exact Or.inl (mem_sInf.mpr fun H hHS ↦
      ((isIsolated_iff_pow.mp (hS H hHS)) x n (mem_sInf.mp hxn H hHS)).resolve_right h1)

/-- Arbitrary indexed intersection of isolated subgroups is isolated. -/
@[to_additive /-- Arbitrary indexed intersection of isolated additive subgroups is isolated. -/]
theorem isIsolated_iInf {ι : Sort*} {H : ι → Subgroup G} (hH : ∀ i, (H i).IsIsolated) :
    (⨅ i, H i).IsIsolated :=
  isIsolated_sInf (Set.forall_mem_range.mpr hH)

/-- Preimage of an isolated subgroup along an injective group homomorphism is isolated. -/
@[to_additive /-- Preimage of an isolated additive subgroup along an injective homomorphism is
isolated. -/]
theorem IsIsolated.comap_of_injective {H' : Subgroup G'} {f : G →* G'} (hH' : H'.IsIsolated)
    (hf : Function.Injective f) : (H'.comap f).IsIsolated := by
  rw [isIsolated_iff_pow] at hH' ⊢
  intro x n hxn
  rw [mem_comap, map_pow] at hxn
  exact (hH' (f x) n hxn).imp id fun h1 ↦ hf (by rw [map_pow, map_one]; exact h1)

/-- Restriction `H.subgroupOf K` of an isolated subgroup `H ≤ G` to `K ≤ G` is isolated in `K`. -/
@[to_additive /-- Restriction `H.addSubgroupOf K` of an isolated additive subgroup `H ≤ G` to
`K ≤ G` is isolated in `K`. -/]
theorem IsIsolated.subgroupOf {H : Subgroup G} (hH : H.IsIsolated) (K : Subgroup G) :
    (H.subgroupOf K).IsIsolated :=
  hH.comap_of_injective K.subtype_injective

/-- Group isomorphisms preserve and reflect `Subgroup.IsIsolated`. -/
@[to_additive (attr := simp) /-- Additive group isomorphisms preserve and reflect
`AddSubgroup.IsIsolated`. -/]
theorem isIsolated_map_mulEquiv_iff (e : G ≃* G') {H : Subgroup G} :
    (H.map (e : G →* G')).IsIsolated ↔ H.IsIsolated := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomap := h.comap_of_injective (f := (e : G →* G')) e.injective
    rwa [comap_map_eq_self_of_injective e.injective] at hcomap
  · have hcomap := h.comap_of_injective (f := (e.symm : G' →* G)) e.symm.injective
    have heq : H.comap (e.symm : G' →* G) = H.map (e : G →* G') := by
      ext y; simp only [mem_comap, mem_map]
      exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx⟩
    rwa [heq] at hcomap

/-- Conjugation by `g : G` preserves and reflects `Subgroup.IsIsolated`. -/
@[simp]
theorem isIsolated_conj_smul_iff (g : G) {H : Subgroup G} :
    (MulAut.conj g • H).IsIsolated ↔ H.IsIsolated :=
  isIsolated_map_mulEquiv_iff (MulAut.conj g)

/-- Any conjugate `MulAut.conj g • H` of an isolated subgroup `H ≤ G` is isolated in `G`. -/
theorem IsIsolated.conj_smul {H : Subgroup G} (hH : H.IsIsolated) (g : G) :
    (MulAut.conj g • H).IsIsolated :=
  (isIsolated_conj_smul_iff g).mpr hH

end Basic
end Subgroup

/-- Every power-saturated subgroup (`H.toSubmonoid.PowSaturated`) is isolated. -/
@[to_additive /-- Every scalar-multiple-saturated additive subgroup
(`H.toAddSubmonoid.NSMulSaturated`) is isolated. -/]
theorem Submonoid.PowSaturated.isIsolated {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.toSubmonoid.PowSaturated) : H.IsIsolated :=
  Subgroup.isIsolated_iff_pow.mpr fun _ _ hxn ↦
    (hH hxn).elim (fun hn0 ↦ Or.inr (by simp [hn0])) Or.inl

namespace Subgroup

/-- In a torsion-free group, `Subgroup.IsIsolated` is equivalent to `Submonoid.PowSaturated`. -/
@[to_additive /-- In a torsion-free additive group, `AddSubgroup.IsIsolated` is equivalent to
`AddSubmonoid.NSMulSaturated`. -/]
theorem isIsolated_iff_powSaturated {G : Type*} [Group G] [IsMulTorsionFree G] {H : Subgroup G} :
    H.IsIsolated ↔ H.toSubmonoid.PowSaturated := by
  refine ⟨fun hH n x hxn ↦ ?_, Submonoid.PowSaturated.isIsolated⟩
  rcases isIsolated_iff_pow.mp hH x n hxn with hx | hpow1
  · exact Or.inr hx
  · by_cases hn : n = 0
    · exact Or.inl hn
    · have hx_fin := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hpow1⟩
      have hx1 : x = 1 := by_contra fun hne ↦
        (isMulTorsionFree_iff_not_isOfFinOrder.mp ‹IsMulTorsionFree G›) hne hx_fin
      exact Or.inr (hx1 ▸ H.one_mem)

end Subgroup

/-! ### 2. Coprime Direct-Product and Finite Nilpotent Rigidity -/

section CoprimeProducts

namespace Subgroup

/-- Unconditional product sufficiency: for any family of groups `G : ι → Type*` and subgroups
`L : ∀ i, Subgroup (G i)`, if every `L i` is isolated and `L i = ⊥ ∨ L j = ⊤` for all `i ≠ j`,
then `Subgroup.pi Set.univ L` is isolated in `∀ i, G i`. -/
@[to_additive /-- Unconditional product sufficiency: for any family of additive groups
`G : ι → Type*` and subgroups `L : ∀ i, AddSubgroup (G i)`, if every `L i` is isolated and
`L i = ⊥ ∨ L j = ⊤` for all `i ≠ j`, then `AddSubgroup.pi Set.univ L` is isolated. -/]
theorem isIsolated_pi_univ_of_forall {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {L : ∀ i, Subgroup (G i)} (hiso : ∀ i, (L i).IsIsolated)
    (hdich : ∀ i j, i ≠ j → L i = ⊥ ∨ L j = ⊤) :
    (Subgroup.pi Set.univ L).IsIsolated := by
  rw [isIsolated_iff_pow]; intro x n hxn
  by_cases hx : x ∈ Subgroup.pi Set.univ L
  · exact Or.inl hx
  · refine Or.inr (funext fun k ↦ ?_)
    obtain ⟨i₀, hi₀⟩ : ∃ i, x i ∉ L i := by
      by_contra hall; push Not at hall; exact hx fun i _ ↦ hall i
    have hpow_i₀ := ((isIsolated_iff_pow.mp (hiso i₀)) (x i₀) n (hxn i₀ trivial)).resolve_left hi₀
    by_cases hki : k = i₀
    · exact hki ▸ hpow_i₀
    · exact (hdich k i₀ hki).elim (fun hk ↦ mem_bot.mp (hk ▸ hxn k trivial))
        fun hi₀_top ↦ (hi₀ (hi₀_top ▸ mem_top (x i₀))).elim

/-- Every factor `L i` of an isolated full product subgroup `Subgroup.pi Set.univ L` is isolated. -/
@[to_additive /-- Every summand `L i` of an isolated full product additive subgroup
`AddSubgroup.pi Set.univ L` is isolated. -/]
theorem IsIsolated.of_pi_univ {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {L : ∀ i, Subgroup (G i)} (h : (Subgroup.pi Set.univ L).IsIsolated) (i : ι) :
    (L i).IsIsolated := by
  classical
  rw [isIsolated_iff_pow] at h ⊢; intro g n hgn
  have hmem : Pi.mulSingle i g ^ n ∈ Subgroup.pi Set.univ L := fun j _ ↦ by
    rw [Pi.pow_apply]; by_cases hji : j = i
    · subst hji; simpa using hgn
    · simp [hji]
  exact (h (Pi.mulSingle i g) n hmem).imp (fun hx ↦ by simpa using hx i trivial)
    fun h1 ↦ by simpa [Pi.pow_apply] using congr_fun h1 i

/-- Unconditional binary product sufficiency for `Subgroup.IsIsolated`. -/
@[to_additive /-- Unconditional binary product sufficiency for `AddSubgroup.IsIsolated`. -/]
theorem isIsolated_prod_of_or {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (h₁ : H₁.IsIsolated) (h₂ : H₂.IsIsolated)
    (h₁₂ : H₁ = ⊥ ∨ H₂ = ⊤) (h₂₁ : H₂ = ⊥ ∨ H₁ = ⊤) :
    (H₁.prod H₂).IsIsolated := by
  rw [isIsolated_iff_pow]; rintro ⟨x₁, x₂⟩ n ⟨hx₁n, hx₂n⟩
  by_cases hx : (x₁, x₂) ∈ H₁.prod H₂
  · exact Or.inl hx
  · refine Or.inr (Prod.ext ?_ ?_)
    · by_cases hx₁ : x₁ ∈ H₁
      · exact h₁₂.elim (fun h ↦ by simp [mem_bot.mp (h ▸ hx₁)])
          fun h ↦ (hx ⟨hx₁, h ▸ mem_top x₂⟩).elim
      · exact ((isIsolated_iff_pow.mp h₁) x₁ n hx₁n).resolve_left hx₁
    · by_cases hx₂ : x₂ ∈ H₂
      · exact h₂₁.elim (fun h ↦ by simp [mem_bot.mp (h ▸ hx₂)])
          fun h ↦ (hx ⟨h ▸ mem_top x₁, hx₂⟩).elim
      · exact ((isIsolated_iff_pow.mp h₂) x₂ n hx₂n).resolve_left hx₂

end Subgroup

@[to_additive]
private lemma Subgroup.exists_mem_ne_one_of_ne_bot {G : Type*} [Group G] {H : Subgroup G}
    (h : H ≠ ⊥) : ∃ a ∈ H, a ≠ 1 := by
  by_contra hall; push Not at hall
  exact h (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))

@[to_additive]
private lemma Subgroup.exists_notMem_of_ne_top {G : Type*} [Group G] {H : Subgroup G}
    (h : H ≠ ⊤) : ∃ b : G, b ∉ H := by
  by_contra hall; push Not at hall
  exact h (eq_top_iff.mpr fun x _ ↦ hall x)

/-- Under `ArePairwiseCoprimeMulTorsion G`, `Subgroup.pi Set.univ L` is isolated iff every `L i`
is isolated and `L i = ⊥ ∨ L j = ⊤` whenever `i ≠ j`. -/
@[to_additive /-- Under `ArePairwiseCoprimeAddTorsion G`, `AddSubgroup.pi Set.univ L` is isolated
iff every `L i` is isolated and `L i = ⊥ ∨ L j = ⊤` whenever `i ≠ j`. -/]
theorem ArePairwiseCoprimeMulTorsion.isIsolated_pi_univ_iff {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G) {L : ∀ i, Subgroup (G i)} :
    (Subgroup.pi Set.univ L).IsIsolated ↔
      (∀ i, (L i).IsIsolated) ∧ ∀ i j, i ≠ j → L i = ⊥ ∨ L j = ⊤ := by
  refine ⟨fun hP ↦ ⟨hP.of_pi_univ, fun i j hij ↦ ?_⟩,
    fun ⟨hiso, hdich⟩ ↦ Subgroup.isIsolated_pi_univ_of_forall hiso hdich⟩
  classical
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hi_ne, hj_ne⟩
  obtain ⟨a, haL, ha1⟩ := Subgroup.exists_mem_ne_one_of_ne_bot hi_ne
  obtain ⟨b, hbL⟩ := Subgroup.exists_notMem_of_ne_top hj_ne
  let x : ∀ k, G k := Pi.mulSingle i a * Pi.mulSingle j b
  have hxi : x i = a := by simp [x, Pi.mulSingle_eq_of_ne hij]
  have hxj : x j = b := by simp [x, Pi.mulSingle_eq_of_ne hij.symm]
  have hx_notMem : x ∉ Subgroup.pi Set.univ L := fun hx ↦ hbL (hxj ▸ hx j trivial)
  have hpow_mem : x ^ orderOf b ∈ Subgroup.pi Set.univ L := fun k _ ↦ by
    rw [Pi.pow_apply]
    by_cases hki : k = i
    · subst hki; rw [hxi]; exact (L k).pow_mem haL _
    · by_cases hkj : k = j
      · subst hkj; rw [hxj, pow_orderOf_eq_one]; exact (L k).one_mem
      · simp [x, Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne hkj]
  have hpow1 := ((Subgroup.isIsolated_iff_pow.mp hP) x (orderOf b) hpow_mem).resolve_left hx_notMem
  have hdvd : orderOf a ∣ orderOf b :=
    orderOf_dvd_of_pow_eq_one (by simpa [Pi.pow_apply, hxi] using congr_fun hpow1 i)
  exact ha1 (orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp ((hG.2 hij a b).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)))

@[to_additive]
private lemma AreCoprimeMulTorsion.eq_bot_or_eq_top_of_isIsolated_prod {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (hG : AreCoprimeMulTorsion G₁ G₂)
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (hP : (H₁.prod H₂).IsIsolated) :
    H₁ = ⊥ ∨ H₂ = ⊤ := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨h₁_ne, h₂_ne⟩
  obtain ⟨a, haH, ha1⟩ := Subgroup.exists_mem_ne_one_of_ne_bot h₁_ne
  obtain ⟨b, hbH⟩ := Subgroup.exists_notMem_of_ne_top h₂_ne
  have hpow_mem : (a, b) ^ orderOf b ∈ H₁.prod H₂ :=
    ⟨H₁.pow_mem haH _, by simp [pow_orderOf_eq_one]⟩
  have hpow1 := ((Subgroup.isIsolated_iff_pow.mp hP) (a, b) (orderOf b) hpow_mem).resolve_left
    fun h ↦ hbH h.2
  have hdvd : orderOf a ∣ orderOf b :=
    orderOf_dvd_of_pow_eq_one (by simpa using congrArg Prod.fst hpow1)
  exact ha1 (orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp ((hG.2.2 a b).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)))

/-- Under `AreCoprimeMulTorsion G₁ G₂`, `H₁.prod H₂` is isolated in `G₁ × G₂` iff `H₁` and `H₂` are
isolated, `H₁ = ⊥ ∨ H₂ = ⊤`, and `H₂ = ⊥ ∨ H₁ = ⊤`. -/
@[to_additive /-- Under `AreCoprimeAddTorsion G₁ G₂`, `H₁.prod H₂` is isolated in `G₁ × G₂` iff
`H₁` and `H₂` are isolated, `H₁ = ⊥ ∨ H₂ = ⊤`, and `H₂ = ⊥ ∨ H₁ = ⊤`. -/]
theorem AreCoprimeMulTorsion.isIsolated_prod_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG : AreCoprimeMulTorsion G₁ G₂) {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} :
    (H₁.prod H₂).IsIsolated ↔
      H₁.IsIsolated ∧ H₂.IsIsolated ∧ (H₁ = ⊥ ∨ H₂ = ⊤) ∧ (H₂ = ⊥ ∨ H₁ = ⊤) := by
  refine ⟨fun hP ↦ ?_, fun ⟨h₁, h₂, h₁₂, h₂₁⟩ ↦ Subgroup.isIsolated_prod_of_or h₁ h₂ h₁₂ h₂₁⟩
  have h₁ : H₁.IsIsolated := by
    have hc := hP.comap_of_injective (f := MonoidHom.inl G₁ G₂) (fun _ _ h ↦ congrArg Prod.fst h)
    have heq : (H₁.prod H₂).comap (MonoidHom.inl G₁ G₂) = H₁ := by ext; simp [Subgroup.mem_prod]
    rwa [heq] at hc
  have h₂ : H₂.IsIsolated := by
    have hc := hP.comap_of_injective (f := MonoidHom.inr G₁ G₂) (fun _ _ h ↦ congrArg Prod.snd h)
    have heq : (H₁.prod H₂).comap (MonoidHom.inr G₁ G₂) = H₂ := by ext; simp [Subgroup.mem_prod]
    rwa [heq] at hc
  have hswap : (H₂.prod H₁).IsIsolated := by
    have hm := (Subgroup.isIsolated_map_mulEquiv_iff (MulEquiv.prodComm (M := G₁) (N := G₂))).mpr hP
    have heq : (H₁.prod H₂).map ((MulEquiv.prodComm (M := G₁) (N := G₂)) : G₁ × G₂ →* G₂ × G₁) =
        H₂.prod H₁ := by ext ⟨x₂, x₁⟩; simp [Subgroup.mem_prod, and_comm]
    rwa [heq] at hm
  exact ⟨h₁, h₂, hG.eq_bot_or_eq_top_of_isIsolated_prod hP,
    hG.symm.eq_bot_or_eq_top_of_isIsolated_prod hswap⟩

/-- When `G₁` and `G₂` are nontrivial groups satisfying `AreCoprimeMulTorsion G₁ G₂`, a product
subgroup `H₁.prod H₂` is isolated iff it equals `⊥` or `⊤`. -/
@[to_additive /-- When `G₁` and `G₂` are nontrivial additive groups satisfying
`AreCoprimeAddTorsion G₁ G₂`, a product subgroup `H₁.prod H₂` is isolated iff `= ⊥` or `= ⊤`. -/]
theorem AreCoprimeMulTorsion.isIsolated_prod_iff_eq_bot_or_eq_top {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Nontrivial G₁] [Nontrivial G₂] (hG : AreCoprimeMulTorsion G₁ G₂)
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} :
    (H₁.prod H₂).IsIsolated ↔ H₁.prod H₂ = ⊥ ∨ H₁.prod H₂ = ⊤ := by
  refine ⟨fun h ↦ ?_, by rintro (h | h) <;> simp [h]⟩
  rcases (hG.isIsolated_prod_iff.mp h).2.2 with ⟨rfl | rfl, h₂₁⟩
  · exact h₂₁.elim (fun h₂ ↦ Or.inl (h₂ ▸ Subgroup.bot_prod_bot)) fun h₁ ↦ (bot_ne_top h₁).elim
  · exact h₂₁.elim (fun h₂ ↦ (bot_ne_top h₂.symm).elim)
      fun h₁ ↦ Or.inr (h₁ ▸ Subgroup.top_prod_top)

/-- When `G₁` and `G₂` are nontrivial groups satisfying `AreCoprimeMulTorsion G₁ G₂`, a subgroup
`H ≤ G₁ × G₂` is isolated iff `H = ⊥` or `H = ⊤`. -/
@[to_additive /-- When `G₁` and `G₂` are nontrivial additive groups satisfying
`AreCoprimeAddTorsion G₁ G₂`, an additive subgroup `H ≤ G₁ × G₂` is isolated iff
`H = ⊥ ∨ H = ⊤`. -/]
theorem AreCoprimeMulTorsion.isIsolated_iff_eq_bot_or_eq_top {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Nontrivial G₁] [Nontrivial G₂] (hG : AreCoprimeMulTorsion G₁ G₂)
    {H : Subgroup (G₁ × G₂)} :
    H.IsIsolated ↔ H = ⊥ ∨ H = ⊤ := by
  have hsplit := hG.eq_prod_map H
  rw [hsplit]
  exact hG.isIsolated_prod_iff_eq_bot_or_eq_top

/-- For a finite-indexed `ArePairwiseCoprimeMulTorsion` family with at least two nontrivial
factors, a subgroup `H ≤ ∀ i, G i` is isolated iff `H = ⊥` or `H = ⊤`. -/
@[to_additive /-- For a finite-indexed `ArePairwiseCoprimeAddTorsion` family with at least two
nontrivial factors, an additive subgroup `H ≤ ∀ i, G i` is isolated iff `H = ⊥` or `H = ⊤`. -/]
theorem ArePairwiseCoprimeMulTorsion.isIsolated_iff_eq_bot_or_eq_top {ι : Type*} {G : ι → Type*}
    [Finite ι] [∀ i, Group (G i)] (hG : ArePairwiseCoprimeMulTorsion G)
    (hnt : ∃ i j, i ≠ j ∧ Nontrivial (G i) ∧ Nontrivial (G j))
    {H : Subgroup (∀ i, G i)} :
    H.IsIsolated ↔ H = ⊥ ∨ H = ⊤ := by
  refine ⟨fun hH ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  let L : ∀ k, Subgroup (G k) := fun k ↦ H.map (Pi.evalMonoidHom G k)
  have hsplit : H = Subgroup.pi Set.univ L := hG.eq_pi_map H
  rw [hsplit] at hH ⊢
  obtain ⟨-, hdich⟩ := hG.isIsolated_pi_univ_iff.mp hH
  obtain ⟨i, j, hij, hnti, hntj⟩ := hnt
  rcases hdich i j hij with hi_bot | hj_top
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ funext fun k ↦ ?_)
    by_cases hki : k = i
    · subst hki; exact Subgroup.mem_bot.mp (hi_bot ▸ hx k trivial)
    · exact (hdich k i hki).elim (fun hk_bot ↦ Subgroup.mem_bot.mp (hk_bot ▸ hx k trivial))
        fun hi_top ↦ by have := hnti; exact (bot_ne_top (hi_bot.symm.trans hi_top)).elim
  · refine Or.inr (eq_top_iff.mpr fun x _ k _ ↦ ?_)
    by_cases hjk : j = k
    · subst hjk; simp [hj_top]
    · exact (hdich j k hjk).elim
        (fun hj_bot ↦ by have := hntj; exact (bot_ne_top (hj_bot.symm.trans hj_top)).elim)
        fun hk_top ↦ by simp [hk_top]

/-- In a finite nilpotent group `G` whose order `Nat.card G` is divisible by at least two distinct
primes, the only isolated subgroups are `⊥` and `⊤`. -/
theorem Group.IsNilpotent.isIsolated_iff_eq_bot_or_eq_top {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hcard : 2 ≤ (Nat.card G).primeFactors.card) {H : Subgroup G} :
    H.IsIsolated ↔ H = ⊥ ∨ H = ⊤ := by
  classical
  let ι := ↥(Nat.card G).primeFactors
  let P : (p : ι) → Sylow p.val G := fun p ↦
    let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩; default
  let e : (∀ p : ι, (P p : Subgroup G)) ≃* G := Group.IsNilpotent.sylowChoiceDirectProductEquiv P
  have hcop : ArePairwiseCoprimeMulTorsion (fun p : ι ↦ (P p : Subgroup G)) :=
    arePairwiseCoprimeMulTorsion_of_pairwise_natCoprime_card fun p q hpq ↦ by
      have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      have : Fact q.val.Prime := ⟨Nat.prime_of_mem_primeFactors q.property⟩
      exact IsPGroup.coprime_card_of_ne p.val q.val (fun h ↦ hpq (Subtype.ext h)) _ _
        (P p).isPGroup (P q).isPGroup
  have hnt_each : ∀ r : ι, Nontrivial (P r : Subgroup G) := fun r ↦ by
    obtain ⟨hr_prime, hr_dvd, hr_ne⟩ := Nat.mem_primeFactors.mp r.property
    have : Fact r.val.Prime := ⟨hr_prime⟩
    have hfac_pos : 1 ≤ (Nat.card G).factorization r.val :=
      (hr_prime.dvd_iff_one_le_factorization hr_ne).mp hr_dvd
    refine Finite.one_lt_card_iff_nontrivial.mp ?_
    rw [(P r).card_eq_multiplicity]
    exact lt_of_lt_of_le hr_prime.one_lt (Nat.le_self_pow (by omega) r.val)
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁₂⟩ :=
    Finset.one_lt_card_iff.mp (lt_of_lt_of_le (by decide : 1 < 2) hcard)
  have hnt : ∃ i j : ι, i ≠ j ∧ Nontrivial (P i : Subgroup G) ∧ Nontrivial (P j : Subgroup G) :=
    ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, fun h ↦ hp₁₂ (congrArg Subtype.val h),
      hnt_each ⟨p₁, hp₁⟩, hnt_each ⟨p₂, hp₂⟩⟩
  rw [← Subgroup.isIsolated_map_mulEquiv_iff e.symm, hcop.isIsolated_iff_eq_bot_or_eq_top hnt]
  have hbot : H.map (e.symm : G →* ∀ p : ι, (P p : Subgroup G)) = ⊥ ↔ H = ⊥ := by
    refine ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun h ↦ by simp [h]⟩
    have hmem : e.symm x ∈ H.map (e.symm : G →* ∀ p : ι, (P p : Subgroup G)) := ⟨x, hx, rfl⟩
    rw [h, Subgroup.mem_bot, map_eq_one_iff e.symm e.symm.injective] at hmem
    exact Subgroup.mem_bot.mpr hmem
  have htop : H.map (e.symm : G →* ∀ p : ι, (P p : Subgroup G)) = ⊤ ↔ H = ⊤ := by
    refine ⟨fun h ↦ eq_top_iff.mpr fun x _ ↦ ?_,
      fun h ↦ eq_top_iff.mpr fun y _ ↦ ⟨e y, h ▸ Subgroup.mem_top _, by simp⟩⟩
    have hx : e.symm x ∈ H.map (e.symm : G →* ∀ p : ι, (P p : Subgroup G)) := by
      rw [h]; exact Subgroup.mem_top _
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, hyx⟩
    exact e.symm.injective hyx ▸ hy
  rw [hbot, htop]

end CoprimeProducts

/-! ### 3. Graph Subgroups and Right-Factor-Disjoint Goursat Bijection -/

namespace Subgroup

section GraphSubgroup
variable {B A : Type*} [Group B] [Group A]

/-- The graph subgroup `{(u, φ u) | u ∈ U} ≤ B × A` of `U : Subgroup B` and `φ : U →* A`. -/
@[expose] def graphSubgroup (U : Subgroup B) (φ : U →* A) : Subgroup (B × A) :=
  (U.subtype.prod φ).range

/-- Definitional presentation of `Subgroup.graphSubgroup` as the range of `U.subtype.prod φ`. -/
theorem graphSubgroup_def (U : Subgroup B) (φ : U →* A) :
    graphSubgroup U φ = (U.subtype.prod φ).range := rfl

/-- Membership criterion for `Subgroup.graphSubgroup U φ`. -/
@[simp, grind =]
theorem mem_graphSubgroup_iff {U : Subgroup B} {φ : U →* A} {x : B × A} :
    x ∈ graphSubgroup U φ ↔ ∃ hx : x.1 ∈ U, φ ⟨x.1, hx⟩ = x.2 :=
  ⟨fun ⟨u, h⟩ ↦ h ▸ ⟨u.property, rfl⟩, fun ⟨hx, hEq⟩ ↦ ⟨⟨x.1, hx⟩, Prod.ext rfl hEq⟩⟩

/-- Canonical group isomorphism `U ≃* graphSubgroup U φ` sending `u` to `((u : B), φ u)`. -/
@[expose] def graphSubgroupMulEquiv (U : Subgroup B) (φ : U →* A) : U ≃* graphSubgroup U φ where
  toFun u := ⟨((u : B), φ u), mem_graphSubgroup_iff.mpr ⟨u.property, rfl⟩⟩
  invFun g := ⟨(g : B × A).1, (mem_graphSubgroup_iff.mp g.property).1⟩
  left_inv _ := Subtype.ext rfl
  right_inv g := Subtype.ext (Prod.ext rfl (mem_graphSubgroup_iff.mp g.property).2)
  map_mul' u v := Subtype.ext (Prod.ext rfl (map_mul φ u v))

/-- Definitional unfolding of `Subgroup.graphSubgroupMulEquiv`. -/
theorem graphSubgroupMulEquiv_def (U : Subgroup B) (φ : U →* A) :
    graphSubgroupMulEquiv U φ =
      { toFun := fun u ↦ ⟨((u : B), φ u), mem_graphSubgroup_iff.mpr ⟨u.property, rfl⟩⟩
        invFun := fun g ↦ ⟨(g : B × A).1, (mem_graphSubgroup_iff.mp g.property).1⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun g ↦ Subtype.ext (Prod.ext rfl (mem_graphSubgroup_iff.mp g.property).2)
        map_mul' := fun u v ↦ Subtype.ext (Prod.ext rfl (map_mul φ u v)) } := rfl

/-- Evaluation of `Subgroup.graphSubgroupMulEquiv` on `u : U`. -/
@[simp, grind =]
theorem graphSubgroupMulEquiv_apply (U : Subgroup B) (φ : U →* A) (u : U) :
    graphSubgroupMulEquiv U φ u =
        ⟨((u : B), φ u), mem_graphSubgroup_iff.mpr ⟨u.property, rfl⟩⟩ := rfl

/-- Evaluation of `(Subgroup.graphSubgroupMulEquiv U φ).symm` projects to the first coordinate. -/
@[simp, grind =]
theorem graphSubgroupMulEquiv_symm_apply (U : Subgroup B) (φ : U →* A)
    (g : graphSubgroup U φ) :
    (graphSubgroupMulEquiv U φ).symm g =
        ⟨(g : B × A).1, (mem_graphSubgroup_iff.mp g.property).1⟩ := rfl

/-- Cardinality identity `Nat.card ↥(graphSubgroup U φ) = Nat.card U`. -/
theorem natCard_graphSubgroup (U : Subgroup B) (φ : U →* A) :
    Nat.card ↥(graphSubgroup U φ) = Nat.card U :=
  (Nat.card_congr (graphSubgroupMulEquiv U φ).toEquiv).symm

/-- First coordinate projection of `Subgroup.graphSubgroup U φ` recovers `U`. -/
@[simp, grind =]
theorem map_fst_graphSubgroup (U : Subgroup B) (φ : U →* A) :
    (graphSubgroup U φ).map (MonoidHom.fst B A) = U := by
  ext b; simp only [mem_map, MonoidHom.coe_fst, Prod.exists, mem_graphSubgroup_iff]
  exact ⟨fun ⟨_, _, ⟨hb, _⟩, hEq⟩ ↦ hEq ▸ hb, fun hb ↦ ⟨b, φ ⟨b, hb⟩, ⟨hb, rfl⟩, rfl⟩⟩

/-- Every graph subgroup `graphSubgroup U φ` meets `⊥ × ⊤` trivially. -/
@[simp, grind =]
theorem graphSubgroup_inf_prod_bot_top (U : Subgroup B) (φ : U →* A) :
    graphSubgroup U φ ⊓ Subgroup.prod ⊥ ⊤ = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨b, a⟩ ⟨hgraph, hbot, -⟩
  obtain rfl : b = 1 := mem_bot.mp hbot
  obtain ⟨h1, hEq⟩ := mem_graphSubgroup_iff.mp hgraph
  have h1_eq : (⟨(1, a).1, h1⟩ : U) = 1 := rfl
  rw [h1_eq, map_one] at hEq; subst hEq; exact mem_bot.mpr rfl

/-- When `H ≤ B × A` meets `⊥ × ⊤` trivially, the restricted first projection induces a canonical
group isomorphism `H ≃* H.map (MonoidHom.fst B A)`. -/
@[expose] noncomputable def fstMulEquivOfInfProdBotTopEqBot {H : Subgroup (B × A)}
    (hH : H ⊓ Subgroup.prod ⊥ ⊤ = ⊥) : H ≃* H.map (MonoidHom.fst B A) :=
  MulEquiv.ofBijective ((MonoidHom.fst B A).subgroupMap H)
    ⟨fun x y hxy ↦ by
      have hfst : ((x⁻¹ * y : H) : B × A).1 = 1 := by
        have hx1 : (x : B × A).1 = (y : B × A).1 := congrArg Subtype.val hxy
        simp [hx1]
      have hmem : ((x⁻¹ * y : H) : B × A) ∈ H ⊓ Subgroup.prod ⊥ ⊤ :=
        ⟨(x⁻¹ * y).property, mem_bot.mpr hfst, mem_top _⟩
      exact inv_mul_eq_one.mp (Subtype.ext (mem_bot.mp (hH ▸ hmem))),
     (MonoidHom.fst B A).subgroupMap_surjective H⟩

private lemma fstMulEquivOfInfProdBotTopEqBot_symm_snd {H : Subgroup (B × A)}
    (hH : H ⊓ Subgroup.prod ⊥ ⊤ = ⊥) {b : B} {a : A} (hba : (b, a) ∈ H)
    (hb : b ∈ H.map (MonoidHom.fst B A)) :
    (((MonoidHom.snd B A).comp H.subtype).comp
      (fstMulEquivOfInfProdBotTopEqBot hH).symm.toMonoidHom) ⟨b, hb⟩ = a := by
  have he : fstMulEquivOfInfProdBotTopEqBot hH ⟨(b, a), hba⟩ = ⟨b, hb⟩ := Subtype.ext rfl
  have hsymm : (fstMulEquivOfInfProdBotTopEqBot hH).symm ⟨b, hb⟩ = ⟨(b, a), hba⟩ :=
    (fstMulEquivOfInfProdBotTopEqBot hH).symm_apply_eq.mpr he.symm
  change ((MonoidHom.snd B A).comp H.subtype)
    ((fstMulEquivOfInfProdBotTopEqBot hH).symm ⟨b, hb⟩) = a
  rw [hsymm]; rfl

variable (B A) in
/-- Goursat equivalence between subgroups `H ≤ B × A` meeting `⊥ × ⊤` trivially and pairs
`(U : Subgroup B) × (U →* A)` via `Subgroup.graphSubgroup`. -/
@[expose] noncomputable def disjointRightProdEquiv :
    {H : Subgroup (B × A) // H ⊓ Subgroup.prod ⊥ ⊤ = ⊥} ≃ (U : Subgroup B) × (U →* A) where
  toFun H := ⟨H.val.map (MonoidHom.fst B A),
    ((MonoidHom.snd B A).comp H.val.subtype).comp
      (fstMulEquivOfInfProdBotTopEqBot H.property).symm.toMonoidHom⟩
  invFun p := ⟨graphSubgroup p.1 p.2, graphSubgroup_inf_prod_bot_top p.1 p.2⟩
  left_inv H := by
    ext ⟨b, a⟩; rw [mem_graphSubgroup_iff]
    refine ⟨fun ⟨hb, hEq⟩ ↦ ?_, fun hba ↦ ?_⟩
    · rcases mem_map.mp hb with ⟨⟨b', a'⟩, hba', rfl⟩
      exact (hEq.symm.trans (fstMulEquivOfInfProdBotTopEqBot_symm_snd H.property hba' hb)) ▸ hba'
    · exact ⟨⟨(b, a), hba, rfl⟩,
        fstMulEquivOfInfProdBotTopEqBot_symm_snd H.property hba ⟨(b, a), hba, rfl⟩⟩
  right_inv := by
    rintro ⟨U, φ⟩
    have hU : (graphSubgroup U φ).map (MonoidHom.fst B A) = U := map_fst_graphSubgroup U φ
    refine Sigma.ext hU (heq_of_cast_eq (congrArg (fun V : Subgroup B ↦ V →* A) hU)
      (MonoidHom.ext fun u ↦ ?_))
    have hcast : ∀ (U' : Subgroup B) (h : U' = U) (ψ : U' →* A),
        (cast (congrArg (fun V : Subgroup B ↦ V →* A) h) ψ : U →* A) u =
          ψ ⟨u.val, h.symm ▸ u.property⟩ := by rintro _ rfl _; rfl
    rw [hcast _ hU]
    exact fstMulEquivOfInfProdBotTopEqBot_symm_snd (graphSubgroup_inf_prod_bot_top U φ)
      (mem_graphSubgroup_iff.mpr ⟨u.property, rfl⟩) (hU.symm ▸ u.property)

variable (B A) in
/-- Definitional unfolding of `Subgroup.disjointRightProdEquiv`. -/
theorem disjointRightProdEquiv_def :
    (disjointRightProdEquiv B A :
        {H : Subgroup (B × A) // H ⊓ Subgroup.prod ⊥ ⊤ = ⊥} → (U : Subgroup B) × (U →* A)) =
      fun H ↦ ⟨H.val.map (MonoidHom.fst B A),
        ((MonoidHom.snd B A).comp H.val.subtype).comp
          (fstMulEquivOfInfProdBotTopEqBot H.property).symm.toMonoidHom⟩ := rfl

/-- First Sigma component of `Subgroup.disjointRightProdEquiv B A H` is `H.1.map fst`. -/
@[simp, grind =]
theorem disjointRightProdEquiv_apply_fst
    (H : {H : Subgroup (B × A) // H ⊓ Subgroup.prod ⊥ ⊤ = ⊥}) :
    (disjointRightProdEquiv B A H).1 = H.val.map (MonoidHom.fst B A) := rfl

/-- Second Sigma component of `Subgroup.disjointRightProdEquiv B A H` maps `b` to `a` whenever
`(b, a) ∈ H.1`. -/
theorem disjointRightProdEquiv_apply_snd_apply
    (H : {H : Subgroup (B × A) // H ⊓ Subgroup.prod ⊥ ⊤ = ⊥}) {b : B} {a : A}
    (hba : (b, a) ∈ H.val) :
    (disjointRightProdEquiv B A H).2 ⟨b, ⟨(b, a), hba, rfl⟩⟩ = a :=
  fstMulEquivOfInfProdBotTopEqBot_symm_snd H.property hba ⟨(b, a), hba, rfl⟩

/-- Inverse of `Subgroup.disjointRightProdEquiv` constructs `Subgroup.graphSubgroup`. -/
@[simp, grind =]
theorem disjointRightProdEquiv_symm_apply (p : (U : Subgroup B) × (U →* A)) :
    (disjointRightProdEquiv B A).symm p =
      ⟨graphSubgroup p.1 p.2, graphSubgroup_inf_prod_bot_top p.1 p.2⟩ := rfl

/-- Any subgroup `H ≤ B × A` meeting `⊥ × ⊤` trivially has the same `Nat.card` as its first
coordinate projection `H.map (MonoidHom.fst B A)`. -/
theorem natCard_eq_of_inf_prod_bot_top_eq_bot {H : Subgroup (B × A)}
    (hH : H ⊓ Subgroup.prod ⊥ ⊤ = ⊥) :
    Nat.card H = Nat.card ↥(H.map (MonoidHom.fst B A)) :=
  Nat.card_congr (fstMulEquivOfInfProdBotTopEqBot hH).toEquiv

end GraphSubgroup
end Subgroup

/-! ### 4. Elementary Abelian Complements and Finite Abelian `p`-Group Classification -/

section AbelianPGroup

namespace Subgroup

/-- Every subgroup of an elementary abelian `p`-group (`p` prime) is isolated. -/
theorem IsElemAbelian.isIsolated {p : ℕ} {G : Type*} [Group G] (hp : p.Prime)
    (hG : (⊤ : Subgroup G).IsElemAbelian p) (H : Subgroup G) : H.IsIsolated := by
  rw [isIsolated_iff_pow]; intro x n hxn
  have hxp : x ^ p = 1 := hG.pow_eq_one (mem_top x)
  by_cases hpn : p ∣ n
  · obtain ⟨k, rfl⟩ := hpn; exact Or.inr (by rw [pow_mul, hxp, one_pow])
  · exact Or.inl (mem_of_pow_mem_of_coprime (hxp ▸ H.one_mem) hxn
      (hp.coprime_iff_not_dvd.mpr hpn))

private lemma exists_isComplement'_quillen {p : ℕ} {G : Type*} [Group G] [Fact p.Prime]
    (E : QuillenCategory p G) (H' : Subgroup ↥E.subgroup) :
    ∃ K' : Subgroup ↥E.subgroup, Subgroup.IsComplement' H' K' := by
  let P : Submodule (ZMod p) (Additive ↥E.subgroup) :=
    { H'.toAddSubgroup with
      smul_mem' := fun c x hx ↦ by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact H'.toAddSubgroup.nsmul_mem hx c.val }
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl P
  let K' : Subgroup ↥E.subgroup := Q.toAddSubgroup.toSubgroup'
  refine ⟨K', ?_⟩
  rw [isComplement'_def, isComplement_iff_bijective]
  let eProd : H' × K' ≃ ↥P × ↥Q :=
    { toFun := fun x ↦ ((⟨Additive.ofMul x.1.val, x.1.property⟩ : ↥P),
        (⟨Additive.ofMul x.2.val, x.2.property⟩ : ↥Q))
      invFun := fun y ↦ ((⟨Additive.toMul y.1.val, y.1.property⟩ : H'),
          (⟨Additive.toMul y.2.val, y.2.property⟩ : K'))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : (fun x : H' × K' ↦ (x.1 : ↥E.subgroup) * (x.2 : ↥E.subgroup)) =
      Additive.toMul ∘ Submodule.prodEquivOfIsCompl P Q hQ ∘ eProd := rfl
  rw [hcomp]
  exact Additive.toMul.bijective.comp ((Submodule.prodEquivOfIsCompl P Q hQ).bijective.comp
    eProd.bijective)

/-- Every subgroup `H` of an elementary abelian `p`-group (`p` prime) admits a complementary
subgroup `K ≤ G` (`Subgroup.IsComplement' H K`). -/
theorem IsElemAbelian.exists_isComplement' {p : ℕ} {G : Type*} [Group G] (hp : p.Prime)
    (hG : (⊤ : Subgroup G).IsElemAbelian p) (H : Subgroup G) :
    ∃ K : Subgroup G, Subgroup.IsComplement' H K := by
  have : Fact p.Prime := ⟨hp⟩
  let eTop : ↥(⟨⊤, hG⟩ : QuillenCategory p G).subgroup ≃* G := Subgroup.topEquiv
  obtain ⟨K', hK'⟩ := exists_isComplement'_quillen ⟨⊤, hG⟩ (H.comap eTop.toMonoidHom)
  let K : Subgroup G := K'.map eTop.toMonoidHom
  refine ⟨K, ?_⟩
  rw [isComplement'_def, isComplement_iff_bijective] at hK' ⊢
  let eHK : H × K ≃ ↥(H.comap eTop.toMonoidHom) × ↥K' :=
    { toFun := fun x ↦
        (⟨eTop.symm x.1.val, by simp⟩,
         ⟨eTop.symm x.2.val, by
           rcases mem_map.mp x.2.property with ⟨k, hk, hEq⟩
           exact (eTop.symm_apply_eq.mpr hEq.symm) ▸ hk⟩)
      invFun := fun y ↦
        (⟨eTop y.1.val, y.1.property⟩, ⟨eTop y.2.val, mem_map_of_mem eTop.toMonoidHom y.2.property⟩)
      left_inv := fun x ↦ Prod.ext (Subtype.ext (eTop.apply_symm_apply x.1.val))
        (Subtype.ext (eTop.apply_symm_apply x.2.val))
      right_inv := fun y ↦ Prod.ext (Subtype.ext (eTop.symm_apply_apply y.1.val))
        (Subtype.ext (eTop.symm_apply_apply y.2.val)) }
  have hcomp : (fun x : H × K ↦ (x.1 : G) * (x.2 : G)) =
      eTop ∘ (fun y : ↥(H.comap eTop.toMonoidHom) × ↥K' ↦ (y.1 : _) * (y.2 : _)) ∘ eHK := by
    funext x; change (x.1 : G) * (x.2 : G) = eTop (eTop.symm x.1.val * eTop.symm x.2.val)
    rw [map_mul, eTop.apply_symm_apply, eTop.apply_symm_apply]
  rw [hcomp]
  exact eTop.bijective.comp (hK'.comp eHK.bijective)

end Subgroup

namespace IsPGroup
variable {G : Type*} [CommGroup G] [Finite G] {p : ℕ}

/-- In a finite commutative `p`-group (`p` prime), every proper isolated subgroup `H < ⊤` is
strictly contained in `(⊤ : Subgroup G).ohm p 1`. -/
theorem lt_top_ohm_one_of_ne_top_of_isIsolated (hp : p.Prime) (hG : IsPGroup p G)
    {H : Subgroup G} (hne : H ≠ ⊤) (hiso : H.IsIsolated) :
    H < (⊤ : Subgroup G).ohm p 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (G ⧸ H) := QuotientGroup.nontrivial_iff.mpr hne
  have hquot : IsPGroup p (G ⧸ H) := hG.to_quotient H
  obtain ⟨q, -, hq_ord⟩ := hquot.exists_mem_center_orderOf_eq_prime
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  have hy_notMem : y ∉ H := fun hyH ↦ by
    rw [(QuotientGroup.eq_one_iff y).mpr hyH, orderOf_one] at hq_ord
    exact hp.ne_one hq_ord.symm
  have hyp_mem : y ^ p ∈ H := (QuotientGroup.eq_one_iff (y ^ p)).mp <| by
    rw [QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one]
  have hyp_eq : y ^ p = 1 :=
    ((Subgroup.isIsolated_iff_pow.mp hiso) y p hyp_mem).resolve_left hy_notMem
  have hy_ohm : y ∈ (⊤ : Subgroup G).ohm p 1 :=
    Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top y) (by simpa only [pow_one] using hyp_eq)
  have hle : H ≤ (⊤ : Subgroup G).ohm p 1 := fun h hh ↦ by
    have hhy_notMem : h * y ∉ H := fun hmem ↦ hy_notMem ((H.mul_mem_cancel_left hh).mp hmem)
    have hhy_pow : (h * y) ^ p = h ^ p := by rw [mul_pow, hyp_eq, mul_one]
    have hhp_eq : h ^ p = 1 := hhy_pow ▸
      ((Subgroup.isIsolated_iff_pow.mp hiso) (h * y) p (hhy_pow ▸ H.pow_mem hh p)).resolve_left
        hhy_notMem
    exact Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top h) (by simpa only [pow_one] using hhp_eq)
  exact lt_of_le_not_ge hle fun hge ↦ hy_notMem (hge hy_ohm)

/-- In a finite commutative `p`-group (`p` prime), if `G` possesses a maximal isolated subgroup
`H`, then `G` is elementary abelian at `p`. -/
theorem isElemAbelian_top_of_isCoatom_of_isIsolated (hp : p.Prime) (hG : IsPGroup p G)
    {H : Subgroup G} (hmax : IsCoatom H) (hiso : H.IsIsolated) :
    (⊤ : Subgroup G).IsElemAbelian p := by
  have htop : (⊤ : Subgroup G).ohm p 1 = ⊤ :=
    hmax.2 _ (hG.lt_top_ohm_one_of_ne_top_of_isIsolated hp hmax.1 hiso)
  refine ⟨inferInstance, fun x _ ↦ ?_⟩
  have hx : x ∈ (⊤ : Subgroup G).ohm p 1 := by rw [htop]; exact Subgroup.mem_top x
  simpa only [Subgroup.mem_top_ohm_iff_pow_eq_one, pow_one] using hx

/-- In a finite commutative `p`-group (`p` prime), every maximal isolated subgroup `H` admits a
complementary subgroup `K ≤ G`. -/
theorem exists_isComplement'_of_isCoatom_of_isIsolated (hp : p.Prime) (hG : IsPGroup p G)
    {H : Subgroup G} (hmax : IsCoatom H) (hiso : H.IsIsolated) :
    ∃ K : Subgroup G, Subgroup.IsComplement' H K :=
  (hG.isElemAbelian_top_of_isCoatom_of_isIsolated hp hmax hiso).exists_isComplement' hp H

/-- Intrinsic characterization of isolated subgroups in a finite commutative `p`-group (`p` prime):
`H ≤ G` is isolated if and only if either `H = ⊤` or `H ⊓ (⊤).agemo p 1 = ⊥`. -/
theorem isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot (hp : p.Prime) (hG : IsPGroup p G)
    {H : Subgroup G} :
    H.IsIsolated ↔ H = ⊤ ∨ H ⊓ (⊤ : Subgroup G).agemo p 1 = ⊥ := by
  refine ⟨fun hiso ↦ ?_, ?_⟩
  · by_cases htop : H = ⊤
    · exact Or.inl htop
    · refine Or.inr (eq_bot_iff.mpr fun z ⟨hzH, hza⟩ ↦ Subgroup.mem_bot.mpr ?_)
      have hle := (hG.lt_top_ohm_one_of_ne_top_of_isIsolated hp htop hiso).le
      obtain ⟨x, hx⟩ := (Subgroup.mem_top_agemo_iff_exists_pow (p := p) (k := 1)).mp hza
      rw [pow_one] at hx
      rcases (Subgroup.isIsolated_iff_pow.mp hiso) x p (hx.symm ▸ hzH) with hxH | hxp1
      · have hohm := hle hxH
        rw [Subgroup.mem_top_ohm_iff_pow_eq_one, pow_one] at hohm
        exact hx.symm.trans hohm
      · exact hx.symm.trans hxp1
  · rintro (rfl | hdisj)
    · exact Subgroup.isIsolated_top
    · rw [Subgroup.isIsolated_iff_pow]; intro x n hxn
      by_cases hpn : p ∣ n
      · obtain ⟨m, rfl⟩ := hpn
        have hag : x ^ (p * m) ∈ (⊤ : Subgroup G).agemo p 1 :=
          Subgroup.mem_top_agemo_iff_exists_pow.mpr ⟨x ^ m, by rw [pow_one, ← pow_mul, mul_comm]⟩
        exact Or.inr (Subgroup.mem_bot.mp (hdisj ▸ ⟨hxn, hag⟩))
      · obtain ⟨k, hxk⟩ := hG x
        exact Or.inl (Subgroup.mem_of_pow_mem_of_coprime hxn (hxk ▸ H.one_mem)
          ((hp.coprime_iff_not_dvd.mpr hpn).symm.pow_right k))

/-- In a finite commutative `p`-group (`p` prime) satisfying `(⊤).ohm p 1 ≤ (⊤).agemo p 1`, the
only isolated subgroups are `⊥` and `⊤`. -/
theorem isIsolated_iff_eq_bot_or_eq_top_of_top_ohm_one_le_agemo_one (hp : p.Prime)
    (hG : IsPGroup p G) (hle : (⊤ : Subgroup G).ohm p 1 ≤ (⊤ : Subgroup G).agemo p 1)
    {H : Subgroup G} :
    H.IsIsolated ↔ H = ⊥ ∨ H = ⊤ := by
  refine ⟨fun hiso ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  by_cases htop : H = ⊤
  · exact Or.inr htop
  · have hH_le := (hG.lt_top_ohm_one_of_ne_top_of_isIsolated hp htop hiso).le.trans hle
    have hdisj :=
      (hG.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot hp).mp hiso |>.resolve_left htop
    exact Or.inl ((inf_eq_left.mpr hH_le).symm.trans hdisj)

end IsPGroup
end AbelianPGroup

/-! ### 5. Concrete `[Nontrivial]` Separation Witnesses -/

namespace Subgroup
section Witnesses

/-- In `Multiplicative (ZMod 4)`, the unique order-`2` subgroup `zpowers (ofAdd 2)` is nontrivial
and proper, yet fails `Subgroup.IsIsolated`. -/
theorem not_isIsolated_zpowers_two_zmod_four :
    let H : Subgroup (Multiplicative (ZMod 4)) := zpowers (Multiplicative.ofAdd 2)
    Nontrivial H ∧ H ≠ ⊤ ∧ ¬ H.IsIsolated := by
  dsimp only
  set H : Subgroup (Multiplicative (ZMod 4)) := zpowers (Multiplicative.ofAdd 2)
  have hnt : Nontrivial H := ⟨⟨1, H.one_mem⟩, ⟨Multiplicative.ofAdd 2, mem_zpowers _⟩, by decide⟩
  have h1_notMem : Multiplicative.ofAdd (1 : ZMod 4) ∉ H := fun hmem ↦ by
    obtain ⟨z, hz⟩ := mem_zpowers_iff.mp hmem
    have hsq : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1 := by
      rw [← hz, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        (by decide : (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1), one_zpow]
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1) hsq
  refine ⟨hnt, fun htop ↦ h1_notMem (htop ▸ mem_top _), fun hiso ↦ ?_⟩
  have hsq_mem : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ∈ H :=
    (by decide : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = Multiplicative.ofAdd 2) ▸ mem_zpowers _
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1)
    (((isIsolated_iff_pow.mp hiso) _ 2 hsq_mem).resolve_left h1_notMem)

/-- In `Multiplicative (ZMod 4)`, a subgroup `H` is isolated iff `H = ⊥` or `H = ⊤`. -/
theorem isIsolated_zmod_four_iff (H : Subgroup (Multiplicative (ZMod 4))) :
    H.IsIsolated ↔ H = ⊥ ∨ H = ⊤ := by
  have h2 : IsPGroup 2 (Multiplicative (ZMod 4)) := by
    refine IsPGroup.of_card (p := 2) (n := 2) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 4]; rfl
  refine h2.isIsolated_iff_eq_bot_or_eq_top_of_top_ohm_one_le_agemo_one Nat.prime_two
    (ohm_le_iff.mpr fun x _ hxp ↦ ?_)
  rw [mem_top_agemo_iff_exists_pow]
  exact (by decide : ∀ a : Multiplicative (ZMod 4),
    a ^ (2 ^ 1) = 1 → ∃ b : Multiplicative (ZMod 4), b ^ (2 ^ 1) = a) x hxp

/-- In `Multiplicative (ZMod 2) × Multiplicative (ZMod 3)`, the first factor `⊤ × ⊥` is nontrivial
with isolated coordinate factors, yet fails `Subgroup.IsIsolated`. -/
theorem not_isIsolated_prod_top_bot_zmod_two_three :
    let H₁ : Subgroup (Multiplicative (ZMod 2)) := ⊤
    let H₂ : Subgroup (Multiplicative (ZMod 3)) := ⊥
    Nontrivial ↥(H₁.prod H₂) ∧ H₁.IsIsolated ∧ H₂.IsIsolated ∧ ¬ (H₁.prod H₂).IsIsolated := by
  dsimp only
  let P := (⊤ : Subgroup (Multiplicative (ZMod 2))).prod (⊥ : Subgroup (Multiplicative (ZMod 3)))
  let g : Multiplicative (ZMod 2) × Multiplicative (ZMod 3) :=
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
  have hnt : Nontrivial ↥P :=
    ⟨⟨(1, 1), P.one_mem⟩, ⟨(Multiplicative.ofAdd 1, 1), ⟨trivial, Subgroup.mem_bot.mpr rfl⟩⟩,
      by decide⟩
  refine ⟨hnt, isIsolated_top, isIsolated_bot, fun hiso ↦ ?_⟩
  have hg_notMem : g ∉ P := fun ⟨_, hg2⟩ ↦
    (by decide : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1) (Subgroup.mem_bot.mp hg2)
  have hg_pow : g ^ 3 ∈ P :=
    ⟨trivial, Subgroup.mem_bot.mpr (by decide : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1)⟩
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 3 ≠ 1)
    (congrArg Prod.fst (((isIsolated_iff_pow.mp hiso) g 3 hg_pow).resolve_left hg_notMem))

/-- In `Multiplicative (ZMod 2) × Multiplicative (ZMod 3)`, the only isolated subgroups are `⊥` and
`⊤`. -/
theorem isIsolated_zmod_two_prod_zmod_three_iff
    (H : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) :
    H.IsIsolated ↔ H = ⊥ ∨ H = ⊤ := by
  have : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩
  have : Nontrivial (Multiplicative (ZMod 3)) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩
  have hcop : AreCoprimeMulTorsion (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) := by
    refine areCoprimeMulTorsion_of_natCoprime_card ?_
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      Fintype.card_multiplicative, ZMod.card 2, ZMod.card 3]
    decide
  exact hcop.isIsolated_iff_eq_bot_or_eq_top

private lemma fst_eq_one_of_mem_agemo_zmod_two_four {a : Multiplicative (ZMod 2)}
    {b : Multiplicative (ZMod 4)}
    (hag : (a, b) ∈ (⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))).agemo 2 1) :
    a = 1 := by
  obtain ⟨⟨y₁, _⟩, hy⟩ := mem_top_agemo_iff_exists_pow.mp hag
  have hfst := congrArg Prod.fst hy
  dsimp only at hfst
  rw [pow_one, sq, Prod.fst_mul, ← sq] at hfst
  exact hfst.symm.trans ((by decide : ∀ y : Multiplicative (ZMod 2), y ^ 2 = 1) y₁)

/-- In `G = Multiplicative (ZMod 2) × Multiplicative (ZMod 4)`, `G` is a finite commutative
`2`-group that is not elementary abelian, yet admits two distinct nontrivial proper isolated
subgroups (`⊤ × ⊥` and a twisted `graphSubgroup`), while neither `(⊤).agemo 2 1` nor `(⊤).ohm 2 1`
is isolated. -/
theorem zmod_two_prod_zmod_four_isolated_witness :
    let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 4)
    ∃ (φ : ↥(⊤ : Subgroup (Multiplicative (ZMod 2))) →* Multiplicative (ZMod 4)),
      let H₁ : Subgroup G := Subgroup.prod ⊤ ⊥
      let H₂ : Subgroup G := graphSubgroup ⊤ φ
      ¬ (⊤ : Subgroup G).IsElemAbelian 2 ∧
      Nontrivial H₁ ∧ H₁ ≠ ⊤ ∧ H₁.IsIsolated ∧
      Nontrivial H₂ ∧ H₂ ≠ ⊤ ∧ H₂.IsIsolated ∧
      H₁ ≠ H₂ ∧
      ¬ ((⊤ : Subgroup G).agemo 2 1).IsIsolated ∧
      ¬ ((⊤ : Subgroup G).ohm 2 1).IsIsolated := by
  dsimp only
  let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 4)
  have h2 : IsPGroup 2 G := by
    refine IsPGroup.of_card (p := 2) (n := 3) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative,
      Fintype.card_multiplicative, ZMod.card 2, ZMod.card 4]; rfl
  let ψ : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4) :=
    { toFun := fun u ↦ Multiplicative.ofAdd (2 * (Multiplicative.toAdd u).val : ZMod 4)
      map_one' := by decide
      map_mul' := by decide }
  let φ : ↥(⊤ : Subgroup (Multiplicative (ZMod 2))) →* Multiplicative (ZMod 4) :=
    ψ.comp (⊤ : Subgroup (Multiplicative (ZMod 2))).subtype
  refine ⟨φ, ?_⟩
  let H₁ : Subgroup G := Subgroup.prod ⊤ ⊥
  let H₂ : Subgroup G := graphSubgroup ⊤ φ
  have hnot_elem : ¬ (⊤ : Subgroup G).IsElemAbelian 2 := fun helem ↦
    (by decide : ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1)
      (helem.pow_eq_one (mem_top _))
  have hnt₁ : Nontrivial H₁ :=
    ⟨⟨(1, 1), H₁.one_mem⟩, ⟨(Multiplicative.ofAdd 1, 1), ⟨trivial, Subgroup.mem_bot.mpr rfl⟩⟩,
      by decide⟩
  have h₁_ne_top : H₁ ≠ ⊤ := fun htop ↦
    (by decide : Multiplicative.ofAdd (1 : ZMod 4) ≠ 1)
      (Subgroup.mem_bot.mp ((htop ▸ mem_top ((1, Multiplicative.ofAdd 1) : G)).2))
  have h₁_iso : H₁.IsIsolated := by
    rw [h2.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot Nat.prime_two]
    refine Or.inr (eq_bot_iff.mpr ?_); rintro ⟨a, b⟩ ⟨⟨-, hb⟩, hag⟩
    obtain rfl : b = 1 := Subgroup.mem_bot.mp hb
    obtain rfl : a = 1 := fst_eq_one_of_mem_agemo_zmod_two_four hag
    exact Subgroup.mem_bot.mpr rfl
  have hnt₂ : Nontrivial H₂ :=
    ⟨⟨(1, 1), H₂.one_mem⟩, ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 2),
      mem_graphSubgroup_iff.mpr ⟨trivial, by change ψ (Multiplicative.ofAdd 1) = _; decide⟩⟩,
      by decide⟩
  have h₂_ne_top : H₂ ≠ ⊤ := fun htop ↦ by
    obtain ⟨h1, hEq⟩ := mem_graphSubgroup_iff.mp
      (htop ▸ mem_top ((1, Multiplicative.ofAdd 1) : G))
    have hval : φ ⟨1, h1⟩ = 1 := by change ψ 1 = 1; decide
    exact (by decide : (1 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 1) (hval.symm.trans hEq)
  have h₂_iso : H₂.IsIsolated := by
    rw [h2.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot Nat.prime_two]
    refine Or.inr (eq_bot_iff.mpr ?_); rintro ⟨a, b⟩ ⟨hgraph, hag⟩
    obtain rfl : a = 1 := fst_eq_one_of_mem_agemo_zmod_two_four hag
    exact graphSubgroup_inf_prod_bot_top ⊤ φ ▸ ⟨hgraph, Subgroup.mem_bot.mpr rfl, trivial⟩
  have h₁₂_ne : H₁ ≠ H₂ := fun hEq ↦ by
    have hmem : (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 4))) ∈ H₂ :=
      hEq ▸ ⟨trivial, Subgroup.mem_bot.mpr rfl⟩
    obtain ⟨hu, hφ⟩ := mem_graphSubgroup_iff.mp hmem
    have hval : φ ⟨Multiplicative.ofAdd 1, hu⟩ = Multiplicative.ofAdd 2 := by
      change ψ (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 2; decide
    exact (by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1) (hval.symm.trans hφ)
  let w : G := (1, Multiplicative.ofAdd 2)
  have hw_agemo : w ∈ (⊤ : Subgroup G).agemo 2 1 :=
    mem_top_agemo_iff_exists_pow.mpr ⟨(1, Multiplicative.ofAdd 1), by decide⟩
  have hw_ohm : w ∈ (⊤ : Subgroup G).ohm 2 1 := mem_top_ohm_iff_pow_eq_one.mpr (by decide)
  have hw_ne1 : w ≠ 1 := by decide
  have hag_not_iso : ¬ ((⊤ : Subgroup G).agemo 2 1).IsIsolated := by
    rw [h2.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot Nat.prime_two]
    rintro (htop | hbot)
    · have hmem : ((Multiplicative.ofAdd 1, 1) : G) ∈ (⊤ : Subgroup G).agemo 2 1 := by
        rw [htop]; exact mem_top _
      exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
        (fst_eq_one_of_mem_agemo_zmod_two_four hmem)
    · exact hw_ne1 (Subgroup.mem_bot.mp (hbot ▸ ⟨hw_agemo, hw_agemo⟩))
  have hohm_not_iso : ¬ ((⊤ : Subgroup G).ohm 2 1).IsIsolated := by
    rw [h2.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot Nat.prime_two]
    rintro (htop | hbot)
    · have hmem : ((1, Multiplicative.ofAdd 1) : G) ∈ (⊤ : Subgroup G).ohm 2 1 := by
        rw [htop]; exact mem_top _
      exact (by decide : ((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 4)) ^
        (2 ^ 1) ≠ 1) (mem_top_ohm_iff_pow_eq_one.mp hmem)
    · exact hw_ne1 (Subgroup.mem_bot.mp (hbot ▸ ⟨hw_ohm, hw_agemo⟩))
  exact ⟨hnot_elem, hnt₁, h₁_ne_top, h₁_iso, hnt₂, h₂_ne_top, h₂_iso, h₁₂_ne,
    hag_not_iso, hohm_not_iso⟩

/-- In the non-abelian finite `2`-group `DihedralGroup 4` of order `8`, both the reflection subgroup
`zpowers (sr 0)` and the maximal cyclic rotation subgroup `R = zpowers (r 1)` are nontrivial proper
isolated subgroups, while `DihedralGroup 4` is not elementary abelian and
`R ⊓ (⊤).agemo 2 1 ≠ ⊥` (witnessing sharpness of commutativity in
`IsPGroup.isElemAbelian_top_of_isCoatom_of_isIsolated` and
`IsPGroup.isIsolated_iff_eq_top_or_inf_top_agemo_one_eq_bot`). -/
theorem dihedralGroup_four_isolated_witness :
    let S : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0)
    let R : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 1)
    IsPGroup 2 (DihedralGroup 4) ∧
    Nontrivial S ∧ S ≠ ⊤ ∧ S.IsIsolated ∧
    Nontrivial R ∧ IsCoatom R ∧ R.IsIsolated ∧
    ¬ (⊤ : Subgroup (DihedralGroup 4)).IsElemAbelian 2 ∧
    R ⊓ (⊤ : Subgroup (DihedralGroup 4)).agemo 2 1 ≠ ⊥ := by
  dsimp only
  set S : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0)
  set R : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 1)
  have h2 : IsPGroup 2 (DihedralGroup 4) := by
    refine IsPGroup.of_card (p := 2) (n := 3) ?_
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]; rfl
  have hntS : Nontrivial S := ⟨⟨1, S.one_mem⟩, ⟨DihedralGroup.sr 0, mem_zpowers _⟩, by decide⟩
  have hmemS : ∀ g : DihedralGroup 4, g ∈ S ↔ g = 1 ∨ g = DihedralGroup.sr 0 := fun g ↦ by
    refine ⟨fun hg ↦ ?_, by rintro (rfl | rfl); exacts [S.one_mem, mem_zpowers _]⟩
    obtain ⟨z, rfl⟩ := mem_zpowers_iff.mp hg
    have hsq : (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = 1 := by decide
    obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact Or.inl (by rw [zpow_natCast, pow_mul, hsq, one_pow])
    · exact Or.inr (by rw [zpow_natCast, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one])
    · exact Or.inl (by rw [zpow_neg, zpow_natCast, pow_mul, hsq, one_pow, inv_one])
    · refine Or.inr ?_
      rw [zpow_neg, zpow_natCast, pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
      decide
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
    have := (hmemS (DihedralGroup.r 1)).mp (htop ▸ mem_top _); revert this; decide
  have hpow4_all : ∀ y : DihedralGroup 4, y ^ 4 = 1 := by decide
  have hpow2_all : ∀ y : DihedralGroup 4, y ^ 2 ≠ DihedralGroup.sr 0 := by decide
  have hpow3_all : ∀ y : DihedralGroup 4, y ≠ DihedralGroup.sr 0 →
      y ^ 3 ≠ DihedralGroup.sr 0 := by decide
  have hS_iso : S.IsIsolated := by
    rw [isIsolated_iff_pow]; intro x n hxn
    rcases (hmemS (x ^ n)).mp hxn with h1 | hsr0
    · exact Or.inr h1
    · by_cases hx : x ∈ S
      · exact Or.inl hx
      · exfalso
        have hx_ne : x ≠ DihedralGroup.sr 0 := fun h ↦ hx ((hmemS x).mpr (Or.inr h))
        have hmod : x ^ n = x ^ (n % 4) := by
          conv_lhs => rw [← Nat.mod_add_div n 4]
          rw [pow_add, pow_mul, hpow4_all x, one_pow, mul_one]
        rw [hmod] at hsr0
        have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
        interval_cases n % 4
        · exact (by decide : (1 : DihedralGroup 4) ≠ DihedralGroup.sr 0) hsr0
        · exact hx_ne (by simpa using hsr0)
        · exact hpow2_all x hsr0
        · exact hpow3_all x hx_ne hsr0
  have hntR : Nontrivial R := ⟨⟨1, R.one_mem⟩, ⟨DihedralGroup.r 1, mem_zpowers _⟩, by decide⟩
  have hmemR : ∀ g : DihedralGroup 4, g ∈ R ↔ ∃ i : ZMod 4, g = DihedralGroup.r i := fun g ↦
    ⟨fun hg ↦ let ⟨z, hz⟩ := mem_zpowers_iff.mp hg; ⟨(z : ZMod 4), by simp [← hz]⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ mem_zpowers_iff.mpr ⟨(i.val : ℤ), by simp⟩⟩
  have hsr_notMemR : ∀ i : ZMod 4, DihedralGroup.sr i ∉ R := fun _ hi ↦
    let ⟨_, hj⟩ := (hmemR _).mp hi; nomatch hj
  have hR_coatom : IsCoatom R := by
    refine ⟨fun htop ↦ hsr_notMemR 0 (htop ▸ mem_top _), fun K hRK ↦ eq_top_iff.mpr fun g _ ↦ ?_⟩
    obtain ⟨x, hxK, hxR⟩ : ∃ x ∈ K, x ∉ R := by
      by_contra hall; push Not at hall; exact hRK.ne (le_antisymm hRK.le hall)
    cases x with
    | r i => exact (hxR ((hmemR _).mpr ⟨i, rfl⟩)).elim
    | sr i =>
      cases g with
      | r j => exact hRK.le ((hmemR _).mpr ⟨j, rfl⟩)
      | sr j =>
        have hprod : DihedralGroup.sr i * DihedralGroup.r (j - i) = DihedralGroup.sr j := by simp
        exact hprod ▸ K.mul_mem hxK (hRK.le ((hmemR _).mpr ⟨j - i, rfl⟩))
  have hR_iso : R.IsIsolated := by
    rw [isIsolated_iff_pow]; intro x n hxn
    cases x with
    | r i => exact Or.inl ((hmemR _).mpr ⟨i, rfl⟩)
    | sr i =>
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact Or.inr (by rw [pow_mul, (by decide : ∀ j : ZMod 4, (DihedralGroup.sr j) ^ 2 = 1),
          one_pow])
      · exfalso
        have hpow_sr : (DihedralGroup.sr i) ^ (2 * k + 1) = DihedralGroup.sr i := by
          rw [pow_add, pow_mul, (by decide : ∀ j : ZMod 4, (DihedralGroup.sr j) ^ 2 = 1),
            one_pow, one_mul, pow_one]
        exact hsr_notMemR i (hpow_sr ▸ hxn)
  have hnot_elem : ¬ (⊤ : Subgroup (DihedralGroup 4)).IsElemAbelian 2 := fun helem ↦
    dihedralGroup_four_r_one_sq_ne_one (helem.pow_eq_one (mem_top _))
  have hinf_ne_bot : R ⊓ (⊤ : Subgroup (DihedralGroup 4)).agemo 2 1 ≠ ⊥ := fun hbot ↦ by
    have hr2_ag : DihedralGroup.r 2 ∈ (⊤ : Subgroup (DihedralGroup 4)).agemo 2 1 :=
      (by decide : (DihedralGroup.r 1 : DihedralGroup 4) ^ (2 ^ 1) = DihedralGroup.r 2) ▸
        pow_mem_agemo (mem_top _)
    exact (by decide : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1)
      (Subgroup.mem_bot.mp (hbot ▸ ⟨(hmemR _).mpr ⟨2, rfl⟩, hr2_ag⟩))
  exact ⟨h2, hntS, hS_ne_top, hS_iso, hntR, hR_coatom, hR_iso, hnot_elem, hinf_ne_bot⟩

end Witnesses
end Subgroup
