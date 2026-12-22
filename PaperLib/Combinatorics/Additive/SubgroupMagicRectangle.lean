module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Coset.Basic

/-!
# Subgroup Magic Rectangles and Involution Sums in Finite Abelian Groups

This module develops the total-sum theorem for finite additive abelian groups in terms of additive
involutions (Combe and Nelson, *Australas. J. Combin.* **35** (2006), 193–210) together with the
theory of subgroup magic rectangles over finite abelian groups and cyclic modular groups
$\mathbb{Z}/(mn)\mathbb{Z}$ (Karthik, Venkatesan, and Paramasivam, *Proc. IWOCA 2025*, Lecture
Notes in Comput. Sci., Springer, 2025):

1. **Additive involutions and the elementary $2$-torsion subgroup (`Additive.involutionSet`,
   `Additive.elemTwoTorsionSubgroup`)**: elements $g \neq 0$ satisfying $g = -g$ (equivalently
   $\mathrm{addOrderOf}(g) = 2$), their relation to $\{g \in \Gamma : 2 \cdot g = 0\}$, and the
   Combe–Nelson theorem showing that $\sum_{g \in \Gamma} g$ equals the unique involution $g_0$
   when $\mathrm{involutionSet}(\Gamma) = \{g_0\}$ and vanishes otherwise—with specializations to
   odd-order groups and to $\mathbb{Z}/\nu\mathbb{Z}$.
2. **Subgroup magic rectangles (`Additive.IsSubgroupMagicRectangle`)**: bijective $m \times n$
   arrays $S : \mathrm{Fin}\,m \to \mathrm{Fin}\,n \to \Gamma$ whose row sums form a subgroup
   $H_1 \le \Gamma$ of cardinality $m$ and whose column sums form a subgroup $H_2 \le \Gamma$ of
   cardinality $n$, together with dimension positivity, group cardinality $|\Gamma| = mn$,
   injectivity of row and column sums, transposition, row/column permutations, transport along
   additive equivalences, and total-sum identities.
3. **Unique cyclic subgroups of $\mathbb{Z}/(mn)\mathbb{Z}$ and the parity obstruction
   (`Additive.addSubgroup_zmod_eq_zmultiples_of_natCard_eq`,
   `Additive.IsSubgroupMagicRectangle.mod_two_eq_zmod`)**: uniqueness of the order-$m$ subgroup
   $\langle n \rangle \le \mathbb{Z}/(mn)\mathbb{Z}$ and order-$n$ subgroup
   $\langle m \rangle \le \mathbb{Z}/(mn)\mathbb{Z}$, and the necessary condition
   $m \equiv n \pmod 2$ (ruling out $mn \equiv 2 \pmod 4$) derived from the Combe–Nelson theorem.
4. **Explicit odd-order construction over $\mathbb{Z}/(mn)\mathbb{Z}$ (`Additive.oddZModSMR`,
   `Additive.isSubgroupMagicRectangle_oddZModSMR`)**: closed-form subgroup magic rectangle for all
   odd $m, n$, including residue characterization modulo $m$, coset description of every row range,
   exact row and column sums, and concrete positive ($3 \times 3$ over $\mathbb{Z}/9\mathbb{Z}$)
   and negative ($2 \times 3$ over $\mathbb{Z}/6\mathbb{Z}$) witnesses.

## Main declarations

* `Additive.involutionSet`, `Additive.elemTwoTorsionSubgroup`,
  `Additive.mem_involutionSet_iff_addOrderOf`, `Additive.coe_elemTwoTorsionSubgroup`: additive
  involutions and elementary $2$-torsion subgroup.
* `Additive.sum_univ_eq_of_involutionSet_singleton`,
  `Additive.sum_univ_eq_zero_of_not_singleton_involutionSet`,
  `Additive.involutionSet_eq_empty_of_odd_card`, `Additive.sum_univ_eq_zero_of_odd_card`,
  `Additive.involutionSet_zmod_of_odd`, `Additive.involutionSet_zmod_of_even`,
  `Additive.sum_univ_zmod_of_odd`, `Additive.sum_univ_zmod_of_even`: Combe–Nelson involution sum
  theorem and cyclic specializations.
* `Additive.IsSubgroupMagicRectangle`, `Additive.IsSubgroupMagicRectangle.pos_left`,
  `Additive.IsSubgroupMagicRectangle.pos_right`, `Additive.IsSubgroupMagicRectangle.card_group`,
  `Additive.IsSubgroupMagicRectangle.injective_rowSum`,
  `Additive.IsSubgroupMagicRectangle.injective_colSum`,
  `Additive.IsSubgroupMagicRectangle.transpose`, `Additive.IsSubgroupMagicRectangle.comp_perm`,
  `Additive.IsSubgroupMagicRectangle.map_addEquiv`: subgroup magic rectangles and permanence API.
* `Additive.addSubgroup_zmod_eq_zmultiples_of_natCard_eq`,
  `Additive.addSubgroup_zmod_eq_zmultiples_of_natCard_eq_right`,
  `Additive.IsSubgroupMagicRectangle.mod_two_eq_zmod`,
  `Additive.not_exists_isSubgroupMagicRectangle_zmod_of_mod_two_ne`,
  `Additive.not_exists_isSubgroupMagicRectangle_zmod_of_mul_mod_four_eq_two`: cyclic subgroup
  uniqueness and parity obstruction over $\mathbb{Z}/(mn)\mathbb{Z}$.
* `Additive.oddZModSMR`, `Additive.oddZModSMR_mod_left`, `Additive.range_row_oddZModSMR`,
  `Additive.sum_row_oddZModSMR`, `Additive.sum_col_oddZModSMR`,
  `Additive.isSubgroupMagicRectangle_oddZModSMR`,
  `Additive.exists_isSubgroupMagicRectangle_zmod_of_odd`: explicit odd-order subgroup magic
  rectangles over $\mathbb{Z}/(mn)\mathbb{Z}$.
* `Additive.sum_univ_zmod_two_prod_zmod_two`,
  `Additive.isSubgroupMagicRectangle_oddZModSMR_three_three`,
  `Additive.not_exists_isSubgroupMagicRectangle_two_three_zmod_six`: concrete witnesses.

## References

* S. Karthik, Peter J. Cameron, Krishnan Paramasivam, *On modular balanced partition designs*,
  arXiv:2607.18087 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace Additive

/-! ### 1. Additive involutions and the Combe–Nelson total-sum theorem -/

section Involutions

/-- The set of additive involutions in an additive commutative group `Γ`, namely nonzero elements
equal to their own negation. -/
def involutionSet (Γ : Type*) [AddCommGroup Γ] : Set Γ :=
  {g : Γ | g ≠ 0 ∧ g = -g}

/-- Definitional unfolding of `Additive.involutionSet`. -/
lemma involutionSet_def (Γ : Type*) [AddCommGroup Γ] :
    involutionSet Γ = {g : Γ | g ≠ 0 ∧ g = -g} := by rfl

/-- The elementary `2`-torsion subgroup `{g : Γ | 2 • g = 0}` of an additive commutative group `Γ`.
Its underlying set is `insert 0 (Additive.involutionSet Γ)`. -/
def elemTwoTorsionSubgroup (Γ : Type*) [AddCommGroup Γ] : AddSubgroup Γ where
  carrier := {g : Γ | 2 • g = 0}
  add_mem' {a b} ha hb := by
    change 2 • (a + b) = 0
    rw [smul_add, ha, hb, add_zero]
  zero_mem' := smul_zero 2
  neg_mem' {a} ha := by
    change 2 • (-a) = 0
    rw [smul_neg, ha, neg_zero]

/-- Definitional carrier characterization of `Additive.elemTwoTorsionSubgroup`. -/
lemma elemTwoTorsionSubgroup_def (Γ : Type*) [AddCommGroup Γ] :
    (elemTwoTorsionSubgroup Γ : Set Γ) = {g : Γ | 2 • g = 0} := by rfl

variable {Γ : Type*} [AddCommGroup Γ]

@[simp, grind =]
lemma mem_involutionSet_iff {g : Γ} : g ∈ involutionSet Γ ↔ g ≠ 0 ∧ g = -g := by rfl

/-- Zero is not an additive involution. -/
lemma zero_notMem_involutionSet : (0 : Γ) ∉ involutionSet Γ := by
  simp

lemma mem_involutionSet_iff_add_self {g : Γ} :
    g ∈ involutionSet Γ ↔ g ≠ 0 ∧ g + g = 0 := by
  rw [mem_involutionSet_iff, add_eq_zero_iff_eq_neg]

lemma mem_involutionSet_iff_two_nsmul {g : Γ} :
    g ∈ involutionSet Γ ↔ g ≠ 0 ∧ 2 • g = 0 := by
  rw [two_nsmul, mem_involutionSet_iff_add_self]

/-- An element of an additive commutative group lies in `Additive.involutionSet Γ` if and only if
its additive order is `2`. -/
lemma mem_involutionSet_iff_addOrderOf {g : Γ} :
    g ∈ involutionSet Γ ↔ addOrderOf g = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [mem_involutionSet_iff_two_nsmul, and_comm, ← addOrderOf_eq_prime_iff]

@[simp, grind =]
lemma mem_elemTwoTorsionSubgroup_iff {g : Γ} :
    g ∈ elemTwoTorsionSubgroup Γ ↔ 2 • g = 0 := by rfl

lemma mem_elemTwoTorsionSubgroup_iff_eq_neg {g : Γ} :
    g ∈ elemTwoTorsionSubgroup Γ ↔ g = -g := by
  rw [mem_elemTwoTorsionSubgroup_iff, two_nsmul, add_eq_zero_iff_eq_neg]

/-- The underlying set of `Additive.elemTwoTorsionSubgroup Γ` is `0` adjoined to
`Additive.involutionSet Γ`. -/
lemma coe_elemTwoTorsionSubgroup :
    (elemTwoTorsionSubgroup Γ : Set Γ) = insert 0 (involutionSet Γ) := by
  ext g
  simp only [SetLike.mem_coe, mem_elemTwoTorsionSubgroup_iff_eq_neg, Set.mem_insert_iff,
    mem_involutionSet_iff]
  by_cases h : g = 0 <;> simp [h]

/-- Additive equivalences preserve `Additive.involutionSet`. -/
lemma image_addEquiv_involutionSet {Γ' : Type*} [AddCommGroup Γ'] (e : Γ ≃+ Γ') :
    e '' involutionSet Γ = involutionSet Γ' := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx0, hxneg⟩, rfl⟩
    exact ⟨by simpa using hx0, by rw [← map_neg, ← hxneg]⟩
  · rintro ⟨hy0, hyneg⟩
    refine ⟨e.symm y, ⟨by simpa using hy0, ?_⟩, e.apply_symm_apply y⟩
    apply e.injective
    rw [map_neg, e.apply_symm_apply, ← hyneg]

private lemma sum_univ_eq_sum_filter_eq_neg [Fintype Γ]
    [DecidablePred (fun g : Γ ↦ g = -g)] :
    (∑ g : Γ, g) = ∑ g ∈ Finset.univ.filter (fun g : Γ ↦ g = -g), g := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset Γ)
    (fun g : Γ ↦ g = -g) (fun g ↦ g)
  have hcancel : ∑ g ∈ Finset.univ.filter (fun g : Γ ↦ ¬ g = -g), g = 0 := by
    refine Finset.sum_involution (fun g _ ↦ -g) (fun g _ ↦ add_neg_cancel g) ?_ ?_
      (fun g _ ↦ neg_neg g)
    · intro g hg _ hneg
      exact (Finset.mem_filter.mp hg).2 hneg.symm
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨Finset.mem_univ _, fun h2 ↦ hg.2 (neg_inj.mp (by simpa using h2))⟩
  rw [← hsplit, hcancel, add_zero]

/-- **Combe–Nelson Involution Sum Theorem (singleton case)**: if a finite additive commutative
group `Γ` has a unique additive involution `g₀`, then the sum of all elements of `Γ` equals `g₀`. -/
theorem sum_univ_eq_of_involutionSet_singleton [Fintype Γ] {g₀ : Γ}
    (h : involutionSet Γ = {g₀}) : (∑ g : Γ, g) = g₀ := by
  classical
  have hg₀ : g₀ ∈ involutionSet Γ := h ▸ Set.mem_singleton g₀
  rw [sum_univ_eq_sum_filter_eq_neg]
  have hfilter : Finset.univ.filter (fun g : Γ ↦ g = -g) = {0, g₀} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hg0 : g = 0
    · simp [hg0]
    · constructor
      · intro hg
        right
        have hmem : g ∈ involutionSet Γ := ⟨hg0, hg⟩
        simpa [h] using hmem
      · rintro (rfl | rfl)
        · exact (hg0 rfl).elim
        · exact hg₀.2
  rw [hfilter, Finset.sum_pair hg₀.1.symm, zero_add]

/-- **Combe–Nelson Involution Sum Theorem (non-singleton case)**: if the involution set of a finite
additive commutative group `Γ` is not a singleton (i.e., `Γ` has either zero or at least two
involutions), then the sum of all elements of `Γ` is `0`. -/
theorem sum_univ_eq_zero_of_not_singleton_involutionSet [Fintype Γ]
    (h : ¬ ∃ g₀ : Γ, involutionSet Γ = {g₀}) : (∑ g : Γ, g) = 0 := by
  classical
  rw [sum_univ_eq_sum_filter_eq_neg]
  by_cases hemp : involutionSet Γ = ∅
  · refine Finset.sum_eq_zero (fun g hg ↦ ?_)
    by_contra hg0
    have hmem : g ∈ involutionSet Γ := ⟨hg0, (Finset.mem_filter.mp hg).2⟩
    simp [hemp] at hmem
  · obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp hemp
    have hnot_sub : ¬ involutionSet Γ ⊆ {u} := by
      intro hsub
      exact h ⟨u, Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hu)⟩
    obtain ⟨v, hv, hvu⟩ := Set.not_subset.mp hnot_sub
    rw [Set.mem_singleton_iff] at hvu
    let ET := elemTwoTorsionSubgroup Γ
    have hsum_et : (∑ g ∈ Finset.univ.filter (fun g : Γ ↦ g = -g), g) =
        ∑ x : ET, (x : Γ) := by
      refine Finset.sum_bij (fun g hg ↦
        ⟨g, mem_elemTwoTorsionSubgroup_iff_eq_neg.mpr (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg Subtype.val heq) ?_
        (fun _ _ ↦ rfl)
      rintro ⟨g, hg⟩ _
      exact ⟨g, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_elemTwoTorsionSubgroup_iff_eq_neg.mp hg⟩, rfl⟩
    rw [hsum_et]
    let u' : ET := ⟨u, mem_elemTwoTorsionSubgroup_iff_eq_neg.mpr hu.2⟩
    let v' : ET := ⟨v, mem_elemTwoTorsionSubgroup_iff_eq_neg.mpr hv.2⟩
    let H : AddSubgroup ET := AddSubgroup.zmultiples u'
    have hneg_et : ∀ w : ET, -w = w := fun w ↦
      (mem_elemTwoTorsionSubgroup_iff_eq_neg.mp w.property).symm |> Subtype.ext
    have hu'2_nat : (2 : ℕ) • u' = 0 := Subtype.ext (mem_involutionSet_iff_two_nsmul.mp hu).2
    have hu'2 : (2 : ℤ) • u' = 0 := by
      change ((2 : ℕ) : ℤ) • u' = 0
      rw [natCast_zsmul, hu'2_nat]
    have hmemH : ∀ w : ET, w ∈ H ↔ w = 0 ∨ w = u' := by
      intro w
      rw [AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨z, rfl⟩
        rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left
          have : (k + k) • u' = k • ((2 : ℤ) • u') := by
            rw [← two_mul, mul_comm, mul_zsmul]
          simpa [hu'2] using this
        · right
          have : (2 * k + 1) • u' = k • ((2 : ℤ) • u') + u' := by
            rw [add_zsmul, one_zsmul, mul_comm, mul_zsmul]
          simpa [hu'2] using this
      · rintro (rfl | rfl)
        · exact ⟨0, zero_zsmul u'⟩
        · exact ⟨1, one_zsmul u'⟩
    have hadd_self_et : ∀ w : ET, w + w = 0 := fun w ↦ by
      ext; rw [AddSubgroup.coe_add, ZeroMemClass.coe_zero, ← two_nsmul]; exact w.property
    have hfiber_eq : ∀ x : ET,
        Finset.univ.filter (fun y : ET ↦ (QuotientAddGroup.mk y : ET ⧸ H) = QuotientAddGroup.mk x) =
          {x, x + u'} := by
      intro x
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, QuotientAddGroup.eq, hmemH,
        Finset.mem_insert, Finset.mem_singleton, hneg_et]
      constructor
      · rintro (h0 | hu0)
        · left
          calc y = y + (x + x) := by rw [hadd_self_et x, add_zero]
            _ = (y + x) + x := (add_assoc y x x).symm
            _ = x := by rw [h0, zero_add]
        · right
          calc y = (x + x) + y := by rw [hadd_self_et x, zero_add]
            _ = x + (y + x) := by rw [add_assoc, add_comm x y]
            _ = x + u' := by rw [hu0]
      · rintro (rfl | rfl)
        · exact Or.inl (hadd_self_et y)
        · right
          calc (x + u') + x = (x + x) + u' := by rw [add_comm (x + u') x, ← add_assoc]
            _ = u' := by rw [hadd_self_et x, zero_add]
    have hne_add : ∀ x : ET, x ≠ x + u' := by
      intro x heq
      have hu0 : u' = 0 := add_left_cancel (a := x) (by simpa using heq.symm)
      exact hu.1 (congrArg Subtype.val hu0)
    have hfiber_sum : ∀ q : ET ⧸ H,
        (∑ y ∈ Finset.univ.filter (fun y : ET ↦ (QuotientAddGroup.mk y : ET ⧸ H) = q), (y : Γ)) =
          u := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [hfiber_eq x, Finset.sum_pair (hne_add x), AddSubgroup.coe_add]
      have hx2 : (x : Γ) + (x : Γ) = 0 := by
        rw [← two_nsmul]
        exact x.property
      rw [← add_assoc, hx2, zero_add]
    have htotal : (∑ x : ET, (x : Γ)) = Fintype.card (ET ⧸ H) • u := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset ET)
        (fun y : ET ↦ (QuotientAddGroup.mk y : ET ⧸ H)) (fun y : ET ↦ (y : Γ))]
      simp [hfiber_sum]
    let q₀ : ET ⧸ H := QuotientAddGroup.mk v'
    have hq₀_ne : q₀ ≠ 0 := by
      intro hq0
      have hvH : v' ∈ H := (QuotientAddGroup.eq_zero_iff v').mp hq0
      rcases (hmemH v').mp hvH with hv0 | hvu'
      · exact hv.1 (congrArg Subtype.val hv0)
      · exact hvu (congrArg Subtype.val hvu')
    have hq₀_two : 2 • q₀ = 0 := by
      change 2 • (QuotientAddGroup.mk v' : ET ⧸ H) = 0
      rw [← QuotientAddGroup.mk_nsmul]
      have hv'2 : 2 • v' = 0 := Subtype.ext (mem_involutionSet_iff_two_nsmul.mp hv).2
      rw [hv'2, QuotientAddGroup.mk_zero]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hord_q₀ : addOrderOf q₀ = 2 := addOrderOf_eq_prime_iff.mpr ⟨hq₀_two, hq₀_ne⟩
    obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := q₀)
    rw [hord_q₀] at hk
    rw [htotal, hk, mul_nsmul, (mem_involutionSet_iff_two_nsmul.mp hu).2, smul_zero]

/-- A finite additive commutative group of odd cardinality has no additive involutions. -/
theorem involutionSet_eq_empty_of_odd_card [Fintype Γ] (hodd : Odd (Fintype.card Γ)) :
    involutionSet Γ = ∅ := by
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hg
  have hord : addOrderOf g = 2 := mem_involutionSet_iff_addOrderOf.mp hg
  have hdvd : 2 ∣ Fintype.card Γ := hord ▸ addOrderOf_dvd_card (x := g)
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)

/-- The sum of all elements of a finite additive commutative group of odd cardinality is `0`. -/
theorem sum_univ_eq_zero_of_odd_card [Fintype Γ] (hodd : Odd (Fintype.card Γ)) :
    (∑ g : Γ, g) = 0 := by
  refine sum_univ_eq_zero_of_not_singleton_involutionSet ?_
  rintro ⟨g₀, hg₀⟩
  rw [involutionSet_eq_empty_of_odd_card hodd] at hg₀
  exact (Set.singleton_nonempty g₀).ne_empty hg₀.symm

/-- For odd `ν`, `ZMod ν` has no additive involutions. -/
theorem involutionSet_zmod_of_odd {ν : ℕ} [NeZero ν] (h : Odd ν) :
    involutionSet (ZMod ν) = ∅ :=
  involutionSet_eq_empty_of_odd_card (by simpa [ZMod.card] using h)

/-- For even nonzero `ν`, `(ν / 2 : ZMod ν)` is the unique additive involution of `ZMod ν`. -/
theorem involutionSet_zmod_of_even {ν : ℕ} [NeZero ν] (h : Even ν) :
    involutionSet (ZMod ν) = {((ν / 2 : ℕ) : ZMod ν)} := by
  have hν : 0 < ν := Nat.pos_of_ne_zero (NeZero.ne ν)
  obtain ⟨k, hk⟩ := h
  have hk_pos : 0 < k := by omega
  have hdiv : ν / 2 = k := by omega
  ext x
  simp only [mem_involutionSet_iff_add_self, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx0, hxx⟩
    have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 ↦ hx0 ((ZMod.val_eq_zero x).mp h0))
    have hx_lt : x.val < ν := x.val_lt
    have hmod : (x.val + x.val) % ν = 0 := by
      simpa [ZMod.val_add] using congrArg ZMod.val hxx
    have hval_eq : x.val = k := by
      by_cases hlt : x.val + x.val < ν
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        omega
      · push Not at hlt
        have hlt2 : x.val + x.val - ν < ν := by omega
        rw [Nat.mod_eq_sub_mod hlt, Nat.mod_eq_of_lt hlt2] at hmod
        omega
    apply ZMod.val_injective
    rw [hval_eq, hdiv, ZMod.val_natCast_of_lt (by omega)]
  · rintro rfl
    have hval : ((ν / 2 : ℕ) : ZMod ν).val = k := by
      rw [hdiv, ZMod.val_natCast_of_lt (by omega)]
    refine ⟨?_, ?_⟩
    · intro h0
      have : ((ν / 2 : ℕ) : ZMod ν).val = 0 := by simp [h0]
      omega
    · rw [← Nat.cast_add]
      have h2k : ν / 2 + ν / 2 = ν := by omega
      rw [h2k, ZMod.natCast_self]

/-- For odd `ν`, the sum of all elements of `ZMod ν` is `0`. -/
theorem sum_univ_zmod_of_odd {ν : ℕ} [NeZero ν] (h : Odd ν) :
    (∑ x : ZMod ν, x) = 0 :=
  sum_univ_eq_zero_of_odd_card (by simpa [ZMod.card] using h)

/-- For even nonzero `ν`, the sum of all elements of `ZMod ν` equals `(ν / 2 : ZMod ν)`. -/
theorem sum_univ_zmod_of_even {ν : ℕ} [NeZero ν] (h : Even ν) :
    (∑ x : ZMod ν, x) = ((ν / 2 : ℕ) : ZMod ν) :=
  sum_univ_eq_of_involutionSet_singleton (involutionSet_zmod_of_even h)

end Involutions

/-! ### 2. Subgroup magic rectangles and permanence properties -/

section SubgroupMagicRectangle

/-- An `m × n` array `S : Fin m → Fin n → Γ` over an additive commutative group `Γ` is a
*subgroup magic rectangle* with row-sum subgroup `H₁` and column-sum subgroup `H₂` if `S` enumerates
every element of `Γ` bijectively, the set of row sums equals `H₁` with `Nat.card H₁ = m`, and the
set of column sums equals `H₂` with `Nat.card H₂ = n`. -/
def IsSubgroupMagicRectangle {Γ : Type*} [AddCommGroup Γ] (m n : ℕ)
    (H₁ H₂ : AddSubgroup Γ) (S : Fin m → Fin n → Γ) : Prop :=
  Function.Bijective (Function.uncurry S) ∧
    Set.range (fun i : Fin m ↦ ∑ j : Fin n, S i j) = (H₁ : Set Γ) ∧
    Nat.card H₁ = m ∧
    Set.range (fun j : Fin n ↦ ∑ i : Fin m, S i j) = (H₂ : Set Γ) ∧
    Nat.card H₂ = n

variable {Γ : Type*} [AddCommGroup Γ]

/-- Definitional unfolding of `Additive.IsSubgroupMagicRectangle`. -/
lemma isSubgroupMagicRectangle_def (m n : ℕ) (H₁ H₂ : AddSubgroup Γ) (S : Fin m → Fin n → Γ) :
    IsSubgroupMagicRectangle m n H₁ H₂ S =
      (Function.Bijective (Function.uncurry S) ∧
        Set.range (fun i : Fin m ↦ ∑ j : Fin n, S i j) = (H₁ : Set Γ) ∧
        Nat.card H₁ = m ∧
        Set.range (fun j : Fin n ↦ ∑ i : Fin m, S i j) = (H₂ : Set Γ) ∧
        Nat.card H₂ = n) := by rfl

@[simp, grind =]
lemma isSubgroupMagicRectangle_iff {m n : ℕ} {H₁ H₂ : AddSubgroup Γ} {S : Fin m → Fin n → Γ} :
    IsSubgroupMagicRectangle m n H₁ H₂ S ↔
      Function.Bijective (Function.uncurry S) ∧
        Set.range (fun i : Fin m ↦ ∑ j : Fin n, S i j) = (H₁ : Set Γ) ∧
        Nat.card H₁ = m ∧
        Set.range (fun j : Fin n ↦ ∑ i : Fin m, S i j) = (H₂ : Set Γ) ∧
        Nat.card H₂ = n := by rfl

namespace IsSubgroupMagicRectangle

variable {m n : ℕ} {H₁ H₂ : AddSubgroup Γ} {S : Fin m → Fin n → Γ}

/-- Entrywise bijectivity of a subgroup magic rectangle as a map `Fin m × Fin n → Γ`. -/
lemma bijective (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    Function.Bijective (Function.uncurry S) := h.1

/-- The set of row sums of a subgroup magic rectangle equals `H₁`. -/
lemma range_rowSum (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    Set.range (fun i : Fin m ↦ ∑ j : Fin n, S i j) = (H₁ : Set Γ) := h.2.1

/-- The cardinality of the row-sum subgroup `H₁` is `m`. -/
lemma card_rowSubgroup (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    Nat.card H₁ = m := h.2.2.1

/-- The set of column sums of a subgroup magic rectangle equals `H₂`. -/
lemma range_colSum (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    Set.range (fun j : Fin n ↦ ∑ i : Fin m, S i j) = (H₂ : Set Γ) := h.2.2.2.1

/-- The cardinality of the column-sum subgroup `H₂` is `n`. -/
lemma card_colSubgroup (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    Nat.card H₂ = n := h.2.2.2.2

/-- Every row sum of a subgroup magic rectangle belongs to `H₁`. -/
lemma rowSum_mem (h : IsSubgroupMagicRectangle m n H₁ H₂ S) (i : Fin m) :
    (∑ j : Fin n, S i j) ∈ H₁ := by
  rw [← SetLike.mem_coe, ← h.range_rowSum]
  exact ⟨i, rfl⟩

/-- Every column sum of a subgroup magic rectangle belongs to `H₂`. -/
lemma colSum_mem (h : IsSubgroupMagicRectangle m n H₁ H₂ S) (j : Fin n) :
    (∑ i : Fin m, S i j) ∈ H₂ := by
  rw [← SetLike.mem_coe, ← h.range_colSum]
  exact ⟨j, rfl⟩

/-- The row count `m` of a subgroup magic rectangle is positive. -/
theorem pos_left (h : IsSubgroupMagicRectangle m n H₁ H₂ S) : 0 < m := by
  have h0 : (0 : Γ) ∈ Set.range (fun i : Fin m ↦ ∑ j : Fin n, S i j) := by
    rw [h.range_rowSum]
    exact H₁.zero_mem
  obtain ⟨i, _⟩ := h0
  exact i.pos

/-- The column count `n` of a subgroup magic rectangle is positive. -/
theorem pos_right (h : IsSubgroupMagicRectangle m n H₁ H₂ S) : 0 < n := by
  have h0 : (0 : Γ) ∈ Set.range (fun j : Fin n ↦ ∑ i : Fin m, S i j) := by
    rw [h.range_colSum]
    exact H₂.zero_mem
  obtain ⟨j, _⟩ := h0
  exact j.pos

/-- The ambient group of a subgroup magic rectangle is finite of `Nat.card` equal to `m * n`. -/
theorem natCard_group (h : IsSubgroupMagicRectangle m n H₁ H₂ S) : Nat.card Γ = m * n := by
  rw [← Nat.card_congr (Equiv.ofBijective (Function.uncurry S) h.bijective), Nat.card_prod,
    Nat.card_fin, Nat.card_fin]

/-- For a `Fintype` group `Γ`, a subgroup magic rectangle forces `Fintype.card Γ = m * n`. -/
theorem card_group [Fintype Γ] (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    Fintype.card Γ = m * n := by
  rw [← Fintype.card_of_bijective h.bijective, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Transposing a subgroup magic rectangle swaps `(m, H₁)` and `(n, H₂)`. -/
theorem transpose (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    IsSubgroupMagicRectangle n m H₂ H₁ (fun j i ↦ S i j) := by
  refine ⟨?_, h.range_colSum, h.card_colSubgroup, h.range_rowSum, h.card_rowSubgroup⟩
  have heq : Function.uncurry (fun j i ↦ S i j) = Function.uncurry S ∘ Prod.swap := by
    ext ⟨j, i⟩; rfl
  rw [heq]
  exact h.bijective.comp Prod.swap_bijective

/-- Row sums of a subgroup magic rectangle are pairwise distinct. -/
theorem injective_rowSum (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    Function.Injective (fun i : Fin m ↦ ∑ j : Fin n, S i j) := by
  let f : Fin m → H₁ := fun i ↦ ⟨∑ j : Fin n, S i j, h.rowSum_mem i⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    have hg' : g ∈ Set.range (fun i : Fin m ↦ ∑ j : Fin n, S i j) := by
      rwa [h.range_rowSum]
    obtain ⟨i, hi⟩ := hg'
    exact ⟨i, Subtype.ext hi⟩
  have : Finite H₁ := Finite.of_surjective f hf_surj
  let instFintypeH₁ : Fintype H₁ := Fintype.ofFinite H₁
  have hcard : Fintype.card (Fin m) = Fintype.card H₁ := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, h.card_rowSubgroup]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard⟩
  intro i₁ i₂ heq
  exact hf_bij.injective (Subtype.ext heq)

/-- Column sums of a subgroup magic rectangle are pairwise distinct. -/
theorem injective_colSum (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    Function.Injective (fun j : Fin n ↦ ∑ i : Fin m, S i j) :=
  h.transpose.injective_rowSum

/-- Permuting rows and columns of a subgroup magic rectangle preserves the subgroup magic rectangle
property with the same row and column subgroups. -/
theorem comp_perm (h : IsSubgroupMagicRectangle m n H₁ H₂ S)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    IsSubgroupMagicRectangle m n H₁ H₂ (fun i j ↦ S (σ i) (τ j)) := by
  refine ⟨?_, ?_, h.card_rowSubgroup, ?_, h.card_colSubgroup⟩
  · have heq : Function.uncurry (fun i j ↦ S (σ i) (τ j)) =
        Function.uncurry S ∘ Equiv.prodCongr σ τ := by
      ext ⟨i, j⟩; rfl
    rw [heq]
    exact h.bijective.comp (Equiv.prodCongr σ τ).bijective
  · have hrow : (fun i : Fin m ↦ ∑ j : Fin n, S (σ i) (τ j)) =
        (fun i : Fin m ↦ ∑ j : Fin n, S i j) ∘ σ := by
      ext i
      exact Equiv.sum_comp τ (S (σ i))
    rw [hrow, σ.surjective.range_comp, h.range_rowSum]
  · have hcol : (fun j : Fin n ↦ ∑ i : Fin m, S (σ i) (τ j)) =
        (fun j : Fin n ↦ ∑ i : Fin m, S i j) ∘ τ := by
      ext j
      exact Equiv.sum_comp σ (fun i ↦ S i (τ j))
    rw [hcol, τ.surjective.range_comp, h.range_colSum]

/-- Transporting a subgroup magic rectangle along an additive equivalence `e : Γ ≃+ Γ'` maps the
row and column subgroups via `e`. -/
theorem map_addEquiv {Γ' : Type*} [AddCommGroup Γ']
    (h : IsSubgroupMagicRectangle m n H₁ H₂ S) (e : Γ ≃+ Γ') :
    IsSubgroupMagicRectangle m n (H₁.map e.toAddMonoidHom) (H₂.map e.toAddMonoidHom)
      (fun i j ↦ e (S i j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have heq : Function.uncurry (fun i j ↦ e (S i j)) = e ∘ Function.uncurry S := by
      ext ⟨i, j⟩; rfl
    rw [heq]
    exact e.bijective.comp h.bijective
  · have hrow : (fun i : Fin m ↦ ∑ j : Fin n, e (S i j)) =
        e ∘ (fun i : Fin m ↦ ∑ j : Fin n, S i j) := by
      ext i; exact (map_sum e _ _).symm
    rw [hrow, Set.range_comp, h.range_rowSum, AddSubgroup.coe_map]
    rfl
  · rw [← h.card_rowSubgroup]
    exact (Nat.card_congr (e.addSubgroupMap H₁).toEquiv).symm
  · have hcol : (fun j : Fin n ↦ ∑ i : Fin m, e (S i j)) =
        e ∘ (fun j : Fin n ↦ ∑ i : Fin m, S i j) := by
      ext j; exact (map_sum e _ _).symm
    rw [hcol, Set.range_comp, h.range_colSum, AddSubgroup.coe_map]
    rfl
  · rw [← h.card_colSubgroup]
    exact (Nat.card_congr (e.addSubgroupMap H₂).toEquiv).symm

/-- The sum of all row sums of a subgroup magic rectangle equals the sum of all elements of `Γ`. -/
theorem sum_rowSums_eq_sum_univ [Fintype Γ] (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    (∑ i : Fin m, ∑ j : Fin n, S i j) = ∑ g : Γ, g := by
  rw [← Fintype.sum_prod_type' S]
  exact Fintype.sum_bijective (Function.uncurry S) h.bijective _ _ (fun _ ↦ rfl)

/-- The sum of all column sums of a subgroup magic rectangle equals the sum of all elements of
`Γ`. -/
theorem sum_colSums_eq_sum_univ [Fintype Γ] (h : IsSubgroupMagicRectangle m n H₁ H₂ S) :
    (∑ j : Fin n, ∑ i : Fin m, S i j) = ∑ g : Γ, g :=
  h.transpose.sum_rowSums_eq_sum_univ

/-- If a finite additive commutative group `Γ` has a unique involution, the row dimension `m` of
any subgroup magic rectangle over `Γ` must be even. -/
theorem even_left_of_involutionSet_singleton [Finite Γ]
    (h : IsSubgroupMagicRectangle m n H₁ H₂ S) {g₀ : Γ} (hinv : involutionSet Γ = {g₀}) :
    Even m := by
  classical
  let instFintypeΓ : Fintype Γ := Fintype.ofFinite Γ
  by_contra hnot_even
  have hm_odd : Odd m := Nat.not_even_iff_odd.mp hnot_even
  have hcardH₁ : Fintype.card H₁ = m := by
    rw [← Nat.card_eq_fintype_card, h.card_rowSubgroup]
  let f : Fin m → H₁ := fun i ↦ ⟨∑ j : Fin n, S i j, h.rowSum_mem i⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
    h.injective_rowSum (congrArg Subtype.val heq)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcardH₁]⟩
  have hsumH₁ : (∑ x : H₁, x) = 0 :=
    sum_univ_eq_zero_of_odd_card (hcardH₁ ▸ hm_odd)
  have hsum_zero : (∑ g : Γ, g) = 0 := by
    calc (∑ g : Γ, g) = ∑ i : Fin m, ∑ j : Fin n, S i j := h.sum_rowSums_eq_sum_univ.symm
      _ = ∑ i : Fin m, (f i : Γ) := rfl
      _ = ∑ x : H₁, (x : Γ) := Fintype.sum_bijective f hf_bij _ _ (fun _ ↦ rfl)
      _ = H₁.subtype (∑ x : H₁, x) := (map_sum H₁.subtype _ _).symm
      _ = 0 := by rw [hsumH₁, map_zero]
  have hg₀_mem : g₀ ∈ involutionSet Γ := hinv ▸ Set.mem_singleton g₀
  exact hg₀_mem.1 (by rw [← sum_univ_eq_of_involutionSet_singleton hinv, hsum_zero])

/-- If a finite additive commutative group `Γ` has a unique involution, the column dimension `n` of
any subgroup magic rectangle over `Γ` must be even. -/
theorem even_right_of_involutionSet_singleton [Finite Γ]
    (h : IsSubgroupMagicRectangle m n H₁ H₂ S) {g₀ : Γ} (hinv : involutionSet Γ = {g₀}) :
    Even n :=
  h.transpose.even_left_of_involutionSet_singleton hinv

end IsSubgroupMagicRectangle

end SubgroupMagicRectangle

/-! ### 3. Unique cyclic subgroups of `ZMod (m * n)` and parity obstruction -/

section CyclicAndParity

/-- In `ZMod (m * n)` with `0 < m` and `0 < n`, the cyclic subgroup generated by `n` has
cardinality `m`. -/
theorem natCard_zmultiples_zmod_mul_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.card (AddSubgroup.zmultiples (n : ZMod (m * n))) = m := by
  classical
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples,
    ZMod.addOrderOf_coe n (Nat.mul_pos hm hn).ne', Nat.gcd_eq_right (dvd_mul_left n m),
    Nat.mul_div_cancel _ hn]

/-- In `ZMod (m * n)` with `0 < m` and `0 < n`, the cyclic subgroup generated by `m` has
cardinality `n`. -/
theorem natCard_zmultiples_zmod_mul_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.card (AddSubgroup.zmultiples (m : ZMod (m * n))) = n := by
  classical
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples,
    ZMod.addOrderOf_coe m (Nat.mul_pos hm hn).ne', Nat.gcd_eq_right (dvd_mul_right m n),
    Nat.mul_div_cancel_left _ hm]

/-- Every additive subgroup `H ≤ ZMod (m * n)` (`0 < m`, `0 < n`) of cardinality `m` coincides
with `AddSubgroup.zmultiples (n : ZMod (m * n))`. -/
theorem addSubgroup_zmod_eq_zmultiples_of_natCard_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (H : AddSubgroup (ZMod (m * n))) (hcard : Nat.card H = m) :
    H = AddSubgroup.zmultiples (n : ZMod (m * n)) := by
  classical
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  have hcardH : Fintype.card H = m := by rw [← Nat.card_eq_fintype_card, hcard]
  have hle : H ≤ AddSubgroup.zmultiples (n : ZMod (m * n)) := by
    intro x hx
    have hsmulH : m • (⟨x, hx⟩ : H) = 0 := by
      have h0 : Fintype.card H • (⟨x, hx⟩ : H) = 0 := card_nsmul_eq_zero
      rwa [hcardH] at h0
    have hsmul : m • x = 0 := congrArg Subtype.val hsmulH
    have hcast : ((m * x.val : ℕ) : ZMod (m * n)) = 0 := by
      simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hsmul
    have hdvd : m * n ∣ m * x.val := (ZMod.natCast_eq_zero_iff (m * x.val) (m * n)).mp hcast
    obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left hm).mp hdvd
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨(k : ℤ), ?_⟩
    calc (k : ℤ) • (n : ZMod (m * n)) = ((n * k : ℕ) : ZMod (m * n)) := by simp [mul_comm]
      _ = (x.val : ZMod (m * n)) := by rw [← hk]
      _ = x := ZMod.natCast_zmod_val x
  have hcardZ : Fintype.card (AddSubgroup.zmultiples (n : ZMod (m * n))) = m := by
    rw [← Nat.card_eq_fintype_card, natCard_zmultiples_zmod_mul_right hm hn]
  have hbij : Function.Bijective (AddSubgroup.inclusion hle) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddSubgroup.inclusion_injective hle, by rw [hcardH, hcardZ]⟩
  apply le_antisymm hle
  intro z hz
  obtain ⟨⟨x, hx⟩, hxz⟩ := hbij.surjective ⟨z, hz⟩
  have heq : x = z := congrArg Subtype.val hxz
  exact heq ▸ hx

/-- Every additive subgroup `H ≤ ZMod (m * n)` (`0 < m`, `0 < n`) of cardinality `n` coincides
with `AddSubgroup.zmultiples (m : ZMod (m * n))`. -/
theorem addSubgroup_zmod_eq_zmultiples_of_natCard_eq_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (H : AddSubgroup (ZMod (m * n))) (hcard : Nat.card H = n) :
    H = AddSubgroup.zmultiples (m : ZMod (m * n)) := by
  classical
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  have hcardH : Fintype.card H = n := by rw [← Nat.card_eq_fintype_card, hcard]
  have hle : H ≤ AddSubgroup.zmultiples (m : ZMod (m * n)) := by
    intro x hx
    have hsmulH : n • (⟨x, hx⟩ : H) = 0 := by
      have h0 : Fintype.card H • (⟨x, hx⟩ : H) = 0 := card_nsmul_eq_zero
      rwa [hcardH] at h0
    have hsmul : n • x = 0 := congrArg Subtype.val hsmulH
    have hcast : ((n * x.val : ℕ) : ZMod (m * n)) = 0 := by
      simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hsmul
    have hdvd : n * m ∣ n * x.val := by
      rw [Nat.mul_comm n m]
      exact (ZMod.natCast_eq_zero_iff (n * x.val) (m * n)).mp hcast
    obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left hn).mp hdvd
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨(k : ℤ), ?_⟩
    calc (k : ℤ) • (m : ZMod (m * n)) = ((m * k : ℕ) : ZMod (m * n)) := by simp [mul_comm]
      _ = (x.val : ZMod (m * n)) := by rw [← hk]
      _ = x := ZMod.natCast_zmod_val x
  have hcardZ : Fintype.card (AddSubgroup.zmultiples (m : ZMod (m * n))) = n := by
    rw [← Nat.card_eq_fintype_card, natCard_zmultiples_zmod_mul_left hm hn]
  have hbij : Function.Bijective (AddSubgroup.inclusion hle) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddSubgroup.inclusion_injective hle, by rw [hcardH, hcardZ]⟩
  apply le_antisymm hle
  intro z hz
  obtain ⟨⟨x, hx⟩, hxz⟩ := hbij.surjective ⟨z, hz⟩
  have heq : x = z := congrArg Subtype.val hxz
  exact heq ▸ hx

/-- Parity necessary condition for subgroup magic rectangles over `ZMod (m * n)`: `m` and `n` must
have the same parity. -/
theorem IsSubgroupMagicRectangle.mod_two_eq_zmod {m n : ℕ}
    {H₁ H₂ : AddSubgroup (ZMod (m * n))} {S : Fin m → Fin n → ZMod (m * n)}
    (h : IsSubgroupMagicRectangle m n H₁ H₂ S) : m % 2 = n % 2 := by
  have hm : 0 < m := h.pos_left
  have hn : 0 < n := h.pos_right
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  by_contra hpar
  have heven_mn : Even (m * n) := by
    rcases Nat.even_or_odd m with hm_ev | hm_od
    · exact hm_ev.mul_right n
    · rcases Nat.even_or_odd n with hn_ev | hn_od
      · exact hn_ev.mul_left m
      · exfalso
        obtain ⟨a, rfl⟩ := hm_od
        obtain ⟨b, rfl⟩ := hn_od
        omega
  have hinv := involutionSet_zmod_of_even (ν := m * n) heven_mn
  obtain ⟨a, rfl⟩ := h.even_left_of_involutionSet_singleton hinv
  obtain ⟨b, rfl⟩ := h.even_right_of_involutionSet_singleton hinv
  omega

/-- No subgroup magic rectangle of dimensions `m × n` exists over `ZMod (m * n)` when `m` and `n`
have opposite parity. -/
theorem not_exists_isSubgroupMagicRectangle_zmod_of_mod_two_ne {m n : ℕ} (hpar : m % 2 ≠ n % 2) :
    ¬ ∃ H₁ H₂ S, IsSubgroupMagicRectangle m n H₁ H₂ (S : Fin m → Fin n → ZMod (m * n)) := by
  rintro ⟨H₁, H₂, S, h⟩
  exact hpar h.mod_two_eq_zmod

/-- No subgroup magic rectangle of dimensions `m × n` exists over `ZMod (m * n)` when
`(m * n) % 4 = 2`. -/
theorem not_exists_isSubgroupMagicRectangle_zmod_of_mul_mod_four_eq_two {m n : ℕ}
    (hmod : (m * n) % 4 = 2) :
    ¬ ∃ H₁ H₂ S, IsSubgroupMagicRectangle m n H₁ H₂ (S : Fin m → Fin n → ZMod (m * n)) := by
  refine not_exists_isSubgroupMagicRectangle_zmod_of_mod_two_ne ?_
  intro hpar
  rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have hn_ev : Even n := Nat.even_iff.mpr (by omega)
    obtain ⟨b, rfl⟩ := hn_ev
    have hmul : (a + a) * (b + b) = 4 * (a * b) := by
      calc (a + a) * (b + b) = (2 * a) * (2 * b) := by rw [two_mul a, two_mul b]
        _ = 4 * (a * b) := by rw [Nat.mul_assoc, Nat.mul_left_comm a 2 b, ← Nat.mul_assoc]
    omega
  · have hn_od : Odd n := Nat.odd_iff.mpr (by omega)
    obtain ⟨b, rfl⟩ := hn_od
    have hmul : (2 * a + 1) * (2 * b + 1) = 4 * (a * b) + 2 * (a + b) + 1 := by
      calc (2 * a + 1) * (2 * b + 1)
          = (2 * a) * (2 * b) + 2 * a + 2 * b + 1 := by
            rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_one]
            omega
        _ = 4 * (a * b) + 2 * (a + b) + 1 := by
            have h4 : (2 * a) * (2 * b) = 4 * (a * b) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm a 2 b, ← Nat.mul_assoc]
            omega
    omega

end CyclicAndParity

/-! ### 4. Explicit odd-order subgroup magic rectangle over `ZMod (m * n)` -/

section OddConstruction

/-- Explicit `m × n` subgroup magic rectangle over `ZMod (m * n)` for odd `m` and `n`
(Karthik–Venkatesan–Paramasivam, *IWOCA 2025*, Theorem 6). -/
def oddZModSMR (m n : ℕ) (i : Fin m) (j : Fin n) : ZMod (m * n) :=
  if i.val = 0 then (j.val * m : ZMod (m * n))
  else if i.val ≤ (m - 1) / 2 then ((i.val : ZMod (m * n)) + (j.val * m : ZMod (m * n)))
  else -(((m - i.val : ℕ) : ZMod (m * n)) + (j.val * m : ZMod (m * n)))

/-- Definitional unfolding of `Additive.oddZModSMR`. -/
lemma oddZModSMR_def (m n : ℕ) (i : Fin m) (j : Fin n) :
    oddZModSMR m n i j =
      if i.val = 0 then (j.val * m : ZMod (m * n))
      else if i.val ≤ (m - 1) / 2 then ((i.val : ZMod (m * n)) + (j.val * m : ZMod (m * n)))
      else -(((m - i.val : ℕ) : ZMod (m * n)) + (j.val * m : ZMod (m * n))) := by rfl

lemma oddZModSMR_of_val_eq_zero {m n : ℕ} {i : Fin m} (hi : i.val = 0) (j : Fin n) :
    oddZModSMR m n i j = (j.val * m : ZMod (m * n)) := by
  simp [oddZModSMR, hi]

@[simp]
lemma oddZModSMR_zero {m n : ℕ} [NeZero m] (j : Fin n) :
    oddZModSMR m n 0 j = (j.val * m : ZMod (m * n)) := by
  simp [oddZModSMR]

@[simp]
lemma oddZModSMR_of_le_half {m n : ℕ} {i : Fin m} (hi0 : i.val ≠ 0) (hile : i.val ≤ (m - 1) / 2)
    (j : Fin n) :
    oddZModSMR m n i j = (i.val : ZMod (m * n)) + (j.val * m : ZMod (m * n)) := by
  simp [oddZModSMR, hi0, hile]

@[simp]
lemma oddZModSMR_of_gt_half {m n : ℕ} {i : Fin m} (higt : (m - 1) / 2 < i.val) (j : Fin n) :
    oddZModSMR m n i j = -(((m - i.val : ℕ) : ZMod (m * n)) + (j.val * m : ZMod (m * n))) := by
  have hi0 : i.val ≠ 0 := by omega
  have hnot_le : ¬ i.val ≤ (m - 1) / 2 := by omega
  simp [oddZModSMR, hi0, hnot_le]

/-- Every entry in row `i` of `Additive.oddZModSMR m n` (with `m, n` odd) reduces to `i` modulo
`m`. -/
theorem oddZModSMR_mod_left {m n : ℕ} (hm : Odd m) (hn : Odd n) (i : Fin m) (j : Fin n) :
    (oddZModSMR m n i j).val % m = i.val := by
  have hm_pos : 0 < m := hm.pos
  have hn_pos : 0 < n := hn.pos
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm_pos hn_pos).ne'⟩
  have hjm_le : j.val * m + m ≤ m * n := by
    calc j.val * m + m = (j.val + 1) * m := (Nat.add_one_mul j.val m).symm
      _ ≤ n * m := Nat.mul_le_mul_right m j.isLt
      _ = m * n := Nat.mul_comm n m
  by_cases hi0 : i.val = 0
  · rw [oddZModSMR_of_val_eq_zero hi0, ← Nat.cast_mul,
      ZMod.val_natCast_of_lt (by omega : j.val * m < m * n), Nat.mul_mod_left, hi0]
  · by_cases hile : i.val ≤ (m - 1) / 2
    · rw [oddZModSMR_of_le_half hi0 hile]
      have hcast : ((i.val : ZMod (m * n)) + (j.val * m : ZMod (m * n))) =
          ((i.val + j.val * m : ℕ) : ZMod (m * n)) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt (by have := i.isLt; omega),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    · push Not at hile
      rw [oddZModSMR_of_gt_half hile]
      set r : ℕ := m - i.val
      have hr_pos : 0 < r := by have := i.isLt; omega
      have hr_lt : r < m := by omega
      have hcast : (((r : ℕ) : ZMod (m * n)) + (j.val * m : ZMod (m * n))) =
          ((r + j.val * m : ℕ) : ZMod (m * n)) := by push_cast; rfl
      have ht_lt : r + j.val * m < m * n := by omega
      have ht_ne : NeZero (((r + j.val * m : ℕ) : ZMod (m * n))) := ⟨by
        intro h0
        have hval := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt ht_lt, ZMod.val_zero] at hval
        omega⟩
      rw [hcast, ZMod.val_neg_of_ne_zero (((r + j.val * m : ℕ) : ZMod (m * n))),
        ZMod.val_natCast_of_lt ht_lt]
      have hsub_eq : m * n - (r + j.val * m) = i.val + (n - 1 - j.val) * m := by
        have h1 : j.val + 1 ≤ n := j.isLt
        have h2 : i.val + r = m := by have := i.isLt; omega
        have hsplit : m * n = (n - 1 - j.val) * m + m + j.val * m := by
          calc m * n = n * m := Nat.mul_comm m n
            _ = ((n - 1 - j.val) + 1 + j.val) * m := by congr 1; omega
            _ = (n - 1 - j.val) * m + 1 * m + j.val * m := by
                rw [Nat.add_mul, Nat.add_mul]
            _ = (n - 1 - j.val) * m + m + j.val * m := by rw [Nat.one_mul]
        omega
      rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

private lemma injective_row_oddZModSMR {m n : ℕ} (hm : 0 < m) (i : Fin m) :
    Function.Injective (oddZModSMR m n i) := by
  intro j₁ j₂ heq
  have hmul_inj : (j₁.val * m : ZMod (m * n)) = (j₂.val * m : ZMod (m * n)) → j₁ = j₂ := by
    intro hjm
    have hn_pos : 0 < n := j₁.pos
    have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn_pos).ne'⟩
    have hlt₁ : j₁.val * m < m * n := by
      calc j₁.val * m < n * m := Nat.mul_lt_mul_of_pos_right j₁.isLt hm
        _ = m * n := Nat.mul_comm n m
    have hlt₂ : j₂.val * m < m * n := by
      calc j₂.val * m < n * m := Nat.mul_lt_mul_of_pos_right j₂.isLt hm
        _ = m * n := Nat.mul_comm n m
    have hval : j₁.val * m = j₂.val * m := by
      have h1 : ((j₁.val * m : ℕ) : ZMod (m * n)) = ((j₂.val * m : ℕ) : ZMod (m * n)) := by
        simpa using hjm
      have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm hval)
  by_cases hi0 : i.val = 0
  · rw [oddZModSMR_of_val_eq_zero hi0, oddZModSMR_of_val_eq_zero hi0] at heq
    exact hmul_inj heq
  · by_cases hile : i.val ≤ (m - 1) / 2
    · rw [oddZModSMR_of_le_half hi0 hile, oddZModSMR_of_le_half hi0 hile] at heq
      exact hmul_inj (add_left_cancel heq)
    · push Not at hile
      rw [oddZModSMR_of_gt_half hile, oddZModSMR_of_gt_half hile] at heq
      exact hmul_inj (add_left_cancel (neg_inj.mp heq))

private lemma bijective_uncurry_oddZModSMR {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    Function.Bijective (Function.uncurry (oddZModSMR m n)) := by
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm.pos hn.pos).ne'⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hi_val : i₁.val = i₂.val := by
      rw [← oddZModSMR_mod_left hm hn i₁ j₁, ← oddZModSMR_mod_left hm hn i₂ j₂]
      exact congrArg (fun z : ZMod (m * n) ↦ z.val % m) heq
    have hi : i₁ = i₂ := Fin.ext hi_val
    subst hi
    exact Prod.ext rfl (injective_row_oddZModSMR hm.pos i₁ heq)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]

/-- Membership in row `i` of `Additive.oddZModSMR m n` (for odd `m, n`) is characterized by
`x.val % m = i.1`. -/
theorem mem_range_oddZModSMR_iff_mod {m n : ℕ} (hm : Odd m) (hn : Odd n) (i : Fin m)
    {x : ZMod (m * n)} :
    x ∈ Set.range (oddZModSMR m n i) ↔ x.val % m = i.val := by
  constructor
  · rintro ⟨j, rfl⟩
    exact oddZModSMR_mod_left hm hn i j
  · intro hmod
    obtain ⟨⟨i', j'⟩, hx⟩ := (bijective_uncurry_oddZModSMR hm hn).surjective x
    change oddZModSMR m n i' j' = x at hx
    have hi' : i' = i := by
      apply Fin.ext
      rw [← oddZModSMR_mod_left hm hn i' j', hx, hmod]
    subst hi'
    exact ⟨j', hx⟩

/-- Membership in row `i` of `Additive.oddZModSMR m n` (for odd `m, n`) is equivalent to lying in
the coset `(i.1 : ZMod (m * n)) + AddSubgroup.zmultiples (m : ZMod (m * n))`. -/
theorem mem_range_oddZModSMR_iff_sub_mem_zmultiples {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (i : Fin m) {x : ZMod (m * n)} :
    x ∈ Set.range (oddZModSMR m n i) ↔
      x - (i.val : ZMod (m * n)) ∈ AddSubgroup.zmultiples (m : ZMod (m * n)) := by
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm.pos hn.pos).ne'⟩
  rw [mem_range_oddZModSMR_iff_mod hm hn i, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hmod
    refine ⟨((x.val / m : ℕ) : ℤ), ?_⟩
    have hdiv : m * (x.val / m) + i.val = x.val := by
      rw [← hmod]
      exact Nat.div_add_mod x.val m
    have hcast : x =
        (i.val : ZMod (m * n)) + ((x.val / m : ℕ) : ZMod (m * n)) * (m : ZMod (m * n)) := by
      calc x = (x.val : ZMod (m * n)) := (ZMod.natCast_zmod_val x).symm
        _ = ((m * (x.val / m) + i.val : ℕ) : ZMod (m * n)) := by rw [hdiv]
        _ = (i.val : ZMod (m * n)) + ((x.val / m : ℕ) : ZMod (m * n)) * (m : ZMod (m * n)) := by
          push_cast
          rw [add_comm, mul_comm (m : ZMod (m * n))]
    have hsub : x - (i.val : ZMod (m * n)) =
        ((x.val / m : ℕ) : ZMod (m * n)) * (m : ZMod (m * n)) := by
      nth_rw 1 [hcast]
      exact add_sub_cancel_left _ _
    rw [hsub, zsmul_eq_mul, Int.cast_natCast]
  · rintro ⟨z, hz⟩
    have hnm : (n : ℤ) • (m : ZMod (m * n)) = 0 := by
      have : ((n * m : ℕ) : ZMod (m * n)) = 0 := by
        rw [Nat.mul_comm n m, ZMod.natCast_self]
      simpa [nsmul_eq_mul] using this
    set r : ℕ := (z % (n : ℤ)).toNat
    have hn_int : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn.pos
    have hr_nonneg : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z hn_int.ne'
    have hr_lt : r < n := by
      have hlt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z hn_int
      omega
    have hz_smul : z • (m : ZMod (m * n)) = ((r * m : ℕ) : ZMod (m * n)) := by
      have hdiv := (Int.mul_ediv_add_emod z (n : ℤ)).symm
      have hr_cast : (r : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg hr_nonneg
      calc z • (m : ZMod (m * n))
          = ((n : ℤ) * (z / (n : ℤ)) + (r : ℤ)) • (m : ZMod (m * n)) := by
            rw [hr_cast, ← hdiv]
        _ = (z / (n : ℤ)) • ((n : ℤ) • (m : ZMod (m * n))) + (r : ℤ) • (m : ZMod (m * n)) := by
            rw [add_zsmul, mul_comm (n : ℤ), mul_zsmul]
        _ = ((r * m : ℕ) : ZMod (m * n)) := by simp [hnm]
    have hx_eq : x = ((i.val + r * m : ℕ) : ZMod (m * n)) := by
      calc x = (x - (i.val : ZMod (m * n))) + (i.val : ZMod (m * n)) := (sub_add_cancel _ _).symm
        _ = ((r * m : ℕ) : ZMod (m * n)) + (i.val : ZMod (m * n)) := by rw [← hz, hz_smul]
        _ = ((i.val + r * m : ℕ) : ZMod (m * n)) := by
          push_cast
          exact add_comm _ _
    have hlt_mn : i.val + r * m < m * n := by
      have : r + 1 ≤ n := hr_lt
      calc i.val + r * m < m + r * m := Nat.add_lt_add_right i.isLt _
        _ = (r + 1) * m := by
            rw [Nat.add_one_mul r m, add_comm]
        _ ≤ n * m := Nat.mul_le_mul_right m hr_lt
        _ = m * n := Nat.mul_comm n m
    rw [hx_eq, ZMod.val_natCast_of_lt hlt_mn, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- Explicit coset description of row `i` of `Additive.oddZModSMR m n` (for odd `m, n`). -/
theorem range_row_oddZModSMR {m n : ℕ} (hm : Odd m) (hn : Odd n) (i : Fin m) :
    Set.range (oddZModSMR m n i) =
      {x : ZMod (m * n) | ∃ t : ℕ, x = (i.val : ZMod (m * n)) + (t * m : ZMod (m * n))} := by
  ext x
  rw [mem_range_oddZModSMR_iff_mod hm hn i]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hmod
    have : NeZero (m * n) := ⟨(Nat.mul_pos hm.pos hn.pos).ne'⟩
    refine ⟨x.val / m, ?_⟩
    have hdiv : m * (x.val / m) + i.val = x.val := by
      rw [← hmod]
      exact Nat.div_add_mod x.val m
    calc x = (x.val : ZMod (m * n)) := (ZMod.natCast_zmod_val x).symm
      _ = ((m * (x.val / m) + i.val : ℕ) : ZMod (m * n)) := by rw [hdiv]
      _ = (i.val : ZMod (m * n)) + ((x.val / m : ℕ) : ZMod (m * n)) * (m : ZMod (m * n)) := by
        push_cast
        rw [add_comm, mul_comm (m : ZMod (m * n))]
  · rintro ⟨t, rfl⟩
    rw [← mem_range_oddZModSMR_iff_mod hm hn i,
      mem_range_oddZModSMR_iff_sub_mem_zmultiples hm hn i, add_sub_cancel_left,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨(t : ℤ), by simp⟩

/-- Translating by any multiple `ℓ * m` preserves membership in each row of
`Additive.oddZModSMR m n`. -/
theorem add_mul_mem_range_oddZModSMR_iff {m n : ℕ} (hm : Odd m) (hn : Odd n) (i : Fin m)
    {x : ZMod (m * n)} (ℓ : ℕ) :
    x + (ℓ * m : ZMod (m * n)) ∈ Set.range (oddZModSMR m n i) ↔
      x ∈ Set.range (oddZModSMR m n i) := by
  rw [mem_range_oddZModSMR_iff_sub_mem_zmultiples hm hn i,
    mem_range_oddZModSMR_iff_sub_mem_zmultiples hm hn i]
  have hsub : x + (ℓ * m : ZMod (m * n)) - (i.val : ZMod (m * n)) =
      (x - (i.val : ZMod (m * n))) + (ℓ : ℤ) • (m : ZMod (m * n)) := by
    rw [zsmul_eq_mul, Int.cast_natCast, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
      add_comm ((ℓ : ZMod (m * n)) * (m : ZMod (m * n))), ← add_assoc]
  rw [hsub]
  exact AddSubgroup.add_mem_cancel_right _ (AddSubgroup.zsmul_mem_zmultiples _ _)

private lemma sum_fin_mul_eq_zero_of_odd {m n : ℕ} (hn : Odd n) :
    (∑ j : Fin n, ((j.val : ZMod (m * n)) * (m : ZMod (m * n)))) = 0 := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_involution
    (fun j hj ↦ ⟨n - j.val, by
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
      omega⟩)
    ?_ ?_ ?_ ?_
  · intro j hj
    have hj_le : j.val ≤ n := j.isLt.le
    calc (j.val : ZMod (m * n)) * (m : ZMod (m * n)) +
          ((n - j.val : ℕ) : ZMod (m * n)) * (m : ZMod (m * n))
        = ((j.val : ZMod (m * n)) + ((n - j.val : ℕ) : ZMod (m * n))) * (m : ZMod (m * n)) :=
          (add_mul _ _ _).symm
      _ = ((n : ZMod (m * n))) * (m : ZMod (m * n)) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hj_le]
      _ = ((m * n : ℕ) : ZMod (m * n)) := by
          rw [← Nat.cast_mul, Nat.mul_comm]
      _ = 0 := ZMod.natCast_self (m * n)
  · intro j hj _ heq
    have hval : n - j.val = j.val := congrArg Fin.val heq
    obtain ⟨k, rfl⟩ := hn
    omega
  · intro j hj
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    have : n - j.val = 0 := congrArg Fin.val h0
    have := j.isLt
    omega
  · intro j hj
    apply Fin.ext
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
    have hj_lt : j.val < n := j.isLt
    change n - (n - j.val) = j.val
    omega

/-- For odd `m` and `n`, the `i`-th row sum of `Additive.oddZModSMR m n` equals `i * n` in
`ZMod (m * n)`. -/
theorem sum_row_oddZModSMR {m n : ℕ} (hm : Odd m) (hn : Odd n) (i : Fin m) :
    (∑ j : Fin n, oddZModSMR m n i j) = (i.val : ZMod (m * n)) * (n : ZMod (m * n)) := by
  have : 0 < m := hm.pos
  have hsum0 := sum_fin_mul_eq_zero_of_odd (m := m) hn
  by_cases hi0 : i.val = 0
  · simp [oddZModSMR_of_val_eq_zero hi0, hsum0, hi0]
  · by_cases hile : i.val ≤ (m - 1) / 2
    · simp only [oddZModSMR_of_le_half hi0 hile, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, hsum0, add_zero, nsmul_eq_mul]
      exact mul_comm _ _
    · push Not at hile
      simp only [oddZModSMR_of_gt_half hile, Finset.sum_neg_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsum0, add_zero, nsmul_eq_mul]
      have hsub : ((m - i.val : ℕ) : ZMod (m * n)) =
          (m : ZMod (m * n)) - (i.val : ZMod (m * n)) := Nat.cast_sub i.isLt.le
      have hmn0 : (n : ZMod (m * n)) * (m : ZMod (m * n)) = 0 := by
        rw [← Nat.cast_mul, Nat.mul_comm, ZMod.natCast_self]
      rw [hsub, mul_sub, hmn0, zero_sub, neg_neg]
      exact mul_comm _ _

/-- For odd `m` and `n`, the `j`-th column sum of `Additive.oddZModSMR m n` equals `j * m` in
`ZMod (m * n)`. -/
theorem sum_col_oddZModSMR {m n : ℕ} (hm : Odd m) (hn : Odd n) (j : Fin n) :
    (∑ i : Fin m, oddZModSMR m n i j) = (j.val : ZMod (m * n)) * (m : ZMod (m * n)) := by
  have : 0 < n := hn.pos
  have : NeZero m := ⟨hm.pos.ne'⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)), oddZModSMR_zero]
  suffices hrest : (∑ i ∈ Finset.univ.erase (0 : Fin m), oddZModSMR m n i j) = 0 by
    rw [hrest, add_zero]
  refine Finset.sum_involution
    (fun i hi ↦ ⟨m - i.val, by
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      omega⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    have hi0 : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hmi0 : m - i.val ≠ 0 := by have := i.isLt; omega
    obtain ⟨k, hk⟩ := hm
    by_cases hile : i.val ≤ (m - 1) / 2
    · have hmigt : (m - 1) / 2 < m - i.val := by omega
      have hsub : m - (m - i.val) = i.val := by have := i.isLt; omega
      rw [oddZModSMR_of_le_half hi0 hile,
        oddZModSMR_of_gt_half (i := ⟨m - i.val, _⟩) hmigt]
      simp [hsub]
    · push Not at hile
      have hmile : m - i.val ≤ (m - 1) / 2 := by have := i.isLt; omega
      rw [oddZModSMR_of_gt_half hile,
        oddZModSMR_of_le_half (i := ⟨m - i.val, _⟩) hmi0 hmile]
      change -(((m - i.val : ℕ) : ZMod (m * n)) + (j.val : ZMod (m * n)) * (m : ZMod (m * n))) +
          (((m - i.val : ℕ) : ZMod (m * n)) + (j.val : ZMod (m * n)) * (m : ZMod (m * n))) = 0
      exact neg_add_cancel _
  · intro i hi _ heq
    have hval : m - i.val = i.val := congrArg Fin.val heq
    obtain ⟨k, rfl⟩ := hm
    omega
  · intro i hi
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    have : m - i.val = 0 := congrArg Fin.val h0
    have := i.isLt
    omega
  · intro i hi
    apply Fin.ext
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
    have hi_lt : i.val < m := i.isLt
    change m - (m - i.val) = i.val
    omega

private lemma range_fin_mul_eq_zmultiples_right {m n : ℕ} (hm : 0 < m) :
    Set.range (fun i : Fin m ↦ (i.val : ZMod (m * n)) * (n : ZMod (m * n))) =
      (AddSubgroup.zmultiples (n : ZMod (m * n)) : Set (ZMod (m * n))) := by
  ext x
  simp only [Set.mem_range, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(i.val : ℤ), by simp⟩
  · rintro ⟨z, rfl⟩
    have hmn0 : (m : ℤ) • (n : ZMod (m * n)) = 0 := by
      have hmn_zero : ((m * n : ℕ) : ZMod (m * n)) = 0 := ZMod.natCast_self (m * n)
      rwa [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul]
    have hm_int : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    set r : ℕ := (z % (m : ℤ)).toNat
    have hr_nonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hm_int.ne'
    have hr_lt : r < m := by
      have hlt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z hm_int
      omega
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    have hdiv := (Int.mul_ediv_add_emod z (m : ℤ)).symm
    have hr_cast : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hr_nonneg
    calc (r : ZMod (m * n)) * (n : ZMod (m * n))
        = (r : ℤ) • (n : ZMod (m * n)) := by simp
      _ = ((m : ℤ) * (z / (m : ℤ)) + (r : ℤ)) • (n : ZMod (m * n)) := by
          rw [add_zsmul, mul_comm (m : ℤ), mul_zsmul, hmn0, smul_zero, zero_add]
      _ = z • (n : ZMod (m * n)) := by rw [hr_cast, ← hdiv]

private lemma range_fin_mul_eq_zmultiples_left {m n : ℕ} (hn : 0 < n) :
    Set.range (fun j : Fin n ↦ (j.val : ZMod (m * n)) * (m : ZMod (m * n))) =
      (AddSubgroup.zmultiples (m : ZMod (m * n)) : Set (ZMod (m * n))) := by
  ext x
  simp only [Set.mem_range, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨(j.val : ℤ), by simp⟩
  · rintro ⟨z, rfl⟩
    have hnm0 : (n : ℤ) • (m : ZMod (m * n)) = 0 := by
      have hmn_zero : ((n * m : ℕ) : ZMod (m * n)) = 0 := by
        rw [Nat.mul_comm n m, ZMod.natCast_self]
      rwa [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul]
    have hn_int : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
    set r : ℕ := (z % (n : ℤ)).toNat
    have hr_nonneg : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z hn_int.ne'
    have hr_lt : r < n := by
      have hlt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z hn_int
      omega
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    have hdiv := (Int.mul_ediv_add_emod z (n : ℤ)).symm
    have hr_cast : (r : ℤ) = z % (n : ℤ) := Int.toNat_of_nonneg hr_nonneg
    calc (r : ZMod (m * n)) * (m : ZMod (m * n))
        = (r : ℤ) • (m : ZMod (m * n)) := by simp
      _ = ((n : ℤ) * (z / (n : ℤ)) + (r : ℤ)) • (m : ZMod (m * n)) := by
          rw [add_zsmul, mul_comm (n : ℤ), mul_zsmul, hnm0, smul_zero, zero_add]
      _ = z • (m : ZMod (m * n)) := by rw [hr_cast, ← hdiv]

/-- **Karthik–Venkatesan–Paramasivam Odd-Order Theorem**: for all odd integers `m` and `n`,
`Additive.oddZModSMR m n` is a subgroup magic rectangle over `ZMod (m * n)` with row subgroup
`AddSubgroup.zmultiples (n : ZMod (m * n))` and column subgroup
`AddSubgroup.zmultiples (m : ZMod (m * n))`. -/
theorem isSubgroupMagicRectangle_oddZModSMR {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    IsSubgroupMagicRectangle m n
      (AddSubgroup.zmultiples (n : ZMod (m * n)))
      (AddSubgroup.zmultiples (m : ZMod (m * n)))
      (oddZModSMR m n) := by
  refine ⟨bijective_uncurry_oddZModSMR hm hn, ?_,
    natCard_zmultiples_zmod_mul_right hm.pos hn.pos, ?_,
    natCard_zmultiples_zmod_mul_left hm.pos hn.pos⟩
  · simp_rw [sum_row_oddZModSMR hm hn]
    exact range_fin_mul_eq_zmultiples_right hm.pos
  · simp_rw [sum_col_oddZModSMR hm hn]
    exact range_fin_mul_eq_zmultiples_left hn.pos

/-- For all odd integers `m` and `n`, there exists an `m × n` subgroup magic rectangle over
`ZMod (m * n)`. -/
theorem exists_isSubgroupMagicRectangle_zmod_of_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    ∃ H₁ H₂ S, IsSubgroupMagicRectangle m n H₁ H₂ (S : Fin m → Fin n → ZMod (m * n)) :=
  ⟨_, _, _, isSubgroupMagicRectangle_oddZModSMR hm hn⟩

end OddConstruction

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- In the Klein four-group `ZMod 2 × ZMod 2` of even order `4`, there are three distinct additive
involutions `(1, 0)`, `(0, 1)`, and `(1, 1)`, so the total element sum vanishes—witnessing
sharpness of the singleton-involution hypothesis in the Combe–Nelson theorem. -/
theorem sum_univ_zmod_two_prod_zmod_two :
    (¬ ∃ g₀ : ZMod 2 × ZMod 2, involutionSet (ZMod 2 × ZMod 2) = {g₀}) ∧
      (∑ x : ZMod 2 × ZMod 2, x) = 0 := by
  have hnot : ¬ ∃ g₀ : ZMod 2 × ZMod 2, involutionSet (ZMod 2 × ZMod 2) = {g₀} := by
    rintro ⟨g₀, hg₀⟩
    have h10 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ involutionSet (ZMod 2 × ZMod 2) := by
      rw [mem_involutionSet_iff]
      decide
    have h01 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ involutionSet (ZMod 2 × ZMod 2) := by
      rw [mem_involutionSet_iff]
      decide
    rw [hg₀, Set.mem_singleton_iff] at h10 h01
    have : ((1 : ZMod 2), (0 : ZMod 2)) = (0, 1) := h10.trans h01.symm
    exact absurd (congrArg Prod.fst this) (by decide)
  exact ⟨hnot, sum_univ_eq_zero_of_not_singleton_involutionSet hnot⟩

/-- Concrete `3 × 3` subgroup magic rectangle over `ZMod 9` with row and column subgroup
`AddSubgroup.zmultiples (3 : ZMod 9)`. -/
theorem isSubgroupMagicRectangle_oddZModSMR_three_three :
    IsSubgroupMagicRectangle 3 3
      (AddSubgroup.zmultiples (3 : ZMod 9))
      (AddSubgroup.zmultiples (3 : ZMod 9))
      (oddZModSMR 3 3) :=
  isSubgroupMagicRectangle_oddZModSMR (m := 3) (n := 3) ⟨1, rfl⟩ ⟨1, rfl⟩

/-- Concrete non-existence witness: no `2 × 3` subgroup magic rectangle exists over `ZMod 6`. -/
theorem not_exists_isSubgroupMagicRectangle_two_three_zmod_six :
    ¬ ∃ H₁ H₂ S, IsSubgroupMagicRectangle 2 3 H₁ H₂ (S : Fin 2 → Fin 3 → ZMod 6) :=
  not_exists_isSubgroupMagicRectangle_zmod_of_mul_mod_four_eq_two (m := 2) (n := 3) rfl

end Witnesses

end Additive
