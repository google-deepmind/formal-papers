/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.QueryComplexity.StepCountedOracle
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases

/-!
# Hidden Subgroup Oracles, Simon Oracle Predicates, and Set-Query Primitives

This module develops black-box oracle predicates for the Hidden Subgroup Problem (HSP) and
Simon's problem alongside batch-query, query-pullback, and queried-set agreement primitives on
`QueryComplexity.OracleAlg`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. `QueryComplexity.HidesSubgroup` and `QueryComplexity.AddHidesSubgroup`, trivial/total subgroup
   characterizations (`hidesSubgroup_bot_iff`, `hidesSubgroup_top_iff`), left-coset constancy,
   uniqueness (`HidesSubgroup.unique`), and the normal-quotient oracle reduction
   `QueryComplexity.quotientOracle` (`hidesSubgroup_quotientOracle`,
   `quotientOracle_map_eq_bot_iff`).
2. `QueryComplexity.HidesSimonElement` over `Fin k → ZMod 2`, its injectivity and cyclic-subgroup
   characterizations, and `QueryComplexity.HidesSimonElement.exists_agree_of_pair_sum_ne`.
3. `QueryComplexity.OracleAlg.queryMap`, `QueryComplexity.OracleAlg.queryFinset`,
   `QueryComplexity.OracleAlg.comapQuery`, and `QueryComplexity.OracleAlg.queriedFinset` with
   `card_queriedFinset_le_queries`, `run_eq_of_eqOn_queriedFinset`,
   `queries_eq_of_eqOn_queriedFinset`, and `steps_eq_of_eqOn_queriedFinset`.
4. Concrete non-vacuity and separation witnesses on `ZMod 4`, `Fin 2 → ZMod 2`, and
   `Equiv.Perm (Fin 3)`.

## Main definitions

- `QueryComplexity.HidesSubgroup`, `QueryComplexity.AddHidesSubgroup`,
  `QueryComplexity.quotientOracle`, `QueryComplexity.addQuotientOracle`: multiplicative and
  additive hidden-subgroup oracle predicates and quotient-group oracle reductions.
- `QueryComplexity.HidesSimonElement`: Simon's problem oracle predicate over `Fin k → ZMod 2`.
- `QueryComplexity.OracleAlg.queryMap`, `QueryComplexity.OracleAlg.queryFinset`,
  `QueryComplexity.OracleAlg.comapQuery`, `QueryComplexity.OracleAlg.queriedFinset`: list/finset
  batch-query combinators, query-domain pullbacks, and queried-element support along an execution
  path.

## Main results

- `QueryComplexity.hidesSubgroup_bot_iff`, `QueryComplexity.hidesSubgroup_top_iff`,
  `QueryComplexity.HidesSubgroup.leftCoset_const`, `QueryComplexity.HidesSubgroup.unique`,
  `QueryComplexity.HidesSubgroup.ne_bot_iff_not_injective`,
  `QueryComplexity.hidesSubgroup_quotientOracle`,
  `QueryComplexity.quotientOracle_map_eq_bot_iff`: structural characterizations, uniqueness, and
  normal-quotient reduction for hidden-subgroup oracles (with `@[to_additive]` counterparts).
- `QueryComplexity.hidesSimonElement_zero_iff`, `QueryComplexity.HidesSimonElement.eq_of_eq_of_ne`,
  `QueryComplexity.HidesSimonElement.addHidesSubgroup`,
  `QueryComplexity.HidesSimonElement.exists_agree_of_pair_sum_ne`: Simon oracle characterizations
  and adversary agreement extension theorem.
- `QueryComplexity.OracleAlg.queries_queryMap`, `QueryComplexity.OracleAlg.mem_run_queryMap_iff`,
  `QueryComplexity.OracleAlg.queries_queryFinset`,
  `QueryComplexity.OracleAlg.mem_run_queryFinset_iff`, `QueryComplexity.OracleAlg.run_comapQuery`,
  `QueryComplexity.OracleAlg.queries_comapQuery`, `QueryComplexity.OracleAlg.steps_comapQuery`,
  `QueryComplexity.OracleAlg.queriedFinset_queryFinset`,
  `QueryComplexity.OracleAlg.card_queriedFinset_le_queries`,
  `QueryComplexity.OracleAlg.run_eq_of_eqOn_queriedFinset`,
  `QueryComplexity.OracleAlg.queries_eq_of_eqOn_queriedFinset`,
  `QueryComplexity.OracleAlg.steps_eq_of_eqOn_queriedFinset`: batch-query evaluation, pullback
  cost preservation, and queried-set agreement invariance.

## References

- M. Ettinger, P. Høyer, and E. Knill, *The quantum query complexity of the hidden subgroup
  problem is polynomial*, Inform. Process. Lett. **91** (2004), no. 1, 43–48,
  doi:10.1016/j.ipl.2004.01.024.
- D. R. Simon, *On the power of quantum computation*, SIAM J. Comput. **26** (1997), no. 5,
  1474–1483, doi:10.1137/S0097539796298637.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press, 2010, ISBN 978-1-107-00217-3.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4.
* Ashwin Nayak, *Deterministic Algorithms for the Hidden Subgroup Problem*, arXiv:2104.14436
  (2021) (source licensed under CC BY 4.0).

## Tags

query complexity, hidden subgroup problem, Simon's problem, oracle algorithm
-/

public section

namespace QueryComplexity

section HiddenSubgroup

variable {G S : Type*} [Group G]

/-- An oracle `f : G → S` hides a subgroup `H : Subgroup G` if `f x = f y` holds if and only if
`x` and `y` lie in the same left coset of `H`, i.e., `x⁻¹ * y ∈ H`. -/
@[expose, to_additive AddHidesSubgroup
/-- An oracle `f : G → S` hides an additive subgroup `H : AddSubgroup G` if `f x = f y` holds if
and only if `x` and `y` lie in the same left coset of `H`, i.e., `-x + y ∈ H`. -/]
def HidesSubgroup (f : G → S) (H : Subgroup G) : Prop :=
  ∀ x y : G, f x = f y ↔ x⁻¹ * y ∈ H

/-- Definitional unfolding of `QueryComplexity.HidesSubgroup`. -/
@[to_additive /-- Definitional unfolding of `QueryComplexity.AddHidesSubgroup`. -/]
lemma hidesSubgroup_def (f : G → S) (H : Subgroup G) :
    HidesSubgroup f H ↔ ∀ x y : G, f x = f y ↔ x⁻¹ * y ∈ H := Iff.rfl

/-- An oracle `f : G → S` hides the trivial subgroup `⊥` if and only if `f` is injective. -/
@[to_additive (attr := simp, grind =)
/-- An oracle `f : G → S` hides the trivial additive subgroup `⊥` if and only if `f` is
injective. -/]
theorem hidesSubgroup_bot_iff (f : G → S) :
    HidesSubgroup f ⊥ ↔ Function.Injective f := by
  simp only [hidesSubgroup_def, Subgroup.mem_bot, inv_mul_eq_one]
  exact ⟨fun h x y hxy ↦ (h x y).mp hxy, fun hinj x y ↦ ⟨fun hxy ↦ hinj hxy, congrArg f⟩⟩

/-- An oracle `f : G → S` hides the whole group `⊤` if and only if `f` is constant. -/
@[to_additive
/-- An oracle `f : G → S` hides the whole additive group `⊤` if and only if `f` is constant. -/]
theorem hidesSubgroup_top_iff (f : G → S) :
    HidesSubgroup f ⊤ ↔ ∀ x y : G, f x = f y := by
  simp only [hidesSubgroup_def, Subgroup.mem_top, iff_true]

/-- If `f : G → S` hides `H` and `y⁻¹ * x ∈ H`, then `f x = f y`. -/
@[to_additive /-- If `f : G → S` hides `H` and `-y + x ∈ H`, then `f x = f y`. -/]
lemma HidesSubgroup.leftCoset_const {f : G → S} {H : Subgroup G}
    (hf : HidesSubgroup f H) {x y : G} (h : y⁻¹ * x ∈ H) : f x = f y :=
  ((hf y x).mpr h).symm

/-- An oracle `f : G → S` hides at most one subgroup of `G`. -/
@[to_additive /-- An oracle `f : G → S` hides at most one additive subgroup of `G`. -/]
theorem HidesSubgroup.unique {f : G → S} {H₁ H₂ : Subgroup G}
    (h₁ : HidesSubgroup f H₁) (h₂ : HidesSubgroup f H₂) : H₁ = H₂ := by
  ext x; have h := (h₁ 1 x).symm.trans (h₂ 1 x); rwa [inv_one, one_mul] at h

/-- When `f : G → S` hides `H`, `H` is nontrivial (`H ≠ ⊥`) if and only if `f` is not
injective. -/
@[to_additive
/-- When `f : G → S` hides `H`, `H` is nontrivial (`H ≠ ⊥`) if and only if `f` is not
injective. -/]
theorem HidesSubgroup.ne_bot_iff_not_injective {f : G → S} {H : Subgroup G}
    (hf : HidesSubgroup f H) : H ≠ ⊥ ↔ ¬ Function.Injective f :=
  not_congr ⟨fun h ↦ (hidesSubgroup_bot_iff f).mp (h ▸ hf),
    fun hinj ↦ hf.unique ((hidesSubgroup_bot_iff f).mpr hinj)⟩

/-- Quotient-group oracle induced by `f : G → S` on `G ⧸ H₁` via `Quotient.out`. -/
@[expose, to_additive addQuotientOracle
/-- Quotient-group oracle induced by `f : G → S` on `G ⧸ H₁` via `Quotient.out`. -/]
noncomputable def quotientOracle (f : G → S) (H₁ : Subgroup G) (q : G ⧸ H₁) : S :=
  f (Quotient.out q)

/-- Definitional unfolding of `QueryComplexity.quotientOracle`. -/
@[to_additive addQuotientOracle_def
/-- Definitional unfolding of `QueryComplexity.addQuotientOracle`. -/]
lemma quotientOracle_def (f : G → S) (H₁ : Subgroup G) (q : G ⧸ H₁) :
    quotientOracle f H₁ q = f (Quotient.out q) := rfl

private theorem quotientOracle_mk' {f : G → S} {H H₁ : Subgroup G} [H₁.Normal]
    (hf : HidesSubgroup f H) (hle : H₁ ≤ H) (x : G) :
    quotientOracle f H₁ (QuotientGroup.mk' H₁ x) = f x := by
  apply (hf _ _).mpr (hle _); rw [← QuotientGroup.eq]; exact Quotient.out_eq _

private theorem addQuotientOracle_mk' {G S : Type*} [AddGroup G] {f : G → S} {H H₁ : AddSubgroup G}
    [H₁.Normal] (hf : AddHidesSubgroup f H) (hle : H₁ ≤ H) (x : G) :
    addQuotientOracle f H₁ (QuotientAddGroup.mk' H₁ x) = f x := by
  apply (hf _ _).mpr (hle _); rw [← QuotientAddGroup.eq]; exact Quotient.out_eq _

attribute [to_additive existing addQuotientOracle_mk'] quotientOracle_mk'

/-- If `f : G → S` hides `H` and `H₁ ≤ H` is normal in `G`, then `quotientOracle f H₁` hides the
quotient subgroup `H.map (QuotientGroup.mk' H₁)` in `G ⧸ H₁`. -/
@[to_additive addHidesSubgroup_addQuotientOracle
/-- If `f : G → S` hides `H` and `H₁ ≤ H` is normal in `G`, then `addQuotientOracle f H₁` hides
the quotient additive subgroup `H.map (QuotientAddGroup.mk' H₁)` in `G ⧸ H₁`. -/]
theorem hidesSubgroup_quotientOracle {f : G → S} {H H₁ : Subgroup G} [H₁.Normal]
    (hf : HidesSubgroup f H) (hle : H₁ ≤ H) :
    HidesSubgroup (quotientOracle f H₁) (H.map (QuotientGroup.mk' H₁)) := by
  intro q₁ q₂
  induction q₁ using QuotientGroup.induction_on with
  | H x =>
    induction q₂ using QuotientGroup.induction_on with
    | H y =>
      rw [← QuotientGroup.mk'_apply H₁ x, ← QuotientGroup.mk'_apply H₁ y,
        quotientOracle_mk' hf hle x, quotientOracle_mk' hf hle y, hf x y, ← map_inv, ← map_mul]
      constructor
      · exact Subgroup.mem_map_of_mem (QuotientGroup.mk' H₁)
      · rintro ⟨z, hz, hzx⟩
        have hker : z⁻¹ * (x⁻¹ * y) ∈ (QuotientGroup.mk' H₁).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hzx, inv_mul_cancel]
        rw [QuotientGroup.ker_mk'] at hker
        simpa only [mul_inv_cancel_left] using H.mul_mem hz (hle hker)

/-- When `f : G → S` hides `H` and `H₁ ≤ H` is normal in `G`, `quotientOracle f H₁` is injective
if and only if `H.map (QuotientGroup.mk' H₁) = ⊥`. -/
@[to_additive addQuotientOracle_map_eq_bot_iff
/-- When `f : G → S` hides `H` and `H₁ ≤ H` is normal in `G`, `addQuotientOracle f H₁` is
injective if and only if `H.map (QuotientAddGroup.mk' H₁) = ⊥`. -/]
theorem quotientOracle_map_eq_bot_iff {f : G → S} {H H₁ : Subgroup G} [H₁.Normal]
    (hf : HidesSubgroup f H) (hle : H₁ ≤ H) :
    Function.Injective (quotientOracle f H₁) ↔ H.map (QuotientGroup.mk' H₁) = ⊥ := by
  have hq := hidesSubgroup_quotientOracle hf hle
  exact ⟨fun hinj ↦ hq.unique ((hidesSubgroup_bot_iff _).mpr hinj),
    fun hbot ↦ (hidesSubgroup_bot_iff _).mp (hbot ▸ hq)⟩

end HiddenSubgroup

section SimonOracle

private lemma zmod2_fun_add_self {k : ℕ} (x : Fin k → ZMod 2) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero (x i)

private lemma zmod2_fun_neg_eq {k : ℕ} (x : Fin k → ZMod 2) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_fun_add_self x)

private lemma zmod2_fun_add_eq_zero_iff {k : ℕ} (x y : Fin k → ZMod 2) : x + y = 0 ↔ x = y := by
  rw [← zmod2_fun_neg_eq x, neg_add_eq_zero, zmod2_fun_neg_eq x]

private lemma mem_zmultiples_zmod2_iff {k : ℕ} (s z : Fin k → ZMod 2) :
    z ∈ AddSubgroup.zmultiples s ↔ z = 0 ∨ z = s := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩; dsimp only
    have hns : n • s = (2 * (n / 2) + n % 2) • s :=
      congrArg (· • s) (Int.mul_ediv_add_emod n 2).symm
    simp only [hns, add_zsmul, mul_zsmul, two_zsmul, zmod2_fun_add_self, zero_add]
    rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp [h]
  · rintro (rfl | hzs); exacts [zero_mem _, hzs ▸ AddSubgroup.mem_zmultiples s]

private noncomputable def zmultiplesZMod2EquivBool {k : ℕ} {s : Fin k → ZMod 2} (hs : s ≠ 0) :
    Bool ≃ AddSubgroup.zmultiples s where
  toFun b := if b then ⟨s, AddSubgroup.mem_zmultiples s⟩ else 0
  invFun z := by classical exact decide (z.val = s)
  left_inv b := by classical cases b <;> simp [hs.symm]
  right_inv z := by
    classical
    rcases (mem_zmultiples_zmod2_iff s z.val).mp z.property with h0 | h1 <;> ext i <;>
      first | simp [h0, hs.symm] | simp [h1]

/-- Simon's problem oracle predicate: `f : (Fin k → ZMod 2) → S` hides `s : Fin k → ZMod 2` if
`f x = f y` holds if and only if `x + y = 0` or `x + y = s`. -/
@[expose]
def HidesSimonElement {S : Type*} (k : ℕ) (f : (Fin k → ZMod 2) → S)
    (s : Fin k → ZMod 2) : Prop :=
  ∀ x y : Fin k → ZMod 2, f x = f y ↔ x + y = 0 ∨ x + y = s

/-- Definitional unfolding of `QueryComplexity.HidesSimonElement`. -/
lemma hidesSimonElement_def {S : Type*} (k : ℕ) (f : (Fin k → ZMod 2) → S)
    (s : Fin k → ZMod 2) :
    HidesSimonElement k f s ↔
      ∀ x y : Fin k → ZMod 2, f x = f y ↔ x + y = 0 ∨ x + y = s := Iff.rfl

/-- An oracle `f : (Fin k → ZMod 2) → S` hides `0` if and only if `f` is injective. -/
@[simp, grind =]
theorem hidesSimonElement_zero_iff {S : Type*} {k : ℕ} (f : (Fin k → ZMod 2) → S) :
    HidesSimonElement k f 0 ↔ Function.Injective f := by
  simp only [hidesSimonElement_def, or_self, zmod2_fun_add_eq_zero_iff]
  exact ⟨fun h x y hxy ↦ (h x y).mp hxy, fun hinj x y ↦ ⟨fun hxy ↦ hinj hxy, congrArg f⟩⟩

/-- If `f` hides the Simon element `s` and `f x = f y` with `x ≠ y`, then `x + y = s`. -/
lemma HidesSimonElement.eq_of_eq_of_ne {S : Type*} {k : ℕ}
    {f : (Fin k → ZMod 2) → S} {s : Fin k → ZMod 2} (hf : HidesSimonElement k f s)
    {x y : Fin k → ZMod 2} (hxy : f x = f y) (hne : x ≠ y) : x + y = s := by
  rcases (hf x y).mp hxy with h0 | hs
  · exact False.elim (hne ((zmod2_fun_add_eq_zero_iff x y).mp h0))
  · exact hs

/-- If `f` hides the Simon element `s`, then `f` hides the cyclic additive subgroup
`AddSubgroup.zmultiples s`. -/
theorem HidesSimonElement.addHidesSubgroup {S : Type*} {k : ℕ}
    {f : (Fin k → ZMod 2) → S} {s : Fin k → ZMod 2} (hf : HidesSimonElement k f s) :
    AddHidesSubgroup f (AddSubgroup.zmultiples s) := by
  intro x y; rw [hf x y, mem_zmultiples_zmod2_iff, zmod2_fun_neg_eq x]

/-- Simon adversary agreement theorem: given an injective oracle `f₀ : (Fin k → ZMod 2) → S` with
`2 ^ k ≤ Fintype.card S`, a queried finset `qs`, and a nonzero `s` such that no two elements of
`qs` sum to `s`, there exists an oracle `f₁` hiding `s` that agrees with `f₀` on `qs`. -/
theorem HidesSimonElement.exists_agree_of_pair_sum_ne {S : Type*} [Fintype S]
    (k : ℕ) (hs : 2 ^ k ≤ Fintype.card S) {f₀ : (Fin k → ZMod 2) → S}
    (hf₀ : Function.Injective f₀) (qs : Finset (Fin k → ZMod 2))
    {s : Fin k → ZMod 2} (hs0 : s ≠ 0) (hqs : ∀ x ∈ qs, ∀ y ∈ qs, x + y ≠ s) :
    ∃ f₁ : (Fin k → ZMod 2) → S, HidesSimonElement k f₁ s ∧ ∀ x ∈ qs, f₁ x = f₀ x := by
  classical
  -- Step 1: Form the quotient by `H = ⟨s⟩` and bound its cardinality by `Fintype.card S`.
  let H := AddSubgroup.zmultiples s
  let π := QuotientAddGroup.mk' H
  have hpi_iff : ∀ x y : Fin k → ZMod 2, π x = π y ↔ x + y = 0 ∨ x + y = s := by
    intro x y; dsimp only [π]
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
      mem_zmultiples_zmod2_iff, zmod2_fun_neg_eq x]
  have hcardH : Fintype.card H = 2 := by
    simpa using (Fintype.card_congr (zmultiplesZMod2EquivBool hs0)).symm
  have hcardQ : Fintype.card ((Fin k → ZMod 2) ⧸ H) ≤ Fintype.card S := by
    have hmul := AddSubgroup.card_mul_index H
    simp only [Nat.card_eq_fintype_card, AddSubgroup.index_eq_card, hcardH, Fintype.card_fun,
      Fintype.card_fin, ZMod.card] at hmul
    omega
  -- Step 2: Match `A = π(qs)` with `B = f₀(qs)` and embed the complement into `S \ B`.
  let A : Finset ((Fin k → ZMod 2) ⧸ H) := qs.image π
  let B : Finset S := qs.image f₀
  have hAB : A.card = B.card := by
    rw [Finset.card_image_of_injective qs hf₀, Finset.card_image_of_injOn]
    intro x hx y hy hxy
    rcases (hpi_iff x y).mp hxy with h0 | hs_eq
    · exact (zmod2_fun_add_eq_zero_iff x y).mp h0
    · exact False.elim (hqs x hx y hy hs_eq)
  have hcard_compl :
      Fintype.card { q : (Fin k → ZMod 2) ⧸ H // q ∉ A } ≤ (Finset.univ \ B).card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hAB,
      Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
    exact Nat.sub_le_sub_right hcardQ B.card
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hcard_compl
  -- Step 3: Glue the partial map on `A` with `e` on `Aᶜ` and lift along `π`.
  let g : (Fin k → ZMod 2) ⧸ H → S := fun q ↦
    if hq : q ∈ A then f₀ (Finset.mem_image.mp hq).choose else e ⟨q, hq⟩
  have hginj : Function.Injective g := by
    intro q₁ q₂ hq
    by_cases h1 : q₁ ∈ A <;> by_cases h2 : q₂ ∈ A <;> simp only [g, h1, ↓reduceDIte, h2] at hq
    · rw [← (Finset.mem_image.mp h1).choose_spec.2, ← (Finset.mem_image.mp h2).choose_spec.2,
        hf₀ hq]
    · have hnotB := he (Set.mem_range_self (⟨q₂, h2⟩ : { q // q ∉ A }))
      rw [← hq, Finset.mem_coe, Finset.mem_sdiff] at hnotB
      exact False.elim (hnotB.2 (Finset.mem_image_of_mem f₀
        (Finset.mem_image.mp h1).choose_spec.1))
    · have hnotB := he (Set.mem_range_self (⟨q₁, h1⟩ : { q // q ∉ A }))
      rw [hq, Finset.mem_coe, Finset.mem_sdiff] at hnotB
      exact False.elim (hnotB.2 (Finset.mem_image_of_mem f₀
        (Finset.mem_image.mp h2).choose_spec.1))
    · exact Subtype.ext_iff.mp (e.injective hq)
  refine ⟨g ∘ π, fun x y ↦ by simp only [Function.comp_apply, hginj.eq_iff, hpi_iff],
    fun x hx ↦ ?_⟩
  have hxA : π x ∈ A := Finset.mem_image_of_mem π hx
  simp only [Function.comp_apply, g, hxA, ↓reduceDIte]
  congr 1
  have hspec := (Finset.mem_image.mp hxA).choose_spec
  rcases (hpi_iff _ x).mp hspec.2 with h0 | hs_eq
  · exact (zmod2_fun_add_eq_zero_iff _ x).mp h0
  · exact False.elim (hqs _ hspec.1 x hx hs_eq)

end SimonOracle

section OracleAlgPrimitives

namespace OracleAlg

variable {Q Q₁ Q₂ S R : Type*}

/-- Query all elements of `qs : List Q` sequentially against a homogeneous oracle `Q → S` and
return the list of `(query, answer)` pairs. -/
@[expose]
def queryMap : List Q → OracleAlg Q (fun _ ↦ S) (List (Q × S))
  | [] => .pure []
  | q :: qs => .query q (fun s ↦ (queryMap qs).map (fun rest ↦ (q, s) :: rest))

/-- Definitional unfolding of `QueryComplexity.OracleAlg.queryMap`. -/
lemma queryMap_def (qs : List Q) :
    queryMap (S := S) qs = match qs with
      | [] => .pure []
      | q :: qs => .query q (fun s ↦ (queryMap qs).map (fun rest ↦ (q, s) :: rest)) := by
  cases qs <;> rfl

private theorem run_queryMap (qs : List Q) (f : Q → S) :
    (queryMap qs).run f = qs.map (fun q ↦ (q, f q)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => dsimp only [queryMap]; simp only [run_query, run_map, ih, List.map_cons]

/-- Query count of `queryMap qs` against `f : Q → S` equals `qs.length`. -/
@[simp, grind =]
theorem queries_queryMap (qs : List Q) (f : Q → S) : (queryMap qs).queries f = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    dsimp only [queryMap]; simp only [queries_query, queries_map, ih, List.length_cons]; omega

/-- Membership characterization for `(queryMap qs).run f`. -/
@[simp, grind =]
theorem mem_run_queryMap_iff (qs : List Q) (f : Q → S) (p : Q × S) :
    p ∈ (queryMap qs).run f ↔ p.1 ∈ qs ∧ f p.1 = p.2 := by
  rw [run_queryMap, List.mem_map]
  exact ⟨fun ⟨q, hq, hp⟩ ↦ hp ▸ ⟨hq, rfl⟩, fun ⟨hp1, hp2⟩ ↦ ⟨p.1, hp1, Prod.ext rfl hp2⟩⟩

/-- Query all elements of a finite set `R : Finset Q` against a homogeneous oracle `Q → S`. -/
@[expose]
noncomputable def queryFinset (R : Finset Q) : OracleAlg Q (fun _ ↦ S) (List (Q × S)) :=
  queryMap R.toList

/-- Definitional equality for `QueryComplexity.OracleAlg.queryFinset`. -/
lemma queryFinset_def (R : Finset Q) : queryFinset (S := S) R = queryMap R.toList := rfl

/-- Query count of `queryFinset R` against `f : Q → S` equals `R.card`. -/
@[simp, grind =]
theorem queries_queryFinset (R : Finset Q) (f : Q → S) : (queryFinset R).queries f = R.card := by
  rw [queryFinset_def, queries_queryMap, Finset.length_toList]

/-- Membership characterization for `(queryFinset R).run f`. -/
@[simp, grind =]
theorem mem_run_queryFinset_iff (R : Finset Q) (f : Q → S) (p : Q × S) :
    p ∈ (queryFinset R).run f ↔ p.1 ∈ R ∧ f p.1 = p.2 := by
  rw [queryFinset_def, mem_run_queryMap_iff, Finset.mem_toList]

/-- Pull back a homogeneous oracle algorithm along a query map `φ : Q₁ → Q₂`. -/
@[expose]
def comapQuery (φ : Q₁ → Q₂) :
    OracleAlg Q₁ (fun _ ↦ S) R → OracleAlg Q₂ (fun _ ↦ S) R
  | .pure ret => .pure ret
  | .step cost next => .step cost (comapQuery φ next)
  | .query q next => .query (φ q) (fun s ↦ comapQuery φ (next s))

/-- Definitional unfolding of `QueryComplexity.OracleAlg.comapQuery`. -/
lemma comapQuery_def (φ : Q₁ → Q₂) (alg : OracleAlg Q₁ (fun _ ↦ S) R) :
    alg.comapQuery φ = match alg with
      | .pure ret => .pure ret
      | .step cost next => .step cost (comapQuery φ next)
      | .query q next => .query (φ q) (fun s ↦ comapQuery φ (next s)) := by
  cases alg <;> rfl

/-- Running `alg.comapQuery φ` against `f : Q₂ → S` equals running `alg` against `f ∘ φ`. -/
@[simp, grind =]
theorem run_comapQuery (φ : Q₁ → Q₂) (alg : OracleAlg Q₁ (fun _ ↦ S) R) (f : Q₂ → S) :
    (alg.comapQuery φ).run f = alg.run (f ∘ φ) := by
  induction alg with
  | pure _ => rfl | step _ _ ih => exact ih | query q _ ih => exact ih (f (φ q))

/-- Query count of `alg.comapQuery φ` against `f : Q₂ → S` equals `alg.queries (f ∘ φ)`. -/
@[simp, grind =]
theorem queries_comapQuery (φ : Q₁ → Q₂) (alg : OracleAlg Q₁ (fun _ ↦ S) R) (f : Q₂ → S) :
    (alg.comapQuery φ).queries f = alg.queries (f ∘ φ) := by
  induction alg with
  | pure _ => rfl | step _ _ ih => exact ih
  | query q _ ih =>
    dsimp only [comapQuery]; simp only [queries_query, Function.comp_apply, ih (f (φ q))]

/-- Step count of `alg.comapQuery φ` against `f : Q₂ → S` equals `alg.steps (f ∘ φ)`. -/
@[simp, grind =]
theorem steps_comapQuery (φ : Q₁ → Q₂) (alg : OracleAlg Q₁ (fun _ ↦ S) R) (f : Q₂ → S) :
    (alg.comapQuery φ).steps f = alg.steps (f ∘ φ) := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => dsimp only [comapQuery]; simp only [steps_step, ih]
  | query q _ ih =>
    dsimp only [comapQuery]; simp only [steps_query, Function.comp_apply, ih (f (φ q))]

/-- Finite set of queries issued along the execution path of `alg : OracleAlg Q A R` on dependent
oracle `f : ∀ q : Q, A q`. -/
@[expose]
def queriedFinset {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : OracleAlg Q A R) (f : ∀ q : Q, A q) : Finset Q :=
  match alg with
  | .pure _ => ∅
  | .step _ next => next.queriedFinset f
  | .query q next => insert q ((next (f q)).queriedFinset f)

/-- Definitional unfolding of `QueryComplexity.OracleAlg.queriedFinset`. -/
lemma queriedFinset_def {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : OracleAlg Q A R) (f : ∀ q : Q, A q) :
    alg.queriedFinset f = match alg with
      | .pure _ => ∅
      | .step _ next => next.queriedFinset f
      | .query q next => insert q ((next (f q)).queriedFinset f) := by
  cases alg <;> rfl

private theorem queriedFinset_map {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R T : Type*}
    (g : R → T) (alg : OracleAlg Q A R) (f : ∀ q : Q, A q) :
    (alg.map g).queriedFinset f = alg.queriedFinset f := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q next ih =>
    rw [map_query, queriedFinset_def, queriedFinset_def]; dsimp only
    exact congrArg (insert q) (ih (f q))

/-- The queried finset of `queryFinset B` equals `B`. -/
@[simp, grind =]
theorem queriedFinset_queryFinset {Q S : Type*} [DecidableEq Q] (B : Finset Q) (f : Q → S) :
    (queryFinset B).queriedFinset f = B := by
  have hmap : ∀ qs : List Q, (queryMap qs).queriedFinset f = qs.toFinset := by
    intro qs; induction qs with
    | nil => rfl
    | cons q qs ih =>
      dsimp only [queryMap, queriedFinset]; simp only [queriedFinset_map, ih, List.toFinset_cons]
  rw [queryFinset_def, hmap, Finset.toList_toFinset]

/-- The number of distinct queries in `alg.queriedFinset f` is at most `alg.queries f`. -/
theorem card_queriedFinset_le_queries {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : OracleAlg Q A R) (f : ∀ q : Q, A q) :
    (alg.queriedFinset f).card ≤ alg.queries f := by
  induction alg with
  | pure _ => dsimp only [queriedFinset]; simp only [Finset.card_empty, queries_pure, le_rfl]
  | step _ _ ih => exact ih
  | query q next ih =>
    dsimp only [queriedFinset]; simp only [queries_query]
    have hcard := Finset.card_insert_le q ((next (f q)).queriedFinset f)
    have hrec := ih (f q); omega

/-- If two dependent oracles `f₁` and `f₂` agree on `alg.queriedFinset f₁`, then `alg` produces
the same output on `f₁` and `f₂`. -/
theorem run_eq_of_eqOn_queriedFinset {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : OracleAlg Q A R) {f₁ f₂ : ∀ q : Q, A q}
    (h : ∀ q ∈ alg.queriedFinset f₁, f₁ q = f₂ q) : alg.run f₁ = alg.run f₂ := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => exact ih h
  | query q next ih =>
    have hq : f₁ q = f₂ q := h q (Finset.mem_insert_self _ _)
    simp only [run_query]; rw [ih (f₁ q) (fun q' hq' ↦ h q' (Finset.mem_insert_of_mem hq')), hq]

/-- If two dependent oracles `f₁` and `f₂` agree on `alg.queriedFinset f₁`, then `alg` issues the
same number of queries on `f₁` and `f₂`. -/
theorem queries_eq_of_eqOn_queriedFinset {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : OracleAlg Q A R) {f₁ f₂ : ∀ q : Q, A q}
    (h : ∀ q ∈ alg.queriedFinset f₁, f₁ q = f₂ q) : alg.queries f₁ = alg.queries f₂ := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => exact ih h
  | query q next ih =>
    have hq : f₁ q = f₂ q := h q (Finset.mem_insert_self _ _)
    simp only [queries_query]; rw [ih (f₁ q) (fun q' hq' ↦ h q' (Finset.mem_insert_of_mem hq')), hq]

/-- If two dependent oracles `f₁` and `f₂` agree on `alg.queriedFinset f₁`, then `alg` takes the
same number of steps on `f₁` and `f₂`. -/
theorem steps_eq_of_eqOn_queriedFinset {Q : Type*} [DecidableEq Q] {A : Q → Type*} {R : Type*}
    (alg : OracleAlg Q A R) {f₁ f₂ : ∀ q : Q, A q}
    (h : ∀ q ∈ alg.queriedFinset f₁, f₁ q = f₂ q) : alg.steps f₁ = alg.steps f₂ := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => simp only [steps_step, ih h]
  | query q _ ih =>
    have hq : f₁ q = f₂ q := h q (Finset.mem_insert_self _ _)
    simp only [steps_query]; rw [ih (f₁ q) (fun q' hq' ↦ h q' (Finset.mem_insert_of_mem hq')), hq]

end OracleAlg

end OracleAlgPrimitives

section ConcreteWitnesses

/-- Concrete additive hidden-subgroup witness on `ZMod 4`: reduction modulo `2` hides the
order-`2` subgroup generated by `2 : ZMod 4`. -/
theorem addHidesSubgroup_zmod4 :
    AddHidesSubgroup (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
      (AddSubgroup.zmultiples (2 : ZMod 4)) := by
  intro x y
  let φ := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  change φ x = φ y ↔ -x + y ∈ AddSubgroup.zmultiples (2 : ZMod 4)
  refine ⟨fun hxy ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · have hsub : φ (-x + y) = 0 := by rw [map_add, map_neg, hxy, neg_add_cancel]
    have hcases : ∀ z : ZMod 4, φ z = 0 → z ∈ AddSubgroup.zmultiples (2 : ZMod 4) := by
      intro z hz
      fin_cases z <;> first | exact zero_mem _ | exact AddSubgroup.mem_zmultiples 2 |
        exact absurd hz (by decide)
    exact hcases (-x + y) hsub
  · have hsub : φ (-x + y) = 0 := by
      rw [← hn, map_zsmul, show φ (2 : ZMod 4) = 0 by decide, smul_zero]
    rwa [map_add, map_neg, neg_add_eq_zero] at hsub

/-- Non-vacuity and non-injectivity witness on `ZMod 4`: the hidden subgroup `{0, 2}` is
nontrivial (`≠ ⊥`) and reduction modulo `2` is not injective. -/
theorem zmod4_hiddenSubgroup_nontrivial_not_injective :
    AddSubgroup.zmultiples (2 : ZMod 4) ≠ ⊥ ∧
      ¬ Function.Injective (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) := by
  have hne : AddSubgroup.zmultiples (2 : ZMod 4) ≠ ⊥ := by
    intro h
    have hmem : (2 : ZMod 4) ∈ (⊥ : AddSubgroup (ZMod 4)) :=
      h ▸ AddSubgroup.mem_zmultiples (2 : ZMod 4)
    rw [AddSubgroup.mem_bot] at hmem; exact absurd hmem (by decide)
  exact ⟨hne, (AddHidesSubgroup.ne_bot_iff_not_injective addHidesSubgroup_zmod4).mp hne⟩

/-- Concrete Simon oracle witness on `Fin 2 → ZMod 2`: parity `x 0 + x 1` hides `![1, 1]`. -/
theorem hidesSimonElement_fin2_parity :
    HidesSimonElement 2 (fun x : Fin 2 → ZMod 2 ↦ x 0 + x 1) ![1, 1] := by
  intro x y; fin_cases x <;> fin_cases y <;> decide

/-- Concrete Simon adversary indistinguishability witness on `Fin 2 → ZMod 2`: querying
`{![0, 0], ![0, 1]}` via `OracleAlg.queryFinset` cannot distinguish the injective identity oracle
from an oracle hiding `![1, 1]`. -/
theorem exists_simon_indistinguishable_fin2 :
    ∃ f₁ : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2),
      HidesSimonElement 2 f₁ ![1, 1] ∧
        (OracleAlg.queryFinset ({![0, 0], ![0, 1]} : Finset (Fin 2 → ZMod 2))).run f₁ =
          (OracleAlg.queryFinset ({![0, 0], ![0, 1]} : Finset (Fin 2 → ZMod 2))).run id := by
  let qs : Finset (Fin 2 → ZMod 2) := {![0, 0], ![0, 1]}
  have hqs : ∀ x ∈ qs, ∀ y ∈ qs, x + y ≠ ![1, 1] := by
    intro x hx y hy; simp only [qs, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  obtain ⟨f₁, hf₁, hag⟩ := HidesSimonElement.exists_agree_of_pair_sum_ne
    (S := Fin 2 → ZMod 2) 2 (by decide) Function.injective_id qs (by decide) hqs
  refine ⟨f₁, hf₁, (OracleAlg.queryFinset qs).run_eq_of_eqOn_queriedFinset fun q hq ↦ ?_⟩
  rw [OracleAlg.queriedFinset_queryFinset] at hq; exact hag q hq

/-- Concrete non-abelian hidden-subgroup witness on `Equiv.Perm (Fin 3)`: evaluating a
permutation at `0` hides the non-normal point stabilizer of `0`. -/
theorem hidesSubgroup_perm3_apply_zero :
    HidesSubgroup (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)) := by
  intro σ τ
  rw [MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]

/-- Concrete normal-subgroup quotient reduction and `comapQuery` witness on `Equiv.Perm (Fin 3)`:
the sign homomorphism hides the alternating subgroup `Equiv.Perm.sign.ker`, its quotient oracle is
injective, and lifting an exhaustive `OracleAlg.queryFinset` from
`Equiv.Perm (Fin 3) ⧸ Equiv.Perm.sign.ker` along `Quotient.out` executes with `2` queries. -/
theorem perm3_sign_quotient_and_comapQuery :
    HidesSubgroup (Equiv.Perm.sign : Equiv.Perm (Fin 3) → ℤˣ) Equiv.Perm.sign.ker ∧
      Function.Injective (quotientOracle (Equiv.Perm.sign : Equiv.Perm (Fin 3) → ℤˣ)
        Equiv.Perm.sign.ker) ∧
      ∃ qs : Finset (Equiv.Perm (Fin 3) ⧸ Equiv.Perm.sign.ker),
        (∀ q, q ∈ qs) ∧
          ((OracleAlg.queryFinset (S := ℤˣ) qs).comapQuery Quotient.out).queries
            Equiv.Perm.sign = 2 := by
  classical
  have hsign : HidesSubgroup (Equiv.Perm.sign : Equiv.Perm (Fin 3) → ℤˣ)
      Equiv.Perm.sign.ker := by
    intro σ τ; rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, eq_comm]
  refine ⟨hsign, (quotientOracle_map_eq_bot_iff hsign le_rfl).mpr ?_, ?_⟩
  · ext q
    induction q using QuotientGroup.induction_on with
    | H σ =>
      simp only [Subgroup.mem_map, Subgroup.mem_bot, QuotientGroup.mk'_apply,
        QuotientGroup.eq, QuotientGroup.eq_one_iff]
      exact ⟨fun ⟨τ, hτ, hts⟩ ↦ by simpa only [mul_inv_cancel_left] using
          Equiv.Perm.sign.ker.mul_mem hτ hts,
        fun hσ ↦ ⟨1, one_mem _, by simpa only [inv_one, one_mul] using hσ⟩⟩
  · let qs : Finset (Equiv.Perm (Fin 3) ⧸ Equiv.Perm.sign.ker) := Finset.univ
    refine ⟨qs, fun q ↦ Finset.mem_univ q, ?_⟩
    have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin 3) → ℤˣ) := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide)⟩
    have hcard : Fintype.card (Equiv.Perm (Fin 3) ⧸ Equiv.Perm.sign.ker) = 2 := by
      rw [Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv]
      decide
    simp only [OracleAlg.queries_comapQuery, OracleAlg.queries_queryFinset, qs, Finset.card_univ]
    convert hcard

end ConcreteWitnesses

end QueryComplexity
