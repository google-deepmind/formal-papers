/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hajós's Theorem on Cyclic Factorizations of Finite Abelian Groups

Formalizes Hajós's group-theoretic theorem (G. Hajós, *Math. Z.* **47** (1942), 427–467) via
Tibor Szele's elementary group-ring proof (*Publ. Math. Debrecen* **1** (1949), 56–62), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Main theorem (`PaperLib.hajos_cyclic_factorization`)**: If a finite abelian group `G`
   admits a direct factorization into `n ≥ 1` cyclic subsets `C_i = {1, g_i, ..., g_i^{k_i - 1}}`,
   then at least one factor satisfies `(g_i) ^ (k_i) = 1`.
2. **Subgroup consequence (`PaperLib.hajos_cyclic_factorization_exists_subgroup`)**: At least one
   cyclic factor `C_i` is a subgroup of `G`.
3. **Non-vacuity and sharpness witnesses**: an explicit cyclic factorization of
   `Multiplicative (ZMod 6)` of lengths `(2, 3)` where the second factor is a subgroup, and
   sharpness of `1 ≤ n` at `n = 0` on `Multiplicative (ZMod 1)`.

## Main declarations

- `PaperLib.hajos_cyclic_factorization`
- `PaperLib.hajos_cyclic_factorization_exists_subgroup`
- `PaperLib.hajos_cyclic_factorization_zmod_six_witness`
- `PaperLib.hajos_counterexample_dim_zero`
-/

public section

namespace PaperLib

section OmegaHelpers

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

private lemma cardFactors_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) : Ω a ≤ Ω b := by
  rcases hd with ⟨c, rfl⟩
  have ha : a ≠ 0 := fun h ↦ hb (by simp [h])
  have hc : c ≠ 0 := fun h ↦ hb (by simp [h])
  rw [cardFactors_mul ha hc]
  exact Nat.le_add_right _ _

private lemma cardFactors_pos_iff {n : ℕ} (hn : n ≠ 0) : 0 < Ω n ↔ n ≠ 1 := by
  rw [cardFactors_pos_iff_one_lt]
  omega

private noncomputable def subgroupOmega {G : Type*} [CommGroup G] (H : Subgroup G) : ℕ :=
  Ω (Nat.card H)

private lemma relIndex_ne_zero_of_finite {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) : H.relIndex K ≠ 0 := by
  have hmul : Nat.card (H.subgroupOf K) * H.relIndex K = Nat.card K :=
    Subgroup.card_mul_index (H.subgroupOf K)
  have hpos : Nat.card K ≠ 0 := Nat.card_pos.ne'
  rw [← hmul] at hpos
  exact right_ne_zero_of_mul hpos

private lemma card_mul_relIndex_eq_card_sup {G : Type*} [CommGroup G]
    (U A : Subgroup G) : Nat.card U * U.relIndex A = Nat.card ↥(U ⊔ A) := by
  have hrel : U.relIndex (U ⊔ A) = U.relIndex A :=
    Subgroup.relIndex_sup_left (H := A) (K := U)
  rw [← hrel, Subgroup.relIndex, ← Subgroup.card_mul_index (U.subgroupOf (U ⊔ A)),
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv]

private lemma subgroupOmega_sup_eq {G : Type*} [CommGroup G] [Finite G]
    (U A : Subgroup G) :
    subgroupOmega (U ⊔ A) = subgroupOmega U + Ω (U.relIndex A) := by
  unfold subgroupOmega
  rw [← card_mul_relIndex_eq_card_sup U A,
    cardFactors_mul Nat.card_pos.ne' (relIndex_ne_zero_of_finite U A)]

private lemma subgroupOmega_sup_sub_le {G : Type*} [CommGroup G] [Finite G]
    {U' U : Subgroup G} (hU : U' ≤ U) (A : Subgroup G) :
    subgroupOmega (U ⊔ A) - subgroupOmega U ≤
      subgroupOmega (U' ⊔ A) - subgroupOmega U' := by
  rw [subgroupOmega_sup_eq U A, subgroupOmega_sup_eq U' A]
  simp only [Nat.add_sub_cancel_left]
  exact cardFactors_le_of_dvd (relIndex_ne_zero_of_finite U' A)
    (Subgroup.relIndex_dvd_of_le_left A hU)

private lemma subgroupOmega_le_of_le {G : Type*} [CommGroup G] [Finite G]
    {U V : Subgroup G} (hUV : U ≤ V) : subgroupOmega U ≤ subgroupOmega V := by
  unfold subgroupOmega
  exact cardFactors_le_of_dvd Nat.card_pos.ne' (Subgroup.card_dvd_of_le hUV)

private lemma subgroupOmega_sup_zpowers_sub_le {G : Type*} [CommGroup G] [Finite G]
    (U : Subgroup G) (a : G) :
    subgroupOmega (U ⊔ Subgroup.zpowers a) - subgroupOmega U ≤ Ω (orderOf a) := by
  rw [subgroupOmega_sup_eq U (Subgroup.zpowers a), Nat.add_sub_cancel_left]
  have hdvd : U.relIndex (Subgroup.zpowers a) ∣ Nat.card ↥(Subgroup.zpowers a) := by
    have hmul := Subgroup.relIndex_mul_card U (Subgroup.zpowers a)
    exact Dvd.intro_left (Nat.card ↥(U ⊓ Subgroup.zpowers a)) (by rw [mul_comm]; exact hmul)
  rw [Nat.card_zpowers] at hdvd
  exact cardFactors_le_of_dvd (orderOf_pos a).ne' hdvd

private lemma subgroupOmega_sup_zpowers_sub_le_one_of_mem {G : Type*} [CommGroup G] [Finite G]
    {U : Subgroup G} {a b : G} (hbU : b ∈ U) (hba : b ∈ Subgroup.zpowers a)
    (hΩ : Ω (orderOf b) + 1 = Ω (orderOf a)) :
    subgroupOmega (U ⊔ Subgroup.zpowers a) - subgroupOmega U ≤ 1 := by
  rw [subgroupOmega_sup_eq U (Subgroup.zpowers a), Nat.add_sub_cancel_left]
  have hzbU : Subgroup.zpowers b ≤ U := Subgroup.zpowers_le.mpr hbU
  have hzba : Subgroup.zpowers b ≤ Subgroup.zpowers a := Subgroup.zpowers_le.mpr hba
  have hsup : Subgroup.zpowers b ⊔ Subgroup.zpowers a = Subgroup.zpowers a := sup_of_le_right hzba
  have hmul :
      Nat.card ↥(Subgroup.zpowers b) * (Subgroup.zpowers b).relIndex (Subgroup.zpowers a) =
        Nat.card ↥(Subgroup.zpowers a) := by
    rw [card_mul_relIndex_eq_card_sup, hsup]
  rw [Nat.card_zpowers, Nat.card_zpowers] at hmul
  have hΩrel : Ω ((Subgroup.zpowers b).relIndex (Subgroup.zpowers a)) = 1 := by
    have h1 := congrArg Ω hmul
    rw [cardFactors_mul (orderOf_pos b).ne'
      (relIndex_ne_zero_of_finite (Subgroup.zpowers b) (Subgroup.zpowers a))] at h1
    omega
  rw [← hΩrel]
  exact cardFactors_le_of_dvd (relIndex_ne_zero_of_finite (Subgroup.zpowers b) (Subgroup.zpowers a))
    (Subgroup.relIndex_dvd_of_le_left (Subgroup.zpowers a) hzbU)

end OmegaHelpers

section GroupRingHelpers

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

private noncomputable def simplexElem {G : Type*} [CommGroup G] (a : G) (l : ℕ) :
    MonoidAlgebra ℤ G :=
  ∑ j ∈ Finset.range l, MonoidAlgebra.single (a ^ j) (1 : ℤ)

private lemma one_sub_single_mul_simplexElem {G : Type*} [CommGroup G] (a : G) (l : ℕ) :
    (1 - MonoidAlgebra.single a (1 : ℤ)) * simplexElem a l =
      1 - MonoidAlgebra.single (a ^ l) (1 : ℤ) := by
  induction l with
  | zero =>
    simp [simplexElem, MonoidAlgebra.one_def]
  | succ l ih =>
    rw [simplexElem, Finset.sum_range_succ, mul_add, ← simplexElem, ih, pow_succ]
    have hmul : (1 - MonoidAlgebra.single a (1 : ℤ)) * MonoidAlgebra.single (a ^ l) (1 : ℤ) =
        MonoidAlgebra.single (a ^ l) (1 : ℤ) - MonoidAlgebra.single (a ^ l * a) (1 : ℤ) := by
      rw [sub_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul, mul_comm a (a ^ l)]
    rw [hmul]
    abel

private noncomputable def aug {G : Type*} [CommGroup G] : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)

private lemma aug_simplexElem {G : Type*} [CommGroup G] (a : G) (l : ℕ) :
    aug (simplexElem a l) = (l : ℤ) := by
  simp [simplexElem, aug, map_sum]

private lemma coeff_sum_apply {G : Type*} {ι : Type*} (s : Finset ι)
    (f : ι → MonoidAlgebra ℤ G) (x : G) :
    (∑ j ∈ s, f j).coeff x = ∑ j ∈ s, (f j).coeff x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, MonoidAlgebra.coeff_add,
      add_apply, ih]

private lemma prod_single_one {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (a : ι → G) :
    (∏ i ∈ s, MonoidAlgebra.single (a i) (1 : ℤ)) =
      MonoidAlgebra.single (∏ i ∈ s, a i) (1 : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MonoidAlgebra.one_def]
  | @insert i s his ih =>
    rw [Finset.prod_insert his, Finset.prod_insert his, ih, MonoidAlgebra.single_mul_single,
      one_mul]

private inductive SzeleFactor (G : Type*)
  | binom (a : G)
  | simplex (a : G) (p : ℕ) (hp : p.Prime)

private def SzeleFactor.base {G : Type*} : SzeleFactor G → G
  | .binom a => a
  | .simplex a _ _ => a

private noncomputable def SzeleFactor.eval {G : Type*} [CommGroup G] :
    SzeleFactor G → MonoidAlgebra ℤ G
  | .binom a => 1 - MonoidAlgebra.single a (1 : ℤ)
  | .simplex a p _ => simplexElem a p

private noncomputable def evalProd {G : Type*} [CommGroup G] (L : List (SzeleFactor G)) :
    MonoidAlgebra ℤ G :=
  (L.map SzeleFactor.eval).prod

private lemma evalProd_nil {G : Type*} [CommGroup G] :
    evalProd ([] : List (SzeleFactor G)) = 1 := rfl

private lemma evalProd_cons {G : Type*} [CommGroup G] (f : SzeleFactor G)
    (L : List (SzeleFactor G)) : evalProd (f :: L) = f.eval * evalProd L := rfl

private lemma evalProd_append {G : Type*} [CommGroup G] (L₁ L₂ : List (SzeleFactor G)) :
    evalProd (L₁ ++ L₂) = evalProd L₁ * evalProd L₂ := by
  simp [evalProd, List.map_append]

private lemma evalProd_perm {G : Type*} [CommGroup G] {L₁ L₂ : List (SzeleFactor G)}
    (h : L₁.Perm L₂) : evalProd L₁ = evalProd L₂ :=
  (h.map SzeleFactor.eval).prod_eq

private lemma evalProd_eraseIdx_mul {G : Type*} [CommGroup G] (L : List (SzeleFactor G))
    (i : Fin L.length) : L[(i : ℕ)].eval * evalProd (L.eraseIdx i) = evalProd L := by
  have hp : (L[(i : ℕ)] :: L.eraseIdx i).Perm L := List.getElem_cons_eraseIdx_perm i.isLt
  rw [← evalProd_cons, evalProd_perm hp]

private lemma evalProd_eq_zero_of_mem_eq_zero {G : Type*} [CommGroup G]
    {L : List (SzeleFactor G)} {f : SzeleFactor G} (hf : f ∈ L) (hz : f.eval = 0) :
    evalProd L = 0 := by
  induction L with
  | nil => simp at hf
  | cons g gs ih =>
    rw [evalProd_cons]
    rcases List.mem_cons.mp hf with rfl | hgs
    · rw [hz, zero_mul]
    · rw [ih hgs, mul_zero]

private lemma mem_eraseIdx_of_ne {α : Type*} : ∀ (l : List α) {i j : ℕ}
    (hi : i < l.length) (_hj : j < l.length) (_hne : i ≠ j), l[i]'hi ∈ l.eraseIdx j := by
  intro l
  induction l with
  | nil => intro i j hi; simp at hi
  | cons a l ih =>
    intro i j hi hj hne
    cases j with
    | zero =>
      cases i with
      | zero => exact absurd rfl hne
      | succ i =>
        simp only [List.eraseIdx_cons_zero, List.getElem_cons_succ]
        exact List.getElem_mem _
    | succ j =>
      cases i with
      | zero =>
        simp only [List.eraseIdx_cons_succ, List.getElem_cons_zero]
        exact List.mem_cons_self
      | succ i =>
        simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ]
        exact List.mem_cons_of_mem a (ih (by simpa using hi) (by simpa using hj) (by omega))

private noncomputable def szeleWeight {G : Type*} [CommGroup G] (L : List (SzeleFactor G)) : ℕ :=
  (L.map fun f ↦ Ω (orderOf f.base)).sum

private lemma szeleWeight_perm {G : Type*} [CommGroup G] {L₁ L₂ : List (SzeleFactor G)}
    (h : L₁.Perm L₂) : szeleWeight L₁ = szeleWeight L₂ :=
  (h.map _).sum_eq

private lemma szeleWeight_append {G : Type*} [CommGroup G] (L₁ L₂ : List (SzeleFactor G)) :
    szeleWeight (L₁ ++ L₂) = szeleWeight L₁ + szeleWeight L₂ := by
  simp [szeleWeight, List.map_append]

private lemma szeleWeight_sublist {G : Type*} [CommGroup G] {L₁ L₂ : List (SzeleFactor G)}
    (h : List.Sublist L₁ L₂) : szeleWeight L₁ ≤ szeleWeight L₂ :=
  (h.map _).sum_le_sum (fun _ _ ↦ Nat.zero_le _)

private noncomputable def baseSubgroup {G : Type*} [CommGroup G]
    (K : MonoidAlgebra ℤ G) (L : List (SzeleFactor G)) : Subgroup G :=
  Subgroup.closure ((K.coeff.support : Set G) ∪ SzeleFactor.base '' {f | f ∈ L})

private lemma closure_support_le_baseSubgroup {G : Type*} [CommGroup G]
    (K : MonoidAlgebra ℤ G) (L : List (SzeleFactor G)) :
    Subgroup.closure (K.coeff.support : Set G) ≤ baseSubgroup K L :=
  Subgroup.closure_mono Set.subset_union_left

private lemma baseSubgroup_perm {G : Type*} [CommGroup G] (K : MonoidAlgebra ℤ G)
    {L₁ L₂ : List (SzeleFactor G)} (h : L₁.Perm L₂) :
    baseSubgroup K L₁ = baseSubgroup K L₂ := by
  unfold baseSubgroup
  congr 2
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, h.mem_iff]

private lemma baseSubgroup_append {G : Type*} [CommGroup G] (K : MonoidAlgebra ℤ G)
    (L₁ L₂ : List (SzeleFactor G)) :
    baseSubgroup K (L₁ ++ L₂) =
      baseSubgroup K L₁ ⊔ Subgroup.closure (SzeleFactor.base '' {f | f ∈ L₂}) := by
  unfold baseSubgroup
  rw [← Subgroup.closure_union]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · rintro (hx | ⟨f, hf | hf, rfl⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr ⟨f, hf, rfl⟩)
    · exact Or.inr ⟨f, hf, rfl⟩
  · rintro ((hx | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨f, Or.inl hf, rfl⟩
    · exact Or.inr ⟨f, Or.inr hf, rfl⟩

private lemma baseSubgroup_sublist {G : Type*} [CommGroup G] (K : MonoidAlgebra ℤ G)
    {L₁ L₂ : List (SzeleFactor G)} (h : List.Sublist L₁ L₂) :
    baseSubgroup K L₁ ≤ baseSubgroup K L₂ := by
  refine Subgroup.closure_mono (Set.union_subset Set.subset_union_left ?_)
  rintro x ⟨f, hf, rfl⟩
  exact Set.mem_union_right _ ⟨f, h.subset hf, rfl⟩

private lemma support_eval_subset_zpowers {G : Type*} [CommGroup G] (f : SzeleFactor G) :
    (f.eval.coeff.support : Set G) ⊆ (Subgroup.zpowers f.base : Set G) := by
  classical
  cases f with
  | binom a =>
    intro x hx
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
    by_cases hx1 : x = 1
    · rw [hx1]; exact Subgroup.one_mem _
    · by_cases hxa : x = a
      · rw [hxa]; exact Subgroup.mem_zpowers a
      · exfalso
        apply hx
        change ((1 - MonoidAlgebra.single a (1 : ℤ)).coeff x) = 0
        rw [MonoidAlgebra.coeff_sub, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
          MonoidAlgebra.coeff_single, FunLike.coe_sub, Pi.sub_apply,
          Finsupp.single_apply, Finsupp.single_apply,
          ite_eq_right hx1, ite_eq_right hxa, sub_zero]
  | simplex a p _ =>
    intro x hx
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
    change (simplexElem a p).coeff x ≠ 0 at hx
    unfold simplexElem at hx
    rw [coeff_sum_apply] at hx
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    by_cases hxa : x = a ^ j
    · rw [hxa]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers a) j
    · exfalso
      apply hj
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact ite_eq_right hxa

private lemma support_mul_evalProd_subset_baseSubgroup {G : Type*} [CommGroup G]
    (K : MonoidAlgebra ℤ G) (L : List (SzeleFactor G)) :
    ((K * evalProd L).coeff.support : Set G) ⊆ (baseSubgroup K L : Set G) := by
  classical
  induction L generalizing K with
  | nil =>
    rw [evalProd_nil, mul_one]
    exact Subgroup.subset_closure.trans (Subgroup.closure_mono Set.subset_union_left)
  | cons f L ih =>
    have hmul_eq : K * evalProd (f :: L) = (K * f.eval) * evalProd L := by
      rw [evalProd_cons, mul_assoc]
    rw [hmul_eq]
    have h1 := ih (K * f.eval)
    have hzpow_le : Subgroup.zpowers f.base ≤ baseSubgroup K (f :: L) := by
      rw [Subgroup.zpowers_le]
      exact Subgroup.subset_closure (Set.mem_union_right _ ⟨f, by simp, rfl⟩)
    have hsub : baseSubgroup (K * f.eval) L ≤ baseSubgroup K (f :: L) := by
      rw [baseSubgroup, Subgroup.closure_le]
      rintro x (hx | ⟨g, hg, rfl⟩)
      · have hmul := MonoidAlgebra.support_coeff_mul_subset K f.eval hx
        rcases Finset.mem_mul.mp hmul with ⟨u, hu, v, hv, rfl⟩
        exact (baseSubgroup K (f :: L)).mul_mem
          (Subgroup.subset_closure (Or.inl hu))
          (hzpow_le (support_eval_subset_zpowers f hv))
      · exact Subgroup.subset_closure (Set.mem_union_right _ ⟨g, List.mem_cons_of_mem f hg, rfl⟩)
    exact h1.trans hsub

private def IsIrred {G : Type*} [CommGroup G] (K : MonoidAlgebra ℤ G)
    (L : List (SzeleFactor G)) : Prop :=
  K * evalProd L = 0 ∧ ∀ i : Fin L.length, K * evalProd (L.eraseIdx i) ≠ 0

private lemma isIrred_perm {G : Type*} [CommGroup G] {K : MonoidAlgebra ℤ G}
    {L₁ L₂ : List (SzeleFactor G)} (hp : L₁.Perm L₂) (h : IsIrred K L₁) : IsIrred K L₂ := by
  refine ⟨by rw [← evalProd_perm hp, h.1], fun i ↦ ?_⟩
  obtain ⟨j, hj_lt, hj⟩ := List.getElem_of_mem (hp.symm.mem_iff.mp (List.getElem_mem i.isLt))
  have herr : (L₁.eraseIdx j).Perm (L₂.eraseIdx i) := by
    have hL₁ : (L₁[j] :: L₁.eraseIdx j).Perm L₁ := List.getElem_cons_eraseIdx_perm hj_lt
    have hL₁' : (L₂[(i : ℕ)] :: L₁.eraseIdx j).Perm L₁ := by rw [← hj]; exact hL₁
    have hL₂ : (L₂[(i : ℕ)] :: L₂.eraseIdx i).Perm L₂ := List.getElem_cons_eraseIdx_perm i.isLt
    exact List.Perm.cons_inv (a := L₂[(i : ℕ)]) (hL₁'.trans (hp.trans hL₂.symm))
  rw [← evalProd_perm herr]
  exact h.2 ⟨j, hj_lt⟩

private lemma exists_sublist_map_isIrred {G : Type*} [CommGroup G] {ι : Type*}
    (K : MonoidAlgebra ℤ G) (idx : List ι) (φ : ι → SzeleFactor G) (f : SzeleFactor G)
    (h0 : K * evalProd (idx.map φ) * f.eval = 0)
    (hne : K * evalProd (idx.map φ) ≠ 0) :
    ∃ idx' : List ι, List.Sublist idx' idx ∧ IsIrred K (f :: idx'.map φ) := by
  suffices h : ∀ n : ℕ, ∀ M : List ι, M.length ≤ n →
      K * evalProd (f :: M.map φ) = 0 → K * evalProd (M.map φ) ≠ 0 →
      ∃ M', List.Sublist M' M ∧ IsIrred K (f :: M'.map φ) by
    have h0' : K * evalProd (f :: idx.map φ) = 0 := by
      rw [evalProd_cons, mul_comm f.eval, ← mul_assoc]
      exact h0
    exact h idx.length idx le_rfl h0' hne
  intro n
  induction n with
  | zero =>
    intro M hlen h0M hneM
    cases M with
    | nil =>
      refine ⟨[], List.Sublist.refl _, h0M, fun i ↦ ?_⟩
      rcases i with ⟨_ | _, hi⟩
      · simpa [evalProd_nil] using hneM
      · simp at hi
    | cons _ _ =>
      simp at hlen
  | succ n ih =>
    intro M hlen h0M hneM
    by_cases hirr : ∀ i : Fin M.length, K * evalProd (f :: (M.eraseIdx i).map φ) ≠ 0
    · refine ⟨M, List.Sublist.refl _, h0M, fun i ↦ ?_⟩
      rcases i with ⟨_ | k, hidx⟩
      · simpa using hneM
      · have hk_lt : k < M.length := by
          simp only [List.length_cons, List.length_map] at hidx
          omega
        simpa [List.eraseIdx_cons_succ, List.eraseIdx_map] using hirr ⟨k, hk_lt⟩
    · push Not at hirr
      obtain ⟨i, hi⟩ := hirr
      have hne_erase : K * evalProd ((M.eraseIdx i).map φ) ≠ 0 := by
        intro hz
        apply hneM
        have hi_lt : (i : ℕ) < (M.map φ).length := by simp
        rw [← evalProd_eraseIdx_mul (M.map φ) ⟨i, hi_lt⟩, List.eraseIdx_map]
        calc K * ((M.map φ)[(i : ℕ)].eval * evalProd ((M.eraseIdx i).map φ))
            = (M.map φ)[(i : ℕ)].eval * (K * evalProd ((M.eraseIdx i).map φ)) := by ring
          _ = 0 := by rw [hz, mul_zero]
      have hlen_erase : (M.eraseIdx i).length ≤ n := by
        rw [List.length_eraseIdx_of_lt i.isLt]
        omega
      obtain ⟨M', hsub, hirr'⟩ := ih (M.eraseIdx i) hlen_erase hi hne_erase
      exact ⟨M', hsub.trans (List.eraseIdx_sublist _ _), hirr'⟩

private lemma base_ne_one_of_isIrred_two_le {G : Type*} [CommGroup G]
    {K : MonoidAlgebra ℤ G} {L : List (SzeleFactor G)}
    (hirr : IsIrred K L) (h2 : 2 ≤ L.length) {f : SzeleFactor G} (hf : f ∈ L) :
    f.base ≠ 1 := by
  intro hb
  obtain ⟨i, hi_lt, hi⟩ := List.getElem_of_mem hf
  let L₁ : List (SzeleFactor G) := L.eraseIdx i
  have hirr_rem : K * evalProd L₁ ≠ 0 := hirr.2 ⟨i, hi_lt⟩
  have hev : ∀ g : SzeleFactor G, g.base = 1 → g.eval = 0 ∨
      ∃ p : ℕ, 0 < p ∧ g.eval = (p : ℤ) • (1 : MonoidAlgebra ℤ G) := by
    intro g hg
    cases g with
    | binom a =>
      left
      simp only [SzeleFactor.base] at hg
      simp [SzeleFactor.eval, hg, MonoidAlgebra.one_def]
    | simplex a p hp =>
      right
      refine ⟨p, hp.pos, ?_⟩
      simp only [SzeleFactor.base] at hg
      simp [SzeleFactor.eval, simplexElem, hg, MonoidAlgebra.one_def, Finset.sum_const,
        Finset.card_range]
  rcases hev L[i] (by simp [hi, hb]) with h0 | ⟨p, hp, hp_eq⟩
  · have hother : ∃ k : Fin L.length, (k : ℕ) ≠ i := by
      by_cases hi0 : i = 0
      · exact ⟨⟨1, by omega⟩, by simp [hi0]⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (by simp_all)⟩
    obtain ⟨k, hk⟩ := hother
    have hmem : L[i] ∈ L.eraseIdx k := mem_eraseIdx_of_ne L hi_lt k.isLt hk.symm
    apply hirr.2 k
    rw [evalProd_eq_zero_of_mem_eq_zero hmem h0, mul_zero]
  · have hmul : (p : ℤ) • (K * evalProd L₁) = 0 := by
      calc (p : ℤ) • (K * evalProd L₁)
          = K * ((p : ℤ) • (1 : MonoidAlgebra ℤ G) * evalProd L₁) := by
            rw [Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm]
        _ = K * (L[i].eval * evalProd (L.eraseIdx i)) := by rw [← hp_eq]
        _ = K * evalProd L := by rw [evalProd_eraseIdx_mul L ⟨i, hi_lt⟩]
        _ = 0 := hirr.1
    apply hirr_rem
    ext x
    have hx := congrArg (fun z : MonoidAlgebra ℤ G ↦ z.coeff x) hmul
    rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_zero,
      zero_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Int.natCast_ne_zero.mpr hp.ne')

private lemma base_mem_closure_of_mul_eval_eq_zero {G : Type*} [CommGroup G]
    {K : MonoidAlgebra ℤ G} (hK : K ≠ 0) (f : SzeleFactor G) (h0 : K * f.eval = 0) :
    f.base ∈ Subgroup.closure (K.coeff.support : Set G) := by
  classical
  have hbinom : ∀ a : G, K * (1 - MonoidAlgebra.single a (1 : ℤ)) = 0 →
      a ∈ Subgroup.closure (K.coeff.support : Set G) := by
    intro a ha
    have heq : K = K * MonoidAlgebra.single a (1 : ℤ) :=
      sub_eq_zero.mp (by simpa [mul_sub] using ha)
    have hne : K.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
      intro h; apply hK; ext x; exact congrFun (congrArg DFunLike.coe h) x)
    obtain ⟨b, hb⟩ := hne
    have hba : b * a ∈ (K * MonoidAlgebra.single a (1 : ℤ)).coeff.support := by
      rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul_single_apply, mul_inv_cancel_right,
        mul_one]
      exact Finsupp.mem_support_iff.mp hb
    rw [← heq] at hba
    have hmem : b⁻¹ * (b * a) ∈ Subgroup.closure (K.coeff.support : Set G) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure hb))
        (Subgroup.subset_closure hba)
    simpa using hmem
  cases f with
  | binom a =>
    exact hbinom a h0
  | simplex a p hp =>
    have hp_pos : 0 < p := hp.pos
    have hap : a ^ p ∈ Subgroup.closure (K.coeff.support : Set G) := by
      apply hbinom (a ^ p)
      calc K * (1 - MonoidAlgebra.single (a ^ p) (1 : ℤ))
          = K * ((1 - MonoidAlgebra.single a (1 : ℤ)) * simplexElem a p) := by
            rw [one_sub_single_mul_simplexElem]
        _ = (K * simplexElem a p) * (1 - MonoidAlgebra.single a (1 : ℤ)) := by ring
        _ = 0 := by
          rw [show K * simplexElem a p = K * (SzeleFactor.simplex a p hp).eval from rfl,
            h0, zero_mul]
    have hsplit : simplexElem a p = 1 + ∑ j ∈ Finset.Ico 1 p,
        MonoidAlgebra.single (a ^ j) (1 : ℤ) := by
      unfold simplexElem
      have hr : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hr, Finset.sum_insert (by simp), pow_zero, MonoidAlgebra.one_def]
    have hneg : -K = ∑ j ∈ Finset.Ico 1 p, K * MonoidAlgebra.single (a ^ j) (1 : ℤ) := by
      have h0' : K + ∑ j ∈ Finset.Ico 1 p, K * MonoidAlgebra.single (a ^ j) (1 : ℤ) = 0 := by
        calc K + ∑ j ∈ Finset.Ico 1 p, K * MonoidAlgebra.single (a ^ j) (1 : ℤ)
            = K * (1 + ∑ j ∈ Finset.Ico 1 p, MonoidAlgebra.single (a ^ j) (1 : ℤ)) := by
              rw [mul_add, mul_one, Finset.mul_sum]
          _ = K * simplexElem a p := by rw [← hsplit]
          _ = 0 := h0
      exact (eq_neg_of_add_eq_zero_right h0').symm
    have hne : K.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
      intro h; apply hK; ext x; exact congrFun (congrArg DFunLike.coe h) x)
    obtain ⟨c, hc⟩ := hne
    have hc_neg : (-K).coeff c ≠ 0 := by
      simpa using Finsupp.mem_support_iff.mp hc
    rw [hneg, coeff_sum_apply] at hc_neg
    obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc_neg
    rw [MonoidAlgebra.coeff_mul_single_apply, mul_one] at hj_ne
    have hj_mem : c * (a ^ j)⁻¹ ∈ K.coeff.support := Finsupp.mem_support_iff.mpr hj_ne
    have haj : a ^ j ∈ Subgroup.closure (K.coeff.support : Set G) := by
      have hinv : (c * (a ^ j)⁻¹)⁻¹ * c ∈ Subgroup.closure (K.coeff.support : Set G) :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure hj_mem))
          (Subgroup.subset_closure hc)
      simpa [mul_inv_rev, mul_assoc] using hinv
    have hj_lt : 1 ≤ j ∧ j < p := Finset.mem_Ico.mp hj
    have hcop : Nat.Coprime j p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj_lt.1 hj_lt.2)).symm
    have hbez : ((Nat.gcd j p : ℕ) : ℤ) = j * Nat.gcdA j p + p * Nat.gcdB j p :=
      Nat.gcd_eq_gcd_ab j p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have ha_eq : a = (a ^ j) ^ Nat.gcdA j p * (a ^ p) ^ Nat.gcdB j p := by
      calc a = a ^ (1 : ℤ) := (zpow_one a).symm
        _ = a ^ ((j : ℤ) * Nat.gcdA j p + (p : ℤ) * Nat.gcdB j p) := by rw [← hbez]
        _ = a ^ ((j : ℤ) * Nat.gcdA j p) * a ^ ((p : ℤ) * Nat.gcdB j p) := zpow_add _ _ _
        _ = (a ^ (j : ℤ)) ^ Nat.gcdA j p * (a ^ (p : ℤ)) ^ Nat.gcdB j p := by
            rw [zpow_mul, zpow_mul]
        _ = (a ^ j) ^ Nat.gcdA j p * (a ^ p) ^ Nat.gcdB j p := by
            rw [zpow_natCast, zpow_natCast]
    rw [ha_eq]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ haj _) (Subgroup.zpow_mem _ hap _)

private lemma exists_multiplier_of_two_le_omega {G : Type*} [CommGroup G] [Finite G]
    (f : SzeleFactor G) (h2 : 2 ≤ Ω (orderOf f.base)) :
    ∃ (b : G) (M : MonoidAlgebra ℤ G),
      b ∈ Subgroup.zpowers f.base ∧
      Ω (orderOf b) + 1 = Ω (orderOf f.base) ∧
      f.eval * M = (SzeleFactor.binom b).eval := by
  have hord_pos : 0 < orderOf f.base := orderOf_pos f.base
  have hord_ne1 : orderOf f.base ≠ 1 := by
    intro h1
    rw [h1, cardFactors_one] at h2
    omega
  cases f with
  | binom a =>
    dsimp only [SzeleFactor.base] at h2 hord_pos hord_ne1
    set q := (orderOf a).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hord_ne1
    have hq_dvd : q ∣ orderOf a := Nat.minFac_dvd (orderOf a)
    refine ⟨a ^ q, simplexElem a q, Subgroup.pow_mem _ (Subgroup.mem_zpowers a) q, ?_, ?_⟩
    · rw [orderOf_pow a, Nat.gcd_eq_right hq_dvd]
      have hdiv_ne0 : orderOf a / q ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hord_pos hq_dvd) hq_prime.pos).ne'
      have hmul : q * (orderOf a / q) = orderOf a := Nat.mul_div_cancel' hq_dvd
      have hΩ := congrArg Ω hmul
      rw [cardFactors_mul hq_prime.ne_zero hdiv_ne0, cardFactors_apply_prime hq_prime] at hΩ
      change Ω (orderOf a / q) + 1 = Ω (orderOf a)
      omega
    · exact one_sub_single_mul_simplexElem a q
  | simplex a p hp =>
    dsimp only [SzeleFactor.base] at h2 hord_pos hord_ne1
    by_cases hpdvd : p ∣ orderOf a
    · refine ⟨a ^ p, 1 - MonoidAlgebra.single a (1 : ℤ),
          Subgroup.pow_mem _ (Subgroup.mem_zpowers a) p, ?_, ?_⟩
      · rw [orderOf_pow a, Nat.gcd_eq_right hpdvd]
        have hdiv_ne0 : orderOf a / p ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hord_pos hpdvd) hp.pos).ne'
        have hmul : p * (orderOf a / p) = orderOf a := Nat.mul_div_cancel' hpdvd
        have hΩ := congrArg Ω hmul
        rw [cardFactors_mul hp.ne_zero hdiv_ne0, cardFactors_apply_prime hp] at hΩ
        change Ω (orderOf a / p) + 1 = Ω (orderOf a)
        omega
      · dsimp only [SzeleFactor.eval]
        rw [mul_comm, one_sub_single_mul_simplexElem]
    · set q := (orderOf a).minFac
      have hq_prime : q.Prime := Nat.minFac_prime hord_ne1
      have hq_dvd : q ∣ orderOf a := Nat.minFac_dvd (orderOf a)
      have hcop : Nat.Coprime (orderOf a) p :=
        (hp.coprime_iff_not_dvd.mpr hpdvd).symm
      have hord_ap : orderOf (a ^ p) = orderOf a := by
        rw [orderOf_pow a, hcop.gcd_eq_one, Nat.div_one]
      refine ⟨(a ^ p) ^ q, (1 - MonoidAlgebra.single a (1 : ℤ)) * simplexElem (a ^ p) q,
          ?_, ?_, ?_⟩
      · rw [← pow_mul]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers a) (p * q)
      · rw [orderOf_pow (a ^ p), hord_ap, Nat.gcd_eq_right hq_dvd]
        have hdiv_ne0 : orderOf a / q ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hord_pos hq_dvd) hq_prime.pos).ne'
        have hmul : q * (orderOf a / q) = orderOf a := Nat.mul_div_cancel' hq_dvd
        have hΩ := congrArg Ω hmul
        rw [cardFactors_mul hq_prime.ne_zero hdiv_ne0, cardFactors_apply_prime hq_prime] at hΩ
        change Ω (orderOf a / q) + 1 = Ω (orderOf a)
        omega
      · calc simplexElem a p * ((1 - MonoidAlgebra.single a (1 : ℤ)) * simplexElem (a ^ p) q)
            = ((1 - MonoidAlgebra.single a (1 : ℤ)) * simplexElem a p) *
                simplexElem (a ^ p) q := by ring
          _ = (1 - MonoidAlgebra.single (a ^ p) (1 : ℤ)) * simplexElem (a ^ p) q := by
              rw [one_sub_single_mul_simplexElem]
          _ = (SzeleFactor.binom ((a ^ p) ^ q)).eval :=
              one_sub_single_mul_simplexElem (a ^ p) q

private lemma sublist_exists_perm_append {α : Type*} {M L : List α} (h : List.Sublist M L) :
    ∃ R : List α, L.Perm (M ++ R) := by
  induction h with
  | slnil => exact ⟨[], List.Perm.refl _⟩
  | cons a _ ih =>
    obtain ⟨R, hR⟩ := ih
    exact ⟨a :: R, (hR.cons a).trans List.perm_middle.symm⟩
  | cons_cons a _ ih =>
    obtain ⟨R, hR⟩ := ih
    exact ⟨R, hR.cons a⟩

private lemma isIrred_split_right {G : Type*} [CommGroup G]
    {K : MonoidAlgebra ℤ G} {L₁ L₂ : List (SzeleFactor G)}
    (hirr : IsIrred K (L₁ ++ L₂)) (hL₂ : L₂ ≠ []) :
    K * evalProd L₁ ≠ 0 ∧ IsIrred (K * evalProd L₁) L₂ := by
  have h0 : (K * evalProd L₁) * evalProd L₂ = 0 := by
    rw [mul_assoc, ← evalProd_append]
    exact hirr.1
  have hK' : K * evalProd L₁ ≠ 0 := by
    intro hz
    have hk := hirr.2 ⟨L₁.length, by
      rw [List.length_append]
      exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hL₂)⟩
    rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self] at hk
    apply hk
    cases L₂ with
    | nil => exact absurd rfl hL₂
    | cons _ _ =>
      simp only [List.eraseIdx_cons_zero, evalProd_append, ← mul_assoc]
      rw [hz, zero_mul]
  refine ⟨hK', h0, fun i ↦ ?_⟩
  have hlen : L₁.length + i.val < (L₁ ++ L₂).length := by
    rw [List.length_append]
    exact Nat.add_lt_add_left i.isLt _
  have hk := hirr.2 ⟨L₁.length + i.val, hlen⟩
  rw [List.eraseIdx_append_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left] at hk
  simpa [evalProd_append, ← mul_assoc] using hk

end GroupRingHelpers

section SzeleHilfssatz

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

private lemma szele_hilfssatz {G : Type*} [CommGroup G] [Finite G] (W : ℕ) :
    ∀ (K : MonoidAlgebra ℤ G) (L : List (SzeleFactor G)),
      szeleWeight L ≤ W → L ≠ [] → IsIrred K L →
      subgroupOmega (baseSubgroup K L) -
          subgroupOmega (Subgroup.closure (K.coeff.support : Set G)) < L.length := by
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro K L hW hLne hirr
    by_cases hlen1 : L.length = 1
    · cases L with
      | nil => exact absurd rfl hLne
      | cons f rest =>
        have hrest : rest = [] := List.length_eq_zero_iff.mp (by simpa using hlen1)
        subst hrest
        have hK0 : K ≠ 0 := by simpa [evalProd_nil] using hirr.2 ⟨0, by simp⟩
        have hf0 : K * f.eval = 0 := by simpa [evalProd] using hirr.1
        have hmem := base_mem_closure_of_mul_eval_eq_zero hK0 f hf0
        have heq : baseSubgroup K [f] = Subgroup.closure (K.coeff.support : Set G) := by
          refine le_antisymm ?_ (closure_support_le_baseSubgroup K [f])
          rw [baseSubgroup, Subgroup.closure_le]
          rintro x (hx | ⟨g, hg, rfl⟩)
          · exact Subgroup.subset_closure hx
          · simp only [Set.mem_ofPred_eq, List.mem_singleton] at hg
            subst hg
            exact hmem
        rw [heq, Nat.sub_self]
        simp
    · have hlen2 : 2 ≤ L.length := by
        have := List.length_pos_of_ne_nil hLne
        omega
      have hbase_ne1 : ∀ f ∈ L, f.base ≠ 1 :=
        fun _ hf ↦ base_ne_one_of_isIrred_two_le hirr hlen2 hf
      have hω_pos : ∀ f ∈ L, 1 ≤ Ω (orderOf f.base) := by
        intro f hf
        rw [Nat.succ_le_iff, cardFactors_pos_iff (orderOf_pos _).ne']
        exact mt orderOf_eq_one_iff.mp (hbase_ne1 f hf)
      have h_ineq16 : ∀ (L₁ L₂ : List (SzeleFactor G)),
          L.Perm (L₁ ++ L₂) → L₁ ≠ [] → L₂ ≠ [] →
          subgroupOmega (baseSubgroup K L) - subgroupOmega (baseSubgroup K L₁) <
            L₂.length := by
        intro L₁ L₂ hperm h₁ h₂
        have hirr' : IsIrred K (L₁ ++ L₂) := isIrred_perm hperm hirr
        obtain ⟨_, hirr₂⟩ := isIrred_split_right hirr' h₂
        have hw1 : 1 ≤ szeleWeight L₁ := by
          obtain ⟨f₁, hf₁⟩ := List.exists_mem_of_length_pos (List.length_pos_of_ne_nil h₁)
          have hf₁L : f₁ ∈ L := hperm.symm.mem_iff.mp (List.mem_append_left L₂ hf₁)
          have hle : Ω (orderOf f₁.base) ≤ szeleWeight L₁ :=
            List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hf₁)
          exact le_trans (hω_pos f₁ hf₁L) hle
        have hw_sum : szeleWeight L₁ + szeleWeight L₂ = szeleWeight L := by
          rw [← szeleWeight_append, szeleWeight_perm hperm.symm]
        have hw2_lt : szeleWeight L₂ < W := by omega
        have hih := ih (szeleWeight L₂) hw2_lt (K * evalProd L₁) L₂ le_rfl h₂ hirr₂
        have hU :
            Subgroup.closure ((K * evalProd L₁).coeff.support : Set G) ≤ baseSubgroup K L₁ := by
          rw [Subgroup.closure_le]
          exact support_mul_evalProd_subset_baseSubgroup K L₁
        have hsup := subgroupOmega_sup_sub_le hU
          (Subgroup.closure (SzeleFactor.base '' {f | f ∈ L₂}))
        have hL_eq : baseSubgroup K L =
            baseSubgroup K L₁ ⊔ Subgroup.closure (SzeleFactor.base '' {f | f ∈ L₂}) := by
          rw [baseSubgroup_perm K hperm, baseSubgroup_append]
        have hK'_eq : baseSubgroup (K * evalProd L₁) L₂ =
            Subgroup.closure ((K * evalProd L₁).coeff.support : Set G) ⊔
              Subgroup.closure (SzeleFactor.base '' {f | f ∈ L₂}) := by
          unfold baseSubgroup
          rw [Subgroup.closure_union]
        rw [← hL_eq, ← hK'_eq] at hsup
        omega
      by_cases hall1 : ∀ f ∈ L, Ω (orderOf f.base) ≤ 1
      · have hsplit : ∃ (L₁ : List (SzeleFactor G)) (f : SzeleFactor G),
            L = L₁ ++ [f] ∧ L₁ ≠ [] := by
          refine ⟨L.dropLast, L.getLast hLne, (List.dropLast_append_getLast hLne).symm, ?_⟩
          intro hnil
          have := congrArg List.length (List.dropLast_append_getLast hLne)
          rw [hnil] at this
          simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at this
          omega
        obtain ⟨L₁, f_last, rfl, hL₁ne⟩ := hsplit
        have hstep1 : subgroupOmega (baseSubgroup K L₁) -
            subgroupOmega (Subgroup.closure (K.coeff.support : Set G)) ≤ L₁.length := by
          have hall1' : ∀ g ∈ L₁, Ω (orderOf g.base) ≤ 1 :=
            fun g hg ↦ hall1 g (List.mem_append_left [f_last] hg)
          clear h_ineq16 hirr hlen1 hlen2 hbase_ne1 hω_pos hall1 hW hL₁ne hLne
          induction L₁ with
          | nil =>
            have hbot : baseSubgroup K [] = Subgroup.closure (K.coeff.support : Set G) := by
              unfold baseSubgroup
              congr 1
              simp only [List.not_mem_nil, Set.ofPred_false, Set.image_empty, Set.union_empty]
            rw [hbot, Nat.sub_self]
            omega
          | cons g gs ihgs =>
            have h1 := ihgs (fun x hx ↦ hall1' x (List.mem_cons_of_mem g hx))
            have hbase_eq : baseSubgroup K (g :: gs) =
                baseSubgroup K gs ⊔ Subgroup.zpowers g.base := by
              refine le_antisymm ?_
                (sup_le (baseSubgroup_sublist K (List.sublist_cons_self g gs)) ?_)
              · rw [baseSubgroup, Subgroup.closure_le]
                rintro x (hx | ⟨h, hh, rfl⟩)
                · exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl hx))
                · rcases List.mem_cons.mp hh with rfl | hmem
                  · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
                  · exact Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inr ⟨h, hmem, rfl⟩))
              · rw [Subgroup.zpowers_le]
                exact Subgroup.subset_closure (Set.mem_union_right _ ⟨g, List.mem_cons_self, rfl⟩)
            have hstep := subgroupOmega_sup_zpowers_sub_le (baseSubgroup K gs) g.base
            have hg1 : Ω (orderOf g.base) ≤ 1 := hall1' g List.mem_cons_self
            rw [← hbase_eq] at hstep
            have hmono := subgroupOmega_le_of_le (closure_support_le_baseSubgroup K gs)
            simp only [List.length_cons]
            omega
        have hstep2 := h_ineq16 L₁ [f_last] (List.Perm.refl _) hL₁ne (by simp)
        have hmono := subgroupOmega_le_of_le
          (baseSubgroup_sublist K (List.sublist_append_left L₁ [f_last]))
        have hmono0 := subgroupOmega_le_of_le (closure_support_le_baseSubgroup K L₁)
        simp only [List.length_append, List.length_cons, List.length_nil] at hstep2 ⊢
        omega
      · push Not at hall1
        obtain ⟨f, hfL, hf2⟩ := hall1
        have hperm0 : ∃ L₀ : List (SzeleFactor G), L.Perm (L₀ ++ [f]) ∧ L₀ ≠ [] := by
          obtain ⟨i, hi_lt, hi⟩ := List.getElem_of_mem hfL
          refine ⟨L.eraseIdx i, ?_, ?_⟩
          · rw [← hi]
            exact (List.getElem_cons_eraseIdx_perm hi_lt).symm.trans
              (by simpa using (List.perm_append_comm : ([L[i]] ++ L.eraseIdx i).Perm
                (L.eraseIdx i ++ [L[i]])))
          · intro hnil
            have := congrArg List.length hnil
            rw [List.length_eraseIdx_of_lt hi_lt, List.length_nil] at this
            omega
        obtain ⟨L₀, hpermL₀, hL₀ne⟩ := hperm0
        obtain ⟨b, M, hb_zpow, hb_omega, hfM⟩ := exists_multiplier_of_two_le_omega f hf2
        have hirrL₀ : IsIrred K (L₀ ++ [f]) := isIrred_perm hpermL₀ hirr
        have hL₀f0 : K * evalProd L₀ * (SzeleFactor.binom b).eval = 0 := by
          calc K * evalProd L₀ * (SzeleFactor.binom b).eval
              = K * evalProd L₀ * (f.eval * M) := by rw [hfM]
            _ = (K * evalProd (L₀ ++ [f])) * M := by
              rw [evalProd_append, evalProd_cons, evalProd_nil, mul_one]; ring
            _ = 0 := by rw [hirrL₀.1, zero_mul]
        have hL₀ne0 : K * evalProd L₀ ≠ 0 := (isIrred_split_right hirrL₀ (by simp)).1
        obtain ⟨M_sub, hMsub, hirr_sub⟩ := exists_sublist_map_isIrred K L₀ id (.binom b)
          (by simpa [List.map_id] using hL₀f0) (by simpa [List.map_id] using hL₀ne0)
        rw [List.map_id] at hirr_sub
        have hw_sub_lt : szeleWeight (.binom b :: M_sub) < W := by
          have h1 : szeleWeight (.binom b :: M_sub) = Ω (orderOf b) + szeleWeight M_sub := by
            simp only [szeleWeight, List.map_cons, List.sum_cons, SzeleFactor.base]
          have h2 : szeleWeight M_sub ≤ szeleWeight L₀ := szeleWeight_sublist hMsub
          have h3 : szeleWeight L₀ + Ω (orderOf f.base) = szeleWeight L := by
            rw [szeleWeight_perm hpermL₀, szeleWeight_append]
            simp only [szeleWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero]
          omega
        have hih_sub := ih (szeleWeight (.binom b :: M_sub)) hw_sub_lt K (.binom b :: M_sub)
          le_rfl (by simp) hirr_sub
        by_cases hMnil : M_sub = []
        · subst hMnil
          have hK0 : K ≠ 0 := by simpa [evalProd_nil] using hirr_sub.2 ⟨0, by simp⟩
          have hb_eval0 : K * (SzeleFactor.binom b).eval = 0 := by
            simpa [evalProd] using hirr_sub.1
          have hb_mem : b ∈ Subgroup.closure (K.coeff.support : Set G) :=
            base_mem_closure_of_mul_eval_eq_zero hK0 (.binom b) hb_eval0
          have hstep_b := subgroupOmega_sup_zpowers_sub_le_one_of_mem hb_mem hb_zpow hb_omega
          have hK_f_eq : baseSubgroup K [f] =
              Subgroup.closure (K.coeff.support : Set G) ⊔ Subgroup.zpowers f.base := by
            refine le_antisymm ?_ (sup_le (closure_support_le_baseSubgroup K [f]) ?_)
            · rw [baseSubgroup, Subgroup.closure_le]
              rintro x (hx | ⟨h, hh, rfl⟩)
              · exact Subgroup.mem_sup_left (Subgroup.subset_closure hx)
              · simp only [Set.mem_ofPred_eq, List.mem_singleton] at hh
                subst hh
                exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
            · rw [Subgroup.zpowers_le]
              exact Subgroup.subset_closure (Set.mem_union_right _ ⟨f, by simp, rfl⟩)
          rw [← hK_f_eq] at hstep_b
          have hperm_f : L.Perm ([f] ++ L₀) := hpermL₀.trans List.perm_append_comm
          have hstep2 := h_ineq16 [f] L₀ hperm_f (by simp) hL₀ne
          have hmono := subgroupOmega_le_of_le (closure_support_le_baseSubgroup K [f])
          have hmono2 := subgroupOmega_le_of_le
            (show baseSubgroup K [f] ≤ baseSubgroup K L from
              (baseSubgroup_perm K hperm_f).symm ▸
                baseSubgroup_sublist K (List.sublist_append_left [f] L₀))
          have hlen_eq : L.length = 1 + L₀.length := by
            simpa [add_comm] using hpermL₀.length_eq
          omega
        · obtain ⟨R, hRperm⟩ := sublist_exists_perm_append hMsub
          have hperm_split : L.Perm (M_sub ++ (R ++ [f])) := by
            refine hpermL₀.trans ?_
            rw [← List.append_assoc]
            exact hRperm.append_right [f]
          have hstep2 := h_ineq16 M_sub (R ++ [f]) hperm_split hMnil (by simp)
          have hmono1 := subgroupOmega_le_of_le (baseSubgroup_sublist K
            (List.sublist_cons_self (SzeleFactor.binom b) M_sub))
          have hmono0 := subgroupOmega_le_of_le (closure_support_le_baseSubgroup K M_sub)
          have hmono2 := subgroupOmega_le_of_le
            (show baseSubgroup K M_sub ≤ baseSubgroup K L from
              (baseSubgroup_perm K hperm_split).symm ▸
                baseSubgroup_sublist K (List.sublist_append_left M_sub (R ++ [f])))
          have hlen_eq : L.length = M_sub.length + (R ++ [f]).length := by
            simpa [List.length_append] using hperm_split.length_eq
          simp only [List.length_cons] at hih_sub
          omega

end SzeleHilfssatz

section HajosProof

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

private lemma hajos_prime_lengths :
    ∀ (r : ℕ), 1 ≤ r →
      ∀ {ι : Type} [Fintype ι] [Nonempty ι], Fintype.card ι = r →
      ∀ {G : Type*} [CommGroup G] {β : ι → G} {p : ι → ℕ},
        (∀ i, (p i).Prime) →
        Function.Bijective (fun c : (i : ι) → Fin (p i) ↦ ∏ i : ι, β i ^ (c i : ℕ)) →
        ∃ i : ι, β i ^ p i = 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr ι _ _ hcard G _ β p hp hfac
    classical
    have hfinG : Finite G := Finite.of_surjective _ hfac.2
    let _ : Fintype G := Fintype.ofFinite G
    have hcardG : Nat.card G = ∏ i : ι, p i := by
      have heq := Nat.card_congr (Equiv.ofBijective _ hfac)
      simpa [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_fin] using heq.symm
    rcases eq_or_lt_of_le hr with rfl | hr2
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      refine ⟨i₀, ?_⟩
      have hG1 : Fintype.card G = p i₀ := by
        rw [← Nat.card_eq_fintype_card, hcardG]
        have huniq : ∀ j : ι, j = i₀ := by
          have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          intro j; exact Subsingleton.elim j i₀
        rw [Finset.prod_eq_single i₀]
        · intro j _ hj; exact absurd (huniq j) hj
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      rw [← hG1]
      exact pow_card_eq_one
    · by_contra hno
      push Not at hno
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      let e : ((i : ι) → Fin (p i)) ≃ G := Equiv.ofBijective _ hfac
      have hprod_simplex :
          (∏ i : ι, simplexElem (β i) (p i)) = ∑ x : G, MonoidAlgebra.single x (1 : ℤ) := by
        have hsim : ∀ i : ι, simplexElem (β i) (p i) =
            ∑ j : Fin (p i), MonoidAlgebra.single (β i ^ (j : ℕ)) (1 : ℤ) := by
          intro i
          unfold simplexElem
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ MonoidAlgebra.single (β i ^ j) (1 : ℤ)) (p i)]
        simp_rw [hsim]
        rw [Fintype.prod_sum]
        calc ∑ c : (i : ι) → Fin (p i),
                ∏ i : ι, MonoidAlgebra.single (β i ^ (c i : ℕ)) (1 : ℤ)
            = ∑ c : (i : ι) → Fin (p i), MonoidAlgebra.single (e c) (1 : ℤ) := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              exact prod_single_one Finset.univ (fun i ↦ β i ^ (c i : ℕ))
          _ = ∑ x : G, MonoidAlgebra.single x (1 : ℤ) :=
              Equiv.sum_comp e (fun x ↦ MonoidAlgebra.single x (1 : ℤ))
      have hmul_sum : MonoidAlgebra.single (β i₀) (1 : ℤ) *
          (∑ x : G, MonoidAlgebra.single x (1 : ℤ)) =
          ∑ x : G, MonoidAlgebra.single x (1 : ℤ) := by
        rw [Finset.mul_sum]
        calc ∑ x : G, MonoidAlgebra.single (β i₀) (1 : ℤ) * MonoidAlgebra.single x (1 : ℤ)
            = ∑ x : G, MonoidAlgebra.single (β i₀ * x) (1 : ℤ) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [MonoidAlgebra.single_mul_single, one_mul]
          _ = ∑ x : G, MonoidAlgebra.single x (1 : ℤ) :=
              Equiv.sum_comp (Equiv.mulLeft (β i₀)) (fun x ↦ MonoidAlgebra.single x (1 : ℤ))
      have hkill : (1 - MonoidAlgebra.single (β i₀) (1 : ℤ)) *
          (∏ i : ι, simplexElem (β i) (p i)) = 0 := by
        rw [hprod_simplex, sub_mul, one_mul, hmul_sum, sub_self]
      have hkill_split :
          (∏ i ∈ Finset.univ.erase i₀, simplexElem (β i) (p i)) *
            (1 - MonoidAlgebra.single (β i₀ ^ p i₀) (1 : ℤ)) = 0 := by
        calc (∏ i ∈ Finset.univ.erase i₀, simplexElem (β i) (p i)) *
              (1 - MonoidAlgebra.single (β i₀ ^ p i₀) (1 : ℤ))
            = (∏ i ∈ Finset.univ.erase i₀, simplexElem (β i) (p i)) *
                ((1 - MonoidAlgebra.single (β i₀) (1 : ℤ)) * simplexElem (β i₀) (p i₀)) := by
              rw [one_sub_single_mul_simplexElem]
          _ = (1 - MonoidAlgebra.single (β i₀) (1 : ℤ)) *
                (simplexElem (β i₀) (p i₀) *
                  ∏ i ∈ Finset.univ.erase i₀, simplexElem (β i) (p i)) := by ring
          _ = (1 - MonoidAlgebra.single (β i₀) (1 : ℤ)) *
                (∏ i : ι, simplexElem (β i) (p i)) := by
              rw [Finset.mul_prod_erase Finset.univ (fun i ↦ simplexElem (β i) (p i))
                (Finset.mem_univ i₀)]
          _ = 0 := hkill
      let idx : List ι := (Finset.univ.erase i₀).toList
      let φ : ι → SzeleFactor G := fun i ↦ SzeleFactor.simplex (β i) (p i) (hp i)
      have heval_idx : evalProd (idx.map φ) =
          ∏ i ∈ Finset.univ.erase i₀, simplexElem (β i) (p i) := by
        simp only [evalProd, List.map_map, Function.comp_def, SzeleFactor.eval, φ]
        rw [← Finset.prod_map_toList (Finset.univ.erase i₀) (fun i ↦ simplexElem (β i) (p i))]
      have hne_idx : (1 : MonoidAlgebra ℤ G) * evalProd (idx.map φ) ≠ 0 := by
        rw [one_mul, heval_idx]
        intro hz
        have haug := congrArg aug hz
        rw [_root_.map_zero, map_prod] at haug
        simp only [aug_simplexElem] at haug
        have hprod_ne : (∏ i ∈ Finset.univ.erase i₀, (p i : ℤ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.natCast_ne_zero.mpr (hp i).ne_zero
        exact hprod_ne haug
      have h0_idx : (1 : MonoidAlgebra ℤ G) * evalProd (idx.map φ) *
          (SzeleFactor.binom (β i₀ ^ p i₀)).eval = 0 := by
        rw [one_mul, heval_idx]
        exact hkill_split
      obtain ⟨idx', hsub_idx, hirr_idx⟩ :=
        exists_sublist_map_isIrred 1 idx φ (.binom (β i₀ ^ p i₀)) h0_idx hne_idx
      have hidx'_nodup : idx'.Nodup := hsub_idx.nodup (Finset.nodup_toList _)
      have hidx'_ne : idx' ≠ [] := by
        intro hnil
        rw [hnil, List.map_nil] at hirr_idx
        have h1 : (1 : MonoidAlgebra ℤ G) * (SzeleFactor.binom (β i₀ ^ p i₀)).eval = 0 := by
          simpa [evalProd] using hirr_idx.1
        rw [one_mul] at h1
        have h1' : (1 : MonoidAlgebra ℤ G) = MonoidAlgebra.single (β i₀ ^ p i₀) (1 : ℤ) :=
          sub_eq_zero.mp h1
        have hc := congrArg (fun z : MonoidAlgebra ℤ G ↦ z.coeff 1) h1'
        rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
          Finsupp.single_eq_same, Finsupp.single_apply] at hc
        by_cases hpow1 : β i₀ ^ p i₀ = 1
        · exact hno i₀ hpow1
        · rw [ite_eq_right (Ne.symm hpow1)] at hc
          omega
      let I : Finset ι := idx'.toFinset
      have hI_card_eq : I.card = idx'.length := List.toFinset_card_of_nodup hidx'_nodup
      have hI_sub : I ⊆ Finset.univ.erase i₀ := fun i hi ↦
        Finset.mem_toList.mp (hsub_idx.subset (List.mem_toFinset.mp hi))
      have hI_nonempty : I.Nonempty := by
        obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (List.length_pos_of_ne_nil hidx'_ne)
        exact ⟨a, List.mem_toFinset.mpr ha⟩
      have hI_card_pos : 1 ≤ I.card := Finset.Nonempty.card_pos hI_nonempty
      have hI_card_lt : I.card < r := by
        rw [← hcard]
        calc I.card ≤ (Finset.univ.erase i₀).card := Finset.card_le_card hI_sub
          _ < (Finset.univ : Finset ι).card := Finset.card_erase_lt_of_mem (Finset.mem_univ i₀)
      let H : Subgroup G := Subgroup.closure (β '' (I : Set ι))
      have hH_le : H ≤ baseSubgroup 1 (.binom (β i₀ ^ p i₀) :: idx'.map φ) := by
        refine Subgroup.closure_mono ?_
        rintro x ⟨i, hi, rfl⟩
        refine Set.mem_union_right _ ⟨φ i, List.mem_cons_of_mem _ ?_, rfl⟩
        exact List.mem_map_of_mem (List.mem_toFinset.mp hi)
      have hω1 :
          subgroupOmega (Subgroup.closure ((1 : MonoidAlgebra ℤ G).coeff.support : Set G)) = 0 := by
        have hbot : Subgroup.closure ((1 : MonoidAlgebra ℤ G).coeff.support : Set G) = ⊥ := by
          rw [eq_bot_iff, Subgroup.closure_le]
          intro x hx
          rw [Finset.mem_coe, Finsupp.mem_support_iff, MonoidAlgebra.one_def,
            MonoidAlgebra.coeff_single, Finsupp.single_apply] at hx
          by_cases hx1 : x = 1
          · exact hx1
          · exfalso; exact hx (ite_eq_right hx1)
        rw [hbot]
        simp [subgroupOmega]
      have hhilf := szele_hilfssatz (szeleWeight (.binom (β i₀ ^ p i₀) :: idx'.map φ))
        1 (.binom (β i₀ ^ p i₀) :: idx'.map φ) le_rfl (by simp) hirr_idx
      rw [hω1, Nat.sub_zero, List.length_cons, List.length_map, ← hI_card_eq] at hhilf
      have hH_omega_le : subgroupOmega H ≤ I.card := by
        have := subgroupOmega_le_of_le hH_le
        omega
      let S₁ := (i : I) → Fin (p i.val)
      let S₂ := (j : (Iᶜ : Finset ι)) → Fin (p j.val)
      let P₁ : S₁ → G := fun a ↦ ∏ i : I, β i.val ^ (a i : ℕ)
      let P₂ : S₂ → G := fun b ↦ ∏ j : (Iᶜ : Finset ι), β j.val ^ (b j : ℕ)
      have hP₁_mem : ∀ a : S₁, P₁ a ∈ H := fun a ↦
        H.prod_mem fun i _ ↦ H.pow_mem (Subgroup.subset_closure ⟨i.val, i.property, rfl⟩) _
      let T₂ := {b : S₂ // P₂ b ∈ H}
      let splitEquiv : ((i : ι) → Fin (p i)) ≃ S₁ × S₂ :=
        { toFun := fun c ↦ (fun i ↦ c i.val, fun j ↦ c j.val)
          invFun := fun ab i ↦ if hi : i ∈ I then ab.1 ⟨i, hi⟩ else
            ab.2 ⟨i, Finset.mem_compl.mpr hi⟩
          left_inv := fun c ↦ by ext i; by_cases hi : i ∈ I <;> simp [hi]
          right_inv := fun ⟨a, b⟩ ↦ by
            ext x
            · simp [x.property]
            · have hx : x.val ∉ I := Finset.mem_compl.mp x.property
              simp [hx] }
      have hprod_split : ∀ (a : S₁) (b : S₂),
          e (splitEquiv.symm (a, b)) = P₁ a * P₂ b := by
        intro a b
        change (∏ i : ι, β i ^ (splitEquiv.symm (a, b) i : ℕ)) = P₁ a * P₂ b
        rw [← Finset.prod_mul_prod_compl I (fun i ↦ β i ^ (splitEquiv.symm (a, b) i : ℕ))]
        congr 1
        · rw [← Finset.prod_coe_sort I (fun i ↦ β i ^ (splitEquiv.symm (a, b) i : ℕ))]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [splitEquiv, i.property]
        · rw [Finset.compl_eq_univ_sdiff]
          rw [← Finset.prod_coe_sort (Finset.univ \ I)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hjn : j.val ∉ I := (Finset.mem_sdiff.mp j.property).2
          simp [splitEquiv, hjn]
      let equivH : S₁ × T₂ ≃ H :=
        { toFun := fun ⟨a, b⟩ ↦ ⟨P₁ a * P₂ b.val, H.mul_mem (hP₁_mem a) b.property⟩
          invFun := fun h ↦
            let ab := splitEquiv (e.symm h.val)
            ⟨ab.1, ab.2, by
              have heq : P₁ ab.1 * P₂ ab.2 = h.val := by
                rw [← hprod_split, show splitEquiv.symm ab = e.symm h.val from
                  splitEquiv.left_inv _, e.apply_symm_apply]
              have hmem2 : P₁ ab.1 * P₂ ab.2 ∈ H := heq ▸ h.property
              exact (H.mul_mem_cancel_left (hP₁_mem ab.1)).mp hmem2⟩
          left_inv := fun ⟨a, b⟩ ↦ by
            dsimp only
            have h_inv : splitEquiv (e.symm (P₁ a * P₂ b.val)) = (a, b.val) := by
              rw [← hprod_split, e.symm_apply_apply, splitEquiv.apply_symm_apply]
            ext x
            · exact congrArg Fin.val (congrFun (congrArg Prod.fst h_inv) x)
            · exact congrArg Fin.val (congrFun (congrArg Prod.snd h_inv) x)
          right_inv := fun h ↦ by
            ext
            dsimp only
            rw [← hprod_split]
            have hinv : splitEquiv.symm (splitEquiv (e.symm h.val)) = e.symm h.val :=
              splitEquiv.left_inv _
            rw [hinv, e.apply_symm_apply] }
      have hcardH : Nat.card H = (∏ i ∈ I, p i) * Nat.card T₂ := by
        rw [← Nat.card_congr equivH, Nat.card_prod]
        congr 1
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        simp only [Fintype.card_fin]
        rw [Finset.prod_coe_sort I p]
      let b₀ : S₂ := fun j ↦ ⟨0, (hp j.val).pos⟩
      have hb₀ : P₂ b₀ ∈ H := by
        have h1 : P₂ b₀ = 1 := by simp [P₂, b₀]
        rw [h1]
        exact H.one_mem
      have hT₂_pos : 0 < Nat.card T₂ := @Nat.card_pos _ ⟨⟨b₀, hb₀⟩⟩ _
      have hωH_eq : subgroupOmega H = I.card + Ω (Nat.card T₂) := by
        unfold subgroupOmega
        have hprod_pos : (∏ i ∈ I, p i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp i).ne_zero
        rw [hcardH, cardFactors_mul hprod_pos hT₂_pos.ne']
        have hωI : Ω (∏ i ∈ I, p i) = I.card := by
          clear hcardH equivH splitEquiv hprod_split hH_omega_le hhilf hω1 hH_le hprod_pos
            hT₂_pos hb₀ hI_card_lt hI_card_pos hI_nonempty hI_sub hI_card_eq
          induction I using Finset.induction_on with
          | empty => simp
          | @insert x s hxs ihs =>
            rw [Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs]
            have hs_ne : (∏ i ∈ s, p i) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hp i).ne_zero
            rw [cardFactors_mul (hp x).ne_zero hs_ne, cardFactors_apply_prime (hp x), ihs]
            omega
        rw [hωI]
      have hωT₂ : Ω (Nat.card T₂) = 0 := by omega
      have hcardT₂ : Nat.card T₂ = 1 := by
        rw [cardFactors_eq_zero_iff_eq_zero_or_one] at hωT₂
        omega
      have hT₂_sub : Subsingleton T₂ := by
        let _ : Fintype T₂ := Fintype.ofFinite T₂
        exact Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      have hbijH : Function.Bijective (fun a : S₁ ↦ (⟨P₁ a, hP₁_mem a⟩ : H)) := by
        constructor
        · intro a₁ a₂ ha
          have hpair : equivH (a₁, ⟨b₀, hb₀⟩) = equivH (a₂, ⟨b₀, hb₀⟩) := by
            ext
            have ha' : P₁ a₁ = P₁ a₂ := congrArg Subtype.val ha
            simp [equivH, ha']
          exact congrArg Prod.fst (equivH.injective hpair)
        · intro h
          obtain ⟨⟨a, b⟩, hab⟩ := equivH.surjective h
          have hb_eq : b = ⟨b₀, hb₀⟩ := Subsingleton.elim b ⟨b₀, hb₀⟩
          refine ⟨a, ?_⟩
          rw [← hab, hb_eq]
          ext
          simp [equivH, show P₂ b₀ = 1 by simp [P₂, b₀]]
      have hI_nonempty' : Nonempty I := hI_nonempty.to_subtype
      let β' : I → H := fun i ↦ ⟨β i.val, Subgroup.subset_closure ⟨i.val, i.property, rfl⟩⟩
      let p' : I → ℕ := fun i ↦ p i.val
      have hp' : ∀ i : I, (p' i).Prime := fun i ↦ hp i.val
      have hprod_H : (fun a : S₁ ↦ (⟨P₁ a, hP₁_mem a⟩ : H)) =
          fun a : S₁ ↦ ∏ i : I, β' i ^ (a i : ℕ) := by
        funext a; apply Subtype.ext
        change P₁ a = H.subtype (∏ i : I, β' i ^ (a i : ℕ))
        rw [map_prod]; simp [P₁, β']
      rw [hprod_H] at hbijH
      obtain ⟨i_hit, hi_hit⟩ := ih I.card hI_card_lt hI_card_pos (ι := ↥I)
        (Fintype.card_coe I) (β := β') (p := p') hp' hbijH
      exact hno i_hit.val (congrArg Subtype.val hi_hit)

private lemma hajos_ge_two :
    ∀ (W : ℕ) {ι : Type} [Fintype ι] [Nonempty ι] {G : Type*} [CommGroup G]
      {g : ι → G} {k : ι → ℕ},
      (∑ i : ι, (k i - 2)) ≤ W →
      (∀ i, 2 ≤ k i) →
      Function.Bijective (fun c : (i : ι) → Fin (k i) ↦ ∏ i : ι, g i ^ (c i : ℕ)) →
      ∃ i : ι, g i ^ k i = 1 := by
  intro W
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro ι _ _ G _ g k hW hk2 hfac
    classical
    by_cases hprimes : ∀ i : ι, (k i).Prime
    · exact hajos_prime_lengths (Fintype.card ι) Fintype.card_pos rfl hprimes hfac
    · push Not at hprimes
      obtain ⟨i₀, hi₀⟩ := hprimes
      by_contra hno
      push Not at hno
      have hk_ge2 : 2 ≤ k i₀ := hk2 i₀
      let e : ℕ := (k i₀).minFac
      have he_prime : e.Prime := Nat.minFac_prime (by omega)
      have he_dvd : e ∣ k i₀ := Nat.minFac_dvd (k i₀)
      let f : ℕ := k i₀ / e
      have hef_rev : f * e = k i₀ := Nat.div_mul_cancel he_dvd
      have hef : e * f = k i₀ := Nat.mul_div_cancel' he_dvd
      have he2 : 2 ≤ e := he_prime.two_le
      have hf2 : 2 ≤ f := by
        by_contra hf_lt
        have hf_pos : 0 < f := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) he_prime.pos
        have hf1 : f = 1 := by omega
        rw [hf1, mul_one] at hef
        exact hi₀ (hef ▸ he_prime)
      let ι' := Bool ⊕ {i : ι // i ≠ i₀}
      let g' : ι' → G
        | .inl false => g i₀ ^ e
        | .inl true => g i₀
        | .inr j => g j.val
      let k' : ι' → ℕ
        | .inl false => f
        | .inl true => e
        | .inr j => k j.val
      have hk'2 : ∀ x : ι', 2 ≤ k' x := by
        rintro (b | j)
        · cases b <;> assumption
        · exact hk2 j.val
      let pairEquiv : ((i : ι') → Fin (k' i)) ≃ ((i : ι) → Fin (k i)) :=
        { toFun := fun c' i ↦
            if h : i = i₀ then
              h ▸ Fin.cast hef_rev (finProdFinEquiv (c' (.inl false), c' (.inl true)))
            else
              c' (.inr ⟨i, h⟩)
          invFun := fun c x ↦ match x with
            | .inl false => (finProdFinEquiv.symm (Fin.cast hef_rev.symm (c i₀))).1
            | .inl true => (finProdFinEquiv.symm (Fin.cast hef_rev.symm (c i₀))).2
            | .inr j => c j.val
          left_inv := fun c' ↦ by
            ext x
            rcases x with (b | j)
            · cases b <;> dsimp only
              · split_ifs with h
                · simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
                · exact absurd rfl h
              · split_ifs with h
                · simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]
                · exact absurd rfl h
            · simp [j.property]
          right_inv := fun c ↦ by
            ext i
            by_cases hi : i = i₀
            · subst hi; dsimp only; split_ifs with h
              · rw [Fin.val_cast, Equiv.apply_symm_apply, Fin.val_cast]
              · exact absurd rfl h
            · simp [hi] }
      have hprod_eq : ∀ c' : (i : ι') → Fin (k' i),
          (∏ x : ι', g' x ^ (c' x : ℕ)) = ∏ i : ι, g i ^ (pairEquiv c' i : ℕ) := by
        intro c'
        rw [Fintype.prod_sum_type, Fintype.prod_bool]
        have hpow_bool :
            g' (.inl true) ^ (c' (.inl true) : ℕ) * g' (.inl false) ^ (c' (.inl false) : ℕ) =
              g i₀ ^ (pairEquiv c' i₀ : ℕ) := by
          have hfin : (finProdFinEquiv (c' (.inl false), c' (.inl true)) : ℕ) =
              (c' (.inl true) : ℕ) + e * (c' (.inl false) : ℕ) := by
            dsimp only [finProdFinEquiv, k']; simp [mul_comm, add_comm]
          have heq_idx : pairEquiv c' i₀ =
              Fin.cast hef_rev (finProdFinEquiv (c' (.inl false), c' (.inl true))) := by
            change (if h : i₀ = i₀ then h ▸ Fin.cast hef_rev
              (finProdFinEquiv (c' (.inl false), c' (.inl true))) else c' (.inr ⟨i₀, h⟩)) = _
            split_ifs with h
            · rfl
            · exact absurd rfl h
          rw [congrArg Fin.val heq_idx, Fin.val_cast, hfin, pow_add, ← pow_mul]
        have hrest :
            (∏ j : {i : ι // i ≠ i₀}, g' (.inr j) ^ (c' (.inr j) : ℕ)) =
              ∏ j ∈ Finset.univ.erase i₀, g j ^ (pairEquiv c' j : ℕ) := by
          rw [← Finset.prod_coe_sort (Finset.univ.erase i₀)]
          refine (Finset.prod_bij (fun j _ ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩)
            ?_ ?_ ?_ ?_).symm
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ h
            exact Subtype.ext (congrArg (Subtype.val : {i // i ≠ i₀} → ι) h)
          · intro b _; exact ⟨⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩⟩,
              Finset.mem_univ _, rfl⟩
          · intro j _
            have hj : j.val ≠ i₀ := (Finset.mem_erase.mp j.property).1
            simp [g', pairEquiv, hj]
        rw [hpow_bool, hrest, Finset.mul_prod_erase Finset.univ
          (fun i ↦ g i ^ (pairEquiv c' i : ℕ)) (Finset.mem_univ i₀)]
      have hfac' : Function.Bijective (fun c' : (x : ι') → Fin (k' x) ↦
          ∏ x : ι', g' x ^ (c' x : ℕ)) := by
        have hcomp : (fun c' : (x : ι') → Fin (k' x) ↦ ∏ x : ι', g' x ^ (c' x : ℕ)) =
            (fun c : (i : ι) → Fin (k i) ↦ ∏ i : ι, g i ^ (c i : ℕ)) ∘ pairEquiv := by
          funext c'; exact hprod_eq c'
        rw [hcomp]
        exact hfac.comp pairEquiv.bijective
      have hsum_lt : (∑ x : ι', (k' x - 2)) < ∑ i : ι, (k i - 2) := by
        rw [Fintype.sum_sum_type, Fintype.sum_bool]
        have hrest : (∑ j : {i : ι // i ≠ i₀}, (k' (.inr j) - 2)) =
            ∑ j ∈ Finset.univ.erase i₀, (k j - 2) := by
          rw [← Finset.sum_coe_sort (Finset.univ.erase i₀)]
          refine (Finset.sum_bij (fun j _ ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩)
            ?_ ?_ ?_ ?_).symm
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ _ a₂ _ h; exact Subtype.ext (congrArg (Subtype.val : {i // i ≠ i₀} → ι) h)
          · intro b _; exact ⟨⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩⟩,
              Finset.mem_univ _, rfl⟩
          · intro j _; rfl
        rw [hrest]
        have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ k i - 2) (Finset.mem_univ i₀)
        have hmul_arith : e + f < e * f + 2 := by nlinarith
        have hstep : (k' (.inl true) - 2) + (k' (.inl false) - 2) < k i₀ - 2 := by
          dsimp only [k']
          rw [← hef]
          omega
        omega
      have hne' : Nonempty ι' := ⟨.inl false⟩
      obtain ⟨x, hx⟩ := ih (∑ x : ι', (k' x - 2)) (lt_of_lt_of_le hsum_lt hW)
        (ι := ι') le_rfl hk'2 hfac'
      rcases x with (b | j)
      · cases b
        · simp only [g', k', ← pow_mul, hef] at hx
          exact hno i₀ hx
        · simp only [g', k'] at hx
          have he_lt : e < k i₀ := by rw [← hef]; nlinarith
          let c₀ : (i : ι) → Fin (k i) := fun i ↦ ⟨0, by have := hk2 i; omega⟩
          let c₁ : (i : ι) → Fin (k i) := fun i ↦
            if h : i = i₀ then h ▸ ⟨e, he_lt⟩ else ⟨0, by have := hk2 i; omega⟩
          have heq_c : (∏ i : ι, g i ^ (c₀ i : ℕ)) = ∏ i : ι, g i ^ (c₁ i : ℕ) := by
            have hc₀ : (∏ i : ι, g i ^ (c₀ i : ℕ)) = 1 := by simp [c₀]
            have hc₁ : (∏ i : ι, g i ^ (c₁ i : ℕ)) = g i₀ ^ e := by
              rw [Finset.prod_eq_single i₀]
              · simp [c₁]
              · intro j _ hji; simp [c₁, hji]
              · intro hi; exact absurd (Finset.mem_univ i₀) hi
            rw [hc₀, hc₁, hx]
          have hc := congrFun (hfac.1 heq_c) i₀
          simp only [c₀, c₁, dite_eq_left, Fin.ext_iff] at hc
          omega
      · exact hno j.val hx

/-- **Hajós's theorem for cyclic factorizations of finite abelian groups** (Hajós 1942; Szele
1949): if an abelian group `G` admits a direct factorization into `n ≥ 1` cyclic subsets
`C_i = {1, g_i, ..., g_i^{k_i - 1}}`, then at least one factor satisfies `(g_i) ^ (k_i) = 1`. -/
theorem hajos_cyclic_factorization {n : ℕ} (hn : 1 ≤ n) {G : Type*} [CommGroup G]
    {g : Fin n → G} {k : Fin n → ℕ}
    (hfac : Function.Bijective (fun c : (i : Fin n) → Fin (k i) ↦ ∏ i : Fin n, g i ^ (c i : ℕ))) :
    ∃ i : Fin n, g i ^ k i = 1 := by
  have hk_pos : ∀ i : Fin n, 0 < k i := fun i ↦ Fin.pos ((hfac.2 1).choose i)
  by_cases hex2 : ∃ i : Fin n, 2 ≤ k i
  · let ι := {i : Fin n // 2 ≤ k i}
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ 2 ≤ k i)
    obtain ⟨i_wit, hi_wit⟩ := hex2
    have hne : Nonempty ι := ⟨⟨i_wit, hi_wit⟩⟩
    let liftEquiv : ((i : ι) → Fin (k i.val)) ≃ ((i : Fin n) → Fin (k i)) :=
      { toFun := fun c i ↦ if h : 2 ≤ k i then c ⟨i, h⟩ else ⟨0, hk_pos i⟩
        invFun := fun c i ↦ c i.val
        left_inv := fun c ↦ funext fun i ↦ by
          dsimp only
          split_ifs with h
          · rfl
          · exact absurd i.property h
        right_inv := fun c ↦ by
          ext i
          by_cases h : 2 ≤ k i
          · simp [h]
          · have hk1 : k i = 1 := by have := hk_pos i; omega
            have hi0 : (c i : ℕ) = 0 := by have := (c i).isLt; omega
            simp [h, hi0] }
    have hprod_sub : ∀ c : (i : ι) → Fin (k i.val),
        (∏ i : ι, g i.val ^ (c i : ℕ)) = ∏ i : Fin n, g i ^ (liftEquiv c i : ℕ) := by
      intro c
      rw [← Finset.prod_mul_prod_compl S (fun i ↦ g i ^ (liftEquiv c i : ℕ))]
      have h1 : (∏ i ∈ S, g i ^ (liftEquiv c i : ℕ)) = ∏ i : ι, g i.val ^ (c i : ℕ) := by
        rw [← Finset.prod_coe_sort S]
        refine Finset.prod_bij (fun i _ ↦ ⟨i.val, (Finset.mem_filter.mp i.property).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a₁ _ a₂ _ h; exact Subtype.ext (congrArg (Subtype.val : ι → Fin n) h)
        · intro b _; exact ⟨⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩⟩,
            Finset.mem_univ _, rfl⟩
        · intro i _
          have hi : 2 ≤ k i.val := (Finset.mem_filter.mp i.property).2
          simp [liftEquiv, hi]
      have h2 : (∏ i ∈ Sᶜ, g i ^ (liftEquiv c i : ℕ)) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hni : ¬ 2 ≤ k i := by simpa [S] using hi
        simp [liftEquiv, hni]
      rw [h1, h2, mul_one]
    have hfac' : Function.Bijective
        (fun c : (i : ι) → Fin (k i.val) ↦ ∏ i : ι, g i.val ^ (c i : ℕ)) := by
      have hcomp : (fun c : (i : ι) → Fin (k i.val) ↦ ∏ i : ι, g i.val ^ (c i : ℕ)) =
          (fun c : (i : Fin n) → Fin (k i) ↦ ∏ i : Fin n, g i ^ (c i : ℕ)) ∘ liftEquiv := by
        funext c; exact hprod_sub c
      rw [hcomp]
      exact hfac.comp liftEquiv.bijective
    obtain ⟨i, hi⟩ := hajos_ge_two (∑ i : ι, (k i.val - 2)) (g := fun i : ι ↦ g i.val)
      (k := fun i : ι ↦ k i.val) le_rfl (fun i ↦ i.property) hfac'
    exact ⟨i.val, hi⟩
  · push Not at hex2
    have hk1 : ∀ i : Fin n, k i = 1 := fun i ↦ by have := hk_pos i; have := hex2 i; omega
    have hsub : Subsingleton ((i : Fin n) → Fin (k i)) := by
      refine ⟨fun c₁ c₂ ↦ funext fun i ↦ Fin.ext ?_⟩
      have hki := hk1 i
      have h1 := (c₁ i).isLt
      have h2 := (c₂ i).isLt
      omega
    have hGsub : Subsingleton G := hfac.2.subsingleton
    exact ⟨⟨0, hn⟩, Subsingleton.elim _ _⟩

/-- Subgroup form of Hajós's theorem: in any direct factorization of an abelian group `G`
into `n ≥ 1` cyclic subsets `{1, g_i, ..., g_i^{k_i - 1}}`, at least one cyclic subset is a
subgroup of `G`. -/
theorem hajos_cyclic_factorization_exists_subgroup {n : ℕ} (hn : 1 ≤ n) {G : Type*} [CommGroup G]
    {g : Fin n → G} {k : Fin n → ℕ}
    (hfac : Function.Bijective (fun c : (i : Fin n) → Fin (k i) ↦ ∏ i : Fin n, g i ^ (c i : ℕ))) :
    ∃ (i : Fin n) (H : Subgroup G),
      (H : Set G) = {x : G | ∃ r : ℕ, r < k i ∧ x = g i ^ r} := by
  obtain ⟨i, hi⟩ := hajos_cyclic_factorization hn hfac
  have hk_pos : 0 < k i := Fin.pos ((hfac.2 1).choose i)
  refine ⟨i, {
    carrier := {x : G | ∃ r : ℕ, r < k i ∧ x = g i ^ r}
    one_mem' := ⟨0, hk_pos, by simp⟩
    mul_mem' := by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      refine ⟨(a + b) % k i, Nat.mod_lt _ hk_pos, ?_⟩
      rw [← pow_add]
      nth_rw 1 [← Nat.div_add_mod (a + b) (k i)]
      rw [pow_add, pow_mul, hi, one_pow, one_mul]
    inv_mem' := by
      rintro _ ⟨a, ha, rfl⟩
      by_cases ha0 : a = 0
      · subst ha0; exact ⟨0, hk_pos, by simp⟩
      · refine ⟨k i - a, by omega, ?_⟩
        exact inv_eq_of_mul_eq_one_right (by rw [← pow_add, Nat.add_sub_cancel' (by omega), hi])
  }, rfl⟩

end HajosProof

section Witnesses

/-- Non-vacuity witness: `Multiplicative (ZMod 6)` admits a cyclic factorization of lengths
`(2, 3)` generated by `(3, 2)` in `ZMod 6`, where the second factor is a subgroup of order `3`
while the first factor `{0, 3}` is also a subgroup of order `2`. -/
theorem hajos_cyclic_factorization_zmod_six_witness :
    ∃ (g : Fin 2 → Multiplicative (ZMod 6)) (k : Fin 2 → ℕ),
      k 0 = 2 ∧ k 1 = 3 ∧
      Function.Bijective
        (fun c : (i : Fin 2) → Fin (k i) ↦ ∏ i : Fin 2, g i ^ (c i : ℕ)) ∧
      ∃ i : Fin 2, g i ^ k i = 1 := by
  let g : Fin 2 → Multiplicative (ZMod 6) :=
    ![Multiplicative.ofAdd (3 : ZMod 6), Multiplicative.ofAdd (2 : ZMod 6)]
  let k : Fin 2 → ℕ := ![2, 3]
  have heval : ∀ c : (i : Fin 2) → Fin (k i), (∏ i : Fin 2, g i ^ (c i : ℕ)) =
      Multiplicative.ofAdd (((c 0 : ℕ) : ZMod 6) * 3 + ((c 1 : ℕ) : ZMod 6) * 2) := by
    intro c
    rw [Fin.prod_univ_two]
    change Multiplicative.ofAdd (3 : ZMod 6) ^ (c 0 : ℕ) *
        Multiplicative.ofAdd (2 : ZMod 6) ^ (c 1 : ℕ) = _
    simp only [← ofAdd_nsmul, ← ofAdd_add, nsmul_eq_mul]
  have hinj_aux : ∀ (a₁ a₂ : Fin 2) (b₁ b₂ : Fin 3),
      ((a₁ : ℕ) : ZMod 6) * 3 + ((b₁ : ℕ) : ZMod 6) * 2 =
        ((a₂ : ℕ) : ZMod 6) * 3 + ((b₂ : ℕ) : ZMod 6) * 2 → a₁ = a₂ ∧ b₁ = b₂ := by decide
  have hsurj_aux : ∀ z : ZMod 6, ∃ (a : Fin 2) (b : Fin 3),
      ((a : ℕ) : ZMod 6) * 3 + ((b : ℕ) : ZMod 6) * 2 = z := by decide
  have hbij : Function.Bijective
      (fun c : (i : Fin 2) → Fin (k i) ↦ ∏ i : Fin 2, g i ^ (c i : ℕ)) := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun x ↦ ?_⟩
    · dsimp only at h
      rw [heval c₁, heval c₂] at h
      have hpair := hinj_aux (c₁ 0) (c₂ 0) (c₁ 1) (c₂ 1) (Multiplicative.ofAdd.injective h)
      ext i; fin_cases i
      · exact congrArg Fin.val hpair.1
      · exact congrArg Fin.val hpair.2
    · obtain ⟨a, b, hab⟩ := hsurj_aux (Multiplicative.toAdd x)
      let c : (i : Fin 2) → Fin (k i) := fun i ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b
      refine ⟨c, ?_⟩
      dsimp only
      rw [heval c, show (c 0 : ℕ) = a from rfl, show (c 1 : ℕ) = b from rfl, hab]; rfl
  exact ⟨g, k, rfl, rfl, hbij, hajos_cyclic_factorization (by decide) hbij⟩

/-- Sharpness witness for `1 ≤ n`: for `n = 0`, the trivial group `Multiplicative (ZMod 1)`
admits the empty direct cyclic factorization, while no index `i : Fin 0` exists. -/
theorem hajos_counterexample_dim_zero :
    ∃ (g : Fin 0 → Multiplicative (ZMod 1)) (k : Fin 0 → ℕ),
      Function.Bijective
        (fun c : (i : Fin 0) → Fin (k i) ↦ ∏ i : Fin 0, g i ^ (c i : ℕ)) ∧
      ¬ ∃ i : Fin 0, g i ^ k i = 1 :=
  ⟨Fin.elim0, Fin.elim0, ⟨fun _ _ _ ↦ funext fun i ↦ i.elim0,
    fun _ ↦ ⟨fun i ↦ i.elim0, Subsingleton.elim _ _⟩⟩, fun ⟨i, _⟩ ↦ i.elim0⟩

end Witnesses

end PaperLib
