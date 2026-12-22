/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.ExceptionalExponents
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Basic
public import TauCeti.LinearAlgebra.RootSystem.Isomorphism.Pairing
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

/-!
# Root-Height Partitions, Exponent Conjugacy, and Macdonald's Product Formula

Proves the classical Dynkin-type (`A`, `B`, `C`, `D`) root-height layer identities, combines them
with the exceptional types from `PaperLib.LinearAlgebra.RootSystem.ExceptionalExponents`,
transfers to arbitrary finite crystallographic root systems via base change and isomorphism, proves
`RootPairing.Base.rootHeightPartition_conjugate`, and deduces telescoping and Macdonald product
identities.

## References

* Gennadiy Ilyuta, *The generalized Gassert-Shor formula as combinatorial Stokes theorem*,
  arXiv:2012.11505 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace TauCeti.DynkinType

private lemma card_filter_exponent_congr {t : DynkinType} {r : ℕ} (hr : t.rank = r)
    (f : Fin r → ℕ) (hf : ∀ i : Fin r, t.exponent (Fin.cast hr.symm i) = f i) (j : ℕ) :
    (Finset.univ.filter (fun i : Fin t.rank ↦ j ≤ t.exponent i)).card =
      (Finset.univ.filter (fun i : Fin r ↦ j ≤ f i)).card := by
  subst hr; simp only [Fin.cast_refl, id_eq] at hf
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf i]

private lemma sum_fin_congr {a b : ℕ} (hab : a = b) (f : Fin a → ℤ) (g : Fin b → ℤ)
    (hfg : ∀ i : Fin b, f (Fin.cast hab.symm i) = g i) :
    ∑ i : Fin a, f i = ∑ i : Fin b, g i := by
  rw [← Equiv.sum_comp (finCongr hab).symm f]; exact Finset.sum_congr rfl fun i _ ↦ hfg i

private lemma card_filter_fin_ge_Ico (n a b : ℕ) (p : Fin n → Prop) [DecidablePred p]
    (hp : ∀ i : Fin n, p i ↔ a ≤ i.val ∧ i.val < b) (hbn : b ≤ n) :
    (Finset.univ.filter p).card = (Finset.Ico a b).card :=
  Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_Ico.mpr ((hp i).mp (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hbn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp _).mpr (Finset.mem_Ico.mp hx)⟩, rfl⟩

private lemma card_filter_two_mul_add_one (n j : ℕ) :
    (Finset.univ.filter (fun i : Fin n ↦ j ≤ 2 * i.val + 1)).card = n - j / 2 := by
  rw [card_filter_fin_ge_Ico n (j / 2) n _ (fun i ↦ by have := i.isLt; omega) le_rfl, Nat.card_Ico]

private lemma card_pair_sub_eq (m j : ℕ) (hj : 1 ≤ j) :
    (Finset.univ.filter (fun p : {p : Fin m × Fin m // p.1 < p.2} ↦
      p.val.2.val - p.val.1.val = j)).card = if j < m then m - j else 0 := by
  split_ifs with hjm
  · rw [← Finset.card_fin (m - j)]
    refine Finset.card_bij (fun p hp ↦ (⟨p.val.1.val, by
        have := (Finset.mem_filter.mp hp).2
        have : p.val.1.val < p.val.2.val := p.property; have := p.val.2.isLt; omega⟩ : Fin (m - j)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have := (Finset.mem_filter.mp hp₁).2; have := (Finset.mem_filter.mp hp₂).2
        have : p₁.val.1.val < p₁.val.2.val := p₁.property; have : p₂.val.1.val < p₂.val.2.val :=
            p₂.property
        have hval : p₁.val.1.val = p₂.val.1.val := congrArg (Fin.val (n := m - j)) heq
        exact Subtype.ext (Prod.ext (Fin.ext hval) (Fin.ext (by omega))))
      (fun a _ ↦ ⟨⟨(⟨a.val, by have := a.isLt; omega⟩, ⟨a.val + j, by have := a.isLt; omega⟩),
        by simp [Fin.lt_def]; omega⟩, by simp, rfl⟩)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ _; have := p.val.2.isLt; have : p.val.1.val < p.val.2.val := p.property; omega

private lemma card_pair_add_eq {n c : ℕ} (hc : c = 0 ∨ c = 2) (hn : 1 ≤ n) (j : ℕ) :
    (Finset.univ.filter (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
      2 * n - c - p.val.1.val - p.val.2.val = j)).card =
      (Finset.Ico (max (1 - c / 2) (j + c / 2 - n)) ((j + 1) / 2)).card :=
  Finset.card_bij (fun (p : {p : Fin n × Fin n // p.1 < p.2}) _ ↦ n - c / 2 - p.val.2.val)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have : p.val.1.val < p.val.2.val := p.property; have := p.val.2.isLt
      rcases hc with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have := p₁.val.2.isLt; have := p₂.val.2.isLt
      have : p₁.val.1.val < p₁.val.2.val := p₁.property; have : p₂.val.1.val < p₂.val.2.val :=
          p₂.property
      rcases hc with rfl | rfl <;>
        exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
    fun y hy ↦ by
      have hy' := Finset.mem_Ico.mp hy
      have hy1 : 1 - c / 2 ≤ y := (le_max_left _ _).trans hy'.1
      have hy2 : j + c / 2 - n ≤ y := (le_max_right _ _).trans hy'.1; have hy3 := hy'.2
      rcases hc with rfl | rfl
      · exact ⟨⟨(⟨n - (j - y), by omega⟩, ⟨n - y, by omega⟩), by simp [Fin.lt_def]; omega⟩,
          by simp; omega, by dsimp; omega⟩
      · exact ⟨⟨(⟨n - 1 - (j - y), by omega⟩, ⟨n - 1 - y, by omega⟩),
          by simp [Fin.lt_def]; omega⟩, by simp; omega, by dsimp; omega⟩

/-! ## Height Distribution on Simply Connected Root Data (Classical Types) -/

section SharedHelpers

private lemma card_lt_pairs_mul_two (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} + n = n * n := by
  let e : (Fin n × Fin n) ≃
      {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2} ⊕ Fin n :=
    { toFun := fun p ↦ if h1 : p.1 < p.2 then .inl ⟨p, h1⟩
        else if h2 : p.2 < p.1 then .inr (.inl ⟨(p.2, p.1), h2⟩) else .inr (.inr p.1)
      invFun := fun
        | .inl p => p.val
        | .inr (.inl p) => (p.val.2, p.val.1)
        | .inr (.inr a) => (a, a)
      left_inv := fun p ↦ by
        dsimp; split_ifs with h1 h2
        · rfl
        · rfl
        · exact Prod.ext rfl (le_antisymm (Fin.not_lt.mp h2) (Fin.not_lt.mp h1))
      right_inv := fun x ↦ by
        rcases x with ⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩ | a <;> dsimp
        · simp [h]
        · simp [h, h.not_gt]
        · simp }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc; omega

private lemma pair_add_inj {n : ℕ} {k : ℤ} (hk : k ≠ 0) {p q : {p : Fin n × Fin n // p.1 < p.2}}
    (h : ∀ c : Fin n, (if p.val.1 = c then k else 0) + (if p.val.2 = c then k else 0) =
      (if q.val.1 = c then k else 0) + (if q.val.2 = c then k else 0)) : p = q := by
  have h1 := h p.val.1; have h2 := h p.val.2
  simp only [ite_true, ite_eq_right p.property.ne', ite_eq_right p.property.ne] at h1 h2
  have hq1 : q.val.1 = p.val.1 ∨ q.val.2 = p.val.1 := by
    by_contra hc; push Not at hc; simp only [hc.1, hc.2, ↓reduceIte, add_zero] at h1; exact hk h1
  have hq2 : q.val.1 = p.val.2 ∨ q.val.2 = p.val.2 := by
    by_contra hc; push Not at hc; simp only [hc.1, hc.2, ↓reduceIte, zero_add] at h2; exact hk h2
  rcases hq1 with h1' | h1' <;> rcases hq2 with h2' | h2'
  · exact absurd (h1'.symm.trans h2') p.property.ne
  · exact Subtype.ext (Prod.ext h1'.symm h2'.symm)
  · have : p.val.1 < p.val.2 := p.property; have : q.val.1 < q.val.2 :=
      q.property; rw [← h1', ← h2'] at *; omega
  · exact absurd (h1'.symm.trans h2') p.property.ne

private lemma pair_sub_inj {n : ℕ} {k : ℤ} (hk : k ≠ 0) {p q : {p : Fin n × Fin n // p.1 < p.2}}
    (h : ∀ c : Fin n, (if p.val.1 = c then k else 0) - (if p.val.2 = c then k else 0) =
      (if q.val.1 = c then k else 0) - (if q.val.2 = c then k else 0)) : p = q := by
  have h1 := h p.val.1; have h2 := h p.val.2
  simp only [ite_true, ite_eq_right p.property.ne', ite_eq_right p.property.ne] at h1 h2
  exact Subtype.ext (Prod.ext (Eq.symm (by by_contra hc; split_ifs at h1 <;> omega))
    (Eq.symm (by by_contra hc; split_ifs at h2 <;> omega)))

end SharedHelpers

section TypeA

private lemma height_typeAIndexEquiv {n : ℕ} (ht : (A n).Valid) {a b : Fin (n + 1)} (hab : a ≠ b) :
    ((A n).simplyConnectedBase ht).height (typeAIndexEquiv n ⟨(a, b), hab⟩) =
        (b.val : ℤ) - a.val := by
  let r : Fin (A n).numRoots := typeAIndexEquiv n ⟨(a, b), hab⟩
  have hsum := sum_fin_congr (rank_A n) (((A n).simplyConnectedRootDatum ht).coroot r)
    ((typeASimplyConnectedRootDatum n).coroot r) fun i ↦ congrFun (congrArg
      (fun P : RootDatum (Fin (n * (n + 1))) (Fin n → ℤ) (Fin n → ℤ) ↦ P.coroot r)
      (simplyConnectedRootDatum_A n ht)) i
  rw [height_simplyLaced (A n) ht (isSimplyLaced_A n) r, hsum]
  simp_rw [r, coroot_typeAIndexEquiv, Finset.sum_sub_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : ∀ x : Fin (n + 1), (Finset.univ.filter (fun i : Fin n ↦ x ≤ i.castSucc)).card =
      n - x.val := fun x ↦ by
    rw [card_filter_fin_ge_Ico n x.val n _ (fun i ↦ by simp [Fin.le_def]) le_rfl, Nat.card_Ico]
  rw [hc a, hc b]; have := a.isLt; have := b.isLt; omega

private theorem simplyConnected_card_posRootsFinset_height_eq_A (n : ℕ) (ht : (A n).Valid)
    (j : ℕ) (hj : 1 ≤ j) :
    ((posRootsFinset ((A n).simplyConnectedRootDatum ht) ((A n).simplyConnectedBase ht)).filter
      (fun r ↦ ((A n).simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin (A n).rank ↦ j ≤ (A n).exponent i)).card := by
  let toFun : {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} → Fin (A n).numRoots :=
    fun p ↦ typeAIndexEquiv n ⟨p.val, p.property.ne⟩
  have hcard : Fintype.card {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} =
      (posRootsFinset ((A n).simplyConnectedRootDatum ht)
        ((A n).simplyConnectedBase ht)).card := by
    have hmul := card_lt_pairs_mul_two (n + 1)
    have hdiv : 2 ∣ n * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    have hmul2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' hdiv
    have hlin : (n + 1) * (n + 1) = n * (n + 1) + (n + 1) := by ring
    rw [hlin] at hmul; rw [card_posRootsFinset_simplyConnected (A n) ht, numRoots_A]; omega
  rw [RootPairing.Base.card_filter_height_eq_of_bij toFun
      (fun _ _ h ↦ Subtype.ext (congrArg
        (fun z : TypeAIndex n ↦ z.val) ((typeAIndexEquiv n).injective h)))
    (fun p ↦ p.val.2.val - p.val.1.val)
    (fun p ↦ by rw [height_typeAIndexEquiv ht p.property.ne]; have : p.val.1.val < p.val.2.val :=
        p.property; omega)
    (fun p ↦ Nat.sub_pos_of_lt p.property) hcard j, card_pair_sub_eq (n + 1) j hj,
    card_filter_exponent_congr (rank_A n) (fun i : Fin n ↦ i.val + 1) (fun _ ↦ rfl)]
  split_ifs with hjn
  · rw [card_filter_fin_ge_Ico n (j - 1) n _ (fun i ↦ by have := i.isLt; omega) le_rfl,
      Nat.card_Ico]; omega
  · symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; have := i.isLt; omega

end TypeA

/-! ### Type B -/

section TypeB

private noncomputable def wdB {n : ℕ} (ht : (B n).Valid) : (Fin n → ℤ) →+ ℚ :=
  (B n).weightDegree ht

private lemma wdB_root {n : ℕ} (ht : (B n).Valid) (r : Fin (B n).numRoots) :
    wdB ht ((typeBSimplyConnectedRootDatum n).root r) =
      (((B n).simplyConnectedBase ht).height r : ℚ) := by
  have h1 := (B n).weightDegree_root ht r
  have hroot : ((B n).simplyConnectedRootDatum ht).root r =
      (typeBSimplyConnectedRootDatum n).root r :=
    congrArg (fun P : RootDatum (Fin (2 * n ^ 2)) (Fin n → ℤ) (Fin n → ℤ) ↦ P.root r)
      (simplyConnectedRootDatum_B n ht)
  rw [hroot, height_rationalBase] at h1; exact h1

private lemma wdB_weight_lt {n : ℕ} (ht : (B n).Valid) {a : ℕ} (ha : a < n) :
    wdB ht (TypeB.weight n a) = (n : ℚ) - (a : ℚ) := by
  have hrow : ∀ i : Fin n, wdB ht (fun j : Fin n ↦ CartanMatrix.B n i j) = 1 := fun i ↦
    (funext fun j ↦ congrFun (congrFun (cartanMatrix_B n) i) j) ▸
      (B n).weightDegree_cartanMatrix_row ht i
  have hrec : ∀ k ≤ n, wdB ht (TypeB.weight n (n - k)) = (k : ℚ) := fun k hk ↦ by
    induction k with
    | zero => rw [Nat.sub_zero, TypeB.weight_eq_zero_of_le le_rfl, map_zero, Nat.cast_zero]
    | succ k ih =>
      have hlt : n - (k + 1) < n := by omega
      have hsum : TypeB.weight n (n - (k + 1)) =
          (fun m : Fin n ↦ CartanMatrix.B n ⟨n - (k + 1), hlt⟩ m) + TypeB.weight n (n - k) := by
        ext m; have := m.isLt
        simp only [Pi.add_apply, CartanMatrix.B, Matrix.of_apply, TypeB.weight_apply, Fin.ext_iff]
        split_ifs <;> omega
      rw [hsum, map_add, hrow ⟨n - (k + 1), hlt⟩, ih (Nat.le_of_succ_le hk)]; push_cast; ring
  have h := hrec (n - a) (Nat.sub_le n a)
  rw [Nat.sub_sub_self ha.le, Nat.cast_sub ha.le] at h; exact h

private abbrev BPosIndex (n : ℕ) : Type :=
  Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2}

private def bPosVec {n : ℕ} : BPosIndex n → (Fin n → ℤ)
  | .inl a => TypeB.weight n a.val
  | .inr (.inl p) => TypeB.weight n p.val.1.val - TypeB.weight n p.val.2.val
  | .inr (.inr p) => TypeB.weight n p.val.1.val + TypeB.weight n p.val.2.val

private def bPosDeg (n : ℕ) : BPosIndex n → ℕ
  | .inl a => n - a.val | .inr (.inl p) => p.val.2.val - p.val.1.val
  | .inr (.inr p) => 2 * n - p.val.1.val - p.val.2.val

private lemma bPosVec_dot {n : ℕ} (x : BPosIndex n) (c : Fin n) :
    bPosVec x ⬝ᵥ TypeB.coweight n c.val = match x with
      | .inl a => if a = c then 2 else 0
      | .inr (.inl p) => (if p.val.1 = c then 2 else 0) - (if p.val.2 = c then 2 else 0)
      | .inr (.inr p) => (if p.val.1 = c then 2 else 0) + (if p.val.2 = c then 2 else 0) := by
  rcases x with a | p | p <;>
    simp [bPosVec, sub_dotProduct, add_dotProduct, TypeB.weight_dotProduct_coweight, Fin.ext_iff]

private lemma bPosVec_injective {n : ℕ} : Function.Injective (bPosVec (n := n)) := by
  intro x y hxy
  have hall : ∀ c : Fin n,
      bPosVec x ⬝ᵥ TypeB.coweight n c.val = bPosVec y ⬝ᵥ TypeB.coweight n c.val :=
          fun c ↦ by rw [hxy]
  have hsum := congrArg (Finset.univ.sum ·) (funext hall)
  rcases x with a | p | p <;> rcases y with b | q | q <;> first
    | (have ha := hall a; simp only [bPosVec_dot, ite_true] at ha
       split_ifs at ha with h <;> [exact congrArg Sum.inl h.symm; omega])
    | exact congrArg (Sum.inr ∘ Sum.inl)
        (pair_sub_inj (by decide : (2 : ℤ) ≠ 0) fun c ↦ by simpa [bPosVec_dot] using hall c)
    | exact congrArg (Sum.inr ∘ Sum.inr)
        (pair_add_inj (by decide : (2 : ℤ) ≠ 0) fun c ↦ by simpa [bPosVec_dot] using hall c)
    | simp [bPosVec_dot, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum

private lemma bPosVec_mem_range {n : ℕ} (x : BPosIndex n) :
    bPosVec x ∈ Set.range (typeBSimplyConnectedRootDatum n).root := by
  rw [mem_range_root_typeBSimplyConnectedRootDatum_iff]
  rcases x with a | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
  · refine ⟨⟨a.val, by omega⟩, ⟨a.val, by omega⟩, (TypeB.isPair_iff _ _).mpr (Or.inl rfl), ?_⟩
    rw [TypeB.rootOfPair_self, TypeB.signedWeight_def]
    simp [TypeB.sgn_def, TypeB.axis_def, a.isLt, bPosVec]
  · have hne : (⟨a.val, by omega⟩ : Fin (2 * n)) ≠ ⟨n + b.val, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    refine ⟨⟨a.val, by omega⟩, ⟨n + b.val, by omega⟩, (TypeB.isPair_iff _ _).mpr (Or.inr ?_), ?_⟩
    · simp [TypeB.axis_def, a.isLt, show ¬n + b.val < n by omega, Fin.val_ne_of_ne hab.ne]
    · rw [TypeB.rootOfPair_of_ne hne, TypeB.signedWeight_def, TypeB.signedWeight_def]
      simp [TypeB.sgn_def, TypeB.axis_def, a.isLt, show ¬n + b.val < n by omega,
        bPosVec, sub_eq_add_neg]
  · have hne : (⟨a.val, by omega⟩ : Fin (2 * n)) ≠ ⟨b.val, by omega⟩ := by
      simp [Fin.ext_iff, Fin.val_ne_of_ne hab.ne]
    refine ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, (TypeB.isPair_iff _ _).mpr (Or.inr ?_), ?_⟩
    · simp [TypeB.axis_def, a.isLt, b.isLt, Fin.val_ne_of_ne hab.ne]
    · rw [TypeB.rootOfPair_of_ne hne, TypeB.signedWeight_def, TypeB.signedWeight_def]
      simp [TypeB.sgn_def, TypeB.axis_def, a.isLt, b.isLt, bPosVec]

private lemma wdB_bPosVec {n : ℕ} (ht : (B n).Valid) (x : BPosIndex n) :
    wdB ht (bPosVec x) = (bPosDeg n x : ℚ) := by
  rcases x with a | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
  · simp only [bPosVec, bPosDeg, wdB_weight_lt ht a.isLt, Nat.cast_sub a.isLt.le]
  · simp only [bPosVec, bPosDeg, map_sub, wdB_weight_lt ht a.isLt, wdB_weight_lt ht b.isLt,
      Nat.cast_sub (hab : a.val < b.val).le]; ring
  · have ha := a.isLt; have hb := b.isLt
    simp only [bPosVec, bPosDeg, map_add, wdB_weight_lt ht ha, wdB_weight_lt ht hb,
      show 2 * n - a.val - b.val = 2 * n - (a.val + b.val) by omega,
      Nat.cast_sub (show a.val + b.val ≤ 2 * n by omega)]; push_cast; ring

private theorem simplyConnected_card_posRootsFinset_height_eq_B (n : ℕ) (ht : (B n).Valid)
    (j : ℕ) (hj : 1 ≤ j) :
    ((posRootsFinset ((B n).simplyConnectedRootDatum ht) ((B n).simplyConnectedBase ht)).filter
      (fun r ↦ ((B n).simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin (B n).rank ↦ j ≤ (B n).exponent i)).card := by
  classical
  have hn : 2 ≤ n := valid_B.mp ht
  let idx : BPosIndex n → Fin (B n).numRoots := fun x ↦ Classical.choose (bPosVec_mem_range x)
  have hspec : ∀ x, (typeBSimplyConnectedRootDatum n).root (idx x) = bPosVec x :=
    fun x ↦ Classical.choose_spec (bPosVec_mem_range x)
  have hht : ∀ x, ((B n).simplyConnectedBase ht).height (idx x) = (bPosDeg n x : ℤ) := fun x ↦
    Int.cast_injective (α := ℚ) (by rw [← wdB_root ht (idx x), hspec x, wdB_bPosVec ht x]; simp)
  have hpos : ∀ x : BPosIndex n, 0 < bPosDeg n x := fun x ↦ by
    rcases x with a | ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
    · exact Nat.sub_pos_of_lt a.isLt
    · exact Nat.sub_pos_of_lt hab
    · have := a.isLt; have := b.isLt; dsimp [bPosDeg]; omega
  have hcard : Fintype.card (BPosIndex n) =
      (posRootsFinset ((B n).simplyConnectedRootDatum ht) ((B n).simplyConnectedBase ht)).card := by
    have hmul := card_lt_pairs_mul_two n
    rw [card_posRootsFinset_simplyConnected (B n) ht, numRoots_B, sq,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp only [BPosIndex, Fintype.card_sum, Fintype.card_fin]; omega
  rw [RootPairing.Base.card_filter_height_eq_of_bij idx
    (fun x y h ↦ bPosVec_injective (by rw [← hspec x, ← hspec y, h])) (bPosDeg n) hht hpos hcard j]
  have hsum : (Finset.univ.filter (fun x : BPosIndex n ↦ bPosDeg n x = j)).card =
      (Finset.univ.filter (fun a : Fin n ↦ n - a.val = j)).card +
      ((Finset.univ.filter (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
        p.val.2.val - p.val.1.val = j)).card +
       (Finset.univ.filter (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
        2 * n - 0 - p.val.1.val - p.val.2.val = j)).card) := by
    simp only [Finset.card_filter, Fintype.sum_sum_type, Nat.sub_zero]; rfl
  have hS1 : (Finset.univ.filter (fun a : Fin n ↦ n - a.val = j)).card =
      if j ≤ n then 1 else 0 := by
    split_ifs with hjn
    · exact Finset.card_eq_one.mpr ⟨⟨n - j, by omega⟩, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨by simp; omega, fun a ha ↦ Fin.ext (by
          have := a.isLt; have := (Finset.mem_filter.mp ha).2; dsimp; omega)⟩⟩
    · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ ↦ by
        have := a.isLt; omega)
  rw [hsum, hS1, card_pair_sub_eq n j hj, card_pair_add_eq (Or.inl rfl) (by omega) j,
    Nat.card_Ico, card_filter_exponent_congr (rank_B n) (fun i : Fin n ↦ 2 * i.val + 1)
    (fun _ ↦ rfl), card_filter_two_mul_add_one]
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · by_cases h1 : k + k ≤ n <;> by_cases h2 : k + k < n <;> simp [h1, h2] <;> omega
  · by_cases h1 : 2 * k + 1 ≤ n <;> by_cases h2 : 2 * k + 1 < n <;> simp [h1, h2] <;> omega

end TypeB

/-! ### Type C -/

section TypeC

private noncomputable def wdC {n : ℕ} (ht : (C n).Valid) : (Fin n → ℤ) →+ ℚ :=
  (C n).weightDegree ht

private lemma wdC_root {n : ℕ} (ht : (C n).Valid) (r : Fin (C n).numRoots) :
    wdC ht ((typeCSimplyConnectedRootDatum n).root r) =
      (((C n).simplyConnectedBase ht).height r : ℚ) := by
  have h1 := (C n).weightDegree_root ht r
  have hroot : ((C n).simplyConnectedRootDatum ht).root r =
      (typeCSimplyConnectedRootDatum n).root r :=
    congrArg (fun P : RootDatum (Fin (2 * n ^ 2)) (Fin n → ℤ) (Fin n → ℤ) ↦ P.root r)
      (simplyConnectedRootDatum_C n ht)
  rw [hroot, height_rationalBase] at h1; exact h1

private lemma wdC_weight_lt {n : ℕ} (ht : (C n).Valid) {a : ℕ} (ha : a < n) :
    wdC ht (TypeC.weight n a) = (n : ℚ) - (a : ℚ) - 1 / 2 := by
  have hn : 3 ≤ n := valid_C.mp ht
  have hrow : ∀ i : Fin n, wdC ht (fun j : Fin n ↦ CartanMatrix.C n i j) = 1 := fun i ↦
    (funext fun j ↦ congrFun (congrFun (cartanMatrix_C n) i) j) ▸
      (C n).weightDegree_cartanMatrix_row ht i
  have hrec : ∀ k < n, wdC ht (TypeC.weight n (n - 1 - k)) = (k : ℚ) + 1 / 2 := fun k hk ↦ by
    induction k with
    | zero =>
      rw [Nat.sub_zero]; have hlt0 : n - 1 < n := by omega
      have h2 : (2 : ℤ) • TypeC.weight n (n - 1) =
          fun j : Fin n ↦ CartanMatrix.C n ⟨n - 1, hlt0⟩ j := by
        ext m; have := m.isLt
        simp only [Pi.smul_apply, smul_eq_mul, TypeC.weight_apply, CartanMatrix.C,
          Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega
      have hwd := congrArg (wdC ht) h2
      rw [map_zsmul, hrow ⟨n - 1, hlt0⟩, zsmul_eq_mul] at hwd; push_cast at hwd; linarith
    | succ k ih =>
      have hlt1 : n - 1 - (k + 1) < n := by omega
      have hsum : TypeC.weight n (n - 1 - (k + 1)) =
          (fun j : Fin n ↦ CartanMatrix.C n ⟨n - 1 - (k + 1), hlt1⟩ j) +
            TypeC.weight n (n - 1 - k) := by
        ext m; have := m.isLt
        simp only [Pi.add_apply, CartanMatrix.C, Matrix.of_apply, TypeC.weight_apply, Fin.ext_iff]
        split_ifs <;> omega
      rw [hsum, map_add, hrow ⟨n - 1 - (k + 1), hlt1⟩, ih (Nat.lt_of_succ_lt hk)]; push_cast; ring
  have h := hrec (n - 1 - a) (by omega)
  rw [show n - 1 - (n - 1 - a) = a by omega, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega)] at h; push_cast at h; linarith

private lemma wdC_signedWeight {n : ℕ} (ht : (C n).Valid) (x : TypeC.Signed n) :
    wdC ht (TypeC.signedWeight x) =
      (if x.2 then (-1 : ℚ) else 1) * ((n : ℚ) - (x.1.val : ℚ) - 1 / 2) := by
  obtain ⟨a, s⟩ := x; cases s
  · simpa [TypeC.signedWeight_false] using wdC_weight_lt ht a.isLt
  · simp only [TypeC.signedWeight_true, map_neg, wdC_weight_lt ht a.isLt, ↓reduceIte]; ring

private lemma wdC_typeCIndex {n : ℕ} (ht : (C n).Valid) (p : TypeCIndex n) :
    wdC ht ((typeCSimplyConnectedRootDatum n).root (typeCIndexEquiv n p)) =
      (if p.2.2 then (-1 : ℚ) else 1) * if p.1 < p.2.1 then ((p.2.1.val - p.1.val : ℕ) : ℚ)
        else ((2 * n - 1 - p.1.val - p.2.1.val : ℕ) : ℚ) := by
  obtain ⟨a, b, s⟩ := p; have ha := a.isLt; have hb := b.isLt
  by_cases hab : a < b
  · rw [root_typeCIndexEquiv_of_lt hab s, map_sub, wdC_signedWeight ht, wdC_signedWeight ht,
      ite_eq_left_iff.mpr fun h ↦ absurd hab h]
    cases s <;> simp [Nat.cast_sub (hab : a.val < b.val).le]
  · rw [root_typeCIndexEquiv_of_not_lt hab s, map_add, wdC_signedWeight ht, wdC_signedWeight ht,
      ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    rw [show 2 * n - 1 - a.val - b.val = 2 * n - 1 - (a.val + b.val) by omega,
      Nat.cast_sub (by omega : a.val + b.val ≤ 2 * n - 1), Nat.cast_add,
      Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    (cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]) <;> ring

private theorem simplyConnected_card_posRootsFinset_height_eq_C (n : ℕ) (ht : (C n).Valid)
    (j : ℕ) (hj : 1 ≤ j) :
    ((posRootsFinset ((C n).simplyConnectedRootDatum ht) ((C n).simplyConnectedBase ht)).filter
      (fun r ↦ ((C n).simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin (C n).rank ↦ j ≤ (C n).exponent i)).card := by
  classical
  have hn : 3 ≤ n := valid_C.mp ht
  let degC : Fin n × Fin n → ℕ :=
    fun p ↦ if p.1 < p.2 then p.2.val - p.1.val else 2 * n - 1 - p.1.val - p.2.val
  let toFun : Fin n × Fin n → Fin (C n).numRoots := fun p ↦ typeCIndexEquiv n (p.1, p.2, false)
  have hinj : Function.Injective toFun := fun p q h ↦ by
    have h' := (typeCIndexEquiv n).injective h
    exact Prod.ext (congrArg (fun z : TypeCIndex n ↦ z.1) h')
      (congrArg (fun z : TypeCIndex n ↦ z.2.1) h')
  have hht : ∀ p : Fin n × Fin n,
      ((C n).simplyConnectedBase ht).height (toFun p) = (degC p : ℤ) := fun p ↦ by
    have h1 := (wdC_root ht (toFun p)).symm.trans (wdC_typeCIndex ht (p.1, p.2, false))
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h1
    exact Int.cast_injective (α := ℚ) (h1.trans (by dsimp [degC]; split_ifs <;> simp))
  have hpos : ∀ p : Fin n × Fin n, 0 < degC p := fun p ↦ by
    have := p.1.isLt; have := p.2.isLt; dsimp [degC]
    split_ifs with h <;> have h' : p.1.val < p.2.val ↔ p.1 < p.2 := Iff.rfl <;> omega
  have hcard : Fintype.card (Fin n × Fin n) =
      (posRootsFinset ((C n).simplyConnectedRootDatum ht) ((C n).simplyConnectedBase ht)).card := by
    rw [card_posRootsFinset_simplyConnected (C n) ht, numRoots_C, Fintype.card_prod,
      Fintype.card_fin, sq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [RootPairing.Base.card_filter_height_eq_of_bij toFun hinj degC hht hpos hcard j]
  let S := Finset.univ.filter (fun p : Fin n × Fin n ↦ degC p = j)
  have hsplit : S.card =
      (S.filter (fun p ↦ p.1 < p.2)).card + (S.filter (fun p ↦ ¬ p.1 < p.2)).card :=
    (Finset.card_filter_add_card_filter_not (p := fun p : Fin n × Fin n ↦ p.1 < p.2)).symm
  have hS1 : (S.filter (fun p ↦ p.1 < p.2)).card = if j < n then n - j else 0 := by
    rw [← card_pair_sub_eq n j hj]
    exact Finset.card_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hp' := Finset.mem_filter.mp hp; have hdeg := (Finset.mem_filter.mp hp'.1).2
        simpa [degC, hp'.2] using hdeg⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun p hp ↦ ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [degC, p.property] using (Finset.mem_filter.mp hp).2⟩, p.property⟩, rfl⟩)
  have hnot : ∀ p : Fin n × Fin n, p ∈ S.filter (fun p ↦ ¬ p.1 < p.2) →
      p.2.val ≤ p.1.val ∧ 2 * n - 1 - p.1.val - p.2.val = j := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, degC] at hp
    exact ⟨Fin.not_lt.mp hp.2, by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp.2] at hp; exact hp.1⟩
  have hS2 : (S.filter (fun p ↦ ¬ p.1 < p.2)).card =
      (Finset.Ico (max 1 (j + 1 - n)) ((j + 3) / 2)).card :=
    Finset.card_bij (fun p _ ↦ n - p.1.val)
      (fun p hp ↦ by
        obtain ⟨_, _⟩ := hnot p hp; have := p.1.isLt
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun p₁ hp₁ p₂ hp₂ _ ↦ by
        obtain ⟨_, _⟩ := hnot p₁ hp₁; obtain ⟨_, _⟩ := hnot p₂ hp₂
        have := p₁.1.isLt; have := p₂.1.isLt
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun y hy ↦ by
        have hy' := Finset.mem_Ico.mp hy
        have hy1 : 1 ≤ y := (le_max_left 1 (j + 1 - n)).trans hy'.1
        have hyn' : j + 1 - n ≤ y := (le_max_right 1 (j + 1 - n)).trans hy'.1
        have hy2 : 2 * y ≤ j + 1 := by have := hy'.2; omega
        refine ⟨(⟨n - y, by omega⟩, ⟨n - (j + 1 - y), by omega⟩), ?_, by dsimp; omega⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, degC]
        refine ⟨?_, fun hlt ↦ absurd (show n - y < n - (j + 1 - y) from hlt) (by omega)⟩
        split_ifs with hlt
        · exact absurd (show n - y < n - (j + 1 - y) from hlt) (by omega)
        · omega)
  rw [hsplit, hS1, hS2, Nat.card_Ico,
    card_filter_exponent_congr (rank_C n) (fun i : Fin n ↦ 2 * i.val + 1) (fun _ ↦ rfl),
    card_filter_two_mul_add_one]
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · by_cases h1 : k + k < n <;> simp [h1] <;> omega
  · by_cases h1 : 2 * k + 1 < n <;> simp [h1] <;> omega

end TypeC

/-! ### Type D -/

section TypeD

private lemma typeD_sub_eq_sum {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a < b) :
    ∑ i : Fin n, (if a.val ≤ i.val ∧ i.val < b.val then (1 : ℤ) else 0) •
        typeDBourbakiSimpleRoot n hn i =
      Pi.single a 1 - Pi.single b 1 := by
  ext k; rw [Finset.sum_apply]; simp_rw [Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, one_mul]
  have hterm : ∑ i : Fin n, (if a.val ≤ i.val ∧
      i.val < b.val then typeDBourbakiSimpleRoot n hn i k else 0) =
      ∑ i ∈ Finset.Ico a.val b.val,
        ((if i = k.val then (1 : ℤ) else 0) - (if i + 1 = k.val then 1 else 0)) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 b.isLt.le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩, rfl⟩)
      (fun i hi ↦ by
        rw [typeDBourbakiSimpleRoot_of_add_one_lt hn
          (lt_of_le_of_lt (Finset.mem_filter.mp hi).2.2 b.isLt)]
        simp [Pi.single_apply, Fin.ext_iff, eq_comm])
  have hneg : ∑ i ∈ Finset.Ico a.val b.val,
      ((if i = k.val then (1 : ℤ) else 0) - (if i + 1 = k.val then 1 else 0)) =
      -(∑ i ∈ Finset.Ico a.val b.val,
        ((if i + 1 = k.val then (1 : ℤ) else 0) - (if i = k.val then 1 else 0))) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hterm, hneg,
    Finset.sum_Ico_sub (fun i ↦ if i = k.val then (1 : ℤ) else 0) (Fin.lt_def.mp hab).le]
  simp [Pi.single_apply, Fin.ext_iff, eq_comm]

private lemma typeD_add_eq_sum {n : ℕ} (hn : 2 ≤ n) {a b : Fin n} (hab : a < b) :
    ∑ i : Fin n, ((if a.val ≤ i.val ∧ i.val < n - 2 then (1 : ℤ) else 0) +
        (if b.val ≤ i.val ∧ i.val < n - 1 then 1 else 0) +
        (if i.val = n - 1 then 1 else 0)) • typeDBourbakiSimpleRoot n hn i =
      Pi.single a 1 + Pi.single b 1 := by
  have hseg : ∀ (x : Fin n) (k : ℕ), x.val ≤ k → (hkn : k < n) →
      ∑ i : Fin n, (if x.val ≤ i.val ∧ i.val < k then (1 : ℤ) else 0) •
          typeDBourbakiSimpleRoot n hn i =
        Pi.single x 1 - Pi.single ⟨k, hkn⟩ 1 := fun x k hxk hkn ↦ by
    rcases eq_or_lt_of_le hxk with h | h
    · rw [Finset.sum_eq_zero (fun i _ ↦ by rw [ite_eq_right_iff.mpr (by omega), zero_smul]),
        show x = ⟨k, hkn⟩ from Fin.ext h, sub_self]
    · exact typeD_sub_eq_sum hn (a := x) (b := ⟨k, hkn⟩) h
  have h3 : ∑ i : Fin n, (if i.val = n - 1 then (1 : ℤ) else 0) •
        typeDBourbakiSimpleRoot n hn i =
      Pi.single ⟨n - 2, by omega⟩ 1 + Pi.single ⟨n - 1, by omega⟩ 1 := by
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩
      (fun i _ hne ↦ by split_ifs with h <;> [exact absurd (Fin.ext h) hne; simp])
      (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      one_smul, typeDBourbakiSimpleRoot_of_not_add_one_lt hn (by dsimp; omega)]
  have := a.isLt; have := b.isLt; have : a.val < b.val := hab
  simp_rw [add_smul, Finset.sum_add_distrib]
  rw [hseg a (n - 2) (by omega) (by omega), hseg b (n - 1) (by omega) (by omega), h3]; abel

private lemma height_typeD_eq_sum_coords {n : ℕ} (ht : (D n).Valid) (k : Fin (D n).numRoots) :
    ((D n).simplyConnectedBase ht).height k =
      ∑ i : Fin n, typeDBourbakiSimpleRootCoordinates n (le_trans (by decide) (valid_D.mp ht))
        (typeDRootEquiv n (valid_D.mp ht) k).val i := by
  have hn := valid_D.mp ht
  have hk' : k.val < 2 * n * (n - 1) := by simpa only [numRoots_D] using k.isLt
  have hsum := sum_fin_congr (rank_D n) (((D n).simplyConnectedRootDatum ht).coroot k)
    ((typeDSimplyConnectedRootDatum n hn).coroot ⟨k.val, hk'⟩) fun i ↦ congrFun (congrArg
      (fun P : RootDatum (Fin (2 * n * (n - 1))) (Fin n → ℤ) (Fin n → ℤ) ↦ P.coroot k)
      (simplyConnectedRootDatum_D n ht)) i
  rw [height_simplyLaced (D n) ht (isSimplyLaced_D n) k, hsum]
  simp_rw [coroot_typeDSimplyConnectedRootDatum, typeDSimpleRootCoordinates_apply]
  exact Equiv.sum_comp Fin.revPerm _

private lemma typeD_sum_ite_Ico {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    ∑ i : Fin n, (if a ≤ i.val ∧ i.val < b then (1 : ℤ) else 0) = (b : ℤ) - (a : ℤ) := by
  have h1 : (Finset.univ.filter (fun i : Fin n ↦ a ≤ i.val ∧ i.val < b)).card = b - a := by
    rw [card_filter_fin_ge_Ico n a b _ (fun _ ↦ Iff.rfl) hbn, Nat.card_Ico]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, h1]; omega

private theorem simplyConnected_card_posRootsFinset_height_eq_D (n : ℕ) (ht : (D n).Valid)
    (j : ℕ) (hj : 1 ≤ j) :
    ((posRootsFinset ((D n).simplyConnectedRootDatum ht) ((D n).simplyConnectedBase ht)).filter
      (fun r ↦ ((D n).simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin (D n).rank ↦ j ≤ (D n).exponent i)).card := by
  classical
  have hn : 4 ≤ n := valid_D.mp ht
  have hn2 : 2 ≤ n := by omega
  have hpos_sub : ∀ {a b : Fin n} (hab : a < b) (x : TypeDRoot n),
      x.val = Pi.single a 1 - Pi.single b 1 →
        ∑ i, typeDBourbakiSimpleRootCoordinates n hn2 x.val i = (b.val : ℤ) - a.val :=
            fun {a b} hab x hx ↦ by
    rw [typeDBourbakiSimpleRootCoordinates_eq_of_sum_smul_eq hn2
      ((typeD_sub_eq_sum hn2 hab).trans hx.symm)]
    exact typeD_sum_ite_Ico _ _ hab.le b.isLt.le
  have hpos_add : ∀ {a b : Fin n} (hab : a < b) (x : TypeDRoot n),
      x.val = Pi.single a 1 + Pi.single b 1 →
        ∑ i, typeDBourbakiSimpleRootCoordinates n hn2 x.val i = 2 * (n : ℤ) - 2 - a.val - b.val :=
    fun {a b} hab x hx ↦ by
      rw [typeDBourbakiSimpleRootCoordinates_eq_of_sum_smul_eq hn2
        ((typeD_add_eq_sum hn2 hab).trans hx.symm)]
      have := b.isLt; have : a.val < b.val := hab
      have h3 : ∑ i : Fin n, (if i.val = n - 1 then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩
          (fun i _ hne ↦ by split_ifs with h <;> [exact absurd (Fin.ext h) hne; rfl])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
      simp only [Finset.sum_add_distrib,
        typeD_sum_ite_Ico (n := n) a.val (n - 2) (by omega) (by omega),
        typeD_sum_ite_Ico (n := n) b.val (n - 1) (by omega) (by omega), h3]; omega
  have hdot : ∀ {a b : Fin n} (hab : a ≠ b) (s : ℤ), s = 1 ∨ s = -1 →
      ((Pi.single a (1 : ℤ) : Fin n → ℤ) + s • (Pi.single b (1 : ℤ) : Fin n → ℤ)) ⬝ᵥ
        ((Pi.single a (1 : ℤ) : Fin n → ℤ) + s • (Pi.single b (1 : ℤ) : Fin n → ℤ)) = 2 :=
    fun {a b} hab s hs ↦ by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one,
        Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm,
        Pi.single_eq_of_ne hab]; rcases hs with rfl | rfl <;> ring
  let DIdx := {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2}
  let vec : DIdx → TypeDRoot n
    | .inl p => ⟨Pi.single p.val.1 1 - Pi.single p.val.2 1, by
        simpa [sub_eq_add_neg, neg_one_smul] using hdot p.property.ne (-1) (Or.inr rfl)⟩
    | .inr p => ⟨Pi.single p.val.1 1 +
        Pi.single p.val.2 1, by simpa using hdot p.property.ne 1 (Or.inl rfl)⟩
  have hvec_inj : Function.Injective vec := fun x y hxy ↦ by
    have hv : (vec x).val = (vec y).val := congrArg Subtype.val hxy
    have hsum := congrArg (Finset.univ.sum ·) hv
    rcases x with p | p <;> rcases y with q | q <;> first
      | exact congrArg Sum.inl (pair_sub_inj one_ne_zero fun c ↦ by
          simpa [vec, Pi.single_apply, eq_comm] using congrFun hv c)
      | exact congrArg Sum.inr (pair_add_inj one_ne_zero fun c ↦ by
          simpa [vec, Pi.single_apply, eq_comm] using congrFun hv c)
      | simp [vec, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  let toFun : DIdx → Fin (D n).numRoots := fun x ↦ (typeDRootEquiv n hn).symm (vec x)
  let degD : DIdx →
      ℕ | .inl p => p.val.2.val - p.val.1.val | .inr p => 2 * n - 2 - p.val.1.val - p.val.2.val
  have hht : ∀ x : DIdx,
      ((D n).simplyConnectedBase ht).height (toFun x) = (degD x : ℤ) := fun x ↦ by
    rw [height_typeD_eq_sum_coords ht, Equiv.apply_symm_apply]; rcases x with p | p
    · rw [hpos_sub p.property (vec (.inl p)) rfl]; have : p.val.1.val < p.val.2.val :=
        p.property; dsimp [degD]; omega
    · rw [hpos_add p.property (vec (.inr p)) rfl]
      have := p.val.1.isLt; have := p.val.2.isLt; have : p.val.1.val < p.val.2.val :=
          p.property; dsimp [degD]; omega
  have hpos_deg : ∀ x : DIdx, 0 < degD x := fun x ↦ by
    rcases x with p | p
    · exact Nat.sub_pos_of_lt p.property
    · have := p.val.1.isLt; have := p.val.2.isLt; have : p.val.1.val < p.val.2.val :=
        p.property; dsimp [degD]; omega
  have hcard : Fintype.card DIdx =
      (posRootsFinset ((D n).simplyConnectedRootDatum ht) ((D n).simplyConnectedBase ht)).card := by
    have hmul := card_lt_pairs_mul_two n
    have hnn : n * (n - 1) + n = n * n := by
      rcases Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
      rw [Nat.add_sub_cancel]; ring
    rw [card_posRootsFinset_simplyConnected (D n) ht, numRoots_D, mul_assoc,
      Nat.mul_div_right _ (by decide : 0 < 2)]
    simp only [DIdx, Fintype.card_sum]; omega
  rw [RootPairing.Base.card_filter_height_eq_of_bij toFun
      ((typeDRootEquiv n hn).symm.injective.comp hvec_inj)
      degD hht hpos_deg hcard j, card_filter_exponent_congr (rank_D n)
      (fun i : Fin n ↦ if i.val + 1 < n then 2 * i.val + 1 else n - 1) (fun _ ↦ rfl)]
  have hsum : (Finset.univ.filter (fun x : DIdx ↦ degD x = j)).card =
      (Finset.univ.filter (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
        p.val.2.val - p.val.1.val = j)).card +
      (Finset.univ.filter (fun p : {p : Fin n × Fin n // p.1 < p.2} ↦
        2 * n - 2 - p.val.1.val - p.val.2.val = j)).card := by
    simp only [Finset.card_filter]; exact Fintype.sum_sum_type _
  have hRHS : (Finset.univ.filter
      (fun i : Fin n ↦ j ≤ if i.val + 1 < n then 2 * i.val + 1 else n - 1)).card =
      (n - 1 - j / 2) + (if j ≤ n - 1 then 1 else 0) := by
    rcases Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    simp only [Finset.card_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
      Nat.add_sub_cancel]
    have hi (i : Fin m) : (if i.val + 1 < m + 1 then 2 * i.val + 1 else m) = 2 * i.val + 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd i.isLt (by omega)
    have h1 : (∑ i : Fin m, if j ≤ if i.val + 1 < m + 1 then 2 * i.val + 1 else m then 1 else 0) =
        m - j / 2 := by
      simp_rw [hi]; rw [← Finset.card_filter, card_filter_two_mul_add_one]
    rw [h1, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
  rw [hsum, card_pair_sub_eq n j hj, card_pair_add_eq (Or.inr rfl) (by omega) j,
    Nat.card_Ico, hRHS]
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · by_cases h1 : k + k ≤ n - 1 <;> by_cases h2 : k + k < n <;> simp [h1, h2] <;> omega
  · by_cases h1 : 2 * k + 1 ≤ n - 1 <;> by_cases h2 : 2 * k + 1 < n <;> simp [h1, h2] <;> omega

end TypeD

/-- On the pinned simply connected root datum of any valid Dynkin type `t`, the number of positive
roots of height `j ≥ 1` equals the number of Coxeter exponents of `t` that are at least `j`. -/
theorem simplyConnected_card_posRootsFinset_height_eq (t : DynkinType) (ht : t.Valid) {j : ℕ}
    (hj : 1 ≤ j) :
    ((posRootsFinset (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht)).filter
      (fun r ↦ (t.simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin t.rank ↦ j ≤ t.exponent i)).card := by
  cases t with
  | A n => exact simplyConnected_card_posRootsFinset_height_eq_A n ht j hj
  | B n => exact simplyConnected_card_posRootsFinset_height_eq_B n ht j hj
  | C n => exact simplyConnected_card_posRootsFinset_height_eq_C n ht j hj
  | D n => exact simplyConnected_card_posRootsFinset_height_eq_D n ht j hj
  | E6 => exact simplyConnected_card_posRootsFinset_height_eq_E6 ht hj
  | E7 => exact simplyConnected_card_posRootsFinset_height_eq_E7 ht hj
  | E8 => exact simplyConnected_card_posRootsFinset_height_eq_E8 ht hj
  | F4 => exact simplyConnected_card_posRootsFinset_height_eq_F4 ht hj
  | G2 => exact simplyConnected_card_posRootsFinset_height_eq_G2 ht hj

end TauCeti.DynkinType

/-! ## General Root Systems and Conjugate Partitions -/

namespace RootPairing.Base

open TauCeti (DynkinType HasCartanType hasCartanType_iff posRoots posRootsFinset
  mem_posRoots mem_posRootsFinset one_le_height_of_mem_posRoots)

section Transfer

open scoped TensorProduct

private lemma mem_closure_map {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) {s : Set A} {t : Set B} (hst : ∀ a ∈ s, φ a ∈ t)
    {x : A} (hx : x ∈ AddSubmonoid.closure s) : φ x ∈ AddSubmonoid.closure t := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact AddSubmonoid.subset_closure (hst y hy)
  | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
  | add y z _ _ ihy ihz => rw [map_add]; exact AddSubmonoid.add_mem _ ihy ihz

private lemma mem_or_neg_mem_baseChange_closure
    {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (K : Type*) [Field K] [Algebra R K] {b : Finset ι} (f : ι → M) (g : ι → K ⊗[R] M)
    (hg : ∀ k, g k = (1 : K) ⊗ₜ[R] f k) {i : ι}
    (h : f i ∈ AddSubmonoid.closure (f '' b) ∨ -f i ∈ AddSubmonoid.closure (f '' b)) :
    g i ∈ AddSubmonoid.closure (g '' b) ∨ -g i ∈ AddSubmonoid.closure (g '' b) := by
  let φ : M →+ K ⊗[R] M := (TensorProduct.mk R K M 1).toAddMonoidHom
  have hsub : ∀ x ∈ f '' b, φ x ∈ g '' b := by
    rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, by rw [hg k]; rfl⟩
  rw [hg i]; change φ (f i) ∈ _ ∨ -(φ (f i)) ∈ _; rcases h with h | h
  · exact Or.inl (mem_closure_map φ hsub h)
  · exact Or.inr (map_neg φ (f i) ▸ mem_closure_map φ hsub h)

/-- Every finite crystallographic root pairing that admits a base is automatically reduced. -/
private theorem isReduced_of_base
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Finite ι] (P : RootPairing ι R M N) [P.IsCrystallographic] (b : P.Base) : P.IsReduced := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree R M; have : HasUniqueDiv N := .of_isTorsionFree R N
  have hno_double : ∀ (n : ℕ) (i j : ι),
      b.IsPos i → (b.height i).natAbs = n → P.root j = (2 : R) • P.root i → False := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i j hipos hn hij
      classical
      by_cases hi : i ∈ b.support
      · rcases b.eq_one_or_neg_one_of_mem_support_of_smul_mem i hi 2 ⟨j, hij⟩ with h | h
        · exact absurd (by exact_mod_cast h : (2 : ℤ) = 1) (by norm_num)
        · exact absurd (by exact_mod_cast h : (2 : ℤ) = -1) (by norm_num)
      · obtain ⟨k, hk, hki⟩ := hipos.exists_mem_support_pos_pairingIn
        have hik : 0 < P.pairingIn ℤ i k := (P.zero_lt_pairingIn_iff' ℤ).mp hki
        obtain ⟨f, hfsupp, hroot_i⟩ :=
          TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b ((mem_posRoots P b i).mpr hipos)
        have hother : ∃ l ∈ b.support, l ≠ k ∧ 0 < f l := by
          by_contra hcon; push Not at hcon
          have hfk : P.root i = (f k : R) • P.root k := by
            rw [hroot_i, Finset.sum_eq_single k (fun l hl hlk ↦ by
              rw [Nat.eq_zero_of_le_zero (hcon l hl hlk), zero_smul])
              (fun h ↦ absurd hk h), Nat.cast_smul_eq_nsmul]
          rcases b.eq_one_or_neg_one_of_mem_support_of_smul_mem k hk (f k : R) ⟨i, hfk⟩ with
              h | h
          · have h1 : f k = 1 := by exact_mod_cast h
            rw [h1, Nat.cast_one, one_smul] at hfk; exact hi (P.root.injective hfk ▸ hk)
          · have : ((f k + 1 : ℕ) : R) = 0 := by push_cast [h]; ring
            have : f k + 1 = 0 := by exact_mod_cast this
            omega
        obtain ⟨l, hl, hlk, hfl⟩ := hother
        let i' := P.reflectionPerm k i; let j' := P.reflectionPerm k j
        let g : ι → ℤ := fun m ↦ if m = k then (f k : ℤ) - P.pairingIn ℤ i k else (f m : ℤ)
        have hroot_i' : P.root i' = ∑ m ∈ b.support, g m • P.root m := by
          have hrefl : P.root i' = P.root i - P.pairingIn ℤ i k • P.root k := by
            simp only [i', RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ]
          have hsingle : P.pairingIn ℤ i k • P.root k =
              ∑ m ∈ b.support, (if m = k then P.pairingIn ℤ i k else 0) • P.root m := by
            rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd hk h)]; simp
          rw [hrefl, hroot_i, hsingle, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Nat.cast_smul_eq_nsmul (R := ℤ), ← sub_smul]; by_cases hmk : m = k <;> simp [g, hmk]
        have hgsupp : g.support ⊆ b.support := fun m hm ↦ by
          rw [Function.mem_support] at hm; by_cases hmk : m = k
          · exact hmk ▸ hk
          · simp only [g, hmk, ↓reduceIte, Int.natCast_ne_zero] at hm; exact hfsupp hm
        have hg_pos : 0 < g := (b.pos_or_neg_of_sum_smul_root_mem g
            (hroot_i' ▸ Set.mem_range_self i') hgsupp).resolve_right fun hneg ↦ by
          have hle : (f l : ℤ) ≤ 0 := by simpa [g, hlk] using hneg.le l
          have : (0 : ℤ) < f l := Int.natCast_pos.mpr hfl; omega
        have hi'pos : b.IsPos i' := by
          rw [isPos_iff, b.height_eq_sum hroot_i']
          exact Finset.sum_pos' (fun m _ ↦ hg_pos.le m)
            ⟨l, hl, by simp only [g, hlk, ↓reduceIte]; exact_mod_cast hfl⟩
        have hht_lt : (b.height i').natAbs < n := by
          have hhi := (isPos_iff _).mp hipos; have hhi' := (isPos_iff _).mp hi'pos
          rw [b.height_reflectionPerm_of_mem_support hk] at hhi'
          rw [← hn, b.height_reflectionPerm_of_mem_support hk, ← Int.ofNat_lt,
            Int.natAbs_of_nonneg hhi'.le, Int.natAbs_of_nonneg hhi.le]; linarith
        exact ih (b.height i').natAbs hht_lt i' j' hi'pos rfl
          (by simp only [i', j', RootPairing.root_reflectionPerm, map_smul, hij])
  refine ⟨fun i j hdep ↦ ?_⟩
  by_cases hij : i = j; · exact Or.inl (by rw [hij])
  by_cases hneg : P.root i = -P.root j; · exact Or.inr hneg
  exfalso
  have hmul : P.pairingIn ℤ i j * P.pairingIn ℤ j i = 4 :=
    (P.coxeterWeightIn_eq_four_iff_not_linearIndependent ℤ).mpr hdep
  have hle : |P.pairingIn ℤ i j| ≤ 4 := abs_le.mpr
    ⟨neg_le.mp (Int.le_of_dvd (by norm_num) ⟨-P.pairingIn ℤ j i, by rw [neg_mul_neg, hmul]⟩),
     Int.le_of_dvd (by norm_num) ⟨P.pairingIn ℤ j i, hmul.symm⟩⟩
  obtain ⟨_, _⟩ := abs_le.mp hle
  have hrefl_neg : ∀ u v : ι, P.pairingIn ℤ u v = -1 → P.pairingIn ℤ v u = -4 →
      P.root (P.reflectionPerm v v) = (2 : R) • P.root u := fun u v h1 h2 ↦ by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      (P.pairingIn_neg_one_neg_four_iff ℤ u v).mp ⟨h1, h2⟩]; module
  have hdouble : ∃ u v : ι, P.root v = (2 : R) • P.root u := by
    interval_cases hA : P.pairingIn ℤ i j
    · exact ⟨j, P.reflectionPerm i i, hrefl_neg j i (by omega) hA⟩
    · omega
    · exact absurd ((P.pairingIn_neg_two_neg_two_iff ℤ i j).mp ⟨hA, by omega⟩) hneg
    · exact ⟨i, P.reflectionPerm j j, hrefl_neg i j hA (by omega)⟩
    · omega
    · exact ⟨i, j, (P.pairingIn_one_four_iff ℤ i j).mp ⟨hA, by omega⟩⟩
    · exact absurd ((P.pairingIn_two_two_iff ℤ i j).mp ⟨hA, by omega⟩) hij
    · omega
    · exact ⟨j, i, (P.pairingIn_one_four_iff ℤ j i).mp ⟨by omega, hA⟩⟩
  obtain ⟨u, v, huv⟩ := hdouble
  rcases TauCeti.mem_posRoots_or_mem_negRoots P b u with hu | hu
  · exact hno_double (b.height u).natAbs u v ((mem_posRoots P b u).mp hu) rfl huv
  · refine hno_double (b.height (P.reflectionPerm u u)).natAbs
      (P.reflectionPerm u u) (P.reflectionPerm v v)
      ((TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots P b u).mpr hu) rfl ?_
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, huv, smul_neg]

/-- **Root-Height vs. Coxeter-Exponent Conjugate Partition Theorem**:
For any finite crystallographic root system `(P, b)` of valid Cartan type `t` and every `j ≥ 1`,
the number of positive roots of height `j` equals the number of Coxeter exponents of `t` that are
at least `j`. -/
theorem card_posRootsFinset_height_eq
    {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] (b : P.Base)
    {t : DynkinType} (ht : t.Valid) (hcart : HasCartanType P b t) {j : ℕ} (hj : 1 ≤ j) :
    ((posRootsFinset P b).filter (fun r ↦ b.height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin t.rank ↦ j ≤ t.exponent i)).card := by
  classical
  let K := FractionRing R
  have : P.IsReduced := isReduced_of_base P b
  have : Module.Free R M := .of_basis b.toWeightBasis
  have : Module.Finite R M := .of_basis b.toWeightBasis
  have : Module.Free R N := .of_basis b.toCoweightBasis
  have : Module.Finite R N := .of_basis b.toCoweightBasis
  let PK := P.baseChange K
  have : PK.IsReduced := RootPairing.isReduced_baseChange_of_charZero P K
  have : Module.Flat R K := Localization.flat R (nonZeroDivisors R)
  let bK : PK.Base := {
    support := b.support
    linearIndepOn_root := by
      rw [LinearIndepOn]; change LinearIndependent K (fun i : (b.support : Set ι) ↦ PK.root i)
      convert Module.Flat.linearIndependent_one_tmul (S := K) b.linearIndepOn_root using 1
      ext i; exact P.baseChange_root K i
    linearIndepOn_coroot := by
      rw [LinearIndepOn]; change LinearIndependent K (fun i : (b.support : Set ι) ↦ PK.coroot i)
      convert Module.Flat.linearIndependent_one_tmul (S := K) b.linearIndepOn_coroot using 1
      ext i; exact P.baseChange_coroot K i
    root_mem_or_neg_mem := fun i ↦ mem_or_neg_mem_baseChange_closure K P.root PK.root
      (fun k ↦ P.baseChange_root K k) (b.root_mem_or_neg_mem i)
    coroot_mem_or_neg_mem := fun i ↦ mem_or_neg_mem_baseChange_closure K P.coroot PK.coroot
      (fun k ↦ P.baseChange_coroot K k) (b.coroot_mem_or_neg_mem i) }
  have hbK_ht : ∀ i : ι, bK.height i = b.height i := fun i ↦ by
    obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i; rw [height_eq_sum hf]
    have h1 := congrArg (TensorProduct.mk R K M 1).toAddMonoidHom hf
    simp only [map_sum, map_zsmul] at h1
    change (1 : K) ⊗ₜ[R] P.root i = ∑ j ∈ b.support, f j • ((1 : K) ⊗ₜ[R] P.root j) at h1
    exact height_eq_sum (show PK.root i = ∑ j ∈ bK.support, f j • PK.root j by
      dsimp only [bK, PK]; simpa only [P.baseChange_root] using h1)
  have hbK_cart : HasCartanType PK bK t := by
    obtain ⟨e, he⟩ := (hasCartanType_iff b t).mp hcart
    exact (hasCartanType_iff bK t).mpr ⟨e, fun i j ↦ by
      dsimp only [cartanMatrix]
      rw [cartanMatrixIn_def, P.baseChange_pairingIn, ← cartanMatrixIn_def]; exact he i j⟩
  let Q := TauCeti.rootPairingBaseChange K (t.rationalRootSystem ht)
    (DynkinType.toLinearMap_rationalRootSystem t ht)
  let bQ := TauCeti.rootPairingBaseChangeBase K (t.rationalRootSystem ht)
    (DynkinType.toLinearMap_rationalRootSystem t ht) (t.rationalBase ht)
  have : Q.IsRootSystem := {
    span_root_eq_top := TauCeti.span_range_root_rootPairingBaseChange_eq_top K _ _
      (DynkinType.span_range_root_rationalRootSystem_eq_top t ht)
    span_coroot_eq_top := TauCeti.span_range_coroot_rootPairingBaseChange_eq_top K _ _
      (DynkinType.span_range_coroot_rationalRootSystem_eq_top t ht) }
  have : Q.IsReduced := TauCeti.isReduced_rootPairingBaseChange K _ _
  have hbQ_ht : ∀ i : Fin t.numRoots, bQ.height i = (t.rationalBase ht).height i := fun i ↦ by
    obtain ⟨f, -, -, hf⟩ := (t.rationalBase ht).exists_root_eq_sum_int i; rw [height_eq_sum hf]
    have hsupp : (t.rationalBase ht).support = bQ.support :=
      (TauCeti.support_rootPairingBaseChangeBase K (t.rationalRootSystem ht)
        (DynkinType.toLinearMap_rationalRootSystem t ht) (t.rationalBase ht)).symm
    have h1 := congrArg (Pi.algebraMap (Fin t.rank) ℚ K) hf; simp only [map_sum, map_zsmul] at h1
    rw [height_eq_sum (show Q.root i = ∑ j ∈ bQ.support, f j • Q.root j by
      rw [← hsupp]; simpa only [Q, TauCeti.root_rootPairingBaseChange] using h1), hsupp]
  have hbQ_cart : HasCartanType Q bQ t := by
    obtain ⟨e, he⟩ := (hasCartanType_iff _ t).mp (DynkinType.hasCartanType_rationalRootSystem t ht)
    exact (hasCartanType_iff bQ t).mpr
      ⟨(TauCeti.supportEquivRootPairingBaseChangeBase K _ _ _).trans e, fun i j ↦ by
        simp only [Equiv.trans_apply, bQ, TauCeti.cartanMatrix_rootPairingBaseChangeBase]
        exact he _ _⟩
  obtain ⟨e, he⟩ := hbK_cart.exists_supportEquiv_cartanMatrix_eq hbQ_cart
  let E := bK.equivOfCartanMatrixEq bQ e he
  have hmap : bK.map E = bQ := TauCeti.map_equivOfCartanMatrixEq bK bQ e he
  have hE_bij : ((posRootsFinset P b).filter (fun r ↦ b.height r = (j : ℤ))).card =
      ((posRootsFinset Q bQ).filter (fun r ↦ bQ.height r = (j : ℤ))).card :=
    Finset.card_bij (fun r _ ↦ E.indexEquiv r)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, mem_posRootsFinset] at hr ⊢
        have hrK : r ∈ posRoots PK bK := by simpa only [mem_posRoots, isPos_iff, hbK_ht] using hr.1
        exact ⟨by rw [← hmap, TauCeti.posRoots_map PK bK E]; exact Set.mem_image_of_mem _ hrK,
          by rw [← hmap, height_map bK E r, hbK_ht, hr.2]⟩)
      (fun _ _ _ _ h ↦ E.indexEquiv.injective h)
      (fun q hq ↦ by
        simp only [Finset.mem_filter, mem_posRootsFinset] at hq
        have hq1 : q ∈ posRoots Q (bK.map E) := hmap.symm ▸ hq.1
        rw [TauCeti.posRoots_map PK bK E] at hq1; obtain ⟨r, hr, rfl⟩ := hq1
        have hrP : r ∈ posRoots P b := by simpa only [mem_posRoots, isPos_iff, hbK_ht] using hr
        exact ⟨r, Finset.mem_filter.mpr ⟨(mem_posRootsFinset P b r).mpr hrP,
          by rw [← hbK_ht, ← height_map bK E r, hmap]; exact hq.2⟩, rfl⟩)
  rw [hE_bij, ← DynkinType.simplyConnected_card_posRootsFinset_height_eq t ht hj]
  have hq_iff : ∀ q : Fin t.numRoots,
      (q ∈ posRootsFinset Q bQ ∧ bQ.height q = (j : ℤ)) ↔
        (q ∈ posRootsFinset (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht) ∧
          (t.simplyConnectedBase ht).height q = (j : ℤ)) := fun q ↦ by
    simp only [mem_posRootsFinset, DynkinType.height_rationalBase, mem_posRoots, isPos_iff, hbQ_ht]
  exact Finset.card_bij (fun q _ ↦ q)
    (fun q hq ↦ by simpa only [Finset.mem_filter, hq_iff q] using hq) (fun _ _ _ _ h ↦ h)
    (fun q hq ↦ ⟨q, by simpa only [Finset.mem_filter, hq_iff q] using hq, rfl⟩)

end Transfer

/-! ## Root-Height Partition and Conjugate Duality -/

section Partition

private lemma multiset_count_map_finset {α : Type*} (s : Finset α) (f : α → ℕ) (m : ℕ) :
    (s.val.map f).count m = (s.filter (fun x ↦ f x = m)).card := by
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 2; funext x; exact propext eq_comm

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] (P : RootPairing ι R M N) (b : P.Base)

/-- The **root-height partition** of `(P, b)`: the partition of `(posRootsFinset P b).card` whose
parts are the height-layer sizes `#{r ∈ Φ⁺ | b.height r = h}` for each attained height `h`. -/
noncomputable def rootHeightPartition : Nat.Partition (posRootsFinset P b).card where
  parts := by
    classical
    exact ((posRootsFinset P b).image b.height).val.map
      fun h ↦ ((posRootsFinset P b).filter (fun r ↦ b.height r = h)).card
  parts_pos := by
    classical
    intro m hm; obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.mp hm
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hh)
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
  parts_sum := by
    classical
    rw [← Finset.sum_eq_multiset_sum]
    exact (Finset.card_eq_sum_card_fiberwise
      fun r hr ↦ Finset.mem_image_of_mem b.height hr).symm

variable [IsDomain R] [P.IsRootSystem] [P.IsCrystallographic]
  {t : DynkinType} (ht : t.Valid) (hcart : HasCartanType P b t)

include ht hcart in
/-- The number of positive roots equals the sum of the Coxeter exponents of `t`. -/
theorem card_posRootsFinset_eq_sum_exponents :
    (posRootsFinset P b).card = ∑ i : Fin t.rank, t.exponent i := by
  classical
  let maxE := Finset.univ.sup t.exponent
  have hmax : ∀ r ∈ posRootsFinset P b, b.height r ∈ (Finset.Icc 1 maxE).image Int.ofNat :=
    fun r hr ↦ by
      have := one_le_height_of_mem_posRoots P b ((mem_posRootsFinset P b r).mp hr)
      have hj_eq : ((b.height r).toNat : ℤ) = b.height r := Int.toNat_of_nonneg (by omega)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
        rw [← card_posRootsFinset_height_eq P b ht hcart (by omega : 1 ≤ (b.height r).toNat)]
        exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hj_eq.symm⟩⟩)
      exact Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr
        ⟨by omega, (Finset.mem_filter.mp hi).2.trans (Finset.le_sup (Finset.mem_univ i))⟩, hj_eq⟩
  calc (posRootsFinset P b).card
      = ∑ j ∈ Finset.Icc 1 maxE,
          ((posRootsFinset P b).filter (fun r ↦ b.height r = (j : ℤ))).card := by
        rw [Finset.card_eq_sum_card_fiberwise hmax,
          Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
        simp only [Int.ofNat_eq_natCast]
    _ = ∑ j ∈ Finset.Icc 1 maxE, ∑ i : Fin t.rank, if j ≤ t.exponent i then 1 else 0 :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [card_posRootsFinset_height_eq P b ht hcart (Finset.mem_Icc.mp hj).1,
            Finset.card_filter]
    _ = ∑ i : Fin t.rank, t.exponent i := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle := Finset.le_sup (Finset.mem_univ i) (f := t.exponent)
        rw [← Finset.sum_filter, show (Finset.Icc 1 maxE).filter (fun j ↦ j ≤ t.exponent i) =
          Finset.Icc 1 (t.exponent i) by
            ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
        simp [Nat.card_Icc]

include ht hcart in
private lemma exponentPartition_conjugate_parts :
    (DynkinType.exponentPartition ht).conjugate.parts = (rootHeightPartition P b).parts := by
  classical
  let expP := DynkinType.exponentPartition ht; let μ := YoungDiagram.ofPartition expP
  have hcol_k : ∀ k : ℕ, μ.colLen k =
      ((posRootsFinset P b).filter (fun r ↦ b.height r = ((k + 1 : ℕ) : ℤ))).card := fun k ↦ by
    have heq : (Multiset.filter (fun x ↦ k < x) (Finset.univ.val.map t.exponent)).card =
        (Finset.univ.filter (fun i : Fin t.rank ↦ k + 1 ≤ t.exponent i)).card := by
      rw [Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]; congr 2
    rw [YoungDiagram.colLen_ofPartition, DynkinType.exponentPartition_parts, heq,
      ← card_posRootsFinset_height_eq P b ht hcart (by omega : 1 ≤ k + 1)]
  have hconj : expP.conjugate.parts = (Finset.range (μ.rowLen 0)).val.map μ.colLen := by
    rw [Nat.Partition.conjugate_parts, YoungDiagram.coe_rowLens, YoungDiagram.colLen_transpose]
    simp only [μ, YoungDiagram.rowLen_transpose]
  rw [hconj]; ext m; by_cases hm0 : m = 0
  · subst hm0
    have h1 : (0 : ℕ) ∉ (Finset.range (μ.rowLen 0)).val.map μ.colLen :=
      hconj ▸ fun h ↦ Nat.lt_irrefl 0 (expP.conjugate.parts_pos h)
    have h2 : (0 : ℕ) ∉ (rootHeightPartition P b).parts :=
      fun h ↦ Nat.lt_irrefl 0 ((rootHeightPartition P b).parts_pos h)
    rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  rw [multiset_count_map_finset (Finset.range (μ.rowLen 0)) μ.colLen m]
  change _ = (((posRootsFinset P b).image b.height).val.map
    fun h ↦ ((posRootsFinset P b).filter (fun r ↦ b.height r = h)).card).count m
  rw [multiset_count_map_finset]
  refine Finset.card_bij (fun k _ ↦ ((k + 1 : ℕ) : ℤ))
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hk ⊢
      rw [hcol_k k] at hk; obtain ⟨r, hr⟩ := Finset.card_pos.mp (hk.2.symm ▸ hm_pos)
      rw [Finset.mem_filter] at hr; exact ⟨⟨r, hr.1, hr.2⟩, by simpa using hk.2⟩)
    (fun _ _ _ _ heq ↦ Nat.succ.inj (Int.ofNat.inj heq))
    (fun h hh ↦ by
      simp only [Finset.mem_filter, Finset.mem_image] at hh; obtain ⟨⟨r, hr, rfl⟩, hcard⟩ := hh
      have := one_le_height_of_mem_posRoots P b ((mem_posRootsFinset P b r).mp hr)
      let k := (b.height r).toNat - 1; have hk_eq : ((k + 1 : ℕ) : ℤ) = b.height r := by omega
      have hrow0 : k < μ.rowLen 0 := (YoungDiagram.mem_iff_lt_rowLen).mp
        ((YoungDiagram.mem_iff_lt_colLen).mpr (by
          rw [hcol_k k]; exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hk_eq.symm⟩⟩))
      exact ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hrow0, by rw [hcol_k k, hk_eq]; simpa using hcard⟩, hk_eq⟩)

private lemma partition_conjugate_eq_cast {n m : ℕ} (h : m = n) (p : Nat.Partition n)
    (q : Nat.Partition m) (hq : q.conjugate.parts = p.parts) : p.conjugate = h ▸ q := by
  subst h; rw [← Nat.Partition.ext hq, Nat.Partition.conjugate_conjugate]

include ht hcart in
/-- **Conjugate Partition Duality**: For any finite crystallographic root system `(P, b)` of valid
Cartan type `t`, the conjugate of `rootHeightPartition P b` equals `exponentPartition ht`. -/
theorem rootHeightPartition_conjugate :
    (rootHeightPartition P b).conjugate =
      (card_posRootsFinset_eq_sum_exponents P b ht hcart).symm ▸
        DynkinType.exponentPartition ht :=
  partition_conjugate_eq_cast (card_posRootsFinset_eq_sum_exponents P b ht hcart).symm
    (rootHeightPartition P b) (DynkinType.exponentPartition ht)
    (exponentPartition_conjugate_parts P b ht hcart)

end Partition

/-! ## Telescoping Identities and Macdonald's Product Formula -/

section TelescopingAndMacdonald

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Finite ι] (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic] (b : P.Base)
  {t : DynkinType} (ht : t.Valid) (hcart : HasCartanType P b t)

include ht hcart in
/-- **Multiplicative Telescoping Identity (Commutative Group Form)**: For any `g : ℕ → G` into a
commutative group, `∏ r ∈ Φ⁺, g((ht(r)).toNat + 1) / g((ht(r)).toNat) = ∏ i, g(eᵢ + 1) / g(1)`. -/
theorem prod_posRoots_height_div_eq_prod_exponents {G : Type*} [CommGroup G] (g : ℕ → G) :
    ∏ r ∈ posRootsFinset P b, (g ((b.height r).toNat + 1) / g (b.height r).toNat) =
      ∏ i : Fin t.rank, (g (t.exponent i + 1) / g 1) := by
  classical
  let maxE := Finset.univ.sup t.exponent
  have hmaps : ∀ r ∈ posRootsFinset P b, (b.height r).toNat ∈ Finset.Icc 1 maxE := fun r hr ↦ by
    have := one_le_height_of_mem_posRoots P b ((mem_posRootsFinset P b r).mp hr)
    have hj_eq : ((b.height r).toNat : ℤ) = b.height r := Int.toNat_of_nonneg (by omega)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by
      rw [← card_posRootsFinset_height_eq P b ht hcart (by omega : 1 ≤ (b.height r).toNat)]
      exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hj_eq.symm⟩⟩)
    exact Finset.mem_Icc.mpr
      ⟨by omega, (Finset.mem_filter.mp hi).2.trans (Finset.le_sup (Finset.mem_univ i))⟩
  have hcard_eq : ∀ j : ℕ, 1 ≤ j →
      ((posRootsFinset P b).filter (fun r ↦ (b.height r).toNat = j)).card =
        (Finset.univ.filter (fun i : Fin t.rank ↦ j ≤ t.exponent i)).card := fun j hj ↦ by
    rw [← card_posRootsFinset_height_eq P b ht hcart hj]; congr 1; ext r
    simp only [Finset.mem_filter, and_congr_right_iff]; intro hr
    have := one_le_height_of_mem_posRoots P b ((mem_posRootsFinset P b r).mp hr); omega
  have hfiber : ∀ j ∈ Finset.Icc 1 maxE,
      ∏ r ∈ (posRootsFinset P b).filter (fun r ↦ (b.height r).toNat = j),
        (g ((b.height r).toNat + 1) / g (b.height r).toNat) =
      (g (j + 1) / g j) ^
        (Finset.univ.filter (fun i : Fin t.rank ↦ j ≤ t.exponent i)).card := fun j hj ↦ by
    have hcongr : ∏ r ∈ (posRootsFinset P b).filter (fun r ↦ (b.height r).toNat = j),
        (g ((b.height r).toNat + 1) / g (b.height r).toNat) =
        ∏ _ ∈ (posRootsFinset P b).filter (fun r ↦ (b.height r).toNat = j),
          (g (j + 1) / g j) := Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    rw [hcongr, Finset.prod_const, hcard_eq j (Finset.mem_Icc.mp hj).1]
  have hpow : ∀ j ∈ Finset.Icc 1 maxE,
      (g (j + 1) / g j) ^ (Finset.univ.filter (fun i : Fin t.rank ↦ j ≤ t.exponent i)).card =
        ∏ i : Fin t.rank, if j ≤ t.exponent i then g (j + 1) / g j else 1 := fun j _ ↦ by
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [← Finset.prod_fiberwise_of_maps_to hmaps, Finset.prod_congr rfl hfiber,
    Finset.prod_congr rfl hpow, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle := Finset.le_sup (Finset.mem_univ i) (f := t.exponent)
  have h1 := DynkinType.one_le_exponent ht i
  rw [← Finset.prod_filter, show (Finset.Icc 1 maxE).filter (fun j ↦ j ≤ t.exponent i) =
    Finset.Icc 1 (t.exponent i) by ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
    ← Finset.Ico_add_one_right_eq_Icc]
  exact Finset.prod_Ico_div g (by omega : 1 ≤ t.exponent i + 1)

include ht hcart in
/-- **Telescoping Sum Identity**: For any `f : ℕ → A` into an additive commutative group,
`∑ r ∈ Φ⁺, (f((ht(r)).toNat + 1) - f((ht(r)).toNat)) = ∑ i, (f(eᵢ + 1) - f(1))`. -/
theorem sum_posRoots_height_diff_eq_sum_exponents {A : Type*} [AddCommGroup A] (f : ℕ → A) :
    ∑ r ∈ posRootsFinset P b, (f ((b.height r).toNat + 1) - f (b.height r).toNat) =
      ∑ i : Fin t.rank, (f (t.exponent i + 1) - f 1) := by
  have h := prod_posRoots_height_div_eq_prod_exponents P b ht hcart
    (fun n ↦ Multiplicative.ofAdd (f n))
  simp only [← ofAdd_sub, ← ofAdd_sum] at h; exact Multiplicative.ofAdd.injective h

include ht hcart in
/-- **Cleared-Denominator Multiplicative Telescoping Identity**: For any `g : ℕ → F` into a field
with `g n ≠ 0` for all `n ≥ 1`,
`∏ r ∈ Φ⁺, (g ((b.height r).toNat + 1) / g (b.height r).toNat) = ∏ i, (g (eᵢ + 1) / g 1)`. -/
theorem prod_posRoots_height_div_eq_prod_exponents_field {F : Type*} [Field F] (g : ℕ → F)
    (hg : ∀ n : ℕ, 1 ≤ n → g n ≠ 0) :
    ∏ r ∈ posRootsFinset P b, (g ((b.height r).toNat + 1) / g (b.height r).toNat) =
      ∏ i : Fin t.rank, (g (t.exponent i + 1) / g 1) := by
  let gU : ℕ → Fˣ := fun n ↦ if h : 1 ≤ n then Units.mk0 (g n) (hg n h) else 1
  have hval := congrArg Units.val (prod_posRoots_height_div_eq_prod_exponents P b ht hcart gU)
  simp only [Units.coe_prod, Units.val_div_eq_div_val] at hval
  have hL : ∏ r ∈ posRootsFinset P b, (g ((b.height r).toNat + 1) / g (b.height r).toNat) =
      ∏ r ∈ posRootsFinset P b, ((gU ((b.height r).toNat + 1) : F) / gU (b.height r).toNat) :=
    Finset.prod_congr rfl fun r hr ↦ by
      have := one_le_height_of_mem_posRoots P b ((mem_posRootsFinset P b r).mp hr)
      simp [gU, show 1 ≤ (b.height r).toNat by omega, show 1 ≤ (b.height r).toNat + 1 by omega]
  rw [hL, hval]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [gU, show 1 ≤ t.exponent i + 1 by omega]

include ht hcart in
/-- **Macdonald's Classical Product Identity (Cleared-Denominator Form)**:
`∏ i, (t.exponent i + 1) * ∏ r ∈ Φ⁺, (b.height r).toNat = ∏ r ∈ Φ⁺, ((b.height r).toNat + 1)`. -/
theorem prod_exponents_add_one_mul_prod_height :
    (∏ i : Fin t.rank, (t.exponent i + 1)) * (∏ r ∈ posRootsFinset P b, (b.height r).toNat) =
      ∏ r ∈ posRootsFinset P b, ((b.height r).toNat + 1) := by
  have hq := prod_posRoots_height_div_eq_prod_exponents_field P b ht hcart
    (fun n : ℕ ↦ (n : ℚ)) (fun n hn ↦ Nat.cast_ne_zero.mpr (by omega))
  have hden : (∏ r ∈ posRootsFinset P b, ((b.height r).toNat : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦ Nat.cast_ne_zero.mpr (by
      have := one_le_height_of_mem_posRoots P b ((mem_posRootsFinset P b r).mp hr); omega)
  rw [Finset.prod_div_distrib] at hq; simp only [Nat.cast_one, div_one] at hq
  exact_mod_cast ((div_eq_iff hden).mp hq).symm

include ht hcart in
/-- **Macdonald's Classical Product Identity (Field Form)**: Over any field `F` of
characteristic `0`, `∏ i, ((t.exponent i : F) + 1) =
∏ r ∈ Φ⁺, (((b.height r).toNat : F) + 1) / (b.height r).toNat`. -/
theorem macdonald_prod_exponents_eq_prod_posRoots (F : Type*) [Field F] [CharZero F] :
    ∏ i : Fin t.rank, ((t.exponent i : F) + 1) =
      ∏ r ∈ posRootsFinset P b, (((b.height r).toNat : F) + 1) / ((b.height r).toNat : F) := by
  simpa using (prod_posRoots_height_div_eq_prod_exponents_field P b ht hcart
    (fun n : ℕ ↦ (n : F)) (fun n hn ↦ Nat.cast_ne_zero.mpr (by omega))).symm

include ht hcart in
/-- **Macdonald's `q`-Product Identity**: For any `q : F` in a field with `q ^ n ≠ 1` for `n ≥ 1`,
`∏ i, (1 - q ^ (eᵢ + 1)) / (1 - q) = ∏ r ∈ Φ⁺, (1 - q ^ (ht(r) + 1)) / (1 - q ^ ht(r))`. -/
theorem macdonald_q_prod_eq {F : Type*} [Field F] {q : F} (hq : ∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1) :
    ∏ i : Fin t.rank, (1 - q ^ (t.exponent i + 1)) / (1 - q) =
      ∏ r ∈ posRootsFinset P b,
        (1 - q ^ ((b.height r).toNat + 1)) / (1 - q ^ (b.height r).toNat) := by
  simpa only [pow_one] using (prod_posRoots_height_div_eq_prod_exponents_field P b ht hcart
    (fun n : ℕ ↦ 1 - q ^ n) (fun n hn ↦ sub_ne_zero.mpr (hq n hn).symm)).symm

end TelescopingAndMacdonald

end RootPairing.Base

/-! ## Non-Degenerate Positive Witnesses -/

namespace TauCeti.DynkinType

/-- Positive witness on the pinned `G₂` root system (rank `2`, `6` positive roots). -/
theorem witness_exponentHeight_G2 :
    ((posRootsFinset (G2.rationalRootSystem valid_G2) (G2.rationalBase valid_G2)).filter
      (fun r ↦ (G2.rationalBase valid_G2).height r = 5)).card = 1 ∧
      (∏ i : Fin G2.rank, (G2.exponent i + 1)) *
        (∏ r ∈ posRootsFinset (G2.rationalRootSystem valid_G2) (G2.rationalBase valid_G2),
          ((G2.rationalBase valid_G2).height r).toNat) =
      ∏ r ∈ posRootsFinset (G2.rationalRootSystem valid_G2) (G2.rationalBase valid_G2),
        (((G2.rationalBase valid_G2).height r).toNat + 1) := by
  let P := G2.rationalRootSystem valid_G2; let b := G2.rationalBase valid_G2
  have hc := hasCartanType_rationalRootSystem G2 valid_G2
  refine ⟨?_, RootPairing.Base.prod_exponents_add_one_mul_prod_height P b valid_G2 hc⟩
  have hl := RootPairing.Base.card_posRootsFinset_height_eq P b valid_G2 hc (j := 5) (by omega)
  change ((posRootsFinset P b).filter (fun r ↦ b.height r = 5)).card = _ at hl; rw [hl]; decide

/-- Positive witness on the pinned `A₃` root system (rank `3`, `6` positive roots). -/
theorem witness_exponentHeight_A3 :
    (posRootsFinset ((A 3).rationalRootSystem (valid_A.mpr (by omega)))
      ((A 3).rationalBase (valid_A.mpr (by omega)))).card = 6 ∧
      (∏ i : Fin (A 3).rank, ((A 3).exponent i + 1)) = 24 := by
  have ht : (A 3).Valid := valid_A.mpr (by omega)
  refine ⟨?_, by decide⟩
  rw [RootPairing.Base.card_posRootsFinset_eq_sum_exponents ((A 3).rationalRootSystem ht)
    ((A 3).rationalBase ht) ht (hasCartanType_rationalRootSystem (A 3) ht)]; decide

/-- Positive witness on the pinned `E₆` root system (rank `6`, `36` positive roots). -/
theorem witness_exponentHeight_E6 :
    (posRootsFinset (E6.rationalRootSystem valid_E6) (E6.rationalBase valid_E6)).card = 36 ∧
      (RootPairing.Base.rootHeightPartition
        (E6.rationalRootSystem valid_E6) (E6.rationalBase valid_E6)).conjugate =
        (RootPairing.Base.card_posRootsFinset_eq_sum_exponents
          (E6.rationalRootSystem valid_E6) (E6.rationalBase valid_E6) valid_E6
          (hasCartanType_rationalRootSystem E6 valid_E6)).symm ▸ exponentPartition valid_E6 := by
  let P := E6.rationalRootSystem valid_E6; let b := E6.rationalBase valid_E6
  have hc := hasCartanType_rationalRootSystem E6 valid_E6
  refine ⟨?_, RootPairing.Base.rootHeightPartition_conjugate P b valid_E6 hc⟩
  rw [RootPairing.Base.card_posRootsFinset_eq_sum_exponents P b valid_E6 hc]; decide

end TauCeti.DynkinType
