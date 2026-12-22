/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import PaperLib.GroupTheory.SpecialLinearTwo.KleinFourCount
import PaperLib.GroupTheory.SpecialLinearTwo.PlatonicSubgroups
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
# Counting Tetrahedral (`A_4`) and Order-`3` Subgroups and Incidences in `PSL(2, k)`

This module establishes exact counting and incidence theorems for tetrahedral (`A_4`) and
order-`3` subgroups of $\mathrm{PSL}(2, k)$ over a finite field $k$ of odd characteristic
(Cameron--Maimani--Omidi--Tayfeh-Rezaie, 2006), building on the Klein-four subgroup count in
`PaperLib.GroupTheory.SpecialLinearTwo.KleinFourCount`:

1. **Hurwitz quaternion bijection and tetrahedral (`A_4`) subgroup count**: every $V_4$-subgroup
   of $\mathrm{PSL}(2, k)$ is contained in a unique $A_4$-subgroup (constructed explicitly via
   the Hurwitz element $\tfrac{1}{2}(I + A + B + AB) \in \mathrm{SL}(2, k)$), and conversely
   every $A_4$-subgroup has a unique $V_4$-subgroup. Consequently $\mathrm{PSL}(2, k)$ contains
   exactly $q(q^2 - 1)/24$ subgroups isomorphic to $A_4$ for every odd prime power $q$.
2. **Order-`3` subgroups of `A_4`**: every subgroup $A \le \mathrm{PSL}(2, k)$ isomorphic to $A_4$
   contains exactly $4$ subgroups of cardinality $3$.
3. **Order-`3` conjugacy, count, and `C_3 ≤ A_4` incidences**: when $3 \mid q + 1$, all subgroups
   of $\mathrm{PSL}(2, k)$ of cardinality $3$ are conjugate in $\mathrm{PSL}(2, k)$, their exact
   number is $q(q - 1)/2$, and every order-$3$ subgroup lies in exactly $(q + 1)/3$ subgroups
   isomorphic to $A_4$.
4. **Concrete witness over `ZMod 5`**: $\mathrm{PSL}(2, \mathbb{F}_5)$ contains $5$ subgroups
   isomorphic to $A_4$ and $10$ subgroups of order $3$, and each order-$3$ subgroup lies in
   exactly $2$ subgroups isomorphic to $A_4$.

All results are proved under standard Lean axioms.

## Main declarations

* `Matrix.ProjectiveSpecialLinearGroup.natCard_alternating_fin_four_subgroups`.
* `Matrix.ProjectiveSpecialLinearGroup.natCard_order_three_subgroups_of_alternating_fin_four`.
* `Matrix.ProjectiveSpecialLinearGroup.exists_conj_eq_of_natCard_eq_three`.
* `Matrix.ProjectiveSpecialLinearGroup.natCard_order_three_subgroups_of_three_dvd_add_one`.
* `Matrix.ProjectiveSpecialLinearGroup.natCard_alternating_fin_four_containing_order_three`.
* `Matrix.ProjectiveSpecialLinearGroup.tetrahedralCount_zmod_five`.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped MatrixGroups

/-! ### 1. Local finite counting, quadratic-form, and `2 × 2` matrix helpers -/

section PrivateHelpers

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_det {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by rw [Matrix.det_fin_two]; rfl

private lemma mat2_trace {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).trace = a + d := by rw [Matrix.trace_fin_two]; rfl

private lemma pow_eq_one_of_orderOf {G : Type*} [Group G] {g : G} {n : ℕ} (h : orderOf g = n) :
    g ^ n = 1 := by
  have hp := pow_orderOf_eq_one g; rwa [h] at hp

private lemma ne_one_of_orderOf {G : Type*} [Group G] {g : G} {n : ℕ}
    (h : orderOf g = n) (hn : n ≠ 1) : g ≠ 1 :=
  fun h1 ↦ hn (by rw [h1, orderOf_one] at h; exact h.symm)

private lemma cayley_hamilton_fin_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) : A ^ 2 = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hdet; rw [sq, Matrix.trace_fin_two]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma adjugate_eq_trace_smul_sub {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate = A.trace • 1 - A := by
  rw [Matrix.trace_fin_two]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.adjugate_fin_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> ring

private lemma natCard_eq_mul_of_fiber_card {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (m : ℕ) (hfib : ∀ b : β, Nat.card {a : α // f a = b} = m) :
    Nat.card α = m * Nat.card β := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have heq : α ≃ Σ b : β, {a : α // f a = b} :=
    ⟨fun a ↦ ⟨f a, ⟨a, rfl⟩⟩, fun p ↦ p.2.val, fun _ ↦ rfl, fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl⟩
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_congr rfl fun b _ ↦ by rw [← Nat.card_eq_fintype_card, hfib b],
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

private lemma finite_subgroup_of_finite {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective

private def subgroupMapEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup G ≃ Subgroup H where
  toFun K := K.map e.toMonoidHom
  invFun K := K.map e.symm.toMonoidHom
  left_inv K := by
    ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ by rwa [← h, e.symm_apply_apply],
      fun hg ↦ ⟨e g, ⟨g, hg, rfl⟩, e.symm_apply_apply g⟩⟩
  right_inv K := by
    ext h; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, heq⟩ ↦ by rwa [← heq, e.apply_symm_apply],
      fun hh ↦ ⟨e.symm h, ⟨h, hh, rfl⟩, e.apply_symm_apply h⟩⟩

private lemma odd_and_three_le_natCard {k : Type*} [Field k] [Finite k] [NeZero (2 : k)] :
    Odd (Nat.card k) ∧ 3 ≤ Nat.card k := by
  have hnot2 : ¬ 2 ∣ Nat.card k := fun h2 ↦ by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Multiplicative k) 2 h2
    have hx_ne : Multiplicative.toAdd x ≠ 0 := fun h0 ↦
      ne_one_of_orderOf hx (by decide) (by simpa using congrArg Multiplicative.ofAdd h0)
    have hadd : Multiplicative.toAdd x + Multiplicative.toAdd x = 0 := by
      simpa [sq] using congrArg Multiplicative.toAdd (pow_eq_one_of_orderOf hx)
    exact (mul_ne_zero (NeZero.ne 2) hx_ne) (by rw [two_mul]; exact hadd)
  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp fun h ↦ hnot2 (even_iff_two_dvd.mp h)
  have hgt1 : 1 < Nat.card k := Finite.one_lt_card
  exact ⟨⟨m, hm⟩, by omega⟩

end PrivateHelpers

/-! ### 2. Hurwitz quaternion bijection and tetrahedral (`A_4`) subgroup count -/

namespace Matrix.ProjectiveSpecialLinearGroup

section TetrahedralCount

private lemma mk_neg_eq {k : Type*} [Field k] (A : SL(2, k)) :
    ((-A : SL(2, k)) : PSL(2, k)) = (A : PSL(2, k)) :=
  mk_eq_mk_iff.mpr (Or.inr (neg_neg A).symm)

private lemma mk_eq_one_of_eq_smul_one {k : Type*} [Field k] {M : SL(2, k)} {c : k}
    (h : (M : Matrix (Fin 2) (Fin 2) k) = c • (1 : Matrix (Fin 2) (Fin 2) k)) :
    (M : PSL(2, k)) = 1 := by
  have hc2 : c ^ 2 = 1 := by
    have hdet := M.det_coe
    rw [h, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet; exact hdet
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · have : M = 1 := Subtype.ext (by rw [h, one_smul]; rfl); rw [this, QuotientGroup.mk_one]
  · have : M = -1 := Subtype.ext (by rw [h, neg_one_smul]; rfl)
    rw [this, mk_neg_eq, QuotientGroup.mk_one]

private lemma sq_eq_neg_one_of_trace_zero {k : Type*} [Field k] (A : SL(2, k))
    (htr : (A : Matrix (Fin 2) (Fin 2) k).trace = 0) :
    (A : Matrix (Fin 2) (Fin 2) k) ^ 2 = -1 := by
  rw [cayley_hamilton_fin_two _ A.det_coe, htr, zero_smul, zero_sub]

private lemma gl_inv_mul_val {k : Type*} [Field k] (P : GL (Fin 2) k) :
    ((P⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * (P : Matrix (Fin 2) (Fin 2) k) = 1 := by
  change ((P⁻¹ * P : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = 1; rw [inv_mul_cancel]; rfl

private lemma gl_val_mul_inv {k : Type*} [Field k] (P : GL (Fin 2) k) :
    (P : Matrix (Fin 2) (Fin 2) k) * ((P⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = 1 := by
  change ((P * P⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = 1; rw [mul_inv_cancel]; rfl

private def quatCombo {k : Type*} [Field k] (A B : SL(2, k)) (c : Fin 4 → k) :
    Matrix (Fin 2) (Fin 2) k :=
  c 0 • (1 : Matrix (Fin 2) (Fin 2) k) + c 1 • (A : Matrix (Fin 2) (Fin 2) k) +
    c 2 • (B : Matrix (Fin 2) (Fin 2) k) + c 3 • ((A : Matrix (Fin 2) (Fin 2) k) * B)

private lemma quat_identities {k : Type*} [Field k] [NeZero (2 : k)] {A B : SL(2, k)}
    (hA : (A : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hB : (B : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hanti : (A : Matrix (Fin 2) (Fin 2) k) * B = -((B : Matrix (Fin 2) (Fin 2) k) * A)) :
    (A : Matrix (Fin 2) (Fin 2) k) ^ 2 = -1 ∧ (B : Matrix (Fin 2) (Fin 2) k) ^ 2 = -1 ∧
      (B : Matrix (Fin 2) (Fin 2) k) * A = -((A : Matrix (Fin 2) (Fin 2) k) * B) ∧
      ((A : Matrix (Fin 2) (Fin 2) k) * B).trace = 0 ∧
      ((A : Matrix (Fin 2) (Fin 2) k) * B) * A = B ∧
      ((A : Matrix (Fin 2) (Fin 2) k) * B) * B = -A ∧
      (B : Matrix (Fin 2) (Fin 2) k) * ((A : Matrix (Fin 2) (Fin 2) k) * B) = A ∧
      ((A : Matrix (Fin 2) (Fin 2) k) * B) * ((A : Matrix (Fin 2) (Fin 2) k) * B) = -1 ∧
      (A : Matrix (Fin 2) (Fin 2) k) * ((A : Matrix (Fin 2) (Fin 2) k) * B) = -B := by
  have hA2 := sq_eq_neg_one_of_trace_zero A hA
  have hB2 := sq_eq_neg_one_of_trace_zero B hB
  have hBA : (B : Matrix (Fin 2) (Fin 2) k) * A = -((A : Matrix (Fin 2) (Fin 2) k) * B) :=
    neg_eq_iff_eq_neg.mp hanti.symm
  have hABtr : ((A : Matrix (Fin 2) (Fin 2) k) * B).trace = 0 := by
    have htr : ((A : Matrix (Fin 2) (Fin 2) k) * B).trace =
        -((A : Matrix (Fin 2) (Fin 2) k) * B).trace := by
      calc ((A : Matrix (Fin 2) (Fin 2) k) * B).trace
          = (-((B : Matrix (Fin 2) (Fin 2) k) * A)).trace := by rw [hanti]
        _ = -((A : Matrix (Fin 2) (Fin 2) k) * B).trace := by
            rw [Matrix.trace_neg, Matrix.trace_mul_comm]
    exact (mul_eq_zero.mp (by linear_combination htr :
      (2 : k) * ((A : Matrix (Fin 2) (Fin 2) k) * B).trace = 0)).resolve_left (NeZero.ne 2)
  have hABA : ((A : Matrix (Fin 2) (Fin 2) k) * B) * A = B := by
    rw [Matrix.mul_assoc, hBA, mul_neg, ← Matrix.mul_assoc, ← sq, hA2, neg_mul, one_mul, neg_neg]
  have hABB : ((A : Matrix (Fin 2) (Fin 2) k) * B) * B = -A := by
    rw [Matrix.mul_assoc, ← sq, hB2, mul_neg, mul_one]
  have hBAB : (B : Matrix (Fin 2) (Fin 2) k) * ((A : Matrix (Fin 2) (Fin 2) k) * B) = A := by
    rw [← Matrix.mul_assoc, hBA, neg_mul, Matrix.mul_assoc, ← sq, hB2, mul_neg, mul_one, neg_neg]
  have hAB2 : ((A : Matrix (Fin 2) (Fin 2) k) * B) * ((A : Matrix (Fin 2) (Fin 2) k) * B) = -1 := by
    rw [← Matrix.mul_assoc, hABA, ← sq, hB2]
  have hAAB : (A : Matrix (Fin 2) (Fin 2) k) * ((A : Matrix (Fin 2) (Fin 2) k) * B) = -B := by
    rw [← Matrix.mul_assoc, ← sq, hA2, neg_mul, one_mul]
  exact ⟨hA2, hB2, hBA, hABtr, hABA, hABB, hBAB, hAB2, hAAB⟩

private lemma quaternion_basis_bijective {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    {A B : SL(2, k)} (hA : (A : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hB : (B : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hanti : (A : Matrix (Fin 2) (Fin 2) k) * B = -((B : Matrix (Fin 2) (Fin 2) k) * A)) :
    Function.Bijective (quatCombo A B) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  obtain ⟨hA2, hB2, hBA, hABtr, hABA, hABB, hBAB, hAB2, hAAB⟩ := quat_identities hA hB hanti
  have h1tr : (1 : Matrix (Fin 2) (Fin 2) k).trace = 2 := by simp
  have hkill (d : Fin 4 → k) (hd : quatCombo A B d = 0) : d 0 = 0 := by
    have htr : (quatCombo A B d).trace = 2 * d 0 := by
      simp only [quatCombo, Matrix.trace_add, Matrix.trace_smul, h1tr, hA, hB, hABtr,
        smul_eq_mul, mul_zero, add_zero]; ring
    exact (mul_eq_zero.mp (htr.symm.trans (by rw [hd, Matrix.trace_zero]))).resolve_left
      (NeZero.ne 2)
  have hf_zero (c : Fin 4 → k) (hc : quatCombo A B c = 0) : c = 0 := by
    have hc0 : c 0 = 0 := hkill c hc
    have hc1 : c 1 = 0 := neg_eq_zero.mp <|
      hkill (fun i ↦ match i with | 0 => -c 1 | 1 => c 0 | 2 => -c 3 | 3 => c 2) <| by
        have hmul : (A : Matrix (Fin 2) (Fin 2) k) * quatCombo A B c = 0 := by rw [hc, mul_zero]
        rw [← hmul]; simp only [quatCombo, mul_add, mul_smul_comm, mul_one, ← sq, hA2, hAAB,
          smul_neg, neg_smul]; abel
    have hc2 : c 2 = 0 := neg_eq_zero.mp <|
      hkill (fun i ↦ match i with | 0 => -c 2 | 1 => c 3 | 2 => c 0 | 3 => -c 1) <| by
        have hmul : (B : Matrix (Fin 2) (Fin 2) k) * quatCombo A B c = 0 := by rw [hc, mul_zero]
        rw [← hmul]; simp only [quatCombo, mul_add, mul_smul_comm, mul_one, ← sq, hB2, hBA, hBAB,
          smul_neg, neg_smul]; abel
    have hc3 : c 3 = 0 := neg_eq_zero.mp <|
      hkill (fun i ↦ match i with | 0 => -c 3 | 1 => -c 2 | 2 => c 1 | 3 => c 0) <| by
        have hmul : ((A : Matrix (Fin 2) (Fin 2) k) * B) * quatCombo A B c = 0 := by
          rw [hc, mul_zero]
        rw [← hmul]; simp only [quatCombo, mul_add, mul_smul_comm, mul_one, hABA, hABB, hAB2,
          smul_neg, neg_smul]; abel
    ext i; fin_cases i <;> assumption
  refine (Fintype.bijective_iff_injective_and_card (quatCombo A B)).mpr ⟨fun c d hcd ↦ ?_, ?_⟩
  · refine sub_eq_zero.mp (hf_zero (c - d) ?_)
    have : quatCombo A B (c - d) = quatCombo A B c - quatCombo A B d := by
      simp only [quatCombo, Pi.sub_apply, sub_smul]; abel
    rw [this, hcd, sub_self]
  · change Fintype.card (Fin 4 → k) = Fintype.card (Fin 2 → Fin 2 → k)
    simp only [Fintype.card_fun, Fintype.card_fin]; ring

private lemma centralizer_kleinFour_eq_self {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    {A B : SL(2, k)} (hA : (A : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hB : (B : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hanti : (A : Matrix (Fin 2) (Fin 2) k) * B = -((B : Matrix (Fin 2) (Fin 2) k) * A))
    {M : SL(2, k)} (hMA : Commute (M : PSL(2, k)) (A : PSL(2, k)))
    (hMB : Commute (M : PSL(2, k)) (B : PSL(2, k))) :
    (M : PSL(2, k)) ∈ ({1, (A : PSL(2, k)), (B : PSL(2, k)),
      (A : PSL(2, k)) * (B : PSL(2, k))} : Set PSL(2, k)) := by
  obtain ⟨hA2, hB2, hBA, _, hABA, hABB, hBAB, _, hAAB⟩ := quat_identities hA hB hanti
  have hbij := quaternion_basis_bijective hA hB hanti
  obtain ⟨c, hc⟩ := hbij.2 (M : Matrix (Fin 2) (Fin 2) k)
  have hconjA : (A : Matrix (Fin 2) (Fin 2) k) * M * (-A) =
      quatCombo A B (fun i ↦ match i with | 0 => c 0 | 1 => c 1 | 2 => -c 2 | 3 => -c 3) := by
    rw [← hc]; simp only [quatCombo, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_neg,
      neg_mul, mul_one, one_mul, ← sq, hA2, hBA, hABA, hAAB, smul_neg, neg_smul, neg_neg]; abel
  have hconjB : (B : Matrix (Fin 2) (Fin 2) k) * M * (-B) =
      quatCombo A B (fun i ↦ match i with | 0 => c 0 | 1 => -c 1 | 2 => c 2 | 3 => -c 3) := by
    rw [← hc]; simp only [quatCombo, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_neg,
      neg_mul, mul_one, one_mul, ← sq, hB2, hBA, hBAB, hABB, smul_neg, neg_smul, neg_neg]; abel
  have hsign (X : SL(2, k)) (hX2 : (X : Matrix (Fin 2) (Fin 2) k) ^ 2 = -1)
      (hMX : Commute (M : PSL(2, k)) (X : PSL(2, k))) :
      (X : Matrix (Fin 2) (Fin 2) k) * M * (-X) = M ∨
        (X : Matrix (Fin 2) (Fin 2) k) * M * (-X) = -M := by
    have hq : ((M * X : SL(2, k)) : PSL(2, k)) = ((X * M : SL(2, k)) : PSL(2, k)) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]; exact hMX
    rcases mk_eq_mk_iff.mp hq.symm with h | h
    · left
      have hm : (X : Matrix (Fin 2) (Fin 2) k) * M = (M : Matrix (Fin 2) (Fin 2) k) * X :=
        (congrArg (fun Z : SL(2, k) ↦ (Z : Matrix (Fin 2) (Fin 2) k)) h).symm
      rw [hm, mul_neg, Matrix.mul_assoc, ← sq, hX2, mul_neg, mul_one, neg_neg]
    · right
      have hm : (X : Matrix (Fin 2) (Fin 2) k) * M = -((M : Matrix (Fin 2) (Fin 2) k) * X) := by
        have hv := congrArg (fun Z : SL(2, k) ↦ (Z : Matrix (Fin 2) (Fin 2) k)) h
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg] at hv
        exact neg_eq_iff_eq_neg.mp hv.symm
      rw [hm, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc, ← sq, hX2, mul_neg, mul_one]
  have hkill (x : k) (hx : x = -x) : x = 0 :=
    (mul_eq_zero.mp (by linear_combination hx : (2 : k) * x = 0)).resolve_left (NeZero.ne 2)
  have hneg_c : -quatCombo A B c = quatCombo A B (fun i ↦ -c i) := by
    simp only [quatCombo, neg_add, neg_smul]
  have hA_cond : (c 2 = 0 ∧ c 3 = 0) ∨ (c 0 = 0 ∧ c 1 = 0) := by
    rcases hsign A hA2 hMA with h | h
    · left; have hEq := hbij.1 (hconjA.symm.trans (h.trans hc.symm))
      exact ⟨hkill (c 2) (congrFun hEq 2).symm, hkill (c 3) (congrFun hEq 3).symm⟩
    · right; have hEq := hbij.1 (hconjA.symm.trans (h.trans (by rw [← hc, hneg_c])))
      exact ⟨hkill (c 0) (congrFun hEq 0), hkill (c 1) (congrFun hEq 1)⟩
  have hB_cond : (c 1 = 0 ∧ c 3 = 0) ∨ (c 0 = 0 ∧ c 2 = 0) := by
    rcases hsign B hB2 hMB with h | h
    · left; have hEq := hbij.1 (hconjB.symm.trans (h.trans hc.symm))
      exact ⟨hkill (c 1) (congrFun hEq 1).symm, hkill (c 3) (congrFun hEq 3).symm⟩
    · right; have hEq := hbij.1 (hconjB.symm.trans (h.trans (by rw [← hc, hneg_c])))
      exact ⟨hkill (c 0) (congrFun hEq 0), hkill (c 2) (congrFun hEq 2)⟩
  have hsc (s : k) (X : SL(2, k))
      (hs : (M : Matrix (Fin 2) (Fin 2) k) = s • (X : Matrix (Fin 2) (Fin 2) k)) :
      (M : PSL(2, k)) = (X : PSL(2, k)) := by
    have h1 : ((M * X⁻¹ : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = s • 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, hs, smul_mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hmk := mk_eq_one_of_eq_smul_one h1
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at hmk; exact hmk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  dsimp only [quatCombo] at hc
  rcases hA_cond with ⟨hc2, hc3⟩ | ⟨hc0, hc1⟩ <;> rcases hB_cond with ⟨hc1', hc3'⟩ | ⟨hc0', hc2'⟩
  · left; simp only [hc1', hc2, hc3, zero_smul, add_zero] at hc
    rw [hsc (c 0) 1 hc.symm, QuotientGroup.mk_one]
  · right; left; simp only [hc0', hc2, hc3, zero_smul, add_zero, zero_add] at hc
    exact hsc (c 1) A hc.symm
  · right; right; left; simp only [hc0, hc1, hc3', zero_smul, add_zero, zero_add] at hc
    exact hsc (c 2) B hc.symm
  · right; right; right; simp only [hc0, hc1, hc2', zero_smul, add_zero, zero_add] at hc
    rw [← QuotientGroup.mk_mul]; exact hsc (c 3) (A * B) hc.symm

private lemma exists_hurwitz_cycle {k : Type*} [Field k] [NeZero (2 : k)]
    {A B : SL(2, k)} (hA : (A : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hB : (B : Matrix (Fin 2) (Fin 2) k).trace = 0)
    (hanti : (A : Matrix (Fin 2) (Fin 2) k) * B = -((B : Matrix (Fin 2) (Fin 2) k) * A)) :
    ∃ t : PSL(2, k), t ^ 3 = 1 ∧
      t * (A : PSL(2, k)) * t⁻¹ = (B : PSL(2, k)) ∧
      t * (B : PSL(2, k)) * t⁻¹ = (A : PSL(2, k)) * (B : PSL(2, k)) := by
  have h2ne : (2 : k) ≠ 0 := NeZero.ne 2
  obtain ⟨hA2, hB2, hBA, hABtr, hABA, hABB, hBAB, hAB2, hAAB⟩ := quat_identities hA hB hanti
  have hA2' : (A : Matrix (Fin 2) (Fin 2) k) * A = -1 := by rw [← sq]; exact hA2
  have hB2' : (B : Matrix (Fin 2) (Fin 2) k) * B = -1 := by rw [← sq]; exact hB2
  let S : Matrix (Fin 2) (Fin 2) k :=
    1 + (A : Matrix (Fin 2) (Fin 2) k) + (B : Matrix (Fin 2) (Fin 2) k) +
      (A : Matrix (Fin 2) (Fin 2) k) * B
  have hStr : S.trace = 2 := by
    simp only [S, Matrix.trace_add, hA, hB, hABtr, add_zero]; simp
  have hS2 : S ^ 2 = (2 : k) • S - (4 : k) • (1 : Matrix (Fin 2) (Fin 2) k) := by
    rw [sq]; dsimp only [S]
    simp only [add_mul, mul_add, one_mul, mul_one, hA2', hB2', hBA, hABA, hABB, hBAB, hAB2, hAAB]
    ext r j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hSdet : S.det = 4 := by
    have hmul := Matrix.mul_adjugate S
    rw [adjugate_eq_trace_smul_sub, hStr, mul_sub, mul_smul_comm, mul_one, ← sq, hS2] at hmul
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) hmul
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      mul_one] at h00
    linear_combination -h00
  let T : SL(2, k) :=
    ⟨(2 : k)⁻¹ • S, by rw [Matrix.det_smul, Fintype.card_fin, hSdet]; field_simp [h2ne]; ring⟩
  have hT3 : T ^ 3 = -1 := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_pow]
    have hS3 : S ^ 3 = (-8 : k) • (1 : Matrix (Fin 2) (Fin 2) k) := by
      calc S ^ 3 = S * ((2 : k) • S - (4 : k) • 1) := by rw [pow_succ', hS2]
        _ = (2 : k) • ((2 : k) • S - (4 : k) • 1) - (4 : k) • S := by
            rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← sq, hS2]
        _ = (-8 : k) • 1 := by
            ext r j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    change ((2 : k)⁻¹ • S) ^ 3 = -1
    rw [smul_pow, hS3, smul_smul,
      show (2 : k)⁻¹ ^ 3 * (-8 : k) = -1 by field_simp [h2ne]; ring, neg_one_smul]
  have hTA : (T : Matrix (Fin 2) (Fin 2) k) * A = (B : Matrix (Fin 2) (Fin 2) k) * T := by
    change ((2 : k)⁻¹ • S) * A = B * ((2 : k)⁻¹ • S)
    rw [smul_mul_assoc, mul_smul_comm]; congr 1; dsimp only [S]
    simp only [add_mul, mul_add, one_mul, mul_one, hA2', hB2', hBA, hABA, hBAB]; abel
  have hTB : (T : Matrix (Fin 2) (Fin 2) k) * B = ((A : Matrix (Fin 2) (Fin 2) k) * B) * T := by
    change ((2 : k)⁻¹ • S) * B = (A * B) * ((2 : k)⁻¹ • S)
    rw [smul_mul_assoc, mul_smul_comm]; congr 1; dsimp only [S]
    simp only [add_mul, mul_add, one_mul, mul_one, hB2', hABA, hABB, hAB2]; abel
  refine ⟨(T : PSL(2, k)), by rw [← QuotientGroup.mk_pow, hT3, mk_neg_eq, QuotientGroup.mk_one],
    ?_, ?_⟩
  · rw [mul_inv_eq_iff_eq_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact congrArg QuotientGroup.mk (Subtype.ext hTA)
  · rw [mul_inv_eq_iff_eq_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul]
    exact congrArg QuotientGroup.mk (Subtype.ext hTB)

private lemma mulEquiv_alt4_of_card_twelve_nonnormal_order_three {H : Type*} [Group H] [Finite H]
    (hcard : Nat.card H = 12) {t x : H} (ht_ord : orderOf t = 3)
    (hnot : x⁻¹ * t * x ∉ Subgroup.zpowers t) :
    Nonempty (H ≃* alternatingGroup (Fin 4)) := by
  let T₀ : Subgroup H := Subgroup.zpowers t
  have hquot_card : Nat.card (H ⧸ T₀) = 4 := by
    have hlag := T₀.card_mul_index
    rw [Nat.card_zpowers, ht_ord, hcard, Subgroup.index_eq_card] at hlag; omega
  let q₀ : H ⧸ T₀ := QuotientGroup.mk (1 : H)
  have horb_univ : MulAction.orbit H q₀ = Set.univ := MulAction.orbit_eq_univ H q₀
  have horb_card : Nat.card (MulAction.orbit H q₀) = 4 := by
    rw [horb_univ, Nat.card_congr (Equiv.Set.univ _), hquot_card]
  refine Equiv.Perm.mulEquiv_alternating_fin_four_of_card_twelve_orbit_four hcard horb_card ?_
  intro g hg1
  by_contra hgt2; push Not at hgt2
  let e4 : MulAction.orbit H q₀ ≃ Fin 4 := Finite.equivFinOfCardEq horb_card
  let σ : Equiv.Perm (Fin 4) := e4.permCongr (MulAction.toPermHom H _ g)
  let S : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 ↦ σ i = i)
  have hfix_card : 3 ≤ S.card := by
    classical
    let _ : Fintype (MulAction.orbit H q₀) := Fintype.ofFinite _
    have heq : MulAction.fixedBy (MulAction.orbit H q₀) g ≃ {i : Fin 4 // σ i = i} :=
      ⟨fun ⟨q, hq⟩ ↦ ⟨e4 q, by
          simp only [σ, Equiv.permCongr_apply, e4.symm_apply_apply]
          exact congrArg e4 hq⟩,
       fun ⟨i, hi⟩ ↦ ⟨e4.symm i, by
         have := congrArg e4.symm hi; simpa [σ, Equiv.permCongr_apply] using this⟩,
       fun ⟨q, _⟩ ↦ Subtype.ext (e4.symm_apply_apply q),
       fun ⟨i, _⟩ ↦ Subtype.ext (e4.apply_symm_apply i)⟩
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype] at hgt2
    change 2 < S.card at hgt2; omega
  have hσ1 : σ = 1 := by
    by_contra hne1
    obtain ⟨a, ha⟩ : ∃ a : Fin 4, σ a ≠ a := by by_contra! hall; exact hne1 (Equiv.ext hall)
    have hba : σ (σ a) ≠ σ a := fun h ↦ ha (σ.injective h)
    have hdisj : Disjoint S {a, σ a} := Finset.disjoint_right.mpr fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [S, ha, hba]
    have hle : (S ∪ {a, σ a}).card ≤ 4 := by simpa using Finset.card_le_univ (S ∪ {a, σ a})
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair ha.symm] at hle; omega
  have hconj_mem (h : H) : h⁻¹ * g * h ∈ T₀ := by
    have hperm1 : MulAction.toPermHom H (MulAction.orbit H q₀) g = 1 :=
      e4.permCongrHom.injective (hσ1.trans (map_one e4.permCongrHom).symm)
    have hq : (h : H ⧸ T₀) ∈ MulAction.orbit H q₀ := by rw [horb_univ]; trivial
    have hfix : ((g * h : H) : H ⧸ T₀) = (h : H ⧸ T₀) :=
      congrArg Subtype.val (Equiv.congr_fun hperm1 ⟨(h : H ⧸ T₀), hq⟩)
    simpa [mul_assoc] using QuotientGroup.eq.mp hfix.symm
  have hg_pow : g = t ∨ g = t ^ 2 := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (by simpa using hconj_mem 1 : g ∈ T₀)
    have hmod : t ^ m = t ^ (m % (3 : ℤ)) := by rw [← zpow_mod_orderOf, ht_ord]; rfl
    rw [hmod] at hm
    have hlt := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 3)
    have hnn := Int.emod_nonneg m (by decide : (3 : ℤ) ≠ 0)
    rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h0 | h1 | h2
    · rw [h0, zpow_zero] at hm; exact absurd hm.symm hg1
    · rw [h1, zpow_one] at hm; exact Or.inl hm.symm
    · rw [h2] at hm; exact Or.inr (by simpa using hm.symm)
  rcases hg_pow with rfl | rfl
  · exact hnot (hconj_mem x)
  · have hsq := T₀.mul_mem (hconj_mem x) (hconj_mem x)
    have h4 : (x⁻¹ * t ^ 2 * x) * (x⁻¹ * t ^ 2 * x) = x⁻¹ * t * x := by
      calc (x⁻¹ * t ^ 2 * x) * (x⁻¹ * t ^ 2 * x) = x⁻¹ * (t ^ 3 * t) * x := by group
        _ = x⁻¹ * t * x := by rw [pow_eq_one_of_orderOf ht_ord, one_mul]
    exact hnot (h4 ▸ hsq)

private lemma not_mem_zpowers_of_hurwitz_action {G : Type*} [Group G] {x y t : G}
    (hx_ord : orderOf x = 2) (hy_ord : orderOf y = 2) (hxy_comm : Commute x y)
    (ht_ord : orderOf t = 3) (htxy : t * (x * y) * t⁻¹ = x) :
    x⁻¹ * t * x ∉ Subgroup.zpowers t := by
  have hx2 : x * x = 1 := by rw [← sq]; exact pow_eq_one_of_orderOf hx_ord
  have hy2 : y * y = 1 := by rw [← sq]; exact pow_eq_one_of_orderOf hy_ord
  have hy1 : y ≠ 1 := ne_one_of_orderOf hy_ord (by decide)
  have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx2
  have hxy_t : t⁻¹ * x * t = x * y := by
    calc t⁻¹ * x * t = t⁻¹ * (t * (x * y) * t⁻¹) * t := by rw [htxy]
      _ = x * y := by group
  have hconj_eq : x⁻¹ * t * x = t * y := by
    calc x⁻¹ * t * x = t * (t⁻¹ * x * t) * x := by rw [hx_inv]; group
      _ = t * (y * x) * x := by rw [hxy_t, hxy_comm.eq]
      _ = t * (y * (x * x)) := by group
      _ = t * y := by rw [hx2, mul_one]
  intro hmem
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hmod : t ^ m = t ^ (m % (3 : ℤ)) := by rw [← zpow_mod_orderOf, ht_ord]; rfl
  have hval : t ^ (m % (3 : ℤ)) = t * y := hmod.symm.trans (hm.trans hconj_eq)
  have hlt := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 3)
  have hnn := Int.emod_nonneg m (by decide : (3 : ℤ) ≠ 0)
  rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h0 | h1 | h2
  · rw [h0, zpow_zero] at hval
    have : t = y := by rw [← mul_one t, ← hy2, ← mul_assoc, ← hval, one_mul]
    rw [this, hy_ord] at ht_ord; omega
  · rw [h1, zpow_one] at hval
    exact hy1 (mul_left_cancel (hval.symm.trans (mul_one t).symm))
  · rw [h2] at hval
    have : t = y := by simpa [sq] using hval
    rw [this, hy_ord] at ht_ord; omega

private lemma exists_normalizer_hom_of_kleinFour {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    (V : Subgroup PSL(2, k)) (hV : Nonempty (V ≃* DihedralGroup 2)) :
    ∃ (φ : Subgroup.normalizer (V : Set PSL(2, k)) →* Equiv.Perm (Fin 3))
      (t : Subgroup.normalizer (V : Set PSL(2, k))) (x : PSL(2, k)),
      φ.ker = V.subgroupOf (Subgroup.normalizer (V : Set PSL(2, k))) ∧
      φ t = Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      orderOf (t : PSL(2, k)) = 3 ∧
      x ∈ V ∧
      x⁻¹ * (t : PSL(2, k)) * x ∉ Subgroup.zpowers (t : PSL(2, k)) := by
  obtain ⟨eV⟩ := hV
  set x : PSL(2, k) := (eV.symm (.sr 0) : PSL(2, k))
  set y : PSL(2, k) := (eV.symm (.sr 1) : PSL(2, k))
  have hx_ord : orderOf x = 2 := by
    rw [Subgroup.orderOf_coe, eV.symm.orderOf_eq]; exact orderOf_eq_prime (by decide) (by decide)
  have hy_ord : orderOf y = 2 := by
    rw [Subgroup.orderOf_coe, eV.symm.orderOf_eq]; exact orderOf_eq_prime (by decide) (by decide)
  have hxy_ne : x ≠ y := fun h ↦ by have := eV.symm.injective (Subtype.ext h); cases this
  have hxy_comm : Commute x y := by
    change x * y = y * x
    exact congrArg (fun z : V ↦ (z : PSL(2, k)))
      (show eV.symm (.sr 0) * eV.symm (.sr 1) = eV.symm (.sr 1) * eV.symm (.sr 0) by
        rw [← map_mul, ← map_mul]; rfl)
  have hVcard : Nat.card V = 4 := by rw [Nat.card_congr eV.toEquiv, DihedralGroup.nat_card]
  have hV_eq_cl : Subgroup.closure ({x, y} : Set PSL(2, k)) = V := by
    obtain ⟨⟨eK⟩, _⟩ := Subgroup.kleinFour_of_commuting_involutions hx_ord hy_ord hxy_ne hxy_comm
    refine Subgroup.eq_of_le_of_card_ge
      (by
        rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact (eV.symm _).property
        · exact (eV.symm _).property)
      (by rw [Nat.card_congr eK.toEquiv, DihedralGroup.nat_card, hVcard])
  have hV_car : (V : Set PSL(2, k)) = {1, x, y, x * y} :=
    hV_eq_cl ▸ (Subgroup.kleinFour_of_commuting_involutions hx_ord hy_ord hxy_ne hxy_comm).2
  have hxV : x ∈ V := by rw [← SetLike.mem_coe, hV_car]; simp
  have hyV : y ∈ V := by rw [← SetLike.mem_coe, hV_car]; simp
  have hxyV : x * y ∈ V := by rw [← SetLike.mem_coe, hV_car]; simp
  have hx1 : x ≠ 1 := ne_one_of_orderOf hx_ord (by decide)
  have hy1 : y ≠ 1 := ne_one_of_orderOf hy_ord (by decide)
  have hy2 : y * y = 1 := by rw [← sq]; exact pow_eq_one_of_orderOf hy_ord
  have hxy1 : x * y ≠ 1 := fun h1 ↦ hxy_ne (by rw [← mul_one x, ← hy2, ← mul_assoc, h1, one_mul])
  have hxyx : x * y ≠ x := fun h ↦ hy1 (mul_left_cancel (h.trans (mul_one x).symm))
  have hxyy : x * y ≠ y := fun h ↦ hx1 (mul_right_cancel (h.trans (one_mul y).symm))
  obtain ⟨A, hAx⟩ := QuotientGroup.mk_surjective x
  obtain ⟨B, hBy⟩ := QuotientGroup.mk_surjective y
  have hAtr := (orderOf_mk_eq_two_iff_trace_eq_zero A).mp (hAx.symm ▸ hx_ord)
  have hBtr := (orderOf_mk_eq_two_iff_trace_eq_zero B).mp (hBy.symm ▸ hy_ord)
  have hanti :=
    (anticommute_iff_ne_and_commute hAtr hBtr).mpr (by rw [hAx, hBy]; exact ⟨hxy_ne, hxy_comm⟩)
  obtain ⟨t, ht3, htx', hty'⟩ := exists_hurwitz_cycle hAtr hBtr hanti
  have htx : t * x * t⁻¹ = y := by rwa [← hAx, ← hBy]
  have hty : t * y * t⁻¹ = x * y := by rwa [← hAx, ← hBy]
  have htxy : t * (x * y) * t⁻¹ = x := by
    calc t * (x * y) * t⁻¹ = (t * x * t⁻¹) * (t * y * t⁻¹) := by group
      _ = y * x * y := by rw [htx, hty, mul_assoc]
      _ = x := by rw [hxy_comm.eq.symm, mul_assoc, hy2, mul_one]
  have ht_ord : orderOf t = 3 := orderOf_eq_prime ht3 fun h1 ↦
    hxy_ne (by rw [h1, one_mul, inv_one, mul_one] at htx; exact htx)
  set N := Subgroup.normalizer (V : Set PSL(2, k))
  have htN : t ∈ N := by
    have hstep (v : PSL(2, k)) (hv : v ∈ V) : t * v * t⁻¹ ∈ V := by
      rcases (hV_car ▸ hv : v ∈ ({1, x, y, x * y} : Set PSL(2, k))) with rfl | rfl | rfl | rfl
      · simp
      · rwa [htx]
      · rwa [hty]
      · rwa [htxy]
    rw [Subgroup.mem_normalizer_iff]; intro g
    refine ⟨hstep g, fun h ↦ ?_⟩
    have h3 := hstep _ (hstep _ h)
    rwa [show t * (t * (t * g * t⁻¹) * t⁻¹) * t⁻¹ = g by
      calc t * (t * (t * g * t⁻¹) * t⁻¹) * t⁻¹ = t ^ 3 * g * (t ^ 3)⁻¹ := by
            simp only [pow_succ, pow_zero, one_mul]; group
        _ = g := by rw [ht3]; group] at h3
  classical
  let e3 : Fin 3 ≃ {v : V // v ≠ 1} :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨⟨x, hxV⟩, fun h ↦ hx1 (congrArg Subtype.val h)⟩
        | 1 => ⟨⟨y, hyV⟩, fun h ↦ hy1 (congrArg Subtype.val h)⟩
        | 2 => ⟨⟨x * y, hxyV⟩, fun h ↦ hxy1 (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨v, _⟩, _⟩ ↦ if v = x then 0 else if v = y then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hxy_ne.symm, hxyx, hxyy]
      right_inv := fun ⟨⟨v, hv⟩, hv1⟩ ↦ by
        rcases (hV_car ▸ hv : v ∈ ({1, x, y, x * y} : Set PSL(2, k))) with rfl | rfl | rfl | rfl
        · exact absurd rfl hv1
        · simp
        · simp [hxy_ne.symm]
        · simp [hxyx, hxyy] }
  let conjV : N →* Equiv.Perm {v : V // v ≠ 1} :=
    { toFun := fun n ↦
        { toFun := fun ⟨v, hv1⟩ ↦
            ⟨⟨n.val * v.val * n.val⁻¹,
                (Subgroup.mem_normalizer_iff.mp n.property v.val).mp v.property⟩,
             fun h1 ↦ hv1 (Subtype.ext <| by
               have h1' : n.val * v.val * n.val⁻¹ = 1 := congrArg Subtype.val h1
               calc v.val = n.val⁻¹ * (n.val * v.val * n.val⁻¹) * n.val := by group
                 _ = 1 := by rw [h1']; group)⟩
          invFun := fun ⟨v, hv1⟩ ↦
            ⟨⟨n.val⁻¹ * v.val * n.val,
              by simpa using (Subgroup.mem_normalizer_iff.mp
                  (N.inv_mem n.property) v.val).mp v.property⟩,
             fun h1 ↦ hv1 (Subtype.ext <| by
               have h1' : n.val⁻¹ * v.val * n.val = 1 := congrArg Subtype.val h1
               calc v.val = n.val * (n.val⁻¹ * v.val * n.val) * n.val⁻¹ := by group
                 _ = 1 := by rw [h1']; group)⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by group))
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (by group)) }
      map_one' := Equiv.ext fun ⟨⟨v, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext <| by
        change (1 : PSL(2, k)) * v * (1 : PSL(2, k))⁻¹ = v; group)
      map_mul' := fun m n ↦ Equiv.ext fun ⟨⟨v, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext <| by
        change (m.val * n.val) * v * (m.val * n.val)⁻¹ =
            m.val * (n.val * v * n.val⁻¹) * m.val⁻¹; group) }
  let φ : N →* Equiv.Perm (Fin 3) := e3.symm.permCongrHom.toMonoidHom.comp conjV
  have hker : φ.ker = V.subgroupOf N := by
    ext ⟨n, hn⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φ, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom]
    refine ⟨fun hφ1 ↦ ?_, fun hnV ↦ ?_⟩
    · have hconj1 : conjV ⟨n, hn⟩ = 1 := e3.symm.permCongrHom.injective (hφ1.trans (map_one _).symm)
      have hnx : n * x * n⁻¹ = x :=
        congrArg (fun p : {v : V // v ≠ 1} ↦ (p.val : PSL(2, k))) (Equiv.congr_fun hconj1 (e3 0))
      have hny : n * y * n⁻¹ = y :=
        congrArg (fun p : {v : V // v ≠ 1} ↦ (p.val : PSL(2, k))) (Equiv.congr_fun hconj1 (e3 1))
      obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective n
      have hmem := centralizer_kleinFour_eq_self (M := M) hAtr hBtr hanti
        (by rw [hAx]; exact mul_inv_eq_iff_eq_mul.mp hnx)
        (by rw [hBy]; exact mul_inv_eq_iff_eq_mul.mp hny)
      rw [hAx, hBy] at hmem; rw [← SetLike.mem_coe, hV_car]; exact hmem
    · rw [← map_one e3.symm.permCongrHom]; congr 1; ext ⟨⟨v, hv⟩, _⟩
      have hcomm_nv : n * v = v * n := congrArg (fun z : V ↦ (z : PSL(2, k)))
        (show (⟨n, hnV⟩ : V) * ⟨v, hv⟩ = ⟨v, hv⟩ * ⟨n, hnV⟩ by
          apply eV.injective; rw [map_mul, map_mul]
          rcases eV ⟨n, hnV⟩ with i | i <;> rcases eV ⟨v, hv⟩ with j | j <;>
            fin_cases i <;> fin_cases j <;> rfl)
      change n * v * n⁻¹ = v; rw [hcomm_nv, mul_inv_cancel_right]
  have hφt : φ ⟨t, htN⟩ = Equiv.swap 0 1 * Equiv.swap 1 2 := Equiv.ext fun i ↦ e3.injective <| by
    rw [show e3 (φ ⟨t, htN⟩ i) = conjV ⟨t, htN⟩ (e3 i) by simp [φ, Equiv.permCongr_apply]]
    fin_cases i <;> apply Subtype.ext <;> apply Subtype.ext
    · exact htx
    · exact hty
    · exact htxy
  exact ⟨φ, ⟨t, htN⟩, x, hker, hφt, ht_ord, hxV,
    not_mem_zpowers_of_hurwitz_action hx_ord hy_ord hxy_comm ht_ord htxy⟩

private lemma alternating_fin_four_of_normalizer_hom {k : Type*} [Field k] [Finite k]
    {V : Subgroup PSL(2, k)} (hVcard : Nat.card V = 4)
    (φ : Subgroup.normalizer (V : Set PSL(2, k)) →* Equiv.Perm (Fin 3))
    (t : Subgroup.normalizer (V : Set PSL(2, k))) {x : PSL(2, k)}
    (hker : φ.ker = V.subgroupOf (Subgroup.normalizer (V : Set PSL(2, k))))
    (hφt : φ t = Equiv.swap 0 1 * Equiv.swap 1 2)
    (ht_ord : orderOf (t : PSL(2, k)) = 3) (hxV : x ∈ V)
    (hnot : x⁻¹ * (t : PSL(2, k)) * x ∉ Subgroup.zpowers (t : PSL(2, k))) :
    let N := Subgroup.normalizer (V : Set PSL(2, k))
    let H := ((alternatingGroup (Fin 3)).comap φ).map N.subtype
    V ≤ H ∧ Nat.card H = 12 ∧ Nonempty (H ≃* alternatingGroup (Fin 4)) := by
  let N := Subgroup.normalizer (V : Set PSL(2, k))
  let H₀ : Subgroup N := (alternatingGroup (Fin 3)).comap φ
  let H : Subgroup PSL(2, k) := H₀.map N.subtype
  have hVN : V ≤ N := Subgroup.le_normalizer
  have hker_card : Nat.card φ.ker = 4 := by
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVN).toEquiv, hVcard]
  have hφt_alt : φ t ∈ alternatingGroup (Fin 3) := by
    rw [hφt]; change Equiv.Perm.sign _ = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]; rfl
  have hV_le_H : V ≤ H := fun v hv ↦ ⟨⟨v, hVN hv⟩, by
    change φ ⟨v, hVN hv⟩ ∈ alternatingGroup (Fin 3)
    rw [MonoidHom.mem_ker.mp (hker.symm ▸ hv : (⟨v, hVN hv⟩ : N) ∈ φ.ker)]
    exact Subgroup.one_mem _, rfl⟩
  have ht_mem_H : (t : PSL(2, k)) ∈ H := ⟨t, hφt_alt, rfl⟩
  let ψ : H₀ →* alternatingGroup (Fin 3) := (φ.comp H₀.subtype).codRestrict _ (fun a ↦ a.property)
  have hcard_alt3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hψ_surj : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top]
    let σ₀ : alternatingGroup (Fin 3) := ψ ⟨t, hφt_alt⟩
    have hσ₀_val : (σ₀ : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 * Equiv.swap 1 2 := hφt
    have hσ₀_ord : orderOf σ₀ = 3 := orderOf_eq_prime
      (Subtype.ext (Equiv.ext fun i ↦ by
        rw [Subgroup.coe_pow, Subgroup.coe_one, hσ₀_val]; fin_cases i <;> decide))
      (fun h1 ↦ by
        have := congrArg (fun s : alternatingGroup (Fin 3) ↦ s.val 0) h1
        rw [hσ₀_val] at this; revert this; decide)
    have hge : 3 ≤ Nat.card ψ.range := calc
      3 = Nat.card (Subgroup.zpowers σ₀) := by rw [Nat.card_zpowers, hσ₀_ord]
      _ ≤ Nat.card ψ.range := Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr ⟨_, rfl⟩)
    exact Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hcard_alt3]; exact hge)
  have hH_card : Nat.card H = 12 := by
    have hψ_ker : Nat.card ψ.ker = 4 := by
      have heq : ψ.ker ≃ φ.ker :=
        ⟨fun ⟨⟨a, _⟩, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩,
         fun ⟨a, ha⟩ ↦ ⟨⟨a, by
           change φ a ∈ alternatingGroup (Fin 3)
           rw [MonoidHom.mem_ker.mp ha]; exact Subgroup.one_mem _⟩,
           Subtype.ext ha⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr heq, hker_card]
    have hH₀_card : Nat.card H₀ = 12 := by
      have hq := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
      have hlag := ψ.ker.card_mul_index
      rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv, hψ_ker, hcard_alt3] at hlag; omega
    have heq : H₀ ≃ H :=
        Equiv.ofBijective (fun a : H₀ ↦ (⟨a.val.val, ⟨a.val, a.property, rfl⟩⟩ : H))
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : H → PSL(2, k)) h)),
       fun ⟨_, a, ha, rfl⟩ ↦ ⟨⟨a, ha⟩, rfl⟩⟩
    rw [← Nat.card_congr heq, hH₀_card]
  have hH_iso : Nonempty (H ≃* alternatingGroup (Fin 4)) := by
    refine mulEquiv_alt4_of_card_twelve_nonnormal_order_three hH_card
      (t := ⟨t.val, ht_mem_H⟩) (x := ⟨x, hV_le_H hxV⟩)
      (by rw [← Subgroup.orderOf_coe]; exact ht_ord) ?_
    intro hmem
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    exact hnot (Subgroup.mem_zpowers_iff.mpr ⟨m, by
      simpa [Subgroup.coe_zpow, Subgroup.coe_mul, Subgroup.coe_inv] using
        congrArg (Subtype.val : H → PSL(2, k)) hm⟩)
  exact ⟨hV_le_H, hH_card, hH_iso⟩

private lemma eq_of_le_alternating_fin_four_of_normalizer_hom {k : Type*} [Field k] [Finite k]
    {V : Subgroup PSL(2, k)} (hVcard : Nat.card V = 4)
    (φ : Subgroup.normalizer (V : Set PSL(2, k)) →* Equiv.Perm (Fin 3))
    (hker : φ.ker = V.subgroupOf (Subgroup.normalizer (V : Set PSL(2, k))))
    (hH_card : Nat.card (((alternatingGroup (Fin 3)).comap φ).map
      (Subgroup.normalizer (V : Set PSL(2, k))).subtype) = 12)
    {A' : Subgroup PSL(2, k)} (hV_le_A' : V ≤ A')
    (hA' : Nonempty (A' ≃* alternatingGroup (Fin 4))) :
    A' = ((alternatingGroup (Fin 3)).comap φ).map
      (Subgroup.normalizer (V : Set PSL(2, k))).subtype := by
  let N := Subgroup.normalizer (V : Set PSL(2, k))
  obtain ⟨eA'⟩ := hA'
  have hVN : V ≤ N := Subgroup.le_normalizer
  have hker_card : Nat.card φ.ker = 4 := by
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVN).toEquiv, hVcard]
  have hA'_card : Nat.card A' = 12 := by
    rw [Nat.card_congr eA'.toEquiv, nat_card_alternatingGroup, Nat.card_fin]; decide
  have hVA'_norm : (V.subgroupOf A').Normal := by
    obtain ⟨K, hK_norm, _, _, hK_uniq⟩ :=
      Subgroup.existsUnique_kleinFour_of_mulEquiv_alternating_fin_four ⟨eA'⟩
    have hcard_sub : Nat.card (V.subgroupOf A') = 4 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hV_le_A').toEquiv, hVcard]
    exact (hK_uniq _ hcard_sub) ▸ hK_norm
  have hA'_le_N : A' ≤ N := Subgroup.le_normalizer_of_normal_subgroupOf hV_le_A'
  let A₀ : Subgroup N := A'.subgroupOf N
  have hA₀_card : Nat.card A₀ = 12 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA'_le_N).toEquiv, hA'_card]
  have hker_le : φ.ker ≤ A₀ := by rw [hker]; intro a ha; exact hV_le_A' ha
  have hmap_card : Nat.card (A₀.map φ) = 3 := by
    let ρ : A₀ →* (φ.comp A₀.subtype).range := (φ.comp A₀.subtype).rangeRestrict
    have hρ_ker : Nat.card ρ.ker = 4 := by
      have heq : ρ.ker ≃ φ.ker :=
        ⟨fun ⟨⟨a, _⟩, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩,
         fun ⟨a, ha⟩ ↦ ⟨⟨a, hker_le ha⟩, Subtype.ext ha⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr heq, hker_card]
    have hq := QuotientGroup.quotientKerEquivOfSurjective ρ
      (φ.comp A₀.subtype).rangeRestrict_surjective
    have hlag := ρ.ker.card_mul_index
    rw [Subgroup.index_eq_card, Nat.card_congr hq.toEquiv, hρ_ker, hA₀_card] at hlag
    have hrange_eq : (φ.comp A₀.subtype).range = A₀.map φ := by
      ext σ; simp [Subgroup.mem_map]; rfl
    rw [hrange_eq] at hlag; omega
  have hidx2 : (A₀.map φ).index = 2 := by
    have hlag := (A₀.map φ).card_mul_index
    rw [hmap_card, Nat.card_perm, Nat.card_fin, show Nat.factorial 3 = 6 by decide] at hlag; omega
  have hmap_eq : A₀.map φ = alternatingGroup (Fin 3) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx2
  exact Subgroup.eq_of_le_of_card_ge
    (fun a ha ↦ ⟨⟨a, hA'_le_N ha⟩, hmap_eq ▸ Subgroup.mem_map_of_mem φ ha, rfl⟩)
    (by rw [hA'_card, hH_card])

private lemma exists_unique_alternating_fin_four_of_kleinFour {k : Type*} [Field k] [Finite k]
    [NeZero (2 : k)] (V : Subgroup PSL(2, k)) (hV : Nonempty (V ≃* DihedralGroup 2)) :
    ∃! H : Subgroup PSL(2, k), V ≤ H ∧ Nonempty (H ≃* alternatingGroup (Fin 4)) := by
  have hVcard : Nat.card V = 4 := by
    obtain ⟨eV⟩ := hV; rw [Nat.card_congr eV.toEquiv, DihedralGroup.nat_card]
  obtain ⟨φ, t, x, hker, hφt, ht_ord, hxV, hnot⟩ := exists_normalizer_hom_of_kleinFour V hV
  obtain ⟨hV_le_H, hH_card, hH_iso⟩ :=
    alternating_fin_four_of_normalizer_hom hVcard φ t hker hφt ht_ord hxV hnot
  exact ⟨_, ⟨hV_le_H, hH_iso⟩, fun A' ⟨hV_le_A', hA'⟩ ↦
    eq_of_le_alternating_fin_four_of_normalizer_hom hVcard φ hker hH_card hV_le_A' hA'⟩

private lemma exists_unique_kleinFour_of_alternating_fin_four {k : Type*} [Field k]
    (A : Subgroup PSL(2, k)) (hA : Nonempty (A ≃* alternatingGroup (Fin 4))) :
    ∃! V : Subgroup PSL(2, k), V ≤ A ∧ Nonempty (V ≃* DihedralGroup 2) := by
  obtain ⟨V₀, _, ⟨eD⟩, _, hV₀_uniq⟩ :=
    Subgroup.existsUnique_kleinFour_of_mulEquiv_alternating_fin_four hA
  let V : Subgroup PSL(2, k) := V₀.map A.subtype
  have hV_iso : Nonempty (V ≃* DihedralGroup 2) := by
    let ι : V₀ →* V := (A.subtype.comp V₀.subtype).codRestrict V (fun x ↦ ⟨x.val, x.property, rfl⟩)
    have hι_bij : Function.Bijective ι :=
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : V → PSL(2, k)) h)),
       fun ⟨_, a, ha, rfl⟩ ↦ ⟨⟨a, ha⟩, rfl⟩⟩
    exact ⟨(MulEquiv.ofBijective ι hι_bij).symm.trans eD⟩
  refine ⟨V, ⟨fun _ ⟨a, _, h⟩ ↦ h ▸ a.property, hV_iso⟩, ?_⟩
  rintro W ⟨hW_le, ⟨eW⟩⟩
  have hW_card : Nat.card (W.subgroupOf A) = 4 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hW_le).toEquiv,
      Nat.card_congr eW.toEquiv, DihedralGroup.nat_card]
  have hEq : W.subgroupOf A = V₀ := hV₀_uniq _ hW_card
  ext g
  refine ⟨fun hg ↦ ⟨⟨g, hW_le hg⟩, hEq ▸ hg, rfl⟩, ?_⟩
  rintro ⟨a, ha, rfl⟩
  change a ∈ W.subgroupOf A; rwa [hEq]

/-- **Tetrahedral (`A_4`) subgroup count in `PSL(2, k)`.** Over any finite field `k` of odd
characteristic, the number of subgroups of `PSL(2, k)` isomorphic to `alternatingGroup (Fin 4)`
equals `Nat.card k * (Nat.card k ^ 2 - 1) / 24`. -/
theorem natCard_alternating_fin_four_subgroups {k : Type*} [Field k] [Finite k] [NeZero (2 : k)] :
    Nat.card {A : Subgroup PSL(2, k) // Nonempty (A ≃* alternatingGroup (Fin 4))} =
      Nat.card k * (Nat.card k ^ 2 - 1) / 24 := by
  have heq : {A : Subgroup PSL(2, k) // Nonempty (A ≃* alternatingGroup (Fin 4))} ≃
      {V : Subgroup PSL(2, k) // Nonempty (V ≃* DihedralGroup 2)} :=
    { toFun := fun ⟨A, hA⟩ ↦
        let h := exists_unique_kleinFour_of_alternating_fin_four A hA; ⟨h.choose, h.choose_spec.1.2⟩
      invFun := fun ⟨V, hV⟩ ↦
        let h := exists_unique_alternating_fin_four_of_kleinFour V hV; ⟨h.choose, h.choose_spec.1.2⟩
      left_inv := fun ⟨A, hA⟩ ↦ by
        dsimp only
        have h1 := exists_unique_kleinFour_of_alternating_fin_four A hA
        have h2 := exists_unique_alternating_fin_four_of_kleinFour h1.choose h1.choose_spec.1.2
        exact Subtype.ext (h2.choose_spec.2 A ⟨h1.choose_spec.1.1, hA⟩).symm
      right_inv := fun ⟨V, hV⟩ ↦ by
        dsimp only
        have h1 := exists_unique_alternating_fin_four_of_kleinFour V hV
        have h2 := exists_unique_kleinFour_of_alternating_fin_four h1.choose h1.choose_spec.1.2
        exact Subtype.ext (h2.choose_spec.2 V ⟨h1.choose_spec.1.1, hV⟩).symm }
  rw [Nat.card_congr heq, natCard_kleinFour_subgroups]

end TetrahedralCount

/-! ### 3. Order-`3` subgroups, conjugacy, and incidences `C_3 ≤ A_4` -/

section OrderThreeAndIncidence

/-- Every subgroup `A ≤ PSL(2, k)` isomorphic to `alternatingGroup (Fin 4)` contains exactly `4`
subgroups `C ≤ A` of cardinality `3`. -/
theorem natCard_order_three_subgroups_of_alternating_fin_four {k : Type*} [CommRing k]
    {A : Subgroup PSL(2, k)} (hA : Nonempty (A ≃* alternatingGroup (Fin 4))) :
    Nat.card {C : Subgroup PSL(2, k) // C ≤ A ∧ Nat.card C = 3} = 4 := by
  have heq : {C : Subgroup PSL(2, k) // C ≤ A ∧ Nat.card C = 3} ≃
      {C : Subgroup A // Nat.card C = 3} :=
    { toFun := fun ⟨C, hCA, hC⟩ ↦
        ⟨C.subgroupOf A, by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCA).toEquiv, hC]⟩
      invFun := fun ⟨K, hK⟩ ↦
        ⟨K.map A.subtype, fun _ ⟨x, _, h⟩ ↦ h ▸ x.property, by
          have he : K ≃ K.map A.subtype :=
            Equiv.ofBijective (fun x : K ↦
                (⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩ : K.map A.subtype))
              ⟨fun _ _ h ↦
                 Subtype.ext (Subtype.ext (congrArg (Subtype.val : K.map A.subtype → PSL(2, k)) h)),
               fun ⟨_, a, ha, rfl⟩ ↦ ⟨⟨a, ha⟩, rfl⟩⟩
          rw [← Nat.card_congr he, hK]⟩
      left_inv := fun ⟨C, hCA, _⟩ ↦ Subtype.ext <| by
        ext g; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
        exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hg ↦ ⟨⟨g, hCA hg⟩, hg, rfl⟩⟩
      right_inv := fun ⟨K, _⟩ ↦ Subtype.ext <| by
        ext a; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
        exact ⟨fun ⟨b, hb, h⟩ ↦ (Subtype.ext h : b = a) ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩ }
  rw [Nat.card_congr heq]
  exact Subgroup.natCard_order_three_subgroups_of_mulEquiv_alternating_fin_four hA

private lemma three_ne_zero_and_poly_ne_zero {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    (h3 : 3 ∣ Nat.card k + 1) : (3 : k) ≠ 0 ∧ ∀ a : k, a ^ 2 + a + 1 ≠ 0 := by
  have h3ne : (3 : k) ≠ 0 := fun h30 ↦ by
    have h1 : addOrderOf (1 : k) = 3 := (addOrderOf_eq_iff (by decide)).mpr
      ⟨by simpa using h30, fun m hm0 hm3 ↦ by
        interval_cases m
        · simp
        · simpa using (NeZero.ne 2 : (2 : k) ≠ 0)⟩
    obtain ⟨a, ha⟩ := h1 ▸ addOrderOf_dvd_natCard (1 : k)
    obtain ⟨b, hb⟩ := h3; omega
  refine ⟨h3ne, fun a ha ↦ ?_⟩
  have ha3 : a ^ 3 = 1 := by linear_combination (a - 1) * ha
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at ha3; exact zero_ne_one ha3
  have ha1 : a ≠ 1 := fun h1 ↦ h3ne (by rw [h1] at ha; linear_combination ha)
  let u : kˣ := Units.mk0 a ha0
  have hord : orderOf u = 3 :=
    orderOf_eq_prime (Units.ext (by simpa [u] using ha3)) (fun h ↦ ha1 (congrArg Units.val h))
  have hdvd : 3 ∣ Nat.card k - 1 := by
    classical
    let _ : Fintype k := Fintype.ofFinite k
    have h := orderOf_dvd_natCard u
    rwa [hord, Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card] at h
  have hge3 := (odd_and_three_le_natCard (k := k)).2
  obtain ⟨c, hc⟩ := hdvd; obtain ⟨d, hd⟩ := h3; omega

private lemma orderOf_mk_eq_three_of_trace_neg_one {k : Type*} [Field k] (h3ne : (3 : k) ≠ 0)
    (M : SL(2, k)) (htr : (M : Matrix (Fin 2) (Fin 2) k).trace = -1) :
    orderOf (M : PSL(2, k)) = 3 := by
  have hch := cayley_hamilton_fin_two (M : Matrix (Fin 2) (Fin 2) k) M.det_coe
  rw [htr, neg_one_smul] at hch
  have hM3 : M ^ 3 = 1 := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_pow]
    calc (M : Matrix (Fin 2) (Fin 2) k) ^ 3
        = (M : Matrix (Fin 2) (Fin 2) k) * (-M - 1) := by rw [pow_succ', hch]
      _ = -(-(M : Matrix (Fin 2) (Fin 2) k) - 1) - M := by rw [mul_sub, mul_neg, mul_one, ← sq, hch]
      _ = 1 := by abel
  refine orderOf_eq_prime (by rw [← QuotientGroup.mk_pow, hM3, QuotientGroup.mk_one]) fun h1 ↦ ?_
  rw [← QuotientGroup.mk_one, mk_eq_mk_iff] at h1
  rcases h1 with hM1 | hMm1
  · have htr2 : (M : Matrix (Fin 2) (Fin 2) k).trace = 2 := by rw [← hM1]; simp
    exact h3ne (by linear_combination htr2.symm.trans htr)
  · have htr2 : (M : Matrix (Fin 2) (Fin 2) k).trace = -2 := by
      have : M = -1 := by rw [← neg_neg M, hMm1]
      rw [this]; simp
    exact one_ne_zero (by linear_combination -(htr2.symm.trans htr))

private lemma exists_unique_trace_neg_one_of_orderOf_three {k : Type*} [Field k] [NeZero (2 : k)]
    {g : PSL(2, k)} (hg : orderOf g = 3) :
    ∃! M : SL(2, k), (M : PSL(2, k)) = g ∧ (M : Matrix (Fin 2) (Fin 2) k).trace = -1 := by
  have hg_ne1 : g ≠ 1 := ne_one_of_orderOf hg (by decide)
  have hg3 : g ^ 3 = 1 := pow_eq_one_of_orderOf hg
  obtain ⟨M₀, rfl⟩ := QuotientGroup.mk_surjective g
  have hM₀3 : M₀ ^ 3 = 1 ∨ M₀ ^ 3 = -1 := by
    rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_one, mk_eq_mk_iff] at hg3
    exact hg3.imp Eq.symm (fun h ↦ by rw [← neg_neg (M₀ ^ 3), ← h])
  obtain ⟨M, hMg, hM3⟩ : ∃ M : SL(2, k), (M : PSL(2, k)) = (M₀ : PSL(2, k)) ∧ M ^ 3 = 1 := by
    rcases hM₀3 with h1 | hm1
    · exact ⟨M₀, rfl, h1⟩
    · refine ⟨-M₀, mk_neg_eq M₀, Subtype.ext ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_neg,
        Odd.neg_pow (by decide : Odd 3)]
      have hm1' := congrArg (fun X : SL(2, k) ↦ (X : Matrix (Fin 2) (Fin 2) k)) hm1
      rw [Matrix.SpecialLinearGroup.coe_pow] at hm1'; rw [hm1']; simp
  set t := (M : Matrix (Fin 2) (Fin 2) k).trace
  have hch := cayley_hamilton_fin_two (M : Matrix (Fin 2) (Fin 2) k) M.det_coe
  have hM3' : (M : Matrix (Fin 2) (Fin 2) k) ^ 3 = 1 := by
    simpa [Matrix.SpecialLinearGroup.coe_pow] using
      congrArg (fun X : SL(2, k) ↦ (X : Matrix (Fin 2) (Fin 2) k)) hM3
  have hlin : ((t + 1) * (t - 1)) • (M : Matrix (Fin 2) (Fin 2) k) =
      (t + 1) • (1 : Matrix (Fin 2) (Fin 2) k) := by
    have hcalc : (M : Matrix (Fin 2) (Fin 2) k) ^ 3 =
        (t ^ 2 - 1) • (M : Matrix (Fin 2) (Fin 2) k) - t • 1 := by
      calc (M : Matrix (Fin 2) (Fin 2) k) ^ 3
          = (M : Matrix (Fin 2) (Fin 2) k) * (t • M - 1) := by rw [pow_succ', hch]
        _ = t • (t • (M : Matrix (Fin 2) (Fin 2) k) - 1) - M := by
            rw [mul_sub, mul_smul_comm, mul_one, ← sq, hch]
        _ = (t ^ 2 - 1) • (M : Matrix (Fin 2) (Fin 2) k) - t • 1 := by
            ext r j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hM3'] at hcalc; ext r j
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) k ↦ X r j) hcalc
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢; linear_combination -h
  have ht : (M : Matrix (Fin 2) (Fin 2) k).trace = -1 := by
    by_contra htn
    have ht1 : t + 1 ≠ 0 := fun h0 ↦ htn (eq_neg_of_add_eq_zero_left h0)
    have hcancel : (t - 1) • (M : Matrix (Fin 2) (Fin 2) k) = 1 :=
      smul_right_injective _ ht1 (show (t + 1) • ((t - 1) • (M : Matrix (Fin 2) (Fin 2) k)) =
        (t + 1) • 1 by rw [smul_smul]; exact hlin)
    have htm1 : t - 1 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hcancel
      exact zero_ne_one (congrArg (fun X : Matrix (Fin 2) (Fin 2) k ↦ X 0 0) hcancel)
    exact hg_ne1 <| hMg ▸ mk_eq_one_of_eq_smul_one (c := (t - 1)⁻¹) <| by
      rw [← hcancel, smul_smul, inv_mul_cancel₀ htm1, one_smul]
  refine ⟨M, ⟨hMg, ht⟩, fun M' ⟨hM'g, hM'tr⟩ ↦ ?_⟩
  rcases mk_eq_mk_iff.mp (hM'g.trans hMg.symm) with hEq | hNeg
  · exact hEq.symm
  · exfalso
    have htr_neg : (M' : Matrix (Fin 2) (Fin 2) k).trace = 1 := by
      have : M' = -M := by rw [← neg_neg M', ← hNeg]
      rw [this, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, ht, neg_neg]
    exact NeZero.ne (2 : k) (by linear_combination htr_neg.symm.trans hM'tr)

/-- **Conjugacy of order-`3` subgroups in `PSL(2, k)`.** Over any finite field `k` of odd
characteristic with `3 ∣ Nat.card k + 1`, any two subgroups of `PSL(2, k)` of cardinality `3`
are conjugate in `PSL(2, k)`. -/
theorem exists_conj_eq_of_natCard_eq_three {k : Type*} [Field k] [Finite k] [NeZero (2 : k)]
    (h3 : 3 ∣ Nat.card k + 1) {C₁ C₂ : Subgroup PSL(2, k)}
    (hC₁ : Nat.card C₁ = 3) (hC₂ : Nat.card C₂ = 3) :
    ∃ σ : PSL(2, k), C₁.map (MulAut.conj σ).toMonoidHom = C₂ := by
  obtain ⟨h3ne, hpoly⟩ := three_ne_zero_and_poly_ne_zero h3
  let C₀ : SL(2, k) := ⟨mat2 0 (-1) 1 (-1), by rw [mat2_det]; ring⟩
  have hconj_to_C₀ (M : SL(2, k)) (hMtr : (M : Matrix (Fin 2) (Fin 2) k).trace = -1) :
      ∃ Q : SL(2, k), Q * M * Q⁻¹ = C₀ := by
    have h11 : M 1 1 = -1 - M 0 0 := by rw [Matrix.trace_fin_two] at hMtr; linear_combination hMtr
    have hdet := M.det_coe; rw [Matrix.det_fin_two, h11] at hdet
    have hM10 : M 1 0 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, sub_zero] at hdet; exact hpoly (M 0 0) (by linear_combination -hdet)
    let Pmat := mat2 1 (M 0 0) 0 (M 1 0)
    have hPdet : Pmat.det = M 1 0 := by rw [mat2_det]; ring
    have hMP : (M : Matrix (Fin 2) (Fin 2) k) * Pmat = Pmat * (C₀ : Matrix (Fin 2) (Fin 2) k) := by
      ext r j; fin_cases r <;> fin_cases j <;>
        simp [Pmat, C₀, mat2, Matrix.mul_apply, Fin.sum_univ_two, h11]
      · linear_combination -hdet
      · ring
    obtain ⟨u, v, huv⟩ := FiniteField.exists_sq_add_mul_sq (k := k) h3ne (M 1 0)
    let Rmat : Matrix (Fin 2) (Fin 2) k := (u + v) • 1 + (2 * v) • (C₀ : Matrix (Fin 2) (Fin 2) k)
    have hRdet : Rmat.det = M 1 0 := by
      rw [Matrix.det_fin_two]; simp [Rmat, C₀, mat2]; linear_combination huv
    have hRC₀ :
        Rmat * (C₀ : Matrix (Fin 2) (Fin 2) k) = (C₀ : Matrix (Fin 2) (Fin 2) k) * Rmat := by
      simp only [Rmat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    let Pgl : GL (Fin 2) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat (hPdet.symm ▸ hM10)
    have hPinv_mul : ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * Pmat = 1 :=
      gl_inv_mul_val Pgl
    have hmul_Pinv : Pmat * ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) = 1 :=
      gl_val_mul_inv Pgl
    let Qmat := Rmat * ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)
    have hQdet : Qmat.det = 1 := by
      have h1 : M 1 0 * ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k).det = 1 := by
        rw [← hPdet, ← Matrix.det_mul, hmul_Pinv, Matrix.det_one]
      rw [Matrix.det_mul, hRdet, eq_inv_of_mul_eq_one_right h1, mul_inv_cancel₀ hM10]
    refine ⟨⟨Qmat, hQdet⟩, mul_inv_eq_iff_eq_mul.mpr (Subtype.ext ?_)⟩
    change Qmat * (M : Matrix (Fin 2) (Fin 2) k) = (C₀ : Matrix (Fin 2) (Fin 2) k) * Qmat
    have hPinvM : ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * M =
        (C₀ : Matrix (Fin 2) (Fin 2) k) * ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) := by
      calc ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * M
          = ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * ((M : Matrix (Fin 2) (Fin 2) k) *
              Pmat) * ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) := by
            simp only [Matrix.mul_assoc, hmul_Pinv, Matrix.mul_one]
        _ = ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) * Pmat *
              (C₀ * ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)) := by
            rw [hMP]; simp only [Matrix.mul_assoc]
        _ = C₀ * ((Pgl⁻¹ : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) := by
            rw [hPinv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, hPinvM, ← Matrix.mul_assoc, hRC₀, Matrix.mul_assoc]
  have hgen (C : Subgroup PSL(2, k)) (hC : Nat.card C = 3) :
      ∃ g : PSL(2, k), orderOf g = 3 ∧ C = Subgroup.zpowers g := by
    have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by rw [hC]; decide)
    obtain ⟨x, hx1⟩ := exists_ne (1 : C)
    have hx_ord : orderOf (x : PSL(2, k)) = 3 := by
      rw [Subgroup.orderOf_coe]
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ (hC ▸ orderOf_dvd_natCard x) with h1 | h3'
      · exact absurd (orderOf_eq_one_iff.mp h1) hx1
      · exact h3'
    exact ⟨x.val, hx_ord, (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x.property)
      (by rw [Nat.card_zpowers, hx_ord, hC])).symm⟩
  obtain ⟨g₁, hg₁, hC₁_eq⟩ := hgen C₁ hC₁
  obtain ⟨g₂, hg₂, hC₂_eq⟩ := hgen C₂ hC₂
  obtain ⟨M₁, ⟨hM₁g, hM₁tr⟩, _⟩ := exists_unique_trace_neg_one_of_orderOf_three hg₁
  obtain ⟨M₂, ⟨hM₂g, hM₂tr⟩, _⟩ := exists_unique_trace_neg_one_of_orderOf_three hg₂
  obtain ⟨Q₁, hQ₁⟩ := hconj_to_C₀ M₁ hM₁tr
  obtain ⟨Q₂, hQ₂⟩ := hconj_to_C₀ M₂ hM₂tr
  have hQ_conj : (Q₂⁻¹ * Q₁) * M₁ * (Q₂⁻¹ * Q₁)⁻¹ = M₂ := by
    calc (Q₂⁻¹ * Q₁) * M₁ * (Q₂⁻¹ * Q₁)⁻¹ = Q₂⁻¹ * (Q₁ * M₁ * Q₁⁻¹) * Q₂ := by group
      _ = M₂ := by rw [hQ₁, ← hQ₂]; group
  refine ⟨((Q₂⁻¹ * Q₁ : SL(2, k)) : PSL(2, k)), ?_⟩
  rw [hC₁_eq, hC₂_eq, MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  congr 1
  rw [← hM₁g, ← hM₂g, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    hQ_conj]

/-- **Order-`3` subgroup count in `PSL(2, k)` when `3 ∣ q + 1`.** Over any finite field `k` of odd
characteristic with `3 ∣ Nat.card k + 1`, the number of subgroups of `PSL(2, k)` of cardinality
`3` equals `Nat.card k * (Nat.card k - 1) / 2`. -/
theorem natCard_order_three_subgroups_of_three_dvd_add_one {k : Type*} [Field k] [Finite k]
    [NeZero (2 : k)] (h3 : 3 ∣ Nat.card k + 1) :
    Nat.card {C : Subgroup PSL(2, k) // Nat.card C = 3} =
      Nat.card k * (Nat.card k - 1) / 2 := by
  obtain ⟨h3ne, hpoly⟩ := three_ne_zero_and_poly_ne_zero h3
  have htwo := Subgroup.natCard_orderOf_three_eq_two_mul (G := PSL(2, k))
  let S := {M : SL(2, k) // (M : Matrix (Fin 2) (Fin 2) k).trace = -1}
  have heq₁ : S ≃ {g : PSL(2, k) // orderOf g = 3} :=
    { toFun := fun ⟨M, htr⟩ ↦ ⟨(M : PSL(2, k)), orderOf_mk_eq_three_of_trace_neg_one h3ne M htr⟩
      invFun := fun ⟨g, hg⟩ ↦
        let h := exists_unique_trace_neg_one_of_orderOf_three hg; ⟨h.choose, h.choose_spec.1.2⟩
      left_inv := fun ⟨M, htr⟩ ↦ by
        dsimp only
        have h := exists_unique_trace_neg_one_of_orderOf_three
          (orderOf_mk_eq_three_of_trace_neg_one h3ne M htr)
        exact Subtype.ext (h.choose_spec.2 M ⟨rfl, htr⟩).symm
      right_inv := fun ⟨g, hg⟩ ↦
        Subtype.ext (exists_unique_trace_neg_one_of_orderOf_three hg).choose_spec.1.1 }
  have hM01 (M : SL(2, k)) (htr : (M : Matrix (Fin 2) (Fin 2) k).trace = -1) : M 0 1 ≠ 0 := by
    intro h0
    have h11 : M 1 1 = -1 - M 0 0 := by rw [Matrix.trace_fin_two] at htr; linear_combination htr
    have hdet := M.det_coe; rw [Matrix.det_fin_two, h11, h0, zero_mul, sub_zero] at hdet
    exact hpoly (M 0 0) (by linear_combination -hdet)
  have heq₂ : S ≃ k × kˣ :=
    { toFun := fun ⟨M, htr⟩ ↦ (M 0 0, Units.mk0 _ (hM01 M htr))
      invFun := fun (a, b) ↦
        ⟨⟨mat2 a b.val (-(a ^ 2 + a + 1) * b.val⁻¹) (-1 - a), by
          rw [mat2_det]; field_simp [b.ne_zero]; ring⟩, by rw [mat2_trace]; ring⟩
      left_inv := fun ⟨M, htr⟩ ↦ by
        have h11 : M 1 1 = -1 - M 0 0 := by rw [Matrix.trace_fin_two] at htr; linear_combination htr
        have hdet := M.det_coe; rw [Matrix.det_fin_two, h11] at hdet
        have h10 : -((M 0 0) ^ 2 + M 0 0 + 1) * (M 0 1)⁻¹ = M 1 0 := by
          field_simp [hM01 M htr]; linear_combination hdet
        apply Subtype.ext; apply Subtype.ext; ext r j
        fin_cases r <;> fin_cases j
        · rfl
        · rfl
        · exact h10
        · exact h11.symm
      right_inv := fun _ ↦ Prod.ext rfl (Units.ext rfl) }
  have hS_card : Nat.card {g : PSL(2, k) // orderOf g = 3} = Nat.card k * (Nat.card k - 1) := by
    classical
    let _ : Fintype k := Fintype.ofFinite k
    rw [← Nat.card_congr heq₁, Nat.card_congr heq₂, Nat.card_prod,
      Nat.card_eq_fintype_card (α := kˣ), Fintype.card_units, ← Nat.card_eq_fintype_card]
  omega

/-- **Incidence count of tetrahedral (`A_4`) overgroups of an order-`3` subgroup in `PSL(2, k)`.**
Over any finite field `k` of odd characteristic with `3 ∣ Nat.card k + 1`, every subgroup
`C ≤ PSL(2, k)` of cardinality `3` is contained in exactly `(Nat.card k + 1) / 3` subgroups of
`PSL(2, k)` isomorphic to `alternatingGroup (Fin 4)`. -/
theorem natCard_alternating_fin_four_containing_order_three {k : Type*} [Field k] [Finite k]
    [NeZero (2 : k)] (h3 : 3 ∣ Nat.card k + 1) {C₀ : Subgroup PSL(2, k)}
    (hC₀ : Nat.card C₀ = 3) :
    Nat.card {A : Subgroup PSL(2, k) //
        C₀ ≤ A ∧ Nonempty (A ≃* alternatingGroup (Fin 4))} =
      (Nat.card k + 1) / 3 := by
  have _ : Finite (Subgroup PSL(2, k)) := finite_subgroup_of_finite
  let 𝒞 := {C : Subgroup PSL(2, k) // Nat.card C = 3}
  let 𝒜 := {A : Subgroup PSL(2, k) // Nonempty (A ≃* alternatingGroup (Fin 4))}
  let ℐ := {p : 𝒞 × 𝒜 // p.1.val ≤ p.2.val}
  set m := Nat.card {A : Subgroup PSL(2, k) // C₀ ≤ A ∧ Nonempty (A ≃* alternatingGroup (Fin 4))}
  have hI_A : Nat.card ℐ = 4 * Nat.card 𝒜 := by
    refine natCard_eq_mul_of_fiber_card (fun p : ℐ ↦ p.val.2) 4 fun ⟨A, hA⟩ ↦ ?_
    have heq : {p : ℐ // p.val.2 = ⟨A, hA⟩} ≃
        {C : Subgroup PSL(2, k) // C ≤ A ∧ Nat.card C = 3} :=
      { toFun := fun ⟨⟨⟨⟨C, hC⟩, ⟨A', _⟩⟩, hle⟩, hEq⟩ ↦
          have hAeq : A' = A := congrArg Subtype.val hEq
          ⟨C, hAeq ▸ hle, hC⟩
        invFun := fun ⟨C, hle, hC⟩ ↦ ⟨⟨(⟨C, hC⟩, ⟨A, hA⟩), hle⟩, rfl⟩
        left_inv := fun ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, hEq⟩ ↦ by cases hEq; rfl
        right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr heq).trans (natCard_order_three_subgroups_of_alternating_fin_four hA)
  have hI_C : Nat.card ℐ = m * Nat.card 𝒞 := by
    refine natCard_eq_mul_of_fiber_card (fun p : ℐ ↦ p.val.1) m fun ⟨C, hC⟩ ↦ ?_
    obtain ⟨σ, hσ⟩ := exists_conj_eq_of_natCard_eq_three h3 hC₀ hC
    let φ := MulAut.conj σ
    have hconj_eq : {A : Subgroup PSL(2, k) // C₀ ≤ A ∧ Nonempty (A ≃* alternatingGroup (Fin 4))} ≃
        {A : Subgroup PSL(2, k) // C ≤ A ∧ Nonempty (A ≃* alternatingGroup (Fin 4))} :=
      { toFun := fun ⟨A, hle, hA⟩ ↦
          ⟨subgroupMapEquiv φ A, hσ ▸ Subgroup.map_mono hle,
           hA.map fun eA ↦ (φ.subgroupMap A).symm.trans eA⟩
        invFun := fun ⟨A, hle, hA⟩ ↦
          ⟨(subgroupMapEquiv φ).symm A, fun g hg ↦
            ⟨φ g, hle (hσ ▸ Subgroup.mem_map_of_mem φ.toMonoidHom hg), φ.symm_apply_apply g⟩,
           hA.map fun eA ↦ (φ.symm.subgroupMap A).symm.trans eA⟩
        left_inv := fun ⟨A, _, _⟩ ↦ Subtype.ext ((subgroupMapEquiv φ).symm_apply_apply A)
        right_inv := fun ⟨A, _, _⟩ ↦ Subtype.ext ((subgroupMapEquiv φ).apply_symm_apply A) }
    have heq : {p : ℐ // p.val.1 = ⟨C, hC⟩} ≃
        {A : Subgroup PSL(2, k) // C ≤ A ∧ Nonempty (A ≃* alternatingGroup (Fin 4))} :=
      { toFun := fun ⟨⟨⟨⟨C', _⟩, ⟨A, hA⟩⟩, hle⟩, hEq⟩ ↦
          have hCeq : C' = C := congrArg Subtype.val hEq
          ⟨A, hCeq ▸ hle, hA⟩
        invFun := fun ⟨A, hle, hA⟩ ↦ ⟨⟨(⟨C, hC⟩, ⟨A, hA⟩), hle⟩, rfl⟩
        left_inv := fun ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, hEq⟩ ↦ by cases hEq; rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr (heq.trans hconj_eq.symm)]
  obtain ⟨⟨t, ht⟩, hge3⟩ := odd_and_three_le_natCard (k := k)
  have hfac : Nat.card k * (Nat.card k ^ 2 - 1) =
      (Nat.card k + 1) * (Nat.card k * (Nat.card k - 1)) := by
    zify [show 1 ≤ Nat.card k ^ 2 by nlinarith, show 1 ≤ Nat.card k by omega]; ring
  have h24_dvd : 24 ∣ Nat.card k * (Nat.card k ^ 2 - 1) := by
    have h8 : 8 ∣ Nat.card k ^ 2 - 1 := by
      have hsq4 : Nat.card k ^ 2 - 1 = 4 * (t * (t + 1)) := by
        zify [show 1 ≤ Nat.card k ^ 2 by nlinarith]; rw [ht]; push_cast; ring
      rw [hsq4]
      rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (t + 1), by rw [hr]; ring⟩
      · exact ⟨t * (r + 1), by rw [hr]; ring⟩
    obtain ⟨u, hu⟩ := h8; obtain ⟨v, hv⟩ := h3
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 8) (n := 3) (by decide)
      ⟨Nat.card k * u, by rw [hu]; ring⟩
      ⟨v * (Nat.card k * (Nat.card k - 1)), by rw [hfac, hv]; ring⟩
  have h2_dvd : 2 ∣ Nat.card k * (Nat.card k - 1) :=
    ⟨Nat.card k * t, by rw [ht]; simp only [Nat.add_sub_cancel]; ring⟩
  have hA_mul : 24 * Nat.card 𝒜 = Nat.card k * (Nat.card k ^ 2 - 1) := by
    rw [natCard_alternating_fin_four_subgroups, Nat.mul_div_cancel' h24_dvd]
  have hC_mul : 2 * Nat.card 𝒞 = Nat.card k * (Nat.card k - 1) := by
    rw [natCard_order_three_subgroups_of_three_dvd_add_one h3, Nat.mul_div_cancel' h2_dvd]
  have hprod : (3 * m) * (Nat.card k * (Nat.card k - 1)) =
      (Nat.card k + 1) * (Nat.card k * (Nat.card k - 1)) := by
    calc (3 * m) * (Nat.card k * (Nat.card k - 1))
        = 6 * (m * Nat.card 𝒞) := by rw [← hC_mul]; ring
      _ = 24 * Nat.card 𝒜 := by rw [← hI_C, hI_A]; ring
      _ = (Nat.card k + 1) * (Nat.card k * (Nat.card k - 1)) := by rw [hA_mul, hfac]
  have h3m : 3 * m = Nat.card k + 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) (by omega)) hprod
  omega

/-- Concrete verification over `ZMod 5`: `PSL(2, ZMod 5)` has `5` subgroups isomorphic to
`alternatingGroup (Fin 4)` and `10` subgroups of cardinality `3`, and every subgroup of
cardinality `3` lies in `2` subgroups isomorphic to `alternatingGroup (Fin 4)`. -/
theorem tetrahedralCount_zmod_five :
    Nat.card {A : Subgroup PSL(2, ZMod 5) // Nonempty (A ≃* alternatingGroup (Fin 4))} = 5 ∧
    Nat.card {C : Subgroup PSL(2, ZMod 5) // Nat.card C = 3} = 10 ∧
    ∀ C : Subgroup PSL(2, ZMod 5), Nat.card C = 3 →
      Nat.card {A : Subgroup PSL(2, ZMod 5) //
        C ≤ A ∧ Nonempty (A ≃* alternatingGroup (Fin 4))} = 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : NeZero (2 : ZMod 5) := ⟨by decide⟩
  have hcard5 : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  have h3 : 3 ∣ Nat.card (ZMod 5) + 1 := by rw [hcard5]; decide
  refine ⟨?_, ?_, fun C hC ↦ ?_⟩
  · rw [natCard_alternating_fin_four_subgroups, hcard5]; decide
  · rw [natCard_order_three_subgroups_of_three_dvd_add_one h3, hcard5]
  · rw [natCard_alternating_fin_four_containing_order_three h3 hC, hcard5]

end OrderThreeAndIncidence

end Matrix.ProjectiveSpecialLinearGroup
