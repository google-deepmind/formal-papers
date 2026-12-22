module

public import PaperLib.Combinatorics.Additive.WeightedZeroSum

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Permutation Invariance, `A`-Equivalence, and Extremal Davenport Sequences

This module develops equivalence of finite sequences over an `R`-module `M` with respect to a
multiplicative weight set `A ⊆ R` (`List.WeightedEquiv`) and defines `A`-extremal sequences for the
weighted Davenport constant (`Module.IsWeightedExtremal`), establishing invariance of weighted
zero-sums, weighted zero-sum subsequences, and `A`-extremality under permutations and
`A`-equivalence (Adhikari–Molla–Paul 2021).

## Main declarations

- **Permutation invariance**: `List.Perm.isWeightedZeroSum_iff`,
  `List.Perm.hasWeightedZeroSumSubseq_iff`.
- **`A`-equivalence (`List.WeightedEquiv`)**: `List.WeightedEquiv`, `List.weightedEquiv_def`,
  `List.weightedEquiv_iff`, `List.WeightedEquiv.length_eq`, `List.WeightedEquiv.refl`,
  `List.WeightedEquiv.of_perm`, `List.WeightedEquiv.symm`, `List.WeightedEquiv.trans`,
  `List.WeightedEquiv.isWeightedZeroSum_iff`, `List.WeightedEquiv.hasWeightedZeroSumSubseq_iff`.
- **`A`-extremal sequences (`Module.IsWeightedExtremal`)**: `Module.IsWeightedExtremal`,
  `Module.isWeightedExtremal_def`, `Module.isWeightedExtremal_iff`,
  `Module.IsWeightedExtremal.zero_notMem`, `Module.IsWeightedExtremal.perm`,
  `Module.WeightedEquiv.isWeightedExtremal_iff`.
- **Concrete witness**: `List.zmod5_weightedEquiv_witness`.

## References

* Santanu Mondal, Krishnendu Paul, Shameek Paul, *Zero-sum constants related to the Jacobi
  symbol*, arXiv:2111.14477 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace List

section Perm

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

private lemma exists_equiv_of_perm {α : Type*} {S T : List α} (hST : S ~ T) :
    ∃ e : Fin S.length ≃ Fin T.length, ∀ i : Fin S.length, T[e i] = S[i] := by
  induction hST with
  | nil => exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | @cons x L₁ L₂ _ ih =>
    rcases ih with ⟨e, he⟩
    let e' : Fin (x :: L₁).length ≃ Fin (x :: L₂).length :=
      { toFun := fun i ↦ Fin.cases 0 (fun j ↦ (e j).succ) i
        invFun := fun i ↦ Fin.cases 0 (fun j ↦ (e.symm j).succ) i
        left_inv := fun i ↦ by cases i using Fin.cases <;> simp
        right_inv := fun i ↦ by cases i using Fin.cases <;> simp }
    refine ⟨e', fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simpa [e'] using he j
  | swap x y L =>
    let e : Fin (y :: x :: L).length ≃ Fin (x :: y :: L).length :=
      { toFun := fun i ↦ match i with
          | ⟨0, _⟩ => ⟨1, by simp⟩
          | ⟨1, _⟩ => ⟨0, by simp⟩
          | ⟨k + 2, hk⟩ => ⟨k + 2, by simpa using hk⟩
        invFun := fun i ↦ match i with
          | ⟨0, _⟩ => ⟨1, by simp⟩
          | ⟨1, _⟩ => ⟨0, by simp⟩
          | ⟨k + 2, hk⟩ => ⟨k + 2, by simpa using hk⟩
        left_inv := fun i ↦ by rcases i with ⟨_ | _ | k, hk⟩ <;> rfl
        right_inv := fun i ↦ by rcases i with ⟨_ | _ | k, hk⟩ <;> rfl }
    refine ⟨e, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩ <;> rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

private lemma perm_isWeightedZeroSum_mp {A : Set R} {S T : List M} (hST : S ~ T)
    (hS : S.IsWeightedZeroSum A) : T.IsWeightedZeroSum A := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm hST
  rcases hS with ⟨a, ha, hsum⟩
  refine ⟨fun j ↦ a (e.symm j), fun j ↦ ha _, ?_⟩
  have hterm : ∀ j : Fin T.length, a (e.symm j) • T[j] = a (e.symm j) • S[e.symm j] := fun j ↦ by
    have h1 : T[e (e.symm j)] = S[e.symm j] := he (e.symm j)
    have h2 : T[j] = S[e.symm j] := by simpa only [Equiv.apply_symm_apply] using h1
    rw [h2]
  simp_rw [hterm]
  exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).trans hsum

/-- Permuting a sequence preserves `IsWeightedZeroSum`. -/
theorem Perm.isWeightedZeroSum_iff {A : Set R} {S T : List M} (hST : S ~ T) :
    S.IsWeightedZeroSum A ↔ T.IsWeightedZeroSum A :=
  ⟨perm_isWeightedZeroSum_mp hST, perm_isWeightedZeroSum_mp hST.symm⟩

private lemma exists_sublist_perm_of_sublist_perm {α : Type*} {S₁ S₂ T₁ : List α}
    (hperm : S₁ ~ S₂) (hsub : T₁ <+ S₁) : ∃ T₂, T₂ <+ S₂ ∧ T₁ ~ T₂ := by
  induction hperm generalizing T₁ with
  | nil =>
    obtain rfl := List.sublist_nil.mp hsub
    exact ⟨[], List.Sublist.refl [], List.Perm.refl []⟩
  | cons x _ ih =>
    cases hsub with
    | cons _ hsub' =>
      obtain ⟨T₂, hT₂, hP⟩ := ih hsub'
      exact ⟨T₂, List.Sublist.cons x hT₂, hP⟩
    | cons_cons _ hsub' =>
      obtain ⟨T₂, hT₂, hP⟩ := ih hsub'
      exact ⟨x :: T₂, List.Sublist.cons_cons x hT₂, hP.cons x⟩
  | swap x y L =>
    cases hsub with
    | cons _ hsub1 =>
      cases hsub1 with
      | cons _ hsub2 =>
        exact ⟨T₁, List.Sublist.cons x (List.Sublist.cons y hsub2), List.Perm.refl _⟩
      | cons_cons _ hsub2 =>
        exact ⟨_, List.Sublist.cons_cons x (List.Sublist.cons y hsub2), List.Perm.refl _⟩
    | cons_cons _ hsub1 =>
      cases hsub1 with
      | cons _ hsub2 =>
        exact ⟨_, List.Sublist.cons x (List.Sublist.cons_cons y hsub2), List.Perm.refl _⟩
      | cons_cons _ hsub2 =>
        exact ⟨_, List.Sublist.cons_cons x (List.Sublist.cons_cons y hsub2), List.Perm.swap _ _ _⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨T₂, hT₂, hP₁⟩ := ih₁ hsub
    obtain ⟨T₃, hT₃, hP₂⟩ := ih₂ hT₂
    exact ⟨T₃, hT₃, hP₁.trans hP₂⟩

private lemma perm_hasWeightedZeroSumSubseq_mp {A : Set R} {S T : List M} (hST : S ~ T)
    (hS : S.HasWeightedZeroSumSubseq A) : T.HasWeightedZeroSumSubseq A := by
  rcases hS with ⟨U₁, hne, hsub, hU₁⟩
  obtain ⟨U₂, hU₂sub, hP⟩ := exists_sublist_perm_of_sublist_perm hST hsub
  refine ⟨U₂, fun hnil ↦ hne ?_, hU₂sub, (Perm.isWeightedZeroSum_iff hP).mp hU₁⟩
  have hlen0 : U₁.length = 0 := by rw [hP.length_eq, hnil, List.length_nil]
  exact List.length_eq_zero_iff.mp hlen0

/-- Permuting a sequence preserves `HasWeightedZeroSumSubseq`. -/
theorem Perm.hasWeightedZeroSumSubseq_iff {A : Set R} {S T : List M} (hST : S ~ T) :
    S.HasWeightedZeroSumSubseq A ↔ T.HasWeightedZeroSumSubseq A :=
  ⟨perm_hasWeightedZeroSumSubseq_mp hST, perm_hasWeightedZeroSumSubseq_mp hST.symm⟩

end Perm

section EquivDef

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Two sequences `S` and `T` of the same length over an `R`-module `M` are **equivalent with
respect to `A`** (`List.WeightedEquiv A S T`) if there exist a bijection
`e : Fin S.length ≃ Fin T.length`, a unit `c : Rˣ`, and weights `a : Fin S.length → R` in `A`
satisfying `T[e i] = (c : R) • (a i • S[i])` for all `i`. -/
@[expose] def WeightedEquiv (A : Set R) (S T : List M) : Prop :=
  ∃ (e : Fin S.length ≃ Fin T.length) (c : Rˣ) (a : Fin S.length → R),
    (∀ i, a i ∈ A) ∧ ∀ i : Fin S.length, T[e i] = (c : R) • (a i • S[i])

theorem weightedEquiv_def (A : Set R) (S T : List M) :
    WeightedEquiv A S T =
      (∃ (e : Fin S.length ≃ Fin T.length) (c : Rˣ) (a : Fin S.length → R),
        (∀ i, a i ∈ A) ∧ ∀ i : Fin S.length, T[e i] = (c : R) • (a i • S[i])) := rfl

theorem weightedEquiv_iff {A : Set R} {S T : List M} :
    WeightedEquiv A S T ↔
      ∃ (e : Fin S.length ≃ Fin T.length) (c : Rˣ) (a : Fin S.length → R),
        (∀ i, a i ∈ A) ∧ ∀ i : Fin S.length, T[e i] = (c : R) • (a i • S[i]) := Iff.rfl

theorem WeightedEquiv.length_eq {A : Set R} {S T : List M} (h : WeightedEquiv A S T) :
    S.length = T.length := by
  rcases h with ⟨e, _⟩
  simpa using Fintype.card_congr e

theorem WeightedEquiv.refl {A : Set R} (h1 : (1 : R) ∈ A) (S : List M) :
    WeightedEquiv A S S :=
  ⟨Equiv.refl _, 1, fun _ ↦ 1, fun _ ↦ h1, fun _ ↦ by simp⟩

theorem WeightedEquiv.of_perm {A : Set R} (h1 : (1 : R) ∈ A) {S T : List M} (hST : S ~ T) :
    WeightedEquiv A S T := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm hST
  exact ⟨e, 1, fun _ ↦ 1, fun _ ↦ h1, fun i ↦ by simp [he i]⟩

end EquivDef

section EquivInvariance

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private lemma weightedEquiv_isWeightedZeroSum_fwd {A : Set R}
    (hmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) {S T : List M} (hST : WeightedEquiv A S T)
    (hT : T.IsWeightedZeroSum A) : S.IsWeightedZeroSum A := by
  rcases hST with ⟨e, c, a, ha, he⟩
  rcases hT with ⟨w, hw, hsum⟩
  refine ⟨fun i ↦ w (e i) * a i, fun i ↦ hmul _ (hw (e i)) _ (ha i), ?_⟩
  have hzero_c : (c : R) • ∑ i : Fin S.length, (w (e i) * a i) • S[i] = 0 := by
    calc
      (c : R) • ∑ i : Fin S.length, (w (e i) * a i) • S[i]
          = ∑ i : Fin S.length, (c : R) • ((w (e i) * a i) • S[i]) := Finset.smul_sum
      _ = ∑ i : Fin S.length, w (e i) • ((c : R) • (a i • S[i])) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_smul, ← mul_smul, ← mul_smul, mul_comm (c : R) (w (e i) * a i), mul_assoc,
            mul_comm (a i) (c : R), ← mul_assoc]
      _ = ∑ i : Fin S.length, w (e i) • T[e i] := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [he i]
      _ = ∑ j : Fin T.length, w j • T[j] := Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = 0 := hsum
  calc
    ∑ i : Fin S.length, (w (e i) * a i) • S[i]
        = ((c⁻¹ : Rˣ) : R) • ((c : R) • ∑ i : Fin S.length, (w (e i) * a i) • S[i]) := by
          rw [← mul_smul, Units.inv_mul, one_smul]
    _ = ((c⁻¹ : Rˣ) : R) • 0 := by rw [hzero_c]
    _ = 0 := smul_zero _

theorem WeightedEquiv.symm {A : Set R} (hinv : ∀ a ∈ A, IsUnit a ∧ ∃ b ∈ A, b * a = 1)
    {S T : List M} (hST : WeightedEquiv A S T) : WeightedEquiv A T S := by
  rcases hST with ⟨e, c, a, ha, he⟩
  choose _ b hb hba using fun i ↦ hinv (a i) (ha i)
  refine ⟨e.symm, c⁻¹, fun j ↦ b (e.symm j), fun j ↦ hb _, fun j ↦ ?_⟩
  have heq : T[j] = (c : R) • (a (e.symm j) • S[e.symm j]) := by
    simpa using he (e.symm j)
  calc
    S[e.symm j]
        = (b (e.symm j) * a (e.symm j)) • S[e.symm j] := by rw [hba, one_smul]
    _ = b (e.symm j) • (((c⁻¹ : Rˣ) : R) • ((c : R) • (a (e.symm j) • S[e.symm j]))) := by
        rw [← mul_smul ((c⁻¹ : Rˣ) : R), Units.inv_mul, one_smul, ← mul_smul]
    _ = ((c⁻¹ : Rˣ) : R) • (b (e.symm j) • T[j]) := by
        rw [← heq, ← mul_smul, ← mul_smul, mul_comm (b (e.symm j))]

theorem WeightedEquiv.trans {A : Set R} (hmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    {S T U : List M} (hST : WeightedEquiv A S T) (hTU : WeightedEquiv A T U) :
    WeightedEquiv A S U := by
  rcases hST with ⟨e₁, c₁, a₁, ha₁, he₁⟩
  rcases hTU with ⟨e₂, c₂, a₂, ha₂, he₂⟩
  refine ⟨e₁.trans e₂, c₂ * c₁, fun i ↦ a₂ (e₁ i) * a₁ i, fun i ↦ hmul _ (ha₂ _) _ (ha₁ _),
    fun i ↦ ?_⟩
  calc
    U[(e₁.trans e₂) i] = (c₂ : R) • (a₂ (e₁ i) • T[e₁ i]) := he₂ (e₁ i)
    _ = (c₂ : R) • (a₂ (e₁ i) • ((c₁ : R) • (a₁ i • S[i]))) := by rw [he₁ i]
    _ = ((c₂ * c₁ : Rˣ) : R) • ((a₂ (e₁ i) * a₁ i) • S[i]) := by
        simp only [Units.val_mul, ← mul_smul]
        ring_nf

/-- Equivalence with respect to `A` preserves `IsWeightedZeroSum`. -/
theorem WeightedEquiv.isWeightedZeroSum_iff {A : Set R}
    (hmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    (hinv : ∀ a ∈ A, IsUnit a ∧ ∃ b ∈ A, b * a = 1)
    {S T : List M} (hST : WeightedEquiv A S T) :
    S.IsWeightedZeroSum A ↔ T.IsWeightedZeroSum A :=
  ⟨weightedEquiv_isWeightedZeroSum_fwd hmul (hST.symm hinv),
   weightedEquiv_isWeightedZeroSum_fwd hmul hST⟩

private lemma forall₂_pos_scale_sublist {A : Set R} (c : Rˣ) :
    ∀ {S T U₁ : List M},
      List.Forall₂ (fun x y ↦ ∃ a ∈ A, y = (c : R) • (a • x)) S T →
      U₁ <+ S →
      ∃ U₂, U₂ <+ T ∧ List.Forall₂ (fun x y ↦ ∃ a ∈ A, y = (c : R) • (a • x)) U₁ U₂
  | [], [], _, _, hsub => by
    obtain rfl := List.sublist_nil.mp hsub
    exact ⟨[], List.Sublist.refl [], List.Forall₂.nil⟩
  | _ :: _, _ :: _, _, List.Forall₂.cons hxy hrest, hsub => by
    cases hsub with
    | cons _ hsub' =>
      obtain ⟨U₂, hU₂, hF⟩ := forall₂_pos_scale_sublist c hrest hsub'
      exact ⟨U₂, List.Sublist.cons _ hU₂, hF⟩
    | cons_cons _ hsub' =>
      obtain ⟨U₂, hU₂, hF⟩ := forall₂_pos_scale_sublist c hrest hsub'
      exact ⟨_ :: U₂, List.Sublist.cons_cons _ hU₂, List.Forall₂.cons hxy hF⟩

private lemma forall₂_getElem_of {α β : Type*} {P : α → β → Prop} :
    ∀ {L₁ : List α} {L₂ : List β}, List.Forall₂ P L₁ L₂ →
      ∀ (i : ℕ) (h₁ : i < L₁.length) (h₂ : i < L₂.length), P L₁[i] L₂[i]
  | _, _, List.Forall₂.nil, _, h₁, _ => (Nat.not_lt_zero _ h₁).elim
  | _ :: _, _ :: _, List.Forall₂.cons hxy _, 0, _, _ => hxy
  | _ :: _, _ :: _, List.Forall₂.cons _ hrest, k + 1, h₁, h₂ =>
    forall₂_getElem_of hrest k (Nat.lt_of_succ_lt_succ h₁) (Nat.lt_of_succ_lt_succ h₂)

private lemma of_forall₂_getElem {α β : Type*} {P : α → β → Prop} :
    ∀ {L₁ : List α} {L₂ : List β}, L₁.length = L₂.length →
      (∀ (i : ℕ) (h₁ : i < L₁.length) (h₂ : i < L₂.length), P L₁[i] L₂[i]) →
      List.Forall₂ P L₁ L₂
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, hlen, h =>
    List.Forall₂.cons (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (of_forall₂_getElem (Nat.succ.inj hlen) fun k h₁ h₂ ↦
        h (k + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂))

private lemma weightedEquiv_of_forall₂ {A : Set R} (c : Rˣ) :
    ∀ {U₁ U₂ : List M},
      List.Forall₂ (fun x y ↦ ∃ a ∈ A, y = (c : R) • (a • x)) U₁ U₂ →
      WeightedEquiv A U₁ U₂ := by
  intro U₁ U₂ hF
  classical
  have hlen : U₁.length = U₂.length := hF.length_eq
  have hex : ∀ i : Fin U₁.length, ∃ a ∈ A, U₂[i.cast hlen] = (c : R) • (a • U₁[i]) := fun i ↦
    forall₂_getElem_of hF i.val i.isLt (hlen ▸ i.isLt)
  choose a ha hget using hex
  exact ⟨finCongr hlen, c, a, ha, fun i ↦ by simpa using hget i⟩

private lemma weightedEquiv_hasWeightedZeroSumSubseq_mp {A : Set R}
    (hmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    (hinv : ∀ a ∈ A, IsUnit a ∧ ∃ b ∈ A, b * a = 1)
    {S T : List M} (hST : WeightedEquiv A S T)
    (hS : S.HasWeightedZeroSumSubseq A) : T.HasWeightedZeroSumSubseq A := by
  rcases hST with ⟨e, c, a, ha, he⟩
  have hlen : S.length = T.length := by simpa using Fintype.card_congr e
  let σ : Equiv.Perm (Fin S.length) := e.trans (finCongr hlen.symm)
  let S' : List M := List.ofFn fun j : Fin T.length ↦ S[e.symm j]
  have hperm : S ~ S' := by
    have h1 : List.ofFn (fun i : Fin S.length ↦ S[i]) = S := List.ofFn_getElem
    have h2 : List.ofFn (fun i : Fin S.length ↦ S[σ⁻¹ i]) ~
        List.ofFn (fun i : Fin S.length ↦ S[i]) :=
      σ⁻¹.ofFn_comp_perm (fun i : Fin S.length ↦ S[i])
    have h3 : S' = List.ofFn (fun i : Fin S.length ↦ S[σ⁻¹ i]) := by
      refine List.ext_getElem (by simp [S', hlen]) fun k hk₁ hk₂ ↦ ?_
      simp only [S', List.length_ofFn] at hk₁
      simp [S', σ, Equiv.Perm.inv_def]
    rw [h3]
    calc
      S = List.ofFn (fun i : Fin S.length ↦ S[i]) := h1.symm
      _ ~ List.ofFn (fun i : Fin S.length ↦ S[σ⁻¹ i]) := h2.symm
  obtain ⟨U₁, hU₁ne, hU₁sub, hU₁wzs⟩ := (Perm.hasWeightedZeroSumSubseq_iff hperm).mp hS
  have hF : List.Forall₂ (fun x y ↦ ∃ w ∈ A, y = (c : R) • (w • x)) S' T := by
    refine of_forall₂_getElem (by simp [S']) fun j hj₁ hj₂ ↦ ?_
    refine ⟨a (e.symm ⟨j, hj₂⟩), ha _, ?_⟩
    have hj : T[j] = (c : R) • (a (e.symm ⟨j, hj₂⟩) • S[e.symm ⟨j, hj₂⟩]) := by
      simpa using he (e.symm ⟨j, hj₂⟩)
    simpa [S'] using hj
  obtain ⟨U₂, hU₂sub, hFU⟩ := forall₂_pos_scale_sublist c hF hU₁sub
  have hU₂ne : U₂ ≠ [] := fun hnil ↦ by
    have hlen0 : U₁.length = 0 := by rw [hFU.length_eq, hnil, List.length_nil]
    exact hU₁ne (List.length_eq_zero_iff.mp hlen0)
  have hEqU : WeightedEquiv A U₁ U₂ := weightedEquiv_of_forall₂ c hFU
  exact ⟨U₂, hU₂ne, hU₂sub, (hEqU.isWeightedZeroSum_iff hmul hinv).mp hU₁wzs⟩

/-- Equivalence with respect to `A` preserves `HasWeightedZeroSumSubseq`. -/
theorem WeightedEquiv.hasWeightedZeroSumSubseq_iff {A : Set R}
    (hmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    (hinv : ∀ a ∈ A, IsUnit a ∧ ∃ b ∈ A, b * a = 1)
    {S T : List M} (hST : WeightedEquiv A S T) :
    S.HasWeightedZeroSumSubseq A ↔ T.HasWeightedZeroSumSubseq A :=
  ⟨weightedEquiv_hasWeightedZeroSumSubseq_mp hmul hinv hST,
   weightedEquiv_hasWeightedZeroSumSubseq_mp hmul hinv (hST.symm hinv)⟩

end EquivInvariance

end List

namespace Module

section ExtremalDef

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- A list `S` over an `R`-module `M` is **`A`-extremal for the Davenport constant** if it has
length `D_A(M) - 1` and admits no nonempty `A`-weighted zero-sum subsequence. -/
@[expose] def IsWeightedExtremal (A : Set R) (S : List M) : Prop :=
  S.length = weightedDavenport R M A - 1 ∧ ¬ S.HasWeightedZeroSumSubseq A

theorem isWeightedExtremal_def (A : Set R) (S : List M) :
    IsWeightedExtremal R M A S =
      (S.length = weightedDavenport R M A - 1 ∧ ¬ S.HasWeightedZeroSumSubseq A) := rfl

end ExtremalDef

section ExtremalProps

theorem isWeightedExtremal_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {A : Set R} {S : List M} :
    IsWeightedExtremal R M A S ↔
      S.length = weightedDavenport R M A - 1 ∧ ¬ S.HasWeightedZeroSumSubseq A := Iff.rfl

theorem IsWeightedExtremal.zero_notMem {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {A : Set R} (hA : A.Nonempty) {S : List M} (hS : IsWeightedExtremal R M A S) :
    (0 : M) ∉ S :=
  fun h0 ↦ hS.2 (List.hasWeightedZeroSumSubseq_of_zero_mem hA h0)

theorem IsWeightedExtremal.perm {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {A : Set R} {S T : List M} (hST : List.Perm S T) :
    IsWeightedExtremal R M A S ↔ IsWeightedExtremal R M A T := by
  simp only [isWeightedExtremal_iff, hST.length_eq, hST.hasWeightedZeroSumSubseq_iff]

theorem WeightedEquiv.isWeightedExtremal_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {A : Set R} (hmul : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    (hinv : ∀ a ∈ A, IsUnit a ∧ ∃ b ∈ A, b * a = 1)
    {S T : List M} (hST : List.WeightedEquiv A S T) :
    IsWeightedExtremal R M A S ↔ IsWeightedExtremal R M A T :=
  and_congr (by rw [hST.length_eq]) (not_congr (hST.hasWeightedZeroSumSubseq_iff hmul hinv))

end ExtremalProps

end Module

namespace List

/-- Concrete witness: `[1, 2]` and `[4, 3]` over `ZMod 5` are `{1, 4}`-equivalent via scaling by
the unit `2`, weights `[4, 1]`, and swapping coordinates. -/
theorem zmod5_weightedEquiv_witness :
    WeightedEquiv ({(1 : ZMod 5), 4} : Set (ZMod 5))
      ([1, 2] : List (ZMod 5)) ([4, 3] : List (ZMod 5)) := by
  refine ⟨Equiv.swap 0 1, ZMod.unitOfCoprime 2 (by decide), ![4, 1], fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i
    · change ([4, 3] : List (ZMod 5))[1] =
          (2 : ZMod 5) • ((![4, 1] : Fin 2 → ZMod 5) 0 • ([1, 2] : List (ZMod 5))[0])
      decide
    · change ([4, 3] : List (ZMod 5))[0] =
          (2 : ZMod 5) • ((![4, 1] : Fin 2 → ZMod 5) 1 • ([1, 2] : List (ZMod 5))[1])
      decide

end List

end
