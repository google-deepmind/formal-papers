/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PaperLib.Computability.EffectiveAlgebra.Basic

import TauCeti.Computability.Primrec.List

/-!
# Effective Finitely Supported Maps, Multivariate Polynomial Rings, and Arity-Indexed Encodings

Normalized association-list encoding of finitely supported functions `α →₀ M` (ordered by strictly
increasing `Encodable.encode` keys with nonzero values, requiring no `[DecidableEq]` or
`[LinearOrder]`), effective operations on `Finsupp` and `MvPolynomial σ R`, and uniform
`Primcodable` encodings on arity-indexed polynomial families. All results in this module are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Finsupp.ofList`, `Finsupp.normalizeList`, `Finsupp.IsNormalizedList`,
  `Finsupp.toNormalizedList`, `Finsupp.equivNormalizedList`, `Finsupp.instPrimcodable`:
  left-biased association-list evaluation, canonical strictly increasing nonzero-value
  normalization, and the induced `Primcodable (α →₀ M)` instance.
* `MvPolynomial.equivFinsupp`, `MvPolynomial.instPrimcodable`: canonical `Primcodable` encoding
  on `MvPolynomial σ R` transported from `(σ →₀ ℕ) →₀ R`.
* `MvPolynomial.finSumNatEmbed`, `MvPolynomial.IsArityVarsBounded`,
  `MvPolynomial.equivSigmaFin`, `MvPolynomial.equivSigmaFinGe`,
  `MvPolynomial.equivSigmaFinSumGe`, `MvPolynomial.instPrimcodableSigmaFin`,
  `MvPolynomial.instPrimcodableSigmaFinGe`, `MvPolynomial.instPrimcodableSigmaFinSumGe`:
  bounded-variable embedding into `ℕ × MvPolynomial ℕ R` and scoped `Primcodable` encodings for
  arity-indexed sigma families.

## Main results

* `Finsupp.ofList_apply_eq_find?`, `Finsupp.normalizeList_eq_self_iff`,
  `Finsupp.normalizeList_idem`, `Finsupp.ofList_normalizeList`, `Finsupp.ofList_toNormalizedList`,
  `Finsupp.toNormalizedList_ofList`, `Finsupp.sum_eq_list_sum_toNormalizedList`,
  `Finsupp.prod_eq_list_prod_toNormalizedList`: correctness, idempotence, uniqueness, and
  sum/product serialization for normalized association lists.
* `Finsupp.primrec_normalizeList`, `Finsupp.primrecPred_isNormalizedList`,
  `Finsupp.primrec_toNormalizedList`, `Finsupp.primrec_ofList`, `Finsupp.primrec₂_apply`,
  `Finsupp.primrec₂_single`, `Finsupp.primrec_foldr_toNormalizedList`,
  `Finsupp.computable_foldr_toNormalizedList`, `Finsupp.computable_sum`,
  `Finsupp.computable_prod`, `Finsupp.instIsComputableAddMonoid`,
  `Finsupp.instIsComputableAddGroup`: primitive recursive and computable operations on `α →₀ M`.
* `MvPolynomial.primrec₂_coeff`, `MvPolynomial.primrec₂_monomial`, `MvPolynomial.primrec_C`,
  `MvPolynomial.primrec_X`, `MvPolynomial.primrec_totalDegree`, `MvPolynomial.computable_map`,
  `MvPolynomial.primrec_rename_of_injective`, `MvPolynomial.instIsComputableAddMonoid`,
  `MvPolynomial.instIsComputableSemiring`, `MvPolynomial.computable_rename`,
  `MvPolynomial.computable₂_pderiv`, `MvPolynomial.computable_pderiv`,
  `MvPolynomial.instIsComputableAddGroup`, `MvPolynomial.instIsComputableRing`,
  `MvPolynomial.computable_eval₂`, `MvPolynomial.computable₂_eval`,
  `MvPolynomial.computable₂_eval_sum`: primitive recursive and computable ring, derivative,
  renaming, coefficient-map, and evaluation operations on `MvPolynomial σ R`.
* `MvPolynomial.primrecPred_isArityVarsBounded`, `MvPolynomial.primrec_sigmaFin_mk`,
  `MvPolynomial.computable_sigmaFin_mk`, `MvPolynomial.primrec_sigmaFinGe_mk`,
  `MvPolynomial.computable_sigmaFinGe_mk`, `MvPolynomial.primrec_sigmaFinSumGe_mk`,
  `MvPolynomial.computable_sigmaFinSumGe_mk`: primitive recursiveness and computability of the
  arity-indexed fiber embeddings.
* `MvPolynomial.isComputableRing_mvPolynomial_fin2_int`,
  `MvPolynomial.encode_mvPolynomial_fin2_int_ne`: concrete non-vacuity witnesses on
  `MvPolynomial (Fin 2) ℤ`.

## References

* M. O. Rabin, *Computable algebra, general theory and theory of computable fields*, Trans. Amer.
  Math. Soc. **95** (1960), 341–360, `doi:10.1090/s0002-9947-1960-0113807-4`.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, `doi:10.1017/cbo9781139856065`.
* M. M. Carneiro, *Formalizing computability theory via partial recursive functions*, 10th
  International Conference on Interactive Theorem Proving (ITP 2019), LIPIcs **141** (2019),
  12:1–12:17, `doi:10.4230/lipics.itp.2019.12`.
* Yaqiao Li, *Undecidability of Polynomial Inequalities in Subset Densities and Additive
  Energies*, arXiv:2505.07378 (2025) (source licensed under CC BY 4.0).

## Tags

finitely supported functions, multivariate polynomials, computable algebra, primitive recursive,
Primcodable
-/

public section

open Encodable

namespace Finsupp

section OfList

variable {α M : Type*} [Zero M]

/-- Evaluate `L : List (α × M)` to `α →₀ M` using left-biased `Finsupp.update`. -/
@[expose] noncomputable def ofList : List (α × M) → (α →₀ M)
  | [] => 0
  | p :: L => (ofList L).update p.1 p.2

/-- Structural recursion equation for `Finsupp.ofList`. -/
theorem ofList_def (L : List (α × M)) :
    ofList L = match L with | [] => 0 | p :: s => (ofList s).update p.1 p.2 := by
  cases L <;> rfl

/-- Evaluating the empty association list yields `0`. -/
@[simp, grind =] theorem ofList_nil : ofList ([] : List (α × M)) = 0 := rfl

/-- Evaluating `p :: L` updates `ofList L` at `p.1` with `p.2`. -/
@[simp, grind =] theorem ofList_cons (p : α × M) (L : List (α × M)) :
    ofList (p :: L) = (ofList L).update p.1 p.2 := rfl

private lemma ofList_map_graph_apply [DecidableEq α] (s : List α) (g : α → M) (x : α) :
    ofList (s.map fun a ↦ (a, g a)) x = if x ∈ s then g x else 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, ofList_cons, Finsupp.update_apply]
    by_cases hxa : x = a
    · subst hxa
      simp
    · simp [hxa, ih]

private lemma ofList_map_fst_of_injective {β : Type*} {g : α → β} (hg : Function.Injective g)
    (L : List (α × M)) :
    (∀ a : α, ofList (L.map fun p ↦ (g p.1, p.2)) (g a) = ofList L a) ∧
      (∀ b : β, b ∉ Set.range g → ofList (L.map fun p ↦ (g p.1, p.2)) b = 0) := by
  classical
  induction L with
  | nil => simp
  | cons p s ih =>
    refine ⟨fun a ↦ ?_, fun b hb ↦ ?_⟩
    · simp [Finsupp.update_apply, hg.eq_iff, ih.1 a]
    · have hne : b ≠ g p.1 := fun h ↦ hb ⟨p.1, h.symm⟩
      simp [Finsupp.update_apply, hne, ih.2 b hb]

end OfList

section PairwiseAndFind

variable {α M : Type*} [Primcodable α]

private lemma find?_eq_some_iff_of_pairwise {L : List (α × M)}
    (hL : L.Pairwise (fun p q ↦ encode p.1 < encode q.1)) {a : α} {p : α × M} :
    L.find? (fun q ↦ encode q.1 == encode a) = Option.some p ↔ p ∈ L ∧ p.1 = a := by
  induction L with
  | nil => simp
  | cons r t ih =>
    rw [List.pairwise_cons] at hL
    rw [List.find?_cons]
    cases hra : encode r.1 == encode a
    · simp only [ih hL.2, List.mem_cons]
      refine ⟨fun ⟨hpt, hpa⟩ ↦ ⟨Or.inr hpt, hpa⟩, fun ⟨hmem, hpa⟩ ↦ ⟨?_, hpa⟩⟩
      rcases hmem with rfl | hpt
      · exact absurd (beq_iff_eq.mpr (congrArg encode hpa)) (by simp [hra])
      · exact hpt
    · have hreq : r.1 = a := encode_injective (beq_iff_eq.mp hra)
      simp only [Option.some.injEq, List.mem_cons]
      refine ⟨fun h ↦ ⟨Or.inl h.symm, h ▸ hreq⟩, fun ⟨hmem, hpa⟩ ↦ ?_⟩
      rcases hmem with rfl | hpt
      · rfl
      · exact absurd (hpa ▸ hreq ▸ hL.1 p hpt) (lt_irrefl _)

private lemma find?_eq_none_iff {L : List (α × M)} {a : α} :
    L.find? (fun q ↦ encode q.1 == encode a) = Option.none ↔ ∀ q ∈ L, q.1 ≠ a := by
  simp [List.find?_eq_none, encode_injective.eq_iff]

private lemma eq_of_pairwise_of_mem_iff {A B : List (α × M)}
    (hpA : A.Pairwise (fun p q ↦ encode p.1 < encode q.1))
    (hpB : B.Pairwise (fun p q ↦ encode p.1 < encode q.1)) (hmem : ∀ p, p ∈ A ↔ p ∈ B) :
    A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons q _ => exact absurd ((hmem q).mpr List.mem_cons_self) (by simp)
  | cons p s ih =>
    cases B with
    | nil => exact absurd ((hmem p).mp List.mem_cons_self) (by simp)
    | cons q t =>
      rw [List.pairwise_cons] at hpA hpB
      have hpq : p = q := by
        rcases List.mem_cons.mp ((hmem p).mp List.mem_cons_self) with rfl | hpt
        · rfl
        rcases List.mem_cons.mp ((hmem q).mpr List.mem_cons_self) with rfl | hqs
        · rfl
        exact absurd ((hpB.1 p hpt).trans (hpA.1 q hqs)) (lt_irrefl _)
      subst hpq
      congr 1
      refine ih hpA.2 hpB.2 fun r ↦ ⟨fun hrs ↦ ?_, fun hrt ↦ ?_⟩
      · rcases List.mem_cons.mp ((hmem r).mp (List.mem_cons_of_mem p hrs)) with rfl | hrt
        · exact absurd (hpA.1 r hrs) (lt_irrefl _)
        · exact hrt
      · rcases List.mem_cons.mp ((hmem r).mpr (List.mem_cons_of_mem p hrt)) with rfl | hrs
        · exact absurd (hpB.1 r hrt) (lt_irrefl _)
        · exact hrs

/-- Pointwise evaluation of `ofList L` agrees with searching `L` by `encode`. -/
theorem ofList_apply_eq_find? [Zero M] (L : List (α × M)) (a : α) :
    ofList L a = ((L.find? fun p ↦ encode p.1 == encode a).map Prod.snd).getD 0 := by
  classical
  induction L with
  | nil => simp
  | cons p s ih =>
    rw [ofList_cons, Finsupp.update_apply, List.find?_cons]
    by_cases hpa : a = p.1
    · subst hpa
      simp
    · simp [hpa, beq_false_of_ne (encode_injective.ne (Ne.symm hpa)), ih]

end PairwiseAndFind

section Encoding

variable {α M : Type*} [Primcodable α] [Zero M] [Primcodable M]

/-- Normalize `L : List (α × M)` into strictly increasing `encode p.1` order with nonzero
values. -/
@[expose] def normalizeList : List (α × M) → List (α × M)
  | [] => []
  | p :: L => (normalizeList L).filter (fun q ↦ decide (encode q.1 < encode p.1)) ++
      (if encode p.2 == encode (0 : M) then [] else [p]) ++
      (normalizeList L).filter (fun q ↦ decide (encode p.1 < encode q.1))

/-- Structural recursion equation for `Finsupp.normalizeList`. -/
theorem normalizeList_def (L : List (α × M)) :
    normalizeList L = match L with
      | [] => []
      | p :: s => (normalizeList s).filter (fun q ↦ decide (encode q.1 < encode p.1)) ++
          (if encode p.2 == encode (0 : M) then [] else [p]) ++
          (normalizeList s).filter (fun q ↦ decide (encode p.1 < encode q.1)) := by
  cases L <;> rfl

/-- Normalizing the empty association list yields `[]`. -/
@[simp, grind =] theorem normalizeList_nil : normalizeList ([] : List (α × M)) = [] := rfl

/-- Structural equation for `Finsupp.normalizeList` on a non-empty list `p :: L`. -/
@[simp, grind =] theorem normalizeList_cons (p : α × M) (L : List (α × M)) :
    normalizeList (p :: L) =
      (normalizeList L).filter (fun q ↦ decide (encode q.1 < encode p.1)) ++
      (if encode p.2 == encode (0 : M) then [] else [p]) ++
      (normalizeList L).filter (fun q ↦ decide (encode p.1 < encode q.1)) := rfl

/-- Predicate asserting that `L : List (α × M)` is in canonical normalized form. -/
@[expose] def IsNormalizedList (L : List (α × M)) : Prop := normalizeList L = L

/-- Definitional unfolding of `Finsupp.IsNormalizedList`. -/
theorem isNormalizedList_def (L : List (α × M)) : IsNormalizedList L = (normalizeList L = L) :=
  rfl

/-- Characterization of `Finsupp.IsNormalizedList L` as `normalizeList L = L`. -/
@[simp, grind =] theorem isNormalizedList_iff {L : List (α × M)} :
    IsNormalizedList L ↔ normalizeList L = L := Iff.rfl

private lemma mem_normalizeList_cons {p q : α × M} {L : List (α × M)} :
    q ∈ normalizeList (p :: L) ↔ (q ∈ normalizeList L ∧ q.1 ≠ p.1) ∨ (q = p ∧ p.2 ≠ 0) := by
  rw [normalizeList_cons, List.mem_append, List.mem_append, List.mem_filter, List.mem_filter]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ((⟨hq, hlt⟩ | hmid) | ⟨hq, hgt⟩)
    · exact Or.inl ⟨hq, fun heq ↦ (of_decide_eq_true hlt).ne (congrArg encode heq)⟩
    · split_ifs at hmid with h0
      · simp at hmid
      · simp only [List.mem_singleton] at hmid
        exact Or.inr ⟨hmid, fun hz ↦ h0 (beq_iff_eq.mpr (congrArg encode hz))⟩
    · exact Or.inl ⟨hq, fun heq ↦ (of_decide_eq_true hgt).ne' (congrArg encode heq)⟩
  · rcases h with ⟨hq, hne⟩ | ⟨rfl, hnz⟩
    · rcases lt_trichotomy (encode q.1) (encode p.1) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hq, decide_eq_true hlt⟩)
      · exact (hne (encode_injective heq)).elim
      · exact Or.inr ⟨hq, decide_eq_true hgt⟩
    · exact Or.inl (Or.inr (by simp [beq_false_of_ne (encode_injective.ne hnz)]))

private lemma pairwise_encode_lt_normalizeList (L : List (α × M)) :
    (normalizeList L).Pairwise (fun p q ↦ encode p.1 < encode q.1) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [normalizeList_cons, List.append_assoc, List.pairwise_append]
    refine ⟨ih.filter _, List.pairwise_append.mpr ⟨by split_ifs <;> simp, ih.filter _,
      fun a ha b hb ↦ ?_⟩, fun a ha b hb ↦ ?_⟩
    · split_ifs at ha
      · simp at ha
      · simp only [List.mem_singleton] at ha
        exact ha ▸ of_decide_eq_true (List.mem_filter.mp hb).2
    · have ha' : encode a.1 < encode p.1 := of_decide_eq_true (List.mem_filter.mp ha).2
      rw [List.mem_append] at hb
      rcases hb with hb | hb
      · split_ifs at hb
        · simp at hb
        · simp only [List.mem_singleton] at hb
          exact hb ▸ ha'
      · exact ha'.trans (of_decide_eq_true (List.mem_filter.mp hb).2)

private lemma encode_snd_ne_of_mem_normalizeList {L : List (α × M)} {p : α × M}
    (hp : p ∈ normalizeList L) : encode p.2 ≠ encode (0 : M) := by
  induction L generalizing p with
  | nil => simp at hp
  | cons _ _ ih =>
    exact (mem_normalizeList_cons.mp hp).elim (fun h ↦ ih h.1)
      fun ⟨h, hnz⟩ ↦ h ▸ encode_injective.ne hnz

/-- `L` is fixed by `normalizeList` iff its keys have strictly increasing codes & nonzero values. -/
theorem normalizeList_eq_self_iff {L : List (α × M)} : normalizeList L = L ↔
    L.Pairwise (fun p q ↦ encode p.1 < encode q.1) ∧ ∀ p ∈ L, encode p.2 ≠ encode (0 : M) := by
  refine ⟨fun h ↦ ⟨h ▸ pairwise_encode_lt_normalizeList L,
    fun p hp ↦ encode_snd_ne_of_mem_normalizeList (h ▸ hp)⟩, ?_⟩
  induction L with
  | nil =>
    intro _
    rfl
  | cons p s ih =>
    rintro ⟨hpair, hnz⟩
    rw [List.pairwise_cons] at hpair
    rw [normalizeList_cons, ih ⟨hpair.2, fun q hq ↦ hnz q (List.mem_cons_of_mem p hq)⟩,
      beq_false_of_ne (hnz p List.mem_cons_self),
      List.filter_eq_nil_iff.mpr (fun q hq ↦ by simp [not_lt_of_gt (hpair.1 q hq)]),
      List.filter_eq_self.mpr (fun q hq ↦ decide_eq_true (hpair.1 q hq))]
    rfl

/-- `Finsupp.normalizeList` is idempotent. -/
@[simp, grind =] theorem normalizeList_idem (L : List (α × M)) :
    normalizeList (normalizeList L) = normalizeList L :=
  normalizeList_eq_self_iff.mpr ⟨pairwise_encode_lt_normalizeList L,
    fun _ hp ↦ encode_snd_ne_of_mem_normalizeList hp⟩

/-- Normalizing an association list preserves its evaluation `Finsupp.ofList`. -/
@[simp, grind =] theorem ofList_normalizeList (L : List (α × M)) :
    ofList (normalizeList L) = ofList L := by
  classical
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [ofList_cons, ← ih]
    ext a
    rw [ofList_apply_eq_find?, Finsupp.update_apply]
    have hp' := pairwise_encode_lt_normalizeList (p :: L)
    have hp := pairwise_encode_lt_normalizeList L
    by_cases hap : a = p.1
    · -- Step 1: At the head key `p.1`, match zero vs nonzero `p.2`.
      subst hap
      simp only [↓reduceIte]
      by_cases hp0 : p.2 = 0
      · rw [find?_eq_none_iff.mpr fun q hq hqp ↦ (mem_normalizeList_cons.mp hq).elim
          (fun h ↦ h.2 hqp) (fun h ↦ h.2 hp0), hp0]
        rfl
      · rw [(find?_eq_some_iff_of_pairwise hp').mpr
          ⟨mem_normalizeList_cons.mpr (Or.inr ⟨rfl, hp0⟩), rfl⟩]
        rfl
    · -- Step 2: Away from `p.1`, membership at key `a` is unchanged by consing `p`.
      simp only [hap, ↓reduceIte, ofList_apply_eq_find?]
      congr 2
      have hmem : ∀ q : α × M, (q ∈ normalizeList (p :: L) ∧ q.1 = a) ↔
          (q ∈ normalizeList L ∧ q.1 = a) := fun q ↦ by
        rw [mem_normalizeList_cons]
        exact ⟨fun ⟨h, hqa⟩ ↦ h.elim (fun h1 ↦ ⟨h1.1, hqa⟩)
          (fun h2 ↦ (hap (hqa.symm.trans (congrArg Prod.fst h2.1))).elim),
          fun ⟨hq, hqa⟩ ↦ ⟨Or.inl ⟨hq, hqa ▸ hap⟩, hqa⟩⟩
      cases hfind : (normalizeList L).find? (fun q ↦ encode q.1 == encode a) with
      | none =>
        rw [find?_eq_none_iff] at hfind ⊢
        exact fun q hq haq ↦ hfind q ((hmem q).mp ⟨hq, haq⟩).1 haq
      | some q =>
        exact (find?_eq_some_iff_of_pairwise hp').mpr
          ((hmem q).mpr ((find?_eq_some_iff_of_pairwise hp).mp hfind))

private lemma mem_of_normalized_iff {L : List (α × M)} (hL : normalizeList L = L) (p : α × M) :
    p ∈ L ↔ ofList L p.1 = p.2 ∧ p.2 ≠ 0 := by
  have ⟨hpL, hnL⟩ := normalizeList_eq_self_iff.mp hL
  refine ⟨fun hp ↦ ⟨?_, fun h0 ↦ hnL p hp (congrArg encode h0)⟩, fun ⟨hval, hnz⟩ ↦ ?_⟩
  · rw [ofList_apply_eq_find?, (find?_eq_some_iff_of_pairwise hpL).mpr ⟨hp, rfl⟩]
    rfl
  · rw [ofList_apply_eq_find?] at hval
    cases hfind : L.find? (fun q ↦ encode q.1 == encode p.1) with
    | none =>
      rw [hfind] at hval
      exact (hnz hval.symm).elim
    | some q =>
      rw [hfind] at hval
      dsimp only [Option.map, Option.getD] at hval
      have ⟨hqL, hqp⟩ := (find?_eq_some_iff_of_pairwise hpL).mp hfind
      exact (Prod.ext hqp.symm hval.symm : p = q) ▸ hqL

private lemma normalizeList_eq_of_ofList_eq {L₁ L₂ : List (α × M)} (h : ofList L₁ = ofList L₂) :
    normalizeList L₁ = normalizeList L₂ :=
  eq_of_pairwise_of_mem_iff (pairwise_encode_lt_normalizeList L₁)
    (pairwise_encode_lt_normalizeList L₂) fun p ↦ by
      rw [mem_of_normalized_iff (normalizeList_idem L₁),
        mem_of_normalized_iff (normalizeList_idem L₂), ofList_normalizeList, ofList_normalizeList,
        h]

/-- Map `f : α →₀ M` to its unique normalized association list. -/
@[expose] noncomputable def toNormalizedList (f : α →₀ M) : List (α × M) :=
  normalizeList (f.support.toList.map fun a ↦ (a, f a))

/-- Unfolded formula for `Finsupp.toNormalizedList`. -/
theorem toNormalizedList_def (f : α →₀ M) :
    toNormalizedList f = normalizeList (f.support.toList.map fun a ↦ (a, f a)) := rfl

/-- `Finsupp.toNormalizedList f` is fixed by `Finsupp.normalizeList`. -/
@[simp, grind =] theorem normalizeList_toNormalizedList (f : α →₀ M) :
    normalizeList (toNormalizedList f) = toNormalizedList f := by
  rw [toNormalizedList_def, normalizeList_idem]

private lemma nodup_toNormalizedList (f : α →₀ M) : (toNormalizedList f).Nodup :=
  (pairwise_encode_lt_normalizeList _).imp fun hlt heq ↦ hlt.ne (congrArg (encode ∘ Prod.fst) heq)

/-- The zero finitely supported map corresponds to the empty normalized list. -/
@[simp, grind =] theorem toNormalizedList_zero : toNormalizedList (0 : α →₀ M) = [] := by
  simp [toNormalizedList_def]

/-- Evaluating `toNormalizedList f` recovers `f`. -/
@[simp, grind =] theorem ofList_toNormalizedList (f : α →₀ M) :
    ofList (toNormalizedList f) = f := by
  classical
  ext x
  rw [toNormalizedList_def, ofList_normalizeList, ofList_map_graph_apply]
  by_cases hx : x ∈ f.support
  · simp [hx]
  · simp [hx, Finsupp.notMem_support_iff.mp hx]

/-- Normalizing `toNormalizedList (ofList L)` reduces to `normalizeList L`. -/
@[simp, grind =] theorem toNormalizedList_ofList (L : List (α × M)) :
    toNormalizedList (ofList L) = normalizeList L := by
  have h := normalizeList_eq_of_ofList_eq (ofList_toNormalizedList (ofList L))
  rwa [normalizeList_toNormalizedList] at h

/-- `toNormalizedList f` is empty if and only if `f = 0`. -/
@[simp, grind =] theorem toNormalizedList_eq_nil_iff {f : α →₀ M} :
    toNormalizedList f = [] ↔ f = 0 :=
  ⟨fun h ↦ by rw [← ofList_toNormalizedList f, h, ofList_nil], fun h ↦ h ▸ toNormalizedList_zero⟩

/-- Membership characterization for `Finsupp.toNormalizedList`. -/
@[simp, grind =] theorem mem_toNormalizedList_iff {f : α →₀ M} {p : α × M} :
    p ∈ toNormalizedList f ↔ p.1 ∈ f.support ∧ p.2 = f p.1 := by
  rw [mem_of_normalized_iff (normalizeList_toNormalizedList f), ofList_toNormalizedList,
    Finsupp.mem_support_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h2 ▸ h1⟩⟩

/-- Canonical bijection between `α →₀ M` and `{L : List (α × M) // IsNormalizedList L}`. -/
@[expose] noncomputable def equivNormalizedList :
    (α →₀ M) ≃ {L : List (α × M) // IsNormalizedList L} :=
  ⟨fun f ↦ ⟨toNormalizedList f, normalizeList_toNormalizedList f⟩, fun L ↦ ofList L.val,
    ofList_toNormalizedList,
    fun L ↦ Subtype.ext ((toNormalizedList_ofList L.val).trans
        (isNormalizedList_iff.mp L.property))⟩

/-- Definitional unfolding of `Finsupp.equivNormalizedList` on values. -/
theorem equivNormalizedList_def (f : α →₀ M) :
    ((equivNormalizedList f) : List (α × M)) = toNormalizedList f := rfl

/-- Coercing `equivNormalizedList f` to `List (α × M)` yields `toNormalizedList f`. -/
@[simp, grind =] theorem coe_equivNormalizedList (f : α →₀ M) :
    ((equivNormalizedList f) : List (α × M)) = toNormalizedList f := rfl

/-- Inverse evaluation of `Finsupp.equivNormalizedList`. -/
@[simp, grind =] theorem equivNormalizedList_symm_apply
    (L : {L : List (α × M) // IsNormalizedList L}) : equivNormalizedList.symm L = ofList L.val :=
  rfl

/-- Association-list normalization `Finsupp.normalizeList` is primitive recursive. -/
theorem primrec_normalizeList : Primrec (normalizeList : List (α × M) → List (α × M)) := by
  -- Step 1: Show the insertion-filter step function is primitive recursive.
  have hlt : PrimrecRel fun (q p : α × M) ↦ encode q.1 < encode p.1 := Primrec.nat_lt.comp
    (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
  have hgt : PrimrecRel fun (q p : α × M) ↦ encode p.1 < encode q.1 := Primrec.nat_lt.comp
    (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
  let stepFn : (α × M) → List (α × M) → List (α × M) := fun p s ↦
    s.filter (fun q ↦ decide (encode q.1 < encode p.1)) ++
      (if encode p.2 == encode (0 : M) then [] else [p]) ++
      s.filter (fun q ↦ decide (encode p.1 < encode q.1))
  have hmid : Primrec fun p : α × M ↦ if encode p.2 == encode (0 : M) then [] else [p] :=
    (Primrec.cond (Primrec.beq.comp (Primrec.encode.comp Primrec.snd)
      (Primrec.const (encode (0 : M)))) (Primrec.const [])
      (Primrec.list_cons.comp Primrec.id (Primrec.const []))).of_eq fun p ↦ by
        cases encode p.2 == encode (0 : M) <;> rfl
  have hstep : Primrec fun q : List (α × M) × ((α × M) × List (α × M)) ↦ stepFn q.2.1 q.2.2 :=
    Primrec.list_append.comp (Primrec.list_append.comp
      (hlt.listFilter.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (hmid.comp (Primrec.fst.comp Primrec.snd)))
      (hgt.listFilter.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  -- Step 2: Identify `normalizeList` with `List.foldr stepFn []`.
  refine (Primrec.list_foldr Primrec.id (Primrec.const []) hstep.to₂).of_eq fun L ↦ ?_
  change List.foldr stepFn [] L = normalizeList L
  induction L with
  | nil => rfl
  | cons p L ih => rw [List.foldr_cons, ih, normalizeList_cons]

/-- `IsNormalizedList` is primitive recursive on `List (α × M)`. -/
theorem primrecPred_isNormalizedList : PrimrecPred (IsNormalizedList (α := α) (M := M)) :=
  (Primrec.eq.comp primrec_normalizeList Primrec.id).of_eq fun _ ↦ Iff.rfl

/-- Classical decidability of `IsNormalizedList` for `Primcodable.subtype`. -/
noncomputable instance instDecidablePredIsNormalizedList :
    DecidablePred (IsNormalizedList (α := α) (M := M)) := Classical.decPred _

/-- Canonical `Primcodable` instance on normalized association lists. -/
noncomputable instance instPrimcodableNormalizedList :
    Primcodable {L : List (α × M) // IsNormalizedList L} :=
  Primcodable.subtype primrecPred_isNormalizedList

/-- Canonical `Primcodable` instance on `α →₀ M` induced by normalized association lists. -/
noncomputable instance instPrimcodable : Primcodable (α →₀ M) :=
  Primcodable.ofEquiv _ equivNormalizedList

/-- Encoding `f : α →₀ M` agrees with encoding `toNormalizedList f`. -/
@[grind =] theorem encode_eq_encode_toNormalizedList (f : α →₀ M) :
    encode f = encode (toNormalizedList f) := rfl

/-- Extracting `toNormalizedList : (α →₀ M) → List (α × M)` is primitive recursive. -/
theorem primrec_toNormalizedList : Primrec (toNormalizedList : (α →₀ M) → List (α × M)) :=
  (Primrec.subtypeVal.comp (Primrec.of_equiv (e := equivNormalizedList))).of_eq
    coe_equivNormalizedList

/-- Reconstructing `ofList : List (α × M) → (α →₀ M)` is primitive recursive. -/
theorem primrec_ofList : Primrec (ofList : List (α × M) → (α →₀ M)) :=
  ((Primrec.of_equiv_symm (e := equivNormalizedList)).comp
    (Primrec.subtype_mk (hp := primrecPred_isNormalizedList)
      (h := fun L ↦ normalizeList_idem L) primrec_normalizeList)).of_eq ofList_normalizeList

/-- Pointwise evaluation `fun (f : α →₀ M) (a : α) ↦ f a` is primitive recursive. -/
theorem primrec₂_apply : Primrec₂ (fun (f : α →₀ M) (a : α) ↦ f a) := by
  have hfind : Primrec fun fa : (α →₀ M) × α ↦
      (toNormalizedList fa.1).find? fun p ↦ encode p.1 == encode fa.2 :=
    Primrec.list_find? (primrec_toNormalizedList.comp Primrec.fst) (Primrec.beq.comp
      (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.encode.comp (Primrec.snd.comp Primrec.fst))).to₂
  refine Primrec₂.mk <| (Primrec.option_casesOn hfind (Primrec.const (0 : M))
    (Primrec.snd.comp Primrec.snd).to₂).of_eq fun ⟨f, a⟩ ↦ ?_
  rw [← ofList_toNormalizedList f, ofList_apply_eq_find?, ofList_toNormalizedList]
  cases (toNormalizedList f).find? fun p ↦ encode p.1 == encode a <;> rfl

/-- Single-point support `Finsupp.single : α → M → (α →₀ M)` is primitive recursive. -/
theorem primrec₂_single : Primrec₂ (Finsupp.single : α → M → (α →₀ M)) :=
  Primrec₂.mk <| (primrec_ofList.comp (Primrec.list_cons.comp Primrec.id
    (Primrec.const ([] : List (α × M))))).of_eq fun ⟨_, _⟩ ↦ by simp

end Encoding

section SupportIteration

variable {α M : Type*} [Primcodable α] [Zero M] [Primcodable M]

private lemma foldr_add_eq_map_sum {β N : Type*} [AddCommMonoid N] (L : List β) (h : β → N) :
    L.foldr (fun p acc ↦ h p + acc) 0 = (L.map h).sum := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private lemma perm_toNormalizedList_support_toList (f : α →₀ M) :
    (toNormalizedList f).Perm (f.support.toList.map fun a ↦ (a, f a)) :=
  (List.perm_ext_iff_of_nodup (nodup_toNormalizedList f)
    (f.support.nodup_toList.map fun _ _ hxy ↦ (Prod.mk.inj hxy).1)).mpr fun ⟨_, _⟩ ↦ by
      simp [mem_toNormalizedList_iff, eq_comm]

/-- `Finsupp.sum f g` equals the list sum of `g p.1 p.2` over `p ∈ toNormalizedList f`. -/
theorem sum_eq_list_sum_toNormalizedList {N : Type*} [AddCommMonoid N] (f : α →₀ M)
    (g : α → M → N) : f.sum g = ((toNormalizedList f).map fun p ↦ g p.1 p.2).sum := by
  rw [Finsupp.sum, ← Finset.sum_map_toList f.support (fun a ↦ g a (f a))]
  simpa [List.map_map] using
    ((perm_toNormalizedList_support_toList f).map fun p : α × M ↦ g p.1 p.2).symm.sum_eq

/-- `Finsupp.prod f g` equals the list product of `g p.1 p.2` over `p ∈ toNormalizedList f`. -/
theorem prod_eq_list_prod_toNormalizedList {N : Type*} [CommMonoid N] (f : α →₀ M)
    (g : α → M → N) : f.prod g = ((toNormalizedList f).map fun p ↦ g p.1 p.2).prod := by
  rw [Finsupp.prod, ← Finset.prod_map_toList f.support (fun a ↦ g a (f a))]
  simpa [List.map_map] using
    ((perm_toNormalizedList_support_toList f).map fun p : α × M ↦ g p.1 p.2).symm.prod_eq

/-- Primitive recursive right fold over `toNormalizedList (f c)` uniformly in `c`. -/
theorem primrec_foldr_toNormalizedList {γ β : Type*} [Primcodable γ] [Primcodable β]
    {f : γ → α →₀ M} {init : γ → β} {step : γ → (α × M) × β → β} (hf : Primrec f)
    (hinit : Primrec init) (hstep : Primrec₂ step) :
    Primrec fun c ↦ (toNormalizedList (f c)).foldr (fun p acc ↦ step c (p, acc)) (init c) :=
  Primrec.list_foldr (primrec_toNormalizedList.comp hf) hinit hstep

/-- Computable right fold over `toNormalizedList (f c)` uniformly in `c`. -/
theorem computable_foldr_toNormalizedList {γ β : Type*} [Primcodable γ] [Primcodable β]
    {f : γ → α →₀ M} {init : γ → β} {step : γ → (α × M) → β → β} (hf : Computable f)
    (hinit : Computable init) (hstep : Computable fun q : γ × (α × M) × β ↦ step q.1 q.2.1 q.2.2) :
    Computable fun c ↦ (toNormalizedList (f c)).foldr (step c) (init c) := by
  let op : (γ × (α × M)) → Option β → Option β := fun cp o ↦
    Option.some (step cp.1 cp.2 (o.getD (init cp.1)))
  have hget : Computable fun q : (γ × (α × M)) × Option β ↦ q.2.getD (init q.1.1) :=
    (Computable.option_casesOn Computable.snd (hinit.comp (Computable.fst.comp Computable.fst))
      Computable.snd.to₂).of_eq fun ⟨_, o⟩ ↦ by cases o <;> rfl
  have hop : Computable₂ op := Computable₂.mk <| Computable.option_some.comp <| hstep.comp
    ((Computable.fst.comp Computable.fst).pair ((Computable.snd.comp Computable.fst).pair hget))
  have htag := Computable.list_map (primrec_toNormalizedList.to_comp.comp hf)
    (Computable.fst.pair Computable.snd).to₂
  refine (Computable.option_casesOn ((Computable.list_foldr hop Option.none).comp htag)
    hinit Computable.snd.to₂).of_eq fun c ↦ ?_
  suffices ∀ L : List (α × M), Option.casesOn ((L.map (c, ·)).foldr op Option.none) (init c) id =
      L.foldr (step c) (init c) from this _
  intro L
  induction L with
  | nil => rfl
  | cons p s ih =>
    simp only [List.map_cons, List.foldr_cons, op]
    cases hs : (s.map (c, ·)).foldr op Option.none <;>
      rw [hs] at ih <;> exact congrArg (step c p) ih

/-- `Finsupp.sum` along a computable weight map into `[IsComputableAddMonoid N]` is computable. -/
theorem computable_sum {γ N : Type*} [Primcodable γ] [Primcodable N] [AddCommMonoid N]
    [IsComputableAddMonoid N] (f : γ → α →₀ M) (g : γ → α → M → N) (hf : Computable f)
    (hg : Computable fun q : γ × α × M ↦ g q.1 q.2.1 q.2.2) : Computable fun c ↦ (f c).sum (g c) :=
  (Computable.list_sum (Computable.list_map (primrec_toNormalizedList.to_comp.comp hf)
    (hg.comp (Computable.fst.pair Computable.snd)).to₂)).of_eq
    fun c ↦ (sum_eq_list_sum_toNormalizedList (f c) (g c)).symm

/-- `Finsupp.prod` along a computable weight map into `[IsComputableMonoid N]` is computable. -/
theorem computable_prod {γ N : Type*} [Primcodable γ] [Primcodable N] [CommMonoid N]
    [IsComputableMonoid N] (f : γ → α →₀ M) (g : γ → α → M → N) (hf : Computable f)
    (hg : Computable fun q : γ × α × M ↦ g q.1 q.2.1 q.2.2) : Computable fun c ↦ (f c).prod (g c) :=
  (Computable.list_prod (Computable.list_map (primrec_toNormalizedList.to_comp.comp hf)
    (hg.comp (Computable.fst.pair Computable.snd)).to₂)).of_eq
    fun c ↦ (prod_eq_list_prod_toNormalizedList (f c) (g c)).symm

private lemma ofList_map_snd_toNormalizedList {N : Type*} [Zero N] (h : M → N) (h0 : h 0 = 0)
    (f : α →₀ M) : ofList ((toNormalizedList f).map fun p ↦ (p.1, h p.2)) = f.mapRange h h0 := by
  classical
  ext x
  have h1 : ((toNormalizedList f).map fun p ↦ (p.1, h p.2)) =
      ((toNormalizedList f).map Prod.fst).map fun a ↦ (a, h (f a)) := by
    rw [List.map_map]
    exact List.map_congr_left fun p hp ↦ by simp [(mem_toNormalizedList_iff.mp hp).2]
  rw [h1, ofList_map_graph_apply, Finsupp.mapRange_apply]
  split_ifs with hx
  · rfl
  · simp only [List.mem_map, not_exists, not_and] at hx
    have hfx : f x = 0 := Classical.byContradiction fun hne ↦
      hx (x, f x) (mem_toNormalizedList_iff.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩) rfl
    rw [hfx, h0]

end SupportIteration

section AlgebraAndMapDomain

private lemma primrec_keys_append {α M₁ M₂ : Type*} [Primcodable α] [Zero M₁] [Primcodable M₁]
    [Zero M₂] [Primcodable M₂] : Primrec fun fg : (α →₀ M₁) × (α →₀ M₂) ↦
      ((toNormalizedList fg.1).map Prod.fst) ++ ((toNormalizedList fg.2).map Prod.fst) :=
  Primrec.list_append.comp
    (Primrec.list_map (primrec_toNormalizedList.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd).to₂)
    (Primrec.list_map (primrec_toNormalizedList.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd).to₂)

private lemma zipWith_eq_ofList_keys {α M₁ M₂ N : Type*} [Primcodable α] [Zero M₁] [Primcodable M₁]
    [Zero M₂] [Primcodable M₂] [Zero N] (op : M₁ → M₂ → N) (h0 : op 0 0 = 0) (f : α →₀ M₁)
    (g : α →₀ M₂) : Finsupp.zipWith op h0 f g =
      ofList ((((toNormalizedList f).map Prod.fst) ++ ((toNormalizedList g).map Prod.fst)).map
        fun a ↦ (a, op (f a) (g a))) := by
  classical
  ext x
  rw [Finsupp.zipWith_apply, ofList_map_graph_apply]
  split_ifs with hx
  · rfl
  · simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at hx
    have hf0 : f x = 0 := Classical.byContradiction fun hfx ↦
      hx.1 (x, f x) (mem_toNormalizedList_iff.mpr ⟨Finsupp.mem_support_iff.mpr hfx, rfl⟩) rfl
    have hg0 : g x = 0 := Classical.byContradiction fun hgx ↦
      hx.2 (x, g x) (mem_toNormalizedList_iff.mpr ⟨Finsupp.mem_support_iff.mpr hgx, rfl⟩) rfl
    rw [hf0, hg0, h0]

private lemma primrec₂_zipWith {α M₁ M₂ N : Type*} [Primcodable α] [Zero M₁] [Primcodable M₁]
    [Zero M₂] [Primcodable M₂] [Zero N] [Primcodable N] {op : M₁ → M₂ → N} (hop : Primrec₂ op)
    (h0 : op 0 0 = 0) : Primrec₂ (Finsupp.zipWith op h0 : (α →₀ M₁) → (α →₀ M₂) → (α →₀ N)) :=
  Primrec₂.mk <| (primrec_ofList.comp (Primrec.list_map primrec_keys_append (Primrec.snd.pair
    (hop.comp (primrec₂_apply.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (primrec₂_apply.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂)).of_eq
    fun ⟨f, g⟩ ↦ (zipWith_eq_ofList_keys op h0 f g).symm

private lemma primrec₂_add_nat {α : Type*} [Primcodable α] :
    Primrec₂ ((· + ·) : (α →₀ ℕ) → (α →₀ ℕ) → (α →₀ ℕ)) :=
  (primrec₂_zipWith Primrec.nat_add (add_zero 0)).of_eq fun _ _ ↦ rfl

private lemma primrec₂_sub_nat {α : Type*} [Primcodable α] :
    Primrec₂ ((· - ·) : (α →₀ ℕ) → (α →₀ ℕ) → (α →₀ ℕ)) :=
  (primrec₂_zipWith Primrec.nat_sub (Nat.sub_zero 0)).of_eq fun _ _ ↦ rfl

/-- `α →₀ M` is a computable additive monoid over any computable additive commutative monoid `M`. -/
instance instIsComputableAddMonoid {α M : Type*} [Primcodable α] [AddCommMonoid M] [Primcodable M]
    [IsComputableAddMonoid M] : IsComputableAddMonoid (α →₀ M) := isComputableAddMonoid_iff.mpr <|
  Computable₂.mk <| (primrec_ofList.to_comp.comp (Computable.list_map primrec_keys_append.to_comp
    (Computable.to₂ <| Computable.snd.pair (computable₂_add.comp
      (primrec₂_apply.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (primrec₂_apply.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd))))).of_eq
    fun ⟨f, g⟩ ↦ (zipWith_eq_ofList_keys (· + ·) (add_zero 0) f g).symm

/-- `α →₀ M` is a computable additive group over any computable additive commutative group `M`. -/
instance instIsComputableAddGroup {α M : Type*} [Primcodable α] [AddCommGroup M] [Primcodable M]
    [IsComputableAddGroup M] : IsComputableAddGroup (α →₀ M) := isComputableAddGroup_iff.mpr
  ⟨computable₂_add, (primrec_ofList.to_comp.comp (Computable.list_map
    primrec_toNormalizedList.to_comp ((Computable.fst.comp Computable.snd).pair
      (computable_neg.comp (Computable.snd.comp Computable.snd))).to₂)).of_eq fun f ↦
    (ofList_map_snd_toNormalizedList Neg.neg neg_zero f).trans (by ext; simp)⟩

private lemma computable_mapDomain {α β M : Type*} [Primcodable α] [Primcodable β] [AddCommMonoid M]
    [Primcodable M] [IsComputableAddMonoid M] {g : α → β} (hg : Computable g) :
    Computable (Finsupp.mapDomain g : (α →₀ M) → (β →₀ M)) :=
  computable_sum id (fun _ a m ↦ Finsupp.single (g a) m) Computable.id (primrec₂_single.to_comp.comp
    (hg.comp (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd))

private lemma primrec_mapDomain_nat {α β : Type*} [Primcodable α] [Primcodable β] {g : α → β}
    (hg : Primrec g) : Primrec (Finsupp.mapDomain g : (α →₀ ℕ) → (β →₀ ℕ)) := by
  have hstep : Primrec₂ fun (_ : α →₀ ℕ) (p : (α × ℕ) × (β →₀ ℕ)) ↦
      Finsupp.single (g p.1.1) p.1.2 + p.2 := Primrec₂.mk <| primrec₂_add_nat.comp
    (primrec₂_single.comp (hg.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)
  refine (primrec_foldr_toNormalizedList Primrec.id (Primrec.const 0) hstep).of_eq fun s ↦ ?_
  dsimp only [id]
  rw [foldr_add_eq_map_sum (toNormalizedList s) (fun p ↦ Finsupp.single (g p.1) p.2),
    Finsupp.mapDomain, sum_eq_list_sum_toNormalizedList]

end AlgebraAndMapDomain

end Finsupp

namespace MvPolynomial

/-- Explicit equivalence between `MvPolynomial σ R` and `((σ →₀ ℕ) →₀ R)`. -/
@[expose] def equivFinsupp (σ R : Type*) [CommSemiring R] : MvPolynomial σ R ≃ ((σ →₀ ℕ) →₀ R) :=
  ⟨AddMonoidAlgebra.coeff, AddMonoidAlgebra.ofCoeff, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `MvPolynomial.equivFinsupp`. -/
theorem equivFinsupp_def (σ R : Type*) [CommSemiring R] : equivFinsupp σ R =
    ⟨AddMonoidAlgebra.coeff, AddMonoidAlgebra.ofCoeff, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Applying `MvPolynomial.equivFinsupp` extracts `p.coeff`. -/
@[simp, grind =] theorem equivFinsupp_apply {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) : equivFinsupp σ R p = p.coeff := rfl

/-- Applying `(MvPolynomial.equivFinsupp σ R).symm` constructs `AddMonoidAlgebra.ofCoeff f`. -/
@[simp, grind =] theorem equivFinsupp_symm_apply {σ R : Type*} [CommSemiring R]
    (f : (σ →₀ ℕ) →₀ R) : (equivFinsupp σ R).symm f = AddMonoidAlgebra.ofCoeff f := rfl

private lemma foldr_max_le_iff {α : Type*} (L : List α) (h : α → ℕ) (B : ℕ) :
    L.foldr (fun p acc ↦ max (h p) acc) 0 ≤ B ↔ ∀ p ∈ L, h p ≤ B := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.foldr_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

section EncodingAndStructural

variable {σ R : Type*} [Primcodable σ] [CommSemiring R] [Primcodable R]

/-- Canonical `Primcodable` instance on `MvPolynomial σ R` transported from `((σ →₀ ℕ) →₀ R)`. -/
noncomputable instance instPrimcodable : Primcodable (MvPolynomial σ R) :=
  Primcodable.ofEquiv _ (equivFinsupp σ R)

/-- Encoding `p : MvPolynomial σ R` agrees with encoding `p.coeff`. -/
@[grind =] theorem encode_eq_encode_coeff (p : MvPolynomial σ R) :
    encode p = encode p.coeff := rfl

private lemma primrec_coeff_finsupp : Primrec (AddMonoidAlgebra.coeff : MvPolynomial σ R → _) :=
  Primrec.of_equiv (e := equivFinsupp σ R)

private lemma primrec_ofCoeff : Primrec (AddMonoidAlgebra.ofCoeff : ((σ →₀ ℕ) →₀ R) → _) :=
  Primrec.of_equiv_symm (e := equivFinsupp σ R)

/-- Monomial coefficient extraction `(p, s) ↦ p.coeff s` is primitive recursive. -/
theorem primrec₂_coeff : Primrec₂ (fun (p : MvPolynomial σ R) (s : σ →₀ ℕ) ↦ p.coeff s) :=
  Primrec₂.mk (Finsupp.primrec₂_apply.comp (primrec_coeff_finsupp.comp Primrec.fst) Primrec.snd)

/-- Monomial construction `(s, a) ↦ monomial s a` is primitive recursive. -/
theorem primrec₂_monomial : Primrec₂ (fun (s : σ →₀ ℕ) (a : R) ↦ monomial s a) :=
  Primrec₂.mk <| (primrec_ofCoeff.comp Finsupp.primrec₂_single).of_eq fun _ ↦ rfl

/-- Constant polynomial embedding `MvPolynomial.C : R → MvPolynomial σ R` is primitive recursive. -/
theorem primrec_C : Primrec (fun a : R ↦ (MvPolynomial.C a : MvPolynomial σ R)) :=
  (primrec₂_monomial.comp (Primrec.const (0 : σ →₀ ℕ)) Primrec.id).of_eq fun _ ↦ rfl

/-- Variable generator `MvPolynomial.X : σ → MvPolynomial σ R` is primitive recursive. -/
theorem primrec_X : Primrec (MvPolynomial.X : σ → MvPolynomial σ R) :=
  (primrec₂_monomial.comp (Finsupp.primrec₂_single.comp Primrec.id (Primrec.const 1))
    (Primrec.const (1 : R))).of_eq fun _ ↦ rfl

/-- Total degree `MvPolynomial.totalDegree : MvPolynomial σ R → ℕ` is primitive recursive. -/
theorem primrec_totalDegree : Primrec (MvPolynomial.totalDegree : MvPolynomial σ R → ℕ) := by
  -- Step 1: Exponent sum on `σ →₀ ℕ` is primitive recursive via right fold.
  have hmonDeg : Primrec fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e := by
    have hadd : Primrec₂ fun (_ : σ →₀ ℕ) (p : (σ × ℕ) × ℕ) ↦ p.1.2 + p.2 := Primrec₂.mk <|
      Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    refine (Finsupp.primrec_foldr_toNormalizedList Primrec.id (Primrec.const 0) hadd).of_eq
      fun s ↦ ?_
    dsimp only [id]
    rw [Finsupp.sum_eq_list_sum_toNormalizedList, Finsupp.foldr_add_eq_map_sum _ Prod.snd]
  -- Step 2: Folding `max` of monomial degrees over `toNormalizedList p.coeff` gives `totalDegree`.
  have hmax : Primrec₂ fun (_ : MvPolynomial σ R) (p : ((σ →₀ ℕ) × R) × ℕ) ↦
      max (p.1.1.sum fun _ e ↦ e) p.2 := Primrec₂.mk <| Primrec.nat_max.comp
    (hmonDeg.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)
  refine (Finsupp.primrec_foldr_toNormalizedList primrec_coeff_finsupp (Primrec.const 0)
    hmax).of_eq fun p ↦ ?_
  let degFn : (σ →₀ ℕ) → ℕ := fun s ↦ s.sum fun _ e ↦ e
  refine le_antisymm ((foldr_max_le_iff _ (fun q ↦ degFn q.1) _).mpr fun q hq ↦
    Finset.le_sup (f := degFn) (Finsupp.mem_toNormalizedList_iff.mp hq).1) ?_
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  by_contra hnot
  exact (not_le.mp hnot).not_ge ((foldr_max_le_iff _ (fun q ↦ degFn q.1) _).mp le_rfl
    (s, p.coeff s) (Finsupp.mem_toNormalizedList_iff.mpr ⟨hs, rfl⟩))

/-- Pushing coefficients forward along a computable homomorphism `φ : R →+* S` is computable. -/
theorem computable_map {S : Type*} [CommSemiring S] [Primcodable S] {φ : R →+* S}
    (hφ : Computable φ) :
    Computable (MvPolynomial.map φ : MvPolynomial σ R → MvPolynomial σ S) := by
  have hlist : Computable fun p : MvPolynomial σ R ↦
      (Finsupp.toNormalizedList p.coeff).map fun q ↦ (q.1, φ q.2) := Computable.list_map
    (Finsupp.primrec_toNormalizedList.to_comp.comp primrec_coeff_finsupp.to_comp)
    ((Computable.fst.comp Computable.snd).pair (hφ.comp (Computable.snd.comp Computable.snd))).to₂
  refine (primrec_ofCoeff.to_comp.comp (Finsupp.primrec_ofList.to_comp.comp hlist)).of_eq fun p ↦ ?_
  ext s
  simpa [MvPolynomial.coeff_map] using DFunLike.congr_fun
    (Finsupp.ofList_map_snd_toNormalizedList (⇑φ) φ.map_zero p.coeff) s

/-- Renaming variables along an injective primitive recursive map `f : σ → τ` is `Primrec`. -/
theorem primrec_rename_of_injective {τ : Type*} [Primcodable τ] {f : σ → τ}
    (hf : Function.Injective f) (hfp : Primrec f) :
    Primrec (MvPolynomial.rename f : MvPolynomial σ R → MvPolynomial τ R) := by
  have hmapDom := Finsupp.primrec_mapDomain_nat hfp
  have hinjDom := Finsupp.mapDomain_injective (M := ℕ) hf
  have hlist : Primrec fun p : MvPolynomial σ R ↦
      (Finsupp.toNormalizedList p.coeff).map fun q ↦ (q.1.mapDomain f, q.2) :=
    Primrec.list_map (Finsupp.primrec_toNormalizedList.comp primrec_coeff_finsupp)
      ((hmapDom.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)).to₂
  refine (primrec_ofCoeff.comp (Finsupp.primrec_ofList.comp hlist)).of_eq fun p ↦ ?_
  ext t
  have hfst := Finsupp.ofList_map_fst_of_injective hinjDom (Finsupp.toNormalizedList p.coeff)
  by_cases ht : t ∈ Set.range (Finsupp.mapDomain f : (σ →₀ ℕ) → (τ →₀ ℕ))
  · obtain ⟨s, rfl⟩ := ht
    change Finsupp.ofList _ (s.mapDomain f) = (MvPolynomial.rename f p).coeff (s.mapDomain f)
    rw [hfst.1 s, Finsupp.ofList_toNormalizedList, MvPolynomial.coeff_rename_mapDomain f hf]
  · change Finsupp.ofList _ t = (MvPolynomial.rename f p).coeff t
    rw [hfst.2 t ht, MvPolynomial.coeff_rename_eq_zero f p t fun u hu ↦ (ht ⟨u, hu⟩).elim]

end EncodingAndStructural

section ComputableSemiringOps

variable {σ R : Type*} [Primcodable σ] [CommSemiring R] [Primcodable R] [IsComputableSemiring R]

private lemma computable₂_mvPolyAdd :
    Computable₂ ((· + ·) : MvPolynomial σ R → MvPolynomial σ R → MvPolynomial σ R) :=
  Computable₂.mk <| (primrec_ofCoeff.to_comp.comp (computable₂_add.comp
    (primrec_coeff_finsupp.to_comp.comp Computable.fst)
    (primrec_coeff_finsupp.to_comp.comp Computable.snd))).of_eq fun _ ↦ rfl

/-- `MvPolynomial σ R` is a computable additive monoid over `[IsComputableSemiring R]`. -/
instance instIsComputableAddMonoid : IsComputableAddMonoid (MvPolynomial σ R) :=
  isComputableAddMonoid_iff.mpr computable₂_mvPolyAdd

private lemma computable₂_mvPolyMul :
    Computable₂ ((· * ·) : MvPolynomial σ R → MvPolynomial σ R → MvPolynomial σ R) := by
  -- Step 1: Compute single-term Cauchy convolution via nested `Finsupp.computable_sum`.
  let termFn : ((MvPolynomial σ R × MvPolynomial σ R) × (σ →₀ ℕ) × R) → (σ →₀ ℕ) → R →
      ((σ →₀ ℕ) →₀ R) := fun t n b ↦ Finsupp.single (t.2.1 + n) (t.2.2 * b)
  have hterm : Computable fun u : (((MvPolynomial σ R × MvPolynomial σ R) × (σ →₀ ℕ) × R) ×
      (σ →₀ ℕ) × R) ↦ termFn u.1 u.2.1 u.2.2 :=
    Finsupp.primrec₂_single.to_comp.comp (Finsupp.primrec₂_add_nat.to_comp.comp
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.fst.comp Computable.snd))
      (computable₂_mul.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Computable.snd.comp Computable.snd))
  have hinner := Finsupp.computable_sum
    (fun t : (MvPolynomial σ R × MvPolynomial σ R) × (σ →₀ ℕ) × R ↦ t.1.2.coeff) termFn
    (primrec_coeff_finsupp.to_comp.comp (Computable.snd.comp Computable.fst)) hterm
  -- Step 2: Match the coefficient map of `p * q`.
  refine Computable₂.mk <| (primrec_ofCoeff.to_comp.comp (Finsupp.computable_sum
    (fun pq : MvPolynomial σ R × MvPolynomial σ R ↦ pq.1.coeff)
    (fun pq m a ↦ pq.2.coeff.sum (termFn (pq, m, a)))
    (primrec_coeff_finsupp.to_comp.comp Computable.fst) hinner)).of_eq fun ⟨p, q⟩ ↦ ?_
  ext s
  rw [MvPolynomial.mul_def]
  simp only [termFn, Finsupp.sum_apply]
  simp only [Finsupp.sum, MvPolynomial.coeff_sum]
  rfl

/-- `MvPolynomial σ R` is a computable semiring over any computable commutative semiring `R`. -/
instance instIsComputableSemiring : IsComputableSemiring (MvPolynomial σ R) :=
  isComputableSemiring_iff.mpr ⟨computable₂_mvPolyAdd, computable₂_mvPolyMul⟩

/-- Renaming variables along any computable map `f : σ → τ` is computable. -/
theorem computable_rename {τ : Type*} [Primcodable τ] {f : σ → τ} (hf : Computable f) :
    Computable (MvPolynomial.rename f : MvPolynomial σ R → MvPolynomial τ R) :=
  (primrec_ofCoeff.to_comp.comp ((Finsupp.computable_mapDomain (M := R)
    (Finsupp.computable_mapDomain (M := ℕ) hf)).comp primrec_coeff_finsupp.to_comp)).of_eq
    fun _ ↦ by ext; rfl

/-- Formal partial differentiation `(i, p) ↦ pderiv i p` is computable jointly in `i` and `p`. -/
theorem computable₂_pderiv :
    Computable₂ (fun (i : σ) (p : MvPolynomial σ R) ↦ MvPolynomial.pderiv i p) := by
  -- Step 1: Build the coefficient sum for `pderiv i p` from `p.coeff`.
  have hexp : Computable fun q : (σ × MvPolynomial σ R) × (σ →₀ ℕ) × R ↦
      q.2.1 - Finsupp.single q.1.1 1 := Finsupp.primrec₂_sub_nat.to_comp.comp
    (Computable.fst.comp Computable.snd) (Finsupp.primrec₂_single.to_comp.comp
      (Computable.fst.comp Computable.fst) (Computable.const 1))
  have hcoef : Computable fun q : (σ × MvPolynomial σ R) × (σ →₀ ℕ) × R ↦
      q.2.2 * (q.2.1 q.1.1 : R) := (Computable.snd.comp Computable.snd).mul
    (Computable.natCast (Finsupp.primrec₂_apply.to_comp.comp
      (Computable.fst.comp Computable.snd) (Computable.fst.comp Computable.fst)))
  have hsum := Finsupp.computable_sum (fun ip : σ × MvPolynomial σ R ↦ ip.2.coeff)
    (fun ip m c ↦ Finsupp.single (m - Finsupp.single ip.1 1) (c * (m ip.1 : R)))
    (primrec_coeff_finsupp.to_comp.comp Computable.snd)
    (Finsupp.primrec₂_single.to_comp.comp hexp hcoef)
  -- Step 2: Verify equality with `MvPolynomial.pderiv i p` by polynomial induction.
  refine Computable₂.mk <| (primrec_ofCoeff.to_comp.comp hsum).of_eq fun ⟨i, p⟩ ↦ ?_
  dsimp only
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    ext t
    change ((Finsupp.single s a).sum fun m c ↦
      Finsupp.single (m - Finsupp.single i 1) (c * (m i : R))) t =
        (MvPolynomial.pderiv i (monomial s a)).coeff t
    rw [Finsupp.sum_single_index (by simp), MvPolynomial.pderiv_monomial]
    rfl
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, ← ih₁, ← ih₂]
    ext t
    change ((p₁ + p₂).coeff.sum fun m c ↦
      Finsupp.single (m - Finsupp.single i 1) (c * (m i : R))) t = _
    rw [show (p₁ + p₂).coeff = p₁.coeff + p₂.coeff from rfl, Finsupp.sum_add_index'
      (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul, Finsupp.single_add])]
    rfl

/-- Formal partial differentiation `MvPolynomial.pderiv i` is computable. -/
theorem computable_pderiv (i : σ) : Computable (MvPolynomial.pderiv i : MvPolynomial σ R → _) :=
  computable₂_pderiv.comp (Computable.const i) Computable.id

end ComputableSemiringOps

section ComputableRingAndEval

/-- `MvPolynomial σ R` is a computable additive group over any computable commutative ring `R`. -/
instance instIsComputableAddGroup {σ R : Type*} [Primcodable σ] [CommRing R]
    [Primcodable R] [IsComputableRing R] : IsComputableAddGroup (MvPolynomial σ R) :=
  isComputableAddGroup_iff.mpr ⟨computable₂_add, (primrec_ofCoeff.to_comp.comp
    (computable_neg.comp primrec_coeff_finsupp.to_comp)).of_eq fun _ ↦ rfl⟩

/-- `MvPolynomial σ R` is a computable ring over any computable commutative ring `R`. -/
instance instIsComputableRing {σ R : Type*} [Primcodable σ] [CommRing R]
    [Primcodable R] [IsComputableRing R] : IsComputableRing (MvPolynomial σ R) :=
  isComputableRing_iff.mpr ⟨computable₂_add, computable_neg, computable₂_mul⟩

/-- Multivariate evaluation `a ↦ MvPolynomial.eval₂ φ (x a) (P a)` is computable. -/
theorem computable_eval₂ {α σ R S : Type*} [Primcodable α] [Primcodable σ] [CommSemiring R]
    [Primcodable R] [CommSemiring S] [Primcodable S] [IsComputableSemiring S] {φ : R →+* S}
    (hφ : Computable φ) {x : α → σ → S} (hx : Computable₂ x) {P : α → MvPolynomial σ R}
    (hP : Computable P) : Computable fun a ↦ MvPolynomial.eval₂ φ (x a) (P a) := by
  have hmonProd : Computable fun q : α × (σ →₀ ℕ) × R ↦ q.2.1.prod fun i e ↦ (x q.1 i) ^ e :=
    Finsupp.computable_prod (fun q : α × (σ →₀ ℕ) × R ↦ q.2.1) (fun q i e ↦ (x q.1 i) ^ e)
      (Computable.fst.comp Computable.snd) ((hx.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd)).pow (Computable.snd.comp Computable.snd))
  exact (Finsupp.computable_sum (fun a ↦ (P a).coeff)
    (fun a s c ↦ φ c * s.prod fun i e ↦ (x a i) ^ e) (primrec_coeff_finsupp.to_comp.comp hP)
    ((hφ.comp (Computable.snd.comp Computable.snd)).mul hmonProd)).of_eq fun _ ↦ rfl

/-- Multivariate evaluation `MvPolynomial.eval` on `Fin k → R` is computable. -/
theorem computable₂_eval {R : Type*} [CommSemiring R] [Primcodable R] [IsComputableSemiring R]
    {k : ℕ} :
    Computable₂ (fun (x : Fin k → R) (p : MvPolynomial (Fin k) R) ↦ MvPolynomial.eval x p) :=
  Computable₂.mk <| computable_eval₂ Computable.id
    (Primrec.fin_app.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
    Computable.snd

/-- Multivariate evaluation `MvPolynomial.eval (Sum.elim x.1 x.2)` on
`(Fin k₁ → R) × (Fin k₂ → R)` is computable. -/
theorem computable₂_eval_sum {R : Type*} [CommSemiring R] [Primcodable R] [IsComputableSemiring R]
    {k₁ k₂ : ℕ} : Computable₂ (fun (x : (Fin k₁ → R) × (Fin k₂ → R))
      (p : MvPolynomial (Fin k₁ ⊕ Fin k₂) R) ↦ MvPolynomial.eval (Sum.elim x.1 x.2) p) := by
  have happ : Primrec₂ (fun (x : (Fin k₁ → R) × (Fin k₂ → R)) (s : Fin k₁ ⊕ Fin k₂) ↦
      Sum.elim x.1 x.2 s) :=
    Primrec₂.mk <| (Primrec.sumCasesOn
      (Primrec.snd : Primrec fun p : ((Fin k₁ → R) × (Fin k₂ → R)) × (Fin k₁ ⊕ Fin k₂) ↦ p.2)
      (Primrec.fin_app.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
      (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
      ).of_eq fun ⟨_, s⟩ ↦ by cases s <;> rfl
  exact Computable₂.mk <| computable_eval₂ Computable.id
    (happ.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂ Computable.snd

end ComputableRingAndEval

section ArityIndexedSigma

/-- Canonical injective embedding `Fin k ⊕ Fin k → ℕ` (`Sum.inl i ↦ i.1`, `Sum.inr j ↦ k + j.1`). -/
@[expose] def finSumNatEmbed (k : ℕ) : Fin k ⊕ Fin k → ℕ := Sum.elim Fin.val fun j ↦ k + j.val

/-- Definitional unfolding of `MvPolynomial.finSumNatEmbed`. -/
theorem finSumNatEmbed_def (k : ℕ) :
    finSumNatEmbed k = Sum.elim Fin.val fun j ↦ k + j.val := rfl

/-- Left summand evaluation of `MvPolynomial.finSumNatEmbed`. -/
@[simp, grind =] theorem finSumNatEmbed_inl {k : ℕ} (i : Fin k) :
    finSumNatEmbed k (Sum.inl i) = i.val := rfl

/-- Right summand evaluation of `MvPolynomial.finSumNatEmbed`. -/
@[simp, grind =] theorem finSumNatEmbed_inr {k : ℕ} (j : Fin k) :
    finSumNatEmbed k (Sum.inr j) = k + j.val := rfl

/-- `finSumNatEmbed k` is injective. -/
theorem finSumNatEmbed_injective (k : ℕ) : Function.Injective (finSumNatEmbed k) := by
  rintro (i₁ | j₁) (i₂ | j₂) h <;> simp only [finSumNatEmbed_inl, finSumNatEmbed_inr] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private lemma finSumNatEmbed_lt {k : ℕ} (s : Fin k ⊕ Fin k) : finSumNatEmbed k s < 2 * k := by
  rcases s with i | j <;> simp <;> omega

/-- The range of `MvPolynomial.finSumNatEmbed k` is `{v : ℕ | v < 2 * k}`. -/
@[simp, grind =] theorem range_finSumNatEmbed (k : ℕ) :
    Set.range (finSumNatEmbed k) = {v : ℕ | v < 2 * k} := by
  ext v
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ finSumNatEmbed_lt s, fun hv ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hv
  by_cases hvk : v < k
  · exact ⟨Sum.inl ⟨v, hvk⟩, rfl⟩
  · exact ⟨Sum.inr ⟨v - k, by omega⟩, by simp; omega⟩

private lemma primrec_finSumNatEmbed (k : ℕ) : Primrec (finSumNatEmbed k) :=
  (Primrec.sumCasesOn Primrec.id (Primrec.fin_val.comp Primrec.snd).to₂
    (Primrec.nat_add.comp (Primrec.const k) (Primrec.fin_val.comp Primrec.snd)).to₂).of_eq
    fun s ↦ by cases s <;> rfl

section SigmaEquivs

variable {R : Type*} [CommSemiring R]

private lemma rename_killCompl_eq_self {τ : Type*} {ι : τ → ℕ} (hι : Function.Injective ι)
    {P : MvPolynomial ℕ R} (hP : (P.vars : Set ℕ) ⊆ Set.range ι) :
    MvPolynomial.rename ι (P.killCompl hι) = P := by
  classical
  ext m
  by_cases hm : m ∈ Set.range (Finsupp.mapDomain ι)
  · obtain ⟨s, rfl⟩ := hm
    rw [MvPolynomial.coeff_rename_mapDomain ι hι, MvPolynomial.coeff_killCompl]
  · suffices hp0 : P.coeff m = 0 by
      rw [hp0, MvPolynomial.coeff_rename_eq_zero]
      intro s hs
      subst hs
      rw [MvPolynomial.coeff_killCompl, hp0]
    by_contra hne
    apply hm
    rw [Finsupp.mem_range_mapDomain_iff ι hι]
    intro v hv
    by_contra hmv
    exact hv (hP ((MvPolynomial.mem_vars_iff_mem_support v).mpr
      ⟨m, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hmv⟩))

/-- Predicate on `(k, P) : ℕ × MvPolynomial ℕ R` asserting `c ≤ k` and `∀ v ∈ P.vars, v < m * k`. -/
@[expose] def IsArityVarsBounded (c m : ℕ) (kp : ℕ × MvPolynomial ℕ R) : Prop :=
  c ≤ kp.1 ∧ ∀ v ∈ kp.2.vars, v < m * kp.1

/-- Definitional unfolding of `MvPolynomial.IsArityVarsBounded`. -/
theorem isArityVarsBounded_def (c m : ℕ) (kp : ℕ × MvPolynomial ℕ R) :
    IsArityVarsBounded c m kp = (c ≤ kp.1 ∧ ∀ v ∈ kp.2.vars, v < m * kp.1) := rfl

/-- Characterization of `MvPolynomial.IsArityVarsBounded c m kp`. -/
@[simp, grind =] theorem isArityVarsBounded_iff {c m : ℕ} {kp : ℕ × MvPolynomial ℕ R} :
    IsArityVarsBounded c m kp ↔ c ≤ kp.1 ∧ ∀ v ∈ kp.2.vars, v < m * kp.1 := Iff.rfl

/-- Classical decidability of `IsArityVarsBounded c m` for `Primcodable.subtype`. -/
noncomputable instance instDecidablePredIsArityVarsBounded (c m : ℕ) :
    DecidablePred (IsArityVarsBounded c m (R := R)) := Classical.decPred _

private lemma isArityVarsBounded_rename_of_lt {τ : Type*} {c m k : ℕ} (hk : c ≤ k) {ι : τ → ℕ}
    (hlt : ∀ x : τ, ι x < m * k) (p : MvPolynomial τ R) :
    IsArityVarsBounded c m (k, MvPolynomial.rename ι p) := isArityVarsBounded_iff.mpr
  ⟨hk, fun v hv ↦ by obtain ⟨x, _, rfl⟩ := MvPolynomial.mem_vars_rename ι p hv; exact hlt x⟩

private noncomputable def equivSigmaGeOfEmbed (c m : ℕ) (F : ℕ → Type*) (ι : ∀ k, F k → ℕ)
    (hι : ∀ k, Function.Injective (ι k)) (hrng : ∀ k v, v < m * k ↔ v ∈ Set.range (ι k)) :
    (Σ k : {k : ℕ // c ≤ k}, MvPolynomial (F k.val) R) ≃
      {kp : ℕ × MvPolynomial ℕ R // IsArityVarsBounded c m kp} :=
  ⟨fun s ↦ ⟨(s.1.val, MvPolynomial.rename (ι s.1.val) s.2),
      isArityVarsBounded_rename_of_lt s.1.property (fun x ↦ (hrng s.1.val
          (ι s.1.val x)).mpr ⟨x, rfl⟩) s.2⟩,
    fun kp ↦ ⟨⟨kp.val.1, (isArityVarsBounded_iff.mp kp.property).1⟩, kp.val.2.killCompl
        (hι kp.val.1)⟩,
    fun ⟨⟨k, _⟩, p⟩ ↦ Sigma.ext rfl (heq_of_eq (MvPolynomial.killCompl_rename_app (hι k) p)),
    fun ⟨⟨k, _⟩, hP⟩ ↦ Subtype.ext <| Prod.ext rfl <| rename_killCompl_eq_self (hι k) fun v hv ↦
      (hrng k v).mp ((isArityVarsBounded_iff.mp hP).2 v hv)⟩

variable (R) in
/-- Equivalence between `Σ k : ℕ, MvPolynomial (Fin k) R` and `IsArityVarsBounded 0 1` pairs. -/
noncomputable def equivSigmaFin : (Σ k : ℕ, MvPolynomial (Fin k) R) ≃
    {kp : ℕ × MvPolynomial ℕ R // IsArityVarsBounded 0 1 kp} :=
  (Equiv.sigmaCongrLeft ⟨fun k : ℕ ↦ (⟨k, Nat.zero_le k⟩ : {k : ℕ // 0 ≤ k}), Subtype.val,
    fun _ ↦ rfl, fun _ ↦ rfl⟩).trans <| equivSigmaGeOfEmbed 0 1 Fin (fun _ ↦ Fin.val)
      (fun _ ↦ Fin.val_injective) fun _ v ↦ by
        simp only [one_mul]
        exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩

variable (R) in
/-- Definitional unfolding of `MvPolynomial.equivSigmaFin` on values. -/
theorem equivSigmaFin_def (s : Σ k : ℕ, MvPolynomial (Fin k) R) :
    ((equivSigmaFin R s) : ℕ × MvPolynomial ℕ R) =
      (s.1, MvPolynomial.rename Fin.val s.2) := by rfl

/-- Coercing `equivSigmaFin R s` to `ℕ × MvPolynomial ℕ R` renames along `Fin.val`. -/
@[simp, grind =] theorem coe_equivSigmaFin (s : Σ k : ℕ, MvPolynomial (Fin k) R) :
    ((equivSigmaFin R s) : ℕ × MvPolynomial ℕ R) =
      (s.1, MvPolynomial.rename Fin.val s.2) := by rfl

/-- Inverse evaluation of `MvPolynomial.equivSigmaFin`. -/
@[simp, grind =] theorem equivSigmaFin_symm_apply
    (kp : {kp : ℕ × MvPolynomial ℕ R // IsArityVarsBounded 0 1 kp}) :
    (equivSigmaFin R).symm kp = ⟨kp.val.1, kp.val.2.killCompl Fin.val_injective⟩ := by rfl

variable (R) in
/-- Equivalence for `Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.1) R`. -/
noncomputable def equivSigmaFinGe (c : ℕ) : (Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val) R) ≃
    {kp : ℕ × MvPolynomial ℕ R // IsArityVarsBounded c 1 kp} :=
  equivSigmaGeOfEmbed c 1 Fin (fun _ ↦ Fin.val) (fun _ ↦ Fin.val_injective) fun _ v ↦ by
    simp only [one_mul]
    exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩

variable (R) in
/-- Definitional unfolding of `MvPolynomial.equivSigmaFinGe` on values. -/
theorem equivSigmaFinGe_def (c : ℕ) (s : Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val) R) :
    ((equivSigmaFinGe R c s) : ℕ × MvPolynomial ℕ R) =
      (s.1.val, MvPolynomial.rename Fin.val s.2) := by rfl

/-- Coercing `equivSigmaFinGe R c s` to `ℕ × MvPolynomial ℕ R` renames along `Fin.val`. -/
@[simp, grind =] theorem coe_equivSigmaFinGe {c : ℕ}
    (s : Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val) R) :
    ((equivSigmaFinGe R c s) : ℕ × MvPolynomial ℕ R) =
      (s.1.val, MvPolynomial.rename Fin.val s.2) := by rfl

/-- Inverse evaluation of `MvPolynomial.equivSigmaFinGe`. -/
@[simp, grind =] theorem equivSigmaFinGe_symm_apply {c : ℕ}
    (kp : {kp : ℕ × MvPolynomial ℕ R // IsArityVarsBounded c 1 kp}) :
    (equivSigmaFinGe R c).symm kp =
      ⟨⟨kp.val.1, (isArityVarsBounded_iff.mp kp.property).1⟩, kp.val.2.killCompl
          Fin.val_injective⟩ := by
  rfl

variable (R) in
/-- Equivalence for `Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.1 ⊕ Fin k.1) R`. -/
noncomputable def equivSigmaFinSumGe (c : ℕ) :
    (Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val ⊕ Fin k.val) R) ≃
      {kp : ℕ × MvPolynomial ℕ R // IsArityVarsBounded c 2 kp} :=
  equivSigmaGeOfEmbed c 2 (fun k ↦ Fin k ⊕ Fin k) finSumNatEmbed finSumNatEmbed_injective
    fun _ v ↦ by rw [range_finSumNatEmbed, Set.mem_ofPred_eq]

variable (R) in
/-- Definitional unfolding of `MvPolynomial.equivSigmaFinSumGe` on values. -/
theorem equivSigmaFinSumGe_def (c : ℕ)
    (s : Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val ⊕ Fin k.val) R) :
    ((equivSigmaFinSumGe R c s) : ℕ × MvPolynomial ℕ R) =
      (s.1.val, MvPolynomial.rename (finSumNatEmbed s.1.val) s.2) := by rfl

/-- Coercing `equivSigmaFinSumGe R c s` to `ℕ × MvPolynomial ℕ R` renames along
`finSumNatEmbed`. -/
@[simp, grind =] theorem coe_equivSigmaFinSumGe {c : ℕ}
    (s : Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val ⊕ Fin k.val) R) :
    ((equivSigmaFinSumGe R c s) : ℕ × MvPolynomial ℕ R) =
      (s.1.val, MvPolynomial.rename (finSumNatEmbed s.1.val) s.2) := by rfl

/-- Inverse evaluation of `MvPolynomial.equivSigmaFinSumGe`. -/
@[simp, grind =] theorem equivSigmaFinSumGe_symm_apply {c : ℕ}
    (kp : {kp : ℕ × MvPolynomial ℕ R // IsArityVarsBounded c 2 kp}) :
    (equivSigmaFinSumGe R c).symm kp = ⟨⟨kp.val.1, (isArityVarsBounded_iff.mp kp.property).1⟩,
      kp.val.2.killCompl (finSumNatEmbed_injective kp.val.1)⟩ := by rfl

end SigmaEquivs

section PrimcodableSigma

variable {R : Type*} [CommSemiring R] [Primcodable R]

private noncomputable def natVarBound (P : MvPolynomial ℕ R) : ℕ :=
  (Finsupp.toNormalizedList P.coeff).foldr
    (fun da acc ↦ max ((Finsupp.toNormalizedList da.1).foldr (fun ve m ↦ max (ve.1 + 1) m) 0) acc) 0

private lemma natVarBound_le_iff {P : MvPolynomial ℕ R} {B : ℕ} :
    natVarBound P ≤ B ↔ ∀ v ∈ P.vars, v < B := by
  let innerMax : ((ℕ →₀ ℕ) × R) → ℕ := fun da ↦
    (Finsupp.toNormalizedList da.1).foldr (fun ve m ↦ max (ve.1 + 1) m) 0
  have hinner : ∀ (L : List (ℕ × ℕ)),
      L.foldr (fun ve m ↦ max (ve.1 + 1) m) 0 ≤ B ↔ ∀ ve ∈ L, ve.1 < B := fun L ↦ by
    simpa [Nat.succ_le_iff] using foldr_max_le_iff L (fun ve ↦ ve.1 + 1) B
  rw [natVarBound, foldr_max_le_iff _ innerMax B]
  refine ⟨fun h v hv ↦ ?_, fun h da hda ↦ (hinner _).mpr fun ve hve ↦ ?_⟩
  · obtain ⟨d, hdP, hvd⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv
    exact (hinner _).mp (h (d, P.coeff d) (Finsupp.mem_toNormalizedList_iff.mpr ⟨hdP, rfl⟩))
      (v, d v) (Finsupp.mem_toNormalizedList_iff.mpr ⟨hvd, rfl⟩)
  · exact h ve.1 ((MvPolynomial.mem_vars_iff_mem_support ve.1).mpr
      ⟨da.1, (Finsupp.mem_toNormalizedList_iff.mp hda).1,
        (Finsupp.mem_toNormalizedList_iff.mp hve).1⟩)

private lemma primrec_natVarBound : Primrec (natVarBound : MvPolynomial ℕ R → ℕ) := by
  have hstep1 : Primrec₂ fun (_ : ℕ →₀ ℕ) (p : (ℕ × ℕ) × ℕ) ↦ max (p.1.1 + 1) p.2 := Primrec₂.mk <|
    Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  have hmon : Primrec fun d : ℕ →₀ ℕ ↦
      (Finsupp.toNormalizedList d).foldr (fun ve m ↦ max (ve.1 + 1) m) 0 :=
    (Finsupp.primrec_foldr_toNormalizedList Primrec.id (Primrec.const 0) hstep1).of_eq fun _ ↦ rfl
  have hstep2 : Primrec₂ fun (_ : MvPolynomial ℕ R) (p : ((ℕ →₀ ℕ) × R) × ℕ) ↦
      max ((Finsupp.toNormalizedList p.1.1).foldr (fun ve m ↦ max (ve.1 + 1) m) 0) p.2 :=
    Primrec₂.mk <| Primrec.nat_max.comp
      (hmon.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)
  exact (Finsupp.primrec_foldr_toNormalizedList primrec_coeff_finsupp
    (Primrec.const 0) hstep2).of_eq fun _ ↦ rfl

/-- `IsArityVarsBounded c m` is primitive recursive on `ℕ × MvPolynomial ℕ R`. -/
theorem primrecPred_isArityVarsBounded (c m : ℕ) : PrimrecPred (IsArityVarsBounded c m (R := R)) :=
  ((Primrec.nat_le.comp (Primrec.const c) Primrec.fst).and
    ((Primrec.nat_le.comp (primrec_natVarBound.comp Primrec.snd)
      (Primrec.nat_mul.comp (Primrec.const m) Primrec.fst)).of_eq fun _ ↦ natVarBound_le_iff)).of_eq
    fun _ ↦ isArityVarsBounded_iff.symm

/-- Canonical `Primcodable` instance on `{kp // IsArityVarsBounded c m kp}`. -/
noncomputable instance instPrimcodableSubtypeArityVarsBounded (c m : ℕ) :
    Primcodable {kp : ℕ × MvPolynomial ℕ R // IsArityVarsBounded c m kp} :=
  Primcodable.subtype (primrecPred_isArityVarsBounded c m)

/-- Canonical scoped `Primcodable` instance on `Σ k : ℕ, MvPolynomial (Fin k) R`. -/
noncomputable scoped instance instPrimcodableSigmaFin :
    Primcodable (Σ k : ℕ, MvPolynomial (Fin k) R) :=
  Primcodable.ofEquiv _ (equivSigmaFin R)

/-- Canonical scoped `Primcodable` instance on
`Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.1) R`. -/
noncomputable scoped instance instPrimcodableSigmaFinGe {c : ℕ} :
    Primcodable (Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val) R) :=
  Primcodable.ofEquiv _ (equivSigmaFinGe R c)

/-- Canonical scoped `Primcodable` instance on
`Σ k : {k // c ≤ k}, MvPolynomial (Fin k.1 ⊕ Fin k.1) R`. -/
noncomputable scoped instance instPrimcodableSigmaFinSumGe {c : ℕ} :
    Primcodable (Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val ⊕ Fin k.val) R) :=
  Primcodable.ofEquiv _ (equivSigmaFinSumGe R c)

private lemma primrec_subtype_arityVarsBounded {τ : Type*} [Primcodable τ] {c m k₀ : ℕ}
    (hk₀ : c ≤ k₀) {ι : τ → ℕ} (hι : Function.Injective ι) (hιp : Primrec ι)
    (hlt : ∀ x : τ, ι x < m * k₀) : Primrec (fun p : MvPolynomial τ R ↦
      (⟨(k₀, MvPolynomial.rename ι p), isArityVarsBounded_rename_of_lt hk₀ hlt p⟩ :
        {kp : ℕ × MvPolynomial ℕ R // IsArityVarsBounded c m kp})) :=
  Primrec.subtype_mk (hp := primrecPred_isArityVarsBounded c m)
    (h := isArityVarsBounded_rename_of_lt hk₀ hlt)
    ((Primrec.const k₀).pair (primrec_rename_of_injective (R := R) hι hιp))

/-- Fiber embedding `p ↦ (⟨k₀, p⟩ : Σ k : ℕ, MvPolynomial (Fin k) R)` is primitive recursive. -/
theorem primrec_sigmaFin_mk (k₀ : ℕ) :
    Primrec (fun p : MvPolynomial (Fin k₀) R ↦ (⟨k₀, p⟩ : Σ k : ℕ, MvPolynomial (Fin k) R)) :=
  ((Primrec.of_equiv_symm (e := equivSigmaFin R)).comp (primrec_subtype_arityVarsBounded
    (Nat.zero_le k₀) Fin.val_injective Primrec.fin_val fun i ↦ by simp)).of_eq fun p ↦ by
      rw [equivSigmaFin_symm_apply]
      exact Sigma.ext rfl (heq_of_eq (MvPolynomial.killCompl_rename_app Fin.val_injective p))

/-- Computability of the fiber section embedding into `Σ k : ℕ, MvPolynomial (Fin k) R`. -/
theorem computable_sigmaFin_mk (k₀ : ℕ) :
    Computable (fun p : MvPolynomial (Fin k₀) R ↦ (⟨k₀, p⟩ : Σ k : ℕ, MvPolynomial (Fin k) R)) :=
  (primrec_sigmaFin_mk k₀).to_comp

/-- Fiber embedding into `Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.1) R` is `Primrec`. -/
theorem primrec_sigmaFinGe_mk {c k₀ : ℕ} (hk₀ : c ≤ k₀) : Primrec (fun p : MvPolynomial (Fin k₀) R ↦
    (⟨⟨k₀, hk₀⟩, p⟩ : Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val) R)) :=
  ((Primrec.of_equiv_symm (e := equivSigmaFinGe R c)).comp (primrec_subtype_arityVarsBounded hk₀
    Fin.val_injective Primrec.fin_val fun i ↦ by simp)).of_eq fun p ↦ by
      rw [equivSigmaFinGe_symm_apply]
      exact Sigma.ext rfl (heq_of_eq (MvPolynomial.killCompl_rename_app Fin.val_injective p))

/-- Computability of fiber embedding into `Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.1) R`. -/
theorem computable_sigmaFinGe_mk {c k₀ : ℕ} (hk₀ : c ≤ k₀) :
    Computable (fun p : MvPolynomial (Fin k₀) R ↦
      (⟨⟨k₀, hk₀⟩, p⟩ : Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val) R)) :=
  (primrec_sigmaFinGe_mk hk₀).to_comp

/-- Fiber embedding into `Σ k : {k // c ≤ k}, MvPolynomial (Fin k.1 ⊕ Fin k.1) R` is `Primrec`. -/
theorem primrec_sigmaFinSumGe_mk {c k₀ : ℕ} (hk₀ : c ≤ k₀) :
    Primrec (fun q : MvPolynomial (Fin k₀ ⊕ Fin k₀) R ↦
      (⟨⟨k₀, hk₀⟩, q⟩ : Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val ⊕ Fin k.val) R)) :=
  ((Primrec.of_equiv_symm (e := equivSigmaFinSumGe R c)).comp (primrec_subtype_arityVarsBounded hk₀
    (finSumNatEmbed_injective k₀) (primrec_finSumNatEmbed k₀) finSumNatEmbed_lt)).of_eq fun q ↦ by
      rw [equivSigmaFinSumGe_symm_apply]
      exact Sigma.ext rfl (heq_of_eq
        (MvPolynomial.killCompl_rename_app (finSumNatEmbed_injective k₀) q))

/-- Computability of fiber embedding into `Σ k, MvPolynomial (Fin k.1 ⊕ Fin k.1) R`. -/
theorem computable_sigmaFinSumGe_mk {c k₀ : ℕ} (hk₀ : c ≤ k₀) :
    Computable (fun q : MvPolynomial (Fin k₀ ⊕ Fin k₀) R ↦
      (⟨⟨k₀, hk₀⟩, q⟩ : Σ k : {k : ℕ // c ≤ k}, MvPolynomial (Fin k.val ⊕ Fin k.val) R)) :=
  (primrec_sigmaFinSumGe_mk hk₀).to_comp

end PrimcodableSigma

end ArityIndexedSigma

section NonVacuity

/-- Non-vacuity witness: `MvPolynomial (Fin 2) ℤ` is a computable commutative ring. -/
theorem isComputableRing_mvPolynomial_fin2_int : IsComputableRing (MvPolynomial (Fin 2) ℤ) :=
  inferInstance

/-- Non-vacuity witness: distinct polynomials in `MvPolynomial (Fin 2) ℤ` have distinct codes. -/
theorem encode_mvPolynomial_fin2_int_ne :
    encode ((X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) ℤ)) ≠
      encode ((X 1 ^ 2 - X 0 : MvPolynomial (Fin 2) ℤ)) ∧
    encode (⟨⟨2, by omega⟩, (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) ℤ)⟩ :
        Σ k : {k : ℕ // 1 ≤ k}, MvPolynomial (Fin k.val) ℤ) ≠
      encode (⟨⟨2, by omega⟩, (X 1 ^ 2 - X 0 : MvPolynomial (Fin 2) ℤ)⟩ :
        Σ k : {k : ℕ // 1 ≤ k}, MvPolynomial (Fin k.val) ℤ) := by
  have hne : (X 0 ^ 2 - X 1 : MvPolynomial (Fin 2) ℤ) ≠ X 1 ^ 2 - X 0 := fun h ↦ by
    have hev := congrArg (MvPolynomial.eval ![2, 0]) h
    simp [Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  exact ⟨encode_injective.ne hne, encode_injective.ne fun hs ↦ hne (eq_of_heq (Sigma.mk.inj hs).2)⟩

end NonVacuity

end MvPolynomial

end
