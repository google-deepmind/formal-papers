/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Sequences

/-!
# Pointwise Convergence versus Boolean Independence Dichotomy

This module proves Rosenthal's combinatorial dichotomy for uniformly bounded sequences of
real-valued functions on an arbitrary index type `α`: every sequence `g : ℕ → α → ℝ` with
`∀ n x, |g n x| ≤ 1` admits a subsequence `g ∘ φ` (`StrictMono φ`) that is either pointwise
Cauchy on `α` or admits real thresholds `r < s` whose sublevel sets `{x | g (φ k) x ≤ r}`
and superlevel sets `{x | s ≤ g (φ k) x}` are Booleanly independent on `α`.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.Set.exists_subseq_cauchySeq_or_pairIndependent`: Rosenthal's pointwise-convergence
  versus Boolean-independence dichotomy for uniformly bounded real-valued functions on an
  arbitrary type `α`.

## References

- [F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*][Albiac_Kalton_2016] (2016), Graduate
  Texts in Mathematics 233, ISBN 3-319-31557-9.
- H. P. Rosenthal, *A characterization of Banach spaces containing `ℓ¹`*, Proc. Natl. Acad. Sci.
  U.S.A. 71 (1974), 2411–2413.
- J. Diestel, *Sequences and Series in Banach Spaces*, Graduate Texts in Mathematics 92,
  Springer-Verlag, New York, 1984, Chapter XI.

## Tags

Rosenthal dichotomy, pointwise convergence, Boolean independence, subsequence
-/

open Filter
open scoped Topology

namespace PaperLib.Set

public section

private def IsPairIndep {α : Type*} (A B : ℕ → Set α) : Prop :=
  ∀ I J : Finset ℕ, Disjoint I J → ((⋂ i ∈ I, A i) ∩ (⋂ j ∈ J, B j)).Nonempty

private def IsPairConv {α : Type*} (A B : ℕ → Set α) : Prop :=
  ∀ x : α, (∀ᶠ n in atTop, x ∉ A n) ∨ (∀ᶠ n in atTop, x ∉ B n)

private def IsPairConvOn {α : Type*} (A B : ℕ → Set α) (T : Set α) (M : Set ℕ) : Prop :=
  ∀ x ∈ T, ¬ ({n ∈ M | x ∈ A n}.Infinite ∧ {n ∈ M | x ∈ B n}.Infinite)

private def PairBadOn {α : Type*} (A B : ℕ → Set α) (T : Set α) (M : Set ℕ) : Prop :=
  ∀ N ⊆ M, N.Infinite → ¬ IsPairConvOn A B T N

private lemma PairBadOn.nonempty {α : Type*} {A B : ℕ → Set α} {T : Set α} {M : Set ℕ}
    (hM : M.Infinite) (h : PairBadOn A B T M) : T.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  exact h M Set.Subset.rfl hM (fun _ hx ↦ hx.elim)

private lemma exists_pair_split {α ι : Type*} [Finite ι] {A B : ℕ → Set α}
    {T : ι → Set α} {M : Set ℕ} (hM : M.Infinite) (hbad : ∀ j, PairBadOn A B (T j) M) :
    ∃ n ∈ M, ∃ M' ⊆ M, M'.Infinite ∧ (∀ m ∈ M', n < m) ∧
      ∀ j, PairBadOn A B (T j ∩ A n) M' ∧ PairBadOn A B (T j ∩ B n) M' := by
  classical
  by_contra hno
  push Not at hno
  -- Step 1: When no simultaneous split exists, every infinite `S ⊆ M` yields a strictly larger
  -- index `n ∈ S` and an infinite tail `S' ⊆ S ∩ (n, ∞)` on which some `T j ∩ C` is convergent.
  have hstep_ex : ∀ (S : {S : Set ℕ // S ⊆ M ∧ S.Infinite}),
      ∃ (n : ℕ) (S' : {S : Set ℕ // S ⊆ M ∧ S.Infinite}) (j : ι) (c : Bool),
        n ∈ S.val ∧ (∀ m ∈ S'.val, n < m) ∧ S'.val ⊆ S.val ∧
          IsPairConvOn A B (T j ∩ (if c then A n else B n)) S'.val := by
    intro ⟨S, hSM, hSinf⟩
    obtain ⟨n, hnS⟩ := hSinf.nonempty
    let S₁ : Set ℕ := S ∩ Set.Ioi n
    have hS₁_inf : S₁.Infinite :=
      (hSinf.sdiff (Set.finite_le_nat n)).mono
        (show S \ {m : ℕ | m ≤ n} ⊆ S₁ from fun m hm ↦ ⟨hm.1, Set.mem_Ioi.mpr (not_le.mp hm.2)⟩)
    have hS₁_sub : S₁ ⊆ M := fun m hm ↦ hSM hm.1
    obtain ⟨j, hj⟩ := hno n (hSM hnS) S₁ hS₁_sub hS₁_inf (fun _ hm ↦ hm.2)
    obtain ⟨c, hc⟩ : ∃ c : Bool, ¬ PairBadOn A B (T j ∩ (if c then A n else B n)) S₁ :=
      if hA : PairBadOn A B (T j ∩ A n) S₁ then ⟨false, fun hB ↦ hj hA hB⟩ else ⟨true, hA⟩
    simp only [PairBadOn, not_forall, not_not] at hc
    obtain ⟨N, hNS₁, hNinf, hNconv⟩ := hc
    exact ⟨n, ⟨N, hNS₁.trans hS₁_sub, hNinf⟩, j, c, hnS,
      fun m hm ↦ (hNS₁ hm).2, fun m hm ↦ (hNS₁ hm).1, hNconv⟩
  -- Step 2: Iterate `hstep_ex` to form a nested chain `Sseq` and strictly increasing `nSeq`.
  let nextS (S : {S : Set ℕ // S ⊆ M ∧ S.Infinite}) : {S : Set ℕ // S ⊆ M ∧ S.Infinite} :=
    (hstep_ex S).choose_spec.choose
  let Sseq : ℕ → {S : Set ℕ // S ⊆ M ∧ S.Infinite} :=
    Nat.rec ⟨M, Set.Subset.rfl, hM⟩ (fun _ prev ↦ nextS prev)
  let nSeq : ℕ → ℕ := fun r ↦ (hstep_ex (Sseq r)).choose
  let jSeq : ℕ → ι := fun r ↦ (hstep_ex (Sseq r)).choose_spec.choose_spec.choose
  let cSeq : ℕ → Bool := fun r ↦ (hstep_ex (Sseq r)).choose_spec.choose_spec.choose_spec.choose
  have hspec (r : ℕ) : nSeq r ∈ (Sseq r).val ∧ (∀ m ∈ (Sseq (r + 1)).val, nSeq r < m) ∧
      (Sseq (r + 1)).val ⊆ (Sseq r).val ∧
      IsPairConvOn A B (T (jSeq r) ∩ (if cSeq r then A (nSeq r) else B (nSeq r)))
        (Sseq (r + 1)).val :=
    (hstep_ex (Sseq r)).choose_spec.choose_spec.choose_spec.choose_spec
  have hS_anti : ∀ {r₁ r₂}, r₁ ≤ r₂ → (Sseq r₂).val ⊆ (Sseq r₁).val := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hspec _).2.2.1.trans ih
  have hn_mono : StrictMono nSeq := strictMono_nat_of_lt_succ fun r ↦
    (hspec r).2.1 (nSeq (r + 1)) (hspec (r + 1)).1
  -- Step 3: Pigeonhole on the finite pair `(jSeq r, cSeq r)` produces an infinite fiber `I`;
  -- its image `N = nSeq '' I` contradicts `PairBadOn A B (T j₀) M`.
  obtain ⟨⟨j₀, c₀⟩, hfib_inf⟩ := Finite.exists_infinite_fiber (fun r : ℕ ↦ (jSeq r, cSeq r))
  let I : Set ℕ := (fun r : ℕ ↦ (jSeq r, cSeq r)) ⁻¹' {(j₀, c₀)}
  let N : Set ℕ := nSeq '' I
  have hN_sub : N ⊆ M := by
    rintro _ ⟨r, -, rfl⟩
    exact (Sseq r).property.1 (hspec r).1
  have hN_inf : N.Infinite := (Set.infinite_coe_iff.mp hfib_inf).image hn_mono.injective.injOn
  refine hbad j₀ N hN_sub hN_inf fun x hxT ⟨hAinf, hBinf⟩ ↦ ?_
  have hCinf : {m ∈ N | x ∈ (if c₀ then A m else B m)}.Infinite := by
    cases c₀
    · simpa using hBinf
    · simpa using hAinf
  obtain ⟨m₀, ⟨⟨r₀, hr₀I, rfl⟩, hxm₀⟩⟩ := hCinf.nonempty
  have hr₀_eq : jSeq r₀ = j₀ ∧ cSeq r₀ = c₀ := Prod.mk.inj hr₀I
  have hx_in : x ∈ T (jSeq r₀) ∩ (if cSeq r₀ then A (nSeq r₀) else B (nSeq r₀)) := by
    rw [hr₀_eq.1, hr₀_eq.2]; exact ⟨hxT, hxm₀⟩
  have htail_sub : ∀ {P : ℕ → Prop}, {m ∈ N | P m}.Infinite →
      {m ∈ (Sseq (r₀ + 1)).val | P m}.Infinite := by
    intro P hPinf
    have hdiff : ({m ∈ N | P m} \ (nSeq '' Set.Iic r₀)).Infinite :=
      hPinf.sdiff ((Set.finite_le_nat r₀).image nSeq)
    refine hdiff.mono ?_
    rintro m ⟨⟨⟨r, -, rfl⟩, hPm⟩, hnot⟩
    have hr_gt : r₀ < r := by
      by_contra hle
      exact hnot ⟨r, not_lt.mp hle, rfl⟩
    exact ⟨hS_anti (Nat.succ_le_of_lt hr_gt) (hspec r).1, hPm⟩
  exact (hspec r₀).2.2.2 x hx_in ⟨htail_sub hAinf, htail_sub hBinf⟩

private structure PairTree {α : Type*} (A B : ℕ → Set α) (k : ℕ) where
  idx : Fin k → ℕ
  tail : Set ℕ
  strictMono : StrictMono idx
  infinite_tail : tail.Infinite
  idx_lt_tail : ∀ m ∈ tail, ∀ i : Fin k, idx i < m
  bad : ∀ ε : Fin k → Bool,
    PairBadOn A B (⋂ i : Fin k, if ε i then A (idx i) else B (idx i)) tail

private def PairTree.empty {α : Type*} {A B : ℕ → Set α}
    (hbad0 : PairBadOn A B Set.univ Set.univ) : PairTree A B 0 where
  idx := Fin.elim0
  tail := Set.univ
  strictMono i := Fin.elim0 i
  infinite_tail := Set.infinite_univ
  idx_lt_tail _ _ i := Fin.elim0 i
  bad _ := by simpa using hbad0

private noncomputable def PairTree.step {α : Type*} {A B : ℕ → Set α} {k : ℕ}
    (t : PairTree A B k) : PairTree A B (k + 1) :=
  let h := exists_pair_split t.infinite_tail t.bad
  let n := h.choose
  let hnM := h.choose_spec.1
  let M' := h.choose_spec.2.choose
  let hM'sub := h.choose_spec.2.choose_spec.1
  let hM'inf := h.choose_spec.2.choose_spec.2.1
  let hM'gt := h.choose_spec.2.choose_spec.2.2.1
  let hM'bad := h.choose_spec.2.choose_spec.2.2.2
  let φ' : Fin (k + 1) → ℕ := Fin.snoc t.idx n
  have hφ'_mono : StrictMono φ' := by
    intro a b
    refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · refine Fin.lastCases (fun hlt ↦ (lt_irrefl _ hlt).elim) (fun a' _ ↦ ?_) a
      simpa [φ'] using t.idx_lt_tail n hnM a'
    · refine Fin.lastCases (fun hlt ↦ ?_) (fun a' hab' ↦ ?_) a
      · have hb' : (b' : ℕ) < k := b'.isLt
        have hlt' : k < (b' : ℕ) := hlt
        omega
      · simpa [φ'] using t.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab')
  have hM'gt' : ∀ m ∈ M', ∀ i : Fin (k + 1), φ' i < m := by
    intro m hm i
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simpa [φ'] using hM'gt m hm
    · simpa [φ'] using t.idx_lt_tail m (hM'sub hm) i'
  have hbad' : ∀ ε : Fin (k + 1) → Bool,
      PairBadOn A B (⋂ i : Fin (k + 1), if ε i then A (φ' i) else B (φ' i)) M' := by
    intro ε
    let ε₀ : Fin k → Bool := fun i ↦ ε (Fin.castSucc i)
    have hinter : (⋂ i : Fin (k + 1), if ε i then A (φ' i) else B (φ' i)) =
        (⋂ i : Fin k, if ε₀ i then A (t.idx i) else B (t.idx i)) ∩
          (if ε (Fin.last k) then A n else B n) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro hx
        exact ⟨fun i ↦ by simpa [φ', ε₀] using hx (Fin.castSucc i),
          by simpa [φ'] using hx (Fin.last k)⟩
      · rintro ⟨hx0, hxl⟩ i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa [φ'] using hxl
        · simpa [φ', ε₀] using hx0 i'
    rw [hinter]
    cases hlast : ε (Fin.last k)
    · simpa using (hM'bad ε₀).2
    · simpa using (hM'bad ε₀).1
  ⟨φ', M', hφ'_mono, hM'inf, hM'gt', hbad'⟩

private noncomputable def buildPairTree {α : Type*} (A B : ℕ → Set α)
    (hbad0 : PairBadOn A B Set.univ Set.univ) : (k : ℕ) → PairTree A B k
  | 0 => PairTree.empty hbad0
  | k + 1 => (buildPairTree A B hbad0 k).step

private lemma buildPairTree_castSucc {α : Type*} (A B : ℕ → Set α)
    (hbad0 : PairBadOn A B Set.univ Set.univ) (k : ℕ) (i : Fin k) :
    (buildPairTree A B hbad0 (k + 1)).idx (Fin.castSucc i) =
      (buildPairTree A B hbad0 k).idx i := by
  simp [buildPairTree, PairTree.step]

private lemma exists_subseq_pairIndep_or_pairConv {α : Type*} (A B : ℕ → Set α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (IsPairIndep (A ∘ φ) (B ∘ φ) ∨ IsPairConv (A ∘ φ) (B ∘ φ)) := by
  classical
  by_cases hbad0 : PairBadOn A B Set.univ Set.univ
  · -- Step 1: When `Set.univ` is bad for `Set.univ`, grow the `PairTree` inductively and extract
    -- `φ` so that all finite intersections `⋂ i < K, (if ε i then A (φ i) else B (φ i))` are bad.
    let tree := buildPairTree A B hbad0
    let φ : ℕ → ℕ := fun k ↦ (tree (k + 1)).idx (Fin.last k)
    have heq_φ : ∀ (k j : ℕ) (hjk : j < k), (tree k).idx ⟨j, hjk⟩ = φ j := by
      intro k
      induction k with
      | zero => intro _ hjk; omega
      | succ k ih =>
        intro j hjk
        by_cases hj : j = k
        · subst hj; rfl
        · have hj' : j < k := by omega
          exact (buildPairTree_castSucc A B hbad0 k ⟨j, hj'⟩).trans (ih j hj')
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      have hlt : (tree (k + 2)).idx ⟨k, by omega⟩ < (tree (k + 2)).idx ⟨k + 1, by omega⟩ :=
        (tree (k + 2)).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      rwa [heq_φ (k + 2) k (by omega), heq_φ (k + 2) (k + 1) (by omega)] at hlt
    refine ⟨φ, hφ_mono, Or.inl fun I J hIJ ↦ ?_⟩
    let K : ℕ := (I ∪ J).sup id + 1
    let ε : Fin K → Bool := fun i ↦ decide (i.val ∈ I)
    obtain ⟨x, hx⟩ := ((tree K).bad ε).nonempty (tree K).infinite_tail
    refine ⟨x, ?_, ?_⟩
    · simp only [Set.mem_iInter, Function.comp_apply]
      intro i hiI
      have hiK : i < K := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left J hiI))
      have hxi := Set.mem_iInter.mp hx ⟨i, hiK⟩
      have hε : ε ⟨i, hiK⟩ = true := by simp [ε, hiI]
      simp only [hε, ↓reduceIte, heq_φ K i hiK] at hxi
      exact hxi
    · simp only [Set.mem_iInter, Function.comp_apply]
      intro j hjJ
      have hjK : j < K := Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right I hjJ))
      have hjI : j ∉ I := Finset.disjoint_right.mp hIJ hjJ
      have hxj := Set.mem_iInter.mp hx ⟨j, hjK⟩
      have hε : ε ⟨j, hjK⟩ = false := by simp [ε, hjI]
      simp only [hε, Bool.false_eq_true, ↓reduceIte, heq_φ K j hjK] at hxj
      exact hxj
  · -- Step 2: Otherwise `Set.univ` is not bad for `Set.univ`; enumerate a convergent infinite `N`.
    simp only [PairBadOn, not_forall, not_not] at hbad0
    obtain ⟨N, -, hNinf, hNconv⟩ := hbad0
    have : Infinite N := hNinf.to_subtype
    let φ : ℕ → ℕ := fun k ↦ (Nat.Subtype.orderIsoOfNat N k).val
    have hφ_mono : StrictMono φ := fun _ _ h ↦ (Nat.Subtype.orderIsoOfNat N).strictMono h
    have hφ_mem (k : ℕ) : φ k ∈ N := (Nat.Subtype.orderIsoOfNat N k).property
    refine ⟨φ, hφ_mono, Or.inr fun x ↦ ?_⟩
    have hnotboth := hNconv x trivial
    have hfin_to_ev : ∀ {C : ℕ → Set α}, ¬ {n ∈ N | x ∈ C n}.Infinite →
        ∀ᶠ k in atTop, x ∉ C (φ k) := by
      intro C hfin
      rw [Set.not_infinite] at hfin
      have hfin' : {k : ℕ | x ∈ C (φ k)}.Finite :=
        (hfin.preimage (hφ_mono.injective.injOn)).subset fun k hk ↦ ⟨hφ_mem k, hk⟩
      obtain ⟨M, hM⟩ := hfin'.bddAbove
      rw [Filter.eventually_atTop]
      exact ⟨M + 1, fun k hk hxk ↦ absurd (hM hxk) (by omega)⟩
    by_cases hA : {n ∈ N | x ∈ A n}.Infinite
    · exact Or.inr (hfin_to_ev fun hB ↦ hnotboth ⟨hA, hB⟩)
    · exact Or.inl (hfin_to_ev hA)

private lemma IsPairConv.comp_strictMono {α : Type*} {A B : ℕ → Set α}
    (h : IsPairConv A B) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsPairConv (A ∘ ψ) (B ∘ ψ) := fun x ↦
  (h x).imp (fun hA ↦ hψ.tendsto_atTop.eventually hA) (fun hB ↦ hψ.tendsto_atTop.eventually hB)

private lemma eventually_not_mem_of_shift {α : Type*} {C : ℕ → Set α} {φ : ℕ → ℕ}
    {x : α} (j : ℕ) (hC : ∀ᶠ n in atTop, x ∉ C (φ (n + j))) :
    ∀ᶠ n in atTop, x ∉ C (φ n) := by
  rw [Filter.eventually_atTop] at hC ⊢
  obtain ⟨N, hN⟩ := hC
  refine ⟨N + j, fun n hn ↦ ?_⟩
  have h' := hN (n - j) (by omega)
  rwa [show n - j + j = n by omega] at h'

private lemma IsPairConv.of_shift {α : Type*} {A B : ℕ → Set α} {φ : ℕ → ℕ} (j : ℕ)
    (h : IsPairConv (A ∘ fun n ↦ φ (n + j)) (B ∘ fun n ↦ φ (n + j))) :
    IsPairConv (A ∘ φ) (B ∘ φ) := fun x ↦
  (h x).imp (eventually_not_mem_of_shift j) (eventually_not_mem_of_shift j)

private noncomputable def diagSubseqRec
    (hstep : ∀ _ : ℕ, ∀ φ : ℕ → ℕ, StrictMono φ → { ψ : ℕ → ℕ // StrictMono ψ }) :
    ℕ → { φ : ℕ → ℕ // StrictMono φ }
  | 0 => ⟨id, strictMono_id⟩
  | k + 1 =>
    let p := diagSubseqRec hstep k
    ⟨p.val ∘ (hstep k p.val p.property).val, p.property.comp (hstep k p.val p.property).property⟩

private lemma exists_diag_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hP_sub : ∀ k {φ ψ : ℕ → ℕ}, P k φ → StrictMono ψ → P k (φ ∘ ψ))
    (hP_shift : ∀ k (φ : ℕ → ℕ), P k (fun n ↦ φ (n + k)) → P k φ)
    (hstep : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, P k σ := by
  let stepFn (k : ℕ) (φ : ℕ → ℕ) (hφ : StrictMono φ) : { ψ : ℕ → ℕ // StrictMono ψ } :=
    ⟨(hstep k φ hφ).choose, (hstep k φ hφ).choose_spec.1⟩
  let recPair := diagSubseqRec stepFn
  have hrec (k : ℕ) : (recPair (k + 1)).val =
      (recPair k).val ∘ (stepFn k (recPair k).val (recPair k).property).val := rfl
  have hP_rec (k : ℕ) : P k (recPair (k + 1)).val :=
    (hstep k (recPair k).val (recPair k).property).choose_spec.2
  have hcomp (k d : ℕ) : ∃ g : ℕ →
    ℕ, StrictMono g ∧ (recPair (k + d)).val = (recPair k).val ∘ g := by
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨g, hg, hgd⟩ := ih
      let ψ := (stepFn (k + d) (recPair (k + d)).val (recPair (k + d)).property).val
      let hψ := (stepFn (k + d) (recPair (k + d)).val (recPair (k + d)).property).property
      exact ⟨g ∘ ψ, hg.comp hψ, (hrec (k + d)).trans (congrArg (· ∘ ψ) hgd)⟩
  let σ : ℕ → ℕ := fun k ↦ (recPair (k + 1)).val k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    change (recPair (k + 1)).val k < (recPair (k + 2)).val (k + 1)
    rw [hrec (k + 1), Function.comp_apply]
    exact (recPair (k + 1)).property (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((stepFn (k + 1) (recPair (k + 1)).val (recPair (k + 1)).property).property.id_le (k + 1)))
  refine ⟨σ, hσ_mono, fun k ↦ ?_⟩
  have hmem (n : ℕ) : ∃ m : ℕ, σ (n + k) = (recPair (k + 1)).val m := by
    obtain ⟨g, -, hgd⟩ := hcomp (k + 1) n
    refine ⟨g (n + k), ?_⟩
    change (recPair (n + k + 1)).val (n + k) = _
    rw [show n + k + 1 = k + 1 + n by omega, hgd]
    rfl
  choose g hg using hmem
  have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun n ↦ by
    have hlt : σ (n + k) < σ (n + 1 + k) := hσ_mono (by omega)
    rw [hg n, hg (n + 1)] at hlt
    exact (recPair (k + 1)).property.lt_iff_lt.1 hlt
  exact hP_shift k σ ((funext hg : (fun n ↦ σ (n + k)) = (recPair (k + 1)).val ∘ g) ▸
    hP_sub k (hP_rec k) hg_mono)

private lemma not_pairConv_of_two_limits {α : Type*} {g : ℕ → α → ℝ} {x : α}
    {enum : ℕ → {p : ℚ × ℚ // p.1 < p.2}} (henum : Function.Surjective enum)
    (hconv : ∀ j : ℕ, IsPairConv (fun n ↦ {y : α | g n y ≤ ((enum j).val.1 : ℝ)})
      (fun n ↦ {y : α | ((enum j).val.2 : ℝ) ≤ g n y}))
    {a b : ℝ} {φ₁ φ₂ : ℕ → ℕ} (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂)
    (hab : a < b) (hlim₁ : Tendsto (fun k ↦ g (φ₁ k) x) atTop (𝓝 a))
    (hlim₂ : Tendsto (fun k ↦ g (φ₂ k) x) atTop (𝓝 b)) : False := by
  obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
  obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
  obtain ⟨j, hj⟩ := henum ⟨(p, q), Rat.cast_lt.mp hpq⟩
  have hnot_both : ∀ {C : ℕ → Set α} {ψ : ℕ → ℕ}, StrictMono ψ →
      (∀ᶠ n in atTop, x ∉ C n) → (∀ᶠ k in atTop, x ∈ C (ψ k)) → False := by
    intro C ψ hψ hnot hev
    obtain ⟨k, hk1, hk2⟩ := ((hψ.tendsto_atTop.eventually hnot).and hev).exists
    exact hk1 hk2
  rcases hconv j x with hA | hB
  · refine hnot_both hφ₁ hA ((hlim₁.eventually (Iio_mem_nhds hap)).mono fun k hk ↦ ?_)
    change g (φ₁ k) x ≤ ((enum j).val.1 : ℝ)
    rw [hj]
    exact hk.le
  · refine hnot_both hφ₂ hB ((hlim₂.eventually (Ioi_mem_nhds hqb)).mono fun k hk ↦ ?_)
    change ((enum j).val.2 : ℝ) ≤ g (φ₂ k) x
    rw [hj]
    exact hk.le

/-- **Rosenthal's Pointwise-Convergence vs. Boolean-Independence Dichotomy**: every sequence
`g : ℕ → α → ℝ` of functions bounded uniformly by `1` on an arbitrary type `α` admits a strictly
increasing subsequence `(g ∘ φ)` that is either pointwise Cauchy on `α` or admits thresholds
`r < s` whose sublevel sets `{x | g (φ k) x ≤ r}` and superlevel sets `{x | s ≤ g (φ k) x}` are
Booleanly independent on `α`. -/
theorem exists_subseq_cauchySeq_or_pairIndependent
    {α : Type*} (g : ℕ → α → ℝ) (hg : ∀ n x, |g n x| ≤ 1) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x : α, CauchySeq (fun k ↦ g (φ k) x)) ∨
    (∃ (φ : ℕ → ℕ) (r s : ℝ), StrictMono φ ∧ r < s ∧
      ∀ I J : Finset ℕ, Disjoint I J →
        ((⋂ i ∈ I, {x : α | g (φ i) x ≤ r}) ∩ (⋂ j ∈ J, {x : α | s ≤ g (φ j) x})).Nonempty) := by
  classical
  -- Step 1: Enumerate all ordered rational threshold pairs `(p, q)` with `p < q`.
  let Q := {p : ℚ × ℚ // p.1 < p.2}
  have : Nonempty Q := ⟨⟨(0, 1), by norm_num⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Q
  let A : ℕ → ℕ → Set α := fun j n ↦ {x : α | g n x ≤ ((enum j).val.1 : ℝ)}
  let B : ℕ → ℕ → Set α := fun j n ↦ {x : α | ((enum j).val.2 : ℝ) ≤ g n x}
  -- Step 2: If any rational pair yields an independent subsequence, return the second branch;
  -- otherwise extract a diagonal subsequence `σ` pair-convergent for every rational pair.
  by_cases hInd : ∃ (j : ℕ) (ψ : ℕ → ℕ), StrictMono ψ ∧ IsPairIndep (A j ∘ ψ) (B j ∘ ψ)
  · obtain ⟨j, ψ, hψ, hind⟩ := hInd
    exact Or.inr ⟨ψ, ((enum j).val.1 : ℝ), ((enum j).val.2 : ℝ), hψ,
      Rat.cast_lt.mpr (enum j).property, hind⟩
  · push Not at hInd
    have hstep : ∀ (j : ℕ) (φ : ℕ → ℕ), StrictMono φ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ IsPairConv (A j ∘ (φ ∘ ψ)) (B j ∘ (φ ∘ ψ)) := by
      intro j φ hφ
      obtain ⟨ψ, hψ, hcase⟩ := exists_subseq_pairIndep_or_pairConv (A j ∘ φ) (B j ∘ φ)
      rcases hcase with hind | hconv
      · exact (hInd j (φ ∘ ψ) (hφ.comp hψ) hind).elim
      · exact ⟨ψ, hψ, hconv⟩
    obtain ⟨σ, hσ_mono, hσ_conv⟩ := exists_diag_subseq
      (P := fun j φ ↦ IsPairConv (A j ∘ φ) (B j ∘ φ))
      (fun _ _ _ h hψ ↦ h.comp_strictMono hψ) (fun j _ h ↦ IsPairConv.of_shift j h) hstep
    -- Step 3: Show `(g (σ k) x)` is Cauchy for every `x : α` by ruling out two cluster points.
    refine Or.inl ⟨σ, hσ_mono, fun x ↦ ?_⟩
    have hmem : ∀ k, g (σ k) x ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ abs_le.mp (hg (σ k) x)
    obtain ⟨L₁, -, η₁, hη₁_mono, hη₁_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    suffices hlim : Tendsto (fun k ↦ g (σ k) x) atTop (𝓝 L₁) from hlim.cauchySeq
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε_pos, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ k in atTop, ε ≤ dist (g (σ k) x) L₁ := Filter.frequently_atTop.mpr hfreq
    obtain ⟨ψ, hψ_mono, hψ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
    obtain ⟨L₂, -, η₂, hη₂_mono, hη₂_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun k ↦ hmem (ψ k))
    have hL_ne : L₁ ≠ L₂ := by
      intro heq
      subst heq
      have hdist_lim : Tendsto (fun k ↦ dist (g (σ (ψ (η₂ k))) x) L₁) atTop (𝓝 (dist L₁ L₁)) :=
        hη₂_lim.dist tendsto_const_nhds
      rw [dist_self] at hdist_lim
      have hε_le : ε ≤ 0 := ge_of_tendsto' hdist_lim (fun k ↦ hψ_ge (η₂ k))
      linarith
    have hσ_conv' : ∀ j : ℕ, IsPairConv (fun k ↦ {y : α | g (σ k) y ≤ ((enum j).val.1 : ℝ)})
        (fun k ↦ {y : α | ((enum j).val.2 : ℝ) ≤ g (σ k) y}) := hσ_conv
    rcases lt_or_gt_of_ne hL_ne with hlt | hgt
    · exact not_pairConv_of_two_limits henum hσ_conv' hη₁_mono (hψ_mono.comp hη₂_mono)
        hlt hη₁_lim hη₂_lim
    · exact not_pairConv_of_two_limits henum hσ_conv' (hψ_mono.comp hη₂_mono) hη₁_mono
        hgt hη₂_lim hη₁_lim

end

end PaperLib.Set
