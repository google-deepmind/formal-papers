module

public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList

import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.NotAllEqualSAT.Hardness
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Positive Not-All-Equal Satisfiability and Set Splitting NP-Completeness

This module formalizes positive (monotone) not-all-equal Boolean satisfiability (`positiveNAESAT`),
its width-three (`positiveNAEThreeSAT`) and exact-three distinct-variable
(`positiveNAEEUThreeSAT`) restrictions on CNF formulas over `ℕ` under binary token encoding
`encCNF`, and proves their `NP`-completeness together with the `NP`-completeness of `SetSplitting`
(Garey and Johnson SP4) under standard Lean axioms.

## Main definitions

* `PaperLib.Computability.positiveNAESAT`: positive CNF formulas admitting a not-all-equal
  assignment.
* `PaperLib.Computability.positiveNAEThreeSAT`: positive NAE-satisfiable CNF formulas of clause
  width at most three.
* `PaperLib.Computability.positiveNAEEUThreeSAT`: positive NAE-satisfiable CNF formulas in which
  every clause has three pairwise distinct variables.
* `PaperLib.Computability.SetSplittingInstance`, `PaperLib.Computability.SetSplitting`: set
  splitting / hypergraph 2-colorability decision problem.
* `PaperLib.Computability.positiveNAESATToSetSplitting`: polynomial-time reduction from
  `positiveNAESAT` to `SetSplitting`.

## Main results

* `PaperLib.Computability.mem_positiveNAESAT_iff`: characterization of `positiveNAESAT` by absence
  of negated literals and existence of a truth assignment giving every clause both a true variable
  and a false variable.
* `PaperLib.Computability.positiveNAEEUThreeSAT_npComplete`,
  `PaperLib.Computability.positiveNAEThreeSAT_npComplete`,
  `PaperLib.Computability.positiveNAESAT_npComplete`: `NP`-completeness of all three positive
  not-all-equal satisfiability variants (Schaefer 1978).
* `PaperLib.Computability.setSplitting_npComplete`: `NP`-completeness of set splitting / hypergraph
  2-colorability (Lovász 1973; Garey and Johnson 1979, SP4).

## References

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, 1979, ISBN 0-7167-1045-5 (problems LO3 and SP4).
* T. J. Schaefer, *The complexity of satisfiability problems*, Proceedings of the 10th Annual ACM
  Symposium on Theory of Computing (STOC 1978), 216–226, doi:10.1145/800133.804350.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### CNF formulas, NAE-satisfiability, Set Splitting, and binary token encodings -/

/-- A propositional literal over variable type `V`. -/
abbrev NAELiteral (V : Type*) := V × Bool

/-- A propositional clause as a list of literals. -/
abbrev NAEClause (V : Type*) := List (NAELiteral V)

/-- A CNF formula as a list of clauses. -/
abbrev NAECNF (V : Type*) := List (NAEClause V)

/-- Boolean test checking that every literal in `φ` has positive polarity (`true`). -/
@[expose] def positiveCNFCheck (φ : NAECNF ℕ) : Bool := φ.all fun c ↦ c.all fun l ↦ l.2

private lemma positiveCNFCheck_iff (φ : NAECNF ℕ) :
    positiveCNFCheck φ = true ↔ ∀ c ∈ φ, ∀ l ∈ c, l.2 = true := by simp [positiveCNFCheck]

/-- Evaluate a literal under `σ`. -/
@[expose] def evalNAELit (σ : ℕ → Bool) (l : NAELiteral ℕ) : Bool := σ l.1 == l.2

/-- Evaluate a clause in standard (disjunctive) semantics. -/
@[expose] def evalNAEClause (σ : ℕ → Bool) (c : NAEClause ℕ) : Bool := c.any (evalNAELit σ)

/-- Not-all-equal evaluation of a CNF formula: every clause has both a true and a false literal. -/
@[expose] def evalNAECNF (σ : ℕ → Bool) (φ : NAECNF ℕ) : Bool :=
  φ.all fun c ↦ c.any (evalNAELit σ) && c.any (fun l ↦ !(evalNAELit σ l))

/-- Not-all-equal satisfiability of a CNF formula. -/
@[expose] def NAESatisfiable (φ : NAECNF ℕ) : Prop := ∃ σ : ℕ → Bool, evalNAECNF σ φ = true

/-- Exact-3 distinct-variable predicate on CNF formulas. -/
@[expose] def IsExactThreeDistinctCNF (φ : NAECNF ℕ) : Prop :=
  ∀ c ∈ φ, c.length = 3 ∧ (c.map Prod.fst).Nodup

@[expose] def naeLitTok (l : NAELiteral ℕ) : ℕ := 2 * l.1 + if l.2 then 2 else 1
@[expose] def naeClauseToks (c : NAEClause ℕ) : List ℕ := c.map naeLitTok ++ [0]
@[expose] def naeCNFToks (φ : NAECNF ℕ) : List ℕ := φ.flatMap naeClauseToks

lemma naeLitTok_ne_zero (l : NAELiteral ℕ) : naeLitTok l ≠ 0 := by
  unfold naeLitTok; split_ifs <;> omega

lemma naeLitTok_injective : Function.Injective naeLitTok := by
  rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h; unfold naeLitTok at h
  cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> omega

lemma naeLitTok_var (l : NAELiteral ℕ) : (naeLitTok l - 1) / 2 = l.1 := by
  unfold naeLitTok; cases l.2
  · simp
  · simp; omega

lemma naeLitTok_pol (l : NAELiteral ℕ) : decide (naeLitTok l % 2 = 0) = l.2 := by
  unfold naeLitTok; cases l.2 <;> simp

private lemma naeClauseToks_append_inj :
    ∀ {c₁ c₂ : NAEClause ℕ} {r₁ r₂ : List ℕ},
      naeClauseToks c₁ ++ r₁ = naeClauseToks c₂ ++ r₂ → c₁ = c₂ ∧ r₁ = r₂
  | [], [], _, _, h => ⟨rfl, by simpa [naeClauseToks] using h⟩
  | [], l₂ :: _, _, _, h => by
    simp only [naeClauseToks, List.map_nil, List.nil_append, List.map_cons, List.cons_append,
      List.cons.injEq] at h; exact absurd h.1.symm (naeLitTok_ne_zero l₂)
  | l₁ :: _, [], _, _, h => by
    simp only [naeClauseToks, List.map_nil, List.nil_append, List.map_cons, List.cons_append,
      List.cons.injEq] at h; exact absurd h.1 (naeLitTok_ne_zero l₁)
  | l₁ :: cs₁, l₂ :: cs₂, r₁, r₂, h => by
    simp only [naeClauseToks, List.map_cons, List.cons_append, List.cons.injEq] at h
    have ⟨hcs, hr⟩ := naeClauseToks_append_inj (c₁ := cs₁) (c₂ := cs₂) h.2
    exact ⟨congrArg₂ List.cons (naeLitTok_injective h.1) hcs, hr⟩

lemma naeCNFToks_injective : Function.Injective naeCNFToks := by
  intro φ₁; induction φ₁ with
  | nil =>
    intro φ₂ h; cases φ₂ with
    | nil => rfl
    | cons _ _ => have := congrArg List.length h; simp [naeCNFToks, naeClauseToks] at this
  | cons c₁ ψ₁ ih =>
    intro φ₂ h; cases φ₂ with
    | nil => have := congrArg List.length h; simp [naeCNFToks, naeClauseToks] at this
    | cons c₂ ψ₂ =>
      simp only [naeCNFToks, List.flatMap_cons] at h
      have ⟨hc, hψ⟩ := naeClauseToks_append_inj h; exact congrArg₂ List.cons hc (ih hψ)

/-- Injective binary encoding of `NAECNF ℕ` via `encodeBinaryNatList`. -/
@[expose] def encNAECNF : NAECNF ℕ ↪ List Bool :=
  ⟨fun φ ↦ encodeBinaryNatList (naeCNFToks φ),
    encodeBinaryNatList_injective.comp naeCNFToks_injective⟩

/-- Positive (monotone) not-all-equal satisfiability: CNF formulas with only positive literals that
admit a truth assignment giving every clause at least one true and at least one false variable. -/
@[expose] def positiveNAESAT : Set (NAECNF ℕ) :=
  {φ | positiveCNFCheck φ = true ∧ NAESatisfiable φ}

/-- Positive not-all-equal satisfiability with clause width at most three. -/
@[expose] def positiveNAEThreeSAT : Set (NAECNF ℕ) :=
  {φ | (∀ c ∈ φ, c.length ≤ 3) ∧ positiveCNFCheck φ = true ∧ NAESatisfiable φ}

/-- Positive not-all-equal satisfiability with exactly three distinct variables per clause. -/
@[expose] def positiveNAEEUThreeSAT : Set (NAECNF ℕ) :=
  {φ | IsExactThreeDistinctCNF φ ∧ positiveCNFCheck φ = true ∧ NAESatisfiable φ}

/-- Semantic characterization of `positiveNAESAT`: every literal has polarity `true`, and some
assignment `σ : ℕ → Bool` sets at least one variable to `true` and at least one variable to `false`
in every clause. -/
theorem mem_positiveNAESAT_iff {φ : NAECNF ℕ} :
    φ ∈ positiveNAESAT ↔
      (∀ c ∈ φ, ∀ l ∈ c, l.2 = true) ∧
        ∃ σ : ℕ → Bool, ∀ c ∈ φ,
          (∃ v, (v, true) ∈ c ∧ σ v = true) ∧ (∃ v, (v, true) ∈ c ∧ σ v = false) := by
  change positiveCNFCheck φ = true ∧ NAESatisfiable φ ↔ _
  rw [positiveCNFCheck_iff]
  refine and_congr_right fun hpos ↦ exists_congr fun σ ↦ ?_
  simp only [evalNAECNF, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, evalNAELit,
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  refine forall₂_congr fun c hc ↦ ?_
  constructor
  · rintro ⟨⟨⟨u, bu⟩, hu, hσu⟩, ⟨⟨v, bv⟩, hv, hσv⟩⟩
    obtain rfl : bu = true := hpos c hc (u, bu) hu
    obtain rfl : bv = true := hpos c hc (v, bv) hv
    exact ⟨⟨u, hu, hσu⟩, ⟨v, hv, Bool.eq_false_iff.mpr hσv⟩⟩
  · rintro ⟨⟨u, hu, hσu⟩, ⟨v, hv, hσv⟩⟩
    exact ⟨⟨(u, true), hu, hσu⟩, ⟨(v, true), hv, by simp [hσv]⟩⟩

/-- An instance of the **Set Splitting** problem (Garey–Johnson SP4): a ground list `ground` and a
collection `sets` of subsets. -/
@[ext]
structure SetSplittingInstance where
  /-- Ground universe elements. -/
  ground : List ℕ
  /-- Collection of subsets to split. -/
  sets : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- The **Set Splitting** decision language: instances admitting a subset `A ⊆ ground` intersecting
every `s ∈ sets` in both `A` and `ground \ A`. -/
@[expose] def SetSplitting : Set SetSplittingInstance :=
  {inst | ∃ A : Finset ℕ, (∀ v ∈ A, v ∈ inst.ground) ∧
    ∀ s ∈ inst.sets, (∃ u ∈ s, u ∈ A) ∧ (∃ v ∈ s, v ∈ inst.ground ∧ v ∉ A)}

private def natListTok (s : List ℕ) : List ℕ := s.map (· + 1) ++ [0]
private def setSplittingToks (inst : SetSplittingInstance) : List ℕ :=
  natListTok inst.ground ++ inst.sets.flatMap natListTok

private lemma natListTok_append_inj :
    ∀ {s₁ s₂ r₁ r₂ : List ℕ},
      natListTok s₁ ++ r₁ = natListTok s₂ ++ r₂ → s₁ = s₂ ∧ r₁ = r₂
  | [], [], _, _, h => ⟨rfl, by simpa [natListTok] using h⟩
  | [], _ :: _, _, _, h => by simp [natListTok] at h
  | _ :: _, [], _, _, h => by simp [natListTok] at h
  | _ :: s₁, _ :: s₂, _, _, h => by
    simp only [natListTok, List.map_cons, List.cons_append, List.cons.injEq] at h
    have ⟨hs, hr⟩ := natListTok_append_inj (s₁ := s₁) (s₂ := s₂) h.2
    exact ⟨congrArg₂ List.cons (by omega) hs, hr⟩

private lemma flatMap_natListTok_inj : Function.Injective (List.flatMap natListTok) := by
  intro l₁; induction l₁ with
  | nil =>
    intro l₂ h; cases l₂ with
    | nil => rfl
    | cons _ _ => have := congrArg List.length h; simp [natListTok] at this
  | cons s₁ t₁ ih =>
    intro l₂ h; cases l₂ with
    | nil => have := congrArg List.length h; simp [natListTok] at this
    | cons s₂ t₂ =>
      simp only [List.flatMap_cons] at h
      have ⟨hs, ht⟩ := natListTok_append_inj h; exact congrArg₂ List.cons hs (ih ht)

private lemma setSplittingToks_injective : Function.Injective setSplittingToks := by
  rintro ⟨g₁, ss₁⟩ ⟨g₂, ss₂⟩ h; have ⟨hg, hss⟩ := natListTok_append_inj h
  exact SetSplittingInstance.ext hg (flatMap_natListTok_inj hss)

/-- Injective binary encoding of `SetSplittingInstance` via `encodeBinaryNatList`. -/
def encSetSplitting : SetSplittingInstance ↪ List Bool :=
  ⟨fun inst ↦ encodeBinaryNatList (setSplittingToks inst),
    encodeBinaryNatList_injective.comp setSplittingToks_injective⟩

/-! ### Shared token-list indexing helpers -/

@[expose] def tokIsStart (ts : List ℕ) (i : ℕ) : Bool :=
  decide (i = 0) || decide (ts.getD (i - 1) 0 = 0)

private lemma getD_app_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_app_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma naeClauseToks_len (c : NAEClause ℕ) : (naeClauseToks c).length = c.length + 1 := by
  simp [naeClauseToks]

lemma naeClauseToks_getD_lt (c : NAEClause ℕ) {r : ℕ} (hr : r < c.length) :
    (naeClauseToks c).getD r 0 = naeLitTok (c[r]'hr) := by
  rw [naeClauseToks, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hr]),
    List.getElem?_map, List.getElem?_eq_getElem hr]
  rfl

lemma naeClauseToks_getD_end (c : NAEClause ℕ) : (naeClauseToks c).getD c.length 0 = 0 := by
  rw [naeClauseToks, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]; simp

lemma naeCNFToks_getD_seg (p : NAECNF ℕ) (c : NAEClause ℕ) (q : NAECNF ℕ) {r : ℕ}
    (hr : r < (naeClauseToks c).length) :
    (naeCNFToks (p ++ c :: q)).getD ((naeCNFToks p).length + r) 0 = (naeClauseToks c).getD r 0 := by
  simp only [naeCNFToks, List.flatMap_append, List.flatMap_cons]
  rw [getD_app_right _ _ _ (by omega),
    show (p.flatMap naeClauseToks).length + r - (p.flatMap naeClauseToks).length = r by omega,
    getD_app_left _ _ _ hr]

lemma naeCNFToks_decomp (φ : NAECNF ℕ) {i : ℕ} (hi : i < (naeCNFToks φ).length) :
    ∃ p c q r, φ = p ++ c :: q ∧ r < (naeClauseToks c).length ∧ i = (naeCNFToks p).length + r := by
  induction φ generalizing i with
  | nil => simp [naeCNFToks] at hi
  | cons c ψ ih =>
    by_cases hlt : i < (naeClauseToks c).length
    · exact ⟨[], c, ψ, i, rfl, hlt, by simp [naeCNFToks]⟩
    · have hi' : i - (naeClauseToks c).length < (naeCNFToks ψ).length := by
        simp only [naeCNFToks, List.flatMap_cons, List.length_append] at hi ⊢; omega
      obtain ⟨p, c', q, r, rfl, hr, heq⟩ := ih hi'
      refine ⟨c :: p, c', q, r, rfl, hr, ?_⟩
      simp only [naeCNFToks, List.flatMap_cons, List.length_append] at heq ⊢; omega

private lemma naeCNFToks_starts (φ : NAECNF ℕ) {i : ℕ} (hi : i < (naeCNFToks φ).length) :
    tokIsStart (naeCNFToks φ) i = true ↔
      ∃ p c q, φ = p ++ c :: q ∧ i = (naeCNFToks p).length := by
  simp only [tokIsStart, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hst
    obtain ⟨p, c, q, r, rfl, hr, rfl⟩ := naeCNFToks_decomp φ hi
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨p, c, q, rfl, by omega⟩
    · exfalso
      rcases hst with h0 | hprev
      · omega
      · have hrlt : r - 1 < c.length := by rw [naeClauseToks_len] at hr; omega
        rw [show (naeCNFToks p).length + r - 1 = (naeCNFToks p).length + (r - 1) by omega,
          naeCNFToks_getD_seg p c q (by rw [naeClauseToks_len]; omega),
          naeClauseToks_getD_lt c hrlt] at hprev
        exact naeLitTok_ne_zero _ hprev
  · rintro ⟨p, c, q, rfl, rfl⟩
    cases p using List.reverseRecOn with
    | nil => left; simp [naeCNFToks]
    | append_singleton p' c₀ =>
      right
      have hlen : (naeCNFToks (p' ++ [c₀])).length = (naeCNFToks p').length + c₀.length + 1 := by
        simp [naeCNFToks, List.flatMap_append, naeClauseToks_len]; omega
      rw [hlen, show (naeCNFToks p').length + c₀.length + 1 - 1 =
          (naeCNFToks p').length + c₀.length by omega]
      have heq : (p' ++ [c₀]) ++ c :: q = p' ++ c₀ :: (c :: q) := by simp
      rw [heq, naeCNFToks_getD_seg p' c₀ (c :: q) (by rw [naeClauseToks_len]; omega),
        naeClauseToks_getD_end c₀]

private lemma naeSeg_nz_iff (p : NAECNF ℕ) (c : NAEClause ℕ) (q : NAECNF ℕ) (j : ℕ) :
    let ts := naeCNFToks (p ++ c :: q)
    let i := (naeCNFToks p).length
    (i ≤ j ∧ j < ts.length ∧ ∀ r < ts.length, i ≤ r → r ≤ j → ts.getD r 0 ≠ 0) ↔
      ∃ t < c.length, j = i + t := by
  intro ts i
  constructor
  · rintro ⟨hij, hjlt, hnz⟩
    refine ⟨j - i, ?_, by omega⟩
    by_contra hge
    have hle : c.length ≤ j - i := Nat.le_of_not_lt hge
    have hic_lt : i + c.length < ts.length := by
      simp only [ts, i, naeCNFToks, List.flatMap_append, List.flatMap_cons, List.length_append,
        naeClauseToks_len]; omega
    have h0 := hnz (i + c.length) hic_lt (by omega) (by omega)
    rw [naeCNFToks_getD_seg p c q (by rw [naeClauseToks_len]; omega),
      naeClauseToks_getD_end c] at h0
    exact h0 rfl
  · rintro ⟨t, ht, rfl⟩
    have hit_lt : i + t < ts.length := by
      simp only [ts, i, naeCNFToks, List.flatMap_append, List.flatMap_cons, List.length_append,
        naeClauseToks_len]; omega
    refine ⟨by omega, hit_lt, fun r _ hri hrt ↦ ?_⟩
    rw [show r = i + (r - i) by omega,
      naeCNFToks_getD_seg p c q (by rw [naeClauseToks_len]; omega),
      naeClauseToks_getD_lt c (by omega)]
    exact naeLitTok_ne_zero _

/-! ### Polynomial-time syntax tests and `NP`-membership -/

private lemma poly_tokIsStart {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fs : α → List ℕ} {fi : α → ℕ}
    (hfs : ComputableInPolyTime ea encodeBinaryNatList fs)
    (hfi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ tokIsStart (fs x) (fi x)) :=
  ((polyTime_eq hfi (computableInPolyTime_const ea unaryUnit 0)).or
    ((((hfs.prodMk (polyTime_sub hfi (computableInPolyTime_const ea unaryUnit 1))).comp
      computableInPolyTime_getD_binNatList).prodMk
      (computableInPolyTime_const ea encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binNat)).of_eq fun _ ↦ rfl

lemma poly_tokVar {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {ft : α → ℕ} (hft : ComputableInPolyTime ea encodeBinaryNat ft) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (ft x - 1) / 2) :=
  ((hft.prodMk (computableInPolyTime_const ea encodeBinaryNat 1)).comp
    computableInPolyTime_sub_binNat).comp computableInPolyTime_div2_binNat

lemma poly_naeCNFToks : ComputableInPolyTime encNAECNF encodeBinaryNatList naeCNFToks :=
  computableInPolyTime_of_raw (computableInPolyTime_encode_raw encNAECNF) fun _ ↦ rfl

@[expose] def tokPosCheck (ts : List ℕ) : Bool :=
  (List.range ts.length).all fun i ↦ decide (ts.getD i 0 % 2 = 0)

lemma tokPosCheck_eq (φ : NAECNF ℕ) :
    tokPosCheck (naeCNFToks φ) = positiveCNFCheck φ := by
  apply Bool.eq_iff_iff.mpr
  rw [positiveCNFCheck_iff]
  simp only [tokPosCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hall c hc l hl
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    have hlt : (naeCNFToks p).length + r < (naeCNFToks (p ++ c :: q)).length := by
      simp [naeCNFToks, List.flatMap_append, naeClauseToks_len]; omega
    have h := hall _ hlt
    rw [naeCNFToks_getD_seg p c q (by rw [naeClauseToks_len]; omega),
      naeClauseToks_getD_lt c hr] at h
    simpa [h] using (naeLitTok_pol (c[r]'hr)).symm
  · intro hpos i hi
    obtain ⟨p, c, q, r, rfl, hr, rfl⟩ := naeCNFToks_decomp φ hi
    rw [naeCNFToks_getD_seg p c q hr]
    by_cases hrc : r < c.length
    · rw [naeClauseToks_getD_lt c hrc]
      have hb : (c[r]'hrc).2 = true := hpos c (by simp) _ (List.getElem_mem hrc)
      have hpol := naeLitTok_pol (c[r]'hrc)
      rw [hb] at hpol
      exact decide_eq_true_eq.mp hpol
    · have : r = c.length := by rw [naeClauseToks_len] at hr; omega
      rw [this, naeClauseToks_getD_end]

lemma poly_tokPosCheck :
    ComputableInPolyTime encodeBinaryNatList encodeBool tokPosCheck :=
  (computableInPolyTime_length_binNatList.forall_lt
    (computableInPolyTime_getD_binNatList.comp computableInPolyTime_mod2_eq_zero_binNat)).of_eq
    fun _ ↦ rfl

private def tokWidth3Check (ts : List ℕ) : Bool :=
  (List.range ts.length).all fun i ↦
    if tokIsStart ts i then
      decide (ts.getD i 0 = 0) || decide (ts.getD (i + 1) 0 = 0) ||
      decide (ts.getD (i + 2) 0 = 0) || decide (ts.getD (i + 3) 0 = 0)
    else true

private lemma tokWidth3Check_iff (φ : NAECNF ℕ) :
    tokWidth3Check (naeCNFToks φ) = true ↔ ∀ c ∈ φ, c.length ≤ 3 := by
  simp only [tokWidth3Check, List.all_eq_true, List.mem_range]
  constructor
  · intro hall c hc
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
    set i := (naeCNFToks p).length
    have hilt : i < (naeCNFToks (p ++ c :: q)).length := by
      simp [i, naeCNFToks, List.flatMap_append, naeClauseToks_len]
    have hst := (naeCNFToks_starts (p ++ c :: q) hilt).mpr ⟨p, c, q, rfl, rfl⟩
    have hi := hall i hilt
    simp only [hst, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hi
    by_contra hgt
    have h3 : 3 < c.length := by omega
    have hg (r : ℕ) (hr : r < 4) : (naeCNFToks (p ++ c :: q)).getD (i + r) 0 ≠ 0 := by
      rw [naeCNFToks_getD_seg p c q (by rw [naeClauseToks_len]; omega),
        naeClauseToks_getD_lt c (by omega)]
      exact naeLitTok_ne_zero _
    rcases hi with ((h0 | h1) | h2) | h3'
    · exact hg 0 (by omega) (by simpa using h0)
    · exact hg 1 (by omega) h1
    · exact hg 2 (by omega) h2
    · exact hg 3 (by omega) h3'
  · intro hlen i hi
    by_cases hst : tokIsStart (naeCNFToks φ) i = true
    · simp only [hst, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq]
      obtain ⟨p, c, q, rfl, rfl⟩ := (naeCNFToks_starts φ hi).mp hst
      have hc := hlen c (by simp)
      have hend (r : ℕ) (hr : c.length = r) :
          (naeCNFToks (p ++ c :: q)).getD ((naeCNFToks p).length + r) 0 = 0 := by
        rw [naeCNFToks_getD_seg p c q (by rw [naeClauseToks_len]; omega), ← hr,
          naeClauseToks_getD_end]
      rcases show c.length = 0 ∨ c.length = 1 ∨ c.length = 2 ∨ c.length = 3 by omega with
        h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (by simpa using hend 0 h)))
      · exact Or.inl (Or.inl (Or.inr (hend 1 h)))
      · exact Or.inl (Or.inr (hend 2 h))
      · exact Or.inr (hend 3 h)
    · simp [hst]

private lemma poly_tokWidth3Check :
    ComputableInPolyTime encodeBinaryNatList encodeBool tokWidth3Check := by
  let enc := encodeProdList encodeBinaryNatList unaryUnit
  have hs : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hi : ComputableInPolyTime enc unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have h0 (off : ℕ) :=
    (((hs.prodMk (polyTime_add hi (computableInPolyTime_const enc unaryUnit off))).comp
    computableInPolyTime_getD_binNatList).prodMk
    (computableInPolyTime_const enc encodeBinaryNat 0)).comp computableInPolyTime_eq_binNat
  exact (computableInPolyTime_length_binNatList.forall_lt
    (ComputableInPolyTime.ite (poly_tokIsStart hs hi)
      (((h0 0).or (h0 1)).or (h0 2) |>.or (h0 3))
      (computableInPolyTime_const enc encodeBool true))).of_eq fun ts ↦ by
    unfold tokWidth3Check; simp

@[expose] def tokExact3Check (ts : List ℕ) : Bool :=
  (List.range ts.length).all fun i ↦
    if tokIsStart ts i then
      decide (ts.getD (i + 3) 0 = 0) &&
      !decide (ts.getD i 0 = 0) && !decide (ts.getD (i + 1) 0 = 0) &&
      !decide (ts.getD (i + 2) 0 = 0) &&
      !decide ((ts.getD i 0 - 1) / 2 = (ts.getD (i + 1) 0 - 1) / 2) &&
      !decide ((ts.getD i 0 - 1) / 2 = (ts.getD (i + 2) 0 - 1) / 2) &&
      !decide ((ts.getD (i + 1) 0 - 1) / 2 = (ts.getD (i + 2) 0 - 1) / 2)
    else true

lemma tokExact3Check_iff (φ : NAECNF ℕ) :
    tokExact3Check (naeCNFToks φ) = true ↔ IsExactThreeDistinctCNF φ := by
  simp only [tokExact3Check, List.all_eq_true, List.mem_range, IsExactThreeDistinctCNF]
  constructor
  · intro hall c hc
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
    set i := (naeCNFToks p).length
    have hilt : i < (naeCNFToks (p ++ c :: q)).length := by
      simp [i, naeCNFToks, List.flatMap_append, naeClauseToks_len]
    have hst := (naeCNFToks_starts (p ++ c :: q) hilt).mpr ⟨p, c, q, rfl, rfl⟩
    have hi := hall i hilt
    simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hi
    rcases hi with ⟨⟨⟨⟨⟨⟨h3, h0⟩, h1⟩, h2⟩, hn01⟩, hn02⟩, hn12⟩
    rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, cs⟩⟩⟩⟩
    · have h0' := naeCNFToks_getD_seg p [] q (r := 0) (by simp [naeClauseToks_len])
      rw [Nat.add_zero] at h0'
      exact (h0 (h0'.trans (naeClauseToks_getD_end []))).elim
    · have h1' := naeCNFToks_getD_seg p [a] q (r := 1) (by simp [naeClauseToks_len])
      rw [show (1 : ℕ) = [a].length from rfl, naeClauseToks_getD_end] at h1'; exact (h1 h1').elim
    · have h2' := naeCNFToks_getD_seg p [a, b] q (r := 2) (by simp [naeClauseToks_len])
      rw [show (2 : ℕ) = [a, b].length from rfl, naeClauseToks_getD_end] at h2'; exact (h2 h2').elim
    · have hg (r : ℕ) (hr : r < 3) :=
        (naeCNFToks_getD_seg p [a, b, d] q (r := r) (by simp [naeClauseToks_len]; omega)).trans
          (naeClauseToks_getD_lt [a, b, d] (by simp; omega))
      have g0 := hg 0 (by omega); have g1 := hg 1 (by omega); have g2 := hg 2 (by omega)
      rw [Nat.add_zero] at g0
      rw [g0, g1, naeLitTok_var, naeLitTok_var] at hn01
      rw [g0, g2, naeLitTok_var, naeLitTok_var] at hn02
      rw [g1, g2, naeLitTok_var, naeLitTok_var] at hn12
      refine ⟨rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨hn01, hn02⟩, hn12⟩
    · have h3' := (naeCNFToks_getD_seg p (a :: b :: d :: e :: cs) q (r := 3)
          (by simp [naeClauseToks_len])).trans
        (naeClauseToks_getD_lt (a :: b :: d :: e :: cs) (r := 3) (by simp))
      exact (naeLitTok_ne_zero _ (h3'.symm.trans h3)).elim
  · intro hall i hi
    by_cases hst : tokIsStart (naeCNFToks φ) i = true
    · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]
      obtain ⟨p, c, q, rfl, rfl⟩ := (naeCNFToks_starts φ hi).mp hst
      obtain ⟨hlen, hnd⟩ := hall c (by simp)
      rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or, List.nodup_nil, and_true] at hnd
        have hg (r : ℕ) (hr : r < 3) :=
          (naeCNFToks_getD_seg p [a, b, d] q (r := r) (by simp [naeClauseToks_len]; omega)).trans
            (naeClauseToks_getD_lt [a, b, d] (by simp; omega))
        have g0 := hg 0 (by omega); have g1 := hg 1 (by omega); have g2 := hg 2 (by omega)
        have g3 := (naeCNFToks_getD_seg p [a, b, d] q (r := 3) (by simp [naeClauseToks_len])).trans
          (naeClauseToks_getD_end [a, b, d])
        rw [Nat.add_zero] at g0
        rw [g0, g1, g2, g3, naeLitTok_var, naeLitTok_var, naeLitTok_var]
        exact ⟨⟨⟨⟨⟨⟨rfl, naeLitTok_ne_zero _⟩, naeLitTok_ne_zero _⟩, naeLitTok_ne_zero _⟩,
          hnd.1.1⟩, hnd.1.2⟩, hnd.2.1⟩
      · simp at hlen
    · simp [hst]

lemma poly_tokExact3Check :
    ComputableInPolyTime encodeBinaryNatList encodeBool tokExact3Check := by
  let enc := encodeProdList encodeBinaryNatList unaryUnit
  have hs : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hi : ComputableInPolyTime enc unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have ht (off : ℕ) :=
    (hs.prodMk (polyTime_add hi (computableInPolyTime_const enc unaryUnit off))).comp
    computableInPolyTime_getD_binNatList
  have h0 (off : ℕ) := ((ht off).prodMk (computableInPolyTime_const enc encodeBinaryNat 0)).comp
    computableInPolyTime_eq_binNat
  have hv (off : ℕ) := poly_tokVar (ht off)
  have hne (o₁ o₂ : ℕ) := (((hv o₁).prodMk (hv o₂)).comp computableInPolyTime_eq_binNat).not
  have hbody := ((((((h0 3).and (h0 0).not).and (h0 1).not).and (h0 2).not).and
    (hne 0 1)).and (hne 0 2)).and (hne 1 2)
  exact (computableInPolyTime_length_binNatList.forall_lt
    (ComputableInPolyTime.ite (poly_tokIsStart hs hi) hbody
      (computableInPolyTime_const enc encodeBool true))).of_eq fun ts ↦ by
    unfold tokExact3Check; simp

private def tokNAEVerifier (p : List ℕ × List Bool) : Bool :=
  let ts := p.1
  let w := p.2
  ((List.range ts.length).all fun i ↦
    (List.range ts.length).all fun j ↦
      if !decide (ts.getD i 0 = 0) && !decide (ts.getD j 0 = 0) &&
          decide ((ts.getD i 0 - 1) / 2 = (ts.getD j 0 - 1) / 2) then
        w.getD i false == w.getD j false
      else true) &&
  ((List.range ts.length).all fun i ↦
    if tokIsStart ts i then
      ((List.range ts.length).any fun j ↦
        decide (i ≤ j) &&
        ((List.range ts.length).all fun r ↦
          if decide (i ≤ r) && decide (r ≤ j) then !decide (ts.getD r 0 = 0) else true) &&
        (w.getD j false == decide (ts.getD j 0 % 2 = 0))) &&
      ((List.range ts.length).any fun j ↦
        decide (i ≤ j) &&
        ((List.range ts.length).all fun r ↦
          if decide (i ≤ r) && decide (r ≤ j) then !decide (ts.getD r 0 = 0) else true) &&
        !(w.getD j false == decide (ts.getD j 0 % 2 = 0)))
    else true)

private theorem poly_tokNAEVerifier :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList (id : List Bool → List Bool))
      encodeBool tokNAEVerifier := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit; let encIJ := encodeProdList encI unaryUnit
  let encIJR := encodeProdList encIJ unaryUnit
  have hts0 : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hw0 : ComputableInPolyTime enc id Prod.snd := computableInPolyTime_snd _ _
  have hlen0 := hts0.comp computableInPolyTime_length_binNatList
  have pf1 := computableInPolyTime_fst enc unaryUnit
  have hts1 := pf1.comp hts0; have hw1 := pf1.comp hw0; have hlen1 := pf1.comp hlen0
  have hi1 : ComputableInPolyTime encI unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf2 := computableInPolyTime_fst encI unaryUnit
  have hts2 := pf2.comp hts1; have hw2 := pf2.comp hw1; have hi2 := pf2.comp hi1
  have hlen2 := pf2.comp hlen1
  have hj2 : ComputableInPolyTime encIJ unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf3 := computableInPolyTime_fst encIJ unaryUnit
  have hts3 := pf3.comp hts2; have hi3 := pf3.comp hi2; have hj3 := pf3.comp hj2
  have hr3 : ComputableInPolyTime encIJR unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hti2 := (hts2.prodMk hi2).comp computableInPolyTime_getD_binNatList
  have htj2 := (hts2.prodMk hj2).comp computableInPolyTime_getD_binNatList
  have hcond := ((((hti2.prodMk (computableInPolyTime_const encIJ encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binNat).not).and
    (((htj2.prodMk (computableInPolyTime_const encIJ encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binNat).not)).and
    (((poly_tokVar hti2).prodMk (poly_tokVar htj2)).comp computableInPolyTime_eq_binNat)
  have hcons := hlen0.forall_lt (hlen1.forall_lt (ComputableInPolyTime.ite hcond
    ((polyTime_list_getD hw2 hi2).beq_bool (polyTime_list_getD hw2 hj2))
    (computableInPolyTime_const encIJ encodeBool true)))
  have hnzR := ((((hts3.prodMk hr3).comp computableInPolyTime_getD_binNatList).prodMk
    (computableInPolyTime_const encIJR encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binNat).not
  have hseg := (polyTime_le hi2 hj2).and (hlen2.forall_lt (ComputableInPolyTime.ite
    ((polyTime_le hi3 hr3).and (polyTime_le hr3 hj3)) hnzR
    (computableInPolyTime_const encIJR encodeBool true)))
  have hlit := (polyTime_list_getD hw2 hj2).beq_bool
    (htj2.comp computableInPolyTime_mod2_eq_zero_binNat)
  have hsat := hlen0.forall_lt (ComputableInPolyTime.ite (poly_tokIsStart hts1 hi1)
    ((hlen1.exists_lt (hseg.and hlit)).and (hlen1.exists_lt (hseg.and hlit.not)))
    (computableInPolyTime_const encI encodeBool true))
  exact (hcons.and hsat).of_eq fun _ ↦ rfl

private lemma nae_verifier_iff (φ : NAECNF ℕ) :
    NAESatisfiable φ ↔
      ∃ w : List Bool, w.length ≤ (encNAECNF φ).length ∧
        tokNAEVerifier (naeCNFToks φ, w) = true := by
  set ts := naeCNFToks φ
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨ts.map fun t ↦ σ ((t - 1) / 2), by
      simp only [List.length_map, encNAECNF, Function.Embedding.coeFn_mk]
      exact length_le_length_encodeBinaryNatList ts, ?_⟩
    have hgetW : ∀ {i : ℕ}, i < ts.length →
        (ts.map fun t ↦ σ ((t - 1) / 2)).getD i false = σ ((ts.getD i 0 - 1) / 2) := fun hi ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [tokNAEVerifier, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨fun i hi j hj ↦ ?_, fun i hi ↦ ?_⟩
    · split_ifs with hcond
      · simp only [decide_eq_true_eq] at hcond
        rw [hgetW hi, hgetW hj, hcond.2, beq_self_eq_true]
      · rfl
    · by_cases hst : tokIsStart ts i = true
      · simp only [hst, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, List.mem_range]
        obtain ⟨p, c, q, rfl, rfl⟩ := (naeCNFToks_starts φ hi).mp hst
        simp only [evalNAECNF, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, evalNAELit,
          Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hσ
        obtain ⟨⟨lt, hlt, hσt⟩, ⟨lf, hlf, hσf⟩⟩ := hσ c (by simp)
        obtain ⟨kt, hkt, rfl⟩ := List.getElem_of_mem hlt
        obtain ⟨kf, hkf, rfl⟩ := List.getElem_of_mem hlf
        have hmk : ∀ (k : ℕ) (hk : k < c.length),
            let j := (naeCNFToks p).length + k
            j < ts.length ∧
            (decide ((naeCNFToks p).length ≤ j) &&
              (List.range ts.length).all fun r ↦
                if decide ((naeCNFToks p).length ≤ r) && decide (r ≤ j) then
                  !decide (ts.getD r 0 = 0) else true) = true ∧
            ts.getD j 0 = naeLitTok (c[k]'hk) := by
          intro k hk j
          have hseg := (naeSeg_nz_iff p c q j).mpr ⟨k, hk, rfl⟩
          refine ⟨hseg.2.1, ?_, ?_⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
            refine ⟨hseg.1, fun r hr ↦ ?_⟩
            split_ifs with hcond
            · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
              exact hseg.2.2 r hr hcond.1 hcond.2
            · rfl
          · rw [naeCNFToks_getD_seg p c q (by rw [naeClauseToks_len]; omega),
              naeClauseToks_getD_lt c hk]
        obtain ⟨hjt, hsegt, htokt⟩ := hmk kt hkt
        obtain ⟨hjf, hsegf, htokf⟩ := hmk kf hkf
        refine ⟨⟨_, hjt, ?_, ?_⟩, ⟨_, hjf, ?_, ?_⟩⟩
        · simpa [ts] using hsegt
        · rw [hgetW hjt, htokt, naeLitTok_var, naeLitTok_pol, hσt, beq_self_eq_true]
        · simpa [ts] using hsegf
        · rw [hgetW hjf, htokf, naeLitTok_var, naeLitTok_pol]
          simp [hσf]
      · simp [hst]
  · rintro ⟨w, _, hacc⟩
    simp only [tokNAEVerifier, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hacc
    obtain ⟨hcons, hsat⟩ := hacc
    simp only [ts] at hcons hsat
    let σ : ℕ → Bool := fun v ↦
      match (List.range (naeCNFToks φ).length).find? fun i ↦
        !decide ((naeCNFToks φ).getD i 0 = 0) && decide (((naeCNFToks φ).getD i 0 - 1) / 2 = v) with
      | some i => w.getD i false
      | none => false
    have hσ_eq : ∀ {j : ℕ}, j < (naeCNFToks φ).length → (naeCNFToks φ).getD j 0 ≠ 0 →
        σ (((naeCNFToks φ).getD j 0 - 1) / 2) = w.getD j false := by
      intro j hj hne
      dsimp only [σ]
      have hex_i : ∃ i ∈ List.range (naeCNFToks φ).length,
          (!decide ((naeCNFToks φ).getD i 0 = 0) &&
            decide (((naeCNFToks φ).getD i 0 - 1) / 2 = ((naeCNFToks φ).getD j 0 - 1) / 2)) =
              true :=
        ⟨j, List.mem_range.mpr hj, by
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq]
          exact ⟨hne, trivial⟩⟩
      cases hfind : (List.range (naeCNFToks φ).length).find? (fun i ↦
          !decide ((naeCNFToks φ).getD i 0 = 0) &&
            decide (((naeCNFToks φ).getD i 0 - 1) / 2 = ((naeCNFToks φ).getD j 0 - 1) / 2)) with
      | none =>
        obtain ⟨i, hi, hp⟩ := hex_i
        exact absurd hp (List.find?_eq_none.mp hfind i hi)
      | some i =>
        have hi_mem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hi_pred := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq] at hi_pred
        have hc := hcons i hi_mem j hj
        have hcond : (((!decide ((naeCNFToks φ).getD i 0 = 0)) = true ∧
            (!decide ((naeCNFToks φ).getD j 0 = 0)) = true) ∧
            decide (((naeCNFToks φ).getD i 0 - 1) / 2 = ((naeCNFToks φ).getD j 0 - 1) / 2) =
              true) := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
          exact ⟨⟨hi_pred.1, hne⟩, hi_pred.2⟩
        simp only [hcond, and_self, ↓reduceIte, beq_iff_eq] at hc
        exact hc
    refine ⟨σ, ?_⟩
    simp only [evalNAECNF, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, evalNAELit,
      Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
    intro c hc
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hc
    set i := (naeCNFToks p).length
    have hilt : i < (naeCNFToks (p ++ c :: q)).length := by
      simp [i, naeCNFToks, List.flatMap_append, naeClauseToks_len]
    have hst := (naeCNFToks_starts _ hilt).mpr ⟨p, c, q, rfl, rfl⟩
    have hci := hsat i hilt
    simp only [hst, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hci
    have hdecode : ∀ {j : ℕ}, j < (naeCNFToks (p ++ c :: q)).length →
        (decide (i ≤ j) = true ∧
          ((List.range (naeCNFToks (p ++ c :: q)).length).all fun r ↦
            if decide (i ≤ r) = true ∧ decide (r ≤ j) = true then
              !decide ((naeCNFToks (p ++ c :: q)).getD r 0 = 0) else true) = true) →
        ∃ k, ∃ hk : k < c.length, j = i + k ∧
          (naeCNFToks (p ++ c :: q)).getD j 0 = naeLitTok (c[k]'hk) ∧
          σ (c[k]'hk).1 = w.getD j false := by
      intro j hj hseg
      simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range] at hseg
      have hseg' : i ≤ j ∧ j < (naeCNFToks (p ++ c :: q)).length ∧
          ∀ r < (naeCNFToks (p ++ c :: q)).length, i ≤ r → r ≤ j →
            (naeCNFToks (p ++ c :: q)).getD r 0 ≠ 0 :=
        ⟨hseg.1, hj, fun r hr h1 h2 ↦ by
          have := hseg.2 r hr
          simp only [h1, h2, and_self, ↓reduceIte, Bool.not_eq_true',
            decide_eq_false_iff_not] at this
          exact this⟩
      obtain ⟨k, hk, rfl⟩ := (naeSeg_nz_iff p c q j).mp hseg'
      have htok : (naeCNFToks (p ++ c :: q)).getD (i + k) 0 = naeLitTok (c[k]'hk) := by
        rw [naeCNFToks_getD_seg p c q (by rw [naeClauseToks_len]; omega),
          naeClauseToks_getD_lt c hk]
      have hσk := hσ_eq hj (htok ▸ naeLitTok_ne_zero _)
      rw [htok, naeLitTok_var] at hσk
      exact ⟨k, hk, rfl, htok, hσk⟩
    obtain ⟨⟨jt, hjt, hsegt, heqt⟩, ⟨jf, hjf, hsegf, heqf⟩⟩ := hci
    obtain ⟨kt, hkt, rfl, htokt, hσt⟩ := hdecode hjt hsegt
    obtain ⟨kf, hkf, rfl, htokf, hσf⟩ := hdecode hjf hsegf
    refine ⟨⟨c[kt]'hkt, List.getElem_mem hkt, ?_⟩, ⟨c[kf]'hkf, List.getElem_mem hkf, ?_⟩⟩
    · rw [hσt, beq_iff_eq.mp heqt, htokt, naeLitTok_pol]
    · rw [hσf, ← naeLitTok_pol, ← htokf]
      simpa using heqf

private lemma inNP_of_tokGuard {chk : List ℕ → Bool}
    (hchk : ComputableInPolyTime encodeBinaryNatList encodeBool chk)
    {L : Set (NAECNF ℕ)}
    (hL : ∀ φ, φ ∈ L ↔ chk (naeCNFToks φ) = true ∧ NAESatisfiable φ) :
    InNP encNAECNF L := by
  let V : NAECNF ℕ × List Bool → Bool := fun p ↦
    chk (naeCNFToks p.1) && tokNAEVerifier (naeCNFToks p.1, p.2)
  have hV : ComputableInPolyTime (encodeProdList encNAECNF id) encodeBool V :=
    (((computableInPolyTime_fst encNAECNF id).comp poly_naeCNFToks).comp hchk).and
      ((((computableInPolyTime_fst encNAECNF id).comp poly_naeCNFToks).prodMk
        (computableInPolyTime_snd encNAECNF id)).comp poly_tokNAEVerifier)
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun φ ↦ ?_⟩
  rw [hL φ, nae_verifier_iff φ]
  simp only [V, Bool.and_eq_true, Polynomial.eval_X]
  exact ⟨fun ⟨h1, w, hw, h2⟩ ↦ ⟨w, hw, h1, h2⟩, fun ⟨w, hw, h1, h2⟩ ↦ ⟨h1, w, hw, h2⟩⟩

/-- Positive not-all-equal satisfiability belongs to `InNP encNAECNF`. -/
theorem positiveNAESAT_mem_NP : InNP encNAECNF positiveNAESAT :=
  inNP_of_tokGuard poly_tokPosCheck fun φ ↦ by
    change positiveCNFCheck φ = true ∧ NAESatisfiable φ ↔ _
    rw [tokPosCheck_eq]

/-- Positive width-three not-all-equal satisfiability belongs to `InNP encNAECNF`. -/
theorem positiveNAEThreeSAT_mem_NP : InNP encNAECNF positiveNAEThreeSAT :=
  inNP_of_tokGuard (poly_tokWidth3Check.and poly_tokPosCheck) fun φ ↦ by
    change ((∀ c ∈ φ, c.length ≤ 3) ∧ positiveCNFCheck φ = true ∧ NAESatisfiable φ) ↔ _
    rw [Bool.and_eq_true, tokWidth3Check_iff, tokPosCheck_eq, and_assoc]

/-- Positive exact-three distinct-variable not-all-equal satisfiability belongs to
`InNP encNAECNF`. -/
theorem positiveNAEEUThreeSAT_mem_NP : InNP encNAECNF positiveNAEEUThreeSAT :=
  inNP_of_tokGuard (poly_tokExact3Check.and poly_tokPosCheck) fun φ ↦ by
    change (IsExactThreeDistinctCNF φ ∧ positiveCNFCheck φ = true ∧ NAESatisfiable φ) ↔ _
    rw [Bool.and_eq_true, tokExact3Check_iff, tokPosCheck_eq, and_assoc]

/-! ### Reduction from `mnae3SATMinDegTwoLanguage` and `NP`-completeness -/

private def mnae3MinDegToPositiveNAEEU (Φ : MNAE3SATInstance) : NAECNF ℕ :=
  if Φ.IsSimpleMinDegTwo then
    Φ.clauses.map fun c ↦ [(c.1.val, true), (c.2.1.val, true), (c.2.2.val, true)]
  else [[]]

private lemma mnae3MinDegToPositiveNAEEU_mem_iff (Φ : MNAE3SATInstance) :
    mnae3MinDegToPositiveNAEEU Φ ∈ positiveNAEEUThreeSAT ↔ Φ ∈ mnae3SATMinDegTwoLanguage := by
  rw [mem_mnae3SATMinDegTwoLanguage_iff]
  unfold mnae3MinDegToPositiveNAEEU
  by_cases hs : Φ.IsSimpleMinDegTwo
  · simp only [hs, ↓reduceIte, true_and]
    have hex : IsExactThreeDistinctCNF
        (Φ.clauses.map fun c ↦ [(c.1.val, true), (c.2.1.val, true), (c.2.2.val, true)]) := by
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨h12, h23, h13⟩ := MNAE3Clause.isDistinct_iff.mp (hs.2.2.1 c hc)
      refine ⟨rfl, ?_⟩
      simp [Fin.ext_iff] at h12 h23 h13
      simp [h12, h13, h23]
    have hpos : positiveCNFCheck
        (Φ.clauses.map fun c ↦ [(c.1.val, true), (c.2.1.val, true), (c.2.2.val, true)]) = true :=
      (positiveCNFCheck_iff _).mpr fun c' hc' l hl ↦ by
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> rfl
    change (IsExactThreeDistinctCNF _ ∧ positiveCNFCheck _ = true ∧ NAESatisfiable _) ↔ _
    rw [and_iff_right hex, and_iff_right hpos, MNAE3SATInstance.isFeasible_iff]
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨fun v ↦ σ v.val, fun c hc ↦ ?_⟩
      simp only [evalNAECNF, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, evalNAELit,
        Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hσ
      obtain ⟨⟨lt, hlt, hσt⟩, ⟨lf, hlf, hσf⟩⟩ := hσ _ (List.mem_map_of_mem hc)
      refine (MNAE3Clause.satisfies_iff_exists_true_and_false c _).mpr ⟨?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · exact ⟨c.1, by simp, hσt⟩
        · exact ⟨c.2.1, by simp, hσt⟩
        · exact ⟨c.2.2, by simp, hσt⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
        rcases hlf with rfl | rfl | rfl
        · exact ⟨c.1, by simp, Bool.eq_false_iff.mpr hσf⟩
        · exact ⟨c.2.1, by simp, Bool.eq_false_iff.mpr hσf⟩
        · exact ⟨c.2.2, by simp, Bool.eq_false_iff.mpr hσf⟩
    · rintro ⟨τ, hτ⟩
      refine ⟨fun v ↦ if h : v < Φ.numVars then τ ⟨v, h⟩ else false, ?_⟩
      simp only [evalNAECNF, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, evalNAELit,
        Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨⟨vt, hvt, hτt⟩, ⟨vf, hvf, hτf⟩⟩ :=
        (MNAE3Clause.satisfies_iff_exists_true_and_false c τ).mp (hτ c hc)
      refine ⟨?_, ?_⟩
      · rcases MNAE3Clause.hasVar_iff.mp hvt with rfl | rfl | rfl
        · exact ⟨(c.1.val, true), by simp, by simp [c.1.isLt, hτt]⟩
        · exact ⟨(c.2.1.val, true), by simp, by simp [c.2.1.isLt, hτt]⟩
        · exact ⟨(c.2.2.val, true), by simp, by simp [c.2.2.isLt, hτt]⟩
      · rcases MNAE3Clause.hasVar_iff.mp hvf with rfl | rfl | rfl
        · exact ⟨(c.1.val, true), by simp, by simp [c.1.isLt, hτf]⟩
        · exact ⟨(c.2.1.val, true), by simp, by simp [c.2.1.isLt, hτf]⟩
        · exact ⟨(c.2.2.val, true), by simp, by simp [c.2.2.isLt, hτf]⟩
  · simp only [hs, ↓reduceIte, false_and, iff_false]
    change ¬ (IsExactThreeDistinctCNF [[]] ∧ _)
    rintro ⟨hex, _, _⟩
    have := (hex [] (List.mem_singleton_self [])).1
    simp at this

private lemma poly_mnae3MinDegToPositiveNAEEU :
    ComputableInPolyTime encodeMNAE3 encNAECNF mnae3MinDegToPositiveNAEEU := by
  let enc := encodeProdList encodeMNAE3 unaryUnit
  have mkLit := fun {fv : MNAE3SATInstance × ℕ → ℕ}
      (hfv : ComputableInPolyTime enc unaryUnit fv) ↦
    (polyTime_add (polyTime_mul (computableInPolyTime_const enc unaryUnit 2) hfv)
      (computableInPolyTime_const enc unaryUnit 2)).comp computableInPolyTime_unary_to_bin
  have hcons := fun {g : MNAE3SATInstance × ℕ → ℕ} {gs : MNAE3SATInstance × ℕ → List ℕ}
      (hg : ComputableInPolyTime enc encodeBinaryNat g)
      (hgs : ComputableInPolyTime enc encodeBinaryNatList gs) ↦
    (hg.prodMk hgs).comp computableInPolyTime_cons_binNatList
  have hcl := hcons (mkLit computableInPolyTime_clauseVar1_mnae3) <|
    hcons (mkLit computableInPolyTime_clauseVar2_mnae3) <|
    hcons (mkLit computableInPolyTime_clauseVar3_mnae3)
      (computableInPolyTime_const enc encodeBinaryNatList [0])
  have hmain := computableInPolyTime_build_flatMap_binNatList computableInPolyTime_numClauses_mnae3
    hcl
  have htok := ComputableInPolyTime.ite computableInPolyTime_isSimpleMinDegTwo hmain
    (computableInPolyTime_const encodeMNAE3 encodeBinaryNatList [0])
  refine computableInPolyTime_of_raw (htok.comp computableInPolyTime_encodeBinaryNatList_raw)
    fun Φ ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  change encodeBinaryNatList _ = encodeBinaryNatList (naeCNFToks (mnae3MinDegToPositiveNAEEU Φ))
  congr 1
  unfold mnae3MinDegToPositiveNAEEU
  by_cases hs : Φ.IsSimpleMinDegTwo
  · simp only [hs, decide_true, ↓reduceIte, naeCNFToks, List.flatMap_map]
    have hmap : Φ.clauses = (List.finRange Φ.clauses.length).map fun j ↦ Φ.clauses[j.val] :=
      List.ext_getElem (by simp) fun j hj _ ↦ by simp
    conv_rhs => rw [hmap, List.flatMap_map]
    have hfr : (List.finRange Φ.clauses.length).map Fin.val = List.range Φ.clauses.length :=
      List.ext_getElem (by simp) fun j _ _ ↦ by simp
    rw [← hfr, List.flatMap_map]
    refine List.flatMap_congr fun j _ ↦ ?_
    simp [naeClauseToks, naeLitTok]
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, naeCNFToks, naeClauseToks,
      List.flatMap_cons, List.flatMap_nil, List.map_nil, List.nil_append, List.append_nil]

/-- `threeSATLanguage` reduces in polynomial time to `positiveNAEEUThreeSAT`. -/
theorem polyTimeManyOneReducible_threeSAT_positiveNAEEUThreeSAT :
    PolyTimeManyOneReducible encodeThreeSAT encNAECNF threeSATLanguage positiveNAEEUThreeSAT :=
  (polyTimeManyOneReducible_threeSAT_mnae3.trans polyTimeManyOneReducible_mnae3_to_minDegTwo).trans
    (polyTimeManyOneReducible_iff.mpr
      ⟨mnae3MinDegToPositiveNAEEU, poly_mnae3MinDegToPositiveNAEEU,
        fun Φ ↦ (mnae3MinDegToPositiveNAEEU_mem_iff Φ).symm⟩)

/-- `positiveNAEEUThreeSAT` is `NP`-hard. -/
theorem positiveNAEEUThreeSAT_npHard : IsNPHard encNAECNF positiveNAEEUThreeSAT :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_positiveNAEEUThreeSAT

/-- `positiveNAEEUThreeSAT` is `NP`-complete. -/
theorem positiveNAEEUThreeSAT_npComplete : IsNPComplete encNAECNF positiveNAEEUThreeSAT :=
  isNPComplete_iff.mpr ⟨positiveNAEEUThreeSAT_mem_NP, positiveNAEEUThreeSAT_npHard⟩

/-- `positiveNAEEUThreeSAT` reduces in polynomial time to `positiveNAEThreeSAT`. -/
theorem polyTimeReducible_positiveNAEEUThreeSAT_positiveNAEThreeSAT :
    PolyTimeManyOneReducible encNAECNF encNAECNF positiveNAEEUThreeSAT positiveNAEThreeSAT := by
  let f : NAECNF ℕ → NAECNF ℕ := fun φ ↦
    if tokExact3Check (naeCNFToks φ) && positiveCNFCheck φ then φ else [[]]
  have hf : ComputableInPolyTime encNAECNF encNAECNF f := by
    have hg := (poly_naeCNFToks.comp poly_tokExact3Check).and
      ((poly_naeCNFToks.comp poly_tokPosCheck).of_eq fun φ ↦ tokPosCheck_eq φ)
    exact (ComputableInPolyTime.ite hg (computableInPolyTime_id encNAECNF)
      (computableInPolyTime_const encNAECNF encNAECNF [[]])).of_eq fun _ ↦ rfl
  refine polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun φ ↦ ?_⟩
  dsimp only [f]
  by_cases hg : (tokExact3Check (naeCNFToks φ) && positiveCNFCheck φ) = true
  · simp only [hg, ↓reduceIte]
    simp only [Bool.and_eq_true, tokExact3Check_iff] at hg
    change (IsExactThreeDistinctCNF φ ∧ positiveCNFCheck φ = true ∧ NAESatisfiable φ) ↔
      ((∀ c ∈ φ, c.length ≤ 3) ∧ positiveCNFCheck φ = true ∧ NAESatisfiable φ)
    exact ⟨fun ⟨hex, hp, hs⟩ ↦ ⟨fun c hc ↦ (hex c hc).1.le, hp, hs⟩,
      fun ⟨_, _, hs⟩ ↦ ⟨hg.1, hg.2, hs⟩⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false (fun h ↦ hg ?_) (fun ⟨_, _, σ, hσ⟩ ↦ ?_)
    · simp only [Bool.and_eq_true, tokExact3Check_iff]; exact ⟨h.1, h.2.1⟩
    · simp [evalNAECNF] at hσ

/-- `positiveNAEThreeSAT` is `NP`-hard. -/
theorem positiveNAEThreeSAT_npHard : IsNPHard encNAECNF positiveNAEThreeSAT :=
  isNPHard_iff.mpr fun L hL ↦
    (isNPHard_iff.mp positiveNAEEUThreeSAT_npHard L hL).trans
      polyTimeReducible_positiveNAEEUThreeSAT_positiveNAEThreeSAT

/-- `positiveNAEThreeSAT` is `NP`-complete. -/
theorem positiveNAEThreeSAT_npComplete : IsNPComplete encNAECNF positiveNAEThreeSAT :=
  isNPComplete_iff.mpr ⟨positiveNAEThreeSAT_mem_NP, positiveNAEThreeSAT_npHard⟩

/-- `positiveNAEThreeSAT` reduces in polynomial time to unrestricted `positiveNAESAT`. -/
theorem polyTimeReducible_positiveNAEThreeSAT_positiveNAESAT :
    PolyTimeManyOneReducible encNAECNF encNAECNF positiveNAEThreeSAT positiveNAESAT := by
  let f : NAECNF ℕ → NAECNF ℕ := fun φ ↦
    if tokWidth3Check (naeCNFToks φ) && positiveCNFCheck φ then φ else [[]]
  have hf : ComputableInPolyTime encNAECNF encNAECNF f := by
    have hg := (poly_naeCNFToks.comp poly_tokWidth3Check).and
      ((poly_naeCNFToks.comp poly_tokPosCheck).of_eq fun φ ↦ tokPosCheck_eq φ)
    exact (ComputableInPolyTime.ite hg (computableInPolyTime_id encNAECNF)
      (computableInPolyTime_const encNAECNF encNAECNF [[]])).of_eq fun _ ↦ rfl
  refine polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun φ ↦ ?_⟩
  dsimp only [f]
  by_cases hg : (tokWidth3Check (naeCNFToks φ) && positiveCNFCheck φ) = true
  · simp only [hg, ↓reduceIte]
    simp only [Bool.and_eq_true, tokWidth3Check_iff] at hg
    change ((∀ c ∈ φ, c.length ≤ 3) ∧ positiveCNFCheck φ = true ∧ NAESatisfiable φ) ↔
      (positiveCNFCheck φ = true ∧ NAESatisfiable φ)
    exact ⟨fun ⟨_, hp, hs⟩ ↦ ⟨hp, hs⟩, fun ⟨_, hs⟩ ↦ ⟨hg.1, hg.2, hs⟩⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false (fun h ↦ hg ?_) (fun ⟨_, σ, hσ⟩ ↦ ?_)
    · simp only [Bool.and_eq_true, tokWidth3Check_iff]; exact ⟨h.1, h.2.1⟩
    · simp [evalNAECNF] at hσ

/-- Positive (monotone) not-all-equal satisfiability (`positiveNAESAT`) is `NP`-hard
(Schaefer 1978). -/
theorem positiveNAESAT_npHard : IsNPHard encNAECNF positiveNAESAT :=
  isNPHard_iff.mpr fun L hL ↦
    (isNPHard_iff.mp positiveNAEThreeSAT_npHard L hL).trans
      polyTimeReducible_positiveNAEThreeSAT_positiveNAESAT

/-- Positive (monotone) not-all-equal satisfiability (`positiveNAESAT`) is `NP`-complete
(Schaefer 1978). -/
theorem positiveNAESAT_npComplete : IsNPComplete encNAECNF positiveNAESAT :=
  isNPComplete_iff.mpr ⟨positiveNAESAT_mem_NP, positiveNAESAT_npHard⟩

/-! ### Reduction from `positiveNAESAT` to `SetSplitting` and `NP`-completeness -/

/-- Polynomial-time reduction from `positiveNAESAT` to `SetSplitting`, mapping a positive CNF
formula `φ` to the family of clause variable lists over ground list `φ.flatten.map Prod.fst`,
and rejecting non-positive formulas via `⟨[], [[]]⟩`. -/
def positiveNAESATToSetSplitting (φ : NAECNF ℕ) : SetSplittingInstance :=
  if positiveCNFCheck φ then
    { ground := φ.flatten.map Prod.fst, sets := φ.map fun c ↦ c.map Prod.fst }
  else
    { ground := [], sets := [[]] }

/-- `positiveNAESATToSetSplitting` is computable in polynomial time. -/
theorem computableInPolyTime_positiveNAESATToSetSplitting :
    ComputableInPolyTime encNAECNF encSetSplitting positiveNAESATToSetSplitting := by
  let enc := encodeProdList encodeBinaryNatList unaryUnit
  have hs : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hi : ComputableInPolyTime enc unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have ht := (hs.prodMk hi).comp computableInPolyTime_getD_binNatList
  have ht0 := (ht.prodMk (computableInPolyTime_const enc encodeBinaryNat 0)).comp
    computableInPolyTime_eq_binNat
  have hv1 := ((poly_tokVar ht).prodMk (computableInPolyTime_const enc encodeBinaryNat 1)).comp
    computableInPolyTime_add_binNat
  have hground :=
    computableInPolyTime_build_flatMap_binNatList computableInPolyTime_length_binNatList
    (ComputableInPolyTime.ite ht0 (computableInPolyTime_const enc encodeBinaryNatList [])
      (hv1.comp computableInPolyTime_singleton_binNatList))
  have hsets := computableInPolyTime_build_binNatList computableInPolyTime_length_binNatList
    (ComputableInPolyTime.ite ht0 (computableInPolyTime_const enc encodeBinaryNat 0) hv1)
  have hmain := ((hground.prodMk (computableInPolyTime_const encodeBinaryNatList encodeBinaryNatList
    [0])).comp computableInPolyTime_append_binNatList).prodMk hsets |>.comp
    computableInPolyTime_append_binNatList
  have htok := ComputableInPolyTime.ite poly_tokPosCheck hmain
    (computableInPolyTime_const encodeBinaryNatList encodeBinaryNatList [0, 0])
  refine computableInPolyTime_of_raw
    ((poly_naeCNFToks.comp htok).comp computableInPolyTime_encodeBinaryNatList_raw) fun φ ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  change encodeBinaryNatList _ =
    encodeBinaryNatList (setSplittingToks (positiveNAESATToSetSplitting φ))
  congr 1
  unfold positiveNAESATToSetSplitting
  rw [tokPosCheck_eq]
  split_ifs with hp
  · have hm (l : List ℕ) : l = (List.range l.length).map fun i ↦ l.getD i 0 :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
    have hg : ((List.range (naeCNFToks φ).length).flatMap fun i ↦
        if decide ((naeCNFToks φ).getD i 0 = 0) then [] else
          [((naeCNFToks φ).getD i 0 - 1) / 2 + 1]) =
        (φ.flatten.map Prod.fst).map (· + 1) := by
      have h1 : ((List.range (naeCNFToks φ).length).flatMap fun i ↦
          if decide ((naeCNFToks φ).getD i 0 = 0) then [] else
            [((naeCNFToks φ).getD i 0 - 1) / 2 + 1]) =
          (naeCNFToks φ).flatMap fun t ↦ if decide (t = 0) then [] else [(t - 1) / 2 + 1] := by
        conv_rhs => rw [hm (naeCNFToks φ), List.flatMap_map]
      rw [h1]; clear h1 hp
      induction φ with
      | nil => rfl
      | cons c ψ ih =>
        simp only [naeCNFToks, List.flatMap_cons, List.flatMap_append, List.flatten_cons,
          List.map_append] at ih ⊢
        rw [ih]; congr 1
        simp only [naeClauseToks, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
          List.flatMap_nil, decide_true, ↓reduceIte, List.append_nil]
        induction c with
        | nil => rfl
        | cons l cs ihc =>
          simp only [List.flatMap_cons, decide_eq_false (naeLitTok_ne_zero l),
            Bool.false_eq_true, ↓reduceIte, List.map_cons, List.singleton_append]
          rw [naeLitTok_var, ihc]
    have hss : ((List.range (naeCNFToks φ).length).map fun i ↦
        if decide ((naeCNFToks φ).getD i 0 = 0) then 0 else ((naeCNFToks φ).getD i 0 - 1) / 2 + 1) =
        (φ.map fun c ↦ c.map Prod.fst).flatMap natListTok := by
      have h2 : ((List.range (naeCNFToks φ).length).map fun i ↦
          if decide ((naeCNFToks φ).getD i 0 = 0) then 0 else
            ((naeCNFToks φ).getD i 0 - 1) / 2 + 1) =
          (naeCNFToks φ).map fun t ↦ if decide (t = 0) then 0 else (t - 1) / 2 + 1 := by
        conv_rhs => rw [hm (naeCNFToks φ), List.map_map]
        rfl
      rw [h2]; clear h2 hp hg
      induction φ with
      | nil => rfl
      | cons c ψ ih =>
        simp only [naeCNFToks, List.flatMap_cons, List.map_append, List.map_cons] at ih ⊢
        rw [ih]; congr 1
        simp only [naeClauseToks, List.map_append, List.map_map, List.map_cons, List.map_nil,
          decide_true, ↓reduceIte, natListTok]
        congr 1
        induction c with
        | nil => rfl
        | cons l cs ihc =>
          simp only [List.map_cons, Function.comp_apply, decide_eq_false (naeLitTok_ne_zero l),
            Bool.false_eq_true, ↓reduceIte]
          rw [naeLitTok_var, ihc]
    rw [hg, hss, setSplittingToks, natListTok]
  · rfl

/-- Exact membership equivalence for `positiveNAESATToSetSplitting`. -/
theorem positiveNAESATToSetSplitting_mem_iff (φ : NAECNF ℕ) :
    positiveNAESATToSetSplitting φ ∈ SetSplitting ↔ φ ∈ positiveNAESAT := by
  classical
  unfold positiveNAESATToSetSplitting
  by_cases hpos : positiveCNFCheck φ = true
  · simp only [hpos, ↓reduceIte, mem_positiveNAESAT_iff]
    have hpos' := (positiveCNFCheck_iff φ).mp hpos
    rw [and_iff_right hpos']
    have hmem_vars : ∀ {c : NAEClause ℕ} {v : ℕ}, c ∈ φ → (v, true) ∈ c →
        v ∈ φ.flatten.map Prod.fst :=
      fun {c v} hc hv ↦ List.mem_map.mpr ⟨(v, true), List.mem_flatten.mpr ⟨c, hc, hv⟩, rfl⟩
    constructor
    · rintro ⟨A, _, hsp⟩
      refine ⟨fun v ↦ decide (v ∈ A), fun c hc ↦ ?_⟩
      obtain ⟨⟨u, hu, huA⟩, ⟨v, hv, _, hvA⟩⟩ := hsp (c.map Prod.fst) (List.mem_map_of_mem hc)
      obtain ⟨⟨u, bu⟩, hu', rfl⟩ := List.mem_map.mp hu
      obtain ⟨⟨v, bv⟩, hv', rfl⟩ := List.mem_map.mp hv
      obtain rfl : bu = true := hpos' c hc (u, bu) hu'
      obtain rfl : bv = true := hpos' c hc (v, bv) hv'
      exact ⟨⟨u, hu', decide_eq_true huA⟩, ⟨v, hv', decide_eq_false hvA⟩⟩
    · rintro ⟨σ, hσ⟩
      refine ⟨(φ.flatten.map Prod.fst).toFinset.filter fun v ↦ σ v = true,
        fun v hv ↦ List.mem_toFinset.mp (Finset.mem_filter.mp hv).1, ?_⟩
      intro s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      obtain ⟨⟨u, hu, hσu⟩, ⟨v, hv, hσv⟩⟩ := hσ c hc
      refine ⟨⟨u, List.mem_map.mpr ⟨(u, true), hu, rfl⟩,
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hmem_vars hc hu), hσu⟩⟩,
        ⟨v, List.mem_map.mpr ⟨(v, true), hv, rfl⟩, hmem_vars hc hv,
          fun hvA ↦ Bool.false_ne_true (hσv.symm.trans (Finset.mem_filter.mp hvA).2)⟩⟩
  · simp only [hpos, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨_, _, hsp⟩ ↦ ?_, fun h ↦ (hpos h.1).elim⟩
    obtain ⟨⟨_, hu, _⟩, _⟩ := hsp [] (List.mem_singleton_self [])
    cases hu

/-- `positiveNAESAT` reduces in polynomial time to `SetSplitting`. -/
theorem polyTimeReducible_positiveNAESAT_setSplitting :
    PolyTimeManyOneReducible encNAECNF encSetSplitting positiveNAESAT SetSplitting :=
  polyTimeManyOneReducible_iff.mpr
    ⟨positiveNAESATToSetSplitting, computableInPolyTime_positiveNAESATToSetSplitting,
      fun φ ↦ (positiveNAESATToSetSplitting_mem_iff φ).symm⟩

private def tokSetSplittingVerifier (p : List ℕ × List Bool) : Bool :=
  let ts := p.1
  let w := p.2
  ((List.range ts.length).all fun i ↦
    (List.range ts.length).all fun j ↦
      if !decide (ts.getD i 0 = 0) && decide (ts.getD i 0 = ts.getD j 0) then
        w.getD i false == w.getD j false
      else true) &&
  ((List.range ts.length).all fun i ↦
    if !decide (i = 0) && decide (ts.getD (i - 1) 0 = 0) then
      ((List.range ts.length).any fun j ↦
        decide (i ≤ j) &&
        ((List.range ts.length).all fun r ↦
          if decide (i ≤ r) && decide (r ≤ j) then !decide (ts.getD r 0 = 0) else true) &&
        ((List.range ts.length).any fun g ↦
          ((List.range ts.length).all fun r ↦
            if decide (r ≤ g) then !decide (ts.getD r 0 = 0) else true) &&
          decide (ts.getD g 0 = ts.getD j 0)) &&
        w.getD j false) &&
      ((List.range ts.length).any fun j ↦
        decide (i ≤ j) &&
        ((List.range ts.length).all fun r ↦
          if decide (i ≤ r) && decide (r ≤ j) then !decide (ts.getD r 0 = 0) else true) &&
        ((List.range ts.length).any fun g ↦
          ((List.range ts.length).all fun r ↦
            if decide (r ≤ g) then !decide (ts.getD r 0 = 0) else true) &&
          decide (ts.getD g 0 = ts.getD j 0)) &&
        !(w.getD j false))
    else true)

private theorem poly_tokSetSplittingVerifier :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList (id : List Bool → List Bool))
      encodeBool tokSetSplittingVerifier := by
  let enc := encodeProdList encodeBinaryNatList (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit; let encIJ := encodeProdList encI unaryUnit
  let encIJG := encodeProdList encIJ unaryUnit; let encIJGR := encodeProdList encIJG unaryUnit
  have hts0 : ComputableInPolyTime enc encodeBinaryNatList Prod.fst := computableInPolyTime_fst _ _
  have hw0 : ComputableInPolyTime enc id Prod.snd := computableInPolyTime_snd _ _
  have hlen0 := hts0.comp computableInPolyTime_length_binNatList
  have pf1 := computableInPolyTime_fst enc unaryUnit
  have hts1 := pf1.comp hts0; have hw1 := pf1.comp hw0; have hlen1 := pf1.comp hlen0
  have hi1 : ComputableInPolyTime encI unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf2 := computableInPolyTime_fst encI unaryUnit
  have hts2 := pf2.comp hts1; have hw2 := pf2.comp hw1; have hi2 := pf2.comp hi1
  have hlen2 := pf2.comp hlen1
  have hj2 : ComputableInPolyTime encIJ unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf3 := computableInPolyTime_fst encIJ unaryUnit
  have hts3 := pf3.comp hts2; have hi3 := pf3.comp hi2; have hj3 := pf3.comp hj2
  have hlen3 := pf3.comp hlen2
  have hg3 : ComputableInPolyTime encIJG unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have pf4 := computableInPolyTime_fst encIJG unaryUnit
  have hts4 := pf4.comp hts3; have hg4 := pf4.comp hg3
  have hr4 : ComputableInPolyTime encIJGR unaryUnit Prod.snd := computableInPolyTime_snd _ _
  have hti2 := (hts2.prodMk hi2).comp computableInPolyTime_getD_binNatList
  have htj2 := (hts2.prodMk hj2).comp computableInPolyTime_getD_binNatList
  have hcons := hlen0.forall_lt (hlen1.forall_lt (ComputableInPolyTime.ite
    ((((hti2.prodMk (computableInPolyTime_const encIJ encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binNat).not).and
      ((hti2.prodMk htj2).comp computableInPolyTime_eq_binNat))
    ((polyTime_list_getD hw2 hi2).beq_bool (polyTime_list_getD hw2 hj2))
    (computableInPolyTime_const encIJ encodeBool true)))
  have hsetStart := (polyTime_eq hi1 (computableInPolyTime_const encI unaryUnit 0)).not.and
    ((((hts1.prodMk (polyTime_sub hi1 (computableInPolyTime_const encI unaryUnit 1))).comp
      computableInPolyTime_getD_binNatList).prodMk
      (computableInPolyTime_const encI encodeBinaryNat 0)).comp computableInPolyTime_eq_binNat)
  have hnz3 := ((((hts3.prodMk hg3).comp computableInPolyTime_getD_binNatList).prodMk
    (computableInPolyTime_const encIJG encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binNat).not
  have hseg := (polyTime_le hi2 hj2).and (hlen2.forall_lt (ComputableInPolyTime.ite
    ((polyTime_le hi3 hg3).and (polyTime_le hg3 hj3)) hnz3
    (computableInPolyTime_const encIJG encodeBool true)))
  have hnz4 := ((((hts4.prodMk hr4).comp computableInPolyTime_getD_binNatList).prodMk
    (computableInPolyTime_const encIJGR encodeBinaryNat 0)).comp
      computableInPolyTime_eq_binNat).not
  have hinGround := hlen2.exists_lt ((hlen3.forall_lt (ComputableInPolyTime.ite
    (polyTime_le hr4 hg4) hnz4 (computableInPolyTime_const encIJGR encodeBool true))).and
    ((((hts3.prodMk hg3).comp computableInPolyTime_getD_binNatList).prodMk
      ((hts3.prodMk hj3).comp computableInPolyTime_getD_binNatList)).comp
      computableInPolyTime_eq_binNat))
  have hwj := polyTime_list_getD hw2 hj2
  have hsplit := hlen0.forall_lt (ComputableInPolyTime.ite hsetStart
    ((hlen1.exists_lt ((hseg.and hinGround).and hwj)).and
      (hlen1.exists_lt ((hseg.and hinGround).and hwj.not)))
    (computableInPolyTime_const encI encodeBool true))
  exact (hcons.and hsplit).of_eq fun _ ↦ rfl

private lemma setSplitting_mem_NP : InNP encSetSplitting SetSplitting := by
  classical
  have htoks : ComputableInPolyTime encSetSplitting encodeBinaryNatList setSplittingToks :=
    computableInPolyTime_of_raw (computableInPolyTime_encode_raw encSetSplitting) fun _ ↦ rfl
  let V : SetSplittingInstance × List Bool → Bool := fun p ↦
    tokSetSplittingVerifier (setSplittingToks p.1, p.2)
  have hV : ComputableInPolyTime (encodeProdList encSetSplitting id) encodeBool V :=
    (((computableInPolyTime_fst encSetSplitting id).comp htoks).prodMk
      (computableInPolyTime_snd encSetSplitting id)).comp poly_tokSetSplittingVerifier
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun inst ↦ ?_⟩
  set ts := setSplittingToks inst
  have hnat_len (s : List ℕ) : (natListTok s).length = s.length + 1 := by simp [natListTok]
  have hnat_lt (s : List ℕ) {r : ℕ} (hr : r < s.length) :
      (natListTok s).getD r 0 = s[r]'hr + 1 := by
    rw [natListTok, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hr]),
      List.getElem?_map, List.getElem?_eq_getElem hr]; rfl
  have hnat_end (s : List ℕ) : (natListTok s).getD s.length 0 = 0 := by
    rw [natListTok, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]; simp
  have hts_eq : ts = (inst.ground :: inst.sets).flatMap natListTok := rfl
  have hseg_getD (p : List (List ℕ)) (s : List ℕ) (q : List (List ℕ)) {r : ℕ}
      (hr : r < (natListTok s).length) :
      ((p ++ s :: q).flatMap natListTok).getD ((p.flatMap natListTok).length + r) 0 =
        (natListTok s).getD r 0 := by
    simp only [List.flatMap_append, List.flatMap_cons]
    rw [getD_app_right _ _ _ (by omega),
      show (p.flatMap natListTok).length + r - (p.flatMap natListTok).length = r by omega,
      getD_app_left _ _ _ hr]
  have hdecomp : ∀ (L : List (List ℕ)) {i : ℕ}, i < (L.flatMap natListTok).length →
      ∃ p s q r, L = p ++ s :: q ∧ r < (natListTok s).length ∧
        i = (p.flatMap natListTok).length + r := by
    intro L; induction L with
    | nil => intro i hi; simp at hi
    | cons s t ih =>
      intro i hi; by_cases hlt : i < (natListTok s).length
      · exact ⟨[], s, t, i, rfl, hlt, by simp⟩
      · have hi' : i - (natListTok s).length < (t.flatMap natListTok).length := by
          simp only [List.flatMap_cons, List.length_append] at hi ⊢; omega
        obtain ⟨p, s', q, r, rfl, hr, heq⟩ := ih hi'
        refine ⟨s :: p, s', q, r, rfl, hr, ?_⟩
        simp only [List.flatMap_cons, List.length_append] at heq ⊢; omega
  have hset_starts : ∀ {i : ℕ}, i < ts.length →
      ((!decide (i = 0) && decide (ts.getD (i - 1) 0 = 0)) = true ↔
        ∃ p s q, inst.sets = p ++ s :: q ∧
          i = ((inst.ground :: p).flatMap natListTok).length) := by
    intro i hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨hi0, hprev⟩
      obtain ⟨P, s, q, r, hEq, hr, rfl⟩ := hdecomp (inst.ground :: inst.sets) hi
      rcases eq_or_ne r 0 with rfl | hr0
      · cases P with
        | nil => simp at hi0
        | cons g p =>
          have ⟨hg, hp⟩ := List.cons.inj hEq
          exact ⟨p, s, q, hp, by rw [← hg]; omega⟩
      · exfalso
        have hrlt : r - 1 < s.length := by rw [hnat_len] at hr; omega
        rw [hts_eq, hEq, show (P.flatMap natListTok).length + r - 1 =
            (P.flatMap natListTok).length + (r - 1) by omega,
          hseg_getD P s q (by rw [hnat_len]; omega), hnat_lt s hrlt] at hprev
        omega
    · rintro ⟨p, s, q, hEq, rfl⟩
      refine ⟨by simp [hnat_len], ?_⟩
      cases p using List.reverseRecOn with
      | nil =>
        have : ((inst.ground :: []).flatMap natListTok).length = inst.ground.length + 1 := by
          simp [hnat_len]
        have hhd := hseg_getD [] inst.ground (s :: q) (r := inst.ground.length)
          (by rw [hnat_len]; omega)
        simp only [List.flatMap_nil, List.length_nil, Nat.zero_add, List.nil_append,
          hnat_end] at hhd
        rw [this, Nat.add_sub_cancel, hts_eq, hEq]; exact hhd
      | append_singleton p' s₀ =>
        have hL : ((inst.ground :: (p' ++ [s₀])).flatMap natListTok).length =
            ((inst.ground :: p').flatMap natListTok).length + s₀.length + 1 := by
          simp [List.flatMap_append, hnat_len]; omega
        rw [hL, show ((inst.ground :: p').flatMap natListTok).length + s₀.length + 1 - 1 =
            ((inst.ground :: p').flatMap natListTok).length + s₀.length by omega, hts_eq, hEq]
        have hEq2 : inst.ground :: ((p' ++ [s₀]) ++ s :: q) =
            (inst.ground :: p') ++ s₀ :: (s :: q) := by simp
        rw [hEq2, hseg_getD (inst.ground :: p') s₀ (s :: q) (by rw [hnat_len]; omega), hnat_end]
  have hseg_nz : ∀ (P : List (List ℕ)) (s : List ℕ) (q : List (List ℕ)) (j : ℕ),
      inst.ground :: inst.sets = P ++ s :: q →
      let i := (P.flatMap natListTok).length
      (i ≤ j ∧ j < ts.length ∧ ∀ r < ts.length, i ≤ r → r ≤ j → ts.getD r 0 ≠ 0) ↔
        ∃ t < s.length, j = i + t := by
    intro P s q j hEq i
    constructor
    · rintro ⟨hij, _, hnz⟩
      refine ⟨j - i, ?_, by omega⟩
      by_contra hge
      have hle : s.length ≤ j - i := Nat.le_of_not_lt hge
      have hlt : i + s.length < ts.length := by
        rw [hts_eq, hEq]; simp [i, List.flatMap_append, hnat_len]; omega
      have h0 := hnz (i + s.length) hlt (by omega) (by omega)
      rw [hts_eq, hEq, hseg_getD P s q (by rw [hnat_len]; omega), hnat_end] at h0
      exact h0 rfl
    · rintro ⟨t, ht, rfl⟩
      have hlt : i + t < ts.length := by
        rw [hts_eq, hEq]; simp [i, List.flatMap_append, hnat_len]; omega
      refine ⟨by omega, hlt, fun r _ hri hrt ↦ ?_⟩
      rw [hts_eq, hEq, show r = i + (r - i) by omega,
        hseg_getD P s q (by rw [hnat_len]; omega), hnat_lt s (by omega)]
      omega
  have hground_iff : ∀ (x : ℕ),
      (∃ g < ts.length, (∀ r < ts.length, r ≤ g → ts.getD r 0 ≠ 0) ∧ ts.getD g 0 = x + 1) ↔
        x ∈ inst.ground := by
    intro x
    constructor
    · rintro ⟨g, hglt, hnz, hgx⟩
      have hseg := (hseg_nz [] inst.ground inst.sets g rfl).mp ⟨Nat.zero_le _, hglt,
        fun r hr _ hrg ↦ hnz r hr hrg⟩
      obtain ⟨t, ht, rfl⟩ := hseg
      simp only [List.flatMap_nil, List.length_nil, Nat.zero_add] at hgx
      have hhd := hseg_getD [] inst.ground inst.sets (r := t) (by rw [hnat_len]; omega)
      simp only [List.flatMap_nil, List.length_nil, Nat.zero_add, List.nil_append] at hhd
      rw [hts_eq, hhd, hnat_lt inst.ground ht] at hgx
      have : inst.ground[t]'ht = x := by omega
      exact this ▸ List.getElem_mem ht
    · intro hx
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      have hseg := (hseg_nz [] inst.ground inst.sets t rfl).mpr ⟨t, ht, by simp⟩
      refine ⟨t, hseg.2.1, fun r hr hrt ↦ hseg.2.2 r hr (Nat.zero_le _) hrt, ?_⟩
      have hhd := hseg_getD [] inst.ground inst.sets (r := t) (by rw [hnat_len]; omega)
      simp only [List.flatMap_nil, List.length_nil, Nat.zero_add, List.nil_append] at hhd
      rw [hts_eq, hhd, hnat_lt inst.ground ht]
  constructor
  · rintro ⟨A, hAsub, hsp⟩
    refine ⟨ts.map fun t ↦ decide (t - 1 ∈ A), by
      simp only [List.length_map, encSetSplitting, Function.Embedding.coeFn_mk, Polynomial.eval_X]
      exact length_le_length_encodeBinaryNatList ts, ?_⟩
    have hgetW : ∀ {i : ℕ}, i < ts.length →
        (ts.map fun t ↦ decide (t - 1 ∈ A)).getD i false = decide (ts.getD i 0 - 1 ∈ A) :=
          fun hi ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [V, tokSetSplittingVerifier, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨fun i hi j hj ↦ ?_, fun i hi ↦ ?_⟩
    · split_ifs with hc
      · simp only [decide_eq_true_eq] at hc; rw [hgetW hi, hgetW hj, hc.2, beq_self_eq_true]
      · rfl
    · split_ifs with hst'
      · have hst : (!decide (i = 0) && decide (ts.getD (i - 1) 0 = 0)) = true :=
          Bool.and_eq_true_iff.mpr hst'
        simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range]
        obtain ⟨p, s, q, hsEq, rfl⟩ := (hset_starts hi).mp hst
        obtain ⟨⟨u, hu, huA⟩, ⟨v, hv, hvG, hvA⟩⟩ := hsp s (by rw [hsEq]; simp)
        have hmk : ∀ (x : ℕ) (hx : x ∈ s) (hxG : x ∈ inst.ground),
            ∃ j < ts.length,
              ((decide (((inst.ground :: p).flatMap natListTok).length ≤ j) = true ∧
                ((List.range ts.length).all fun r ↦
                  if decide (((inst.ground :: p).flatMap natListTok).length ≤ r) = true ∧
                    decide (r ≤ j) = true
                  then !decide (ts.getD r 0 = 0) else true) = true) ∧
                ∃ g < ts.length,
                  ((List.range ts.length).all fun r ↦
                    if decide (r ≤ g) = true then !decide (ts.getD r 0 = 0) else true) = true ∧
                  decide (ts.getD g 0 = ts.getD j 0) = true) ∧
              ts.getD j 0 = x + 1 := by
          intro x hx hxG; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
          have hEq' : inst.ground :: inst.sets = (inst.ground :: p) ++ s :: q := by rw [hsEq]; rfl
          have hseg := (hseg_nz (inst.ground :: p) s q _ hEq').mpr ⟨t, ht, rfl⟩
          have htok : ts.getD (((inst.ground :: p).flatMap natListTok).length + t) 0 =
              s[t]'ht + 1 := by
            rw [hts_eq, hEq', hseg_getD (inst.ground :: p) s q (by rw [hnat_len]; omega),
              hnat_lt s ht]
          obtain ⟨g, hglt, hgnz, hgx⟩ := (hground_iff (s[t]'ht)).mpr hxG
          refine ⟨_, hseg.2.1, ?_, htok⟩
          simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range]
          refine ⟨⟨hseg.1, fun r hr ↦ ?_⟩, g, hglt, fun r hr ↦ ?_, hgx.trans htok.symm⟩
          · split_ifs with hc
            · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
              exact hseg.2.2 r hr hc.1 hc.2
            · rfl
          · split_ifs with hc
            · simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hgnz r hr hc
            · rfl
        obtain ⟨ju, hju, hcondU, htokU⟩ := hmk u hu (hAsub u huA)
        obtain ⟨jv, hjv, hcondV, htokV⟩ := hmk v hv hvG
        refine ⟨⟨ju, hju, hcondU, by rw [hgetW hju, htokU]; simp [huA]⟩,
          ⟨jv, hjv, hcondV, by rw [hgetW hjv, htokV]; simp [hvA]⟩⟩
      · rfl
  · rintro ⟨w, _, hacc⟩
    simp only [V, tokSetSplittingVerifier, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at hacc
    obtain ⟨hcons, hsplit⟩ := hacc
    let A : Finset ℕ := inst.ground.toFinset.filter fun v ↦
      ∃ g < ts.length, (∀ r < ts.length, r ≤ g → ts.getD r 0 ≠ 0) ∧
        ts.getD g 0 = v + 1 ∧ w.getD g false = true
    refine ⟨A, fun v hv ↦ List.mem_toFinset.mp (Finset.mem_filter.mp hv).1, fun s hs ↦ ?_⟩
    obtain ⟨p, q, hsEq⟩ := List.append_of_mem hs
    set i := ((inst.ground :: p).flatMap natListTok).length
    have hEq' : inst.ground :: inst.sets = (inst.ground :: p) ++ s :: q := by rw [hsEq]; rfl
    have hilt : i < ts.length := by rw [hts_eq, hEq']; simp [i, List.flatMap_append, hnat_len]
    have hst' : (!decide (i = 0)) = true ∧ decide ((setSplittingToks inst).getD (i - 1) 0 = 0) =
        true := Bool.and_eq_true_iff.mp ((hset_starts hilt).mpr ⟨p, s, q, hsEq, rfl⟩)
    have hsi := hsplit i hilt
    simp only [hst'.1, hst'.2, and_self, ↓reduceIte, Bool.and_eq_true, List.any_eq_true,
      List.mem_range] at hsi
    have hdec : ∀ {j : ℕ}, j < ts.length →
        ((decide (i ≤ j) = true ∧
          ((List.range ts.length).all fun r ↦
            if decide (i ≤ r) = true ∧ decide (r ≤ j) = true then
              !decide (ts.getD r 0 = 0) else true) = true) ∧
          ∃ g < ts.length,
            ((List.range ts.length).all fun r ↦
              if decide (r ≤ g) = true then !decide (ts.getD r 0 = 0) else true) = true ∧
            decide (ts.getD g 0 = ts.getD j 0) = true) →
        ∃ x ∈ s, x ∈ inst.ground ∧ ts.getD j 0 = x + 1 ∧
          (x ∈ A ↔ w.getD j false = true) := by
      intro j hj hcond
      simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcond
      obtain ⟨⟨hij, hnzS⟩, g, hglt, hnzG, hge⟩ := hcond
      have hseg := (hseg_nz (inst.ground :: p) s q j hEq').mp ⟨hij, hj, fun r hr h1 h2 ↦ by
        have := hnzS r hr
        have h1' : i ≤ r := h1
        simp only [h1', h2, and_self, ↓reduceIte, Bool.not_eq_true',
          decide_eq_false_iff_not] at this
        exact this⟩
      obtain ⟨t, ht, rfl⟩ := hseg
      have htok : ts.getD (i + t) 0 = s[t]'ht + 1 := by
        rw [hts_eq, hEq', hseg_getD (inst.ground :: p) s q (by rw [hnat_len]; omega), hnat_lt s ht]
      have hgnz : ∀ r < ts.length, r ≤ g → ts.getD r 0 ≠ 0 := fun r hr hrg ↦ by
        have := hnzG r hr
        simp only [hrg, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact this
      have hxG : s[t]'ht ∈ inst.ground := (hground_iff _).mp ⟨g, hglt, hgnz, hge.trans htok⟩
      refine ⟨s[t]'ht, List.getElem_mem ht, hxG, htok, ?_⟩
      simp only [A, Finset.mem_filter, List.mem_toFinset, hxG, true_and]
      constructor
      · rintro ⟨g', hg'lt, _, hg'eq, hwg'⟩
        have hc := hcons g' hg'lt (i + t) hj
        have hcond1 : (!decide ((setSplittingToks inst).getD g' 0 = 0)) = true := by
          change (!decide (ts.getD g' 0 = 0)) = true; rw [hg'eq]; simp
        have hcond2 : decide ((setSplittingToks inst).getD g' 0 =
            (setSplittingToks inst).getD (i + t) 0) = true :=
          decide_eq_true (hg'eq.trans htok.symm)
        simp only [hcond1, hcond2, and_self, ↓reduceIte, beq_iff_eq] at hc
        exact hc.symm.trans hwg'
      · intro hwj
        have hc := hcons g hglt (i + t) hj
        have hcond1 : (!decide ((setSplittingToks inst).getD g 0 = 0)) = true := by
          change (!decide (ts.getD g 0 = 0)) = true; rw [hge, htok]; simp
        have hcond2 : decide ((setSplittingToks inst).getD g 0 =
            (setSplittingToks inst).getD (i + t) 0) = true := decide_eq_true hge
        simp only [hcond1, hcond2, and_self, ↓reduceIte, beq_iff_eq] at hc
        exact ⟨g, hglt, hgnz, hge.trans htok, hc.trans hwj⟩
    obtain ⟨⟨ju, hju, hcu, hwu⟩, ⟨jv, hjv, hcv, hwv⟩⟩ := hsi
    obtain ⟨u, hu, _, _, huA⟩ := hdec hju hcu
    obtain ⟨v, hv, hvG, _, hvA⟩ := hdec hjv hcv
    exact ⟨⟨u, hu, huA.mpr hwu⟩, ⟨v, hv, hvG, fun h ↦ by rw [hvA.mp h] at hwv; cases hwv⟩⟩

/-- `SetSplitting` (Garey and Johnson SP4) is `NP`-hard. -/
theorem setSplitting_npHard : IsNPHard encSetSplitting SetSplitting :=
  IsNPHard.of_threeSAT_reducible
    (((polyTimeManyOneReducible_threeSAT_mnae3.trans
      polyTimeManyOneReducible_mnae3_to_minDegTwo).trans
      (polyTimeManyOneReducible_iff.mpr
        ⟨mnae3MinDegToPositiveNAEEU, poly_mnae3MinDegToPositiveNAEEU,
          fun Φ ↦ (mnae3MinDegToPositiveNAEEU_mem_iff Φ).symm⟩)).trans
      ((polyTimeReducible_positiveNAEEUThreeSAT_positiveNAEThreeSAT.trans
        polyTimeReducible_positiveNAEThreeSAT_positiveNAESAT).trans
        polyTimeReducible_positiveNAESAT_setSplitting))

/-- `SetSplitting` (Garey and Johnson SP4) is `NP`-complete. -/
theorem setSplitting_npComplete : IsNPComplete encSetSplitting SetSplitting :=
  isNPComplete_iff.mpr ⟨setSplitting_mem_NP, setSplitting_npHard⟩

private theorem positiveNAEEUThreeSAT_nonempty :
    [[(0, true), (1, true), (2, true)]] ∈ positiveNAEEUThreeSAT ∧
      [[(0, true), (1, true)], [(1, true), (2, true)], [(0, true), (2,
        true)]] ∉ positiveNAESAT := by
  refine ⟨⟨fun c hc ↦ ?_, rfl, ⟨fun v ↦ v == 0, by decide⟩⟩, fun h ↦ ?_⟩
  · simp only [List.mem_singleton] at hc; subst hc; exact ⟨rfl, by decide⟩
  · obtain ⟨_, σ, hσ⟩ := mem_positiveNAESAT_iff.mp h
    have hneq (a b : ℕ) (h : (∃ v, (v, true) ∈ [(a, true), (b, true)] ∧ σ v = true) ∧
        (∃ v, (v, true) ∈ [(a, true), (b, true)] ∧ σ v = false)) : σ a ≠ σ b := by
      rintro heq; obtain ⟨⟨u, hu, htu⟩, ⟨v, hv, hfv⟩⟩ := h
      simp only [List.mem_cons, Prod.mk.injEq, and_true, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        exact Bool.false_ne_true (by simp_all)
    have n01 := hneq 0 1 (hσ [(0, true), (1, true)] (by simp))
    have n12 := hneq 1 2 (hσ [(1, true), (2, true)] (by simp))
    have n02 := hneq 0 2 (hσ [(0, true), (2, true)] (by simp))
    revert n01 n12 n02; cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> decide

end PaperLib.Computability
