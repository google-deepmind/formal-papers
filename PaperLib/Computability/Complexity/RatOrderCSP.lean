module

public import PaperLib.Computability.Complexity.DisjointCSPCombination
public import PaperLib.Logic.Temporal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Tractability of $(\mathbb{Q}; <)$

This module defines the canonical relational signature and structure for $(\mathbb{Q}; <)$
(`RatLtRel`, `RatLtLang`, `ratLtStructure`), establishes its basic temporal and polymorphism
properties, and proves unconditionally under standard Lean axioms that `StructureCSP RatLtLang ℚ`
belongs to `Computability.InP` via a capped Bellman–Ford rank fixed-point iteration.

## Main definitions

* `PaperLib.CSP.RatLtRel`, `PaperLib.CSP.RatLtLang`, `PaperLib.CSP.ratLtStructure`: canonical
  relational signature and structure for $(\mathbb{Q}; <)$.

## Main results

* `PaperLib.CSP.isTemporalStructure_ratLt`, `PaperLib.CSP.isFOExpansionOfRatLt_ratLt`,
  `PaperLib.CSP.hasBinaryInjectivePolymorphism_ratLt`: model-theoretic and polymorphism properties
  of $(\mathbb{Q}; <)$.
* `PaperLib.CSP.structureCSP_ratLt_mem_P`: `StructureCSP RatLtLang ℚ` lies in `Computability.InP`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058).
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language _root_.Computability
open PaperLib.Computability PaperLib.Computability.PolyCombinators
open PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

/-- Relation symbols of the canonical strict linear order signature `(<)`. -/
inductive RatLtRel : ℕ → Type where
  /-- The binary strict order relation `<`. -/
  | lt : RatLtRel 2
  deriving DecidableEq

/-- The relational language of a single binary strict order symbol `<`. -/
@[expose] def RatLtLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := RatLtRel

instance : RatLtLang.IsRelational := fun _ => Empty.instIsEmpty

instance : Finite (AtomSym RatLtLang) := by
  let f : AtomSym RatLtLang → Fin 3
    | .falsum => 0
    | .eq => 1
    | .rel _ .lt => 2
  refine Finite.of_injective f fun a b hab => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl
    | eq => simp [f] at hab
    | rel _ r => cases r; simp [f] at hab
  | eq =>
    cases b with
    | falsum => simp [f] at hab
    | eq => rfl
    | rel _ r => cases r; simp [f] at hab
  | rel _ r1 =>
    cases r1
    cases b with
    | falsum => simp [f] at hab
    | eq => simp [f] at hab
    | rel _ r2 => cases r2; rfl

/-- The canonical $(\mathbb{Q}; <)$ structure in `RatLtLang`. -/
instance ratLtStructure : RatLtLang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap
    | .lt, x => x 0 < x 1

theorem isTemporalStructure_ratLt : IsTemporalStructure RatLtLang :=
  ⟨fun {k} r => by cases r; exact isTemporalRelation_relLt⟩

theorem isFOExpansionOfRatLt_ratLt : IsFOExpansionOfRatLt RatLtLang :=
  ⟨isTemporalStructure_ratLt, ⟨.lt, fun _ => Iff.rfl⟩⟩

theorem hasBinaryInjectivePolymorphism_ratLt : HasBinaryInjectivePolymorphism RatLtLang ℚ :=
  ⟨opLex, injective_opLex,
    (isStructurePolymorphism_iff_forall_rel (L := RatLtLang) (f := opLex)).mpr
      fun {k} r => by cases r; exact isPolymorphism_opLex_relLt⟩

private theorem length_frameBits_eq (w : List Bool) :
    (frameBits w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [frameBits_cons, ih]; omega

private theorem length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a as ih =>
    rw [encList_cons, List.length_append, length_frameBits_eq, List.length_cons]
    omega

/-- The number of variable occurrences in a CSP instance is bounded by the bit-length of its
encoding. -/
theorem length_cspVars_le_length_encCSP {Rel : Type} (encRel : Rel ↪ List Bool)
    (F : CSP Rel ℕ) : F.vars.length ≤ (encCSP encRel encNat F).length := by
  induction F with
  | nil => simp [CSP.vars]
  | cons c F ih =>
    have hc : c.scope.length ≤ (encConstraint encRel encNat c).length := by
      have h1 : c.scope.length ≤ (encList encNat c.scope).length :=
        length_le_encList encNat c.scope
      simp only [encConstraint_apply, encPair_apply, List.length_append]
      omega
    have hcons : (encCSP encRel encNat (c :: F)).length =
        2 * (encConstraint encRel encNat c).length + 1 + (encCSP encRel encNat F).length := by
      change (encList (encConstraint encRel encNat) (c :: F)).length = _
      rw [encList_cons, List.length_append, length_frameBits_eq]; rfl
    have hvars_cons : (CSP.vars (c :: F)).length = c.scope.length + (CSP.vars F).length := by
      simp [CSP.vars]
    omega

private theorem list_sum_le_of_forall_le (l : List ℕ) (b : ℕ) (h : ∀ x ∈ l, x ≤ b) :
    l.sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem list_sum_le_of_pointwise_le {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (hle : ∀ i (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(hlen ▸ hi)) : l₁.sum ≤ l₂.sum := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      have hlen' : l₁.length = l₂.length := by simpa using hlen
      have hab : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have hrest := ih hlen' fun i hi => hle (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.sum_cons]
      omega

private theorem list_sum_lt_of_pointwise_le_and_lt {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (hle : ∀ i (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(hlen ▸ hi))
    (hne : l₁ ≠ l₂) : l₁.sum < l₂.sum := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      have hlen' : l₁.length = l₂.length := by simpa using hlen
      have hab : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have htail : ∀ i (hi : i < l₁.length), l₁[i] ≤ l₂[i]'(hlen' ▸ hi) := fun i hi =>
        hle (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.sum_cons]
      by_cases hlt : a < b
      · have hsum_le := list_sum_le_of_pointwise_le hlen' htail
        omega
      · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
        subst heq
        have hlne : l₁ ≠ l₂ := fun h => hne (congrArg (a :: ·) h)
        have hlt_tail := ih hlen' htail hlne
        omega

private def ratLtRankAt (vs rk : List ℕ) (v : ℕ) : ℕ :=
  rk.getD (vs.idxOf v) 0

private def ratLtEdgeContrib (vs rk : List ℕ) (v : ℕ)
    (c : Constraint (AtomSym RatLtLang) ℕ) : ℕ :=
  match c.rel with
  | .falsum => 0
  | .eq =>
    let u := c.scope.getD 0 0
    let w := c.scope.getD 1 0
    max (if w == v then ratLtRankAt vs rk u else 0)
      (if u == v then ratLtRankAt vs rk w else 0)
  | .rel _ .lt =>
    let u := c.scope.getD 0 0
    let w := c.scope.getD 1 0
    if w == v then ratLtRankAt vs rk u + 1 else 0

private def ratLtRelaxVar (F : CSP (AtomSym RatLtLang) ℕ) (rk : List ℕ) (v : ℕ) : ℕ :=
  let vs := F.vars
  min vs.length (F.foldl (fun acc c => max acc (ratLtEdgeContrib vs rk v c)) (ratLtRankAt vs rk v))

private def ratLtRelaxStep (p : CSP (AtomSym RatLtLang) ℕ × List ℕ) :
    CSP (AtomSym RatLtLang) ℕ × List ℕ :=
  (p.1, p.1.vars.map (ratLtRelaxVar p.1 p.2))

private def ratLtCheckConstraint (vs rk : List ℕ)
    (c : Constraint (AtomSym RatLtLang) ℕ) : Bool :=
  match c.rel with
  | .falsum => false
  | .eq =>
    let u := c.scope.getD 0 0
    let w := c.scope.getD 1 0
    ratLtRankAt vs rk u == ratLtRankAt vs rk w
  | .rel _ .lt =>
    let u := c.scope.getD 0 0
    let w := c.scope.getD 1 0
    decide (ratLtRankAt vs rk u < ratLtRankAt vs rk w)

private def ratLtInitRank (F : CSP (AtomSym RatLtLang) ℕ) : List ℕ :=
  F.vars.map fun _ => 0

private def ratLtFinalState (F : CSP (AtomSym RatLtLang) ℕ) :
    CSP (AtomSym RatLtLang) ℕ × List ℕ :=
  ratLtRelaxStep^[F.vars.length * F.vars.length] (F, ratLtInitRank F)

private def cspValidArity {Rel V : Type*} (arity : Rel → ℕ) (F : CSP Rel V) : Bool :=
  F.all fun c => decide (c.scope.length = arity c.rel)

private theorem cspValidArity_eq_true_iff {Rel V : Type*} (arity : Rel → ℕ) (F : CSP Rel V) :
    cspValidArity arity F = true ↔ F.WellFormed arity := by
  simp [cspValidArity, CSP.WellFormed]

private def ratLtDec (F : CSP (AtomSym RatLtLang) ℕ) : Bool :=
  cspValidArity atomArity F && F.all (ratLtCheckConstraint F.vars (ratLtFinalState F).2)

private theorem ratLtRelaxStep_iter_inv (F : CSP (AtomSym RatLtLang) ℕ) (i : ℕ) :
    (ratLtRelaxStep^[i] (F, ratLtInitRank F)).1 = F ∧
    (ratLtRelaxStep^[i] (F, ratLtInitRank F)).2.length = F.vars.length ∧
    ∀ x ∈ (ratLtRelaxStep^[i] (F, ratLtInitRank F)).2, x ≤ F.vars.length := by
  induction i with
  | zero =>
    refine ⟨rfl, by simp [ratLtInitRank], fun x hx => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨h1, _, _⟩
    refine ⟨by simp [ratLtRelaxStep, h1], by simp [ratLtRelaxStep, h1], fun x hx => ?_⟩
    simp only [ratLtRelaxStep, h1, List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact Nat.min_le_left _ _

private theorem ptBitsEq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x = g x)) := by
  have hbit : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ => (f q.1).getD q.2 false == (g q.1).getD q.2 false) :=
    (pget_d (pfst.comp hf) psnd).beq_bool (pget_d (pfst.comp hg) psnd)
  exact ((peq (plen hf) (plen hg)).and ((plen hf).forall_lt hbit)).of_eq fun x => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨hlen, hb⟩
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have h := hb i hi₁
      rwa [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at h
    · intro h; rw [h]; exact ⟨rfl, fun _ _ => rfl⟩

private theorem idxOf_le_of_getElem_eq (l : List ℕ) (v : ℕ) :
    ∀ j (hj : j < l.length), l[j] = v → l.idxOf v ≤ j := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a as ih =>
    intro j hj heq
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at heq
      subst heq; simp [List.idxOf_cons_self]
    | succ j =>
      simp only [List.getElem_cons_succ] at heq
      by_cases hav : a = v
      · subst hav; simp [List.idxOf_cons_self]
      · rw [List.idxOf_cons_ne _ hav]
        exact Nat.succ_le_succ (ih j (Nat.lt_of_succ_lt_succ hj) heq)

private theorem idxOf_eq_length_of_not_mem (l : List ℕ) (v : ℕ) (hv : v ∉ l) :
    l.idxOf v = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hne : a ≠ v := fun h => hv (h ▸ List.mem_cons_self)
    have hmem : v ∉ as := fun h => hv (List.mem_cons_of_mem a h)
    rw [List.idxOf_cons_ne _ hne, List.length_cons, ih hmem]

private theorem idxOf_eq_count_range (l : List ℕ) (v : ℕ) :
    ((List.range l.length).filter fun i =>
      (List.range (i + 1)).all fun j => !decide (l.getD j 0 = v)).length = l.idxOf v := by
  by_cases hv : v ∈ l
  · have hk : l.idxOf v < l.length := List.idxOf_lt_length_iff.mpr hv
    have hfilt : (List.range l.length).filter
        (fun i => (List.range (i + 1)).all fun j => !decide (l.getD j 0 = v)) =
        (List.range l.length).filter (fun i => decide (i < l.idxOf v)) := by
      refine List.filter_congr fun i hi => ?_
      have hi_lt : i < l.length := List.mem_range.mp hi
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      constructor
      · intro hall
        by_contra hge
        have hle : l.idxOf v ≤ i := Nat.le_of_not_lt hge
        have hne := hall (l.idxOf v) (by omega)
        rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf hk] at hne
        exact hne rfl
      · intro hilt j hj
        have hj_lt : j < l.length := by omega
        rw [List.getD_eq_getElem _ _ hj_lt]
        intro heq
        have hle := idxOf_le_of_getElem_eq l v j hj_lt heq
        omega
    rw [hfilt, length_filter_range_lt l.length (l.idxOf v) (le_of_lt hk)]
  · have hfilt : (List.range l.length).filter
        (fun i => (List.range (i + 1)).all fun j => !decide (l.getD j 0 = v)) =
        List.range l.length := by
      refine List.filter_eq_self.mpr fun i hi => ?_
      have hi_lt : i < l.length := List.mem_range.mp hi
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
      intro j hj
      have hj_lt : j < l.length := by omega
      rw [List.getD_eq_getElem _ _ hj_lt]
      intro heq
      exact hv (heq ▸ List.getElem_mem hj_lt)
    rw [hfilt, List.length_range, idxOf_eq_length_of_not_mem l v hv]

private theorem computableInPolyTime_idxOf_binNatList :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNat) unaryUnit
      (fun p : List ℕ × ℕ => p.1.idxOf p.2) := by
  let encLV := encodeProdList encodeBinaryNatList encodeBinaryNat
  let encLVI := encodeProdList encLV unaryUnit
  have hLen : ComputableInPolyTime encLV unaryUnit (fun p : List ℕ × ℕ => p.1.length) :=
    pfst.comp computableInPolyTime_length_binNatList
  have hPred : ComputableInPolyTime encLVI encodeBool
      (fun q : (List ℕ × ℕ) × ℕ =>
        (List.range (q.2 + 1)).all fun j => !decide (q.1.1.getD j 0 = q.1.2)) := by
    have hBound : ComputableInPolyTime encLVI unaryUnit (fun q : (List ℕ × ℕ) × ℕ => q.2 + 1) :=
      psnd.comp computableInPolyTime_succ_unary
    have hBody : ComputableInPolyTime (encodeProdList encLVI unaryUnit) encodeBool
        (fun r : ((List ℕ × ℕ) × ℕ) × ℕ => !decide (r.1.1.1.getD r.2 0 = r.1.1.2)) :=
      ((((((pfst.comp pfst).comp pfst).prodMk psnd).comp
        computableInPolyTime_getD_binNatList).prodMk
        ((pfst.comp pfst).comp psnd)).comp computableInPolyTime_eq_bin).not
    exact hBound.forall_lt hBody
  exact (hLen.count_lt hPred).of_eq fun ⟨l, v⟩ => idxOf_eq_count_range l v

private theorem foldl_max_eq_max_sup_range {α : Type*} (l : List α) (d : α) (f : α → ℕ)
    (init : ℕ) :
    l.foldl (fun acc x => max acc (f x)) init =
      max init ((Finset.range l.length).sup fun i => f (l.getD i d)) := by
  have hshift : ∀ (xs : List α) (a b : ℕ),
      xs.foldl (fun acc x => max acc (f x)) (max a b) =
        max a (xs.foldl (fun acc x => max acc (f x)) b) := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x xs ih => intro a b; simp only [List.foldl_cons, max_assoc, ih]
  have hsup : l.foldl (fun acc x => max acc (f x)) 0 =
      (Finset.range l.length).sup fun i => f (l.getD i d) := by
    have hfold : ∀ (xs : List α) (acc : ℕ), acc ≤ xs.foldl (fun a x => max a (f x)) acc ∧
        ∀ x ∈ xs, f x ≤ xs.foldl (fun a y => max a (f y)) acc := fun xs => by
      induction xs with
      | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
      | cons x xs ih =>
        intro acc; obtain ⟨h1, h2⟩ := ih (max acc (f x))
        refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact (le_max_right _ _).trans h1
        · exact h2 y hy'
    apply le_antisymm
    · have hle : ∀ (xs : List α) (acc : ℕ),
          acc ≤ ((Finset.range l.length).sup fun i => f (l.getD i d)) →
          (∀ x ∈ xs, x ∈ l) →
          xs.foldl (fun a x => max a (f x)) acc ≤
            (Finset.range l.length).sup fun i => f (l.getD i d) := fun xs => by
        induction xs with
        | nil => intro acc ha _; exact ha
        | cons x xs ih =>
          intro acc ha hsub
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hsub x List.mem_cons_self)
          refine ih _ (max_le ha ?_) fun y hy => hsub y (List.mem_cons_of_mem _ hy)
          rw [← List.getD_eq_getElem l d hi]
          exact Finset.le_sup (f := fun j => f (l.getD j d)) (Finset.mem_range.mpr hi)
      exact hle l 0 (Nat.zero_le _) fun _ h => h
    · refine Finset.sup_le fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']; exact (hfold l 0).2 _ (List.getElem_mem hi')
  rw [← hsup, ← hshift l init 0, Nat.max_zero]

private theorem computableInPolyTime_ratLtDec (enc : AtomSym RatLtLang ↪ List Bool) :
    ComputableInPolyTime (encCSP enc encNat) encodeBool ratLtDec := by
  classical
  let encC := encConstraint enc encNat
  let encF := encCSP enc encNat
  let c₀ : Constraint (AtomSym RatLtLang) ℕ := ⟨.falsum, []⟩
  have hbrNatList : HasCslibEncoding encodeBinaryNatList (encList encNat) :=
    HasCslibEncoding.of_framedList fun xs => by
      simpa only [encNat_apply] using encodeBinaryNatList_def xs
  have hbrC : HasCslibEncoding (fun xs : CSP (AtomSym RatLtLang) ℕ =>
      encodeFramedBoolLists (xs.map encC)) encF :=
    HasCslibEncoding.of_framedList fun xs => by
      rw [encodeFramedBoolLists_def, List.flatMap_map]
  have hF_framed : ComputableInPolyTime encF encodeFramedBoolLists
      (fun F : CSP (AtomSym RatLtLang) ℕ => F.map encC) :=
    computableInPolyTime_of_encode_eq hbrC.of_cslib fun _ => rfl
  have hF_len : ComputableInPolyTime encF unaryUnit
      (List.length : CSP (AtomSym RatLtLang) ℕ → ℕ) :=
    (hF_framed.comp computableInPolyTime_framedBoolLists_length).of_eq fun F => by simp
  have hF_getD : ComputableInPolyTime (encodeProdList encF unaryUnit) encC
      (fun p : CSP (AtomSym RatLtLang) ℕ × ℕ => p.1.getD p.2 c₀) :=
    computableInPolyTime_of_encode_eq
      (ComputableInPolyTime.ite (plt psnd (pfst.comp hF_len))
        (((pfst.comp hF_framed).prodMk psnd).comp computableInPolyTime_framedBoolLists_getD)
        (pconst (encC c₀))) fun ⟨F, i⟩ => by
      dsimp only [Function.comp_apply, id_eq]
      by_cases h : i < F.length <;> simp [h, List.getD_eq_getElem?_getD]
  have hC_rel : ComputableInPolyTime encC enc (fun c : Constraint (AtomSym RatLtLang) ℕ => c.rel) :=
    computableInPolyTime_reencode_along
      ((instHasCslibEncodingProd (ea := fun a => enc a)
        (eb := fun b => encList encNat b)).of_cslib.comp pfst)
      (fun c : Constraint (AtomSym RatLtLang) ℕ => (c.rel, c.scope))
      (fun c => encConstraint_apply enc encNat c) (fun _ => rfl)
  have hC_scope : ComputableInPolyTime encC encodeBinaryNatList
      (fun c : Constraint (AtomSym RatLtLang) ℕ => c.scope) :=
    (computableInPolyTime_reencode_along
      ((instHasCslibEncodingProd (ea := fun a => enc a)
        (eb := fun b => encList encNat b)).of_cslib.comp psnd)
      (fun c : Constraint (AtomSym RatLtLang) ℕ => (c.rel, c.scope))
      (fun c => encConstraint_apply enc encNat c)
      (fun _ => rfl)).comp hbrNatList.of_cslib
  have hvars : ComputableInPolyTime encF encodeBinaryNatList
      (CSP.vars : CSP (AtomSym RatLtLang) ℕ → List ℕ) :=
    (computableInPolyTime_cspVars enc).comp hbrNatList.of_cslib
  have hvars_len : ComputableInPolyTime encF unaryUnit
      (fun F : CSP (AtomSym RatLtLang) ℕ => F.vars.length) :=
    hvars.comp computableInPolyTime_length_binNatList
  have hmax_bin : ∀ {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ},
      ComputableInPolyTime ea encodeBinaryNat f → ComputableInPolyTime ea encodeBinaryNat g →
      ComputableInPolyTime ea encodeBinaryNat (fun x => max (f x) (g x)) := by
    intro _ _ _ f g hf hg
    refine (ComputableInPolyTime.ite ((hf.prodMk hg).comp computableInPolyTime_le_bin) hg hf).of_eq
      fun x => ?_
    by_cases h : f x ≤ g x <;> simp [h, le_of_not_ge]
  have hmin_bin : ∀ {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ},
      ComputableInPolyTime ea encodeBinaryNat f → ComputableInPolyTime ea encodeBinaryNat g →
      ComputableInPolyTime ea encodeBinaryNat (fun x => min (f x) (g x)) := by
    intro _ _ _ f g hf hg
    refine (ComputableInPolyTime.ite ((hf.prodMk hg).comp computableInPolyTime_le_bin) hf hg).of_eq
      fun x => ?_
    by_cases h : f x ≤ g x <;> simp [h, le_of_not_ge]
  have hrankAt : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {vs rk : α → List ℕ} {v : α → ℕ},
      ComputableInPolyTime ea encodeBinaryNatList vs →
      ComputableInPolyTime ea encodeBinaryNatList rk →
      ComputableInPolyTime ea encodeBinaryNat v →
      ComputableInPolyTime ea encodeBinaryNat (fun x => ratLtRankAt (vs x) (rk x) (v x)) :=
    fun hvs hrk hv =>
      (hrk.prodMk ((hvs.prodMk hv).comp computableInPolyTime_idxOf_binNatList)).comp
        computableInPolyTime_getD_binNatList
  have hrelEq : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
      {c : α → Constraint (AtomSym RatLtLang) ℕ} (s : AtomSym RatLtLang),
      ComputableInPolyTime ea encC c →
      ComputableInPolyTime ea encodeBool (fun x => decide ((c x).rel = s)) := fun s hc =>
    (ptBitsEq (computableInPolyTime_of_encode_eq (hc.comp hC_rel) fun _ => rfl)
      (pconst (enc s))).of_eq fun x => by simp [enc.injective.eq_iff]
  let encS := encodeProdList encF encodeBinaryNatList
  let encSV := encodeProdList encS encodeBinaryNat
  let encSVI := encodeProdList encSV unaryUnit
  have hedge : ComputableInPolyTime encSVI encodeBinaryNat
      (fun q : ((CSP (AtomSym RatLtLang) ℕ × List ℕ) × ℕ) × ℕ =>
        ratLtEdgeContrib q.1.1.1.vars q.1.1.2 q.1.2 (q.1.1.1.getD q.2 c₀)) := by
    have hF_q : ComputableInPolyTime encSVI encF (fun q => q.1.1.1) :=
      ((pfst.comp pfst).comp pfst)
    have hrk_q : ComputableInPolyTime encSVI encodeBinaryNatList (fun q => q.1.1.2) :=
      ((pfst.comp pfst).comp psnd)
    have hv_q : ComputableInPolyTime encSVI encodeBinaryNat (fun q => q.1.2) := pfst.comp psnd
    have hc_q : ComputableInPolyTime encSVI encC (fun q => q.1.1.1.getD q.2 c₀) :=
      (hF_q.prodMk psnd).comp hF_getD
    have hsc_q := hc_q.comp hC_scope
    have hu := (hsc_q.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList
    have hw := (hsc_q.prodMk (pconst 1)).comp computableInPolyTime_getD_binNatList
    have hvs_q := hF_q.comp hvars
    have hru := hrankAt hvs_q hrk_q hu
    have hrw := hrankAt hvs_q hrk_q hw
    have hbEq1 := ComputableInPolyTime.ite ((hw.prodMk hv_q).comp computableInPolyTime_eq_bin)
      hru (pconst 0)
    have hbEq2 := ComputableInPolyTime.ite ((hu.prodMk hv_q).comp computableInPolyTime_eq_bin)
      hrw (pconst 0)
    have hbEq := hmax_bin hbEq1 hbEq2
    have hbLt := ComputableInPolyTime.ite ((hw.prodMk hv_q).comp computableInPolyTime_eq_bin)
      ((hru.prodMk (pconst 1)).comp computableInPolyTime_add_bin) (pconst 0)
    exact (ComputableInPolyTime.ite (hrelEq .eq hc_q) hbEq
      (ComputableInPolyTime.ite (hrelEq (.rel 2 .lt) hc_q) hbLt (pconst 0))).of_eq fun q => by
        dsimp only [ratLtEdgeContrib]
        cases hr : (q.1.1.1.getD q.2 c₀).rel with
        | falsum => simp
        | eq => simp [beq_iff_eq]
        | rel _ r => cases r; simp [beq_iff_eq]
  have hrelaxVar : ComputableInPolyTime encSV encodeBinaryNat
      (fun p : (CSP (AtomSym RatLtLang) ℕ × List ℕ) × ℕ => ratLtRelaxVar p.1.1 p.1.2 p.2) := by
    have hF_sv : ComputableInPolyTime encSV encF (fun p => p.1.1) := pfst.comp pfst
    have hrk_sv : ComputableInPolyTime encSV encodeBinaryNatList (fun p => p.1.2) := pfst.comp psnd
    have hsup := computableInPolyTime_max_range_bin (hF_sv.comp hF_len) hedge
    have hfold := hmax_bin (hrankAt (hF_sv.comp hvars) hrk_sv psnd) hsup
    have hlenBin := (hF_sv.comp hvars_len).comp computableInPolyTime_unary_to_bin
    exact (hmin_bin hlenBin hfold).of_eq fun ⟨⟨F, rk⟩, v⟩ => by
      simp only [ratLtRelaxVar, foldl_max_eq_max_sup_range F c₀]; rfl
  have hstepList : ComputableInPolyTime encS encodeBinaryNatList
      (fun p : CSP (AtomSym RatLtLang) ℕ × List ℕ => (ratLtRelaxStep p).2) := by
    have hN : ComputableInPolyTime encS unaryUnit (fun p => p.1.vars.length) :=
      pfst.comp hvars_len
    have hEl : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBinaryNat
        (fun q : (CSP (AtomSym RatLtLang) ℕ × List ℕ) × ℕ =>
          ratLtRelaxVar q.1.1 q.1.2 (q.1.1.vars.getD q.2 0)) :=
      (pfst.prodMk ((((pfst.comp pfst).comp hvars).prodMk psnd).comp
        computableInPolyTime_getD_binNatList)).comp hrelaxVar
    exact (computableInPolyTime_build_binNatList hN hEl).of_eq fun ⟨F, rk⟩ => by
      simp only [ratLtRelaxStep]
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp [hi]
  have hfinalRk : ComputableInPolyTime encF encodeBinaryNatList
      (fun F : CSP (AtomSym RatLtLang) ℕ => (ratLtFinalState F).2) := by
    let initRaw : CSP (AtomSym RatLtLang) ℕ → List Bool := fun F =>
      encodeBinaryNatList (ratLtInitRank F)
    let stepRaw : (CSP (AtomSym RatLtLang) ℕ × ℕ) × List Bool → List Bool := fun q =>
      encodeBinaryNatList (ratLtRelaxStep (q.1.1, decodeBinaryNatList q.2)).2
    have hinit : ComputableInPolyTime encF (id : List Bool → List Bool) initRaw :=
      ((computableInPolyTime_build_binNatList hvars_len (pconst 0)).of_eq fun F => by
        simp only [ratLtInitRank]
        refine List.ext_getElem (by simp) fun i _ _ => by simp).comp
        computableInPolyTime_encodeBinaryNatList_raw
    have hstep : ComputableInPolyTime
        (encodeProdList (encodeProdList encF unaryUnit) (id : List Bool → List Bool))
        (id : List Bool → List Bool) stepRaw :=
      (((pfst.comp pfst).prodMk (psnd.comp computableInPolyTime_decodeBinaryNatList)).comp
        hstepList).comp computableInPolyTime_encodeBinaryNatList_raw
    have hinv : ∀ F j, iterUnary stepRaw initRaw F j =
        encodeBinaryNatList (ratLtRelaxStep^[j] (F, ratLtInitRank F)).2 := by
      intro F j
      induction j with
      | zero => simp [iterUnary_zero, initRaw]
      | succ j ih =>
        rw [iterUnary_succ, Function.iterate_succ_apply', ih]
        dsimp only [stepRaw]
        rw [decodeBinaryNatList_encodeBinaryNatList,
          show (F, (ratLtRelaxStep^[j] (F, ratLtInitRank F)).2) =
            ratLtRelaxStep^[j] (F, ratLtInitRank F) from
            Prod.ext (ratLtRelaxStep_iter_inv F j).1.symm rfl]
    have hiter := (pmul hvars_len hvars_len).iterate_unary hinit hstep
      (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X) fun F j _ => by
        rw [hinv F j]
        obtain ⟨_, hlen_j, hle_j⟩ := ratLtRelaxStep_iter_inv F j
        have hlen_le : F.vars.length ≤ (encF F).length := length_cspVars_le_length_encCSP enc F
        have h1 := length_encodeBinaryNatList_le_of_forall_le _ (encF F).length
          fun x hx => (hle_j x hx).trans hlen_le
        have h2 : (encodeBinaryNat (encF F).length).length ≤ (encF F).length :=
          length_encodeBinaryNat_le_of_lt_two_pow _ _ Nat.lt_two_pow_self
        rw [hlen_j] at h1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        nlinarith
    exact computableInPolyTime_of_raw hiter fun F => hinv F (F.vars.length * F.vars.length)
  have hvalid : ComputableInPolyTime encF encodeBool (cspValidArity atomArity) := by
    have hBody : ComputableInPolyTime (encodeProdList encF unaryUnit) encodeBool
        (fun p : CSP (AtomSym RatLtLang) ℕ × ℕ =>
          decide ((p.1.getD p.2 c₀).scope.length = atomArity (p.1.getD p.2 c₀).rel)) := by
      have hscLen := (hF_getD.comp hC_scope).comp computableInPolyTime_length_binNatList
      have harity : ComputableInPolyTime (encodeProdList encF unaryUnit) unaryUnit
          (fun p : CSP (AtomSym RatLtLang) ℕ × ℕ => atomArity (p.1.getD p.2 c₀).rel) :=
        (ComputableInPolyTime.ite (hrelEq .falsum hF_getD) (pconst 0) (pconst 2)).of_eq fun p => by
          cases hr : (p.1.getD p.2 c₀).rel with
          | falsum => simp
          | eq => simp
          | rel _ r => cases r; simp [atomArity]
      exact peq hscLen harity
    exact (hF_len.forall_lt hBody).of_eq fun F => by
      apply Bool.eq_iff_iff.mpr
      simp only [cspValidArity, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · intro h c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have hi' := h i hi; rwa [List.getD_eq_getElem _ _ hi] at hi'
      · intro h i hi; rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  have hcheck : ComputableInPolyTime encF encodeBool
      (fun F : CSP (AtomSym RatLtLang) ℕ =>
        F.all (ratLtCheckConstraint F.vars (ratLtFinalState F).2)) := by
    have hBody : ComputableInPolyTime (encodeProdList encF unaryUnit) encodeBool
        (fun p : CSP (AtomSym RatLtLang) ℕ × ℕ =>
          ratLtCheckConstraint p.1.vars (ratLtFinalState p.1).2 (p.1.getD p.2 c₀)) := by
      have hsc := hF_getD.comp hC_scope
      have hu := (hsc.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList
      have hw := (hsc.prodMk (pconst 1)).comp computableInPolyTime_getD_binNatList
      have hvs_p := (computableInPolyTime_fst encF unaryUnit).comp hvars
      have hrk_p := (computableInPolyTime_fst encF unaryUnit).comp hfinalRk
      have hru := hrankAt hvs_p hrk_p hu
      have hrw := hrankAt hvs_p hrk_p hw
      exact (ComputableInPolyTime.ite (hrelEq .eq hF_getD)
        ((hru.prodMk hrw).comp computableInPolyTime_eq_bin)
        (ComputableInPolyTime.ite (hrelEq (.rel 2 .lt) hF_getD)
          ((hru.prodMk hrw).comp computableInPolyTime_lt_bin) (pconst false))).of_eq fun p => by
        dsimp only [ratLtCheckConstraint]
        cases hr : (p.1.getD p.2 c₀).rel with
        | falsum => simp
        | eq => apply Bool.eq_iff_iff.mpr; simp
        | rel _ r => cases r; simp
    exact (hF_len.forall_lt hBody).of_eq fun F => by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      constructor
      · intro h c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have hi' := h i hi; rwa [List.getD_eq_getElem _ _ hi] at hi'
      · intro h i hi; rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  exact hvalid.and hcheck

private theorem ratLtDec_eq_true_iff (F : CSP (AtomSym RatLtLang) ℕ) :
    F ∈ StructureCSP RatLtLang ℚ ↔ ratLtDec F = true := by
  rw [mem_structureCSP_iff]
  simp only [ratLtDec, Bool.and_eq_true, cspValidArity_eq_true_iff, List.all_eq_true]
  refine and_congr_right fun hWF => ⟨?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    let S : Finset ℚ := F.vars.toFinset.image σ
    let ord (v : ℕ) : ℕ := (S.filter fun q => q < σ v).card
    have hord_lt : ∀ v ∈ F.vars, ord v < F.vars.length := by
      intro v hv
      have hmem : σ v ∈ S := Finset.mem_image_of_mem σ (List.mem_toFinset.mpr hv)
      have hss : S.filter (fun q => q < σ v) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hmem' : σ v ∈ S.filter (fun q => q < σ v) := by rw [heq]; exact hmem
        exact lt_irrefl _ (Finset.mem_filter.mp hmem').2
      have h1 : ord v < S.card := Finset.card_lt_card hss
      have h2 : S.card ≤ F.vars.toFinset.card := Finset.card_image_le
      have h3 : F.vars.toFinset.card ≤ F.vars.length := List.toFinset_card_le F.vars
      omega
    have hinv : ∀ t : ℕ,
        (∀ i (hi : i < F.vars.length),
          (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2[i]'((ratLtRelaxStep_iter_inv F t).2.1.symm ▸
            hi) ≤ ord F.vars[i]) ∧
        (∀ i j (hi : i < F.vars.length) (hj : j < F.vars.length), F.vars[i] = F.vars[j] →
          (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2[i]'((ratLtRelaxStep_iter_inv F t).2.1.symm ▸
            hi) =
          (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2[j]'((ratLtRelaxStep_iter_inv F t).2.1.symm ▸
            hj)) := by
      intro t
      induction t with
      | zero =>
        refine ⟨fun i hi => by simp [ratLtInitRank], fun i j hi hj _ => by simp [ratLtInitRank]⟩
      | succ t ih =>
        obtain ⟨hF1, hlen_t, _⟩ := ratLtRelaxStep_iter_inv F t
        rcases ih with ⟨hle_ord, hdup⟩
        refine ⟨?_, ?_⟩
        · intro i hi
          simp only [Function.iterate_succ_apply', ratLtRelaxStep, hF1, List.getElem_map,
            ratLtRelaxVar]
          refine (Nat.min_le_right _ _).trans ?_
          have hrk_le : ∀ w ∈ F.vars,
              ratLtRankAt F.vars (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 w ≤ ord w := by
            intro w hw
            have hidx_lt : F.vars.idxOf w < F.vars.length := List.idxOf_lt_length_iff.mpr hw
            dsimp only [ratLtRankAt]
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (hlen_t.symm ▸ hidx_lt), Option.getD_some]
            have hget_eq : F.vars[F.vars.idxOf w] = w := List.getElem_idxOf hidx_lt
            simpa [hget_eq] using hle_ord (F.vars.idxOf w) hidx_lt
          have hfold_le : ∀ (l : List (Constraint (AtomSym RatLtLang) ℕ)) (acc : ℕ),
              (∀ c ∈ l, c ∈ F) → acc ≤ ord F.vars[i] →
              l.foldl (fun a c => max a (ratLtEdgeContrib F.vars
                (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 F.vars[i] c)) acc ≤ ord F.vars[i] := by
            intro l
            induction l with
            | nil => intro acc _ hacc; exact hacc
            | cons c l ih' =>
              intro acc hl hacc
              refine ih' _ (fun c' hc' => hl c' (List.mem_cons_of_mem c hc')) (max_le hacc ?_)
              have hcF := hl c List.mem_cons_self
              have hsat := hσ c hcF
              cases hr : c.rel with
              | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
              | eq =>
                obtain ⟨hlen2, heq⟩ := (constraintHolds_of_rel_eq hr).mp hsat
                have h0 : 0 < c.scope.length := by omega
                have h1 : 1 < c.scope.length := by omega
                have hu_mem : c.scope.getD 0 0 ∈ F.vars := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
                  exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h0⟩
                have hw_mem : c.scope.getD 1 0 ∈ F.vars := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
                  exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h1⟩
                have hσuw : σ (c.scope.getD 0 0) = σ (c.scope.getD 1 0) := by
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
                    List.getElem?_eq_getElem h1] using heq
                simp only [ratLtEdgeContrib, hr]
                refine max_le ?_ ?_
                · split_ifs with h
                  · have heq_v : c.scope.getD 1 0 = F.vars[i] := beq_iff_eq.mp h
                    have : ord (c.scope.getD 0 0) = ord F.vars[i] := by
                      dsimp only [ord]; rw [hσuw, heq_v]
                    exact (hrk_le _ hu_mem).trans_eq this
                  · exact Nat.zero_le _
                · split_ifs with h
                  · have heq_v : c.scope.getD 0 0 = F.vars[i] := beq_iff_eq.mp h
                    have : ord (c.scope.getD 1 0) = ord F.vars[i] := by
                      dsimp only [ord]; rw [← hσuw, heq_v]
                    exact (hrk_le _ hw_mem).trans_eq this
                  · exact Nat.zero_le _
              | rel _ r =>
                cases r
                obtain ⟨hlen2, hrel⟩ := (constraintHolds_of_rel_rel hr).mp hsat
                have h0 : 0 < c.scope.length := by omega
                have h1 : 1 < c.scope.length := by omega
                have hu_mem : c.scope.getD 0 0 ∈ F.vars := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
                  exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h0⟩
                change σ (c.scope[0]'h0) < σ (c.scope[1]'h1) at hrel
                have hσuw : σ (c.scope.getD 0 0) < σ (c.scope.getD 1 0) := by
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
                    List.getElem?_eq_getElem h1] using hrel
                simp only [ratLtEdgeContrib, hr]
                split_ifs with h
                · have heq_v : c.scope.getD 1 0 = F.vars[i] := beq_iff_eq.mp h
                  have hlt_val : σ (c.scope.getD 0 0) < σ F.vars[i] := by rwa [← heq_v]
                  have hss : S.filter (fun q => q < σ (c.scope.getD 0 0)) ⊂
                      S.filter (fun q => q < σ F.vars[i]) := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨fun q hq => ?_, fun heq => ?_⟩
                    · obtain ⟨hqS, hqlt⟩ := Finset.mem_filter.mp hq
                      exact Finset.mem_filter.mpr ⟨hqS, lt_trans hqlt hlt_val⟩
                    · have hu_in : σ (c.scope.getD 0 0) ∈ S.filter (fun q => q < σ F.vars[i]) :=
                        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem σ
                          (List.mem_toFinset.mpr hu_mem), hlt_val⟩
                      rw [← heq] at hu_in
                      exact lt_irrefl _ (Finset.mem_filter.mp hu_in).2
                  have hlt_ord : ord (c.scope.getD 0 0) < ord F.vars[i] := Finset.card_lt_card hss
                  have hle_u := hrk_le _ hu_mem
                  omega
                · exact Nat.zero_le _
          exact hfold_le F _ (fun _ h => h) (hrk_le _ (List.getElem_mem hi))
        · intro i j hi hj hij
          simp only [Function.iterate_succ_apply', ratLtRelaxStep, hF1, List.getElem_map, hij]
    have hmon : ∀ t : ℕ, ∀ i (hi : i < F.vars.length),
        (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2[i]'((ratLtRelaxStep_iter_inv F t).2.1.symm ▸
          hi) ≤
        (ratLtRelaxStep^[t + 1] (F, ratLtInitRank F)).2[i]'((ratLtRelaxStep_iter_inv F
          (t + 1)).2.1.symm ▸ hi) := by
      intro t i hi
      obtain ⟨hF1, hlen_t, hle_m⟩ := ratLtRelaxStep_iter_inv F t
      obtain ⟨_, hdup⟩ := hinv t
      simp only [Function.iterate_succ_apply', ratLtRelaxStep, hF1, List.getElem_map, ratLtRelaxVar]
      have huniq : (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2[i]'(hlen_t.symm ▸ hi) =
          ratLtRankAt F.vars (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 F.vars[i] := by
        have hidx_lt : F.vars.idxOf F.vars[i] < F.vars.length :=
          List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
        dsimp only [ratLtRankAt]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hlen_t.symm ▸ hidx_lt), Option.getD_some]
        exact hdup i (F.vars.idxOf F.vars[i]) hi hidx_lt (List.getElem_idxOf hidx_lt).symm
      rw [huniq]
      have hfold_ge : ∀ (l : List (Constraint (AtomSym RatLtLang) ℕ)) (acc : ℕ),
          acc ≤ l.foldl (fun a c => max a (ratLtEdgeContrib F.vars
            (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 F.vars[i] c)) acc := by
        intro l; induction l with
        | nil => intro acc; exact le_rfl
        | cons _ l ih => intro acc; exact (le_max_left _ _).trans (ih _)
      have hcur_le : ratLtRankAt F.vars (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 F.vars[i] ≤
          F.vars.length := by
        rw [← huniq]; exact hle_m _ (List.getElem_mem _)
      exact le_min hcur_le (hfold_ge F _)
    have hfix : (ratLtRelaxStep^[F.vars.length * F.vars.length + 1] (F, ratLtInitRank F)).2 =
        (ratLtRelaxStep^[F.vars.length * F.vars.length] (F, ratLtInitRank F)).2 := by
      by_contra hne
      have hstrict : ∀ t ≤ F.vars.length * F.vars.length,
          (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 ≠
            (ratLtRelaxStep^[t + 1] (F, ratLtInitRank F)).2 := by
        intro t ht heq
        have hall : ∀ k, (ratLtRelaxStep^[t + k] (F, ratLtInitRank F)).2 =
            (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
            have hst : ratLtRelaxStep^[t + (k + 1)] (F, ratLtInitRank F) =
                ratLtRelaxStep (ratLtRelaxStep^[t + k] (F, ratLtInitRank F)) := by
              rw [← Nat.add_assoc, Function.iterate_succ_apply']
            have heq_st : ratLtRelaxStep^[t + 1] (F, ratLtInitRank F) =
                ratLtRelaxStep^[t] (F, ratLtInitRank F) :=
              Prod.ext ((ratLtRelaxStep_iter_inv F (t + 1)).1.trans
                (ratLtRelaxStep_iter_inv F t).1.symm) heq.symm
            have hstep_fix : ratLtRelaxStep (ratLtRelaxStep^[t] (F, ratLtInitRank F)) =
                ratLtRelaxStep^[t] (F, ratLtInitRank F) := by
              rwa [Function.iterate_succ_apply'] at heq_st
            have hcur : ratLtRelaxStep^[t + k] (F, ratLtInitRank F) =
                ratLtRelaxStep^[t] (F, ratLtInitRank F) :=
              Prod.ext ((ratLtRelaxStep_iter_inv F (t + k)).1.trans
                (ratLtRelaxStep_iter_inv F t).1.symm) ihk
            rw [hst, hcur, hstep_fix]
        have h1 := hall (F.vars.length * F.vars.length - t)
        have h2 := hall (F.vars.length * F.vars.length + 1 - t)
        rw [Nat.add_sub_cancel' ht] at h1
        rw [Nat.add_sub_cancel' (by omega)] at h2
        exact hne (h2.trans h1.symm)
      have hsum_ge : ∀ t ≤ F.vars.length * F.vars.length + 1,
          t ≤ (ratLtRelaxStep^[t] (F, ratLtInitRank F)).2.sum := by
        intro t ht
        induction t with
        | zero => simp [ratLtInitRank]
        | succ t iht =>
          have h1 := iht (by omega)
          have hlt := list_sum_lt_of_pointwise_le_and_lt
            ((ratLtRelaxStep_iter_inv F t).2.1.trans (ratLtRelaxStep_iter_inv F (t + 1)).2.1.symm)
            (fun i hi => hmon t i ((ratLtRelaxStep_iter_inv F t).2.1 ▸ hi))
            (hstrict t (by omega))
          omega
      have hbig := hsum_ge (F.vars.length * F.vars.length + 1) le_rfl
      have hbound : (ratLtRelaxStep^[F.vars.length * F.vars.length + 1] (F, ratLtInitRank F)).2.sum
          ≤ F.vars.length * F.vars.length := by
        have hlen := (ratLtRelaxStep_iter_inv F (F.vars.length * F.vars.length + 1)).2.1
        have hle := (ratLtRelaxStep_iter_inv F (F.vars.length * F.vars.length + 1)).2.2
        calc (ratLtRelaxStep^[F.vars.length * F.vars.length + 1] (F, ratLtInitRank F)).2.sum
            ≤ (ratLtRelaxStep^[F.vars.length * F.vars.length + 1] (F, ratLtInitRank F)).2.length *
                F.vars.length := list_sum_le_of_forall_le _ F.vars.length hle
          _ = F.vars.length * F.vars.length := by rw [hlen]
      omega
    intro c hcF
    have hsat := hσ c hcF
    let rk := (ratLtFinalState F).2
    change ratLtCheckConstraint F.vars rk c = true
    have hF_fin := (ratLtRelaxStep_iter_inv F (F.vars.length * F.vars.length)).1
    have hlen_fin := (ratLtRelaxStep_iter_inv F (F.vars.length * F.vars.length)).2.1
    have hord_fin := (hinv (F.vars.length * F.vars.length)).1
    have hfix_var : ∀ v ∈ F.vars, ratLtRelaxVar F rk v = ratLtRankAt F.vars rk v := by
      intro v hv
      have hidx_lt : F.vars.idxOf v < F.vars.length := List.idxOf_lt_length_iff.mpr hv
      have hget : (ratLtRelaxStep^[F.vars.length * F.vars.length + 1]
          (F, ratLtInitRank F)).2[F.vars.idxOf v]? = rk[F.vars.idxOf v]? :=
        congrArg (·[F.vars.idxOf v]?) hfix
      rw [Function.iterate_succ_apply'] at hget
      simp only [ratLtRelaxStep, hF_fin, List.getElem?_map,
        List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf hidx_lt, Option.map_some] at hget
      dsimp only [ratLtRankAt]
      rw [List.getD_eq_getElem?_getD, ← hget]
      rfl
    have hcontrib_le : ∀ v ∈ F.vars, ∀ c' ∈ F,
        min F.vars.length (ratLtEdgeContrib F.vars rk v c') ≤ ratLtRankAt F.vars rk v := by
      intro v hv c' hc'
      rw [← hfix_var v hv]
      dsimp only [ratLtRelaxVar]
      have hfold_mem : ∀ (l : List (Constraint (AtomSym RatLtLang) ℕ)) (acc : ℕ),
          c' ∈ l → ratLtEdgeContrib F.vars rk v c' ≤
            l.foldl (fun a d => max a (ratLtEdgeContrib F.vars rk v d)) acc := by
        intro l
        induction l with
        | nil => intro _ h; exact nomatch h
        | cons d l ih =>
          intro acc hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · have hge : ∀ (l' : List (Constraint (AtomSym RatLtLang) ℕ)) (a : ℕ),
                a ≤ l'.foldl (fun b e => max b (ratLtEdgeContrib F.vars rk v e)) a := by
              intro l'; induction l' with
              | nil => intro a; exact le_rfl
              | cons _ l' ihl => intro a; exact (le_max_left _ _).trans (ihl _)
            exact (le_max_right _ _).trans (hge l _)
          · exact ih _ hmem'
      exact min_le_min_left _ (hfold_mem F _ hc')
    have hrk_lt_m : ∀ v ∈ F.vars, ratLtRankAt F.vars rk v < F.vars.length := by
      intro v hv
      have hidx_lt : F.vars.idxOf v < F.vars.length := List.idxOf_lt_length_iff.mpr hv
      dsimp only [ratLtRankAt]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hlen_fin.symm ▸ hidx_lt), Option.getD_some]
      have h1 := hord_fin (F.vars.idxOf v) hidx_lt
      rw [List.getElem_idxOf hidx_lt] at h1
      exact lt_of_le_of_lt h1 (hord_lt v hv)
    cases hr : c.rel with
    | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hsat)
    | eq =>
      obtain ⟨hlen2, _⟩ := (constraintHolds_of_rel_eq hr).mp hsat
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      have hu_mem : c.scope.getD 0 0 ∈ F.vars := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
        exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h0⟩
      have hw_mem : c.scope.getD 1 0 ∈ F.vars := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
        exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h1⟩
      have hle1 : ratLtRankAt F.vars rk (c.scope.getD 0 0) ≤
          ratLtRankAt F.vars rk (c.scope.getD 1 0) := by
        have hc1 := hcontrib_le (c.scope.getD 1 0) hw_mem c hcF
        simp only [ratLtEdgeContrib, hr, beq_self_eq_true, ↓reduceIte] at hc1
        have hlt1 := hrk_lt_m (c.scope.getD 0 0) hu_mem
        have : min F.vars.length (ratLtRankAt F.vars rk (c.scope.getD 0 0)) ≤
            ratLtRankAt F.vars rk (c.scope.getD 1 0) :=
          (min_le_min_left _ (le_max_left _ _)).trans hc1
        rw [min_eq_right hlt1.le] at this
        exact this
      have hle2 : ratLtRankAt F.vars rk (c.scope.getD 1 0) ≤
          ratLtRankAt F.vars rk (c.scope.getD 0 0) := by
        have hc2 := hcontrib_le (c.scope.getD 0 0) hu_mem c hcF
        simp only [ratLtEdgeContrib, hr, beq_self_eq_true, ↓reduceIte] at hc2
        have hlt2 := hrk_lt_m (c.scope.getD 1 0) hw_mem
        have : min F.vars.length (ratLtRankAt F.vars rk (c.scope.getD 1 0)) ≤
            ratLtRankAt F.vars rk (c.scope.getD 0 0) :=
          (min_le_min_left _ (le_max_right _ _)).trans hc2
        rw [min_eq_right hlt2.le] at this
        exact this
      simp only [ratLtCheckConstraint, hr, beq_iff_eq]
      exact le_antisymm hle1 hle2
    | rel _ r =>
      cases r
      obtain ⟨hlen2, _⟩ := (constraintHolds_of_rel_rel hr).mp hsat
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      have hu_mem : c.scope.getD 0 0 ∈ F.vars := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
        exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h0⟩
      have hw_mem : c.scope.getD 1 0 ∈ F.vars := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
        exact List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h1⟩
      have hc1 := hcontrib_le (c.scope.getD 1 0) hw_mem c hcF
      simp only [ratLtEdgeContrib, hr, beq_self_eq_true, ↓reduceIte] at hc1
      have hlt_u := hrk_lt_m (c.scope.getD 0 0) hu_mem
      rw [min_eq_right (Nat.succ_le_of_lt hlt_u)] at hc1
      simp only [ratLtCheckConstraint, hr, decide_eq_true_eq]
      omega
  · intro hall
    refine ⟨fun v => (ratLtRankAt F.vars (ratLtFinalState F).2 v : ℚ), fun c hcF => ?_⟩
    have hck := hall c hcF
    have hlen := hWF c hcF
    cases hr : c.rel with
    | falsum => simp [ratLtCheckConstraint, hr] at hck
    | eq =>
      have hlen2 : c.scope.length = 2 := by simpa [hr] using hlen
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      simp only [ratLtCheckConstraint, hr, beq_iff_eq] at hck
      rw [constraintHolds_of_rel_eq hr]
      refine ⟨hlen2, ?_⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
        List.getElem?_eq_getElem h1] using congrArg (Nat.cast (R := ℚ)) hck
    | rel _ r =>
      cases r
      have hlen2 : c.scope.length = 2 := by
        rw [hr] at hlen
        exact hlen.trans (atomArity_rel (L := RatLtLang) 2 RatLtRel.lt)
      have h0 : 0 < c.scope.length := by omega
      have h1 : 1 < c.scope.length := by omega
      simp only [ratLtCheckConstraint, hr, decide_eq_true_eq] at hck
      rw [constraintHolds_of_rel_rel hr]
      refine ⟨hlen2, ?_⟩
      change (ratLtRankAt F.vars (ratLtFinalState F).2 (c.scope[0]'h0) : ℚ) <
        (ratLtRankAt F.vars (ratLtFinalState F).2 (c.scope[1]'h1) : ℚ)
      rw [Nat.cast_lt]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
        List.getElem?_eq_getElem h1] using hck

/-- **Unconditional tractability of `CSP(ℚ; <)`.** The constraint satisfaction problem of
$(\mathbb{Q}; <)$ lies in `Computability.InP`, proved by a capped Bellman–Ford rank fixed-point
iteration on standard Lean axioms. -/
theorem structureCSP_ratLt_mem_P (enc : AtomSym RatLtLang ↪ List Bool) :
    InP (encCSP enc encNat) (StructureCSP RatLtLang ℚ) :=
  inP_iff.mpr ⟨ratLtDec, ratLtDec_eq_true_iff, computableInPolyTime_ratLtDec enc⟩

end PaperLib.CSP
