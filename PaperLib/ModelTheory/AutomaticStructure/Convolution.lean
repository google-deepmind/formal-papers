module

public import PaperLib.Computability.Automata.Recognisable

/-!
# Synchronous Word Convolution and Effective Finite-Automaton Closure

This module develops synchronous padding convolution of word tuples together with effective
`FinDFA` constructions for synchronous automatic relations:

1. **Synchronous word convolution** (`List.tupleMaxLength`, `List.convolveTuple`,
   `List.deconvolveCoord`, `List.IsWellPaddedTupleWord`): right-padding an `n`-tuple of words
   `w : Fin n → List α` with `none` up to `List.tupleMaxLength w` over the product alphabet
   `Fin n → Option α`, coordinatewise recovery via `List.deconvolveCoord`, injectivity of
   `List.convolveTuple`, and the exact range characterization `List.mem_range_convolveTuple_iff`.
2. **Convolved languages** (`Language.convolveSet`): mapping `n`-ary word relations
   `S : Set (Fin n → List α)` to formal languages over `Fin n → Option α`, preserving empty sets,
   unions, intersections, and set differences by injectivity of `List.convolveTuple`.
3. **Effective `FinDFA` constructions** (`FinDFA.emptyLang`, `FinDFA.univLang`, `FinDFA.ofRegular`,
   `FinDFA.ofNFA`, `FinDFA.validDomainConv`, `FinDFA.diagEqConv`, `FinDFA.pullbackConv`,
   `FinDFA.projLastConv`): one-state empty and universal automata, conversion of regular languages
   to `FinDFA`, powerset determinization with inductive reachability (`FinDFA.NFAReaches`),
   cartesian-power domain convolution, binary word equality on a regular domain, coordinate
   pullback along `f : Fin m → Fin n`, and existential projection of the last coordinate over a
   finite alphabet.

## Main declarations

* `List.tupleMaxLength`, `List.convolveTuple`, `List.deconvolveCoord`,
  `List.deconvolveCoord_convolveTuple`, `List.convolveTuple_injective`: synchronous tuple
  convolution, coordinate extraction, and injectivity.
* `List.IsWellPaddedTupleWord`, `List.isWellPaddedTupleWord_convolveTuple`,
  `List.convolveTuple_deconvolveCoord_of_isWellPaddedTupleWord`,
  `List.mem_range_convolveTuple_iff`: exact characterization of well-padded tuple words in the
  range of `List.convolveTuple`.
* `Language.convolveSet`, `Language.mem_convolveSet_iff`,
  `Language.convolveTuple_mem_convolveSet_iff`: synchronous convolution languages of `n`-ary word
  relations and their Boolean-operation preservation lemmas.
* `FinDFA.emptyLang`, `FinDFA.univLang`, `FinDFA.ofRegular`, `FinDFA.NFAReaches`, `FinDFA.ofNFA`,
  `FinDFA.mem_accepts_ofNFA_iff`: foundational `FinDFA` constructors and powerset determinization.
* `FinDFA.validDomainConv`, `FinDFA.accepts_validDomainConv`, `FinDFA.diagEqConv`,
  `FinDFA.accepts_diagEqConv`, `FinDFA.pullbackConv`, `FinDFA.accepts_pullbackConv`,
  `FinDFA.projLastConv`, `FinDFA.accepts_projLastConv`: effective `FinDFA` closure operations for
  domain powers, diagonal equality, coordinate reindexing, and existential projection.

## References

* Alexander Rybalov, *On the Diophantine problem related to power circuits*, arXiv:2601.00835
  (2026) (source licensed under CC BY 4.0).
-/

public section

section TupleConvolution

namespace List

variable {α : Type*} {n : ℕ}

/-- Maximum length `max_{i < n} (w i).length` of an `n`-tuple of words `w : Fin n → List α`
(equal to `0` when `n = 0`). -/
@[expose]
def tupleMaxLength (w : Fin n → List α) : ℕ :=
  Finset.univ.sup fun i ↦ (w i).length

/-- Definitional unfolding of `List.tupleMaxLength`. -/
theorem tupleMaxLength_def (w : Fin n → List α) :
    tupleMaxLength w = Finset.univ.sup fun i ↦ (w i).length := rfl

/-- Each coordinate word `w i` has length at most `List.tupleMaxLength w`. -/
theorem le_tupleMaxLength (w : Fin n → List α) (i : Fin n) :
    (w i).length ≤ tupleMaxLength w :=
  Finset.le_sup (f := fun j ↦ (w j).length) (Finset.mem_univ i)

@[simp, grind =]
theorem tupleMaxLength_le_iff {w : Fin n → List α} {m : ℕ} :
    tupleMaxLength w ≤ m ↔ ∀ i, (w i).length ≤ m := by simp [tupleMaxLength]

@[simp, grind =]
theorem lt_tupleMaxLength_iff {w : Fin n → List α} {m : ℕ} :
    m < tupleMaxLength w ↔ ∃ i, m < (w i).length := by simp [tupleMaxLength]

@[simp, grind =]
theorem tupleMaxLength_zero (w : Fin 0 → List α) : tupleMaxLength w = 0 := by
  simp [tupleMaxLength]

@[simp, grind =]
theorem tupleMaxLength_eq_zero_iff {w : Fin n → List α} :
    tupleMaxLength w = 0 ↔ ∀ i, w i = [] := by
  simpa [Nat.le_zero] using (tupleMaxLength_le_iff (w := w) (m := 0))

/-- When `0 < List.tupleMaxLength w`, some coordinate achieves `List.tupleMaxLength w`. -/
theorem exists_length_eq_tupleMaxLength_of_pos {w : Fin n → List α} (h : 0 < tupleMaxLength w) :
    ∃ i, (w i).length = tupleMaxLength w := by
  obtain ⟨i, hi⟩ := lt_tupleMaxLength_iff.mp (Nat.sub_lt h Nat.one_pos)
  exact ⟨i, le_antisymm (le_tupleMaxLength w i) (by omega)⟩

@[simp, grind =]
theorem tupleMaxLength_snoc (w : Fin n → List α) (u : List α) :
    tupleMaxLength (Fin.snoc w u) = max (tupleMaxLength w) u.length := by
  refine le_antisymm (tupleMaxLength_le_iff.mpr fun j ↦ Fin.lastCases (by simp)
    (fun i ↦ by simpa using le_trans (le_tupleMaxLength w i) (le_max_left _ _)) j) ?_
  exact max_le (tupleMaxLength_le_iff.mpr fun i ↦ by
      simpa [Fin.snoc_castSucc] using le_tupleMaxLength (Fin.snoc w u) i.castSucc)
    (by simpa [Fin.snoc_last] using le_tupleMaxLength (Fin.snoc w u) (Fin.last n))

/-- Synchronous convolution of an `n`-tuple of words `w : Fin n → List α`, padding shorter
coordinates on the right with `none` up to `List.tupleMaxLength w`. -/
@[expose]
def convolveTuple (w : Fin n → List α) : List (Fin n → Option α) :=
  (List.range (tupleMaxLength w)).map fun k i ↦ (w i)[k]?

/-- Definitional unfolding of `List.convolveTuple`. -/
theorem convolveTuple_def (w : Fin n → List α) :
    convolveTuple w = (List.range (tupleMaxLength w)).map fun k i ↦ (w i)[k]? := rfl

@[simp, grind =]
theorem length_convolveTuple (w : Fin n → List α) :
    (convolveTuple w).length = tupleMaxLength w := by simp [convolveTuple]

@[simp, grind =]
theorem getElem_convolveTuple (w : Fin n → List α) (k : ℕ) (hk : k < (convolveTuple w).length) :
    (convolveTuple w)[k] = fun i ↦ (w i)[k]? := by simp [convolveTuple]

@[simp, grind =]
theorem convolveTuple_zero (w : Fin 0 → List α) : convolveTuple w = [] := by simp [convolveTuple]

@[simp, grind =]
theorem convolveTuple_eq_nil_iff {w : Fin n → List α} :
    convolveTuple w = [] ↔ ∀ i, w i = [] := by
  rw [← length_eq_zero_iff, length_convolveTuple, tupleMaxLength_eq_zero_iff]

/-- Extracts the `i`-th coordinate word from a padded-tuple word `u : List (Fin n → Option α)` by
dropping all `none` padding entries. -/
@[expose]
def deconvolveCoord (i : Fin n) (u : List (Fin n → Option α)) : List α :=
  u.filterMap (· i)

/-- Definitional unfolding of `List.deconvolveCoord`. -/
theorem deconvolveCoord_def (i : Fin n) (u : List (Fin n → Option α)) :
    deconvolveCoord i u = u.filterMap (· i) := rfl

@[simp, grind =]
theorem deconvolveCoord_nil (i : Fin n) :
    deconvolveCoord i ([] : List (Fin n → Option α)) = [] := rfl

@[simp, grind =]
theorem deconvolveCoord_cons (i : Fin n) (c : Fin n → Option α) (u : List (Fin n → Option α)) :
    deconvolveCoord i (c :: u) =
      match c i with
      | none => deconvolveCoord i u
      | some a => a :: deconvolveCoord i u := rfl

@[simp, grind =]
theorem deconvolveCoord_append (i : Fin n) (u v : List (Fin n → Option α)) :
    deconvolveCoord i (u ++ v) = deconvolveCoord i u ++ deconvolveCoord i v :=
  List.filterMap_append

private lemma filterMap_getElem?_range (l : List α) (m : ℕ) :
    (List.range m).filterMap (fun k ↦ l[k]?) = l.take m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.take_add_one]
    cases h : l[m]? <;> simp [h]

/-- Deconvolving the `i`-th coordinate of `List.convolveTuple w` recovers `w i`. -/
@[simp, grind =]
theorem deconvolveCoord_convolveTuple (i : Fin n) (w : Fin n → List α) :
    deconvolveCoord i (convolveTuple w) = w i := by
  rw [deconvolveCoord_def, convolveTuple_def, List.filterMap_map]
  change (List.range (tupleMaxLength w)).filterMap (fun k ↦ (w i)[k]?) = w i
  rw [filterMap_getElem?_range, List.take_of_length_le (le_tupleMaxLength w i)]

/-- Synchronous tuple convolution `List.convolveTuple` is injective. -/
theorem convolveTuple_injective : Function.Injective (convolveTuple (α := α) (n := n)) :=
  fun w₁ w₂ h ↦ funext fun i ↦ by
    rw [← deconvolveCoord_convolveTuple i w₁, ← deconvolveCoord_convolveTuple i w₂, h]

@[simp, grind =]
theorem convolveTuple_inj {w₁ w₂ : Fin n → List α} :
    convolveTuple w₁ = convolveTuple w₂ ↔ w₁ = w₂ :=
  convolveTuple_injective.eq_iff

/-- A word `u : List (Fin n → Option α)` over the padded tuple alphabet is well-padded if no
column is the all-`none` tuple `fun _ ↦ none` and in every coordinate `i`, once `none` appears, all
subsequent entries in coordinate `i` are also `none`. -/
@[expose]
def IsWellPaddedTupleWord (u : List (Fin n → Option α)) : Prop :=
  (∀ c ∈ u, c ≠ fun _ ↦ none) ∧
    ∀ (i : Fin n) (j k : ℕ) (hj : j < u.length) (hk : k < u.length),
      j ≤ k → u[j] i = none → u[k] i = none

/-- Definitional unfolding of `List.IsWellPaddedTupleWord`. -/
theorem isWellPaddedTupleWord_def (u : List (Fin n → Option α)) :
    IsWellPaddedTupleWord u =
      ((∀ c ∈ u, c ≠ fun _ ↦ none) ∧
        ∀ (i : Fin n) (j k : ℕ) (hj : j < u.length) (hk : k < u.length),
          j ≤ k → u[j] i = none → u[k] i = none) := rfl

@[simp]
theorem isWellPaddedTupleWord_nil : IsWellPaddedTupleWord ([] : List (Fin n → Option α)) :=
  ⟨by simp, by simp⟩

/-- Every convolved word `List.convolveTuple w` is well-padded. -/
theorem isWellPaddedTupleWord_convolveTuple (w : Fin n → List α) :
    IsWellPaddedTupleWord (convolveTuple w) := by
  refine ⟨fun c hc hnone ↦ ?_, fun i j k hj hk hjk hnone ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi⟩ := lt_tupleMaxLength_iff.mp (List.mem_range.mp hk)
    have hci : (fun j ↦ (w j)[k]?) i = none := congrFun hnone i
    simp [List.getElem?_eq_getElem hi] at hci
  · rw [getElem_convolveTuple] at hnone ⊢
    rw [List.getElem?_eq_none_iff] at hnone ⊢
    omega

/-- Any well-padded tuple word is recovered by convolving its deconvolved coordinates. -/
theorem convolveTuple_deconvolveCoord_of_isWellPaddedTupleWord
    {u : List (Fin n → Option α)} (hu : IsWellPaddedTupleWord u) :
    convolveTuple (fun i ↦ deconvolveCoord i u) = u := by
  induction u with
  | nil => simp
  | cons c u ih =>
    have hrec := ih ⟨fun d hd ↦ hu.1 d (List.mem_cons_of_mem c hd), fun i j k hj hk hjk hnone ↦
      hu.2 i (j + 1) (k + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hk)
        (Nat.succ_le_succ hjk) hnone⟩
    have hlen' : tupleMaxLength (fun i ↦ deconvolveCoord i u) = u.length := by
      rw [← length_convolveTuple, hrec]
    have hnone_tail : ∀ i : Fin n, c i = none → deconvolveCoord i u = [] := fun i hci ↦
      List.filterMap_eq_nil_iff.mpr fun d hd ↦ by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
        exact hu.2 i 0 (k + 1) (Nat.succ_pos _) (Nat.succ_lt_succ hk) (Nat.zero_le _) hci
    have hget0 : ∀ i : Fin n, (deconvolveCoord i (c :: u))[0]? = c i := fun i ↦ by
      cases hci : c i <;> simp [deconvolveCoord_cons, hci, hnone_tail i]
    have hgetSucc : ∀ (i : Fin n) (k : ℕ),
        (deconvolveCoord i (c :: u))[k + 1]? = (deconvolveCoord i u)[k]? := fun i k ↦ by
      cases hci : c i <;> simp [deconvolveCoord_cons, hci, hnone_tail i]
    have hmax : tupleMaxLength (fun i ↦ deconvolveCoord i (c :: u)) = u.length + 1 := by
      apply le_antisymm
      · refine tupleMaxLength_le_iff.mpr fun i ↦ ?_
        cases hci : c i
        · simp only [deconvolveCoord_cons, hci]
          exact le_trans (hlen' ▸ le_tupleMaxLength (fun j ↦ deconvolveCoord j u) i) (Nat.le_succ _)
        · simp only [deconvolveCoord_cons, hci, List.length_cons]
          exact Nat.succ_le_succ (hlen' ▸ le_tupleMaxLength (fun j ↦ deconvolveCoord j u) i)
      · cases u with
        | nil =>
          have hex : ∃ i : Fin n, c i ≠ none := by
            by_contra hall; push Not at hall; exact hu.1 c List.mem_cons_self (funext hall)
          obtain ⟨i, hi⟩ := hex
          obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi
          have h1 : 1 ≤ (deconvolveCoord i [c]).length := by simp [deconvolveCoord_cons, ha]
          exact le_trans h1 (le_tupleMaxLength (fun j ↦ deconvolveCoord j [c]) i)
        | cons d u' =>
          obtain ⟨i, hi⟩ := exists_length_eq_tupleMaxLength_of_pos (n := n)
            (w := fun j ↦ deconvolveCoord j (d :: u')) (by rw [hlen']; simp)
          have hci_ne : c i ≠ none := fun hci ↦ by rw [hnone_tail i hci, hlen'] at hi; simp at hi
          obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hci_ne
          have hlen_i : (d :: u').length + 1 = (deconvolveCoord i (c :: d :: u')).length := by
            rw [← hlen', ← hi]; simp [deconvolveCoord_cons, ha]
          exact hlen_i ▸ le_tupleMaxLength (fun j ↦ deconvolveCoord j (c :: d :: u')) i
    refine List.ext_getElem (by rw [length_convolveTuple, hmax]; rfl) fun k hk1 hk2 ↦ ?_
    rw [getElem_convolveTuple]
    cases k with
    | zero => exact funext hget0
    | succ k =>
      funext i
      rw [hgetSucc i k]
      have hk' : k < (convolveTuple fun j ↦ deconvolveCoord j u).length :=
        hrec.symm ▸ Nat.lt_of_succ_lt_succ hk2
      rw [← congrFun (getElem_convolveTuple (fun j ↦ deconvolveCoord j u) k hk') i,
        List.getElem_of_eq hrec hk']
      rfl

/-- A padded-tuple word `u` lies in `Set.range List.convolveTuple` iff `u` is well-padded. -/
@[grind =]
theorem mem_range_convolveTuple_iff {u : List (Fin n → Option α)} :
    u ∈ Set.range (convolveTuple (α := α) (n := n)) ↔ IsWellPaddedTupleWord u :=
  ⟨by rintro ⟨w, rfl⟩; exact isWellPaddedTupleWord_convolveTuple w,
   fun hu ↦
     ⟨fun i ↦ deconvolveCoord i u, convolveTuple_deconvolveCoord_of_isWellPaddedTupleWord hu⟩⟩

end List

end TupleConvolution

section ConvolvedLanguage

namespace Language

variable {α : Type*} {n : ℕ}

/-- The formal language `List.convolveTuple '' S : Language (Fin n → Option α)` of synchronous
convolutions of tuples in `S : Set (Fin n → List α)`. -/
@[expose]
def convolveSet (S : Set (Fin n → List α)) : Language (Fin n → Option α) :=
  List.convolveTuple '' S

/-- Definitional unfolding of `Language.convolveSet`. -/
theorem convolveSet_def (S : Set (Fin n → List α)) :
    convolveSet S = List.convolveTuple '' S := rfl

@[simp, grind =]
theorem mem_convolveSet_iff {S : Set (Fin n → List α)} {u : List (Fin n → Option α)} :
    u ∈ convolveSet S ↔ ∃ w ∈ S, List.convolveTuple w = u := Iff.rfl

/-- By injectivity of `List.convolveTuple`, `List.convolveTuple w` belongs to `Language.convolveSet`
of `S` iff `w ∈ S`. -/
@[simp high, grind =]
theorem convolveTuple_mem_convolveSet_iff {S : Set (Fin n → List α)} {w : Fin n → List α} :
    List.convolveTuple w ∈ convolveSet S ↔ w ∈ S :=
  List.convolveTuple_injective.mem_set_image

@[simp, grind =]
theorem convolveSet_empty : convolveSet (∅ : Set (Fin n → List α)) = 0 :=
  Set.image_empty List.convolveTuple

@[simp, grind =]
theorem convolveSet_union (S₁ S₂ : Set (Fin n → List α)) :
    convolveSet (S₁ ∪ S₂) = convolveSet S₁ + convolveSet S₂ :=
  Set.image_union List.convolveTuple S₁ S₂

@[simp, grind =]
theorem convolveSet_inter (S₁ S₂ : Set (Fin n → List α)) :
    convolveSet (S₁ ∩ S₂) = convolveSet S₁ ⊓ convolveSet S₂ :=
  Set.image_inter List.convolveTuple_injective

@[simp, grind =]
theorem convolveSet_sdiff (S₁ S₂ : Set (Fin n → List α)) :
    convolveSet (S₁ \ S₂) = convolveSet S₁ - convolveSet S₂ :=
  Set.image_sdiff List.convolveTuple_injective S₁ S₂

end Language

end ConvolvedLanguage

section FinDFAClosure

namespace FinDFA

section BasicAutomata

/-- One-state `FinDFA` rejecting all input words (accepting the empty language `0`). -/
@[expose]
def emptyLang (α : Type*) : FinDFA α where
  stateCount := 1
  step q _ := q
  start := 0
  accept _ := false

/-- Definitional unfolding of `FinDFA.emptyLang`. -/
theorem emptyLang_def (α : Type*) :
    emptyLang α = { stateCount := 1, step := fun q _ ↦ q, start := 0, accept := fun _ ↦ false } :=
  rfl

@[simp, grind =]
theorem evalFrom_emptyLang (α : Type*) (q : Fin (emptyLang α).stateCount) (w : List α) :
    (emptyLang α).evalFrom q w = q := by
  induction w generalizing q with
  | nil => rfl
  | cons _ _ ih => exact ih q

@[simp, grind =]
theorem eval_emptyLang (α : Type*) (w : List α) :
    (emptyLang α).eval w = (emptyLang α).start :=
  evalFrom_emptyLang α (emptyLang α).start w

@[simp, grind =]
theorem evalBool_emptyLang (α : Type*) (w : List α) :
    (emptyLang α).evalBool w = false := by
  rw [evalBool_def, eval_emptyLang]; rfl

/-- `FinDFA.emptyLang α` accepts the empty language `0`. -/
@[simp, grind =]
theorem accepts_emptyLang (α : Type*) : (emptyLang α).accepts = 0 := by
  ext w; exact ⟨fun h ↦ by simp at h, False.elim⟩

/-- One-state `FinDFA` accepting all input words (recognizing the universal language `⊤`). -/
@[expose]
def univLang (α : Type*) : FinDFA α where
  stateCount := 1
  step q _ := q
  start := 0
  accept _ := true

/-- Definitional unfolding of `FinDFA.univLang`. -/
theorem univLang_def (α : Type*) :
    univLang α = { stateCount := 1, step := fun q _ ↦ q, start := 0, accept := fun _ ↦ true } :=
  rfl

@[simp, grind =]
theorem evalFrom_univLang (α : Type*) (q : Fin (univLang α).stateCount) (w : List α) :
    (univLang α).evalFrom q w = q := by
  induction w generalizing q with
  | nil => rfl
  | cons _ _ ih => exact ih q

@[simp, grind =]
theorem eval_univLang (α : Type*) (w : List α) :
    (univLang α).eval w = (univLang α).start :=
  evalFrom_univLang α (univLang α).start w

@[simp, grind =]
theorem evalBool_univLang (α : Type*) (w : List α) :
    (univLang α).evalBool w = true := by
  rw [evalBool_def, eval_univLang]; rfl

/-- `FinDFA.univLang α` accepts the universal language `⊤`. -/
@[simp, grind =]
theorem accepts_univLang (α : Type*) : (univLang α).accepts = ⊤ := by
  ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ by simp⟩

/-- Reindexes a Mathlib `DFA α σ` over a finite state type `σ` into an explicit `FinDFA α` via
`Fintype.equivFin σ`. -/
noncomputable def ofDFA {α σ : Type*} [Fintype σ] (M : DFA α σ) : FinDFA α := by
  classical
  let e := Fintype.equivFin σ
  exact
    { stateCount := Fintype.card σ
      step := fun q a ↦ e (M.step (e.symm q) a)
      start := e M.start
      accept := fun q ↦ decide (e.symm q ∈ M.accept) }

private theorem evalFrom_ofDFA {α σ : Type*} [Fintype σ] (M : DFA α σ) (s : σ) (w : List α) :
    (ofDFA M).evalFrom (Fintype.equivFin σ s) w = Fintype.equivFin σ (M.evalFrom s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    change (ofDFA M).evalFrom ((ofDFA M).step (Fintype.equivFin σ s) a) w =
      Fintype.equivFin σ (M.evalFrom (M.step s a) w)
    have hstep : (ofDFA M).step (Fintype.equivFin σ s) a = Fintype.equivFin σ (M.step s a) := by
      simp [ofDFA]
    rw [hstep, ih]

@[simp, grind =]
theorem accepts_ofDFA {α σ : Type*} [Fintype σ] (M : DFA α σ) :
    (ofDFA M).accepts = M.accepts := by
  ext w
  change (ofDFA M).accept ((ofDFA M).evalFrom (Fintype.equivFin σ M.start) w) = true ↔
    M.eval w ∈ M.accept
  rw [evalFrom_ofDFA]
  simp [ofDFA, DFA.eval]

/-- Constructs a `FinDFA α` recognizing any regular language `L : Language α`. -/
noncomputable def ofRegular {α : Type*} {L : Language α} (hL : L.IsRegular) : FinDFA α :=
  let hex := Language.isRegular_iff.{_, 0}.mp hL
  @ofDFA α hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.choose

/-- `FinDFA.ofRegular hL` accepts `L`. -/
@[simp, grind =]
theorem accepts_ofRegular {α : Type*} {L : Language α} (hL : L.IsRegular) :
    (ofRegular hL).accepts = L := by
  let hex := Language.isRegular_iff.{_, 0}.mp hL
  let _ : Fintype hex.choose := hex.choose_spec.choose
  change (ofDFA hex.choose_spec.choose_spec.choose).accepts = L
  rw [accepts_ofDFA]
  exact hex.choose_spec.choose_spec.choose_spec

end BasicAutomata

section PowersetNFA

variable {α : Type*}

/-- Multi-step nondeterministic reachability `NFAReaches step q w q'` from state `q` to state `q'`
along input word `w : List α` under Boolean transition relation `step`. -/
inductive NFAReaches {qCount : ℕ} (step : Fin qCount → α → Fin qCount → Bool) :
    Fin qCount → List α → Fin qCount → Prop
  | nil (q : Fin qCount) : NFAReaches step q [] q
  | cons {q q₁ q₂ : Fin qCount} {a : α} {w : List α} :
      step q a q₁ = true → NFAReaches step q₁ w q₂ → NFAReaches step q (a :: w) q₂

@[simp, grind =]
theorem nfaReaches_nil_iff {qCount : ℕ} {step : Fin qCount → α → Fin qCount → Bool}
    {q q' : Fin qCount} :
    NFAReaches step q [] q' ↔ q = q' :=
  ⟨by rintro ⟨⟩; rfl, fun h ↦ h ▸ NFAReaches.nil q⟩

@[simp, grind =]
theorem nfaReaches_cons_iff {qCount : ℕ} {step : Fin qCount → α → Fin qCount → Bool}
    {q q' : Fin qCount} {a : α} {w : List α} :
    NFAReaches step q (a :: w) q' ↔ ∃ q₁, step q a q₁ = true ∧ NFAReaches step q₁ w q' :=
  ⟨fun h ↦ by cases h with | cons h₁ h₂ => exact ⟨_, h₁, h₂⟩,
   fun ⟨_, h₁, h₂⟩ ↦ NFAReaches.cons h₁ h₂⟩

/-- Concatenation splitting characterization for `FinDFA.NFAReaches`. -/
theorem nfaReaches_append_iff {qCount : ℕ} {step : Fin qCount → α → Fin qCount → Bool}
    {q q' : Fin qCount} {u v : List α} :
    NFAReaches step q (u ++ v) q' ↔ ∃ q₁, NFAReaches step q u q₁ ∧ NFAReaches step q₁ v q' := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, nfaReaches_cons_iff, ih]
    exact ⟨fun ⟨q₁, h₁, q₂, h₂, h₃⟩ ↦ ⟨q₂, ⟨q₁, h₁, h₂⟩, h₃⟩,
      fun ⟨q₂, ⟨q₁, h₁, h₂⟩, h₃⟩ ↦ ⟨q₁, h₁, q₂, h₂, h₃⟩⟩

private noncomputable def subsetEquivFin (qCount : ℕ) : (Fin qCount → Bool) ≃ Fin (2 ^ qCount) :=
  (Fintype.equivFin (Fin qCount → Bool)).trans (finCongr (by simp))

private def nfaSubsetStep {qCount : ℕ} (step : Fin qCount → α → Fin qCount → Bool)
    (S : Fin qCount → Bool) (a : α) : Fin qCount → Bool :=
  fun q' ↦ (List.finRange qCount).any fun q ↦ S q && step q a q'

private def nfaSubsetAccept {qCount : ℕ} (accept : Fin qCount → Bool)
    (S : Fin qCount → Bool) : Bool :=
  (List.finRange qCount).any fun q ↦ S q && accept q

/-- Powerset determinization converting an explicit `qCount`-state nondeterministic finite
automaton `(step, start, accept)` into a deterministic `FinDFA α` with `2 ^ qCount` states. -/
noncomputable def ofNFA (qCount : ℕ) (step : Fin qCount → α → Fin qCount → Bool)
    (start : Fin qCount → Bool) (accept : Fin qCount → Bool) : FinDFA α where
  stateCount := 2 ^ qCount
  step Q a := subsetEquivFin qCount (nfaSubsetStep step ((subsetEquivFin qCount).symm Q) a)
  start := subsetEquivFin qCount start
  accept Q := nfaSubsetAccept accept ((subsetEquivFin qCount).symm Q)

@[simp, grind =]
theorem stateCount_ofNFA (qCount : ℕ) (step : Fin qCount → α → Fin qCount → Bool)
    (start : Fin qCount → Bool) (accept : Fin qCount → Bool) :
    (ofNFA qCount step start accept).stateCount = 2 ^ qCount := by
  unfold ofNFA; rfl

private theorem evalFrom_ofNFA_apply {qCount : ℕ} (step : Fin qCount → α → Fin qCount → Bool)
    (start : Fin qCount → Bool) (accept : Fin qCount → Bool)
    (S : Fin qCount → Bool) (w : List α) (q' : Fin qCount) :
    (subsetEquivFin qCount).symm
        ((ofNFA qCount step start accept).evalFrom (subsetEquivFin qCount S) w) q' = true ↔
      ∃ q : Fin qCount, S q = true ∧ NFAReaches step q w q' := by
  induction w generalizing S with
  | nil =>
    change (subsetEquivFin qCount).symm (subsetEquivFin qCount S) q' = true ↔ _
    simp
  | cons a w ih =>
    change (subsetEquivFin qCount).symm
        ((ofNFA qCount step start accept).evalFrom
          ((ofNFA qCount step start accept).step (subsetEquivFin qCount S) a) w) q' = true ↔ _
    have hstep : (ofNFA qCount step start accept).step (subsetEquivFin qCount S) a =
        subsetEquivFin qCount (nfaSubsetStep step S a) := by simp [ofNFA]
    rw [hstep, ih]
    simp only [nfaSubsetStep, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      nfaReaches_cons_iff]
    exact ⟨fun ⟨q₁, ⟨q₀, hS, hst⟩, hr⟩ ↦ ⟨q₀, hS, q₁, hst, hr⟩,
      fun ⟨q₀, hS, q₁, hst, hr⟩ ↦ ⟨q₁, ⟨q₀, hS, hst⟩, hr⟩⟩

@[simp, grind =]
theorem evalBool_ofNFA_eq_true_iff (qCount : ℕ) (step : Fin qCount → α → Fin qCount → Bool)
    (start : Fin qCount → Bool) (accept : Fin qCount → Bool) (w : List α) :
    (ofNFA qCount step start accept).evalBool w = true ↔
      ∃ q₀ qf : Fin qCount,
        start q₀ = true ∧ NFAReaches step q₀ w qf ∧ accept qf = true := by
  rw [evalBool_def, eval_def]
  change nfaSubsetAccept accept
      ((subsetEquivFin qCount).symm
        ((ofNFA qCount step start accept).evalFrom (subsetEquivFin qCount start) w)) = true ↔ _
  simp only [nfaSubsetAccept, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    evalFrom_ofNFA_apply]
  exact ⟨fun ⟨qf, ⟨q₀, hs, hr⟩, ha⟩ ↦ ⟨q₀, qf, hs, hr, ha⟩,
    fun ⟨q₀, qf, hs, hr, ha⟩ ↦ ⟨qf, ⟨q₀, hs, hr⟩, ha⟩⟩

/-- Powerset determinization `FinDFA.ofNFA` accepts `w` iff `w` connects an initial state to an
accepting state along `FinDFA.NFAReaches`. -/
@[simp high, grind =]
theorem mem_accepts_ofNFA_iff (qCount : ℕ) (step : Fin qCount → α → Fin qCount → Bool)
    (start : Fin qCount → Bool) (accept : Fin qCount → Bool) (w : List α) :
    w ∈ (ofNFA qCount step start accept).accepts ↔
      ∃ q₀ qf : Fin qCount,
        start q₀ = true ∧ NFAReaches step q₀ w qf ∧ accept qf = true :=
  evalBool_ofNFA_eq_true_iff qCount step start accept w

end PowersetNFA

section ConvolutionAutomata

private def validDomainStep {α : Type*} (D : FinDFA α) {n : ℕ}
    (s : Option (Fin n → Fin D.stateCount × Bool)) (c : Fin n → Option α) :
    Option (Fin n → Fin D.stateCount × Bool) :=
  match s with
  | none => none
  | some f =>
    if (List.finRange n).all (fun i ↦ (c i).isNone) ||
        (List.finRange n).any (fun i ↦ (f i).2 && (c i).isSome) then
      none
    else
      some fun i ↦
        match c i with
        | none => ((f i).1, true)
        | some a => (D.step (f i).1 a, false)

private def validDomainDFA {α : Type*} (D : FinDFA α) (n : ℕ) :
    DFA (Fin n → Option α) (Option (Fin n → Fin D.stateCount × Bool)) where
  step := validDomainStep D
  start := some fun _ ↦ (D.start, false)
  accept := {s | match s with
    | none => False
    | some f => ∀ i : Fin n, D.accept (f i).1 = true}

/-- Automaton over `Fin n → Option α` recognizing the convolution of `D.accepts ^ n`, checking
both well-paddedness and coordinatewise membership in `D.accepts`. -/
noncomputable def validDomainConv {α : Type*} (D : FinDFA α) (n : ℕ) :
    FinDFA (Fin n → Option α) :=
  ofDFA (validDomainDFA D n)

private theorem isWellPaddedTupleWord_append_singleton_iff {α : Type*} {n : ℕ}
    (v : List (Fin n → Option α)) (c : Fin n → Option α) :
    List.IsWellPaddedTupleWord (v ++ [c]) ↔
      List.IsWellPaddedTupleWord v ∧ c ≠ (fun _ ↦ none) ∧
        ∀ (i : Fin n) (j : ℕ) (hj : j < v.length), v[j] i = none → c i = none := by
  constructor
  · intro h
    refine ⟨⟨fun d hd ↦ h.1 d (List.mem_append_left [c] hd), fun i j k hj hk hjk hnone ↦ ?_⟩,
      h.1 c (List.mem_append_right v (List.mem_singleton_self c)), fun i j hj hnone ↦ ?_⟩
    · have hj' : j < (v ++ [c]).length := by simp; omega
      have hk' : k < (v ++ [c]).length := by simp; omega
      have hnone' : (v ++ [c])[j] i = none := by simpa [List.getElem_append_left hj] using hnone
      simpa [List.getElem_append_left hk] using h.2 i j k hj' hk' hjk hnone'
    · have hj' : j < (v ++ [c]).length := by simp; omega
      have hnone' : (v ++ [c])[j] i = none := by simpa [List.getElem_append_left hj] using hnone
      simpa using h.2 i j v.length hj' (by simp) (Nat.le_of_lt hj) hnone'
  · rintro ⟨hv, hc_ne, hpad_c⟩
    refine ⟨fun d hd ↦ ?_, fun i j k hj hk hjk hnone ↦ ?_⟩
    · exact (List.mem_append.mp hd).elim (hv.1 d) fun hdc ↦ List.mem_singleton.mp hdc ▸ hc_ne
    · rw [List.length_append, List.length_singleton] at hj hk
      by_cases hkv : k < v.length
      · have hjv : j < v.length := Nat.lt_of_le_of_lt hjk hkv
        rw [List.getElem_append_left hjv] at hnone
        rw [List.getElem_append_left hkv]
        exact hv.2 i j k hjv hkv hjk hnone
      · obtain rfl : k = v.length := by omega
        by_cases hjv : j < v.length
        · rw [List.getElem_append_left hjv] at hnone; simpa using hpad_c i j hjv hnone
        · obtain rfl : j = v.length := by omega
          exact hnone

private theorem eval_validDomainDFA {α : Type*} (D : FinDFA α) (n : ℕ)
    (u : List (Fin n → Option α)) :
    (List.IsWellPaddedTupleWord u →
      (validDomainDFA D n).eval u =
        some fun i ↦
          (D.eval (List.deconvolveCoord i u),
            (List.finRange u.length).any fun j ↦ (u[j.val] i).isNone)) ∧
      (¬ List.IsWellPaddedTupleWord u → (validDomainDFA D n).eval u = none) := by
  induction u using List.reverseRecOn with
  | nil => simp [validDomainDFA, DFA.eval, DFA.evalFrom]
  | append_singleton v c ih =>
    have hev : (validDomainDFA D n).eval (v ++ [c]) =
        validDomainStep D ((validDomainDFA D n).eval v) c := by
      simp [validDomainDFA, DFA.eval, DFA.evalFrom]
    by_cases hv : List.IsWellPaddedTupleWord v
    · rw [hev, ih.1 hv]
      let bad : Bool :=
        (List.finRange n).all (fun i ↦ (c i).isNone) ||
          (List.finRange n).any (fun i ↦
            ((List.finRange v.length).any fun j ↦ (v[j.val] i).isNone) && (c i).isSome)
      have hcond_iff : bad = true ↔ ¬ List.IsWellPaddedTupleWord (v ++ [c]) := by
        dsimp only [bad]
        rw [isWellPaddedTupleWord_append_singleton_iff]
        simp only [Bool.or_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
          Option.isNone_iff_eq_none, List.any_eq_true, true_and, Bool.and_eq_true]
        refine ⟨?_, fun hnot ↦ ?_⟩
        · rintro (hall | ⟨i, ⟨⟨j, hj⟩, hvj⟩, hcs⟩) hvp
          · exact hvp.2.1 (funext hall)
          · simp [hvp.2.2 i j hj hvj] at hcs
        · by_cases hc : c = fun _ ↦ none
          · exact Or.inl fun i ↦ congrFun hc i
          · have hex : ¬ ∀ (i : Fin n) (j : ℕ) (hj : j < v.length), v[j] i = none → c i = none :=
              fun h ↦ hnot ⟨hv, hc, h⟩
            push Not at hex
            obtain ⟨i, j, hj, hvj, hcn⟩ := hex
            exact Or.inr ⟨i, ⟨⟨j, hj⟩, hvj⟩, Option.isSome_iff_ne_none.mpr hcn⟩
      by_cases hvc : List.IsWellPaddedTupleWord (v ++ [c])
      · have hcond_false : bad = false := Bool.eq_false_iff.mpr fun ht ↦ (hcond_iff.mp ht) hvc
        refine ⟨fun _ ↦ ?_, fun hn ↦ absurd hvc hn⟩
        change (if bad = true then none else _) = _
        rw [hcond_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1; funext i
        have hpad_c := (isWellPaddedTupleWord_append_singleton_iff v c).mp hvc |>.2.2
        cases hci : c i with
        | none =>
          have hdec : List.deconvolveCoord i (v ++ [c]) = List.deconvolveCoord i v := by
            simp [List.deconvolveCoord_append, List.deconvolveCoord_cons, hci]
          have hany : ((List.finRange (v ++ [c]).length).any fun j ↦
              ((v ++ [c])[j.val] i).isNone) = true :=
            List.any_eq_true.mpr ⟨⟨v.length, by simp⟩, List.mem_finRange _, by simp [hci]⟩
          rw [hdec, hany]
        | some a =>
          have hdec : List.deconvolveCoord i (v ++ [c]) = List.deconvolveCoord i v ++ [a] := by
            simp [List.deconvolveCoord_append, List.deconvolveCoord_cons, hci]
          have hany : ((List.finRange (v ++ [c]).length).any fun j ↦
              ((v ++ [c])[j.val] i).isNone) = false := Bool.eq_false_iff.mpr fun ht ↦ by
            obtain ⟨⟨j, hj⟩, _, hnone⟩ := List.any_eq_true.mp ht
            rw [Option.isNone_iff_eq_none] at hnone
            rw [List.length_append, List.length_singleton] at hj
            by_cases hjv : j < v.length
            · rw [List.getElem_append_left hjv] at hnone
              exact absurd (hpad_c i j hjv hnone) (by simp [hci])
            · obtain rfl : j = v.length := by omega
              simp [hci] at hnone
          rw [hdec, D.eval_append_singleton, hany]
      · refine ⟨fun h ↦ absurd h hvc, fun _ ↦ ?_⟩
        change (if bad = true then none else _) = none
        simp [hcond_iff.mpr hvc]
    · have hvc : ¬ List.IsWellPaddedTupleWord (v ++ [c]) := fun h ↦
        hv ((isWellPaddedTupleWord_append_singleton_iff v c).mp h).1
      exact ⟨fun h ↦ absurd h hvc, fun _ ↦ by rw [hev, ih.2 hv]; rfl⟩

/-- `FinDFA.validDomainConv D n` accepts the convolution language of `D.accepts ^ n`. -/
@[simp, grind =]
theorem accepts_validDomainConv {α : Type*} (D : FinDFA α) (n : ℕ) :
    (validDomainConv D n).accepts =
      Language.convolveSet {w : Fin n → List α | ∀ i, w i ∈ D.accepts} := by
  change (ofDFA (validDomainDFA D n)).accepts = _
  rw [accepts_ofDFA]
  ext u
  change (validDomainDFA D n).eval u ∈ (validDomainDFA D n).accept ↔
    ∃ w : Fin n → List α, (∀ i, w i ∈ D.accepts) ∧ List.convolveTuple w = u
  have hev := eval_validDomainDFA D n u
  by_cases hu : List.IsWellPaddedTupleWord u
  · rw [hev.1 hu]
    simp only [validDomainDFA, Set.mem_ofPred_eq, mem_accepts_iff, evalBool_def]
    exact ⟨fun hall ↦ ⟨fun i ↦ List.deconvolveCoord i u, hall,
        List.convolveTuple_deconvolveCoord_of_isWellPaddedTupleWord hu⟩,
      by rintro ⟨w, hw, rfl⟩ i; simpa using hw i⟩
  · rw [hev.2 hu]
    simp only [validDomainDFA, Set.mem_ofPred_eq, false_iff]
    rintro ⟨w, _, rfl⟩
    exact hu (List.isWellPaddedTupleWord_convolveTuple w)

private noncomputable def diagSymbol {α : Type*} (c : Fin 2 → Option α) : Option α := by
  classical exact if c 0 = c 1 then c 0 else none

private theorem diagSymbol_eq_some_iff {α : Type*} (c : Fin 2 → Option α) (a : α) :
    diagSymbol c = some a ↔ c = fun _ ↦ some a := by
  classical
  dsimp only [diagSymbol]
  split_ifs with h
  · refine ⟨fun hc0 ↦ funext fun ⟨i, hi⟩ ↦ ?_, fun hc ↦ congrFun hc 0⟩
    match i, hi with
    | 0, _ => exact hc0
    | 1, _ => exact h.symm.trans hc0
  · refine ⟨by simp, fun hc ↦ absurd ?_ h⟩
    rw [congrFun hc 0, congrFun hc 1]

private noncomputable def diagEqDFA {α : Type*} (D : FinDFA α) :
    DFA (Fin 2 → Option α) (Option (Fin D.stateCount)) where
  step s c :=
    match s, diagSymbol c with
    | some q, some a => some (D.step q a)
    | _, _ => none
  start := some D.start
  accept := {s | match s with
    | some q => D.accept q = true
    | none => False}

/-- Automaton over `Fin 2 → Option α` recognizing the synchronous diagonal equality language
`Language.convolveSet {w : Fin 2 → List α | w 0 ∈ D.accepts ∧ w 1 ∈ D.accepts ∧ w 0 = w 1}`. -/
noncomputable def diagEqConv {α : Type*} (D : FinDFA α) : FinDFA (Fin 2 → Option α) :=
  ofDFA (diagEqDFA D)

private theorem evalFrom_diagEqDFA_none {α : Type*} (D : FinDFA α)
    (u : List (Fin 2 → Option α)) :
    (diagEqDFA D).evalFrom none u = none := by
  induction u with
  | nil => rfl
  | cons _ _ ih => rw [DFA.evalFrom_cons]; exact ih

private theorem evalFrom_diagEqDFA_some_iff {α : Type*} (D : FinDFA α)
    (q q' : Fin D.stateCount) (u : List (Fin 2 → Option α)) :
    (diagEqDFA D).evalFrom (some q) u = some q' ↔
      ∃ v : List α, u = v.map (fun a _ ↦ some a) ∧ D.evalFrom q v = q' := by
  induction u generalizing q with
  | nil => simp [DFA.evalFrom]
  | cons c u ih =>
    simp only [DFA.evalFrom_cons]
    cases hsym : diagSymbol c with
    | none =>
      have hstep : (diagEqDFA D).step (some q) c = none := by simp [diagEqDFA, hsym]
      rw [hstep, evalFrom_diagEqDFA_none]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_ | ⟨a, v⟩, huv, _⟩
      · simp at huv
      · simp only [List.map_cons, List.cons.injEq] at huv
        have hcs := (diagSymbol_eq_some_iff c a).mpr huv.1
        rw [hsym] at hcs; cases hcs
    | some a =>
      have hstep : (diagEqDFA D).step (some q) c = some (D.step q a) := by simp [diagEqDFA, hsym]
      have hc : c = fun _ ↦ some a := (diagSymbol_eq_some_iff c a).mp hsym
      rw [hstep, ih]
      refine ⟨by rintro ⟨v, rfl, hq'⟩; exact ⟨a :: v, by simp [hc], hq'⟩, ?_⟩
      rintro ⟨_ | ⟨b, v⟩, huv, hq'⟩
      · simp at huv
      · simp only [List.map_cons, List.cons.injEq] at huv
        have h0 : c 0 = some b := congrFun huv.1 0
        rw [hc] at h0; cases Option.some.inj h0
        exact ⟨v, huv.2, hq'⟩

private theorem convolveTuple_const_fin_two {α : Type*} (v : List α) :
    List.convolveTuple (fun _ : Fin 2 ↦ v) = v.map (fun a _ ↦ some a) := by
  have hmax : List.tupleMaxLength (fun _ : Fin 2 ↦ v) = v.length :=
    le_antisymm (List.tupleMaxLength_le_iff.mpr fun _ ↦ le_rfl)
      (List.le_tupleMaxLength (fun _ : Fin 2 ↦ v) 0)
  refine List.ext_getElem (by simp [hmax]) fun k hk1 hk2 ↦ ?_
  rw [List.getElem_convolveTuple]
  simp only [List.length_map] at hk2
  exact funext fun _ ↦ by simp [List.getElem?_eq_getElem hk2]

/-- `FinDFA.diagEqConv D` accepts the synchronous diagonal equality language on `D.accepts`. -/
@[simp, grind =]
theorem accepts_diagEqConv {α : Type*} (D : FinDFA α) :
    (diagEqConv D).accepts =
      Language.convolveSet
        {w : Fin 2 → List α | w 0 ∈ D.accepts ∧ w 1 ∈ D.accepts ∧ w 0 = w 1} := by
  change (ofDFA (diagEqDFA D)).accepts = _
  rw [accepts_ofDFA]
  ext u
  change (diagEqDFA D).evalFrom (some D.start) u ∈ (diagEqDFA D).accept ↔ _
  constructor
  · intro hacc
    cases hev : (diagEqDFA D).evalFrom (some D.start) u with
    | none => rw [hev] at hacc; exact False.elim hacc
    | some q' =>
      rw [hev] at hacc; change D.accept q' = true at hacc
      obtain ⟨v, rfl, hvq⟩ := (evalFrom_diagEqDFA_some_iff D D.start q' u).mp hev
      have hvD : v ∈ D.accepts := by simpa [mem_accepts_iff, evalBool_def, eval_def, hvq] using hacc
      exact ⟨fun _ ↦ v, ⟨hvD, hvD, rfl⟩, convolveTuple_const_fin_two v⟩
  · rintro ⟨w, ⟨hw0, _, hw01⟩, rfl⟩
    have hw_eq : w = fun _ ↦ w 0 := funext fun ⟨i, hi⟩ ↦
      match i, hi with | 0, _ => rfl | 1, _ => hw01.symm
    rw [hw_eq, (evalFrom_diagEqDFA_some_iff D D.start (D.eval (w 0)) _).mpr
      ⟨w 0, convolveTuple_const_fin_two (w 0), rfl⟩]
    exact hw0

private def pullbackWord {α : Type*} {m n : ℕ} (f : Fin m → Fin n)
    (u : List (Fin n → Option α)) : List (Fin m → Option α) :=
  u.filterMap fun c ↦
    if (List.finRange m).all (fun j ↦ (c (f j)).isNone) then none else some (c ∘ f)

private def pullbackSim {α : Type*} {m n : ℕ} (f : Fin m → Fin n)
    (M : FinDFA (Fin m → Option α)) : FinDFA (Fin n → Option α) where
  stateCount := M.stateCount
  step q c := if (List.finRange m).all (fun j ↦ (c (f j)).isNone) then q else M.step q (c ∘ f)
  start := M.start
  accept := M.accept

private theorem evalFrom_pullbackSim {α : Type*} {m n : ℕ} (f : Fin m → Fin n)
    (M : FinDFA (Fin m → Option α)) (q : Fin M.stateCount) (u : List (Fin n → Option α)) :
    (pullbackSim f M).evalFrom q u = M.evalFrom q (pullbackWord f u) := by
  induction u generalizing q with
  | nil => rfl
  | cons c u ih =>
    change (pullbackSim f M).evalFrom ((pullbackSim f M).step q c) u =
      M.evalFrom q (pullbackWord f (c :: u))
    by_cases hall : (List.finRange m).all (fun j ↦ (c (f j)).isNone) = true
    · have hstep : (pullbackSim f M).step q c = q := by simp [pullbackSim, hall]
      have hpw : pullbackWord f (c :: u) = pullbackWord f u := by
        dsimp only [pullbackWord]; rw [List.filterMap_cons, hall]; rfl
      rw [hstep, hpw, ih]
    · have hfalse : (List.finRange m).all (fun j ↦ (c (f j)).isNone) = false :=
        Bool.eq_false_iff.mpr hall
      have hstep : (pullbackSim f M).step q c = M.step q (c ∘ f) := by simp [pullbackSim, hfalse]
      have hpw : pullbackWord f (c :: u) = (c ∘ f) :: pullbackWord f u := by
        dsimp only [pullbackWord]; rw [List.filterMap_cons, hfalse]; rfl
      rw [hstep, hpw, evalFrom_cons, ih]

private lemma filterMap_eq_map_of_forall_mem {α β : Type*} {l : List α} {g : α → Option β}
    {h : α → β} (H : ∀ x ∈ l, g x = some (h x)) : l.filterMap g = l.map h := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, H x List.mem_cons_self, List.map_cons,
      ih (fun y hy ↦ H y (List.mem_cons_of_mem x hy))]

private theorem pullbackWord_convolveTuple {α : Type*} {m n : ℕ} (f : Fin m → Fin n)
    (w : Fin n → List α) :
    pullbackWord f (List.convolveTuple w) = List.convolveTuple (w ∘ f) := by
  let Lm := List.tupleMaxLength (w ∘ f)
  let Ln := List.tupleMaxLength w
  have hle : Lm ≤ Ln := List.tupleMaxLength_le_iff.mpr fun j ↦ List.le_tupleMaxLength w (f j)
  rw [List.convolveTuple_def, pullbackWord, List.filterMap_map]
  change (List.range Ln).filterMap (fun k ↦
      if (List.finRange m).all (fun j ↦ ((w (f j))[k]?).isNone) then none
      else some fun j ↦ (w (f j))[k]?) = List.convolveTuple (w ∘ f)
  rw [(Nat.add_sub_of_le hle).symm, List.range_add, List.filterMap_append]
  have hleft : (List.range Lm).filterMap (fun k ↦
      if (List.finRange m).all (fun j ↦ ((w (f j))[k]?).isNone) then none
      else some fun j ↦ (w (f j))[k]?) = List.convolveTuple (w ∘ f) := by
    rw [List.convolveTuple_def]
    refine filterMap_eq_map_of_forall_mem fun k hk ↦ ?_
    obtain ⟨j₀, hj₀⟩ := (List.lt_tupleMaxLength_iff (w := w ∘ f)).mp (List.mem_range.mp hk)
    have hnot : (List.finRange m).all (fun j ↦ ((w (f j))[k]?).isNone) = false :=
      Bool.eq_false_iff.mpr fun hall ↦ by
        have hj := List.all_eq_true.mp hall j₀ (List.mem_finRange j₀)
        simp [Function.comp_apply] at hj₀
        simp [List.getElem?_eq_getElem hj₀] at hj
    simp [hnot, Function.comp_apply]
  have hright : ((List.range (Ln - Lm)).map (Lm + ·)).filterMap (fun k ↦
      if (List.finRange m).all (fun j ↦ ((w (f j))[k]?).isNone) then none
      else some fun j ↦ (w (f j))[k]?) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro k hk
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk
    have hall : (List.finRange m).all (fun j ↦ ((w (f j))[Lm + r]?).isNone) = true :=
      List.all_eq_true.mpr fun j _ ↦ by
        rw [Option.isNone_iff_eq_none, List.getElem?_eq_none_iff]
        have hlen_j : (w (f j)).length ≤ Lm := List.le_tupleMaxLength (w ∘ f) j
        omega
    simp [hall]
  rw [hleft, hright, List.append_nil]

/-- Coordinate pullback automaton recognizing well-formed `n`-tuples over `D.accepts` whose
`f`-reindexed `m`-tuple lies in `M.accepts`, holding `M`'s state unchanged on trailing columns
whose `f`-pulled-back coordinates are all `none`. -/
noncomputable def pullbackConv {α : Type*} {m n : ℕ}
    (D : FinDFA α) (f : Fin m → Fin n) (M : FinDFA (Fin m → Option α)) :
    FinDFA (Fin n → Option α) :=
  (validDomainConv D n).prodInter (pullbackSim f M)

/-- `FinDFA.pullbackConv D f M` accepts convolutions of `n`-tuples in `D.accepts` whose pullback
along `f` is accepted by `M`. -/
@[simp, grind =]
theorem accepts_pullbackConv {α : Type*} {m n : ℕ}
    (D : FinDFA α) (f : Fin m → Fin n) (M : FinDFA (Fin m → Option α)) :
    (pullbackConv D f M).accepts =
      Language.convolveSet
        {w : Fin n → List α |
          (∀ i : Fin n, w i ∈ D.accepts) ∧ List.convolveTuple (w ∘ f) ∈ M.accepts} := by
  change ((validDomainConv D n).prodInter (pullbackSim f M)).accepts = _
  rw [accepts_prodInter, accepts_validDomainConv]
  ext u
  have hsim : u ∈ (pullbackSim f M).accepts ↔ pullbackWord f u ∈ M.accepts := by
    simp only [mem_accepts_iff, evalBool_def, eval_def]
    change M.accept ((pullbackSim f M).evalFrom M.start u) = true ↔ _
    rw [evalFrom_pullbackSim]
  rw [Language.mem_inf, hsim, Language.mem_convolveSet_iff, Language.mem_convolveSet_iff]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hM⟩
    rw [pullbackWord_convolveTuple] at hM
    exact ⟨w, ⟨hw, hM⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hM⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, by rwa [pullbackWord_convolveTuple]⟩

private def projStepOpt {α : Type*} {n : ℕ} (D : FinDFA α)
    (M : FinDFA (Fin (n + 1) → Option α))
    (p : Fin D.stateCount × Bool × Fin M.stateCount)
    (c : Fin n → Option α) (o : Option α) :
    Option (Fin D.stateCount × Bool × Fin M.stateCount) :=
  match p.2.1, o with
  | true, some _ => none
  | _, none => some (p.1, true, M.step p.2.2 (Fin.snoc c none))
  | false, some a => some (D.step p.1 a, false, M.step p.2.2 (Fin.snoc c (some a)))

private def tailPadWord {α : Type*} (n : ℕ) (u₂ : List α) : List (Fin (n + 1) → Option α) :=
  u₂.map fun a ↦ Fin.snoc (fun _ ↦ none) (some a)

private abbrev snocPadWords {α : Type*} {n : ℕ} (v : List (Fin n → Option α)) (u₁ : List α) :
    List (Fin (n + 1) → Option α) :=
  List.zipWith (@Fin.snoc n fun _ ↦ Option α) v
    (u₁.map some ++ List.replicate (v.length - u₁.length) none)

private noncomputable def projNFAStep {α : Type*} [Fintype α] {n : ℕ} (D : FinDFA α)
    (M : FinDFA (Fin (n + 1) → Option α))
    (q : Fin (Fintype.card (Fin D.stateCount × Bool × Fin M.stateCount)))
    (c : Fin n → Option α)
    (q' : Fin (Fintype.card (Fin D.stateCount × Bool × Fin M.stateCount))) : Bool := by
  classical
  let e := Fintype.equivFin (Fin D.stateCount × Bool × Fin M.stateCount)
  exact (Finset.univ : Finset (Option α)).toList.any fun o ↦
    decide (projStepOpt D M (e.symm q) c o = some (e.symm q'))

private noncomputable def projNFAStart {α : Type*} {n : ℕ} (D : FinDFA α)
    (M : FinDFA (Fin (n + 1) → Option α))
    (q : Fin (Fintype.card (Fin D.stateCount × Bool × Fin M.stateCount))) : Bool :=
  decide (q = Fintype.equivFin _ (D.start, false, M.start))

private noncomputable def projNFAAccept {α : Type*} {n : ℕ} (D : FinDFA α)
    (M : FinDFA (Fin (n + 1) → Option α))
    (q : Fin (Fintype.card (Fin D.stateCount × Bool × Fin M.stateCount))) : Bool := by
  classical
  let p := (Fintype.equivFin (Fin D.stateCount × Bool × Fin M.stateCount)).symm q
  exact
    if p.2.1 then D.accept p.1 && M.accept p.2.2
    else decide (∃ u₂ : List α,
      D.accept (D.evalFrom p.1 u₂) = true ∧ M.accept (M.evalFrom p.2.2 (tailPadWord n u₂)) = true)

/-- Existential last-coordinate projection automaton recognizing well-formed `n`-tuples `w` over
`D.accepts` for which there exists `u ∈ D.accepts` with `List.convolveTuple (Fin.snoc w u)` in
`M.accepts`. -/
noncomputable def projLastConv {α : Type*} [Fintype α] {n : ℕ}
    (D : FinDFA α) (M : FinDFA (Fin (n + 1) → Option α)) :
    FinDFA (Fin n → Option α) :=
  (validDomainConv D n).prodInter
    (ofNFA (Fintype.card (Fin D.stateCount × Bool × Fin M.stateCount))
      (projNFAStep D M) (projNFAStart D M) (projNFAAccept D M))

private theorem projNFAStep_eq_true_iff {α : Type*} [Fintype α] {n : ℕ} (D : FinDFA α)
    (M : FinDFA (Fin (n + 1) → Option α))
    (p p' : Fin D.stateCount × Bool × Fin M.stateCount) (c : Fin n → Option α) :
    projNFAStep D M (Fintype.equivFin _ p) c (Fintype.equivFin _ p') = true ↔
      ∃ o : Option α, projStepOpt D M p c o = some p' := by
  classical
  dsimp only [projNFAStep]
  simp only [Equiv.symm_apply_apply, List.any_eq_true, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq]

private theorem zipWith_append_singleton {α β γ : Type*} (f : α → β → γ)
    (xs : List α) (ys : List β) (x : α) (y : β) (h : xs.length = ys.length) :
    List.zipWith f (xs ++ [x]) (ys ++ [y]) = List.zipWith f xs ys ++ [f x y] := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at h ⊢
  | cons _ xs ih =>
    cases ys with
    | nil => simp at h
    | cons _ ys => simp only [List.length_cons, Nat.add_right_cancel_iff] at h; simp [ih ys h]

private theorem snocPadWords_append_some {α : Type*} {n : ℕ}
    (v : List (Fin n → Option α)) (u : List α) (c : Fin n → Option α) (a : α)
    (h : u.length = v.length) :
    snocPadWords (v ++ [c]) (u ++ [a]) = snocPadWords v u ++ [Fin.snoc c (some a)] := by
  simp only [snocPadWords, List.length_append, List.length_singleton, h, Nat.sub_self,
    List.replicate_zero, List.append_nil, List.map_append, List.map_singleton]
  exact zipWith_append_singleton _ v (u.map some) c (some a) (by simp [h])

private theorem snocPadWords_append_none {α : Type*} {n : ℕ}
    (v : List (Fin n → Option α)) (u : List α) (c : Fin n → Option α)
    (h : u.length ≤ v.length) :
    snocPadWords (v ++ [c]) u = snocPadWords v u ++ [Fin.snoc c none] := by
  have hsub : (v ++ [c]).length - u.length = (v.length - u.length) + 1 := by simp; omega
  rw [snocPadWords, hsub, List.replicate_succ', ← List.append_assoc]
  exact zipWith_append_singleton _ v _ c none (by simp; omega)

private theorem nfaReaches_projNFAStep_iff {α : Type*} [Fintype α] {n : ℕ}
    (D : FinDFA α) (M : FinDFA (Fin (n + 1) → Option α))
    (v : List (Fin n → Option α)) (p : Fin D.stateCount × Bool × Fin M.stateCount) :
    NFAReaches (projNFAStep D M) (Fintype.equivFin _ (D.start, false, M.start)) v
        (Fintype.equivFin _ p) ↔
      ∃ u₁ : List α, u₁.length ≤ v.length ∧ p.2.1 = decide (u₁.length < v.length) ∧
        p.1 = D.eval u₁ ∧ p.2.2 = M.eval (snocPadWords v u₁) := by
  let e := Fintype.equivFin (Fin D.stateCount × Bool × Fin M.stateCount)
  induction v using List.reverseRecOn generalizing p with
  | nil =>
    rcases p with ⟨qD, ended, qM⟩
    simp only [nfaReaches_nil_iff, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, List.length_nil,
      Nat.le_zero, List.length_eq_zero_iff, Nat.not_lt_zero, decide_false, exists_eq_left,
      eval_nil, snocPadWords, List.zipWith_nil_left]
    tauto
  | append_singleton v₀ c ih =>
    rw [nfaReaches_append_iff]
    have hstep_single : ∀ q₁ : Fin (Fintype.card _),
        NFAReaches (projNFAStep D M) q₁ [c] (Fintype.equivFin _ p) ↔
          ∃ o : Option α, projStepOpt D M (e.symm q₁) c o = some p := fun q₁ ↦ by
      rw [nfaReaches_cons_iff]
      simp only [nfaReaches_nil_iff, exists_eq_right]
      simpa [e] using projNFAStep_eq_true_iff D M (e.symm q₁) p c
    simp only [hstep_single]
    have hex_equiv :
        (∃ q₁, NFAReaches (projNFAStep D M) (Fintype.equivFin _ (D.start, false, M.start)) v₀ q₁ ∧
          ∃ o, projStepOpt D M (e.symm q₁) c o = some p) ↔
        ∃ p₀ : Fin D.stateCount × Bool × Fin M.stateCount,
          NFAReaches (projNFAStep D M) (Fintype.equivFin _ (D.start, false, M.start)) v₀
            (Fintype.equivFin _ p₀) ∧
          ∃ o, projStepOpt D M p₀ c o = some p :=
      ⟨fun ⟨q₁, h₁, h₂⟩ ↦ ⟨e.symm q₁, by simpa [e] using h₁, h₂⟩,
       fun ⟨p₀, h₁, h₂⟩ ↦ ⟨e p₀, h₁, by simpa [e] using h₂⟩⟩
    rw [hex_equiv]
    rcases p with ⟨qD, ended, qM⟩
    constructor
    · rintro ⟨⟨qD₀, ended₀, qM₀⟩, hr₀, o, hopt⟩
      obtain ⟨u₀, hle₀, hend₀, rfl, rfl⟩ := (ih (qD₀, ended₀, qM₀)).mp hr₀
      cases ended₀ <;> cases o <;> dsimp only [projStepOpt] at hopt <;> cases hopt
      · exact ⟨u₀, by simp; omega, by simp; omega, rfl,
          by rw [snocPadWords_append_none v₀ u₀ c hle₀, M.eval_append_singleton]⟩
      · rename_i a
        have hnlt : ¬ u₀.length < v₀.length := decide_eq_false_iff_not.mp hend₀.symm
        have heq₀ : u₀.length = v₀.length := by omega
        exact ⟨u₀ ++ [a], by simp [heq₀], by simp [heq₀], D.eval_append_singleton u₀ a ▸ rfl,
          by rw [snocPadWords_append_some v₀ u₀ c a heq₀, M.eval_append_singleton]⟩
      · exact ⟨u₀, by simp; omega, by simp; omega, rfl,
          by rw [snocPadWords_append_none v₀ u₀ c hle₀, M.eval_append_singleton]⟩
    · rintro ⟨u₁, hle₁, hend₁, rfl, rfl⟩
      cases ended
      · have hnlt : ¬ u₁.length < (v₀ ++ [c]).length := decide_eq_false_iff_not.mp hend₁.symm
        rw [List.length_append, List.length_singleton] at hle₁ hnlt
        have heq₁ : u₁.length = v₀.length + 1 := by omega
        rcases List.eq_nil_or_concat u₁ with rfl | ⟨u₀, a, hcat⟩
        · simp at heq₁
        · rw [List.concat_eq_append] at hcat; subst hcat
          have heq₀ : u₀.length = v₀.length := by simp at heq₁; omega
          refine ⟨(D.eval u₀, false, M.eval (snocPadWords v₀ u₀)),
            (ih _).mpr ⟨u₀, heq₀.le, by simp [heq₀], rfl, rfl⟩, some a, ?_⟩
          simp [projStepOpt, D.eval_append_singleton, snocPadWords_append_some v₀ u₀ c a heq₀,
            M.eval_append_singleton]
      · have hlt₁ : u₁.length < (v₀ ++ [c]).length := of_decide_eq_true hend₁.symm
        rw [List.length_append, List.length_singleton] at hlt₁
        have hle₀ : u₁.length ≤ v₀.length := by omega
        refine ⟨(D.eval u₁, decide (u₁.length < v₀.length), M.eval (snocPadWords v₀ u₁)),
          (ih _).mpr ⟨u₁, hle₀, rfl, rfl, rfl⟩, none, ?_⟩
        cases hlt₀ : decide (u₁.length < v₀.length) <;>
          simp [projStepOpt, snocPadWords_append_none v₀ u₁ c hle₀, M.eval_append_singleton]

private theorem convolveTuple_snoc_of_le {α : Type*} {n : ℕ} (w : Fin n → List α) (u : List α)
    (hle : u.length ≤ List.tupleMaxLength w) :
    List.convolveTuple (Fin.snoc w u) = snocPadWords (List.convolveTuple w) u := by
  have hlen : (List.convolveTuple (Fin.snoc w u)).length =
      (snocPadWords (List.convolveTuple w) u).length := by
    simp only [snocPadWords, List.length_convolveTuple, List.tupleMaxLength_snoc, max_eq_left hle,
      List.length_zipWith, List.length_append, List.length_map, List.length_replicate]
    omega
  refine List.ext_getElem hlen fun k hk1 hk2 ↦ ?_
  dsimp only [snocPadWords] at hk2 ⊢
  rw [List.getElem_convolveTuple, List.getElem_zipWith, List.getElem_convolveTuple]
  refine funext fun j ↦ Fin.lastCases ?_ (fun _ ↦ by simp) j
  simp only [Fin.snoc_last]
  by_cases hku : k < u.length
  · rw [List.getElem?_eq_getElem hku, List.getElem_append_left (by simp [hku])]; simp
  · have hge : u.length ≤ k := by omega
    rw [List.getElem?_eq_none hge, List.getElem_append_right (by simp [hge])]; simp

private theorem convolveTuple_snoc_append {α : Type*} {n : ℕ} (w : Fin n → List α)
    (u₁ u₂ : List α) (hlen : u₁.length = List.tupleMaxLength w) :
    List.convolveTuple (Fin.snoc w (u₁ ++ u₂)) =
      snocPadWords (List.convolveTuple w) u₁ ++ tailPadWord n u₂ := by
  have hmax : List.tupleMaxLength (Fin.snoc w (u₁ ++ u₂)) =
      List.tupleMaxLength w + u₂.length := by
    rw [List.tupleMaxLength_snoc, List.length_append, hlen]; omega
  refine List.ext_getElem
      (by rw [List.length_convolveTuple, hmax]; simp [snocPadWords, tailPadWord, hlen])
      fun k hk1 hk2 ↦ ?_
  rw [List.getElem_convolveTuple]
  by_cases hkw : k < List.tupleMaxLength w
  · have hzl : k < (snocPadWords (List.convolveTuple w) u₁).length := by
      simp [snocPadWords, hlen, hkw]
    rw [List.getElem_append_left hzl]
    dsimp only [snocPadWords]
    rw [List.getElem_zipWith, List.getElem_convolveTuple]
    refine funext fun j ↦ Fin.lastCases ?_ (fun _ ↦ by simp) j
    rw [List.getElem_append_left (by simp [hlen, hkw])]
    simp [List.getElem?_append_left (hlen ▸ hkw), List.getElem?_eq_getElem (hlen ▸ hkw)]
  · have hge : List.tupleMaxLength w ≤ k := by omega
    have hzl : (snocPadWords (List.convolveTuple w) u₁).length = List.tupleMaxLength w := by
      simp [snocPadWords, hlen]
    rw [List.getElem_append_right (hzl ▸ hge)]
    simp only [hzl, tailPadWord, List.getElem_map]
    refine funext fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last]
      rw [List.getElem?_append_right (hlen ▸ hge)]
      have hkr : k - u₁.length < u₂.length := by
        rw [List.length_convolveTuple, hmax] at hk1; omega
      rw [List.getElem?_eq_getElem hkr]; simp [hlen]
    · simp only [Fin.snoc_castSucc]
      exact List.getElem?_eq_none (le_trans (List.le_tupleMaxLength w i) hge)

/-- `FinDFA.projLastConv D M` accepts convolutions of `n`-tuples `w` over `D.accepts` admitting a
witness `u ∈ D.accepts` with `List.convolveTuple (Fin.snoc w u) ∈ M.accepts`. -/
@[simp, grind =]
theorem accepts_projLastConv {α : Type*} [Fintype α] {n : ℕ}
    (D : FinDFA α) (M : FinDFA (Fin (n + 1) → Option α)) :
    (projLastConv D M).accepts =
      Language.convolveSet
        {w : Fin n → List α |
          (∀ i : Fin n, w i ∈ D.accepts) ∧
            ∃ u ∈ D.accepts, List.convolveTuple (Fin.snoc w u) ∈ M.accepts} := by
  classical
  let e := Fintype.equivFin (Fin D.stateCount × Bool × Fin M.stateCount)
  change ((validDomainConv D n).prodInter
    (ofNFA (Fintype.card _) (projNFAStep D M) (projNFAStart D M) (projNFAAccept D M))).accepts = _
  rw [accepts_prodInter, accepts_validDomainConv]
  ext v
  rw [Language.mem_inf, mem_accepts_ofNFA_iff, Language.mem_convolveSet_iff,
    Language.mem_convolveSet_iff]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, q₀, qf, hstart, hreach, hacc⟩
    obtain rfl : q₀ = e (D.start, false, M.start) := by simpa [projNFAStart, e] using hstart
    obtain ⟨⟨qD, ended, qM⟩, rfl⟩ := e.surjective qf
    obtain ⟨u₁, hle₁, rfl, rfl, rfl⟩ := (nfaReaches_projNFAStep_iff D M _ _).mp hreach
    dsimp only [projNFAAccept] at hacc
    rw [Equiv.symm_apply_apply] at hacc
    rw [List.length_convolveTuple] at hle₁
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    by_cases hlt₁ : u₁.length < (List.convolveTuple w).length
    · simp only [hlt₁, decide_true, ↓reduceIte, Bool.and_eq_true] at hacc
      exact ⟨u₁, hacc.1, convolveTuple_snoc_of_le w u₁ hle₁ ▸ hacc.2⟩
    · simp only [hlt₁, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hacc
      obtain ⟨u₂, huD, huM⟩ := hacc
      rw [List.length_convolveTuple] at hlt₁
      have hlen₁ : u₁.length = List.tupleMaxLength w := by omega
      refine ⟨u₁ ++ u₂, by simpa [mem_accepts_iff, evalBool_def, eval_append] using huD, ?_⟩
      rw [convolveTuple_snoc_append w u₁ u₂ hlen₁]
      simpa [mem_accepts_iff, evalBool_def, eval_append] using huM
  · rintro ⟨w, ⟨hw, u, huD, huM⟩, rfl⟩
    refine ⟨⟨w, hw, rfl⟩, e (D.start, false, M.start), ?_⟩
    by_cases hlt : u.length < List.tupleMaxLength w
    · refine ⟨e (D.eval u, true, M.eval (snocPadWords (List.convolveTuple w) u)),
        by simp [projNFAStart, e],
        (nfaReaches_projNFAStep_iff D M _ _).mpr ⟨u, by simp [hlt.le], by simp [hlt], rfl, rfl⟩,
        ?_⟩
      dsimp only [projNFAAccept]
      rw [Equiv.symm_apply_apply]
      simp only [↓reduceIte, Bool.and_eq_true]
      exact ⟨huD, convolveTuple_snoc_of_le w u hlt.le ▸ huM⟩
    · have hge : List.tupleMaxLength w ≤ u.length := by omega
      let u₁ := u.take (List.tupleMaxLength w)
      let u₂ := u.drop (List.tupleMaxLength w)
      have hu_eq : u₁ ++ u₂ = u := List.take_append_drop _ u
      have hlen₁ : u₁.length = List.tupleMaxLength w := List.length_take_of_le hge
      refine ⟨e (D.eval u₁, false, M.eval (snocPadWords (List.convolveTuple w) u₁)),
        by simp [projNFAStart, e],
        (nfaReaches_projNFAStep_iff D M _ _).mpr ⟨u₁, by simp [hlen₁], by simp [hlen₁], rfl, rfl⟩,
        ?_⟩
      dsimp only [projNFAAccept]
      rw [Equiv.symm_apply_apply]
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      exact ⟨u₂, by rw [← D.eval_append, hu_eq]; exact huD,
        by rw [← M.eval_append, ← convolveTuple_snoc_append w u₁ u₂ hlen₁, hu_eq]; exact huM⟩

end ConvolutionAutomata

end FinDFA

end FinDFAClosure
