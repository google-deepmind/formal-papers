module

public import PaperLib.Computability.Automata.MyhillNerode
public import PaperLib.ModelTheory.Buchi.Language
public import Mathlib.Computability.NFA
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Base-`p` Automata, Recognizability, and Iterated-Exponential Bounds for Büchi Arithmetic

This module develops base-`p` finite-word digit encodings and `p`-recognizability for relations on
`ℕ`, DFA projection and implication product constructions, explicit at-most-3-state atomic DFAs for
Büchi arithmetic `(0, S, +, V_p)`, and the effective translation from bounded Büchi formulas to
finite-state DFAs with an iterated-exponential state bound and existential witness bound.

## Main declarations

- `Nat.evalDigitsWord`, `Nat.evalDigitsWord_def`, `Nat.evalDigitsWord_nil`,
  `Nat.evalDigitsWord_cons`, `Nat.evalDigitsWord_append`, `Nat.evalDigitsWord_lt_pow`,
  `Nat.exists_evalDigitsWord_eq_of_lt_pow`, `Nat.evalDigitsWord_append_replicate_zero`:
  least-significant-digit-first evaluation of `List (Fin p)`.
- `Nat.evalTupleWord`, `Nat.evalTupleWord_def`, `Nat.evalTupleWord_nil`,
  `Nat.evalTupleWord_cons`, `Nat.evalTupleWord_append`, `Nat.evalTupleWord_lt_pow`,
  `Nat.exists_evalTupleWord_eq_of_forall_lt_pow`, `Nat.evalTupleWord_map`,
  `Nat.evalTupleWord_append_replicate_zero`: tuple decoding of `List (Fin k → Fin p)`.
- `Nat.digitsWord`, `Nat.digitsWord_def`, `Nat.digitsWord_zero`,
  `Nat.evalDigitsWord_digitsWord`, `Nat.length_digitsWord_le_iff`: canonical base-`p` digit words.
- `Nat.buchiLanguage`, `Nat.buchiLanguage_def`, `Nat.mem_buchiLanguage_iff`,
  `Nat.IsPRecognizable`, `Nat.isPRecognizable_def`, `Nat.isPRecognizable_iff`,
  `Nat.isPRecognizable_iff_exists_nfa`: Büchi languages and `p`-recognizability via DFAs and NFAs.
- `DFA.exists_short_accepts`, `DFA.projectLastNFA`, `DFA.projectLast`, `DFA.projectLast_def`,
  `DFA.mem_projectLast_accepts_iff`, `DFA.projectLastTwoNFA`, `DFA.projectLastTwo`,
  `DFA.projectLastTwo_def`, `DFA.mem_projectLastTwo_accepts_iff`, `DFA.impProd`,
  `DFA.impProd_def`, `DFA.impProd_accepts`: short accepted words, existential coordinate
  projection with trailing-zero closure, and implication product automata.
- `FirstOrder.Buchi.eqDFA`, `FirstOrder.Buchi.eqDFA_accepts`, `FirstOrder.Buchi.zeroDFA`,
  `FirstOrder.Buchi.zeroDFA_accepts`, `FirstOrder.Buchi.succDFA`,
  `FirstOrder.Buchi.succDFA_accepts`, `FirstOrder.Buchi.addDFA`, `FirstOrder.Buchi.addDFA_accepts`,
  `FirstOrder.Buchi.vpDFA`, `FirstOrder.Buchi.vpDFA_accepts`: explicit at-most-3-state atomic DFAs.
- `FirstOrder.Buchi.termDFAStates`, `FirstOrder.Buchi.instFintypeTermDFAStates`,
  `FirstOrder.Buchi.unaryTermDFA`, `FirstOrder.Buchi.termDFA`, `FirstOrder.Buchi.termDFA_accepts`,
  `FirstOrder.Buchi.four_mul_card_termDFAStates_le`, `FirstOrder.Buchi.formulaDFAStates`,
  `FirstOrder.Buchi.instFintypeFormulaDFAStates`, `FirstOrder.Buchi.formulaDFA`,
  `FirstOrder.Buchi.formulaDFA_accepts`, `FirstOrder.Buchi.four_mul_card_formulaDFAStates_le`,
  `FirstOrder.Buchi.isPRecognizable_realize`,
  `FirstOrder.Buchi.exists_le_pow_iterate_of_realize_ex`: effective term and formula DFAs,
  iterated-exponential state bounds, and bounded existential witnesses.

## References

* Konstantin Kovalyov, *Axiomatization of Büchi arithmetic*, arXiv:2411.03043 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Base-`p` Word Decoding and `p`-Recognizability -/

namespace Nat

/-- Evaluates a list of base-`p` digits `w : List (Fin p)` least-significant digit first. -/
def evalDigitsWord (p : ℕ) (w : List (Fin p)) : ℕ := Nat.ofDigits p (w.map Fin.val)

/-- Definitional unfolding of `Nat.evalDigitsWord`. -/
theorem evalDigitsWord_def (p : ℕ) (w : List (Fin p)) :
    evalDigitsWord p w = Nat.ofDigits p (w.map Fin.val) := rfl

@[simp, grind =] theorem evalDigitsWord_nil (p : ℕ) : evalDigitsWord p [] = 0 := rfl

@[simp, grind =] theorem evalDigitsWord_cons (p : ℕ) (d : Fin p) (w : List (Fin p)) :
    evalDigitsWord p (d :: w) = d.val + p * evalDigitsWord p w := rfl

/-- Concatenation formula for `Nat.evalDigitsWord`. -/
theorem evalDigitsWord_append (p : ℕ) (u v : List (Fin p)) :
    evalDigitsWord p (u ++ v) = evalDigitsWord p u + p ^ u.length * evalDigitsWord p v := by
  rw [evalDigitsWord_def, List.map_append, Nat.ofDigits_append, List.length_map]; rfl

/-- Any base-`p` digit word (`2 ≤ p`) evaluates strictly below `p ^ w.length`. -/
theorem evalDigitsWord_lt_pow {p : ℕ} (hp : 2 ≤ p) (w : List (Fin p)) :
    evalDigitsWord p w < p ^ w.length := by
  have hlen : (w.map Fin.val).length = w.length := List.length_map _
  rw [evalDigitsWord_def, ← hlen]
  exact Nat.ofDigits_lt_base_pow_length (lt_of_lt_of_le (by decide) hp) fun d hd ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd; exact a.isLt

/-- Every natural number `n < p ^ m` (`2 ≤ p`) is represented by a base-`p` word of length `m`. -/
theorem exists_evalDigitsWord_eq_of_lt_pow {p : ℕ} (hp : 2 ≤ p) {n m : ℕ} (hn : n < p ^ m) :
    ∃ w : List (Fin p), w.length = m ∧ evalDigitsWord p w = n := by
  have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
  let toFin : ℕ → Fin p := fun d ↦ if h : d < p then ⟨d, h⟩ else ⟨0, lt_of_lt_of_le (by decide) hp⟩
  refine ⟨(Nat.digitsAppend p m n).map toFin, by rw [List.length_map,
    Nat.length_digitsAppend hp1 m hn], ?_⟩
  have hmap : ((Nat.digitsAppend p m n).map toFin).map Fin.val = Nat.digitsAppend p m n := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id (Nat.digitsAppend p m n)]
    exact List.map_congr_left fun d hd ↦ by simp [toFin, Nat.lt_of_mem_digitsAppend hp1 m d hd]
  rw [evalDigitsWord_def, hmap]; exact (Nat.setInvOn_digitsAppend_ofDigits hp1 m).2 hn

@[simp, grind =] theorem evalDigitsWord_append_replicate_zero (p : ℕ) [NeZero p]
    (w : List (Fin p)) (m : ℕ) :
    evalDigitsWord p (w ++ List.replicate m 0) = evalDigitsWord p w := by
  rw [evalDigitsWord_def, List.map_append, List.map_replicate, Fin.val_zero,
    Nat.ofDigits_append_replicate_zero]; rfl

/-- Evaluates the `j`-th coordinate of a word of `k`-tuples in `Fin k → Fin p`. -/
def evalTupleWord (p : ℕ) {k : ℕ} (w : List (Fin k → Fin p)) (j : Fin k) : ℕ :=
  evalDigitsWord p (w.map (· j))

/-- Definitional unfolding of `Nat.evalTupleWord`. -/
theorem evalTupleWord_def (p : ℕ) {k : ℕ} (w : List (Fin k → Fin p)) (j : Fin k) :
    evalTupleWord p w j = evalDigitsWord p (w.map (· j)) := rfl

@[simp, grind =] theorem evalTupleWord_nil (p : ℕ) {k : ℕ} (j : Fin k) :
    evalTupleWord p ([] : List (Fin k → Fin p)) j = 0 := rfl

@[simp, grind =] theorem evalTupleWord_cons (p : ℕ) {k : ℕ} (a : Fin k → Fin p)
    (w : List (Fin k → Fin p)) (j : Fin k) :
    evalTupleWord p (a :: w) j = (a j).val + p * evalTupleWord p w j := rfl

/-- Concatenation formula for `Nat.evalTupleWord`. -/
theorem evalTupleWord_append (p : ℕ) {k : ℕ} (u v : List (Fin k → Fin p)) (j : Fin k) :
    evalTupleWord p (u ++ v) j = evalTupleWord p u j + p ^ u.length * evalTupleWord p v j := by
  rw [evalTupleWord_def, List.map_append, evalDigitsWord_append, List.length_map]; rfl

/-- Every coordinate of `Nat.evalTupleWord p w` (`2 ≤ p`) is strictly below `p ^ w.length`. -/
theorem evalTupleWord_lt_pow {p : ℕ} (hp : 2 ≤ p) {k : ℕ} (w : List (Fin k → Fin p)) (j : Fin k) :
    evalTupleWord p w j < p ^ w.length := by
  have hlen : (w.map (· j)).length = w.length := List.length_map _
  rw [evalTupleWord_def, ← hlen]; exact evalDigitsWord_lt_pow hp (w.map (· j))

/-- Every `k`-tuple of naturals strictly below `p ^ m` (`2 ≤ p`) is decoded from a word of length
`m`. -/
theorem exists_evalTupleWord_eq_of_forall_lt_pow {p : ℕ} (hp : 2 ≤ p) {k m : ℕ} {x : Fin k → ℕ}
    (hx : ∀ j, x j < p ^ m) :
    ∃ w : List (Fin k → Fin p), w.length = m ∧ evalTupleWord p w = x := by
  have hp0 : 0 < p := lt_of_lt_of_le (by decide) hp
  induction m generalizing x with
  | zero =>
    refine ⟨[], rfl, funext fun j ↦ ?_⟩; simp [Nat.lt_one_iff.mp (by simpa using hx j)]
  | succ m ih =>
    let a : Fin k → Fin p := fun j ↦ ⟨x j % p, Nat.mod_lt (x j) hp0⟩
    obtain ⟨w, hwlen, hweq⟩ := ih (x := fun j ↦ x j / p) fun j ↦
      Nat.div_lt_of_lt_mul (by simpa [pow_succ', Nat.mul_comm] using hx j)
    refine ⟨a :: w, by simp [hwlen], funext fun j ↦ ?_⟩
    rw [evalTupleWord_cons, congrFun hweq j, Nat.mod_add_div]

/-- Coordinate reindexing identity for `Nat.evalTupleWord`. -/
theorem evalTupleWord_map (p : ℕ) {k l : ℕ} (f : Fin l → Fin k)
    (w : List (Fin k → Fin p)) (i : Fin l) :
    evalTupleWord p (w.map (· ∘ f)) i = evalTupleWord p w (f i) := by
  rw [evalTupleWord_def, List.map_map]; rfl

@[simp, grind =] theorem evalTupleWord_append_replicate_zero (p : ℕ) [NeZero p] {k : ℕ}
    (w : List (Fin k → Fin p)) (m : ℕ) :
    evalTupleWord p (w ++ List.replicate m 0) = evalTupleWord p w := by
  funext j; rw [evalTupleWord_def, List.map_append, List.map_replicate]
  exact evalDigitsWord_append_replicate_zero p (w.map (· j)) m

/-- Canonical base-`p` digit word of `n : ℕ` with least-significant digit first. -/
def digitsWord (p n : ℕ) [NeZero p] : List (Fin p) := (Nat.digits p n).map (Fin.ofNat p)

/-- Definitional unfolding of `Nat.digitsWord`. -/
theorem digitsWord_def (p n : ℕ) [NeZero p] :
    digitsWord p n = (Nat.digits p n).map (Fin.ofNat p) := rfl

@[simp, grind =] theorem digitsWord_zero (p : ℕ) [NeZero p] : digitsWord p 0 = [] := by
  rw [digitsWord_def, Nat.digits_zero, List.map_nil]

/-- Evaluating the canonical base-`p` digit word (`2 ≤ p`) recovers `n`. -/
theorem evalDigitsWord_digitsWord {p : ℕ} [NeZero p] (hp : 2 ≤ p) (n : ℕ) :
    evalDigitsWord p (digitsWord p n) = n := by
  have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
  have hmap : ((Nat.digits p n).map (Fin.ofNat p)).map Fin.val = Nat.digits p n := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id (Nat.digits p n)]
    exact List.map_congr_left fun d hd ↦ by simp [Nat.mod_eq_of_lt (Nat.digits_lt_base hp1 hd)]
  rw [evalDigitsWord_def, digitsWord_def, hmap, Nat.ofDigits_digits]

/-- Length bound for `Nat.digitsWord p n` (`2 ≤ p`). -/
theorem length_digitsWord_le_iff {p : ℕ} [NeZero p] (hp : 2 ≤ p) (n m : ℕ) :
    (digitsWord p n).length ≤ m ↔ n < p ^ m := by
  rw [digitsWord_def, List.length_map, Nat.digits_length_le_iff (lt_of_lt_of_le (by decide) hp)]

/-- The language over `Fin k → Fin p` consisting of all base-`p` words decoding to a tuple in
`A : Set (Fin k → ℕ)`. -/
def buchiLanguage (p : ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) : Language (Fin k → Fin p) :=
  {w | evalTupleWord p w ∈ A}

/-- Definitional unfolding of `Nat.buchiLanguage`. -/
theorem buchiLanguage_def (p : ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) :
    buchiLanguage p A = {w | evalTupleWord p w ∈ A} := rfl

@[simp, grind =] theorem mem_buchiLanguage_iff (p : ℕ) {k : ℕ} (A : Set (Fin k → ℕ))
    (w : List (Fin k → Fin p)) : w ∈ buchiLanguage p A ↔ evalTupleWord p w ∈ A := Iff.rfl

@[simp] theorem buchiLanguage_compl (p : ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) :
    (buchiLanguage p A)ᶜ = buchiLanguage p Aᶜ := rfl

@[simp] theorem buchiLanguage_inter (p : ℕ) {k : ℕ} (A B : Set (Fin k → ℕ)) :
    buchiLanguage p A ⊓ buchiLanguage p B = buchiLanguage p (A ∩ B) := rfl

@[simp] theorem buchiLanguage_union (p : ℕ) {k : ℕ} (A B : Set (Fin k → ℕ)) :
    buchiLanguage p A + buchiLanguage p B = buchiLanguage p (A ∪ B) := rfl

/-- A relation `A : Set (Fin k → ℕ)` is `p`-recognizable if `Nat.buchiLanguage p A` is regular. -/
def IsPRecognizable (p : ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) : Prop := (buchiLanguage p A).IsRegular

/-- Definitional unfolding of `Nat.IsPRecognizable`. -/
theorem isPRecognizable_def (p : ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) :
    IsPRecognizable p A = (buchiLanguage p A).IsRegular := rfl

@[simp, grind =] theorem isPRecognizable_iff (p : ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) :
    IsPRecognizable p A ↔ (buchiLanguage p A).IsRegular := Iff.rfl

/-- `p`-recognizability is equivalent to acceptance of `Nat.buchiLanguage p A` by a finite-state
`NFA`. -/
theorem isPRecognizable_iff_exists_nfa (p : ℕ) {k : ℕ} (A : Set (Fin k → ℕ)) :
    IsPRecognizable p A ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : NFA (Fin k → Fin p) σ), M.accepts = buchiLanguage p A := by
  constructor
  · rintro ⟨σ, _, M, hM⟩; exact ⟨σ, inferInstance, M.toNFA, by simpa [DFA.toNFA_correct] using hM⟩
  · rintro ⟨σ, _, M, hM⟩
    exact Language.isRegular_iff.mpr
      ⟨Set σ, inferInstance, M.toDFA, by simpa [NFA.toDFA_correct] using hM⟩

end Nat

/-! ### 2. DFA Tools: Short Words, Projection, and Implication Product -/

namespace DFA

/-- Every nonempty language accepted by a finite-state `DFA` contains a word shorter than the
state count. -/
theorem exists_short_accepts {α σ : Type*} [Fintype σ] (M : DFA α σ) {w : List α}
    (hw : w ∈ M.accepts) : ∃ u ∈ M.accepts, u.length < Fintype.card σ := by
  suffices h : ∀ m : ℕ, ∀ v : List α, v.length = m → v ∈ M.accepts →
      ∃ u ∈ M.accepts, u.length < Fintype.card σ from h w.length w rfl hw
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hlen hv
    by_cases hlt : v.length < Fintype.card σ
    · exact ⟨v, hv, hlt⟩
    · obtain ⟨q, a, b, c, rfl, _, hbnil, ha, _, hc⟩ :=
        M.evalFrom_split (s := M.start) (not_lt.mp hlt) rfl
      have hlen_lt : (a ++ c).length < (a ++ b ++ c).length := by
        have hbpos : 0 < b.length := List.length_pos_iff.mpr hbnil
        simp [List.length_append]; omega
      have hac : a ++ c ∈ M.accepts := by
        rw [mem_accepts, eval, evalFrom_of_append, ha, hc]; exact hv
      exact ih (a ++ c).length (hlen ▸ hlen_lt) (a ++ c) rfl hac

private lemma mem_projectNFA_toDFA_accepts_iff {α α' β Q : Type*} (M : DFA α' Q)
    (g : α → β → α') (z : β → α') (N : NFA α Q)
    (hstep : ∀ q a, N.step q a = Set.range fun b ↦ M.step q (g a b))
    (hstart : N.start = {M.start})
    (haccept : N.accept = {q | ∃ d : List β, M.evalFrom q (d.map z) ∈ M.accept}) (w : List α) :
    w ∈ N.toDFA.accepts ↔
      ∃ ys d : List β, ys.length = w.length ∧
        M.eval (List.zipWith g w ys ++ d.map z) ∈ M.accept := by
  have heval : ∀ (q q' : Q) (u : List α), q' ∈ N.evalFrom {q} u ↔
      ∃ ys : List β, ys.length = u.length ∧ M.evalFrom q (List.zipWith g u ys) = q' := by
    intro q q' u
    induction u generalizing q with
    | nil =>
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, List.length_nil, List.length_eq_zero_iff]
      exact ⟨by rintro rfl; exact ⟨[], rfl, rfl⟩, by rintro ⟨ys, rfl, h⟩; exact h.symm⟩
    | cons a u ih =>
      rw [NFA.evalFrom_cons, NFA.stepSet_singleton, hstep, NFA.mem_evalFrom_iff_exists]
      constructor
      · rintro ⟨s, ⟨b, rfl⟩, hs⟩
        obtain ⟨ys, hlen, hq'⟩ := (ih (M.step q (g a b))).mp hs
        exact ⟨b :: ys, by simp [hlen], by simpa using hq'⟩
      · rintro ⟨ys, hlen, hq'⟩
        rcases ys with _ | ⟨b, ys⟩
        · simp at hlen
        · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          refine ⟨M.step q (g a b), ⟨b, rfl⟩, (ih _).mpr ⟨ys, hlen, ?_⟩⟩; simpa using hq'
  rw [NFA.toDFA_correct, NFA.mem_accepts, hstart, haccept]
  constructor
  · rintro ⟨q, ⟨d, hd⟩, hq⟩
    obtain ⟨ys, hlen, hqy⟩ := (heval M.start q w).mp hq
    exact ⟨ys, d, hlen, by simpa [eval, evalFrom_of_append, hqy] using hd⟩
  · rintro ⟨ys, d, hlen, hacc⟩
    refine ⟨M.eval (List.zipWith g w ys), ⟨d, ?_⟩, (heval M.start _ w).mpr ⟨ys, hlen, rfl⟩⟩
    simpa [eval, evalFrom_of_append] using hacc

/-- Nondeterministic finite automaton projecting away the final coordinate `Fin.last k` of a `DFA`
on `(k + 1)`-tuples of base-`p` digits, with trailing-zero reachability acceptance closure. -/
def projectLastNFA {p k : ℕ} {Q : Type*} (M : DFA (Fin (k + 1) → Fin p) Q) :
    NFA (Fin k → Fin p) Q where
  step q a := Set.range fun b : Fin p ↦ M.step q (Fin.snoc a b)
  start := {M.start}
  accept :=
    {q : Q | ∃ d : List (Fin p),
      M.evalFrom q (d.map fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b) ∈ M.accept}

/-- Characterization of `(projectLastNFA M).accept` when `[NeZero p]`. -/
theorem mem_projectLastNFA_accept_iff {p k : ℕ} [NeZero p] {Q : Type*}
    (M : DFA (Fin (k + 1) → Fin p) Q) (q : Q) :
    q ∈ (projectLastNFA M).accept ↔
      ∃ d : List (Fin p),
        M.evalFrom q (d.map (Fin.snoc (α := fun _ ↦ Fin p) (0 : Fin k → Fin p))) ∈ M.accept := by
  have hz : (fun b : Fin p ↦ Fin.snoc (fun _ : Fin k ↦ (⟨0, b.pos⟩ : Fin p)) b) =
      Fin.snoc (α := fun _ ↦ Fin p) (0 : Fin k → Fin p) := by funext b i; rfl
  change (∃ d : List (Fin p),
    M.evalFrom q (d.map fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b) ∈ M.accept) ↔ _
  rw [hz]

/-- Subset-construction `DFA` projecting away `Fin.last k` from a `DFA` over `(Fin (k + 1) → Fin p)`
with trailing-zero reachability acceptance closure. -/
def projectLast {p k : ℕ} {Q : Type*} (M : DFA (Fin (k + 1) → Fin p) Q) :
    DFA (Fin k → Fin p) (Set Q) := (projectLastNFA M).toDFA

/-- Definitional unfolding of `DFA.projectLast`. -/
theorem projectLast_def {p k : ℕ} {Q : Type*} (M : DFA (Fin (k + 1) → Fin p) Q) :
    M.projectLast = (projectLastNFA M).toDFA := rfl

private lemma zipWith_map_eval_eq {α β γ δ : Type*} (g : α → β → γ) (h : γ → δ) (f : α → δ)
    (hgf : ∀ a b, h (g a b) = f a) (w : List α) (ys : List β) (hlen : ys.length = w.length) :
    (List.zipWith g w ys).map h = w.map f := by
  induction w generalizing ys with
  | nil => simp
  | cons a w ih =>
    rcases ys with _ | ⟨b, ys⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; simp [hgf, ih ys hlen]

private lemma zipWith_map_snd_eq {α β γ δ : Type*} (g : α → β → γ) (h : γ → δ) (f : β → δ)
    (hgf : ∀ a b, h (g a b) = f b) (w : List α) (ys : List β) (hlen : ys.length = w.length) :
    (List.zipWith g w ys).map h = ys.map f := by
  induction w generalizing ys with
  | nil => rcases ys with _ | _ <;> simp_all
  | cons a w ih =>
    rcases ys with _ | ⟨b, ys⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; simp [hgf, ih ys hlen]

private lemma evalTupleWord_zipWith_snoc_append {p k : ℕ} [NeZero p]
    (w : List (Fin k → Fin p)) (ys d : List (Fin p)) (hlen : ys.length = w.length) :
    Nat.evalTupleWord p
        (List.zipWith (fun (a : Fin k → Fin p) (b : Fin p) ↦ Fin.snoc a b) w ys ++
          d.map fun (b : Fin p) ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b) =
      Fin.snoc (Nat.evalTupleWord p w) (Nat.evalDigitsWord p (ys ++ d)) := by
  let snoc₁ : (Fin k → Fin p) → Fin p → Fin (k + 1) → Fin p := fun a b ↦ Fin.snoc a b
  funext j
  cases j using Fin.lastCases with
  | last =>
    have hlast := zipWith_map_snd_eq snoc₁ (fun v ↦ v (Fin.last k)) id
      (fun a b ↦ by simp [snoc₁]) w ys hlen
    have hd : (d.map fun (b : Fin p) ↦
        (Fin.snoc (fun _ : Fin k ↦ (⟨0, b.pos⟩ : Fin p)) b : Fin (k + 1) → Fin p)).map
        (· (Fin.last k)) = d := by simp [Function.comp_def]
    rw [Fin.snoc_last, Nat.evalTupleWord_def, List.map_append, hlast, List.map_id, hd]
  | cast i =>
    have hcast := zipWith_map_eval_eq snoc₁ (fun v ↦ v i.castSucc) (fun a ↦ a i)
      (fun a b ↦ by simp [snoc₁]) w ys hlen
    have hd : (d.map fun (b : Fin p) ↦
        (Fin.snoc (fun _ : Fin k ↦ (⟨0, b.pos⟩ : Fin p)) b : Fin (k + 1) → Fin p)).map
        (· i.castSucc) = List.replicate d.length (0 : Fin p) := by
      induction d with
      | nil => rfl
      | cons b d ih => simp only [List.map_cons, Fin.snoc_castSucc, ih]; rfl
    rw [Fin.snoc_castSucc, Nat.evalTupleWord_def, List.map_append, hcast, hd,
      Nat.evalDigitsWord_append_replicate_zero]; rfl

/-- `DFA.projectLast` recognizes the existential projection `{x | ∃ y, Fin.snoc x y ∈ A}` whenever
`M` recognizes `Nat.buchiLanguage p A` (`2 ≤ p`). -/
theorem mem_projectLast_accepts_iff {p k : ℕ} {Q : Type*} (hp : 2 ≤ p)
    (M : DFA (Fin (k + 1) → Fin p) Q) (A : Set (Fin (k + 1) → ℕ))
    (hM : M.accepts = Nat.buchiLanguage p A) :
    M.projectLast.accepts = Nat.buchiLanguage p {x : Fin k → ℕ | ∃ y : ℕ, Fin.snoc x y ∈ A} := by
  let _ : NeZero p := ⟨by omega⟩
  ext w
  rw [projectLast_def, Nat.mem_buchiLanguage_iff,
    mem_projectNFA_toDFA_accepts_iff M (fun a b ↦ Fin.snoc a b)
      (fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b) (projectLastNFA M)
      (fun _ _ ↦ rfl) rfl rfl]
  constructor
  · rintro ⟨ys, d, hlen, hacc⟩
    have hw' : List.zipWith (fun (a : Fin k → Fin p) (b : Fin p) ↦ Fin.snoc a b) w ys ++
        d.map (fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b) ∈ M.accepts := hacc
    rw [hM, Nat.mem_buchiLanguage_iff, evalTupleWord_zipWith_snoc_append w ys d hlen] at hw'
    exact ⟨Nat.evalDigitsWord p (ys ++ d), hw'⟩
  · rintro ⟨y, hy⟩
    have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
    have hlt : y < p ^ (w.length + (Nat.digits p y).length) :=
      (Nat.lt_base_pow_length_digits (m := y) hp1).trans_le
        (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hp) (Nat.le_add_left _ _))
    obtain ⟨u, hulen, hueq⟩ := Nat.exists_evalDigitsWord_eq_of_lt_pow hp hlt
    refine ⟨u.take w.length, u.drop w.length, by simp [hulen], ?_⟩
    change List.zipWith (fun (a : Fin k → Fin p) (b : Fin p) ↦ Fin.snoc a b) w (u.take w.length) ++
      (u.drop w.length).map (fun b ↦ Fin.snoc (fun _ ↦ ⟨0, b.pos⟩) b) ∈ M.accepts
    rw [hM, Nat.mem_buchiLanguage_iff,
      evalTupleWord_zipWith_snoc_append w _ _ (by simp [hulen]), List.take_append_drop, hueq]
    exact hy

/-- Nondeterministic finite automaton projecting away the final two coordinates of a `DFA` on
`(k + 2)`-tuples of base-`p` digits, with trailing-zero reachability acceptance closure. -/
def projectLastTwoNFA {p k : ℕ} {Q : Type*} (M : DFA (Fin (k + 2) → Fin p) Q) :
    NFA (Fin k → Fin p) Q where
  step q a := Set.range fun b : Fin p × Fin p ↦ M.step q (Fin.snoc (Fin.snoc a b.1) b.2)
  start := {M.start}
  accept :=
    {q : Q | ∃ d : List (Fin p × Fin p),
      M.evalFrom q (d.map fun b ↦
        Fin.snoc (Fin.snoc (fun _ ↦ ⟨0, b.1.pos⟩) b.1) b.2) ∈ M.accept}

/-- Subset-construction `DFA` projecting away the final two coordinates from a `DFA` over
`Fin (k + 2) → Fin p` with trailing-zero reachability acceptance closure. -/
def projectLastTwo {p k : ℕ} {Q : Type*} (M : DFA (Fin (k + 2) → Fin p) Q) :
    DFA (Fin k → Fin p) (Set Q) := (projectLastTwoNFA M).toDFA

/-- Definitional unfolding of `DFA.projectLastTwo`. -/
theorem projectLastTwo_def {p k : ℕ} {Q : Type*} (M : DFA (Fin (k + 2) → Fin p) Q) :
    M.projectLastTwo = (projectLastTwoNFA M).toDFA := rfl

private lemma evalTupleWord_zipWith_snoc₂_append {p k : ℕ} [NeZero p]
    (w : List (Fin k → Fin p)) (ys d : List (Fin p × Fin p)) (hlen : ys.length = w.length) :
    Nat.evalTupleWord p
        (List.zipWith (fun (a : Fin k → Fin p) (b : Fin p × Fin p) ↦
            Fin.snoc (Fin.snoc a b.1) b.2) w ys ++
          d.map fun (b : Fin p × Fin p) ↦
            Fin.snoc (Fin.snoc (fun _ ↦ ⟨0, b.1.pos⟩) b.1) b.2) =
      Fin.snoc (Fin.snoc (Nat.evalTupleWord p w)
        (Nat.evalDigitsWord p (ys.map Prod.fst ++ d.map Prod.fst)))
        (Nat.evalDigitsWord p (ys.map Prod.snd ++ d.map Prod.snd)) := by
  let snoc₂ : (Fin k → Fin p) → Fin p × Fin p → Fin (k + 2) → Fin p :=
    fun a b ↦ Fin.snoc (Fin.snoc a b.1) b.2
  funext j
  cases j using Fin.lastCases with
  | last =>
    have hlast := zipWith_map_snd_eq snoc₂ (fun v ↦ v (Fin.last (k + 1))) Prod.snd
      (fun a b ↦ by simp [snoc₂]) w ys hlen
    have hd : (d.map fun (b : Fin p × Fin p) ↦
        (Fin.snoc (Fin.snoc (fun _ : Fin k ↦ (⟨0, b.1.pos⟩ : Fin p)) b.1) b.2 :
          Fin (k + 2) → Fin p)).map (· (Fin.last (k + 1))) = d.map Prod.snd := by
      simp [Function.comp_def]
    rw [Fin.snoc_last, Nat.evalTupleWord_def, List.map_append, hlast, hd]
  | cast j' =>
    rw [Fin.snoc_castSucc]
    cases j' using Fin.lastCases with
    | last =>
      have hmid := zipWith_map_snd_eq snoc₂ (fun v ↦ v (Fin.last k).castSucc) Prod.fst
        (fun a b ↦ by simp [snoc₂]) w ys hlen
      have hd : (d.map fun (b : Fin p × Fin p) ↦
          (Fin.snoc (Fin.snoc (fun _ : Fin k ↦ (⟨0, b.1.pos⟩ : Fin p)) b.1) b.2 :
            Fin (k + 2) → Fin p)).map (· (Fin.last k).castSucc) = d.map Prod.fst := by
        simp [Function.comp_def]
      rw [Fin.snoc_last, Nat.evalTupleWord_def, List.map_append, hmid, hd]
    | cast i =>
      have hcast := zipWith_map_eval_eq snoc₂ (fun v ↦ v i.castSucc.castSucc) (fun a ↦ a i)
        (fun a b ↦ by simp [snoc₂]) w ys hlen
      have hd : (d.map fun (b : Fin p × Fin p) ↦
          (Fin.snoc (Fin.snoc (fun _ : Fin k ↦ (⟨0, b.1.pos⟩ : Fin p)) b.1) b.2 :
            Fin (k + 2) → Fin p)).map (· i.castSucc.castSucc) =
          List.replicate d.length (0 : Fin p) := by
        induction d with
        | nil => rfl
        | cons b d ih => simp only [List.map_cons, Fin.snoc_castSucc, ih]; rfl
      rw [Fin.snoc_castSucc, Nat.evalTupleWord_def, List.map_append, hcast, hd,
        Nat.evalDigitsWord_append_replicate_zero]; rfl

/-- `DFA.projectLastTwo` recognizes `{x | ∃ y₁ y₂, Fin.snoc (Fin.snoc x y₁) y₂ ∈ A}` whenever `M`
recognizes `Nat.buchiLanguage p A` (`2 ≤ p`). -/
theorem mem_projectLastTwo_accepts_iff {p k : ℕ} {Q : Type*} (hp : 2 ≤ p)
    (M : DFA (Fin (k + 2) → Fin p) Q) (A : Set (Fin (k + 2) → ℕ))
    (hM : M.accepts = Nat.buchiLanguage p A) :
    M.projectLastTwo.accepts =
      Nat.buchiLanguage p {x : Fin k → ℕ | ∃ y₁ y₂ : ℕ, Fin.snoc (Fin.snoc x y₁) y₂ ∈ A} := by
  let _ : NeZero p := ⟨by omega⟩
  ext w
  rw [projectLastTwo_def, Nat.mem_buchiLanguage_iff,
    mem_projectNFA_toDFA_accepts_iff M
      (fun (a : Fin k → Fin p) (b : Fin p × Fin p) ↦ Fin.snoc (Fin.snoc a b.1) b.2)
      (fun b ↦ Fin.snoc (Fin.snoc (fun _ ↦ ⟨0, b.1.pos⟩) b.1) b.2)
      (projectLastTwoNFA M) (fun _ _ ↦ rfl) rfl rfl]
  constructor
  · rintro ⟨ys, d, hlen, hacc⟩
    have hw' : List.zipWith (fun (a : Fin k → Fin p) (b : Fin p × Fin p) ↦
          Fin.snoc (Fin.snoc a b.1) b.2) w ys ++
        d.map (fun b ↦ Fin.snoc (Fin.snoc (fun _ ↦ ⟨0, b.1.pos⟩) b.1) b.2) ∈ M.accepts := hacc
    rw [hM, Nat.mem_buchiLanguage_iff, evalTupleWord_zipWith_snoc₂_append w ys d hlen] at hw'
    exact ⟨_, _, hw'⟩
  · rintro ⟨y₁, y₂, hy⟩
    have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
    let m := w.length + max (Nat.digits p y₁).length (Nat.digits p y₂).length
    obtain ⟨u₁, hu₁len, hu₁eq⟩ := Nat.exists_evalDigitsWord_eq_of_lt_pow hp
      ((Nat.lt_base_pow_length_digits (m := y₁) hp1).trans_le
        (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hp) (by omega : _ ≤ m)))
    obtain ⟨u₂, hu₂len, hu₂eq⟩ := Nat.exists_evalDigitsWord_eq_of_lt_pow hp
      ((Nat.lt_base_pow_length_digits (m := y₂) hp1).trans_le
        (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hp) (by omega : _ ≤ m)))
    let u := u₁.zip u₂
    have hulen : u.length = m := by simp [u, hu₁len, hu₂len]
    refine ⟨u.take w.length, u.drop w.length, by simp [hulen, m], ?_⟩
    change List.zipWith (fun (a : Fin k → Fin p) (b : Fin p × Fin p) ↦
        Fin.snoc (Fin.snoc a b.1) b.2) w (u.take w.length) ++
      (u.drop w.length).map (fun b ↦ Fin.snoc (Fin.snoc (fun _ ↦ ⟨0, b.1.pos⟩) b.1) b.2) ∈
      M.accepts
    rw [hM, Nat.mem_buchiLanguage_iff,
      evalTupleWord_zipWith_snoc₂_append w _ _ (by simp [hulen, m]),
      ← List.map_append, ← List.map_append, List.take_append_drop,
      List.map_fst_zip (by omega), List.map_snd_zip (by omega), hu₁eq, hu₂eq]
    exact hy

/-- Synchronous implication product `DFA` accepting `{w | w ∈ M₁.accepts → w ∈ M₂.accepts}`. -/
def impProd {α Q₁ Q₂ : Type*} (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) : DFA α (Q₁ × Q₂) :=
  M₁.prod M₂ {s | s.1 ∈ M₁.accept → s.2 ∈ M₂.accept}

/-- Definitional unfolding of `DFA.impProd`. -/
theorem impProd_def {α Q₁ Q₂ : Type*} (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) :
    M₁.impProd M₂ = M₁.prod M₂ {s | s.1 ∈ M₁.accept → s.2 ∈ M₂.accept} := rfl

/-- `M₁.impProd M₂` accepts `{w | w ∈ M₁.accepts → w ∈ M₂.accepts}`. -/
@[simp, grind =] theorem impProd_accepts {α Q₁ Q₂ : Type*} (M₁ : DFA α Q₁) (M₂ : DFA α Q₂) :
    (M₁.impProd M₂).accepts = {w | w ∈ M₁.accepts → w ∈ M₂.accepts} := by
  ext w; rw [impProd_def, DFA.mem_prod_accepts_iff]; rfl

end DFA

/-! ### 3. Explicit At-Most-3-State Atomic DFAs -/

namespace FirstOrder.Buchi

private lemma mod_eq_of_add_mul_eq {p a b x y : ℕ} (ha : a < p) (hb : b < p)
    (h : a + p * x = b + p * y) : a = b := by
  have hmod := congrArg (· % p) h
  simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod

/-- Two-state `DFA` recognizing `v 0 = v 1` in base `p`. -/
def eqDFA (p : ℕ) : DFA (Fin 2 → Fin p) (Fin 2) where
  step q a := if q = 0 ∧ (a 0).val = (a 1).val then 0 else 1
  start := 0
  accept := {0}

private lemma eqDFA_evalFrom_one (p : ℕ) (w : List (Fin 2 → Fin p)) :
    (eqDFA p).evalFrom 1 w = 1 := by
  induction w with | nil => rfl | cons a w ih => rw [DFA.evalFrom_cons]; exact ih

/-- `eqDFA p` (`2 ≤ p`) recognizes `Nat.buchiLanguage p {v | v 0 = v 1}`. -/
theorem eqDFA_accepts {p : ℕ} (hp : 2 ≤ p) :
    (eqDFA p).accepts = Nat.buchiLanguage p {v : Fin 2 → ℕ | v 0 = v 1} := by
  ext w
  suffices h : ∀ u : List (Fin 2 → Fin p),
      (eqDFA p).evalFrom 0 u = 0 ↔ Nat.evalTupleWord p u 0 = Nat.evalTupleWord p u 1 from h w
  intro u; induction u with
  | nil => simp
  | cons a u ih =>
    rw [DFA.evalFrom_cons, Nat.evalTupleWord_cons, Nat.evalTupleWord_cons]
    by_cases h : (a 0).val = (a 1).val
    · have hst : (eqDFA p).step 0 a = 0 := by simp [eqDFA, h]
      rw [hst, ih, h, add_right_inj, Nat.mul_left_cancel_iff (by omega : 0 < p)]
    · have hst : (eqDFA p).step 0 a = 1 := by simp [eqDFA, h]
      rw [hst, eqDFA_evalFrom_one]
      exact ⟨fun hc ↦ absurd hc (by decide),
        fun heq ↦ absurd (mod_eq_of_add_mul_eq (a 0).isLt (a 1).isLt heq) h⟩

/-- Two-state `DFA` recognizing `v 0 = 0` in base `p`. -/
def zeroDFA (p : ℕ) : DFA (Fin 1 → Fin p) (Fin 2) where
  step q a := if q = 0 ∧ (a 0).val = 0 then 0 else 1
  start := 0
  accept := {0}

private lemma zeroDFA_evalFrom_one (p : ℕ) (w : List (Fin 1 → Fin p)) :
    (zeroDFA p).evalFrom 1 w = 1 := by
  induction w with | nil => rfl | cons a w ih => rw [DFA.evalFrom_cons]; exact ih

/-- `zeroDFA p` (`2 ≤ p`) recognizes `Nat.buchiLanguage p {v | v 0 = 0}`. -/
theorem zeroDFA_accepts {p : ℕ} (hp : 2 ≤ p) :
    (zeroDFA p).accepts = Nat.buchiLanguage p {v : Fin 1 → ℕ | v 0 = 0} := by
  ext w
  suffices h : ∀ u : List (Fin 1 → Fin p),
      (zeroDFA p).evalFrom 0 u = 0 ↔ Nat.evalTupleWord p u 0 = 0 from h w
  intro u; induction u with
  | nil => simp
  | cons a u ih =>
    rw [DFA.evalFrom_cons, Nat.evalTupleWord_cons]
    by_cases h : (a 0).val = 0
    · have hst : (zeroDFA p).step 0 a = 0 := by simp [zeroDFA, h]
      rw [hst, ih, h, zero_add, Nat.mul_eq_zero, or_iff_right (by omega : p ≠ 0)]
    · have hst : (zeroDFA p).step 0 a = 1 := by simp [zeroDFA, h]
      rw [hst, zeroDFA_evalFrom_one]; exact ⟨fun hc ↦ absurd hc (by decide), fun heq ↦ by omega⟩

/-- Three-state `DFA` recognizing `v 0 + 1 = v 1` in base `p`. States: `0` = sink, `1` = carry `1`,
`2` = carry `0`. -/
def succDFA (p : ℕ) : DFA (Fin 2 → Fin p) (Fin 3) where
  step q a :=
    let d₀ := (a 0).val; let d₁ := (a 1).val
    match q with
    | 0 => 0
    | 1 => if d₀ + 1 = d₁ then 2 else if d₀ + 1 = p ∧ d₁ = 0 then 1 else 0
    | 2 => if d₀ = d₁ then 2 else 0
  start := 1
  accept := {2}

private lemma succDFA_evalFrom_zero (p : ℕ) (w : List (Fin 2 → Fin p)) :
    (succDFA p).evalFrom 0 w = 0 := by
  induction w with | nil => rfl | cons a w ih => rw [DFA.evalFrom_cons]; exact ih

/-- `succDFA p` (`2 ≤ p`) recognizes `Nat.buchiLanguage p {v | v 0 + 1 = v 1}`. -/
theorem succDFA_accepts {p : ℕ} (hp : 2 ≤ p) :
    (succDFA p).accepts = Nat.buchiLanguage p {v : Fin 2 → ℕ | v 0 + 1 = v 1} := by
  have hinv : ∀ u : List (Fin 2 → Fin p),
      ((succDFA p).evalFrom 1 u = 2 ↔ Nat.evalTupleWord p u 0 + 1 = Nat.evalTupleWord p u 1) ∧
      ((succDFA p).evalFrom 2 u = 2 ↔ Nat.evalTupleWord p u 0 = Nat.evalTupleWord p u 1) := by
    intro u; induction u with
    | nil => simp
    | cons a u ih =>
      have ha0 : (a 0).val < p := (a 0).isLt
      have ha1 : (a 1).val < p := (a 1).isLt
      have hp0 : p ≠ 0 := by omega
      refine ⟨?_, ?_⟩
      · rw [DFA.evalFrom_cons, Nat.evalTupleWord_cons, Nat.evalTupleWord_cons]
        by_cases h1 : (a 0).val + 1 = (a 1).val
        · have hs : (succDFA p).step 1 a = 2 := by simp [succDFA, h1]
          rw [hs, ih.2]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
        · by_cases h2 : (a 0).val + 1 = p ∧ (a 1).val = 0
          · have hs : (succDFA p).step 1 a = 1 := by simp [succDFA, h2, hp0]
            rw [hs, ih.1]
            refine ⟨fun h ↦ by nlinarith [h2.1, h2.2], fun h ↦ ?_⟩
            exact Nat.eq_of_mul_eq_mul_left (by omega)
              (by nlinarith [h2.1, h2.2] : p * (Nat.evalTupleWord p u 0 + 1) =
                p * Nat.evalTupleWord p u 1)
          · have hs : (succDFA p).step 1 a = 0 := by simp [succDFA, h1, h2]
            rw [hs, succDFA_evalFrom_zero]
            refine ⟨fun hc ↦ absurd hc (by decide), fun heq ↦ False.elim ?_⟩
            have hmod := congrArg (· % p) heq
            have hlhs : ((a 0).val + p * Nat.evalTupleWord p u 0 + 1) % p =
                ((a 0).val + 1) % p := by rw [add_right_comm, Nat.add_mul_mod_self_left]
            rw [hlhs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1] at hmod
            rcases lt_or_eq_of_le (Nat.succ_le_of_lt ha0) with hlt | heqp
            · rw [Nat.mod_eq_of_lt hlt] at hmod; exact h1 hmod
            · have heqp' : (a 0).val + 1 = p := by omega
              rw [heqp', Nat.mod_self] at hmod; exact h2 ⟨heqp', hmod.symm⟩
      · rw [DFA.evalFrom_cons, Nat.evalTupleWord_cons, Nat.evalTupleWord_cons]
        by_cases h : (a 0).val = (a 1).val
        · have hs : (succDFA p).step 2 a = 2 := by simp [succDFA, h]
          rw [hs, ih.2, h, add_right_inj, Nat.mul_left_cancel_iff (by omega : 0 < p)]
        · have hs : (succDFA p).step 2 a = 0 := by simp [succDFA, h]
          rw [hs, succDFA_evalFrom_zero]
          exact ⟨fun hc ↦ absurd hc (by decide),
            fun heq ↦ absurd (mod_eq_of_add_mul_eq ha0 ha1 heq) h⟩
  ext w; exact (hinv w).1

/-- Three-state `DFA` recognizing `v 0 + v 1 = v 2` in base `p`. States: `0` = carry `0`,
`1` = carry `1`, `2` = sink. -/
def addDFA (p : ℕ) : DFA (Fin 3 → Fin p) (Fin 3) where
  step q a :=
    let d₀ := (a 0).val; let d₁ := (a 1).val; let d₂ := (a 2).val
    match q with
    | 0 => if d₀ + d₁ = d₂ then 0 else if d₀ + d₁ = d₂ + p then 1 else 2
    | 1 => if d₀ + d₁ + 1 = d₂ then 0 else if d₀ + d₁ + 1 = d₂ + p then 1 else 2
    | 2 => 2
  start := 0
  accept := {0}

private lemma addDFA_evalFrom_two (p : ℕ) (w : List (Fin 3 → Fin p)) :
    (addDFA p).evalFrom 2 w = 2 := by
  induction w with | nil => rfl | cons a w ih => rw [DFA.evalFrom_cons]; exact ih

private lemma addDFA_step_aux {p x y z d s : ℕ} {w : List (Fin 3 → Fin p)}
    (hp : 2 ≤ p) (hd : d < p) (hs : s < 2 * p)
    (h0 : (addDFA p).evalFrom 0 w = 0 ↔ x + y = z)
    (h1 : (addDFA p).evalFrom 1 w = 0 ↔ x + y + 1 = z) :
    (addDFA p).evalFrom
        (if s = d then (0 : Fin 3) else if s = d + p then 1 else 2) w = 0 ↔
      s + p * (x + y) = d + p * z := by
  have hp0 : 0 < p := by omega
  split_ifs with ha hb
  · rw [h0, ha]; exact ⟨fun h ↦ by nlinarith, fun h ↦ Nat.eq_of_mul_eq_mul_left hp0 (by nlinarith)⟩
  · rw [h1, hb]; exact ⟨fun h ↦ by nlinarith, fun h ↦ Nat.eq_of_mul_eq_mul_left hp0 (by nlinarith)⟩
  · rw [addDFA_evalFrom_two]
    refine ⟨fun hc ↦ absurd hc (by decide), fun heq ↦ False.elim ?_⟩
    rcases lt_or_ge s p with hlt | hge
    · exact ha (mod_eq_of_add_mul_eq hlt hd heq)
    · have hmod := congrArg (· % p) heq
      have hsmod : s % p = s - p := by
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, hsmod] at hmod
      omega

/-- `addDFA p` (`2 ≤ p`) recognizes `Nat.buchiLanguage p {v | v 0 + v 1 = v 2}`. -/
theorem addDFA_accepts {p : ℕ} (hp : 2 ≤ p) :
    (addDFA p).accepts = Nat.buchiLanguage p {v : Fin 3 → ℕ | v 0 + v 1 = v 2} := by
  have hinv : ∀ u : List (Fin 3 → Fin p),
      ((addDFA p).evalFrom 0 u = 0 ↔
        Nat.evalTupleWord p u 0 + Nat.evalTupleWord p u 1 = Nat.evalTupleWord p u 2) ∧
      ((addDFA p).evalFrom 1 u = 0 ↔
        Nat.evalTupleWord p u 0 + Nat.evalTupleWord p u 1 + 1 = Nat.evalTupleWord p u 2) := by
    intro u; induction u with
    | nil => simp
    | cons a u ih =>
      have ha0 : (a 0).val < p := (a 0).isLt
      have ha1 : (a 1).val < p := (a 1).isLt
      have ha2 : (a 2).val < p := (a 2).isLt
      refine ⟨?_, ?_⟩ <;>
        rw [DFA.evalFrom_cons, Nat.evalTupleWord_cons, Nat.evalTupleWord_cons,
          Nat.evalTupleWord_cons]
      · have hst : (addDFA p).step 0 a = if (a 0).val + (a 1).val = (a 2).val then 0
            else if (a 0).val + (a 1).val = (a 2).val + p then 1 else 2 := rfl
        have hrew : (a 0).val + p * Nat.evalTupleWord p u 0 +
            ((a 1).val + p * Nat.evalTupleWord p u 1) = (a 0).val + (a 1).val +
            p * (Nat.evalTupleWord p u 0 + Nat.evalTupleWord p u 1) := by ring
        rw [hst, hrew]; exact addDFA_step_aux hp ha2 (by omega) ih.1 ih.2
      · have hst : (addDFA p).step 1 a = if (a 0).val + (a 1).val + 1 = (a 2).val then 0
            else if (a 0).val + (a 1).val + 1 = (a 2).val + p then 1 else 2 := rfl
        have hrew : (a 0).val + p * Nat.evalTupleWord p u 0 +
            ((a 1).val + p * Nat.evalTupleWord p u 1) + 1 = (a 0).val + (a 1).val + 1 +
            p * (Nat.evalTupleWord p u 0 + Nat.evalTupleWord p u 1) := by ring
        rw [hst, hrew]; exact addDFA_step_aux hp ha2 (by omega) ih.1 ih.2
  ext w; exact (hinv w).1

/-- Three-state `DFA` recognizing `Nat.powVal p (v 0) = v 1` in base `p`. States: `0` = shared
least-significant zeros so far, `1` = nonzero `v 0` digit paired with `1` seen (remaining `v 1`
digits must be `0`), `2` = sink. -/
def vpDFA (p : ℕ) : DFA (Fin 2 → Fin p) (Fin 3) where
  step q a :=
    let d₀ := (a 0).val; let d₁ := (a 1).val
    match q with
    | 0 => if d₀ = 0 ∧ d₁ = 0 then 0 else if d₀ ≠ 0 ∧ d₁ = 1 then 1 else 2
    | 1 => if d₁ = 0 then 1 else 2
    | 2 => 2
  start := 0
  accept := {0, 1}

private lemma vpDFA_evalFrom_two (p : ℕ) (w : List (Fin 2 → Fin p)) :
    (vpDFA p).evalFrom 2 w = 2 := by
  induction w with | nil => rfl | cons a w ih => rw [DFA.evalFrom_cons]; exact ih

/-- `vpDFA p` (`2 ≤ p`) recognizes `Nat.buchiLanguage p {v | Nat.powVal p (v 0) = v 1}`. -/
theorem vpDFA_accepts {p : ℕ} (hp : 2 ≤ p) :
    (vpDFA p).accepts = Nat.buchiLanguage p {v : Fin 2 → ℕ | Nat.powVal p (v 0) = v 1} := by
  have hinv : ∀ u : List (Fin 2 → Fin p),
      ((vpDFA p).evalFrom 0 u ∈ ({0, 1} : Set (Fin 3)) ↔
        Nat.powVal p (Nat.evalTupleWord p u 0) = Nat.evalTupleWord p u 1) ∧
      ((vpDFA p).evalFrom 1 u ∈ ({0, 1} : Set (Fin 3)) ↔ Nat.evalTupleWord p u 1 = 0) := by
    intro u; induction u with
    | nil => simp
    | cons a u ih =>
      have ha0 : (a 0).val < p := (a 0).isLt
      have ha1 : (a 1).val < p := (a 1).isLt
      have hp0 : p ≠ 0 := by omega
      refine ⟨?_, ?_⟩
      · rw [DFA.evalFrom_cons, Nat.evalTupleWord_cons, Nat.evalTupleWord_cons]
        by_cases h00 : (a 0).val = 0 ∧ (a 1).val = 0
        · have hs : (vpDFA p).step 0 a = 0 := by simp [vpDFA, h00]
          rw [hs, ih.1, h00.1, h00.2, zero_add, zero_add, Nat.powVal_mul_left hp,
            Nat.mul_left_cancel_iff (by omega : 0 < p)]
        · by_cases h11 : (a 0).val ≠ 0 ∧ (a 1).val = 1
          · have hs : (vpDFA p).step 0 a = 1 := by simp [vpDFA, h11]
            rw [hs, ih.2, h11.2, add_comm (a 0).val,
              Nat.powVal_mul_add_of_lt hp _ (Nat.pos_of_ne_zero h11.1) ha0, eq_comm,
              Nat.left_eq_add, Nat.mul_eq_zero, or_iff_right hp0, eq_comm]
          · have hs : (vpDFA p).step 0 a = 2 := by simp [vpDFA, h00, h11]
            rw [hs, vpDFA_evalFrom_two]
            refine ⟨by rintro (hc | hc) <;> exact absurd hc (by decide), fun heq ↦ False.elim ?_⟩
            by_cases hd0 : (a 0).val = 0
            · rw [hd0, zero_add, Nat.powVal_mul_left hp] at heq
              exact h00 ⟨hd0, (mod_eq_of_add_mul_eq (by omega) ha1
                (by simpa using heq : 0 + p * _ = _)).symm⟩
            · rw [add_comm (a 0).val,
                Nat.powVal_mul_add_of_lt hp _ (Nat.pos_of_ne_zero hd0) ha0] at heq
              exact h11 ⟨hd0, (mod_eq_of_add_mul_eq (by omega) ha1
                (by simpa using heq : 1 + p * 0 = _)).symm⟩
      · rw [DFA.evalFrom_cons, Nat.evalTupleWord_cons]
        by_cases h : (a 1).val = 0
        · have hs : (vpDFA p).step 1 a = 1 := by simp [vpDFA, h]
          rw [hs, ih.2, h, zero_add, Nat.mul_eq_zero, or_iff_right hp0]
        · have hs : (vpDFA p).step 1 a = 2 := by simp [vpDFA, h]
          rw [hs, vpDFA_evalFrom_two]
          exact ⟨by rintro (hc | hc) <;> exact absurd hc (by decide), fun heq ↦ by omega⟩
  ext w; exact (hinv w).1

end FirstOrder.Buchi

/-! ### 4. Effective Formula DFA and Iterated-Exponential Bounds -/

namespace FirstOrder.Buchi

private lemma eight_le_two_pow_iterate {m : ℕ} (hm : 1 ≤ m) : 8 ≤ (2 ^ ·)^[m] 3 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [Function.iterate_succ_apply']; exact ih.trans (Nat.lt_pow_self (by decide : 1 < 2)).le

private lemma two_five_six_le_two_pow_iterate {m : ℕ} (hm : 2 ≤ m) : 256 ≤ (2 ^ ·)^[m] 3 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [Function.iterate_succ_apply']; exact ih.trans (Nat.lt_pow_self (by decide : 1 < 2)).le

private lemma two_pow_iterate_mono {m n : ℕ} (h : m ≤ n) :
    (2 ^ ·)^[m] 3 ≤ (2 ^ ·)^[n] 3 := by
  refine monotone_nat_of_le_succ (f := fun k ↦ (2 ^ ·)^[k] 3) (fun k ↦ ?_) h
  rw [Function.iterate_succ_apply']; exact (Nat.lt_pow_self (by decide : 1 < 2)).le

private lemma sq_le_two_pow_of_four_le {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : 2 * m + 1 ≤ m * m := by nlinarith
    calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih (hstep.trans ih)
      _ = 2 ^ (m + 1) := by rw [pow_succ', two_mul]

private lemma sixteen_mul_le_two_pow_iterate_add {q₁ q₂ s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hq₁ : 4 * q₁ ≤ (2 ^ ·)^[s₁] 3) (hq₂ : 4 * q₂ ≤ (2 ^ ·)^[s₂] 3) :
    16 * (q₁ * q₂) ≤ (2 ^ ·)^[s₁ + s₂] 3 := by
  rcases le_total s₁ s₂ with hle | hle
  · have hm : 8 ≤ (2 ^ ·)^[s₂] 3 := eight_le_two_pow_iterate hs₂
    calc 16 * (q₁ * q₂) = (4 * q₁) * (4 * q₂) := by ring
      _ ≤ (2 ^ ·)^[s₂] 3 * (2 ^ ·)^[s₂] 3 :=
        Nat.mul_le_mul (hq₁.trans (two_pow_iterate_mono hle)) hq₂
      _ ≤ 2 ^ ((2 ^ ·)^[s₂] 3) := sq_le_two_pow_of_four_le (by omega)
      _ = (2 ^ ·)^[s₂ + 1] 3 := (Function.iterate_succ_apply' _ s₂ 3).symm
      _ ≤ (2 ^ ·)^[s₁ + s₂] 3 := two_pow_iterate_mono (by omega)
  · have hm : 8 ≤ (2 ^ ·)^[s₁] 3 := eight_le_two_pow_iterate hs₁
    calc 16 * (q₁ * q₂) = (4 * q₁) * (4 * q₂) := by ring
      _ ≤ (2 ^ ·)^[s₁] 3 * (2 ^ ·)^[s₁] 3 :=
        Nat.mul_le_mul hq₁ (hq₂.trans (two_pow_iterate_mono hle))
      _ ≤ 2 ^ ((2 ^ ·)^[s₁] 3) := sq_le_two_pow_of_four_le (by omega)
      _ = (2 ^ ·)^[s₁ + 1] 3 := (Function.iterate_succ_apply' _ s₁ 3).symm
      _ ≤ (2 ^ ·)^[s₁ + s₂] 3 := two_pow_iterate_mono (by omega)

private lemma four_mul_le_two_pow_iterate_add {q₁ q₂ s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hq₁ : 4 * q₁ ≤ (2 ^ ·)^[s₁] 3) (hq₂ : 4 * q₂ ≤ (2 ^ ·)^[s₂] 3) :
    4 * (q₁ * q₂) ≤ (2 ^ ·)^[s₁ + s₂] 3 :=
  (by omega : 4 * (q₁ * q₂) ≤ 16 * (q₁ * q₂)).trans
    (sixteen_mul_le_two_pow_iterate_add hs₁ hs₂ hq₁ hq₂)

private lemma four_mul_two_pow_of_le_sub_two {q s : ℕ} (hexp : q + 2 ≤ (2 ^ ·)^[s] 3) :
    4 * 2 ^ q ≤ (2 ^ ·)^[s + 1] 3 := by
  calc 4 * 2 ^ q = 2 ^ (q + 2) := by rw [pow_add]; norm_num; ring
    _ ≤ 2 ^ ((2 ^ ·)^[s] 3) := Nat.pow_le_pow_right (by decide) hexp
    _ = (2 ^ ·)^[s + 1] 3 := (Function.iterate_succ_apply' _ s 3).symm

private lemma four_mul_two_pow_le_two_pow_iterate_succ {q s : ℕ}
    (hs : 1 ≤ s) (hq : 4 * q ≤ (2 ^ ·)^[s] 3) :
    4 * 2 ^ q ≤ (2 ^ ·)^[s + 1] 3 :=
  have h8 := eight_le_two_pow_iterate hs
  four_mul_two_pow_of_le_sub_two (by omega)

/-- State type of the `DFA` recognizing the graph of a Büchi term `t` over `Empty ⊕ Fin k`. -/
def termDFAStates (p k : ℕ) : Language.buchi.Term (Empty ⊕ Fin k) → Type
  | .var (.inl e) => e.elim
  | .var (.inr _) => Fin 2
  | .func .zero _ => Fin 2
  | .func .succ ts => Set (termDFAStates p k (ts 0) × Fin 3)
  | .func .vp ts => Set (termDFAStates p k (ts 0) × Fin 3)
  | .func .add ts => Set (termDFAStates p k (ts 0) × termDFAStates p k (ts 1) × Fin 3)

/-- Finiteness instance for `termDFAStates p k t`. -/
instance instFintypeTermDFAStates (p k : ℕ) :
    ∀ t : Language.buchi.Term (Empty ⊕ Fin k), Fintype (termDFAStates p k t)
  | .var (.inl e) => e.elim
  | .var (.inr _) => inferInstanceAs (Fintype (Fin 2))
  | .func .zero _ => inferInstanceAs (Fintype (Fin 2))
  | .func .succ ts => let _ := instFintypeTermDFAStates p k (ts 0); Set.fintype
  | .func .vp ts => let _ := instFintypeTermDFAStates p k (ts 0); Set.fintype
  | .func .add ts =>
    let _ := instFintypeTermDFAStates p k (ts 0)
    let _ := instFintypeTermDFAStates p k (ts 1)
    Set.fintype

/-- Unary composition of a term `DFA` with a `Fin 3`-state unary operation `DFA`. -/
def unaryTermDFA {p k : ℕ} {Q : Type} (M₀ : DFA (Fin (k + 1) → Fin p) Q)
    (Mop : DFA (Fin 2 → Fin p) (Fin 3)) :
    DFA (Fin (k + 1) → Fin p) (Set (Q × Fin 3)) :=
  let m0 := M₀.comap (fun a : Fin (k + 2) → Fin p ↦
    Fin.snoc (fun i : Fin k ↦ a i.castSucc.castSucc) (a (Fin.last (k + 1))))
  let m1 := Mop.comap (fun a : Fin (k + 2) → Fin p ↦
    ![a (Fin.last (k + 1)), a (Fin.last k).castSucc])
  (m0.prodInter m1).projectLast

/-- Effective `DFA` recognizing the base-`p` graph of `t : Language.buchi.Term (Empty ⊕ Fin k)`. -/
def termDFA (p k : ℕ) :
    ∀ t : Language.buchi.Term (Empty ⊕ Fin k), DFA (Fin (k + 1) → Fin p) (termDFAStates p k t)
  | .var (.inl e) => e.elim
  | .var (.inr j) => (eqDFA p).comap (fun a ↦ ![a j.castSucc, a (Fin.last k)])
  | .func .zero _ => (zeroDFA p).comap (fun a ↦ ![a (Fin.last k)])
  | .func .succ ts => unaryTermDFA (termDFA p k (ts 0)) (succDFA p)
  | .func .vp ts => unaryTermDFA (termDFA p k (ts 0)) (vpDFA p)
  | .func .add ts =>
    let m0 := (termDFA p k (ts 0)).comap (fun a : Fin (k + 3) → Fin p ↦
      Fin.snoc (fun i : Fin k ↦ a i.castSucc.castSucc.castSucc) (a (Fin.last (k + 1)).castSucc))
    let m1 := (termDFA p k (ts 1)).comap (fun a : Fin (k + 3) → Fin p ↦
      Fin.snoc (fun i : Fin k ↦ a i.castSucc.castSucc.castSucc) (a (Fin.last (k + 2))))
    let madd := (addDFA p).comap (fun a : Fin (k + 3) → Fin p ↦
      ![a (Fin.last (k + 1)).castSucc, a (Fin.last (k + 2)), a (Fin.last k).castSucc.castSucc])
    (m0.prodInter (m1.prodInter madd)).projectLastTwo

private lemma accepts_comap_buchiLanguage {p k l : ℕ} {Q : Type*} (M : DFA (Fin l → Fin p) Q)
    (A : Set (Fin l → ℕ)) (hM : M.accepts = Nat.buchiLanguage p A) (f : Fin l → Fin k) :
    (M.comap (fun a : Fin k → Fin p ↦ fun i ↦ a (f i))).accepts =
      Nat.buchiLanguage p {v : Fin k → ℕ | (fun i ↦ v (f i)) ∈ A} := by
  ext w; rw [DFA.accepts_comap]
  change w.map (fun a i ↦ a (f i)) ∈ M.accepts ↔ _
  rw [hM, Nat.mem_buchiLanguage_iff, Nat.mem_buchiLanguage_iff]
  have hev : Nat.evalTupleWord p (w.map (fun a i ↦ a (f i))) =
      fun i ↦ Nat.evalTupleWord p w (f i) := funext fun i ↦ Nat.evalTupleWord_map p f w i
  rw [hev]; rfl

private lemma accepts_comap_snoc {p k l : ℕ} {Q : Type*} (M : DFA (Fin (k + 1) → Fin p) Q)
    (t : Language.buchi.Term (Empty ⊕ Fin k))
    (hM : M.accepts = Nat.buchiLanguage p {v : Fin (k + 1) → ℕ |
      @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
        (Sum.elim Empty.elim (Fin.init v)) t = v (Fin.last k)})
    (g : Fin k → Fin l) (r : Fin l) :
    (M.comap (fun a : Fin l → Fin p ↦ Fin.snoc (fun i ↦ a (g i)) (a r))).accepts =
      Nat.buchiLanguage p {v : Fin l → ℕ |
        @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
          (Sum.elim Empty.elim (fun i ↦ v (g i))) t = v r} := by
  let f : Fin (k + 1) → Fin l := Fin.snoc g r
  have hf : (fun (a : Fin l → Fin p) ↦ Fin.snoc (fun i ↦ a (g i)) (a r)) =
      (fun a i ↦ a (f i)) := by funext a i; cases i using Fin.lastCases <;> simp [f]
  rw [hf, accepts_comap_buchiLanguage _ _ hM]; congr 1; ext v
  have hinit : Fin.init (fun i : Fin (k + 1) ↦ v (f i)) = fun i : Fin k ↦ v (g i) := by
    funext i; simp [Fin.init, f]
  simp [hinit, f]

private lemma term_realize_func_zero {α : Type*} (p : ℕ) (v : α → ℕ)
    (ts : Fin 0 → Language.buchi.Term α) :
    @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) α v
      (.func (zeroFunc : Language.buchi.Functions 0) ts) = 0 := by
  rw [@Language.Term.realize_func Language.buchi ℕ (buchiStructureNat p),
    @funMap_zero ℕ (buchiStructureNat p), buchiZero_buchiStructureNat]

private lemma term_realize_func_add {α : Type*} (p : ℕ) (v : α → ℕ)
    (ts : Fin 2 → Language.buchi.Term α) :
    @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) α v
      (.func (addFunc : Language.buchi.Functions 2) ts) =
      @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) α v (ts 0) +
        @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) α v (ts 1) := by
  rw [@Language.Term.realize_func Language.buchi ℕ (buchiStructureNat p),
    @funMap_add ℕ (buchiStructureNat p), buchiAdd_buchiStructureNat]

private lemma unaryTermDFA_accepts {p k : ℕ} (hp : 2 ≤ p) {Q : Type}
    (M₀ : DFA (Fin (k + 1) → Fin p) Q) (Mop : DFA (Fin 2 → Fin p) (Fin 3))
    (t₀ : Language.buchi.Term (Empty ⊕ Fin k)) (op : ℕ → ℕ)
    (hM₀ : M₀.accepts = Nat.buchiLanguage p {v : Fin (k + 1) → ℕ |
      @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
        (Sum.elim Empty.elim (Fin.init v)) t₀ = v (Fin.last k)})
    (hMop : Mop.accepts = Nat.buchiLanguage p {v : Fin 2 → ℕ | op (v 0) = v 1}) :
    (unaryTermDFA M₀ Mop).accepts = Nat.buchiLanguage p {v : Fin (k + 1) → ℕ |
      op (@Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
        (Sum.elim Empty.elim (Fin.init v)) t₀) = v (Fin.last k)} := by
  let f1 : Fin 2 → Fin (k + 2) := ![Fin.last (k + 1), (Fin.last k).castSucc]
  have hf1 : (fun (a : Fin (k + 2) → Fin p) ↦
      ![a (Fin.last (k + 1)), a (Fin.last k).castSucc]) = (fun a i ↦ a (f1 i)) := by
    funext a i; fin_cases i <;> rfl
  have h0 := accepts_comap_snoc M₀ t₀ hM₀ (fun i : Fin k ↦ i.castSucc.castSucc) (Fin.last (k + 1))
  have h1 : (Mop.comap (fun a i ↦ a (f1 i))).accepts =
      Nat.buchiLanguage p {v : Fin (k + 2) → ℕ |
        op (v (Fin.last (k + 1))) = v (Fin.last k).castSucc} := by
    rw [accepts_comap_buchiLanguage _ _ hMop]; rfl
  have hprod : ((M₀.comap (fun a : Fin (k + 2) → Fin p ↦
        Fin.snoc (fun i : Fin k ↦ a i.castSucc.castSucc) (a (Fin.last (k + 1))))).prodInter
      (Mop.comap (fun a i ↦ a (f1 i)))).accepts =
      Nat.buchiLanguage p ({v : Fin (k + 2) → ℕ |
        @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
          (Sum.elim Empty.elim (fun i ↦ v i.castSucc.castSucc)) t₀ = v (Fin.last (k + 1))} ∩
        {v : Fin (k + 2) → ℕ | op (v (Fin.last (k + 1))) = v (Fin.last k).castSucc}) := by
    rw [DFA.prodInter_accepts, h0, h1, Nat.buchiLanguage_inter]
  change ((M₀.comap _).prodInter (Mop.comap _)).projectLast.accepts = _
  rw [hf1, DFA.mem_projectLast_accepts_iff hp _ _ hprod]
  congr 1; ext v
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last]
  refine ⟨fun ⟨z, hz0, hz1⟩ ↦ ?_, fun h ↦ ⟨_, rfl, h⟩⟩
  have hz0' : @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
      (Sum.elim Empty.elim (Fin.init v)) t₀ = z := hz0
  rw [hz0', hz1]

/-- `termDFA p k t` (`2 ≤ p`) recognizes the graph of `t` in `buchiStructureNat p`. -/
theorem termDFA_accepts {p : ℕ} (hp : 2 ≤ p) (k : ℕ)
    (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    (termDFA p k t).accepts =
      Nat.buchiLanguage p {v : Fin (k + 1) → ℕ |
        @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
          (Sum.elim Empty.elim (Fin.init v)) t = v (Fin.last k)} := by
  induction t with
  | var x =>
    rcases x with e | j
    · exact e.elim
    · have hf : (fun (a : Fin (k + 1) → Fin p) ↦ ![a j.castSucc, a (Fin.last k)]) =
          (fun a i ↦ a (![j.castSucc, Fin.last k] i)) := by funext a i; fin_cases i <;> rfl
      change ((eqDFA p).comap _).accepts = _
      rw [hf, accepts_comap_buchiLanguage (eqDFA p) _ (eqDFA_accepts hp)]
      ext w; simp [Language.Term.realize_var, Fin.init]
  | func f ts ih =>
    cases f with
    | zero =>
      have hf : (fun (a : Fin (k + 1) → Fin p) ↦ ![a (Fin.last k)]) =
          (fun a i ↦ a (![Fin.last k] i)) := by funext a i; fin_cases i; rfl
      change ((zeroDFA p).comap _).accepts = _
      rw [hf, accepts_comap_buchiLanguage (zeroDFA p) _ (zeroDFA_accepts hp)]
      ext w; simp [term_realize_func_zero p, eq_comm]
    | succ =>
      exact unaryTermDFA_accepts hp (termDFA p k (ts 0)) (succDFA p) (ts 0) (· + 1)
        (ih 0) (succDFA_accepts hp)
    | vp =>
      exact unaryTermDFA_accepts hp (termDFA p k (ts 0)) (vpDFA p) (ts 0) (Nat.powVal p)
        (ih 0) (vpDFA_accepts hp)
    | add =>
      let fa : Fin 3 → Fin (k + 3) :=
        ![(Fin.last (k + 1)).castSucc, Fin.last (k + 2), (Fin.last k).castSucc.castSucc]
      have hfa : (fun (a : Fin (k + 3) → Fin p) ↦
          ![a (Fin.last (k + 1)).castSucc, a (Fin.last (k + 2)),
            a (Fin.last k).castSucc.castSucc]) = (fun a i ↦ a (fa i)) := by
        funext a i; fin_cases i <;> rfl
      have h0 := accepts_comap_snoc (termDFA p k (ts 0)) (ts 0) (ih 0)
        (fun i : Fin k ↦ i.castSucc.castSucc.castSucc) (Fin.last (k + 1)).castSucc
      have h1 := accepts_comap_snoc (termDFA p k (ts 1)) (ts 1) (ih 1)
        (fun i : Fin k ↦ i.castSucc.castSucc.castSucc) (Fin.last (k + 2))
      have ha : ((addDFA p).comap (fun a i ↦ a (fa i))).accepts =
          Nat.buchiLanguage p {v : Fin (k + 3) → ℕ |
            v (Fin.last (k + 1)).castSucc + v (Fin.last (k + 2)) =
              v (Fin.last k).castSucc.castSucc} :=
        accepts_comap_buchiLanguage _ _ (addDFA_accepts hp) fa
      have hprod : (((termDFA p k (ts 0)).comap (fun a : Fin (k + 3) → Fin p ↦
            Fin.snoc (fun i ↦ a i.castSucc.castSucc.castSucc)
              (a (Fin.last (k + 1)).castSucc))).prodInter
          (((termDFA p k (ts 1)).comap (fun a : Fin (k + 3) → Fin p ↦
            Fin.snoc (fun i ↦ a i.castSucc.castSucc.castSucc) (a (Fin.last (k + 2))))).prodInter
            ((addDFA p).comap (fun a i ↦ a (fa i))))).accepts =
          Nat.buchiLanguage p ({v : Fin (k + 3) → ℕ |
            @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
              (Sum.elim Empty.elim (fun i ↦ v i.castSucc.castSucc.castSucc)) (ts 0) =
              v (Fin.last (k + 1)).castSucc} ∩
            ({v : Fin (k + 3) → ℕ |
              @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
                (Sum.elim Empty.elim (fun i ↦ v i.castSucc.castSucc.castSucc)) (ts 1) =
                v (Fin.last (k + 2))} ∩
              {v : Fin (k + 3) → ℕ |
                v (Fin.last (k + 1)).castSucc + v (Fin.last (k + 2)) =
                  v (Fin.last k).castSucc.castSucc})) := by
        rw [DFA.prodInter_accepts, DFA.prodInter_accepts, h0, h1, ha,
          Nat.buchiLanguage_inter, Nat.buchiLanguage_inter]
      change (((termDFA p k (ts 0)).comap _).prodInter
        (((termDFA p k (ts 1)).comap _).prodInter ((addDFA p).comap _))).projectLastTwo.accepts = _
      rw [hfa, DFA.mem_projectLastTwo_accepts_iff hp _ _ hprod]
      congr 1; ext v
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last,
        term_realize_func_add]
      refine ⟨fun ⟨z₁, z₂, hz0, hz1, hza⟩ ↦ ?_, fun h ↦ ⟨_, _, rfl, rfl, h⟩⟩
      have hz0' : @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
          (Sum.elim Empty.elim (Fin.init v)) (ts 0) = z₁ := hz0
      have hz1' : @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
          (Sum.elim Empty.elim (Fin.init v)) (ts 1) = z₂ := hz1
      rw [hz0', hz1', hza]

private lemma four_mul_card_unary_le {Q : Type} [Fintype Q] {s : ℕ}
    (hs : 1 ≤ s) (hq : 4 * Fintype.card Q ≤ (2 ^ ·)^[s] 3) :
    4 * Fintype.card (Set (Q × Fin 3)) ≤ (2 ^ ·)^[s + 1] 3 := by
  have h8 := eight_le_two_pow_iterate hs
  rw [Fintype.card_set, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm (Fintype.card Q) 3]
  exact four_mul_two_pow_of_le_sub_two (by omega)

/-- State-count bound `4 * Fintype.card (termDFAStates p k t) ≤ (2 ^ ·)^[termLength t] 3`. -/
theorem four_mul_card_termDFAStates_le (p k : ℕ) (t : Language.buchi.Term (Empty ⊕ Fin k)) :
    4 * Fintype.card (termDFAStates p k t) ≤ (2 ^ ·)^[termLength t] 3 := by
  induction t with
  | var x =>
    rcases x with e | j
    · exact e.elim
    · change 4 * Fintype.card (Fin 2) ≤ 8; decide
  | func f ts ih =>
    cases f with
    | zero => change 4 * Fintype.card (Fin 2) ≤ 8; decide
    | succ =>
      change 4 * Fintype.card (Set (termDFAStates p k (ts 0) × Fin 3)) ≤ _
      rw [termLength_func_succ, Nat.add_comm 1]
      exact four_mul_card_unary_le (one_le_termLength (ts 0)) (ih 0)
    | vp =>
      change 4 * Fintype.card (Set (termDFAStates p k (ts 0) × Fin 3)) ≤ _
      rw [termLength_func_vp, Nat.add_comm 1]
      exact four_mul_card_unary_le (one_le_termLength (ts 0)) (ih 0)
    | add =>
      have hs0 := one_le_termLength (ts 0)
      have hs1 := one_le_termLength (ts 1)
      have h16 := sixteen_mul_le_two_pow_iterate_add hs0 hs1 (ih 0) (ih 1)
      have h256 := two_five_six_le_two_pow_iterate
        (by omega : 2 ≤ termLength (ts 0) + termLength (ts 1))
      have hcard : Fintype.card (termDFAStates p k (.func .add ts)) =
          2 ^ (3 * Fintype.card (termDFAStates p k (ts 0)) *
            Fintype.card (termDFAStates p k (ts 1))) := by
        change Fintype.card (Set (termDFAStates p k (ts 0) × termDFAStates p k (ts 1) × Fin 3)) = _
        rw [Fintype.card_set, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring_nf
      rw [hcard, termLength_func_add, add_assoc, Nat.add_comm 1]
      exact four_mul_two_pow_of_le_sub_two (by rw [mul_assoc]; omega)

/-- State type of the `DFA` recognizing satisfaction of a Büchi bounded formula. -/
def formulaDFAStates (p : ℕ) : ∀ (k : ℕ), Language.buchi.BoundedFormula Empty k → Type
  | _, .falsum => Fin 1
  | k, .equal t₁ t₂ => Set (termDFAStates p k t₁ × termDFAStates p k t₂)
  | _, .rel r _ => (IsEmpty.false r).elim
  | k, .imp φ ψ => formulaDFAStates p k φ × formulaDFAStates p k ψ
  | k, .all φ => Set (formulaDFAStates p (k + 1) φ)

/-- Finiteness instance for `formulaDFAStates p k φ`. -/
instance instFintypeFormulaDFAStates (p : ℕ) :
    ∀ (k : ℕ) (φ : Language.buchi.BoundedFormula Empty k), Fintype (formulaDFAStates p k φ)
  | _, .falsum => inferInstanceAs (Fintype (Fin 1))
  | _, .equal _ _ => Set.fintype
  | _, .rel r _ => (IsEmpty.false r).elim
  | k, .imp φ ψ =>
    let _ := instFintypeFormulaDFAStates p k φ
    let _ := instFintypeFormulaDFAStates p k ψ
    inferInstanceAs (Fintype (formulaDFAStates p k φ × formulaDFAStates p k ψ))
  | k, .all φ => let _ := instFintypeFormulaDFAStates p (k + 1) φ; Set.fintype

/-- Effective `DFA` recognizing `{w | φ.Realize Empty.elim (Nat.evalTupleWord p w)}` over
`buchiStructureNat p`. -/
def formulaDFA (p : ℕ) :
    ∀ (k : ℕ) (φ : Language.buchi.BoundedFormula Empty k),
      DFA (Fin k → Fin p) (formulaDFAStates p k φ)
  | _, .falsum => ({ step := fun _ _ ↦ 0, start := 0, accept := ∅ } : DFA _ (Fin 1))
  | k, .equal t₁ t₂ => ((termDFA p k t₁).prodInter (termDFA p k t₂)).projectLast
  | _, .rel r _ => (IsEmpty.false r).elim
  | k, .imp φ ψ => (formulaDFA p k φ).impProd (formulaDFA p k ψ)
  | k, .all φ => (((formulaDFA p (k + 1) φ)ᶜ).projectLast)ᶜ

/-- `formulaDFA p k φ` (`2 ≤ p`) recognizes `{w | φ.Realize Empty.elim (Nat.evalTupleWord p w)}`
over `buchiStructureNat p`. -/
theorem formulaDFA_accepts {p : ℕ} (hp : 2 ≤ p) :
    ∀ (k : ℕ) (φ : Language.buchi.BoundedFormula Empty k),
      (formulaDFA p k φ).accepts =
        Nat.buchiLanguage p {v : Fin k → ℕ |
          @Language.BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p)
            Empty k φ Empty.elim v}
  | k, .falsum => by
    ext w; rw [Nat.mem_buchiLanguage_iff]
    change (formulaDFA p k .falsum).eval w ∈ (∅ : Set (Fin 1)) ↔ False
    simp only [iff_false]; change ¬ _ ∈ (∅ : Set (Fin 1)); exact Set.notMem_empty _
  | k, .equal t₁ t₂ => by
    have hprod : ((termDFA p k t₁).prodInter (termDFA p k t₂)).accepts =
        Nat.buchiLanguage p ({v : Fin (k + 1) → ℕ |
          @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
            (Sum.elim Empty.elim (Fin.init v)) t₁ = v (Fin.last k)} ∩
          {v : Fin (k + 1) → ℕ |
            @Language.Term.realize Language.buchi ℕ (buchiStructureNat p) (Empty ⊕ Fin k)
              (Sum.elim Empty.elim (Fin.init v)) t₂ = v (Fin.last k)}) := by
      rw [DFA.prodInter_accepts, termDFA_accepts hp k t₁, termDFA_accepts hp k t₂,
        Nat.buchiLanguage_inter]
    change ((termDFA p k t₁).prodInter (termDFA p k t₂)).projectLast.accepts = _
    rw [DFA.mem_projectLast_accepts_iff hp _ _ hprod]
    congr 1; ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
    change (∃ y, _) ↔ @Language.BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p)
      Empty k (t₁ =' t₂) Empty.elim v
    rw [@Language.BoundedFormula.realize_bdEqual Language.buchi ℕ (buchiStructureNat p)]
    exact ⟨fun ⟨y, h1, h2⟩ ↦ h1.trans h2.symm, fun h ↦ ⟨_, rfl, h.symm⟩⟩
  | _, .rel r _ => (IsEmpty.false r).elim
  | k, .imp φ ψ => by
    have ih₁ := formulaDFA_accepts hp k φ
    have ih₂ := formulaDFA_accepts hp k ψ
    change ((formulaDFA p k φ).impProd (formulaDFA p k ψ)).accepts = _
    rw [DFA.impProd_accepts, ih₁, ih₂]; ext w
    change (w ∈ Nat.buchiLanguage p _ → w ∈ Nat.buchiLanguage p _) ↔ _
    simp [Language.BoundedFormula.realize_imp]
  | k, .all φ => by
    have ih := formulaDFA_accepts hp (k + 1) φ
    have hcomp : ((formulaDFA p (k + 1) φ)ᶜ).accepts =
        Nat.buchiLanguage p {v : Fin (k + 1) → ℕ |
          ¬ @Language.BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty (k + 1)
            φ Empty.elim v} := by rw [DFA.accepts_compl, ih]; rfl
    change ((((formulaDFA p (k + 1) φ)ᶜ).projectLast)ᶜ).accepts = _
    rw [DFA.accepts_compl, DFA.mem_projectLast_accepts_iff hp _ _ hcomp, Nat.buchiLanguage_compl]
    congr 1; ext v; simp [Language.BoundedFormula.realize_all]

/-- State-count bound `4 * Fintype.card (formulaDFAStates p k φ) ≤ (2 ^ ·)^[formulaLength φ] 3`. -/
theorem four_mul_card_formulaDFAStates_le (p : ℕ) :
    ∀ (k : ℕ) (φ : Language.buchi.BoundedFormula Empty k),
      4 * Fintype.card (formulaDFAStates p k φ) ≤ (2 ^ ·)^[formulaLength φ] 3
  | k, .falsum => by
    have hcard : Fintype.card (formulaDFAStates p k .falsum) = 1 := by
      change Fintype.card (Fin 1) = 1; exact Fintype.card_fin 1
    rw [hcard, formulaLength_falsum]; decide
  | k, .equal t₁ t₂ => by
    have hs1 := one_le_termLength t₁
    have hs2 := one_le_termLength t₂
    have h4 := four_mul_le_two_pow_iterate_add hs1 hs2
      (four_mul_card_termDFAStates_le p k t₁) (four_mul_card_termDFAStates_le p k t₂)
    have h256 := two_five_six_le_two_pow_iterate
      (by omega : 2 ≤ termLength t₁ + termLength t₂)
    have hcard : Fintype.card (formulaDFAStates p k (.equal t₁ t₂)) =
        2 ^ (Fintype.card (termDFAStates p k t₁) * Fintype.card (termDFAStates p k t₂)) := by
      change Fintype.card (Set (termDFAStates p k t₁ × termDFAStates p k t₂)) = _
      rw [Fintype.card_set, Fintype.card_prod]
    rw [hcard]; change _ ≤ (2 ^ ·)^[formulaLength (t₁ =' t₂)] 3
    rw [formulaLength_equal, add_assoc, Nat.add_comm 1]
    exact four_mul_two_pow_of_le_sub_two (by omega)
  | _, .rel r _ => (IsEmpty.false r).elim
  | k, .imp φ ψ => by
    have h4 := four_mul_le_two_pow_iterate_add (one_le_formulaLength φ) (one_le_formulaLength ψ)
      (four_mul_card_formulaDFAStates_le p k φ) (four_mul_card_formulaDFAStates_le p k ψ)
    have hcard : Fintype.card (formulaDFAStates p k (.imp φ ψ)) =
        Fintype.card (formulaDFAStates p k φ) * Fintype.card (formulaDFAStates p k ψ) := by
      change Fintype.card (formulaDFAStates p k φ × formulaDFAStates p k ψ) = _
      exact Fintype.card_prod _ _
    rw [hcard, formulaLength_imp]; exact h4.trans (two_pow_iterate_mono (by omega))
  | k, .all φ => by
    have h4 := four_mul_two_pow_le_two_pow_iterate_succ (one_le_formulaLength φ)
      (four_mul_card_formulaDFAStates_le p (k + 1) φ)
    have hcard : Fintype.card (formulaDFAStates p k (.all φ)) =
        2 ^ Fintype.card (formulaDFAStates p (k + 1) φ) := by
      change Fintype.card (Set (formulaDFAStates p (k + 1) φ)) = _; exact Fintype.card_set
    rw [hcard, formulaLength_all, Nat.add_comm 1]; exact h4

/-- Every set of `k`-tuples defined by a Büchi formula (`2 ≤ p`) is `p`-recognizable. -/
theorem isPRecognizable_realize {p : ℕ} (hp : 2 ≤ p) (k : ℕ)
    (φ : Language.buchi.BoundedFormula Empty k) :
    Nat.IsPRecognizable p {v : Fin k → ℕ |
      @Language.BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p)
        Empty k φ Empty.elim v} :=
  ⟨formulaDFAStates p k φ, inferInstance, formulaDFA p k φ, formulaDFA_accepts hp k φ⟩

/-- **Iterated-exponential witness bound**: if an existential Büchi sentence `∃' φ` holds in
`buchiStructureNat p` (`2 ≤ p`), then there is a witness `x ≤ p ^ ((2 ^ ·)^[formulaLength φ] 3)`. -/
theorem exists_le_pow_iterate_of_realize_ex {p : ℕ} (hp : 2 ≤ p)
    (φ : Language.buchi.BoundedFormula Empty 1)
    (hφ : @Language.Sentence.Realize Language.buchi ℕ (buchiStructureNat p) (∃' φ)) :
    ∃ x : ℕ, x ≤ p ^ ((2 ^ ·)^[formulaLength φ] 3) ∧
      @Language.BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p)
        Empty 1 φ Empty.elim ![x] := by
  let _ := buchiStructureNat p
  rw [Language.Sentence.Realize, Language.Formula.Realize,
    Language.BoundedFormula.realize_ex] at hφ
  obtain ⟨a, ha⟩ := hφ
  have ha' : Language.BoundedFormula.Realize φ Empty.elim ![a] := by
    convert ha using 2; funext i; fin_cases i; rfl
  have hp1 : 1 < p := lt_of_lt_of_le (by decide) hp
  obtain ⟨w, _, hweq⟩ := Nat.exists_evalTupleWord_eq_of_forall_lt_pow hp (x := ![a])
    (fun j ↦ by fin_cases j; exact Nat.lt_base_pow_length_digits hp1)
  have hw_acc : w ∈ (formulaDFA p 1 φ).accepts := by
    rw [formulaDFA_accepts hp 1 φ, Nat.mem_buchiLanguage_iff, hweq]; exact ha'
  obtain ⟨u, hu_acc, hu_len⟩ := DFA.exists_short_accepts (formulaDFA p 1 φ) hw_acc
  rw [formulaDFA_accepts hp 1 φ, Nat.mem_buchiLanguage_iff] at hu_acc
  let x : ℕ := Nat.evalTupleWord p u 0
  have hx_vec : Nat.evalTupleWord p u = ![x] := by funext i; fin_cases i; rfl
  rw [hx_vec] at hu_acc
  have hcard : Fintype.card (formulaDFAStates p 1 φ) ≤ (2 ^ ·)^[formulaLength φ] 3 := by
    have h4 := four_mul_card_formulaDFAStates_le p 1 φ; omega
  have hx_lt : x < p ^ ((2 ^ ·)^[formulaLength φ] 3) :=
    (Nat.evalTupleWord_lt_pow hp u 0).trans_le
      (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) hp) (le_trans hu_len.le hcard))
  exact ⟨x, hx_lt.le, hu_acc⟩

/-! ### 5. Concrete Positive and Negative Witnesses -/

/-- Concrete positive witness: `eqDFA 2` accepts the equal pair `(1, 1)` with a trailing zero. -/
theorem eqDFA_two_accepts_one_one_padded :
    ([fun _ ↦ (1 : Fin 2), fun _ ↦ 0] : List (Fin 2 → Fin 2)) ∈ (eqDFA 2).accepts := by
  rw [eqDFA_accepts (by decide), Nat.mem_buchiLanguage_iff]; decide

/-- Concrete negative witness: `eqDFA 2` rejects the distinct pair `(0, 1)`. -/
theorem eqDFA_two_rejects_zero_one :
    ([ ![ (0 : Fin 2), 1 ] ] : List (Fin 2 → Fin 2)) ∉ (eqDFA 2).accepts := by
  rw [eqDFA_accepts (by decide), Nat.mem_buchiLanguage_iff]; decide

/-- Concrete positive witness: `zeroDFA 2` accepts the empty word `[]` (`0 = 0`). -/
theorem zeroDFA_two_accepts_nil :
    ([] : List (Fin 1 → Fin 2)) ∈ (zeroDFA 2).accepts := by
  rw [zeroDFA_accepts (by decide), Nat.mem_buchiLanguage_iff]; decide

/-- Concrete negative witness: `zeroDFA 2` rejects `1`. -/
theorem zeroDFA_two_rejects_one :
    ([ ![ (1 : Fin 2) ] ] : List (Fin 1 → Fin 2)) ∉ (zeroDFA 2).accepts := by
  rw [zeroDFA_accepts (by decide), Nat.mem_buchiLanguage_iff]; decide

/-- Concrete positive witness: `succDFA 2` accepts `(1, 2)` encoded in base `2`. -/
theorem succDFA_two_accepts_one_two :
    ([ ![ (1 : Fin 2), 0 ], ![ 0, 1 ] ] : List (Fin 2 → Fin 2)) ∈ (succDFA 2).accepts := by
  rw [succDFA_accepts (by decide), Nat.mem_buchiLanguage_iff]; decide

/-- Concrete negative witness: `succDFA 2` rejects the empty word `[]` (`0 + 1 ≠ 0`). -/
theorem succDFA_two_rejects_nil :
    ([] : List (Fin 2 → Fin 2)) ∉ (succDFA 2).accepts := by
  rw [succDFA_accepts (by decide), Nat.mem_buchiLanguage_iff]; decide

/-- Concrete positive witness: `addDFA 2` accepts `(1, 1, 2)` encoded in base `2`. -/
theorem addDFA_two_accepts_one_one_two :
    ([ ![ (1 : Fin 2), 1, 0 ], ![ 0, 0, 1 ] ] : List (Fin 3 → Fin 2)) ∈ (addDFA 2).accepts := by
  rw [addDFA_accepts (by decide), Nat.mem_buchiLanguage_iff]; decide

/-- Concrete negative witness: `addDFA 2` rejects `(1, 1, 0)`. -/
theorem addDFA_two_rejects_one_one_zero :
    ([ ![ (1 : Fin 2), 1, 0 ] ] : List (Fin 3 → Fin 2)) ∉ (addDFA 2).accepts := by
  rw [addDFA_accepts (by decide), Nat.mem_buchiLanguage_iff]; decide

/-- Concrete positive witness: `vpDFA 3` accepts `(6, 3)` in base `3` with a trailing zero. -/
theorem vpDFA_three_accepts_six_three :
    ([ ![ (0 : Fin 3), 0 ], ![ 2, 1 ], ![ 0, 0 ] ] : List (Fin 2 → Fin 3)) ∈
      (vpDFA 3).accepts := by
  rw [vpDFA_accepts (by decide), Nat.mem_buchiLanguage_iff]
  simp only [Set.mem_ofPred_eq]
  have hv0 : Nat.evalTupleWord 3
      ([ ![ (0 : Fin 3), 0 ], ![ 2, 1 ], ![ 0, 0 ] ] : List (Fin 2 → Fin 3)) 0 = 6 := by decide
  have hv1 : Nat.evalTupleWord 3
      ([ ![ (0 : Fin 3), 0 ], ![ 2, 1 ], ![ 0, 0 ] ] : List (Fin 2 → Fin 3)) 1 = 3 := by decide
  rw [hv0, hv1, show (6 : ℕ) = 3 * 2 by decide, Nat.powVal_mul_left (by decide),
    Nat.powVal_eq_one_of_not_dvd (by decide), Nat.mul_one]

/-- Concrete negative witness: `vpDFA 3` rejects `(1, 0)` (`powVal 3 1 = 1 ≠ 0`). -/
theorem vpDFA_three_rejects_one_zero :
    ([ ![ (1 : Fin 3), 0 ] ] : List (Fin 2 → Fin 3)) ∉ (vpDFA 3).accepts := by
  rw [vpDFA_accepts (by decide), Nat.mem_buchiLanguage_iff]
  simp only [Set.mem_ofPred_eq]
  have hv0 : Nat.evalTupleWord 3 ([ ![ (1 : Fin 3), 0 ] ] : List (Fin 2 → Fin 3)) 0 = 1 := by
    decide
  have hv1 : Nat.evalTupleWord 3 ([ ![ (1 : Fin 3), 0 ] ] : List (Fin 2 → Fin 3)) 1 = 0 := by
    decide
  rw [hv0, hv1, Nat.powVal_one]; decide

end FirstOrder.Buchi
