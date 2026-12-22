module

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Delay Enumeration and Flashlight Search

Formalizes deterministic polynomial-delay enumeration (`Computability.PolyDelayEnumerable`) on
multi-stack Turing machines (`Turing.FinTM2`), explicit step and output-length polynomial
extraction (`Computability.PolyDelayEnumerable.exists_time_bounds`), and the generic
lexicographic **flashlight search** theorem (`Computability.polyDelayEnumerable_of_prefixExtension`)
reducing polynomial-delay enumeration of fixed-length binary solution sets to polynomial-time
prefix-extension decidability.

## Main declarations

- `Computability.enumState`, `Computability.enumOutputs`: iterative state trace and output list of
  a stateful enumerator `(start, next)`.
- `Computability.PolyDelayEnumerable`, `Computability.PolyDelayEnumerable.exists_time_bounds`:
  polynomial-delay enumerability for solution families `sols : α → Finset (List Bool)` together with
  explicit `FinTM2` step and output-length polynomials.
- `Computability.polyDelayEnumerable_congr_sols`, `Computability.polyDelayEnumerable_empty`,
  `Computability.bitstringsOfLength`, `Computability.polyDelayEnumerable_allBitstrings`:
  extensionality and base-case (under standard Lean axioms) / exponential-size witnesses.
- `Computability.polyDelayEnumerable_of_prefixExtension`: generic flashlight-search theorem from a
  polynomial-time dimension bound `dim` and prefix-extension oracle `extDec`.

## References

* Kristóf Bérczi, Endre Boros, Kazuhisa Makino, *Hypergraph Horn functions*, arXiv:2301.05461
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### 1. Stateful Enumeration Traces and Polynomial-Delay Definition -/

section EnumTrace

/-- Iterative internal state `st_k` of an enumerator `(start, next)` on input `x` after `k`
steps. -/
@[expose] def enumState {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × List Bool × List Bool) (x : α) : ℕ → List Bool
  | 0 => start x
  | k + 1 => (next (x, enumState start next x k)).2.2

/-- Definitional unfolding of `Computability.enumState`. -/
lemma enumState_def {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × List Bool × List Bool) (x : α) (k : ℕ) :
    enumState start next x k =
      match k with
      | 0 => start x
      | m + 1 => (next (x, enumState start next x m)).2.2 := by
  cases k <;> rfl

/-- Initial state of `Computability.enumState` at step `0`. -/
@[simp, grind =]
lemma enumState_zero {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × List Bool × List Bool) (x : α) :
    enumState start next x 0 = start x := by rfl

/-- Step recurrence of `Computability.enumState`. -/
@[simp, grind =]
lemma enumState_succ {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × List Bool × List Bool) (x : α) (k : ℕ) :
    enumState start next x (k + 1) = (next (x, enumState start next x k)).2.2 := by rfl

/-- Sequence of the first `K` bitstring solutions emitted by `(start, next)` on input `x`. -/
@[expose] def enumOutputs {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × List Bool × List Bool) (x : α) (K : ℕ) : List (List Bool) :=
  (List.range K).map fun k ↦ (next (x, enumState start next x k)).2.1

/-- Definitional unfolding of `Computability.enumOutputs`. -/
lemma enumOutputs_def {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × List Bool × List Bool) (x : α) (K : ℕ) :
    enumOutputs start next x K =
      (List.range K).map fun k ↦ (next (x, enumState start next x k)).2.1 := by rfl

/-- Length of `Computability.enumOutputs start next x K` equals `K`. -/
@[simp, grind =]
lemma length_enumOutputs {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × List Bool × List Bool) (x : α) (K : ℕ) :
    (enumOutputs start next x K).length = K := by
  simp [enumOutputs_def]

/-- Recurrence appending the `K`-th emitted output to `enumOutputs`. -/
lemma enumOutputs_succ {α : Type} (start : α → List Bool)
    (next : α × List Bool → Bool × List Bool × List Bool) (x : α) (K : ℕ) :
    enumOutputs start next x (K + 1) =
      enumOutputs start next x K ++ [(next (x, enumState start next x K)).2.1] := by
  simp [enumOutputs_def, List.range_succ]

end EnumTrace

/-- A family of finite binary solution sets `sols : α → Finset (List Bool)` is *enumerable with
polynomial delay* relative to input encoding `ea : α → List αΓ` if there exist polynomial-time
computable initializer `start` and transition map `next`, a state-length polynomial `S`, and an
emission count `K x` such that on every input `x`:
- `next (x, enumState start next x k)` emits `true` for every `k < K x` and `false` at `K x`;
- every visited state `enumState start next x k` (`k ≤ K x`) has length at most
  `S.eval (ea x).length`;
- the `K x` emitted outputs are pairwise distinct (`Nodup`) and enumerate `sols x`. -/
@[expose] def PolyDelayEnumerable {α αΓ : Type} (ea : α → List αΓ)
    (sols : α → Finset (List Bool)) : Prop :=
  ∃ (start : α → List Bool) (next : α × List Bool → Bool × List Bool × List Bool)
    (S : Polynomial ℕ) (K : α → ℕ),
    ComputableInPolyTime ea (id : List Bool → List Bool) start ∧
      ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
        (encodeProdList encodeBool (encodeProdList (id : List Bool → List Bool)
          (id : List Bool → List Bool))) next ∧
      ∀ x : α,
        (∀ k < K x, (next (x, enumState start next x k)).1 = true) ∧
          (next (x, enumState start next x (K x))).1 = false ∧
          (∀ k ≤ K x, (enumState start next x k).length ≤ S.eval (ea x).length) ∧
          (enumOutputs start next x (K x)).Nodup ∧
          (enumOutputs start next x (K x)).toFinset = sols x

/-- Definitional unfolding of `Computability.PolyDelayEnumerable`. -/
lemma polyDelayEnumerable_def {α αΓ : Type} (ea : α → List αΓ)
    (sols : α → Finset (List Bool)) :
    PolyDelayEnumerable ea sols =
      (∃ (start : α → List Bool) (next : α × List Bool → Bool × List Bool × List Bool)
        (S : Polynomial ℕ) (K : α → ℕ),
        ComputableInPolyTime ea (id : List Bool → List Bool) start ∧
          ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
            (encodeProdList encodeBool (encodeProdList (id : List Bool → List Bool)
              (id : List Bool → List Bool))) next ∧
          ∀ x : α,
            (∀ k < K x, (next (x, enumState start next x k)).1 = true) ∧
              (next (x, enumState start next x (K x))).1 = false ∧
              (∀ k ≤ K x, (enumState start next x k).length ≤ S.eval (ea x).length) ∧
              (enumOutputs start next x (K x)).Nodup ∧
              (enumOutputs start next x (K x)).toFinset = sols x) := by rfl

/-- Equivalence characterization of `Computability.PolyDelayEnumerable`. -/
@[grind =]
lemma polyDelayEnumerable_iff {α αΓ : Type} {ea : α → List αΓ}
    {sols : α → Finset (List Bool)} :
    PolyDelayEnumerable ea sols ↔
      ∃ (start : α → List Bool) (next : α × List Bool → Bool × List Bool × List Bool)
        (S : Polynomial ℕ) (K : α → ℕ),
        ComputableInPolyTime ea (id : List Bool → List Bool) start ∧
          ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
            (encodeProdList encodeBool (encodeProdList (id : List Bool → List Bool)
              (id : List Bool → List Bool))) next ∧
          ∀ x : α,
            (∀ k < K x, (next (x, enumState start next x k)).1 = true) ∧
              (next (x, enumState start next x (K x))).1 = false ∧
              (∀ k ≤ K x, (enumState start next x k).length ≤ S.eval (ea x).length) ∧
              (enumOutputs start next x (K x)).Nodup ∧
              (enumOutputs start next x (K x)).toFinset = sols x :=
  Iff.rfl

/-- Explicit multi-stack Turing-machine delay and output-length bounds extracted from
`PolyDelayEnumerable ea sols`: the initializer, each transition step `next`, and every emitted
solution length are uniformly bounded by polynomials in `(ea x).length`. -/
theorem PolyDelayEnumerable.exists_time_bounds {α αΓ : Type} {ea : α → List αΓ}
    {sols : α → Finset (List Bool)} (h : PolyDelayEnumerable ea sols) :
    ∃ (start : α → List Bool) (next : α × List Bool → Bool × List Bool × List Bool)
      (K : α → ℕ)
      (Minit : Turing.TM2ComputableInPolyTime ea (id : List Bool → List Bool) start)
      (Mnext : Turing.TM2ComputableInPolyTime
        (encodeProdList ea (id : List Bool → List Bool))
        (encodeProdList encodeBool (encodeProdList (id : List Bool → List Bool)
          (id : List Bool → List Bool))) next)
      (pDelay pOut : Polynomial ℕ),
      (∀ x, (Minit.outputsFun x).steps ≤ Minit.time.eval (ea x).length) ∧
        (∀ x k, k ≤ K x →
          (Mnext.outputsFun (x, enumState start next x k)).steps ≤ pDelay.eval (ea x).length) ∧
        (∀ x k, k < K x →
          (next (x, enumState start next x k)).2.1.length ≤ pOut.eval (ea x).length) ∧
        (∀ x, (∀ k < K x, (next (x, enumState start next x k)).1 = true) ∧
          (next (x, enumState start next x (K x))).1 = false ∧
          (enumOutputs start next x (K x)).Nodup ∧
          (enumOutputs start next x (K x)).toFinset = sols x) := by
  rcases polyDelayEnumerable_iff.mp h with ⟨start, next, S, K, hstart, hnext, hspec⟩
  rcases computableInPolyTime_iff.mp hstart with ⟨Minit⟩
  rcases computableInPolyTime_iff.mp hnext with ⟨Mnext⟩
  let q := Polynomial.X + S
  refine ⟨start, next, K, Minit, Mnext, Mnext.time.comp q, Mnext.outputBoundPoly.comp q,
    fun x ↦ ?_, fun x k hk ↦ ?_, fun x k hk ↦ ?_, fun x ↦ ?_⟩
  · simpa using (Minit.outputsFun x).steps_le_m
  · have hlen :
        (encodeProdList ea (id : List Bool → List Bool) (x, enumState start next x k)).length ≤
          q.eval (ea x).length := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_X, length_encodeProdList, id_eq]
      exact Nat.add_le_add_left ((hspec x).2.2.1 k hk) _
    simpa [Polynomial.eval_comp] using
      (Mnext.outputsFun (x, enumState start next x k)).steps_le_m.trans
        (Mnext.time.monotone_eval_nat (by simpa using hlen))
  · have hst := hspec x
    have hlen :
        (encodeProdList ea (id : List Bool → List Bool) (x, enumState start next x k)).length ≤
          q.eval (ea x).length := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_X, length_encodeProdList, id_eq]
      exact Nat.add_le_add_left (hst.2.2.1 k hk.le) _
    have hout := Mnext.length_output_le (x, enumState start next x k)
    have hsub : (next (x, enumState start next x k)).2.1.length ≤
        (encodeProdList encodeBool (encodeProdList (id : List Bool → List Bool)
          (id : List Bool → List Bool)) (next (x, enumState start next x k))).length := by
      simp only [length_encodeProdList, id_eq]; omega
    have hpoly : Mnext.outputBoundPoly.eval
          (encodeProdList ea (id : List Bool → List Bool) (x, enumState start next x k)).length ≤
        (Mnext.outputBoundPoly.comp q).eval (ea x).length := by
      rw [Polynomial.eval_comp]; exact Mnext.outputBoundPoly.monotone_eval_nat hlen
    exact hsub.trans (hout.trans hpoly)
  · rcases hspec x with ⟨h1, h2, -, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩

/-- Congruence of `PolyDelayEnumerable` under pointwise equality of solution finsets. -/
theorem polyDelayEnumerable_congr_sols {α αΓ : Type} {ea : α → List αΓ}
    {sols₁ sols₂ : α → Finset (List Bool)} (h : ∀ x, sols₁ x = sols₂ x) :
    PolyDelayEnumerable ea sols₁ ↔ PolyDelayEnumerable ea sols₂ := by
  have heq : sols₁ = sols₂ := funext h
  rw [heq]

/-- Constant empty solution family `fun _ ↦ ∅` is polynomial-delay enumerable over any finite
alphabet `αΓ`. -/
theorem polyDelayEnumerable_empty {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    PolyDelayEnumerable ea (fun _ ↦ ∅) := by
  let _ : Fintype αΓ := Fintype.ofFinite αΓ
  refine ⟨fun _ ↦ [false], fun _ ↦ (false, [], [false]), Polynomial.C 1, fun _ ↦ 0,
    computableInPolyTime_const ea (id : List Bool → List Bool) [false],
    computableInPolyTime_const (encodeProdList ea (id : List Bool → List Bool))
      (encodeProdList encodeBool (encodeProdList (id : List Bool → List Bool)
        (id : List Bool → List Bool))) (false, [], [false]),
    fun _ ↦ ⟨fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, rfl, fun k hk ↦ ?_, by simp [enumOutputs],
      by simp [enumOutputs]⟩⟩
  cases k with
  | zero => simp
  | succ k => exact (Nat.not_succ_le_zero k hk).elim

/-! ### 2. Lexicographic Flashlight Search -/

section FlashlightPrimitives

private def takePrefix (w : List Bool) (i : ℕ) : List Bool :=
  (List.range i).map fun k ↦ w.getD k false

private lemma takePrefix_eq_take {w : List Bool} {i : ℕ} (hi : i ≤ w.length) :
    takePrefix w i = w.take i := by
  refine List.ext_getElem (by simp [takePrefix, hi]) fun k hk _ ↦ ?_
  have hk_lt : k < i := by simpa [takePrefix] using hk
  simp [takePrefix, List.getElem_take, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (hk_lt.trans_le hi)]

private def hasSplitAt {α : Type} (extDec : α × List Bool → Bool) (x : α) (w : List Bool)
    (i : ℕ) : Bool :=
  !(w.getD i false) && extDec (x, takePrefix w i ++ [true])

private def hasAnySplit {α : Type} (dim : α → ℕ) (extDec : α × List Bool → Bool)
    (x : α) (w : List Bool) : Bool :=
  (List.range (dim x)).any fun i ↦ hasSplitAt extDec x w i

private def splitPrefixStep {α : Type} (extDec : α × List Bool → Bool) :
    ((α × List Bool) × ℕ) × List Bool → List Bool :=
  fun (((x, w), i), acc) ↦
    if hasSplitAt extDec x w i then takePrefix w i ++ [true] else acc

private def splitPrefix {α : Type} (dim : α → ℕ) (extDec : α × List Bool → Bool)
    (x : α) (w : List Bool) : List Bool :=
  iterUnary (splitPrefixStep extDec) (fun _ ↦ []) (x, w) (dim x)

private def descendStep {α : Type} (dim : α → ℕ) (extDec : α × List Bool → Bool) :
    ((α × List Bool) × ℕ) × List Bool → List Bool :=
  fun (((x, _), _), acc) ↦
    if decide (acc.length < dim x) then
      if extDec (x, acc ++ [false]) then acc ++ [false] else acc ++ [true]
    else acc

private def descendFrom {α : Type} (dim : α → ℕ) (extDec : α × List Bool → Bool)
    (x : α) (p₀ : List Bool) : List Bool :=
  iterUnary (descendStep dim extDec) Prod.snd (x, p₀) (dim x)

private def extLeavesAux {α : Type} (extDec : α × List Bool → Bool) (x : α) :
    ℕ → List Bool → List (List Bool)
  | 0, p => if extDec (x, p) then [p] else []
  | m + 1, p => extLeavesAux extDec x m (p ++ [false]) ++ extLeavesAux extDec x m (p ++ [true])

private def findLastSplit (P : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => if P n then some n else findLastSplit P n

private lemma any_range_eq_isSome_findLastSplit (P : ℕ → Bool) (n : ℕ) :
    (List.range n).any P = (findLastSplit P n).isSome := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.any_append, findLastSplit]
    cases h : P n <;> simp [ih, h]

private lemma iterUnary_splitPrefixStep {α : Type} (extDec : α × List Bool → Bool)
    (x : α) (w : List Bool) (n : ℕ) :
    iterUnary (splitPrefixStep extDec) (fun _ ↦ []) (x, w) n =
      match findLastSplit (hasSplitAt extDec x w) n with
      | some i => takePrefix w i ++ [true]
      | none => [] := by
  induction n with
  | zero => simp [iterUnary_zero, findLastSplit]
  | succ n ih =>
    rw [iterUnary_succ, findLastSplit]; dsimp only [splitPrefixStep]
    cases hasSplitAt extDec x w n <;> simp [ih]

private lemma findLastSplit_eq_some {P : ℕ → Bool} {n i : ℕ} (hi : i < n) (hPi : P i = true)
    (hmax : ∀ j, i < j → j < n → P j = false) :
    findLastSplit P n = some i := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [findLastSplit]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hin | rfl
    · rw [hmax n hin (Nat.lt_succ_self n)]
      exact ih hin fun j hj1 hj2 ↦ hmax j hj1 (hj2.trans (Nat.lt_succ_self n))
    · rw [hPi]; rfl

private lemma findLastSplit_eq_none {P : ℕ → Bool} {n : ℕ} (hnone : ∀ j < n, P j = false) :
    findLastSplit P n = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [findLastSplit, hnone n (Nat.lt_succ_self n)]
    exact ih fun j hj ↦ hnone j (hj.trans (Nat.lt_succ_self n))

private lemma mem_extLeavesAux {α : Type} {sols : α → Finset (List Bool)} {dim : α → ℕ}
    {extDec : α × List Bool → Bool} {x : α} (hsolLen : ∀ w ∈ sols x, w.length = dim x)
    (hspec : ∀ p : List Bool, p.length ≤ dim x → (extDec (x, p) = true ↔ ∃ w ∈ sols x, p <+: w))
    {m : ℕ} {p : List Bool} (hm : p.length + m = dim x) (w : List Bool) :
    w ∈ extLeavesAux extDec x m p ↔ w ∈ sols x ∧ p <+: w := by
  induction m generalizing p with
  | zero =>
    have hlen : p.length = dim x := by omega
    rw [extLeavesAux]
    constructor
    · intro hw
      split_ifs at hw with he
      · rw [List.mem_singleton.mp hw]
        rcases (hspec p hlen.le).mp he with ⟨w₀, hw₀, hp₀⟩
        have heq : p = w₀ := List.IsPrefix.eq_of_length hp₀ (by rw [hlen, hsolLen w₀ hw₀])
        exact ⟨heq ▸ hw₀, List.prefix_rfl⟩
      · simp at hw
    · rintro ⟨hw, hpw⟩
      have heq : p = w := List.IsPrefix.eq_of_length hpw (by rw [hlen, hsolLen w hw])
      subst heq
      simp [(hspec p hlen.le).mpr ⟨p, hw, List.prefix_rfl⟩]
  | succ m ih =>
    rw [extLeavesAux, List.mem_append, ih (by simp; omega), ih (by simp; omega)]
    constructor
    · rintro (⟨hw, hpf⟩ | ⟨hw, hpt⟩)
      · exact ⟨hw, (List.prefix_append p [false]).trans hpf⟩
      · exact ⟨hw, (List.prefix_append p [true]).trans hpt⟩
    · rintro ⟨hw, hp⟩
      rcases hp with ⟨t, rfl⟩
      have hne : t ≠ [] := by
        have hl := hsolLen (p ++ t) hw; simp only [List.length_append] at hl
        intro hnil; rw [hnil, List.length_nil] at hl; omega
      cases t with
      | nil => exact (hne rfl).elim
      | cons b t' =>
        cases b
        · exact Or.inl ⟨hw, t', by simp⟩
        · exact Or.inr ⟨hw, t', by simp⟩

private lemma nodup_extLeavesAux {α : Type} {sols : α → Finset (List Bool)} {dim : α → ℕ}
    {extDec : α × List Bool → Bool} {x : α} (hsolLen : ∀ w ∈ sols x, w.length = dim x)
    (hspec : ∀ p : List Bool, p.length ≤ dim x → (extDec (x, p) = true ↔ ∃ w ∈ sols x, p <+: w))
    (m : ℕ) (p : List Bool) (hm : p.length + m = dim x) :
    (extLeavesAux extDec x m p).Nodup := by
  induction m generalizing p with
  | zero =>
    rw [extLeavesAux]; split_ifs <;> simp
  | succ m ih =>
    rw [extLeavesAux, List.nodup_append]
    refine ⟨ih (p ++ [false]) (by simp; omega), ih (p ++ [true]) (by simp; omega),
      fun w hw0 hwb hw1 heq ↦ ?_⟩
    subst heq
    have h0 := (mem_extLeavesAux hsolLen hspec (by simp; omega) w).mp hw0
    have h1 := (mem_extLeavesAux hsolLen hspec (by simp; omega) w).mp hw1
    rcases h0.2 with ⟨t0, ht0⟩; rcases h1.2 with ⟨t1, ht1⟩
    have hcon := congrArg (fun u : List Bool ↦ u[p.length]?) (ht0.trans ht1.symm)
    simp at hcon

private lemma extLeavesAux_eq_nil_iff {α : Type} {sols : α → Finset (List Bool)} {dim : α → ℕ}
    {extDec : α × List Bool → Bool} {x : α} (hsolLen : ∀ w ∈ sols x, w.length = dim x)
    (hspec : ∀ p : List Bool, p.length ≤ dim x → (extDec (x, p) = true ↔ ∃ w ∈ sols x, p <+: w))
    {m : ℕ} {p : List Bool} (hm : p.length + m = dim x) :
    extLeavesAux extDec x m p = [] ↔ extDec (x, p) = false := by
  rw [List.eq_nil_iff_forall_not_mem, Bool.eq_false_iff, ne_eq, hspec p (by omega)]
  constructor
  · intro hall ⟨w, hw, hpw⟩
    exact hall w ((mem_extLeavesAux hsolLen hspec hm w).mpr ⟨hw, hpw⟩)
  · intro hno w hw
    exact hno ⟨w, (mem_extLeavesAux hsolLen hspec hm w).mp hw⟩

private def descendPure {α : Type} (dim : α → ℕ) (extDec : α × List Bool → Bool) (x : α)
    (acc : List Bool) : List Bool :=
  if decide (acc.length < dim x) then
    if extDec (x, acc ++ [false]) then acc ++ [false] else acc ++ [true]
  else acc

private lemma descendFrom_eq_iterate {α : Type} (dim : α → ℕ) (extDec : α × List Bool → Bool)
    (x : α) (p₀ : List Bool) :
    descendFrom dim extDec x p₀ = (descendPure dim extDec x)^[dim x] p₀ := by
  have hgen : ∀ k, iterUnary (descendStep dim extDec) Prod.snd (x, p₀) k =
      (descendPure dim extDec x)^[k] p₀ := fun k ↦ by
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih, Function.iterate_succ_apply']; rfl
  exact hgen (dim x)

private lemma iterate_descendPure_of_le {α : Type} (dim : α → ℕ) (extDec : α × List Bool → Bool)
    (x : α) {q : List Bool} (hq : dim x ≤ q.length) (k : ℕ) :
    (descendPure dim extDec x)^[k] q = q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, descendPure]
    simp [Nat.not_lt.mpr hq]

private lemma length_iterate_descendPure {α : Type} (dim : α → ℕ) (extDec : α × List Bool → Bool)
    (x : α) (m : ℕ) (p : List Bool) (hm : p.length + m = dim x) :
    ((descendPure dim extDec x)^[m] p).length = dim x := by
  induction m generalizing p with
  | zero => simpa using hm
  | succ m ih =>
    rw [Function.iterate_succ_apply, descendPure, decide_eq_true (by omega)]
    simp only [↓reduceIte]
    split_ifs <;> exact ih _ (by simp; omega)

private lemma head?_eq_some_zero {β : Type*} :
    ∀ {l : List β} (_ : 0 < l.length), l.head? = some l[0]
  | [], hl => (Nat.not_lt_zero 0 hl).elim
  | _ :: _, _ => rfl

private lemma head?_extLeavesAux_eq_some_descendFrom {α : Type} {sols : α → Finset (List Bool)}
    {dim : α → ℕ} {extDec : α × List Bool → Bool} {x : α}
    (hsolLen : ∀ w ∈ sols x, w.length = dim x)
    (hspec : ∀ p : List Bool, p.length ≤ dim x → (extDec (x, p) = true ↔ ∃ w ∈ sols x, p <+: w))
    {m : ℕ} {p : List Bool} (hm : p.length + m = dim x) (hext : extDec (x, p) = true) :
    (extLeavesAux extDec x m p).head? = some (descendFrom dim extDec x p) := by
  have hit : ∀ m p, p.length + m = dim x → extDec (x, p) = true →
      (extLeavesAux extDec x m p).head? = some ((descendPure dim extDec x)^[m] p) := by
    intro m; induction m with
    | zero =>
      intro p _ hep; simp [extLeavesAux, hep]
    | succ m ih =>
      intro p hpm hep
      rw [extLeavesAux, Function.iterate_succ_apply, descendPure, decide_eq_true (by omega)]
      simp only [↓reduceIte]
      by_cases hf : extDec (x, p ++ [false]) = true
      · simp only [hf, ↓reduceIte]
        have hne : extLeavesAux extDec x m (p ++ [false]) ≠ [] := by
          intro hnil; rw [extLeavesAux_eq_nil_iff hsolLen hspec (by simp; omega)] at hnil
          rw [hnil] at hf; cases hf
        rw [List.head?_append_of_ne_nil _ hne]
        exact ih (p ++ [false]) (by simp; omega) hf
      · have hff : extDec (x, p ++ [false]) = false := Bool.eq_false_iff.mpr hf
        simp only [hff, Bool.false_eq_true, ↓reduceIte]
        have h0 : extLeavesAux extDec x m (p ++ [false]) = [] :=
          (extLeavesAux_eq_nil_iff hsolLen hspec (by simp; omega)).mpr hff
        have ht : extDec (x, p ++ [true]) = true := by
          rcases (hspec p (by omega)).mp hep with ⟨w, hw, t, ht_eq⟩
          have hne : t ≠ [] := by
            have hl := hsolLen w hw; rw [← ht_eq, List.length_append] at hl
            intro hnil; rw [hnil, List.length_nil] at hl; omega
          cases t with
          | nil => exact (hne rfl).elim
          | cons b t' =>
            cases b
            · have hf' : extDec (x, p ++ [false]) = true :=
                (hspec (p ++ [false]) (by simp; omega)).mpr ⟨w, hw, t', by simpa using ht_eq⟩
              rw [hff] at hf'; cases hf'
            · exact (hspec (p ++ [true]) (by simp; omega)).mpr ⟨w, hw, t', by simpa using ht_eq⟩
        rw [h0, List.nil_append]
        exact ih (p ++ [true]) (by simp; omega) ht
  have h1 := hit m p hm hext
  have hdeq : dim x = p.length + m := by omega
  rw [descendFrom_eq_iterate, hdeq, Function.iterate_add_apply,
    iterate_descendPure_of_le dim extDec x (length_iterate_descendPure dim extDec x m p hm).ge]
  exact h1

private lemma getElem_append_left_of_eq {β : Type*} {l l₀ l₁ : List β} (hl : l = l₀ ++ l₁)
    {k : ℕ} (hk : k < l.length) (hk0 : k < l₀.length) : l[k] = l₀[k] := by
  subst hl; exact List.getElem_append_left hk0

private lemma getElem_append_right_of_eq {β : Type*} {l l₀ l₁ : List β} (hl : l = l₀ ++ l₁)
    {k : ℕ} (hk : k < l.length) (hk0 : ¬ k < l₀.length) :
    l[k] = l₁[k - l₀.length]'(by subst hl; simp only [List.length_append] at hk; omega) := by
  subst hl; exact List.getElem_append_right (Nat.le_of_not_lt hk0)

private lemma extLeavesAux_next_step {α : Type} {sols : α → Finset (List Bool)} {dim : α → ℕ}
    {extDec : α × List Bool → Bool} {x : α} (hsolLen : ∀ w ∈ sols x, w.length = dim x)
    (hspec : ∀ p : List Bool, p.length ≤ dim x → (extDec (x, p) = true ↔ ∃ w ∈ sols x, p <+: w))
    (m : ℕ) (p : List Bool) (hm : p.length + m = dim x) (k : ℕ)
    (hk : k < (extLeavesAux extDec x m p).length) :
    let L := extLeavesAux extDec x m p
    let w := L[k]
    (∀ hk1 : k + 1 < L.length, ∃ i, p.length ≤ i ∧ i < dim x ∧
      hasSplitAt extDec x w i = true ∧
      (∀ j, i < j → j < dim x → hasSplitAt extDec x w j = false) ∧
      descendFrom dim extDec x (takePrefix w i ++ [true]) = L[k + 1]) ∧
    (k + 1 = L.length → ∀ j, p.length ≤ j → j < dim x → hasSplitAt extDec x w j = false) := by
  induction m generalizing p k with
  | zero =>
    have hlen : (extLeavesAux extDec x 0 p).length ≤ 1 := by
      dsimp only [extLeavesAux]; split_ifs <;> simp
    have hpe : p.length = dim x := by omega
    refine ⟨fun hk1 ↦ by omega, fun _ j hj1 hj2 ↦ by omega⟩
  | succ m ih =>
    dsimp only
    let L0 := extLeavesAux extDec x m (p ++ [false])
    let L1 := extLeavesAux extDec x m (p ++ [true])
    have hex_eq : extLeavesAux extDec x (m + 1) p = L0 ++ L1 := rfl
    have hm0 : (p ++ [false]).length + m = dim x := by simp; omega
    have hm1 : (p ++ [true]).length + m = dim x := by simp; omega
    by_cases hk0 : k < L0.length
    · have hget : (extLeavesAux extDec x (m + 1) p)[k] = L0[k] :=
        getElem_append_left_of_eq hex_eq hk hk0
      have hmem0 : L0[k] ∈ L0 := List.getElem_mem hk0
      have hw0 := (mem_extLeavesAux hsolLen hspec hm0 L0[k]).mp hmem0
      have hlen0 : L0[k].length = dim x := hsolLen _ hw0.1
      have htake0 : takePrefix L0[k] p.length = p := by
        rw [takePrefix_eq_take (by omega)]
        rcases hw0.2 with ⟨t, ht⟩
        rw [← ht]; simp
      have hbit0 : L0[k].getD p.length false = false := by
        rcases hw0.2 with ⟨t, ht⟩
        rw [← ht, List.getD_eq_getElem?_getD, List.append_assoc, List.singleton_append,
          List.getElem?_append_right (by simp)]
        simp
      have hIH := ih (p ++ [false]) hm0 k hk0
      simp only [List.length_append, List.length_singleton] at hIH
      constructor
      · intro hk1
        have hk1' : k + 1 < L0.length + L1.length := by simpa [hex_eq] using hk1
        by_cases hk0' : k + 1 < L0.length
        · rcases hIH.1 hk0' with ⟨i, hi1, hi2, hsi, hmax, hdesc⟩
          refine ⟨i, by omega, hi2, ?_, ?_, ?_⟩
          · rwa [hget]
          · simpa [hget] using hmax
          · rw [hget, hdesc]
            exact (getElem_append_left_of_eq hex_eq hk1 hk0').symm
        · have hk0_eq : k + 1 = L0.length := by omega
          have hL1_ne : L1 ≠ [] := by
            intro hnil
            have hL1_len : L1.length = 0 := by simp [hnil]
            omega
          have ht1 : extDec (x, p ++ [true]) = true := by
            by_contra hf
            have hff := Bool.eq_false_iff.mpr hf
            exact hL1_ne ((extLeavesAux_eq_nil_iff hsolLen hspec hm1).mpr hff)
          have hmax0 := hIH.2 hk0_eq
          refine ⟨p.length, le_rfl, by omega, ?_, ?_, ?_⟩
          · rw [hget, hasSplitAt, hbit0, htake0]; simp [ht1]
          · intro j hj1 hj2; rw [hget]; exact hmax0 j hj1 hj2
          · rw [hget, htake0]
            have hhead := head?_extLeavesAux_eq_some_descendFrom hsolLen hspec hm1 ht1
            have hL1_pos : 0 < L1.length := List.length_pos_of_ne_nil hL1_ne
            rw [head?_eq_some_zero hL1_pos] at hhead
            have heq := Option.some.inj hhead
            rw [← heq]
            have hget1 := getElem_append_right_of_eq hex_eq hk1 hk0'
            have hidx : k + 1 - L0.length = 0 := by omega
            simp only [hidx] at hget1
            exact hget1.symm
      · intro hk_end j hj1 hj2
        have hk_end' : k + 1 = L0.length + L1.length := by simpa [hex_eq] using hk_end
        have hL1_nil : L1 = [] := by
          rcases Nat.lt_or_ge (k + 1) L0.length with hlt | hge
          · omega
          · exact List.eq_nil_of_length_eq_zero (by omega)
        have hk0_eq : k + 1 = L0.length := by
          simp only [hL1_nil, List.length_nil, Nat.add_zero] at hk_end'
          exact hk_end'
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hj1'
        · have hf : extDec (x, p ++ [true]) = false :=
            (extLeavesAux_eq_nil_iff hsolLen hspec hm1).mp hL1_nil
          rw [hget, hasSplitAt, htake0, hf]; simp
        · rw [hget]; exact hIH.2 hk0_eq j hj1' hj2
    · have hk' : k < L0.length + L1.length := by simpa [hex_eq] using hk
      have hk1 : k - L0.length < L1.length := by omega
      have hget : (extLeavesAux extDec x (m + 1) p)[k] = L1[k - L0.length] :=
        getElem_append_right_of_eq hex_eq hk hk0
      have hmem1 : L1[k - L0.length] ∈ L1 := List.getElem_mem hk1
      have hw1 := (mem_extLeavesAux hsolLen hspec hm1 L1[k - L0.length]).mp hmem1
      have hbit1 : L1[k - L0.length].getD p.length false = true := by
        rcases hw1.2 with ⟨t, ht⟩
        rw [← ht, List.getD_eq_getElem?_getD, List.append_assoc, List.singleton_append,
          List.getElem?_append_right (by simp)]
        simp
      have hIH := ih (p ++ [true]) hm1 (k - L0.length) hk1
      simp only [List.length_append, List.length_singleton] at hIH
      constructor
      · intro hlt
        have hlt' : k + 1 < L0.length + L1.length := by simpa [hex_eq] using hlt
        have hlt1 : k - L0.length + 1 < L1.length := by omega
        rcases hIH.1 hlt1 with ⟨i, hi1, hi2, hsi, hmax, hdesc⟩
        refine ⟨i, by omega, hi2, ?_, ?_, ?_⟩
        · rwa [hget]
        · simpa [hget] using hmax
        · rw [hget, hdesc]
          have hget1 := getElem_append_right_of_eq hex_eq hlt (by omega)
          have hidx : k + 1 - L0.length = k - L0.length + 1 := by omega
          simp only [hidx] at hget1
          exact hget1.symm
      · intro hlen j hj1 hj2
        have hlen' : k + 1 = L0.length + L1.length := by simpa [hex_eq] using hlen
        have hlen1 : k - L0.length + 1 = L1.length := by omega
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hj1'
        · rw [hget, hasSplitAt, hbit1]; simp
        · rw [hget]; exact hIH.2 hlen1 j hj1' hj2

private lemma computability_takePrefix :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ takePrefix p.1 p.2) :=
  (computableInPolyTime_snd (id : List Bool → List Bool) unaryUnit).build_bool_list
    (((computableInPolyTime_fst (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      |>.comp (computableInPolyTime_fst (id : List Bool → List Bool) unaryUnit)).prodMk
      (computableInPolyTime_snd
        (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit)).comp
      computableInPolyTime_list_getD)

private lemma computability_hasSplitAt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {extDec : α × List Bool → Bool}
    (hext :
      ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool extDec) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList ea (id : List Bool → List Bool)) unaryUnit)
      encodeBool (fun q ↦ hasSplitAt extDec q.1.1 q.1.2 q.2) := by
  let _ : Fintype αΓ := Fintype.ofFinite αΓ
  let enc := encodeProdList (encodeProdList ea (id : List Bool → List Bool)) unaryUnit
  have hx : ComputableInPolyTime enc ea (fun q : (α × List Bool) × ℕ ↦ q.1.1) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : (α × List Bool) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  have hi : ComputableInPolyTime enc unaryUnit (fun q : (α × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd _ _
  have hbit : ComputableInPolyTime enc encodeBool
      (fun q : (α × List Bool) × ℕ ↦ !(q.1.2.getD q.2 false)) :=
    ((hw.prodMk hi).comp computableInPolyTime_list_getD).not
  have htp : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : (α × List Bool) × ℕ ↦ takePrefix q.1.2 q.2 ++ [true]) :=
    (((hw.prodMk hi).comp computability_takePrefix).prodMk
      (computableInPolyTime_const enc (id : List Bool → List Bool) [true])).comp
      computableInPolyTime_list_append
  exact hbit.and ((hx.prodMk htp).comp hext)

end FlashlightPrimitives

/-- **Flashlight search**: if `sols x` consists of bitstrings of length `dim x`, `dim` is
computable in polynomial time, and prefix extension `p <+: ∃ w ∈ sols x` is decidable in polynomial
time on all prefixes `p` of length `≤ dim x`, then `sols` is polynomial-delay enumerable. -/
theorem polyDelayEnumerable_of_prefixExtension {α αΓ : Type} {ea : α → List αΓ}
    {sols : α → Finset (List Bool)} {dim : α → ℕ} {extDec : α × List Bool → Bool}
    (hdim : ComputableInPolyTime ea unaryUnit dim)
    (hext : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool extDec)
    (hsolLen : ∀ x, ∀ w ∈ sols x, w.length = dim x)
    (hspec : ∀ x (p : List Bool), p.length ≤ dim x →
      (extDec (x, p) = true ↔ ∃ w ∈ sols x, p <+: w)) :
    PolyDelayEnumerable ea sols := by
  rcases computableInPolyTime_iff.mp hdim with ⟨Mdim⟩
  let _ := Mdim.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Mdim.inputAlphabet
  rcases hdim.exists_output_length_poly with ⟨Bd, hBd⟩
  have hBd_le : ∀ x, dim x ≤ Bd.eval (ea x).length := fun x ↦ by
    simpa [length_unaryUnit] using hBd x
  let encP := encodeProdList ea (id : List Bool → List Bool)
  have hdesc_P : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p ↦ descendFrom dim extDec p.1 p.2) := by
    let encS := encodeProdList (encodeProdList encP unaryUnit) (id : List Bool → List Bool)
    have hacc : ComputableInPolyTime encS (id : List Bool → List Bool)
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦ q.2) := computableInPolyTime_snd _ _
    have hx : ComputableInPolyTime encS ea (fun q : ((α × List Bool) × ℕ) × List Bool ↦ q.1.1.1) :=
      ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
        (computableInPolyTime_fst _ _)
    have hlt : ComputableInPolyTime encS encodeBool
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦ decide (q.2.length < dim q.1.1.1)) :=
      ((hacc.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
        (hx.comp hdim)).comp computableInPolyTime_lt_unary
    have haccF : ComputableInPolyTime encS (id : List Bool → List Bool)
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦ q.2 ++ [false]) :=
      (hacc.prodMk (computableInPolyTime_const encS (id : List Bool → List Bool) [false])).comp
        computableInPolyTime_list_append
    have haccT : ComputableInPolyTime encS (id : List Bool → List Bool)
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦ q.2 ++ [true]) :=
      (hacc.prodMk (computableInPolyTime_const encS (id : List Bool → List Bool) [true])).comp
        computableInPolyTime_list_append
    have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) (descendStep dim extDec) :=
      hlt.ite (((hx.prodMk haccF).comp hext).ite haccF haccT) hacc
    refine ((computableInPolyTime_fst ea (id : List Bool → List Bool)).comp hdim).iterate_unary
      (computableInPolyTime_snd ea (id : List Bool → List Bool)) hstep (Polynomial.X + Bd) ?_
    intro ⟨x, p₀⟩ j hj
    have hlen_j : ∀ k, (iterUnary (descendStep dim extDec) Prod.snd (x, p₀) k).length ≤
        p₀.length + k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [iterUnary_succ]; dsimp only [descendStep]
        split_ifs <;> (try simp) <;> omega
    have hbd : j ≤ Bd.eval (encP (x, p₀)).length :=
      hj.trans ((hBd_le x).trans (Bd.monotone_eval_nat (by simp [encP])))
    have hp₀ : p₀.length ≤ (encP (x, p₀)).length := by simp [encP]
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    exact (hlen_j j).trans (Nat.add_le_add hp₀ hbd)
  have hhas_P : ComputableInPolyTime encP encodeBool (fun p ↦ hasAnySplit dim extDec p.1 p.2) :=
    ((computableInPolyTime_fst ea (id : List Bool → List Bool)).comp hdim).exists_lt
      (computability_hasSplitAt hext)
  have hsplit_P : ComputableInPolyTime encP (id : List Bool → List Bool)
      (fun p ↦ splitPrefix dim extDec p.1 p.2) := by
    let encS := encodeProdList (encodeProdList encP unaryUnit) (id : List Bool → List Bool)
    have hq1 : ComputableInPolyTime encS (encodeProdList encP unaryUnit)
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦ q.1) := computableInPolyTime_fst _ _
    have hacc : ComputableInPolyTime encS (id : List Bool → List Bool)
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦ q.2) := computableInPolyTime_snd _ _
    have hw : ComputableInPolyTime encS (id : List Bool → List Bool)
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦ q.1.1.2) :=
      (hq1.comp (computableInPolyTime_fst _ _)).comp (computableInPolyTime_snd _ _)
    have hi : ComputableInPolyTime encS unaryUnit
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦ q.1.2) :=
      hq1.comp (computableInPolyTime_snd _ _)
    have hcond : ComputableInPolyTime encS encodeBool
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦ hasSplitAt extDec q.1.1.1 q.1.1.2 q.1.2) :=
      hq1.comp (computability_hasSplitAt hext)
    have htp : ComputableInPolyTime encS (id : List Bool → List Bool)
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦ takePrefix q.1.1.2 q.1.2 ++ [true]) :=
      (((hw.prodMk hi).comp computability_takePrefix).prodMk
        (computableInPolyTime_const encS (id : List Bool → List Bool) [true])).comp
        computableInPolyTime_list_append
    refine ((computableInPolyTime_fst ea (id : List Bool → List Bool)).comp hdim).iterate_unary
      (computableInPolyTime_const encP (id : List Bool → List Bool) [])
      (hcond.ite htp hacc) Bd ?_
    intro ⟨x, w⟩ j hj
    have hlen_j : ∀ k ≤ dim x,
        (iterUnary (splitPrefixStep extDec) (fun _ ↦ []) (x, w) k).length ≤ dim x := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; rw [iterUnary_succ]; dsimp only [splitPrefixStep]
        split_ifs
        · simp [takePrefix]; omega
        · exact ih (by omega)
    exact (hlen_j j hj).trans ((hBd_le x).trans (Bd.monotone_eval_nat (by simp)))
  let start : α → List Bool := fun x ↦
    if extDec (x, []) then true :: descendFrom dim extDec x [] else [false]
  let next : α × List Bool → Bool × List Bool × List Bool := fun (x, st) ↦
    if st.headD false then
      (true, st.tail,
        if hasAnySplit dim extDec x st.tail then
          true :: descendFrom dim extDec x (splitPrefix dim extDec x st.tail)
        else [false])
    else (false, [], [false])
  have hstart_C : ComputableInPolyTime ea (id : List Bool → List Bool) start := by
    have he0 : ComputableInPolyTime ea encodeBool (fun x ↦ extDec (x, [])) :=
      ((computableInPolyTime_id ea).prodMk
        (computableInPolyTime_const ea (id : List Bool → List Bool) [])).comp hext
    have hd0 : ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ true :: descendFrom dim extDec x []) :=
      ((computableInPolyTime_const ea encodeBool true).prodMk
        (((computableInPolyTime_id ea).prodMk
          (computableInPolyTime_const ea (id : List Bool → List Bool) [])).comp hdesc_P)).comp
        computableInPolyTime_list_cons
    exact he0.ite hd0 (computableInPolyTime_const ea (id : List Bool → List Bool) [false])
  have hnext_C : ComputableInPolyTime encP
      (encodeProdList encodeBool (encodeProdList (id : List Bool → List Bool)
        (id : List Bool → List Bool))) next := by
    have hhd : ComputableInPolyTime encP encodeBool (fun p : α × List Bool ↦ p.2.headD false) :=
      (computableInPolyTime_snd ea (id : List Bool → List Bool)).comp
        computableInPolyTime_list_headD
    have htl : ComputableInPolyTime encP (id : List Bool → List Bool)
        (fun p : α × List Bool ↦ p.2.tail) :=
      (computableInPolyTime_snd ea (id : List Bool → List Bool)).comp
        computableInPolyTime_list_tail
    have hpair_tl : ComputableInPolyTime encP encP (fun p : α × List Bool ↦ (p.1, p.2.tail)) :=
      (computableInPolyTime_fst ea (id : List Bool → List Bool)).prodMk htl
    have hnxt_st : ComputableInPolyTime encP (id : List Bool → List Bool)
        (fun p : α × List Bool ↦
          if hasAnySplit dim extDec p.1 p.2.tail then
            true :: descendFrom dim extDec p.1 (splitPrefix dim extDec p.1 p.2.tail)
          else [false]) :=
      (hpair_tl.comp hhas_P).ite
        (((computableInPolyTime_const encP encodeBool true).prodMk
          (((computableInPolyTime_fst ea (id : List Bool → List Bool)).prodMk
            (hpair_tl.comp hsplit_P)).comp hdesc_P)).comp
          computableInPolyTime_list_cons)
        (computableInPolyTime_const encP (id : List Bool → List Bool) [false])
    have hc1 := hhd
    have hc2 := hhd.ite htl (computableInPolyTime_const encP (id : List Bool → List Bool) [])
    have hc3 := hhd.ite hnxt_st
      (computableInPolyTime_const encP (id : List Bool → List Bool) [false])
    exact (hc1.prodMk (hc2.prodMk hc3)).of_eq fun ⟨x, st⟩ ↦ by
      rcases Bool.eq_false_or_eq_true (st.head?.getD false) with h | h <;> simp [next, h]
  refine ⟨start, next, Polynomial.C 1 + Bd,
    fun x ↦ (extLeavesAux extDec x (dim x) []).length, hstart_C, hnext_C, fun x ↦ ?_⟩
  dsimp only
  have hsol_x : ∀ w ∈ sols x, w.length = dim x := hsolLen x
  have hspec_x : ∀ p : List Bool, p.length ≤ dim x →
      (extDec (x, p) = true ↔ ∃ w ∈ sols x, p <+: w) := hspec x
  have hm0 : ([] : List Bool).length + dim x = dim x := by simp
  by_cases hLnil : extLeavesAux extDec x (dim x) [] = []
  · have hK0 : (extLeavesAux extDec x (dim x) []).length = 0 := by simp [hLnil]
    have hex0 : extDec (x, []) = false := (extLeavesAux_eq_nil_iff hsol_x hspec_x hm0).mp hLnil
    have hst0 : enumState start next x 0 = [false] := by simp [start, hex0]
    refine ⟨fun _ hk ↦ by omega, by rw [hK0, hst0]; simp [next], fun k hk ↦ ?_,
      by rw [hK0]; simp [enumOutputs], ?_⟩
    · obtain rfl : k = 0 := by omega
      simp [hst0]
    · rw [hK0]
      simp only [enumOutputs, List.range_zero, List.map_nil, List.toFinset_nil]
      symm; rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hmem := (mem_extLeavesAux hsol_x hspec_x hm0 w).mpr ⟨hw, List.nil_prefix⟩
      rw [hLnil] at hmem; simp at hmem
  · have hLpos : 0 < (extLeavesAux extDec x (dim x) []).length :=
      List.length_pos_of_ne_nil hLnil
    have hex1 : extDec (x, []) = true := by
      by_contra hf
      exact hLnil ((extLeavesAux_eq_nil_iff hsol_x hspec_x hm0).mpr (Bool.eq_false_iff.mpr hf))
    have hst_inv : ∀ k (hk : k < (extLeavesAux extDec x (dim x) []).length),
        enumState start next x k = true :: (extLeavesAux extDec x (dim x) [])[k] := fun k ↦ by
      induction k with
      | zero =>
        intro hk
        have hhead := head?_extLeavesAux_eq_some_descendFrom hsol_x hspec_x hm0 hex1
        rw [head?_eq_some_zero hk] at hhead
        simp [start, hex1, Option.some.inj hhead]
      | succ k ih =>
        intro hk
        have hk' : k < (extLeavesAux extDec x (dim x) []).length := by omega
        have hstep := extLeavesAux_next_step hsol_x hspec_x (dim x) [] hm0 k hk'
        dsimp only at hstep
        rcases hstep.1 hk with ⟨i, -, hi2, hsi, hmax, hdesc⟩
        have hfind : findLastSplit
            (hasSplitAt extDec x (extLeavesAux extDec x (dim x) [])[k]) (dim x) = some i :=
          findLastSplit_eq_some hi2 hsi hmax
        have hany : hasAnySplit dim extDec x (extLeavesAux extDec x (dim x) [])[k] = true := by
          rw [hasAnySplit, any_range_eq_isSome_findLastSplit, hfind]; rfl
        have hspl : splitPrefix dim extDec x (extLeavesAux extDec x (dim x) [])[k] =
            takePrefix (extLeavesAux extDec x (dim x) [])[k] i ++ [true] := by
          rw [splitPrefix, iterUnary_splitPrefixStep, hfind]
        rw [enumState_succ, ih hk']
        simp only [next, List.headD_cons, List.tail_cons, ↓reduceIte, hany, hspl]
        rw [hdesc]
    have hst_end : enumState start next x (extLeavesAux extDec x (dim x) []).length = [false] := by
      have hk1 : (extLeavesAux extDec x (dim x) []).length - 1 <
          (extLeavesAux extDec x (dim x) []).length := by omega
      have hkeq : (extLeavesAux extDec x (dim x) []).length =
          ((extLeavesAux extDec x (dim x) []).length - 1) + 1 := by omega
      have hstep := extLeavesAux_next_step hsol_x hspec_x (dim x) [] hm0
        ((extLeavesAux extDec x (dim x) []).length - 1) hk1
      dsimp only at hstep
      have hno := hstep.2 hkeq.symm
      have hfind : findLastSplit (hasSplitAt extDec x
          (extLeavesAux extDec x (dim x) [])[(extLeavesAux extDec x (dim x) []).length - 1])
          (dim x) = none :=
        findLastSplit_eq_none fun j hj ↦ hno j (Nat.zero_le _) hj
      have hany : hasAnySplit dim extDec x
          (extLeavesAux extDec x (dim x) [])[(extLeavesAux extDec x (dim x) []).length - 1] =
          false := by
        rw [hasAnySplit, any_range_eq_isSome_findLastSplit, hfind]; rfl
      rw [hkeq, enumState_succ, hst_inv _ hk1]
      simp [next, hany]
    have hout_eq :
        enumOutputs start next x (extLeavesAux extDec x (dim x) []).length =
          extLeavesAux extDec x (dim x) [] := by
      refine List.ext_getElem (length_enumOutputs ..) fun k hk1 hk2 ↦ ?_
      simp only [enumOutputs_def, List.getElem_map, List.getElem_range, hst_inv k hk2,
        next, List.headD_cons, List.tail_cons, ↓reduceIte]
    refine ⟨fun k hk ↦ ?_, by rw [hst_end]; simp [next], fun k hk ↦ ?_, ?_, ?_⟩
    · rw [hst_inv k hk]; simp [next]
    · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · rw [hst_inv k hlt, List.length_cons]
        have hw_len : (extLeavesAux extDec x (dim x) [])[k].length = dim x :=
          hsol_x _ ((mem_extLeavesAux hsol_x hspec_x hm0 _).mp (List.getElem_mem hlt)).1
        have hbd := hBd_le x
        simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
      · rw [hst_end]; simp [Polynomial.eval_add]
    · rw [hout_eq]; exact nodup_extLeavesAux hsol_x hspec_x (dim x) [] hm0
    · rw [hout_eq]; ext w
      simp only [List.mem_toFinset, mem_extLeavesAux hsol_x hspec_x hm0 w,
        List.nil_prefix, and_true]

/-! ### 3. Exponential-Output Base Witness (`allBitstrings`) -/

/-- The finite set of all Boolean lists of length `n`, having cardinality `2^n`. -/
@[expose] def bitstringsOfLength : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (bitstringsOfLength n).image (false :: ·) ∪ (bitstringsOfLength n).image (true :: ·)

/-- Membership in `bitstringsOfLength n` holds if and only if `w.length = n`. -/
@[simp, grind =]
theorem mem_bitstringsOfLength_iff {n : ℕ} {w : List Bool} :
    w ∈ bitstringsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [bitstringsOfLength]
  | succ n ih =>
    rw [bitstringsOfLength, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    cases w with
    | nil => simp
    | cons b ws =>
      cases b <;> simp [ih]

/-- Cardinality of `bitstringsOfLength n` equals `2 ^ n`. -/
@[simp]
theorem card_bitstringsOfLength (n : ℕ) : (bitstringsOfLength n).card = 2 ^ n := by
  induction n with
  | zero => simp [bitstringsOfLength]
  | succ n ih =>
    rw [bitstringsOfLength, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (List.cons_injective),
      Finset.card_image_of_injective _ (List.cons_injective), ih, pow_succ, mul_two]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨v, -, h⟩
    cases h

/-- Witness (under standard Lean axioms) showing exponential-size solution families
  `bitstringsOfLength n` (`2^n`
elements) are polynomial-delay enumerable via `polyDelayEnumerable_of_prefixExtension`. -/
theorem polyDelayEnumerable_allBitstrings :
    PolyDelayEnumerable unaryUnit bitstringsOfLength := by
  have hext : ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      encodeBool (fun p : ℕ × List Bool ↦ decide (p.2.length ≤ p.1)) :=
    (((computableInPolyTime_snd unaryUnit (id : List Bool → List Bool)).comp
      (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
      (computableInPolyTime_fst unaryUnit (id : List Bool → List Bool))).comp
      computableInPolyTime_le_unary
  refine polyDelayEnumerable_of_prefixExtension (computableInPolyTime_id unaryUnit) hext
    (fun _ _ hw ↦ mem_bitstringsOfLength_iff.mp hw) fun n p _ ↦ ?_
  simp only [decide_eq_true_eq, mem_bitstringsOfLength_iff]
  refine ⟨fun hpn ↦ ⟨p ++ List.replicate (n - p.length) false, by simp [hpn],
      List.prefix_append p _⟩,
    fun ⟨w, hwn, hpw⟩ ↦ hwn ▸ hpw.length_le⟩

end Computability
