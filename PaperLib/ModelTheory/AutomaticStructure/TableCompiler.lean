module

public import PaperLib.ModelTheory.AutomaticStructure.Convolution
public import Mathlib.Computability.Primrec.List

import TauCeti.Computability.Primrec.Bitwise

/-!
# Primitive-Recursive Table Compiler for Synchronous Finite Automata

This module develops an explicit primitive-recursive table-tuple representation
`FinDFA.TableTuple := ℕ × List (List ℕ) × ℕ × List Bool` for deterministic finite automata
(`FinDFA`) and synchronous tuple-convolution automata over `Fin n → Option (Fin a)`:

1. **Base-`(a + 1)` tuple indexing** (`FinDFA.tupleOptEquivFin`,
   `FinDFA.tupleOptEquivFin_apply_snoc`, `FinDFA.tupleOptEquivFin_digit`,
   `FinDFA.tupleOptEquivFin_const_none`, `FinDFA.tupleOptEquivFin_eq_allNone_iff`,
   `FinDFA.tupleOptEquivFin_apply_comp`): an explicit bijection
   `(Fin n → Option (Fin a)) ≃ Fin ((a + 1) ^ n)` together with snoc, digit extraction, all-`none`
   characterization, and coordinate-composition recurrence formulas.
2. **Valid transition tables and direct `IsTableCode` evaluation** (`FinDFA.TableTuple`,
   `FinDFA.tblStep`, `FinDFA.tblAcc`, `FinDFA.evalTable`, `FinDFA.tableOfDFA`,
   `FinDFA.ValidTableFor`, `FinDFA.validTableFor_of_tableOfDFA`, `FinDFA.validTableFor_evalBool`):
   evaluation invariant matching raw table tuples `M` against `T : FinDFA γ`, together with
   primitive-recursive evaluation (`FinDFA.primrec_evalTable`).
3. **Primitive-recursive closure tables** (`FinDFA.emptyLangTable`, `FinDFA.prodTbl`,
   `FinDFA.prodInterTbl`, `FinDFA.prodUnionTbl`, `FinDFA.sdiffTbl`, `FinDFA.validDomainTable`,
   `FinDFA.pullbackTable`): explicit primitive-recursive table constructors matching
   `FinDFA.emptyLang`, `FinDFA.prod`, `FinDFA.prodInter`, `FinDFA.prodUnion`, `FinDFA.sdiff`,
   `FinDFA.validDomainConv`, and `FinDFA.pullbackConv`, with `FinDFA.IsTableCode` preservation,
   `evalTable` soundness theorems, and `Primrec` witnesses.

## Main declarations

* `FinDFA.TableTuple`, `FinDFA.tblStep`, `FinDFA.tblAcc`, `FinDFA.evalTable`,
  `FinDFA.primrec_tblStep`, `FinDFA.primrec₂_tblAcc`, `FinDFA.primrec_evalTable`:
  primitive-recursive raw table representation and execution.
* `FinDFA.tupleOptEquivFin`, `FinDFA.tupleOptEquivFin_apply_snoc`, `FinDFA.tupleOptEquivFin_digit`,
  `FinDFA.tupleOptEquivFin_const_none`, `FinDFA.tupleOptEquivFin_eq_allNone_iff`,
  `FinDFA.tupleOptEquivFin_apply_comp`: explicit `Fin`-indexing of `(Fin n → Option (Fin a))`.
* `FinDFA.tableOfDFA`, `FinDFA.ValidTableFor`, `FinDFA.validTableFor_of_tableOfDFA`,
  `FinDFA.validTableFor_evalBool`: table-validation invariant and evaluation soundness.
* `FinDFA.emptyLangTable`, `FinDFA.prodTbl`, `FinDFA.prodInterTbl`, `FinDFA.prodUnionTbl`,
  `FinDFA.sdiffTbl`, `FinDFA.validDomainTable`, `FinDFA.pullbackTable`: primitive-recursive closure
  operations on synchronous DFA tables.

## References

* Alexander Rybalov, *On the Diophantine problem related to power circuits*, arXiv:2601.00835
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace FinDFA

section TupleOptIndex

private def tupleOptVal (a : ℕ) : ∀ {n : ℕ}, (Fin n → Option (Fin a)) → ℕ
  | 0, _ => 0
  | _ + 1, x =>
    let d := match x (Fin.last _) with | none => a | some y => y.val
    tupleOptVal a (fun i ↦ x i.castSucc) * (a + 1) + d

private def tupleOptOfNat (a : ℕ) : ∀ n : ℕ, ℕ → Fin n → Option (Fin a)
  | 0, _, _ => Fin.elim0 (by assumption)
  | _ + 1, m, i =>
    Fin.lastCases (if h : m % (a + 1) < a then some ⟨m % (a + 1), h⟩ else none)
      (fun j ↦ tupleOptOfNat a _ (m / (a + 1)) j) i

private lemma tupleOptDigit_lt {a : ℕ} (o : Option (Fin a)) :
    (match o with | none => a | some y => y.val) < a + 1 := by
  cases o with | none => exact Nat.lt_succ_self a | some y => exact Nat.lt_succ_of_lt y.isLt

private lemma tupleOptVal_lt (a : ℕ) : ∀ {n : ℕ} (x : Fin n → Option (Fin a)),
    tupleOptVal a x < (a + 1) ^ n
  | 0, _ => Nat.one_pos
  | n + 1, x => by
    have ih := tupleOptVal_lt a (fun i : Fin n ↦ x i.castSucc)
    have hd := tupleOptDigit_lt (x (Fin.last n))
    rw [tupleOptVal, pow_succ]
    have hmul : (tupleOptVal a fun i : Fin n ↦ x i.castSucc) * (a + 1) + (a + 1) ≤
        (a + 1) ^ n * (a + 1) := Nat.succ_mul _ (a + 1) ▸ Nat.mul_le_mul_right (a + 1) ih
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) hmul

private lemma tupleOptVal_div (a : ℕ) {n : ℕ} (x : Fin (n + 1) → Option (Fin a)) :
    tupleOptVal a x / (a + 1) = tupleOptVal a (fun j ↦ x j.castSucc) := by
  rw [tupleOptVal, Nat.add_comm, Nat.mul_comm _ (a + 1),
    Nat.add_mul_div_left _ _ (Nat.succ_pos a),
    Nat.div_eq_of_lt (tupleOptDigit_lt (x (Fin.last n))), Nat.zero_add]

private lemma tupleOptVal_mod (a : ℕ) {n : ℕ} (x : Fin (n + 1) → Option (Fin a)) :
    tupleOptVal a x % (a + 1) = match x (Fin.last n) with | none => a | some y => y.val := by
  rw [tupleOptVal, Nat.add_comm, Nat.mul_comm _ (a + 1),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (tupleOptDigit_lt (x (Fin.last n)))]

private lemma tupleOptOfNat_tupleOptVal (a : ℕ) :
    ∀ {n : ℕ} (x : Fin n → Option (Fin a)), tupleOptOfNat a n (tupleOptVal a x) = x
  | 0, _ => funext fun i ↦ i.elim0
  | n + 1, x => by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · dsimp only [tupleOptOfNat]; rw [Fin.lastCases_last, tupleOptVal_mod]
      cases hx : x (Fin.last n) <;> simp
    · dsimp only [tupleOptOfNat]
      rw [Fin.lastCases_castSucc, tupleOptVal_div, tupleOptOfNat_tupleOptVal]

private lemma tupleOptVal_tupleOptOfNat (a : ℕ) :
    ∀ {n m : ℕ}, m < (a + 1) ^ n → tupleOptVal a (tupleOptOfNat a n m) = m
  | 0, m, hm => by simp at hm; exact hm.symm
  | n + 1, m, hm => by
    rw [pow_succ'] at hm
    have hcast : (fun j : Fin n ↦ tupleOptOfNat a (n + 1) m j.castSucc) =
        tupleOptOfNat a n (m / (a + 1)) := by ext j; simp [tupleOptOfNat]
    have hlast : (match tupleOptOfNat a (n + 1) m (Fin.last n) with
        | none => a | some y => y.val) = m % (a + 1) := by
      dsimp only [tupleOptOfNat]; rw [Fin.lastCases_last]
      split_ifs with h
      · rfl
      · have := Nat.mod_lt m (Nat.add_pos_right a Nat.one_pos); dsimp only; omega
    rw [tupleOptVal, hcast, tupleOptVal_tupleOptOfNat a (Nat.div_lt_of_lt_mul hm), hlast,
      Nat.div_add_mod']

/-- Explicit base-`(a + 1)` equivalence `(Fin n → Option (Fin a)) ≃ Fin ((a + 1) ^ n)`. -/
def tupleOptEquivFin (a n : ℕ) : (Fin n → Option (Fin a)) ≃ Fin ((a + 1) ^ n) where
  toFun x := ⟨tupleOptVal a x, tupleOptVal_lt a x⟩
  invFun j := tupleOptOfNat a n j.val
  left_inv x := tupleOptOfNat_tupleOptVal a x
  right_inv j := Fin.ext (tupleOptVal_tupleOptOfNat a j.isLt)

/-- Recurrence of `FinDFA.tupleOptEquivFin` under `Fin.snoc`. -/
@[simp, grind =]
theorem tupleOptEquivFin_apply_snoc (a n : ℕ) (x : Fin n → Option (Fin a))
    (o : Option (Fin a)) :
    (tupleOptEquivFin a (n + 1) (Fin.snoc x o)).val =
      (tupleOptEquivFin a n x).val * (a + 1) + match o with | none => a | some y => y.val := by
  change tupleOptVal a (Fin.snoc x o) = _
  rw [tupleOptVal]; simp only [Fin.snoc_last, Fin.snoc_castSucc]; rfl

private lemma tupleOptVal_digit {a : ℕ} :
    ∀ {r : ℕ} (y : Fin r → Option (Fin a)) (idx : Fin r),
      (tupleOptVal a y / (a + 1) ^ (r - 1 - idx.val)) % (a + 1) =
        match y idx with | none => a | some z => z.val
  | 0, _, idx => idx.elim0
  | r + 1, y, idx => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) idx
    · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
      exact tupleOptVal_mod a y
    · simp only [Fin.val_castSucc]
      have hj : r + 1 - 1 - j.val = (r - 1 - j.val) + 1 := by have := j.isLt; omega
      rw [hj, pow_succ', ← Nat.div_div_eq_div_mul, tupleOptVal_div]
      exact tupleOptVal_digit (fun i ↦ y i.castSucc) j

/-- Digit extraction for `FinDFA.tupleOptEquivFin` at coordinate `idx`. -/
@[simp, grind =]
theorem tupleOptEquivFin_digit {a r : ℕ} (y : Fin r → Option (Fin a)) (idx : Fin r) :
    ((tupleOptEquivFin a r y).val / (a + 1) ^ (r - 1 - idx.val)) % (a + 1) =
      match y idx with | none => a | some z => z.val :=
  tupleOptVal_digit y idx

private lemma tupleOptVal_const_none (a : ℕ) :
    ∀ n : ℕ, tupleOptVal a (fun _ : Fin n ↦ none) = (a + 1) ^ n - 1
  | 0 => rfl
  | n + 1 => by
    have hpos : 1 ≤ (a + 1) ^ n := Nat.one_le_pow n (a + 1) (Nat.succ_pos a)
    have hle : a + 1 ≤ (a + 1) ^ n * (a + 1) := Nat.le_mul_of_pos_left (a + 1) hpos
    rw [tupleOptVal, tupleOptVal_const_none a n, pow_succ, Nat.sub_mul, one_mul]; dsimp only; omega

/-- Value of `FinDFA.tupleOptEquivFin` on the all-`none` tuple `fun _ ↦ none`. -/
@[simp, grind =]
theorem tupleOptEquivFin_const_none (a n : ℕ) :
    (tupleOptEquivFin a n (fun _ ↦ none)).val = (a + 1) ^ n - 1 :=
  tupleOptVal_const_none a n

/-- A tuple encodes to `(a + 1) ^ n - 1` under `FinDFA.tupleOptEquivFin` iff it is
`fun _ ↦ none`. -/
theorem tupleOptEquivFin_eq_allNone_iff (a n : ℕ) (c : Fin n → Option (Fin a)) :
    (tupleOptEquivFin a n c).val = (a + 1) ^ n - 1 ↔ c = fun _ ↦ none := by
  rw [← tupleOptEquivFin_const_none a n, Fin.val_eq_val, EmbeddingLike.apply_eq_iff_eq]

/-- Recurrence of `FinDFA.tupleOptEquivFin` under coordinate composition `x ∘ f` encoded by list
`g : List ℕ`. -/
theorem tupleOptEquivFin_apply_comp {a m n : ℕ} (g : List ℕ) (hg : g.length = m)
    (f : Fin m → Fin n) (hf : ∀ j : Fin m, g[j.val]'(by omega) = (f j).val)
    (x : Fin n → Option (Fin a)) :
    (tupleOptEquivFin a m (x ∘ f)).val =
      g.foldl (fun acc idx ↦
        let d := ((tupleOptEquivFin a n x).val / (a + 1) ^ (n - 1 - idx)) % (a + 1)
        acc * (a + 1) + d) 0 := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m) (l : List ℕ) (hkl : l.length = k),
      (∀ i : Fin k, l[i.val]'(by omega) = (f ⟨i.val, by omega⟩).val) →
      tupleOptVal a (fun i : Fin k ↦ x (f ⟨i.val, by omega⟩)) =
        l.foldl (fun s idx ↦ s * (a + 1) +
          ((tupleOptVal a x / (a + 1) ^ (n - 1 - idx)) % (a + 1))) 0 := by
    intro k hk; induction k with
    | zero => intro l hkl _; obtain rfl : l = [] := List.length_eq_zero_iff.mp hkl; rfl
    | succ k ihk =>
      intro l hkl hl
      rcases List.eq_nil_or_concat l with rfl | ⟨l₀, u, hl_eq⟩
      · simp at hkl
      · rw [List.concat_eq_append] at hl_eq; subst hl_eq
        have hkl₀ : l₀.length = k := by simp at hkl; omega
        have hl₀ : ∀ i : Fin k, l₀[i.val]'(by omega) = (f ⟨i.val, by omega⟩).val := fun i ↦ by
          simpa [List.getElem_append_left (by omega : i.val < l₀.length)] using hl ⟨i.val, by omega⟩
        have hu : u = (f ⟨k, by omega⟩).val := by
          simpa [List.getElem_append_right (by omega : l₀.length ≤ k), hkl₀] using
            hl ⟨k, Nat.lt_succ_self k⟩
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          ← ihk (Nat.le_of_lt hk) l₀ hkl₀ hl₀, tupleOptVal]
        have hlt : u < n := hu ▸ (f ⟨k, by omega⟩).isLt
        have hfval : f ⟨k, hk⟩ = ⟨u, hlt⟩ := Fin.ext hu.symm
        simp [hfval, tupleOptVal_digit x ⟨u, hlt⟩]
  exact hgen m le_rfl g hg hf

end TupleOptIndex

section TableBasics

/-- Explicit raw DFA transition-table tuple `(stateCount, rows, start, accept)`. -/
abbrev TableTuple := ℕ × List (List ℕ) × ℕ × List Bool

/-- One transition step in raw table `M : FinDFA.TableTuple` at state `q` and symbol index
`c`. -/
@[expose]
def tblStep (M : TableTuple) (q c : ℕ) : ℕ :=
  (M.2.1.getD q []).getD c 0

/-- Definitional unfolding of `FinDFA.tblStep`. -/
theorem tblStep_def (M : TableTuple) (q c : ℕ) :
    tblStep M q c = (M.2.1.getD q []).getD c 0 := rfl

/-- Acceptance bit in raw table `M : FinDFA.TableTuple` at state `q`. -/
@[expose]
def tblAcc (M : TableTuple) (q : ℕ) : Bool :=
  M.2.2.2.getD q false

/-- Definitional unfolding of `FinDFA.tblAcc`. -/
theorem tblAcc_def (M : TableTuple) (q : ℕ) :
    tblAcc M q = M.2.2.2.getD q false := rfl

/-- Evaluates a raw table `M : FinDFA.TableTuple` on symbol-index list `w : List ℕ`. -/
@[expose]
def evalTable (M : TableTuple) (w : List ℕ) : Bool :=
  tblAcc M (w.foldl (tblStep M) M.2.2.1)

/-- Definitional unfolding of `FinDFA.evalTable`. -/
theorem evalTable_def (M : TableTuple) (w : List ℕ) :
    evalTable M w = tblAcc M (w.foldl (tblStep M) M.2.2.1) := rfl

@[simp, grind =]
theorem evalTable_nil (M : TableTuple) : evalTable M [] = tblAcc M M.2.2.1 := rfl

/-- Any valid transition table `M` over a `k`-letter alphabet maps states `< M.1` and symbols
`< k` to states `< M.1`. -/
theorem tblStep_lt_of_isTableCode {k : ℕ} {M : TableTuple} (hM : IsTableCode k M)
    {q j : ℕ} (hq : q < M.1) (hj : j < k) : tblStep M q j < M.1 := by
  rcases hM with ⟨hrows, hrowBound, _, _⟩
  have hr := hrowBound _ (List.getElem_mem (hrows.symm ▸ hq))
  have hxj := hr.2 _ (List.getElem_mem (hr.1.symm ▸ hj))
  simpa [tblStep, List.getD_eq_getElem?_getD, hrows.symm ▸ hq, hr.1.symm ▸ hj] using hxj

/-- Canonical raw `FinDFA.TableTuple` extracted from `T : FinDFA γ` along `e : γ ≃ Fin k`. -/
@[expose]
noncomputable def tableOfDFA {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) (T : FinDFA γ) : TableTuple :=
  (T.stateCount,
   List.ofFn fun q : Fin T.stateCount ↦ List.ofFn fun j : Fin k ↦ (T.step q (e.symm j)).val,
   T.start.val,
   List.ofFn T.accept)

@[simp, grind =]
theorem tableOfDFA_stateCount {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) (T : FinDFA γ) :
    (tableOfDFA e T).1 = T.stateCount := rfl

@[simp, grind =]
theorem tableOfDFA_start {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) (T : FinDFA γ) :
    (tableOfDFA e T).2.2.1 = T.start.val := rfl

@[simp, grind =]
theorem tblStep_tableOfDFA {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) (T : FinDFA γ)
    (q : Fin T.stateCount) (c : γ) :
    tblStep (tableOfDFA e T) q.val (e c).val = (T.step q c).val := by
  simp [tblStep, tableOfDFA, List.getD_eq_getElem?_getD, List.getElem_ofFn]

@[simp, grind =]
theorem tblAcc_tableOfDFA {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) (T : FinDFA γ)
    (q : Fin T.stateCount) :
    tblAcc (tableOfDFA e T) q.val = T.accept q := by
  simp [tblAcc, tableOfDFA, List.getD_eq_getElem?_getD, List.getElem_ofFn]

/-- Equivalence invariant asserting that raw table `M : FinDFA.TableTuple` is well-formed over a
`k`-letter alphabet and isomorphic (via a state bijection `p`) to `T : FinDFA γ` under
`e : γ ≃ Fin k`. -/
def ValidTableFor {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) (T : FinDFA γ) (M : TableTuple) : Prop :=
  M.1 = T.stateCount ∧
    M.2.1.length = M.1 ∧
    (∀ r ∈ M.2.1, r.length = k ∧ ∀ x ∈ r, x < M.1) ∧
    M.2.2.1 < M.1 ∧
    M.2.2.2.length = M.1 ∧
    ∃ p : Fin T.stateCount → Fin M.1, Function.Bijective p ∧
      (p T.start).val = M.2.2.1 ∧
      (∀ q c, (p (T.step q c)).val = tblStep M (p q).val (e c).val) ∧
      (∀ q, T.accept q = tblAcc M (p q).val)

/-- `FinDFA.tableOfDFA e T` satisfies `FinDFA.ValidTableFor e T`. -/
theorem validTableFor_of_tableOfDFA {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) (T : FinDFA γ) :
    ValidTableFor e T (tableOfDFA e T) := by
  refine ⟨rfl, by simp [tableOfDFA], fun r hr ↦ ?_, T.start.isLt, by simp [tableOfDFA],
    id, Function.bijective_id, rfl, fun q c ↦ ?_, fun q ↦ ?_⟩
  · rw [tableOfDFA] at hr
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨by simp, fun x hx ↦ ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact (T.step q (e.symm j)).isLt
  · simp
  · simp

/-- Any `ValidTableFor e T M` implies `IsTableCode k M`. -/
theorem ValidTableFor.isTableCode {γ : Type*} {k : ℕ} {e : γ ≃ Fin k} {T : FinDFA γ}
    {M : TableTuple} (hM : ValidTableFor e T M) : IsTableCode k M :=
  ⟨hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1⟩

/-- `FinDFA.tableOfDFA e T` satisfies `FinDFA.IsTableCode k`. -/
theorem isTableCode_tableOfDFA {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) (T : FinDFA γ) :
    IsTableCode k (tableOfDFA e T) :=
  (validTableFor_of_tableOfDFA e T).isTableCode

@[simp, grind =]
theorem evalTable_tableOfDFA {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) (T : FinDFA γ) (u : List γ) :
    evalTable (tableOfDFA e T) (u.map fun c ↦ (e c).val) = T.evalBool u := by
  have hev (q : Fin T.stateCount) (v : List γ) :
      (v.map fun c ↦ (e c).val).foldl (tblStep (tableOfDFA e T)) q.val =
        (T.evalFrom q v).val := by
    induction v generalizing q with
    | nil => rfl
    | cons c v ih =>
      simp only [List.map_cons, List.foldl_cons, evalFrom_cons, tblStep_tableOfDFA]
      exact ih (T.step q c)
  rw [evalTable, tableOfDFA_start, hev T.start u, evalBool_def, eval_def, tblAcc_tableOfDFA]

/-- Executing `FinDFA.evalTable` on a valid table `M` for `T` computes `T.evalBool`. -/
theorem validTableFor_evalBool {γ : Type*} {k : ℕ} {e : γ ≃ Fin k} {T : FinDFA γ}
    {M : TableTuple} (hM : ValidTableFor e T M) (u : List γ) :
    evalTable M (u.map fun c ↦ (e c).val) = T.evalBool u := by
  obtain ⟨_, _, _, _, _, p, _, hpStart, hpStep, hpAcc⟩ := hM
  have hev (q : Fin T.stateCount) (v : List γ) :
      (v.map fun c ↦ (e c).val).foldl (tblStep M) (p q).val = (p (T.evalFrom q v)).val := by
    induction v generalizing q with
    | nil => rfl
    | cons c v ih =>
      simp only [List.map_cons, List.foldl_cons, evalFrom_cons]
      rw [← hpStep q c]; exact ih (T.step q c)
  rw [evalTable, ← hpStart, hev T.start u, ← hpAcc]; rfl

/-- `FinDFA.tblStep` is primitive recursive. -/
theorem primrec_tblStep :
    Primrec fun y : (TableTuple × ℕ) × ℕ ↦ tblStep y.1.1 y.1.2 y.2 :=
  (Primrec.list_getD 0).comp
    ((Primrec.list_getD ([] : List ℕ)).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.fst))
    Primrec.snd

/-- `FinDFA.tblAcc` is primitive recursive. -/
theorem primrec₂_tblAcc : Primrec₂ fun (M : TableTuple) (q : ℕ) ↦ tblAcc M q :=
  ((Primrec.list_getD false).comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd).to₂

/-- `FinDFA.evalTable` is primitive recursive in `(M, w)`. -/
theorem primrec_evalTable : Primrec₂ evalTable := by
  have hfold : Primrec₂ fun (M : TableTuple) (w : List ℕ) ↦ w.foldl (tblStep M) M.2.2.1 :=
    (Primrec.list_foldl Primrec.snd
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (primrec_tblStep.comp
        ((Primrec.fst.comp Primrec.fst |>.pair (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.snd.comp Primrec.snd))).to₂).to₂
  exact (primrec₂_tblAcc.comp Primrec.fst hfold).to₂

private lemma ValidTableFor.tblStep_lt {γ : Type*} {k : ℕ} {e : γ ≃ Fin k} {T : FinDFA γ}
    {M : TableTuple} (hM : ValidTableFor e T M) {q j : ℕ} (hq : q < M.1) (hj : j < k) :
    tblStep M q j < M.1 :=
  tblStep_lt_of_isTableCode hM.isTableCode hq hj

private lemma mul_add_div_lt {x y B : ℕ} (hy : y < B) : (x * B + y) / B = x := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le y) hy
  rw [Nat.add_comm, Nat.mul_comm x B, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hy,
    Nat.zero_add]

private lemma mul_add_mod_lt {x y B : ℕ} (hy : y < B) : (x * B + y) % B = y := by
  rw [Nat.add_comm, Nat.mul_comm x B, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

private lemma mul_add_lt {a b A B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have hmul : a * B + B ≤ A * B := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B ha
  omega

private lemma list_foldl_congr {α β : Type*} {f g : β → α → β} {l : List α} {b : β}
    (h : ∀ acc, ∀ a ∈ l, f acc a = g acc a) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, h b x List.mem_cons_self]
    exact ih fun acc a ha ↦ h acc a (List.mem_cons_of_mem x ha)

private lemma list_all_eq_foldl {α : Type*} (l : List α) (p : α → Bool) :
    l.all p = l.foldl (fun acc x ↦ acc && p x) true := by
  have h : ∀ b, l.foldl (fun acc x ↦ acc && p x) b = (b && l.all p) := by
    induction l with
    | nil => intro b; simp
    | cons x xs ih => intro b; simp [List.foldl_cons, ih, Bool.and_assoc]
  simpa using (h true).symm

private lemma list_any_eq_foldl {α : Type*} (l : List α) (p : α → Bool) :
    l.any p = l.foldl (fun acc x ↦ acc || p x) false := by
  have h : ∀ b, l.foldl (fun acc x ↦ acc || p x) b = (b || l.any p) := by
    induction l with
    | nil => intro b; simp
    | cons x xs ih => intro b; simp [List.foldl_cons, ih, Bool.or_assoc]
  simpa using (h false).symm

end TableBasics

section BooleanTables

/-- One-state raw table accepting the empty language over a `k`-letter alphabet. -/
def emptyLangTable (k : ℕ) : TableTuple :=
  (1, [List.replicate k 0], 0, [false])

private lemma emptyLangTable_eq {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) :
    emptyLangTable k = tableOfDFA e (emptyLang γ) := by
  rw [emptyLangTable, tableOfDFA, emptyLang_def]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    obtain rfl : i = 0 := by simpa using hi
    exact List.ext_getElem (by simp) fun j _ _ ↦ by simp
  · refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    obtain rfl : i = 0 := by simpa using hi
    simp

/-- `FinDFA.emptyLangTable` is valid for `FinDFA.emptyLang γ`. -/
theorem emptyLangTable_valid {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) :
    ValidTableFor e (emptyLang γ) (emptyLangTable k) :=
  emptyLangTable_eq e ▸ validTableFor_of_tableOfDFA e _

/-- `FinDFA.emptyLangTable` satisfies `FinDFA.IsTableCode k`. -/
theorem isTableCode_emptyLangTable (k : ℕ) : IsTableCode k (emptyLangTable k) := by
  refine ⟨rfl, fun r hr ↦ ?_, Nat.one_pos, rfl⟩
  obtain rfl : r = List.replicate k 0 := by simpa [emptyLangTable] using hr
  exact ⟨by simp, fun x hx ↦ (List.mem_replicate.mp hx).2 ▸ Nat.one_pos⟩

/-- Evaluating `FinDFA.emptyLangTable k` on any word yields `false`. -/
@[simp, grind =]
theorem evalTable_emptyLangTable (k : ℕ) (w : List ℕ) :
    evalTable (emptyLangTable k) w = false := by
  have hev : ∀ q < 1, ∀ v : List ℕ, v.foldl (tblStep (emptyLangTable k)) q = 0 := by
    intro q hq v; induction v generalizing q with
    | nil => simp; omega
    | cons c v ih =>
      apply ih; obtain rfl : q = 0 := by omega
      simp only [tblStep, emptyLangTable, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some]
      by_cases hc : c < k <;> simp [hc]
  rw [evalTable_def, show (emptyLangTable k).2.2.1 = 0 from rfl, hev 0 Nat.one_pos w]; rfl

/-- `FinDFA.emptyLangTable` is primitive recursive. -/
theorem primrec_emptyLangTable : Primrec emptyLangTable := by
  have hrep : Primrec fun k : ℕ ↦ List.replicate k 0 :=
    (Primrec.list_map Primrec.list_range (Primrec.const 0).to₂).of_eq fun k ↦
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  exact Primrec.pair (Primrec.const 1)
    (Primrec.pair (Primrec.list_cons.comp hrep (Primrec.const ([] : List (List ℕ))))
      (Primrec.pair (Primrec.const 0) (Primrec.const [false])))

/-- Synchronous product raw table with Boolean acceptance combiner `comb`. -/
def prodTbl (M₁ M₂ : TableTuple) (k : ℕ) (comb : Bool → Bool → Bool) : TableTuple :=
  let n₁ := M₁.1; let n₂ := M₂.1
  (n₁ * n₂,
   (List.range (n₁ * n₂)).map fun q ↦
     (List.range k).map fun j ↦ tblStep M₁ (q / n₂) j * n₂ + tblStep M₂ (q % n₂) j,
   M₁.2.2.1 * n₂ + M₂.2.2.1,
   (List.range (n₁ * n₂)).map fun q ↦ comb (tblAcc M₁ (q / n₂)) (tblAcc M₂ (q % n₂)))

/-- `FinDFA.prodTbl` preserves `FinDFA.IsTableCode k`. -/
theorem isTableCode_prodTbl {k : ℕ} {M₁ M₂ : TableTuple}
    (h₁ : IsTableCode k M₁) (h₂ : IsTableCode k M₂) (comb : Bool → Bool → Bool) :
    IsTableCode k (prodTbl M₁ M₂ k comb) := by
  have hM₂pos : 0 < M₂.1 := lt_of_le_of_lt (Nat.zero_le _) h₂.2.2.1
  refine ⟨by simp [prodTbl], fun r hr ↦ ?_, mul_add_lt h₁.2.2.1 h₂.2.2.1, by simp [prodTbl]⟩
  simp only [prodTbl, List.mem_map, List.mem_range] at hr; obtain ⟨q, hq, rfl⟩ := hr
  refine ⟨by simp, fun x hx ↦ ?_⟩
  simp only [List.mem_map, List.mem_range] at hx; obtain ⟨j, hj, rfl⟩ := hx
  exact mul_add_lt
    (tblStep_lt_of_isTableCode h₁ (Nat.div_lt_of_lt_mul (Nat.mul_comm M₁.1 M₂.1 ▸ hq)) hj)
    (tblStep_lt_of_isTableCode h₂ (Nat.mod_lt q hM₂pos) hj)

/-- Evaluating `FinDFA.prodTbl M₁ M₂ k comb` on any word `w` with letters `< k` computes
`comb (evalTable M₁ w) (evalTable M₂ w)`, requiring only `IsTableCode k M₁` and
`IsTableCode k M₂`. -/
theorem evalTable_prodTbl_of_isTableCode {k : ℕ} {M₁ M₂ : TableTuple}
    (h₁ : IsTableCode k M₁) (h₂ : IsTableCode k M₂) (comb : Bool → Bool → Bool)
    {w : List ℕ} (hw : ∀ c ∈ w, c < k) :
    evalTable (prodTbl M₁ M₂ k comb) w = comb (evalTable M₁ w) (evalTable M₂ w) := by
  have hev : ∀ (q₁ q₂ : ℕ), q₁ < M₁.1 → q₂ < M₂.1 → ∀ v : List ℕ, (∀ c ∈ v, c < k) →
      v.foldl (tblStep (prodTbl M₁ M₂ k comb)) (q₁ * M₂.1 + q₂) =
        v.foldl (tblStep M₁) q₁ * M₂.1 + v.foldl (tblStep M₂) q₂ := by
    intro q₁ q₂ hq₁ hq₂ v hv; induction v generalizing q₁ q₂ with
    | nil => rfl
    | cons c v ih =>
      have hc : c < k := hv c List.mem_cons_self
      have hstep : tblStep (prodTbl M₁ M₂ k comb) (q₁ * M₂.1 + q₂) c =
          tblStep M₁ q₁ c * M₂.1 + tblStep M₂ q₂ c := by
        simp [tblStep, prodTbl, List.getD_eq_getElem?_getD, mul_add_lt hq₁ hq₂, hc,
          mul_add_div_lt hq₂, mul_add_mod_lt hq₂]
      simp only [List.foldl_cons, hstep]
      exact ih _ _ (tblStep_lt_of_isTableCode h₁ hq₁ hc) (tblStep_lt_of_isTableCode h₂ hq₂ hc)
        fun x hx ↦ hv x (List.mem_cons_of_mem c hx)
  have hfold_lt : ∀ (M : TableTuple), IsTableCode k M → ∀ q < M.1,
      ∀ v : List ℕ, (∀ c ∈ v, c < k) → v.foldl (tblStep M) q < M.1 := by
    intro M hM q hq v hv; induction v generalizing q with
    | nil => exact hq
    | cons c v ih =>
      exact ih _ (tblStep_lt_of_isTableCode hM hq (hv c List.mem_cons_self))
        fun x hx ↦ hv x (List.mem_cons_of_mem c hx)
  have h1f := hfold_lt M₁ h₁ M₁.2.2.1 h₁.2.2.1 w hw
  have h2f := hfold_lt M₂ h₂ M₂.2.2.1 h₂.2.2.1 w hw
  rw [evalTable, show (prodTbl M₁ M₂ k comb).2.2.1 = M₁.2.2.1 * M₂.1 + M₂.2.2.1 from rfl,
    hev _ _ h₁.2.2.1 h₂.2.2.1 w hw]
  simp [tblAcc, prodTbl, List.getD_eq_getElem?_getD, mul_add_lt h1f h2f, mul_add_div_lt h2f,
    mul_add_mod_lt h2f, evalTable]

/-- Validity of `FinDFA.prodTbl` matching `FinDFA.prod`. -/
theorem prodTbl_valid {γ : Type*} {k : ℕ} (e : γ ≃ Fin k)
    {T₁ T₂ : FinDFA γ} {M₁ M₂ : TableTuple}
    (h₁ : ValidTableFor e T₁ M₁) (h₂ : ValidTableFor e T₂ M₂)
    (F : Fin T₁.stateCount → Fin T₂.stateCount → Bool) (comb : Bool → Bool → Bool)
    (hF : ∀ q₁ q₂, F q₁ q₂ = comb (T₁.accept q₁) (T₂.accept q₂)) :
    ValidTableFor e (T₁.prod T₂ F) (prodTbl M₁ M₂ k comb) := by
  have hs1 := fun q j ↦ h₁.tblStep_lt (q := q) (j := j)
  have hs2 := fun q j ↦ h₂.tblStep_lt (q := q) (j := j)
  rcases h₁ with ⟨hn₁, _, _, hstart₁, _, p₁, hpBij₁, hpStart₁, hpStep₁, hpAcc₁⟩
  rcases h₂ with ⟨hn₂, _, _, _, _, p₂, hpBij₂, hpStart₂, hpStep₂, hpAcc₂⟩
  have hM₂pos : 0 < M₂.1 := hn₂.symm ▸ T₂.stateCount_pos
  have hstartProd : M₁.2.2.1 * M₂.1 + M₂.2.2.1 < M₁.1 * M₂.1 :=
    mul_add_lt hstart₁ (hpStart₂ ▸ (p₂ T₂.start).isLt)
  let split (q : Fin (T₁.prod T₂ F).stateCount) : Fin T₁.stateCount × Fin T₂.stateCount :=
    finProdFinEquiv.symm ⟨q.val, by simpa [prod_def] using q.isLt⟩
  let pMap (q : Fin (T₁.prod T₂ F).stateCount) : Fin (prodTbl M₁ M₂ k comb).1 :=
    ⟨(p₁ (split q).1).val * M₂.1 + (p₂ (split q).2).val, mul_add_lt (p₁ _).isLt (p₂ _).isLt⟩
  refine ⟨by simp [prodTbl, prod_def, hn₁, hn₂], by simp [prodTbl], fun r hr ↦ ?_,
    hstartProd, by simp [prodTbl], pMap, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [prodTbl, List.mem_map, List.mem_range] at hr; obtain ⟨q, hq, rfl⟩ := hr
    refine ⟨by simp, fun x hx ↦ ?_⟩
    simp only [List.mem_map, List.mem_range] at hx; obtain ⟨j, hj, rfl⟩ := hx
    exact mul_add_lt (hs1 (q / M₂.1) j (Nat.div_lt_of_lt_mul (Nat.mul_comm M₁.1 M₂.1 ▸ hq)) hj)
      (hs2 (q % M₂.1) j (Nat.mod_lt _ hM₂pos) hj)
  · intro x y hxy
    have hval := congrArg Fin.val hxy; dsimp only [pMap] at hval
    have hval1 : (p₁ (split x).1).val = (p₁ (split y).1).val := by
      simpa [mul_add_div_lt (p₂ _).isLt] using congrArg (· / M₂.1) hval
    have hval2 : (p₂ (split x).2).val = (p₂ (split y).2).val := by
      simpa [mul_add_mod_lt (p₂ _).isLt] using congrArg (· % M₂.1) hval
    have hsp : split x = split y :=
      Prod.ext (hpBij₁.injective (Fin.ext hval1)) (hpBij₂.injective (Fin.ext hval2))
    have hx : finProdFinEquiv (split x) = ⟨x.val, by simpa [prod_def] using x.isLt⟩ :=
      Equiv.apply_symm_apply _ _
    have hy : finProdFinEquiv (split y) = ⟨y.val, by simpa [prod_def] using y.isLt⟩ :=
      Equiv.apply_symm_apply _ _
    exact Fin.ext (congrArg Fin.val (hx.symm.trans (congrArg finProdFinEquiv hsp |>.trans hy)))
  · intro z
    obtain ⟨q₁, hq₁⟩ := hpBij₁.surjective
      ⟨z.val / M₂.1, Nat.div_lt_of_lt_mul (Nat.mul_comm M₁.1 M₂.1 ▸ z.isLt)⟩
    obtain ⟨q₂, hq₂⟩ := hpBij₂.surjective ⟨z.val % M₂.1, Nat.mod_lt _ hM₂pos⟩
    let q : Fin (T₁.prod T₂ F).stateCount :=
      ⟨(finProdFinEquiv (q₁, q₂)).val, by simp only [prod_def]; exact (finProdFinEquiv _).isLt⟩
    refine ⟨q, Fin.ext ?_⟩
    have hsp : split q = (q₁, q₂) := Equiv.symm_apply_apply _ _
    dsimp only [pMap]; rw [hsp, congrArg Fin.val hq₁, congrArg Fin.val hq₂]
    exact Nat.div_add_mod' z.val M₂.1
  · have hsp : split (T₁.prod T₂ F).start = (T₁.start, T₂.start) :=
      Equiv.symm_apply_apply _ (T₁.start, T₂.start)
    dsimp only [pMap]; rw [hsp, hpStart₁, hpStart₂]; rfl
  · intro q c
    have hspStep : split ((T₁.prod T₂ F).step q c) =
        (T₁.step (split q).1 c, T₂.step (split q).2 c) := by
      have hstepEq : (⟨((T₁.prod T₂ F).step q c).val,
          by simpa [prod_def] using ((T₁.prod T₂ F).step q c).isLt⟩ :
            Fin (T₁.stateCount * T₂.stateCount)) =
          finProdFinEquiv (T₁.step (split q).1 c, T₂.step (split q).2 c) := rfl
      change finProdFinEquiv.symm _ = _; rw [hstepEq]; exact Equiv.symm_apply_apply _ _
    dsimp only [pMap]; rw [hspStep, tblStep_def]; dsimp only [prodTbl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
      mul_add_lt (p₁ (split q).1).isLt (p₂ (split q).2).isLt, (e c).isLt, Option.map_some,
      Option.getD_some, mul_add_div_lt (p₂ _).isLt, mul_add_mod_lt (p₂ _).isLt]
    rw [← hpStep₁, ← hpStep₂]
  · intro q
    dsimp only [pMap]; rw [tblAcc_def]; dsimp only [prodTbl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
      mul_add_lt (p₁ (split q).1).isLt (p₂ (split q).2).isLt, Option.map_some, Option.getD_some,
      mul_add_div_lt (p₂ _).isLt, mul_add_mod_lt (p₂ _).isLt]
    rw [← hpAcc₁, ← hpAcc₂]; exact hF (split q).1 (split q).2

/-- For every fixed combiner `comb`, `FinDFA.prodTbl` is primitive recursive. -/
theorem primrec_prodTbl (comb : Bool → Bool → Bool) :
    Primrec fun p : (TableTuple × TableTuple) × ℕ ↦ prodTbl p.1.1 p.1.2 p.2 comb := by
  let P := (TableTuple × TableTuple) × ℕ
  have h1 : Primrec fun p : P ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have h2 : Primrec fun p : P ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hn1 : Primrec fun p : P ↦ p.1.1.1 := Primrec.fst.comp h1
  have hn2 : Primrec fun p : P ↦ p.1.2.1 := Primrec.fst.comp h2
  have hnm : Primrec fun p : P ↦ p.1.1.1 * p.1.2.1 := Primrec.nat_mul.comp hn1 hn2
  have hcell : Primrec₂ fun (pq : P × ℕ) (j : ℕ) ↦
      tblStep pq.1.1.1 (pq.2 / pq.1.1.2.1) j * pq.1.1.2.1 +
        tblStep pq.1.1.2 (pq.2 % pq.1.1.2.1) j := by
    have hqn : Primrec fun y : (P × ℕ) × ℕ ↦ y.1.1.1.2.1 := hn2.comp (Primrec.fst.comp Primrec.fst)
    have hq : Primrec fun y : (P × ℕ) × ℕ ↦ y.1.2 := Primrec.snd.comp Primrec.fst
    exact (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_tblStep.comp
        (((h1.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.nat_div.comp hq hqn)).pair
          Primrec.snd)) hqn)
      (primrec_tblStep.comp
        (((h2.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.nat_mod.comp hq hqn)).pair
          Primrec.snd))).to₂
  have hrows := Primrec.list_map (Primrec.list_range.comp hnm)
    (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) hcell).to₂
  have hacc := Primrec.list_map (Primrec.list_range.comp hnm)
    ((Primrec.dom_bool₂ comb).comp
      (primrec₂_tblAcc.comp (h1.comp Primrec.fst)
        (Primrec.nat_div.comp Primrec.snd (hn2.comp Primrec.fst)))
      (primrec₂_tblAcc.comp (h2.comp Primrec.fst)
        (Primrec.nat_mod.comp Primrec.snd (hn2.comp Primrec.fst)))).to₂
  have hstart := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp h1))) hn2)
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp h2)))
  exact Primrec.pair hnm (Primrec.pair hrows (Primrec.pair hstart hacc))

/-- Intersection table corresponding to `FinDFA.prodInter`. -/
def prodInterTbl (M₁ M₂ : TableTuple) (k : ℕ) : TableTuple := prodTbl M₁ M₂ k (· && ·)

/-- Union table corresponding to `FinDFA.prodUnion`. -/
def prodUnionTbl (M₁ M₂ : TableTuple) (k : ℕ) : TableTuple := prodTbl M₁ M₂ k (· || ·)

/-- Difference table corresponding to `FinDFA.sdiff`. -/
def sdiffTbl (M₁ M₂ : TableTuple) (k : ℕ) : TableTuple := prodTbl M₁ M₂ k fun b₁ b₂ ↦ b₁ && !b₂

/-- Validity of `FinDFA.prodInterTbl`. -/
theorem prodInterTbl_valid {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) {T₁ T₂ : FinDFA γ}
    {M₁ M₂ : TableTuple} (h₁ : ValidTableFor e T₁ M₁) (h₂ : ValidTableFor e T₂ M₂) :
    ValidTableFor e (T₁.prodInter T₂) (prodInterTbl M₁ M₂ k) :=
  prodTbl_valid e h₁ h₂ _ (· && ·) fun _ _ ↦ rfl

/-- `FinDFA.prodInterTbl` preserves `FinDFA.IsTableCode k`. -/
theorem isTableCode_prodInterTbl {k : ℕ} {M₁ M₂ : TableTuple}
    (h₁ : IsTableCode k M₁) (h₂ : IsTableCode k M₂) : IsTableCode k (prodInterTbl M₁ M₂ k) :=
  isTableCode_prodTbl h₁ h₂ (· && ·)

/-- Evaluating `FinDFA.prodInterTbl` on a word with letters `< k` computes conjunction. -/
theorem evalTable_prodInterTbl_of_isTableCode {k : ℕ} {M₁ M₂ : TableTuple}
    (h₁ : IsTableCode k M₁) (h₂ : IsTableCode k M₂) {w : List ℕ} (hw : ∀ c ∈ w, c < k) :
    evalTable (prodInterTbl M₁ M₂ k) w = (evalTable M₁ w && evalTable M₂ w) :=
  evalTable_prodTbl_of_isTableCode h₁ h₂ (· && ·) hw

/-- Validity of `FinDFA.prodUnionTbl`. -/
theorem prodUnionTbl_valid {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) {T₁ T₂ : FinDFA γ}
    {M₁ M₂ : TableTuple} (h₁ : ValidTableFor e T₁ M₁) (h₂ : ValidTableFor e T₂ M₂) :
    ValidTableFor e (T₁.prodUnion T₂) (prodUnionTbl M₁ M₂ k) :=
  prodTbl_valid e h₁ h₂ _ (· || ·) fun _ _ ↦ rfl

/-- `FinDFA.prodUnionTbl` preserves `FinDFA.IsTableCode k`. -/
theorem isTableCode_prodUnionTbl {k : ℕ} {M₁ M₂ : TableTuple}
    (h₁ : IsTableCode k M₁) (h₂ : IsTableCode k M₂) : IsTableCode k (prodUnionTbl M₁ M₂ k) :=
  isTableCode_prodTbl h₁ h₂ (· || ·)

/-- Evaluating `FinDFA.prodUnionTbl` on a word with letters `< k` computes disjunction. -/
theorem evalTable_prodUnionTbl_of_isTableCode {k : ℕ} {M₁ M₂ : TableTuple}
    (h₁ : IsTableCode k M₁) (h₂ : IsTableCode k M₂) {w : List ℕ} (hw : ∀ c ∈ w, c < k) :
    evalTable (prodUnionTbl M₁ M₂ k) w = (evalTable M₁ w || evalTable M₂ w) :=
  evalTable_prodTbl_of_isTableCode h₁ h₂ (· || ·) hw

/-- Validity of `FinDFA.sdiffTbl`. -/
theorem sdiffTbl_valid {γ : Type*} {k : ℕ} (e : γ ≃ Fin k) {T₁ T₂ : FinDFA γ}
    {M₁ M₂ : TableTuple} (h₁ : ValidTableFor e T₁ M₁) (h₂ : ValidTableFor e T₂ M₂) :
    ValidTableFor e (T₁.sdiff T₂) (sdiffTbl M₁ M₂ k) :=
  prodTbl_valid e h₁ h₂ _ (fun b₁ b₂ ↦ b₁ && !b₂) fun _ _ ↦ rfl

/-- `FinDFA.sdiffTbl` preserves `FinDFA.IsTableCode k`. -/
theorem isTableCode_sdiffTbl {k : ℕ} {M₁ M₂ : TableTuple}
    (h₁ : IsTableCode k M₁) (h₂ : IsTableCode k M₂) : IsTableCode k (sdiffTbl M₁ M₂ k) :=
  isTableCode_prodTbl h₁ h₂ fun b₁ b₂ ↦ b₁ && !b₂

/-- Evaluating `FinDFA.sdiffTbl` on a word with letters `< k` computes set difference. -/
theorem evalTable_sdiffTbl_of_isTableCode {k : ℕ} {M₁ M₂ : TableTuple}
    (h₁ : IsTableCode k M₁) (h₂ : IsTableCode k M₂) {w : List ℕ} (hw : ∀ c ∈ w, c < k) :
    evalTable (sdiffTbl M₁ M₂ k) w = (evalTable M₁ w && !(evalTable M₂ w)) :=
  evalTable_prodTbl_of_isTableCode h₁ h₂ (fun b₁ b₂ ↦ b₁ && !b₂) hw

/-- `FinDFA.prodInterTbl` is primitive recursive. -/
theorem primrec_prodInterTbl :
    Primrec fun p : (TableTuple × TableTuple) × ℕ ↦ prodInterTbl p.1.1 p.1.2 p.2 :=
  primrec_prodTbl (· && ·)

/-- `FinDFA.prodUnionTbl` is primitive recursive. -/
theorem primrec_prodUnionTbl :
    Primrec fun p : (TableTuple × TableTuple) × ℕ ↦ prodUnionTbl p.1.1 p.1.2 p.2 :=
  primrec_prodTbl (· || ·)

/-- `FinDFA.sdiffTbl` is primitive recursive. -/
theorem primrec_sdiffTbl :
    Primrec fun p : (TableTuple × TableTuple) × ℕ ↦ sdiffTbl p.1.1 p.1.2 p.2 :=
  primrec_prodTbl fun b₁ b₂ ↦ b₁ && !b₂

end BooleanTables

section DomainTable

private lemma list_range_foldl_base_lt (B r : ℕ) (step : ℕ → ℕ)
    (hstep : ∀ i, step i < B) (k : ℕ) :
    (List.range k).foldl (fun acc i ↦ acc * B + step i) r < (r + 1) * B ^ k := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ,
      ← Nat.mul_assoc]
    have hmul : (List.range k).foldl (fun acc i ↦ acc * B + step i) r * B + B ≤
        (r + 1) * B ^ k * B := Nat.succ_mul _ B ▸ Nat.mul_le_mul_right B (ih r)
    have hs := hstep k; omega

private def tupleStateVal (d : ℕ) : ∀ {n : ℕ}, (Fin n → Fin d × Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f =>
    let last := f (Fin.last _)
    tupleStateVal d (fun i ↦ f i.castSucc) * (2 * d) +
      (last.1.val * 2 + (if last.2 then 1 else 0))

private lemma tupleStateDigit_lt {d : ℕ} (p : Fin d × Bool) :
    p.1.val * 2 + (if p.2 then 1 else 0) < 2 * d := by
  have hp := p.1.isLt; cases p.2 <;> simp <;> omega

private lemma tupleStateVal_lt (d : ℕ) :
    ∀ {n : ℕ} (f : Fin n → Fin d × Bool), tupleStateVal d f < (2 * d) ^ n
  | 0, _ => Nat.one_pos
  | n + 1, f => by
    have ih := tupleStateVal_lt d (fun i : Fin n ↦ f i.castSucc)
    have hd := tupleStateDigit_lt (f (Fin.last n))
    rw [tupleStateVal, pow_succ]
    have hmul : tupleStateVal d (fun i : Fin n ↦ f i.castSucc) * (2 * d) + 2 * d ≤
        (2 * d) ^ n * (2 * d) := Nat.succ_mul _ (2 * d) ▸ Nat.mul_le_mul_right (2 * d) ih
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd _) hmul

private lemma tupleStateVal_digit {d : ℕ} :
    ∀ {n : ℕ} (f : Fin n → Fin d × Bool) (i : Fin n),
      (tupleStateVal d f / (2 * d) ^ (n - 1 - i.val)) % (2 * d) =
        (f i).1.val * 2 + (if (f i).2 then 1 else 0)
  | 0, _, i => i.elim0
  | n + 1, f, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one]
      exact mul_add_mod_lt (tupleStateDigit_lt (f (Fin.last n)))
    · simp only [Fin.val_castSucc]
      have hj : n + 1 - 1 - j.val = (n - 1 - j.val) + 1 := by have := j.isLt; omega
      rw [hj, pow_succ', ← Nat.div_div_eq_div_mul, tupleStateVal,
        mul_add_div_lt (tupleStateDigit_lt (f (Fin.last n)))]
      exact tupleStateVal_digit (fun k ↦ f k.castSucc) j

private lemma tupleStateVal_foldl_eq {d : ℕ} :
    ∀ {n : ℕ} (f : Fin n → Fin d × Bool),
      tupleStateVal d f =
        (List.range n).foldl (fun acc i ↦
          acc * (2 * d) + if h : i < n then
            (f ⟨i, h⟩).1.val * 2 + (if (f ⟨i, h⟩).2 then 1 else 0) else 0) 0
  | 0, _ => rfl
  | n + 1, f => by
    rw [tupleStateVal, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have hcongr : (List.range n).foldl (fun acc i ↦ acc * (2 * d) + if h : i < n then
          (f (Fin.castSucc ⟨i, h⟩)).1.val * 2 + (if (f (Fin.castSucc ⟨i, h⟩)).2 then 1 else 0)
        else 0) 0 =
        (List.range n).foldl (fun acc i ↦ acc * (2 * d) + if h : i < n + 1 then
          (f ⟨i, h⟩).1.val * 2 + (if (f ⟨i, h⟩).2 then 1 else 0) else 0) 0 :=
      list_foldl_congr fun acc i hi ↦ by
        have hi' := List.mem_range.mp hi; simp [hi', Nat.lt_succ_of_lt hi']
    rw [← hcongr, ← tupleStateVal_foldl_eq (fun i : Fin n ↦ f i.castSucc)]
    simp [hlt]; rfl

private def validDomainStepRaw (D : TableTuple) (a n s c : ℕ) : ℕ :=
  if s = 0 then 0
  else
    let x := s - 1; let kD := 2 * D.1; let base := a + 1
    let allNone := (List.range n).all fun i ↦ decide ((c / base ^ (n - 1 - i)) % base = a)
    let badPad := (List.range n).any fun i ↦
      decide (((x / kD ^ (n - 1 - i)) % kD) % 2 = 1) &&
        decide (((c / base ^ (n - 1 - i)) % base) < a)
    if (allNone || badPad) = true then 0
    else 1 + (List.range n).foldl (fun acc i ↦
      let q_i := ((x / kD ^ (n - 1 - i)) % kD) / 2
      let digit_i := (c / base ^ (n - 1 - i)) % base
      acc * kD + (if digit_i < a then tblStep D q_i digit_i * 2 else q_i * 2 + 1)) 0

/-- Raw domain-convolution table corresponding to `FinDFA.validDomainConv`. State `0` is the sink
state rejecting ill-padded words, and state `1 + s` encodes `(Fin n → Fin D.1 × Bool)`. -/
def validDomainTable (D : TableTuple) (a n : ℕ) : TableTuple :=
  let kD := 2 * D.1; let qCount := 1 + kD ^ n
  let rows := (List.range qCount).map fun s ↦
    (List.range ((a + 1) ^ n)).map fun c ↦ validDomainStepRaw D a n s c
  let start := 1 + (List.range n).foldl (fun acc _ ↦ acc * kD + D.2.2.1 * 2) 0
  let accept := (List.range qCount).map fun s ↦
    if s = 0 then false else (List.range n).all fun i ↦
      tblAcc D ((((s - 1) / kD ^ (n - 1 - i)) % kD) / 2)
  (qCount, rows, start, accept)

private lemma tblStep_validDomainTable (D : TableTuple) (a n : ℕ) {s c : ℕ}
    (hs : s < 1 + (2 * D.1) ^ n) (hc : c < (a + 1) ^ n) :
    tblStep (validDomainTable D a n) s c = validDomainStepRaw D a n s c := by
  rw [tblStep_def, validDomainTable, List.getD_eq_getElem?_getD]; simp [hs, hc]

private lemma tblAcc_validDomainTable (D : TableTuple) (a n : ℕ) {s : ℕ}
    (hs : s < 1 + (2 * D.1) ^ n) :
    tblAcc (validDomainTable D a n) s =
      if s = 0 then false else (List.range n).all fun i ↦
        tblAcc D ((((s - 1) / (2 * D.1) ^ (n - 1 - i)) % (2 * D.1)) / 2) := by
  rw [tblAcc_def, validDomainTable, List.getD_eq_getElem?_getD]; simp [hs]

private lemma wellPadded_append_singleton_iff {α : Type*} {n : ℕ}
    (v : List (Fin n → Option α)) (c : Fin n → Option α) :
    List.IsWellPaddedTupleWord (v ++ [c]) ↔
      List.IsWellPaddedTupleWord v ∧ c ≠ (fun _ ↦ none) ∧
        ∀ (i : Fin n) (j : ℕ) (hj : j < v.length), v[j] i = none → c i = none := by
  constructor
  · intro h
    refine ⟨⟨fun d hd ↦ h.1 d (List.mem_append_left [c] hd), fun i j k hj hk hjk hnone ↦ ?_⟩,
      h.1 c (List.mem_append_right v (List.mem_singleton_self c)), fun i j hj hnone ↦ ?_⟩
    · rw [← List.getElem_append_left hk]
      exact h.2 i j k (by simp; omega) (by simp; omega) hjk
        (by simpa [List.getElem_append_left hj] using hnone)
    · simpa using h.2 i j v.length (by simp; omega) (by simp) (Nat.le_of_lt hj)
        (by simpa [List.getElem_append_left hj] using hnone)
  · rintro ⟨hv, hc_ne, hpad⟩
    refine ⟨fun d hd ↦ (List.mem_append.mp hd).elim (hv.1 d) fun hdc ↦
        List.mem_singleton.mp hdc ▸ hc_ne, fun i j k hj hk hjk hnone ↦ ?_⟩
    rw [List.length_append, List.length_singleton] at hj hk
    by_cases hkv : k < v.length
    · have hjv : j < v.length := Nat.lt_of_le_of_lt hjk hkv
      rw [List.getElem_append_left hjv] at hnone; rw [List.getElem_append_left hkv]
      exact hv.2 i j k hjv hkv hjk hnone
    · obtain rfl : k = v.length := by omega
      by_cases hjv : j < v.length
      · rw [List.getElem_append_left hjv] at hnone; simpa using hpad i j hjv hnone
      · obtain rfl : j = v.length := by omega
        exact hnone

private lemma eval_validDomainTable_aux {a : ℕ} (D : FinDFA (Fin a)) (n : ℕ)
    (u : List (Fin n → Option (Fin a))) :
    let T := validDomainTable (tableOfDFA (Equiv.refl (Fin a)) D) a n
    (List.IsWellPaddedTupleWord u →
      ∃ (f : Fin n → Fin D.stateCount × Bool),
        (u.map fun c ↦ (tupleOptEquivFin a n c).val).foldl (tblStep T) T.2.2.1 =
          1 + tupleStateVal D.stateCount f ∧
        ∀ i : Fin n, (f i).1 = D.eval (List.deconvolveCoord i u) ∧
          (f i).2 = (List.finRange u.length).any fun j ↦ (u[j.val] i).isNone) ∧
    (¬ List.IsWellPaddedTupleWord u →
      (u.map fun c ↦ (tupleOptEquivFin a n c).val).foldl (tblStep T) T.2.2.1 = 0) := by
  dsimp only; set T := validDomainTable (tableOfDFA (Equiv.refl (Fin a)) D) a n
  have hstepZero : ∀ c : ℕ, c < (a + 1) ^ n → tblStep T 0 c = 0 := fun c hc ↦ by
    dsimp only [T]
    rw [tblStep_validDomainTable _ a n (Nat.add_pos_left Nat.one_pos _) hc]; rfl
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ ↦ ⟨fun _ ↦ (D.start, false), ?_, fun i ↦ by simp⟩,
      fun hn ↦ absurd List.isWellPaddedTupleWord_nil hn⟩
    simp only [List.map_nil, List.foldl_nil]
    change 1 + (List.range n).foldl (fun acc _ ↦
      acc * (2 * D.stateCount) + D.start.val * 2) 0 = _
    rw [tupleStateVal_foldl_eq (d := D.stateCount) (fun _ ↦ (D.start, false))]; congr 1
    exact list_foldl_congr fun acc i hi ↦ by simp [List.mem_range.mp hi]
  | append_singleton v c ih =>
    simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    have hc_lt : (tupleOptEquivFin a n c).val < (a + 1) ^ n := (tupleOptEquivFin a n c).isLt
    by_cases hv : List.IsWellPaddedTupleWord v
    · obtain ⟨f, hfFold, hfSpec⟩ := ih.1 hv; rw [hfFold]
      have hflt : 1 + tupleStateVal D.stateCount f <
          1 + (2 * (tableOfDFA (Equiv.refl (Fin a)) D).1) ^ n :=
        Nat.add_lt_add_left (tupleStateVal_lt D.stateCount f) 1
      set badA := (List.range n).all fun i ↦
        decide (((tupleOptEquivFin a n c).val / (a + 1) ^ (n - 1 - i)) % (a + 1) = a)
      set badP := (List.range n).any fun i ↦
        decide (((tupleStateVal D.stateCount f / (2 * D.stateCount) ^ (n - 1 - i)) %
          (2 * D.stateCount)) % 2 = 1) &&
          decide (((tupleOptEquivFin a n c).val / (a + 1) ^ (n - 1 - i)) % (a + 1) < a)
      have hbadAll : badA = true ↔ c = fun _ ↦ none := by
        simp only [badA, List.all_eq_true, List.mem_range, decide_eq_true_eq]
        refine ⟨fun hall ↦ funext fun i ↦ ?_, fun h i hi ↦ ?_⟩
        · have hi := hall i.val i.isLt; rw [tupleOptEquivFin_digit c i] at hi
          cases hci : c i with
          | none => rfl
          | some y => rw [hci] at hi; exact absurd hi (Nat.ne_of_lt y.isLt)
        · subst h; rw [tupleOptEquivFin_digit (fun _ ↦ none) ⟨i, hi⟩]
      have hbadPad : badP = true ↔
          ∃ (i : Fin n) (j : ℕ) (hj : j < v.length), v[j] i = none ∧ c i ≠ none := by
        simp only [badP, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, hmod, hdig⟩
          rw [tupleStateVal_digit f ⟨i, hi⟩] at hmod; rw [tupleOptEquivFin_digit c ⟨i, hi⟩] at hdig
          have hfi2 : (f ⟨i, hi⟩).2 = true := by
            cases hb : (f ⟨i, hi⟩).2 <;> simp [hb] at hmod; rfl
          have hci_ne : c ⟨i, hi⟩ ≠ none := fun hn ↦ by
            rw [hn] at hdig; exact Nat.lt_irrefl a hdig
          obtain ⟨⟨j, hj⟩, _, hvj⟩ := List.any_eq_true.mp ((hfSpec ⟨i, hi⟩).2 ▸ hfi2)
          exact ⟨⟨i, hi⟩, j, hj, Option.isNone_iff_eq_none.mp hvj, hci_ne⟩
        · rintro ⟨i, j, hj, hvj, hci⟩; refine ⟨i.val, i.isLt, ?_, ?_⟩
          · have hfi2 : (f i).2 = true := (hfSpec i).2 ▸ List.any_eq_true.mpr
              ⟨⟨j, hj⟩, List.mem_finRange _, Option.isNone_iff_eq_none.mpr hvj⟩
            rw [tupleStateVal_digit f i, hfi2]; simp
          · rw [tupleOptEquivFin_digit c i]
            cases hci' : c i with | none => exact absurd hci' hci | some y => exact y.isLt
      have hstepEq : tblStep T (1 + tupleStateVal D.stateCount f) (tupleOptEquivFin a n c).val =
          validDomainStepRaw (tableOfDFA (Equiv.refl (Fin a)) D) a n
            (1 + tupleStateVal D.stateCount f) (tupleOptEquivFin a n c).val :=
        tblStep_validDomainTable _ a n hflt hc_lt
      by_cases hvc : List.IsWellPaddedTupleWord (v ++ [c])
      · obtain ⟨_, hc_ne, hpad⟩ := (wellPadded_append_singleton_iff v c).mp hvc
        have hba : badA = false := Bool.eq_false_iff.mpr fun ht ↦ hc_ne (hbadAll.mp ht)
        have hbp : badP = false := Bool.eq_false_iff.mpr fun ht ↦
          let ⟨i, j, hj, hvj, hci⟩ := hbadPad.mp ht; hci (hpad i j hj hvj)
        refine ⟨fun _ ↦ ?_, fun hn ↦ absurd hvc hn⟩
        let f' : Fin n → Fin D.stateCount × Bool := fun i ↦
          match c i with | none => ((f i).1, true) | some y => (D.step (f i).1 y, false)
        refine ⟨f', ?_, fun i ↦ ?_⟩
        · rw [hstepEq, validDomainStepRaw]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
            Nat.add_sub_cancel_left, tableOfDFA_stateCount]
          change (if (badA || badP) = true then 0 else _) = _
          rw [hba, hbp]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]; congr 1
          rw [tupleStateVal_foldl_eq (d := D.stateCount) f']
          refine list_foldl_congr fun acc i hi ↦ ?_
          have hi' : i < n := List.mem_range.mp hi
          rw [tupleStateVal_digit f ⟨i, hi'⟩, tupleOptEquivFin_digit c ⟨i, hi'⟩]
          have hqdiv : ((f ⟨i, hi'⟩).1.val * 2 +
              (if (f ⟨i, hi'⟩).2 then 1 else 0)) / 2 = (f ⟨i, hi'⟩).1.val := by
            (cases (f ⟨i, hi'⟩).2 <;> simp); omega
          rw [hqdiv]
          cases hci : c ⟨i, hi'⟩ with
          | none => simp [f', hci, hi']
          | some y =>
            have htbl := tblStep_tableOfDFA (Equiv.refl (Fin a)) D (f ⟨i, hi'⟩).1 y
            simp only [Equiv.refl_apply] at htbl; simp [f', hci, hi', y.isLt, htbl]
        · cases hci : c i with
          | none =>
            have hdec : List.deconvolveCoord i (v ++ [c]) = List.deconvolveCoord i v := by
              simp [List.deconvolveCoord_append, List.deconvolveCoord_cons, hci]
            have hany : ((List.finRange (v ++ [c]).length).any fun j ↦
                ((v ++ [c])[j.val] i).isNone) = true :=
              List.any_eq_true.mpr ⟨⟨v.length, by simp⟩, List.mem_finRange _, by simp [hci]⟩
            simp [f', hci, hdec, hany, (hfSpec i).1]
          | some y =>
            have hdec : List.deconvolveCoord i (v ++ [c]) = List.deconvolveCoord i v ++ [y] := by
              simp [List.deconvolveCoord_append, List.deconvolveCoord_cons, hci]
            have hany : ((List.finRange (v ++ [c]).length).any fun j ↦
                ((v ++ [c])[j.val] i).isNone) = false := Bool.eq_false_iff.mpr fun ht ↦ by
              obtain ⟨⟨j, hj⟩, _, hnone⟩ := List.any_eq_true.mp ht
              rw [Option.isNone_iff_eq_none] at hnone
              rw [List.length_append, List.length_singleton] at hj
              by_cases hjv : j < v.length
              · rw [List.getElem_append_left hjv] at hnone
                exact absurd (hpad i j hjv hnone) (by simp [hci])
              · obtain rfl : j = v.length := by omega
                simp [hci] at hnone
            simp [f', hci, hdec, hany, (hfSpec i).1, D.eval_append_singleton]
      · refine ⟨fun h ↦ absurd h hvc, fun _ ↦ ?_⟩
        have hbad : (badA || badP) = true := by
          rw [Bool.or_eq_true, hbadAll, hbadPad]
          by_cases hc : c = fun _ ↦ none
          · exact Or.inl hc
          · have hnot : ¬ ∀ (i : Fin n) (j : ℕ) (hj : j < v.length), v[j] i = none → c i = none :=
              fun h ↦ hvc ((wellPadded_append_singleton_iff v c).mpr ⟨hv, hc, h⟩)
            push Not at hnot; exact Or.inr hnot
        rw [hstepEq, validDomainStepRaw]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
          Nat.add_sub_cancel_left, tableOfDFA_stateCount]
        change (if (badA || badP) = true then 0 else _) = 0; rw [hbad]; rfl
    · have hvc : ¬ List.IsWellPaddedTupleWord (v ++ [c]) := fun h ↦
        hv ((wellPadded_append_singleton_iff v c).mp h).1
      exact ⟨fun h ↦ absurd h hvc, fun _ ↦ by rw [ih.2 hv]; exact hstepZero _ hc_lt⟩

/-- `FinDFA.validDomainTable` satisfies `FinDFA.IsTableCode ((a + 1) ^ n)` whenever
`FinDFA.IsTableCode a D`. -/
theorem isTableCode_validDomainTable {D : TableTuple} (a n : ℕ) (hD : IsTableCode a D) :
    IsTableCode ((a + 1) ^ n) (validDomainTable D a n) := by
  have hkDpos : 0 < 2 * D.1 := by have := hD.2.2.1; omega
  have hstart : 1 + (List.range n).foldl (fun acc _ ↦ acc * (2 * D.1) + D.2.2.1 * 2) 0 <
      1 + (2 * D.1) ^ n := by
    have hlt := list_range_foldl_base_lt (2 * D.1) 0 (fun _ ↦ D.2.2.1 * 2)
      (fun _ ↦ by have := hD.2.2.1; omega) n
    simpa using Nat.add_lt_add_left hlt 1
  refine ⟨by simp [validDomainTable], fun r hr ↦ ?_, hstart, by simp [validDomainTable]⟩
  simp only [validDomainTable, List.mem_map, List.mem_range] at hr
  obtain ⟨s, hs, rfl⟩ := hr; refine ⟨by simp, fun x hx ↦ ?_⟩
  simp only [List.mem_map, List.mem_range] at hx; obtain ⟨c, _, rfl⟩ := hx
  dsimp only [validDomainTable, validDomainStepRaw]
  split_ifs with hs0 hbad
  · exact Nat.add_pos_left Nat.one_pos _
  · exact Nat.add_pos_left Nat.one_pos _
  · have hlt := list_range_foldl_base_lt (2 * D.1) 0 (fun i ↦
        let q_i := (((s - 1) / (2 * D.1) ^ (n - 1 - i)) % (2 * D.1)) / 2
        let digit_i := (c / (a + 1) ^ (n - 1 - i)) % (a + 1)
        if digit_i < a then tblStep D q_i digit_i * 2 else q_i * 2 + 1)
      (fun i ↦ by
        have hstlt := Nat.mod_lt ((s - 1) / (2 * D.1) ^ (n - 1 - i)) hkDpos
        have hqilt : (((s - 1) / (2 * D.1) ^ (n - 1 - i)) % (2 * D.1)) / 2 < D.1 := by omega
        dsimp only; split_ifs with hdig
        · have hstep := tblStep_lt_of_isTableCode hD hqilt hdig; omega
        · omega) n
    simpa using Nat.add_lt_add_left hlt 1

/-- Evaluating `FinDFA.validDomainTable (tableOfDFA (Equiv.refl (Fin a)) D) a n` computes
`(FinDFA.validDomainConv D n).evalBool u`. -/
@[simp, grind =]
theorem validDomainTable_evalTable {a : ℕ} (D : FinDFA (Fin a)) (n : ℕ)
    (u : List (Fin n → Option (Fin a))) :
    evalTable (validDomainTable (tableOfDFA (Equiv.refl (Fin a)) D) a n)
        (u.map fun c ↦ (tupleOptEquivFin a n c).val) =
      (validDomainConv D n).evalBool u := by
  have hmem : (validDomainConv D n).evalBool u = true ↔
      u ∈ (validDomainConv D n).accepts := (mem_accepts_iff _ _).symm
  have hev := eval_validDomainTable_aux D n u
  by_cases hu : List.IsWellPaddedTupleWord u
  · obtain ⟨f, hfFold, hfSpec⟩ := hev.1 hu
    have hflt : 1 + tupleStateVal D.stateCount f <
        1 + (2 * (tableOfDFA (Equiv.refl (Fin a)) D).1) ^ n :=
      Nat.add_lt_add_left (tupleStateVal_lt D.stateCount f) 1
    have hfAcc : evalTable (validDomainTable (tableOfDFA (Equiv.refl (Fin a)) D) a n)
        (u.map fun c ↦ (tupleOptEquivFin a n c).val) =
        decide (∀ i : Fin n, D.accept (f i).1 = true) := by
      rw [evalTable, hfFold, tblAcc_validDomainTable _ a n hflt]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte,
        Nat.add_sub_cancel_left, tableOfDFA_stateCount]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      have hbit : ∀ i : Fin n, tblAcc (tableOfDFA (Equiv.refl (Fin a)) D)
          (((tupleStateVal D.stateCount f / (2 * D.stateCount) ^ (n - 1 - i.val)) %
            (2 * D.stateCount)) / 2) = D.accept (f i).1 := fun i ↦ by
        rw [tupleStateVal_digit f i]
        have hdiv2 : ((f i).1.val * 2 + (if (f i).2 then 1 else 0)) / 2 = (f i).1.val := by
          (cases (f i).2 <;> simp); omega
        rw [hdiv2, tblAcc_tableOfDFA]
      exact ⟨fun hall i ↦ by simpa [hbit i] using hall i.val i.isLt,
        fun hall i hi ↦ by simpa [hbit ⟨i, hi⟩] using hall ⟨i, hi⟩⟩
    rw [hfAcc, Bool.eq_iff_iff, decide_eq_true_eq, hmem, accepts_validDomainConv,
      Language.mem_convolveSet_iff]
    refine ⟨fun hall ↦ ⟨fun i ↦ List.deconvolveCoord i u, fun i ↦ ?_,
        List.convolveTuple_deconvolveCoord_of_isWellPaddedTupleWord hu⟩,
      by rintro ⟨w, hw, rfl⟩ i; rw [(hfSpec i).1, List.deconvolveCoord_convolveTuple]; exact hw i⟩
    rw [mem_accepts_iff, evalBool_def, ← (hfSpec i).1]; exact hall i
  · have hevF : evalTable (validDomainTable (tableOfDFA (Equiv.refl (Fin a)) D) a n)
        (u.map fun c ↦ (tupleOptEquivFin a n c).val) = false := by
      rw [evalTable, hev.2 hu, tblAcc_validDomainTable _ a n (Nat.add_pos_left Nat.one_pos _)]; rfl
    have hnot : (validDomainConv D n).evalBool u = false := Bool.eq_false_iff.mpr fun ht ↦ by
      obtain ⟨w, _, rfl⟩ := Language.mem_convolveSet_iff.mp
        (accepts_validDomainConv D n ▸ hmem.mp ht)
      exact hu (List.isWellPaddedTupleWord_convolveTuple w)
    rw [hevF, hnot]

private lemma primrec_baseDigit :
    Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      (p.2.1 / (p.1.1 + 1) ^ (p.1.2 - 1 - p.2.2)) % (p.1.1 + 1) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_pow.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.const 1)) (Primrec.snd.comp Primrec.snd))))
    (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))

private lemma primrec_stateDigit :
    Primrec fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((p.2.1 - 1) / (2 * p.1.1) ^ (p.1.2 - 1 - p.2.2)) % (2 * p.1.1) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.nat_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.const 1)) (Primrec.snd.comp Primrec.snd))))
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))

private lemma primrec_baseDigit_of {α : Type*} [Primcodable α]
    {a n c idx : α → ℕ} (ha : Primrec a) (hn : Primrec n)
    (hc : Primrec c) (hidx : Primrec idx) :
    Primrec fun x : α ↦ (c x / (a x + 1) ^ (n x - 1 - idx x)) % (a x + 1) :=
  primrec_baseDigit.comp ((ha.pair hn).pair (hc.pair hidx))

private lemma primrec_stateDigit_of {α : Type*} [Primcodable α]
    {d n s idx : α → ℕ} (hd : Primrec d) (hn : Primrec n)
    (hs : Primrec s) (hidx : Primrec idx) :
    Primrec fun x : α ↦ ((s x - 1) / (2 * d x) ^ (n x - 1 - idx x)) % (2 * d x) :=
  primrec_stateDigit.comp ((hd.pair hn).pair (hs.pair hidx))

private lemma primrec_tblStep_of {α : Type*} [Primcodable α]
    {M : α → TableTuple} {q c : α → ℕ} (hM : Primrec M) (hq : Primrec q) (hc : Primrec c) :
    Primrec fun x : α ↦ tblStep (M x) (q x) (c x) :=
  primrec_tblStep.comp ((hM.pair hq).pair hc)

private lemma primrec_list_all_range {α : Type*} [Primcodable α]
    {n : α → ℕ} (hn : Primrec n) {p : α → ℕ → Bool} (hp : Primrec₂ p) :
    Primrec fun x : α ↦ (List.range (n x)).all (p x) :=
  (Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun x ↦
    (list_all_eq_foldl (List.range (n x)) (p x)).symm

private lemma primrec_list_any_range {α : Type*} [Primcodable α]
    {n : α → ℕ} (hn : Primrec n) {p : α → ℕ → Bool} (hp : Primrec₂ p) :
    Primrec fun x : α ↦ (List.range (n x)).any (p x) :=
  (Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const false)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun x ↦
    (list_any_eq_foldl (List.range (n x)) (p x)).symm

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} (hl : Primrec l) {p : α → β → Bool} (hp : Primrec₂ p) :
    Primrec fun x : α ↦ (l x).all (p x) :=
  (Primrec.list_foldl hl (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun x ↦
    (list_all_eq_foldl (l x) (p x)).symm

private lemma primrec_vdNext_of {α : Type*} [Primcodable α]
    {D : α → TableTuple} {a n s c : α → ℕ}
    (hD : Primrec D) (ha : Primrec a) (hn : Primrec n) (hs : Primrec s) (hc : Primrec c) :
    Primrec fun x : α ↦
      1 + (List.range (n x)).foldl (fun acc i ↦
        let q_i := (((s x - 1) / (2 * (D x).1) ^ (n x - 1 - i)) % (2 * (D x).1)) / 2
        let digit_i := (c x / (a x + 1) ^ (n x - 1 - i)) % (a x + 1)
        acc * (2 * (D x).1) +
          (if digit_i < a x then tblStep (D x) q_i digit_i * 2 else q_i * 2 + 1)) 0 := by
  have hdig : Primrec fun z : α × (ℕ × ℕ) ↦
      (c z.1 / (a z.1 + 1) ^ (n z.1 - 1 - z.2.2)) % (a z.1 + 1) :=
    primrec_baseDigit_of (ha.comp Primrec.fst) (hn.comp Primrec.fst)
      (hc.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  have hq : Primrec fun z : α × (ℕ × ℕ) ↦
      (((s z.1 - 1) / (2 * (D z.1).1) ^ (n z.1 - 1 - z.2.2)) % (2 * (D z.1).1)) / 2 :=
    Primrec.nat_div.comp
      (primrec_stateDigit_of (Primrec.fst.comp (hD.comp Primrec.fst)) (hn.comp Primrec.fst)
        (hs.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.const 2)
  have hnst := Primrec.ite (Primrec.nat_lt.comp hdig (ha.comp Primrec.fst))
    (Primrec.nat_mul.comp (primrec_tblStep_of (hD.comp Primrec.fst) hq hdig) (Primrec.const 2))
    (Primrec.succ.comp (Primrec.nat_mul.comp hq (Primrec.const 2)))
  exact Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const 0)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp (hD.comp Primrec.fst))))
        hnst).to₂)

/-- `FinDFA.validDomainTable` is primitive recursive. -/
theorem primrec_validDomainTable :
    Primrec fun p : (TableTuple × ℕ) × ℕ ↦ validDomainTable p.1.1 p.1.2 p.2 := by
  have hD : Primrec fun p : (TableTuple × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have ha : Primrec fun p : (TableTuple × ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hn : Primrec fun p : (TableTuple × ℕ) × ℕ ↦ p.2 := Primrec.snd
  have hkD : Primrec fun p : (TableTuple × ℕ) × ℕ ↦ 2 * p.1.1.1 :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp hD)
  have hqCount : Primrec fun p : (TableTuple × ℕ) × ℕ ↦ 1 + (2 * p.1.1.1) ^ p.2 :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_pow.comp hkD hn)
  have hsymCount : Primrec fun p : (TableTuple × ℕ) × ℕ ↦ (p.1.2 + 1) ^ p.2 :=
    Primrec.nat_pow.comp (Primrec.succ.comp ha) hn
  have hstart := Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const 0)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (hkD.comp Primrec.fst))
        (Primrec.nat_mul.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (hD.comp Primrec.fst))))
          (Primrec.const 2))).to₂)
  have hstepRaw : Primrec fun y : ((TableTuple × ℕ) × ℕ) × (ℕ × ℕ) ↦
      validDomainStepRaw y.1.1.1 y.1.1.2 y.1.2 y.2.1 y.2.2 := by
    have yD : Primrec fun y : ((TableTuple × ℕ) × ℕ) × (ℕ × ℕ) ↦ y.1.1.1 := hD.comp Primrec.fst
    have ya : Primrec fun y : ((TableTuple × ℕ) × ℕ) × (ℕ × ℕ) ↦ y.1.1.2 := ha.comp Primrec.fst
    have yn : Primrec fun y : ((TableTuple × ℕ) × ℕ) × (ℕ × ℕ) ↦ y.1.2 := hn.comp Primrec.fst
    have ys : Primrec fun y : ((TableTuple × ℕ) × ℕ) × (ℕ × ℕ) ↦ y.2.1 :=
      Primrec.fst.comp Primrec.snd
    have yc : Primrec fun y : ((TableTuple × ℕ) × ℕ) × (ℕ × ℕ) ↦ y.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hAN := primrec_list_all_range yn
      (Primrec.eq.decide.comp (primrec_baseDigit_of (ya.comp Primrec.fst)
        (yn.comp Primrec.fst) (yc.comp Primrec.fst) Primrec.snd) (ya.comp Primrec.fst)).to₂
    have hBP := primrec_list_any_range yn
      (Primrec.and.comp
        (Primrec.eq.decide.comp (Primrec.nat_mod.comp
          (primrec_stateDigit_of (Primrec.fst.comp yD |>.comp Primrec.fst)
            (yn.comp Primrec.fst) (ys.comp Primrec.fst) Primrec.snd)
          (Primrec.const 2)) (Primrec.const 1))
        (Primrec.nat_lt.decide.comp (primrec_baseDigit_of (ya.comp Primrec.fst)
          (yn.comp Primrec.fst) (yc.comp Primrec.fst) Primrec.snd) (ya.comp Primrec.fst))).to₂
    exact (Primrec.ite (Primrec.eq.comp ys (Primrec.const 0)) (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (Primrec.or.comp hAN hBP) (Primrec.const true))
        (Primrec.const 0) (primrec_vdNext_of yD ya yn ys yc))).of_eq fun y ↦ by
      dsimp only [validDomainStepRaw]
  have hrows := Primrec.list_map (Primrec.list_range.comp hqCount)
    (Primrec.list_map (Primrec.list_range.comp (hsymCount.comp Primrec.fst))
      (hstepRaw.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂).to₂
  have haccAll := primrec_list_all_range (hn.comp Primrec.fst)
    (primrec₂_tblAcc.comp (hD.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_div.comp
        (primrec_stateDigit_of (Primrec.fst.comp (hD.comp (Primrec.fst.comp Primrec.fst)))
          (hn.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 2))).to₂
  have hacc := Primrec.list_map (Primrec.list_range.comp hqCount)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.const false) haccAll).to₂
  exact Primrec.pair hqCount (Primrec.pair hrows (Primrec.pair hstart hacc))

end DomainTable

section PullbackTable

private def pullbackSimTable (a : ℕ) (g : List ℕ) (n : ℕ) (M : TableTuple) : TableTuple :=
  let base := a + 1
  let rows := (List.range M.1).map fun q ↦
    (List.range (base ^ n)).map fun c ↦
      if g.all fun idx ↦ decide ((c / base ^ (n - 1 - idx)) % base = a) then q
      else tblStep M q (g.foldl (fun acc idx ↦
        acc * base + ((c / base ^ (n - 1 - idx)) % base)) 0)
  (M.1, rows, M.2.2.1, M.2.2.2)

/-- Coordinate pullback table corresponding to `FinDFA.pullbackConv`. -/
def pullbackTable (D : TableTuple) (a n : ℕ) (g : List ℕ) (M : TableTuple) : TableTuple :=
  prodInterTbl (validDomainTable D a n) (pullbackSimTable a g n M) ((a + 1) ^ n)

private lemma isTableCode_pullbackSimTable {a : ℕ} {g : List ℕ} {n : ℕ} {M : TableTuple}
    (hM : IsTableCode ((a + 1) ^ g.length) M) :
    IsTableCode ((a + 1) ^ n) (pullbackSimTable a g n M) := by
  refine ⟨by simp [pullbackSimTable], fun r hr ↦ ?_, hM.2.2.1, hM.2.2.2⟩
  simp only [pullbackSimTable, List.mem_map, List.mem_range] at hr
  obtain ⟨q, hq, rfl⟩ := hr
  refine ⟨by simp, fun x hx ↦ ?_⟩
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨c, _, rfl⟩ := hx
  split_ifs
  · exact hq
  · have hfold : ∀ (l : List ℕ) (r : ℕ),
        l.foldl (fun acc idx ↦ acc * (a + 1) + ((c / (a + 1) ^ (n - 1 - idx)) % (a + 1))) r <
          (r + 1) * (a + 1) ^ l.length := by
      intro l; induction l using List.reverseRecOn with
      | nil => intro r; simp
      | append_singleton l idx ih =>
        intro r
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
          List.length_singleton, pow_succ, ← Nat.mul_assoc]
        have hmul : (l.foldl (fun acc idx ↦ acc * (a + 1) +
            ((c / (a + 1) ^ (n - 1 - idx)) % (a + 1))) r) * (a + 1) + (a + 1) ≤
            (r + 1) * (a + 1) ^ l.length * (a + 1) :=
          Nat.succ_mul _ (a + 1) ▸ Nat.mul_le_mul_right (a + 1) (ih r)
        have hmod := Nat.mod_lt (c / (a + 1) ^ (n - 1 - idx)) (Nat.add_pos_right a Nat.one_pos)
        omega
    exact tblStep_lt_of_isTableCode hM hq (by simpa using hfold g 0)

/-- `FinDFA.pullbackTable` satisfies `FinDFA.IsTableCode ((a + 1) ^ n)`. -/
theorem isTableCode_pullbackTable {D M : TableTuple} {a n : ℕ} {g : List ℕ}
    (hD : IsTableCode a D) (hM : IsTableCode ((a + 1) ^ g.length) M) :
    IsTableCode ((a + 1) ^ n) (pullbackTable D a n g M) :=
  isTableCode_prodInterTbl (isTableCode_validDomainTable a n hD) (isTableCode_pullbackSimTable hM)

private lemma filterMap_eq_map_of_forall_mem {α β : Type*} {l : List α} {g : α → Option β}
    {h : α → β} (H : ∀ x ∈ l, g x = some (h x)) : l.filterMap g = l.map h := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, H x List.mem_cons_self, List.map_cons,
      ih fun y hy ↦ H y (List.mem_cons_of_mem x hy)]

/-- Evaluating `FinDFA.pullbackTable (tableOfDFA (Equiv.refl (Fin a)) D) a n g M` on
`List.convolveTuple w` computes `(FinDFA.pullbackConv D f M₀).evalBool (List.convolveTuple w)`. -/
theorem pullbackTable_evalTable {a m n : ℕ} (D : FinDFA (Fin a))
    (g : List ℕ) (hg : g.length = m) (f : Fin m → Fin n)
    (hf : ∀ j : Fin m, g[j.val]'(by omega) = (f j).val)
    {M : TableTuple} (hM : IsTableCode ((a + 1) ^ m) M)
    (M₀ : FinDFA (Fin m → Option (Fin a)))
    (hMeval : ∀ v : List (Fin m → Option (Fin a)),
      evalTable M (v.map fun d ↦ (tupleOptEquivFin a m d).val) = M₀.evalBool v)
    (w : Fin n → List (Fin a)) :
    evalTable (pullbackTable (tableOfDFA (Equiv.refl (Fin a)) D) a n g M)
        ((List.convolveTuple w).map fun c ↦ (tupleOptEquivFin a n c).val) =
      (pullbackConv D f M₀).evalBool (List.convolveTuple w) := by
  have hwlt : ∀ k ∈ (List.convolveTuple w).map fun c ↦ (tupleOptEquivFin a n c).val,
      k < (a + 1) ^ n := fun k hk ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hk; exact (tupleOptEquivFin a n c).isLt
  rw [pullbackTable, evalTable_prodInterTbl_of_isTableCode
    (isTableCode_validDomainTable a n (isTableCode_tableOfDFA (Equiv.refl (Fin a)) D))
    (isTableCode_pullbackSimTable (hg ▸ hM)) hwlt, validDomainTable_evalTable]
  let pWord (u : List (Fin n → Option (Fin a))) : List (Fin m → Option (Fin a)) :=
    u.filterMap fun c ↦
      if (List.finRange m).all (fun j ↦ (c (f j)).isNone) then none else some (c ∘ f)
  have hfold_sim : ∀ (q : ℕ) (hq : q < M.1) (u : List (Fin n → Option (Fin a))),
      (u.map fun c ↦ (tupleOptEquivFin a n c).val).foldl
          (tblStep (pullbackSimTable a g n M)) q =
        ((pWord u).map fun d ↦ (tupleOptEquivFin a m d).val).foldl (tblStep M) q := by
    intro q hq u; induction u generalizing q with
    | nil => rfl
    | cons c u ih =>
      have hc_lt : (tupleOptEquivFin a n c).val < (a + 1) ^ n := (tupleOptEquivFin a n c).isLt
      have hall_iff : (g.all fun idx ↦
          decide (((tupleOptEquivFin a n c).val / (a + 1) ^ (n - 1 - idx)) % (a + 1) = a)) =
          (List.finRange m).all (fun j ↦ (c (f j)).isNone) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, decide_eq_true_eq, List.mem_finRange, true_implies,
          Option.isNone_iff_eq_none]
        refine ⟨fun hall j ↦ ?_, fun hall idx hidx ↦ ?_⟩
        · have hdig := hall _ (List.getElem_mem (by omega : j.val < g.length))
          rw [hf j, tupleOptEquivFin_digit c (f j)] at hdig
          cases hcf : c (f j) with
          | none => rfl
          | some y => rw [hcf] at hdig; exact absurd hdig (Nat.ne_of_lt y.isLt)
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hidx
          rw [hf ⟨j, hg ▸ hj⟩, tupleOptEquivFin_digit c (f ⟨j, hg ▸ hj⟩), hall ⟨j, hg ▸ hj⟩]
      have hstepEq : tblStep (pullbackSimTable a g n M) q (tupleOptEquivFin a n c).val =
          if (List.finRange m).all (fun j ↦ (c (f j)).isNone) then q
          else tblStep M q (tupleOptEquivFin a m (c ∘ f)).val := by
        simp only [tblStep, pullbackSimTable, List.getD_eq_getElem?_getD, hq, hc_lt,
          List.getElem?_map, List.getElem?_range, Option.map_some, Option.getD_some, hall_iff]
        split_ifs <;> [rfl; rw [← tupleOptEquivFin_apply_comp g hg f hf c]]
      simp only [List.map_cons, List.foldl_cons, hstepEq]
      by_cases hnone : (List.finRange m).all (fun j ↦ (c (f j)).isNone) = true
      · have hp : pWord (c :: u) = pWord u := by
          dsimp only [pWord]; rw [List.filterMap_cons, hnone]; rfl
        simp only [hnone, ↓reduceIte, hp]; exact ih q hq
      · have hf_bool : (List.finRange m).all (fun j ↦ (c (f j)).isNone) = false :=
          Bool.eq_false_iff.mpr hnone
        have hp : pWord (c :: u) = (c ∘ f) :: pWord u := by
          dsimp only [pWord]; rw [List.filterMap_cons, hf_bool]; rfl
        simp only [hf_bool, Bool.false_eq_true, ↓reduceIte, hp, List.map_cons, List.foldl_cons]
        exact ih _ (tblStep_lt_of_isTableCode hM hq (tupleOptEquivFin a m (c ∘ f)).isLt)
  have hpWord : pWord (List.convolveTuple w) = List.convolveTuple (w ∘ f) := by
    let Lm := List.tupleMaxLength (w ∘ f); let Ln := List.tupleMaxLength w
    have hle : Lm ≤ Ln := List.tupleMaxLength_le_iff.mpr fun j ↦ List.le_tupleMaxLength w (f j)
    rw [List.convolveTuple_def]; dsimp only [pWord]; rw [List.filterMap_map]
    change (List.range Ln).filterMap (fun k ↦
      if (List.finRange m).all (fun j ↦ ((w (f j))[k]?).isNone) then none
      else some fun j ↦ (w (f j))[k]?) = List.convolveTuple (w ∘ f)
    rw [(Nat.add_sub_of_le hle).symm, List.range_add, List.filterMap_append]
    have hleft : (List.range Lm).filterMap (fun k ↦
        if (List.finRange m).all (fun j ↦ ((w (f j))[k]?).isNone) then none
        else some fun j ↦ (w (f j))[k]?) = List.convolveTuple (w ∘ f) := by
      rw [List.convolveTuple_def]; refine filterMap_eq_map_of_forall_mem fun k hk ↦ ?_
      obtain ⟨j₀, hj₀⟩ := (List.lt_tupleMaxLength_iff (w := w ∘ f)).mp (List.mem_range.mp hk)
      have hnot : (List.finRange m).all (fun j ↦ ((w (f j))[k]?).isNone) = false :=
        Bool.eq_false_iff.mpr fun hall ↦ by
          have hj := List.all_eq_true.mp hall j₀ (List.mem_finRange j₀)
          simp [Function.comp_apply] at hj₀; simp [List.getElem?_eq_getElem hj₀] at hj
      simp [hnot, Function.comp_apply]
    have hright : ((List.range (Ln - Lm)).map (Lm + ·)).filterMap (fun k ↦
        if (List.finRange m).all (fun j ↦ ((w (f j))[k]?).isNone) then none
        else some fun j ↦ (w (f j))[k]?) = [] := by
      rw [List.filterMap_eq_nil_iff]; rintro k hk; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk
      have hall : (List.finRange m).all (fun j ↦ ((w (f j))[Lm + r]?).isNone) = true :=
        List.all_eq_true.mpr fun j _ ↦ by
          rw [Option.isNone_iff_eq_none, List.getElem?_eq_none_iff]
          have hlen_j : (w (f j)).length ≤ Lm := List.le_tupleMaxLength (w ∘ f) j; omega
      simp [hall]
    rw [hleft, hright, List.append_nil]
  have hsim : evalTable (pullbackSimTable a g n M)
      ((List.convolveTuple w).map fun c ↦ (tupleOptEquivFin a n c).val) =
      M₀.evalBool (List.convolveTuple (w ∘ f)) := by
    rw [evalTable_def, show (pullbackSimTable a g n M).2.2.1 = M.2.2.1 from rfl,
      show tblAcc (pullbackSimTable a g n M) = tblAcc M from rfl,
      hfold_sim M.2.2.1 hM.2.2.1 (List.convolveTuple w), hpWord]
    exact hMeval (List.convolveTuple (w ∘ f))
  rw [hsim]; apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, ← mem_accepts_iff, ← mem_accepts_iff, ← mem_accepts_iff,
    accepts_validDomainConv, accepts_pullbackConv, Language.convolveTuple_mem_convolveSet_iff,
    Language.convolveTuple_mem_convolveSet_iff]; rfl

/-- Evaluating `FinDFA.pullbackTable (tableOfDFA (Equiv.refl (Fin a)) D) a n g M` on any
word `u : List (Fin n → Option (Fin a))` computes `(FinDFA.pullbackConv D f M₀).evalBool u`. -/
theorem pullbackTable_evalTable_of_list {a m n : ℕ} (D : FinDFA (Fin a))
    (g : List ℕ) (hg : g.length = m) (f : Fin m → Fin n)
    (hf : ∀ j : Fin m, g[j.val]'(by omega) = (f j).val)
    {M : TableTuple} (hM : IsTableCode ((a + 1) ^ m) M)
    (M₀ : FinDFA (Fin m → Option (Fin a)))
    (hMeval : ∀ v : List (Fin m → Option (Fin a)),
      evalTable M (v.map fun d ↦ (tupleOptEquivFin a m d).val) = M₀.evalBool v)
    (u : List (Fin n → Option (Fin a))) :
    evalTable (pullbackTable (tableOfDFA (Equiv.refl (Fin a)) D) a n g M)
        (u.map fun c ↦ (tupleOptEquivFin a n c).val) =
      (pullbackConv D f M₀).evalBool u := by
  by_cases hu : List.IsWellPaddedTupleWord u
  · rw [← List.convolveTuple_deconvolveCoord_of_isWellPaddedTupleWord hu]
    exact pullbackTable_evalTable D g hg f hf hM M₀ hMeval _
  · have hwlt : ∀ k ∈ u.map fun c ↦ (tupleOptEquivFin a n c).val, k < (a + 1) ^ n := fun k hk ↦ by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hk; exact (tupleOptEquivFin a n c).isLt
    have hdom : (validDomainConv D n).evalBool u = false := Bool.eq_false_iff.mpr fun ht ↦ by
      obtain ⟨w, _, rfl⟩ := (Language.mem_convolveSet_iff.mp
        (accepts_validDomainConv D n ▸ (mem_accepts_iff _ _).mpr ht))
      exact hu (List.isWellPaddedTupleWord_convolveTuple w)
    have hrhs : (pullbackConv D f M₀).evalBool u = false := Bool.eq_false_iff.mpr fun ht ↦ by
      obtain ⟨w, _, rfl⟩ := (Language.mem_convolveSet_iff.mp
        (accepts_pullbackConv D f M₀ ▸ (mem_accepts_iff _ _).mpr ht))
      exact hu (List.isWellPaddedTupleWord_convolveTuple w)
    rw [pullbackTable, evalTable_prodInterTbl_of_isTableCode
      (isTableCode_validDomainTable a n (isTableCode_tableOfDFA (Equiv.refl (Fin a)) D))
      (isTableCode_pullbackSimTable (hg ▸ hM)) hwlt, validDomainTable_evalTable, hdom, hrhs]
    rfl

private lemma primrec_pbCell_of {α : Type*} [Primcodable α]
    {a n c q : α → ℕ} {g : α → List ℕ} {M : α → TableTuple}
    (ha : Primrec a) (hn : Primrec n) (hc : Primrec c) (hq : Primrec q)
    (hg : Primrec g) (hM : Primrec M) :
    Primrec fun x : α ↦
      if (g x).all fun idx ↦ decide ((c x / (a x + 1) ^ (n x - 1 - idx)) % (a x + 1) = a x)
      then q x
      else tblStep (M x) (q x)
        ((g x).foldl (fun acc idx ↦
          acc * (a x + 1) + ((c x / (a x + 1) ^ (n x - 1 - idx)) % (a x + 1))) 0) := by
  have hAN := primrec_list_all hg
    (Primrec.eq.decide.comp (primrec_baseDigit_of (ha.comp Primrec.fst) (hn.comp Primrec.fst)
      (hc.comp Primrec.fst) Primrec.snd) (ha.comp Primrec.fst)).to₂
  have hIdx := Primrec.list_foldl hg (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.succ.comp (ha.comp Primrec.fst)))
      (primrec_baseDigit_of (ha.comp Primrec.fst) (hn.comp Primrec.fst)
        (hc.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
  exact Primrec.ite (Primrec.eq.comp hAN (Primrec.const true)) hq (primrec_tblStep_of hM hq hIdx)

/-- `FinDFA.pullbackTable` is primitive recursive. -/
theorem primrec_pullbackTable :
    Primrec fun p : ((TableTuple × ℕ) × (ℕ × List ℕ)) × TableTuple ↦
      pullbackTable p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
  let P := ((TableTuple × ℕ) × (ℕ × List ℕ)) × TableTuple
  have ha : Primrec fun p : P ↦ p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec fun p : P ↦ p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hg : Primrec fun p : P ↦ p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hM : Primrec fun p : P ↦ p.2 := Primrec.snd
  have hsymN : Primrec fun p : P ↦ (p.1.1.2 + 1) ^ p.1.2.1 :=
    Primrec.nat_pow.comp (Primrec.succ.comp ha) hn
  have hsim : Primrec fun p : P ↦ pullbackSimTable p.1.1.2 p.1.2.2 p.1.2.1 p.2 := by
    have hcell : Primrec fun y : (P × ℕ) × ℕ ↦
          if (y.1.1.1.2.2.all fun idx ↦
              decide ((y.2 / (y.1.1.1.1.2 + 1) ^ (y.1.1.1.2.1 - 1 - idx)) %
                (y.1.1.1.1.2 + 1) = y.1.1.1.1.2))
          then y.1.2
          else tblStep y.1.1.2 y.1.2 (y.1.1.1.2.2.foldl (fun acc idx ↦
            acc * (y.1.1.1.1.2 + 1) +
              ((y.2 / (y.1.1.1.1.2 + 1) ^ (y.1.1.1.2.1 - 1 - idx)) % (y.1.1.1.1.2 + 1))) 0) :=
      primrec_pbCell_of (ha.comp (Primrec.fst.comp Primrec.fst))
        (hn.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd (Primrec.snd.comp Primrec.fst)
        (hg.comp (Primrec.fst.comp Primrec.fst)) (hM.comp (Primrec.fst.comp Primrec.fst))
    have hrows := Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp hM))
      (Primrec.list_map (Primrec.list_range.comp (hsymN.comp Primrec.fst)) hcell.to₂).to₂
    exact Primrec.pair (Primrec.fst.comp hM)
      (Primrec.pair hrows
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hM)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hM)))))
  exact primrec_prodInterTbl.comp
    ((primrec_validDomainTable.comp
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst) |>.pair ha).pair hn) |>.pair hsim).pair
      hsymN)

end PullbackTable

end FinDFA
