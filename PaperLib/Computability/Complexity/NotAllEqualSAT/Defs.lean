module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Monotone Not-All-Equal 3-SAT: Canonical Carrier, Encodings, and Reductions

Canonical `Fin`-indexed carrier, prefix-free unary bit-string encoding, decision languages,
witnesses, linear-size preprocessing reduction, and `SimpleGraph.FinGraph` section/retraction
maps for monotone not-all-equal 3-SAT (`MNAE-3-SAT`).

Because clause variables lie in `Fin numVars`, out-of-bounds indices are impossible by
construction. The encoding `Computability.encodeMNAE3` concatenates prefix-free unary numerals
(`1^k 0`); for `n` variables and `m` clauses its bit-length satisfies
`n + 1 + 3m ≤ (encodeMNAE3 Φ).length ≤ n + 1 + 3mn`, polynomially equivalent to the standard
binary listing of `n` variables and `m` clauses.

## Main declarations

- **Carrier & predicates**: `MNAE3Clause`, `MNAE3SATInstance`, `IsDistinct`, `HasVar`,
  `Satisfies`, `satisfies_iff_exists_true_and_false`, `satisfies_not_iff`, `varDegree`,
  `IsFeasible`, `IsSimpleMinDegTwo`.
- **Encoding & decoder**: `encodeUnaryNat`, `decodeUnaryNat`, `encodeMNAE3`, `decodeClausesAux`,
  `decodeClauses`, `decodeMNAE3`, `decodeMNAE3_encodeMNAE3`, `encodeMNAE3_injective`,
  `le_length_encodeMNAE3`, `length_encodeMNAE3_le`.
- **Languages & witnesses**: `mnae3SATLanguage`, `mnae3SATMinDegTwoLanguage`, `trivSatInstance`
  ($K_4^{(3)}$, SAT), `k5TripleInstance` ($K_5^{(3)}$, UNSAT), `fanoPlaneInstance`
  ($\mathrm{PG}(2, 2)$, UNSAT), and non-vacuity / non-tautology theorems.
- **Preprocessing reduction**: `hasAllEqualClause`, `reduceClauseGadget`, `reduceDegreeBooster`,
  `reduceGeneralMNAE3`, `reduceToMinDegTwoMNAE3`, `isSimpleMinDegTwo_reduceToMinDegTwoMNAE3`,
  `isFeasible_reduceToMinDegTwoMNAE3_iff`, `numVars_reduceToMinDegTwoMNAE3_le`,
  `clauses_length_reduceToMinDegTwoMNAE3_le`.
- **Graph-encoding transfer**: `embedFinGraphToMNAE3`, `retractMNAE3ToFinGraph`,
  `retractMNAE3ToFinGraph_embedFinGraphToMNAE3`, `embedFinGraphToMNAE3_injective`,
  `encodeMNAE3_embedFinGraphToMNAE3`, `encodeFinGraph_retractMNAE3ToFinGraph`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Canonical Carrier and Predicates -/

/-- A monotone 3-SAT clause over `n` Boolean variables indexed by `Fin n`. -/
abbrev MNAE3Clause (n : ℕ) : Type := Fin n × Fin n × Fin n

/-- A canonical instance of monotone not-all-equal 3-SAT: a variable count `numVars` and a list
of positive 3-variable clauses indexed by `Fin numVars`. -/
structure MNAE3SATInstance where
  /-- The number of Boolean variables in the instance. -/
  numVars : ℕ
  /-- The list of monotone 3-variable clauses over `Fin numVars`. -/
  clauses : List (MNAE3Clause numVars)
  deriving DecidableEq

/-- Extensionality for `MNAE3SATInstance`. -/
@[ext] theorem MNAE3SATInstance.ext {Φ₁ Φ₂ : MNAE3SATInstance}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl

namespace MNAE3Clause

/-- Predicate asserting that the three variable indices of clause `c` are pairwise distinct. -/
def IsDistinct {n : ℕ} (c : MNAE3Clause n) : Prop := c.1 ≠ c.2.1 ∧ c.2.1 ≠ c.2.2 ∧ c.1 ≠ c.2.2

lemma isDistinct_def {n : ℕ} (c : MNAE3Clause n) :
    c.IsDistinct = (c.1 ≠ c.2.1 ∧ c.2.1 ≠ c.2.2 ∧ c.1 ≠ c.2.2) := rfl

@[simp, grind =] lemma isDistinct_iff {n : ℕ} {c : MNAE3Clause n} :
    c.IsDistinct ↔ c.1 ≠ c.2.1 ∧ c.2.1 ≠ c.2.2 ∧ c.1 ≠ c.2.2 := Iff.rfl

/-- Decidability of `MNAE3Clause.IsDistinct`. -/
instance instDecidableIsDistinct {n : ℕ} (c : MNAE3Clause n) : Decidable c.IsDistinct :=
  inferInstanceAs (Decidable (c.1 ≠ c.2.1 ∧ c.2.1 ≠ c.2.2 ∧ c.1 ≠ c.2.2))

/-- Predicate asserting that variable `v` occurs in clause `c`. -/
def HasVar {n : ℕ} (c : MNAE3Clause n) (v : Fin n) : Prop := v = c.1 ∨ v = c.2.1 ∨ v = c.2.2

lemma hasVar_def {n : ℕ} (c : MNAE3Clause n) (v : Fin n) :
    c.HasVar v = (v = c.1 ∨ v = c.2.1 ∨ v = c.2.2) := rfl

@[simp, grind =] lemma hasVar_iff {n : ℕ} {c : MNAE3Clause n} {v : Fin n} :
    c.HasVar v ↔ v = c.1 ∨ v = c.2.1 ∨ v = c.2.2 := Iff.rfl

/-- Decidability of `MNAE3Clause.HasVar`. -/
instance instDecidableHasVar {n : ℕ} (c : MNAE3Clause n) (v : Fin n) : Decidable (c.HasVar v) :=
  inferInstanceAs (Decidable (v = c.1 ∨ v = c.2.1 ∨ v = c.2.2))

/-- Not-all-equal satisfaction of a monotone clause `c` under truth assignment `τ`. -/
def Satisfies {n : ℕ} (c : MNAE3Clause n) (τ : Fin n → Bool) : Prop :=
  ¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2)

lemma satisfies_def {n : ℕ} (c : MNAE3Clause n) (τ : Fin n → Bool) :
    c.Satisfies τ = (¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2)) := rfl

@[simp, grind =] lemma satisfies_iff {n : ℕ} {c : MNAE3Clause n} {τ : Fin n → Bool} :
    c.Satisfies τ ↔ ¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2) := Iff.rfl

/-- Decidability of `MNAE3Clause.Satisfies`. -/
instance instDecidableSatisfies {n : ℕ} (c : MNAE3Clause n) (τ : Fin n → Bool) :
    Decidable (c.Satisfies τ) :=
  inferInstanceAs (Decidable (¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2)))

/-- A clause `c` is not-all-equal satisfied by `τ` iff it contains both a `true` and a `false`
variable under `τ`. -/
theorem satisfies_iff_exists_true_and_false {n : ℕ} (c : MNAE3Clause n) (τ : Fin n → Bool) :
    c.Satisfies τ ↔
      (∃ v, c.HasVar v ∧ τ v = true) ∧ (∃ v, c.HasVar v ∧ τ v = false) := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨vt, hvt, hτt⟩, ⟨vf, hvf, hτf⟩⟩ ⟨h12, h23⟩ ↦ ?_⟩
  · cases h1 : τ c.1 <;> cases h2 : τ c.2.1 <;> cases h3 : τ c.2.2 <;>
      first
      | exact (h ⟨h1.trans h2.symm, h2.trans h3.symm⟩).elim
      | exact ⟨⟨c.1, by simp, h1⟩, ⟨c.2.1, by simp, h2⟩⟩
      | exact ⟨⟨c.1, by simp, h1⟩, ⟨c.2.2, by simp, h3⟩⟩
      | exact ⟨⟨c.2.1, by simp, h2⟩, ⟨c.1, by simp, h1⟩⟩
      | exact ⟨⟨c.2.2, by simp, h3⟩, ⟨c.1, by simp, h1⟩⟩
  · have hc : ∀ v, c.HasVar v → τ v = τ c.1 := by
      rintro v (rfl | rfl | rfl) <;> [rfl; exact h12.symm; exact (h12.trans h23).symm]
    exact Bool.noConfusion (((hτt.symm.trans (hc vt hvt)).trans (hc vf hvf).symm).trans hτf)

/-- Symmetry under global negation: `c` is satisfied by `!τ` iff it is satisfied by `τ`. -/
theorem satisfies_not_iff {n : ℕ} (c : MNAE3Clause n) (τ : Fin n → Bool) :
    c.Satisfies (fun v ↦ !τ v) ↔ c.Satisfies τ := by simp [satisfies_iff]

/-- A degenerate clause whose three variables coincide is never satisfied. -/
theorem not_satisfies_of_all_eq {n : ℕ} {c : MNAE3Clause n} (h12 : c.1 = c.2.1)
    (h23 : c.2.1 = c.2.2) (τ : Fin n → Bool) : ¬ c.Satisfies τ := by simp [satisfies_iff, h12, h23]

end MNAE3Clause

namespace MNAE3SATInstance

/-- Number of clauses in `Φ` in which variable `v` occurs. -/
def varDegree (Φ : MNAE3SATInstance) (v : Fin Φ.numVars) : ℕ :=
  (Φ.clauses.filter fun c ↦ decide (c.HasVar v)).length

lemma varDegree_def (Φ : MNAE3SATInstance) (v : Fin Φ.numVars) :
    Φ.varDegree v = (Φ.clauses.filter fun c ↦ decide (c.HasVar v)).length := rfl

/-- Feasibility (satisfiability) of an `MNAE3SATInstance`. -/
def IsFeasible (Φ : MNAE3SATInstance) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ

lemma isFeasible_def (Φ : MNAE3SATInstance) :
    Φ.IsFeasible = (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ) := rfl

@[simp, grind =] lemma isFeasible_iff {Φ : MNAE3SATInstance} :
    Φ.IsFeasible ↔ ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ := Iff.rfl

/-- Negation symmetry for truth assignments on an entire `MNAE3SATInstance`. -/
theorem forall_satisfies_not_iff (Φ : MNAE3SATInstance) (τ : Fin Φ.numVars → Bool) :
    (∀ c ∈ Φ.clauses, c.Satisfies (fun v ↦ !τ v)) ↔ ∀ c ∈ Φ.clauses, c.Satisfies τ :=
  ⟨fun h c hc ↦ (c.satisfies_not_iff τ).mp (h c hc),
   fun h c hc ↦ (c.satisfies_not_iff τ).mpr (h c hc)⟩

/-- Any instance containing an all-equal clause `(a, a, a)` is unsatisfiable. -/
theorem not_isFeasible_of_all_eq_clause {Φ : MNAE3SATInstance}
    (h : ∃ c ∈ Φ.clauses, c.1 = c.2.1 ∧ c.2.1 = c.2.2) : ¬ Φ.IsFeasible := fun ⟨τ, hτ⟩ ↦
  let ⟨c, hc, h12, h23⟩ := h; MNAE3Clause.not_satisfies_of_all_eq h12 h23 τ (hτ c hc)

/-- Any instance with no clauses is vacuously feasible. -/
theorem isFeasible_of_clauses_nil {Φ : MNAE3SATInstance} (h : Φ.clauses = []) : Φ.IsFeasible :=
  ⟨fun _ ↦ false, fun _ hc ↦ by simp [h] at hc⟩

/-- Simple minimum-degree-2 regularity: at least `3` variables, nonempty clause list, pairwise
distinct literals in every clause, and every variable occurring in at least `2` clauses. -/
def IsSimpleMinDegTwo (Φ : MNAE3SATInstance) : Prop :=
  3 ≤ Φ.numVars ∧ Φ.clauses ≠ [] ∧ (∀ c ∈ Φ.clauses, c.IsDistinct) ∧
    ∀ v : Fin Φ.numVars, 2 ≤ Φ.varDegree v

lemma isSimpleMinDegTwo_def (Φ : MNAE3SATInstance) :
    Φ.IsSimpleMinDegTwo = (3 ≤ Φ.numVars ∧ Φ.clauses ≠ [] ∧ (∀ c ∈ Φ.clauses, c.IsDistinct) ∧
      ∀ v : Fin Φ.numVars, 2 ≤ Φ.varDegree v) := rfl

@[simp, grind =] lemma isSimpleMinDegTwo_iff {Φ : MNAE3SATInstance} :
    Φ.IsSimpleMinDegTwo ↔ 3 ≤ Φ.numVars ∧ Φ.clauses ≠ [] ∧ (∀ c ∈ Φ.clauses, c.IsDistinct) ∧
      ∀ v : Fin Φ.numVars, 2 ≤ Φ.varDegree v := Iff.rfl

/-- Decidability of `MNAE3SATInstance.IsSimpleMinDegTwo`. -/
instance instDecidableIsSimpleMinDegTwo (Φ : MNAE3SATInstance) :
    Decidable Φ.IsSimpleMinDegTwo :=
  inferInstanceAs (Decidable (3 ≤ Φ.numVars ∧ Φ.clauses ≠ [] ∧
    (∀ c ∈ Φ.clauses, c.IsDistinct) ∧ ∀ v : Fin Φ.numVars, 2 ≤ Φ.varDegree v))

end MNAE3SATInstance

/-! ### Section 2: Canonical Prefix-Free Unary Bit-String Encoding -/

/-- Prefix-free unary encoding of `k : ℕ` as `k` `true` bits followed by `false` (`1^k 0`). -/
def encodeUnaryNat (k : ℕ) : List Bool := List.replicate k true ++ [false]

lemma encodeUnaryNat_def (k : ℕ) : encodeUnaryNat k = List.replicate k true ++ [false] := rfl

@[simp, grind =] lemma length_encodeUnaryNat (k : ℕ) : (encodeUnaryNat k).length = k + 1 := by
  simp [encodeUnaryNat]

lemma encodeUnaryNat_ne_nil (k : ℕ) : encodeUnaryNat k ≠ [] := fun h ↦ by
  have := congrArg List.length h; simp at this

/-- Recursive prefix decoder inverting `encodeUnaryNat`. -/
def decodeUnaryNat : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (decodeUnaryNat rest).map fun p ↦ (p.1 + 1, p.2)

@[simp, grind =] lemma decodeUnaryNat_false_cons (rest : List Bool) :
    decodeUnaryNat (false :: rest) = some (0, rest) := rfl

@[simp, grind =] lemma decodeUnaryNat_true_cons (rest : List Bool) :
    decodeUnaryNat (true :: rest) = (decodeUnaryNat rest).map fun p ↦ (p.1 + 1, p.2) := rfl

/-- Prefix round-trip: `decodeUnaryNat` recovers `(k, rest)` from `encodeUnaryNat k ++ rest`. -/
@[simp, grind =] theorem decodeUnaryNat_encodeUnaryNat_append (k : ℕ) (rest : List Bool) :
    decodeUnaryNat (encodeUnaryNat k ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show encodeUnaryNat (k + 1) ++ rest = true :: (encodeUnaryNat k ++ rest) by
      simp [encodeUnaryNat, List.replicate_succ], decodeUnaryNat_true_cons, ih]; rfl

/-- Exact round-trip: `decodeUnaryNat (encodeUnaryNat k) = some (k, [])`. -/
theorem decodeUnaryNat_encodeUnaryNat (k : ℕ) :
    decodeUnaryNat (encodeUnaryNat k) = some (k, []) := by
  simpa using decodeUnaryNat_encodeUnaryNat_append k []

/-- Canonical bit-string encoding of `Φ : MNAE3SATInstance`: `numVars` in unary followed by each
clause's three indices in unary (polynomially equivalent to binary listing of `n` vars and `m`
clauses). -/
def encodeMNAE3 (Φ : MNAE3SATInstance) : List Bool :=
  encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
    encodeUnaryNat c.1.val ++ encodeUnaryNat c.2.1.val ++ encodeUnaryNat c.2.2.val

lemma encodeMNAE3_def (Φ : MNAE3SATInstance) :
    encodeMNAE3 Φ = encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
      encodeUnaryNat c.1.val ++ encodeUnaryNat c.2.1.val ++ encodeUnaryNat c.2.2.val := rfl

/-- Fuel-bounded decoder for a concatenated sequence of unary-encoded `MNAE3Clause n` triples. -/
def decodeClausesAux (n : ℕ) : ℕ → List Bool → Option (List (MNAE3Clause n))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bs =>
    (decodeUnaryNat (b :: bs)).bind fun (a, r1) ↦
    (decodeUnaryNat r1).bind fun (b', r2) ↦
    (decodeUnaryNat r2).bind fun (c, r3) ↦
      if h : a < n ∧ b' < n ∧ c < n then
        (decodeClausesAux n fuel r3).map fun cs ↦ (⟨a, h.1⟩, ⟨b', h.2.1⟩, ⟨c, h.2.2⟩) :: cs
      else none

/-- Decoder for a concatenated sequence of unary-encoded `MNAE3Clause n` triples. -/
def decodeClauses (n : ℕ) (bs : List Bool) : Option (List (MNAE3Clause n)) :=
  decodeClausesAux n bs.length bs

private lemma decodeClausesAux_encode (n : ℕ) (cs : List (MNAE3Clause n)) :
    ∀ fuel, cs.length ≤ fuel → decodeClausesAux n fuel (cs.flatMap fun c ↦
      encodeUnaryNat c.1.val ++ encodeUnaryNat c.2.1.val ++ encodeUnaryNat c.2.2.val) =
          some cs := by
  induction cs with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons c cs ih =>
    intro fuel hfuel; cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      let enc : MNAE3Clause n → List Bool := fun d ↦
        encodeUnaryNat d.1.val ++ encodeUnaryNat d.2.1.val ++ encodeUnaryNat d.2.2.val
      change decodeClausesAux n (fuel + 1) (enc c ++ cs.flatMap enc) = some (c :: cs)
      have ha : enc c ++ cs.flatMap enc = encodeUnaryNat c.1.val ++ (encodeUnaryNat c.2.1.val ++
        (encodeUnaryNat c.2.2.val ++ cs.flatMap enc)) := by simp [enc, List.append_assoc]
      obtain ⟨b, bs, hc⟩ := List.exists_cons_of_ne_nil
        (ha ▸ List.append_ne_nil_of_left_ne_nil (encodeUnaryNat_ne_nil c.1.val) _)
      rw [hc, decodeClausesAux, ← hc, ha]
      have hih : decodeClausesAux n fuel (cs.flatMap enc) = some cs :=
        ih fuel (by simp at hfuel; omega)
      simp only [decodeUnaryNat_encodeUnaryNat_append, Option.bind_some, c.1.isLt, c.2.1.isLt,
          c.2.2.isLt,
        and_self, ↓reduceDIte, Fin.eta, hih, Option.map_some]

private lemma encodeClauses_length_bounds (n : ℕ) (cs : List (MNAE3Clause n)) :
    3 * cs.length ≤ (cs.flatMap fun c ↦
      encodeUnaryNat c.1.val ++ encodeUnaryNat c.2.1.val ++ encodeUnaryNat c.2.2.val).length ∧
    (cs.flatMap fun c ↦
      encodeUnaryNat c.1.val ++ encodeUnaryNat c.2.1.val ++ encodeUnaryNat c.2.2.val).length ≤
      3 * cs.length * n := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, length_encodeUnaryNat, List.length_cons]
    have h1 := c.1.isLt; have h2 := c.2.1.isLt; have h3 := c.2.2.isLt
    have hmul : 3 * (cs.length + 1) * n = 3 * cs.length * n + 3 * n := by ring
    omega

/-- Round-trip of `decodeClauses` on a flat-mapped list of encoded clauses. -/
theorem decodeClauses_encode (n : ℕ) (cs : List (MNAE3Clause n)) :
    decodeClauses n (cs.flatMap fun c ↦
      encodeUnaryNat c.1.val ++ encodeUnaryNat c.2.1.val ++ encodeUnaryNat c.2.2.val) = some cs :=
  decodeClausesAux_encode n cs _ (by have := (encodeClauses_length_bounds n cs).1; omega)

/-- Explicit left inverse of `encodeMNAE3`. -/
def decodeMNAE3 (bs : List Bool) : Option MNAE3SATInstance :=
  match decodeUnaryNat bs with
  | none => none
  | some (n, rest) => (decodeClauses n rest).map fun cs ↦ ⟨n, cs⟩

/-- Exact round-trip: `decodeMNAE3 (encodeMNAE3 Φ) = some Φ`. -/
@[simp, grind =] theorem decodeMNAE3_encodeMNAE3 (Φ : MNAE3SATInstance) :
    decodeMNAE3 (encodeMNAE3 Φ) = some Φ := by
  simp only [decodeMNAE3, encodeMNAE3, decodeUnaryNat_encodeUnaryNat_append,
    decodeClauses_encode, Option.map_some]

/-- The canonical unary bit-string encoding `encodeMNAE3` is injective. -/
theorem encodeMNAE3_injective : Function.Injective encodeMNAE3 := fun _ _ h ↦ by
  have := congrArg decodeMNAE3 h; simpa [decodeMNAE3_encodeMNAE3] using this

/-- Lower bound on the bit-length of `encodeMNAE3 Φ`: at least `n + 1 + 3 * m`. -/
theorem le_length_encodeMNAE3 (Φ : MNAE3SATInstance) :
    Φ.numVars + 1 + 3 * Φ.clauses.length ≤ (encodeMNAE3 Φ).length := by
  rw [encodeMNAE3_def, List.length_append, length_encodeUnaryNat]
  exact Nat.add_le_add_left (encodeClauses_length_bounds Φ.numVars Φ.clauses).1 _

/-- Upper bound on the bit-length of `encodeMNAE3 Φ`: at most `n + 1 + 3 * m * n`. -/
theorem length_encodeMNAE3_le (Φ : MNAE3SATInstance) :
    (encodeMNAE3 Φ).length ≤ Φ.numVars + 1 + 3 * Φ.clauses.length * Φ.numVars := by
  rw [encodeMNAE3_def, List.length_append, length_encodeUnaryNat]
  exact Nat.add_le_add_left (encodeClauses_length_bounds Φ.numVars Φ.clauses).2 _

/-! ### Section 3: Decision Languages -/

/-- The monotone not-all-equal 3-SAT decision language. -/
def mnae3SATLanguage : Set MNAE3SATInstance := {Φ | Φ.IsFeasible}

lemma mnae3SATLanguage_def : mnae3SATLanguage = {Φ | Φ.IsFeasible} := rfl

@[simp, grind =] lemma mem_mnae3SATLanguage_iff {Φ : MNAE3SATInstance} :
    Φ ∈ mnae3SATLanguage ↔ Φ.IsFeasible := Iff.rfl

/-- The simple minimum-degree-2 monotone not-all-equal 3-SAT decision language. -/
def mnae3SATMinDegTwoLanguage : Set MNAE3SATInstance := {Φ | Φ.IsSimpleMinDegTwo ∧ Φ.IsFeasible}

lemma mnae3SATMinDegTwoLanguage_def :
    mnae3SATMinDegTwoLanguage = {Φ | Φ.IsSimpleMinDegTwo ∧ Φ.IsFeasible} := rfl

@[simp, grind =] lemma mem_mnae3SATMinDegTwoLanguage_iff {Φ : MNAE3SATInstance} :
    Φ ∈ mnae3SATMinDegTwoLanguage ↔ Φ.IsSimpleMinDegTwo ∧ Φ.IsFeasible := Iff.rfl

/-- Inclusion of `mnae3SATMinDegTwoLanguage` in `mnae3SATLanguage`. -/
theorem mnae3SATMinDegTwoLanguage_subset :
    mnae3SATMinDegTwoLanguage ⊆ mnae3SATLanguage := fun _ h ↦ h.2

/-! ### Section 4: Concrete Witnesses and Non-Vacuity -/

/-- Canonical satisfiable simple minimum-degree-2 witness: $K_4^{(3)}$ on `4` vertices (`4`
distinct triples, degree `3`). Note $K_4^{(3)}$ is 2-colorable via `![true, true, false, false]`,
whereas $K_5^{(3)}$ (`k5TripleInstance`) is the smallest unsatisfiable complete 3-uniform
hypergraph. -/
def trivSatInstance : MNAE3SATInstance where
  numVars := 4
  clauses := [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

/-- `trivSatInstance` satisfies `IsSimpleMinDegTwo`. -/
theorem isSimpleMinDegTwo_trivSatInstance : trivSatInstance.IsSimpleMinDegTwo := by
  dsimp only [MNAE3SATInstance.IsSimpleMinDegTwo, trivSatInstance]
  refine ⟨by decide, by decide, fun c hc ↦ ?_, fun v ↦ by fin_cases v <;> decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- `trivSatInstance` is feasible, witnessed by `true` on `{0, 1}` and `false` on `{2, 3}`. -/
theorem isFeasible_trivSatInstance : trivSatInstance.IsFeasible :=
  ⟨fun i ↦ decide (i.val < 2), by decide⟩

/-- `trivSatInstance` lies in `mnae3SATLanguage`. -/
theorem trivSatInstance_mem_mnae3SATLanguage : trivSatInstance ∈ mnae3SATLanguage :=
  isFeasible_trivSatInstance

/-- `trivSatInstance` lies in `mnae3SATMinDegTwoLanguage`. -/
theorem trivSatInstance_mem_mnae3SATMinDegTwoLanguage :
    trivSatInstance ∈ mnae3SATMinDegTwoLanguage :=
  ⟨isSimpleMinDegTwo_trivSatInstance, isFeasible_trivSatInstance⟩

/-- Canonical unsatisfiable complete 3-uniform hypergraph witness $K_5^{(3)}$ on `5` vertices
(`10` distinct triples, degree `6`). Every `Bool`-coloring of `5` vertices forces a monochromatic
triple by the pigeonhole principle. -/
def k5TripleInstance : MNAE3SATInstance where
  numVars := 5
  clauses :=
    [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4),
     (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]

/-- `k5TripleInstance` satisfies `IsSimpleMinDegTwo`. -/
theorem isSimpleMinDegTwo_k5TripleInstance : k5TripleInstance.IsSimpleMinDegTwo := by
  dsimp only [MNAE3SATInstance.IsSimpleMinDegTwo, k5TripleInstance]
  refine ⟨by decide, by decide, fun c hc ↦ ?_, fun v ↦ by fin_cases v <;> decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma not_isFeasible_of_wlog_zero {Φ : MNAE3SATInstance} (hpos : 0 < Φ.numVars)
    (h : ∀ τ : Fin Φ.numVars → Bool, τ ⟨0, hpos⟩ = true →
      (∀ c ∈ Φ.clauses, c.Satisfies τ) → False) : ¬ Φ.IsFeasible := fun ⟨τ, hτ⟩ ↦ by
  cases h0 : τ ⟨0, hpos⟩ with
  | true => exact h τ h0 hτ
  | false => exact h (fun v ↦ !τ v) (by simp [h0]) ((Φ.forall_satisfies_not_iff τ).mpr hτ)

private lemma force_ne {a b c : Bool} (h : ¬ (a = b ∧ b = c)) (hab : a = b) : c = !a := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- `k5TripleInstance` is unsatisfiable by pigeonhole on `Fin 5 → Bool`. -/
theorem not_isFeasible_k5TripleInstance : ¬ k5TripleInstance.IsFeasible := by
  refine not_isFeasible_of_wlog_zero (by decide) fun (f : Fin 5 → Bool) h0 hτ ↦ ?_
  have hm : ∀ c ∈ ([(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4),
      (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)] : List (MNAE3Clause 5)),
      ¬ (f c.1 = f c.2.1 ∧ f c.2.1 = f c.2.2) := hτ
  have := hm (0, 1, 2) (by simp); have := hm (0, 1, 3) (by simp); have := hm (0, 1, 4) (by simp)
  have := hm (0, 2, 3) (by simp); have := hm (0, 2, 4) (by simp); have := hm (0, 3, 4) (by simp)
  have := hm (1, 2, 3) (by simp); have := hm (1, 2, 4) (by simp); have := hm (1, 3, 4) (by simp)
  have := hm (2, 3, 4) (by simp)
  have h0' : f 0 = true := h0
  cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;> cases h4 : f 4 <;> simp_all

/-- `k5TripleInstance` does not lie in `mnae3SATLanguage`. -/
theorem k5TripleInstance_not_mem_mnae3SATLanguage : k5TripleInstance ∉ mnae3SATLanguage :=
  not_isFeasible_k5TripleInstance

/-- `k5TripleInstance` does not lie in `mnae3SATMinDegTwoLanguage`. -/
theorem k5TripleInstance_not_mem_mnae3SATMinDegTwoLanguage :
    k5TripleInstance ∉ mnae3SATMinDegTwoLanguage := fun h ↦ not_isFeasible_k5TripleInstance h.2

/-- The Fano plane $\mathrm{PG}(2, 2)$ as a `7`-variable, `7`-clause monotone NAE-3-SAT instance
(cyclic shifts of `{0, 1, 3}` modulo `7`, degree `3`), the classical minimum-edge 3-chromatic
3-uniform hypergraph. -/
def fanoPlaneInstance : MNAE3SATInstance where
  numVars := 7
  clauses := [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]

/-- `fanoPlaneInstance` satisfies `IsSimpleMinDegTwo`. -/
theorem isSimpleMinDegTwo_fanoPlaneInstance : fanoPlaneInstance.IsSimpleMinDegTwo := by
  dsimp only [MNAE3SATInstance.IsSimpleMinDegTwo, fanoPlaneInstance]
  refine ⟨by decide, by decide, fun c hc ↦ ?_, fun v ↦ by fin_cases v <;> decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma force_false {a b c : Bool} (h : ¬ (a = b ∧ b = c)) (ha : a = true)
    (hb : b = true) : c = false := by cases c <;> simp_all

private lemma force_true {a b c : Bool} (h : ¬ (a = b ∧ b = c)) (ha : a = false)
    (hb : b = false) : c = true := by cases c <;> simp_all

/-- `fanoPlaneInstance` is unsatisfiable: the Fano plane admits no proper 2-coloring. -/
theorem not_isFeasible_fanoPlaneInstance : ¬ fanoPlaneInstance.IsFeasible := by
  refine not_isFeasible_of_wlog_zero (by decide) fun (f : Fin 7 → Bool) h0 hτ ↦ ?_
  have hm : ∀ c ∈ ([(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)] :
      List (MNAE3Clause 7)), ¬ (f c.1 = f c.2.1 ∧ f c.2.1 = f c.2.2) := hτ
  have l0 := hm (0, 1, 3) (by simp); have l1 := hm (1, 2, 4) (by simp)
  have l2 := hm (2, 3, 5) (by simp); have l3 := hm (3, 4, 6) (by simp)
  have l4 := hm (4, 5, 0) (by simp); have l5 := hm (5, 6, 1) (by simp)
  have l6 := hm (6, 0, 2) (by simp)
  have h0' : f 0 = true := h0
  have sym : ∀ {a b c : Bool}, ¬ (a = b ∧ b = c) → ¬ (b = c ∧ c = a) := fun h ⟨h1, h2⟩ ↦
    h ⟨h2.symm.trans h1.symm, h1⟩
  cases h1 : f 1 with
  | true =>
    have h3 := force_false l0 h0' h1
    cases h2 : f 2 with
    | true =>
      have h6 := force_false (sym l6) h0' h2; have h4 := force_true (sym (sym l3)) h6 h3
      exact l1 ⟨h1.trans h2.symm, h2.trans h4.symm⟩
    | false =>
      have h5 := force_true l2 h2 h3; have h4 := force_false (sym l4) h5 h0'
      have h6 := force_true l3 h3 h4; exact l5 ⟨h5.trans h6.symm, h6.trans h1.symm⟩
  | false =>
    cases h2 : f 2 with
    | true =>
      have h6 := force_false (sym l6) h0' h2; have h5 := force_true (sym l5) h6 h1
      have h4 := force_false (sym l4) h5 h0'; have h3 := force_true (sym l3) h4 h6
      exact l2 ⟨h2.trans h3.symm, h3.trans h5.symm⟩
    | false =>
      have h4 := force_true l1 h1 h2; have h5 := force_false (sym (sym l4)) h0' h4
      have h6 := force_true (sym (sym l5)) h1 h5; have h3 := force_true (sym (sym l2)) h5 h2
      exact l3 ⟨h3.trans h4.symm, h4.trans h6.symm⟩

/-- `fanoPlaneInstance` does not lie in `mnae3SATLanguage`. -/
theorem fanoPlaneInstance_not_mem_mnae3SATLanguage : fanoPlaneInstance ∉ mnae3SATLanguage :=
  not_isFeasible_fanoPlaneInstance

/-- `fanoPlaneInstance` does not lie in `mnae3SATMinDegTwoLanguage`. -/
theorem fanoPlaneInstance_not_mem_mnae3SATMinDegTwoLanguage :
    fanoPlaneInstance ∉ mnae3SATMinDegTwoLanguage := fun h ↦ not_isFeasible_fanoPlaneInstance h.2

/-- Non-vacuity: `mnae3SATLanguage` is nonempty. -/
theorem mnae3SATLanguage_nonempty : mnae3SATLanguage.Nonempty :=
  ⟨trivSatInstance, trivSatInstance_mem_mnae3SATLanguage⟩

/-- Non-vacuity: `mnae3SATLanguage ≠ ∅`. -/
theorem mnae3SATLanguage_ne_empty : mnae3SATLanguage ≠ ∅ := mnae3SATLanguage_nonempty.ne_empty

/-- Non-tautology: `mnae3SATLanguage` is a proper subset of `Set.univ`. -/
theorem mnae3SATLanguage_ne_univ : mnae3SATLanguage ≠ Set.univ := fun h ↦
  fanoPlaneInstance_not_mem_mnae3SATLanguage (h ▸ Set.mem_univ _)

/-- Non-vacuity: `mnae3SATMinDegTwoLanguage` is nonempty. -/
theorem mnae3SATMinDegTwoLanguage_nonempty : mnae3SATMinDegTwoLanguage.Nonempty :=
  ⟨trivSatInstance, trivSatInstance_mem_mnae3SATMinDegTwoLanguage⟩

/-- Non-vacuity: `mnae3SATMinDegTwoLanguage ≠ ∅`. -/
theorem mnae3SATMinDegTwoLanguage_ne_empty : mnae3SATMinDegTwoLanguage ≠ ∅ :=
  mnae3SATMinDegTwoLanguage_nonempty.ne_empty

/-- Non-tautology: `mnae3SATMinDegTwoLanguage` is a proper subset of `Set.univ`. -/
theorem mnae3SATMinDegTwoLanguage_ne_univ : mnae3SATMinDegTwoLanguage ≠ Set.univ := fun h ↦
  fanoPlaneInstance_not_mem_mnae3SATMinDegTwoLanguage (h ▸ Set.mem_univ _)

/-! ### Section 5: Preprocessing Reduction to `IsSimpleMinDegTwo` -/

/-- Boolean test detecting whether `Φ` contains a degenerate all-equal clause `(a, a, a)`. -/
def MNAE3SATInstance.hasAllEqualClause (Φ : MNAE3SATInstance) : Bool :=
  Φ.clauses.any fun c ↦ decide (c.1 = c.2.1 ∧ c.2.1 = c.2.2)

lemma MNAE3SATInstance.hasAllEqualClause_def (Φ : MNAE3SATInstance) :
    Φ.hasAllEqualClause = (Φ.clauses.any fun c ↦ decide (c.1 = c.2.1 ∧ c.2.1 = c.2.2)) := rfl

@[simp, grind =] lemma MNAE3SATInstance.hasAllEqualClause_eq_true_iff (Φ : MNAE3SATInstance) :
    Φ.hasAllEqualClause = true ↔ ∃ c ∈ Φ.clauses, c.1 = c.2.1 ∧ c.2.1 = c.2.2 := by
  simp [hasAllEqualClause]

/-- Per-clause gadget of size `4` for clause `j : Fin m` in `Fin (4 * n + 3 * m)`. Auxiliary
variables live at `n + 3 * j + {0, 1, 2}`. If `c.IsDistinct`, emits `c` plus three copies of
`(x_j, y_j, z_j)`; otherwise emits `(u, w, x_j), (u, w, y_j), (u, w, z_j), (x_j, y_j, z_j)` on
the distinct pair `(u, w)`, forcing `τ u ≠ τ w`. -/
def reduceClauseGadget (n m : ℕ) (j : Fin m) (c : MNAE3Clause n) :
    List (MNAE3Clause (4 * n + 3 * m)) :=
  let lift : Fin n → Fin (4 * n + 3 * m) := fun v ↦ ⟨v.val, by omega⟩
  let x : Fin (4 * n + 3 * m) := ⟨n + 3 * j.val, by omega⟩
  let y : Fin (4 * n + 3 * m) := ⟨n + 3 * j.val + 1, by omega⟩
  let z : Fin (4 * n + 3 * m) := ⟨n + 3 * j.val + 2, by omega⟩
  if c.IsDistinct then
    [(lift c.1, lift c.2.1, lift c.2.2), (x, y, z), (x, y, z), (x, y, z)]
  else
    let w := if c.1 = c.2.1 then lift c.2.2 else lift c.2.1
    [(lift c.1, w, x), (lift c.1, w, y), (lift c.1, w, z), (x, y, z)]

@[simp, grind =] lemma length_reduceClauseGadget (n m : ℕ) (j : Fin m) (c : MNAE3Clause n) :
    (reduceClauseGadget n m j c).length = 4 := by unfold reduceClauseGadget; split_ifs <;> rfl

/-- Per-variable degree-booster gadget of size `3` for original variable `i : Fin n` with
auxiliary variables at `n + 3 * m + 3 * i + {0, 1, 2}`. -/
def reduceDegreeBooster (n m : ℕ) (i : Fin n) : List (MNAE3Clause (4 * n + 3 * m)) :=
  let v : Fin (4 * n + 3 * m) := ⟨i.val, by omega⟩
  let p : Fin (4 * n + 3 * m) := ⟨n + 3 * m + 3 * i.val, by omega⟩
  let q : Fin (4 * n + 3 * m) := ⟨n + 3 * m + 3 * i.val + 1, by omega⟩
  let r : Fin (4 * n + 3 * m) := ⟨n + 3 * m + 3 * i.val + 2, by omega⟩
  [(v, p, q), (v, q, r), (p, q, r)]

@[simp, grind =] lemma length_reduceDegreeBooster (n m : ℕ) (i : Fin n) :
    (reduceDegreeBooster n m i).length = 3 := rfl

/-- General branch of `reduceToMinDegTwoMNAE3`: `4 * n + 3 * m` variables and `4 * m + 3 * n`
clauses (`4 * m` clause gadgets followed by `3 * n` degree boosters). -/
def reduceGeneralMNAE3 (Φ : MNAE3SATInstance) : MNAE3SATInstance where
  numVars := 4 * Φ.numVars + 3 * Φ.clauses.length
  clauses :=
    ((List.finRange Φ.clauses.length).flatMap fun j ↦
      reduceClauseGadget Φ.numVars Φ.clauses.length j (Φ.clauses[j.val]'j.isLt)) ++
    ((List.finRange Φ.numVars).flatMap (reduceDegreeBooster Φ.numVars Φ.clauses.length))

@[simp, grind =] lemma numVars_reduceGeneralMNAE3 (Φ : MNAE3SATInstance) :
    (reduceGeneralMNAE3 Φ).numVars = 4 * Φ.numVars + 3 * Φ.clauses.length := rfl

@[simp, grind =] lemma clauses_length_reduceGeneralMNAE3 (Φ : MNAE3SATInstance) :
    (reduceGeneralMNAE3 Φ).clauses.length = 4 * Φ.clauses.length + 3 * Φ.numVars := by
  dsimp only [reduceGeneralMNAE3]
  simp only [List.length_append, List.length_flatMap, length_reduceClauseGadget,
    length_reduceDegreeBooster, List.map_const', List.length_finRange, List.sum_replicate,
    smul_eq_mul]; ring

/-- Total, uniform preprocessing reduction transforming any `MNAE3SATInstance` into an
equisatisfiable `IsSimpleMinDegTwo` instance of linear size: returns `fanoPlaneInstance` if `Φ`
has an all-equal clause, `trivSatInstance` if `Φ.clauses` is empty, and `reduceGeneralMNAE3 Φ`
otherwise. -/
def reduceToMinDegTwoMNAE3 (Φ : MNAE3SATInstance) : MNAE3SATInstance :=
  if Φ.hasAllEqualClause then fanoPlaneInstance
  else if Φ.clauses.isEmpty then trivSatInstance
  else reduceGeneralMNAE3 Φ

lemma reduceToMinDegTwoMNAE3_def (Φ : MNAE3SATInstance) :
    reduceToMinDegTwoMNAE3 Φ = (if Φ.hasAllEqualClause then fanoPlaneInstance
      else if Φ.clauses.isEmpty then trivSatInstance else reduceGeneralMNAE3 Φ) := rfl

private lemma reduceToMinDegTwoMNAE3_of_allEq {Φ : MNAE3SATInstance}
    (h : Φ.hasAllEqualClause = true) : reduceToMinDegTwoMNAE3 Φ = fanoPlaneInstance := by
  simp [reduceToMinDegTwoMNAE3_def, h]

private lemma reduceToMinDegTwoMNAE3_of_empty {Φ : MNAE3SATInstance}
    (h1 : Φ.hasAllEqualClause = false) (h2 : Φ.clauses.isEmpty = true) :
    reduceToMinDegTwoMNAE3 Φ = trivSatInstance := by simp [reduceToMinDegTwoMNAE3_def, h1, h2]

private lemma reduceToMinDegTwoMNAE3_of_general_eq {Φ : MNAE3SATInstance}
    (h1 : Φ.hasAllEqualClause = false) (h2 : Φ.clauses.isEmpty = false) :
    reduceToMinDegTwoMNAE3 Φ = reduceGeneralMNAE3 Φ := by simp [reduceToMinDegTwoMNAE3_def, h1, h2]

private lemma length_filter_le_flatMap {α β : Type*} (l : List α) (f : α → List β)
    (p : β → Bool) {a : α} (ha : a ∈ l) :
    ((f a).filter p).length ≤ ((l.flatMap f).filter p).length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact (ih hmem).trans (Nat.le_add_left _ _)

private lemma two_le_length_filter_of_getElem {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {i j : ℕ} (hij : i < j) (hj : j < l.length),
      p (l[i]'(hij.trans hj)) = true → p (l[j]'hj) = true → 2 ≤ (l.filter p).length
  | [], _, _, _, hj, _, _ => by cases hj
  | x :: xs, 0, j + 1, _, hj, hi, hj' => by
    simp only [List.getElem_cons_zero] at hi; simp only [List.getElem_cons_succ] at hj'
    simp only [List.filter_cons, hi, ↓reduceIte, List.length_cons]
    have := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem _, hj'⟩); omega
  | x :: xs, i + 1, j + 1, hij, hj, hi, hj' => by
    have := two_le_length_filter_of_getElem (Nat.lt_of_succ_lt_succ hij)
      (Nat.lt_of_succ_lt_succ hj) hi hj'
    simp only [List.filter_cons]; split_ifs <;> simp <;> omega

private lemma isDistinct_pair_gadget {n m : ℕ} (j : Fin m) {u w : Fin n} (huw : u ≠ w)
    (d : MNAE3Clause (4 * n + 3 * m))
    (hd : d ∈ [(⟨u.val, by omega⟩, ⟨w.val, by omega⟩, ⟨n + 3 * j.val, by omega⟩),
      (⟨u.val, by omega⟩, ⟨w.val, by omega⟩, ⟨n + 3 * j.val + 1, by omega⟩),
      (⟨u.val, by omega⟩, ⟨w.val, by omega⟩, ⟨n + 3 * j.val + 2, by omega⟩),
      (⟨n + 3 * j.val, by omega⟩, ⟨n + 3 * j.val + 1, by omega⟩, ⟨n + 3 * j.val + 2, by omega⟩)]) :
    d.IsDistinct := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  have : u.val ≠ w.val := Fin.val_ne_of_ne huw
  have := u.isLt; have := w.isLt
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp only [MNAE3Clause.isDistinct_iff, ne_eq, Fin.ext_iff] <;> omega

private lemma isDistinct_reduceClauseGadget {n m : ℕ} (j : Fin m) {c : MNAE3Clause n}
    (hneq : ¬ (c.1 = c.2.1 ∧ c.2.1 = c.2.2)) :
    ∀ d ∈ reduceClauseGadget n m j c, d.IsDistinct := by
  unfold reduceClauseGadget; by_cases hdist : c.IsDistinct
  · simp only [hdist, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl | rfl | rfl | rfl)
    · simpa only [MNAE3Clause.isDistinct_iff, ne_eq, Fin.ext_iff] using hdist
    all_goals simp only [MNAE3Clause.isDistinct_iff, ne_eq, Fin.ext_iff]; omega
  · simp only [hdist, ↓reduceIte]; by_cases h12 : c.1 = c.2.1
    · simp only [h12, ↓reduceIte]
      exact isDistinct_pair_gadget j (fun h ↦ hneq ⟨h12, h12 ▸ h⟩)
    · simp only [h12, ↓reduceIte]
      exact isDistinct_pair_gadget j h12

private lemma isDistinct_reduceDegreeBooster {n m : ℕ} (i : Fin n) :
    ∀ d ∈ reduceDegreeBooster n m i, d.IsDistinct := fun d hd ↦ by
  simp only [reduceDegreeBooster, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    simp only [MNAE3Clause.isDistinct_iff, ne_eq, Fin.ext_iff] <;> omega

private lemma filter_reduceClauseGadget_ge_two {n m : ℕ} (j : Fin m) (c : MNAE3Clause n)
    {v : Fin (4 * n + 3 * m)}
    (hv : v.val = n + 3 * j.val ∨ v.val = n + 3 * j.val + 1 ∨ v.val = n + 3 * j.val + 2) :
    2 ≤ ((reduceClauseGadget n m j c).filter fun d ↦ decide (d.HasVar v)).length := by
  unfold reduceClauseGadget; by_cases hdist : c.IsDistinct
  · simp only [hdist, ↓reduceIte]
    refine two_le_length_filter_of_getElem (i := 1) (j := 2) (by decide) (by simp) ?_ ?_ <;>
      simp [Fin.ext_iff, hv]
  · simp only [hdist, ↓reduceIte]; rcases hv with h | h | h
    · exact two_le_length_filter_of_getElem (i := 0) (j := 3) (by decide) (by simp)
        (by simp [Fin.ext_iff, h]) (by simp [Fin.ext_iff, h])
    · exact two_le_length_filter_of_getElem (i := 1) (j := 3) (by decide) (by simp)
        (by simp [Fin.ext_iff, h]) (by simp [Fin.ext_iff, h])
    · exact two_le_length_filter_of_getElem (i := 2) (j := 3) (by decide) (by simp)
        (by simp [Fin.ext_iff, h]) (by simp [Fin.ext_iff, h])

private lemma filter_reduceDegreeBooster_ge_two {n m : ℕ} (i : Fin n)
    {v : Fin (4 * n + 3 * m)}
    (hv : v.val = i.val ∨ v.val = n + 3 * m + 3 * i.val ∨ v.val = n + 3 * m + 3 * i.val + 1 ∨
      v.val = n + 3 * m + 3 * i.val + 2) :
    2 ≤ ((reduceDegreeBooster n m i).filter fun d ↦ decide (d.HasVar v)).length := by
  unfold reduceDegreeBooster; rcases hv with h | h | h | h
  · refine two_le_length_filter_of_getElem (i := 0) (j := 1) (by decide) (by simp) ?_ ?_ <;>
      simp [Fin.ext_iff, h]
  · refine two_le_length_filter_of_getElem (i := 0) (j := 2) (by decide) (by simp) ?_ ?_ <;>
      simp [Fin.ext_iff, h]
  · refine two_le_length_filter_of_getElem (i := 0) (j := 1) (by decide) (by simp) ?_ ?_ <;>
      simp [Fin.ext_iff, h]
  · refine two_le_length_filter_of_getElem (i := 1) (j := 2) (by decide) (by simp) ?_ ?_ <;>
      simp [Fin.ext_iff, h]

private lemma eq_add_three_mul_div (base x : ℕ) (h : base ≤ x) :
    x = base + 3 * ((x - base) / 3) ∨ x = base + 3 * ((x - base) / 3) + 1 ∨
      x = base + 3 * ((x - base) / 3) + 2 := by
  rcases (show (x - base) % 3 = 0 ∨ (x - base) % 3 = 1 ∨ (x - base) % 3 = 2 by omega) with
    hr | hr | hr <;> [left; (right; left); (right; right)] <;> omega

/-- Every output of `reduceToMinDegTwoMNAE3` is a simple minimum-degree-2 instance. -/
theorem isSimpleMinDegTwo_reduceToMinDegTwoMNAE3 (Φ : MNAE3SATInstance) :
    (reduceToMinDegTwoMNAE3 Φ).IsSimpleMinDegTwo := by
  rw [reduceToMinDegTwoMNAE3_def]; split_ifs with heq hempty
  · exact isSimpleMinDegTwo_fanoPlaneInstance
  · exact isSimpleMinDegTwo_trivSatInstance
  · have hne : Φ.clauses ≠ [] := fun h ↦ by simp [h] at hempty
    obtain ⟨c₀, _⟩ := List.exists_mem_of_ne_nil Φ.clauses hne
    have hm_pos : 0 < Φ.clauses.length := List.length_pos_of_ne_nil hne
    have hn_pos : 0 < Φ.numVars := Nat.pos_of_ne_zero fun h0 ↦ by have := c₀.1.isLt; omega
    have hno_eq : ∀ c ∈ Φ.clauses, ¬ (c.1 = c.2.1 ∧ c.2.1 = c.2.2) := fun c hc hcc ↦
      heq ((Φ.hasAllEqualClause_eq_true_iff).mpr ⟨c, hc, hcc⟩)
    dsimp only [MNAE3SATInstance.IsSimpleMinDegTwo, reduceGeneralMNAE3]
    refine ⟨by omega, fun hnil ↦ ?_, fun d hd ↦ ?_, fun v ↦ ?_⟩
    · have hlen := congrArg List.length hnil
      have hcalc := clauses_length_reduceGeneralMNAE3 Φ
      dsimp only [reduceGeneralMNAE3] at hcalc; rw [hcalc] at hlen; simp at hlen; omega
    · simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hd
      rcases hd with ⟨j, hj⟩ | ⟨i, hi⟩
      · exact isDistinct_reduceClauseGadget j (hno_eq _ (List.getElem_mem j.isLt)) d hj
      · exact isDistinct_reduceDegreeBooster i d hi
    · dsimp only [MNAE3SATInstance.varDegree]; rw [List.filter_append, List.length_append]
      have hv_lt : v.val < 4 * Φ.numVars + 3 * Φ.clauses.length := v.isLt
      by_cases hv1 : v.val < Φ.numVars
      · have hsub := length_filter_le_flatMap (List.finRange Φ.numVars)
          (reduceDegreeBooster Φ.numVars Φ.clauses.length) (fun d ↦ decide (d.HasVar v))
          (List.mem_finRange ⟨v.val, hv1⟩)
        have h2 := filter_reduceDegreeBooster_ge_two (m := Φ.clauses.length)
          ⟨v.val, hv1⟩ (v := v) (Or.inl rfl); omega
      · by_cases hv2 : v.val < Φ.numVars + 3 * Φ.clauses.length
        · let j : Fin Φ.clauses.length := ⟨(v.val - Φ.numVars) / 3, by omega⟩
          have hsub := length_filter_le_flatMap (List.finRange Φ.clauses.length)
            (fun k ↦ reduceClauseGadget Φ.numVars Φ.clauses.length k (Φ.clauses[k.val]'k.isLt))
            (fun d ↦ decide (d.HasVar v)) (List.mem_finRange j)
          have h2 := filter_reduceClauseGadget_ge_two j (Φ.clauses[j.val]'j.isLt)
            (eq_add_three_mul_div Φ.numVars v.val (by omega)); omega
        · let off := Φ.numVars + 3 * Φ.clauses.length
          let i : Fin Φ.numVars := ⟨(v.val - off) / 3, by omega⟩
          have hsub := length_filter_le_flatMap (List.finRange Φ.numVars)
            (reduceDegreeBooster Φ.numVars Φ.clauses.length) (fun d ↦ decide (d.HasVar v))
            (List.mem_finRange i)
          have h2 := filter_reduceDegreeBooster_ge_two (m := Φ.clauses.length) i (v := v)
            (Or.inr (eq_add_three_mul_div off v.val (by omega))); omega

private def extendReduceAssign (n m : ℕ) (τ : Fin n → Bool) : Fin (4 * n + 3 * m) → Bool :=
  fun v ↦
    if hv1 : v.val < n then τ ⟨v.val, hv1⟩
    else if v.val < n + 3 * m then decide ((v.val - n) % 3 = 0)
    else
      let idx := (v.val - (n + 3 * m)) / 3
      if hidx : idx < n then
        if (v.val - (n + 3 * m)) % 3 = 2 then τ ⟨idx, hidx⟩ else !τ ⟨idx, hidx⟩
      else false

private lemma extendReduceAssign_clause (n m : ℕ) (τ : Fin n → Bool) (j : Fin m)
    {r : ℕ} (hr : r < 3) :
    extendReduceAssign n m τ ⟨n + 3 * j.val + r, by omega⟩ = decide (r = 0) := by
  have h1 : ¬ (n + 3 * j.val + r < n) := by omega
  have h2 : n + 3 * j.val + r < n + 3 * m := by omega
  have hmod : (n + 3 * j.val + r - n) % 3 = r := by omega
  simp only [extendReduceAssign, h1, h2, ↓reduceDIte, ↓reduceIte, hmod]

private lemma extendReduceAssign_booster (n m : ℕ) (τ : Fin n → Bool) (i : Fin n)
    {r : ℕ} (hr : r < 3) :
    extendReduceAssign n m τ ⟨n + 3 * m + 3 * i.val + r, by omega⟩ =
      if r = 2 then τ i else !τ i := by
  have h1 : ¬ (n + 3 * m + 3 * i.val + r < n) := by omega
  have h2 : ¬ (n + 3 * m + 3 * i.val + r < n + 3 * m) := by omega
  have hdiv : (n + 3 * m + 3 * i.val + r - (n + 3 * m)) / 3 = i.val := by omega
  have hmod : (n + 3 * m + 3 * i.val + r - (n + 3 * m)) % 3 = r := by omega
  have hidx : (n + 3 * m + 3 * i.val + r - (n + 3 * m)) / 3 < n := by omega
  simp only [extendReduceAssign, h1, h2, hidx, ↓reduceDIte, ↓reduceIte, hmod]
  split_ifs <;> [exact congrArg τ (Fin.ext hdiv); exact congrArg (!·) (congrArg τ (Fin.ext hdiv))]

private lemma isFeasible_reduceGeneralMNAE3_iff (Φ : MNAE3SATInstance) :
    (reduceGeneralMNAE3 Φ).IsFeasible ↔ Φ.IsFeasible := by
  rcases Φ with ⟨n, cs⟩
  dsimp only [MNAE3SATInstance.IsFeasible, reduceGeneralMNAE3]
  constructor
  · rintro ⟨τ', hτ'⟩
    refine ⟨fun i ↦ τ' ⟨i.val, by omega⟩, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hgad : ∀ d ∈ reduceClauseGadget n cs.length ⟨j, hj⟩ (cs[j]'hj), d.Satisfies τ' :=
      fun d hd ↦ hτ' d (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_finRange _, hd⟩))
    set c := cs[j]'hj
    by_cases hdist : c.IsDistinct
    · exact hgad _ (by
        unfold reduceClauseGadget; simp only [hdist, ↓reduceIte]; exact List.mem_cons_self ..)
    · let u : Fin (4 * n + 3 * cs.length) := ⟨c.1.val, by omega⟩
      let w : Fin (4 * n + 3 * cs.length) :=
        if c.1 = c.2.1 then ⟨c.2.2.val, by omega⟩ else ⟨c.2.1.val, by omega⟩
      let x : Fin (4 * n + 3 * cs.length) := ⟨n + 3 * j, by omega⟩
      let y : Fin (4 * n + 3 * cs.length) := ⟨n + 3 * j + 1, by omega⟩
      let z : Fin (4 * n + 3 * cs.length) := ⟨n + 3 * j + 2, by omega⟩
      have hgad' : ∀ d ∈ ([(u, w, x), (u, w, y), (u, w, z), (x, y, z)] :
          List (MNAE3Clause (4 * n + 3 * cs.length))), d.Satisfies τ' := fun d hd ↦
        hgad d (by unfold reduceClauseGadget; simp only [hdist, ↓reduceIte]; exact hd)
      have hx := hgad' (u, w, x) (by simp); have hy := hgad' (u, w, y) (by simp)
      have hz := hgad' (u, w, z) (by simp); have hxyz := hgad' (x, y, z) (by simp)
      have huw : τ' u ≠ τ' w := fun heq ↦
        hxyz ⟨(force_ne hx heq).trans (force_ne hy heq).symm,
          (force_ne hy heq).trans (force_ne hz heq).symm⟩
      intro ⟨h12, h23⟩; apply huw; dsimp only [u, w]
      split_ifs with hc12 <;> [exact h12.trans h23; exact h12]
  · rintro ⟨τ, hτ⟩
    let τ' := extendReduceAssign n cs.length τ
    have hO : ∀ i : Fin n, τ' ⟨i.val, by omega⟩ = τ i :=
        fun i ↦ by simp [τ', extendReduceAssign, i.isLt]
    have hX : ∀ j : Fin cs.length, τ' ⟨n + 3 * j.val, by omega⟩ = true := fun j ↦
      extendReduceAssign_clause n cs.length τ j (r := 0) (by decide)
    have hY : ∀ j : Fin cs.length, τ' ⟨n + 3 * j.val + 1, by omega⟩ = false := fun j ↦
      extendReduceAssign_clause n cs.length τ j (r := 1) (by decide)
    have hP : ∀ i : Fin n, τ' ⟨n + 3 * cs.length + 3 * i.val, by omega⟩ = !τ i := fun i ↦ by
      simpa using extendReduceAssign_booster n cs.length τ i (r := 0) (by decide)
    have hQ : ∀ i : Fin n, τ' ⟨n + 3 * cs.length + 3 * i.val + 1, by omega⟩ = !τ i := fun i ↦ by
      simpa using extendReduceAssign_booster n cs.length τ i (r := 1) (by decide)
    have hR : ∀ i : Fin n, τ' ⟨n + 3 * cs.length + 3 * i.val + 2, by omega⟩ = τ i := fun i ↦ by
      simpa using extendReduceAssign_booster n cs.length τ i (r := 2) (by decide)
    refine ⟨τ', fun d hd ↦ ?_⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hd
    rcases hd with ⟨j, hj⟩ | ⟨i, hi⟩
    · set c := cs[j.val]'j.isLt
      have hc_sat : c.Satisfies τ := hτ c (List.getElem_mem j.isLt)
      unfold reduceClauseGadget at hj; by_cases hdist : c.IsDistinct
      · simp only [hdist, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · simpa [MNAE3Clause.satisfies_iff, hO] using hc_sat
        all_goals simp [MNAE3Clause.satisfies_iff, hX j, hY j]
      · simp only [hdist, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hj
        have hne_val : τ c.1 ≠ τ (if c.1 = c.2.1 then c.2.2 else c.2.1) := by
          split_ifs with hc12
          · exact fun h ↦ hc_sat ⟨congrArg τ hc12, (congrArg τ hc12).symm.trans h⟩
          · intro h; apply hc_sat
            have hnd : c.1 = c.2.1 ∨ c.2.1 = c.2.2 ∨ c.1 = c.2.2 := by
              by_contra hn; push Not at hn; exact hdist hn
            rcases hnd with h1 | h2 | h3
            · exact (hc12 h1).elim
            · exact ⟨h, congrArg τ h2⟩
            · exact ⟨h, h.symm.trans (congrArg τ h3)⟩
        rcases hj with rfl | rfl | rfl | rfl
        · exact fun ⟨heq1, _⟩ ↦ hne_val (by split_ifs at heq1 ⊢ <;> simpa [hO] using heq1)
        · exact fun ⟨heq1, _⟩ ↦ hne_val (by split_ifs at heq1 ⊢ <;> simpa [hO] using heq1)
        · exact fun ⟨heq1, _⟩ ↦ hne_val (by split_ifs at heq1 ⊢ <;> simpa [hO] using heq1)
        · simp [MNAE3Clause.satisfies_iff, hX j, hY j]
    · simp only [reduceDegreeBooster, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;>
        [ simp only [MNAE3Clause.satisfies_iff, hO i, hP i, hQ i];
          simp only [MNAE3Clause.satisfies_iff, hO i, hQ i, hR i];
          simp only [MNAE3Clause.satisfies_iff, hP i, hQ i, hR i] ] <;>
        cases τ i <;> decide

/-- Equisatisfiability: `reduceToMinDegTwoMNAE3 Φ` is feasible iff `Φ` is feasible. -/
theorem isFeasible_reduceToMinDegTwoMNAE3_iff (Φ : MNAE3SATInstance) :
    (reduceToMinDegTwoMNAE3 Φ).IsFeasible ↔ Φ.IsFeasible := by
  rw [reduceToMinDegTwoMNAE3_def]; split_ifs with heq hempty
  · exact ⟨fun h ↦ (not_isFeasible_fanoPlaneInstance h).elim,
      fun h ↦ (MNAE3SATInstance.not_isFeasible_of_all_eq_clause
        ((Φ.hasAllEqualClause_eq_true_iff).mp heq) h).elim⟩
  · exact ⟨fun _ ↦ MNAE3SATInstance.isFeasible_of_clauses_nil (by simpa using hempty),
      fun _ ↦ isFeasible_trivSatInstance⟩
  · exact isFeasible_reduceGeneralMNAE3_iff Φ

/-- Many-one correctness of `reduceToMinDegTwoMNAE3` between `mnae3SATLanguage` and
`mnae3SATMinDegTwoLanguage`. -/
theorem mem_mnae3SATMinDegTwoLanguage_reduceToMinDegTwoMNAE3_iff (Φ : MNAE3SATInstance) :
    reduceToMinDegTwoMNAE3 Φ ∈ mnae3SATMinDegTwoLanguage ↔ Φ ∈ mnae3SATLanguage := by
  rw [mem_mnae3SATMinDegTwoLanguage_iff, mem_mnae3SATLanguage_iff,
    and_iff_right (isSimpleMinDegTwo_reduceToMinDegTwoMNAE3 Φ),
    isFeasible_reduceToMinDegTwoMNAE3_iff]

private lemma isEmpty_eq_false_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    l.isEmpty = false := by cases l with | nil => exact (h rfl).elim | cons _ _ => rfl

/-- Exact variable count in the general branch of `reduceToMinDegTwoMNAE3`. -/
theorem numVars_reduceToMinDegTwoMNAE3_of_general {Φ : MNAE3SATInstance}
    (hne_eq : Φ.hasAllEqualClause = false) (hne : Φ.clauses ≠ []) :
    (reduceToMinDegTwoMNAE3 Φ).numVars = 4 * Φ.numVars + 3 * Φ.clauses.length := by
  rw [reduceToMinDegTwoMNAE3_of_general_eq hne_eq (isEmpty_eq_false_of_ne_nil hne),
    numVars_reduceGeneralMNAE3]

/-- Exact clause count in the general branch of `reduceToMinDegTwoMNAE3`. -/
theorem clauses_length_reduceToMinDegTwoMNAE3_of_general {Φ : MNAE3SATInstance}
    (hne_eq : Φ.hasAllEqualClause = false) (hne : Φ.clauses ≠ []) :
    (reduceToMinDegTwoMNAE3 Φ).clauses.length = 4 * Φ.clauses.length + 3 * Φ.numVars := by
  rw [reduceToMinDegTwoMNAE3_of_general_eq hne_eq (isEmpty_eq_false_of_ne_nil hne),
    clauses_length_reduceGeneralMNAE3]

private lemma pos_of_hasAllEqualClause {Φ : MNAE3SATInstance} (h : Φ.hasAllEqualClause = true) :
    1 ≤ Φ.numVars ∧ 1 ≤ Φ.clauses.length := by
  obtain ⟨c, hc, _⟩ := (Φ.hasAllEqualClause_eq_true_iff).mp h
  exact ⟨Nat.pos_of_ne_zero fun h0 ↦ by have := c.1.isLt; omega, List.length_pos_of_mem hc⟩

/-- Uniform linear bound on `(reduceToMinDegTwoMNAE3 Φ).numVars`. -/
theorem numVars_reduceToMinDegTwoMNAE3_le (Φ : MNAE3SATInstance) :
    (reduceToMinDegTwoMNAE3 Φ).numVars ≤ 4 * Φ.numVars + 3 * Φ.clauses.length + 4 := by
  cases h1 : Φ.hasAllEqualClause with
  | true =>
    rw [reduceToMinDegTwoMNAE3_of_allEq h1]; have ⟨_, _⟩ := pos_of_hasAllEqualClause h1
    change 7 ≤ _; omega
  | false => cases h2 : Φ.clauses.isEmpty with
    | true => rw [reduceToMinDegTwoMNAE3_of_empty h1 h2]; change 4 ≤ _; omega
    | false => rw [reduceToMinDegTwoMNAE3_of_general_eq h1 h2, numVars_reduceGeneralMNAE3]; omega

/-- Uniform linear bound on `(reduceToMinDegTwoMNAE3 Φ).clauses.length`. -/
theorem clauses_length_reduceToMinDegTwoMNAE3_le (Φ : MNAE3SATInstance) :
    (reduceToMinDegTwoMNAE3 Φ).clauses.length ≤ 3 * Φ.numVars + 4 * Φ.clauses.length + 4 := by
  cases h1 : Φ.hasAllEqualClause with
  | true =>
    rw [reduceToMinDegTwoMNAE3_of_allEq h1]; have ⟨_, _⟩ := pos_of_hasAllEqualClause h1
    change 7 ≤ _; omega
  | false => cases h2 : Φ.clauses.isEmpty with
    | true => rw [reduceToMinDegTwoMNAE3_of_empty h1 h2]; change 4 ≤ _; omega
    | false =>
      rw [reduceToMinDegTwoMNAE3_of_general_eq h1 h2, clauses_length_reduceGeneralMNAE3]; omega

/-! ### Section 6: Canonical Section/Retraction with `SimpleGraph.FinGraph` -/

/-- Canonical section embedding `SimpleGraph.FinGraph` into `MNAE3SATInstance`: stores `I.1 + 2`
variables and encodes each bit `b` of `SimpleGraph.encodeFinGraph I` as `(0, 0, 1)` if `b = true`
and `(0, 0, 0)` if `b = false`. -/
noncomputable def embedFinGraphToMNAE3 (I : SimpleGraph.FinGraph) : MNAE3SATInstance where
  numVars := I.1 + 2
  clauses := (SimpleGraph.encodeFinGraph I).map fun b ↦
    (⟨0, by omega⟩, ⟨0, by omega⟩, if b then ⟨1, by omega⟩ else ⟨0, by omega⟩)

lemma embedFinGraphToMNAE3_def (I : SimpleGraph.FinGraph) :
    embedFinGraphToMNAE3 I =
      { numVars := I.1 + 2
        clauses := (SimpleGraph.encodeFinGraph I).map fun b ↦
          (⟨0, by omega⟩, ⟨0, by omega⟩, if b then ⟨1, by omega⟩ else ⟨0, by omega⟩) } := rfl

@[simp, grind =] lemma numVars_embedFinGraphToMNAE3 (I : SimpleGraph.FinGraph) :
    (embedFinGraphToMNAE3 I).numVars = I.1 + 2 := rfl

@[simp, grind =] lemma clauses_length_embedFinGraphToMNAE3 (I : SimpleGraph.FinGraph) :
    (embedFinGraphToMNAE3 I).clauses.length = I.1 * I.1 := by
  simp [embedFinGraphToMNAE3, SimpleGraph.length_encodeFinGraph]

/-- Exact bit-level formula for `encodeMNAE3 (embedFinGraphToMNAE3 I)`. -/
theorem encodeMNAE3_embedFinGraphToMNAE3 (I : SimpleGraph.FinGraph) :
    encodeMNAE3 (embedFinGraphToMNAE3 I) = encodeUnaryNat (I.1 + 2) ++
      (SimpleGraph.encodeFinGraph I).flatMap fun b ↦
        if b then [false, false, true, false] else [false, false, false] := by
  rw [encodeMNAE3_def, embedFinGraphToMNAE3_def]; dsimp only; congr 1; rw [List.flatMap_map]
  exact List.flatMap_congr fun b _ ↦ by cases b <;> rfl

/-- Canonical retraction mapping `MNAE3SATInstance` back to `SimpleGraph.FinGraph`. When
`2 ≤ Φ.numVars` and `Φ.clauses.length = (Φ.numVars - 2) * (Φ.numVars - 2)`, extracts the bit
vector `Φ.clauses.map (fun c ↦ decide (c.2.2.1 = 1))` and builds the symmetrized loopless graph
on `Fin (Φ.numVars - 2)`; otherwise returns `⟨0, ⊥⟩`. -/
def retractMNAE3ToFinGraph (Φ : MNAE3SATInstance) : SimpleGraph.FinGraph :=
  if 2 ≤ Φ.numVars ∧ Φ.clauses.length = (Φ.numVars - 2) * (Φ.numVars - 2) then
    let n := Φ.numVars - 2
    let bits := Φ.clauses.map fun c ↦ decide (c.2.2.val = 1)
    ⟨n,
      { Adj := fun i j ↦
          i ≠ j ∧ bits.getD (i.val * n + j.val) false = true ∧
              bits.getD (j.val * n + i.val) false = true
        symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩
  else ⟨0, ⊥⟩

lemma retractMNAE3ToFinGraph_def (Φ : MNAE3SATInstance) :
    retractMNAE3ToFinGraph Φ =
      (if 2 ≤ Φ.numVars ∧ Φ.clauses.length = (Φ.numVars - 2) * (Φ.numVars - 2) then
        let n := Φ.numVars - 2
        let bits := Φ.clauses.map fun c ↦ decide (c.2.2.val = 1)
        ⟨n,
          { Adj := fun i j ↦ i ≠ j ∧ bits.getD (i.val * n + j.val) false = true ∧
              bits.getD (j.val * n + i.val) false = true
            symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
            loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩
      else ⟨0, ⊥⟩) := rfl

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.val * I.1 + j.val) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma retract_eq_finGraph (I : SimpleGraph.FinGraph) (m : ℕ) (hm : m = I.1)
    (bits : List Bool) (hb : bits = SimpleGraph.encodeFinGraph I) :
    (⟨m,
      { Adj := fun i j ↦
          i ≠ j ∧ bits.getD (i.val * m + j.val) false = true ∧
              bits.getD (j.val * m + i.val) false = true
        symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩ : SimpleGraph.FinGraph) = I := by
  rcases I with ⟨n, G⟩; subst hm; subst hb; congr 1; ext i j
  change i ≠ j ∧ _ = true ∧ _ = true ↔ G.Adj i j
  rw [encodeFinGraph_getD_entry ⟨m, G⟩ i j, encodeFinGraph_getD_entry ⟨m, G⟩ j i]
  let _ := Classical.decRel G.Adj
  exact ⟨fun ⟨_, hij, _⟩ ↦ of_decide_eq_true hij,
    fun hij ↦ ⟨G.ne_of_adj hij, decide_eq_true hij, decide_eq_true (G.symm.symm _ _ hij)⟩⟩

/-- Left-inverse property: `retractMNAE3ToFinGraph` recovers `I` from `embedFinGraphToMNAE3 I`. -/
@[simp, grind =] theorem retractMNAE3ToFinGraph_embedFinGraphToMNAE3 (I : SimpleGraph.FinGraph) :
    retractMNAE3ToFinGraph (embedFinGraphToMNAE3 I) = I := by
  rw [retractMNAE3ToFinGraph_def]
  split_ifs with hcond
  · refine retract_eq_finGraph I _ (by simp) _ ?_
    rw [embedFinGraphToMNAE3_def]; dsimp only; rw [List.map_map]
    conv_rhs => rw [← List.map_id (SimpleGraph.encodeFinGraph I)]
    exact List.map_congr_left fun b _ ↦ by cases b <;> rfl
  · exfalso; apply hcond; refine ⟨by simp, ?_⟩
    rw [clauses_length_embedFinGraphToMNAE3 I, numVars_embedFinGraphToMNAE3]; simp

/-- `embedFinGraphToMNAE3` is injective. -/
theorem embedFinGraphToMNAE3_injective : Function.Injective embedFinGraphToMNAE3 :=
  Function.LeftInverse.injective retractMNAE3ToFinGraph_embedFinGraphToMNAE3

/-- Exact computable bit-level formula for
`SimpleGraph.encodeFinGraph (retractMNAE3ToFinGraph Φ)`. -/
theorem encodeFinGraph_retractMNAE3ToFinGraph (Φ : MNAE3SATInstance) :
    SimpleGraph.encodeFinGraph (retractMNAE3ToFinGraph Φ) =
      if 2 ≤ Φ.numVars ∧ Φ.clauses.length = (Φ.numVars - 2) * (Φ.numVars - 2) then
        let n := Φ.numVars - 2
        let bits := Φ.clauses.map fun c ↦ decide (c.2.2.val = 1)
        (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦
          decide (i ≠ j) && bits.getD (i.val * n + j.val) false && bits.getD (j.val * n +
              i.val) false
      else [] := by
  rw [retractMNAE3ToFinGraph_def]; split_ifs with h
  · rw [SimpleGraph.encodeFinGraph_def]; dsimp only
    refine List.flatMap_congr fun i _ ↦ List.map_congr_left fun j _ ↦ ?_
    classical
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  · rw [SimpleGraph.encodeFinGraph_def]; rfl

end Computability
