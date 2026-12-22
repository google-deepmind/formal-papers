module

public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Canonical 3-SAT, Prefix-Free Unary Encoding, and Boolean Relation 3-CNF Gadget Compiler

Canonical `Fin`-indexed 3-SAT (`Computability.ThreeSATInstance`, `Computability.threeSATLanguage`)
with prefix-free unary bit-string encoding (`Computability.encodeThreeSAT`), polynomial-time token
extraction and $\mathrm{NP}$-membership (`Computability.threeSATLanguage_inNP`), section/retraction
maps with `List Bool`, and a generic fixed-arity Boolean relation 3-CNF Tseitin gadget compiler
(`Computability.compileBoolRel`, `Computability.instGadgetList`, `Computability.encodeGadget`).

## Main declarations

- **Carrier & witnesses**: `ThreeSATLiteral`, `ThreeSATClause`, `ThreeSATClause.Satisfies`,
  `ThreeSATInstance`, `ThreeSATInstance.IsSatisfiable`, `threeSATLanguage`, `satWitnessThreeSAT`,
  `unsatWitnessThreeSAT`, `exists_mem_and_not_mem_threeSATLanguage`.
- **Unary encoding, token extractors, & $\mathrm{NP}$ membership**: `encodeThreeSAT`,
  `encodeThreeSAT_injective`, `le_length_encodeThreeSAT`,
  `one_add_six_mul_clauses_le_length_encodeThreeSAT`, `threeSAT_encode_id`,
  `computableInPolyTime_numVars_threeSAT`, `computableInPolyTime_numClauses_threeSAT`,
  `clauseLit1Var`, `clauseLit1Pol`, `clauseLit2Var`, `clauseLit2Pol`, `clauseLit3Var`,
  `clauseLit3Pol`, their `ComputableInPolyTime` theorems, and `threeSATLanguage_inNP`.
- **Section/retraction with `List Bool`**: `embedBoolListToThreeSAT`, `retractThreeSATToBoolList`,
  `retractThreeSATToBoolList_embedBoolListToThreeSAT`,
  `computableInPolyTime_embedBoolListToThreeSAT`, `computableInPolyTime_retractThreeSATToBoolList`.
- **Boolean relation 3-CNF gadget compiler**: `GadgetLit`, `GadgetClause`, `evalGadgetLit`,
  `evalGadgetClause`, `litAuxLt`, `clauseAuxLt`, `compileBoolRel`, `compileBoolRel_spec`,
  `GSpec`, `instGadgetList`, `encodeGadget`, `encode_instGadgetList`,
  `instGadgetList_isSatisfiable_iff`, `computableInPolyTime_encodeGadget`.

## References

* Thomas Garrison, Marijn J. H. Heule, Bernardo Subercaseaux, *PackIt! Gamified Rectangle
  Packing*, arXiv:2403.12195 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Canonical 3-SAT Carrier, Semantics, and Witnesses -/

/-- A literal `(v, pol)` over `n` Boolean variables indexed by `Fin n`. -/
abbrev ThreeSATLiteral (n : ℕ) : Type := Fin n × Bool

/-- A disjunctive 3-SAT clause consisting of three literals over `Fin n`. -/
abbrev ThreeSATClause (n : ℕ) : Type := ThreeSATLiteral n × ThreeSATLiteral n × ThreeSATLiteral n

namespace ThreeSATClause
/-- Satisfaction of a 3-SAT clause `c` under truth assignment `τ : Fin n → Bool`. -/
def Satisfies {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) : Prop :=
  τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2

lemma satisfies_def {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) :
    c.Satisfies τ = (τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2) := rfl

@[simp, grind =] lemma satisfies_iff {n : ℕ} {c : ThreeSATClause n} {τ : Fin n → Bool} :
    c.Satisfies τ ↔ τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 := Iff.rfl

/-- Decidability of `ThreeSATClause.Satisfies`. -/
instance instDecidableSatisfies {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) :
    Decidable (c.Satisfies τ) :=
  inferInstanceAs (Decidable (τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2))
end ThreeSATClause

/-- A canonical instance of 3-SAT: a variable count `numVars` and a list of 3-literal clauses. -/
structure ThreeSATInstance where
  /-- The number of Boolean variables in the instance. -/
  numVars : ℕ
  /-- The list of 3-literal clauses over `Fin numVars`. -/
  clauses : List (ThreeSATClause numVars)
  deriving DecidableEq

/-- Extensionality for `ThreeSATInstance`. -/
@[ext] theorem ThreeSATInstance.ext {Φ₁ Φ₂ : ThreeSATInstance}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl

namespace ThreeSATInstance
/-- Satisfiability of a `ThreeSATInstance`. -/
def IsSatisfiable (Φ : ThreeSATInstance) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ

lemma isSatisfiable_def (Φ : ThreeSATInstance) :
    Φ.IsSatisfiable = (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ) := rfl

@[simp, grind =] lemma isSatisfiable_iff {Φ : ThreeSATInstance} :
    Φ.IsSatisfiable ↔ ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ := Iff.rfl

/-- Decidability of `ThreeSATInstance.IsSatisfiable`. -/
instance instDecidableIsSatisfiable (Φ : ThreeSATInstance) : Decidable Φ.IsSatisfiable :=
  inferInstanceAs (Decidable (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ))
end ThreeSATInstance

/-- The canonical 3-SAT decision language over `ThreeSATInstance`. -/
def threeSATLanguage : Set ThreeSATInstance := {Φ | Φ.IsSatisfiable}

lemma threeSATLanguage_def : threeSATLanguage = {Φ : ThreeSATInstance | Φ.IsSatisfiable} := rfl

@[simp, grind =] lemma mem_threeSATLanguage_iff {Φ : ThreeSATInstance} :
    Φ ∈ threeSATLanguage ↔ Φ.IsSatisfiable := Iff.rfl

/-- Concrete satisfiable 3-SAT witness: a single positive unit clause `(x₀ ∨ x₀ ∨ x₀)`. -/
def satWitnessThreeSAT : ThreeSATInstance :=
  ⟨1, [((⟨0, by omega⟩, true), (⟨0, by omega⟩, true), (⟨0, by omega⟩, true))]⟩

/-- Concrete unsatisfiable 3-SAT witness: `(x₀ ∨ x₀ ∨ x₀) ∧ (¬x₀ ∨ ¬x₀ ∨ ¬x₀)`. -/
def unsatWitnessThreeSAT : ThreeSATInstance :=
  ⟨1, [((⟨0, by omega⟩, true), (⟨0, by omega⟩, true), (⟨0, by omega⟩, true)),
       ((⟨0, by omega⟩, false), (⟨0, by omega⟩, false), (⟨0, by omega⟩, false))]⟩

/-- `satWitnessThreeSAT` belongs to `threeSATLanguage`. -/
theorem satWitnessThreeSAT_mem : satWitnessThreeSAT ∈ threeSATLanguage :=
  ⟨fun _ ↦ true, fun c hc ↦ by rcases List.mem_singleton.mp hc with rfl; exact Or.inl rfl⟩

/-- `unsatWitnessThreeSAT` does not belong to `threeSATLanguage`. -/
theorem unsatWitnessThreeSAT_not_mem : unsatWitnessThreeSAT ∉ threeSATLanguage := by
  rintro ⟨τ, hτ⟩
  have h1 := (ThreeSATClause.satisfies_iff.mp (hτ _ (List.mem_cons_self ..))).elim id
    (fun h ↦ h.elim id id)
  have h2 := (ThreeSATClause.satisfies_iff.mp
    (hτ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).elim id (fun h ↦ h.elim id id)
  exact Bool.noConfusion (h1.symm.trans h2)

/-- Non-vacuity: `threeSATLanguage` is nontrivial (contains both yes- and no-instances). -/
theorem exists_mem_and_not_mem_threeSATLanguage :
    ∃ Φ₁ Φ₂ : ThreeSATInstance, Φ₁ ∈ threeSATLanguage ∧ Φ₂ ∉ threeSATLanguage :=
  ⟨satWitnessThreeSAT, unsatWitnessThreeSAT, satWitnessThreeSAT_mem, unsatWitnessThreeSAT_not_mem⟩

/-! ### Section 2: Prefix-Free Unary Encoding, Token Extraction, and $\mathrm{NP}$ Membership -/

/-- Canonical prefix-free bit-string encoding of `Φ : ThreeSATInstance`: `numVars` in unary
(`1^k 0`) followed by six unary tokens per clause (variable index and `0`/`1` polarity bit). -/
def encodeThreeSAT (Φ : ThreeSATInstance) : List Bool :=
  encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
    encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
    encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
    encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)

lemma encodeThreeSAT_def (Φ : ThreeSATInstance) :
    encodeThreeSAT Φ = encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
      encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
      encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0) := rfl

/-- The number of variables of `Φ` is bounded by the bit-length of `encodeThreeSAT Φ`. -/
theorem le_length_encodeThreeSAT (Φ : ThreeSATInstance) :
    Φ.numVars ≤ (encodeThreeSAT Φ).length := by simp [encodeThreeSAT]; omega

private def clauseRow {n : ℕ} (c : ThreeSATClause n) : List ℕ :=
  [c.1.1.val, cond c.1.2 1 0, c.2.1.1.val, cond c.2.1.2 1 0, c.2.2.1.val, cond c.2.2.2 1 0]

private def threeSATTokens (Φ : ThreeSATInstance) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap clauseRow

private lemma encodeThreeSAT_eq_flatMap_tokens (Φ : ThreeSATInstance) :
    encodeThreeSAT Φ = (threeSATTokens Φ).flatMap encodeUnaryNat := by
  rw [encodeThreeSAT_def, threeSATTokens, List.flatMap_cons, List.flatMap_assoc]
  congr 1; exact List.flatMap_congr fun _ _ ↦ by simp [clauseRow, List.append_assoc]

private lemma filterMap_false_flatMap_encodeUnaryNat (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length := by
  induction ts with
  | nil => simp [unaryUnit_zero]
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append, hrep,
      ih, List.length_cons, unaryUnit_succ]; rfl

private lemma filterMap_false_encodeThreeSAT (Φ : ThreeSATInstance) :
    (encodeThreeSAT Φ).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit (1 + 6 * Φ.clauses.length) := by
  rw [encodeThreeSAT_eq_flatMap_tokens, filterMap_false_flatMap_encodeUnaryNat]
  congr 1; simp [threeSATTokens, clauseRow, List.length_flatMap, List.map_const',
    List.sum_replicate, Nat.add_comm, Nat.mul_comm]

/-- The bit-length of `encodeThreeSAT Φ` is at least `1 + 6 * Φ.clauses.length`. -/
theorem one_add_six_mul_clauses_le_length_encodeThreeSAT (Φ : ThreeSATInstance) :
    1 + 6 * Φ.clauses.length ≤ (encodeThreeSAT Φ).length := by
  have h := congrArg List.length (filterMap_false_encodeThreeSAT Φ)
  rw [length_unaryUnit] at h
  exact h ▸ List.length_filterMap_le _ _

private lemma flatMap_six_getD {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 6)
    (L : List α) (j r : ℕ) (hr : r < 6) :
    (L.flatMap f).getD (6 * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j' =>
      rw [List.getElem?_append_right (by rw [hf]; omega),
        show 6 * (j' + 1) + r - (f a).length = 6 * j' + r by rw [hf]; omega,
        ← List.getD_eq_getElem?_getD, ih j']; rfl

private lemma nthUnaryToken_encodeThreeSAT (Φ : ThreeSATInstance) (r : ℕ) :
    nthUnaryToken (encodeThreeSAT Φ) r = (threeSATTokens Φ).getD r 0 := by
  rw [encodeThreeSAT_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]

private lemma decide_cond_one_zero (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

private lemma clauseToken_eq_map_getD (Φ : ThreeSATInstance) (j r : ℕ) (hr : r < 6) :
    nthUnaryToken (encodeThreeSAT Φ) (6 * j + (r + 1)) =
      (Φ.clauses[j]?.map fun c ↦ (clauseRow c).getD r 0).getD 0 := by
  rw [show 6 * j + (r + 1) = (6 * j + r) + 1 by omega, nthUnaryToken_encodeThreeSAT,
    threeSATTokens, List.getD_cons_succ, flatMap_six_getD _ (fun _ ↦ rfl) Φ.clauses j r hr]

/-- `encodeThreeSAT` is injective on `ThreeSATInstance`. -/
theorem encodeThreeSAT_injective : Function.Injective encodeThreeSAT := by
  intro ⟨n₁, cs₁⟩ ⟨n₂, cs₂⟩ heq
  have hn : n₁ = n₂ := by
    simpa [nthUnaryToken_encodeThreeSAT, threeSATTokens] using
      congrArg (fun s ↦ nthUnaryToken s 0) heq
  subst hn; congr 1
  have hlen : cs₁.length = cs₂.length := by
    have h := congrArg (fun s ↦ (s.filterMap fun b ↦ if b then none else some ()).length) heq
    rw [filterMap_false_encodeThreeSAT, filterMap_false_encodeThreeSAT,
      length_unaryUnit, length_unaryUnit] at h; dsimp only at h; omega
  refine List.ext_getElem hlen fun j hj1 hj2 ↦ ?_
  have hrow (r : ℕ) (hr : r < 6) :
      (clauseRow (cs₁[j]'hj1)).getD r 0 = (clauseRow (cs₂[j]'hj2)).getD r 0 := by
    simpa [clauseToken_eq_map_getD _ j r hr, List.getElem?_eq_getElem hj1,
      List.getElem?_eq_getElem hj2] using congrArg (fun s ↦ nthUnaryToken s (6 * j + (r + 1))) heq
  have hp (b₁ b₂ : Bool) (h : (cond b₁ 1 0 : ℕ) = cond b₂ 1 0) : b₁ = b₂ := by
    simpa [decide_cond_one_zero] using congrArg (fun x ↦ decide (x = 1)) h
  exact Prod.ext (Prod.ext (Fin.ext (hrow 0 (by omega))) (hp _ _ (hrow 1 (by omega))))
    (Prod.ext (Prod.ext (Fin.ext (hrow 2 (by omega))) (hp _ _ (hrow 3 (by omega))))
      (Prod.ext (Fin.ext (hrow 4 (by omega))) (hp _ _ (hrow 5 (by omega)))))

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Viewing `encodeThreeSAT Φ` directly as a bit-string is computable in polynomial time. -/
theorem threeSAT_encode_id :
    ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool) encodeThreeSAT :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `Φ.numVars` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numVars_threeSAT :
    ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.numVars) :=
  ((threeSAT_encode_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq
    fun Φ ↦ nthUnaryToken_encodeThreeSAT Φ 0

/-- Extracting `Φ.clauses.length` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numClauses_threeSAT :
    ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.clauses.length) := by
  have htok : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ 1 + 6 * Φ.clauses.length) :=
    (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
      fun Φ ↦ (filterMap_false_encodeThreeSAT Φ).symm
  exact (pdiv (psub htok (pconst 1)) (pconst 6)).of_eq fun _ ↦ by omega

private lemma computableInPolyTime_clauseToken_threeSAT (off : ℕ) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken (encodeThreeSAT p.1) (6 * p.2 + off)) :=
  ((pfst.comp threeSAT_encode_id).prodMk
    (padd (pmul (pconst 6) psnd) (pconst off))).comp computableInPolyTime_nthUnaryToken

/-- Variable index of the first literal of clause `j` in `Φ` (`0` if `j` is out of bounds). -/
def clauseLit1Var (Φ : ThreeSATInstance) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.1.1.val).getD 0

/-- Polarity bit of the first literal of clause `j` in `Φ` (`false` if `j` is out of bounds). -/
def clauseLit1Pol (Φ : ThreeSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false

/-- Variable index of the second literal of clause `j` in `Φ` (`0` if `j` is out of bounds). -/
def clauseLit2Var (Φ : ThreeSATInstance) (j : ℕ) : ℕ :=
    (Φ.clauses[j]?.map fun c ↦ c.2.1.1.val).getD 0

/-- Polarity bit of the second literal of clause `j` in `Φ` (`false` if `j` is out of bounds). -/
def clauseLit2Pol (Φ : ThreeSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false

/-- Variable index of the third literal of clause `j` in `Φ` (`0` if `j` is out of bounds). -/
def clauseLit3Var (Φ : ThreeSATInstance) (j : ℕ) : ℕ :=
    (Φ.clauses[j]?.map fun c ↦ c.2.2.1.val).getD 0

/-- Polarity bit of the third literal of clause `j` in `Φ` (`false` if `j` is out of bounds). -/
def clauseLit3Pol (Φ : ThreeSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false

lemma clauseLit1Var_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit1Var Φ j = (Φ.clauses[j]?.map fun c ↦ c.1.1.val).getD 0 := rfl

lemma clauseLit1Pol_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit1Pol Φ j = (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false := rfl

lemma clauseLit2Var_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit2Var Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.1.1.val).getD 0 := rfl

lemma clauseLit2Pol_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit2Pol Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false := rfl

lemma clauseLit3Var_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit3Var Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.2.1.val).getD 0 := rfl

lemma clauseLit3Pol_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit3Pol Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false := rfl

@[simp, grind =] lemma clauseLit1Var_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit1Var Φ j = (Φ.clauses[j]'hj).1.1.val := by
  simp [clauseLit1Var, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma clauseLit1Pol_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit1Pol Φ j = (Φ.clauses[j]'hj).1.2 := by
  simp [clauseLit1Pol, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma clauseLit2Var_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit2Var Φ j = (Φ.clauses[j]'hj).2.1.1.val := by
  simp [clauseLit2Var, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma clauseLit2Pol_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit2Pol Φ j = (Φ.clauses[j]'hj).2.1.2 := by
  simp [clauseLit2Pol, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma clauseLit3Var_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit3Var Φ j = (Φ.clauses[j]'hj).2.2.1.val := by
  simp [clauseLit3Var, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma clauseLit3Pol_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit3Pol Φ j = (Φ.clauses[j]'hj).2.2.2 := by
  simp [clauseLit3Pol, List.getElem?_eq_getElem hj]

private lemma poly_clauseVar (r : ℕ) (hr : r < 6) (f : ThreeSATInstance → ℕ → ℕ)
    (hf : ∀ Φ j, f Φ j = (Φ.clauses[j]?.map fun c ↦ (clauseRow c).getD r 0).getD 0) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ f p.1 p.2) :=
  (computableInPolyTime_clauseToken_threeSAT (r + 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [hf, clauseToken_eq_map_getD Φ j r hr]

private lemma poly_clausePol (r : ℕ) (hr : r < 6) (f : ThreeSATInstance → ℕ → Bool)
    (hf : ∀ Φ j, f Φ j = decide ((Φ.clauses[j]?.map fun c ↦ (clauseRow c).getD r 0).getD 0 = 1)) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ f p.1 p.2) :=
  (peq (computableInPolyTime_clauseToken_threeSAT (r + 1)) (pconst 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    dsimp only; rw [hf, clauseToken_eq_map_getD Φ j r hr]

/-- Extracting `clauseLit1Var` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit1Var :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ clauseLit1Var p.1 p.2) := poly_clauseVar 0 (by omega) clauseLit1Var fun _ _ ↦ rfl

/-- Extracting `clauseLit1Pol` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit1Pol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ clauseLit1Pol p.1 p.2) := poly_clausePol 1 (by omega) clauseLit1Pol fun Φ j ↦ by
  rw [clauseLit1Pol_def]; cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

/-- Extracting `clauseLit2Var` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit2Var :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ clauseLit2Var p.1 p.2) := poly_clauseVar 2 (by omega) clauseLit2Var fun _ _ ↦ rfl

/-- Extracting `clauseLit2Pol` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit2Pol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ clauseLit2Pol p.1 p.2) := poly_clausePol 3 (by omega) clauseLit2Pol fun Φ j ↦ by
  rw [clauseLit2Pol_def]; cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

/-- Extracting `clauseLit3Var` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit3Var :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ clauseLit3Var p.1 p.2) := poly_clauseVar 4 (by omega) clauseLit3Var fun _ _ ↦ rfl

/-- Extracting `clauseLit3Pol` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit3Pol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ clauseLit3Pol p.1 p.2) := poly_clausePol 5 (by omega) clauseLit3Pol fun Φ j ↦ by
  rw [clauseLit3Pol_def]; cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

/-- `threeSATLanguage` belongs to `InNP encodeThreeSAT`. -/
theorem threeSATLanguage_inNP : InNP encodeThreeSAT threeSATLanguage := by
  let enc := encodeProdList encodeThreeSAT (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit
  have hΦj : ComputableInPolyTime encJ (encodeProdList encodeThreeSAT unaryUnit)
      (fun q : (ThreeSATInstance × List Bool) × ℕ ↦ (q.1.1, q.2)) := (pfst.comp pfst).prodMk psnd
  have hw : ComputableInPolyTime encJ (id : List Bool → List Bool)
      (fun q : (ThreeSATInstance × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hlit1 := (pgetD hw (hΦj.comp computableInPolyTime_clauseLit1Var)).beq_bool
    (hΦj.comp computableInPolyTime_clauseLit1Pol)
  have hlit2 := (pgetD hw (hΦj.comp computableInPolyTime_clauseLit2Var)).beq_bool
    (hΦj.comp computableInPolyTime_clauseLit2Pol)
  have hlit3 := (pgetD hw (hΦj.comp computableInPolyTime_clauseLit3Var)).beq_bool
    (hΦj.comp computableInPolyTime_clauseLit3Pol)
  refine inNP_iff.mpr ⟨Polynomial.X, _, (pfst.comp computableInPolyTime_numClauses_threeSAT
    ).forall_lt ((hlit1.or hlit2).or hlit3), fun Φ ↦ ?_⟩
  simp only [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff, Polynomial.eval_X,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Function.comp_apply]
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨(List.finRange Φ.numVars).map τ, by simpa using le_length_encodeThreeSAT Φ,
    fun j hj ↦ ?_⟩, fun ⟨w, _, hw⟩ ↦ ⟨fun v ↦ w.getD v.val false, fun c hc ↦ ?_⟩⟩
  · have hget (v : Fin Φ.numVars) : ((List.finRange Φ.numVars).map τ).getD v.val false = τ v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]; simp
    simp only [clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
      clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj, hget]
    exact (ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j]'hj) (List.getElem_mem hj))).elim
      (Or.inl ∘ Or.inl) (Or.imp Or.inr id)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc; have h := hw j hj
    simp only [clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
      clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj] at h
    exact ThreeSATClause.satisfies_iff.mpr (h.elim (Or.imp id Or.inl) (Or.inr ∘ Or.inr))

/-! ### Section 3: Polynomial-Time Section/Retraction with `List Bool` -/

/-- Canonical embedding of `w : List Bool` into `ThreeSATInstance` over one variable `x₀`. -/
def embedBoolListToThreeSAT (w : List Bool) : ThreeSATInstance :=
  ⟨1, w.map fun b ↦ ((⟨0, by omega⟩, b), (⟨0, by omega⟩, false), (⟨0, by omega⟩, false))⟩

/-- Canonical retraction `ThreeSATInstance → List Bool` reading each clause's first polarity bit. -/
def retractThreeSATToBoolList (Φ : ThreeSATInstance) : List Bool := Φ.clauses.map fun c ↦ c.1.2

lemma embedBoolListToThreeSAT_def (w : List Bool) : embedBoolListToThreeSAT w =
    ⟨1, w.map fun b ↦ ((⟨0, by omega⟩, b), (⟨0, by omega⟩, false), (⟨0, by omega⟩, false))⟩ := rfl

lemma retractThreeSATToBoolList_def (Φ : ThreeSATInstance) :
    retractThreeSATToBoolList Φ = Φ.clauses.map fun c ↦ c.1.2 := rfl

/-- Left-inverse round-trip: `retractThreeSATToBoolList` inverts `embedBoolListToThreeSAT`. -/
@[simp, grind =] theorem retractThreeSATToBoolList_embedBoolListToThreeSAT (w : List Bool) :
    retractThreeSATToBoolList (embedBoolListToThreeSAT w) = w := by
  simp [retractThreeSATToBoolList, embedBoolListToThreeSAT, Function.comp_def]

/-- `embedBoolListToThreeSAT` is computable in polynomial time. -/
theorem computableInPolyTime_embedBoolListToThreeSAT :
    ComputableInPolyTime (id : List Bool → List Bool) encodeThreeSAT embedBoolListToThreeSAT := by
  let eid := (id : List Bool → List Bool)
  have hchunk := ComputableInPolyTime.ite (pgetD (pfst.comp (computableInPolyTime_id eid)) psnd)
    (pconst (eb := eid) [false, true, false, false, false, false, false])
    (pconst (eb := eid) [false, false, false, false, false, false])
  refine (papp (pconst [true, false])
    ((computableInPolyTime_length eid).build_flatMap_bool hchunk)).of_encode_eq fun w ↦ ?_
  rw [encodeThreeSAT_def, show encodeUnaryNat (embedBoolListToThreeSAT w).numVars = [true, false]
    from rfl]; congr 1
  have hw : w = (List.range w.length).map fun i ↦ w.getD i false := List.ext_getElem (by simp)
    fun i hi _ ↦ by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  dsimp only [embedBoolListToThreeSAT]; rw [List.flatMap_map]; conv_lhs => rw [hw]
  rw [List.flatMap_map]; refine List.flatMap_congr fun i _ ↦ ?_
  have hbit : ∀ b : Bool, encodeUnaryNat 0 ++ encodeUnaryNat (cond b 1 0) ++ encodeUnaryNat 0 ++
      encodeUnaryNat 0 ++ encodeUnaryNat 0 ++ encodeUnaryNat 0 =
      if b then [false, true, false, false, false, false, false]
      else [false, false, false, false, false, false] := fun b ↦ by cases b <;> rfl
  exact hbit (w.getD i false)

/-- `retractThreeSATToBoolList` is computable in polynomial time. -/
theorem computableInPolyTime_retractThreeSATToBoolList :
    ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool) retractThreeSATToBoolList :=
  (computableInPolyTime_numClauses_threeSAT.build_bool_list
    computableInPolyTime_clauseLit1Pol).of_eq fun Φ ↦ List.ext_getElem
      (by simp [retractThreeSATToBoolList]) fun j hj _ ↦ by
        simp only [List.length_map, List.length_range] at hj; simp [retractThreeSATToBoolList, hj]

/-! ### Section 4: Fixed-Arity Boolean Relation 3-CNF Gadget Compiler & Slot-List Instantiation -/

/-- A gadget literal over `M` primary wires (`Sum.inl i`) and local auxiliaries (`Sum.inr a`). -/
abbrev GadgetLit (M : ℕ) : Type := (Fin M ⊕ ℕ) × Bool

/-- A 3-literal gadget clause over `M` primary wires and local auxiliary variables. -/
abbrev GadgetClause (M : ℕ) : Type := GadgetLit M × GadgetLit M × GadgetLit M

/-- Boolean evaluation of a gadget literal `l` under `(w, aux)`. -/
def evalGadgetLit {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : GadgetLit M) : Bool :=
  (match l.1 with | .inl i => w i | .inr a => aux a) == l.2

lemma evalGadgetLit_def {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : GadgetLit M) :
    evalGadgetLit w aux l = ((match l.1 with | .inl i => w i | .inr a => aux a) == l.2) := rfl

@[simp, grind =] lemma evalGadgetLit_inl {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (i : Fin M) (p : Bool) : evalGadgetLit w aux (.inl i, p) = (w i == p) := rfl

@[simp, grind =] lemma evalGadgetLit_inr {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (a : ℕ) (p : Bool) : evalGadgetLit w aux (.inr a, p) = (aux a == p) := rfl

private def evalRawClause {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (ls : List (GadgetLit M)) : Bool := ls.any (evalGadgetLit w aux)

/-- Boolean evaluation of a 3-literal gadget clause `c` under `(w, aux)`. -/
def evalGadgetClause {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (c : GadgetClause M) : Bool :=
  evalGadgetLit w aux c.1 || evalGadgetLit w aux c.2.1 || evalGadgetLit w aux c.2.2

lemma evalGadgetClause_def {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (c : GadgetClause M) :
    evalGadgetClause w aux c =
      (evalGadgetLit w aux c.1 || evalGadgetLit w aux c.2.1 || evalGadgetLit w aux c.2.2) := rfl

/-- Bound predicate asserting that any auxiliary variable index in `l` is strictly below `k`. -/
def litAuxLt {M : ℕ} (k : ℕ) (l : GadgetLit M) : Prop :=
  match l.1 with | .inl _ => True | .inr a => a < k

lemma litAuxLt_def {M : ℕ} (k : ℕ) (l : GadgetLit M) :
    litAuxLt k l = (match l.1 with | .inl _ => True | .inr a => a < k) := rfl

@[simp, grind =] lemma litAuxLt_inl {M : ℕ} (k : ℕ) (i : Fin M) (p : Bool) :
    litAuxLt (M := M) k (.inl i, p) ↔ True := Iff.rfl

@[simp, grind =] lemma litAuxLt_inr {M : ℕ} (k a : ℕ) (p : Bool) :
    litAuxLt (M := M) k (.inr a, p) ↔ a < k := Iff.rfl

/-- Bound predicate asserting that all three literals of `c` use auxiliary indices `< k`. -/
def clauseAuxLt {M : ℕ} (k : ℕ) (c : GadgetClause M) : Prop :=
  litAuxLt k c.1 ∧ litAuxLt k c.2.1 ∧ litAuxLt k c.2.2

lemma clauseAuxLt_def {M : ℕ} (k : ℕ) (c : GadgetClause M) :
    clauseAuxLt k c = (litAuxLt k c.1 ∧ litAuxLt k c.2.1 ∧ litAuxLt k c.2.2) := rfl

@[simp, grind =] lemma clauseAuxLt_iff {M : ℕ} {k : ℕ} {c : GadgetClause M} :
    clauseAuxLt k c ↔ litAuxLt k c.1 ∧ litAuxLt k c.2.1 ∧ litAuxLt k c.2.2 := Iff.rfl

private lemma litAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {l : GadgetLit M}
    (hl : litAuxLt k₁ l) : litAuxLt k₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [trivial; exact lt_of_lt_of_le (show a < k₁ from hl) h]

private lemma clauseAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {c : GadgetClause M}
    (hc : clauseAuxLt k₁ c) : clauseAuxLt k₂ c :=
  ⟨litAuxLt_mono h hc.1, litAuxLt_mono h hc.2.1, litAuxLt_mono h hc.2.2⟩

private lemma evalGadgetLit_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {l : GadgetLit M} (hl : litAuxLt k l) :
    evalGadgetLit w a₁ l = evalGadgetLit w a₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [rfl; simp [evalGadgetLit, h a hl]]

private lemma evalGadgetClause_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {c : GadgetClause M} (hc : clauseAuxLt k c) :
    evalGadgetClause w a₁ c = evalGadgetClause w a₂ c := by
  simp only [evalGadgetClause, evalGadgetLit_congr h hc.1, evalGadgetLit_congr h hc.2.1,
    evalGadgetLit_congr h hc.2.2]

private lemma evalRawClause_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {ls : List (GadgetLit M)} (hls : ∀ l ∈ ls, litAuxLt k l) :
    evalRawClause w a₁ ls = evalRawClause w a₂ ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalRawClause, List.any_cons, evalGadgetLit_congr h (hls l (List.mem_cons_self ..))]
    exact congrArg _ (ih fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))

/-- Splits a disjunctive clause `ls` into an equisatisfiable list of 3-literal Tseitin clauses. -/
def splitRawClause {M : ℕ} (ls : List (GadgetLit M)) (nxt : ℕ) : List (GadgetClause M) × ℕ :=
  match ls with
  | [] => ([((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
            ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))], nxt + 1)
  | [l] => ([(l, l, l)], nxt)
  | [l₁, l₂] => ([(l₁, l₂, l₂)], nxt)
  | [l₁, l₂, l₃] => ([(l₁, l₂, l₃)], nxt)
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let res := splitRawClause ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1)
    ((l₁, l₂, (.inr nxt, true)) :: res.1, res.2)
termination_by ls.length

private lemma splitSingle_spec {M : ℕ} {ls : List (GadgetLit M)} {c₀ : GadgetClause M} {nxt : ℕ}
    (hc₀ : clauseAuxLt nxt c₀) (hev : ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      evalGadgetClause w aux c₀ = evalRawClause w aux ls) :
    nxt ≤ nxt ∧ (∀ c ∈ [c₀], clauseAuxLt nxt c) ∧
    ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      (∃ aux', (∀ j < nxt, aux' j = aux j) ∧ ∀ c ∈ [c₀], evalGadgetClause w aux' c = true) ↔
        evalRawClause w aux ls = true :=
  ⟨le_rfl, fun _ hc ↦ by rcases List.mem_singleton.mp hc with rfl; exact hc₀,
    fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ by
        have h := hall c₀ (List.mem_cons_self ..); rwa [evalGadgetClause_congr hpre hc₀, hev] at h,
      fun h ↦ ⟨aux, fun _ _ ↦ rfl, fun _ hc ↦ by
        rcases List.mem_singleton.mp hc with rfl; rwa [hev]⟩⟩⟩

private lemma splitRawClause_spec {M : ℕ} :
    ∀ (ls : List (GadgetLit M)) (nxt : ℕ), (∀ l ∈ ls, litAuxLt nxt l) →
      nxt ≤ (splitRawClause ls nxt).2 ∧
      (∀ c ∈ (splitRawClause ls nxt).1, clauseAuxLt (splitRawClause ls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (splitRawClause ls nxt).1, evalGadgetClause w aux' c = true) ↔
        evalRawClause w aux ls = true
  | [], nxt, _ => by
    rw [splitRawClause]; dsimp only; have hs := Nat.lt_succ_self nxt
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ ⟨hs, hs, hs⟩)
      (fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hs, hs, hs⟩),
      fun w aux ↦ ⟨fun ⟨aux', _, h⟩ ↦ ?_, fun h ↦ by simp [evalRawClause] at h⟩⟩
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [evalGadgetClause, evalGadgetLit, Bool.or_self, beq_iff_eq] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  | [l], nxt, hl => by
    rw [splitRawClause]; have h := hl l (by simp)
    exact splitSingle_spec ⟨h, h, h⟩ fun _ _ ↦ by simp [evalGadgetClause, evalRawClause]
  | [l₁, l₂], nxt, hl => by
    rw [splitRawClause]
    exact splitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₂ (by simp)⟩ fun _ _ ↦ by
      simp [evalGadgetClause, evalRawClause]
  | [l₁, l₂, l₃], nxt, hl => by
    rw [splitRawClause]
    exact splitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp)⟩ fun _ _ ↦ by
      simp [evalGadgetClause, evalRawClause, Bool.or_assoc]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest, nxt, hl => by
    have hlt : ∀ l ∈ (.inr nxt, false) :: l₃ :: l₄ :: rest, litAuxLt (nxt + 1) l := fun l h ↦
      (List.mem_cons.mp h).elim (· ▸ Nat.lt_succ_self nxt) fun hm ↦
        litAuxLt_mono (Nat.le_succ nxt) (hl l (by simp [hm]))
    have ⟨hle, hbound, hiff⟩ :=
      splitRawClause_spec ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1) hlt
    have h1 := hl l₁ (by simp); have h2 := hl l₂ (by simp)
    have hfirst : clauseAuxLt (nxt + 1) (l₁, l₂, (.inr nxt, true)) :=
      ⟨litAuxLt_mono (Nat.le_succ nxt) h1, litAuxLt_mono (Nat.le_succ nxt) h2, Nat.lt_succ_self nxt⟩
    have htl_lt : ∀ l ∈ l₃ :: l₄ :: rest, litAuxLt nxt l := fun l hm ↦ hl l (by simp [hm])
    rw [splitRawClause]; dsimp only
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ clauseAuxLt_mono hle hfirst)
      (hbound c), fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ ?_, fun hev ↦ ?_⟩⟩
    · have hhd := hall _ (List.mem_cons_self ..)
      have htl := (hiff w aux').mp ⟨aux', fun _ _ ↦ rfl,
        fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)⟩
      rw [evalRawClause, List.any_cons] at htl
      rw [evalRawClause, List.any_cons, List.any_cons,
        evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h1,
        evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h2, ← evalRawClause,
        ← evalRawClause_congr (w := w) hpre htl_lt]
      change (evalGadgetLit w aux' l₁ || evalGadgetLit w aux' l₂ || (aux' nxt == true)) = true
        at hhd
      change ((aux' nxt == false) || evalRawClause w aux' (l₃ :: l₄ :: rest)) = true at htl
      cases hax : aux' nxt
      · rw [hax] at hhd
        cases h1' : evalGadgetLit w aux' l₁
        · cases h2' : evalGadgetLit w aux' l₂
          · rw [h1', h2'] at hhd; exact absurd hhd (by decide)
          · simp
        · simp
      · rw [hax] at htl
        have htl' : evalRawClause w aux' (l₃ :: l₄ :: rest) = true := htl
        rw [htl', Bool.or_true, Bool.or_true]
    · let y : Bool := !(evalGadgetLit w aux l₁ || evalGadgetLit w aux l₂)
      let aux1 : ℕ → Bool := Function.update aux nxt y
      have h1pre : ∀ j < nxt, aux1 j = aux j := fun j hj ↦
        Function.update_of_ne (Nat.ne_of_lt hj) _ _
      have hsub_ev : evalRawClause w aux1 ((.inr nxt, false) :: l₃ :: l₄ :: rest) = true := by
        rw [evalRawClause, List.any_cons, ← evalRawClause,
          evalRawClause_congr (w := w) h1pre htl_lt]
        change ((aux1 nxt == false) || evalRawClause w aux (l₃ :: l₄ :: rest)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]
        rw [evalRawClause, List.any_cons, List.any_cons, ← evalRawClause] at hev; dsimp only [y]
        cases h1v : evalGadgetLit w aux l₁
        · cases h2v : evalGadgetLit w aux l₂
          · rw [h1v, h2v] at hev; exact hev
          · rfl
        · cases evalGadgetLit w aux l₂ <;> rfl
      obtain ⟨aux', hpre', hall'⟩ := (hiff w aux1).mpr hsub_ev
      refine ⟨aux', fun j hj ↦ (hpre' j (by omega)).trans (h1pre j hj), fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [evalGadgetClause_congr hpre' hfirst, evalGadgetClause,
          evalGadgetLit_congr h1pre h1, evalGadgetLit_congr h1pre h2]
        change (_ || _ || (aux1 nxt == true)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]; dsimp only [y]
        cases evalGadgetLit w aux l₁ <;> cases evalGadgetLit w aux l₂ <;> rfl
      · exact hall' c hc
termination_by ls => ls.length

/-- Splits a list of arbitrary-width disjunctive clauses into a 3-CNF gadget. -/
def splitRawCNF {M : ℕ} : List (List (GadgetLit M)) → ℕ → List (GadgetClause M) × ℕ
  | [], nxt => ([], nxt)
  | cl :: cls, nxt =>
    let r1 := splitRawClause cl nxt; let r2 := splitRawCNF cls r1.2; (r1.1 ++ r2.1, r2.2)

private lemma splitRawCNF_spec {M : ℕ} (cls : List (List (GadgetLit M))) :
    ∀ nxt, (∀ cl ∈ cls, ∀ l ∈ cl, litAuxLt nxt l) →
      nxt ≤ (splitRawCNF cls nxt).2 ∧
      (∀ c ∈ (splitRawCNF cls nxt).1, clauseAuxLt (splitRawCNF cls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (splitRawCNF cls nxt).1, evalGadgetClause w aux' c = true) ↔
        ∀ cl ∈ cls, evalRawClause w aux cl = true := by
  induction cls with
  | nil =>
    exact fun _ _ ↦ ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim, fun _ aux ↦
      ⟨fun _ _ h ↦ (List.not_mem_nil h).elim,
       fun _ ↦ ⟨aux, fun _ _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩⟩⟩
  | cons cl cls ih =>
    intro nxt hlt
    have ⟨hle1, hb1, hiff1⟩ := splitRawClause_spec cl nxt (hlt cl (List.mem_cons_self ..))
    have ⟨hle2, hb2, hiff2⟩ := ih (splitRawClause cl nxt).2 fun c hc l hl ↦
      litAuxLt_mono hle1 (hlt c (List.mem_cons_of_mem _ hc) l hl)
    refine ⟨le_trans hle1 hle2, fun c hc ↦ (List.mem_append.mp hc).elim
      (fun h ↦ clauseAuxLt_mono hle2 (hb1 c h)) (hb2 c), fun w aux ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨aux', hpre, hall⟩ c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hiff1 w aux).mp ⟨aux', hpre, fun g hg ↦ hall g (List.mem_append_left _ hg)⟩
      · have hsub := (hiff2 w aux').mp
          ⟨aux', fun _ _ ↦ rfl, fun g hg ↦ hall g (List.mem_append_right _ hg)⟩ c hc
        rwa [evalRawClause_congr hpre (hlt c (List.mem_cons_of_mem _ hc))] at hsub
    · intro hall
      obtain ⟨aux1, hpre1, hall1⟩ := (hiff1 w aux).mpr (hall cl (List.mem_cons_self ..))
      obtain ⟨aux2, hpre2, hall2⟩ := (hiff2 w aux1).mpr fun c hc ↦ by
        rw [evalRawClause_congr hpre1 (hlt c (List.mem_cons_of_mem _ hc))]
        exact hall c (List.mem_cons_of_mem _ hc)
      refine ⟨aux2, fun j hj ↦ (hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj), fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · rw [evalGadgetClause_congr hpre2 (hb1 c hc)]; exact hall1 c hc
      · exact hall2 c hc

/-- Enumerates all `2^M` truth assignments `Fin M → Bool`. -/
def allAssignments : (M : ℕ) → List (Fin M → Bool)
  | 0 => [Fin.elim0]
  | M + 1 => (allAssignments M).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f]

private lemma mem_allAssignments : ∀ {M : ℕ} (w : Fin M → Bool), w ∈ allAssignments M
  | 0, w => by simp [allAssignments, show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | M + 1, w => by
    rw [allAssignments, List.mem_flatMap]
    refine ⟨w ∘ Fin.succ, mem_allAssignments (w ∘ Fin.succ), ?_⟩
    have hw : Fin.cons (w 0) (w ∘ Fin.succ) = w := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : w 0 <;> rw [h0] at hw
    · exact List.mem_cons.mpr (Or.inl hw.symm)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hw.symm)

/-- Compiles an `M`-ary Boolean relation `R : (Fin M → Bool) → Bool` into an equisatisfiable finite
3-CNF gadget `(clauses, numAux)` via truth-table falsifying clauses and Tseitin splitting. -/
def compileBoolRel {M : ℕ} (R : (Fin M → Bool) → Bool) : List (GadgetClause M) × ℕ :=
  splitRawCNF ((allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))) 0

/-- Correctness of `compileBoolRel`: all auxiliary indices in `(compileBoolRel R).1` are `<`
`(compileBoolRel R).2`, and `R w = true` iff some auxiliary assignment satisfies every clause. -/
theorem compileBoolRel_spec {M : ℕ} (R : (Fin M → Bool) → Bool) :
    (∀ c ∈ (compileBoolRel R).1, clauseAuxLt (compileBoolRel R).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃ aux : ℕ → Bool, ∀ c ∈ (compileBoolRel R).1, evalGadgetClause w aux c = true := by
  let raw : List (List (GadgetLit M)) := (allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
  have hdef : compileBoolRel R = splitRawCNF raw 0 := rfl
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, litAuxLt 0 l := fun cl hcl l hl ↦ by
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha
    have hcl' := Option.some.inj ha; subst hcl'
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; trivial
  have ⟨_, hb, hiff⟩ := splitRawCNF_spec raw 0 hlt
  rw [hdef]; refine ⟨hb, fun w ↦ ?_⟩
  have h0 := hiff w (fun _ ↦ false)
  rw [show (∃ aux, ∀ c ∈ (splitRawCNF raw 0).1, evalGadgetClause w aux c = true) ↔
      ∀ cl ∈ raw, evalRawClause w (fun _ ↦ false) cl = true from
    ⟨fun ⟨aux, h⟩ ↦ h0.mp ⟨aux, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, h⟩,
      fun h ↦ let ⟨aux, _, hc⟩ := h0.mpr h; ⟨aux, hc⟩⟩]
  constructor
  · intro hRw cl hcl
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha with hRa
    have hcl' := Option.some.inj ha; subst hcl'
    have hne : w ≠ a := fun h ↦ by subst h; exact hRa hRw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ a i := by
      by_contra hall; exact hne (funext fun j ↦ Classical.not_not.mp fun hnj ↦ hall ⟨j, hnj⟩)
    refine List.any_eq_true.mpr
      ⟨(Sum.inl i, !(a i)), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    change (w i == !(a i)) = true
    cases hwi : w i <;> cases hai : a i <;>
      (rw [hwi, hai] at hi; first | exact (hi rfl).elim | rfl)
  · intro hall; by_contra hRw
    have hmem : ((List.finRange M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
      List.mem_filterMap.mpr ⟨w, mem_allAssignments w, by simp [Bool.eq_false_iff.mpr hRw]⟩
    rcases List.any_eq_true.mp (hall _ hmem) with ⟨l, hl, hlt'⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    change (w i == !(w i)) = true at hlt'; cases hwi : w i <;> simp [hwi] at hlt'

/-- Maps a gadget literal `l : GadgetLit M` into `ThreeSATLiteral N`. -/
def instantiateGadgetLit {M N : ℕ} (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase k : ℕ) (hk : auxBase + k ≤ N) (l : GadgetLit M) (hl : litAuxLt k l) :
    ThreeSATLiteral N :=
  match l with
  | (.inl i, p) => (⟨wires i, hw i⟩, p)
  | (.inr a, p) => (⟨auxBase + a, by have : a < k := hl; omega⟩, p)

/-- Instantiates a list of gadget clauses `cs` into concrete `ThreeSATClause N` clauses. -/
def instantiateGadget {M N : ℕ} (cs : List (GadgetClause M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, clauseAuxLt k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) : List (ThreeSATClause N) :=
  cs.pmap (fun c hc ↦ (instantiateGadgetLit wires hw auxBase k hk c.1 hc.1,
    instantiateGadgetLit wires hw auxBase k hk c.2.1 hc.2.1,
    instantiateGadgetLit wires hw auxBase k hk c.2.2 hc.2.2)) hcs

/-- Encodes a single gadget literal `l` as two unary tokens (variable index and polarity bit). -/
def encodeGadgetLit {M : ℕ} (wires : Fin M → ℕ) (auxBase : ℕ) (l : GadgetLit M) : List Bool :=
  encodeUnaryNat (match l.1 with | .inl i => wires i | .inr a => auxBase + a) ++
    encodeUnaryNat (cond l.2 1 0)

/-- Encodes a list of gadget clauses `cs` directly as unary clause tokens. -/
def encodeGadget {M : ℕ} (cs : List (GadgetClause M)) (wires : Fin M → ℕ) (auxBase : ℕ) :
    List Bool :=
  cs.flatMap fun c ↦ encodeGadgetLit wires auxBase c.1 ++
    encodeGadgetLit wires auxBase c.2.1 ++ encodeGadgetLit wires auxBase c.2.2

private lemma encode_instantiateGadget {M N : ℕ} (cs : List (GadgetClause M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, clauseAuxLt k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) :
    ((instantiateGadget cs k hcs wires hw auxBase hk).flatMap fun c ↦
      encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
      encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      encodeGadget cs wires auxBase := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, clauseAuxLt k c' := fun c' m ↦ hcs c' (List.mem_cons_of_mem _ m)
    have hlit : ∀ (l : GadgetLit M) (hl : litAuxLt k l),
        encodeUnaryNat (instantiateGadgetLit wires hw auxBase k hk l hl).1.val ++
          encodeUnaryNat (cond (instantiateGadgetLit wires hw auxBase k hk l hl).2 1 0) =
          encodeGadgetLit wires auxBase l := by rintro ⟨_ | _, _⟩ _ <;> rfl
    change _ ++ ((instantiateGadget cs k hcs' wires hw auxBase hk).flatMap _) =
      (encodeGadgetLit wires auxBase c.1 ++ encodeGadgetLit wires auxBase c.2.1 ++
        encodeGadgetLit wires auxBase c.2.2) ++ encodeGadget cs wires auxBase
    rw [ih hcs']
    simp only [List.append_assoc, ← hlit c.1 hc.1, ← hlit c.2.1 hc.2.1, ← hlit c.2.2 hc.2.2]

private lemma satisfies_instantiateGadget_iff {M N : ℕ} (R : (Fin M → Bool) → Bool)
    (wires : Fin M → ℕ) (hw : ∀ i, wires i < N) (auxBase : ℕ)
    (hk : auxBase + (compileBoolRel R).2 ≤ N) (τ : Fin N → Bool) :
    (∀ c ∈ instantiateGadget (compileBoolRel R).1 (compileBoolRel R).2
        (compileBoolRel_spec R).1 wires hw auxBase hk, c.Satisfies τ) →
      R (fun i ↦ τ ⟨wires i, hw i⟩) = true := fun hsat ↦ by
  refine ((compileBoolRel_spec R).2 _).mpr ⟨fun a ↦
    if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false, fun c hc ↦ ?_⟩
  have hlit : ∀ (l : GadgetLit M) (hl : litAuxLt (compileBoolRel R).2 l),
      τ (instantiateGadgetLit wires hw auxBase (compileBoolRel R).2 hk l hl).1 =
        (instantiateGadgetLit wires hw auxBase (compileBoolRel R).2 hk l hl).2 →
      evalGadgetLit (fun i ↦ τ ⟨wires i, hw i⟩)
        (fun a ↦ if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false) l = true := by
    rintro ⟨i | a, p⟩ hl heq
    · simpa [instantiateGadgetLit, evalGadgetLit] using heq
    · have haN : auxBase + a < N := by have : a < (compileBoolRel R).2 := hl; omega
      simpa [instantiateGadgetLit, evalGadgetLit, haN] using heq
  dsimp only [evalGadgetClause]
  rcases ThreeSATClause.satisfies_iff.mp (hsat _ (List.mem_pmap.mpr ⟨c, hc, rfl⟩)) with
    h1 | h2 | h3 <;> [simp [hlit c.1 _ h1]; simp [hlit c.2.1 _ h2]; simp [hlit c.2.2 _ h3]]

/-- Specification of a Boolean constraint `(M, R, wires)` over `N₀` shared base variables. -/
abbrev GSpec (N₀ : ℕ) : Type := Σ M : ℕ, ((Fin M → Bool) → Bool) × (Fin M → Fin N₀)

/-- Slot auxiliary-variable range bound for `instGadgetList`. -/
lemma slot_aux_bound {N₀ B s len k : ℕ} (hk : k ≤ B) (hs : s < len) :
    N₀ + s * B + k ≤ N₀ + len * B := by
  have := le_trans (Nat.add_le_add_left hk (s * B))
    ((Nat.succ_mul s B).symm ▸ Nat.mul_le_mul_right B hs)
  omega

/-- Membership and index-bound extraction for elements of `gs.zipIdx`. -/
lemma mem_and_lt_of_mem_zipIdx {α : Type*} {gs : List α} {p : α × ℕ}
    (hm : p ∈ gs.zipIdx) : p.1 ∈ gs ∧ p.2 < gs.length := by
  have hget : gs[p.2]? = some p.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hm
  have hlt : p.2 < gs.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  exact ⟨List.mem_of_getElem? hget, hlt⟩

/-- Instantiates one slot `(g, s)` of `instGadgetList` into concrete 3-SAT clauses. -/
def instSlot {N₀ : ℕ} (B len : ℕ) (g : GSpec N₀) (s : ℕ)
    (hb : (compileBoolRel g.2.1).2 ≤ B) (hs : s < len) : List (ThreeSATClause (N₀ + len * B)) :=
  instantiateGadget (compileBoolRel g.2.1).1 (compileBoolRel g.2.1).2
    (compileBoolRel_spec g.2.1).1 (fun i ↦ (g.2.2 i).val)
    (fun i ↦ lt_of_lt_of_le (g.2.2 i).isLt (Nat.le_add_right _ _)) (N₀ +
        s * B) (slot_aux_bound hb hs)

/-- Instantiates a list of Boolean constraint gadgets `gs` over `N₀` base variables into a single
`ThreeSATInstance` with `N₀ + gs.length * B` variables. -/
def instGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) : ThreeSATInstance :=
  ⟨N₀ + gs.length * B, (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
      instSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2)
    (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)).flatten⟩

/-- Bit-string encoding formula for `instGadgetList`. -/
theorem encode_instGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) :
    encodeThreeSAT (instGadgetList B gs hB) = encodeUnaryNat (N₀ + gs.length * B) ++
      (gs.zipIdx.flatMap fun p ↦
        encodeGadget (compileBoolRel p.1.2.1).1 (fun i ↦ (p.1.2.2 i).val) (N₀ + p.2 * B)) := by
  rw [encodeThreeSAT_def]; dsimp only [instGadgetList]; congr 1
  have haux : ∀ (L : List (GSpec N₀ × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ gs ∧ p.2 < gs.length),
      ((L.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
        instSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c ↦
        encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
        encodeUnaryNat c.2.1.1.val ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
        encodeUnaryNat c.2.2.1.val ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      L.flatMap fun p ↦
        encodeGadget (compileBoolRel p.1.2.1).1 (fun i ↦ (p.1.2.2 i).val) (N₀ + p.2 * B) := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hL; simp only [List.pmap, List.flatten_cons, List.flatMap_append, List.flatMap_cons]
      rw [instSlot, encode_instantiateGadget, ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
  exact haux gs.zipIdx (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)

/-- Equisatisfiability of `instGadgetList` whenever `B` bounds every gadget's auxiliary count. -/
theorem instGadgetList_isSatisfiable_iff {N₀ : ℕ} (B : ℕ)
    (gs : List (GSpec N₀)) (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) :
    (instGadgetList B gs hB).IsSatisfiable ↔
      ∃ base : Fin N₀ → Bool, ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true := by
  rw [ThreeSATInstance.isSatisfiable_iff]; dsimp only [instGadgetList]; constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun u ↦ τ ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)⟩, fun g hg ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
    have hzip : (gs[s], s) ∈ gs.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
    exact satisfies_instantiateGadget_iff (gs[s]).2.1 (fun i ↦ ((gs[s]).2.2 i).val)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).isLt (Nat.le_add_right _ _)) (N₀ + s * B)
      (slot_aux_bound (hB gs[s] (List.getElem_mem hs)) hs) τ
      fun c hc ↦ hτ c (List.mem_flatten.mpr ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
  · rintro ⟨base, hbase⟩; classical
    let chs (s : ℕ) (hs : s < gs.length) :=
      ((compileBoolRel_spec (gs[s]).2.1).2 (base ∘ (gs[s]).2.2)).mp
        (hbase gs[s] (List.getElem_mem hs))
    let slotAux (s : ℕ) : ℕ → Bool := if hs : s < gs.length then Classical.choose (chs s hs)
      else fun _ ↦ false
    let τ : Fin (N₀ + gs.length * B) → Bool := fun v ↦
      if hv : v.val < N₀ then base ⟨v.val, hv⟩ else slotAux ((v.val - N₀) / B) ((v.val - N₀) % B)
    refine ⟨τ, fun c hc ↦ ?_⟩
    rcases List.mem_flatten.mp hc with ⟨sub, hsub, hc⟩
    rcases List.mem_pmap.mp hsub with ⟨⟨g, s⟩, hzip, rfl⟩
    have hs : s < gs.length := (mem_and_lt_of_mem_zipIdx hzip).2
    have hget : gs[s]? = some g := by simpa using List.mem_zipIdx_iff_getElem?.mp hzip
    have hgs := Option.some.inj ((List.getElem?_eq_getElem hs).symm.trans hget); subst hgs
    rcases List.mem_pmap.mp hc with ⟨gc, hgc, rfl⟩
    have hspec := Classical.choose_spec (chs s hs) gc hgc
    have hbnd := (compileBoolRel_spec (gs[s]).2.1).1 gc hgc
    have hB_s := hB gs[s] (List.getElem_mem hs)
    rw [show Classical.choose (chs s hs) = slotAux s by simp [slotAux, hs]] at hspec
    let litInst := instantiateGadgetLit (fun i ↦ ((gs[s]).2.2 i).val)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).isLt (Nat.le_add_right _ _))
      (N₀ + s * B) (compileBoolRel (gs[s]).2.1).2 (slot_aux_bound hB_s hs)
    have hlit : ∀ (l : GadgetLit (gs[s]).1) (hl : litAuxLt (compileBoolRel (gs[s]).2.1).2 l),
        evalGadgetLit (base ∘ (gs[s]).2.2) (slotAux s) l = true →
        τ (litInst l hl).1 = (litInst l hl).2 := by
      rintro ⟨i | a, p⟩ hl hev
      · dsimp only [litInst, instantiateGadgetLit, τ]
        simp only [((gs[s]).2.2 i).isLt, ↓reduceDIte, Fin.eta]; simpa [evalGadgetLit] using hev
      · have haB : a < B := lt_of_lt_of_le hl hB_s
        have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le a) haB
        dsimp only [litInst, instantiateGadgetLit, τ]
        simp only [show ¬ (N₀ + s * B + a < N₀) by omega, ↓reduceDIte,
          show N₀ + s * B + a - N₀ = s * B + a by omega,
          show (s * B + a) / B = s by
            rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt haB, Nat.add_zero],
          show (s * B + a) % B = a by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt haB]]
        simpa [evalGadgetLit] using hev
    rw [ThreeSATClause.satisfies_iff]
    dsimp only [evalGadgetClause] at hspec; simp only [Bool.or_eq_true] at hspec
    exact hspec.elim (fun h12 ↦ h12.elim (Or.inl ∘ hlit gc.1 hbnd.1)
      (Or.inr ∘ Or.inl ∘ hlit gc.2.1 hbnd.2.1)) (Or.inr ∘ Or.inr ∘ hlit gc.2.2 hbnd.2.2)

private lemma computableInPolyTime_encodeGadgetLit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) (l : GadgetLit M) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadgetLit (fun i ↦ wires i x) (auxBase x) l) := by
  have hv : ComputableInPolyTime ea unaryUnit
      (fun x ↦ match l.1 with | .inl i => wires i x | .inr a => auxBase x + a) := by
    rcases l with ⟨i | a, _⟩ <;> [exact hw i; exact padd ha (pconst a)]
  exact papp (hv.comp computableInPolyTime_encodeUnaryNat)
    (pconst (encodeUnaryNat (cond l.2 1 0)))

/-- Encoding any fixed compiled gadget `cs : List (GadgetClause M)` with polynomial-time wire
addresses `wires` and auxiliary offset `auxBase` is computable in polynomial time. -/
theorem computableInPolyTime_encodeGadget {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (cs : List (GadgetClause M)) (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget cs (fun i ↦ wires i x) (auxBase x)) := by
  let pl := computableInPolyTime_encodeGadgetLit wires auxBase hw ha
  induction cs with
  | nil => exact pconst []
  | cons c cs ih =>
    exact (papp (papp (papp (pl c.1) (pl c.2.1)) (pl c.2.2)) ih).of_eq fun _ ↦ by
      simp [encodeGadget, List.append_assoc]

end Computability
