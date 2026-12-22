module

public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
public import Mathlib.Logic.Relation

import PaperLib.Computability.Complexity.MiddleStep
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Canonical 2-SAT, Implication-Graph Reachability, and Deterministic Polynomial-Time Solver

Canonical `Fin`-indexed 2-SAT (`TwoSATInstance`, `twoSATLanguage`) with unary encoding
(`encodeTwoSAT`), the Aspvall--Plass--Tarjan characterization
(`isSatisfiable_iff_no_contradictory_cycle`), polynomial-time decider (`decTwoSAT`,
`twoSATLanguage_inP`), and constructive solver (`solveTwoSAT`, `computableInPolyTime_solveTwoSAT`),
proved under standard Lean axioms.

## Main declarations

- **Carrier & witnesses**: `TwoSATLiteral`, `TwoSATLiteral.neg`, `TwoSATClause`,
  `TwoSATClause.Satisfies`, `TwoSATInstance`, `TwoSATInstance.IsSatisfiable`, `twoSATLanguage`,
  `satWitnessTwoSAT`, `unsatWitnessTwoSAT`, `exists_mem_and_not_mem_twoSATLanguage`.
- **Implication graph**: `impStep`, `impReach`, `isSatisfiable_iff_no_contradictory_cycle`.
- **Encoding & extractors**: `encodeTwoSAT`, `le_length_encodeTwoSAT`,
  `le_length_encodeTwoSAT_clauses`, `encodeTwoSAT_injective`, `twoSAT_encode_id`,
  `computableInPolyTime_numVars_twoSAT`, `computableInPolyTime_numClauses_twoSAT`,
  `TwoSATInstance.clauseLit1Var`, `TwoSATInstance.clauseLit1Pol`, `TwoSATInstance.clauseLit2Var`,
  `TwoSATInstance.clauseLit2Pol`, and their `ComputableInPolyTime` theorems.
- **Decision & solver**: `reachMatrix`, `decTwoSAT`, `decTwoSAT_eq_true_iff`,
  `computableInPolyTime_decTwoSAT`, `twoSATLanguage_inP`, `twoSATLanguage_inNP`, `solveTwoSAT`,
  `length_solveTwoSAT`, `solveTwoSAT_satisfies_of_isSatisfiable`, `isSatisfiable_iff_solveTwoSAT`,
  `computableInPolyTime_solveTwoSAT`.

## References

* Niranjan Nair, *Halfspace separation in geodesic convexity*, arXiv:2604.16159 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Canonical 2-SAT Carrier, Semantics, and Witnesses -/

/-- A literal `(v, pol)` over `n` Boolean variables indexed by `Fin n`. -/
abbrev TwoSATLiteral (n : ℕ) : Type := Fin n × Bool

/-- A disjunctive 2-SAT clause consisting of two literals over `Fin n`. -/
abbrev TwoSATClause (n : ℕ) : Type := TwoSATLiteral n × TwoSATLiteral n
namespace TwoSATLiteral
/-- Negates a 2-SAT literal `(v, pol)` to `(v, !pol)`. -/
def neg {n : ℕ} (l : TwoSATLiteral n) : TwoSATLiteral n := (l.1, !l.2)

lemma neg_def {n : ℕ} (l : TwoSATLiteral n) : l.neg = (l.1, !l.2) := rfl

@[simp, grind =] lemma neg_fst {n : ℕ} (l : TwoSATLiteral n) : l.neg.1 = l.1 := rfl

@[simp, grind =] lemma neg_snd {n : ℕ} (l : TwoSATLiteral n) : l.neg.2 = !l.2 := rfl

@[simp, grind =] lemma neg_neg {n : ℕ} (l : TwoSATLiteral n) : l.neg.neg = l :=
  Prod.ext rfl (Bool.not_not l.2)
end TwoSATLiteral
namespace TwoSATClause
/-- Satisfaction of a 2-SAT clause `c` under truth assignment `τ : Fin n → Bool`. -/
def Satisfies {n : ℕ} (c : TwoSATClause n) (τ : Fin n → Bool) : Prop :=
  τ c.1.1 = c.1.2 ∨ τ c.2.1 = c.2.2

lemma satisfies_def {n : ℕ} (c : TwoSATClause n) (τ : Fin n → Bool) :
    c.Satisfies τ = (τ c.1.1 = c.1.2 ∨ τ c.2.1 = c.2.2) := rfl

@[simp, grind =] lemma satisfies_iff {n : ℕ} {c : TwoSATClause n} {τ : Fin n → Bool} :
    c.Satisfies τ ↔ τ c.1.1 = c.1.2 ∨ τ c.2.1 = c.2.2 := Iff.rfl

/-- Decidability of `TwoSATClause.Satisfies`. -/
instance instDecidableSatisfies {n : ℕ} (c : TwoSATClause n) (τ : Fin n → Bool) :
    Decidable (c.Satisfies τ) :=
  inferInstanceAs (Decidable (τ c.1.1 = c.1.2 ∨ τ c.2.1 = c.2.2))
end TwoSATClause

/-- A canonical instance of 2-SAT: a variable count `numVars` and a list of 2-literal clauses. -/
structure TwoSATInstance where
  /-- The number of Boolean variables in the instance. -/
  numVars : ℕ
  /-- The list of 2-literal clauses over `Fin numVars`. -/
  clauses : List (TwoSATClause numVars)
  deriving DecidableEq

/-- Extensionality for `TwoSATInstance`. -/
@[ext] theorem TwoSATInstance.ext {Φ₁ Φ₂ : TwoSATInstance}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl

namespace TwoSATInstance
/-- Satisfiability of a `TwoSATInstance`. -/
def IsSatisfiable (Φ : TwoSATInstance) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ

lemma isSatisfiable_def (Φ : TwoSATInstance) :
    Φ.IsSatisfiable = (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ) := rfl

@[simp, grind =] lemma isSatisfiable_iff {Φ : TwoSATInstance} :
    Φ.IsSatisfiable ↔ ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ := Iff.rfl

/-- Decidability of `TwoSATInstance.IsSatisfiable`. -/
instance instDecidableIsSatisfiable (Φ : TwoSATInstance) : Decidable Φ.IsSatisfiable :=
  inferInstanceAs (Decidable (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ))
end TwoSATInstance

/-- The canonical 2-SAT decision language over `TwoSATInstance`. -/
def twoSATLanguage : Set TwoSATInstance := {Φ | Φ.IsSatisfiable}

lemma twoSATLanguage_def : twoSATLanguage = {Φ : TwoSATInstance | Φ.IsSatisfiable} := rfl

@[simp, grind =] lemma mem_twoSATLanguage_iff {Φ : TwoSATInstance} :
    Φ ∈ twoSATLanguage ↔ Φ.IsSatisfiable := Iff.rfl

/-- Concrete satisfiable 2-SAT witness: `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁)`. -/
def satWitnessTwoSAT : TwoSATInstance :=
  ⟨2, [((⟨0, by omega⟩, true), (⟨1, by omega⟩, true)),
       ((⟨0, by omega⟩, false), (⟨1, by omega⟩, true))]⟩

/-- Concrete unsatisfiable 2-SAT witness: `(x₀ ∨ x₀) ∧ (¬x₀ ∨ ¬x₀)`. -/
def unsatWitnessTwoSAT : TwoSATInstance :=
  ⟨1, [((⟨0, by omega⟩, true), (⟨0, by omega⟩, true)),
       ((⟨0, by omega⟩, false), (⟨0, by omega⟩, false))]⟩

/-- `satWitnessTwoSAT` belongs to `twoSATLanguage`. -/
theorem satWitnessTwoSAT_mem : satWitnessTwoSAT ∈ twoSATLanguage :=
  ⟨fun _ ↦ true, fun c hc ↦ (List.mem_cons.mp hc).elim (fun h ↦ Or.inl (by subst h; rfl))
    fun hc' ↦ Or.inr (by rcases List.mem_singleton.mp hc' with rfl; rfl)⟩

/-- `unsatWitnessTwoSAT` does not belong to `twoSATLanguage`. -/
theorem unsatWitnessTwoSAT_not_mem : unsatWitnessTwoSAT ∉ twoSATLanguage := by
  rintro ⟨τ, hτ⟩
  have h1 := (TwoSATClause.satisfies_iff.mp (hτ _ (List.mem_cons_self ..))).elim id id
  have h2 := (TwoSATClause.satisfies_iff.mp
    (hτ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).elim id id
  exact Bool.noConfusion (h1.symm.trans h2)

/-- Non-vacuity: `twoSATLanguage` is nontrivial (contains both yes- and no-instances). -/
theorem exists_mem_and_not_mem_twoSATLanguage :
    ∃ Φ₁ Φ₂ : TwoSATInstance, Φ₁ ∈ twoSATLanguage ∧ Φ₂ ∉ twoSATLanguage :=
  ⟨satWitnessTwoSAT, unsatWitnessTwoSAT, satWitnessTwoSAT_mem, unsatWitnessTwoSAT_not_mem⟩

/-! ### Section 2: Aspvall--Plass--Tarjan Implication-Graph Reachability -/

/-- One-step implication edge in the implication graph of `Φ`: each clause `(l₁, l₂)` contributes
the contrapositive arcs `l₁.neg → l₂` and `l₂.neg → l₁`. -/
def impStep (Φ : TwoSATInstance) (a b : TwoSATLiteral Φ.numVars) : Prop :=
  ∃ c ∈ Φ.clauses, (a = c.1.neg ∧ b = c.2) ∨ (a = c.2.neg ∧ b = c.1)

lemma impStep_def (Φ : TwoSATInstance) (a b : TwoSATLiteral Φ.numVars) :
    impStep Φ a b =
      (∃ c ∈ Φ.clauses, (a = c.1.neg ∧ b = c.2) ∨ (a = c.2.neg ∧ b = c.1)) := rfl

@[simp, grind =] lemma impStep_iff {Φ : TwoSATInstance} {a b : TwoSATLiteral Φ.numVars} :
    impStep Φ a b ↔ ∃ c ∈ Φ.clauses, (a = c.1.neg ∧ b = c.2) ∨ (a = c.2.neg ∧ b = c.1) := Iff.rfl

/-- Decidability of `impStep Φ`. -/
instance instDecidableRelImpStep (Φ : TwoSATInstance) : DecidableRel (impStep Φ) := fun _ _ ↦
  decidable_of_iff (∃ c ∈ Φ.clauses, (_ = c.1.neg ∧ _ = c.2) ∨ (_ = c.2.neg ∧ _ = c.1))
    impStep_iff.symm

/-- Reflexive-transitive reachability in the implication graph of `Φ`. -/
def impReach (Φ : TwoSATInstance) (a b : TwoSATLiteral Φ.numVars) : Prop :=
  Relation.ReflTransGen (impStep Φ) a b

lemma impReach_def (Φ : TwoSATInstance) (a b : TwoSATLiteral Φ.numVars) :
    impReach Φ a b = Relation.ReflTransGen (impStep Φ) a b := rfl

@[simp, grind =] lemma impReach_iff {Φ : TwoSATInstance} {a b : TwoSATLiteral Φ.numVars} :
    impReach Φ a b ↔ Relation.ReflTransGen (impStep Φ) a b := Iff.rfl

/-- Skew-symmetry of single implication steps under literal negation. -/
theorem impStep.neg_symm {Φ : TwoSATInstance} {a b : TwoSATLiteral Φ.numVars}
    (h : impStep Φ a b) : impStep Φ b.neg a.neg := by
  rcases h with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨c, hc, Or.inr ⟨rfl, TwoSATLiteral.neg_neg c.1⟩⟩
  · exact ⟨c, hc, Or.inl ⟨rfl, TwoSATLiteral.neg_neg c.2⟩⟩

/-- Skew-symmetry of implication reachability under literal negation. -/
theorem impReach.neg_symm {Φ : TwoSATInstance} {a b : TwoSATLiteral Φ.numVars}
    (h : impReach Φ a b) : impReach Φ b.neg a.neg := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.neg_symm ih

/-- Truth preservation along a single implication step. -/
theorem impStep.eval {Φ : TwoSATInstance} {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) {a b : TwoSATLiteral Φ.numVars}
    (hab : impStep Φ a b) (ha : τ a.1 = a.2) : τ b.1 = b.2 := by
  have hbad : ∀ {x : Bool}, (!x) = x → False := fun {x} h ↦ by cases x <;> cases h
  rcases hab with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact (TwoSATClause.satisfies_iff.mp (hτ c hc)).elim
      (fun h1 ↦ (hbad (ha.symm.trans h1)).elim) id
  · exact (TwoSATClause.satisfies_iff.mp (hτ c hc)).elim
      id (fun h2 ↦ (hbad (ha.symm.trans h2)).elim)

/-- Truth preservation along any path in the implication graph. -/
theorem impReach.eval {Φ : TwoSATInstance} {τ : Fin Φ.numVars → Bool}
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) {a b : TwoSATLiteral Φ.numVars}
    (hab : impReach Φ a b) (ha : τ a.1 = a.2) : τ b.1 = b.2 := by
  induction hab with | refl => exact ha | tail _ hbc ih => exact hbc.eval hτ ih

private lemma reflTransGen_add_edge {α : Type*} {R : α → α → Prop} {p q a b : α}
    (h : Relation.ReflTransGen (fun x y ↦ R x y ∨ (x = p ∧ y = q)) a b) :
    Relation.ReflTransGen R a b ∨ (Relation.ReflTransGen R a p ∧ Relation.ReflTransGen R q b) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    rcases hbc with hR | ⟨rfl, rfl⟩
    · exact ih.elim (fun ha ↦ Or.inl (ha.tail hR)) fun ⟨hap, hqb⟩ ↦ Or.inr ⟨hap, hqb.tail hR⟩
    · exact ih.elim (fun hap ↦ Or.inr ⟨hap, Relation.ReflTransGen.refl⟩)
        fun ⟨hap, _⟩ ↦ Or.inr ⟨hap, Relation.ReflTransGen.refl⟩

private lemma noCycle_cons_unit {Φ : TwoSATInstance} (hnc : ∀ u : Fin Φ.numVars,
      ¬ (impReach Φ (u, true) (u, false) ∧ impReach Φ (u, false) (u, true)))
    {v : Fin Φ.numVars} (hnv : ¬ impReach Φ (v, true) (v, false)) (u : Fin Φ.numVars) :
    ¬ (impReach ⟨Φ.numVars, ((v, true), (v, true)) :: Φ.clauses⟩ (u, true) (u, false) ∧
       impReach ⟨Φ.numVars, ((v, true), (v, true)) :: Φ.clauses⟩ (u, false) (u, true)) := by
  have hdec {a b} (h : impReach ⟨Φ.numVars, ((v, true), (v, true)) :: Φ.clauses⟩ a b) :
      impReach Φ a b ∨ (impReach Φ a (v, false) ∧ impReach Φ (v, true) b) :=
    reflTransGen_add_edge (Relation.ReflTransGen.mono (fun _ _ ⟨c, hc, hxy⟩ ↦
      (List.mem_cons.mp hc).elim (fun heq ↦ Or.inr (by
        subst heq; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩))
        fun hc' ↦ Or.inl ⟨c, hc', hxy⟩) _ _ h)
  rintro ⟨h1, h2⟩
  rcases hdec h1 with h1' | ⟨_, h1b⟩ <;> rcases hdec h2 with h2' | ⟨h2a, h2b⟩
  · exact hnc u ⟨h1', h2'⟩
  · exact hnv (h2b.trans (h1'.trans h2a))
  · exact hnv (h1b.trans (h2'.trans (by assumption)))
  · exact hnv (h2b.trans (by assumption))

private lemma isSatisfiable_of_all_decided {Φ : TwoSATInstance} (hnc : ∀ u : Fin Φ.numVars,
      ¬ (impReach Φ (u, true) (u, false) ∧ impReach Φ (u, false) (u, true)))
    (hdec : ∀ u : Fin Φ.numVars,
      impReach Φ (u, true) (u, false) ∨ impReach Φ (u, false) (u, true)) :
    Φ.IsSatisfiable := by
  classical
  let τ : Fin Φ.numVars → Bool := fun u ↦ decide (impReach Φ (u, false) (u, true))
  have hforce : ∀ l : TwoSATLiteral Φ.numVars, τ l.1 ≠ l.2 → impReach Φ l l.neg := by
    intro ⟨u, b⟩ hne; cases b
    · simpa [τ, TwoSATLiteral.neg] using hne
    · exact (hdec u).elim id fun h ↦ absurd h (by simpa [τ] using hne)
  refine ⟨τ, fun c hc ↦ ?_⟩; by_contra hunsat
  simp only [TwoSATClause.satisfies_iff, not_or] at hunsat
  have h1 := hforce c.1 hunsat.1
  have hback := Relation.ReflTransGen.head ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
    ((hforce c.2 hunsat.2).trans (Relation.ReflTransGen.single ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩))
  rcases hc1 : c.1 with ⟨v, b⟩; cases b
  · simp only [hc1, TwoSATLiteral.neg, Bool.not_false] at h1 hback; exact hnc v ⟨hback, h1⟩
  · simp only [hc1, TwoSATLiteral.neg, Bool.not_true] at h1 hback; exact hnc v ⟨h1, hback⟩

/-- **Aspvall--Plass--Tarjan characterization of 2-SAT**: `Φ` is satisfiable iff no variable `v`
admits directed paths both from `(v, true)` to `(v, false)` and from `(v, false)` to `(v, true)`
in the implication graph. -/
theorem isSatisfiable_iff_no_contradictory_cycle (Φ : TwoSATInstance) :
    Φ.IsSatisfiable ↔ ∀ v : Fin Φ.numVars,
      ¬ (impReach Φ (v, true) (v, false) ∧ impReach Φ (v, false) (v, true)) := by
  refine ⟨fun ⟨τ, hτ⟩ v ⟨h1, h2⟩ ↦ ?_, fun hnc ↦ ?_⟩
  · cases hv : τ v
    · exact Bool.noConfusion ((h2.eval hτ hv).symm.trans hv)
    · exact Bool.noConfusion ((h1.eval hτ hv).symm.trans hv)
  · classical
    let und (Ψ : TwoSATInstance) : Finset (Fin Ψ.numVars) := Finset.univ.filter fun u ↦
      ¬ (impReach Ψ (u, true) (u, false) ∨ impReach Ψ (u, false) (u, true))
    have haux : ∀ (k : ℕ) (Ψ : TwoSATInstance), (und Ψ).card ≤ k → (∀ u : Fin Ψ.numVars,
        ¬ (impReach Ψ (u, true) (u, false) ∧ impReach Ψ (u, false) (u, true))) →
        Ψ.IsSatisfiable := by
      intro k; induction k with
      | zero =>
        intro Ψ hk hncΨ; refine isSatisfiable_of_all_decided hncΨ fun u ↦ ?_; by_contra h
        exact Finset.notMem_empty u ((Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)) ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
      | succ k ih =>
        intro Ψ hk hncΨ
        by_cases hall : ∀ u : Fin Ψ.numVars,
            impReach Ψ (u, true) (u, false) ∨ impReach Ψ (u, false) (u, true)
        · exact isSatisfiable_of_all_decided hncΨ hall
        · push Not at hall; rcases hall with ⟨v, hv⟩
          let Ψ' : TwoSATInstance := ⟨Ψ.numVars, ((v, true), (v, true)) :: Ψ.clauses⟩
          have hmono : ∀ a b, impReach Ψ a b → impReach Ψ' a b := fun a b h ↦
            Relation.ReflTransGen.mono
              (fun _ _ ⟨c, hc, hxy⟩ ↦ ⟨c, List.mem_cons_of_mem _ hc, hxy⟩) a b h
          have hssub : und Ψ' ⊂ und Ψ := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, not_or.mpr hv⟩, fun hm ↦
                (Finset.mem_filter.mp hm).2 (Or.inr (Relation.ReflTransGen.single
                  ⟨((v, true), (v, true)), List.mem_cons_self .., Or.inl ⟨rfl, rfl⟩⟩))⟩
            · exact fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun h ↦
                (Finset.mem_filter.mp hu).2 (h.imp (hmono _ _) (hmono _ _))⟩
          obtain ⟨τ, hτ⟩ := ih Ψ' (by have := Finset.card_lt_card hssub; omega)
            (noCycle_cons_unit hncΨ hv.1)
          exact ⟨τ, fun c hc ↦ hτ c (List.mem_cons_of_mem _ hc)⟩
    exact haux (und Φ).card Φ le_rfl hnc

/-! ### Section 3: Prefix-Free Unary Encoding and Polynomial-Time Token Extraction -/

/-- Canonical prefix-free bit-string encoding of `Φ : TwoSATInstance`: `numVars` in unary
(`1^k 0`) followed by four unary tokens per clause (variable index and `0`/`1` polarity bit). -/
def encodeTwoSAT (Φ : TwoSATInstance) : List Bool :=
  encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
    encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
    encodeUnaryNat c.2.1.val ++ encodeUnaryNat (cond c.2.2 1 0)

lemma encodeTwoSAT_def (Φ : TwoSATInstance) :
    encodeTwoSAT Φ = encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
      encodeUnaryNat c.1.1.val ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.val ++ encodeUnaryNat (cond c.2.2 1 0) := rfl

/-- The number of variables of `Φ` is bounded by the bit-length of `encodeTwoSAT Φ`. -/
theorem le_length_encodeTwoSAT (Φ : TwoSATInstance) :
    Φ.numVars ≤ (encodeTwoSAT Φ).length := by simp [encodeTwoSAT]; omega

private def twoSATClauseRow {n : ℕ} (c : TwoSATClause n) : List ℕ :=
  [c.1.1.val, cond c.1.2 1 0, c.2.1.val, cond c.2.2 1 0]

private def twoSATTokens (Φ : TwoSATInstance) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap twoSATClauseRow

private lemma encodeTwoSAT_eq_flatMap_tokens (Φ : TwoSATInstance) :
    encodeTwoSAT Φ = (twoSATTokens Φ).flatMap encodeUnaryNat := by
  rw [encodeTwoSAT_def, twoSATTokens, List.flatMap_cons, List.flatMap_assoc]
  congr 1; exact List.flatMap_congr fun _ _ ↦ by simp [twoSATClauseRow, List.append_assoc]

private lemma filterMap_false_flatMap_unary : ∀ ts : List ℕ,
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length
  | [] => by simp [unaryUnit_zero]
  | k :: ts => by
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append, hrep,
      filterMap_false_flatMap_unary ts, List.length_cons, unaryUnit_succ]; rfl

private lemma filterMap_false_encodeTwoSAT (Φ : TwoSATInstance) :
    (encodeTwoSAT Φ).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit (1 + 4 * Φ.clauses.length) := by
  rw [encodeTwoSAT_eq_flatMap_tokens, filterMap_false_flatMap_unary]
  congr 1; simp [twoSATTokens, twoSATClauseRow, List.length_flatMap, List.map_const',
    List.sum_replicate, Nat.add_comm, Nat.mul_comm]

/-- The bit-length of `encodeTwoSAT Φ` is at least `1 + 4 * Φ.clauses.length`. -/
theorem le_length_encodeTwoSAT_clauses (Φ : TwoSATInstance) :
    1 + 4 * Φ.clauses.length ≤ (encodeTwoSAT Φ).length := by
  rw [← length_unaryUnit (1 + 4 * Φ.clauses.length), ← filterMap_false_encodeTwoSAT Φ]
  exact List.length_filterMap_le _ _

private lemma flatMap_four_getD {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 4) :
    ∀ (L : List α) (j r : ℕ), r < 4 →
      (L.flatMap f).getD (4 * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0
  | [], _, _, _ => by simp
  | a :: _, 0, r, hr => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD, Nat.mul_zero, Nat.zero_add,
      List.getElem?_append_left (by rw [hf]; omega)]
    simp [List.getD_eq_getElem?_getD]
  | a :: as, j' + 1, r, hr => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hf]; omega),
      show 4 * (j' + 1) + r - (f a).length = 4 * j' + r by rw [hf]; omega,
      ← List.getD_eq_getElem?_getD, flatMap_four_getD f hf as j' r hr]; rfl

private lemma nthUnaryToken_encodeTwoSAT (Φ : TwoSATInstance) (r : ℕ) :
    nthUnaryToken (encodeTwoSAT Φ) r = (twoSATTokens Φ).getD r 0 := by
  rw [encodeTwoSAT_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]

private lemma decide_cond_one_zero (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

private lemma clauseToken_eq_map_getD (Φ : TwoSATInstance) (j r : ℕ) (hr : r < 4) :
    nthUnaryToken (encodeTwoSAT Φ) (4 * j + (r + 1)) =
      (Φ.clauses[j]?.map fun c ↦ (twoSATClauseRow c).getD r 0).getD 0 := by
  rw [show 4 * j + (r + 1) = (4 * j + r) + 1 by omega, nthUnaryToken_encodeTwoSAT,
    twoSATTokens, List.getD_cons_succ, flatMap_four_getD _ (fun _ ↦ rfl) Φ.clauses j r hr]

/-- `encodeTwoSAT` is injective on `TwoSATInstance`. -/
theorem encodeTwoSAT_injective : Function.Injective encodeTwoSAT := by
  intro ⟨n₁, cs₁⟩ ⟨n₂, cs₂⟩ heq
  have hn : n₁ = n₂ := by
    simpa [nthUnaryToken_encodeTwoSAT, twoSATTokens] using congrArg (fun s ↦ nthUnaryToken s 0) heq
  subst hn; congr 1
  have hlen : cs₁.length = cs₂.length := by
    have h := congrArg (fun s ↦ (s.filterMap fun b ↦ if b then none else some ()).length) heq
    rw [filterMap_false_encodeTwoSAT, filterMap_false_encodeTwoSAT,
      length_unaryUnit, length_unaryUnit] at h; dsimp only at h; omega
  refine List.ext_getElem hlen fun j hj1 hj2 ↦ ?_
  have hrow (r : ℕ) (hr : r < 4) :
      (twoSATClauseRow (cs₁[j]'hj1)).getD r 0 = (twoSATClauseRow (cs₂[j]'hj2)).getD r 0 := by
    simpa [clauseToken_eq_map_getD _ j r hr, List.getElem?_eq_getElem hj1,
      List.getElem?_eq_getElem hj2] using congrArg (fun s ↦ nthUnaryToken s (4 * j + (r + 1))) heq
  have hp (b₁ b₂ : Bool) (h : (cond b₁ 1 0 : ℕ) = cond b₂ 1 0) : b₁ = b₂ := by
    simpa [decide_cond_one_zero] using congrArg (fun x ↦ decide (x = 1)) h
  exact Prod.ext (Prod.ext (Fin.ext (hrow 0 (by omega))) (hp _ _ (hrow 1 (by omega))))
    (Prod.ext (Fin.ext (hrow 2 (by omega))) (hp _ _ (hrow 3 (by omega))))

private abbrev CIP {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop := ComputableInPolyTime ea eb f

private abbrev encΦN := encodeProdList encodeTwoSAT unaryUnit

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] : CIP (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] : CIP (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : CIP ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea unaryUnit (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea unaryUnit (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma peq {f g : α → ℕ} (hf : CIP ea unaryUnit f) (hg : CIP ea unaryUnit g) :
    CIP ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CIP ea id f)
    (hg : CIP ea unaryUnit g) : CIP ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Viewing `encodeTwoSAT Φ` directly as a bit-string is computable in polynomial time. -/
theorem twoSAT_encode_id :
    ComputableInPolyTime encodeTwoSAT (id : List Bool → List Bool) encodeTwoSAT :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `Φ.numVars` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numVars_twoSAT :
    ComputableInPolyTime encodeTwoSAT unaryUnit (fun Φ ↦ Φ.numVars) :=
  ((twoSAT_encode_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq
    fun Φ ↦ nthUnaryToken_encodeTwoSAT Φ 0

/-- Extracting `Φ.clauses.length` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numClauses_twoSAT :
    ComputableInPolyTime encodeTwoSAT unaryUnit (fun Φ ↦ Φ.clauses.length) := by
  have htok : CIP encodeTwoSAT unaryUnit (fun Φ ↦ 1 + 4 * Φ.clauses.length) :=
    (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
      fun Φ ↦ (filterMap_false_encodeTwoSAT Φ).symm
  exact (((htok.prodMk (pconst 1)).comp computableInPolyTime_sub_unary).prodMk (pconst 4)).comp
    computableInPolyTime_div_unary |>.of_eq fun _ ↦ by simp only [Function.comp_apply]; omega

private lemma computableInPolyTime_clauseToken_twoSAT (off : ℕ) :
    CIP encΦN unaryUnit (fun p ↦ nthUnaryToken (encodeTwoSAT p.1) (4 * p.2 + off)) :=
  ((pfst.comp twoSAT_encode_id).prodMk
    (padd (pmul (pconst 4) psnd) (pconst off))).comp computableInPolyTime_nthUnaryToken

namespace TwoSATInstance
/-- Variable index of the first literal of clause `j` in `Φ` (`0` if `j` is out of bounds). -/
def clauseLit1Var (Φ : TwoSATInstance) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.1.1.val).getD 0

/-- Polarity bit of the first literal of clause `j` in `Φ` (`false` if `j` is out of bounds). -/
def clauseLit1Pol (Φ : TwoSATInstance) (j : ℕ) : Bool := (Φ.clauses[j]?.map (·.1.2)).getD false

/-- Variable index of the second literal of clause `j` in `Φ` (`0` if `j` is out of bounds). -/
def clauseLit2Var (Φ : TwoSATInstance) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.1.val).getD 0

/-- Polarity bit of the second literal of clause `j` in `Φ` (`false` if `j` is out of bounds). -/
def clauseLit2Pol (Φ : TwoSATInstance) (j : ℕ) : Bool := (Φ.clauses[j]?.map (·.2.2)).getD false

lemma clauseLit1Var_def (Φ : TwoSATInstance) (j : ℕ) :
    Φ.clauseLit1Var j = (Φ.clauses[j]?.map fun c ↦ c.1.1.val).getD 0 := rfl

lemma clauseLit1Pol_def (Φ : TwoSATInstance) (j : ℕ) :
    Φ.clauseLit1Pol j = (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false := rfl

lemma clauseLit2Var_def (Φ : TwoSATInstance) (j : ℕ) :
    Φ.clauseLit2Var j = (Φ.clauses[j]?.map fun c ↦ c.2.1.val).getD 0 := rfl

lemma clauseLit2Pol_def (Φ : TwoSATInstance) (j : ℕ) :
    Φ.clauseLit2Pol j = (Φ.clauses[j]?.map fun c ↦ c.2.2).getD false := rfl

@[simp, grind =] lemma clauseLit1Var_of_lt {Φ : TwoSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : Φ.clauseLit1Var j = (Φ.clauses[j]'hj).1.1.val := by
  simp [clauseLit1Var, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma clauseLit1Pol_of_lt {Φ : TwoSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : Φ.clauseLit1Pol j = (Φ.clauses[j]'hj).1.2 := by
  simp [clauseLit1Pol, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma clauseLit2Var_of_lt {Φ : TwoSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : Φ.clauseLit2Var j = (Φ.clauses[j]'hj).2.1.val := by
  simp [clauseLit2Var, List.getElem?_eq_getElem hj]

@[simp, grind =] lemma clauseLit2Pol_of_lt {Φ : TwoSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : Φ.clauseLit2Pol j = (Φ.clauses[j]'hj).2.2 := by
  simp [clauseLit2Pol, List.getElem?_eq_getElem hj]
end TwoSATInstance

private lemma poly_twoSATVar (r : ℕ) (hr : r < 4) (f : TwoSATInstance → ℕ → ℕ)
    (hf : ∀ Φ j, f Φ j = (Φ.clauses[j]?.map fun c ↦ (twoSATClauseRow c).getD r 0).getD 0) :
    CIP encΦN unaryUnit (fun p ↦ f p.1 p.2) :=
  (computableInPolyTime_clauseToken_twoSAT (r + 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [hf, clauseToken_eq_map_getD Φ j r hr]

private lemma poly_twoSATPol (r : ℕ) (hr : r < 4) (f : TwoSATInstance → ℕ → Bool)
    (hf : ∀ Φ j, f Φ j = decide ((Φ.clauses[j]?.map fun c ↦
      (twoSATClauseRow c).getD r 0).getD 0 = 1)) :
    CIP encΦN encodeBool (fun p ↦ f p.1 p.2) :=
  (peq (computableInPolyTime_clauseToken_twoSAT (r + 1)) (pconst 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    dsimp only; rw [hf, clauseToken_eq_map_getD Φ j r hr]

/-- Extracting `TwoSATInstance.clauseLit1Var` is computable in polynomial time. -/
theorem computableInPolyTime_twoSATClauseLit1Var :
    ComputableInPolyTime (encodeProdList encodeTwoSAT unaryUnit) unaryUnit
      (fun p ↦ p.1.clauseLit1Var p.2) :=
  poly_twoSATVar 0 (by omega) TwoSATInstance.clauseLit1Var fun _ _ ↦ rfl

/-- Extracting `TwoSATInstance.clauseLit1Pol` is computable in polynomial time. -/
theorem computableInPolyTime_twoSATClauseLit1Pol :
    ComputableInPolyTime (encodeProdList encodeTwoSAT unaryUnit) encodeBool
      (fun p ↦ p.1.clauseLit1Pol p.2) :=
  poly_twoSATPol 1 (by omega) TwoSATInstance.clauseLit1Pol fun Φ j ↦ by
    rw [TwoSATInstance.clauseLit1Pol_def]
    cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

/-- Extracting `TwoSATInstance.clauseLit2Var` is computable in polynomial time. -/
theorem computableInPolyTime_twoSATClauseLit2Var :
    ComputableInPolyTime (encodeProdList encodeTwoSAT unaryUnit) unaryUnit
      (fun p ↦ p.1.clauseLit2Var p.2) :=
  poly_twoSATVar 2 (by omega) TwoSATInstance.clauseLit2Var fun _ _ ↦ rfl

/-- Extracting `TwoSATInstance.clauseLit2Pol` is computable in polynomial time. -/
theorem computableInPolyTime_twoSATClauseLit2Pol :
    ComputableInPolyTime (encodeProdList encodeTwoSAT unaryUnit) encodeBool
      (fun p ↦ p.1.clauseLit2Pol p.2) :=
  poly_twoSATPol 3 (by omega) TwoSATInstance.clauseLit2Pol fun Φ j ↦ by
    rw [TwoSATInstance.clauseLit2Pol_def]
    cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

/-! ### Section 4: Implication-Matrix Reachability, `twoSATLanguage_inP`, and Solver -/

private def idxToLit (n i : ℕ) (hi : i < 2 * n) : TwoSATLiteral n :=
  (⟨i / 2, by omega⟩, decide (i % 2 = 1))

private def litToIdx {n : ℕ} (l : TwoSATLiteral n) : ℕ := 2 * l.1.val + if l.2 then 1 else 0

private lemma litToIdx_lt {n : ℕ} (l : TwoSATLiteral n) : litToIdx l < 2 * n := by
  have := l.1.isLt; cases h : l.2 <;> simp [litToIdx, h]; omega

private lemma litToIdx_neg {n : ℕ} (l : TwoSATLiteral n) :
    litToIdx l.neg = 2 * l.1.val + if l.2 then 0 else 1 := by
  cases h : l.2 <;> simp [litToIdx, TwoSATLiteral.neg, h]

private lemma litToIdx_eq {n : ℕ} (l : TwoSATLiteral n) :
    litToIdx l = 2 * l.1.val + if l.2 then 1 else 0 := rfl

private lemma idxToLit_litToIdx {n : ℕ} (l : TwoSATLiteral n) :
    idxToLit n (litToIdx l) (litToIdx_lt l) = l := by
  rcases l with ⟨⟨v, hv⟩, b⟩; cases b
  · exact Prod.ext (Fin.ext (by simp [idxToLit, litToIdx])) (by simp [idxToLit, litToIdx])
  · exact Prod.ext (Fin.ext (by simp [idxToLit, litToIdx]; omega)) (by simp [idxToLit, litToIdx])

private lemma litToIdx_idxToLit {n i : ℕ} (hi : i < 2 * n) : litToIdx (idxToLit n i hi) = i := by
  dsimp only [litToIdx, idxToLit]; by_cases h : i % 2 = 1 <;> simp [h] <;> omega

private lemma idxToLit_var {n v : ℕ} (hv : v < n) (b : Bool)
    (hb : 2 * v + cond b 1 0 < 2 * n) :
    idxToLit n (2 * v + cond b 1 0) hb = (⟨v, hv⟩, b) := by
  cases b
  · exact Prod.ext (Fin.ext (by simp [idxToLit]))
      (by simp [idxToLit, show (2 * v) % 2 = 0 by omega])
  · exact Prod.ext (Fin.ext (by simp [idxToLit]; omega))
      (by simp [idxToLit, show (2 * v + 1) % 2 = 1 by omega])

private def flipIdx (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

private lemma flipIdx_lt {n i : ℕ} (hi : i < 2 * n) : flipIdx i < 2 * n := by
  dsimp only [flipIdx]; split_ifs <;> omega

private lemma idxToLit_flipIdx {n i : ℕ} (hi : i < 2 * n) :
    idxToLit n (flipIdx i) (flipIdx_lt hi) = (idxToLit n i hi).neg := by
  dsimp only [idxToLit, flipIdx, TwoSATLiteral.neg]; split_ifs with h
  · exact Prod.ext (Fin.ext (by simp; omega))
      (by simp [show (i + 1) % 2 = 1 by omega, show i % 2 ≠ 1 by omega])
  · exact Prod.ext (Fin.ext (by simp; omega))
      (by simp [show i % 2 = 1 by omega, show (i - 1) % 2 = 0 by omega])

private lemma flipIdx_flipIdx (i : ℕ) : flipIdx (flipIdx i) = i := by
  dsimp only [flipIdx]; split_ifs with h1 h2 <;> omega

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma getD_matrix {m a b : ℕ} (f : ℕ → ℕ → Bool) (ha : a < m) (hb : b < m) :
    ((List.range m).flatMap fun i ↦ (List.range m).map fun j ↦ f i j).getD (a * m + b) false =
      f a b := by
  rw [List.getD_eq_getElem?_getD,
    getElem?_flatMap_const (m := m) (fun _ ↦ by simp) (List.range m) a b hb]; simp [ha, hb]

private lemma length_matrix (m : ℕ) (f : ℕ → ℕ → Bool) :
    ((List.range m).flatMap fun i ↦ (List.range m).map fun j ↦ f i j).length = m * m := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

private lemma finset_sup_bool_eq_true_iff {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ w ∈ s, f w = true := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hfw⟩ ↦ le_antisymm (Bool.le_true _) (hfw ▸ Finset.le_sup hw)⟩
  by_contra! hc
  have hle : s.sup f ≤ false := Finset.sup_le fun w hw ↦
    Bool.eq_false_iff.mpr (fun hfw ↦ hc w hw hfw) ▸ le_rfl
  rw [h] at hle; exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)

/-- Boolean adjacency indicator for the implication graph of `Φ` on literal indices `a, b`. -/
def twoSATImpEdgeBool (Φ : TwoSATInstance) (a b : ℕ) : Bool :=
  (List.range Φ.clauses.length).any fun j ↦
    let v1 := Φ.clauseLit1Var j; let p1 := Φ.clauseLit1Pol j
    let v2 := Φ.clauseLit2Var j; let p2 := Φ.clauseLit2Pol j
    let l1neg := 2 * v1 + (if p1 then 0 else 1); let l1pos := 2 * v1 + (if p1 then 1 else 0)
    let l2neg := 2 * v2 + (if p2 then 0 else 1); let l2pos := 2 * v2 + (if p2 then 1 else 0)
    (decide (a = l1neg) && decide (b = l2pos)) || (decide (a = l2neg) && decide (b = l1pos))

private lemma impEdgeBool_eq_true_iff (Φ : TwoSATInstance) {a b : ℕ} (ha : a < 2 * Φ.numVars)
    (hb : b < 2 * Φ.numVars) : twoSATImpEdgeBool Φ a b = true ↔
      impStep Φ (idxToLit Φ.numVars a ha) (idxToLit Φ.numVars b hb) := by
  simp only [twoSATImpEdgeBool, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, impStep_iff]; constructor
  · rintro ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> refine ⟨Φ.clauses[j]'hj, List.getElem_mem hj, ?_⟩
    · exact Or.inl ⟨by simp [hj, ← litToIdx_neg, idxToLit_litToIdx],
        by simp [hj, ← litToIdx_eq, idxToLit_litToIdx]⟩
    · exact Or.inr ⟨by simp [hj, ← litToIdx_neg, idxToLit_litToIdx],
        by simp [hj, ← litToIdx_eq, idxToLit_litToIdx]⟩
  · rintro ⟨c, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    · refine ⟨j, hj, Or.inl ⟨?_, ?_⟩⟩
      · simpa [hj] using litToIdx_idxToLit ha ▸ litToIdx_neg _ ▸ congrArg litToIdx h1
      · simpa [hj] using litToIdx_idxToLit hb ▸ litToIdx_eq _ ▸ congrArg litToIdx h2
    · refine ⟨j, hj, Or.inr ⟨?_, ?_⟩⟩
      · simpa [hj] using litToIdx_idxToLit ha ▸ litToIdx_neg _ ▸ congrArg litToIdx h1
      · simpa [hj] using litToIdx_idxToLit hb ▸ litToIdx_eq _ ▸ congrArg litToIdx h2

/-- Initial reflexive-plus-edge `(2 * Φ.numVars) × (2 * Φ.numVars)` matrix for `reachMatrix`. -/
def twoSATReachInit (Φ : TwoSATInstance) : List Bool :=
  (List.range (2 * Φ.numVars)).flatMap fun a ↦
    (List.range (2 * Φ.numVars)).map fun b ↦ decide (a = b) || twoSATImpEdgeBool Φ a b

/-- Single Boolean matrix-squaring step for `reachMatrix`. -/
def twoSATReachStep (p : (TwoSATInstance × ℕ) × List Bool) : List Bool :=
  let n2 := 2 * p.1.1.numVars; let M := p.2
  (List.range n2).flatMap fun a ↦ (List.range n2).map fun b ↦
    (List.range n2).any fun k ↦ M.getD (a * n2 + k) false && M.getD (k * n2 + b) false

/-- Row-major `(2 * Φ.numVars) × (2 * Φ.numVars)` Boolean reachability matrix of `Φ`. -/
def reachMatrix (Φ : TwoSATInstance) : List Bool :=
  iterUnary twoSATReachStep twoSATReachInit Φ Φ.numVars

lemma reachMatrix_def (Φ : TwoSATInstance) :
    reachMatrix Φ = iterUnary twoSATReachStep twoSATReachInit Φ Φ.numVars := rfl

private lemma length_iterReach (Φ : TwoSATInstance) (r : ℕ) :
    (iterUnary twoSATReachStep twoSATReachInit Φ r).length = (2 * Φ.numVars) * (2 * Φ.numVars) := by
  cases r with
  | zero => rw [iterUnary_zero, twoSATReachInit]; exact length_matrix (2 * Φ.numVars) _
  | succ _ => rw [iterUnary_succ, twoSATReachStep]; exact length_matrix (2 * Φ.numVars) _

private lemma getD_iterReach_eq_savitchDec (Φ : TwoSATInstance) (r a b : ℕ)
    (ha : a < 2 * Φ.numVars) (hb : b < 2 * Φ.numVars) :
    (iterUnary twoSATReachStep twoSATReachInit Φ r).getD (a * (2 * Φ.numVars) + b) false =
      Relation.savitchDec (impStep Φ) r (idxToLit Φ.numVars a ha) (idxToLit Φ.numVars b hb) := by
  induction r generalizing a b with
  | zero =>
    rw [iterUnary_zero, twoSATReachInit, getD_matrix _ ha hb, Relation.savitchDec_zero,
      Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, impEdgeBool_eq_true_iff Φ ha hb]
    exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by subst h; rfl)) Or.inr, fun h ↦ h.elim
      (fun heq ↦ Or.inl (by simpa [litToIdx_idxToLit] using congrArg litToIdx heq)) Or.inr⟩
  | succ r ih =>
    rw [iterUnary_succ, twoSATReachStep, getD_matrix _ ha hb, Relation.savitchDec_succ,
      Bool.eq_iff_iff, finset_sup_bool_eq_true_iff]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk, h1, h2⟩ ↦
        ⟨idxToLit Φ.numVars k hk, by rw [← ih a k ha hk, ← ih k b hk hb]; exact ⟨h1, h2⟩⟩,
      fun ⟨w, h1, h2⟩ ↦ ⟨litToIdx w, litToIdx_lt w, by
        rw [ih a (litToIdx w) ha (litToIdx_lt w), ih (litToIdx w) b (litToIdx_lt w) hb,
          idxToLit_litToIdx w]; exact ⟨h1, h2⟩⟩⟩

private lemma getD_reachMatrix_eq_true_iff (Φ : TwoSATInstance) {a b : ℕ}
    (ha : a < 2 * Φ.numVars) (hb : b < 2 * Φ.numVars) :
    (reachMatrix Φ).getD (a * (2 * Φ.numVars) + b) false = true ↔
      impReach Φ (idxToLit Φ.numVars a ha) (idxToLit Φ.numVars b hb) := by
  rw [reachMatrix_def, getD_iterReach_eq_savitchDec Φ Φ.numVars a b ha hb,
    Relation.savitchDec_eq_true_iff]
  let rec h2n : ∀ n : ℕ, 2 * n ≤ 2 ^ n + 1
    | 0 => by decide
    | 1 => by decide
    | n + 2 => by
      have ih := h2n (n + 1); have hpow := Nat.one_le_two_pow (n := n)
      rw [Nat.pow_succ] at ih; rw [Nat.pow_succ, Nat.pow_succ]; omega
  exact Relation.savitchReach_iff_reflTransGen_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [Nat.mul_comm]; exact h2n Φ.numVars) _ _

private lemma reachVar_iff (Φ : TwoSATInstance) {v : ℕ} (hv : v < Φ.numVars) (b : Bool) :
    (reachMatrix Φ).getD ((2 * v + if b then 1 else 0) * (2 * Φ.numVars) +
      (2 * v + if b then 0 else 1)) false = true ↔
      impReach Φ (⟨v, hv⟩, b) (⟨v, hv⟩, !b) := by
  have hv0 : 2 * v < 2 * Φ.numVars := by omega
  have hv1 : 2 * v + 1 < 2 * Φ.numVars := by omega
  have h0 := idxToLit_var hv false hv0; have h1 := idxToLit_var hv true hv1
  simp only [Bool.cond_false, Bool.cond_true, Nat.add_zero] at h0 h1
  cases b
  · simpa [h0, h1] using getD_reachMatrix_eq_true_iff Φ hv0 hv1
  · simpa [h0, h1] using getD_reachMatrix_eq_true_iff Φ hv1 hv0

/-- Deterministic polynomial-time 2-SAT decider: computes `reachMatrix Φ` and checks that no
variable `v < Φ.numVars` admits both `(v, true) ⇝ (v, false)` and `(v, false) ⇝ (v, true)`. -/
def decTwoSAT (Φ : TwoSATInstance) : Bool :=
  let M := reachMatrix Φ; let n2 := 2 * Φ.numVars
  (List.range Φ.numVars).all fun v ↦
    !(M.getD ((2 * v + 1) * n2 + 2 * v) false && M.getD (2 * v * n2 + (2 * v + 1)) false)

lemma decTwoSAT_def (Φ : TwoSATInstance) : decTwoSAT Φ = (let M := reachMatrix Φ
    let n2 := 2 * Φ.numVars; (List.range Φ.numVars).all fun v ↦
      !(M.getD ((2 * v + 1) * n2 + 2 * v) false && M.getD (2 * v * n2 + (2 * v + 1)) false)) := rfl

/-- Soundness and completeness of `decTwoSAT`: `decTwoSAT Φ = true` iff `Φ ∈ twoSATLanguage`. -/
theorem decTwoSAT_eq_true_iff (Φ : TwoSATInstance) :
    decTwoSAT Φ = true ↔ Φ ∈ twoSATLanguage := by
  rw [mem_twoSATLanguage_iff, isSatisfiable_iff_no_contradictory_cycle, decTwoSAT_def]
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff]
  constructor
  · intro h ⟨v, hv⟩ ⟨h1, h2⟩
    rcases h v hv with hf | hf
    · exact Bool.noConfusion (hf.symm.trans ((reachVar_iff Φ hv true).mpr h1))
    · exact Bool.noConfusion (hf.symm.trans ((reachVar_iff Φ hv false).mpr h2))
  · intro hnc v hv
    by_cases h1 : (reachMatrix Φ).getD ((2 * v + 1) * (2 * Φ.numVars) + 2 * v) false = true
    · exact Or.inr (Bool.eq_false_iff.mpr fun h2 ↦
        hnc ⟨v, hv⟩ ⟨(reachVar_iff Φ hv true).mp h1, (reachVar_iff Φ hv false).mp h2⟩)
    · exact Or.inl (Bool.eq_false_iff.mpr h1)

private abbrev TS0 := (TwoSATInstance × ℕ) × List Bool

private abbrev TS1 := TS0 × ℕ

private abbrev TS2 := TS1 × ℕ

private abbrev TS3 := TS2 × ℕ

private def tsEnc0 := encodeProdList encΦN (id : List Bool → List Bool)

private def tsEnc1 := encodeProdList tsEnc0 unaryUnit

private def tsEnc2 := encodeProdList tsEnc1 unaryUnit

private def tsEnc3 := encodeProdList tsEnc2 unaryUnit

private lemma poly_twoNumVars : CIP encodeTwoSAT unaryUnit (fun Φ ↦ 2 * Φ.numVars) :=
  pmul (pconst 2) computableInPolyTime_numVars_twoSAT

private lemma poly_ts0_n2 : CIP tsEnc0 unaryUnit (fun p : TS0 ↦ 2 * p.1.1.numVars) :=
  (pfst.comp pfst).comp poly_twoNumVars

private lemma poly_ts1_n2 : CIP tsEnc1 unaryUnit (fun q : TS1 ↦ 2 * q.1.1.1.numVars) :=
  pfst.comp poly_ts0_n2

private lemma poly_ts2_n2 : CIP tsEnc2 unaryUnit (fun q : TS2 ↦ 2 * q.1.1.1.1.numVars) :=
  pfst.comp poly_ts1_n2

private lemma poly_ts3_n2 : CIP tsEnc3 unaryUnit (fun q : TS3 ↦ 2 * q.1.1.1.1.1.numVars) :=
  pfst.comp poly_ts2_n2

private lemma length_le_four_sq (Φ : TwoSATInstance) (L : List Bool)
    (hL : L.length = (2 * Φ.numVars) * (2 * Φ.numVars)) :
    L.length ≤ (Polynomial.C 4 * Polynomial.X ^ 2).eval (encodeTwoSAT Φ).length := by
  rw [hL]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hlen := le_length_encodeTwoSAT Φ; have hmul := Nat.mul_le_mul hlen hlen; nlinarith

private lemma computableInPolyTime_impEdgeBool :
    CIP (encodeProdList encΦN unaryUnit) encodeBool
      (fun r : (TwoSATInstance × ℕ) × ℕ ↦ twoSATImpEdgeBool r.1.1 r.1.2 r.2) := by
  let encJ := encodeProdList (encodeProdList encΦN unaryUnit) unaryUnit
  let hΦj : CIP encJ encΦN (fun s : ((TwoSATInstance × ℕ) × ℕ) × ℕ ↦ (s.1.1.1, s.2)) :=
    (pfst.comp (pfst.comp pfst)).prodMk psnd
  let ha : CIP encJ unaryUnit (fun s : ((TwoSATInstance × ℕ) × ℕ) × ℕ ↦ s.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  let hb : CIP encJ unaryUnit (fun s : ((TwoSATInstance × ℕ) × ℕ) × ℕ ↦ s.1.2) := pfst.comp psnd
  let code {f : _ → ℕ} {g : _ → Bool} (hf : CIP encJ unaryUnit f) (hg : CIP encJ encodeBool g)
      (a b : ℕ) := padd (pmul (pconst 2) hf) (ComputableInPolyTime.ite hg (pconst a) (pconst b))
  let v1 := hΦj.comp computableInPolyTime_twoSATClauseLit1Var
  let p1 := hΦj.comp computableInPolyTime_twoSATClauseLit1Pol
  let v2 := hΦj.comp computableInPolyTime_twoSATClauseLit2Var
  let p2 := hΦj.comp computableInPolyTime_twoSATClauseLit2Pol
  exact ((pfst.comp pfst).comp computableInPolyTime_numClauses_twoSAT).exists_lt
    (((peq ha (code v1 p1 0 1)).and (peq hb (code v2 p2 1 0))).or
      ((peq ha (code v2 p2 0 1)).and (peq hb (code v1 p1 1 0))))

private lemma computableInPolyTime_reachMatrix :
    CIP encodeTwoSAT (id : List Bool → List Bool) reachMatrix := by
  have hinitRow : CIP encΦN (id : List Bool → List Bool)
      (fun q : TwoSATInstance × ℕ ↦ (List.range (2 * q.1.numVars)).map fun b ↦
        decide (q.2 = b) || twoSATImpEdgeBool q.1 q.2 b) :=
    (pfst.comp poly_twoNumVars).build_bool_list
      ((peq (pfst.comp psnd) psnd).or computableInPolyTime_impEdgeBool)
  let hM3 : CIP tsEnc3 id (fun q : TS3 ↦ q.1.1.1.2) := pfst.comp (pfst.comp (pfst.comp psnd))
  have hstep : CIP tsEnc0 (id : List Bool → List Bool) twoSATReachStep :=
    poly_ts0_n2.build_flatMap_bool (poly_ts1_n2.build_bool_list (poly_ts2_n2.exists_lt
      ((pgetD hM3 (padd (pmul (pfst.comp (pfst.comp psnd)) poly_ts3_n2) psnd)).and
        (pgetD hM3 (padd (pmul psnd poly_ts3_n2) (pfst.comp psnd))))))
  exact computableInPolyTime_numVars_twoSAT.iterate_unary
    (poly_twoNumVars.build_flatMap_bool hinitRow) hstep (Polynomial.C 4 * Polynomial.X ^ 2)
    fun Φ j _ ↦ length_le_four_sq Φ _ (length_iterReach Φ j)

/-- `decTwoSAT` is computable in deterministic polynomial time from `encodeTwoSAT` to
`encodeBool`. -/
theorem computableInPolyTime_decTwoSAT :
    ComputableInPolyTime encodeTwoSAT encodeBool decTwoSAT := by
  let enc := encodeProdList encodeTwoSAT unaryUnit
  have hM := (pfst (ea := encodeTwoSAT) (eb := unaryUnit)).comp computableInPolyTime_reachMatrix
  have hn2 := pmul (pconst (ea := enc) 2) (pfst.comp computableInPolyTime_numVars_twoSAT)
  have hv2 := pmul (pconst 2) (psnd (ea := encodeTwoSAT) (eb := unaryUnit))
  exact computableInPolyTime_numVars_twoSAT.forall_lt
    ((pgetD hM (padd (pmul (padd hv2 (pconst 1)) hn2) hv2)).and
      (pgetD hM (padd (pmul hv2 hn2) (padd hv2 (pconst 1))))).not

/-- **2-SAT is in P**: `twoSATLanguage` belongs to `InP encodeTwoSAT`. -/
theorem twoSATLanguage_inP : InP encodeTwoSAT twoSATLanguage :=
  inP_iff.mpr ⟨decTwoSAT, fun Φ ↦ (decTwoSAT_eq_true_iff Φ).symm, computableInPolyTime_decTwoSAT⟩

/-- `twoSATLanguage` belongs to `InNP encodeTwoSAT`. -/
theorem twoSATLanguage_inNP : InNP encodeTwoSAT twoSATLanguage := twoSATLanguage_inP.inNP

/-- Single unit-implication closure step for the constructive polynomial-time 2-SAT solver. -/
def twoSATSolveStep (p : (TwoSATInstance × ℕ) × List Bool) : List Bool :=
  let n2 := 2 * p.1.1.numVars; let k := p.1.2; let M := p.2
  let t := M.getD ((2 * k + 1) * n2 + 2 * k) false
  let f := M.getD (2 * k * n2 + (2 * k + 1)) false
  (List.range n2).flatMap fun a ↦ (List.range n2).map fun b ↦
    if t || f then M.getD (a * n2 + b) false
    else M.getD (a * n2 + b) false ||
      (M.getD (a * n2 + 2 * k) false && M.getD ((2 * k + 1) * n2 + b) false)

/-- Iteratively completed implication reachability matrix for `solveTwoSAT`. -/
def twoSATSolveMatrix (Φ : TwoSATInstance) : List Bool :=
  iterUnary twoSATSolveStep reachMatrix Φ Φ.numVars

/-- Constructive deterministic polynomial-time 2-SAT solver returning a `List Bool` truth
assignment of length `Φ.numVars`. -/
def solveTwoSAT (Φ : TwoSATInstance) : List Bool :=
  let M := twoSATSolveMatrix Φ; let n2 := 2 * Φ.numVars
  (List.range Φ.numVars).map fun v ↦ M.getD (2 * v * n2 + (2 * v + 1)) false

lemma solveTwoSAT_def (Φ : TwoSATInstance) : solveTwoSAT Φ = (let M := twoSATSolveMatrix Φ
    let n2 := 2 * Φ.numVars
    (List.range Φ.numVars).map fun v ↦ M.getD (2 * v * n2 + (2 * v + 1)) false) := rfl

/-- The assignment list produced by `solveTwoSAT Φ` always has length `Φ.numVars`. -/
@[simp, grind =] theorem length_solveTwoSAT (Φ : TwoSATInstance) :
    (solveTwoSAT Φ).length = Φ.numVars := by rw [solveTwoSAT_def]; simp

private lemma length_iterSolve (Φ : TwoSATInstance) (k : ℕ) :
    (iterUnary twoSATSolveStep reachMatrix Φ k).length = (2 * Φ.numVars) * (2 * Φ.numVars) := by
  cases k with
  | zero => rw [iterUnary_zero, reachMatrix_def]; exact length_iterReach Φ Φ.numVars
  | succ _ => rw [iterUnary_succ, twoSATSolveStep]; exact length_matrix (2 * Φ.numVars) _

private def matAt (n : ℕ) (M : List Bool) (a b : ℕ) : Bool := M.getD (a * (2 * n) + b) false

private structure ValidReachMat (Φ : TwoSATInstance) (k : ℕ) (M : List Bool) : Prop where
  refl : ∀ a < 2 * Φ.numVars, matAt Φ.numVars M a a = true
  trans : ∀ a < 2 * Φ.numVars, ∀ b < 2 * Φ.numVars, ∀ c < 2 * Φ.numVars,
    matAt Φ.numVars M a b = true → matAt Φ.numVars M b c = true → matAt Φ.numVars M a c = true
  skew : ∀ a < 2 * Φ.numVars, ∀ b < 2 * Φ.numVars,
    matAt Φ.numVars M a b = matAt Φ.numVars M (flipIdx b) (flipIdx a)
  contains_imp : ∀ a < 2 * Φ.numVars, ∀ b < 2 * Φ.numVars,
    twoSATImpEdgeBool Φ a b = true → matAt Φ.numVars M a b = true
  no_cycle : ∀ v < Φ.numVars, ¬ (matAt Φ.numVars M (2 * v + 1) (2 * v) = true ∧
    matAt Φ.numVars M (2 * v) (2 * v + 1) = true)
  decided_lt : ∀ v < k, matAt Φ.numVars M (2 * v + 1) (2 * v) = true ∨
    matAt Φ.numVars M (2 * v) (2 * v + 1) = true

private lemma validReachMat_zero {Φ : TwoSATInstance} (hsat : Φ.IsSatisfiable) :
    ValidReachMat Φ 0 (reachMatrix Φ) where
  refl a ha := (getD_reachMatrix_eq_true_iff Φ ha ha).mpr Relation.ReflTransGen.refl
  trans a ha b hb c hc hab hbc := (getD_reachMatrix_eq_true_iff Φ ha hc).mpr
    (((getD_reachMatrix_eq_true_iff Φ ha hb).mp hab).trans
      ((getD_reachMatrix_eq_true_iff Φ hb hc).mp hbc))
  skew a ha b hb := Bool.eq_iff_iff.mpr <| by
    rw [matAt, matAt, getD_reachMatrix_eq_true_iff Φ ha hb,
      getD_reachMatrix_eq_true_iff Φ (flipIdx_lt hb) (flipIdx_lt ha),
      idxToLit_flipIdx hb, idxToLit_flipIdx ha]
    exact ⟨fun h ↦ h.neg_symm, fun h ↦ by simpa using h.neg_symm⟩
  contains_imp a ha b hb hed := (getD_reachMatrix_eq_true_iff Φ ha hb).mpr
    (Relation.ReflTransGen.single ((impEdgeBool_eq_true_iff Φ ha hb).mp hed))
  no_cycle v hv := fun ⟨h1, h2⟩ ↦ (isSatisfiable_iff_no_contradictory_cycle Φ).mp hsat ⟨v, hv⟩
    ⟨(reachVar_iff Φ hv true).mp h1, (reachVar_iff Φ hv false).mp h2⟩
  decided_lt v hv := (Nat.not_lt_zero v hv).elim

private lemma validReachMat_succ {Φ : TwoSATInstance} {k : ℕ} (hk : k < Φ.numVars)
    {M : List Bool} (hM : ValidReachMat Φ k M) :
    ValidReachMat Φ (k + 1) (twoSATSolveStep ((Φ, k), M)) := by
  let n2 := 2 * Φ.numVars; let t := matAt Φ.numVars M (2 * k + 1) (2 * k)
  let f := matAt Φ.numVars M (2 * k) (2 * k + 1)
  have hk0 : 2 * k < n2 := by omega
  have hk1 : 2 * k + 1 < n2 := by omega
  have hget {a b : ℕ} (ha : a < n2) (hb : b < n2) :
      matAt Φ.numVars (twoSATSolveStep ((Φ, k), M)) a b = if t || f then matAt Φ.numVars M a b
        else matAt Φ.numVars M a b || (matAt Φ.numVars M a (2 * k) &&
          matAt Φ.numVars M (2 * k + 1) b) := getD_matrix _ ha hb
  cases htfv : t || f
  · have htF : t = false := (Bool.or_eq_false_iff.mp htfv).1
    have hgetF {a b : ℕ} (ha : a < n2) (hb : b < n2) :
        matAt Φ.numVars (twoSATSolveStep ((Φ, k), M)) a b = (matAt Φ.numVars M a b ||
          (matAt Φ.numVars M a (2 * k) && matAt Φ.numVars M (2 * k + 1) b)) :=
      (hget ha hb).trans (by rw [htfv]; rfl)
    refine ⟨fun a ha ↦ by rw [hgetF ha ha, hM.refl a ha]; rfl,
      fun a ha b hb c hc hab hbc ↦ ?_, fun a ha b hb ↦ ?_,
      fun a ha b hb hed ↦ by rw [hgetF ha hb, hM.contains_imp a ha b hb hed]; rfl,
      fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [hgetF ha hb, hgetF hb hc, hgetF ha hc, Bool.or_eq_true, Bool.and_eq_true]
        at hab hbc ⊢
      rcases hab with hab | ⟨hak, hkb⟩ <;> rcases hbc with hbc | ⟨hbk, hkc⟩
      · exact Or.inl (hM.trans a ha b hb c hc hab hbc)
      · exact Or.inr ⟨hM.trans a ha b hb (2 * k) hk0 hab hbk, hkc⟩
      · exact Or.inr ⟨hak, hM.trans (2 * k + 1) hk1 b hb c hc hkb hbc⟩
      · exact Or.inr ⟨hak, hkc⟩
    · rw [hgetF ha hb, hgetF (flipIdx_lt hb) (flipIdx_lt ha), hM.skew a ha b hb,
        show matAt Φ.numVars M (flipIdx b) (2 * k) = matAt Φ.numVars M (2 * k + 1) b by
          simpa [show flipIdx (2 * k) = 2 * k + 1 by simp [flipIdx], flipIdx_flipIdx] using
            hM.skew (flipIdx b) (flipIdx_lt hb) (2 * k) hk0,
        show matAt Φ.numVars M (2 * k + 1) (flipIdx a) = matAt Φ.numVars M a (2 * k) by
          simpa [show flipIdx (2 * k + 1) = 2 * k by simp [flipIdx, show (2*k+1) % 2 = 1 by omega],
            flipIdx_flipIdx] using hM.skew (2 * k + 1) hk1 (flipIdx a) (flipIdx_lt ha),
        Bool.and_comm]
    · have hv0 : 2 * v < n2 := by omega
      have hv1 : 2 * v + 1 < n2 := by omega
      have hbad {x : ℕ} (hx : x < n2) (hA : matAt Φ.numVars M (2 * k + 1) x = true)
          (hB : matAt Φ.numVars M x (2 * k) = true) : False :=
        Bool.noConfusion (htF.symm.trans (hM.trans _ hk1 _ hx _ hk0 hA hB))
      rw [hgetF hv1 hv0, hgetF hv0 hv1]; simp only [Bool.or_eq_true, Bool.and_eq_true]
      rintro ⟨h1 | ⟨_, h1b⟩, h2 | ⟨h2a, h2b⟩⟩
      · exact hM.no_cycle v hv ⟨h1, h2⟩
      · exact hbad hv1 h2b (hM.trans _ hv1 _ hv0 _ hk0 h1 h2a)
      · exact hbad hv0 h1b (hM.trans _ hv0 _ hv1 _ hk0 h2 (by assumption))
      · exact hbad hv1 h2b (by assumption)
    · rw [hgetF (by omega) (by omega), hgetF (by omega) (by omega)]
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      exact (Nat.lt_succ_iff_lt_or_eq.mp hv).elim
        (fun hlt ↦ (hM.decided_lt v hlt).elim (Or.inl ∘ Or.inl) (Or.inr ∘ Or.inl))
        fun heqv ↦ Or.inr (Or.inr ⟨heqv ▸ hM.refl (2 * v) (by omega),
          heqv ▸ hM.refl (2 * v + 1) (by omega)⟩)
  · have heq {a b : ℕ} (ha : a < n2) (hb : b < n2) :
        matAt Φ.numVars (twoSATSolveStep ((Φ, k), M)) a b = matAt Φ.numVars M a b :=
      (hget ha hb).trans (by rw [htfv]; rfl)
    refine ⟨fun a ha ↦ (heq ha ha).trans (hM.refl a ha),
      fun a ha b hb c hc hab hbc ↦ (heq ha hc).trans
        (hM.trans a ha b hb c hc ((heq ha hb).symm.trans hab) ((heq hb hc).symm.trans hbc)),
      fun a ha b hb ↦ (heq ha hb).trans ((hM.skew a ha b hb).trans
        (heq (flipIdx_lt hb) (flipIdx_lt ha)).symm),
      fun a ha b hb hed ↦ (heq ha hb).trans (hM.contains_imp a ha b hb hed),
      fun v hv ⟨h1, h2⟩ ↦ hM.no_cycle v hv
        ⟨(heq (by omega) (by omega)).symm.trans h1, (heq (by omega) (by omega)).symm.trans h2⟩,
      fun v hv ↦ (by
        rw [heq (by omega) (by omega), heq (by omega) (by omega)]
        exact (Nat.lt_succ_iff_lt_or_eq.mp hv).elim (hM.decided_lt v)
          fun heqv ↦ heqv ▸ (Bool.or_eq_true _ _ |>.mp htfv))⟩

private lemma validReachMat_solveMatrix {Φ : TwoSATInstance} (hsat : Φ.IsSatisfiable) :
    ValidReachMat Φ Φ.numVars (twoSATSolveMatrix Φ) := by
  suffices h : ∀ k ≤ Φ.numVars, ValidReachMat Φ k (iterUnary twoSATSolveStep reachMatrix Φ k) from
    h Φ.numVars le_rfl
  intro k hk; induction k with
  | zero => rw [iterUnary_zero]; exact validReachMat_zero hsat
  | succ k ih => rw [iterUnary_succ]; exact validReachMat_succ (by omega) (ih (by omega))

/-- Completeness of `solveTwoSAT`: whenever `Φ` is satisfiable, the assignment extracted from
`solveTwoSAT Φ` satisfies every clause of `Φ`. -/
theorem solveTwoSAT_satisfies_of_isSatisfiable {Φ : TwoSATInstance} (hsat : Φ.IsSatisfiable) :
    ∀ c ∈ Φ.clauses, c.Satisfies (fun v ↦ (solveTwoSAT Φ).getD v.val false) := by
  have hM := validReachMat_solveMatrix hsat; let M := twoSATSolveMatrix Φ
  let τ : Fin Φ.numVars → Bool := fun v ↦ (solveTwoSAT Φ).getD v.val false
  have hτ : ∀ v : Fin Φ.numVars, τ v = matAt Φ.numVars M (2 * v.val) (2 * v.val + 1) := fun v ↦ by
    dsimp only [τ, matAt]; rw [solveTwoSAT_def, List.getD_eq_getElem?_getD, List.getElem?_map]
    simp [M]
  have hforce : ∀ l : TwoSATLiteral Φ.numVars, τ l.1 ≠ l.2 →
      matAt Φ.numVars M (litToIdx l) (litToIdx l.neg) = true := fun ⟨v, b⟩ hne ↦ by
    cases b
    · simpa [litToIdx, TwoSATLiteral.neg, matAt, hτ v] using hne
    · have hF : matAt Φ.numVars M (2 * v.val) (2 * v.val + 1) = false := by simpa [hτ v] using hne
      exact (hM.decided_lt v.val v.isLt).elim
        (fun hT ↦ by simpa [litToIdx, TwoSATLiteral.neg, matAt] using hT)
        fun hT ↦ absurd (hF.symm.trans hT) (by decide)
  have himp {l₁ l₂ : TwoSATLiteral Φ.numVars} (h : impStep Φ l₁ l₂) :
      matAt Φ.numVars M (litToIdx l₁) (litToIdx l₂) = true := hM.contains_imp _ (litToIdx_lt _)
    _ (litToIdx_lt _) (by rwa [impEdgeBool_eq_true_iff Φ (litToIdx_lt _) (litToIdx_lt _),
      idxToLit_litToIdx, idxToLit_litToIdx])
  intro c hc; by_contra hunsat; simp only [TwoSATClause.satisfies_iff, not_or] at hunsat
  have h1 := hforce c.1 hunsat.1
  have hback := hM.trans _ (litToIdx_lt _) _ (litToIdx_lt _) _ (litToIdx_lt _)
    (himp ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩) (hM.trans _ (litToIdx_lt _) _ (litToIdx_lt _) _
      (litToIdx_lt _) (hforce c.2 hunsat.2) (himp ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩))
  cases hb : c.1.2 <;> simp only [TwoSATLiteral.neg, litToIdx, hb, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] at h1 hback
  · exact hM.no_cycle c.1.1.val c.1.1.isLt ⟨hback, h1⟩
  · exact hM.no_cycle c.1.1.val c.1.1.isLt ⟨h1, hback⟩

/-- `Φ` is satisfiable iff `solveTwoSAT Φ` satisfies all clauses of `Φ`. -/
theorem isSatisfiable_iff_solveTwoSAT (Φ : TwoSATInstance) : Φ.IsSatisfiable ↔
    ∀ c ∈ Φ.clauses, c.Satisfies (fun v ↦ (solveTwoSAT Φ).getD v.val false) :=
  ⟨solveTwoSAT_satisfies_of_isSatisfiable, fun h ↦ ⟨_, h⟩⟩

/-- The constructive 2-SAT solver `solveTwoSAT` is computable in polynomial time. -/
theorem computableInPolyTime_solveTwoSAT :
    ComputableInPolyTime encodeTwoSAT (id : List Bool → List Bool) solveTwoSAT := by
  let hM2 : CIP tsEnc2 id (fun q : TS2 ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  let hk2 := pmul (pconst (ea := tsEnc2) 2) (pfst.comp (pfst.comp (pfst.comp psnd)))
  let ha2 : CIP tsEnc2 unaryUnit (fun q : TS2 ↦ q.1.2) := pfst.comp psnd
  let hMab := pgetD hM2 (padd (pmul ha2 poly_ts2_n2) psnd)
  have hstep : CIP tsEnc0 (id : List Bool → List Bool) twoSATSolveStep :=
    poly_ts0_n2.build_flatMap_bool (poly_ts1_n2.build_bool_list (ComputableInPolyTime.ite
      ((pgetD hM2 (padd (pmul (padd hk2 (pconst 1)) poly_ts2_n2) hk2)).or
        (pgetD hM2 (padd (pmul hk2 poly_ts2_n2) (padd hk2 (pconst 1)))))
      hMab (hMab.or ((pgetD hM2 (padd (pmul ha2 poly_ts2_n2) hk2)).and
        (pgetD hM2 (padd (pmul (padd hk2 (pconst 1)) poly_ts2_n2) psnd))))))
  have hMV := (pfst (ea := encodeTwoSAT) (eb := unaryUnit)).comp
    (computableInPolyTime_numVars_twoSAT.iterate_unary computableInPolyTime_reachMatrix hstep
      (Polynomial.C 4 * Polynomial.X ^ 2) fun Φ j _ ↦ length_le_four_sq Φ _ (length_iterSolve Φ j))
  have hv2 := pmul (pconst 2) (psnd (ea := encodeTwoSAT) (eb := unaryUnit))
  exact (computableInPolyTime_numVars_twoSAT.build_bool_list (pgetD hMV (padd (pmul hv2
    ((pfst (ea := encodeTwoSAT) (eb := unaryUnit)).comp poly_twoNumVars))
    (padd hv2 (pconst 1))))).of_eq fun _ ↦ rfl

end Computability
