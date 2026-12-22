module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.SymmDiff
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Basic

/-!
# Resolution Over Linear Equations Modulo Two and Simple Parity Reductions

This module develops the propositional proof system `Res[⊕]` (resolution over linear equations
modulo `2`, introduced by Itsykson and Sokolov) together with simple parity reductions (`≤^⊕`)
between conjunctive normal form (CNF) formulas, under standard Lean axioms.

Lines in `Res[⊕]` are *linear clauses*, i.e., finite disjunctions of `𝔽₂`-linear equations
`⊕_{v ∈ S} x_v = b`. Derivations from a hypothesis set `Γ` proceed by two sound inference rules:
1. **Semantic linear weakening**: from a linear clause `C`, infer any linear clause `D` that holds
   under every Boolean assignment satisfying `C`.
2. **Linear resolution**: from `C₁` and `C₂` and a variable set `S`, infer `D₁ ++ D₂` whenever
   every equation of `C₁` is `⊕_{v ∈ S} x_v = 0` or lies in `D₁` and every equation of `C₂` is
   `⊕_{v ∈ S} x_v = 1` or lies in `D₂`.

We prove soundness of `Res[⊕]`, functorial pullback of derivations along `𝔽₂`-linear variable maps,
zero-overhead pruning of tautological hypotheses, a `(2 k - 2)`-step derivation of the `𝔽₂`-sum of
`k ≥ 1` unit equations, and quantitative closure of `Res[⊕]` refutations under simple parity
reductions: if `F` over `n` variables reduces to `G` with `m'` clauses via a simple parity
reduction and `G` admits an `s`-step `Res[⊕]` refutation, then `F` admits a `(2 n m' + s)`-step
`Res[⊕]` refutation.

## Main definitions

* `PaperLib.ProofComplexity.parityBool`: `𝔽₂` parity of a Boolean assignment over a finite set of
  variables.
* `PaperLib.ProofComplexity.LinearEq`, `PaperLib.ProofComplexity.LinearClause`: `𝔽₂`-linear
  equations and linear clauses (disjunctions of linear equations).
* `PaperLib.ProofComplexity.pullbackVars`, `PaperLib.ProofComplexity.LinearClause.pullback`:
  functorial pullback of linear equations and linear clauses along `𝔽₂`-linear maps.
* `PaperLib.ProofComplexity.ResXorStep`, `PaperLib.ProofComplexity.ResXorDeriv`,
  `PaperLib.ProofComplexity.ResXorRefutable`: step-counted `Res[⊕]` derivations and refutations.
* `PaperLib.ProofComplexity.SimpleParityReduction`: simple parity reductions `F ≤^⊕ G` between CNF
  formulas.

## Main results

* `PaperLib.ProofComplexity.parityBool_symmDiff`: `𝔽₂` parity over a symmetric difference of finite
  sets equals the Boolean exclusive-or of the individual parities.
* `PaperLib.ProofComplexity.ResXorDeriv.sound`,
  `PaperLib.ProofComplexity.not_satisfiable_of_resXorRefutable`: soundness of `Res[⊕]`.
* `PaperLib.ProofComplexity.ResXorDeriv.pullback`: functoriality of `Res[⊕]` derivations under
  `𝔽₂`-linear variable substitutions.
* `PaperLib.ProofComplexity.ResXorDeriv.pruneTautologies`: elimination of tautological hypotheses
  with no increase in step count.
* `PaperLib.ProofComplexity.resXorRefutable_of_simpleParityReduction`: closure of `Res[⊕]` under
  simple parity reductions with step bound `2 * Fintype.card V * G.length + s`.

## References

* D. Itsykson and D. Sokolov, *Resolution over linear equations modulo two*, Annals of Pure and
  Applied Logic **171** (2020), no. 1, 102722, `doi:10.1016/j.apal.2019.102722`.
* J. Krajíček, *Proof Complexity*, Encyclopedia of Mathematics and its Applications, vol. 170,
  Cambridge University Press, 2019, ISBN 978-1-108-49942-2.
* Hanlin Ren, Yichuan Wang, Yan Zhong, *Hardness of Range Avoidance and Proof Complexity
  Generators from Demi-Bits*, arXiv:2511.14061 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace ProofComplexity

open scoped symmDiff

section LinearClauses

variable {V W : Type*}

/-- Parity over `𝔽₂` of a Boolean assignment `σ : V → Bool` restricted to a finite set `S`:
evaluates to `true` iff `S` contains an odd number of variables `v` with `σ v = true`. -/
def parityBool (S : Finset V) (σ : V → Bool) : Bool :=
  decide (Odd (S.filter fun v ↦ σ v = true).card)

/-- Parity on the empty variable set is `false` (`0` in `𝔽₂`). -/
@[simp]
theorem parityBool_empty (σ : V → Bool) : parityBool (∅ : Finset V) σ = false := by
  simp [parityBool]

/-- Parity on a singleton `{v}` equals `σ v`. -/
@[simp]
theorem parityBool_singleton (v : V) (σ : V → Bool) : parityBool {v} σ = σ v := by
  cases h : σ v <;> simp [parityBool, Finset.filter_singleton, h]

/-- Parity on the symmetric difference `S ∆ T` equals the exclusive-or of the parities on `S`
and `T`. -/
theorem parityBool_symmDiff [DecidableEq V] (S T : Finset V) (σ : V → Bool) :
    parityBool (S ∆ T) σ = xor (parityBool S σ) (parityBool T σ) := by
  unfold parityBool
  let A := S.filter fun v ↦ σ v = true
  let B := T.filter fun v ↦ σ v = true
  have hfilt : (S ∆ T).filter (fun v ↦ σ v = true) = A ∆ B := by
    ext x
    simp only [A, B, Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hfilt]
  change decide (Odd (A ∆ B).card) = xor (decide (Odd A.card)) (decide (Odd B.card))
  have hcard : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
    have h1 : A ∆ B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
    have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
    have hc1 : (A ∆ B).card = (A \ B).card + (B \ A).card := by
      rw [h1, Finset.card_union_of_disjoint hdisj]
    have hcA : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
    have hcB : (B \ A).card + (A ∩ B).card = B.card := by
      rw [Finset.inter_comm]
      exact Finset.card_sdiff_add_card_inter B A
    omega
  by_cases hA : Odd A.card <;> by_cases hB : Odd B.card
  · rcases hA with ⟨kA, hkA⟩
    rcases hB with ⟨kB, hkB⟩
    have hA' : Odd A.card := ⟨kA, hkA⟩
    have hB' : Odd B.card := ⟨kB, hkB⟩
    have hEven : ¬ Odd (A ∆ B).card := by
      rintro ⟨k, hk⟩
      omega
    simp [hA', hB', hEven]
  · rcases hA with ⟨kA, hkA⟩
    have hA' : Odd A.card := ⟨kA, hkA⟩
    obtain ⟨kB, hkB⟩ := Nat.not_odd_iff_even.1 hB
    have hOdd : Odd (A ∆ B).card := ⟨kA + kB - (A ∩ B).card, by omega⟩
    simp [hA', hB, hOdd]
  · obtain ⟨kA, hkA⟩ := Nat.not_odd_iff_even.1 hA
    rcases hB with ⟨kB, hkB⟩
    have hB' : Odd B.card := ⟨kB, hkB⟩
    have hOdd : Odd (A ∆ B).card := ⟨kA + kB - (A ∩ B).card, by omega⟩
    simp [hA, hB', hOdd]
  · obtain ⟨kA, hkA⟩ := Nat.not_odd_iff_even.1 hA
    obtain ⟨kB, hkB⟩ := Nat.not_odd_iff_even.1 hB
    have hEven : ¬ Odd (A ∆ B).card := by
      rintro ⟨k, hk⟩
      omega
    simp [hA, hB, hEven]

/-- An `𝔽₂`-linear equation `⊕_{v ∈ vars} x_v = rhs` over Boolean variables `V`. -/
@[ext]
structure LinearEq (V : Type*) where
  /-- The finite support of variables summed modulo `2`. -/
  vars : Finset V
  /-- The target parity in `{false, true}`. -/
  rhs : Bool
  deriving DecidableEq

/-- Evaluates a linear equation `e` under a Boolean assignment `σ : V → Bool`. -/
@[expose] def LinearEq.eval (e : LinearEq V) (σ : V → Bool) : Bool :=
  parityBool e.vars σ == e.rhs

/-- Equation satisfaction characterization. -/
@[simp]
theorem LinearEq.eval_eq_true_iff (e : LinearEq V) (σ : V → Bool) :
    e.eval σ = true ↔ parityBool e.vars σ = e.rhs := by
  simp [LinearEq.eval]

/-- Embeds a propositional literal `(v, b)` (`x_v = b`) as a single-variable linear equation. -/
@[expose] def LinearEq.ofLiteral (l : V × Bool) : LinearEq V :=
  ⟨{l.1}, l.2⟩

/-- The support of `LinearEq.ofLiteral l` is `{l.1}`. -/
@[simp]
theorem LinearEq.ofLiteral_vars (l : V × Bool) : (LinearEq.ofLiteral l).vars = {l.1} := rfl

/-- The target parity of `LinearEq.ofLiteral l` is `l.2`. -/
@[simp]
theorem LinearEq.ofLiteral_rhs (l : V × Bool) : (LinearEq.ofLiteral l).rhs = l.2 := rfl

/-- Evaluation of `LinearEq.ofLiteral` matches literal satisfaction `σ l.1 = l.2`. -/
@[simp]
theorem LinearEq.eval_ofLiteral (l : V × Bool) (σ : V → Bool) :
    (LinearEq.ofLiteral l).eval σ = (σ l.1 == l.2) := by
  simp [LinearEq.ofLiteral, LinearEq.eval]

/-- Sums two `𝔽₂`-linear equations via symmetric difference of supports and `xor` of right-hand
sides. -/
@[expose] def LinearEq.xorSum [DecidableEq V] (e₁ e₂ : LinearEq V) : LinearEq V :=
  ⟨e₁.vars ∆ e₂.vars, xor e₁.rhs e₂.rhs⟩

/-- Support of a summed linear equation. -/
@[simp]
theorem LinearEq.xorSum_vars [DecidableEq V] (e₁ e₂ : LinearEq V) :
    (e₁.xorSum e₂).vars = e₁.vars ∆ e₂.vars := rfl

/-- Right-hand side of a summed linear equation. -/
@[simp]
theorem LinearEq.xorSum_rhs [DecidableEq V] (e₁ e₂ : LinearEq V) :
    (e₁.xorSum e₂).rhs = xor e₁.rhs e₂.rhs := rfl

/-- A **linear clause** in `Res[⊕]` is a finite disjunction of `𝔽₂`-linear equations. -/
abbrev LinearClause (V : Type*) : Type _ := List (LinearEq V)

/-- Evaluates a linear clause disjunctively under an assignment `σ : V → Bool`. -/
@[expose] def LinearClause.eval (C : LinearClause V) (σ : V → Bool) : Bool :=
  C.any fun e ↦ e.eval σ

/-- The empty linear clause `[]` (`⊥`) always evaluates to `false`. -/
@[simp]
theorem LinearClause.eval_nil (σ : V → Bool) : LinearClause.eval ([] : LinearClause V) σ = false :=
  by rfl

/-- Cons evaluation of a linear clause. -/
@[simp]
theorem LinearClause.eval_cons (e : LinearEq V) (C : LinearClause V) (σ : V → Bool) :
    LinearClause.eval (e :: C) σ = (e.eval σ || LinearClause.eval C σ) :=
  by rfl

/-- Append evaluation of linear clauses. -/
@[simp]
theorem LinearClause.eval_append (C₁ C₂ : LinearClause V) (σ : V → Bool) :
    LinearClause.eval (C₁ ++ C₂) σ = (LinearClause.eval C₁ σ || LinearClause.eval C₂ σ) :=
  List.any_append

/-- Quantifier characterization of linear clause satisfaction. -/
theorem LinearClause.eval_eq_true_iff (C : LinearClause V) (σ : V → Bool) :
    LinearClause.eval C σ = true ↔ ∃ e ∈ C, parityBool e.vars σ = e.rhs := by
  simp [LinearClause.eval]

/-- A linear clause `C` is a tautology if it holds under every assignment `σ : V → Bool`. -/
@[expose] def LinearClause.IsTautology (C : LinearClause V) : Prop :=
  ∀ σ : V → Bool, LinearClause.eval C σ = true

/-- Semantic linear implication: `C` semantically entails `D` over all Boolean assignments. -/
@[expose] def LinearClause.SemImplies (C D : LinearClause V) : Prop :=
  ∀ σ : V → Bool, LinearClause.eval C σ = true → LinearClause.eval D σ = true

/-- Embeds a propositional CNF clause `List (V × Bool)` into `LinearClause V`. -/
@[expose] def LinearClause.ofCNFClause (c : List (V × Bool)) : LinearClause V :=
  c.map LinearEq.ofLiteral

/-- Embedding the empty CNF clause yields the empty linear clause. -/
@[simp]
theorem LinearClause.ofCNFClause_nil :
    LinearClause.ofCNFClause ([] : List (V × Bool)) = [] := rfl

/-- Embedding a nonempty CNF clause maps the head literal to a linear equation. -/
@[simp]
theorem LinearClause.ofCNFClause_cons (l : V × Bool) (c : List (V × Bool)) :
    LinearClause.ofCNFClause (l :: c) = LinearEq.ofLiteral l :: LinearClause.ofCNFClause c := rfl

/-- Embedding preserves clause concatenation. -/
@[simp]
theorem LinearClause.ofCNFClause_append (c₁ c₂ : List (V × Bool)) :
    LinearClause.ofCNFClause (c₁ ++ c₂) =
      LinearClause.ofCNFClause c₁ ++ LinearClause.ofCNFClause c₂ :=
  List.map_append

/-- Evaluates a propositional CNF clause `List (V × Bool)` disjunctively. -/
@[expose] def evalCNFClause (c : List (V × Bool)) (σ : V → Bool) : Bool :=
  c.any fun l ↦ σ l.1 == l.2

/-- The empty CNF clause evaluates to `false`. -/
@[simp]
theorem evalCNFClause_nil (σ : V → Bool) :
    evalCNFClause ([] : List (V × Bool)) σ = false := rfl

/-- Evaluation of a nonempty CNF clause. -/
@[simp]
theorem evalCNFClause_cons (l : V × Bool) (c : List (V × Bool)) (σ : V → Bool) :
    evalCNFClause (l :: c) σ = ((σ l.1 == l.2) || evalCNFClause c σ) := rfl

/-- Quantifier characterization of CNF clause satisfaction. -/
theorem evalCNFClause_eq_true_iff (c : List (V × Bool)) (σ : V → Bool) :
    evalCNFClause c σ = true ↔ ∃ l ∈ c, σ l.1 = l.2 := by
  simp [evalCNFClause]

/-- Relabeling variables in a CNF clause commutes with evaluation. -/
@[simp]
theorem evalCNFClause_map (f : V → W) (c : List (V × Bool)) (σ : W → Bool) :
    evalCNFClause (c.map fun l ↦ (f l.1, l.2)) σ = evalCNFClause c (σ ∘ f) := by
  induction c with
  | nil => rfl
  | cons l tl ih =>
    simp [ih]

/-- Evaluates a propositional CNF formula `List (List (V × Bool))` conjunctively. -/
@[expose] def evalCNF (F : List (List (V × Bool))) (σ : V → Bool) : Bool :=
  F.all fun c ↦ evalCNFClause c σ

/-- Satisfiability of a propositional CNF formula `List (List (V × Bool))`. -/
@[expose] def SatisfiableCNF (F : List (List (V × Bool))) : Prop :=
  ∃ σ : V → Bool, evalCNF F σ = true

/-- Embedding a CNF clause as a linear clause preserves its Boolean evaluation. -/
@[simp]
theorem LinearClause.eval_ofCNFClause (c : List (V × Bool)) (σ : V → Bool) :
    LinearClause.eval (LinearClause.ofCNFClause c) σ = evalCNFClause c σ := by
  induction c with
  | nil => rfl
  | cons l tl ih =>
    change ((LinearEq.ofLiteral l).eval σ || LinearClause.eval (LinearClause.ofCNFClause tl) σ) =
      ((σ l.1 == l.2) || evalCNFClause tl σ)
    rw [LinearEq.eval_ofLiteral, ih]

end LinearClauses

section LinearPullback

variable {V W : Type*}

/-- Given an `𝔽₂`-linear substitution represented by `redu : W → Finset V` (mapping an assignment
`x : V → Bool` to `y w = parityBool (redu w) x`), pulls back a support `S : Finset W` to the unique
support in `Finset V` computing `⊕_{w ∈ S} y_w`: a variable `v : V` belongs to the pulled-back
support iff it appears in `redu w` for an odd number of `w ∈ S`. -/
def pullbackVars [DecidableEq V] (redu : W → Finset V) (S : Finset W) : Finset V :=
  (S.biUnion redu).filter fun v ↦ parityBool S (fun w ↦ decide (v ∈ redu w)) = true

/-- Pulling back the empty support gives `∅`. -/
@[simp]
theorem pullbackVars_empty [DecidableEq V] (redu : W → Finset V) :
    pullbackVars redu ∅ = ∅ := by
  simp [pullbackVars]

/-- Pulling back a singleton support `{w}` gives `redu w`. -/
@[simp]
theorem pullbackVars_singleton [DecidableEq V] (redu : W → Finset V) (w : W) :
    pullbackVars redu {w} = redu w := by
  ext v
  simp [pullbackVars]

private theorem mem_biUnion_of_parityBool_eq_true {redu : W → Finset V} {S : Finset W} {v : V}
    [DecidableEq V]
    (h : parityBool S (fun w ↦ decide (v ∈ redu w)) = true) :
    v ∈ S.biUnion redu := by
  simp only [parityBool, decide_eq_true_eq] at h
  have hpos : 0 < (S.filter fun w ↦ v ∈ redu w).card := by
    rcases h with ⟨k, hk⟩
    rw [hk]
    exact Nat.succ_pos _
  obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter] at hw
  exact Finset.mem_biUnion.2 ⟨w, hw.1, hw.2⟩

private theorem mem_pullbackVars [DecidableEq V] (redu : W → Finset V) (S : Finset W) (v : V) :
    v ∈ pullbackVars redu S ↔ parityBool S (fun w ↦ decide (v ∈ redu w)) = true := by
  simp only [pullbackVars, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_biUnion_of_parityBool_eq_true h, h⟩⟩

/-- Pulling back a symmetric difference `S ∆ T` equals the symmetric difference of the pullbacks. -/
theorem pullbackVars_symmDiff [DecidableEq V] [DecidableEq W] (redu : W → Finset V)
    (S T : Finset W) :
    pullbackVars redu (S ∆ T) = pullbackVars redu S ∆ pullbackVars redu T := by
  ext v
  simp only [Finset.mem_symmDiff, mem_pullbackVars, parityBool_symmDiff]
  cases parityBool S (fun w ↦ decide (v ∈ redu w)) <;>
    cases parityBool T (fun w ↦ decide (v ∈ redu w)) <;> decide

/-- Parity of `pullbackVars redu S` on `x` equals parity of `S` on
`fun w ↦ parityBool (redu w) x`. -/
theorem parityBool_pullbackVars [DecidableEq V] (redu : W → Finset V)
    (S : Finset W) (x : V → Bool) :
    parityBool (pullbackVars redu S) x = parityBool S (fun w ↦ parityBool (redu w) x) := by
  classical
  induction S using Finset.cons_induction with
  | empty =>
    simp
  | cons w T hw ih =>
    have hcons : Finset.cons w T hw = {w} ∆ T := by
      ext z
      simp only [Finset.mem_cons, Finset.mem_symmDiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | hz)
        · exact Or.inl ⟨rfl, hw⟩
        · exact Or.inr ⟨hz, fun hzw ↦ hw (hzw ▸ hz)⟩
      · rintro (⟨rfl, -⟩ | ⟨hz, -⟩)
        · exact Or.inl rfl
        · exact Or.inr hz
    rw [hcons, pullbackVars_symmDiff, pullbackVars_singleton, parityBool_symmDiff,
      parityBool_symmDiff, parityBool_singleton, ih]

/-- Pulls back a linear equation `LinearEq W` along `redu : W → Finset V`. -/
@[expose] def LinearEq.pullback [DecidableEq V] (redu : W → Finset V)
    (e : LinearEq W) : LinearEq V :=
  ⟨pullbackVars redu e.vars, e.rhs⟩

/-- Support of a pulled-back linear equation. -/
@[simp]
theorem LinearEq.pullback_vars [DecidableEq V] (redu : W → Finset V) (e : LinearEq W) :
    (e.pullback redu).vars = pullbackVars redu e.vars := rfl

/-- Right-hand side of a pulled-back linear equation. -/
@[simp]
theorem LinearEq.pullback_rhs [DecidableEq V] (redu : W → Finset V) (e : LinearEq W) :
    (e.pullback redu).rhs = e.rhs := rfl

/-- Pulling back a literal linear equation yields the support assigned to its variable. -/
@[simp]
theorem LinearEq.pullback_ofLiteral [DecidableEq V] (redu : W → Finset V) (l : W × Bool) :
    (LinearEq.ofLiteral l).pullback redu = ⟨redu l.1, l.2⟩ := by
  ext <;> simp

/-- Evaluation of a pulled-back linear equation equals evaluation on the linear image assignment. -/
@[simp]
theorem LinearEq.eval_pullback [DecidableEq V] (redu : W → Finset V)
    (e : LinearEq W) (x : V → Bool) :
    (e.pullback redu).eval x = e.eval (fun w ↦ parityBool (redu w) x) := by
  simp [LinearEq.pullback, LinearEq.eval, parityBool_pullbackVars]

/-- Pulls back a linear clause `LinearClause W` along `redu : W → Finset V`. -/
@[expose] def LinearClause.pullback [DecidableEq V] (redu : W → Finset V)
    (C : LinearClause W) : LinearClause V :=
  C.map (LinearEq.pullback redu)

/-- Pulling back the empty linear clause gives the empty linear clause. -/
@[simp]
theorem LinearClause.pullback_nil [DecidableEq V] (redu : W → Finset V) :
    LinearClause.pullback redu ([] : LinearClause W) = [] := rfl

/-- Pulling back a nonempty linear clause pulls back its head and tail. -/
@[simp]
theorem LinearClause.pullback_cons [DecidableEq V] (redu : W → Finset V)
    (e : LinearEq W) (C : LinearClause W) :
    LinearClause.pullback redu (e :: C) = e.pullback redu :: C.pullback redu := rfl

/-- Pulling back a linear clause distributes over list append. -/
@[simp]
theorem LinearClause.pullback_append [DecidableEq V] (redu : W → Finset V)
    (C₁ C₂ : LinearClause W) :
    (C₁ ++ C₂).pullback redu = C₁.pullback redu ++ C₂.pullback redu :=
  List.map_append

/-- Evaluation of a pulled-back linear clause equals evaluation on the linear image assignment. -/
@[simp]
theorem LinearClause.eval_pullback [DecidableEq V] (redu : W → Finset V)
    (C : LinearClause W) (x : V → Bool) :
    LinearClause.eval (C.pullback redu) x =
      LinearClause.eval C (fun w ↦ parityBool (redu w) x) := by
  induction C with
  | nil => rfl
  | cons e tl ih =>
    change ((e.pullback redu).eval x || LinearClause.eval (LinearClause.pullback redu tl) x) =
      (e.eval (fun w ↦ parityBool (redu w) x) ||
        LinearClause.eval tl (fun w ↦ parityBool (redu w) x))
    rw [LinearEq.eval_pullback, ih]

end LinearPullback

section ResXorProofSystem

variable {V W : Type*}

/-- One inference step of `Res[⊕]` deriving `concl` from an available clause pool `avail`:
either semantic linear weakening of some `C ∈ avail`, or linear resolution of `C₁, C₂ ∈ avail` on
some variable support `S : Finset V`. -/
inductive ResXorStep (avail : Set (LinearClause V)) : LinearClause V → Prop
  | weaken {C D : LinearClause V} :
      C ∈ avail → LinearClause.SemImplies C D → ResXorStep avail D
  | resolve {C₁ C₂ D₁ D₂ : LinearClause V} (S : Finset V) :
      C₁ ∈ avail → C₂ ∈ avail →
      (∀ e ∈ C₁, e = ⟨S, false⟩ ∨ e ∈ D₁) →
      (∀ e ∈ C₂, e = ⟨S, true⟩ ∨ e ∈ D₂) →
      ResXorStep avail (D₁ ++ D₂)

/-- Every single `Res[⊕]` inference step is sound over Boolean assignments. -/
theorem ResXorStep.sound {avail : Set (LinearClause V)} {D : LinearClause V}
    (hstep : ResXorStep avail D) {σ : V → Bool}
    (havail : ∀ C ∈ avail, LinearClause.eval C σ = true) :
    LinearClause.eval D σ = true := by
  cases hstep with
  | weaken hC himp =>
    exact himp σ (havail _ hC)
  | @resolve C₁ C₂ D₁ D₂ S hC₁ hC₂ hsub₁ hsub₂ =>
    rw [LinearClause.eval_append]
    cases hp : parityBool S σ
    · have h₂ := (LinearClause.eval_eq_true_iff C₂ σ).1 (havail _ hC₂)
      rcases h₂ with ⟨e, heC₂, heSat⟩
      rcases hsub₂ e heC₂ with rfl | heD₂
      · simp [hp] at heSat
      · have hD₂ : LinearClause.eval D₂ σ = true :=
          (LinearClause.eval_eq_true_iff D₂ σ).2 ⟨e, heD₂, heSat⟩
        simp [hD₂]
    · have h₁ := (LinearClause.eval_eq_true_iff C₁ σ).1 (havail _ hC₁)
      rcases h₁ with ⟨e, heC₁, heSat⟩
      rcases hsub₁ e heC₁ with rfl | heD₁
      · simp [hp] at heSat
      · have hD₁ : LinearClause.eval D₁ σ = true :=
          (LinearClause.eval_eq_true_iff D₁ σ).2 ⟨e, heD₁, heSat⟩
        simp [hD₁]

/-- Monotonicity of `ResXorStep` in the available clause pool. -/
theorem ResXorStep.mono {avail₁ avail₂ : Set (LinearClause V)} {D : LinearClause V}
    (hstep : ResXorStep avail₁ D) (hsub : avail₁ ⊆ avail₂) :
    ResXorStep avail₂ D := by
  cases hstep with
  | weaken hC himp => exact .weaken (hsub hC) himp
  | resolve S hC₁ hC₂ hs₁ hs₂ => exact .resolve S (hsub hC₁) (hsub hC₂) hs₁ hs₂

/-- A `Res[⊕]` derivation from initial linear clauses `Γ` is a sequence of derived clauses
(listed newest-first) where each added clause follows in one `ResXorStep` from `Γ` together with
previously derived clauses. Its step count is `steps.length`. -/
inductive ResXorDeriv (Γ : Set (LinearClause V)) : List (LinearClause V) → Prop
  | nil : ResXorDeriv Γ []
  | step {steps : List (LinearClause V)} {D : LinearClause V} :
      ResXorDeriv Γ steps →
      ResXorStep (Γ ∪ {C | C ∈ steps}) D →
      ResXorDeriv Γ (D :: steps)

/-- Monotonicity of `ResXorDeriv` in the hypothesis set `Γ`. -/
theorem ResXorDeriv.mono {Γ Δ : Set (LinearClause V)} {steps : List (LinearClause V)}
    (h : ResXorDeriv Γ steps) (hsub : Γ ⊆ Δ) :
    ResXorDeriv Δ steps := by
  induction h with
  | nil => exact .nil
  | step _ hst ih =>
    exact ih.step (hst.mono (Set.union_subset_union_left _ hsub))

/-- Concatenating a derivation `steps₂` from `Γ ∪ {C | C ∈ steps₁}` onto `steps₁` yields a combined
derivation from `Γ` of total step count `steps₂.length + steps₁.length`. -/
theorem ResXorDeriv.trans {Γ : Set (LinearClause V)} {steps₁ steps₂ : List (LinearClause V)}
    (h₁ : ResXorDeriv Γ steps₁)
    (h₂ : ResXorDeriv (Γ ∪ {C | C ∈ steps₁}) steps₂) :
    ResXorDeriv Γ (steps₂ ++ steps₁) := by
  induction h₂ with
  | nil => exact h₁
  | @step tl D _ hst ih =>
    refine ih.step (hst.mono ?_)
    intro C hC
    rcases hC with (hΓ | h1) | htl
    · exact Or.inl hΓ
    · exact Or.inr (List.mem_append_right _ h1)
    · exact Or.inr (List.mem_append_left _ htl)

/-- Soundness of `Res[⊕]` derivations: every derived clause holds under every assignment satisfying
all hypotheses in `Γ`. -/
theorem ResXorDeriv.sound {Γ : Set (LinearClause V)} {steps : List (LinearClause V)}
    (h : ResXorDeriv Γ steps) {σ : V → Bool}
    (hΓ : ∀ C ∈ Γ, LinearClause.eval C σ = true) :
    ∀ D ∈ steps, LinearClause.eval D σ = true := by
  induction h with
  | nil => simp
  | @step tl D _ hst ih =>
    intro E hE
    rcases List.mem_cons.1 hE with rfl | htl
    · refine hst.sound fun C hC ↦ ?_
      rcases hC with hCΓ | hCtl
      · exact hΓ C hCΓ
      · exact ih C hCtl
    · exact ih E htl

/-- `Γ` admits a `Res[⊕]` refutation in at most `s` steps if `[]` (`⊥`) lies in `Γ` or is derived in
a `ResXorDeriv` of length at most `s`. -/
@[expose] def ResXorRefutable (Γ : Set (LinearClause V)) (s : ℕ) : Prop :=
  ∃ steps : List (LinearClause V),
    ResXorDeriv Γ steps ∧ steps.length ≤ s ∧ ([] ∈ Γ ∨ [] ∈ steps)

/-- Converts a CNF formula `F : List (List (V × Bool))` to its set of initial linear clauses. -/
@[expose] def cnfClauseSet (F : List (List (V × Bool))) : Set (LinearClause V) :=
  {C | ∃ c ∈ F, LinearClause.ofCNFClause c = C}

/-- `F` has a `Res[⊕]` refutation in at most `s` steps. -/
@[expose] def CNFResXorRefutable (F : List (List (V × Bool))) (s : ℕ) : Prop :=
  ResXorRefutable (cnfClauseSet F) s

/-- **Soundness of `Res[⊕]` refutations**: no satisfiable CNF formula admits a `Res[⊕]` refutation
of any length. -/
theorem not_satisfiable_of_resXorRefutable {F : List (List (V × Bool))} {s : ℕ}
    (href : CNFResXorRefutable F s) :
    ¬ SatisfiableCNF F := by
  rintro ⟨σ, hσ⟩
  rcases href with ⟨steps, hderiv, -, hbot⟩
  have hΓ : ∀ C ∈ cnfClauseSet F, LinearClause.eval C σ = true := by
    rintro C ⟨c, hcF, rfl⟩
    rw [LinearClause.eval_ofCNFClause]
    exact List.all_eq_true.1 hσ c hcF
  rcases hbot with hbotΓ | hbotSteps
  · have := hΓ [] hbotΓ
    simp at this
  · have := hderiv.sound hΓ [] hbotSteps
    simp at this

/-- Functorial pullback of a single `Res[⊕]` inference step along `redu : W → Finset V`. -/
theorem ResXorStep.pullback [DecidableEq V] (redu : W → Finset V)
    {avail : Set (LinearClause W)} {D : LinearClause W}
    (hst : ResXorStep avail D) :
    ResXorStep (LinearClause.pullback redu '' avail) (D.pullback redu) := by
  cases hst with
  | @weaken C D hC himp =>
    refine .weaken ⟨C, hC, rfl⟩ fun x hx ↦ ?_
    rw [LinearClause.eval_pullback] at hx ⊢
    exact himp _ hx
  | @resolve C₁ C₂ D₁ D₂ S hC₁ hC₂ hs₁ hs₂ =>
    rw [LinearClause.pullback, List.map_append]
    refine .resolve (pullbackVars redu S) ⟨C₁, hC₁, rfl⟩ ⟨C₂, hC₂, rfl⟩ ?_ ?_
    · intro e' he'
      rcases List.mem_map.1 he' with ⟨e, he, rfl⟩
      rcases hs₁ e he with rfl | heD₁
      · exact Or.inl rfl
      · exact Or.inr (List.mem_map_of_mem heD₁)
    · intro e' he'
      rcases List.mem_map.1 he' with ⟨e, he, rfl⟩
      rcases hs₂ e he with rfl | heD₂
      · exact Or.inl rfl
      · exact Or.inr (List.mem_map_of_mem heD₂)

/-- **Functoriality of `Res[⊕]` derivations**: pulling back an `s`-step derivation from `Γ` along
`redu : W → Finset V` yields an `s`-step derivation from `LinearClause.pullback redu '' Γ`. -/
theorem ResXorDeriv.pullback [DecidableEq V] (redu : W → Finset V)
    {Γ : Set (LinearClause W)} {steps : List (LinearClause W)}
    (h : ResXorDeriv Γ steps) :
    ResXorDeriv (LinearClause.pullback redu '' Γ) (steps.map (LinearClause.pullback redu)) := by
  induction h with
  | nil => exact .nil
  | @step tl D _ hst ih =>
    refine ih.step ((hst.pullback redu).mono ?_)
    rintro _ ⟨C, hCΓ | hCtl, rfl⟩
    · exact Or.inl ⟨C, hCΓ, rfl⟩
    · exact Or.inr (List.mem_map_of_mem hCtl)

/-- **Tautology pruning in `Res[⊕]`**: any derivation from `Γ` can be pruned to a derivation of at
most the same number of steps from `{C ∈ Γ | ¬ C.IsTautology}` that still derives every
non-tautological clause of the original derivation. -/
theorem ResXorDeriv.pruneTautologies {Γ : Set (LinearClause V)} {steps : List (LinearClause V)}
    (h : ResXorDeriv Γ steps) :
    ∃ steps' : List (LinearClause V),
      ResXorDeriv {C ∈ Γ | ¬ C.IsTautology} steps' ∧
      steps'.length ≤ steps.length ∧
      ∀ D ∈ steps, ¬ D.IsTautology → D ∈ steps' := by
  induction h with
  | nil =>
    exact ⟨[], .nil, le_rfl, by simp⟩
  | @step tl D _ hst ih =>
    rcases ih with ⟨tl', hderiv', hlen', hcov'⟩
    by_cases hDtaut : D.IsTautology
    · refine ⟨tl', hderiv', Nat.le_succ_of_le hlen', fun E hE hEnon ↦ ?_⟩
      rcases List.mem_cons.1 hE with rfl | hEtl
      · exact False.elim (hEnon hDtaut)
      · exact hcov' E hEtl hEnon
    · have memAvail' : ∀ C ∈ Γ ∪ {C | C ∈ tl}, ¬ C.IsTautology →
          C ∈ {C ∈ Γ | ¬ C.IsTautology} ∪ {C | C ∈ tl'} := by
        rintro C (hCΓ | hCtl) hCnon
        · exact Or.inl ⟨hCΓ, hCnon⟩
        · exact Or.inr (hcov' C hCtl hCnon)
      have hst' : ResXorStep ({C ∈ Γ | ¬ C.IsTautology} ∪ {C | C ∈ tl'}) D := by
        cases hst with
        | @weaken C _ hC himp =>
          have hCnon : ¬ C.IsTautology := fun hCt ↦ hDtaut fun σ ↦ himp σ (hCt σ)
          exact .weaken (memAvail' C hC hCnon) himp
        | @resolve C₁ C₂ D₁ D₂ S hC₁ hC₂ hs₁ hs₂ =>
          by_cases hC₁t : C₁.IsTautology
          · have hImp₂ : LinearClause.SemImplies C₂ (D₁ ++ D₂) := by
              intro σ hσ₂
              exact (ResXorStep.resolve S (Set.mem_insert C₁ {C₂})
                (Set.mem_insert_of_mem C₁ (Set.mem_singleton C₂)) hs₁ hs₂).sound
                (fun E hE ↦ by
                  rcases hE with rfl | hE'
                  · exact hC₁t σ
                  · rw [Set.mem_singleton_iff.1 hE']; exact hσ₂)
            have hC₂non : ¬ C₂.IsTautology := fun hC₂t ↦ hDtaut fun σ ↦ hImp₂ σ (hC₂t σ)
            exact .weaken (memAvail' C₂ hC₂ hC₂non) hImp₂
          · by_cases hC₂t : C₂.IsTautology
            · have hImp₁ : LinearClause.SemImplies C₁ (D₁ ++ D₂) := by
                intro σ hσ₁
                exact (ResXorStep.resolve S (Set.mem_insert C₁ {C₂})
                  (Set.mem_insert_of_mem C₁ (Set.mem_singleton C₂)) hs₁ hs₂).sound
                  (fun E hE ↦ by
                    rcases hE with rfl | hE'
                    · exact hσ₁
                    · rw [Set.mem_singleton_iff.1 hE']; exact hC₂t σ)
              exact .weaken (memAvail' C₁ hC₁ hC₁t) hImp₁
            · exact .resolve S (memAvail' C₁ hC₁ hC₁t) (memAvail' C₂ hC₂ hC₂t) hs₁ hs₂
      refine ⟨D :: tl', hderiv'.step hst', Nat.succ_le_succ hlen', fun E hE hEnon ↦ ?_⟩
      rcases List.mem_cons.1 hE with rfl | hEtl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem D (hcov' E hEtl hEnon)

/-- **Two-step XOR lemma**: from unit linear clauses `[e₁]` and `[e₂]` in `avail`, `Res[⊕]` derives
`[e₁.xorSum e₂]` in `2` inference steps (one semantic weakening followed by one resolution). -/
theorem exists_two_steps_xorSum [DecidableEq V] {Γ : Set (LinearClause V)}
    {steps : List (LinearClause V)} (h : ResXorDeriv Γ steps)
    {e₁ e₂ : LinearEq V}
    (he₁ : [e₁] ∈ Γ ∪ {C | C ∈ steps})
    (he₂ : [e₂] ∈ Γ ∪ {C | C ∈ steps}) :
    ∃ mid : LinearClause V,
      ResXorDeriv Γ ([e₁.xorSum e₂] :: mid :: steps) := by
  let mid : LinearClause V := [⟨e₁.vars, !e₁.rhs⟩, e₁.xorSum e₂]
  have hweaken : LinearClause.SemImplies [e₂] mid := by
    intro σ hσ
    simp only [LinearClause.eval_cons, LinearClause.eval_nil, Bool.or_false,
      LinearEq.eval_eq_true_iff] at hσ
    simp only [mid, LinearClause.eval_cons, LinearClause.eval_nil, Bool.or_false,
      Bool.or_eq_true, LinearEq.eval_eq_true_iff, LinearEq.xorSum]
    by_cases h₁ : parityBool e₁.vars σ = e₁.rhs
    · right
      rw [parityBool_symmDiff, h₁, hσ]
    · left
      cases hb : e₁.rhs <;> cases hp : parityBool e₁.vars σ <;> simp_all
  have hstep₁ : ResXorDeriv Γ (mid :: steps) := h.step (.weaken he₂ hweaken)
  have he₁' : [e₁] ∈ Γ ∪ {C | C ∈ mid :: steps} := by
    rcases he₁ with hΓ | hst
    · exact Or.inl hΓ
    · exact Or.inr (List.mem_cons_of_mem mid hst)
  have hmid' : mid ∈ Γ ∪ {C | C ∈ mid :: steps} := Or.inr List.mem_cons_self
  cases hrhs : e₁.rhs
  · have hres : ResXorStep (Γ ∪ {C | C ∈ mid :: steps}) ([] ++ [e₁.xorSum e₂]) :=
      .resolve e₁.vars he₁' hmid'
        (fun e he ↦ by
          rw [List.mem_singleton.1 he]
          cases e₁
          simp_all)
        (fun e he ↦ by
          simp only [mid, hrhs, Bool.not_false, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (List.mem_singleton.2 rfl))
    exact ⟨mid, hstep₁.step hres⟩
  · have hres : ResXorStep (Γ ∪ {C | C ∈ mid :: steps}) ([e₁.xorSum e₂] ++ []) :=
      .resolve e₁.vars hmid' he₁'
        (fun e he ↦ by
          simp only [mid, hrhs, Bool.not_true, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (List.mem_singleton.2 rfl))
        (fun e he ↦ by
          rw [List.mem_singleton.1 he]
          cases e₁
          simp_all)
    simpa only [List.append_nil] using (⟨mid, hstep₁.step hres⟩ :
      ∃ mid, ResXorDeriv Γ (([e₁.xorSum e₂] ++ []) :: mid :: steps))

end ResXorProofSystem

section SimpleParityReductions

variable {V W : Type*}

/-- Computes the `𝔽₂`-sum of a finite set `U` of unit CNF literals `(v, b)` as a single
`LinearEq V`: a variable `v` lies in the support iff it occurs an odd number of times in `U`, and
the right-hand side is the parity of `u.2` across `u ∈ U`. -/
def xorOfUnitClauses [DecidableEq V] (U : Finset (V × Bool)) : LinearEq V :=
  ⟨pullbackVars (fun u : V × Bool ↦ ({u.1} : Finset V)) U, parityBool U Prod.snd⟩

/-- The `𝔽₂`-sum of the empty set of unit clauses is the trivial equation `0 = 0`. -/
@[simp]
theorem xorOfUnitClauses_empty [DecidableEq V] :
    xorOfUnitClauses (∅ : Finset (V × Bool)) = ⟨∅, false⟩ := by
  simp [xorOfUnitClauses]

/-- Adding a new unit literal `u ∉ T` adds `LinearEq.ofLiteral u` via `LinearEq.xorSum`. -/
theorem xorOfUnitClauses_cons [DecidableEq V]
    (u : V × Bool) (T : Finset (V × Bool)) (hu : u ∉ T) :
    xorOfUnitClauses (Finset.cons u T hu) =
      (LinearEq.ofLiteral u).xorSum (xorOfUnitClauses T) := by
  classical
  have hcons : Finset.cons u T hu = {u} ∆ T := by
    ext z
    simp only [Finset.mem_cons, Finset.mem_symmDiff, Finset.mem_singleton]
    constructor
    · rintro (rfl | hz)
      · exact Or.inl ⟨rfl, hu⟩
      · exact Or.inr ⟨hz, fun hzu ↦ hu (hzu ▸ hz)⟩
    · rintro (⟨rfl, -⟩ | ⟨hz, -⟩)
      · exact Or.inl rfl
      · exact Or.inr hz
  refine LinearEq.ext ?_ ?_
  · simp only [xorOfUnitClauses, LinearEq.xorSum, LinearEq.ofLiteral]
    rw [hcons, pullbackVars_symmDiff, pullbackVars_singleton]
  · simp only [xorOfUnitClauses, LinearEq.xorSum, LinearEq.ofLiteral]
    rw [hcons, parityBool_symmDiff, parityBool_singleton]

/-- From any nonempty finite set `U` of unit literals whose unit clauses all lie in `Γ`, `Res[⊕]`
derives `[xorOfUnitClauses U]` in `2 * (U.card - 1)` inference steps. -/
theorem derive_xorOfUnitClauses [DecidableEq V]
    {Γ : Set (LinearClause V)} {U : Finset (V × Bool)} (hUne : U.Nonempty)
    (hUΓ : ∀ u ∈ U, [LinearEq.ofLiteral u] ∈ Γ)
    {steps₀ : List (LinearClause V)} (h₀ : ResXorDeriv Γ steps₀) :
    ∃ ext : List (LinearClause V),
      ResXorDeriv Γ (ext ++ steps₀) ∧
      ext.length = 2 * (U.card - 1) ∧
      [xorOfUnitClauses U] ∈ Γ ∪ {C | C ∈ ext ++ steps₀} := by
  classical
  revert hUne hUΓ
  refine Finset.cons_induction (motive := fun S : Finset (V × Bool) ↦
    S.Nonempty → (∀ u ∈ S, [LinearEq.ofLiteral u] ∈ Γ) →
      ∃ ext : List (LinearClause V),
        ResXorDeriv Γ (ext ++ steps₀) ∧
        ext.length = 2 * (S.card - 1) ∧
        [xorOfUnitClauses S] ∈ Γ ∪ {C | C ∈ ext ++ steps₀}) ?_ ?_ U
  · intro hne
    exact False.elim (Finset.not_nonempty_empty hne)
  · intro u T huT ih _ hUT
    by_cases hTne : T.Nonempty
    · obtain ⟨ext, hext, hlen, hmemT⟩ :=
        ih hTne fun v hv ↦ hUT v (Finset.mem_cons_of_mem hv)
      have huMem : [LinearEq.ofLiteral u] ∈ Γ ∪ {C | C ∈ ext ++ steps₀} :=
        Or.inl (hUT u (Finset.mem_cons_self u T))
      obtain ⟨mid, htwo⟩ := exists_two_steps_xorSum hext huMem hmemT
      rw [← xorOfUnitClauses_cons u T huT] at htwo
      refine ⟨[xorOfUnitClauses (Finset.cons u T huT)] :: mid :: ext, htwo, ?_, ?_⟩
      · have hcardT : 1 ≤ T.card := Finset.Nonempty.card_pos hTne
        simp only [ List.length_cons, Finset.card_cons]
        omega
      · exact Or.inr List.mem_cons_self
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne
      subst hTne
      have hsingle : xorOfUnitClauses (Finset.cons u ∅ huT) = LinearEq.ofLiteral u := by
        rw [xorOfUnitClauses_cons]
        ext x <;> simp [xorOfUnitClauses, LinearEq.xorSum, LinearEq.ofLiteral, Finset.symmDiff_def]
      refine ⟨[], h₀, by simp, Or.inl ?_⟩
      rw [hsingle]
      exact hUT u (Finset.mem_cons_self u ∅)

/-- A **simple parity reduction** `F ≤^⊕ G` from a CNF formula `F` over variables `V` to a CNF
formula `G` over variables `W`: an `𝔽₂`-linear variable substitution `redu : W → Finset V` such
that for every clause `g ∈ G`, pulling back `g` along `redu` yields either:
1. a tautological linear clause (`IsTautology`),
2. the linear clause of some clause `f ∈ F`, or
3. when `g = [l]` is a width-`1` clause, the `𝔽₂`-sum of a finite subset `U` of width-`1` clauses
   of `F`. -/
structure SimpleParityReduction [DecidableEq V]
    (F : List (List (V × Bool))) (G : List (List (W × Bool))) where
  /-- For each variable `w : W`, the subset of `V`-variables XORed to compute `w`. -/
  redu : W → Finset V
  /-- Every clause `g ∈ G` satisfies one of the three simple parity reduction cases. -/
  clause_cond : ∀ g ∈ G,
    ((LinearClause.ofCNFClause g).pullback redu).IsTautology ∨
    (∃ f ∈ F, (LinearClause.ofCNFClause g).pullback redu = LinearClause.ofCNFClause f) ∨
    (∃ (l : W × Bool) (U : Finset (V × Bool)),
      g = [l] ∧ (∀ u ∈ U, [u] ∈ F) ∧
      LinearEq.pullback redu (LinearEq.ofLiteral l) = xorOfUnitClauses U)

/-- Semantic soundness of simple parity reductions: if `F ≤^⊕ G` and `F` is satisfiable, then `G`
is satisfiable (equivalently, if `G` is unsatisfiable, then `F` is unsatisfiable). -/
theorem SimpleParityReduction.satisfiable_imp [DecidableEq V]
    {F : List (List (V × Bool))} {G : List (List (W × Bool))}
    (hred : SimpleParityReduction F G) (hF : SatisfiableCNF F) :
    SatisfiableCNF G := by
  classical
  rcases hF with ⟨x, hx⟩
  let y : W → Bool := fun w ↦ parityBool (hred.redu w) x
  refine ⟨y, List.all_eq_true.2 fun g hg ↦ ?_⟩
  rw [← LinearClause.eval_ofCNFClause, ← LinearClause.eval_pullback]
  rcases hred.clause_cond g hg with htaut | ⟨f, hfF, hfeq⟩ | ⟨l, U, rfl, hUF, hUeq⟩
  · exact htaut x
  · rw [hfeq, LinearClause.eval_ofCNFClause]
    exact List.all_eq_true.1 hx f hfF
  · simp only [LinearClause.ofCNFClause, List.map_cons, List.map_nil, LinearClause.pullback,
      LinearClause.eval_cons, LinearClause.eval_nil, Bool.or_false, hUeq, LinearEq.eval_eq_true_iff]
    have hUnitSat : ∀ u ∈ U, x u.1 = u.2 := by
      intro u hu
      have hcl := List.all_eq_true.1 hx [u] (hUF u hu)
      simpa [evalCNFClause] using hcl
    revert hUnitSat
    refine Finset.cons_induction (motive := fun S ↦
      (∀ u ∈ S, x u.1 = u.2) →
        parityBool (xorOfUnitClauses S).vars x = (xorOfUnitClauses S).rhs) ?_ ?_ U
    · intro _
      simp [xorOfUnitClauses]
    · intro u T huT ih hSat
      rw [xorOfUnitClauses_cons u T huT]
      simp only [LinearEq.xorSum, LinearEq.ofLiteral]
      rw [parityBool_symmDiff, parityBool_singleton, hSat u (Finset.mem_cons_self u T),
        ih (fun v hv ↦ hSat v (Finset.mem_cons_of_mem hv))]

/-- **`Res[⊕]` is closed under simple parity reductions**: let `F` be a CNF formula over a finite
variable set `V` of size `n = Fintype.card V`, let `G` be a CNF formula over `W` with
`m' = G.length` clauses, and suppose `SimpleParityReduction F G`. If `G` admits an `s`-step
`Res[⊕]` refutation, then `F` admits a `(2 * Fintype.card V * G.length + s)`-step `Res[⊕]`
refutation. -/
theorem resXorRefutable_of_simpleParityReduction
    [Fintype V] [Nonempty V] [DecidableEq V]
    {F : List (List (V × Bool))} {G : List (List (W × Bool))}
    (hred : SimpleParityReduction F G) {s : ℕ}
    (href : CNFResXorRefutable G s) :
    CNFResXorRefutable F (2 * Fintype.card V * G.length + s) := by
  classical
  by_cases hContraUnit : ∃ v : V, [(v, false)] ∈ F ∧ [(v, true)] ∈ F
  · rcases hContraUnit with ⟨v, hvF, hvT⟩
    have hmemF : [LinearEq.ofLiteral (v, false)] ∈ cnfClauseSet F :=
      ⟨[(v, false)], hvF, rfl⟩
    have hmemT : [LinearEq.ofLiteral (v, true)] ∈ cnfClauseSet F :=
      ⟨[(v, true)], hvT, rfl⟩
    have hstepBot : ResXorStep (cnfClauseSet F ∪ {C | C ∈ ([] : List (LinearClause V))})
        (([] : LinearClause V) ++ []) :=
      .resolve {v} (Or.inl hmemF) (Or.inl hmemT)
        (fun e he ↦ Or.inl (List.mem_singleton.1 he))
        (fun e he ↦ Or.inl (List.mem_singleton.1 he))
    have hGne : 0 < G.length := by
      rcases List.eq_nil_or_concat G with rfl | ⟨_, _, rfl⟩
      · exfalso
        exact not_satisfiable_of_resXorRefutable href ⟨fun _ ↦ false, rfl⟩
      · simp
    have hVpos : 0 < Fintype.card V := Fintype.card_pos
    have hbound : 1 ≤ 2 * Fintype.card V * G.length + s := by
      have hmul : 1 ≤ Fintype.card V * G.length := Nat.mul_pos hVpos hGne
      calc 1 ≤ 2 * (Fintype.card V * G.length) := by omega
        _ = 2 * Fintype.card V * G.length := (Nat.mul_assoc 2 _ _).symm
        _ ≤ 2 * Fintype.card V * G.length + s := Nat.le_add_right _ _
    exact ⟨[[]], ResXorDeriv.nil.step hstepBot, hbound, Or.inr List.mem_cons_self⟩
  · push Not at hContraUnit
    have hUnitCardLe : ∀ U : Finset (V × Bool), (∀ u ∈ U, [u] ∈ F) → U.card ≤ Fintype.card V := by
      intro U hUF
      have hinj : Set.InjOn Prod.fst (U : Set (V × Bool)) := by
        rintro ⟨v₁, b₁⟩ h₁ ⟨v₂, b₂⟩ h₂ (rfl : v₁ = v₂)
        by_contra hb
        cases b₁ <;> cases b₂
        · exact hb rfl
        · exact hContraUnit v₁ (hUF _ h₁) (hUF _ h₂)
        · exact hContraUnit v₁ (hUF _ h₂) (hUF _ h₁)
        · exact hb rfl
      calc U.card = (U.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card V := Finset.card_le_univ _
    rcases href with ⟨stepsG, hderivG, hlenG, hbotG⟩
    have hbotNonTaut : ¬ LinearClause.IsTautology ([] : LinearClause V) := by
      intro ht
      have := ht (fun _ ↦ false)
      simp at this
    rcases hbotG with ⟨g₀, hg₀G, hg₀Nil⟩ | hbotInSteps
    · have hg₀Eq : g₀ = [] := by
        cases g₀ with
        | nil => rfl
        | cons _ _ => simp [LinearClause.ofCNFClause] at hg₀Nil
      subst hg₀Eq
      rcases hred.clause_cond [] hg₀G with htaut | ⟨f, hfF, hfeq⟩ | ⟨l, _, hcons, _, _⟩
      · exact False.elim (hbotNonTaut htaut)
      · have hfNil : f = [] := by
          cases f with
          | nil => rfl
          | cons _ _ => simp [LinearClause.ofCNFClause, LinearClause.pullback] at hfeq
        subst hfNil
        exact ⟨[], .nil, Nat.zero_le _, Or.inl ⟨[], hfF, rfl⟩⟩
      · cases hcons
    · have hPull : ResXorDeriv (LinearClause.pullback hred.redu '' cnfClauseSet G)
          (stepsG.map (LinearClause.pullback hred.redu)) :=
        hderivG.pullback hred.redu
      obtain ⟨pruned, hPrunedDeriv, hPrunedLen, hPrunedCov⟩ := hPull.pruneTautologies
      have hBotInPruned : ([] : LinearClause V) ∈ pruned := by
        have hMemMap : ([] : LinearClause V) ∈ stepsG.map (LinearClause.pullback hred.redu) := by
          simpa [LinearClause.pullback] using
            List.mem_map_of_mem (f := LinearClause.pullback hred.redu) hbotInSteps
        exact hPrunedCov [] hMemMap hbotNonTaut
      have hPrep : ∀ Gs : List (List (W × Bool)), (∀ g ∈ Gs, g ∈ G) →
          ∃ pre : List (LinearClause V),
            ResXorDeriv (cnfClauseSet F) pre ∧
            pre.length ≤ 2 * Fintype.card V * Gs.length ∧
            ∀ g ∈ Gs, ¬ ((LinearClause.ofCNFClause g).pullback hred.redu).IsTautology →
              (LinearClause.ofCNFClause g).pullback hred.redu ∈
                cnfClauseSet F ∪ {C | C ∈ pre} := by
        intro Gs hGsSub
        induction Gs with
        | nil =>
          exact ⟨[], .nil, by simp, by simp⟩
        | cons g tl ih =>
          obtain ⟨pre₀, hpre₀, hlen₀, hcov₀⟩ :=
            ih fun g' hg' ↦ hGsSub g' (List.mem_cons_of_mem g hg')
          let Cg := (LinearClause.ofCNFClause g).pullback hred.redu
          by_cases hCgTaut : Cg.IsTautology
          · refine ⟨pre₀, hpre₀, ?_, fun g' hg' hnon ↦ ?_⟩
            · simp only [List.length_cons, Nat.mul_succ]
              omega
            · rcases List.mem_cons.1 hg' with rfl | htl
              · exact False.elim (hnon hCgTaut)
              · exact hcov₀ g' htl hnon
          · rcases hred.clause_cond g (hGsSub g List.mem_cons_self) with
              htaut | ⟨f, hfF, hfeq⟩ | ⟨l, U, rfl, hUF, hUeq⟩
            · exact False.elim (hCgTaut htaut)
            · refine ⟨pre₀, hpre₀, ?_, fun g' hg' hnon ↦ ?_⟩
              · simp only [List.length_cons, Nat.mul_succ]
                omega
              · rcases List.mem_cons.1 hg' with rfl | htl
                · left
                  rw [hfeq]
                  exact ⟨f, hfF, rfl⟩
                · exact hcov₀ g' htl hnon
            · have hUne : U.Nonempty := by
                rw [← Finset.ne_empty_iff_nonempty]
                rintro rfl
                apply hCgTaut
                intro σ
                simp [Cg, LinearClause.ofCNFClause, LinearClause.pullback, hUeq, xorOfUnitClauses]
              have hUInF : ∀ u ∈ U, [LinearEq.ofLiteral u] ∈ cnfClauseSet F :=
                fun u hu ↦ ⟨[u], hUF u hu, rfl⟩
              obtain ⟨ext, hextDeriv, hextLen, hextMem⟩ :=
                derive_xorOfUnitClauses hUne hUInF hpre₀
              have hCgEq : Cg = [xorOfUnitClauses U] := by
                simp [Cg, LinearClause.ofCNFClause, LinearClause.pullback, hUeq]
              have hCardU : U.card ≤ Fintype.card V := hUnitCardLe U hUF
              refine ⟨ext ++ pre₀, hextDeriv, ?_, fun g' hg' hnon ↦ ?_⟩
              · rw [List.length_append, hextLen, List.length_cons, Nat.mul_succ]
                omega
              · rcases List.mem_cons.1 hg' with rfl | htl
                · change Cg ∈ cnfClauseSet F ∪ {C | C ∈ ext ++ pre₀}
                  rwa [hCgEq]
                · rcases hcov₀ g' htl hnon with hF | hpre
                  · exact Or.inl hF
                  · exact Or.inr (List.mem_append_right _ hpre)
      obtain ⟨pre, hpreDeriv, hpreLen, hpreCov⟩ := hPrep G fun _ h ↦ h
      have hSubPool :
          {C ∈ LinearClause.pullback hred.redu '' cnfClauseSet G | ¬ C.IsTautology} ⊆
            cnfClauseSet F ∪ {C | C ∈ pre} := by
        rintro _ ⟨⟨_, ⟨g, hgG, rfl⟩, rfl⟩, hnon⟩
        exact hpreCov g hgG hnon
      have hFinalDeriv : ResXorDeriv (cnfClauseSet F) (pruned ++ pre) :=
        hpreDeriv.trans (hPrunedDeriv.mono hSubPool)
      refine ⟨pruned ++ pre, hFinalDeriv, ?_, Or.inr (List.mem_append_left _ hBotInPruned)⟩
      rw [List.length_append]
      have hlenMap : (stepsG.map (LinearClause.pullback hred.redu)).length = stepsG.length :=
        List.length_map _
      omega

end SimpleParityReductions

section Examples

-- Private non-vacuity check on a genuine 2-variable simple parity reduction where Case 3 XORs
-- two distinct unit clauses `x₀ = false` and `x₁ = true`.
private def sampleF : List (List (Fin 2 × Bool)) :=
  [[(0, false)], [(1, true)], [(0, true), (1, false)]]

private def sampleG : List (List (Fin 3 × Bool)) :=
  [[(2, true)], [(0, false), (1, true), (2, true)], [(0, true), (1, false)]]

private def sampleRedu : Fin 3 → Finset (Fin 2)
  | 0 => {0}
  | 1 => {1}
  | 2 => {0, 1}

private theorem sample_simpleParityReduction :
    Nonempty (SimpleParityReduction sampleF sampleG) := by
  refine ⟨⟨sampleRedu, ?_⟩⟩
  intro g hg
  simp only [sampleG, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · right; right
    refine ⟨(2, true), {(0, false), (1, true)}, rfl, ?_, ?_⟩
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> simp [sampleF]
    · decide
  · left
    intro σ
    rw [LinearClause.eval_pullback]
    have h0 : parityBool (sampleRedu 0) σ = σ 0 := parityBool_singleton 0 σ
    have h1 : parityBool (sampleRedu 1) σ = σ 1 := parityBool_singleton 1 σ
    have h2 : parityBool (sampleRedu 2) σ = xor (σ 0) (σ 1) := by
      have hs : ({0, 1} : Finset (Fin 2)) = {0} ∆ {1} := by decide
      change parityBool ({0, 1} : Finset (Fin 2)) σ = xor (σ 0) (σ 1)
      rw [hs, parityBool_symmDiff, parityBool_singleton, parityBool_singleton]
    simp only [LinearClause.ofCNFClause, List.map_cons, List.map_nil, LinearClause.eval_cons,
      LinearClause.eval_nil, Bool.or_false, LinearEq.eval_ofLiteral, h0, h1, h2]
    cases σ 0 <;> cases σ 1 <;> rfl
  · right; left
    exact ⟨[(0, true), (1, false)], by simp [sampleF], by decide⟩

end Examples

end ProofComplexity

end PaperLib
