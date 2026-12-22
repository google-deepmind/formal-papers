module

public import PaperLib.Computability.Complexity.KarpReduction.Basic

import PaperLib.Computability.Complexity.KarpReduction.Simulation
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Halting.Completeness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

import all PaperLib.Computability.Complexity.KarpReduction.Basic
import all PaperLib.Computability.Complexity.PolynomialTime.Basic
import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# The Second Level of the Polynomial Hierarchy and Polynomial Space

Formalizes syntactic CNF and two-level quantified Boolean formulas (`Pi2QBF`, `Sigma2QBF`), the
second-level polynomial-hierarchy classes (`InCoNP`, `InPi2P`, `InSigma2P`), and space-bounded
multi-stack Turing machine complexity (`TM2OutputsInSpace`, `ComputableInSpace`,
`ComputableInPolySpace`, `InDSPACE`, `InPSPACE`), including
$\mathrm{NP}, \mathrm{coNP}, \Sigma_2^{\mathrm{P}}, \Pi_2^{\mathrm{P}} \subseteq \mathrm{PSPACE}$.

## Main declarations

- **Syntactic CNF and two-level QBFs**: `Computability.Literal`, `Computability.Clause`,
  `Computability.CNFFormula`, `Computability.boolPredToCNF`,
  `Computability.satisfies_boolPredToCNF_iff`, `Computability.qbfAssign`,
  `Computability.Pi2QBF`, `Computability.Sigma2QBF`, `Computability.Pi2QBF.not_holds_iff_sigma2`,
  `Computability.Sigma2QBF.not_holds_iff_pi2`.
- **Second level of the polynomial hierarchy**: `Computability.InCoNP`, `Computability.InPi2P`,
  `Computability.InSigma2P`, complement dualities, inclusions from `InP` and `InNP`, and closure
  under polynomial-time many-one reductions.
- **Multi-stack space complexity and $\mathrm{PSPACE}$**: `Turing.TM2.Cfg.totalSpace`,
  `Turing.TM2OutputsInSpace`, `Computability.ComputableInSpace`,
  `Computability.ComputableInPolySpace`, `Computability.InDSPACE`, `Computability.InPSPACE`,
  `Computability.InDTIME.inDSPACE`, `Computability.existsBitstringComputableInPolySpace`,
  `Computability.InNP.inPSPACE`, `Computability.InCoNP.inPSPACE`,
  `Computability.InSigma2P.inPSPACE`, `Computability.InPi2P.inPSPACE`.
-/

public section

/-! ### 1. Syntactic CNF and Two-Level Quantified Boolean Formulas -/

namespace Computability

/-- A Boolean literal `(i, p)` representing variable `x_i` with polarity `p`. -/
abbrev Literal : Type := ℕ × Bool

/-- A truth assignment `σ : ℕ → Bool` satisfies literal `(i, p)` when `σ i = p`. -/
def Literal.Satisfies (σ : ℕ → Bool) (lit : Literal) : Prop := σ lit.1 = lit.2

lemma Literal.satisfies_def (σ : ℕ → Bool) (lit : Literal) :
    Literal.Satisfies σ lit = (σ lit.1 = lit.2) := by rfl

@[simp, grind =] lemma Literal.satisfies_iff {σ : ℕ → Bool} {lit : Literal} :
    Literal.Satisfies σ lit ↔ σ lit.1 = lit.2 := Iff.rfl

/-- A disjunctive clause represented as a list of literals. -/
abbrev Clause : Type := List Literal

/-- A truth assignment `σ` satisfies a clause `c` if it satisfies some literal in `c`. -/
def Clause.Satisfies (σ : ℕ → Bool) (c : Clause) : Prop := ∃ lit ∈ c, Literal.Satisfies σ lit

lemma Clause.satisfies_def (σ : ℕ → Bool) (c : Clause) :
    Clause.Satisfies σ c = (∃ lit ∈ c, Literal.Satisfies σ lit) := by rfl

@[simp, grind =] lemma Clause.satisfies_iff {σ : ℕ → Bool} {c : Clause} :
    Clause.Satisfies σ c ↔ ∃ lit ∈ c, Literal.Satisfies σ lit := Iff.rfl

/-- A conjunctive normal form (CNF) Boolean formula represented as a list of clauses. -/
abbrev CNFFormula : Type := List Clause

/-- A truth assignment `σ` satisfies a CNF formula `φ` if it satisfies every clause in `φ`. -/
def CNFFormula.Satisfies (σ : ℕ → Bool) (φ : CNFFormula) : Prop := ∀ c ∈ φ, Clause.Satisfies σ c

lemma CNFFormula.satisfies_def (σ : ℕ → Bool) (φ : CNFFormula) :
    CNFFormula.Satisfies σ φ = (∀ c ∈ φ, Clause.Satisfies σ c) := by rfl

@[simp, grind =] lemma CNFFormula.satisfies_iff {σ : ℕ → Bool} {φ : CNFFormula} :
    CNFFormula.Satisfies σ φ ↔ ∀ c ∈ φ, Clause.Satisfies σ c := Iff.rfl

/-- Canonical truth-table CNF representation of `Q : (Fin m → Bool) → Bool`. -/
noncomputable def boolPredToCNF {m : ℕ} (Q : (Fin m → Bool) → Bool) : CNFFormula :=
  ((Finset.univ : Finset (Fin m → Bool)).filter fun a ↦ !Q a).toList.map fun a ↦
    (List.finRange m).map fun i ↦ (i.val, !(a i))

lemma boolPredToCNF_def {m : ℕ} (Q : (Fin m → Bool) → Bool) :
    boolPredToCNF Q = ((Finset.univ : Finset (Fin m → Bool)).filter fun a ↦ !Q a).toList.map
      fun a ↦ (List.finRange m).map fun i ↦ (i.val, !(a i)) := by rfl

/-- An assignment `σ` satisfies `boolPredToCNF Q` iff `Q (fun i ↦ σ i.1) = true`. -/
theorem satisfies_boolPredToCNF_iff {m : ℕ} (Q : (Fin m → Bool) → Bool) (σ : ℕ → Bool) :
    CNFFormula.Satisfies σ (boolPredToCNF Q) ↔ Q (fun i ↦ σ i.val) = true := by
  simp only [CNFFormula.satisfies_iff, boolPredToCNF_def, List.mem_map, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and, Clause.satisfies_iff, Literal.satisfies_iff,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun h ↦ by
    by_contra hne
    rcases h (fun i ↦ σ i.val) (by simp [Bool.eq_false_iff.mpr hne]) with ⟨_, ⟨i, _, rfl⟩, hi⟩
    simp at hi, fun h a hQa ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin m, σ i.val ≠ a i := by
    by_contra hall; push Not at hall; rw [← funext hall, h] at hQa; cases hQa
  refine ⟨(i.val, !(a i)), ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
  cases hσ : σ i.val <;> cases ha : a i <;> simp_all

/-- Concatenated truth assignment placing `u` on `[0, n₁)`, `v` on `[n₁, n₁ + n₂)`, else `false`. -/
def qbfAssign {n₁ n₂ : ℕ} (u : Fin n₁ → Bool) (v : Fin n₂ → Bool) (k : ℕ) : Bool :=
  if h₁ : k < n₁ then u ⟨k, h₁⟩ else if h₂ : k - n₁ < n₂ then v ⟨k - n₁, h₂⟩ else false

lemma qbfAssign_def {n₁ n₂ : ℕ} (u : Fin n₁ → Bool) (v : Fin n₂ → Bool) (k : ℕ) :
    qbfAssign u v k = if h₁ : k < n₁ then u ⟨k, h₁⟩
      else if h₂ : k - n₁ < n₂ then v ⟨k - n₁, h₂⟩ else false := by rfl

@[simp, grind =] lemma qbfAssign_left {n₁ n₂ : ℕ} (u : Fin n₁ → Bool) (v : Fin n₂ → Bool)
    (i : Fin n₁) : qbfAssign u v i.val = u i := by simp [qbfAssign_def, i.isLt]

@[simp, grind =] lemma qbfAssign_right {n₁ n₂ : ℕ} (u : Fin n₁ → Bool) (v : Fin n₂ → Bool)
    (j : Fin n₂) : qbfAssign u v (n₁ + j.val) = v j := by
  simp [qbfAssign_def, show ¬ n₁ + j.val < n₁ by omega, j.isLt]

/-- A $\Pi_2$ quantified Boolean formula $\forall u\, \exists v\, \mathrm{matrix}(u, v)$. -/
@[ext] structure Pi2QBF where
  /-- Number of outer universally quantified variables. -/ numUniv : ℕ
  /-- Number of inner existentially quantified variables. -/ numExist : ℕ
  /-- CNF matrix over variables `0, …, numUniv + numExist - 1`. -/ matrix : CNFFormula

/-- Semantic truth of a `Pi2QBF` formula. -/
def Pi2QBF.Holds (F : Pi2QBF) : Prop :=
  ∀ u : Fin F.numUniv → Bool, ∃ v : Fin F.numExist → Bool,
    CNFFormula.Satisfies (qbfAssign u v) F.matrix

lemma Pi2QBF.holds_def (F : Pi2QBF) : F.Holds = (∀ u : Fin F.numUniv → Bool,
    ∃ v : Fin F.numExist → Bool, CNFFormula.Satisfies (qbfAssign u v) F.matrix) := by rfl

@[simp, grind =] lemma Pi2QBF.holds_iff {F : Pi2QBF} : F.Holds ↔ ∀ u : Fin F.numUniv → Bool,
    ∃ v : Fin F.numExist → Bool, CNFFormula.Satisfies (qbfAssign u v) F.matrix := Iff.rfl

/-- A $\Sigma_2$ quantified Boolean formula
$\exists u\, \forall v\, \neg\,\mathrm{negMatrix}(u, v)$. -/
@[ext] structure Sigma2QBF where
  /-- Number of outer existentially quantified variables. -/ numExist : ℕ
  /-- Number of inner universally quantified variables. -/ numUniv : ℕ
  /-- CNF formula whose negation is the DNF matrix. -/ negMatrix : CNFFormula

/-- Semantic truth of a `Sigma2QBF` formula. -/
def Sigma2QBF.Holds (F : Sigma2QBF) : Prop :=
  ∃ u : Fin F.numExist → Bool, ∀ v : Fin F.numUniv → Bool,
    ¬ CNFFormula.Satisfies (qbfAssign u v) F.negMatrix

lemma Sigma2QBF.holds_def (F : Sigma2QBF) : F.Holds = (∃ u : Fin F.numExist → Bool,
    ∀ v : Fin F.numUniv → Bool, ¬ CNFFormula.Satisfies (qbfAssign u v) F.negMatrix) := by rfl

@[simp, grind =] lemma Sigma2QBF.holds_iff {F : Sigma2QBF} : F.Holds ↔ ∃ u : Fin F.numExist → Bool,
    ∀ v : Fin F.numUniv → Bool, ¬ CNFFormula.Satisfies (qbfAssign u v) F.negMatrix := Iff.rfl

/-- Exact complement duality from $\Pi_2$-QBF to $\Sigma_2$-QBF. -/
theorem Pi2QBF.not_holds_iff_sigma2 (F : Pi2QBF) :
    ¬ F.Holds ↔ (⟨F.numUniv, F.numExist, F.matrix⟩ : Sigma2QBF).Holds := by
  simp only [Pi2QBF.holds_iff, Sigma2QBF.holds_iff]; push Not; rfl

/-- Exact complement duality from $\Sigma_2$-QBF to $\Pi_2$-QBF. -/
theorem Sigma2QBF.not_holds_iff_pi2 (F : Sigma2QBF) :
    ¬ F.Holds ↔ (⟨F.numExist, F.numUniv, F.negMatrix⟩ : Pi2QBF).Holds := by
  simp only [Sigma2QBF.holds_iff, Pi2QBF.holds_iff]; push Not; rfl

/-- Non-vacuity and non-tautology witness for `Pi2QBF.Holds`. -/
theorem exists_pi2QBF_holds_and_not_holds :
    (∃ F : Pi2QBF, F.Holds) ∧ (∃ F : Pi2QBF, ¬ F.Holds) := by
  refine ⟨⟨⟨1, 1, [[(0, false), (1, true)], [(0, true), (1, false)]]⟩, fun u ↦ ⟨u, ?_⟩⟩,
    ⟨⟨1, 1, [[(0, true)], [(0, false)]]⟩, fun h ↦ ?_⟩⟩
  · simp only [CNFFormula.satisfies_iff, Clause.satisfies_iff, Literal.satisfies_iff,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    have h0 : qbfAssign u u 0 = u 0 := qbfAssign_left u u 0
    have h1 : qbfAssign u u 1 = u 0 := qbfAssign_right u u 0
    cases hu : u 0 <;> simp [h0, h1, hu]
  · rcases h (fun _ ↦ false) with ⟨v, hv⟩; have hc := hv [(0, true)] (by simp)
    simp only [Clause.satisfies_iff, Literal.satisfies_iff, List.mem_singleton,
      exists_eq_left] at hc
    rw [show qbfAssign (fun _ : Fin 1 ↦ false) v 0 = false from qbfAssign_left _ v 0] at hc
    cases hc

/-- Non-vacuity and non-tautology witness for `Sigma2QBF.Holds`. -/
theorem exists_sigma2QBF_holds_and_not_holds :
    (∃ F : Sigma2QBF, F.Holds) ∧ (∃ F : Sigma2QBF, ¬ F.Holds) := by
  rcases exists_pi2QBF_holds_and_not_holds with ⟨⟨F₁, h₁⟩, ⟨F₂, h₂⟩⟩
  exact ⟨⟨⟨F₂.numUniv, F₂.numExist, F₂.matrix⟩, F₂.not_holds_iff_sigma2.mp h₂⟩,
    ⟨⟨F₁.numUniv, F₁.numExist, F₁.matrix⟩, fun h ↦ F₁.not_holds_iff_sigma2.mpr h h₁⟩⟩

/-! ### 2. Second Level of the Polynomial Hierarchy (`InCoNP`, `InPi2P`, `InSigma2P`) -/

section PH2
open Turing
variable {α β αΓ βΓ : Type}

/-- Co-nondeterministic polynomial-time decision class ($\mathrm{coNP}_{e_\alpha}$). -/
def InCoNP (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∀ w : List Bool, w.length ≤ q.eval (ea x).length → V (x, w) = true

lemma inCoNP_def (ea : α → List αΓ) (L : Set α) : InCoNP ea L = (∃ (q : Polynomial ℕ)
    (V : α × List Bool → Bool), ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∀ w : List Bool, w.length ≤ q.eval (ea x).length → V (x, w) = true) := by rfl

@[simp, grind =] lemma inCoNP_iff {ea : α → List αΓ} {L : Set α} : InCoNP ea L ↔
    ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
        ∀ x, x ∈ L ↔ ∀ w : List Bool, w.length ≤ q.eval (ea x).length → V (x, w) = true := Iff.rfl

private lemma comp_not_polyTime {ea : α → List αΓ} {f : α → Bool}
    (hf : ComputableInPolyTime ea encodeBool f) :
    ComputableInPolyTime ea encodeBool (Bool.not ∘ f) :=
  let ⟨M⟩ := computableInPolyTime_iff.mp hf
  computableInPolyTime_iff.mpr ⟨M.comp notComputableInPolyTime⟩

/-- Exact complement characterization of $\mathrm{coNP}$: `InCoNP ea L ↔ InNP ea Lᶜ`. -/
theorem inCoNP_iff_compl_inNP {ea : α → List αΓ} {L : Set α} : InCoNP ea L ↔ InNP ea Lᶜ := by
  refine ⟨fun ⟨q, V, hVP, hVL⟩ ↦ ⟨q, Bool.not ∘ V, comp_not_polyTime hVP, fun x ↦ ?_⟩,
    fun ⟨q, V, hVP, hVL⟩ ↦ ⟨q, Bool.not ∘ V, comp_not_polyTime hVP, fun x ↦ ?_⟩⟩
  · simp only [Set.mem_compl_iff, hVL x, Function.comp_apply, Bool.not_eq_true']; push Not; simp
  · rw [show (x ∈ L) ↔ ¬ x ∈ Lᶜ by simp, hVL x]; push Not; simp

/-- Second universal level of the polynomial hierarchy ($\Pi_2^{\mathrm{P}}$). -/
def InPi2P (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (q₁ q₂ : Polynomial ℕ) (V : (α × List Bool) × List Bool → Bool),
    ComputableInPolyTime (encodeProdList (encodeProdList ea id) id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∀ u : List Bool, u.length ≤ q₁.eval (ea x).length →
        ∃ v : List Bool, v.length ≤ q₂.eval (ea x).length ∧ V ((x, u), v) = true

lemma inPi2P_def (ea : α → List αΓ) (L : Set α) : InPi2P ea L = (∃ (q₁ q₂ : Polynomial ℕ)
    (V : (α × List Bool) × List Bool → Bool),
    ComputableInPolyTime (encodeProdList (encodeProdList ea id) id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∀ u : List Bool, u.length ≤ q₁.eval (ea x).length →
        ∃ v : List Bool, v.length ≤ q₂.eval (ea x).length ∧ V ((x, u), v) = true) := by rfl

@[simp, grind =] lemma inPi2P_iff {ea : α → List αΓ} {L : Set α} : InPi2P ea L ↔
    ∃ (q₁ q₂ : Polynomial ℕ) (V : (α × List Bool) × List Bool → Bool),
      ComputableInPolyTime (encodeProdList (encodeProdList ea id) id) encodeBool V ∧
        ∀ x, x ∈ L ↔ ∀ u : List Bool, u.length ≤ q₁.eval (ea x).length →
          ∃ v : List Bool, v.length ≤ q₂.eval (ea x).length ∧ V ((x, u), v) = true := Iff.rfl

/-- Second existential level of the polynomial hierarchy ($\Sigma_2^{\mathrm{P}}$). -/
def InSigma2P (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (q₁ q₂ : Polynomial ℕ) (V : (α × List Bool) × List Bool → Bool),
    ComputableInPolyTime (encodeProdList (encodeProdList ea id) id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∃ u : List Bool, u.length ≤ q₁.eval (ea x).length ∧
        ∀ v : List Bool, v.length ≤ q₂.eval (ea x).length → V ((x, u), v) = true

lemma inSigma2P_def (ea : α → List αΓ) (L : Set α) : InSigma2P ea L = (∃ (q₁ q₂ : Polynomial ℕ)
    (V : (α × List Bool) × List Bool → Bool),
    ComputableInPolyTime (encodeProdList (encodeProdList ea id) id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∃ u : List Bool, u.length ≤ q₁.eval (ea x).length ∧
        ∀ v : List Bool, v.length ≤ q₂.eval (ea x).length → V ((x, u), v) = true) := by rfl

@[simp, grind =] lemma inSigma2P_iff {ea : α → List αΓ} {L : Set α} : InSigma2P ea L ↔
    ∃ (q₁ q₂ : Polynomial ℕ) (V : (α × List Bool) × List Bool → Bool),
      ComputableInPolyTime (encodeProdList (encodeProdList ea id) id) encodeBool V ∧
        ∀ x, x ∈ L ↔ ∃ u : List Bool, u.length ≤ q₁.eval (ea x).length ∧
          ∀ v : List Bool, v.length ≤ q₂.eval (ea x).length → V ((x, u), v) = true := Iff.rfl

/-- Exact complement duality: `InPi2P ea L ↔ InSigma2P ea Lᶜ`. -/
theorem inPi2P_iff_compl_inSigma2P {ea : α → List αΓ} {L : Set α} :
    InPi2P ea L ↔ InSigma2P ea Lᶜ := by
  refine ⟨fun ⟨q₁, q₂, V, hVP, hVL⟩ ↦ ⟨q₁, q₂, Bool.not ∘ V, comp_not_polyTime hVP, fun x ↦ ?_⟩,
    fun ⟨q₁, q₂, V, hVP, hVL⟩ ↦ ⟨q₁, q₂, Bool.not ∘ V, comp_not_polyTime hVP, fun x ↦ ?_⟩⟩
  · simp only [Set.mem_compl_iff, hVL x, Function.comp_apply, Bool.not_eq_true']; push Not; simp
  · rw [show (x ∈ L) ↔ ¬ x ∈ Lᶜ by simp, hVL x]; push Not; simp

/-- Exact complement duality: `InSigma2P ea L ↔ InPi2P ea Lᶜ`. -/
theorem inSigma2P_iff_compl_inPi2P {ea : α → List αΓ} {L : Set α} :
    InSigma2P ea L ↔ InPi2P ea Lᶜ := by rw [inPi2P_iff_compl_inSigma2P, compl_compl]

/-- Every set in $\mathrm{P}$ belongs to $\mathrm{coNP}$. -/
theorem InP.inCoNP {ea : α → List αΓ} {L : Set α} (hL : InP ea L) : InCoNP ea L :=
  inCoNP_iff_compl_inNP.mpr hL.compl.inNP

/-- Every set in $\mathrm{NP}$ belongs to $\Sigma_2^{\mathrm{P}}$. -/
theorem InNP.inSigma2P {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) : InSigma2P ea L := by
  rcases hL with ⟨q, V, hVP, hVL⟩; rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let _ := MV.tm.Γk₀Fin; let _ : Fintype (αΓ ⊕ Bool) := Fintype.ofEquiv _ MV.inputAlphabet
  refine ⟨q, 0, V ∘ Prod.fst, computableInPolyTime_iff.mpr
      ⟨(fstComputableInPolyTime (encodeProdList ea id) (id : List Bool → List Bool)).comp MV⟩,
    fun x ↦ (hVL x).trans ⟨fun ⟨u, hu, hV⟩ ↦ ⟨u, hu, fun _ _ ↦ hV⟩,
      fun ⟨u, hu, hV⟩ ↦ ⟨u, hu, hV [] (by simp)⟩⟩⟩

/-- Every set in $\mathrm{coNP}$ belongs to $\Pi_2^{\mathrm{P}}$. -/
theorem InCoNP.inPi2P {ea : α → List αΓ} {L : Set α} (hL : InCoNP ea L) : InPi2P ea L :=
  inPi2P_iff_compl_inSigma2P.mpr (inCoNP_iff_compl_inNP.mp hL).inSigma2P

/-- Every set in $\mathrm{P}$ belongs to $\Sigma_2^{\mathrm{P}}$. -/
theorem InP.inSigma2P {ea : α → List αΓ} {L : Set α} (hL : InP ea L) : InSigma2P ea L :=
  hL.inNP.inSigma2P

/-- Every set in $\mathrm{P}$ belongs to $\Pi_2^{\mathrm{P}}$. -/
theorem InP.inPi2P {ea : α → List αΓ} {L : Set α} (hL : InP ea L) : InPi2P ea L :=
  hL.inCoNP.inPi2P

private lemma polyTimeManyOneReducible_compl {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} (hred : PolyTimeManyOneReducible ea eb L₁ L₂) :
    PolyTimeManyOneReducible ea eb L₁ᶜ L₂ᶜ :=
  let ⟨f, hf, hfL⟩ := hred; ⟨f, hf, fun x ↦ not_congr (hfL x)⟩

/-- Downward closure of $\mathrm{coNP}$ under polynomial-time many-one reductions. -/
theorem InCoNP.of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} (hred : PolyTimeManyOneReducible ea eb L₁ L₂)
    (h₂ : InCoNP eb L₂) : InCoNP ea L₁ :=
  inCoNP_iff_compl_inNP.mpr
    ((inCoNP_iff_compl_inNP.mp h₂).of_manyOneReducible (polyTimeManyOneReducible_compl hred))

/-- Downward closure of $\Sigma_2^{\mathrm{P}}$ under polynomial-time many-one reductions. -/
theorem InSigma2P.of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} (hred : PolyTimeManyOneReducible ea eb L₁ L₂)
    (h₂ : InSigma2P eb L₂) : InSigma2P ea L₁ := by
  rcases hred with ⟨f, hfP, hfL⟩; rcases computableInPolyTime_iff.mp hfP with ⟨Mf⟩
  rcases h₂ with ⟨q₁, q₂, V, hVP, hVL⟩; rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let _ := Mf.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mf.inputAlphabet
  let _ := MV.tm.Γk₀Fin; let _ : Fintype ((βΓ ⊕ Bool) ⊕ Bool) := Fintype.ofEquiv _ MV.inputAlphabet
  let _ : Fintype (βΓ ⊕ Bool) :=
    Fintype.ofInjective (Sum.inl : (βΓ ⊕ Bool) → (βΓ ⊕ Bool) ⊕ Bool) Sum.inl_injective
  let _ : Fintype βΓ := Fintype.ofInjective (Sum.inl : βΓ → βΓ ⊕ Bool) Sum.inl_injective
  let eaU := encodeProdList ea (id : List Bool → List Bool)
  let Mfst := fstComputableInPolyTime eaU (id : List Bool → List Bool)
  let Msnd := sndComputableInPolyTime eaU (id : List Bool → List Bool)
  let Mfx := (Mfst.comp (fstComputableInPolyTime ea (id : List Bool → List Bool))).comp Mf
  let Mfxu := Mfx.prodMk (Mfst.comp (sndComputableInPolyTime ea (id : List Bool → List Bool)))
  let MV₁ := ((Mfxu.comp (witnessBoundComputableInPolyTime eb q₁)).prodMk
    ((((Mfx.prodMk Msnd).comp (witnessBoundComputableInPolyTime eb q₂)).comp
      notComputableInPolyTime).prodMk ((Mfxu.prodMk Msnd).comp MV) |>.comp
        orComputableInPolyTime)).comp andComputableInPolyTime
  refine ⟨q₁.comp Mf.outputBoundPoly, q₂.comp Mf.outputBoundPoly,
    fun p ↦ decide (p.1.2.length ≤ q₁.eval (eb (f p.1.1)).length) &&
      (!decide (p.2.length ≤ q₂.eval (eb (f p.1.1)).length) || V ((f p.1.1, p.1.2), p.2)),
    computableInPolyTime_iff.mpr ⟨{ MV₁ with outputsFun := fun p ↦ (by
      simpa only [Function.comp_apply, eaU] using MV₁.outputsFun p) }⟩, fun x ↦ ?_⟩
  rw [hfL x, hVL (f x)]
  have hq₁ := (q₁.monotone_eval_nat (Mf.length_output_le x)).trans
    (le_of_eq (Polynomial.eval_comp.symm : q₁.eval _ = (q₁.comp Mf.outputBoundPoly).eval _))
  have hq₂ := (q₂.monotone_eval_nat (Mf.length_output_le x)).trans
    (le_of_eq (Polynomial.eval_comp.symm : q₂.eval _ = (q₂.comp Mf.outputBoundPoly).eval _))
  refine ⟨fun ⟨u, hu, hV⟩ ↦ ⟨u, hu.trans hq₁, fun v _ ↦ by
      by_cases hv : v.length ≤ q₂.eval (eb (f x)).length <;> simp [hu, hv, hV]⟩,
    fun ⟨u, _, hV⟩ ↦ ?_⟩
  have h0 := hV [] (Nat.zero_le _); simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  refine ⟨u, h0.1, fun v hv ↦ ?_⟩; have hv' := hV v (hv.trans hq₂)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at hv'
  exact hv'.2.resolve_left (not_not.mpr hv)

/-- Downward closure of $\Pi_2^{\mathrm{P}}$ under polynomial-time many-one reductions. -/
theorem InPi2P.of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} (hred : PolyTimeManyOneReducible ea eb L₁ L₂)
    (h₂ : InPi2P eb L₂) : InPi2P ea L₁ :=
  inPi2P_iff_compl_inSigma2P.mpr
    ((inPi2P_iff_compl_inSigma2P.mp h₂).of_manyOneReducible (polyTimeManyOneReducible_compl hred))

end PH2
end Computability

/-! ### 3. Space-Bounded Multi-Stack Turing Machines and $\mathrm{PSPACE}$ -/

namespace Turing
open Computability StateTransition

/-- Total space used by a `TM2.Cfg` configuration: the sum of lengths of all stacks. -/
def TM2.Cfg.totalSpace {K : Type*} [Fintype K] {Γ : K → Type*} {Λ σ : Type*}
    (c : TM2.Cfg Γ Λ σ) : ℕ := ∑ k : K, (c.stk k).length

lemma TM2.Cfg.totalSpace_def {K : Type*} [Fintype K] {Γ : K → Type*} {Λ σ : Type*}
    (c : TM2.Cfg Γ Λ σ) : c.totalSpace = ∑ k : K, (c.stk k).length := by rfl

private lemma sum_ite_eq_length {K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    (k₀ : K) (L : List (Γ k₀)) :
    (∑ k : K, (if h : k = k₀ then h ▸ L else []).length) = L.length := by
  rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ _) fun _ _ hk ↦ by simp [hk]]; simp

private lemma sum_length_update {K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    (S : ∀ k, List (Γ k)) (k₀ : K) (u : List (Γ k₀)) :
    (∑ k : K, (Function.update S k₀ u k).length) + (S k₀).length =
      (∑ k : K, (S k).length) + u.length := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ (fun k ↦ (S k).length) (Finset.mem_univ k₀)]
  have h : ∑ k ∈ Finset.univ.erase k₀, (Function.update S k₀ u k).length =
      ∑ k ∈ Finset.univ.erase k₀, (S k).length :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [Function.update_self, h]; omega

private lemma totalSpace_stepAux_le {K : Type*} [DecidableEq K] [Fintype K]
    {Γ : K → Type*} {Λ σ : Type*} (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    (TM2.stepAux s v S).totalSpace ≤ (∑ k : K, (S k).length) + s.pushBound := by
  induction s generalizing v S with
  | push k' f _ ih =>
    simp only [TM2.stepAux, TM2.Stmt.pushBound_push]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    have h2 := sum_length_update S k' (f v :: S k'); simp only [List.length_cons] at h2; omega
  | peek _ _ _ ih => simpa only [TM2.stepAux, TM2.Stmt.pushBound_peek] using ih _ S
  | pop k' f _ ih =>
    simp only [TM2.stepAux, TM2.Stmt.pushBound_pop]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    have h2 := sum_length_update S k' (S k').tail; simp only [List.length_tail] at h2; omega
  | load _ _ ih => simpa only [TM2.stepAux, TM2.Stmt.pushBound_load] using ih _ S
  | branch c _ _ ih₁ ih₂ =>
    simp only [TM2.stepAux, TM2.Stmt.pushBound_branch]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux, TM2.Cfg.totalSpace_def]

private lemma totalSpace_initList (tm : FinTM2) (L : List (tm.Γ tm.k₀)) :
    (let _ := tm.kFin; TM2.Cfg.totalSpace (initList tm L)) = L.length := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; dsimp only [TM2.Cfg.totalSpace]
  rw [Finset.sum_eq_single_of_mem tm.k₀ (Finset.mem_univ _) fun _ _ hk ↦ by simp [initList, hk]]
  simp [initList]

private lemma totalSpace_haltList (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (let _ := tm.kFin; TM2.Cfg.totalSpace (haltList tm L)) = L.length := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; dsimp only [TM2.Cfg.totalSpace]
  rw [Finset.sum_eq_single_of_mem tm.k₁ (Finset.mem_univ _) fun _ _ hk ↦ by simp [haltList, hk]]
  simp [haltList]

/-- Space-bounded multi-stack halting evaluation: `tm` halts on `L` with `L'` while keeping
`TM2.Cfg.totalSpace` at most `S` at every step. -/
def TM2OutputsInSpace (tm : FinTM2) (L : List (tm.Γ tm.k₀))
    (L' : Option (List (tm.Γ tm.k₁))) (S : ℕ) : Prop :=
  let _ := tm.kFin
  ∃ steps : ℕ, (flip bind (TM2.step tm.m))^[steps] (some (initList tm L)) = L'.map (haltList tm) ∧
    ∀ t ≤ steps, ∀ c, (flip bind (TM2.step tm.m))^[t] (some (initList tm L)) = some c →
      c.totalSpace ≤ S

lemma tm2OutputsInSpace_def (tm : FinTM2) (L : List (tm.Γ tm.k₀))
    (L' : Option (List (tm.Γ tm.k₁))) (S : ℕ) : TM2OutputsInSpace tm L L' S = (let _ := tm.kFin
    ∃ steps : ℕ, (flip bind (TM2.step tm.m))^[steps] (some (initList tm L)) = L'.map (haltList tm) ∧
      ∀ t ≤ steps, ∀ c, (flip bind (TM2.step tm.m))^[t] (some (initList tm L)) = some c →
        c.totalSpace ≤ S) := by rfl

@[simp, grind =] lemma tm2OutputsInSpace_iff {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {S : ℕ} : TM2OutputsInSpace tm L L' S ↔ (let _ := tm.kFin
    ∃ steps : ℕ, (flip bind (TM2.step tm.m))^[steps] (some (initList tm L)) = L'.map (haltList tm) ∧
      ∀ t ≤ steps, ∀ c, (flip bind (TM2.step tm.m))^[t] (some (initList tm L)) = some c →
        c.totalSpace ≤ S) := Iff.rfl

/-- Monotone weakening of space bounds for `TM2OutputsInSpace`. -/
theorem TM2OutputsInSpace.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {S₁ S₂ : ℕ}
    (h : TM2OutputsInSpace tm L L' S₁) (hS : S₁ ≤ S₂) : TM2OutputsInSpace tm L L' S₂ :=
  let ⟨steps, hev, hsp⟩ := h; ⟨steps, hev, fun t ht c hc ↦ (hsp t ht c hc).trans hS⟩

/-- Every `TM2OutputsInTime tm L L' T` computation uses at most `L.length + T * tm.stepPushBound`
total stack space. -/
theorem TM2OutputsInTime.outputsInSpace {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {T : ℕ} (h : TM2OutputsInTime tm L L' T) :
    TM2OutputsInSpace tm L L' (L.length + T * tm.stepPushBound) := by
  let _ := tm.kDecidableEq; let _ := tm.kFin
  have hstep : ∀ (t : ℕ) {c c' : tm.Cfg}, (flip bind (TM2.step tm.m))^[t] (some c) = some c' →
      c'.totalSpace ≤ c.totalSpace + t * tm.stepPushBound := fun t ↦ by
    induction t with
    | zero => intro _ _ heq; obtain rfl := Option.some.inj heq; simp
    | succ t ih =>
      intro c c' heq; rcases c with ⟨_ | l, v, S⟩
      · rw [Function.iterate_succ_apply] at heq
        change (flip bind (TM2.step tm.m))^[t] none = some c' at heq
        rw [iterate_bind_none] at heq; cases heq
      · rw [iterate_bind_some_step _ t (rfl : TM2.step tm.m ⟨some l, v, S⟩ = _)] at heq
        have h1 := (totalSpace_stepAux_le (tm.m l) v S).trans
          (Nat.add_le_add_left (tm.pushBound_le_stepPushBound l) _)
        have h2 := ih heq; rw [Nat.succ_mul]
        change (TM2.stepAux (tm.m l) v S).totalSpace ≤
          (⟨some l, v, S⟩ : TM2.Cfg tm.Γ tm.Λ tm.σ).totalSpace + tm.stepPushBound at h1; omega
  refine ⟨h.steps, h.evals_in_steps, fun t ht c hc ↦ ?_⟩
  have hb := hstep t hc; rw [totalSpace_initList] at hb
  exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (ht.trans h.steps_le_m)) _)

private def ReachesInSpace {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (c₁ c₂ : TM2.Cfg Γ Λ σ) (S : ℕ) : Prop :=
  ∃ steps : ℕ, (flip bind (TM2.step M))^[steps] (some c₁) = some c₂ ∧
    ∀ t ≤ steps, ∀ c, (flip bind (TM2.step M))^[t] (some c₁) = some c → c.totalSpace ≤ S

private lemma TM2OutputsInSpace.reaches {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {S : ℕ} (h : TM2OutputsInSpace tm L (some L') S) :
    let _ := tm.kDecidableEq; let _ := tm.kFin
    ReachesInSpace tm.m (initList tm L) (haltList tm L') S := h

section Reaches
variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}
  {M : Λ → TM2.Stmt Γ Λ σ}
private lemma ReachesInSpace.refl {c : TM2.Cfg Γ Λ σ} {S : ℕ} (hc : c.totalSpace ≤ S) :
    ReachesInSpace M c c S :=
  ⟨0, rfl, fun _ ht _ heq ↦ by
    obtain rfl := Nat.eq_zero_of_le_zero ht; obtain rfl := Option.some.inj heq; exact hc⟩

private lemma ReachesInSpace.mono {c₁ c₂ : TM2.Cfg Γ Λ σ} {S₁ S₂ : ℕ}
    (h : ReachesInSpace M c₁ c₂ S₁) (hS : S₁ ≤ S₂) : ReachesInSpace M c₁ c₂ S₂ :=
  let ⟨s, hs, hsp⟩ := h; ⟨s, hs, fun t ht c hc ↦ (hsp t ht c hc).trans hS⟩

private lemma ReachesInSpace.step {c₁ c' c₂ : TM2.Cfg Γ Λ σ} {S : ℕ}
    (hc₁ : c₁.totalSpace ≤ S) (hstep : TM2.step M c₁ = some c')
    (hrest : ReachesInSpace M c' c₂ S) : ReachesInSpace M c₁ c₂ S := by
  rcases hrest with ⟨s, hs, hsp⟩
  refine ⟨s + 1, by rw [iterate_bind_some_step _ s hstep, hs], fun t ht c hc ↦ ?_⟩
  cases t with
  | zero => obtain rfl := Option.some.inj hc; exact hc₁
  | succ t =>
    rw [iterate_bind_some_step _ t hstep] at hc; exact hsp t (Nat.le_of_succ_le_succ ht) c hc

private lemma ReachesInSpace.trans {c₁ c₂ c₃ : TM2.Cfg Γ Λ σ} {S : ℕ}
    (h₁ : ReachesInSpace M c₁ c₂ S) (h₂ : ReachesInSpace M c₂ c₃ S) :
    ReachesInSpace M c₁ c₃ S := by
  rcases h₁ with ⟨s₁, hs₁, hsp₁⟩; rcases h₂ with ⟨s₂, hs₂, hsp₂⟩
  refine ⟨s₂ + s₁, by rw [Function.iterate_add_apply, hs₁, hs₂], fun t ht c hc ↦ ?_⟩
  by_cases hle : t ≤ s₁
  · exact hsp₁ t hle c hc
  · rw [show t = (t - s₁) + s₁ by omega, Function.iterate_add_apply, hs₁] at hc
    exact hsp₂ (t - s₁) (by omega) c hc

private def transferStmt (kSrc kDst : K) (f : Γ kSrc → Γ kDst) (dflt : Option (Γ kDst))
    (getO : σ → Option (Γ kDst)) (setO : Option (Γ kDst) → σ) (lSelf lDone : Λ) :
    TM2.Stmt Γ Λ σ :=
  match dflt with
  | none => .load (fun _ ↦ setO none) (.goto fun _ ↦ lDone)
  | some d => .pop kSrc (fun _ o ↦ setO (o.map f))
      (.branch (fun s ↦ (getO s).isSome)
        (.push kDst (fun s ↦ (getO s).getD d) (.load (fun _ ↦ setO none) (.goto fun _ ↦ lSelf)))
        (.load (fun _ ↦ setO none) (.goto fun _ ↦ lDone)))

private lemma reachesInSpace_transfer (kSrc kDst : K) (hne : kSrc ≠ kDst) (f : Γ kSrc → Γ kDst)
    (dflt : Option (Γ kDst)) (hdflt : Nonempty (Γ kDst) → dflt.isSome = true)
    (getO : σ → Option (Γ kDst)) (setO : Option (Γ kDst) → σ) (hgs : ∀ o, getO (setO o) = o)
    (lSelf lDone : Λ) (hM : M lSelf = transferStmt kSrc kDst f dflt getO setO lSelf lDone)
    (S : ∀ k, List (Γ k)) {B : ℕ} (hB : (∑ k : K, (S k).length) ≤ B) :
    ReachesInSpace M ⟨some lSelf, setO none, S⟩
      ⟨some lDone, setO none, Function.update (Function.update S kSrc []) kDst
        ((S kSrc).reverse.map f ++ S kDst)⟩ B := by
  have heq_nil : ∀ (T : ∀ k, List (Γ k)), T kSrc = [] →
      Function.update (Function.update T kSrc []) kDst ((T kSrc).reverse.map f ++ T kDst) = T :=
    fun T hT ↦ funext fun k ↦ by
      by_cases h1 : k = kDst
      · subst h1; simp [hT]
      · rw [Function.update_of_ne h1]; by_cases h2 : k = kSrc
        · subst h2; simp [hT]
        · rw [Function.update_of_ne h2]
  rcases hd : dflt with _ | d
  · have hnil : S kSrc = [] := by
      cases h : S kSrc with
      | nil => rfl
      | cons x _ => have := hdflt ⟨f x⟩; rw [hd] at this; cases this
    rw [heq_nil S hnil]; refine ReachesInSpace.step hB ?_ (ReachesInSpace.refl hB)
    change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]; simp [transferStmt, hd, TM2.stepAux]
  · generalize hu : S kSrc = u
    induction u generalizing S with
    | nil =>
      have hnil := heq_nil S hu; rw [hu] at hnil; rw [hnil]
      refine ReachesInSpace.step hB ?_ (ReachesInSpace.refl hB)
      change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]
      simp only [transferStmt, hd, TM2.stepAux, hu, List.head?_nil, Option.map_none, hgs,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      exact congrArg some (cfg_ext rfl rfl fun k ↦ by
        dsimp only; by_cases hk : k = kSrc; · subst hk; simp [hu]
        · rw [Function.update_of_ne hk])
    | cons x xs ih =>
      let S' := Function.update (Function.update S kSrc xs) kDst (f x :: S kDst)
      have hS'sp : (∑ k : K, (S' k).length) ≤ B := by
        have h1 := sum_length_update S kSrc xs; rw [hu, List.length_cons] at h1
        have h2 := sum_length_update (Function.update S kSrc xs) kDst (f x :: S kDst)
        rw [Function.update_of_ne hne.symm, List.length_cons] at h2; dsimp only [S']; omega
      have hfin : Function.update (Function.update S' kSrc []) kDst (xs.reverse.map f ++ S' kDst) =
          Function.update (Function.update S kSrc []) kDst
            ((x :: xs).reverse.map f ++ S kDst) := funext fun k ↦ by
        by_cases h1 : k = kDst
        · subst h1; simp [S', List.reverse_cons, List.map_append]
        · rw [Function.update_of_ne h1, Function.update_of_ne h1]
          by_cases h2 : k = kSrc
          · subst h2; simp
          · rw [Function.update_of_ne h2, Function.update_of_ne h2]; simp [S', h1, h2]
      rw [← hfin]; refine ReachesInSpace.step hB ?_ (ih S' hS'sp (by simp [S', hne]))
      change some (TM2.stepAux (M lSelf) _ _) = _; rw [hM]
      simp [transferStmt, hd, TM2.stepAux, hu, hgs, S', Function.update_of_ne hne.symm]
end Reaches

private lemma reachesInSpace_of_liftStmt {K K' : Type} [DecidableEq K] [Fintype K]
    [DecidableEq K'] [Fintype K'] {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ') (getσ : σ' → σ) (setσ : σ' → σ → σ')
    (mkσ : σ → σ') (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (extra : ℕ) (hspace : ∀ S, (∑ k' : K', (mkStk S k').length) = (∑ k : K, (S k).length) + extra)
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    {c₁ c₂ : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ} {S₀ : ℕ} (h : ReachesInSpace M₀ c₁ c₂ S₀) :
    ReachesInSpace M' (liftCfg injK injΛ onHalt mkσ mkStk c₁)
      (liftCfg injK injΛ onHalt mkσ mkStk c₂) (S₀ + extra) := by
  rcases h with ⟨steps, hsteps, hsp⟩
  refine ⟨steps, iterate_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk
      hupdStk M₀ M' hM steps hsteps, fun t ht c hc ↦ ?_⟩
  rcases h₀ : (flip bind (TM2.step M₀))^[t] (some c₁) with _ | c₀
  · have hnone : (flip bind (TM2.step M₀))^[steps] (some c₁) = none := by
      rw [show steps = (steps - t) + t by omega, Function.iterate_add_apply, h₀, iterate_bind_none]
    rw [hsteps] at hnone; cases hnone
  · rw [iterate_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk
      M₀ M' hM t h₀] at hc; obtain rfl := Option.some.inj hc
    have hsp₀ := hsp t ht c₀ h₀
    rw [TM2.Cfg.totalSpace_def] at hsp₀ ⊢; dsimp only [liftCfg]; rw [hspace]
    exact Nat.add_le_add_right hsp₀ extra

end Turing

namespace Computability
open Turing StateTransition

section SpaceClasses
variable {α β γ αΓ βΓ γΓ : Type}

/-- Deterministic space-$S$ computability ($\mathrm{FDSPACE}_{e_\alpha, e_\beta}(S)$). -/
def ComputableInSpace (ea : α → List αΓ) (eb : β → List βΓ) (S : ℕ → ℕ) (f : α → β) : Prop :=
  ∃ (tm : FinTM2) (e₁ : tm.Γ tm.k₀ ≃ αΓ) (e₂ : tm.Γ tm.k₁ ≃ βΓ),
    ∀ a, TM2OutputsInSpace tm ((ea a).map e₁.invFun) (some ((eb (f a)).map e₂.invFun))
      (S (ea a).length)

lemma computableInSpace_def (ea : α → List αΓ) (eb : β → List βΓ) (S : ℕ → ℕ) (f : α → β) :
    ComputableInSpace ea eb S f = (∃ (tm : FinTM2) (e₁ : tm.Γ tm.k₀ ≃ αΓ) (e₂ : tm.Γ tm.k₁ ≃ βΓ),
      ∀ a, TM2OutputsInSpace tm ((ea a).map e₁.invFun) (some ((eb (f a)).map e₂.invFun))
        (S (ea a).length)) := by rfl

@[simp, grind =] lemma computableInSpace_iff {ea : α → List αΓ} {eb : β → List βΓ}
    {S : ℕ → ℕ} {f : α → β} : ComputableInSpace ea eb S f ↔
    ∃ (tm : FinTM2) (e₁ : tm.Γ tm.k₀ ≃ αΓ) (e₂ : tm.Γ tm.k₁ ≃ βΓ),
      ∀ a, TM2OutputsInSpace tm ((ea a).map e₁.invFun) (some ((eb (f a)).map e₂.invFun))
        (S (ea a).length) := Iff.rfl

/-- Monotone weakening of space bounds for `ComputableInSpace`. -/
theorem ComputableInSpace.mono {ea : α → List αΓ} {eb : β → List βΓ} {S₁ S₂ : ℕ → ℕ} {f : α → β}
    (h : ComputableInSpace ea eb S₁ f) (hS : ∀ n, S₁ n ≤ S₂ n) : ComputableInSpace ea eb S₂ f :=
  let ⟨tm, e₁, e₂, hout⟩ := h; ⟨tm, e₁, e₂, fun a ↦ (hout a).mono (hS (ea a).length)⟩

/-- Deterministic polynomial-space computability ($\mathrm{FPSPACE}_{e_\alpha, e_\beta}$). -/
def ComputableInPolySpace (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) : Prop :=
  ∃ p : Polynomial ℕ, ComputableInSpace ea eb (fun n ↦ p.eval n) f

lemma computableInPolySpace_def (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :
    ComputableInPolySpace ea eb f =
      (∃ p : Polynomial ℕ, ComputableInSpace ea eb (fun n ↦ p.eval n) f) := by rfl

@[simp, grind =] lemma computableInPolySpace_iff {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} : ComputableInPolySpace ea eb f ↔
      ∃ p : Polynomial ℕ, ComputableInSpace ea eb (fun n ↦ p.eval n) f := Iff.rfl

/-- Every time-$T$ computable function is computable in space `n + C * T n` for some `C : ℕ`. -/
theorem ComputableInTime.computableInSpace {ea : α → List αΓ} {eb : β → List βΓ}
    {T : ℕ → ℕ} {f : α → β} (hf : ComputableInTime ea eb T f) :
    ∃ C : ℕ, ComputableInSpace ea eb (fun n ↦ n + C * T n) f := by
  rcases hf with ⟨M, hM⟩
  refine ⟨M.tm.stepPushBound, M.tm, M.inputAlphabet, M.outputAlphabet, fun a ↦ ?_⟩
  simpa only [List.length_map, mul_comm] using
    ((M.outputsFun a).mono (hM (ea a).length)).outputsInSpace

/-- Every polynomial-time computable function is computable in polynomial space. -/
theorem ComputableInPolyTime.computableInPolySpace {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (hf : ComputableInPolyTime ea eb f) : ComputableInPolySpace ea eb f := by
  rcases computableInPolyTime_iff_exists_poly.mp hf with ⟨p, hp⟩
  rcases hp.computableInSpace with ⟨C, hC⟩
  exact ⟨Polynomial.X + Polynomial.C C * p, hC.mono fun n ↦ by simp⟩

/-- Closure of `ComputableInPolySpace` under sequential function composition. -/
theorem ComputableInPolySpace.comp {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ} (hf : ComputableInPolySpace ea eb f)
    (hg : ComputableInPolySpace eb ec g) : ComputableInPolySpace ea ec (g ∘ f) := by
  rcases hf with ⟨p₁, tm₁, e₁₀, e₁₁, h₁⟩; rcases hg with ⟨p₂, tm₂, e₂₀, e₂₁, h₂⟩
  let _ := tm₁.kDecidableEq; let _ := tm₂.kDecidableEq
  let _ := tm₁.kFin; let _ := tm₂.kFin; let _ := tm₁.ΛFin; let _ := tm₂.ΛFin
  let _ := tm₁.σFin; let _ := tm₂.σFin; let _ := tm₁.Γk₀Fin; let _ := tm₂.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ e₂₀
  let K' := (tm₁.K ⊕ tm₂.K) ⊕ Unit; let Λ' := (tm₁.Λ ⊕ tm₂.Λ) ⊕ Bool
  let Γ' : K' → Type := fun | .inl (.inl k) => tm₁.Γ k | .inl (.inr k) => tm₂.Γ k | .inr () => βΓ
  let σ' := tm₁.σ × tm₂.σ × Option βΓ; let v₀ : σ' := (tm₁.initialState, tm₂.initialState, none)
  let injK₁ (k : tm₁.K) : K' := .inl (.inl k); let injK₂ (k : tm₂.K) : K' := .inl (.inr k)
  let injΛ₁ (l : tm₁.Λ) : Λ' := .inl (.inl l); let injΛ₂ (l : tm₂.Λ) : Λ' := .inl (.inr l)
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (tm₁.m l)
    | .inr false => transferStmt (injK₁ tm₁.k₁) (.inr ()) e₁₁ (sampleOpt βΓ)
        (fun s ↦ s.2.2) (fun o ↦ (tm₁.initialState, tm₂.initialState, o)) (.inr false) (.inr true)
    | .inr true => transferStmt (.inr ()) (injK₂ tm₂.k₀) e₂₀.invFun (sampleOpt (tm₂.Γ tm₂.k₀))
        (fun s ↦ s.2.2.map e₂₀.invFun) (fun o ↦ (tm₁.initialState, tm₂.initialState, o.map e₂₀))
        (.inr true) (injΛ₂ tm₂.main)
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (tm₂.m l)
  let tmC : FinTM2 :=
    { K := K', k₀ := injK₁ tm₁.k₀, k₁ := injK₂ tm₂.k₁, Γ := Γ', Λ := Λ',
      main := injΛ₁ tm₁.main, σ := σ', initialState := v₀, Γk₀Fin := tm₁.Γk₀Fin, m := prog }
  refine ⟨p₁ + p₂.comp p₁, tmC, e₁₀, e₂₁, fun a ↦ ?_⟩
  let in₁ := (ea a).map e₁₀.invFun; let mid := eb (f a); let out₁ := mid.map e₁₁.invFun
  let in₂ := mid.map e₂₀.invFun; let out₂ := (ec (g (f a))).map e₂₁.invFun
  let Sbd := (p₁ + p₂.comp p₁).eval (ea a).length
  have hmid_le : mid.length ≤ p₁.eval (ea a).length := by
    rcases h₁ a with ⟨steps, hsteps, hsp⟩
    simpa [totalSpace_haltList, out₁] using hsp steps le_rfl (haltList tm₁ out₁) hsteps
  let mk₁ : (∀ k, List (tm₁.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mk₂ : (∀ k, List (tm₂.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  have hp1 := (reachesInSpace_of_liftStmt injK₁ injΛ₁ (some (.inr false))
    (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, tm₂.initialState, none))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) mk₁ (fun _ _ ↦ rfl) (fun S k u ↦ funext fun j ↦ by
      rcases j with (k' | _) | ⟨⟩
      · dsimp only [injK₁]; by_cases hk : k' = k
        · subst hk; simp [mk₁]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mk₁, hk]
      · rfl
      · rfl)
    0 (fun S ↦ by simp [K', mk₁]) (tm₁.m : tm₁.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) _ _) prog
    (fun _ ↦ rfl) (h₁ a).reaches).mono (show _ ≤ Sbd by simp [Sbd])
  have hp2 := (reachesInSpace_of_liftStmt injK₂ injΛ₂ none
    (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (tm₁.initialState, v, none))
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) mk₂ (fun _ _ ↦ rfl) (fun S k u ↦ funext fun j ↦ by
      rcases j with (_ | k') | ⟨⟩
      · rfl
      · dsimp only [injK₂]; by_cases hk : k' = k
        · subst hk; simp [mk₂]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mk₂, hk]
      · rfl)
    0 (fun S ↦ by simp [K', mk₂]) (tm₂.m : tm₂.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) _ _) prog
    (fun _ ↦ rfl) (h₂ (f a)).reaches).mono (by
      have hle := p₂.monotone_eval_nat hmid_le; dsimp only at hle
      change p₂.eval mid.length + 0 ≤ (p₁ + p₂.comp p₁).eval (ea a).length
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Nat.add_zero]; omega)
  let S₁ := mk₁ (haltList tm₁ out₁).stk
  have hr1 := reachesInSpace_transfer (M := prog) (injK₁ tm₁.k₁) (.inr ()) Sum.inl_ne_inr e₁₁
    (sampleOpt βΓ) (fun ⟨x⟩ ↦ sampleOpt_isSome x) (fun s ↦ s.2.2)
    (fun o ↦ (tm₁.initialState, tm₂.initialState, o)) (fun _ ↦ rfl) (.inr false) (.inr true) rfl S₁
    (B := Sbd) (by
      have ht := totalSpace_haltList tm₁ out₁; dsimp only [TM2.Cfg.totalSpace] at ht
      simp only [out₁, List.length_map] at ht
      simp only [K', Fintype.sum_sum_type, S₁, mk₁, List.length_nil, Finset.sum_const_zero,
        Nat.add_zero]; rw [ht]; simp only [Sbd, Polynomial.eval_add]; omega)
  let S₂ : ∀ k', List (Γ' k') := fun | .inr () => mid.reverse | .inl _ => []
  have hS12 : Function.update (Function.update S₁ (injK₁ tm₁.k₁) []) (.inr ())
      ((S₁ (injK₁ tm₁.k₁)).reverse.map e₁₁ ++ S₁ (.inr ())) = S₂ := funext fun j ↦ by
    rcases j with (k | _) | ⟨⟩
    · dsimp only [S₁, S₂, mk₁, haltList, injK₁]; rw [Function.update_of_ne Sum.inl_ne_inr]
      by_cases hk : k = tm₁.k₁
      · subst hk; simp
      · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
    · rfl
    · simp [S₁, S₂, mk₁, haltList, injK₁, out₁, ← List.map_reverse]
  have hr2 := reachesInSpace_transfer (M := prog) (.inr ()) (injK₂ tm₂.k₀) Sum.inr_ne_inl e₂₀.invFun
    (sampleOpt (tm₂.Γ tm₂.k₀)) (fun ⟨x⟩ ↦ sampleOpt_isSome x) (fun s ↦ s.2.2.map e₂₀.invFun)
    (fun o ↦ (tm₁.initialState, tm₂.initialState, o.map e₂₀)) (fun o ↦ by cases o <;> simp)
    (.inr true) (injΛ₂ tm₂.main) rfl S₂ (B := Sbd) (by
      simp [K', S₂, Sbd, Polynomial.eval_add]; omega)
  have hS23 : Function.update (Function.update S₂ (.inr ()) []) (injK₂ tm₂.k₀)
      ((S₂ (.inr ())).reverse.map e₂₀.invFun ++ S₂ (injK₂ tm₂.k₀)) =
      mk₂ (initList tm₂ in₂).stk := funext fun j ↦ by
    rcases j with (_ | k) | ⟨⟩
    · rfl
    · dsimp only [S₂, mk₂, initList, injK₂]; by_cases hk : k = tm₂.k₀
      · subst hk; simp [in₂]
      · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
          Function.update_of_ne Sum.inl_ne_inr]; simp [hk]
    · simp [S₂, mk₂]
  have hinit : initList tmC in₁ = liftCfg (Γ' := Γ') injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, tm₂.initialState, none)) mk₁ (initList tm₁ in₁) :=
    cfg_ext rfl rfl fun j ↦ by
      rcases j with (k | _) | ⟨⟩
      · dsimp only [initList, liftCfg, mk₁, tmC, injK₁]; by_cases hk : k = tm₁.k₀
        · subst hk; simp
        · simp only [hk, dite_false, dite_eq_right fun h ↦ (hk (Sum.inl.inj (Sum.inl.inj h))).elim]
      · rfl
      · rfl
  have hhalt : haltList tmC out₂ = liftCfg (Γ' := Γ') injK₂ injΛ₂ none
      (fun v ↦ (tm₁.initialState, v, none)) mk₂ (haltList tm₂ out₂) :=
    cfg_ext rfl rfl fun j ↦ by
      rcases j with (_ | k) | ⟨⟩
      · rfl
      · dsimp only [haltList, liftCfg, mk₂, tmC, injK₂]; by_cases hk : k = tm₂.k₁
        · subst hk; simp
        · simp only [hk, dite_false, dite_eq_right fun h ↦ (hk (Sum.inr.inj (Sum.inl.inj h))).elim]
      · rfl
  rw [hS12] at hr1; rw [hS23] at hr2; rw [← hinit] at hp1; rw [← hhalt] at hp2
  exact (hp1.trans hr1).trans (hr2.trans hp2)

/-- Deterministic space-$S$ decision class ($\mathrm{DSPACE}_{e_\alpha}(S)$). -/
def InDSPACE (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInSpace ea encodeBool S d

lemma inDSPACE_def (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) : InDSPACE ea S L =
    (∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInSpace ea encodeBool S d) := by rfl

@[simp, grind =] lemma inDSPACE_iff {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α} : InDSPACE ea S L ↔
    ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInSpace ea encodeBool S d := Iff.rfl

/-- Monotone weakening of space bounds for `InDSPACE`. -/
theorem InDSPACE.mono {ea : α → List αΓ} {S₁ S₂ : ℕ → ℕ} {L : Set α}
    (h : InDSPACE ea S₁ L) (hS : ∀ n, S₁ n ≤ S₂ n) : InDSPACE ea S₂ L :=
  let ⟨d, hdL, hdS⟩ := h; ⟨d, hdL, hdS.mono hS⟩

/-- Deterministic polynomial-space decision class ($\mathrm{PSPACE}_{e_\alpha}$). -/
def InPSPACE (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInPolySpace ea encodeBool d

lemma inPSPACE_def (ea : α → List αΓ) (L : Set α) : InPSPACE ea L =
    (∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInPolySpace ea encodeBool d) := by rfl

@[simp, grind =] lemma inPSPACE_iff {ea : α → List αΓ} {L : Set α} : InPSPACE ea L ↔
    ∃ d : α → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ ComputableInPolySpace ea encodeBool d := Iff.rfl

/-- `InPSPACE ea L` iff `InDSPACE ea (fun n ↦ p.eval n) L` for some `p : Polynomial ℕ`. -/
theorem inPSPACE_iff_exists_poly_inDSPACE {ea : α → List αΓ} {L : Set α} :
    InPSPACE ea L ↔ ∃ p : Polynomial ℕ, InDSPACE ea (fun n ↦ p.eval n) L :=
  ⟨fun ⟨d, hdL, p, hp⟩ ↦ ⟨p, d, hdL, hp⟩, fun ⟨p, d, hdL, hp⟩ ↦ ⟨d, hdL, p, hp⟩⟩

/-- Every set in `InDTIME ea T` lies in `InDSPACE ea (fun n ↦ n + C * T n)` for some `C : ℕ`. -/
theorem InDTIME.inDSPACE {ea : α → List αΓ} {T : ℕ → ℕ} {L : Set α} (hL : InDTIME ea T L) :
    ∃ C : ℕ, InDSPACE ea (fun n ↦ n + C * T n) L :=
  let ⟨d, hdL, hdT⟩ := hL; let ⟨C, hC⟩ := hdT.computableInSpace; ⟨C, d, hdL, hC⟩

/-- Every set in $\mathrm{P}$ belongs to $\mathrm{PSPACE}$. -/
theorem InP.inPSPACE {ea : α → List αΓ} {L : Set α} (hL : InP ea L) : InPSPACE ea L :=
  let ⟨d, hdL, hdP⟩ := hL; ⟨d, hdL, hdP.computableInPolySpace⟩

/-- Closure of $\mathrm{PSPACE}$ under set complement. -/
theorem InPSPACE.compl {ea : α → List αΓ} {L : Set α} (hL : InPSPACE ea L) : InPSPACE ea Lᶜ := by
  rcases hL with ⟨d, hdL, hdS⟩
  have hnot := (computableInPolyTime_iff.mpr ⟨notComputableInPolyTime⟩).computableInPolySpace
  exact ⟨Bool.not ∘ d, fun x ↦ by simp [Set.mem_compl_iff, hdL x], hdS.comp hnot⟩

/-- Downward closure of $\mathrm{PSPACE}$ under polynomial-time many-one reductions. -/
theorem InPSPACE.of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} (hred : PolyTimeManyOneReducible ea eb L₁ L₂)
    (h₂ : InPSPACE eb L₂) : InPSPACE ea L₁ := by
  rcases hred with ⟨f, hfP, hfL⟩; rcases h₂ with ⟨d, hdL, hdS⟩
  exact ⟨d ∘ f, fun x ↦ (hfL x).trans (hdL (f x)), hfP.computableInPolySpace.comp hdS⟩

end SpaceClasses

/-! ### 4. Polynomial-Space Bounded-Bitstring Quantifier Elimination -/

private def tritDigit : ℕ → Option Bool | 0 => none | 1 => some false | _ => some true

private def digitVal : Option Bool → ℕ | none => 0 | some false => 1 | some true => 2

private def tritToWord : ℕ → ℕ → List (Option Bool)
  | 0, _ => [] | ℓ + 1, n => tritDigit (n % 3) :: tritToWord ℓ (n / 3)

private def tritVal : List (Option Bool) → ℕ
  | [] => 0 | d :: ds => digitVal d + 3 * tritVal ds

private def incTrits : List (Option Bool) → Option (List (Option Bool))
  | [] => none | none :: ds => some (some false :: ds)
  | some false :: ds => some (some true :: ds) | some true :: ds => (incTrits ds).map (none :: ·)

private lemma length_tritToWord (ℓ n : ℕ) : (tritToWord ℓ n).length = ℓ := by
  induction ℓ generalizing n with | zero => rfl | succ ℓ ih => simp [tritToWord, ih]

private lemma tritToWord_zero (ℓ : ℕ) : tritToWord ℓ 0 = List.replicate ℓ none := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => simp [tritToWord, tritDigit, List.replicate_succ, ih]

private lemma tritToWord_tritVal (ds : List (Option Bool)) :
    tritToWord ds.length (tritVal ds) = ds ∧ tritVal ds < 3 ^ ds.length := by
  induction ds with
  | nil => simp [tritToWord, tritVal]
  | cons d ds ih =>
    rcases d with _ | _ | _ <;> simp only [List.length_cons, tritToWord, tritVal, digitVal,
      pow_succ] <;> [ (simp only [show (0 + 3 * tritVal ds) % 3 = 0 by omega,
        show (0 + 3 * tritVal ds) / 3 = tritVal ds by omega, tritDigit, ih.1, true_and]; omega);
      (simp only [show (1 + 3 * tritVal ds) % 3 = 1 by omega,
        show (1 + 3 * tritVal ds) / 3 = tritVal ds by omega, tritDigit, ih.1, true_and]; omega);
      (simp only [show (2 + 3 * tritVal ds) % 3 = 2 by omega,
        show (2 + 3 * tritVal ds) / 3 = tritVal ds by omega, tritDigit, ih.1, true_and]; omega) ]

private lemma incTrits_tritToWord_succ {ℓ n : ℕ} (h : n + 1 < 3 ^ ℓ) :
    incTrits (tritToWord ℓ n) = some (tritToWord ℓ (n + 1)) := by
  induction ℓ generalizing n with
  | zero => simp at h
  | succ ℓ ih =>
    simp only [tritToWord]; have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · simp [hm, show (n + 1) % 3 = 1 by omega, show (n + 1) / 3 = n / 3 by omega, tritDigit,
        incTrits]
    · simp [hm, show (n + 1) % 3 = 2 by omega, show (n + 1) / 3 = n / 3 by omega, tritDigit,
        incTrits]
    · simp only [hm, show (n + 1) % 3 = 0 by omega, show (n + 1) / 3 = n / 3 + 1 by omega,
        tritDigit, incTrits]; rw [ih (by rw [pow_succ] at h; omega)]; rfl

private lemma incTrits_tritToWord_max (ℓ : ℕ) : incTrits (tritToWord ℓ (3 ^ ℓ - 1)) = none := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    have : 1 ≤ 3 ^ ℓ := Nat.one_le_pow _ _ (by decide)
    simp [tritToWord, show (3 ^ (ℓ + 1) - 1) % 3 = 2 by rw [pow_succ]; omega,
      show (3 ^ (ℓ + 1) - 1) / 3 = 3 ^ ℓ - 1 by rw [pow_succ]; omega, tritDigit, incTrits, ih]

private def decodeOpt {αΓ : Type} : αΓ ⊕ Option Bool → Option (αΓ ⊕ Bool)
  | .inl a => some (.inl a) | .inr (some b) => some (.inr b) | .inr none => none

private abbrev QΓ (αΓ : Type) (tmV : FinTM2) : tmV.K ⊕ Fin 4 → Type
  | .inl k => tmV.Γ k | .inr 0 => αΓ ⊕ Unit | .inr 1 | .inr 2 => αΓ ⊕ Option Bool | .inr 3 => Bool

private abbrev Qσ (αΓ : Type) (tmV : FinTM2) :=
  tmV.σ × Option ((αΓ ⊕ Option Bool) ⊕ tmV.Γ tmV.k₁)

private def quantProg {αΓ : Type} (tmV : FinTM2) (e₁ : tmV.Γ tmV.k₀ ≃ αΓ ⊕ Bool)
    (e₂ : tmV.Γ tmV.k₁ ≃ Bool) :
    tmV.Λ ⊕ Fin 7 → TM2.Stmt (QΓ αΓ tmV) (tmV.Λ ⊕ Fin 7) (Qσ αΓ tmV) :=
  let v₀ : Qσ αΓ tmV := (tmV.initialState, none); let mk o : Qσ αΓ tmV := (tmV.initialState, o)
  let getAB (s : Qσ αΓ tmV) := match s.2 with | some (.inl c) => some c | _ => none
  let setAB (o : Option (αΓ ⊕ Option Bool)) := mk (o.map Sum.inl)
  fun
  | .inr 0 => transferStmt (.inr 0) (.inr 1) (Sum.map id fun _ ↦ none) (some (.inr none))
      getAB setAB (.inr 0) (.inr 1)
  | .inr 1 => .pop (.inr 1) (fun _ o ↦ setAB o) (.branch (fun s ↦ (getAB s).isSome)
      (.push (.inr 2) (fun s ↦ (getAB s).getD (.inr none))
        (.branch (fun s ↦ ((getAB s).bind decodeOpt).isSome)
          (.push (.inl tmV.k₀) (fun s ↦ e₁.invFun (((getAB s).bind decodeOpt).getD (.inr false)))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
          (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1))))
      (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 2)))
  | .inr 2 => transferStmt (.inr 2) (.inr 1) id (some (.inr none)) getAB setAB (.inr 2)
      (.inl tmV.main)
  | .inl l => liftStmt Sum.inl Sum.inl (some (.inr 3)) Prod.fst (fun s v ↦ (v, s.2)) (tmV.m l)
  | .inr 3 => .pop (.inl tmV.k₁) (fun _ o ↦ mk (o.map Sum.inr))
      (.branch (fun s ↦ match s.2 with | some (.inr x) => e₂ x | _ => false)
        (.push (.inr 3) (fun _ ↦ true) (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 6)))
        (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 4)))
  | .inr 4 => .peek (.inr 1) (fun _ o ↦ setAB o)
      (.branch (fun s ↦ match getAB s with | some (.inr _) => true | _ => false)
        (.pop (.inr 1) (fun _ o ↦ setAB o)
          (.branch (fun s ↦ match getAB s with | some (.inr (some true)) => true | _ => false)
            (.push (.inr 2) (fun _ ↦ .inr none) (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 4)))
            (.push (.inr 1) (fun s ↦ match getAB s with
              | some (.inr none) => .inr (some false) | _ => .inr (some true))
              (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 5)))))
        (.push (.inr 3) (fun _ ↦ false) (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 6))))
  | .inr 5 => transferStmt (.inr 2) (.inr 1) id (some (.inr none)) getAB setAB (.inr 5) (.inr 1)
  | .inr 6 => .pop (.inr 1) (fun _ o ↦ setAB o)
      (.branch (fun s ↦ (getAB s).isSome) (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 6))
        (.pop (.inr 2) (fun _ o ↦ setAB o)
          (.branch (fun s ↦ (getAB s).isSome) (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 6))
            (.load (fun _ ↦ v₀) .halt))))

private def qCfg {αΓ : Type} (tmV : FinTM2) (l : Option (tmV.Λ ⊕ Fin 7))
    (k0 : List (tmV.Γ tmV.k₀)) (s0 : List (αΓ ⊕ Unit)) (s1 s2 : List (αΓ ⊕ Option Bool))
    (s3 : List Bool) : TM2.Cfg (QΓ αΓ tmV) (tmV.Λ ⊕ Fin 7) (Qσ αΓ tmV) :=
  let _ := tmV.kDecidableEq
  ⟨l, (tmV.initialState, none), fun
    | .inl k => if h : k = tmV.k₀ then h ▸ k0 else []
    | .inr 0 => s0 | .inr 1 => s1 | .inr 2 => s2 | .inr 3 => s3⟩

private lemma qCfg_sp {αΓ : Type} (tmV : FinTM2) (l : Option (tmV.Λ ⊕ Fin 7))
    (k0 : List (tmV.Γ tmV.k₀)) (s0 : List (αΓ ⊕ Unit)) (s1 s2 : List (αΓ ⊕ Option Bool))
    (s3 : List Bool) : (let _ := tmV.kFin; (qCfg tmV l k0 s0 s1 s2 s3).totalSpace) =
      k0.length + s0.length + s1.length + s2.length + s3.length := by
  let _ := tmV.kDecidableEq; let _ := tmV.kFin
  simp only [TM2.Cfg.totalSpace_def, qCfg, Fintype.sum_sum_type, sum_ite_eq_length,
    Fin.sum_univ_four]; omega

private lemma quant_mv21 {αΓ : Type} (tmV : FinTM2) (e₁ : tmV.Γ tmV.k₀ ≃ αΓ ⊕ Bool)
    (e₂ : tmV.Γ tmV.k₁ ≃ Bool) (Smax : ℕ) (is5 : Bool) (k0 : List (tmV.Γ tmV.k₀))
    (s1 s2 : List (αΓ ⊕ Option Bool)) (hle : k0.length + s1.length + s2.length ≤ Smax) :
    let _ := tmV.kDecidableEq; let _ := tmV.kFin
    ReachesInSpace (quantProg tmV e₁ e₂)
      (qCfg tmV (some (.inr (if is5 then 5 else 2))) k0 [] s1 s2 [])
      (qCfg tmV (some (if is5 then .inr 1 else .inl tmV.main)) k0 [] (s2.reverse ++ s1) [] [])
      Smax := by
  let _ := tmV.kDecidableEq; let _ := tmV.kFin
  have htr := reachesInSpace_transfer (M := quantProg tmV e₁ e₂) (.inr 2) (.inr 1) (by simp) id
    (some (.inr none)) (fun _ ↦ rfl) (fun s ↦ match s.2 with | some (.inl c) => some c | _ => none)
    (fun o ↦ (tmV.initialState, o.map Sum.inl)) (fun o ↦ by cases o <;> rfl)
    (.inr (if is5 then 5 else 2)) (if is5 then .inr 1 else .inl tmV.main) (by cases is5 <;> rfl)
    (qCfg tmV none k0 [] s1 s2 []).stk (B := Smax)
    (by rw [← TM2.Cfg.totalSpace_def, qCfg_sp]; simp; omega)
  have heq : Function.update (Function.update (qCfg tmV none k0 [] s1 s2 []).stk (.inr 2) [])
      (.inr 1) (((qCfg tmV none k0 [] s1 s2 []).stk (.inr 2)).reverse.map id ++
        (qCfg tmV none k0 [] s1 s2 []).stk (.inr 1)) =
      (qCfg tmV none k0 [] (s2.reverse ++ s1) [] []).stk := funext fun j ↦ by
    rcases j with _ | i
    · rfl
    · fin_cases i <;> simp [qCfg]
  rw [heq] at htr; exact htr

private lemma quant_clear {αΓ : Type} (tmV : FinTM2) (e₁ : tmV.Γ tmV.k₀ ≃ αΓ ⊕ Bool)
    (e₂ : tmV.Γ tmV.k₁ ≃ Bool) (Smax : ℕ) (b : Bool) (s1 s2 : List (αΓ ⊕ Option Bool))
    (hle : s1.length + s2.length + 1 ≤ Smax) :
    let _ := tmV.kDecidableEq; let _ := tmV.kFin
    ReachesInSpace (quantProg tmV e₁ e₂) (qCfg tmV (some (.inr 6)) [] [] s1 s2 [b])
      (qCfg tmV none [] [] [] [] [b]) Smax := by
  let _ := tmV.kDecidableEq; let _ := tmV.kFin
  induction s1 with
  | cons _ as ih =>
    simp only [List.length_cons] at hle
    refine ReachesInSpace.step (by rw [qCfg_sp]; simp; omega) ?_ (ih (by omega))
    exact congrArg some (cfg_ext rfl rfl fun j ↦ by
      rcases j with _ | i <;> [rfl; (fin_cases i <;> rfl)])
  | nil =>
    induction s2 with
    | cons _ bs ih =>
      simp only [List.length_nil, List.length_cons] at hle
      refine ReachesInSpace.step (by rw [qCfg_sp]; simp; omega) ?_ (ih (by simp; omega))
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with _ | i <;> [rfl; (fin_cases i <;> rfl)])
    | nil =>
      refine ReachesInSpace.step (by rw [qCfg_sp]; simp at hle ⊢; omega) ?_
        (ReachesInSpace.refl (by rw [qCfg_sp]; simp at hle ⊢; omega))
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with _ | i <;> [rfl; (fin_cases i <;> rfl)])

private lemma quant_evalOne {α αΓ : Type} {ea : α → List αΓ} {V : α × List Bool → Bool}
    (tmV : FinTM2) (e₁ : tmV.Γ tmV.k₀ ≃ αΓ ⊕ Bool) (e₂ : tmV.Γ tmV.k₁ ≃ Bool) (pV : Polynomial ℕ)
    (hOutV : ∀ p, TM2OutputsInSpace tmV ((encodeProdList ea id p).map e₁.invFun)
      (some ((encodeBool (V p)).map e₂.invFun)) (pV.eval (encodeProdList ea id p).length))
    (x : α) (B : ℕ) (u : List (Option Bool)) (hu : u.length = B) :
    let _ := tmV.kDecidableEq; let _ := tmV.kFin
    ReachesInSpace (quantProg tmV e₁ e₂)
      (qCfg tmV (some (.inr 1)) [] [] (u.map Sum.inr ++ (ea x).reverse.map Sum.inl) [] [])
      (qCfg tmV (some (if V (x, u.reverse.filterMap id) then .inr 6 else .inr 4)) [] []
        (u.map Sum.inr ++ (ea x).reverse.map Sum.inl) []
        (if V (x, u.reverse.filterMap id) then [true] else []))
      (2 * ((ea x).length + B) + pV.eval ((ea x).length + B) + 1) := by
  let _ := tmV.kDecidableEq; let _ := tmV.kFin; let prog := quantProg tmV e₁ e₂
  let L := ea x; let N := L.length + B; let Smax := 2 * N + pV.eval N + 1
  let tape : List (αΓ ⊕ Option Bool) := u.map Sum.inr ++ L.reverse.map Sum.inl
  let w := u.reverse.filterMap id
  have h1 : ∀ (a b : List (αΓ ⊕ Option Bool)) (k0 : List (tmV.Γ tmV.k₀)),
      a.length + b.length = tape.length → k0.length ≤ b.length →
      ReachesInSpace prog (qCfg tmV (some (.inr 1)) k0 [] a b [])
        (qCfg tmV (some (.inr 2)) ((a.reverse.filterMap decodeOpt).map e₁.invFun ++ k0) [] []
          (a.reverse ++ b) []) Smax := fun a ↦ by
    induction a with
    | nil =>
      intro b k0 hl hk0; simp only [List.length_nil] at hl
      refine ReachesInSpace.step (by rw [qCfg_sp]; simp [tape, Smax, N, L, hu] at hl ⊢; omega) ?_
        (ReachesInSpace.refl (by rw [qCfg_sp]; simp [tape, Smax, N, L, hu] at hl ⊢; omega))
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with _ | i <;> [rfl; (fin_cases i <;> rfl)])
    | cons c cs ih =>
      intro b k0 hl hk0
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at hl ⊢
      cases hd : decodeOpt c with
      | none =>
        simp only [List.append_nil]
        refine ReachesInSpace.step (by rw [qCfg_sp]; simp [tape, Smax, N, L, hu] at hl ⊢; omega) ?_
          (ih (c :: b) k0 (by simp; omega) (by simp; omega))
        change some (TM2.stepAux (prog (.inr 1)) _ _) = _
        simp only [prog, quantProg, TM2.stepAux, qCfg, Option.bind_some, hd, Option.isSome_none,
          Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false, List.head?_cons,
          List.tail_cons, Option.map_some]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with _ | i <;> [rfl; (fin_cases i <;> rfl)])
      | some z =>
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append]
        refine ReachesInSpace.step (by rw [qCfg_sp]; simp [tape, Smax, N, L, hu] at hl ⊢; omega) ?_
          (ih (c :: b) (e₁.invFun z :: k0) (by simp; omega) (by simp; omega))
        change some (TM2.stepAux (prog (.inr 1)) _ _) = _
        simp only [prog, quantProg, TM2.stepAux, qCfg, Option.bind_some, hd, Option.isSome_some,
          Option.getD_some, Bool.cond_true, List.head?_cons, List.tail_cons, Option.map_some]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with k | i
          · by_cases h : k = tmV.k₀ <;> [subst h; skip] <;> simp [*]
          · fin_cases i <;> rfl)
  let inV := (encodeProdList ea id (x, w)).map e₁.invFun
  have hft : tape.reverse.filterMap decodeOpt = encodeProdList ea id (x, w) := by
    have hfm : ∀ ds : List (Option Bool), (ds.map (Sum.inr (α := αΓ))).filterMap decodeOpt =
        (ds.filterMap id).map (Sum.inr (α := αΓ)) := fun ds ↦ by
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        cases d <;> simp only [List.map_cons, List.filterMap_cons, decodeOpt]
        · exact ih
        · exact congrArg _ ih
    simp only [tape, List.reverse_append, List.filterMap_append, encodeProdList_apply, L, w, id_eq]
    rw [← List.map_reverse, ← List.map_reverse, List.reverse_reverse, hfm]
    congr 1; simp [List.filterMap_map, decodeOpt]
  have hw_le : w.length ≤ B := by simpa [w, hu] using List.length_filterMap_le id u.reverse
  have hp1 := h1 tape [] [] (by simp) (by simp)
  rw [List.append_nil, List.append_nil, hft] at hp1
  have hp2 := quant_mv21 tmV e₁ e₂ Smax false inV [] tape.reverse (by
    simp [inV, tape, Smax, N, L]; omega)
  simp only [Bool.false_eq_true, ite_false, List.reverse_reverse, List.append_nil] at hp2
  let mkV : (∀ k, List (tmV.Γ k)) → ∀ k', List (QΓ αΓ tmV k') := fun S ↦ fun
    | .inl k => S k | .inr 1 => tape | .inr _ => []
  have hv := (reachesInSpace_of_liftStmt Sum.inl Sum.inl (some (.inr 3))
    Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    mkV (fun _ _ ↦ rfl) (fun S k v ↦ funext fun j ↦ by
      rcases j with k' | i
      · by_cases hk : k' = k
        · subst hk; simp [mkV]
        · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h))]; simp [mkV, hk]
      · fin_cases i <;> rfl)
    tape.length (fun S ↦ by simp [mkV, Fin.sum_univ_four])
    (tmV.m : tmV.Λ → TM2.Stmt (fun k ↦ QΓ αΓ tmV (.inl k)) tmV.Λ tmV.σ) prog (fun _ ↦ rfl)
    (hOutV (x, w)).reaches).mono (by
      have hle := pV.monotone_eval_nat (show (encodeProdList ea id (x, w)).length ≤ N by
        simp [N, L]; omega)
      dsimp only [N, L] at hle
      change pV.eval (encodeProdList ea id (x, w)).length + tape.length ≤ Smax
      simp only [tape, List.length_append, List.length_map, List.length_reverse, Smax, N, L]; omega)
  have h3 : ReachesInSpace prog
      (liftCfg (Γ' := QΓ αΓ tmV) Sum.inl Sum.inl (some (.inr 3)) (fun v ↦ (v, none)) mkV
        (haltList tmV ((encodeBool (V (x, w))).map e₂.invFun)))
      (qCfg tmV (some (if V (x, w) then .inr 6 else .inr 4)) [] [] tape []
        (if V (x, w) then [true] else [])) Smax := by
    refine ReachesInSpace.step ?_ ?_ (ReachesInSpace.refl (by
      rw [qCfg_sp]; split_ifs <;> simp [tape, Smax, N, L, hu] <;> omega))
    · have h1t := totalSpace_haltList tmV ((encodeBool (V (x, w))).map e₂.invFun)
      dsimp only [TM2.Cfg.totalSpace] at h1t ⊢; dsimp only [liftCfg]
      simp only [Fintype.sum_sum_type, mkV, Fin.sum_univ_four, List.length_nil, tape,
        List.length_append, List.length_map, List.length_reverse]
      rw [h1t]; simp [encodeBool, Smax, N, L, hu]; omega
    · have hst : ∀ b : Bool, mkV (haltList tmV ((encodeBool b).map e₂.symm)).stk (.inl tmV.k₁) =
          [e₂.symm b] := fun b ↦ by simp [mkV, haltList, encodeBool]
      cases hVw : V (x, w) <;>
      · change some (TM2.stepAux (prog (.inr 3)) _ _) = _
        simp only [prog, quantProg, TM2.stepAux, Equiv.invFun_as_coe, hst, List.head?_cons,
          Option.map_some, Equiv.apply_symm_apply, Bool.cond_true, Bool.cond_false, List.tail_cons]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with k | i
          · dsimp only [qCfg]; try rw [Function.update_of_ne Sum.inl_ne_inr]
            have hnil : ∀ {a b : tmV.K} (h : a = b), (h ▸ ([] : List (tmV.Γ a))) = [] :=
              fun h ↦ by cases h; rfl
            by_cases hk : k = tmV.k₁
            · subst hk; simp only [Function.update_self]; split_ifs with h0
              · exact (hnil h0.symm).symm
              · rfl
            · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h))]
              simp only [mkV, haltList, hk, dite_false]; split_ifs with h0
              · exact (hnil h0.symm).symm
              · rfl
          · fin_cases i <;> rfl)
  have h2v : qCfg tmV (some (.inl tmV.main)) inV [] tape [] [] =
      liftCfg (Γ' := QΓ αΓ tmV) Sum.inl Sum.inl (some (.inr 3)) (fun v ↦ (v, none)) mkV
        (initList tmV inV) := cfg_ext rfl rfl fun j ↦ by
    rcases j with k | i
    · dsimp only [qCfg, liftCfg, mkV, initList]
      by_cases h : k = tmV.k₀ <;> [subst h; skip] <;> simp [*]
    · fin_cases i <;> rfl
  rw [h2v] at hp2; exact (hp1.trans hp2).trans (hv.trans h3)

private lemma quant_inc {αΓ : Type} (tmV : FinTM2) (e₁ : tmV.Γ tmV.k₀ ≃ αΓ ⊕ Bool)
    (e₂ : tmV.Γ tmV.k₁ ≃ Bool) (L : List αΓ) (B Smax : ℕ) (hS : L.length + B + 1 ≤ Smax)
    (u : List (Option Bool)) (m : ℕ) (hlen : u.length + m = B) :
    let _ := tmV.kDecidableEq; let _ := tmV.kFin
    let tail := L.reverse.map (Sum.inl (β := Option Bool))
    ReachesInSpace (quantProg tmV e₁ e₂)
      (qCfg tmV (some (.inr 4)) [] [] (u.map Sum.inr ++ tail) (List.replicate m (.inr none)) [])
      (match incTrits u with
        | some u' => qCfg tmV (some (.inr 1)) [] []
            ((List.replicate m none ++ u').map Sum.inr ++ tail) [] []
        | none => qCfg tmV (some (.inr 6)) [] [] tail (List.replicate B (.inr none)) [false])
      Smax := by
  let _ := tmV.kDecidableEq; let _ := tmV.kFin; let prog := quantProg tmV e₁ e₂
  let tail : List (αΓ ⊕ Option Bool) := L.reverse.map Sum.inl
  have h5 : ∀ (m' : ℕ) (dst : List (αΓ ⊕ Option Bool)), m' + dst.length ≤ L.length + B →
      ReachesInSpace prog (qCfg tmV (some (.inr 5)) [] [] dst (List.replicate m' (.inr none)) [])
        (qCfg tmV (some (.inr 1)) [] [] (List.replicate m' (.inr none) ++ dst) [] []) Smax :=
    fun m' dst hle ↦ (by
      simpa only [ite_true, List.reverse_replicate] using
        quant_mv21 tmV e₁ e₂ Smax true [] dst (List.replicate m' (.inr none)) (by simp; omega))
  induction u generalizing m with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, List.map_nil, List.nil_append, incTrits] at hlen ⊢
    subst hlen
    refine ReachesInSpace.step (by rw [qCfg_sp]; simp; omega) ?_
      (ReachesInSpace.refl (by rw [qCfg_sp]; simp; omega))
    change some (TM2.stepAux (prog (.inr 4)) _ _) = _
    cases hL : L.reverse with
    | nil =>
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with _ | i <;> [rfl; (fin_cases i <;> simp [prog, quantProg, TM2.stepAux, qCfg])])
    | cons _ _ =>
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with _ | i <;> [rfl; (fin_cases i <;> simp [prog, quantProg, TM2.stepAux, qCfg])])
  | cons d ds ih =>
    simp only [List.length_cons] at hlen
    rcases d with _ | (_ | _)
    · simp only [incTrits, List.map_cons, List.cons_append]
      have h5' := h5 m (.inr (some false) :: (ds.map Sum.inr ++ tail)) (by simp [tail]; omega)
      rw [show List.replicate m (.inr none) ++ .inr (some false) :: (ds.map Sum.inr ++ tail) =
        (List.replicate m none ++ some false :: ds).map Sum.inr ++ tail by
          simp [List.map_replicate, List.append_assoc]] at h5'
      refine ReachesInSpace.step (by rw [qCfg_sp]; simp; omega) ?_ h5'
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with _ | i <;>
          [rfl; (fin_cases i <;> simp [quantProg, TM2.stepAux, qCfg, tail, List.map_reverse])])
    · simp only [incTrits, List.map_cons, List.cons_append]
      have h5' := h5 m (.inr (some true) :: (ds.map Sum.inr ++ tail)) (by simp [tail]; omega)
      rw [show List.replicate m (.inr none) ++ .inr (some true) :: (ds.map Sum.inr ++ tail) =
        (List.replicate m none ++ some true :: ds).map Sum.inr ++ tail by
          simp [List.map_replicate, List.append_assoc]] at h5'
      refine ReachesInSpace.step (by rw [qCfg_sp]; simp; omega) ?_ h5'
      exact congrArg some (cfg_ext rfl rfl fun j ↦ by
        rcases j with _ | i <;>
          [rfl; (fin_cases i <;> simp [quantProg, TM2.stepAux, qCfg, tail, List.map_reverse])])
    · have hih := ih (m + 1) (by omega)
      refine ReachesInSpace.step
        (c' := qCfg tmV (some (.inr 4)) [] [] (ds.map Sum.inr ++ tail)
          (List.replicate (m + 1) (.inr none)) []) (by rw [qCfg_sp]; simp; omega) ?_ ?_
      · exact congrArg some (cfg_ext rfl rfl fun j ↦ by rcases j with _ | i <;>
          [rfl; (fin_cases i <;> simp [quantProg, TM2.stepAux, qCfg, List.replicate_succ,
            tail, List.map_reverse])])
      · rcases hbi : incTrits ds with _ | ds' <;>
          simp only [incTrits, hbi, Option.map_none, Option.map_some] at hih ⊢
        · exact hih
        · simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using hih

private lemma existsBitstring_aux {α αΓ : Type} {ea : α → List αΓ} {V : α × List Bool → Bool}
    (hV : ComputableInPolySpace (encodeProdList ea id) encodeBool V) :
    ∃ d : α × ℕ → Bool,
      (∀ p, d p = true ↔ ∃ w : List Bool, w.length ≤ p.2 ∧ V (p.1, w) = true) ∧
      ComputableInPolySpace (encodeProdList ea unaryUnit) encodeBool d := by
  classical
  rcases hV with ⟨pV, tmV, e₁, e₂, hOutV⟩
  let _ := tmV.kDecidableEq; let _ := tmV.kFin; let _ := tmV.ΛFin
  let _ := tmV.σFin; let _ := tmV.Γk₀Fin
  let _ : Fintype (αΓ ⊕ Bool) := Fintype.ofEquiv _ e₁
  let _ : Fintype αΓ := Fintype.ofInjective (Sum.inl : αΓ → αΓ ⊕ Bool) Sum.inl_injective
  let _ : Fintype (tmV.Γ tmV.k₁) := Fintype.ofEquiv Bool e₂.symm
  let prog := quantProg tmV e₁ e₂
  let tmQ : FinTM2 :=
    { K := tmV.K ⊕ Fin 4, k₀ := .inr 0, k₁ := .inr 3, Γ := QΓ αΓ tmV, Λ := tmV.Λ ⊕ Fin 7,
      main := .inr 0, σ := Qσ αΓ tmV, initialState := (tmV.initialState, none),
      Γk₀Fin := inferInstanceAs (Fintype (αΓ ⊕ Unit)), m := prog }
  let d : α × ℕ → Bool := fun p ↦ decide (∃ w : List Bool, w.length ≤ p.2 ∧ V (p.1, w) = true)
  refine ⟨d, fun _ ↦ Iff.of_eq decide_eq_true_eq,
    Polynomial.C 2 * Polynomial.X + pV + Polynomial.C 1,
    tmQ, Equiv.refl (αΓ ⊕ Unit), Equiv.refl Bool, fun ⟨x, B⟩ ↦ ?_⟩
  let L := ea x; let N := L.length + B; let Smax := 2 * N + pV.eval N + 1
  let tail : List (αΓ ⊕ Option Bool) := L.reverse.map Sum.inl
  have hSval : (Polynomial.C 2 * Polynomial.X + pV + Polynomial.C 1).eval
      (encodeProdList ea unaryUnit (x, B)).length = Smax := by simp [Smax, N, L, unaryUnit]
  let Tail : ℕ → Prop := fun n ↦
    ∃ j, n ≤ j ∧ j < 3 ^ B ∧ V (x, (tritToWord B j).reverse.filterMap id) = true
  have hloop : ∀ (k n : ℕ), n + k + 1 = 3 ^ B →
      ReachesInSpace prog (qCfg tmV (some (.inr 1)) [] []
          ((tritToWord B n).map Sum.inr ++ tail) [] [])
        (qCfg tmV none [] [] [] [] [decide (Tail n)]) Smax := fun k ↦ by
    induction k with
    | zero =>
      intro n hn; obtain rfl : n = 3 ^ B - 1 := by omega
      have hev := quant_evalOne tmV e₁ e₂ pV hOutV x B (tritToWord B (3 ^ B - 1))
        (length_tritToWord B _)
      cases hVw : V (x, (tritToWord B (3 ^ B - 1)).reverse.filterMap id) with
      | true =>
        rw [hVw] at hev; have h1 : 1 ≤ 3 ^ B := Nat.one_le_pow _ _ (by decide)
        rw [decide_eq_true ⟨_, le_rfl, by omega, hVw⟩]
        exact hev.trans (quant_clear tmV e₁ e₂ Smax true _ []
          (by simp [length_tritToWord, Smax, N, L]; omega))
      | false =>
        rw [hVw] at hev
        rw [decide_eq_false fun ⟨j, _, _, hVj⟩ ↦ by
          obtain rfl : j = 3 ^ B - 1 := by omega
          rw [hVw] at hVj; cases hVj]
        have hi := quant_inc tmV e₁ e₂ L B Smax (by simp [Smax, N]; omega)
          (tritToWord B (3 ^ B - 1)) 0 (by rw [length_tritToWord, Nat.add_zero])
        rw [incTrits_tritToWord_max B] at hi
        exact (hev.trans hi).trans (quant_clear tmV e₁ e₂ Smax false tail _
          (by simp [tail, Smax, N]; omega))
    | succ k ihk =>
      intro n hn
      have hev := quant_evalOne tmV e₁ e₂ pV hOutV x B (tritToWord B n) (length_tritToWord B n)
      cases hVw : V (x, (tritToWord B n).reverse.filterMap id) with
      | true =>
        rw [hVw] at hev; rw [decide_eq_true ⟨n, le_rfl, by omega, hVw⟩]
        exact hev.trans (quant_clear tmV e₁ e₂ Smax true _ []
          (by simp [length_tritToWord, Smax, N, L]; omega))
      | false =>
        rw [hVw] at hev
        have hdec : decide (Tail n) = decide (Tail (n + 1)) := decide_eq_decide.mpr
          ⟨fun ⟨j, hge, hlt, hVj⟩ ↦ by
              by_cases hnj : j = n
              · subst hnj; rw [hVw] at hVj; cases hVj
              · exact ⟨j, by omega, hlt, hVj⟩,
            fun ⟨j, hge, hlt, hVj⟩ ↦ ⟨j, by omega, hlt, hVj⟩⟩
        rw [hdec]
        have hi := quant_inc tmV e₁ e₂ L B Smax (by simp [Smax, N]; omega) (tritToWord B n) 0
          (by rw [length_tritToWord, Nat.add_zero])
        rw [incTrits_tritToWord_succ (by omega)] at hi
        simp only [List.replicate_zero, List.nil_append] at hi
        exact (hev.trans hi).trans (ihk (n + 1) (by omega))
  let S0 := (initList tmQ (encodeProdList ea unaryUnit (x, B))).stk
  have h0 := reachesInSpace_transfer (M := prog) (.inr 0) (.inr 1) (by simp)
    (Sum.map id fun _ ↦ none) (some (.inr none)) (fun _ ↦ rfl)
    (fun s ↦ match s.2 with | some (.inl c) => some c | _ => none)
    (fun o ↦ (tmV.initialState, o.map Sum.inl)) (fun o ↦ by cases o <;> rfl) (.inr 0) (.inr 1) rfl
    S0 (B := Smax) (by
      have ht := totalSpace_initList tmQ (encodeProdList ea unaryUnit (x, B))
      dsimp only [TM2.Cfg.totalSpace] at ht; rw [ht]; simp [Smax, N, L, unaryUnit]; omega)
  have h0stk : Function.update (Function.update S0 (.inr 0) []) (.inr 1)
      ((S0 (.inr 0)).reverse.map (Sum.map id fun _ ↦ none) ++ S0 (.inr 1)) =
      (qCfg tmV none [] [] ((tritToWord B 0).map Sum.inr ++ tail) [] []).stk := funext fun j ↦ by
    rcases j with k | i
    · dsimp only [S0, initList, tmQ, qCfg]
      rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne Sum.inl_ne_inr]
      by_cases h : k = tmV.k₀ <;> [subst h; skip] <;> simp [*]
    · fin_cases i <;> simp [S0, initList, tmQ, qCfg, encodeProdList_apply, unaryUnit,
        tritToWord_zero, tail, L, List.map_reverse, Function.comp_def, List.map_replicate]
  have hdec0 : decide (Tail 0) = d (x, B) := decide_eq_decide.mpr
    ⟨fun ⟨j, _, _, hVj⟩ ↦ ⟨(tritToWord B j).reverse.filterMap id, by
        simpa [length_tritToWord] using List.length_filterMap_le id (tritToWord B j).reverse, hVj⟩,
     fun ⟨w, hw, hVw⟩ ↦ by
      let ds := (w.map some ++ List.replicate (B - w.length) none).reverse
      have hlen : ds.length = B := by simp [ds]; omega
      rcases tritToWord_tritVal ds with ⟨htw, hlt⟩; rw [hlen] at htw hlt
      refine ⟨tritVal ds, Nat.zero_le _, hlt, ?_⟩
      have hfm : (List.replicate (B - w.length) (none : Option Bool)).filterMap id = [] := by
        induction (B - w.length) with | zero => rfl | succ _ _ => simp
      rw [htw]; simp only [ds, List.reverse_reverse, List.filterMap_append, List.filterMap_map,
        Function.comp_def, hfm, List.append_nil]; simpa using hVw⟩
  have hhalt : qCfg tmV none [] [] [] [] [d (x, B)] = haltList tmQ [d (x, B)] :=
    cfg_ext rfl rfl fun j ↦ by
      rcases j with k | i
      · dsimp only [haltList, tmQ, qCfg]
        by_cases h : k = tmV.k₀ <;> [subst h; skip] <;> simp [*]
      · fin_cases i <;> rfl
  have hloop0 := hloop (3 ^ B - 1) 0
    (by rw [Nat.zero_add]; exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)))
  rw [hdec0, hhalt] at hloop0; simp only [h0stk, Option.map_none] at h0
  dsimp only
  rw [show (encodeProdList ea unaryUnit (x, B)).map (Equiv.refl _).invFun =
      encodeProdList ea unaryUnit (x, B) by simp,
    show (encodeBool (d (x, B))).map (Equiv.refl _).invFun = [d (x, B)] by simp [encodeBool],
    hSval]
  exact h0.trans hloop0

/-- Polynomial-space bounded-bitstring existential quantifier elimination: if `V : α × List Bool →
Bool` is computable in polynomial space under `encodeProdList ea id`, then the bounded existential
query `∃ w, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true` is decided in polynomial space. -/
theorem existsBitstringComputableInPolySpace {α αΓ : Type} {ea : α → List αΓ} (q : Polynomial ℕ)
    {V : α × List Bool → Bool} (hV : ComputableInPolySpace (encodeProdList ea id) encodeBool V) :
    ∃ d : α → Bool,
      (∀ x, d x = true ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true) ∧
      ComputableInPolySpace ea encodeBool d := by
  rcases hV with ⟨pV, tmV, e₁, e₂, hOutV⟩
  let _ := tmV.Γk₀Fin; let _ : Fintype (αΓ ⊕ Bool) := Fintype.ofEquiv _ e₁
  let _ : Fintype αΓ := Fintype.ofInjective (Sum.inl : αΓ → αΓ ⊕ Bool) Sum.inl_injective
  have hPair : ComputableInPolyTime ea (encodeProdList ea unaryUnit)
      (fun x ↦ (x, q.eval (ea x).length)) :=
    computableInPolyTime_iff.mpr ⟨(idComputableInPolyTime ea).prodMk (evalPolyUnary ea q)⟩
  rcases existsBitstring_aux ⟨pV, tmV, e₁, e₂, hOutV⟩ with ⟨dQ, hdQ, hdQS⟩
  exact ⟨fun x ↦ dQ (x, q.eval (ea x).length), fun x ↦ hdQ (x, q.eval (ea x).length),
    hPair.computableInPolySpace.comp hdQS⟩

/-- Every set in $\mathrm{NP}$ belongs to $\mathrm{PSPACE}$. -/
theorem InNP.inPSPACE {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) :
    InPSPACE ea L := by
  rcases hL with ⟨q, V, hVP, hVL⟩
  rcases existsBitstringComputableInPolySpace q hVP.computableInPolySpace with ⟨d, hd, hdS⟩
  exact ⟨d, fun x ↦ (hVL x).trans (hd x).symm, hdS⟩

/-- Every set in $\mathrm{coNP}$ belongs to $\mathrm{PSPACE}$. -/
theorem InCoNP.inPSPACE {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InCoNP ea L) :
    InPSPACE ea L := by simpa only [compl_compl] using (inCoNP_iff_compl_inNP.mp hL).inPSPACE.compl

/-- Every set in $\Sigma_2^{\mathrm{P}}$ belongs to $\mathrm{PSPACE}$. -/
theorem InSigma2P.inPSPACE {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InSigma2P ea L) :
    InPSPACE ea L := by
  rcases hL with ⟨q₁, q₂, V, hVP, hVL⟩; rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let _ := MV.tm.Γk₀Fin; let _ : Fintype ((αΓ ⊕ Bool) ⊕ Bool) := Fintype.ofEquiv _ MV.inputAlphabet
  let _ : Fintype (αΓ ⊕ Bool) :=
    Fintype.ofInjective (Sum.inl : (αΓ ⊕ Bool) → (αΓ ⊕ Bool) ⊕ Bool) Sum.inl_injective
  let _ : Fintype αΓ := Fintype.ofInjective (Sum.inl : αΓ → αΓ ⊕ Bool) Sum.inl_injective
  let eaU := encodeProdList ea (id : List Bool → List Bool)
  let Mxv := ((fstComputableInPolyTime eaU (id : List Bool → List Bool)).comp
    (fstComputableInPolyTime ea (id : List Bool → List Bool))).prodMk
    (sndComputableInPolyTime eaU (id : List Bool → List Bool))
  let MV' := ((Mxv.comp (witnessBoundComputableInPolyTime ea q₂)).prodMk
    (MV.comp notComputableInPolyTime)).comp andComputableInPolyTime
  let V' : (α × List Bool) × List Bool → Bool :=
    fun p ↦ decide (p.2.length ≤ q₂.eval (ea p.1.1).length) && !V p
  have hV'P : ComputableInPolyTime (encodeProdList eaU id) encodeBool V' :=
    computableInPolyTime_iff.mpr ⟨{ MV' with outputsFun := fun p ↦ (by
      simpa only [Function.comp_apply, V'] using MV'.outputsFun p) }⟩
  rcases existsBitstringComputableInPolySpace q₂ hV'P.computableInPolySpace with ⟨d₁, hd₁, hd₁S⟩
  have hNot := (computableInPolyTime_iff.mpr ⟨notComputableInPolyTime⟩).computableInPolySpace
  rcases existsBitstringComputableInPolySpace q₁ (hd₁S.comp hNot) with ⟨d, hd, hdS⟩
  refine ⟨d, fun x ↦ ?_, hdS⟩
  rw [hVL x, hd x]; refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [Function.comp_apply, Bool.not_eq_true', ← Bool.not_eq_true, hd₁ (x, u)]
  refine ⟨fun hall ⟨v, _, hv⟩ ↦ ?_, fun hne v hv ↦ ?_⟩
  · simp only [V', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
    rw [hall v hv.1] at hv; cases hv.2
  · by_contra hVf
    refine hne ⟨v, hv.trans ?_, by simp [V', hv, Bool.eq_false_iff.mpr hVf]⟩
    simpa only [eaU, length_encodeProdList, id_eq] using
      q₂.monotone_eval_nat (Nat.le_add_right (ea x).length u.length)

/-- Every set in $\Pi_2^{\mathrm{P}}$ belongs to $\mathrm{PSPACE}$. -/
theorem InPi2P.inPSPACE {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InPi2P ea L) :
    InPSPACE ea L := by
  simpa only [compl_compl] using (inPi2P_iff_compl_inSigma2P.mp hL).inPSPACE.compl

/-- Parity `{n : ℕ | Even n}` belongs to `InCoNP encodingNatBool.encode`. -/
theorem inCoNP_even_encodeNat : InCoNP encodingNatBool.encode {n : ℕ | Even n} :=
  inP_even_encodeNat.inCoNP

/-- Parity `{n : ℕ | Even n}` belongs to `InPi2P encodingNatBool.encode`. -/
theorem inPi2P_even_encodeNat : InPi2P encodingNatBool.encode {n : ℕ | Even n} :=
  inP_even_encodeNat.inPi2P

/-- Parity `{n : ℕ | Even n}` belongs to `InSigma2P encodingNatBool.encode`. -/
theorem inSigma2P_even_encodeNat : InSigma2P encodingNatBool.encode {n : ℕ | Even n} :=
  inP_even_encodeNat.inSigma2P

/-- Parity `{n : ℕ | Even n}` belongs to `InPSPACE encodingNatBool.encode`. -/
theorem inPSPACE_even_encodeNat : InPSPACE encodingNatBool.encode {n : ℕ | Even n} :=
  inP_even_encodeNat.inPSPACE

private lemma inPSPACE_computablePred_encodeNat {L : Set ℕ}
    (hL : InPSPACE encodingNatBool.encode L) : ComputablePred (· ∈ L) := by
  rcases hL with ⟨d, hdL, _, tm, e₁, e₂, hout⟩
  let htm : TM2Computable encodeNat encodeBool d :=
    { tm := tm, inputAlphabet := e₁, outputAlphabet := e₂,
      outputsFun := fun n ↦ ⟨Classical.choose (hout n), (Classical.choose_spec (hout n)).1⟩ }
  exact ComputablePred.computable_iff.mpr ⟨d, htm.computable, funext fun n ↦ propext (hdL n)⟩

/-- Non-vacuity and non-tautology witness for `InPSPACE encodingNatBool.encode`. -/
theorem exists_inPSPACE_and_not_inPSPACE :
    (∃ L : Set ℕ, L.Nonempty ∧ L ≠ Set.univ ∧ InPSPACE encodingNatBool.encode L) ∧
      ∃ K : Set ℕ, ¬ InPSPACE encodingNatBool.encode K := by
  refine ⟨⟨{n : ℕ | Even n}, ⟨0, Even.zero⟩, fun h ↦
      Nat.not_even_one (show (1 : ℕ) ∈ ({n : ℕ | Even n} : Set ℕ) from h ▸ Set.mem_univ 1),
    inPSPACE_even_encodeNat⟩,
    {e : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom}, fun h ↦ ?_⟩
  have hnot : ¬ ComputablePred
      (fun e : ℕ ↦ ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom) := by
    simpa only [Nat.Partrec.mem_diagonalHaltingSet] using
      Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
  exact hnot (inPSPACE_computablePred_encodeNat h)

/-- Non-vacuity witnesses for `InCoNP`, `InPi2P`, and `InSigma2P` over `encodingNatBool.encode`. -/
theorem exists_inCoNP_inPi2P_inSigma2P_and_not :
    ((∃ L : Set ℕ, L.Nonempty ∧ L ≠ Set.univ ∧ InCoNP encodingNatBool.encode L) ∧
      ∃ K : Set ℕ, ¬ InCoNP encodingNatBool.encode K) ∧
    ((∃ L : Set ℕ, L.Nonempty ∧ L ≠ Set.univ ∧ InPi2P encodingNatBool.encode L) ∧
      ∃ K : Set ℕ, ¬ InPi2P encodingNatBool.encode K) ∧
    ((∃ L : Set ℕ, L.Nonempty ∧ L ≠ Set.univ ∧ InSigma2P encodingNatBool.encode L) ∧
      ∃ K : Set ℕ, ¬ InSigma2P encodingNatBool.encode K) := by
  rcases exists_inPSPACE_and_not_inPSPACE with ⟨_, K, hK⟩
  have hne : ({n : ℕ | Even n} : Set ℕ).Nonempty := ⟨0, Even.zero⟩
  have hnu : ({n : ℕ | Even n} : Set ℕ) ≠ Set.univ := fun h ↦
    Nat.not_even_one (show (1 : ℕ) ∈ ({n : ℕ | Even n} : Set ℕ) from h ▸ Set.mem_univ 1)
  exact ⟨⟨⟨_, hne, hnu, inCoNP_even_encodeNat⟩, K, fun h ↦ hK h.inPSPACE⟩,
    ⟨⟨_, hne, hnu, inPi2P_even_encodeNat⟩, K, fun h ↦ hK h.inPSPACE⟩,
    ⟨⟨_, hne, hnu, inSigma2P_even_encodeNat⟩, K, fun h ↦ hK h.inPSPACE⟩⟩

end Computability
