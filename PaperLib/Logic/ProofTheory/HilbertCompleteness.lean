module

public import PaperLib.Logic.ProofTheory.SequentCalculus.CutElimination
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.List.TFAE

import Mathlib.Data.Finset.Dedup
import Mathlib.Order.Zorn

/-!
# Hilbert Deduction, Syntactic Compactness, and Lindenbaum Completeness

Classical axiomatic Hilbert deduction, Boolean truth-value semantics, Lindenbaum maximal-consistency
extensions, strong semantic completeness, the five-way proof-system equivalence with Gentzen's
$\mathfrak{LK}$ and Kleene–Schütte's $\mathrm{G3}$, and semantic/Hilbert Craig interpolation over an
arbitrary universe-polymorphic propositional variable carrier `α : Type u`.

## Main declarations

- `PropForm.eval`, `HilbertDeriv`, `PropForm.HilbertProves`, `PropForm.IsConsistent`,
  `PropForm.IsMaximalConsistent`, `PropForm.SatisfiesTheory`, `PropForm.IsSatisfiable`,
  `PropForm.SemanticEntails`, `PropForm.SequentValid`.
- `HilbertDeriv.id`, `HilbertDeriv.deduction`, `HilbertDeriv.efq`, `HilbertDeriv.usedAxioms`,
  `HilbertDeriv.restrictToSet`, `HilbertDeriv.sound`, `PropForm.hilbertProves_imp_iff`,
  `PropForm.hilbertProves_iff_exists_finset_subset`, `G3Deriv.sound`, `LKDeriv.sound`.
- `PropForm.exists_isMaximalConsistent_superset`,
  `PropForm.IsMaximalConsistent.mem_of_hilbertProves`,
  `PropForm.IsMaximalConsistent.neg_mem_iff_not_mem`, `PropForm.IsMaximalConsistent.imp_mem_iff`,
  `PropForm.canonicalValuation`, `PropForm.eval_canonicalValuation_iff_mem`.
- `PropForm.isConsistent_iff_isSatisfiable`, `PropForm.hilbertProves_iff_semanticEntails`,
  `HilbertDeriv.toG3Deriv`, `PropForm.lkProves_singleton_tfae`,
  `PropForm.semanticEntails_singleton_iff_hilbertProves_empty_imp`,
  `PropForm.exists_craig_interpolant_of_semanticEntails`,
  `PropForm.exists_craig_interpolant_of_hilbertProves_imp`.

## References

* Enderton, H. B. (2001) / Mendelson, E. (2015), standard textbook presentations of classical
  Hilbert calculus (K, S, DNE, MP), Deduction Theorem, compactness, and Lindenbaum completeness.
* Gentzen, G. (1935) and Kleene, S. C. (1952) / Troelstra, A. S. & Schwichtenberg, H. (2000),
  Basic Proof Theory, for LK, G3, and proof-system equivalences.
* Craig, W. (1957), Linear reasoning. A new form of the Herbrand-Gentzen theorem, J. Symbolic
  Logic 22(3), for propositional Craig interpolation.
* Related mechanization: Isabelle/HOL — Julius Michaelis & Tobias Nipkow (2017), Formalized
  Proof Systems for Propositional Logic (Archive of Formal Proofs)
* Tatyana Ivanova, *Contact join-semilattices*, arXiv:2012.00148 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

universe u

/-! ### Boolean Truth Evaluation, Classical Hilbert Calculus, Consistency, and Semantics -/

namespace PropForm

variable {α : Type u}

/-- Recursive Boolean truth evaluation $\llbracket \varphi \rrbracket_v$ under `v : α → Bool`. -/
def eval (v : α → Bool) : PropForm α → Bool
  | var a => v a
  | bot => false
  | imp φ ψ => !φ.eval v || ψ.eval v

/-- Definitional expansion of `PropForm.eval` by structural cases. -/
lemma eval_def (v : α → Bool) (φ : PropForm α) :
    φ.eval v = match φ with
      | var a => v a | bot => false | imp ψ χ => !ψ.eval v || χ.eval v := by cases φ <;> rfl

/-- Boolean evaluation of an atomic variable `var a` returns `v a`. -/
@[simp, grind =] theorem eval_var (v : α → Bool) (a : α) : (var a).eval v = v a := rfl

/-- Boolean evaluation of `PropForm.bot` is `false`. -/
@[simp, grind =] theorem eval_bot (v : α → Bool) : (bot : PropForm α).eval v = false := rfl

/-- Boolean evaluation of `φ.imp ψ` is `!φ.eval v || ψ.eval v`. -/
@[simp, grind =] theorem eval_imp (v : α → Bool) (φ ψ : PropForm α) :
    (φ.imp ψ).eval v = (!φ.eval v || ψ.eval v) := rfl

/-- Boolean evaluation of `φ.neg` is `!φ.eval v`. -/
@[simp, grind =] theorem eval_neg (v : α → Bool) (φ : PropForm α) :
    φ.neg.eval v = !φ.eval v := by rw [neg_def, eval_imp, eval_bot, Bool.or_false]

/-- Boolean evaluation of `PropForm.top` is `true`. -/
@[simp, grind =] theorem eval_top (v : α → Bool) : (top : PropForm α).eval v = true := by
  rw [top_def, eval_imp, eval_bot]; rfl

/-- Boolean evaluation of `φ.or ψ` is `φ.eval v || ψ.eval v`. -/
@[simp, grind =] theorem eval_or (v : α → Bool) (φ ψ : PropForm α) :
    (φ.or ψ).eval v = (φ.eval v || ψ.eval v) := by
  rw [or_def, eval_imp, eval_imp, eval_bot, Bool.or_false, Bool.not_not]

/-- Boolean evaluation of `φ.and ψ` is `φ.eval v && ψ.eval v`. -/
@[simp, grind =] theorem eval_and (v : α → Bool) (φ ψ : PropForm α) :
    (φ.and ψ).eval v = (φ.eval v && ψ.eval v) := by
  rw [and_def, eval_imp, eval_imp, eval_imp, eval_bot, Bool.or_false, Bool.or_false]
  cases φ.eval v <;> cases ψ.eval v <;> rfl

/-- Under `v`, `φ.imp ψ` evaluates to `true` iff `φ.eval v = true → ψ.eval v = true`. -/
theorem eval_imp_eq_true_iff (v : α → Bool) (φ ψ : PropForm α) :
    (φ.imp ψ).eval v = true ↔ (φ.eval v = true → ψ.eval v = true) := by
  rw [eval_imp]; cases φ.eval v <;> cases ψ.eval v <;> simp

end PropForm

/-- Derivation trees in the Łukasiewicz–Frege classical Hilbert calculus over a set of hypotheses
`Γ : Set (PropForm α)`, generated by hypothesis lookup (`ax`), combinator axiom schemas `k` and `s`,
classical double-negation elimination (`dne`), and modus ponens (`mp`). -/
inductive HilbertDeriv {α : Type u} (Γ : Set (PropForm α)) : PropForm α → Type u
  /-- Hypothesis lookup: any formula `φ ∈ Γ` is derivable from `Γ`. -/
  | ax {φ : PropForm α} (h : φ ∈ Γ) : HilbertDeriv Γ φ
  /-- Combinator axiom schema $\mathrm{K}$: $\varphi \to (\psi \to \varphi)$. -/
  | k (φ ψ : PropForm α) : HilbertDeriv Γ (φ.imp (ψ.imp φ))
  /-- Combinator axiom schema $\mathrm{S}$. -/
  | s (φ ψ χ : PropForm α) : HilbertDeriv Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Double-negation elimination $\mathrm{DNE}$: $((\varphi \to \bot) \to \bot) \to \varphi$. -/
  | dne (φ : PropForm α) : HilbertDeriv Γ (((φ.imp .bot).imp .bot).imp φ)
  /-- Modus ponens: from derivations of `φ.imp ψ` and `φ` from `Γ`, infer `ψ` from `Γ`. -/
  | mp {φ ψ : PropForm α} : HilbertDeriv Γ (φ.imp ψ) → HilbertDeriv Γ φ → HilbertDeriv Γ ψ

namespace PropForm

variable {α : Type u}

/-- Syntactic provability $\Gamma \vdash_{\mathfrak{H}} \varphi$ in the Hilbert calculus. -/
def HilbertProves (Γ : Set (PropForm α)) (φ : PropForm α) : Prop := Nonempty (HilbertDeriv Γ φ)

/-- Definitional expansion of `PropForm.HilbertProves`. -/
lemma hilbertProves_def (Γ : Set (PropForm α)) (φ : PropForm α) :
    HilbertProves Γ φ = Nonempty (HilbertDeriv Γ φ) := rfl

/-- Characterization of `PropForm.HilbertProves` as nonemptiness of `HilbertDeriv`. -/
@[simp, grind =] theorem hilbertProves_iff {Γ : Set (PropForm α)} {φ : PropForm α} :
    HilbertProves Γ φ ↔ Nonempty (HilbertDeriv Γ φ) := Iff.rfl

/-- A theory `Γ` is syntactically consistent if `⊥` is not Hilbert-provable from `Γ`. -/
def IsConsistent (Γ : Set (PropForm α)) : Prop := ¬ HilbertProves Γ .bot

/-- Definitional expansion of `PropForm.IsConsistent`. -/
lemma isConsistent_def (Γ : Set (PropForm α)) : IsConsistent Γ = ¬ HilbertProves Γ .bot := rfl

/-- Characterization of `PropForm.IsConsistent` as unprovability of `PropForm.bot`. -/
@[simp, grind =] theorem isConsistent_iff {Γ : Set (PropForm α)} :
    IsConsistent Γ ↔ ¬ HilbertProves Γ .bot := Iff.rfl

/-- A propositional theory `Γ` is maximal consistent if `Γ` is syntactically consistent and every
syntactically consistent single-formula extension `insert φ Γ` satisfies `φ ∈ Γ`. -/
def IsMaximalConsistent (Γ : Set (PropForm α)) : Prop :=
  IsConsistent Γ ∧ ∀ φ, IsConsistent (insert φ Γ) → φ ∈ Γ

/-- Definitional expansion of `PropForm.IsMaximalConsistent`. -/
lemma isMaximalConsistent_def (Γ : Set (PropForm α)) :
    IsMaximalConsistent Γ = (IsConsistent Γ ∧ ∀ φ, IsConsistent (insert φ Γ) → φ ∈ Γ) := rfl

/-- Characterization of `PropForm.IsMaximalConsistent`. -/
@[simp, grind =] theorem isMaximalConsistent_iff {Γ : Set (PropForm α)} :
    IsMaximalConsistent Γ ↔ IsConsistent Γ ∧ ∀ φ, IsConsistent (insert φ Γ) → φ ∈ Γ := Iff.rfl

/-- A valuation `v : α → Bool` satisfies `Γ` if every `ψ ∈ Γ` evaluates to `true` under `v`. -/
def SatisfiesTheory (v : α → Bool) (Γ : Set (PropForm α)) : Prop := ∀ ψ ∈ Γ, ψ.eval v = true

/-- Definitional expansion of `PropForm.SatisfiesTheory`. -/
lemma satisfiesTheory_def (v : α → Bool) (Γ : Set (PropForm α)) :
    SatisfiesTheory v Γ = ∀ ψ ∈ Γ, ψ.eval v = true := rfl

/-- Characterization of `PropForm.SatisfiesTheory`. -/
@[simp, grind =] theorem satisfiesTheory_iff {v : α → Bool} {Γ : Set (PropForm α)} :
    SatisfiesTheory v Γ ↔ ∀ ψ ∈ Γ, ψ.eval v = true := Iff.rfl

/-- A theory `Γ` is semantically satisfiable if some Boolean valuation satisfies `Γ`. -/
def IsSatisfiable (Γ : Set (PropForm α)) : Prop := ∃ v : α → Bool, SatisfiesTheory v Γ

/-- Definitional expansion of `PropForm.IsSatisfiable`. -/
lemma isSatisfiable_def (Γ : Set (PropForm α)) :
    IsSatisfiable Γ = ∃ v : α → Bool, SatisfiesTheory v Γ := rfl

/-- Characterization of `PropForm.IsSatisfiable` as existence of a satisfying valuation. -/
@[simp, grind =] theorem isSatisfiable_iff {Γ : Set (PropForm α)} :
    IsSatisfiable Γ ↔ ∃ v : α → Bool, SatisfiesTheory v Γ := Iff.rfl

/-- Semantic entailment $\Gamma \models \varphi$: every valuation satisfying `Γ` satisfies `φ`. -/
def SemanticEntails (Γ : Set (PropForm α)) (φ : PropForm α) : Prop :=
  ∀ v : α → Bool, SatisfiesTheory v Γ → φ.eval v = true

/-- Definitional expansion of `PropForm.SemanticEntails`. -/
lemma semanticEntails_def (Γ : Set (PropForm α)) (φ : PropForm α) :
    SemanticEntails Γ φ = ∀ v : α → Bool, SatisfiesTheory v Γ → φ.eval v = true := rfl

/-- Characterization of `PropForm.SemanticEntails`. -/
@[simp, grind =] theorem semanticEntails_iff {Γ : Set (PropForm α)} {φ : PropForm α} :
    SemanticEntails Γ φ ↔ ∀ v : α → Bool, SatisfiesTheory v Γ → φ.eval v = true := Iff.rfl

/-- Boolean semantic validity of a sequent `Γ ⇒ Δ`: under every Boolean valuation `v : α → Bool`,
whenever every formula in `Γ` evaluates to `true`, some formula in `Δ` evaluates to `true`. -/
def SequentValid (Γ Δ : List (PropForm α)) : Prop :=
  ∀ v : α → Bool, (∀ φ ∈ Γ, φ.eval v = true) → ∃ ψ ∈ Δ, ψ.eval v = true

/-- Definitional expansion of `PropForm.SequentValid`. -/
lemma sequentValid_def (Γ Δ : List (PropForm α)) :
    SequentValid Γ Δ = ∀ v, (∀ φ ∈ Γ, φ.eval v = true) → ∃ ψ ∈ Δ, ψ.eval v = true := rfl

/-- Characterization of `PropForm.SequentValid`. -/
@[simp, grind =] theorem sequentValid_iff {Γ Δ : List (PropForm α)} :
    SequentValid Γ Δ ↔ ∀ v, (∀ φ ∈ Γ, φ.eval v = true) → ∃ ψ ∈ Δ, ψ.eval v = true := Iff.rfl

end PropForm

/-! ### Deduction Theorem, Syntactic Compactness, and Soundness -/

namespace HilbertDeriv

variable {α : Type u}

/-- Identity derivation $\Gamma \vdash_{\mathfrak{H}} \varphi \to \varphi$ from `s` and `k`. -/
def id (Γ : Set (PropForm α)) (φ : PropForm α) : HilbertDeriv Γ (φ.imp φ) :=
  .mp (.mp (.s φ (φ.imp φ) φ) (.k φ (φ.imp φ))) (.k φ φ)

/-- Monotonicity of Hilbert derivation trees under theory inclusion `Γ₁ ⊆ Γ₂`. -/
def mono {Γ₁ Γ₂ : Set (PropForm α)} (hsub : Γ₁ ⊆ Γ₂) {φ : PropForm α} :
    HilbertDeriv Γ₁ φ → HilbertDeriv Γ₂ φ
  | .ax h => .ax (hsub h)
  | .k α₁ β₁ => .k α₁ β₁
  | .s α₁ β₁ γ₁ => .s α₁ β₁ γ₁
  | .dne α₁ => .dne α₁
  | .mp d₁ d₂ => .mp (d₁.mono hsub) (d₂.mono hsub)

/-- Constructive recursion of the Deduction Theorem on Hilbert derivation trees: transforms any
derivation of `ψ` from `insert φ Γ` into a derivation of `φ.imp ψ` from `Γ`. -/
noncomputable def deduction {Γ : Set (PropForm α)} {φ ψ : PropForm α} :
    HilbertDeriv (insert φ Γ) ψ → HilbertDeriv Γ (φ.imp ψ)
  | .ax (φ := χ) h => by
    classical
    exact if hφ : χ = φ then hφ ▸ HilbertDeriv.id Γ φ
    else .mp (.k χ φ) (.ax ((Set.mem_insert_iff.mp h).resolve_left hφ))
  | .k α₁ β₁ => .mp (.k _ φ) (.k α₁ β₁)
  | .s α₁ β₁ γ₁ => .mp (.k _ φ) (.s α₁ β₁ γ₁)
  | .dne α₁ => .mp (.k _ φ) (.dne α₁)
  | .mp d₁ d₂ => .mp (.mp (.s φ _ _) d₁.deduction) d₂.deduction

/-- Converse of the Deduction Theorem on Hilbert derivation trees: weakens a derivation of
`φ.imp ψ` from `Γ` to `insert φ Γ` and applies modus ponens to `φ ∈ insert φ Γ`. -/
def undeduction {Γ : Set (PropForm α)} {φ ψ : PropForm α}
    (d : HilbertDeriv Γ (φ.imp ψ)) : HilbertDeriv (insert φ Γ) ψ :=
  .mp (d.mono (Set.subset_insert φ Γ)) (.ax (Set.mem_insert φ Γ))

/-- Ex falso quodlibet ($\Gamma \vdash_{\mathfrak{H}} \bot \to \varphi$) from `k` and `dne`. -/
noncomputable def efq (Γ : Set (PropForm α)) (φ : PropForm α) :
    HilbertDeriv Γ (PropForm.bot.imp φ) :=
  deduction (.mp (.dne φ) (.mp (.k .bot (φ.imp .bot)) (.ax (Set.mem_insert .bot Γ))))

/-- Finite list of hypothesis formulas from `Γ` consulted at `ax` leaves of a Hilbert derivation. -/
def usedAxioms {Γ : Set (PropForm α)} {φ : PropForm α} : HilbertDeriv Γ φ → List (PropForm α)
  | .ax (φ := ψ) _ => [ψ]
  | .k _ _ | .s _ _ _ | .dne _ => []
  | .mp d₁ d₂ => d₁.usedAxioms ++ d₂.usedAxioms

/-- A hypothesis lookup leaf uses the singleton list containing that hypothesis. -/
@[simp, grind =] theorem usedAxioms_ax {Γ : Set (PropForm α)} {φ : PropForm α} (h : φ ∈ Γ) :
    (ax h).usedAxioms = [φ] := rfl

/-- The combinator axiom schema `HilbertDeriv.k` uses no hypotheses from `Γ`. -/
@[simp, grind =] theorem usedAxioms_k {Γ : Set (PropForm α)} (φ ψ : PropForm α) :
    (k (Γ := Γ) φ ψ).usedAxioms = [] := rfl

/-- The combinator axiom schema `HilbertDeriv.s` uses no hypotheses from `Γ`. -/
@[simp, grind =] theorem usedAxioms_s {Γ : Set (PropForm α)} (φ ψ χ : PropForm α) :
    (s (Γ := Γ) φ ψ χ).usedAxioms = [] := rfl

/-- Double-negation elimination `HilbertDeriv.dne` uses no hypotheses from `Γ`. -/
@[simp, grind =] theorem usedAxioms_dne {Γ : Set (PropForm α)} (φ : PropForm α) :
    (dne (Γ := Γ) φ).usedAxioms = [] := rfl

/-- Modus ponens concatenates the lists of hypotheses used in its two premise derivations. -/
@[simp, grind =] theorem usedAxioms_mp {Γ : Set (PropForm α)} {φ ψ : PropForm α}
    (d₁ : HilbertDeriv Γ (φ.imp ψ)) (d₂ : HilbertDeriv Γ φ) :
    (mp d₁ d₂).usedAxioms = d₁.usedAxioms ++ d₂.usedAxioms := rfl

/-- Every formula recorded in `d.usedAxioms` belongs to the ambient hypothesis set `Γ`. -/
theorem usedAxioms_subset {Γ : Set (PropForm α)} {φ : PropForm α}
    (d : HilbertDeriv Γ φ) : ∀ ψ ∈ d.usedAxioms, ψ ∈ Γ := by
  induction d with
  | ax h => exact fun _ hψ ↦ (List.mem_singleton.mp hψ) ▸ h
  | k _ _ | s _ _ _ | dne _ => exact fun _ h ↦ False.elim (List.not_mem_nil h)
  | mp _ _ ih₁ ih₂ => exact fun ψ hψ ↦ (List.mem_append.mp hψ).elim (ih₁ ψ) (ih₂ ψ)

/-- Re-hosts `d : HilbertDeriv Γ φ` over any `Δ` containing all formulas in `d.usedAxioms`. -/
def restrictToSet {Γ Δ : Set (PropForm α)} {φ : PropForm α}
    (d : HilbertDeriv Γ φ) (hΔ : ∀ ψ ∈ d.usedAxioms, ψ ∈ Δ) : HilbertDeriv Δ φ :=
  match d with
  | .ax _ => .ax (hΔ _ List.mem_cons_self)
  | .k α₁ β₁ => .k α₁ β₁
  | .s α₁ β₁ γ₁ => .s α₁ β₁ γ₁
  | .dne α₁ => .dne α₁
  | .mp d₁ d₂ =>
    .mp (d₁.restrictToSet fun ψ hψ ↦ hΔ ψ (List.mem_append_left _ hψ))
      (d₂.restrictToSet fun ψ hψ ↦ hΔ ψ (List.mem_append_right _ hψ))

/-- Soundness of Hilbert derivation trees with respect to Boolean valuation semantics. -/
theorem sound {Γ : Set (PropForm α)} {φ : PropForm α} (d : HilbertDeriv Γ φ) :
    PropForm.SemanticEntails Γ φ := by
  rw [PropForm.semanticEntails_iff]; intro v hv; rw [PropForm.satisfiesTheory_iff] at hv
  induction d with
  | ax h => exact hv _ h
  | k α₁ β₁ => simp only [PropForm.eval_imp]; cases α₁.eval v <;> cases β₁.eval v <;> rfl
  | s α₁ β₁ γ₁ =>
    simp only [PropForm.eval_imp]; cases α₁.eval v <;> cases β₁.eval v <;> cases γ₁.eval v <;> rfl
  | dne α₁ => simp only [PropForm.eval_imp, PropForm.eval_bot]; cases α₁.eval v <;> rfl
  | mp _ _ ih₁ ih₂ => exact (PropForm.eval_imp_eq_true_iff v _ _).mp ih₁ ih₂

/-- Translates a Hilbert derivation of `φ` from `{ψ | ψ ∈ Γ₀}` into `G3Deriv Γ₀ [φ]`. -/
noncomputable def toG3Deriv {Γ₀ : List (PropForm α)} {φ : PropForm α} :
    HilbertDeriv {ψ | ψ ∈ Γ₀} φ → G3Deriv Γ₀ [φ]
  | .ax h => G3Deriv.id _ h List.mem_cons_self
  | .k α₁ β₁ =>
    .impR α₁ (β₁.imp α₁) List.mem_cons_self (.impR β₁ α₁ List.mem_cons_self
      (G3Deriv.id α₁ (List.mem_cons_of_mem β₁ List.mem_cons_self) List.mem_cons_self))
  | .s α₁ β₁ γ₁ =>
    .impR (α₁.imp (β₁.imp γ₁)) ((α₁.imp β₁).imp (α₁.imp γ₁)) List.mem_cons_self
      (.impR (α₁.imp β₁) (α₁.imp γ₁) List.mem_cons_self (.impR α₁ γ₁ List.mem_cons_self
        (.impL α₁ (β₁.imp γ₁)
          (List.mem_cons_of_mem α₁ (List.mem_cons_of_mem (α₁.imp β₁) List.mem_cons_self))
          (G3Deriv.id α₁ List.mem_cons_self List.mem_cons_self)
          (.impL β₁ γ₁ List.mem_cons_self
            (.impL α₁ β₁
              (List.mem_cons_of_mem (β₁.imp γ₁) (List.mem_cons_of_mem α₁ List.mem_cons_self))
              (G3Deriv.id α₁ (List.mem_cons_of_mem (β₁.imp γ₁) List.mem_cons_self)
                List.mem_cons_self)
              (G3Deriv.id β₁ List.mem_cons_self List.mem_cons_self))
            (G3Deriv.id γ₁ List.mem_cons_self List.mem_cons_self)))))
  | .dne α₁ =>
    .impR ((α₁.imp .bot).imp .bot) α₁ List.mem_cons_self
      (.impL (α₁.imp .bot) .bot List.mem_cons_self
        (.impR α₁ .bot List.mem_cons_self (G3Deriv.id α₁ List.mem_cons_self
          (List.mem_cons_of_mem .bot (List.mem_cons_of_mem (α₁.imp .bot) List.mem_cons_self))))
        (.botL List.mem_cons_self))
  | .mp (φ := ψ) (ψ := χ) d₁ d₂ =>
    G3Deriv.cut (ψ.imp χ)
      (d₁.toG3Deriv.weaken (fun _ hx ↦ hx)
        (fun _ hy ↦ (List.mem_singleton.mp hy) ▸ List.mem_cons_self))
      (.impL ψ χ List.mem_cons_self
        (d₂.toG3Deriv.weaken (fun _ hx ↦ List.mem_cons_of_mem (ψ.imp χ) hx)
          (fun _ hy ↦ (List.mem_singleton.mp hy) ▸ List.mem_cons_self))
        (G3Deriv.id χ List.mem_cons_self List.mem_cons_self))

end HilbertDeriv

/-- Every $\mathrm{G3}$-derivation `d : G3Deriv Γ Δ` is sound with respect to `SequentValid`. -/
theorem G3Deriv.sound {α : Type u} {Γ Δ : List (PropForm α)} (d : G3Deriv Γ Δ) :
    PropForm.SequentValid Γ Δ := by
  rw [PropForm.sequentValid_iff]; intro v hv; induction d with
  | ax a hL hR => exact ⟨.var a, hR, hv (.var a) hL⟩
  | botL h => exact Bool.noConfusion (hv .bot h)
  | impL α₁ β₁ h _ _ ih₁ ih₂ =>
    have himp := (PropForm.eval_imp_eq_true_iff v α₁ β₁).mp (hv (α₁.imp β₁) h)
    rcases ih₁ hv with ⟨χ, hχ, hχv⟩
    rcases List.mem_cons.mp hχ with hEq | hχΔ
    · exact ih₂ fun ω hω ↦ (List.mem_cons.mp hω).elim (fun hEq' ↦ hEq' ▸ himp (hEq ▸ hχv)) (hv ω)
    · exact ⟨χ, hχΔ, hχv⟩
  | impR α₁ β₁ h _ ih =>
    by_cases hα₁ : α₁.eval v = true
    · rcases ih (fun ω hω ↦ (List.mem_cons.mp hω).elim (fun hEq ↦ hEq ▸ hα₁) (hv ω)) with
        ⟨χ, hχ, hχv⟩
      exact (List.mem_cons.mp hχ).elim
        (fun hEq ↦ ⟨α₁.imp β₁, h, (PropForm.eval_imp_eq_true_iff v α₁ β₁).mpr fun _ ↦ hEq ▸ hχv⟩)
        (fun hχΔ ↦ ⟨χ, hχΔ, hχv⟩)
    · exact ⟨α₁.imp β₁, h,
        (PropForm.eval_imp_eq_true_iff v α₁ β₁).mpr fun h' ↦ False.elim (hα₁ h')⟩

/-- Every Gentzen $\mathfrak{LK}$-derivation `d : LKDeriv Γ Δ` is sound for `SequentValid`. -/
theorem LKDeriv.sound {α : Type u} {Γ Δ : List (PropForm α)} (d : LKDeriv Γ Δ) :
    PropForm.SequentValid Γ Δ := by
  intro v hΓ
  apply List.any_eq_true.mp
  have h := List.all_eq_true.mpr hΓ
  clear hΓ
  revert h
  -- Interpret the two finite contexts by their Boolean conjunction and disjunction.
  induction d with
  | id => simp
  | botL => simp
  | weakL _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true]
    exact fun h ↦ ih h.2
  | weakR _ _ ih =>
    simp only [List.any_cons, Bool.or_eq_true]
    exact fun h ↦ Or.inr (ih h)
  | contrL _ _ ih => simpa only [List.all_cons, ← Bool.and_assoc, Bool.and_self] using ih
  | contrR _ _ ih => simpa only [List.any_cons, ← Bool.or_assoc, Bool.or_self] using ih
  | exchL _ _ _ _ _ ih =>
    simpa only [List.all_append, List.all_cons, Bool.and_left_comm] using ih
  | exchR _ _ _ _ _ ih =>
    simpa only [List.any_append, List.any_cons, Bool.or_left_comm] using ih
  | impL φ ψ _ _ ih₁ ih₂ =>
    simp only [List.all_cons, List.any_cons, List.any_append, Bool.and_eq_true, Bool.or_eq_true,
      PropForm.eval_imp_eq_true_iff] at ih₁ ih₂ ⊢
    rintro ⟨himp, hΓ⟩
    exact (ih₁ hΓ).elim (fun hφ ↦ Or.inr (ih₂ ⟨himp hφ, hΓ⟩)) Or.inl
  | impR φ ψ _ ih =>
    simp only [List.all_cons, List.any_cons, Bool.and_eq_true, Bool.or_eq_true,
      PropForm.eval_imp_eq_true_iff] at ih ⊢
    intro hΓ
    exact if hφ : φ.eval v = true then
      (ih ⟨hφ, hΓ⟩).elim (fun hψ ↦ Or.inl fun _ ↦ hψ) Or.inr
    else Or.inl fun h ↦ (hφ h).elim
  | cut φ _ _ ih₁ ih₂ =>
    simp only [List.all_cons, List.any_cons, List.any_append, Bool.and_eq_true, Bool.or_eq_true]
      at ih₁ ih₂ ⊢
    intro hΓ
    exact (ih₁ hΓ).elim (fun hφ ↦ Or.inr (ih₂ ⟨hφ, hΓ⟩)) Or.inl

namespace PropForm

variable {α : Type u}

/-- Monotonicity of Hilbert provability under theory inclusion `Γ₁ ⊆ Γ₂`. -/
theorem HilbertProves.mono {Γ₁ Γ₂ : Set (PropForm α)} (hsub : Γ₁ ⊆ Γ₂) {φ : PropForm α}
    (h : HilbertProves Γ₁ φ) : HilbertProves Γ₂ φ := let ⟨d⟩ := h; ⟨d.mono hsub⟩

/-- Deduction Theorem: `HilbertProves Γ (φ.imp ψ)` iff `HilbertProves (insert φ Γ) ψ`. -/
theorem hilbertProves_imp_iff (Γ : Set (PropForm α)) (φ ψ : PropForm α) :
    HilbertProves Γ (φ.imp ψ) ↔ HilbertProves (insert φ Γ) ψ :=
  ⟨fun ⟨d⟩ ↦ ⟨d.undeduction⟩, fun ⟨d⟩ ↦ ⟨d.deduction⟩⟩

/-- Syntactic Compactness of the classical Hilbert calculus: $\Gamma \vdash_{\mathfrak{H}} \varphi$
if and only if there exists a finite subset $\Delta \subseteq \Gamma$ such that
$\Delta \vdash_{\mathfrak{H}} \varphi$. -/
theorem hilbertProves_iff_exists_finset_subset (Γ : Set (PropForm α)) (φ : PropForm α) :
    HilbertProves Γ φ ↔
      ∃ Δ : Finset (PropForm α), (↑Δ : Set (PropForm α)) ⊆ Γ ∧ HilbertProves (↑Δ) φ := by
  classical
  exact ⟨fun ⟨d⟩ ↦ ⟨d.usedAxioms.toFinset,
    fun ψ hψ ↦ d.usedAxioms_subset ψ (List.mem_toFinset.mp hψ),
    ⟨d.restrictToSet fun ψ hψ ↦ List.mem_toFinset.mpr hψ⟩⟩,
    fun ⟨_, hΔ, hproves⟩ ↦ hproves.mono hΔ⟩

/-- Soundness of Hilbert provability with respect to Boolean semantic entailment. -/
theorem HilbertProves.semanticEntails {Γ : Set (PropForm α)} {φ : PropForm α}
    (h : HilbertProves Γ φ) : SemanticEntails Γ φ := let ⟨d⟩ := h; d.sound

/-- Soundness of Kleene–Schütte $\mathrm{G3}$-provability for Boolean sequent validity. -/
theorem G3Proves.sequentValid {Γ Δ : List (PropForm α)} (h : G3Proves Γ Δ) : SequentValid Γ Δ :=
  let ⟨d⟩ := g3Proves_iff.mp h; d.sound

/-- Soundness of Gentzen $\mathfrak{LK}$-provability with respect to Boolean sequent validity. -/
theorem LKProves.sequentValid {Γ Δ : List (PropForm α)} (h : LKProves Γ Δ) : SequentValid Γ Δ :=
  let ⟨d⟩ := lkProves_iff.mp h; d.sound

/-! ### Lindenbaum's Extension Lemma and the Canonical Truth Lemma -/

private lemma exists_mem_chain_of_list_subset_sUnion {β : Type*} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (L : List β) (hL : ∀ x ∈ L, x ∈ ⋃₀ c) :
    ∃ U ∈ c, ∀ x ∈ L, x ∈ U := by
  induction L with
  | nil => rcases hne with ⟨U, hU⟩; exact ⟨U, hU, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a L ih =>
    rcases hL a List.mem_cons_self with ⟨U₁, hU₁, haU₁⟩
    rcases ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)) with ⟨U₂, hU₂, hLU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    exact ⟨W, hW, fun x hx ↦ (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hU₁W haU₁)
      (fun hxL ↦ hU₂W (hLU₂ x hxL))⟩

/-- Lindenbaum's Extension Lemma: every consistent `Γ` extends to a maximal consistent `M ⊇ Γ`. -/
theorem exists_isMaximalConsistent_superset {Γ : Set (PropForm α)} (hcons : IsConsistent Γ) :
    ∃ M : Set (PropForm α), Γ ⊆ M ∧ IsMaximalConsistent M := by
  let S : Set (Set (PropForm α)) := {Δ | Γ ⊆ Δ ∧ IsConsistent Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩; exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · rintro ⟨d⟩
      rcases exists_mem_chain_of_list_subset_sUnion hch hne d.usedAxioms d.usedAxioms_subset
        with ⟨U, hU, hLU⟩
      exact (hc hU).2 ⟨d.restrictToSet hLU⟩
  rcases zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hcons⟩ with ⟨M, hΓM, hmax⟩
  exact ⟨M, hΓM, hmax.prop.2, fun φ hφ ↦
    hmax.le_of_ge ⟨hmax.prop.1.trans (Set.subset_insert φ M), hφ⟩
      (Set.subset_insert φ M) (Set.mem_insert φ M)⟩

/-- Every maximal consistent theory `M` is deductively closed under `HilbertProves`. -/
theorem IsMaximalConsistent.mem_of_hilbertProves {M : Set (PropForm α)}
    (hM : IsMaximalConsistent M) {φ : PropForm α} (h : HilbertProves M φ) : φ ∈ M := by
  refine hM.2 φ fun hbot ↦ ?_
  rcases (hilbertProves_imp_iff M φ .bot).mpr hbot with ⟨d₁⟩
  rcases h with ⟨d₂⟩; exact hM.1 ⟨.mp d₁ d₂⟩

/-- In a maximal consistent theory `M`, `(φ.imp .bot) ∈ M` if and only if `φ ∉ M`. -/
theorem IsMaximalConsistent.neg_mem_iff_not_mem {M : Set (PropForm α)}
    (hM : IsMaximalConsistent M) (φ : PropForm α) : (φ.imp .bot) ∈ M ↔ φ ∉ M := by
  refine ⟨fun hneg hφ ↦ hM.1 ⟨.mp (.ax hneg) (.ax hφ)⟩, fun hnot ↦ hM.mem_of_hilbertProves ?_⟩
  have hinc : ¬ IsConsistent (insert φ M) := fun hcons ↦ hnot (hM.2 φ hcons)
  rw [isConsistent_iff, Classical.not_not] at hinc
  exact (hilbertProves_imp_iff M φ .bot).mpr hinc

/-- In a maximal consistent theory `M`, `(φ.imp ψ) ∈ M` if and only if `φ ∈ M → ψ ∈ M`. -/
theorem IsMaximalConsistent.imp_mem_iff {M : Set (PropForm α)}
    (hM : IsMaximalConsistent M) (φ ψ : PropForm α) :
    (φ.imp ψ) ∈ M ↔ (φ ∈ M → ψ ∈ M) := by
  refine ⟨fun himp hφ ↦ hM.mem_of_hilbertProves ⟨.mp (.ax himp) (.ax hφ)⟩, fun h ↦ ?_⟩
  by_cases hφ : φ ∈ M
  · exact hM.mem_of_hilbertProves ⟨.mp (.k ψ φ) (.ax (h hφ))⟩
  · have hneg : (φ.imp .bot) ∈ M := (hM.neg_mem_iff_not_mem φ).mpr hφ
    have hbot : HilbertDeriv (insert φ M) .bot :=
      .mp (.ax (Set.mem_insert_of_mem φ hneg)) (.ax (Set.mem_insert φ M))
    exact hM.mem_of_hilbertProves ⟨(HilbertDeriv.mp (.efq (insert φ M) ψ) hbot).deduction⟩

/-- Canonical Boolean valuation $v_M : \alpha \to \mathrm{Bool}$ associated to a theory `M`,
assigning `true` to atom `a` if and only if `PropForm.var a ∈ M`. -/
noncomputable def canonicalValuation (M : Set (PropForm α)) (a : α) : Bool :=
  @decide (var a ∈ M) (Classical.propDecidable (var a ∈ M))

/-- Definitional expansion of `PropForm.canonicalValuation`. -/
lemma canonicalValuation_def (M : Set (PropForm α)) (a : α) :
    canonicalValuation M a = @decide (var a ∈ M) (Classical.propDecidable (var a ∈ M)) := rfl

/-- `PropForm.canonicalValuation M a = true` if and only if `PropForm.var a ∈ M`. -/
@[simp, grind =] theorem canonicalValuation_eq_true_iff (M : Set (PropForm α)) (a : α) :
    canonicalValuation M a = true ↔ var a ∈ M :=
  @decide_eq_true_iff (var a ∈ M) (Classical.propDecidable (var a ∈ M))

/-- Truth Lemma: for maximal consistent `M`, `φ.eval (canonicalValuation M) = true ↔ φ ∈ M`. -/
theorem eval_canonicalValuation_iff_mem {M : Set (PropForm α)} (hM : IsMaximalConsistent M)
    (φ : PropForm α) : φ.eval (canonicalValuation M) = true ↔ φ ∈ M := by
  induction φ with
  | var a => exact canonicalValuation_eq_true_iff M a
  | bot =>
    rw [eval_bot]
    exact ⟨fun h ↦ Bool.noConfusion h, fun hbot ↦ False.elim (hM.1 ⟨.ax hbot⟩)⟩
  | imp α₁ β₁ ihα ihβ => rw [eval_imp_eq_true_iff, ihα, ihβ, hM.imp_mem_iff]

/-! ### Strong Completeness, Proof-System Equivalence, and Semantic Craig Interpolation -/

/-- Model Existence: `Γ` is syntactically consistent if and only if `Γ` is satisfiable. -/
theorem isConsistent_iff_isSatisfiable (Γ : Set (PropForm α)) :
    IsConsistent Γ ↔ IsSatisfiable Γ := by
  refine ⟨fun hcons ↦ ?_, fun ⟨v, hv⟩ hproves ↦ Bool.noConfusion (hproves.semanticEntails v hv)⟩
  rcases exists_isMaximalConsistent_superset hcons with ⟨M, hΓM, hM⟩
  exact ⟨canonicalValuation M, fun ψ hψ ↦ (eval_canonicalValuation_iff_mem hM ψ).mpr (hΓM hψ)⟩

/-- Strong Soundness and Completeness: `HilbertProves Γ φ` iff `SemanticEntails Γ φ`. -/
theorem hilbertProves_iff_semanticEntails (Γ : Set (PropForm α)) (φ : PropForm α) :
    HilbertProves Γ φ ↔ SemanticEntails Γ φ := by
  refine ⟨HilbertProves.semanticEntails, fun hent ↦ ?_⟩
  by_contra hnot
  have hcons : IsConsistent (insert (φ.imp .bot) Γ) := fun hbot ↦ by
    rcases (hilbertProves_imp_iff Γ (φ.imp .bot) .bot).mpr hbot with ⟨d⟩
    exact hnot ⟨.mp (.dne φ) d⟩
  rcases (isConsistent_iff_isSatisfiable (insert (φ.imp .bot) Γ)).mp hcons with ⟨v, hv⟩
  rw [satisfiesTheory_iff] at hv
  have hφ : φ.eval v = true :=
    hent v (satisfiesTheory_iff.mpr fun ψ hψ ↦ hv ψ (Set.mem_insert_of_mem _ hψ))
  have hneg : (φ.imp .bot).eval v = true := hv (φ.imp .bot) (Set.mem_insert _ _)
  exact Bool.noConfusion ((eval_imp_eq_true_iff v φ .bot).mp hneg hφ)

/-- Every formula Hilbert-provable from `{ψ | ψ ∈ Γ₀}` is $\mathrm{G3}$-provable as `Γ₀ ⇒ [φ]`. -/
theorem HilbertProves.g3Proves {Γ₀ : List (PropForm α)} {φ : PropForm α}
    (h : HilbertProves {ψ | ψ ∈ Γ₀} φ) : G3Proves Γ₀ [φ] := let ⟨d⟩ := h; ⟨d.toG3Deriv⟩

/-- Validity of `Γ₀ ⇒ [φ]` coincides with semantic entailment `{ψ | ψ ∈ Γ₀} ⊨ φ`. -/
theorem sequentValid_singleton_iff_semanticEntails (Γ₀ : List (PropForm α)) (φ : PropForm α) :
    SequentValid Γ₀ [φ] ↔ SemanticEntails {ψ | ψ ∈ Γ₀} φ := by
  simp [sequentValid_iff, semanticEntails_iff, satisfiesTheory_iff]

/-- Five-way equivalence (`List.TFAE`) between Gentzen $\mathfrak{LK}$-provability, cut-free
$\mathfrak{LK}$-provability, Kleene–Schütte $\mathrm{G3}$-provability, classical Hilbert
provability, and Boolean sequent validity for single-succedent sequents `Γ₀ ⇒ [φ]`. -/
theorem lkProves_singleton_tfae (Γ₀ : List (PropForm α)) (φ : PropForm α) :
    List.TFAE [LKProves Γ₀ [φ], LKCutFreeProves Γ₀ [φ], G3Proves Γ₀ [φ],
      HilbertProves {ψ | ψ ∈ Γ₀} φ, SequentValid Γ₀ [φ]] := by
  have h12 : LKProves Γ₀ [φ] ↔ LKCutFreeProves Γ₀ [φ] := lkProves_iff_lkCutFreeProves Γ₀ [φ]
  have h13 : LKProves Γ₀ [φ] ↔ G3Proves Γ₀ [φ] := lkProves_iff_g3Proves Γ₀ [φ]
  have h45 : HilbertProves {ψ | ψ ∈ Γ₀} φ ↔ SequentValid Γ₀ [φ] :=
    (hilbertProves_iff_semanticEntails {ψ | ψ ∈ Γ₀} φ).trans
      (sequentValid_singleton_iff_semanticEntails Γ₀ φ).symm
  have h15 : LKProves Γ₀ [φ] ↔ SequentValid Γ₀ [φ] :=
    ⟨LKProves.sequentValid, fun hv ↦ h13.mpr (h45.mpr hv).g3Proves⟩
  have h14 : LKProves Γ₀ [φ] ↔ HilbertProves {ψ | ψ ∈ Γ₀} φ := h15.trans h45.symm
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    iff_self]
  exact ⟨⟨trivial, h12, h13, h14, h15⟩,
    ⟨h12.symm, trivial, h12.symm.trans h13, h12.symm.trans h14, h12.symm.trans h15⟩,
    ⟨h13.symm, h13.symm.trans h12, trivial, h13.symm.trans h14, h13.symm.trans h15⟩,
    ⟨h14.symm, h14.symm.trans h12, h14.symm.trans h13, trivial, h45⟩,
    ⟨h15.symm, h15.symm.trans h12, h15.symm.trans h13, h45.symm, trivial⟩⟩

/-- Single-formula entailment `{φ} ⊨ ψ` is equivalent to empty-context `∅ ⊢_H φ → ψ`. -/
theorem semanticEntails_singleton_iff_hilbertProves_empty_imp (φ ψ : PropForm α) :
    SemanticEntails {φ} ψ ↔ HilbertProves ∅ (φ.imp ψ) := by
  have hsingle : (insert φ (∅ : Set (PropForm α))) = {φ} := by ext; simp
  rw [hilbertProves_imp_iff, hsingle, hilbertProves_iff_semanticEntails]

/-- Craig Interpolation for Hilbert Deduction: given `∅ ⊢_H φ → ψ`, there exists an interpolant
`θ : PropForm α` with `θ.varSet ⊆ φ.varSet ∩ ψ.varSet` satisfying both semantic entailments
`{φ} ⊨ θ`, `{θ} ⊨ ψ` and both empty-context Hilbert derivations `∅ ⊢_H φ → θ`, `∅ ⊢_H θ → ψ`. -/
theorem exists_craig_interpolant_of_hilbertProves_imp {φ ψ : PropForm α}
    (h : HilbertProves ∅ (φ.imp ψ)) :
    ∃ θ : PropForm α, θ.varSet ⊆ φ.varSet ∩ ψ.varSet ∧ SemanticEntails {φ} θ ∧
      SemanticEntails {θ} ψ ∧ HilbertProves ∅ (φ.imp θ) ∧ HilbertProves ∅ (θ.imp ψ) := by
  have hnil : ({χ : PropForm α | χ ∈ ([] : List (PropForm α))} : Set (PropForm α)) = ∅ := by
    ext; simp
  have hlk : LKProves [] [φ.imp ψ] :=
    (lkProves_iff_g3Proves [] [φ.imp ψ]).mpr (hnil.symm ▸ h).g3Proves
  obtain ⟨θ, hθ, hcf₁, hcf₂⟩ := exists_craig_interpolant_of_lkProves hlk
  have hh₁ : HilbertProves ∅ (φ.imp θ) := by
    rw [hilbertProves_iff_semanticEntails, ← hnil, ← sequentValid_singleton_iff_semanticEntails]
    exact hcf₁.lkProves.sequentValid
  have hh₂ : HilbertProves ∅ (θ.imp ψ) := by
    rw [hilbertProves_iff_semanticEntails, ← hnil, ← sequentValid_singleton_iff_semanticEntails]
    exact hcf₂.lkProves.sequentValid
  exact ⟨θ, hθ,
    (semanticEntails_singleton_iff_hilbertProves_empty_imp φ θ).mpr hh₁,
    (semanticEntails_singleton_iff_hilbertProves_empty_imp θ ψ).mpr hh₂,
    hh₁, hh₂⟩

/-- Craig Interpolation for Boolean Entailment: given `{φ} ⊨ ψ`, there exists an interpolant
`θ : PropForm α` with `θ.varSet ⊆ φ.varSet ∩ ψ.varSet` satisfying both semantic entailments
`{φ} ⊨ θ`, `{θ} ⊨ ψ` and both empty-context Hilbert derivations `∅ ⊢_H φ → θ`, `∅ ⊢_H θ → ψ`. -/
theorem exists_craig_interpolant_of_semanticEntails {φ ψ : PropForm α}
    (h : SemanticEntails {φ} ψ) :
    ∃ θ : PropForm α, θ.varSet ⊆ φ.varSet ∩ ψ.varSet ∧ SemanticEntails {φ} θ ∧
      SemanticEntails {θ} ψ ∧ HilbertProves ∅ (φ.imp θ) ∧ HilbertProves ∅ (θ.imp ψ) :=
  exists_craig_interpolant_of_hilbertProves_imp
    ((semanticEntails_singleton_iff_hilbertProves_empty_imp φ ψ).mp h)

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

/-- Positive witness for `PropForm.SatisfiesTheory` over `Bool`. -/
theorem exists_satisfiesTheory_bool :
    ∃ (v : Bool → Bool) (Γ : Set (PropForm Bool)), SatisfiesTheory v Γ :=
  ⟨_root_.id, {var true}, satisfiesTheory_iff.mpr fun _ hψ ↦ (Set.mem_singleton_iff.mp hψ) ▸ rfl⟩

/-- Negative witness for `PropForm.SatisfiesTheory` over `Bool`. -/
theorem exists_not_satisfiesTheory_bool :
    ∃ (v : Bool → Bool) (Γ : Set (PropForm Bool)), ¬ SatisfiesTheory v Γ :=
  ⟨_root_.id, {var false}, fun h ↦
    Bool.noConfusion (satisfiesTheory_iff.mp h (var false) (Set.mem_singleton _))⟩

/-- Positive witness for `PropForm.IsSatisfiable` over `Bool`. -/
theorem exists_isSatisfiable_bool : ∃ Γ : Set (PropForm Bool), IsSatisfiable Γ :=
  ⟨{var true}, ⟨_root_.id, satisfiesTheory_iff.mpr fun _ hψ ↦ (Set.mem_singleton_iff.mp hψ) ▸ rfl⟩⟩

/-- Negative witness for `PropForm.IsSatisfiable` over `Bool`. -/
theorem exists_not_isSatisfiable_bool : ∃ Γ : Set (PropForm Bool), ¬ IsSatisfiable Γ :=
  ⟨{var true, (var true).imp .bot}, fun ⟨v, hv⟩ ↦ by
    have h₁ := satisfiesTheory_iff.mp hv (var true) (Or.inl rfl)
    have h₂ := satisfiesTheory_iff.mp hv ((var true).imp .bot) (Or.inr rfl)
    exact Bool.noConfusion ((eval_imp_eq_true_iff v (var true) .bot).mp h₂ h₁)⟩

/-- Positive witness for `PropForm.IsConsistent` over `Bool`. -/
theorem exists_isConsistent_bool : ∃ Γ : Set (PropForm Bool), IsConsistent Γ :=
  let ⟨Γ, hΓ⟩ := exists_isSatisfiable_bool; ⟨Γ, (isConsistent_iff_isSatisfiable Γ).mpr hΓ⟩

/-- Negative witness for `PropForm.IsConsistent` over `Bool`. -/
theorem exists_not_isConsistent_bool : ∃ Γ : Set (PropForm Bool), ¬ IsConsistent Γ :=
  ⟨{var true, (var true).imp .bot}, fun h ↦ h ⟨.mp (.ax (Or.inr rfl)) (.ax (Or.inl rfl))⟩⟩

/-- Positive witness for `PropForm.IsMaximalConsistent` over `Bool`. -/
theorem exists_isMaximalConsistent_bool : ∃ M : Set (PropForm Bool), IsMaximalConsistent M :=
  let ⟨_, hΓ⟩ := exists_isConsistent_bool
  let ⟨M, _, hM⟩ := exists_isMaximalConsistent_superset hΓ; ⟨M, hM⟩

/-- Negative witness for `PropForm.IsMaximalConsistent` over `Bool`. -/
theorem exists_not_isMaximalConsistent_bool :
    ∃ M : Set (PropForm Bool), ¬ IsMaximalConsistent M :=
  let ⟨Γ, hΓ⟩ := exists_not_isConsistent_bool; ⟨Γ, fun h ↦ hΓ h.1⟩

/-- Positive witness for `PropForm.HilbertProves` over `Bool`. -/
theorem exists_hilbertProves_bool :
    ∃ (Γ : Set (PropForm Bool)) (φ : PropForm Bool), HilbertProves Γ φ :=
  ⟨{var true}, var true, ⟨.ax (Set.mem_singleton _)⟩⟩

/-- Negative witness for `PropForm.HilbertProves` over `Bool` separating distinct atoms. -/
theorem exists_not_hilbertProves_bool :
    ∃ (Γ : Set (PropForm Bool)) (φ : PropForm Bool), ¬ HilbertProves Γ φ :=
  ⟨{var true}, var false, fun h ↦
    Bool.noConfusion <| h.semanticEntails _root_.id
      (satisfiesTheory_iff.mpr fun _ hψ ↦ (Set.mem_singleton_iff.mp hψ) ▸ rfl)⟩

/-- Positive witness for `PropForm.SemanticEntails` over `Bool`. -/
theorem exists_semanticEntails_bool :
    ∃ (Γ : Set (PropForm Bool)) (φ : PropForm Bool), SemanticEntails Γ φ :=
  ⟨{var true}, var true, semanticEntails_iff.mpr fun _ hv ↦
    satisfiesTheory_iff.mp hv (var true) (Set.mem_singleton _)⟩

/-- Negative witness for `PropForm.SemanticEntails` over `Bool` separating distinct atoms. -/
theorem exists_not_semanticEntails_bool :
    ∃ (Γ : Set (PropForm Bool)) (φ : PropForm Bool), ¬ SemanticEntails Γ φ :=
  ⟨{var true}, var false, fun h ↦
    Bool.noConfusion <| semanticEntails_iff.mp h _root_.id
      (satisfiesTheory_iff.mpr fun _ hψ ↦ (Set.mem_singleton_iff.mp hψ) ▸ rfl)⟩

/-- Positive witness for `PropForm.SequentValid` over `Bool`. -/
theorem exists_sequentValid_bool : ∃ Γ Δ : List (PropForm Bool), SequentValid Γ Δ :=
  ⟨[var true], [var true], sequentValid_iff.mpr fun _ hv ↦
    ⟨var true, List.mem_cons_self, hv (var true) List.mem_cons_self⟩⟩

/-- Negative witness for `PropForm.SequentValid` over `Bool` separating distinct atoms. -/
theorem exists_not_sequentValid_bool : ∃ Γ Δ : List (PropForm Bool), ¬ SequentValid Γ Δ :=
  ⟨[var true], [var false], fun h ↦ by
    rcases sequentValid_iff.mp h _root_.id
      (fun _ hφ ↦ (List.mem_singleton.mp hφ) ▸ rfl) with ⟨ψ, hψ, hψv⟩
    exact Bool.noConfusion ((List.mem_singleton.mp hψ) ▸ hψv)⟩

/-- Active non-vacuity witness over `ℕ` for `exists_craig_interpolant_of_semanticEntails`:
`{p₀ ∧ p₁} ⊨ (p₁ ∨ p₂)` with incomparable variable sets `{0, 1}` and `{1, 2}` admits a Craig
interpolant `θ` over `{1}` satisfying both semantic entailments and both Hilbert implications. -/
theorem exists_semantic_craig_interpolant_witness_nat :
    ∃ θ : PropForm ℕ,
      θ.varSet ⊆ ({1} : Set ℕ) ∧
        SemanticEntails {(var 0).and (var 1)} θ ∧
        SemanticEntails {θ} ((var 1).or (var 2)) ∧
        HilbertProves ∅ (((var 0).and (var 1)).imp θ) ∧
        HilbertProves ∅ (θ.imp ((var 1).or (var 2))) := by
  have hent : SemanticEntails {(var 0 : PropForm ℕ).and (var 1)} ((var 1).or (var 2)) := by
    rw [semanticEntails_iff]; intro v hv
    have h01 : ((var 0 : PropForm ℕ).and (var 1)).eval v = true :=
      satisfiesTheory_iff.mp hv _ (Set.mem_singleton _)
    rw [eval_and, eval_var, eval_var, Bool.and_eq_true] at h01
    rw [eval_or, eval_var, eval_var, h01.2, Bool.true_or]
  obtain ⟨θ, hθ, hs₁, hs₂, hh₁, hh₂⟩ := exists_craig_interpolant_of_semanticEntails hent
  refine ⟨θ, hθ.trans fun a ha ↦ ?_, hs₁, hs₂, hh₁, hh₂⟩
  simp only [varSet_and, varSet_or, varSet_var, Set.mem_inter_iff, Set.mem_union,
    Set.mem_singleton_iff] at ha
  rcases ha with ⟨rfl | rfl, h01 | h02⟩ <;>
    first | exact Set.mem_singleton 1 | nomatch h01 | nomatch h02

end PropForm
