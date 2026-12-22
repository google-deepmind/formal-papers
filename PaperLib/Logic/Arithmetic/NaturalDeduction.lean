/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Logic.Arithmetic.ArithSyntax

/-!
# Classical First-Order Natural Deduction and Proof Trees for Arithmetic

This module develops classical first-order natural deduction (`Derivable`, `Provable`,
`Consistent`) over `ArithFormula`, proves derived classical propositional, quantifier, and equality
congruence rules, establishes soundness and consistency with respect to the standard model `ℕ`, and
proves equivalence with decidable finite proof-tree verification (`ProofTree`, `checkProofTree`)
under standard Lean axioms.

## Main definitions

- `PaperLib.Logic.Arithmetic.Derivable`, `PaperLib.Logic.Arithmetic.Provable`,
  `PaperLib.Logic.Arithmetic.Consistent`: classical first-order natural deduction, sentence
  provability, and consistency.
- `PaperLib.Logic.Arithmetic.ProofTree`, `PaperLib.Logic.Arithmetic.checkProofTree`: finite untyped
  proof trees and decidable proof-tree typechecking.

## Main results

- `PaperLib.Logic.Arithmetic.Derivable.sound`, `PaperLib.Logic.Arithmetic.Provable.sound`,
  `PaperLib.Logic.Arithmetic.consistent_of_trueInNat`: standard-model soundness and consistency.
- `PaperLib.Logic.Arithmetic.derivable_iff_exists_proofTree`,
  `PaperLib.Logic.Arithmetic.provable_iff_exists_proofTree`: equivalence between `Derivable` /
  `Provable` and finite checked `ProofTree`s.

## References

- R. Kaye, *Models of Peano Arithmetic*, Oxford Logic Guides **15**, Clarendon Press, Oxford,
  1991, ISBN 978-0-19-853213-2.
- P. Hájek and P. Pudlák, *Metamathematics of First-Order Arithmetic*, Perspectives in Mathematical
  Logic, Springer-Verlag, Berlin, 1993, doi:10.1007/978-3-662-22156-3.
* W. Ackermann (1937), Die Widerspruchsfreiheit der allgemeinen Mengenlehre, Math. Ann. 114,
  305-315 — Ackermann bit-coding of hereditarily finite sets missing from
  AckermannUniformEncoding.lean.
* P. Elias (1975), Universal codeword sets and representations of the integers, IEEE Trans.
  Inform. Theory 21(2), 194-203 — Elias gamma and delta prefix codes missing from
  AckermannUniformEncoding.lean.
* K. Gödel (1931), Über formal unentscheidbare Sätze der Principia Mathematica und verwandter
  Systeme I, Monatsh. Math. Phys. 38, 173-198.
* Related mechanization: Coq: R. O'Connor (2005), Essential Incompleteness of Arithmetic
  Verified by Coq, TPHOLs 2005 (related formalization of representability and Gödel's first
  incompleteness theorem)
* Related mechanization: Isabelle/HOL: L. C. Paulson (2015), A Mechanised Proof of Gödel's
  Incompleteness Theorems Using Nominal Isabelle, J. Autom. Reasoning 55 / AFP
  HereditarilyFinite & Incompleteness.
* Angshul Majumdar, *Universal NP-Hardness of Clustering under General Utilities*,
  arXiv:2603.00210 (2026) (source licensed under CC BY 4.0).

## Tags

natural deduction, proof trees, soundness, first-order arithmetic
-/

public section

namespace PaperLib.Logic.Arithmetic

/-- Classical first-order natural deduction `T ; Γ ⊢ φ` over a theory `T : Set ArithSentence`
and context `Γ : List (ArithFormula n)`. -/
inductive Derivable (T : Set ArithSentence) :
    ∀ {n : ℕ}, List (ArithFormula n) → ArithFormula n → Prop
  | ax {φ : ArithSentence} (h : φ ∈ T) : Derivable T [] φ
  | hyp {n : ℕ} {Γ : List (ArithFormula n)} {φ : ArithFormula n} (h : φ ∈ Γ) :
      Derivable T Γ φ
  | weakenCtx {n : ℕ} {Γ Δ : List (ArithFormula n)} {φ : ArithFormula n} :
      Derivable T Γ φ → (∀ ψ ∈ Γ, ψ ∈ Δ) → Derivable T Δ φ
  | impIntro {n : ℕ} {Γ : List (ArithFormula n)} {φ ψ : ArithFormula n} :
      Derivable T (φ :: Γ) ψ → Derivable T Γ (φ.imp ψ)
  | impElim {n : ℕ} {Γ : List (ArithFormula n)} {φ ψ : ArithFormula n} :
      Derivable T Γ (φ.imp ψ) → Derivable T Γ φ → Derivable T Γ ψ
  | botElim {n : ℕ} {Γ : List (ArithFormula n)} (φ : ArithFormula n) :
      Derivable T Γ .bot → Derivable T Γ φ
  | byContra {n : ℕ} {Γ : List (ArithFormula n)} {φ : ArithFormula n} :
      Derivable T (φ.neg :: Γ) .bot → Derivable T Γ φ
  | weakenVar {n : ℕ} {Γ : List (ArithFormula n)} {φ : ArithFormula n} :
      Derivable T Γ φ → Derivable T (Γ.map ArithFormula.weaken) φ.weaken
  | allIntro {n : ℕ} {Γ : List (ArithFormula n)} {φ : ArithFormula (n + 1)} :
      Derivable T (Γ.map ArithFormula.weaken) φ → Derivable T Γ (.all φ)
  | allElim {n : ℕ} {Γ : List (ArithFormula n)} (φ : ArithFormula (n + 1)) (t : ArithTerm n) :
      Derivable T Γ (.all φ) → Derivable T Γ (φ.subst0 t)
  | eqRefl {n : ℕ} (Γ : List (ArithFormula n)) (t : ArithTerm n) :
      Derivable T Γ (.eq t t)
  | eqSubst {n : ℕ} {Γ : List (ArithFormula n)} (φ : ArithFormula (n + 1))
      (t₁ t₂ : ArithTerm n) :
      Derivable T Γ (.eq t₁ t₂) → Derivable T Γ (φ.subst0 t₁) → Derivable T Γ (φ.subst0 t₂)

/-- Provability `T ⊢ φ` of a closed arithmetic sentence `φ` from theory `T`. -/
@[expose]
def Provable (T : Set ArithSentence) (φ : ArithSentence) : Prop :=
  Derivable T [] φ

/-- Empty-context characterization of `Provable`. -/
theorem provable_iff_derivable {T : Set ArithSentence} {φ : ArithSentence} :
    Provable T φ ↔ Derivable T [] φ := Iff.rfl

/-- Consistency `T ⊬ ⊥` of a first-order arithmetic theory `T`. -/
@[expose]
def Consistent (T : Set ArithSentence) : Prop :=
  ¬Provable T .bot

/-- Characterization of `Consistent`. -/
theorem consistent_iff {T : Set ArithSentence} :
    Consistent T ↔ ¬Provable T .bot := Iff.rfl

namespace Derivable

/-- Monotonicity of natural deduction in the axiom set `T`. -/
theorem mono {T₁ T₂ : Set ArithSentence} (hsub : T₁ ⊆ T₂) {n : ℕ}
    {Γ : List (ArithFormula n)} {φ : ArithFormula n} (hd : Derivable T₁ Γ φ) :
    Derivable T₂ Γ φ := by
  induction hd with
  | ax h => exact .ax (hsub h)
  | hyp h => exact .hyp h
  | weakenCtx _ hsub' ih => exact .weakenCtx ih hsub'
  | impIntro _ ih => exact .impIntro ih
  | impElim _ _ ih₁ ih₂ => exact .impElim ih₁ ih₂
  | botElim φ _ ih => exact .botElim φ ih
  | byContra _ ih => exact .byContra ih
  | weakenVar _ ih => exact .weakenVar ih
  | allIntro _ ih => exact .allIntro ih
  | allElim φ t _ ih => exact .allElim φ t ih
  | eqRefl Γ t => exact .eqRefl Γ t
  | eqSubst φ t₁ t₂ _ _ ih₁ ih₂ => exact .eqSubst φ t₁ t₂ ih₁ ih₂

/-- Soundness of first-order natural deduction in the standard model `ℕ`. -/
theorem sound {T : Set ArithSentence} (hT : ∀ χ ∈ T, χ.TrueInNat)
    {n : ℕ} {Γ : List (ArithFormula n)} {φ : ArithFormula n}
    (hd : Derivable T Γ φ) :
    ∀ env : Fin n → ℕ, (∀ ψ ∈ Γ, ψ.Holds env) → φ.Holds env := by
  induction hd with
  | ax h =>
    intro env _
    have h0 : env = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [h0]
    exact (ArithSentence.trueInNat_iff_holds _).mp (hT _ h)
  | hyp h => exact fun env hΓ ↦ hΓ _ h
  | weakenCtx _ hsub ih => exact fun env hΔ ↦ ih env fun ψ hψ ↦ hΔ ψ (hsub ψ hψ)
  | impIntro _ ih =>
    intro env hΓ hφ
    exact ih env fun ψ hψ ↦ by
      rcases List.mem_cons.mp hψ with rfl | hmem
      · exact hφ
      · exact hΓ ψ hmem
  | impElim _ _ ih₁ ih₂ => exact fun env hΓ ↦ (ih₁ env hΓ) (ih₂ env hΓ)
  | botElim _ _ ih => exact fun env hΓ ↦ False.elim (ih env hΓ)
  | byContra _ ih =>
    intro env hΓ
    by_contra hnot
    exact ih env fun ψ hψ ↦ by
      rcases List.mem_cons.mp hψ with rfl | hmem
      · exact (ArithFormula.holds_neg env _).mpr hnot
      · exact hΓ ψ hmem
  | weakenVar _ ih =>
    intro env hΓ
    have h : env = Fin.cases (env 0) (fun i ↦ env i.succ) := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [h, ArithFormula.holds_weaken]
    refine ih (fun i ↦ env i.succ) fun ψ hψ ↦ ?_
    have hw := hΓ ψ.weaken (List.mem_map.mpr ⟨ψ, hψ, rfl⟩)
    rwa [h, ArithFormula.holds_weaken] at hw
  | allIntro _ ih =>
    intro env hΓ
    rw [ArithFormula.holds_all]
    intro x
    refine ih (Fin.cases x env) fun ψ' hψ' ↦ ?_
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hψ'
    rw [ArithFormula.holds_weaken]
    exact hΓ ψ hψ
  | allElim φ t _ ih =>
    intro env hΓ
    rw [ArithFormula.holds_subst0]
    exact ((ArithFormula.holds_all env φ).mp (ih env hΓ)) (t.eval env)
  | eqRefl _ _ => exact fun _ _ ↦ rfl
  | eqSubst φ t₁ t₂ _ _ ih₁ ih₂ =>
    intro env hΓ
    rw [ArithFormula.holds_subst0]
    have heq : t₁.eval env = t₂.eval env := ih₁ env hΓ
    have h₁ := ih₂ env hΓ
    rwa [ArithFormula.holds_subst0, heq] at h₁

/-- Any closed theorem `Provable T χ` lifts to `Derivable T Γ (ofSentence χ)` at any arity `n`. -/
theorem ofSentence_provable {T : Set ArithSentence} {χ : ArithSentence}
    (h : Provable T χ) : ∀ {n : ℕ} (Γ : List (ArithFormula n)),
      Derivable T Γ (ArithFormula.ofSentence χ)
  | 0, Γ => by
    rw [ArithFormula.ofSentence_zero]
    exact .weakenCtx h (fun _ hmem ↦ nomatch hmem)
  | n + 1, Γ => by
    rw [← ArithFormula.weaken_ofSentence]
    exact .weakenCtx (.weakenVar (ofSentence_provable h ([] : List (ArithFormula n))))
      (fun _ hmem ↦ nomatch hmem)

/-- Negation introduction. -/
theorem negIntro {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)} {φ : ArithFormula n}
    (h : Derivable T (φ :: Γ) .bot) : Derivable T Γ φ.neg :=
  .impIntro h

/-- Negation elimination. -/
theorem negElim {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)} {φ : ArithFormula n}
    (h₁ : Derivable T Γ φ.neg) (h₂ : Derivable T Γ φ) : Derivable T Γ .bot :=
  .impElim h₁ h₂

/-- Conjunction introduction. -/
theorem conjIntro {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {φ ψ : ArithFormula n} (h₁ : Derivable T Γ φ) (h₂ : Derivable T Γ ψ) :
    Derivable T Γ (φ.conj ψ) := by
  refine .impIntro ?_
  have himp : Derivable T ((φ.imp ψ.neg) :: Γ) (φ.imp ψ.neg) := .hyp List.mem_cons_self
  have hφ' : Derivable T ((φ.imp ψ.neg) :: Γ) φ :=
    .weakenCtx h₁ (fun _ hm ↦ List.mem_cons_of_mem _ hm)
  have hψ' : Derivable T ((φ.imp ψ.neg) :: Γ) ψ :=
    .weakenCtx h₂ (fun _ hm ↦ List.mem_cons_of_mem _ hm)
  exact .impElim (.impElim himp hφ') hψ'

/-- Left conjunction elimination. -/
theorem conjElimLeft {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {φ ψ : ArithFormula n} (h : Derivable T Γ (φ.conj ψ)) : Derivable T Γ φ := by
  refine .byContra ?_
  have hc : Derivable T (φ.neg :: Γ) (φ.conj ψ) :=
    .weakenCtx h (fun _ hm ↦ List.mem_cons_of_mem _ hm)
  have hfn : Derivable T (φ.neg :: Γ) φ.neg := .hyp List.mem_cons_self
  have himp : Derivable T (φ.neg :: Γ) (φ.imp ψ.neg) :=
    .impIntro (.botElim ψ.neg (.impElim
      (.weakenCtx hfn (fun _ hm ↦ List.mem_cons_of_mem _ hm)) (.hyp List.mem_cons_self)))
  exact .impElim hc himp

/-- Right conjunction elimination. -/
theorem conjElimRight {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {φ ψ : ArithFormula n} (h : Derivable T Γ (φ.conj ψ)) : Derivable T Γ ψ := by
  refine .byContra ?_
  have hc : Derivable T (ψ.neg :: Γ) (φ.conj ψ) :=
    .weakenCtx h (fun _ hm ↦ List.mem_cons_of_mem _ hm)
  have hgn : Derivable T (ψ.neg :: Γ) ψ.neg := .hyp List.mem_cons_self
  have himp : Derivable T (ψ.neg :: Γ) (φ.imp ψ.neg) :=
    .impIntro (.weakenCtx hgn (fun _ hm ↦ List.mem_cons_of_mem _ hm))
  exact .impElim hc himp

/-- Bi-implication introduction. -/
theorem iffIntro {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {φ ψ : ArithFormula n} (h₁ : Derivable T (φ :: Γ) ψ) (h₂ : Derivable T (ψ :: Γ) φ) :
    Derivable T Γ (φ.iff ψ) :=
  conjIntro (.impIntro h₁) (.impIntro h₂)

/-- Left bi-implication elimination (`φ → ψ`). -/
theorem iffElimLeft {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {φ ψ : ArithFormula n} (h : Derivable T Γ (φ.iff ψ)) : Derivable T Γ (φ.imp ψ) :=
  conjElimLeft h

/-- Right bi-implication elimination (`ψ → φ`). -/
theorem iffElimRight {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {φ ψ : ArithFormula n} (h : Derivable T Γ (φ.iff ψ)) : Derivable T Γ (ψ.imp φ) :=
  conjElimRight h

/-- Left disjunction introduction. -/
theorem disjIntroLeft {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {φ ψ : ArithFormula n} (h : Derivable T Γ φ) : Derivable T Γ (φ.disj ψ) :=
  .impIntro (.botElim ψ (.impElim (.hyp List.mem_cons_self)
    (.weakenCtx h (fun _ hm ↦ List.mem_cons_of_mem _ hm))))

/-- Right disjunction introduction. -/
theorem disjIntroRight {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {φ ψ : ArithFormula n} (h : Derivable T Γ ψ) : Derivable T Γ (φ.disj ψ) :=
  .impIntro (.weakenCtx h (fun _ hm ↦ List.mem_cons_of_mem _ hm))

/-- Classical disjunction elimination. -/
theorem disjElim {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {φ ψ χ : ArithFormula n} (hd : Derivable T Γ (φ.disj ψ))
    (h₁ : Derivable T (φ :: Γ) χ) (h₂ : Derivable T (ψ :: Γ) χ) :
    Derivable T Γ χ := by
  refine .byContra ?_
  have hcn : Derivable T (χ.neg :: Γ) χ.neg := .hyp List.mem_cons_self
  have hfn : Derivable T (χ.neg :: Γ) φ.neg := by
    refine .impIntro ?_
    have h₁' : Derivable T (φ :: χ.neg :: Γ) χ :=
      .weakenCtx h₁ fun α hα ↦ by
        rcases List.mem_cons.mp hα with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    exact .impElim (.weakenCtx hcn (fun _ hm ↦ List.mem_cons_of_mem _ hm)) h₁'
  have hψ : Derivable T (χ.neg :: Γ) ψ :=
    .impElim (.weakenCtx hd (fun _ hm ↦ List.mem_cons_of_mem _ hm)) hfn
  have h₂' : Derivable T (χ.neg :: Γ) (ψ.imp χ) :=
    .weakenCtx (.impIntro h₂) (fun _ hm ↦ List.mem_cons_of_mem _ hm)
  exact .impElim hcn (.impElim h₂' hψ)

/-- Existential introduction. -/
theorem exIntro {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    (φ : ArithFormula (n + 1)) (t : ArithTerm n) (h : Derivable T Γ (φ.subst0 t)) :
    Derivable T Γ φ.ex := by
  refine .impIntro ?_
  have hall : Derivable T ((ArithFormula.all φ.neg) :: Γ) (.all φ.neg) := .hyp List.mem_cons_self
  have hneg : Derivable T ((ArithFormula.all φ.neg) :: Γ) (φ.subst0 t).neg := by
    have helim := Derivable.allElim φ.neg t hall
    simpa only [ArithFormula.subst0_eq_subst, ArithFormula.subst_neg] using helim
  exact .impElim hneg (.weakenCtx h (fun _ hm ↦ List.mem_cons_of_mem _ hm))

/-- Existential elimination. -/
theorem exElim {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {φ : ArithFormula (n + 1)} {χ : ArithFormula n}
    (hex : Derivable T Γ φ.ex)
    (hstep : Derivable T (φ :: Γ.map ArithFormula.weaken) χ.weaken) :
    Derivable T Γ χ := by
  refine .byContra ?_
  have hex' : Derivable T (χ.neg :: Γ) φ.ex :=
    .weakenCtx hex (fun _ hm ↦ List.mem_cons_of_mem _ hm)
  have hall : Derivable T (χ.neg :: Γ) (.all φ.neg) := by
    refine .allIntro (.impIntro ?_)
    have hstep' : Derivable T (φ :: (χ.neg :: Γ).map ArithFormula.weaken) χ.weaken :=
      .weakenCtx hstep fun α hα ↦ by
        rcases List.mem_cons.mp hα with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    have hcn_w : Derivable T (φ :: (χ.neg :: Γ).map ArithFormula.weaken) χ.weaken.neg := by
      have hh : Derivable T (φ :: (χ.neg :: Γ).map ArithFormula.weaken) (χ.neg).weaken :=
        .hyp (List.mem_cons_of_mem _ List.mem_cons_self)
      simpa only [ArithFormula.weaken_eq_subst, ArithFormula.subst_neg] using hh
    exact .impElim hcn_w hstep'
  exact .impElim hex' hall

/-- Symmetry of equality in natural deduction. -/
theorem eqSymm {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {t₁ t₂ : ArithTerm n} (h : Derivable T Γ (.eq t₁ t₂)) :
    Derivable T Γ (.eq t₂ t₁) := by
  let φ : ArithFormula (n + 1) := .eq (.var 0) t₁.weaken
  have h1 : φ.subst0 t₁ = .eq t₁ t₁ := by simp [φ, ArithFormula.subst0_eq_subst]
  have h2 : φ.subst0 t₂ = .eq t₂ t₁ := by simp [φ, ArithFormula.subst0_eq_subst]
  rw [← h2]
  exact .eqSubst φ t₁ t₂ h (h1 ▸ .eqRefl Γ t₁)

/-- Transitivity of equality in natural deduction. -/
theorem eqTrans {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {t₁ t₂ t₃ : ArithTerm n} (h₁ : Derivable T Γ (.eq t₁ t₂))
    (h₂ : Derivable T Γ (.eq t₂ t₃)) : Derivable T Γ (.eq t₁ t₃) := by
  let φ : ArithFormula (n + 1) := .eq t₁.weaken (.var 0)
  have e1 : φ.subst0 t₂ = .eq t₁ t₂ := by simp [φ, ArithFormula.subst0_eq_subst]
  have e2 : φ.subst0 t₃ = .eq t₁ t₃ := by simp [φ, ArithFormula.subst0_eq_subst]
  rw [← e2]
  exact .eqSubst φ t₂ t₃ h₂ (e1 ▸ h₁)

/-- Congruence of `ArithTerm.succ` with respect to equality. -/
theorem eqCongrSucc {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {t₁ t₂ : ArithTerm n} (h : Derivable T Γ (.eq t₁ t₂)) :
    Derivable T Γ (.eq (.succ t₁) (.succ t₂)) := by
  let φ : ArithFormula (n + 1) := .eq (.succ t₁.weaken) (.succ (.var 0))
  have e1 : φ.subst0 t₁ = .eq (.succ t₁) (.succ t₁) := by simp [φ, ArithFormula.subst0_eq_subst]
  have e2 : φ.subst0 t₂ = .eq (.succ t₁) (.succ t₂) := by simp [φ, ArithFormula.subst0_eq_subst]
  rw [← e2]
  exact .eqSubst φ t₁ t₂ h (e1 ▸ .eqRefl Γ (.succ t₁))

/-- Congruence of `ArithTerm.add` with respect to equality. -/
theorem eqCongrAdd {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {a₁ a₂ b₁ b₂ : ArithTerm n}
    (ha : Derivable T Γ (.eq a₁ a₂)) (hb : Derivable T Γ (.eq b₁ b₂)) :
    Derivable T Γ (.eq (.add a₁ b₁) (.add a₂ b₂)) := by
  let φ₁ : ArithFormula (n + 1) := .eq (.add a₁.weaken b₁.weaken) (.add (.var 0) b₁.weaken)
  have e1 : φ₁.subst0 a₁ = .eq (.add a₁ b₁) (.add a₁ b₁) := by
    simp [φ₁, ArithFormula.subst0_eq_subst]
  have e2 : φ₁.subst0 a₂ = .eq (.add a₁ b₁) (.add a₂ b₁) := by
    simp [φ₁, ArithFormula.subst0_eq_subst]
  have hstep1 : Derivable T Γ (.eq (.add a₁ b₁) (.add a₂ b₁)) :=
    e2 ▸ .eqSubst φ₁ a₁ a₂ ha (e1 ▸ .eqRefl Γ (.add a₁ b₁))
  let φ₂ : ArithFormula (n + 1) := .eq (.add a₂.weaken b₁.weaken) (.add a₂.weaken (.var 0))
  have f1 : φ₂.subst0 b₁ = .eq (.add a₂ b₁) (.add a₂ b₁) := by
    simp [φ₂, ArithFormula.subst0_eq_subst]
  have f2 : φ₂.subst0 b₂ = .eq (.add a₂ b₁) (.add a₂ b₂) := by
    simp [φ₂, ArithFormula.subst0_eq_subst]
  have hstep2 : Derivable T Γ (.eq (.add a₂ b₁) (.add a₂ b₂)) :=
    f2 ▸ .eqSubst φ₂ b₁ b₂ hb (f1 ▸ .eqRefl Γ (.add a₂ b₁))
  exact eqTrans hstep1 hstep2

/-- Congruence of `ArithTerm.mul` with respect to equality. -/
theorem eqCongrMul {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {a₁ a₂ b₁ b₂ : ArithTerm n}
    (ha : Derivable T Γ (.eq a₁ a₂)) (hb : Derivable T Γ (.eq b₁ b₂)) :
    Derivable T Γ (.eq (.mul a₁ b₁) (.mul a₂ b₂)) := by
  let φ₁ : ArithFormula (n + 1) := .eq (.mul a₁.weaken b₁.weaken) (.mul (.var 0) b₁.weaken)
  have e1 : φ₁.subst0 a₁ = .eq (.mul a₁ b₁) (.mul a₁ b₁) := by
    simp [φ₁, ArithFormula.subst0_eq_subst]
  have e2' : φ₁.subst0 a₂ = .eq (.mul a₁ b₁) (.mul a₂ b₁) := by
    simp [φ₁, ArithFormula.subst0_eq_subst]
  have hstep1 : Derivable T Γ (.eq (.mul a₁ b₁) (.mul a₂ b₁)) :=
    e2' ▸ .eqSubst φ₁ a₁ a₂ ha (e1 ▸ .eqRefl Γ (.mul a₁ b₁))
  let φ₂ : ArithFormula (n + 1) := .eq (.mul a₂.weaken b₁.weaken) (.mul a₂.weaken (.var 0))
  have f1 : φ₂.subst0 b₁ = .eq (.mul a₂ b₁) (.mul a₂ b₁) := by
    simp [φ₂, ArithFormula.subst0_eq_subst]
  have f2 : φ₂.subst0 b₂ = .eq (.mul a₂ b₁) (.mul a₂ b₂) := by
    simp [φ₂, ArithFormula.subst0_eq_subst]
  have hstep2 : Derivable T Γ (.eq (.mul a₂ b₁) (.mul a₂ b₂)) :=
    f2 ▸ .eqSubst φ₂ b₁ b₂ hb (f1 ▸ .eqRefl Γ (.mul a₂ b₁))
  exact eqTrans hstep1 hstep2

/-- Congruence of `ArithFormula.le` with respect to term equality. -/
theorem leCongr {T : Set ArithSentence} {n : ℕ} {Γ : List (ArithFormula n)}
    {a₁ a₂ b₁ b₂ : ArithTerm n}
    (ha : Derivable T Γ (.eq a₁ a₂)) (hb : Derivable T Γ (.eq b₁ b₂))
    (hle : Derivable T Γ (.le a₁ b₁)) :
    Derivable T Γ (.le a₂ b₂) := by
  let φ₁ : ArithFormula (n + 1) := .le (.var 0) b₁.weaken
  have e1 : φ₁.subst0 a₁ = .le a₁ b₁ := by simp [φ₁, ArithFormula.subst0_eq_subst]
  have e2 : φ₁.subst0 a₂ = .le a₂ b₁ := by simp [φ₁, ArithFormula.subst0_eq_subst]
  have hstep1 : Derivable T Γ (.le a₂ b₁) := e2 ▸ .eqSubst φ₁ a₁ a₂ ha (e1 ▸ hle)
  let φ₂ : ArithFormula (n + 1) := .le a₂.weaken (.var 0)
  have f1 : φ₂.subst0 b₁ = .le a₂ b₁ := by simp [φ₂, ArithFormula.subst0_eq_subst]
  have f2 : φ₂.subst0 b₂ = .le a₂ b₂ := by simp [φ₂, ArithFormula.subst0_eq_subst]
  exact f2 ▸ .eqSubst φ₂ b₁ b₂ hb (f1 ▸ hstep1)

end Derivable

namespace Provable

/-- Monotonicity of closed-sentence provability in `T`. -/
theorem mono {T₁ T₂ : Set ArithSentence} (hsub : T₁ ⊆ T₂) {φ : ArithSentence}
    (h : Provable T₁ φ) : Provable T₂ φ :=
  Derivable.mono hsub h

/-- Soundness of closed-sentence provability in `ℕ`. -/
theorem sound {T : Set ArithSentence} (hT : ∀ χ ∈ T, χ.TrueInNat) {φ : ArithSentence}
    (h : Provable T φ) : φ.TrueInNat :=
  Derivable.sound hT h Fin.elim0 (fun _ hm ↦ nomatch hm)

end Provable

/-- Any theory whose axioms all hold in `ℕ` is consistent. -/
theorem consistent_of_trueInNat {T : Set ArithSentence} (hT : ∀ χ ∈ T, χ.TrueInNat) :
    Consistent T :=
  fun hbot ↦ (ArithFormula.holds_bot Fin.elim0).mp (Provable.sound hT hbot)

/-- Explicit syntactic proof tree witnessing `Derivable T Γ φ` from finitely many `T`-axioms. -/
inductive ProofTree : Type
  | ax : ArithSentence → ProofTree
  | hyp (n : ℕ) : List (ArithFormula n) → ArithFormula n → ProofTree
  | weakenCtx (n : ℕ) : ProofTree → List (ArithFormula n) → ProofTree
  | impIntro : ProofTree → ProofTree
  | impElim : ProofTree → ProofTree → ProofTree
  | botElim (n : ℕ) : ArithFormula n → ProofTree → ProofTree
  | byContra : ProofTree → ProofTree
  | weakenVar : ProofTree → ProofTree
  | allIntro (n : ℕ) : List (ArithFormula n) → ProofTree → ProofTree
  | allElim (n : ℕ) : ArithFormula (n + 1) → ArithTerm n → ProofTree → ProofTree
  | eqRefl (n : ℕ) : List (ArithFormula n) → ArithTerm n → ProofTree
  | eqSubst (n : ℕ) : ArithFormula (n + 1) → ArithTerm n → ArithTerm n →
      ProofTree → ProofTree → ProofTree

/-- Decidable typechecker for `ProofTree`, returning `(usedAxioms, ⟨n, Γ, φ⟩)`. -/
@[expose]
def checkProofTree :
    ProofTree → Option (List ArithSentence × Σ n : ℕ, List (ArithFormula n) × ArithFormula n)
  | .ax φ => some ([φ], ⟨0, [], φ⟩)
  | .hyp n Γ φ => if decide (φ ∈ Γ) then some ([], ⟨n, Γ, φ⟩) else none
  | .weakenCtx n tr Δ => do
    let (axs, ⟨m, Γ, φ⟩) ← checkProofTree tr
    if h : m = n then
      let Γ' : List (ArithFormula n) := h ▸ Γ
      let φ' : ArithFormula n := h ▸ φ
      if Γ'.all (fun ψ ↦ decide (ψ ∈ Δ)) then some (axs, ⟨n, Δ, φ'⟩) else none
    else none
  | .impIntro tr => do
    let (axs, ⟨n, ctx, ψ⟩) ← checkProofTree tr
    match ctx with
    | [] => none
    | φ :: Γ => some (axs, ⟨n, Γ, φ.imp ψ⟩)
  | .impElim tr₁ tr₂ => do
    let (axs₁, ⟨n₁, Γ₁, χ⟩) ← checkProofTree tr₁
    let (axs₂, ⟨n₂, Γ₂, φ⟩) ← checkProofTree tr₂
    if h : n₁ = n₂ then
      let Γ₁' : List (ArithFormula n₂) := h ▸ Γ₁
      let χ' : ArithFormula n₂ := h ▸ χ
      match χ' with
      | .imp α ψ =>
        if decide (Γ₁' = Γ₂ ∧ α = φ) then some (axs₁ ++ axs₂, ⟨n₂, Γ₂, ψ⟩) else none
      | _ => none
    else none
  | .botElim n φ tr => do
    let (axs, ⟨m, Γ, χ⟩) ← checkProofTree tr
    if h : m = n then
      let Γ' : List (ArithFormula n) := h ▸ Γ
      let χ' : ArithFormula n := h ▸ χ
      if decide (χ' = .bot) then some (axs, ⟨n, Γ', φ⟩) else none
    else none
  | .byContra tr => do
    let (axs, ⟨n, ctx, χ⟩) ← checkProofTree tr
    match ctx with
    | [] => none
    | α :: Γ =>
      match α with
      | .imp φ .bot =>
        if decide (χ = .bot) then some (axs, ⟨n, Γ, φ⟩) else none
      | _ => none
  | .weakenVar tr => do
    let (axs, ⟨n, Γ, φ⟩) ← checkProofTree tr
    some (axs, ⟨n + 1, Γ.map ArithFormula.weaken, φ.weaken⟩)
  | .allIntro n Γ tr => do
    let (axs, ⟨m, ctx, φ⟩) ← checkProofTree tr
    if h : m = n + 1 then
      let ctx' : List (ArithFormula (n + 1)) := h ▸ ctx
      let φ' : ArithFormula (n + 1) := h ▸ φ
      if decide (ctx' = Γ.map ArithFormula.weaken) then some (axs, ⟨n, Γ, .all φ'⟩) else none
    else none
  | .allElim n φ t tr => do
    let (axs, ⟨m, Γ, χ⟩) ← checkProofTree tr
    if h : m = n then
      let Γ' : List (ArithFormula n) := h ▸ Γ
      let χ' : ArithFormula n := h ▸ χ
      if decide (χ' = .all φ) then some (axs, ⟨n, Γ', φ.subst0 t⟩) else none
    else none
  | .eqRefl n Γ t => some ([], ⟨n, Γ, .eq t t⟩)
  | .eqSubst n φ t₁ t₂ tr₁ tr₂ => do
    let (axs₁, ⟨m₁, Γ₁, χ₁⟩) ← checkProofTree tr₁
    let (axs₂, ⟨m₂, Γ₂, χ₂⟩) ← checkProofTree tr₂
    if h₁ : m₁ = n then
      if h₂ : m₂ = n then
        let Γ₁' : List (ArithFormula n) := h₁ ▸ Γ₁
        let Γ₂' : List (ArithFormula n) := h₂ ▸ Γ₂
        let χ₁' : ArithFormula n := h₁ ▸ χ₁
        let χ₂' : ArithFormula n := h₂ ▸ χ₂
        if decide (Γ₁' = Γ₂' ∧ χ₁' = .eq t₁ t₂ ∧ χ₂' = φ.subst0 t₁) then
          some (axs₁ ++ axs₂, ⟨n, Γ₁', φ.subst0 t₂⟩)
        else none
      else none
    else none

@[simp]
theorem checkProofTree_ax (φ : ArithSentence) :
    checkProofTree (.ax φ) = some ([φ], ⟨0, [], φ⟩) := rfl

@[simp]
theorem checkProofTree_hyp (n : ℕ) (Γ : List (ArithFormula n)) (φ : ArithFormula n) :
    checkProofTree (.hyp n Γ φ) =
      if decide (φ ∈ Γ) then some ([], ⟨n, Γ, φ⟩) else none := rfl

@[simp]
theorem checkProofTree_weakenCtx (n : ℕ) (tr : ProofTree) (Δ : List (ArithFormula n)) :
    checkProofTree (.weakenCtx n tr Δ) = (do
      let (axs, ⟨m, Γ, φ⟩) ← checkProofTree tr
      if h : m = n then
        let Γ' : List (ArithFormula n) := h ▸ Γ
        let φ' : ArithFormula n := h ▸ φ
        if Γ'.all (fun ψ ↦ decide (ψ ∈ Δ)) then some (axs, ⟨n, Δ, φ'⟩) else none
      else none) := rfl

@[simp]
theorem checkProofTree_impIntro (tr : ProofTree) :
    checkProofTree (.impIntro tr) = (do
      let (axs, ⟨n, ctx, ψ⟩) ← checkProofTree tr
      match ctx with
      | [] => none
      | φ :: Γ => some (axs, ⟨n, Γ, φ.imp ψ⟩)) := rfl

@[simp]
theorem checkProofTree_impElim (tr₁ tr₂ : ProofTree) :
    checkProofTree (.impElim tr₁ tr₂) = (do
      let (axs₁, ⟨n₁, Γ₁, χ⟩) ← checkProofTree tr₁
      let (axs₂, ⟨n₂, Γ₂, φ⟩) ← checkProofTree tr₂
      if h : n₁ = n₂ then
        let Γ₁' : List (ArithFormula n₂) := h ▸ Γ₁
        let χ' : ArithFormula n₂ := h ▸ χ
        match χ' with
        | .imp α ψ =>
          if decide (Γ₁' = Γ₂ ∧ α = φ) then some (axs₁ ++ axs₂, ⟨n₂, Γ₂, ψ⟩) else none
        | _ => none
      else none) := rfl

@[simp]
theorem checkProofTree_botElim (n : ℕ) (φ : ArithFormula n) (tr : ProofTree) :
    checkProofTree (.botElim n φ tr) = (do
      let (axs, ⟨m, Γ, χ⟩) ← checkProofTree tr
      if h : m = n then
        let Γ' : List (ArithFormula n) := h ▸ Γ
        let χ' : ArithFormula n := h ▸ χ
        if decide (χ' = .bot) then some (axs, ⟨n, Γ', φ⟩) else none
      else none) := rfl

@[simp]
theorem checkProofTree_byContra (tr : ProofTree) :
    checkProofTree (.byContra tr) = (do
      let (axs, ⟨n, ctx, χ⟩) ← checkProofTree tr
      match ctx with
      | [] => none
      | α :: Γ =>
        match α with
        | .imp φ .bot =>
          if decide (χ = .bot) then some (axs, ⟨n, Γ, φ⟩) else none
        | _ => none) := rfl

@[simp]
theorem checkProofTree_weakenVar (tr : ProofTree) :
    checkProofTree (.weakenVar tr) = (do
      let (axs, ⟨n, Γ, φ⟩) ← checkProofTree tr
      some (axs, ⟨n + 1, Γ.map ArithFormula.weaken, φ.weaken⟩)) := rfl

@[simp]
theorem checkProofTree_allIntro (n : ℕ) (Γ : List (ArithFormula n)) (tr : ProofTree) :
    checkProofTree (.allIntro n Γ tr) = (do
      let (axs, ⟨m, ctx, φ⟩) ← checkProofTree tr
      if h : m = n + 1 then
        let ctx' : List (ArithFormula (n + 1)) := h ▸ ctx
        let φ' : ArithFormula (n + 1) := h ▸ φ
        if decide (ctx' = Γ.map ArithFormula.weaken) then some (axs, ⟨n, Γ, .all φ'⟩) else none
      else none) := rfl

@[simp]
theorem checkProofTree_allElim (n : ℕ) (φ : ArithFormula (n + 1)) (t : ArithTerm n)
    (tr : ProofTree) :
    checkProofTree (.allElim n φ t tr) = (do
      let (axs, ⟨m, Γ, χ⟩) ← checkProofTree tr
      if h : m = n then
        let Γ' : List (ArithFormula n) := h ▸ Γ
        let χ' : ArithFormula n := h ▸ χ
        if decide (χ' = .all φ) then some (axs, ⟨n, Γ', φ.subst0 t⟩) else none
      else none) := rfl

@[simp]
theorem checkProofTree_eqRefl (n : ℕ) (Γ : List (ArithFormula n)) (t : ArithTerm n) :
    checkProofTree (.eqRefl n Γ t) = some ([], ⟨n, Γ, .eq t t⟩) := rfl

@[simp]
theorem checkProofTree_eqSubst (n : ℕ) (φ : ArithFormula (n + 1)) (t₁ t₂ : ArithTerm n)
    (tr₁ tr₂ : ProofTree) :
    checkProofTree (.eqSubst n φ t₁ t₂ tr₁ tr₂) = (do
      let (axs₁, ⟨m₁, Γ₁, χ₁⟩) ← checkProofTree tr₁
      let (axs₂, ⟨m₂, Γ₂, χ₂⟩) ← checkProofTree tr₂
      if h₁ : m₁ = n then
        if h₂ : m₂ = n then
          let Γ₁' : List (ArithFormula n) := h₁ ▸ Γ₁
          let Γ₂' : List (ArithFormula n) := h₂ ▸ Γ₂
          let χ₁' : ArithFormula n := h₁ ▸ χ₁
          let χ₂' : ArithFormula n := h₂ ▸ χ₂
          if decide (Γ₁' = Γ₂' ∧ χ₁' = .eq t₁ t₂ ∧ χ₂' = φ.subst0 t₁) then
            some (axs₁ ++ axs₂, ⟨n, Γ₁', φ.subst0 t₂⟩)
          else none
        else none
      else none) := rfl

/-- Exact equivalence between `Derivable T Γ φ` and finite checked `ProofTree`s. -/
theorem derivable_iff_exists_proofTree {T : Set ArithSentence} {n : ℕ}
    {Γ : List (ArithFormula n)} {φ : ArithFormula n} :
    Derivable T Γ φ ↔
      ∃ (tr : ProofTree) (axs : List ArithSentence),
        checkProofTree tr = some (axs, ⟨n, Γ, φ⟩) ∧ ∀ χ ∈ axs, χ ∈ T := by
  constructor
  · intro hd
    induction hd with
    | @ax ψ h =>
      exact ⟨.ax ψ, [ψ], rfl, fun χ hχ ↦ (List.mem_singleton.mp hχ) ▸ h⟩
    | @hyp n' Γ' φ' h =>
      exact ⟨.hyp n' Γ' φ', [], by simp [h], fun _ hm ↦ nomatch hm⟩
    | @weakenCtx n' Γ' Δ' φ' _ hsub ih =>
      obtain ⟨tr, axs, htr, haxs⟩ := ih
      refine ⟨.weakenCtx n' tr Δ', axs, ?_, haxs⟩
      have hall : (Γ'.all fun ψ ↦ decide (ψ ∈ Δ')) = true :=
        List.all_eq_true.mpr fun ψ hψ ↦ decide_eq_true (hsub ψ hψ)
      simp only [checkProofTree_weakenCtx, htr, bind, Option.bind, ↓reduceDIte, hall, ↓reduceIte]
    | impIntro _ ih =>
      obtain ⟨tr, axs, htr, haxs⟩ := ih
      exact ⟨.impIntro tr, axs, by simp [htr], haxs⟩
    | impElim _ _ ih₁ ih₂ =>
      obtain ⟨tr₁, axs₁, htr₁, haxs₁⟩ := ih₁
      obtain ⟨tr₂, axs₂, htr₂, haxs₂⟩ := ih₂
      refine ⟨.impElim tr₁ tr₂, axs₁ ++ axs₂, by simp [htr₁, htr₂], ?_⟩
      intro χ hχ
      rcases List.mem_append.mp hχ with h₁ | h₂
      · exact haxs₁ χ h₁
      · exact haxs₂ χ h₂
    | @botElim n' Γ' ψ _ ih =>
      obtain ⟨tr, axs, htr, haxs⟩ := ih
      exact ⟨.botElim n' ψ tr, axs, by simp [htr], haxs⟩
    | byContra _ ih =>
      obtain ⟨tr, axs, htr, haxs⟩ := ih
      exact ⟨.byContra tr, axs, by simp [htr, ArithFormula.neg_eq_imp], haxs⟩
    | weakenVar _ ih =>
      obtain ⟨tr, axs, htr, haxs⟩ := ih
      exact ⟨.weakenVar tr, axs, by simp [htr], haxs⟩
    | @allIntro n' Γ' φ' _ ih =>
      obtain ⟨tr, axs, htr, haxs⟩ := ih
      exact ⟨.allIntro n' Γ' tr, axs, by simp [htr], haxs⟩
    | @allElim n' Γ' ψ t _ ih =>
      obtain ⟨tr, axs, htr, haxs⟩ := ih
      exact ⟨.allElim n' ψ t tr, axs, by simp [htr], haxs⟩
    | @eqRefl n' Γ' t =>
      exact ⟨.eqRefl n' Γ' t, [], rfl, fun _ hm ↦ nomatch hm⟩
    | @eqSubst n' Γ' ψ t₁ t₂ _ _ ih₁ ih₂ =>
      obtain ⟨tr₁, axs₁, htr₁, haxs₁⟩ := ih₁
      obtain ⟨tr₂, axs₂, htr₂, haxs₂⟩ := ih₂
      refine ⟨.eqSubst n' ψ t₁ t₂ tr₁ tr₂, axs₁ ++ axs₂, by simp [htr₁, htr₂], ?_⟩
      intro χ hχ
      rcases List.mem_append.mp hχ with h₁ | h₂
      · exact haxs₁ χ h₁
      · exact haxs₂ χ h₂
  · rintro ⟨tr, axs, htr, haxs⟩
    induction tr generalizing n Γ φ axs with
    | ax ψ =>
      simp only [checkProofTree_ax, Option.some.injEq, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, hsig⟩
      cases hsig
      exact .ax (haxs ψ List.mem_cons_self)
    | hyp m Δ ψ =>
      rw [checkProofTree_hyp] at htr
      by_cases hmem : ψ ∈ Δ
      · simp only [hmem, decide_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, hsig⟩
        cases hsig
        exact .hyp hmem
      · simp [hmem] at htr
    | weakenCtx m tr Δ ih =>
      rw [checkProofTree_weakenCtx] at htr
      rcases htr₀ : checkProofTree tr with _ | ⟨axs₀, ⟨k, Γ₀, φ₀⟩⟩ <;> rw [htr₀] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      by_cases hk : k = m
      · subst k
        simp only [↓reduceDIte] at htr
        by_cases hall : (Γ₀.all fun ψ ↦ decide (ψ ∈ Δ)) = true
        · simp only [hall, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, hsig⟩
          cases hsig
          exact .weakenCtx (ih axs₀ htr₀ haxs)
            (fun ψ hψ ↦ of_decide_eq_true ((List.all_eq_true.mp hall) ψ hψ))
        · simp [hall] at htr
      · simp [hk] at htr
    | impIntro tr ih =>
      rw [checkProofTree_impIntro] at htr
      rcases htr₀ : checkProofTree tr with _ | ⟨axs₀, ⟨k, ctx, ψ⟩⟩ <;> rw [htr₀] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      rcases ctx with _ | ⟨α, Γ₀⟩
      · cases htr
      · simp only [Option.some.injEq, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, hsig⟩
        cases hsig
        exact .impIntro (ih axs₀ htr₀ haxs)
    | impElim tr₁ tr₂ ih₁ ih₂ =>
      rw [checkProofTree_impElim] at htr
      rcases htr₁ : checkProofTree tr₁ with _ | ⟨axs₁, ⟨n₁, Γ₁, χ⟩⟩ <;> rw [htr₁] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      rcases htr₂ : checkProofTree tr₂ with _ | ⟨axs₂, ⟨n₂, Γ₂, α⟩⟩ <;> rw [htr₂] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      by_cases hn : n₁ = n₂
      · subst n₁
        simp only [↓reduceDIte] at htr
        rcases χ with _ | _ | _ | ⟨β, ψ⟩ | _ <;> try cases htr
        dsimp only at htr
        by_cases hcond : Γ₁ = Γ₂ ∧ β = α
        · obtain ⟨rfl, rfl⟩ := hcond
          simp only [and_self, decide_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, hsig⟩
          cases hsig
          exact .impElim
            (ih₁ axs₁ htr₁ fun _ hm ↦ haxs _ (List.mem_append_left _ hm))
            (ih₂ axs₂ htr₂ fun _ hm ↦ haxs _ (List.mem_append_right _ hm))
        · simp [hcond] at htr
      · simp [hn] at htr
    | botElim m ψ tr ih =>
      rw [checkProofTree_botElim] at htr
      rcases htr₀ : checkProofTree tr with _ | ⟨axs₀, ⟨k, Γ₀, χ⟩⟩ <;> rw [htr₀] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      by_cases hk : k = m
      · subst k
        simp only [↓reduceDIte] at htr
        by_cases hbot : χ = .bot
        · subst χ
          simp only [decide_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, hsig⟩
          cases hsig
          exact .botElim _ (ih axs₀ htr₀ haxs)
        · simp [hbot] at htr
      · simp [hk] at htr
    | byContra tr ih =>
      rw [checkProofTree_byContra] at htr
      rcases htr₀ : checkProofTree tr with _ | ⟨axs₀, ⟨k, ctx, χ⟩⟩ <;> rw [htr₀] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      rcases ctx with _ | ⟨α, Γ₀⟩
      · cases htr
      · rcases α with _ | _ | _ | ⟨ψ, δ⟩ | _ <;> try cases htr
        rcases δ with _ | _ | _ | _ | _ <;> try cases htr
        dsimp only at htr
        by_cases hbot : χ = .bot
        · subst χ
          simp only [decide_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, hsig⟩
          cases hsig
          exact .byContra (ih axs₀ htr₀ haxs)
        · simp [hbot] at htr
    | weakenVar tr ih =>
      rw [checkProofTree_weakenVar] at htr
      rcases htr₀ : checkProofTree tr with _ | ⟨axs₀, ⟨k, Γ₀, φ₀⟩⟩ <;> rw [htr₀] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      simp only [Option.some.injEq, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, hsig⟩
      cases hsig
      exact .weakenVar (ih axs₀ htr₀ haxs)
    | allIntro m Δ tr ih =>
      rw [checkProofTree_allIntro] at htr
      rcases htr₀ : checkProofTree tr with _ | ⟨axs₀, ⟨k, ctx, ψ⟩⟩ <;> rw [htr₀] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      by_cases hk : k = m + 1
      · subst k
        simp only [↓reduceDIte] at htr
        by_cases hctx : ctx = Δ.map ArithFormula.weaken
        · subst ctx
          simp only [decide_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, hsig⟩
          cases hsig
          exact .allIntro (ih axs₀ htr₀ haxs)
        · simp [hctx] at htr
      · simp [hk] at htr
    | allElim m ψ t tr ih =>
      rw [checkProofTree_allElim] at htr
      rcases htr₀ : checkProofTree tr with _ | ⟨axs₀, ⟨k, Γ₀, χ⟩⟩ <;> rw [htr₀] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      by_cases hk : k = m
      · subst k
        simp only [↓reduceDIte] at htr
        by_cases hall : χ = .all ψ
        · subst χ
          simp only [decide_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, hsig⟩
          cases hsig
          exact .allElim ψ t (ih axs₀ htr₀ haxs)
        · simp [hall] at htr
      · simp [hk] at htr
    | eqRefl m Δ t =>
      simp only [checkProofTree_eqRefl, Option.some.injEq, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, hsig⟩
      cases hsig
      exact .eqRefl _ _
    | eqSubst m ψ t₁ t₂ tr₁ tr₂ ih₁ ih₂ =>
      rw [checkProofTree_eqSubst] at htr
      rcases htr₁ : checkProofTree tr₁ with _ | ⟨axs₁, ⟨m₁, Γ₁, χ₁⟩⟩ <;> rw [htr₁] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      rcases htr₂ : checkProofTree tr₂ with _ | ⟨axs₂, ⟨m₂, Γ₂, χ₂⟩⟩ <;> rw [htr₂] at htr
      · cases htr
      dsimp only [bind, Option.bind] at htr
      by_cases h₁ : m₁ = m
      · subst m₁
        simp only [↓reduceDIte] at htr
        by_cases h₂ : m₂ = m
        · subst m₂
          simp only [↓reduceDIte] at htr
          by_cases hcond : Γ₁ = Γ₂ ∧ χ₁ = .eq t₁ t₂ ∧ χ₂ = ψ.subst0 t₁
          · obtain ⟨rfl, rfl, rfl⟩ := hcond
            simp only [and_self, decide_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, hsig⟩
            cases hsig
            exact .eqSubst ψ t₁ t₂
              (ih₁ axs₁ htr₁ fun _ hm ↦ haxs _ (List.mem_append_left _ hm))
              (ih₂ axs₂ htr₂ fun _ hm ↦ haxs _ (List.mem_append_right _ hm))
          · simp [hcond] at htr
        · simp [h₂] at htr
      · simp [h₁] at htr

/-- Closed-sentence provability `Provable T φ` via finite checked `ProofTree`s. -/
theorem provable_iff_exists_proofTree {T : Set ArithSentence} {φ : ArithSentence} :
    Provable T φ ↔
      ∃ (tr : ProofTree) (axs : List ArithSentence),
        checkProofTree tr = some (axs, ⟨0, [], φ⟩) ∧ ∀ χ ∈ axs, χ ∈ T :=
  derivable_iff_exists_proofTree

end PaperLib.Logic.Arithmetic
