module

public import PaperLib.Logic.NonClassical.Paraconsistent.Syntax
public import Mathlib.Data.Finset.Defs

import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic

/-!
# Hilbert Calculi, Deduction Theorem, Compactness, Soundness, and Paraconsistency

This module formalizes da Costa's paraconsistent propositional calculus $C_\omega$
(`Paraconsistent.ComegaProvable`), its finite-chain Gödel extensions $C_{\omega, n}$
(`Paraconsistent.ComegaNProvable`), and its Dummett prelinear extension $C_{\omega, \infty}$
(`Paraconsistent.ComegaInftyProvable`) over the signature `{∧, ∨, →, ¬}`. We establish uniform
substitution and variable-renaming invariance, the Deduction Theorem (`insert_iff`), syntactic
compactness (`iff_exists_finset_subset`), positive intuitionistic combinators, semantic entailment
and soundness into Fidel structures (`SemEntails`, `SemNEntails`, `SemInftyEntails`), and
paraconsistency witnesses on $\mathcal{M}_3$ proving that `{var p, (var p).neg} ⊬ var q` and
`⊬ ((var p).neg.and (var p)).imp (var q)` across $C_\omega$, $C_{\omega, n}$ ($n \ge 3$), and
$C_{\omega, \infty}$.

## Main declarations

- `Paraconsistent.ComegaProvable`, `Paraconsistent.ComegaNProvable.godelAxiomSet`,
  `Paraconsistent.ComegaNProvable`, `Paraconsistent.ComegaInftyProvable.prelinearAxiomSet`,
  `Paraconsistent.ComegaInftyProvable`.
- `Paraconsistent.ComegaProvable.of_forall_provable`, `Paraconsistent.ComegaProvable.mono`,
  `Paraconsistent.ComegaProvable.bind`, `Paraconsistent.ComegaProvable.map`,
  `Paraconsistent.ComegaProvable.insert_iff`,
  `Paraconsistent.ComegaProvable.iff_exists_finset_subset`.
- `Paraconsistent.ComegaNProvable.insert_iff`,
  `Paraconsistent.ComegaNProvable.iff_exists_finset_subset`,
  `Paraconsistent.ComegaInftyProvable.insert_iff`,
  `Paraconsistent.ComegaInftyProvable.iff_exists_finset_subset`.
- `Paraconsistent.ComegaFormula.SemEntails`, `Paraconsistent.ComegaFormula.SemNEntails`,
  `Paraconsistent.ComegaFormula.SemInftyEntails`, `Paraconsistent.ComegaProvable.eval_eq_top`,
  `Paraconsistent.ComegaNProvable.eval_eq_top`, `Paraconsistent.ComegaInftyProvable.eval_eq_top`.
- `Paraconsistent.ComegaFormula.not_semEntails_pair_neg`,
  `Paraconsistent.ComegaFormula.not_semInftyEntails_pair_neg`,
  `Paraconsistent.ComegaProvable.not_comegaProvable_pair_neg`,
  `Paraconsistent.ComegaProvable.not_comegaProvable_and_neg_imp`,
  `Paraconsistent.ComegaNProvable.not_comegaNProvable_and_neg_imp`,
  `Paraconsistent.ComegaInftyProvable.not_comegaInftyProvable_and_neg_imp`.

## References

* Aldo Figallo-Orellano and Juan Sebastián Slagter (2022), Paraconsistent models of
  Zermelo-Fraenkel set theory, arXiv:2210.08070 (originating paper omitted from all three
  modules and JSONL annotations)
* N. C. A. da Costa (1974), On the theory of inconsistent formal systems, Notre Dame J. Formal
  Logic 15, 497-510 (omitted from Syntax.lean, Calculus.lean, and JSONL annotations)
* M. M. Fidel (1977), The decidability of the calculi C_n, Rep. Math. Logic 8, 31-40 (omitted
  from Syntax.lean, Calculus.lean, and JSONL annotations)
-/

universe u v w

@[expose] public section

/-! ### Order-Isomorphism Transfer for Prelinearity and Finite-Chain Boundedness -/

namespace GeneralizedHeytingAlgebra

private lemma orderIso_map_himp {A : Type u} {B : Type v}
    [GeneralizedHeytingAlgebra A] [GeneralizedHeytingAlgebra B] (e : B ≃o A) (a b : B) :
    e (a ⇨ b) = e a ⇨ e b := by
  apply eq_of_forall_le_iff
  intro c
  rw [← e.apply_symm_apply c, e.map_rel_iff, le_himp_iff, le_himp_iff,
    ← e.map_rel_iff (a := e.symm c ⊓ a), map_inf, e.apply_symm_apply]

private lemma orderIso_map_supFin {A : Type u} {B : Type v}
    [GeneralizedHeytingAlgebra A] [GeneralizedHeytingAlgebra B] (e : B ≃o A) :
    ∀ {k : ℕ} (f : Fin (k + 1) → B), e (supFin f) = supFin fun i ↦ e (f i)
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [supFin_succ, map_sup]
    rw [orderIso_map_supFin e (fun i ↦ f i.succ)]

/-- Transfer Dummett prelinearity backwards across an order isomorphism `e : B ≃o A`. -/
theorem isPrelinear_of_orderIso {A : Type u} {B : Type v}
    [GeneralizedHeytingAlgebra A] [GeneralizedHeytingAlgebra B] (e : B ≃o A)
    (hpre : IsPrelinear A) : IsPrelinear B := fun a b ↦ by
  apply e.injective
  rw [map_sup, orderIso_map_himp, orderIso_map_himp, map_top]
  exact hpre (e a) (e b)

/-- Transfer `n`-chain boundedness backwards across an order isomorphism `e : B ≃o A`. -/
theorem isChainBounded_of_orderIso {A : Type u} {B : Type v}
    [GeneralizedHeytingAlgebra A] [GeneralizedHeytingAlgebra B] (e : B ≃o A) {n : ℕ}
    (hcb : IsChainBounded A n) : IsChainBounded B n := fun {m} hm a ↦ by
  apply e.injective
  rw [orderIso_map_supFin, map_top]
  have heq : (fun i : Fin (m + 1) ↦ e (a i.castSucc ⇨ a i.succ)) =
      fun i : Fin (m + 1) ↦ e (a i.castSucc) ⇨ e (a i.succ) := by
    ext i
    exact orderIso_map_himp e (a i.castSucc) (a i.succ)
  rw [heq]
  exact hcb hm (fun i ↦ e (a i))

end GeneralizedHeytingAlgebra

namespace Paraconsistent

/-! ### Hilbert Calculi for `C_ω`, `C_{ω,n}`, and `C_{ω,∞}` -/

/-- Hilbert provability `ComegaProvable Γ φ` (`Γ ⊢_ω φ`) in da Costa's paraconsistent calculus
$C_\omega$ over axioms `(A1)`–`(A10)` and Modus Ponens. -/
inductive ComegaProvable {P : Type u} (Γ : Set (ComegaFormula P)) : ComegaFormula P → Prop where
  /-- Hypothesis rule: every `φ ∈ Γ` is provable from `Γ`. -/
  | hyp {φ : ComegaFormula P} (h : φ ∈ Γ) : ComegaProvable Γ φ
  /-- Modus Ponens: from `φ → ψ` and `φ`, infer `ψ`. -/
  | mp {φ ψ : ComegaFormula P} :
      ComegaProvable Γ (φ.imp ψ) → ComegaProvable Γ φ → ComegaProvable Γ ψ
  /-- Positive implication axiom `(A1)`: `φ → (ψ → φ)`. -/
  | axA1 (φ ψ : ComegaFormula P) : ComegaProvable Γ (φ.imp (ψ.imp φ))
  /-- Implication distribution axiom `(A2)`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | axA2 (φ ψ χ : ComegaFormula P) :
      ComegaProvable Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction left elimination `(A3)`: `(φ ∧ ψ) → φ`. -/
  | axA3 (φ ψ : ComegaFormula P) : ComegaProvable Γ ((φ.and ψ).imp φ)
  /-- Conjunction right elimination `(A4)`: `(φ ∧ ψ) → ψ`. -/
  | axA4 (φ ψ : ComegaFormula P) : ComegaProvable Γ ((φ.and ψ).imp ψ)
  /-- Conjunction introduction `(A5)`: `φ → (ψ → (φ ∧ ψ))`. -/
  | axA5 (φ ψ : ComegaFormula P) : ComegaProvable Γ (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left introduction `(A6)`: `φ → (φ ∨ ψ)`. -/
  | axA6 (φ ψ : ComegaFormula P) : ComegaProvable Γ (φ.imp (φ.or ψ))
  /-- Disjunction right introduction `(A7)`: `ψ → (φ ∨ ψ)`. -/
  | axA7 (φ ψ : ComegaFormula P) : ComegaProvable Γ (ψ.imp (φ.or ψ))
  /-- Disjunction elimination `(A8)`: `(φ → χ) → ((ψ → χ) → ((φ ∨ ψ) → χ))`. -/
  | axA8 (φ ψ χ : ComegaFormula P) :
      ComegaProvable Γ ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Excluded middle `(A9)`: `φ ∨ ¬φ`. -/
  | axA9 (φ : ComegaFormula P) : ComegaProvable Γ (φ.or φ.neg)
  /-- Double-negation elimination `(A10)`: `¬¬φ → φ`. -/
  | axA10 (φ : ComegaFormula P) : ComegaProvable Γ (φ.neg.neg.imp φ)

/-- Set of all $n$-chain Gödel disjunction axiom instances `G_n` over `ComegaFormula P`. -/
def ComegaNProvable.godelAxiomSet (P : Type u) (n : ℕ) : Set (ComegaFormula P) :=
  {θ | ∃ (m : ℕ) (_ : m + 1 = n) (g : Fin (m + 2) → ComegaFormula P),
    θ = ComegaFormula.godelSchema g}

/-- Definitional unfolding of `ComegaNProvable.godelAxiomSet`. -/
lemma ComegaNProvable.godelAxiomSet_def (P : Type u) (n : ℕ) :
    ComegaNProvable.godelAxiomSet P n =
      {θ | ∃ (m : ℕ) (_ : m + 1 = n) (g : Fin (m + 2) → ComegaFormula P),
        θ = ComegaFormula.godelSchema g} := rfl

/-- Membership characterization for `ComegaNProvable.godelAxiomSet`. -/
@[simp, grind =] lemma ComegaNProvable.mem_godelAxiomSet_iff {P : Type u} {n : ℕ}
    {θ : ComegaFormula P} :
    θ ∈ ComegaNProvable.godelAxiomSet P n ↔
      ∃ (m : ℕ) (_ : m + 1 = n) (g : Fin (m + 2) → ComegaFormula P),
        θ = ComegaFormula.godelSchema g := Iff.rfl

/-- Hilbert provability `ComegaNProvable n Γ φ` (`Γ ⊢_{ω, n} φ`) in the $n$-chain extension
$C_{\omega, n}$, defined by adjoining all `(G_n)` axiom instances to `Γ`. -/
def ComegaNProvable {P : Type u} (n : ℕ) (Γ : Set (ComegaFormula P))
    (φ : ComegaFormula P) : Prop :=
  ComegaProvable (Γ ∪ ComegaNProvable.godelAxiomSet P n) φ

/-- Definitional unfolding of `ComegaNProvable`. -/
lemma comegaNProvable_def {P : Type u} (n : ℕ) (Γ : Set (ComegaFormula P))
    (φ : ComegaFormula P) :
    ComegaNProvable n Γ φ = ComegaProvable (Γ ∪ ComegaNProvable.godelAxiomSet P n) φ := rfl

/-- Characterization of `ComegaNProvable n Γ φ`. -/
@[grind =] lemma comegaNProvable_iff {P : Type u} {n : ℕ} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaNProvable n Γ φ ↔ ComegaProvable (Γ ∪ ComegaNProvable.godelAxiomSet P n) φ := Iff.rfl

/-- Set of all Dummett prelinearity axiom instances `(β → α) ∨ (α → β)` over `ComegaFormula P`. -/
def ComegaInftyProvable.prelinearAxiomSet (P : Type u) : Set (ComegaFormula P) :=
  {θ | ∃ α β : ComegaFormula P, θ = (β.imp α).or (α.imp β)}

/-- Definitional unfolding of `ComegaInftyProvable.prelinearAxiomSet`. -/
lemma ComegaInftyProvable.prelinearAxiomSet_def (P : Type u) :
    ComegaInftyProvable.prelinearAxiomSet P =
      {θ | ∃ α β : ComegaFormula P, θ = (β.imp α).or (α.imp β)} := rfl

/-- Membership characterization for `ComegaInftyProvable.prelinearAxiomSet`. -/
@[simp, grind =] lemma ComegaInftyProvable.mem_prelinearAxiomSet_iff {P : Type u}
    {θ : ComegaFormula P} :
    θ ∈ ComegaInftyProvable.prelinearAxiomSet P ↔
      ∃ α β : ComegaFormula P, θ = (β.imp α).or (α.imp β) := Iff.rfl

/-- Hilbert provability `ComegaInftyProvable Γ φ` (`Γ ⊢_{ω, ∞} φ`) in the prelinear extension
$C_{\omega, \infty}$, defined by adjoining Dummett's prelinearity axiom schema `(L)`. -/
def ComegaInftyProvable {P : Type u} (Γ : Set (ComegaFormula P)) (φ : ComegaFormula P) : Prop :=
  ComegaProvable (Γ ∪ ComegaInftyProvable.prelinearAxiomSet P) φ

/-- Definitional unfolding of `ComegaInftyProvable`. -/
lemma comegaInftyProvable_def {P : Type u} (Γ : Set (ComegaFormula P)) (φ : ComegaFormula P) :
    ComegaInftyProvable Γ φ =
      ComegaProvable (Γ ∪ ComegaInftyProvable.prelinearAxiomSet P) φ := rfl

/-- Characterization of `ComegaInftyProvable Γ φ`. -/
@[grind =] lemma comegaInftyProvable_iff {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    ComegaInftyProvable Γ φ ↔
      ComegaProvable (Γ ∪ ComegaInftyProvable.prelinearAxiomSet P) φ := Iff.rfl

/-! ### Semantic Entailment and Paraconsistency Structures -/

namespace ComegaFormula

/-- Semantic entailment `SemEntails.{u, v} Γ φ` (`Γ ⊨_ω φ`) across all Fidel structures over
generalized Heyting algebras `A : Type v`. -/
def SemEntails {P : Type u} (Γ : Set (ComegaFormula P)) (φ : ComegaFormula P) : Prop :=
  ∀ (A : Type v) [GeneralizedHeytingAlgebra A] (S : FidelStructure A) (v : FidelValuation P S),
    v.ModelsTheory Γ → v φ = ⊤

/-- Definitional unfolding of `ComegaFormula.SemEntails`. -/
lemma semEntails_def {P : Type u} (Γ : Set (ComegaFormula P)) (φ : ComegaFormula P) :
    SemEntails.{u, v} Γ φ =
      ∀ (A : Type v) [GeneralizedHeytingAlgebra A] (S : FidelStructure A) (v : FidelValuation P S),
        v.ModelsTheory Γ → v φ = ⊤ := rfl

/-- Characterization of `ComegaFormula.SemEntails`. -/
@[grind =] lemma semEntails_iff {P : Type u} {Γ : Set (ComegaFormula P)} {φ : ComegaFormula P} :
    SemEntails.{u, v} Γ φ ↔
      ∀ (A : Type v) [GeneralizedHeytingAlgebra A] (S : FidelStructure A) (v : FidelValuation P S),
        v.ModelsTheory Γ → v φ = ⊤ := Iff.rfl

/-- Semantic entailment `SemNEntails.{u, v} n Γ φ` (`Γ ⊨_{ω, n} φ`) across Fidel structures
whose generalized Heyting reduct `A : Type v` is `n`-chain bounded. -/
def SemNEntails {P : Type u} (n : ℕ) (Γ : Set (ComegaFormula P))
    (φ : ComegaFormula P) : Prop :=
  ∀ (A : Type v) [GeneralizedHeytingAlgebra A],
    GeneralizedHeytingAlgebra.IsChainBounded A n →
      ∀ (S : FidelStructure A) (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤

/-- Definitional unfolding of `ComegaFormula.SemNEntails`. -/
lemma semNEntails_def {P : Type u} (n : ℕ) (Γ : Set (ComegaFormula P)) (φ : ComegaFormula P) :
    SemNEntails.{u, v} n Γ φ =
      ∀ (A : Type v) [GeneralizedHeytingAlgebra A],
        GeneralizedHeytingAlgebra.IsChainBounded A n →
          ∀ (S : FidelStructure A) (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤ := rfl

/-- Characterization of `ComegaFormula.SemNEntails`. -/
@[grind =] lemma semNEntails_iff {P : Type u} {n : ℕ} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    SemNEntails.{u, v} n Γ φ ↔
      ∀ (A : Type v) [GeneralizedHeytingAlgebra A],
        GeneralizedHeytingAlgebra.IsChainBounded A n →
          ∀ (S : FidelStructure A) (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤ := Iff.rfl

/-- Semantic entailment `SemInftyEntails.{u, v} Γ φ` (`Γ ⊨_{ω, ∞} φ`) across Fidel structures
whose generalized Heyting reduct `A : Type v` is prelinear. -/
def SemInftyEntails {P : Type u} (Γ : Set (ComegaFormula P))
    (φ : ComegaFormula P) : Prop :=
  ∀ (A : Type v) [GeneralizedHeytingAlgebra A],
    GeneralizedHeytingAlgebra.IsPrelinear A →
      ∀ (S : FidelStructure A) (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤

/-- Definitional unfolding of `ComegaFormula.SemInftyEntails`. -/
lemma semInftyEntails_def {P : Type u} (Γ : Set (ComegaFormula P)) (φ : ComegaFormula P) :
    SemInftyEntails.{u, v} Γ φ =
      ∀ (A : Type v) [GeneralizedHeytingAlgebra A],
        GeneralizedHeytingAlgebra.IsPrelinear A →
          ∀ (S : FidelStructure A) (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤ := rfl

/-- Characterization of `ComegaFormula.SemInftyEntails`. -/
@[grind =] lemma semInftyEntails_iff {P : Type u} {Γ : Set (ComegaFormula P)}
    {φ : ComegaFormula P} :
    SemInftyEntails.{u, v} Γ φ ↔
      ∀ (A : Type v) [GeneralizedHeytingAlgebra A],
        GeneralizedHeytingAlgebra.IsPrelinear A →
          ∀ (S : FidelStructure A) (v : FidelValuation P S), v.ModelsTheory Γ → v φ = ⊤ := Iff.rfl

end ComegaFormula

/-! ### Proof Theory, Deduction Theorem, Compactness, and Soundness of `C_ω` -/

namespace ComegaProvable

section Calculus

variable {P : Type u} {Q : Type v} {Γ Δ : Set (ComegaFormula P)} {φ ψ χ : ComegaFormula P}

/-- Cut (transitivity of provability) for `ComegaProvable`. -/
theorem of_forall_provable (hΔ : ComegaProvable Δ φ) (hΓ : ∀ θ ∈ Δ, ComegaProvable Γ θ) :
    ComegaProvable Γ φ := by
  induction hΔ with
  | hyp hmem => exact hΓ _ hmem
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axA1 a b => exact .axA1 a b
  | axA2 a b c => exact .axA2 a b c
  | axA3 a b => exact .axA3 a b
  | axA4 a b => exact .axA4 a b
  | axA5 a b => exact .axA5 a b
  | axA6 a b => exact .axA6 a b
  | axA7 a b => exact .axA7 a b
  | axA8 a b c => exact .axA8 a b c
  | axA9 a => exact .axA9 a
  | axA10 a => exact .axA10 a

/-- Monotonicity of `ComegaProvable` under theory inclusion `Γ ⊆ Δ`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : ComegaProvable Γ φ) : ComegaProvable Δ φ :=
  h.of_forall_provable fun _ hm ↦ .hyp (hsub hm)

/-- Embedding of `ComegaProvable` into `ComegaNProvable n`. -/
theorem toComegaN (n : ℕ) (h : ComegaProvable Γ φ) : ComegaNProvable n Γ φ :=
  h.mono Set.subset_union_left

/-- Embedding of `ComegaProvable` into `ComegaInftyProvable`. -/
theorem toComegaInfty (h : ComegaProvable Γ φ) : ComegaInftyProvable Γ φ :=
  h.mono Set.subset_union_left

/-- Uniform substitution invariance of `ComegaProvable` along `σ : P → ComegaFormula Q`. -/
theorem bind (σ : P → ComegaFormula Q) (h : ComegaProvable Γ φ) :
    ComegaProvable (ComegaFormula.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hmem => exact .hyp (Set.mem_image_of_mem _ hmem)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axA1 a b => exact .axA1 (a.bind σ) (b.bind σ)
  | axA2 a b c => exact .axA2 (a.bind σ) (b.bind σ) (c.bind σ)
  | axA3 a b => exact .axA3 (a.bind σ) (b.bind σ)
  | axA4 a b => exact .axA4 (a.bind σ) (b.bind σ)
  | axA5 a b => exact .axA5 (a.bind σ) (b.bind σ)
  | axA6 a b => exact .axA6 (a.bind σ) (b.bind σ)
  | axA7 a b => exact .axA7 (a.bind σ) (b.bind σ)
  | axA8 a b c => exact .axA8 (a.bind σ) (b.bind σ) (c.bind σ)
  | axA9 a => exact .axA9 (a.bind σ)
  | axA10 a => exact .axA10 (a.bind σ)

/-- Variable-renaming invariance of `ComegaProvable` along `f : P → Q`. -/
theorem map (f : P → Q) (h : ComegaProvable Γ φ) :
    ComegaProvable (ComegaFormula.map f '' Γ) (φ.map f) := by
  have himg : ComegaFormula.map f '' Γ = ComegaFormula.bind (ComegaFormula.var ∘ f) '' Γ := by
    ext θ
    simp [ComegaFormula.map_eq_bind]
  rw [himg, ComegaFormula.map_eq_bind]
  exact h.bind (ComegaFormula.var ∘ f)

/-- Reflexivity of provable implication: `Γ ⊢_ω φ → φ`. -/
theorem imp_refl (φ : ComegaFormula P) : ComegaProvable Γ (φ.imp φ) :=
  .mp (.mp (.axA2 φ (φ.imp φ) φ) (.axA1 φ (φ.imp φ))) (.axA1 φ φ)

/-- **Deduction Theorem** for $C_\omega$: `insert φ Γ ⊢_ω ψ ↔ Γ ⊢_ω φ → ψ`. -/
theorem insert_iff : ComegaProvable (insert φ Γ) ψ ↔ ComegaProvable Γ (φ.imp ψ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))⟩
  induction h with
  | @hyp θ hmem =>
    rcases Set.mem_insert_iff.mp hmem with hθ | hΓ
    · rw [hθ]; exact imp_refl φ
    · exact .mp (.axA1 θ φ) (.hyp hΓ)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.axA2 φ _ _) ih₁) ih₂
  | axA1 a b => exact .mp (.axA1 _ φ) (.axA1 a b)
  | axA2 a b c => exact .mp (.axA1 _ φ) (.axA2 a b c)
  | axA3 a b => exact .mp (.axA1 _ φ) (.axA3 a b)
  | axA4 a b => exact .mp (.axA1 _ φ) (.axA4 a b)
  | axA5 a b => exact .mp (.axA1 _ φ) (.axA5 a b)
  | axA6 a b => exact .mp (.axA1 _ φ) (.axA6 a b)
  | axA7 a b => exact .mp (.axA1 _ φ) (.axA7 a b)
  | axA8 a b c => exact .mp (.axA1 _ φ) (.axA8 a b c)
  | axA9 a => exact .mp (.axA1 _ φ) (.axA9 a)
  | axA10 a => exact .mp (.axA1 _ φ) (.axA10 a)

/-- **Syntactic Compactness** of $C_\omega$: every derivation uses finitely many hypotheses from
`Γ`. -/
theorem iff_exists_finset_subset : ComegaProvable Γ φ ↔
    ∃ Γ₀ : Finset (ComegaFormula P), (↑Γ₀ : Set (ComegaFormula P)) ⊆ Γ ∧
      ComegaProvable (↑Γ₀) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Γ₀, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  have hE : ((∅ : Finset (ComegaFormula P)) : Set (ComegaFormula P)) ⊆ Γ := by simp
  induction h with
  | @hyp θ hmem =>
    exact ⟨{θ}, by simpa using hmem, .hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self θ))⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Γ₁, hsub₁, h₁⟩
    rcases ih₂ with ⟨Γ₂, hsub₂, h₂⟩
    refine ⟨Γ₁ ∪ Γ₂, ?_, .mp (h₁.mono ?_) (h₂.mono ?_)⟩ <;> rw [Finset.coe_union]
    · exact Set.union_subset hsub₁ hsub₂
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  | axA1 a b => exact ⟨∅, hE, .axA1 a b⟩
  | axA2 a b c => exact ⟨∅, hE, .axA2 a b c⟩
  | axA3 a b => exact ⟨∅, hE, .axA3 a b⟩
  | axA4 a b => exact ⟨∅, hE, .axA4 a b⟩
  | axA5 a b => exact ⟨∅, hE, .axA5 a b⟩
  | axA6 a b => exact ⟨∅, hE, .axA6 a b⟩
  | axA7 a b => exact ⟨∅, hE, .axA7 a b⟩
  | axA8 a b c => exact ⟨∅, hE, .axA8 a b c⟩
  | axA9 a => exact ⟨∅, hE, .axA9 a⟩
  | axA10 a => exact ⟨∅, hE, .axA10 a⟩

/-- Transitivity of provable implication in $C_\omega$. -/
theorem imp_trans (h₁ : ComegaProvable Γ (φ.imp ψ)) (h₂ : ComegaProvable Γ (ψ.imp χ)) :
    ComegaProvable Γ (φ.imp χ) :=
  insert_iff.mp (.mp (h₂.mono (Set.subset_insert φ Γ))
    (.mp (h₁.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ))))

/-- Conjunction introduction in $C_\omega$. -/
theorem and_intro (h₁ : ComegaProvable Γ φ) (h₂ : ComegaProvable Γ ψ) :
    ComegaProvable Γ (φ.and ψ) :=
  .mp (.mp (.axA5 φ ψ) h₁) h₂

/-- Conjunction left elimination in $C_\omega$. -/
theorem and_elim_left (h : ComegaProvable Γ (φ.and ψ)) : ComegaProvable Γ φ :=
  .mp (.axA3 φ ψ) h

/-- Conjunction right elimination in $C_\omega$. -/
theorem and_elim_right (h : ComegaProvable Γ (φ.and ψ)) : ComegaProvable Γ ψ :=
  .mp (.axA4 φ ψ) h

/-- Disjunction elimination in $C_\omega$. -/
theorem or_elim (h₁ : ComegaProvable Γ (φ.imp χ)) (h₂ : ComegaProvable Γ (ψ.imp χ))
    (h₃ : ComegaProvable Γ (φ.or ψ)) : ComegaProvable Γ χ :=
  .mp (.mp (.mp (.axA8 φ ψ χ) h₁) h₂) h₃

/-- Greatest-lower-bound characterization of conjunction in $C_\omega$. -/
theorem imp_and_iff :
    ComegaProvable Γ (χ.imp (φ.and ψ)) ↔
      ComegaProvable Γ (χ.imp φ) ∧ ComegaProvable Γ (χ.imp ψ) := by
  refine ⟨fun h ↦ ⟨imp_trans h (.axA3 φ ψ), imp_trans h (.axA4 φ ψ)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [← insert_iff] at h₁ h₂ ⊢
  exact and_intro h₁ h₂

/-- Least-upper-bound characterization of disjunction in $C_\omega$. -/
theorem or_imp_iff :
    ComegaProvable Γ ((φ.or ψ).imp χ) ↔
      ComegaProvable Γ (φ.imp χ) ∧ ComegaProvable Γ (ψ.imp χ) :=
  ⟨fun h ↦ ⟨imp_trans (.axA6 φ ψ) h, imp_trans (.axA7 φ ψ) h⟩,
    fun ⟨h₁, h₂⟩ ↦ .mp (.mp (.axA8 φ ψ χ) h₁) h₂⟩

/-- Residuation adjunction `(χ ∧ φ) → ψ ↔ χ → (φ → ψ)` in $C_\omega$. -/
theorem and_imp_iff :
    ComegaProvable Γ ((χ.and φ).imp ψ) ↔ ComegaProvable Γ (χ.imp (φ.imp ψ)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← insert_iff, ← insert_iff]
    exact .mp (h.mono ((Set.subset_insert χ Γ).trans (Set.subset_insert φ _)))
      (and_intro (.hyp (Set.mem_insert_of_mem φ (Set.mem_insert χ Γ)))
        (.hyp (Set.mem_insert φ _)))
  · rw [← insert_iff]
    have hχφ : ComegaProvable (insert (χ.and φ) Γ) (χ.and φ) := .hyp (Set.mem_insert _ Γ)
    exact .mp (.mp (h.mono (Set.subset_insert _ Γ)) (and_elim_left hχφ)) (and_elim_right hχφ)

/-- **Soundness of $C_\omega$** into arbitrary Fidel structures over generalized Heyting algebras.
-/
theorem eval_eq_top {A : Type w} [GeneralizedHeytingAlgebra A] {S : FidelStructure A}
    {v : FidelValuation P S} (h : ComegaProvable Γ φ) (hv : v.ModelsTheory Γ) : v φ = ⊤ := by
  induction h with
  | hyp hmem => exact hv _ hmem
  | mp _ _ ih₁ ih₂ =>
    rw [FidelValuation.map_imp, himp_eq_top_iff] at ih₁
    exact top_unique (ih₂ ▸ ih₁)
  | axA1 a b =>
    simp [himp_eq_top_iff, le_himp_iff]
  | axA2 a b c =>
    simp only [FidelValuation.map_imp, himp_eq_top_iff, le_himp_iff]
    calc
      (v a ⇨ v b ⇨ v c) ⊓ (v a ⇨ v b) ⊓ v a
          = ((v a ⇨ v b ⇨ v c) ⊓ v a) ⊓ ((v a ⇨ v b) ⊓ v a) := by ac_rfl
      _ ≤ (v b ⇨ v c) ⊓ v b := inf_le_inf himp_inf_le himp_inf_le
      _ ≤ v c := himp_inf_le
  | axA3 a b => simp
  | axA4 a b => simp
  | axA5 a b =>
    simp [himp_eq_top_iff, le_himp_iff]
  | axA6 a b => simp
  | axA7 a b => simp
  | axA8 a b c =>
    simp only [FidelValuation.map_imp, FidelValuation.map_or, himp_eq_top_iff, le_himp_iff,
      inf_sup_left]
    exact sup_le ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
      ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)
  | axA9 a => exact FidelValuation.map_or_neg v a
  | axA10 a => exact FidelValuation.map_neg_neg_imp v a

/-- Soundness corollary in semantic entailment notation: `Γ ⊢_ω φ → Γ ⊨_ω φ`. -/
theorem to_semEntails (h : ComegaProvable Γ φ) : ComegaFormula.SemEntails.{u, w} Γ φ :=
  fun _ _ _ _ hv ↦ h.eval_eq_top hv

end Calculus

end ComegaProvable

/-! ### Proof Theory and Soundness of `C_{ω,n}` and `C_{ω,∞}` -/

namespace ComegaNProvable

section Calculus

variable {P : Type u} {Q : Type v} {n : ℕ} {Γ Δ : Set (ComegaFormula P)} {φ ψ χ : ComegaFormula P}

/-- Hypothesis rule for `ComegaNProvable`. -/
theorem hyp (h : φ ∈ Γ) : ComegaNProvable n Γ φ :=
  ComegaProvable.hyp (Set.mem_union_left _ h)

/-- Modus Ponens for `ComegaNProvable`. -/
theorem mp (h₁ : ComegaNProvable n Γ (φ.imp ψ)) (h₂ : ComegaNProvable n Γ φ) :
    ComegaNProvable n Γ ψ :=
  ComegaProvable.mp h₁ h₂

/-- $n$-chain Gödel disjunction axiom `(G_n)` in `ComegaNProvable`. -/
theorem axGodel {m : ℕ} (hm : m + 1 = n) (g : Fin (m + 2) → ComegaFormula P) :
    ComegaNProvable n Γ (ComegaFormula.godelSchema g) :=
  ComegaProvable.hyp (Set.mem_union_right _ ⟨m, hm, g, rfl⟩)

/-- Cut (transitivity of provability) for `ComegaNProvable`. -/
theorem of_forall_provable (hΔ : ComegaNProvable n Δ φ)
    (hΓ : ∀ θ ∈ Δ, ComegaNProvable n Γ θ) : ComegaNProvable n Γ φ :=
  ComegaProvable.of_forall_provable hΔ fun θ hθ ↦ by
    rcases hθ with hmem | hmem
    · exact hΓ θ hmem
    · exact ComegaProvable.hyp (Set.mem_union_right _ hmem)

/-- Monotonicity of `ComegaNProvable` under theory inclusion `Γ ⊆ Δ`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : ComegaNProvable n Γ φ) : ComegaNProvable n Δ φ :=
  ComegaProvable.mono (Set.union_subset_union_left _ hsub) h

private lemma bind_godelSchema {m : ℕ} (σ : P → ComegaFormula Q)
    (g : Fin (m + 2) → ComegaFormula P) :
    (ComegaFormula.godelSchema g).bind σ =
      ComegaFormula.godelSchema (fun i ↦ (g i).bind σ) := by
  let rec aux : ∀ {k : ℕ} (f : Fin (k + 1) → ComegaFormula P),
      (ComegaFormula.foldOrFin f).bind σ = ComegaFormula.foldOrFin fun i ↦ (f i).bind σ
    | 0, _ => rfl
    | _ + 1, f => by
      simp only [ComegaFormula.foldOrFin_succ, ComegaFormula.bind_or]
      rw [aux (fun i ↦ f i.succ)]
  exact aux fun i : Fin (m + 1) ↦ (g i.castSucc).imp (g i.succ)

/-- Uniform substitution invariance of `ComegaNProvable` along `σ : P → ComegaFormula Q`. -/
theorem bind (σ : P → ComegaFormula Q) (h : ComegaNProvable n Γ φ) :
    ComegaNProvable n (ComegaFormula.bind σ '' Γ) (φ.bind σ) :=
  (ComegaProvable.bind σ h).mono <| by
    rintro _ ⟨θ, hθ | ⟨m, hm, g, rfl⟩, rfl⟩
    · exact Set.mem_union_left _ (Set.mem_image_of_mem _ hθ)
    · exact Set.mem_union_right _ ⟨m, hm, fun i ↦ (g i).bind σ, bind_godelSchema σ g⟩

/-- Variable-renaming invariance of `ComegaNProvable` along `f : P → Q`. -/
theorem map (f : P → Q) (h : ComegaNProvable n Γ φ) :
    ComegaNProvable n (ComegaFormula.map f '' Γ) (φ.map f) := by
  have himg : ComegaFormula.map f '' Γ = ComegaFormula.bind (ComegaFormula.var ∘ f) '' Γ := by
    ext θ
    simp [ComegaFormula.map_eq_bind]
  rw [himg, ComegaFormula.map_eq_bind]
  exact h.bind (ComegaFormula.var ∘ f)

/-- **Deduction Theorem** for $C_{\omega, n}$: `insert φ Γ ⊢_{ω, n} ψ ↔ Γ ⊢_{ω, n} φ → ψ`. -/
theorem insert_iff : ComegaNProvable n (insert φ Γ) ψ ↔ ComegaNProvable n Γ (φ.imp ψ) := by
  rw [comegaNProvable_iff, comegaNProvable_iff, Set.insert_union, ComegaProvable.insert_iff]

/-- **Syntactic Compactness** of $C_{\omega, n}$. -/
theorem iff_exists_finset_subset : ComegaNProvable n Γ φ ↔
    ∃ Γ₀ : Finset (ComegaFormula P), (↑Γ₀ : Set (ComegaFormula P)) ⊆ Γ ∧
      ComegaNProvable n (↑Γ₀) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Γ₀, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  rcases ComegaProvable.iff_exists_finset_subset.mp h with ⟨Δ₀, hsub, h₀⟩
  refine ⟨Δ₀.filter (· ∈ Γ), fun θ hθ ↦ (Finset.mem_filter.mp hθ).2,
    h₀.toComegaN n |>.of_forall_provable fun θ hθ ↦ ?_⟩
  rcases hsub hθ with hΓ | ⟨m, hm, g, rfl⟩
  · exact hyp (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hθ, hΓ⟩))
  · exact axGodel hm g

/-- Reflexivity of implication in $C_{\omega, n}$. -/
theorem imp_refl (φ : ComegaFormula P) : ComegaNProvable n Γ (φ.imp φ) :=
  ComegaProvable.imp_refl φ

/-- Transitivity of provable implication in $C_{\omega, n}$. -/
theorem imp_trans (h₁ : ComegaNProvable n Γ (φ.imp ψ)) (h₂ : ComegaNProvable n Γ (ψ.imp χ)) :
    ComegaNProvable n Γ (φ.imp χ) :=
  ComegaProvable.imp_trans h₁ h₂

/-- Conjunction introduction in $C_{\omega, n}$. -/
theorem and_intro (h₁ : ComegaNProvable n Γ φ) (h₂ : ComegaNProvable n Γ ψ) :
    ComegaNProvable n Γ (φ.and ψ) :=
  ComegaProvable.and_intro h₁ h₂

/-- Conjunction left elimination in $C_{\omega, n}$. -/
theorem and_elim_left (h : ComegaNProvable n Γ (φ.and ψ)) : ComegaNProvable n Γ φ :=
  ComegaProvable.and_elim_left h

/-- Conjunction right elimination in $C_{\omega, n}$. -/
theorem and_elim_right (h : ComegaNProvable n Γ (φ.and ψ)) : ComegaNProvable n Γ ψ :=
  ComegaProvable.and_elim_right h

/-- Greatest-lower-bound characterization of conjunction in $C_{\omega, n}$. -/
theorem imp_and_iff :
    ComegaNProvable n Γ (χ.imp (φ.and ψ)) ↔
      ComegaNProvable n Γ (χ.imp φ) ∧ ComegaNProvable n Γ (χ.imp ψ) :=
  ComegaProvable.imp_and_iff

/-- Least-upper-bound characterization of disjunction in $C_{\omega, n}$. -/
theorem or_imp_iff :
    ComegaNProvable n Γ ((φ.or ψ).imp χ) ↔
      ComegaNProvable n Γ (φ.imp χ) ∧ ComegaNProvable n Γ (ψ.imp χ) :=
  ComegaProvable.or_imp_iff

/-- Residuation adjunction in $C_{\omega, n}$. -/
theorem and_imp_iff :
    ComegaNProvable n Γ ((χ.and φ).imp ψ) ↔ ComegaNProvable n Γ (χ.imp (φ.imp ψ)) :=
  ComegaProvable.and_imp_iff

/-- **Soundness of $C_{\omega, n}$** into Fidel structures over `n`-chain bounded generalized
Heyting algebras. -/
theorem eval_eq_top {A : Type w} [GeneralizedHeytingAlgebra A]
    (hcb : GeneralizedHeytingAlgebra.IsChainBounded A n) {S : FidelStructure A}
    {v : FidelValuation P S} (h : ComegaNProvable n Γ φ) (hv : v.ModelsTheory Γ) : v φ = ⊤ :=
  ComegaProvable.eval_eq_top h <| by
    rintro _ (hΓ | ⟨m, hm, g, rfl⟩)
    · exact hv _ hΓ
    · rw [FidelValuation.map_godelSchema]
      exact hcb hm fun i ↦ v (g i)

/-- Soundness corollary in semantic entailment notation: `Γ ⊢_{ω, n} φ → Γ ⊨_{ω, n} φ`. -/
theorem to_semNEntails (h : ComegaNProvable n Γ φ) :
    ComegaFormula.SemNEntails.{u, w} n Γ φ :=
  fun _ _ hcb _ _ hv ↦ h.eval_eq_top hcb hv

end Calculus

end ComegaNProvable

namespace ComegaInftyProvable

section Calculus

variable {P : Type u} {Q : Type v} {Γ Δ : Set (ComegaFormula P)} {φ ψ χ : ComegaFormula P}

/-- Hypothesis rule for `ComegaInftyProvable`. -/
theorem hyp (h : φ ∈ Γ) : ComegaInftyProvable Γ φ :=
  ComegaProvable.hyp (Set.mem_union_left _ h)

/-- Modus Ponens for `ComegaInftyProvable`. -/
theorem mp (h₁ : ComegaInftyProvable Γ (φ.imp ψ)) (h₂ : ComegaInftyProvable Γ φ) :
    ComegaInftyProvable Γ ψ :=
  ComegaProvable.mp h₁ h₂

/-- Dummett prelinearity axiom `(L)` in `ComegaInftyProvable`. -/
theorem axPrelinear (α β : ComegaFormula P) :
    ComegaInftyProvable Γ ((β.imp α).or (α.imp β)) :=
  ComegaProvable.hyp (Set.mem_union_right _ ⟨α, β, rfl⟩)

/-- Cut (transitivity of provability) for `ComegaInftyProvable`. -/
theorem of_forall_provable (hΔ : ComegaInftyProvable Δ φ)
    (hΓ : ∀ θ ∈ Δ, ComegaInftyProvable Γ θ) : ComegaInftyProvable Γ φ :=
  ComegaProvable.of_forall_provable hΔ fun θ hθ ↦ by
    rcases hθ with hmem | hmem
    · exact hΓ θ hmem
    · exact ComegaProvable.hyp (Set.mem_union_right _ hmem)

/-- Monotonicity of `ComegaInftyProvable` under theory inclusion `Γ ⊆ Δ`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : ComegaInftyProvable Γ φ) : ComegaInftyProvable Δ φ :=
  ComegaProvable.mono (Set.union_subset_union_left _ hsub) h

/-- Uniform substitution invariance of `ComegaInftyProvable` along `σ : P → ComegaFormula Q`. -/
theorem bind (σ : P → ComegaFormula Q) (h : ComegaInftyProvable Γ φ) :
    ComegaInftyProvable (ComegaFormula.bind σ '' Γ) (φ.bind σ) :=
  (ComegaProvable.bind σ h).mono <| by
    rintro _ ⟨θ, hθ | ⟨α, β, rfl⟩, rfl⟩
    · exact Set.mem_union_left _ (Set.mem_image_of_mem _ hθ)
    · exact Set.mem_union_right _ ⟨α.bind σ, β.bind σ, rfl⟩

/-- Variable-renaming invariance of `ComegaInftyProvable` along `f : P → Q`. -/
theorem map (f : P → Q) (h : ComegaInftyProvable Γ φ) :
    ComegaInftyProvable (ComegaFormula.map f '' Γ) (φ.map f) := by
  have himg : ComegaFormula.map f '' Γ = ComegaFormula.bind (ComegaFormula.var ∘ f) '' Γ := by
    ext θ
    simp [ComegaFormula.map_eq_bind]
  rw [himg, ComegaFormula.map_eq_bind]
  exact h.bind (ComegaFormula.var ∘ f)

/-- **Deduction Theorem** for $C_{\omega, \infty}$:
`insert φ Γ ⊢_{ω, ∞} ψ ↔ Γ ⊢_{ω, ∞} φ → ψ`. -/
theorem insert_iff : ComegaInftyProvable (insert φ Γ) ψ ↔ ComegaInftyProvable Γ (φ.imp ψ) := by
  rw [comegaInftyProvable_iff, comegaInftyProvable_iff, Set.insert_union,
    ComegaProvable.insert_iff]

/-- **Syntactic Compactness** of $C_{\omega, \infty}$. -/
theorem iff_exists_finset_subset : ComegaInftyProvable Γ φ ↔
    ∃ Γ₀ : Finset (ComegaFormula P), (↑Γ₀ : Set (ComegaFormula P)) ⊆ Γ ∧
      ComegaInftyProvable (↑Γ₀) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Γ₀, hsub, h₀⟩ ↦ h₀.mono hsub⟩
  rcases ComegaProvable.iff_exists_finset_subset.mp h with ⟨Δ₀, hsub, h₀⟩
  refine ⟨Δ₀.filter (· ∈ Γ), fun θ hθ ↦ (Finset.mem_filter.mp hθ).2,
    h₀.toComegaInfty.of_forall_provable fun θ hθ ↦ ?_⟩
  rcases hsub hθ with hΓ | ⟨α, β, rfl⟩
  · exact hyp (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hθ, hΓ⟩))
  · exact axPrelinear α β

/-- Reflexivity of implication in $C_{\omega, \infty}$. -/
theorem imp_refl (φ : ComegaFormula P) : ComegaInftyProvable Γ (φ.imp φ) :=
  ComegaProvable.imp_refl φ

/-- Transitivity of provable implication in $C_{\omega, \infty}$. -/
theorem imp_trans (h₁ : ComegaInftyProvable Γ (φ.imp ψ)) (h₂ : ComegaInftyProvable Γ (ψ.imp χ)) :
    ComegaInftyProvable Γ (φ.imp χ) :=
  ComegaProvable.imp_trans h₁ h₂

/-- Conjunction introduction in $C_{\omega, \infty}$. -/
theorem and_intro (h₁ : ComegaInftyProvable Γ φ) (h₂ : ComegaInftyProvable Γ ψ) :
    ComegaInftyProvable Γ (φ.and ψ) :=
  ComegaProvable.and_intro h₁ h₂

/-- Conjunction left elimination in $C_{\omega, \infty}$. -/
theorem and_elim_left (h : ComegaInftyProvable Γ (φ.and ψ)) : ComegaInftyProvable Γ φ :=
  ComegaProvable.and_elim_left h

/-- Conjunction right elimination in $C_{\omega, \infty}$. -/
theorem and_elim_right (h : ComegaInftyProvable Γ (φ.and ψ)) : ComegaInftyProvable Γ ψ :=
  ComegaProvable.and_elim_right h

/-- Greatest-lower-bound characterization of conjunction in $C_{\omega, \infty}$. -/
theorem imp_and_iff :
    ComegaInftyProvable Γ (χ.imp (φ.and ψ)) ↔
      ComegaInftyProvable Γ (χ.imp φ) ∧ ComegaInftyProvable Γ (χ.imp ψ) :=
  ComegaProvable.imp_and_iff

/-- Least-upper-bound characterization of disjunction in $C_{\omega, \infty}$. -/
theorem or_imp_iff :
    ComegaInftyProvable Γ ((φ.or ψ).imp χ) ↔
      ComegaInftyProvable Γ (φ.imp χ) ∧ ComegaInftyProvable Γ (ψ.imp χ) :=
  ComegaProvable.or_imp_iff

/-- Residuation adjunction in $C_{\omega, \infty}$. -/
theorem and_imp_iff :
    ComegaInftyProvable Γ ((χ.and φ).imp ψ) ↔ ComegaInftyProvable Γ (χ.imp (φ.imp ψ)) :=
  ComegaProvable.and_imp_iff

/-- **Soundness of $C_{\omega, \infty}$** into Fidel structures over prelinear generalized
Heyting algebras. -/
theorem eval_eq_top {A : Type w} [GeneralizedHeytingAlgebra A]
    (hpre : GeneralizedHeytingAlgebra.IsPrelinear A) {S : FidelStructure A}
    {v : FidelValuation P S} (h : ComegaInftyProvable Γ φ) (hv : v.ModelsTheory Γ) :
    v φ = ⊤ :=
  ComegaProvable.eval_eq_top h <| by
    rintro _ (hΓ | ⟨α, β, rfl⟩)
    · exact hv _ hΓ
    · rw [FidelValuation.map_or, FidelValuation.map_imp, FidelValuation.map_imp]
      exact hpre (v α) (v β)

/-- Soundness corollary in semantic entailment notation: `Γ ⊢_{ω, ∞} φ → Γ ⊨_{ω, ∞} φ`. -/
theorem to_semInftyEntails (h : ComegaInftyProvable Γ φ) :
    ComegaFormula.SemInftyEntails.{u, w} Γ φ :=
  fun _ _ hpre _ _ hv ↦ h.eval_eq_top hpre hv

end Calculus

end ComegaInftyProvable

/-! ### Paraconsistency Counterexamples via $\mathcal{M}_3$ -/

namespace ComegaFormula

section Paraconsistency

private structure LiftedFin3 : Type v where
  val : Fin 3

private lemma m3_pair_neg_countermodel {P : Type u} {p q : P} (hpq : p ≠ q) :
    ∃ v : FidelValuation P FidelStructure.m3,
      v.ModelsTheory {ComegaFormula.var p, (ComegaFormula.var p).neg} ∧
        v (ComegaFormula.var q) ≠ ⊤ := by
  classical
  let v₀ : P → Fin 3 := fun r ↦ if r = p then 2 else 0
  have htop : ∀ x : Fin 3, (⊤ : Fin 3) ∈ FidelStructure.m3.negSet x :=
    FidelStructure.top_mem_saturated_negSet
  have huniv : FidelStructure.m3.negSet (⊤ : Fin 3) = Set.univ :=
    FidelStructure.saturated_negSet_top
  let v := FidelValuation.standard FidelStructure.m3 htop huniv v₀
  refine ⟨v, fun ψ hψ ↦ ?_, ?_⟩
  · rcases hψ with rfl | rfl
    · exact (FidelValuation.standard_var FidelStructure.m3 htop huniv v₀ p).trans
        (by simp [v₀]; rfl)
    · exact FidelValuation.standard_neg_of_ne_neg _ _ _ v₀ fun _ h ↦ by cases h
  · have hq : v (ComegaFormula.var q) = 0 :=
      (FidelValuation.standard_var FidelStructure.m3 htop huniv v₀ q).trans
        (by simp [v₀, hpq.symm])
    rw [hq]
    decide

private lemma m3_ulift_pair_neg_countermodel {P : Type u} {p q : P} (hpq : p ≠ q) :
    ∃ (A : Type v) (inst : GeneralizedHeytingAlgebra A) (_ : A ≃o Fin 3)
      (S : @FidelStructure A inst) (valU : @FidelValuation P A inst S),
      @FidelValuation.ModelsTheory P A inst S valU
        {ComegaFormula.var p, (ComegaFormula.var p).neg} ∧
        valU (ComegaFormula.var q) ≠ ⊤ := by
  obtain ⟨val, hmod, hne⟩ := m3_pair_neg_countermodel hpq
  let e : LiftedFin3.{v} ≃ Fin 3 := ⟨LiftedFin3.val, LiftedFin3.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let instU := e.generalizedHeytingAlgebra
  let eo : @OrderIso LiftedFin3.{v} (Fin 3) instU.toLE _ :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  let S := @FidelStructure.comapOrderIso (Fin 3) LiftedFin3.{v} _ instU eo FidelStructure.m3
  let valU := @FidelValuation.postcompOrderIso P (Fin 3) LiftedFin3.{v} _ instU
    FidelStructure.m3 eo val
  refine ⟨LiftedFin3.{v}, instU, eo, S, valU, fun ψ hψ ↦ ?_, fun hq ↦ ?_⟩
  · exact (@FidelValuation.postcompOrderIso_eq_top_iff P (Fin 3) LiftedFin3.{v} _ instU
      FidelStructure.m3 eo val ψ).mpr (hmod ψ hψ)
  · exact hne ((@FidelValuation.postcompOrderIso_eq_top_iff P (Fin 3) LiftedFin3.{v} _ instU
      FidelStructure.m3 eo val (ComegaFormula.var q)).mp hq)

private lemma m3_and_neg_imp_countermodel {P : Type u} {p q : P} (hpq : p ≠ q) :
    ∃ v : FidelValuation P FidelStructure.m3,
      v (((ComegaFormula.var p).neg.and (ComegaFormula.var p)).imp (ComegaFormula.var q)) ≠ ⊤ := by
  classical
  let v₀ : P → Fin 3 := fun r ↦ if r = p then 1 else 0
  have htop : ∀ x : Fin 3, (⊤ : Fin 3) ∈ FidelStructure.m3.negSet x :=
    FidelStructure.top_mem_saturated_negSet
  have huniv : FidelStructure.m3.negSet (⊤ : Fin 3) = Set.univ :=
    FidelStructure.saturated_negSet_top
  let v := FidelValuation.standard FidelStructure.m3 htop huniv v₀
  refine ⟨v, ?_⟩
  have hp : v (ComegaFormula.var p) = 1 :=
    (FidelValuation.standard_var FidelStructure.m3 htop huniv v₀ p).trans (by simp [v₀])
  have hnp : v (ComegaFormula.var p).neg = 2 :=
    FidelValuation.standard_neg_of_ne_neg _ _ _ v₀ fun _ h ↦ by cases h
  have hq : v (ComegaFormula.var q) = 0 :=
    (FidelValuation.standard_var FidelStructure.m3 htop huniv v₀ q).trans (by simp [v₀, hpq.symm])
  rw [FidelValuation.map_imp, FidelValuation.map_and, hp, hnp, hq]
  decide

/-- Paraconsistency semantic separation for $C_\omega$: for distinct `p ≠ q` in `P`,
`{var p, (var p).neg} ⊭_ω var q` (witnessed on `ULift (Fin 3)` with `m3`). -/
theorem not_semEntails_pair_neg {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ SemEntails.{u, v} {ComegaFormula.var p, (ComegaFormula.var p).neg}
      (ComegaFormula.var q) := by
  intro h
  obtain ⟨A, inst, _, S, valU, hmodU, hneU⟩ := m3_ulift_pair_neg_countermodel.{u, v} hpq
  exact hneU (@h A inst S valU hmodU)

/-- Paraconsistency semantic separation for $C_{\omega, n}$ ($n \ge 3$):
`{var p, (var p).neg} ⊭_{ω, n} var q` on `m3`. -/
theorem not_semNEntails_pair_neg {P : Type u} {n : ℕ} (hn : 3 ≤ n) {p q : P} (hpq : p ≠ q) :
    ¬ SemNEntails.{u, v} n {ComegaFormula.var p, (ComegaFormula.var p).neg}
      (ComegaFormula.var q) := by
  intro h
  obtain ⟨A, inst, eo, S, valU, hmodU, hneU⟩ := m3_ulift_pair_neg_countermodel.{u, v} hpq
  have hcb : @GeneralizedHeytingAlgebra.IsChainBounded A inst n :=
    @GeneralizedHeytingAlgebra.isChainBounded_of_orderIso (Fin 3) A _ inst eo n
      (GeneralizedHeytingAlgebra.isChainBounded_fin_of_lt (k := 2) (by omega))
  exact hneU (@h A inst hcb S valU hmodU)

/-- Paraconsistency semantic separation for $C_{\omega, \infty}$:
`{var p, (var p).neg} ⊭_{ω, ∞} var q` on `m3`. -/
theorem not_semInftyEntails_pair_neg {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ SemInftyEntails.{u, v} {ComegaFormula.var p, (ComegaFormula.var p).neg}
      (ComegaFormula.var q) := by
  intro h
  obtain ⟨A, inst, eo, S, valU, hmodU, hneU⟩ := m3_ulift_pair_neg_countermodel.{u, v} hpq
  have hpre : @GeneralizedHeytingAlgebra.IsPrelinear A inst :=
    @GeneralizedHeytingAlgebra.isPrelinear_of_orderIso (Fin 3) A _ inst eo
      (GeneralizedHeytingAlgebra.isPrelinear_of_linearOrder (Fin 3))
  exact hneU (@h A inst hpre S valU hmodU)

/-- Refutation of `(¬p ∧ p) → q` on `m3` for $C_{\omega, 3}$ and $C_{\omega, \infty}$. -/
theorem m3_eval_and_neg_imp_ne_top {P : Type u} {p q : P} (hpq : p ≠ q) :
    ∃ v : FidelValuation P FidelStructure.m3,
      v (((ComegaFormula.var p).neg.and (ComegaFormula.var p)).imp (ComegaFormula.var q)) ≠ ⊤ :=
  m3_and_neg_imp_countermodel hpq

end Paraconsistency

end ComegaFormula

/-- Non-explosion of $C_\omega$: for distinct `p ≠ q`, `{var p, (var p).neg} ⊬_ω var q`. -/
theorem ComegaProvable.not_comegaProvable_pair_neg {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ ComegaProvable {ComegaFormula.var p, (ComegaFormula.var p).neg} (ComegaFormula.var q) :=
  fun h ↦ ComegaFormula.not_semEntails_pair_neg.{u, 0} hpq (h.to_semEntails.{u, 0})

/-- Non-explosion of $C_\omega$ in implicational form: `∅ ⊬_ω (¬p ∧ p) → q` for `p ≠ q`
(refuted on `m3` at `v p = 1`, `v (¬p) = 2`, `v q = 0`). -/
theorem ComegaProvable.not_comegaProvable_and_neg_imp {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ ComegaProvable (∅ : Set (ComegaFormula P))
      (((ComegaFormula.var p).neg.and (ComegaFormula.var p)).imp (ComegaFormula.var q)) := by
  intro h
  obtain ⟨v, hv⟩ := ComegaFormula.m3_eval_and_neg_imp_ne_top hpq
  exact hv (h.eval_eq_top (FidelValuation.modelsTheory_empty v))

/-- Non-explosion of $C_{\omega, n}$ for `3 ≤ n`: `{var p, (var p).neg} ⊬_{ω, n} var q`. -/
theorem ComegaNProvable.not_comegaNProvable_pair_neg {P : Type u} {n : ℕ} (hn : 3 ≤ n)
    {p q : P} (hpq : p ≠ q) :
    ¬ ComegaNProvable n {ComegaFormula.var p, (ComegaFormula.var p).neg} (ComegaFormula.var q) :=
  fun h ↦ ComegaFormula.not_semNEntails_pair_neg.{u, 0} hn hpq (h.to_semNEntails.{u, 0})

/-- Non-explosion of $C_{\omega, n}$ (`3 ≤ n`) in implicational form:
`∅ ⊬_{ω, n} (¬p ∧ p) → q` for `p ≠ q`. -/
theorem ComegaNProvable.not_comegaNProvable_and_neg_imp {P : Type u} {n : ℕ} (hn : 3 ≤ n)
    {p q : P} (hpq : p ≠ q) :
    ¬ ComegaNProvable n (∅ : Set (ComegaFormula P))
      (((ComegaFormula.var p).neg.and (ComegaFormula.var p)).imp (ComegaFormula.var q)) := by
  intro h
  obtain ⟨v, hv⟩ := ComegaFormula.m3_eval_and_neg_imp_ne_top hpq
  have hcb : GeneralizedHeytingAlgebra.IsChainBounded (Fin 3) n :=
    GeneralizedHeytingAlgebra.isChainBounded_fin_of_lt (k := 2) (by omega)
  exact hv (h.eval_eq_top hcb (FidelValuation.modelsTheory_empty v))

/-- Non-explosion of $C_{\omega, \infty}$: for distinct `p ≠ q`,
`{var p, (var p).neg} ⊬_{ω, ∞} var q`. -/
theorem ComegaInftyProvable.not_comegaInftyProvable_pair_neg {P : Type u} {p q : P}
    (hpq : p ≠ q) :
    ¬ ComegaInftyProvable {ComegaFormula.var p, (ComegaFormula.var p).neg}
      (ComegaFormula.var q) :=
  fun h ↦ ComegaFormula.not_semInftyEntails_pair_neg.{u, 0} hpq (h.to_semInftyEntails.{u, 0})

/-- Non-explosion of $C_{\omega, \infty}$ in implicational form:
`∅ ⊬_{ω, ∞} (¬p ∧ p) → q` for `p ≠ q`. -/
theorem ComegaInftyProvable.not_comegaInftyProvable_and_neg_imp {P : Type u} {p q : P}
    (hpq : p ≠ q) :
    ¬ ComegaInftyProvable (∅ : Set (ComegaFormula P))
      (((ComegaFormula.var p).neg.and (ComegaFormula.var p)).imp (ComegaFormula.var q)) := by
  intro h
  obtain ⟨v, hv⟩ := ComegaFormula.m3_eval_and_neg_imp_ne_top hpq
  have hpre : GeneralizedHeytingAlgebra.IsPrelinear (Fin 3) :=
    GeneralizedHeytingAlgebra.isPrelinear_of_linearOrder (Fin 3)
  exact hv (h.eval_eq_top hpre (FidelValuation.modelsTheory_empty v))

end Paraconsistent

end
