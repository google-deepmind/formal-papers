module

public import PaperLib.Algebra.MVAlgebra.Defs.Wajsberg
public import PaperLib.Algebra.MVAlgebra.Free
public import PaperLib.Algebra.MVAlgebra.Hom

import PaperLib.Algebra.MVAlgebra.PolyhedralBound

/-!
# Infinite-Valued Łukasiewicz Propositional Logic and Computable Decision Procedure

Formalizes infinite-valued propositional Łukasiewicz logic over `MVTerm V`:

1. Derived syntactic connectives (`MVTerm.imp`, `MVTerm.equiv`, `MVTerm.pow`, `MVTerm.conjList`)
   reusing `MVTerm.{one,mul,sub,sup,inf,nsmul}` from `PaperLib.Algebra.MVAlgebra.Free`, with
   `@[simp, grind =]` evaluation, renaming, and substitution lemmas.
2. Hilbert-style Łukasiewicz calculus (`LukasiewiczLogic.IsAxiom`, `Derivable`, `IsTheorem`)
   comprising Wajsberg's schemas `(L1)`–`(L4)`, falsum `(L0)` `0 → φ`, and truncated-sum schemas
   `(φ ⊕ ψ) ↔ (¬φ → ψ)` linking primitive `MVTerm.zero` and `MVTerm.add` to `(→, ¬)`.
3. Substitution of Equivalents `(SE)` (`IsTheorem.bind_equiv_of_forall_equiv`, `Fin` version) and
   the Local Deduction Theorem `(LDT)` (`derivable_singleton_iff_exists_pow_imp`,
   `derivable_insert_iff_exists_pow_imp`, `derivable_finset_iff`).
4. Lindenbaum–Tarski `WajsbergAlgebra` and `MVAlgebra` (`LindenbaumAlgebra`), isomorphism
   `LindenbaumAlgebra.equivFreeMVAlgebra` with `MVAlgebra.FreeMVAlgebra V`, soundness, and standard
   completeness over `unitInterval` and arbitrary `MVAlgebra`s.
5. Computable `Bool` decision procedure (`decideLukDerivable`, `decideLukTheorem`) via
   `.add`-branching and Fourier–Motzkin elimination over `ℚ`, proved sound and complete, with
   concrete `decide` witnesses.

## Main declarations

- `MVTerm.imp`, `MVTerm.equiv`, `MVTerm.pow`, `MVTerm.conjList`, `MVTerm.eval_imp`,
  `MVTerm.eval_equiv`, `MVTerm.eval_pow`, `MVTerm.eval_conjList`.
- `LukasiewiczLogic.IsAxiom`, `LukasiewiczLogic.Derivable`, `LukasiewiczLogic.IsTheorem`,
  `LukasiewiczLogic.Derivable.mono`, `LukasiewiczLogic.Derivable.cut`,
  `LukasiewiczLogic.Derivable.bind`, `LukasiewiczLogic.Derivable.map`,
  `LukasiewiczLogic.derivable_iff_exists_finset`, `LukasiewiczLogic.not_isAxiom_zero`,
  `LukasiewiczLogic.not_isAxiom_var`, `LukasiewiczLogic.not_isTheorem_zero`.
- `LukasiewiczLogic.IsTheorem.bind_equiv_of_forall_equiv`,
  `LukasiewiczLogic.IsTheorem.bind_equiv_of_forall_equiv_fin`,
  `LukasiewiczLogic.derivable_singleton_iff_exists_pow_imp`,
  `LukasiewiczLogic.derivable_singleton_iff_exists_pow_imp'`,
  `LukasiewiczLogic.derivable_insert_iff_exists_pow_imp`, `LukasiewiczLogic.derivable_finset_iff`.
- `LukasiewiczLogic.ProvablyEquiv`, `LukasiewiczLogic.LindenbaumAlgebra`,
  `LukasiewiczLogic.LindenbaumAlgebra.instWajsbergAlgebra`,
  `LukasiewiczLogic.LindenbaumAlgebra.instMVAlgebra`, `LukasiewiczLogic.LindenbaumAlgebra.mk`,
  `LukasiewiczLogic.LindenbaumAlgebra.mk_eq_one_iff`,
  `LukasiewiczLogic.LindenbaumAlgebra.equivFreeMVAlgebra`.
- `LukasiewiczLogic.Derivable.eval_eq_one_of_forall_eq_one`,
  `LukasiewiczLogic.isTheorem_iff_forall_eval_eq_one`,
  `LukasiewiczLogic.derivable_finset_iff_forall_eval_eq_one`,
  `LukasiewiczLogic.derivable_finset_iff_forall_mvAlgebra`.
- `LukasiewiczLogic.decideLukDerivable`, `LukasiewiczLogic.decideLukTheorem`,
  `LukasiewiczLogic.decideLukDerivable_eq_true_iff`,
  `LukasiewiczLogic.decideLukTheorem_eq_true_iff`.

## References

* Wajsberg, M. (1935), Beiträge zum Metaaussagenkalkül I, Monatshefte für Mathematik und Physik
  42, 221–242 — Wajsberg's Hilbert axiomatization (L1)–(L4) of infinite-valued Łukasiewicz
  propositional logic.
* Rose, A. & Rosser, J. B. (1958), Fragments of many-valued statement calculi, Trans. Amer.
  Math. Soc. 87, 1–53 — completeness of Wajsberg's axioms for infinite-valued Łukasiewicz logic.
* Chang, C. C. (1958/1959), Algebraic analysis of many valued logics / A new proof of the
  completeness of the Łukasiewicz axioms, Trans. Amer. Math. Soc. 88 / 93 — MV-algebras and
  standard [0,1] completeness.
* Cignoli, R. L. O., D'Ottaviano, I. M. L., & Mundici, D. (2000), Algebraic Foundations of
  Many-Valued Reasoning, Kluwer — standard reference for Lindenbaum–Tarski MV-algebras, Local
  Deduction Theorem, and decidability.
* Tommaso Flaminio, Sara Ugolini, *Encoding de Finetti's coherence within Lukasiewicz logic and
  MV-algebras*, arXiv:2303.06963 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Derived Syntactic Connectives on `MVTerm` -/

namespace MVTerm
section Connectives
variable {V W A : Type*} [MVAlgebra A]

/-- Syntactic Łukasiewicz implication `φ → ψ := ¬φ ⊕ ψ`. -/
def imp (φ ψ : MVTerm V) : MVTerm V := .add (.neg φ) ψ
/-- Definitional unfolding of `MVTerm.imp`. -/
theorem imp_def (φ ψ : MVTerm V) : imp φ ψ = .add (.neg φ) ψ := rfl
/-- Syntactic Łukasiewicz biconditional `φ ↔ ψ := (φ → ψ) ⊙ (ψ → φ)`. -/
def equiv (φ ψ : MVTerm V) : MVTerm V := mul (imp φ ψ) (imp ψ φ)
/-- Definitional unfolding of `MVTerm.equiv`. -/
theorem equiv_def (φ ψ : MVTerm V) : equiv φ ψ = mul (imp φ ψ) (imp ψ φ) := rfl
/-- Iterated strong-conjunction power `φ^(n)` (`φ^(0) = 1`, `φ^(n + 1) = φ^(n) ⊙ φ`). -/
def pow (φ : MVTerm V) : ℕ → MVTerm V
  | 0 => .one | n + 1 => mul (pow φ n) φ
/-- Definitional characterization of `MVTerm.pow` via `Nat.rec`. -/
theorem pow_def (φ : MVTerm V) (n : ℕ) :
    pow φ n = Nat.rec .one (fun _ acc ↦ mul acc φ) n := by
  induction n with | zero => rfl | succ _ ih => exact congrArg (mul · φ) ih
@[simp, grind =] theorem pow_zero (φ : MVTerm V) : pow φ 0 = .one := rfl
@[simp, grind =] theorem pow_succ (φ : MVTerm V) (n : ℕ) :
    pow φ (n + 1) = mul (pow φ n) φ := rfl
/-- The first strong-conjunction power `φ^(1)` equals `1 ⊙ φ`. -/
theorem pow_one (φ : MVTerm V) : pow φ 1 = mul .one φ := rfl
/-- Finite lattice conjunction `⋀ l` of a list of `MVTerm V` formulas (`[] ↦ 1`). -/
def conjList : List (MVTerm V) → MVTerm V
  | [] => .one | φ :: l => inf φ (conjList l)
@[simp, grind =] theorem conjList_nil : (conjList [] : MVTerm V) = .one := rfl
@[simp, grind =] theorem conjList_cons (φ : MVTerm V) (l : List (MVTerm V)) :
    conjList (φ :: l) = inf φ (conjList l) := rfl
@[simp, grind =] theorem eval_imp (v : V → A) (φ ψ : MVTerm V) :
    (imp φ ψ).eval v = MVAlgebra.mvImp (φ.eval v) (ψ.eval v) := rfl
@[simp, grind =] theorem eval_equiv (v : V → A) (φ ψ : MVTerm V) :
    (equiv φ ψ).eval v = MVAlgebra.mvMul (MVAlgebra.mvImp (φ.eval v) (ψ.eval v))
      (MVAlgebra.mvImp (ψ.eval v) (φ.eval v)) := rfl
@[simp, grind =] theorem eval_pow (v : V → A) (φ : MVTerm V) (n : ℕ) :
    (pow φ n).eval v = MVAlgebra.mvPow (φ.eval v) n := by
  induction n with | zero => rfl | succ _ ih => rw [pow_succ, eval_mul, ih, MVAlgebra.mvPow_succ]
@[simp, grind =] theorem eval_conjList (v : V → A) (l : List (MVTerm V)) :
    (conjList l).eval v = MVAlgebra.mvOne ↔ ∀ φ ∈ l, φ.eval v = MVAlgebra.mvOne := by
  induction l with
  | nil => simp
  | cons φ l ih =>
    rw [conjList_cons, eval_inf, List.forall_mem_cons, ← ih]
    exact ⟨fun h ↦ ⟨MVAlgebra.mvLe_antisymm (MVAlgebra.mvLe_one _)
        (h ▸ MVAlgebra.mvInf_le_left _ _), MVAlgebra.mvLe_antisymm (MVAlgebra.mvLe_one _)
        (h ▸ MVAlgebra.mvInf_le_right _ _)⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2, MVAlgebra.mvInf_self]⟩
/-- Evaluating `equiv φ ψ` yields `1` iff `φ` and `ψ` evaluate identically. -/
theorem eval_equiv_eq_one_iff (v : V → A) (φ ψ : MVTerm V) :
    (equiv φ ψ).eval v = MVAlgebra.mvOne ↔ φ.eval v = ψ.eval v := by
  have h1 : ∀ x : A, MVAlgebra.mvNeg x = MVAlgebra.mvOne ↔ x = MVAlgebra.mvZero := fun x ↦
    ⟨fun h ↦ by have h' := congrArg MVAlgebra.mvNeg h; rwa [MVAlgebra.mvNeg_neg,
      MVAlgebra.mvNeg_one] at h', fun h ↦ by rw [h]; rfl⟩
  have h0 : ∀ x : A, MVAlgebra.mvNeg x = MVAlgebra.mvZero ↔ x = MVAlgebra.mvOne := fun x ↦
    ⟨fun h ↦ by have h' := congrArg MVAlgebra.mvNeg h; rwa [MVAlgebra.mvNeg_neg,
      ← MVAlgebra.mvOne_def] at h', fun h ↦ by rw [h, MVAlgebra.mvNeg_one]⟩
  rw [eval_equiv, MVAlgebra.mvMul_def, h1, MVAlgebra.mvAdd_eq_zero_iff, h0, h0,
    ← MVAlgebra.mvLe_iff_mvImp_eq_one, ← MVAlgebra.mvLe_iff_mvImp_eq_one]
  exact ⟨fun ⟨a, b⟩ ↦ MVAlgebra.mvLe_antisymm a b,
    fun h ↦ ⟨h ▸ MVAlgebra.mvLe_refl _, h ▸ MVAlgebra.mvLe_refl _⟩⟩
@[simp, grind =] theorem map_one (f : V → W) : (one : MVTerm V).map f = one := rfl
@[simp, grind =] theorem map_imp (f : V → W) (φ ψ : MVTerm V) :
    (imp φ ψ).map f = imp (φ.map f) (ψ.map f) := rfl
@[simp, grind =] theorem map_mul (f : V → W) (φ ψ : MVTerm V) :
    (mul φ ψ).map f = mul (φ.map f) (ψ.map f) := rfl
@[simp, grind =] theorem map_sub (f : V → W) (φ ψ : MVTerm V) :
    (sub φ ψ).map f = sub (φ.map f) (ψ.map f) := rfl
@[simp, grind =] theorem map_sup (f : V → W) (φ ψ : MVTerm V) :
    (sup φ ψ).map f = sup (φ.map f) (ψ.map f) := rfl
@[simp, grind =] theorem map_inf (f : V → W) (φ ψ : MVTerm V) :
    (inf φ ψ).map f = inf (φ.map f) (ψ.map f) := rfl
@[simp, grind =] theorem map_equiv (f : V → W) (φ ψ : MVTerm V) :
    (equiv φ ψ).map f = equiv (φ.map f) (ψ.map f) := rfl
@[simp, grind =] theorem map_nsmul (f : V → W) (n : ℕ) (φ : MVTerm V) :
    (nsmul n φ).map f = nsmul n (φ.map f) := by
  induction n with | zero => rfl | succ _ ih => rw [nsmul_succ, map_add, ih, nsmul_succ]
@[simp, grind =] theorem map_pow (f : V → W) (φ : MVTerm V) (n : ℕ) :
    (pow φ n).map f = pow (φ.map f) n := by
  induction n with | zero => rfl | succ _ ih => rw [pow_succ, map_mul, ih, pow_succ]
@[simp, grind =] theorem map_conjList (f : V → W) (l : List (MVTerm V)) :
    (conjList l).map f = conjList (l.map (MVTerm.map f)) := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]
@[simp, grind =] theorem bind_one (σ : V → MVTerm W) : (one : MVTerm V).bind σ = one := rfl
@[simp, grind =] theorem bind_imp (σ : V → MVTerm W) (φ ψ : MVTerm V) :
    (imp φ ψ).bind σ = imp (φ.bind σ) (ψ.bind σ) := rfl
@[simp, grind =] theorem bind_mul (σ : V → MVTerm W) (φ ψ : MVTerm V) :
    (mul φ ψ).bind σ = mul (φ.bind σ) (ψ.bind σ) := rfl
@[simp, grind =] theorem bind_sub (σ : V → MVTerm W) (φ ψ : MVTerm V) :
    (sub φ ψ).bind σ = sub (φ.bind σ) (ψ.bind σ) := rfl
@[simp, grind =] theorem bind_sup (σ : V → MVTerm W) (φ ψ : MVTerm V) :
    (sup φ ψ).bind σ = sup (φ.bind σ) (ψ.bind σ) := rfl
@[simp, grind =] theorem bind_inf (σ : V → MVTerm W) (φ ψ : MVTerm V) :
    (inf φ ψ).bind σ = inf (φ.bind σ) (ψ.bind σ) := rfl
@[simp, grind =] theorem bind_equiv (σ : V → MVTerm W) (φ ψ : MVTerm V) :
    (equiv φ ψ).bind σ = equiv (φ.bind σ) (ψ.bind σ) := rfl
@[simp, grind =] theorem bind_nsmul (σ : V → MVTerm W) (n : ℕ) (φ : MVTerm V) :
    (nsmul n φ).bind σ = nsmul n (φ.bind σ) := by
  induction n with | zero => rfl | succ _ ih => rw [nsmul_succ, bind_add, ih, nsmul_succ]
@[simp, grind =] theorem bind_pow (σ : V → MVTerm W) (φ : MVTerm V) (n : ℕ) :
    (pow φ n).bind σ = pow (φ.bind σ) n := by
  induction n with | zero => rfl | succ _ ih => rw [pow_succ, bind_mul, ih, pow_succ]
/-- Variable renaming `t.map f` equals `t.bind (fun x ↦ .var (f x))`. -/
theorem map_eq_bind (f : V → W) (t : MVTerm V) : t.map f = t.bind (fun x ↦ .var (f x)) := by
  induction t with
  | var _ | zero => rfl
  | neg _ ih => rw [map_neg, bind_neg, ih]
  | add _ _ ih₁ ih₂ => rw [map_add, bind_add, ih₁, ih₂]
end Connectives
end MVTerm

/-! ### Section 2: Hilbert Calculus `LukasiewiczLogic` and Structural Properties -/

namespace LukasiewiczLogic

/-- Hilbert-style axiom schemas of infinite-valued Łukasiewicz propositional logic over `MVTerm V`:
Wajsberg's `(L1)`–`(L4)` for `(→, ¬)`, falsum `(L0)` `0 → φ`, and `(φ ⊕ ψ) ↔ (¬φ → ψ)`. -/
inductive IsAxiom {V : Type*} : MVTerm V → Prop
  /-- `(L1)` Weakening: `φ → (ψ → φ)`. -/
  | l1 (φ ψ : MVTerm V) : IsAxiom (MVTerm.imp φ (MVTerm.imp ψ φ))
  /-- `(L2)` Syllogism: `(φ → ψ) → ((ψ → γ) → (φ → γ))`. -/
  | l2 (φ ψ γ : MVTerm V) :
      IsAxiom (MVTerm.imp (MVTerm.imp φ ψ) (MVTerm.imp (MVTerm.imp ψ γ) (MVTerm.imp φ γ)))
  /-- `(L3)` Wajsberg join symmetry: `((φ → ψ) → ψ) → ((ψ → φ) → φ)`. -/
  | l3 (φ ψ : MVTerm V) :
      IsAxiom (MVTerm.imp (MVTerm.imp (MVTerm.imp φ ψ) ψ) (MVTerm.imp (MVTerm.imp ψ φ) φ))
  /-- `(L4)` Contraposition: `(¬φ → ¬ψ) → (ψ → φ)`. -/
  | l4 (φ ψ : MVTerm V) : IsAxiom (MVTerm.imp (MVTerm.imp φ.neg ψ.neg) (MVTerm.imp ψ φ))
  /-- `(L0)` Falsum principle for primitive `0`: `0 → φ`. -/
  | l0 (φ : MVTerm V) : IsAxiom (MVTerm.imp .zero φ)
  /-- Disjunction-to-implication bridge: `(φ ⊕ ψ) → (¬φ → ψ)`. -/
  | add_imp (φ ψ : MVTerm V) : IsAxiom (MVTerm.imp (.add φ ψ) (MVTerm.imp φ.neg ψ))
  /-- Implication-to-disjunction bridge: `(¬φ → ψ) → (φ ⊕ ψ)`. -/
  | imp_add (φ ψ : MVTerm V) : IsAxiom (MVTerm.imp (MVTerm.imp φ.neg ψ) (.add φ ψ))

section AxiomApi
variable {V W : Type*}

/-- Axiom schemas are closed under simultaneous substitution `MVTerm.bind`. -/
theorem IsAxiom.bind (σ : V → MVTerm W) {φ : MVTerm V} (h : IsAxiom φ) :
    IsAxiom (φ.bind σ) := by
  cases h
  · exact .l1 _ _
  · exact .l2 _ _ _
  · exact .l3 _ _
  · exact .l4 _ _
  · exact .l0 _
  · exact .add_imp _ _
  · exact .imp_add _ _
/-- Axiom schemas are closed under variable renaming `MVTerm.map`. -/
theorem IsAxiom.map (f : V → W) {φ : MVTerm V} (h : IsAxiom φ) :
    IsAxiom (φ.map f) := by rw [MVTerm.map_eq_bind]; exact h.bind _
/-- Negative witness: `0` is not an axiom schema instance. -/
theorem not_isAxiom_zero : ¬ IsAxiom (.zero : MVTerm V) := fun h ↦ by cases h
/-- Negative witness: no bare variable is an axiom schema instance. -/
theorem not_isAxiom_var (x : V) : ¬ IsAxiom (.var x : MVTerm V) := fun h ↦ by cases h
end AxiomApi

/-- Syntactic derivability `Γ ⊢ φ` from premise set `Γ`, `IsAxiom`, and modus ponens `mp`. -/
inductive Derivable {V : Type*} (Γ : Set (MVTerm V)) : MVTerm V → Prop
  /-- Premise rule: any `φ ∈ Γ` is derivable from `Γ`. -/
  | premise {φ : MVTerm V} (h : φ ∈ Γ) : Derivable Γ φ
  /-- Axiom rule: any `IsAxiom` instance is derivable. -/
  | ax {φ : MVTerm V} (h : IsAxiom φ) : Derivable Γ φ
  /-- Modus ponens: `φ, φ → ψ ⊢ ψ`. -/
  | mp {φ ψ : MVTerm V} (hφ : Derivable Γ φ) (hφψ : Derivable Γ (MVTerm.imp φ ψ)) :
      Derivable Γ ψ
/-- A formula `φ` is a *theorem* (`⊢ φ`) if it is derivable from `∅`. -/
def IsTheorem {V : Type*} (φ : MVTerm V) : Prop := Derivable ∅ φ
/-- Definitional expansion of `LukasiewiczLogic.IsTheorem`. -/
theorem isTheorem_def {V : Type*} (φ : MVTerm V) : IsTheorem φ = Derivable ∅ φ := rfl
/-- Equivalence characterization of `LukasiewiczLogic.IsTheorem`. -/
theorem isTheorem_iff {V : Type*} (φ : MVTerm V) : IsTheorem φ ↔ Derivable ∅ φ := Iff.rfl

section DerivableApi
variable {V W : Type*} {Γ Δ : Set (MVTerm V)}
/-- Monotonicity (weakening) of `Derivable` with respect to premise sets. -/
theorem Derivable.mono (hsub : Γ ⊆ Δ) {φ : MVTerm V} (h : Derivable Γ φ) : Derivable Δ φ := by
  induction h with
  | premise hm => exact .premise (hsub hm) | ax ha => exact .ax ha | mp _ _ i1 i2 => exact .mp i1 i2
/-- Cut (transitivity) rule: `Γ ⊢ ψ` for all `ψ ∈ Δ` and `Δ ⊢ φ` imply `Γ ⊢ φ`. -/
theorem Derivable.cut (hΔ : ∀ ψ ∈ Δ, Derivable Γ ψ) {φ : MVTerm V} (hφ : Derivable Δ φ) :
    Derivable Γ φ := by
  induction hφ with
  | premise hm => exact hΔ _ hm | ax ha => exact .ax ha | mp _ _ i1 i2 => exact .mp i1 i2
/-- Structurality of `Derivable` under simultaneous substitution `MVTerm.bind`. -/
theorem Derivable.bind (σ : V → MVTerm W) {φ : MVTerm V} (h : Derivable Γ φ) :
    Derivable (MVTerm.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | premise hm => exact .premise ⟨_, hm, rfl⟩
  | ax ha => exact .ax (ha.bind σ) | mp _ _ i1 i2 => exact .mp i1 i2
/-- Functoriality of `Derivable` under variable renaming `MVTerm.map`. -/
theorem Derivable.map (f : V → W) {φ : MVTerm V} (h : Derivable Γ φ) :
    Derivable (MVTerm.map f '' Γ) (φ.map f) := by
  have heq : MVTerm.map f = MVTerm.bind (fun x ↦ .var (f x)) := funext (MVTerm.map_eq_bind f)
  rw [heq]; exact h.bind _
/-- Theorems are closed under simultaneous substitution `MVTerm.bind`. -/
theorem IsTheorem.bind (σ : V → MVTerm W) {φ : MVTerm V} (h : IsTheorem φ) :
    IsTheorem (φ.bind σ) := by
  rw [isTheorem_iff] at h ⊢; have h1 := h.bind σ; rwa [Set.image_empty] at h1
/-- Theorems are closed under variable renaming `MVTerm.map`. -/
theorem IsTheorem.map (f : V → W) {φ : MVTerm V} (h : IsTheorem φ) :
    IsTheorem (φ.map f) := by rw [MVTerm.map_eq_bind]; exact h.bind _
/-- Every theorem is derivable from any premise set `Γ`. -/
theorem IsTheorem.derivable {φ : MVTerm V} (h : IsTheorem φ) : Derivable Γ φ :=
  h.mono (Set.empty_subset Γ)

/-- Syntactic compactness: `Γ ⊢ φ` iff `Δ ⊢ φ` for some finite `Δ ⊆ Γ`. -/
theorem derivable_iff_exists_finset {φ : MVTerm V} :
    Derivable Γ φ ↔ ∃ Δ : Finset (MVTerm V), (↑Δ : Set (MVTerm V)) ⊆ Γ ∧ Derivable (↑Δ) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨Δ, hs, hd⟩ ↦ hd.mono hs⟩
  induction h with
  | premise hm =>
    exact ⟨{ _ }, by simpa using Set.singleton_subset_iff.mpr hm,
      .premise (Finset.mem_singleton_self _)⟩
  | ax ha => exact ⟨∅, by simp, .ax ha⟩
  | mp _ _ i1 i2 =>
    rcases i1 with ⟨Δ₁, hs₁, hd₁⟩; rcases i2 with ⟨Δ₂, hs₂, hd₂⟩
    exact ⟨Δ₁ ∪ Δ₂, by simpa using Set.union_subset hs₁ hs₂,
      .mp (hd₁.mono (by simp)) (hd₂.mono (by simp))⟩

private def boolEval {V : Type*} : MVTerm V → Bool
  | .var _ | .zero => false | .neg t => !(boolEval t) | .add a b => boolEval a || boolEval b

private lemma boolEval_imp {V : Type*} (a b : MVTerm V) :
    boolEval (MVTerm.imp a b) = (!boolEval a || boolEval b) := rfl

private lemma boolEval_isAxiom {V : Type*} {φ : MVTerm V} (h : IsAxiom φ) :
    boolEval φ = true := by
  have himp : ∀ a b : MVTerm V, boolEval (MVTerm.imp a b) = (!boolEval a || boolEval b) :=
    fun _ _ ↦ rfl
  have hn : ∀ t : MVTerm V, boolEval t.neg = !boolEval t := fun _ ↦ rfl
  have ha : ∀ a b : MVTerm V, boolEval (.add a b) = (boolEval a || boolEval b) := fun _ _ ↦ rfl
  cases h with
  | l1 a b | l3 a b | l4 a b | add_imp a b | imp_add a b =>
    simp only [himp, hn, ha]; cases boolEval a <;> cases boolEval b <;> rfl
  | l2 a b c =>
    simp only [himp]; cases boolEval a <;> cases boolEval b <;> cases boolEval c <;> rfl
  | l0 a => simp only [himp, boolEval]; cases boolEval a <;> rfl

/-- Negative witness: `0` is not a theorem of Łukasiewicz logic (`⊬ 0`). -/
theorem not_isTheorem_zero : ¬ IsTheorem (.zero : MVTerm V) := fun h ↦ by
  have hbool : ∀ {ψ : MVTerm V}, Derivable ∅ ψ → boolEval ψ = true := fun hψ ↦ by
    induction hψ with
    | premise hm => exact False.elim hm
    | ax ha => exact boolEval_isAxiom ha
    | mp _ _ i1 i2 => rw [boolEval_imp, i1] at i2; simpa using i2
  exact Bool.false_ne_true (hbool h)
end DerivableApi

/-! ### Section 3: Derived Rules, Substitution of Equivalents `(SE)`, and Local Deduction `(LDT)` -/

section SyntacticCalculus
variable {V W : Type*} {Γ : Set (MVTerm V)}

private lemma mul_eq (φ ψ : MVTerm V) : MVTerm.mul φ ψ = .neg (.add (.neg φ) (.neg ψ)) := rfl
private lemma sup_eq (φ ψ : MVTerm V) : MVTerm.sup φ ψ = .add (.neg (.add (.neg φ) ψ)) ψ := rfl
private lemma inf_eq (φ ψ : MVTerm V) :
    MVTerm.inf φ ψ = .neg (MVTerm.sup (.neg φ) (.neg ψ)) := rfl
/-- Hypothetical syllogism: `Γ ⊢ φ → ψ` and `Γ ⊢ ψ → γ` imply `Γ ⊢ φ → γ`. -/
theorem derivable_imp_trans {φ ψ γ : MVTerm V}
    (h1 : Derivable Γ (MVTerm.imp φ ψ)) (h2 : Derivable Γ (MVTerm.imp ψ γ)) :
    Derivable Γ (MVTerm.imp φ γ) := .mp h2 (.mp h1 (.ax (.l2 φ ψ γ)))
private lemma derivable_assertion (φ ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp φ (MVTerm.imp (MVTerm.imp φ ψ) ψ)) :=
  derivable_imp_trans (.ax (.l1 φ (MVTerm.imp ψ φ))) (.ax (.l3 ψ φ))
private lemma derivable_detach {φ : MVTerm V} (h : Derivable Γ φ) (ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.imp φ ψ) ψ) := .mp h (derivable_assertion φ ψ)
/-- Reflexivity of implication: `Γ ⊢ φ → φ`. -/
theorem derivable_imp_refl (φ : MVTerm V) : Derivable Γ (MVTerm.imp φ φ) :=
  let t := MVTerm.imp φ (MVTerm.imp φ φ)
  .mp (derivable_detach (.ax (.l1 φ φ)) φ) (.mp (.ax (.l1 φ t)) (.ax (.l2 φ (MVTerm.imp t φ) φ)))
private lemma derivable_imp_suffix {φ ψ : MVTerm V} (γ : MVTerm V)
    (h : Derivable Γ (MVTerm.imp φ ψ)) :
    Derivable Γ (MVTerm.imp (MVTerm.imp ψ γ) (MVTerm.imp φ γ)) := .mp h (.ax (.l2 φ ψ γ))
private lemma derivable_exchange_ax (φ ψ γ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.imp φ (MVTerm.imp ψ γ)) (MVTerm.imp ψ (MVTerm.imp φ γ))) :=
  derivable_imp_trans (.ax (.l2 φ (MVTerm.imp ψ γ) γ))
    (derivable_imp_suffix (MVTerm.imp φ γ) (derivable_assertion ψ γ))
private lemma derivable_exchange {φ ψ γ : MVTerm V}
    (h : Derivable Γ (MVTerm.imp φ (MVTerm.imp ψ γ))) :
    Derivable Γ (MVTerm.imp ψ (MVTerm.imp φ γ)) := .mp h (derivable_exchange_ax φ ψ γ)
private lemma derivable_imp_prefix (φ : MVTerm V) {ψ γ : MVTerm V}
    (h : Derivable Γ (MVTerm.imp ψ γ)) :
    Derivable Γ (MVTerm.imp (MVTerm.imp φ ψ) (MVTerm.imp φ γ)) :=
  .mp h (derivable_exchange (.ax (.l2 φ ψ γ)))
private def uWit {V : Type*} : MVTerm V := MVTerm.imp .zero .zero
private lemma derivable_neg_u_imp (φ : MVTerm V) :
    Derivable Γ (MVTerm.imp (uWit : MVTerm V).neg φ) :=
  derivable_imp_trans (.ax (.l1 _ φ.neg))
    (derivable_imp_trans (.ax (.l4 φ uWit)) (derivable_detach (derivable_imp_refl .zero) φ))
private lemma derivable_imp_neg_u_le (φ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.imp φ uWit.neg) φ.neg) :=
  derivable_imp_trans (derivable_imp_suffix uWit.neg
    (derivable_imp_trans (.ax (.l4 φ uWit)) (derivable_detach (derivable_imp_refl .zero) φ)))
    (derivable_imp_trans (.ax (.l3 φ.neg uWit.neg))
      (derivable_detach (derivable_neg_u_imp φ.neg) φ.neg))
private lemma derivable_neg_imp_neg_u (φ : MVTerm V) :
    Derivable Γ (MVTerm.imp φ.neg (MVTerm.imp φ uWit.neg)) :=
  derivable_imp_trans (.ax (.l1 φ.neg uWit.neg.neg)) (.ax (.l4 uWit.neg φ))
/-- Double-negation elimination: `Γ ⊢ ¬¬φ → φ`. -/
theorem derivable_neg_neg_elim (φ : MVTerm V) : Derivable Γ (MVTerm.imp φ.neg.neg φ) :=
  derivable_imp_trans (derivable_neg_imp_neg_u φ.neg)
    (derivable_imp_trans (.ax (.l4 φ uWit)) (derivable_detach (derivable_imp_refl .zero) φ))
/-- Double-negation introduction: `Γ ⊢ φ → ¬¬φ`. -/
theorem derivable_neg_neg_intro (φ : MVTerm V) : Derivable Γ (MVTerm.imp φ φ.neg.neg) :=
  derivable_imp_trans (derivable_assertion φ uWit.neg)
    (derivable_imp_trans (derivable_imp_suffix uWit.neg (derivable_neg_imp_neg_u φ))
      (derivable_imp_neg_u_le φ.neg))
private lemma derivable_contrapose_ax (φ ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.imp φ ψ) (MVTerm.imp ψ.neg φ.neg)) :=
  derivable_imp_trans (derivable_imp_prefix φ (derivable_neg_neg_intro ψ))
    (derivable_imp_trans (derivable_imp_suffix ψ.neg.neg (derivable_neg_neg_elim φ))
      (.ax (.l4 φ.neg ψ.neg)))
/-- Contraposition rule: `Γ ⊢ φ → ψ` implies `Γ ⊢ ¬ψ → ¬φ`. -/
theorem derivable_contrapose {φ ψ : MVTerm V} (h : Derivable Γ (MVTerm.imp φ ψ)) :
    Derivable Γ (MVTerm.imp ψ.neg φ.neg) := .mp h (derivable_contrapose_ax φ ψ)
/-- Top truth constant `1 = ¬0` is derivable from any premise set. -/
theorem derivable_one : Derivable Γ (MVTerm.one : MVTerm V) := by
  rw [MVTerm.one_def]
  exact .mp (.mp (derivable_imp_refl _) (derivable_imp_neg_u_le _))
    (derivable_contrapose (.ax (.l0 uWit.neg)))
/-- Top implication: `Γ ⊢ φ → 1` for every formula `φ`. -/
theorem derivable_imp_one (φ : MVTerm V) : Derivable Γ (MVTerm.imp φ .one) :=
  .mp derivable_one (.ax (.l1 .one φ))
/-- Neutrality of `1` as antecedent: `Γ ⊢ 1 → φ ↔ Γ ⊢ φ`. -/
theorem derivable_one_imp_iff (φ : MVTerm V) :
    Derivable Γ (MVTerm.imp .one φ) ↔ Derivable Γ φ :=
  ⟨fun h ↦ .mp derivable_one h, fun h ↦ .mp h (.ax (.l1 φ .one))⟩

/-- Implication monotonicity: `Γ ⊢ φ₂ → φ₁` and `Γ ⊢ ψ₁ → ψ₂` imply
`Γ ⊢ (φ₁ → ψ₁) → (φ₂ → ψ₂)`. -/
theorem derivable_imp_mono {φ₁ φ₂ ψ₁ ψ₂ : MVTerm V}
    (hφ : Derivable Γ (MVTerm.imp φ₂ φ₁)) (hψ : Derivable Γ (MVTerm.imp ψ₁ ψ₂)) :
    Derivable Γ (MVTerm.imp (MVTerm.imp φ₁ ψ₁) (MVTerm.imp φ₂ ψ₂)) :=
  derivable_imp_trans (derivable_imp_suffix ψ₁ hφ) (derivable_imp_prefix φ₂ hψ)

/-- Monotonicity of truncated sum: `Γ ⊢ φ₁ → φ₂` and `Γ ⊢ ψ₁ → ψ₂` imply
`Γ ⊢ (φ₁ ⊕ ψ₁) → (φ₂ ⊕ ψ₂)`. -/
theorem derivable_add_mono {φ₁ φ₂ ψ₁ ψ₂ : MVTerm V}
    (hφ : Derivable Γ (MVTerm.imp φ₁ φ₂)) (hψ : Derivable Γ (MVTerm.imp ψ₁ ψ₂)) :
    Derivable Γ (MVTerm.imp (.add φ₁ ψ₁) (.add φ₂ ψ₂)) :=
  derivable_imp_trans (.ax (.add_imp φ₁ ψ₁))
    (derivable_imp_trans (derivable_imp_mono (derivable_contrapose hφ) hψ) (.ax (.imp_add φ₂ ψ₂)))

private lemma derivable_mul_iff_neg_imp (φ ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.mul φ ψ) (MVTerm.imp φ ψ.neg).neg) ∧
      Derivable Γ (MVTerm.imp (MVTerm.imp φ ψ.neg).neg (MVTerm.mul φ ψ)) := by
  rw [mul_eq]
  have h1 : Derivable Γ (MVTerm.imp (.add φ.neg ψ.neg) (MVTerm.imp φ ψ.neg)) :=
    derivable_imp_trans (.ax (.add_imp _ _)) (derivable_imp_suffix _ (derivable_neg_neg_intro φ))
  have h2 : Derivable Γ (MVTerm.imp (MVTerm.imp φ ψ.neg) (.add φ.neg ψ.neg)) :=
    derivable_imp_trans (derivable_imp_suffix _ (derivable_neg_neg_elim φ)) (.ax (.imp_add _ _))
  exact ⟨derivable_contrapose h2, derivable_contrapose h1⟩

private lemma derivable_mul_curry {φ ψ γ : MVTerm V}
    (h : Derivable Γ (MVTerm.imp (MVTerm.mul φ ψ) γ)) :
    Derivable Γ (MVTerm.imp φ (MVTerm.imp ψ γ)) :=
  .mp (derivable_exchange (derivable_imp_trans (derivable_contrapose
    (derivable_imp_trans (derivable_mul_iff_neg_imp φ ψ).2 h)) (derivable_neg_neg_elim _)))
    (derivable_imp_prefix φ (.ax (.l4 γ ψ)))
private lemma derivable_mul_uncurry {φ ψ γ : MVTerm V}
    (h : Derivable Γ (MVTerm.imp φ (MVTerm.imp ψ γ))) :
    Derivable Γ (MVTerm.imp (MVTerm.mul φ ψ) γ) :=
  derivable_imp_trans (derivable_mul_iff_neg_imp φ ψ).1 (derivable_imp_trans
    (derivable_contrapose (derivable_exchange (.mp h (derivable_imp_prefix φ
      (derivable_contrapose_ax ψ γ))))) (derivable_neg_neg_elim γ))
private lemma derivable_mul_intro (φ ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp φ (MVTerm.imp ψ (MVTerm.mul φ ψ))) :=
  derivable_mul_curry (derivable_imp_refl _)
private lemma derivable_mul_elim_left (φ ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.mul φ ψ) φ) :=
  let h1 : Derivable Γ (MVTerm.imp φ.neg (MVTerm.imp φ ψ.neg)) :=
    derivable_imp_trans (.ax (.l1 φ.neg ψ.neg.neg)) (.ax (.l4 ψ.neg φ))
  derivable_imp_trans (derivable_mul_iff_neg_imp φ ψ).1
    (derivable_imp_trans (derivable_contrapose h1) (derivable_neg_neg_elim φ))
private lemma derivable_mul_elim_right (φ ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.mul φ ψ) ψ) :=
  derivable_imp_trans (derivable_mul_iff_neg_imp φ ψ).1
    (derivable_imp_trans (derivable_contrapose (.ax (.l1 ψ.neg φ))) (derivable_neg_neg_elim ψ))
/-- Monotonicity of strong conjunction: `Γ ⊢ φ₁ → φ₂` and `Γ ⊢ ψ₁ → ψ₂` imply
`Γ ⊢ (φ₁ ⊙ ψ₁) → (φ₂ ⊙ ψ₂)`. -/
theorem derivable_mul_mono {φ₁ φ₂ ψ₁ ψ₂ : MVTerm V}
    (hφ : Derivable Γ (MVTerm.imp φ₁ φ₂)) (hψ : Derivable Γ (MVTerm.imp ψ₁ ψ₂)) :
    Derivable Γ (MVTerm.imp (MVTerm.mul φ₁ ψ₁) (MVTerm.mul φ₂ ψ₂)) :=
  derivable_mul_uncurry (derivable_imp_trans hφ
    (derivable_exchange (derivable_imp_trans hψ (derivable_exchange (derivable_mul_intro φ₂ ψ₂)))))
private lemma derivable_mul_assoc_lr (φ ψ γ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.mul (MVTerm.mul φ ψ) γ) (MVTerm.mul φ (MVTerm.mul ψ γ))) :=
  let d := MVTerm.mul φ (MVTerm.mul ψ γ)
  let h1 : Derivable Γ (MVTerm.imp ψ (MVTerm.imp γ (MVTerm.imp φ d))) :=
    .mp (derivable_mul_intro ψ γ) (derivable_imp_prefix ψ
      (derivable_imp_prefix γ (derivable_exchange (derivable_mul_intro φ _))))
  derivable_mul_uncurry (derivable_mul_uncurry
    (derivable_exchange (.mp h1 (derivable_imp_prefix ψ (derivable_exchange_ax γ φ d)))))
private lemma derivable_sup_iff_imp (φ ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.sup φ ψ) (MVTerm.imp (MVTerm.imp φ ψ) ψ)) ∧
      Derivable Γ (MVTerm.imp (MVTerm.imp (MVTerm.imp φ ψ) ψ) (MVTerm.sup φ ψ)) := by
  rw [sup_eq]
  exact ⟨derivable_imp_trans (.ax (.add_imp _ _))
      (derivable_imp_suffix ψ (derivable_neg_neg_intro _)),
    derivable_imp_trans (derivable_imp_suffix ψ (derivable_neg_neg_elim _)) (.ax (.imp_add _ _))⟩
private lemma derivable_sup_le {φ ψ γ : MVTerm V}
    (hφ : Derivable Γ (MVTerm.imp φ γ)) (hψ : Derivable Γ (MVTerm.imp ψ γ)) :
    Derivable Γ (MVTerm.imp (MVTerm.sup φ ψ) γ) :=
  .mp hψ (derivable_exchange (derivable_imp_trans (derivable_sup_iff_imp φ ψ).1
    (derivable_imp_trans (derivable_imp_suffix ψ (derivable_imp_suffix ψ hφ)) (.ax (.l3 γ ψ)))))
private lemma derivable_inf_elim_left (φ ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.inf φ ψ) φ) := by
  have h1 : Derivable Γ (MVTerm.imp φ.neg (MVTerm.sup φ.neg ψ.neg)) :=
    derivable_imp_trans (.ax (.l1 φ.neg (MVTerm.imp ψ.neg φ.neg)))
      (derivable_imp_trans (.ax (.l3 ψ.neg φ.neg)) (derivable_sup_iff_imp φ.neg ψ.neg).2)
  rw [inf_eq]; exact derivable_imp_trans (derivable_contrapose h1) (derivable_neg_neg_elim φ)
private lemma derivable_inf_elim_right (φ ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp (MVTerm.inf φ ψ) ψ) := by
  have h1 : Derivable Γ (MVTerm.imp ψ.neg (MVTerm.sup φ.neg ψ.neg)) :=
    derivable_imp_trans (.ax (.l1 ψ.neg (MVTerm.imp φ.neg ψ.neg)))
      (derivable_sup_iff_imp φ.neg ψ.neg).2
  rw [inf_eq]; exact derivable_imp_trans (derivable_contrapose h1) (derivable_neg_neg_elim ψ)
private lemma derivable_inf_intro (φ ψ : MVTerm V) :
    Derivable Γ (MVTerm.imp φ (MVTerm.imp ψ (MVTerm.inf φ ψ))) := by
  have h2 : Derivable Γ (MVTerm.imp ψ.neg (MVTerm.imp ψ φ.neg)) :=
    derivable_imp_trans (.ax (.l1 ψ.neg φ))
      (derivable_imp_trans (derivable_contrapose_ax φ ψ.neg)
        (derivable_imp_suffix φ.neg (derivable_neg_neg_intro ψ)))
  have hsup := derivable_contrapose (derivable_sup_le (.ax (.l1 φ.neg ψ)) h2)
  rw [← inf_eq] at hsup
  exact derivable_exchange (.mp (derivable_mul_intro ψ φ) (derivable_imp_prefix ψ
    (derivable_imp_prefix φ (derivable_imp_trans (derivable_mul_iff_neg_imp ψ φ).1 hsup))))
/-- Introduction of syntactic biconditional: `Γ ⊢ φ → ψ` and `Γ ⊢ ψ → φ` imply `Γ ⊢ φ ↔ ψ`. -/
theorem derivable_equiv_intro {φ ψ : MVTerm V}
    (h1 : Derivable Γ (MVTerm.imp φ ψ)) (h2 : Derivable Γ (MVTerm.imp ψ φ)) :
    Derivable Γ (MVTerm.equiv φ ψ) := by
  rw [MVTerm.equiv_def]; exact .mp h2 (.mp h1 (derivable_mul_intro _ _))
/-- Left elimination of biconditional: `Γ ⊢ φ ↔ ψ` implies `Γ ⊢ φ → ψ`. -/
theorem derivable_equiv_elim_left {φ ψ : MVTerm V}
    (h : Derivable Γ (MVTerm.equiv φ ψ)) : Derivable Γ (MVTerm.imp φ ψ) := by
  rw [MVTerm.equiv_def] at h; exact .mp h (derivable_mul_elim_left _ _)
/-- Right elimination of biconditional: `Γ ⊢ φ ↔ ψ` implies `Γ ⊢ ψ → φ`. -/
theorem derivable_equiv_elim_right {φ ψ : MVTerm V}
    (h : Derivable Γ (MVTerm.equiv φ ψ)) : Derivable Γ (MVTerm.imp ψ φ) := by
  rw [MVTerm.equiv_def] at h; exact .mp h (derivable_mul_elim_right _ _)
/-- Biconditional reflexivity: `Γ ⊢ φ ↔ φ`. -/
theorem derivable_equiv_refl (φ : MVTerm V) : Derivable Γ (MVTerm.equiv φ φ) :=
  derivable_equiv_intro (derivable_imp_refl φ) (derivable_imp_refl φ)
private lemma derivable_pow_add_imp (φ : MVTerm V) (m k : ℕ) :
    Derivable Γ
      (MVTerm.imp (MVTerm.pow φ (m + k)) (MVTerm.mul (MVTerm.pow φ m) (MVTerm.pow φ k))) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, MVTerm.pow_zero]
    exact .mp derivable_one (derivable_exchange (derivable_mul_intro _ .one))
  | succ k ih =>
    rw [← Nat.add_assoc, MVTerm.pow_succ, MVTerm.pow_succ]
    exact derivable_imp_trans (derivable_mul_mono ih (derivable_imp_refl φ))
      (derivable_mul_assoc_lr _ _ φ)
private lemma derivable_pow_of_mem {φ : MVTerm V} (h : φ ∈ Γ) (n : ℕ) :
    Derivable Γ (MVTerm.pow φ n) := by
  induction n with
  | zero => exact derivable_one
  | succ n ih => rw [MVTerm.pow_succ]; exact .mp (.premise h) (.mp ih (derivable_mul_intro _ _))

/-- **Substitution of Equivalents `(SE)`** (congruence form under `Derivable`). -/
theorem Derivable.equiv_bind_of_forall_equiv (φ : MVTerm V) {σ₁ σ₂ : V → MVTerm W}
    {Δ : Set (MVTerm W)} (heq : ∀ x : V, Derivable Δ (MVTerm.equiv (σ₁ x) (σ₂ x))) :
    Derivable Δ (MVTerm.equiv (φ.bind σ₁) (φ.bind σ₂)) := by
  induction φ with
  | var x => exact heq x
  | zero => exact derivable_equiv_refl .zero
  | neg ψ ih =>
    exact derivable_equiv_intro (derivable_contrapose (derivable_equiv_elim_right ih))
      (derivable_contrapose (derivable_equiv_elim_left ih))
  | add ψ₁ ψ₂ ih₁ ih₂ =>
    exact derivable_equiv_intro
      (derivable_add_mono (derivable_equiv_elim_left ih₁) (derivable_equiv_elim_left ih₂))
      (derivable_add_mono (derivable_equiv_elim_right ih₁) (derivable_equiv_elim_right ih₂))

/-- **Substitution of Equivalents `(SE)`** (theorem biconditional form). -/
theorem IsTheorem.equiv_bind_of_forall_equiv (φ : MVTerm V) {σ₁ σ₂ : V → MVTerm W}
    (heq : ∀ x : V, IsTheorem (MVTerm.equiv (σ₁ x) (σ₂ x))) :
    IsTheorem (MVTerm.equiv (φ.bind σ₁) (φ.bind σ₂)) :=
  Derivable.equiv_bind_of_forall_equiv φ heq

/-- **Substitution of Equivalents `(SE)`**: if `φ.bind σ₁` is a theorem and
`∀ x, IsTheorem (σ₁ x ↔ σ₂ x)`, then `φ.bind σ₂` is a theorem. -/
theorem IsTheorem.bind_equiv_of_forall_equiv {φ : MVTerm V} {σ₁ σ₂ : V → MVTerm W}
    (hφ : IsTheorem (φ.bind σ₁)) (heq : ∀ x : V, IsTheorem (MVTerm.equiv (σ₁ x) (σ₂ x))) :
    IsTheorem (φ.bind σ₂) :=
  .mp hφ (derivable_equiv_elim_left (IsTheorem.equiv_bind_of_forall_equiv φ heq))

/-- Equivalence version of `(SE)`. -/
theorem isTheorem_bind_iff_of_forall_equiv (φ : MVTerm V) {σ₁ σ₂ : V → MVTerm W}
    (heq : ∀ x : V, IsTheorem (MVTerm.equiv (σ₁ x) (σ₂ x))) :
    IsTheorem (φ.bind σ₁) ↔ IsTheorem (φ.bind σ₂) :=
  ⟨fun h ↦ h.bind_equiv_of_forall_equiv heq, fun h ↦
    .mp h (derivable_equiv_elim_right (IsTheorem.equiv_bind_of_forall_equiv φ heq))⟩

/-- Finite-tuple (`Fin n`) specialization of Substitution of Equivalents `(SE)`. -/
theorem IsTheorem.bind_equiv_of_forall_equiv_fin {n : ℕ} {φ : MVTerm (Fin n)}
    {σ₁ σ₂ : Fin n → MVTerm W} (hφ : IsTheorem (φ.bind σ₁))
    (heq : ∀ i : Fin n, IsTheorem (MVTerm.equiv (σ₁ i) (σ₂ i))) :
    IsTheorem (φ.bind σ₂) := hφ.bind_equiv_of_forall_equiv heq

/-- **Local Deduction Theorem `(LDT)`** for `insert φ Γ`:
`insert φ Γ ⊢ ψ` iff there exists `n ≥ 1` with `Γ ⊢ φ^(n) → ψ`. -/
theorem derivable_insert_iff_exists_pow_imp (φ ψ : MVTerm V) :
    Derivable (insert φ Γ) ψ ↔
      ∃ n : ℕ, 1 ≤ n ∧ Derivable Γ (MVTerm.imp (MVTerm.pow φ n) ψ) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, _, hder⟩ ↦
    .mp (derivable_pow_of_mem (Set.mem_insert _ _) n) (hder.mono (Set.subset_insert _ _))⟩
  induction h with
  | premise hmem =>
    rcases Set.mem_insert_iff.mp hmem with rfl | hΓ
    · exact ⟨1, le_rfl, by rw [MVTerm.pow_one]; exact derivable_mul_elim_right .one _⟩
    · exact ⟨1, le_rfl, .mp (.premise hΓ) (.ax (.l1 _ _))⟩
  | ax hax => exact ⟨1, le_rfl, .mp (.ax hax) (.ax (.l1 _ _))⟩
  | mp _ _ ih1 ih2 =>
    rcases ih1 with ⟨m, hm, hmp⟩; rcases ih2 with ⟨k, hk, hkpq⟩
    exact ⟨m + k, Nat.le_add_right_of_le hm, derivable_imp_trans (derivable_pow_add_imp φ m k)
      (derivable_mul_uncurry (derivable_imp_trans hmp (derivable_exchange hkpq)))⟩

/-- **Local Deduction Theorem `(LDT)`** for a singleton premise `{φ}` (`1 ≤ n`). -/
theorem derivable_singleton_iff_exists_pow_imp (φ ψ : MVTerm V) :
    Derivable ({φ} : Set (MVTerm V)) ψ ↔
      ∃ n : ℕ, 1 ≤ n ∧ IsTheorem (MVTerm.imp (MVTerm.pow φ n) ψ) := by
  have hset : insert φ (∅ : Set (MVTerm V)) = {φ} := by ext; simp
  rw [← hset]; exact derivable_insert_iff_exists_pow_imp (Γ := ∅) φ ψ

/-- **Local Deduction Theorem `(LDT)`** for `{φ}` without the `1 ≤ n` lower bound. -/
theorem derivable_singleton_iff_exists_pow_imp' (φ ψ : MVTerm V) :
    Derivable ({φ} : Set (MVTerm V)) ψ ↔
      ∃ n : ℕ, IsTheorem (MVTerm.imp (MVTerm.pow φ n) ψ) :=
  ⟨fun h ↦ let ⟨n, _, hn⟩ := (derivable_singleton_iff_exists_pow_imp φ ψ).mp h; ⟨n, hn⟩,
    fun ⟨n, h⟩ ↦ .mp (derivable_pow_of_mem (Set.mem_singleton _) n) h.derivable⟩

private lemma derivable_conjList_elim {l : List (MVTerm V)} {χ : MVTerm V} (hχ : χ ∈ l) :
    Derivable {MVTerm.conjList l} χ := by
  induction l with
  | nil => simp at hχ
  | cons a l ih =>
    rcases List.mem_cons.mp hχ with rfl | hl
    · exact .mp (.premise (Set.mem_singleton _)) (derivable_inf_elim_left _ _)
    · exact (ih hl).cut fun _ hmem ↦ by
        rw [Set.mem_singleton_iff.mp hmem]
        exact .mp (.premise (Set.mem_singleton _)) (derivable_inf_elim_right _ _)

private lemma derivable_conjList_intro (l : List (MVTerm V)) :
    Derivable {χ | χ ∈ l} (MVTerm.conjList l) := by
  induction l with
  | nil => exact derivable_one
  | cons a l ih =>
    exact .mp (ih.mono fun _ h ↦ List.mem_cons_of_mem a h)
      (.mp (.premise (by simp)) (derivable_inf_intro a (MVTerm.conjList l)))

/-- Finite-list deduction characterization. -/
theorem derivable_list_iff (l : List (MVTerm V)) (ψ : MVTerm V) :
    Derivable {χ | χ ∈ l} ψ ↔
      ∃ n : ℕ, 1 ≤ n ∧ IsTheorem (MVTerm.imp (MVTerm.pow (MVTerm.conjList l) n) ψ) := by
  rw [← derivable_singleton_iff_exists_pow_imp]
  exact ⟨fun h ↦ h.cut fun _ hχ ↦ derivable_conjList_elim (Set.mem_ofPred_eq.mp hχ),
    fun h ↦ h.cut fun _ hχ ↦ Set.mem_singleton_iff.mp hχ ▸ derivable_conjList_intro l⟩

/-- Finite-context deduction characterization for `Γ : Finset (MVTerm V)`. -/
theorem derivable_finset_iff (Γ : Finset (MVTerm V)) (ψ : MVTerm V) :
    Derivable (↑Γ : Set (MVTerm V)) ψ ↔
      ∃ n : ℕ, 1 ≤ n ∧ IsTheorem (MVTerm.imp (MVTerm.pow (MVTerm.conjList Γ.toList) n) ψ) := by
  have hset : (↑Γ : Set (MVTerm V)) = {χ | χ ∈ Γ.toList} := by ext χ; simp [Finset.mem_toList]
  rw [hset]; exact derivable_list_iff Γ.toList ψ

end SyntacticCalculus

/-! ### Section 4: Lindenbaum–Tarski Algebra, Soundness, and Standard Completeness -/

/-- Provable equivalence modulo `Γ`: `φ ≡_Γ ψ` iff `Γ ⊢ φ → ψ` and `Γ ⊢ ψ → φ`. -/
def ProvablyEquiv {V : Type*} (Γ : Set (MVTerm V)) (φ ψ : MVTerm V) : Prop :=
  Derivable Γ (MVTerm.imp φ ψ) ∧ Derivable Γ (MVTerm.imp ψ φ)
/-- Definitional unfolding of `ProvablyEquiv`. -/
theorem provablyEquiv_def {V : Type*} (Γ : Set (MVTerm V)) (φ ψ : MVTerm V) :
    ProvablyEquiv Γ φ ψ = (Derivable Γ (MVTerm.imp φ ψ) ∧ Derivable Γ (MVTerm.imp ψ φ)) := rfl
/-- Equivalence characterization of `ProvablyEquiv`. -/
theorem provablyEquiv_iff {V : Type*} (Γ : Set (MVTerm V)) (φ ψ : MVTerm V) :
    ProvablyEquiv Γ φ ψ ↔ Derivable Γ (MVTerm.imp φ ψ) ∧ Derivable Γ (MVTerm.imp ψ φ) := Iff.rfl

section Lindenbaum
universe v
variable {V : Type v} {Γ : Set (MVTerm V)}

namespace ProvablyEquiv
/-- Reflexivity of provable equivalence. -/
theorem refl (φ : MVTerm V) : ProvablyEquiv Γ φ φ := ⟨derivable_imp_refl φ, derivable_imp_refl φ⟩
/-- Symmetry of provable equivalence. -/
theorem symm {φ ψ : MVTerm V} (h : ProvablyEquiv Γ φ ψ) : ProvablyEquiv Γ ψ φ := ⟨h.2, h.1⟩
/-- Transitivity of provable equivalence. -/
theorem trans {φ ψ γ : MVTerm V} (h1 : ProvablyEquiv Γ φ ψ) (h2 : ProvablyEquiv Γ ψ γ) :
    ProvablyEquiv Γ φ γ := ⟨derivable_imp_trans h1.1 h2.1, derivable_imp_trans h2.2 h1.2⟩
/-- Congruence of provable equivalence under negation. -/
theorem neg {φ ψ : MVTerm V} (h : ProvablyEquiv Γ φ ψ) : ProvablyEquiv Γ φ.neg ψ.neg :=
  ⟨derivable_contrapose h.2, derivable_contrapose h.1⟩
/-- Congruence of provable equivalence under implication. -/
theorem imp {φ₁ φ₂ ψ₁ ψ₂ : MVTerm V} (hφ : ProvablyEquiv Γ φ₁ φ₂) (hψ : ProvablyEquiv Γ ψ₁ ψ₂) :
    ProvablyEquiv Γ (MVTerm.imp φ₁ ψ₁) (MVTerm.imp φ₂ ψ₂) :=
  ⟨derivable_imp_mono hφ.2 hψ.1, derivable_imp_mono hφ.1 hψ.2⟩
/-- Congruence of provable equivalence under truncated sum `MVTerm.add`. -/
theorem add {φ₁ φ₂ ψ₁ ψ₂ : MVTerm V} (hφ : ProvablyEquiv Γ φ₁ φ₂) (hψ : ProvablyEquiv Γ ψ₁ ψ₂) :
    ProvablyEquiv Γ (.add φ₁ ψ₁) (.add φ₂ ψ₂) :=
  ⟨derivable_add_mono hφ.1 hψ.1, derivable_add_mono hφ.2 hψ.2⟩
end ProvablyEquiv

/-- `ProvablyEquiv Γ φ ψ` holds iff `Γ ⊢ φ ↔ ψ`. -/
theorem provablyEquiv_iff_derivable_equiv {φ ψ : MVTerm V} :
    ProvablyEquiv Γ φ ψ ↔ Derivable Γ (MVTerm.equiv φ ψ) :=
  ⟨fun ⟨h1, h2⟩ ↦ derivable_equiv_intro h1 h2,
    fun h ↦ ⟨derivable_equiv_elim_left h, derivable_equiv_elim_right h⟩⟩
/-- Setoid of `MVTerm V` formulas modulo `ProvablyEquiv Γ`. -/
def lindenbaumSetoid (Γ : Set (MVTerm V)) : Setoid (MVTerm V) where
  r := ProvablyEquiv Γ
  iseqv := ⟨ProvablyEquiv.refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
/-- The Lindenbaum–Tarski quotient algebra of Łukasiewicz logic modulo premise set `Γ`. -/
def LindenbaumAlgebra (Γ : Set (MVTerm V)) : Type v := Quotient (lindenbaumSetoid Γ)

namespace LindenbaumAlgebra
/-- Quotient projection `φ ↦ ⟦φ⟧` into `LindenbaumAlgebra Γ`. -/
def mk (Γ : Set (MVTerm V)) (φ : MVTerm V) : LindenbaumAlgebra Γ :=
  Quotient.mk (lindenbaumSetoid Γ) φ
/-- Definitional unfolding of `LindenbaumAlgebra.mk`. -/
theorem mk_def (Γ : Set (MVTerm V)) (φ : MVTerm V) :
    mk Γ φ = Quotient.mk (lindenbaumSetoid Γ) φ := rfl
/-- Equality in `LindenbaumAlgebra Γ` is equivalent to `ProvablyEquiv Γ`. -/
theorem mk_eq_iff (φ ψ : MVTerm V) : mk Γ φ = mk Γ ψ ↔ ProvablyEquiv Γ φ ψ :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩
/-- Induction principle on `LindenbaumAlgebra Γ`. -/
theorem ind {P : LindenbaumAlgebra Γ → Prop} (h : ∀ φ, P (mk Γ φ)) : ∀ x, P x := Quotient.ind h
/-- Canonical `WajsbergAlgebra` instance on `LindenbaumAlgebra Γ`. -/
instance instWajsbergAlgebra (Γ : Set (MVTerm V)) : WajsbergAlgebra (LindenbaumAlgebra Γ) where
  wImp := Quotient.lift₂ (fun φ ψ ↦ mk Γ (MVTerm.imp φ ψ))
    (fun _ _ _ _ hφ hψ ↦ Quotient.sound (ProvablyEquiv.imp hφ hψ))
  wNeg := Quotient.lift (fun φ ↦ mk Γ φ.neg) (fun _ _ hφ ↦ Quotient.sound (ProvablyEquiv.neg hφ))
  wOne := mk Γ .one
  one_wImp x := by
    induction x using ind with | h φ =>
    exact Quotient.sound ⟨derivable_detach derivable_one φ, .ax (.l1 φ .one)⟩
  wImp_trans x y z := by
    induction x using ind with | h φ => induction y using ind with | h ψ =>
    induction z using ind with | h γ =>
    exact Quotient.sound ⟨derivable_imp_one _, (derivable_one_imp_iff _).mpr (.ax (.l2 φ ψ γ))⟩
  wImp_comm_sup x y := by
    induction x using ind with | h φ => induction y using ind with | h ψ =>
    exact Quotient.sound ⟨.ax (.l3 φ ψ), .ax (.l3 ψ φ)⟩
  wImp_wNeg x y := by
    induction x using ind with | h φ => induction y using ind with | h ψ =>
    exact Quotient.sound ⟨derivable_imp_one _, (derivable_one_imp_iff _).mpr (.ax (.l4 φ ψ))⟩
/-- Canonical `MVAlgebra` instance on `LindenbaumAlgebra Γ` via `WajsbergAlgebra.toMVAlgebra`. -/
instance instMVAlgebra (Γ : Set (MVTerm V)) : MVAlgebra (LindenbaumAlgebra Γ) :=
  WajsbergAlgebra.toMVAlgebra (LindenbaumAlgebra Γ)
section SimpLemmas
variable (φ ψ : MVTerm V)
@[simp, grind =] theorem wImp_mk :
    WajsbergAlgebra.wImp (mk Γ φ) (mk Γ ψ) = mk Γ (MVTerm.imp φ ψ) := rfl
@[simp, grind =] theorem wNeg_mk : WajsbergAlgebra.wNeg (mk Γ φ) = mk Γ φ.neg := rfl
@[simp] theorem wOne_eq_mk : (WajsbergAlgebra.wOne : LindenbaumAlgebra Γ) = mk Γ .one := rfl
@[simp] theorem mvZero_eq_mk : (MVAlgebra.mvZero : LindenbaumAlgebra Γ) = mk Γ .zero := by
  change WajsbergAlgebra.wNeg (WajsbergAlgebra.wOne : LindenbaumAlgebra Γ) = mk Γ .zero
  rw [wOne_eq_mk, wNeg_mk, mk_eq_iff, MVTerm.one_def]
  exact ⟨derivable_neg_neg_elim .zero, derivable_neg_neg_intro .zero⟩
@[simp, grind =] theorem mvNeg_mk : MVAlgebra.mvNeg (mk Γ φ) = mk Γ φ.neg := rfl
@[simp, grind =] theorem mvAdd_mk : MVAlgebra.mvAdd (mk Γ φ) (mk Γ ψ) = mk Γ (.add φ ψ) := by
  change WajsbergAlgebra.wImp (WajsbergAlgebra.wNeg (mk Γ φ)) (mk Γ ψ) = mk Γ (.add φ ψ)
  rw [wNeg_mk, wImp_mk, mk_eq_iff]; exact ⟨.ax (.imp_add φ ψ), .ax (.add_imp φ ψ)⟩
@[simp] theorem mvOne_eq_mk : (MVAlgebra.mvOne : LindenbaumAlgebra Γ) = mk Γ .one := by
  rw [MVAlgebra.mvOne_def, mvZero_eq_mk, mvNeg_mk, MVTerm.one_def]
@[simp, grind =] theorem mvImp_mk :
    MVAlgebra.mvImp (mk Γ φ) (mk Γ ψ) = mk Γ (MVTerm.imp φ ψ) := by
  rw [MVAlgebra.mvImp_def, mvNeg_mk, mvAdd_mk]; rfl
end SimpLemmas
/-- Fundamental Lindenbaum equivalence: `⟦φ⟧ = 1` in `LindenbaumAlgebra Γ` iff `Γ ⊢ φ`. -/
theorem mk_eq_one_iff (φ : MVTerm V) : mk Γ φ = MVAlgebra.mvOne ↔ Derivable Γ φ := by
  rw [mvOne_eq_mk, mk_eq_iff]
  exact ⟨fun h ↦ .mp derivable_one h.2, fun h ↦ ⟨derivable_imp_one φ, .mp h (.ax (.l1 φ .one))⟩⟩
end LindenbaumAlgebra
/-- Canonical valuation `x ↦ ⟦x⟧` into `LindenbaumAlgebra Γ`. -/
def canonVal (Γ : Set (MVTerm V)) (x : V) : LindenbaumAlgebra Γ :=
  LindenbaumAlgebra.mk Γ (.var x)
/-- Definitional unfolding of `LukasiewiczLogic.canonVal`. -/
theorem canonVal_def (Γ : Set (MVTerm V)) (x : V) :
    canonVal Γ x = LindenbaumAlgebra.mk Γ (.var x) := rfl
/-- Evaluating a term under `canonVal Γ` recovers its equivalence class `⟦φ⟧`. -/
@[simp, grind =] theorem eval_canonVal (Γ : Set (MVTerm V)) (φ : MVTerm V) :
    φ.eval (canonVal Γ) = LindenbaumAlgebra.mk Γ φ := by
  induction φ with
  | var _ => rfl
  | zero => rw [MVTerm.eval_zero, LindenbaumAlgebra.mvZero_eq_mk]
  | neg _ ih => rw [MVTerm.eval_neg, ih, LindenbaumAlgebra.mvNeg_mk]
  | add _ _ ih1 ih2 => rw [MVTerm.eval_add, ih1, ih2, LindenbaumAlgebra.mvAdd_mk]
end Lindenbaum

section SoundnessAndCompleteness

private lemma isAxiom_eval_eq_one {V A : Type*} [MVAlgebra A] {φ : MVTerm V} (h : IsAxiom φ)
    (v : V → A) : φ.eval v = MVAlgebra.mvOne := by
  let _ : WajsbergAlgebra A := MVAlgebra.toWajsbergAlgebra A
  cases h with
  | l1 a b =>
    change MVAlgebra.mvImp (a.eval v) (MVAlgebra.mvImp (b.eval v) (a.eval v)) = MVAlgebra.mvOne
    exact WajsbergAlgebra.wLe_wImp_right (b.eval v) (a.eval v)
  | l2 a b c => exact WajsbergAlgebra.wImp_trans (a.eval v) (b.eval v) (c.eval v)
  | l3 a b =>
    rw [MVTerm.eval_imp, ← MVAlgebra.mvLe_iff_mvImp_eq_one]
    have hsup : ((a.imp b).imp b).eval v = ((b.imp a).imp a).eval v :=
      MVAlgebra.lukasiewicz (a.eval v) (b.eval v)
    rw [hsup]; exact MVAlgebra.mvLe_refl _
  | l4 a b => exact WajsbergAlgebra.wImp_wNeg (a.eval v) (b.eval v)
  | l0 a => exact MVAlgebra.zero_mvImp (a.eval v)
  | add_imp a b | imp_add a b =>
    rw [MVTerm.eval_imp, MVTerm.eval_add, MVTerm.eval_imp, MVTerm.eval_neg,
      MVAlgebra.mvImp_def, MVAlgebra.mvImp_def, MVAlgebra.mvNeg_neg, MVAlgebra.mvNeg_mvAdd_self]

/-- **Soundness**: if `Γ ⊢ φ` and all `ψ ∈ Γ` satisfy `ψ.eval v = 1`, then `φ.eval v = 1`. -/
theorem Derivable.eval_eq_one_of_forall_eq_one {V A : Type*} [MVAlgebra A]
    {Γ : Set (MVTerm V)} {φ : MVTerm V} (h : Derivable Γ φ) (v : V → A)
    (hv : ∀ ψ ∈ Γ, ψ.eval v = MVAlgebra.mvOne) : φ.eval v = MVAlgebra.mvOne := by
  induction h with
  | premise hm => exact hv _ hm
  | ax ha => exact isAxiom_eval_eq_one ha v
  | mp _ _ i1 i2 => rw [MVTerm.eval_imp, i1, MVAlgebra.one_mvImp] at i2; exact i2

/-- Soundness for theorems: if `IsTheorem φ`, then `φ.eval v = 1` in every `MVAlgebra`. -/
theorem IsTheorem.eval_eq_one {V A : Type*} [MVAlgebra A] {φ : MVTerm V} (h : IsTheorem φ)
    (v : V → A) : φ.eval v = MVAlgebra.mvOne :=
  h.eval_eq_one_of_forall_eq_one v fun _ hm ↦ False.elim hm

/-- Canonical MV-algebra isomorphism `LindenbaumAlgebra ∅ ≃ MVAlgebra.FreeMVAlgebra V`. -/
def LindenbaumAlgebra.equivFreeMVAlgebra {V : Type*} :
    MVEquiv (LindenbaumAlgebra (V := V) ∅) (MVAlgebra.FreeMVAlgebra V) where
  toFun := Quotient.lift (fun φ : MVTerm V ↦ MVAlgebra.FreeMVAlgebra.mk φ) fun φ ψ ⟨h1, h2⟩ ↦ by
    rw [MVAlgebra.FreeMVAlgebra.mk_eq_mk_iff]; intro B _ w
    have e1 := IsTheorem.eval_eq_one h1 w; have e2 := IsTheorem.eval_eq_one h2 w
    rw [MVTerm.eval_imp, ← MVAlgebra.mvLe_iff_mvImp_eq_one] at e1 e2
    exact MVAlgebra.mvLe_antisymm e1 e2
  invFun := MVAlgebra.FreeMVAlgebra.lift (canonVal ∅)
  left_inv x := by
    induction x using LindenbaumAlgebra.ind with | h φ =>
    change MVAlgebra.FreeMVAlgebra.lift (canonVal ∅) (MVAlgebra.FreeMVAlgebra.mk φ) = _
    rw [MVAlgebra.FreeMVAlgebra.lift_mk, eval_canonVal]
  right_inv f := by
    rcases MVAlgebra.FreeMVAlgebra.mk_surjective V f with ⟨φ, rfl⟩
    rw [MVAlgebra.FreeMVAlgebra.lift_mk, eval_canonVal]; rfl
  map_mvZero' := by
    rw [LindenbaumAlgebra.mvZero_eq_mk]
    change MVAlgebra.FreeMVAlgebra.mk .zero = MVAlgebra.mvZero
    exact MVAlgebra.FreeMVAlgebra.mk_zero
  map_mvNeg' x := by induction x using LindenbaumAlgebra.ind with | h φ => rfl
  map_mvAdd' x y := by
    induction x using LindenbaumAlgebra.ind with | h φ =>
    induction y using LindenbaumAlgebra.ind with | h ψ =>
    rw [LindenbaumAlgebra.mvAdd_mk]; rfl

/-- **Standard completeness for theorems**: `⊢ φ` iff `φ` evaluates to `1` on `unitInterval`. -/
theorem isTheorem_iff_forall_eval_eq_one {V : Type*} (φ : MVTerm V) :
    IsTheorem φ ↔ ∀ v : V → unitInterval, φ.eval v = MVAlgebra.mvOne := by
  refine ⟨fun h v ↦ h.eval_eq_one v, fun h ↦ ?_⟩
  have hmv := (MVTerm.forall_eval_eq_iff_realUnitInterval φ .one).mpr fun v ↦
    (h v).trans (MVTerm.eval_one v).symm
  have hcanon := hmv (LindenbaumAlgebra (V := V) ∅) (canonVal ∅)
  rw [eval_canonVal, MVTerm.eval_one] at hcanon
  exact (LindenbaumAlgebra.mk_eq_one_iff φ).mp hcanon

private def varsList {V : Type*} : MVTerm V → List V
  | .var x => [x] | .zero => [] | .neg t => varsList t | .add t₁ t₂ => varsList t₁ ++ varsList t₂

private lemma exists_map_get_eq {V : Type*} (vs : List V) (t : MVTerm V)
    (ht : ∀ a ∈ varsList t, a ∈ vs) : ∃ t₀ : MVTerm (Fin vs.length), t₀.map vs.get = t := by
  induction t with
  | var a =>
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (ht a (by simp [varsList]))
    exact ⟨.var i, congrArg MVTerm.var hi⟩
  | zero => exact ⟨.zero, rfl⟩
  | neg a ih => obtain ⟨a₀, ha₀⟩ := ih ht; exact ⟨.neg a₀, by simp [ha₀]⟩
  | add a b iha ihb =>
    obtain ⟨a₀, ha₀⟩ := iha fun _ ha ↦ ht _ (List.mem_append_left _ ha)
    obtain ⟨b₀, hb₀⟩ := ihb fun _ hb ↦ ht _ (List.mem_append_right _ hb)
    exact ⟨.add a₀ b₀, by simp [ha₀, hb₀]⟩

/-- **Finite-premise standard completeness**: for `Γ : Finset (MVTerm V)`, `Γ ⊢ φ` iff every
valuation into `unitInterval` making all `ψ ∈ Γ` equal `1` makes `φ` equal `1`. -/
theorem derivable_finset_iff_forall_eval_eq_one {V : Type*} (Γ : Finset (MVTerm V))
    (φ : MVTerm V) :
    Derivable (↑Γ : Set (MVTerm V)) φ ↔
      ∀ v : V → unitInterval, (∀ ψ ∈ Γ, ψ.eval v = MVAlgebra.mvOne) →
        φ.eval v = MVAlgebra.mvOne := by
  classical
  refine ⟨fun h v hv ↦ h.eval_eq_one_of_forall_eq_one v fun ψ hψ ↦ hv ψ hψ, fun h ↦ ?_⟩
  let θ : MVTerm V := MVTerm.conjList Γ.toList
  let vs : List V := (varsList θ ++ varsList φ).dedup
  have hnd : vs.Nodup := List.nodup_dedup _
  obtain ⟨θ₀, hθ₀⟩ := exists_map_get_eq vs θ fun _ ha ↦
    List.mem_dedup.mpr (List.mem_append_left _ ha)
  obtain ⟨φ₀, hφ₀⟩ := exists_map_get_eq vs φ fun _ ha ↦
    List.mem_dedup.mpr (List.mem_append_right _ ha)
  have hsub_zero :
      {u : Fin vs.length → unitInterval |
          MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.FreeMVAlgebra.mk θ₀.neg) u =
            MVAlgebra.mvZero} ⊆
        {u : Fin vs.length → unitInterval |
          MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.FreeMVAlgebra.mk φ₀.neg) u =
            MVAlgebra.mvZero} := fun u hu ↦ by
    let v : V → unitInterval := fun a ↦
      if hex : ∃ i : Fin vs.length, vs.get i = a then u (Classical.choose hex) else MVAlgebra.mvZero
    have hv_get (i : Fin vs.length) : v (vs.get i) = u i := by
      have hex : ∃ j : Fin vs.length, vs.get j = vs.get i := ⟨i, rfl⟩
      dsimp only [v]; simp only [hex, ↓reduceDIte]
      rw [hnd.get_inj_iff.mp (Classical.choose_spec hex)]
    have hneg_one :
        ∀ x : unitInterval, MVAlgebra.mvNeg x = MVAlgebra.mvZero ↔ x = MVAlgebra.mvOne :=
      fun x ↦ ⟨fun hx ↦ by have hx' := congrArg MVAlgebra.mvNeg hx; rwa [MVAlgebra.mvNeg_neg,
        ← MVAlgebra.mvOne_def] at hx', fun hx ↦ by rw [hx, MVAlgebra.mvNeg_one]⟩
    have hθ_eq : θ.eval v = θ₀.eval u := by
      rw [← hθ₀, MVTerm.eval_map]; congr 1; exact funext hv_get
    have hφ_eq : φ.eval v = φ₀.eval u := by
      rw [← hφ₀, MVTerm.eval_map]; congr 1; exact funext hv_get
    rw [Set.mem_ofPred_eq, MVAlgebra.FreeMVAlgebra.evalCube_mk, MVTerm.eval_neg, hneg_one] at hu ⊢
    rw [← hφ_eq]
    exact h v fun ψ hψ ↦
      ((MVTerm.eval_conjList v Γ.toList).mp (hθ_eq.trans hu)) ψ (Finset.mem_toList.mpr hψ)
  obtain ⟨m, hm⟩ := (MVAlgebra.FreeMVAlgebra.zeroLocus_subset_iff_exists_mvLe_mvNSMul
    (MVAlgebra.FreeMVAlgebra.mk θ₀.neg) (MVAlgebra.FreeMVAlgebra.mk φ₀.neg)).mp hsub_zero
  have hm' : MVAlgebra.mvLe (MVAlgebra.FreeMVAlgebra.mk (θ₀.pow m))
      (MVAlgebra.FreeMVAlgebra.mk φ₀) := by
    have hns : MVAlgebra.mvNSMul m (MVAlgebra.FreeMVAlgebra.mk θ₀.neg) =
        MVAlgebra.mvNeg (MVAlgebra.FreeMVAlgebra.mk (θ₀.pow m)) := by
      rw [← MVAlgebra.FreeMVAlgebra.mk_neg, ← MVAlgebra.FreeMVAlgebra.mk_nsmul]
      refine MVAlgebra.FreeMVAlgebra.mk_eq_mk_iff.mpr fun B _ w ↦ ?_
      rw [MVTerm.eval_nsmul, MVTerm.eval_neg, ← MVAlgebra.mvNeg_mvPow,
        MVTerm.eval_neg, MVTerm.eval_pow]
    rwa [hns, MVAlgebra.FreeMVAlgebra.mk_neg, MVAlgebra.mvNeg_mvLe_mvNeg_iff] at hm
  have hthm : IsTheorem (MVTerm.imp (θ.pow m) φ) := by
    have hthm0 : IsTheorem (MVTerm.imp (θ₀.pow m) φ₀) := by
      rw [isTheorem_iff_forall_eval_eq_one]; intro u
      have hle := MVAlgebra.FreeMVAlgebra.mvLe_iff_evalCube_le.mp hm' u
      rw [MVAlgebra.FreeMVAlgebra.evalCube_mk, MVAlgebra.FreeMVAlgebra.evalCube_mk,
        ← mvLe_icc_iff] at hle
      exact MVAlgebra.mvLe_iff_mvImp_eq_one.mp hle
    have hmap := hthm0.map vs.get; rwa [MVTerm.map_imp, MVTerm.map_pow, hθ₀, hφ₀] at hmap
  refine (derivable_finset_iff Γ φ).mpr ?_
  cases m with
  | zero =>
    rw [MVTerm.pow_zero] at hthm
    exact ⟨1, le_rfl, derivable_imp_trans (derivable_mul_elim_right .one _)
      (.mp ((derivable_one_imp_iff φ).mp hthm) (.ax (.l1 φ θ)))⟩
  | succ m => exact ⟨m + 1, Nat.succ_pos _, hthm⟩

/-- **Finite-premise algebraic completeness** over arbitrary `MVAlgebra A : Type u`. -/
theorem derivable_finset_iff_forall_mvAlgebra.{u, v} {V : Type v} (Γ : Finset (MVTerm V))
    (φ : MVTerm V) :
    Derivable (↑Γ : Set (MVTerm V)) φ ↔
      ∀ (A : Type u) [MVAlgebra A] (v : V → A),
        (∀ ψ ∈ Γ, ψ.eval v = MVAlgebra.mvOne) → φ.eval v = MVAlgebra.mvOne := by
  refine ⟨fun h A _ v hv ↦ h.eval_eq_one_of_forall_eq_one v fun ψ hψ ↦ hv ψ hψ, fun h ↦ ?_⟩
  refine (derivable_finset_iff_forall_eval_eq_one Γ φ).mpr fun v hv ↦ ?_
  have hu := h (ULift.{u} unitInterval) (ULift.mvHomUp unitInterval ∘ v) fun ψ hψ ↦ by
    rw [← MVHom.map_eval, hv ψ hψ, MVHom.map_mvOne]
  have hd := congrArg (ULift.mvHomDown unitInterval) hu
  rwa [MVHom.map_eval, ULift.mvHomDown_apply] at hd
end SoundnessAndCompleteness

/-! ### Section 5: Computable `Bool` Decision Procedure via Fourier–Motzkin over `ℚ` -/

section DecisionProcedure

/-- Computable rational addition via `mkRat` for kernel reduction in `decide`. -/
def rAdd (a b : ℚ) : ℚ := mkRat (a.num * b.den + b.num * a.den) (a.den * b.den)
/-- Computable rational subtraction via `mkRat` for kernel reduction in `decide`. -/
def rSub (a b : ℚ) : ℚ := mkRat (a.num * b.den - b.num * a.den) (a.den * b.den)
/-- Computable rational division by a positive denominator via `mkRat`. -/
def rDivPos (a b : ℚ) : ℚ := mkRat (a.num * b.den) (a.den * b.num.natAbs)
/-- Head of a rational coefficient list, defaulting to `0`. -/
def head0 : List ℚ → ℚ | [] => 0 | a :: _ => a
/-- Tail of a rational coefficient list, defaulting to `[]`. -/
def tail0 : List ℚ → List ℚ | [] => [] | _ :: t => t
/-- Coordinate basis vector `e_k` as a list of rationals. -/
def basisList : ℕ → List ℚ | 0 => [1] | k + 1 => 0 :: basisList k
/-- Componentwise addition of zero-padded rational coefficient lists. -/
def zipAddR : List ℚ → List ℚ → List ℚ
  | [], bs => bs | as, [] => as | a :: as, b :: bs => rAdd a b :: zipAddR as bs

/-- Branching compilation of `MVTerm (Fin n)` over `.add` subterms into affine pieces and
side constraint lists `(ℚ × List ℚ × Bool)`. -/
def evalBranches {n : ℕ} :
    MVTerm (Fin n) → List ((ℚ × List ℚ) × List (ℚ × List ℚ × Bool))
  | .var i => [((0, basisList i.val), [])]
  | .zero => [((0, []), [])]
  | .neg a => (evalBranches a).map fun (e, cs) ↦ ((rSub 1 e.1, e.2.map (-·)), cs)
  | .add a b =>
    (evalBranches a).flatMap fun (ea, csa) ↦
      (evalBranches b).flatMap fun (eb, csb) ↦
        [ ((rAdd ea.1 eb.1, zipAddR ea.2 eb.2),
            (rSub 1 (rAdd ea.1 eb.1), (zipAddR ea.2 eb.2).map (-·), false) :: (csa ++ csb)),
          ((1, []), (rSub (rAdd ea.1 eb.1) 1, zipAddR ea.2 eb.2, false) :: (csa ++ csb)) ]

/-- One Fourier–Motzkin projection step eliminating the head variable `x₀`. -/
def fmProj (cs : List (ℚ × List ℚ × Bool)) : List (ℚ × List ℚ × Bool) :=
  let zeros := cs.filterMap fun (k, as, s) ↦ if head0 as == 0 then some (k, tail0 as, s) else none
  let lows := cs.filterMap fun (k, as, s) ↦
    let a := head0 as; if 0 < a then some (rDivPos k a, (tail0 as).map (rDivPos · a), s) else none
  let highs := cs.filterMap fun (k, as, s) ↦
    let a := head0 as
    if a < 0 then some (rDivPos k (-a), (tail0 as).map (rDivPos · (-a)), s) else none
  zeros ++ lows.flatMap fun (kl, tl, sl) ↦
    highs.map fun (ku, tu, su) ↦ (rAdd kl ku, zipAddR tl tu, sl || su)

/-- Computable `Bool` Fourier–Motzkin satisfiability checker over `ℚ` for `n` variables. -/
def fmSat : ℕ → List (ℚ × List ℚ × Bool) → Bool
  | 0, cs => cs.all fun (k, _, s) ↦ if s then decide (0 < k) else decide (0 ≤ k)
  | m + 1, cs => fmSat m (fmProj cs)

/-- Unit-cube box constraints `0 ≤ x_i ≤ 1` for `i : Fin n`. -/
def cubeBounds : ℕ → List (ℚ × List ℚ × Bool)
  | 0 => []
  | m + 1 =>
    (0, [1], false) :: (1, [-1], false) :: (cubeBounds m).map fun (k, as, s) ↦ (k, 0 :: as, s)

/-- Branching compilation of context premises `ψ = 1` into constraint lists. -/
def ctxBranches {n : ℕ} : List (MVTerm (Fin n)) → List (List (ℚ × List ℚ × Bool))
  | [] => [[]]
  | ψ :: rest =>
    (evalBranches ψ).flatMap fun (e, cs) ↦
      (ctxBranches rest).map fun cs' ↦ (rSub e.1 1, e.2, false) :: (cs ++ cs')

/-- Computable `Bool` decision procedure for finite-context derivability `ctx ⊢ φ` over `Fin n`. -/
def decideLukDerivable {n : ℕ} (ctx : List (MVTerm (Fin n))) (φ : MVTerm (Fin n)) : Bool :=
  (ctxBranches ctx).all fun csCtx ↦ (evalBranches φ).all fun (ePhi, csPhi) ↦
    !fmSat n (cubeBounds n ++ csCtx ++ (rSub 1 ePhi.1, ePhi.2.map (-·), true) :: csPhi)

/-- Definitional unfolding of `LukasiewiczLogic.decideLukDerivable`. -/
theorem decideLukDerivable_def {n : ℕ} (ctx : List (MVTerm (Fin n))) (φ : MVTerm (Fin n)) :
    decideLukDerivable ctx φ = (ctxBranches ctx).all fun csCtx ↦
      (evalBranches φ).all fun (ePhi, csPhi) ↦
        !fmSat n (cubeBounds n ++ csCtx ++ (rSub 1 ePhi.1, ePhi.2.map (-·), true) :: csPhi) :=
  rfl

/-- Computable `Bool` decision procedure for theoremhood `⊢ φ` over `Fin n`. -/
def decideLukTheorem {n : ℕ} (φ : MVTerm (Fin n)) : Bool := decideLukDerivable [] φ
/-- Definitional unfolding of `LukasiewiczLogic.decideLukTheorem`. -/
theorem decideLukTheorem_def {n : ℕ} (φ : MVTerm (Fin n)) :
    decideLukTheorem φ = decideLukDerivable [] φ := rfl

private lemma rAdd_eq (a b : ℚ) : rAdd a b = a + b := by
  rw [rAdd, Rat.mkRat_eq_div]
  have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  push_cast; conv_rhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b, div_add_div _ _ ha hb]
  ring
private lemma rSub_eq (a b : ℚ) : rSub a b = a - b := by
  rw [rSub, Rat.mkRat_eq_div]
  have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  push_cast; conv_rhs => rw [← Rat.num_div_den a, ← Rat.num_div_den b, div_sub_div _ _ ha hb]
  ring
private lemma rDivPos_eq (a b : ℚ) (hb : 0 < b) : rDivPos a b = a / b := by
  rw [rDivPos, Rat.mkRat_eq_div]
  have hbnum : 0 < b.num := Rat.num_pos.mpr hb
  have hnat : (b.num.natAbs : ℚ) = (b.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hbnum.le]
  push_cast; rw [hnat]
  have hbnz : (b.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbnum.ne'
  have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  calc ((a.num : ℚ) * b.den) / ((a.den : ℚ) * b.num)
      = ((a.num : ℚ) / a.den) / ((b.num : ℚ) / b.den) := by field_simp
    _ = a / b := by rw [Rat.num_div_den, Rat.num_div_den]
private lemma getD_nil (i : ℕ) : ([] : List ℚ).getD i 0 = 0 := by cases i <;> rfl
private lemma getD_basisList (k i : ℕ) :
    (basisList k).getD i 0 = if i = k then (1 : ℚ) else 0 := by
  induction k generalizing i with
  | zero => cases i with | zero => rfl | succ j => simp [basisList]
  | succ k ih => cases i with | zero => rfl | succ j => simpa [basisList] using ih j
private lemma getD_zipAddR (as bs : List ℚ) (i : ℕ) :
    (zipAddR as bs).getD i 0 = as.getD i 0 + bs.getD i 0 := by
  induction as generalizing bs i with
  | nil => simp [zipAddR]
  | cons a as ih => cases bs with
    | nil => simp [zipAddR]
    | cons b bs => cases i with | zero => exact rAdd_eq a b | succ i => exact ih bs i
private lemma getD_map_neg (as : List ℚ) (i : ℕ) : (as.map (-·)).getD i 0 = -as.getD i 0 := by
  induction as generalizing i with
  | nil => simp | cons _ _ ih => cases i with | zero => rfl | succ i => exact ih i
private lemma getD_map_divPos (as : List ℚ) {a : ℚ} (ha : 0 < a) (i : ℕ) :
    (as.map (rDivPos · a)).getD i 0 = as.getD i 0 / a := by
  induction as generalizing i with
  | nil => simp
  | cons b _ ih => cases i with | zero => exact rDivPos_eq b a ha | succ i => exact ih i
private def evalAffine {F : Type*} [CommRing F] (v : ℚ →+* F) {n : ℕ}
    (k : ℚ) (as : List ℚ) (x : Fin n → F) : F :=
  v k + ∑ i : Fin n, v (as.getD i.val 0) * x i
private lemma evalAffine_cast {n : ℕ} (k : ℚ) (as : List ℚ) (q : Fin n → ℚ) :
    evalAffine (Rat.castHom ℝ) k as (fun i ↦ (q i : ℝ)) =
      ((evalAffine (RingHom.id ℚ) k as q : ℚ) : ℝ) := by simp [evalAffine]
private lemma evalAffine_cons {F : Type*} [CommRing F] (v : ℚ →+* F) {m : ℕ}
    (k : ℚ) (as : List ℚ) (x₀ : F) (x' : Fin m → F) :
    evalAffine v k as (Fin.cons x₀ x') = v (head0 as) * x₀ + evalAffine v k (tail0 as) x' := by
  have h0 : as.getD 0 0 = head0 as := by cases as <;> rfl
  have ht (i : Fin m) : as.getD (i.val + 1) 0 = (tail0 as).getD i.val 0 := by cases as <;> rfl
  simp only [evalAffine, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ, h0, ht]; ring
private lemma evalAffine_zipAddR {F : Type*} [CommRing F] (v : ℚ →+* F) {n : ℕ}
    (k₁ k₂ : ℚ) (as bs : List ℚ) (x : Fin n → F) :
    evalAffine v (rAdd k₁ k₂) (zipAddR as bs) x = evalAffine v k₁ as x + evalAffine v k₂ bs x := by
  simp only [evalAffine, rAdd_eq, getD_zipAddR, map_add, add_mul, Finset.sum_add_distrib]; ring
private lemma evalAffine_map_neg {F : Type*} [CommRing F] (v : ℚ →+* F) {n : ℕ}
    (c k : ℚ) (as : List ℚ) (x : Fin n → F) :
    evalAffine v (rSub c k) (as.map (-·)) x = v c - evalAffine v k as x := by
  simp only [evalAffine, rSub_eq, getD_map_neg, map_sub, map_neg, neg_mul,
    Finset.sum_neg_distrib]; ring
private lemma evalAffine_map_divPos {F : Type*} [Field F] (v : ℚ →+* F) {n : ℕ}
    (k : ℚ) (as : List ℚ) {a : ℚ} (ha : 0 < a) (x : Fin n → F) :
    evalAffine v (rDivPos k a) (as.map (rDivPos · a)) x = evalAffine v k as x / v a := by
  have hsum : ∑ i : Fin n, v ((as.map (rDivPos · a)).getD i.val 0) * x i =
      (∑ i : Fin n, v (as.getD i.val 0) * x i) * (v a)⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [getD_map_divPos _ ha, map_div₀, div_eq_mul_inv]; ring
  rw [evalAffine, evalAffine, hsum, rDivPos_eq _ _ ha, map_div₀, add_div,
    div_eq_mul_inv, div_eq_mul_inv]
private lemma evalAffine_sub_one {n : ℕ} (k : ℚ) (as : List ℚ) (x : Fin n → ℝ) :
    evalAffine (Rat.castHom ℝ) (rSub k 1) as x = evalAffine (Rat.castHom ℝ) k as x - 1 := by
  simp [evalAffine, rSub_eq]; ring
private def cHolds {F : Type*} [CommRing F] [LinearOrder F] (v : ℚ →+* F)
    {n : ℕ} (c : ℚ × List ℚ × Bool) (x : Fin n → F) : Prop :=
  if c.2.2 then 0 < evalAffine v c.1 c.2.1 x else 0 ≤ evalAffine v c.1 c.2.1 x
private lemma cHolds_cast {n : ℕ} {c : ℚ × List ℚ × Bool} {q : Fin n → ℚ}
    (h : cHolds (RingHom.id ℚ) c q) : cHolds (Rat.castHom ℝ) c (fun i ↦ (q i : ℝ)) := by
  dsimp only [cHolds] at h ⊢; rw [evalAffine_cast]
  cases hs : c.2.2 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> exact_mod_cast h
private def foldMax : ℚ × Bool → List (ℚ × Bool) → ℚ × Bool
  | acc, [] => acc | acc, p :: t => foldMax (if acc.1 < p.1 then p else acc) t
private def foldMin : ℚ × Bool → List (ℚ × Bool) → ℚ × Bool
  | acc, [] => acc | acc, p :: t => foldMin (if p.1 < acc.1 then p else acc) t

private lemma foldMax_spec (acc : ℚ × Bool) (l : List (ℚ × Bool)) :
    foldMax acc l ∈ acc :: l ∧ acc.1 ≤ (foldMax acc l).1 ∧ ∀ p ∈ l, p.1 ≤ (foldMax acc l).1 := by
  induction l generalizing acc with
  | nil => exact ⟨List.mem_cons_self, le_rfl, by simp⟩
  | cons p t ih =>
    obtain ⟨hmem, h1, h2⟩ := ih (if acc.1 < p.1 then p else acc)
    have ha : acc.1 ≤ (if acc.1 < p.1 then p else acc).1 := by
      split_ifs with h <;> [exact h.le; exact le_rfl]
    have hp : p.1 ≤ (if acc.1 < p.1 then p else acc).1 := by
      split_ifs with h <;> [exact le_rfl; exact le_of_not_gt h]
    refine ⟨?_, ha.trans h1, fun q hq ↦ ?_⟩
    · rcases List.mem_cons.mp hmem with h0 | ht
      · dsimp only [foldMax]; rw [h0]; split_ifs <;>
          [exact List.mem_cons_of_mem _ List.mem_cons_self; exact List.mem_cons_self]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
    · rcases List.mem_cons.mp hq with rfl | hqt <;> [exact hp.trans h1; exact h2 q hqt]

private lemma foldMin_spec (acc : ℚ × Bool) (l : List (ℚ × Bool)) :
    foldMin acc l ∈ acc :: l ∧ (foldMin acc l).1 ≤ acc.1 ∧ ∀ p ∈ l, (foldMin acc l).1 ≤ p.1 := by
  induction l generalizing acc with
  | nil => exact ⟨List.mem_cons_self, le_rfl, by simp⟩
  | cons p t ih =>
    obtain ⟨hmem, h1, h2⟩ := ih (if p.1 < acc.1 then p else acc)
    have ha : (if p.1 < acc.1 then p else acc).1 ≤ acc.1 := by
      split_ifs with h <;> [exact h.le; exact le_rfl]
    have hp : (if p.1 < acc.1 then p else acc).1 ≤ p.1 := by
      split_ifs with h <;> [exact le_rfl; exact le_of_not_gt h]
    refine ⟨?_, h1.trans ha, fun q hq ↦ ?_⟩
    · rcases List.mem_cons.mp hmem with h0 | ht
      · dsimp only [foldMin]; rw [h0]; split_ifs <;>
          [exact List.mem_cons_of_mem _ List.mem_cons_self; exact List.mem_cons_self]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
    · rcases List.mem_cons.mp hq with rfl | hqt <;> [exact h1.trans hp; exact h2 q hqt]

private def pickRatBetween : List (ℚ × Bool) → List (ℚ × Bool) → ℚ
  | [], [] => 0
  | [], u₀ :: us => (foldMin u₀ us).1 - 1
  | l₀ :: ls, [] => (foldMax l₀ ls).1 + 1
  | l₀ :: ls, u₀ :: us =>
    let L := (foldMax l₀ ls).1; let U := (foldMin u₀ us).1; if L < U then (L + U) / 2 else L

private lemma pickRatBetween_spec (ls us : List (ℚ × Bool))
    (h : ∀ l ∈ ls, ∀ u ∈ us, if l.2 || u.2 then l.1 < u.1 else l.1 ≤ u.1) :
    (∀ l ∈ ls, if l.2 then l.1 < pickRatBetween ls us else l.1 ≤ pickRatBetween ls us) ∧
      (∀ u ∈ us, if u.2 then pickRatBetween ls us < u.1 else pickRatBetween ls us ≤ u.1) := by
  cases ls with
  | nil => cases us with
    | nil => simp
    | cons u₀ us =>
      obtain ⟨_, h0, hm⟩ := foldMin_spec u₀ us; refine ⟨by simp, fun u hu ↦ ?_⟩
      have hle := (List.mem_cons.mp hu).elim (fun e ↦ e ▸ h0) (hm u)
      dsimp only [pickRatBetween]; cases u.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        linarith
  | cons l₀ ls => cases us with
    | nil =>
      obtain ⟨_, h0, hm⟩ := foldMax_spec l₀ ls; refine ⟨fun l hl ↦ ?_, by simp⟩
      have hle := (List.mem_cons.mp hl).elim (fun e ↦ e ▸ h0) (hm l)
      dsimp only [pickRatBetween]; cases l.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        linarith
    | cons u₀ us =>
      obtain ⟨hlm, hl0, hlrest⟩ := foldMax_spec l₀ ls
      obtain ⟨hum, hu0, hurest⟩ := foldMin_spec u₀ us
      have hl_le (l : ℚ × Bool) (hl : l ∈ l₀ :: ls) :=
        (List.mem_cons.mp hl).elim (fun e ↦ e ▸ hl0) (hlrest l)
      have hu_ge (u : ℚ × Bool) (hu : u ∈ u₀ :: us) :=
        (List.mem_cons.mp hu).elim (fun e ↦ e ▸ hu0) (hurest u)
      have hLU : (foldMax l₀ ls).1 ≤ (foldMin u₀ us).1 := by
        have hc := h _ hlm _ hum
        cases h1 : (foldMax l₀ ls).2 <;> cases h2 : (foldMin u₀ us).2 <;>
          simp only [h1, h2, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte] at hc <;>
          first | exact hc | exact hc.le
      dsimp only [pickRatBetween]; split_ifs with hlt
      · refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
        · cases l.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [hl_le l hl]
        · cases u.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [hu_ge u hu]
      · have hEq : (foldMax l₀ ls).1 = (foldMin u₀ us).1 := le_antisymm hLU (le_of_not_gt hlt)
        refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
        · cases hl2 : l.2
          · simpa using hl_le l hl
          · have hc := h l hl _ hum; simp only [hl2, Bool.true_or, ↓reduceIte] at hc
            simpa [hEq] using hc
        · cases hu2 : u.2
          · simpa [hEq] using hu_ge u hu
          · have hc := h _ hlm u hu; simp only [hu2, Bool.or_true, ↓reduceIte] at hc
            simpa using hc

private lemma holds_of_div {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {a x y : F} (ha : 0 < a) (s : Bool)
    (h : if s then (0 : F) < x + y / a else 0 ≤ x + y / a) :
    if s then 0 < a * x + y else 0 ≤ a * x + y := by
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  · have hm := mul_le_mul_of_nonneg_left h ha.le
    rwa [mul_zero, mul_add, mul_div_cancel₀ _ ha.ne'] at hm
  · have hm := mul_pos ha h; rwa [mul_add, mul_div_cancel₀ _ ha.ne'] at hm

private lemma div_of_holds {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {a x y : F} (ha : 0 < a) (s : Bool)
    (h : if s then (0 : F) < a * x + y else 0 ≤ a * x + y) :
    if s then 0 < x + y / a else 0 ≤ x + y / a := by
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  · have hd := div_nonneg h ha.le; rwa [add_div, mul_div_cancel_left₀ _ ha.ne'] at hd
  · have hd := div_pos h ha; rwa [add_div, mul_div_cancel_left₀ _ ha.ne'] at hd

private lemma fmSat_sound :
    ∀ {n : ℕ} (cs : List (ℚ × List ℚ × Bool)),
      fmSat n cs = true → ∃ q : Fin n → ℚ, ∀ c ∈ cs, cHolds (RingHom.id ℚ) c q
  | 0, cs, h => ⟨Fin.elim0, fun c hc ↦ by
    have hall := List.all_eq_true.mp h c hc
    dsimp only [cHolds, evalAffine]; rw [Fin.sum_univ_zero, add_zero]
    cases hs : c.2.2 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at hall ⊢ <;>
      exact of_decide_eq_true hall⟩
  | m + 1, cs, h => by
    obtain ⟨q', hq'⟩ := fmSat_sound (fmProj cs) h
    let lows := cs.filterMap fun (k, as, s) ↦
      let a := head0 as; if 0 < a then some (rDivPos k a, (tail0 as).map (rDivPos · a), s) else none
    let highs := cs.filterMap fun (k, as, s) ↦
      let a := head0 as
      if a < 0 then some (rDivPos k (-a), (tail0 as).map (rDivPos · (-a)), s) else none
    let ls := lows.map fun (kl, tl, sl) ↦ (-evalAffine (RingHom.id ℚ) kl tl q', sl)
    let us := highs.map fun (ku, tu, su) ↦ (evalAffine (RingHom.id ℚ) ku tu q', su)
    have hcompat : ∀ l ∈ ls, ∀ u ∈ us, if l.2 || u.2 then l.1 < u.1 else l.1 ≤ u.1 := by
      intro l hl u hu
      obtain ⟨⟨kl, tl, sl⟩, hlm, rfl⟩ := List.mem_map.mp hl
      obtain ⟨⟨ku, tu, su⟩, hum, rfl⟩ := List.mem_map.mp hu
      have hsat := hq' _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_, hlm, List.mem_map.mpr ⟨_, hum, rfl⟩⟩))
      dsimp only [cHolds] at hsat; rw [evalAffine_zipAddR] at hsat
      cases hst : (sl || su) <;> simp only [hst, ↓reduceIte, Bool.false_eq_true] at hsat ⊢ <;>
        linarith
    obtain ⟨hlo, hhi⟩ := pickRatBetween_spec ls us hcompat
    refine ⟨Fin.cons (pickRatBetween ls us) q', fun ⟨k, as, s⟩ hc ↦ ?_⟩
    dsimp only [cHolds]; rw [evalAffine_cons]; simp only [RingHom.id_apply]
    rcases lt_trichotomy (head0 as) 0 with ha | ha | ha
    · have hu := hhi _ (List.mem_map.mpr
        ⟨(rDivPos k (-head0 as), (tail0 as).map (rDivPos · (-head0 as)), s),
          List.mem_filterMap.mpr ⟨(k, as, s), hc, by dsimp only; simp [ha]⟩, rfl⟩)
      have hpos : 0 < -head0 as := neg_pos.mpr ha
      dsimp only at hu; rw [evalAffine_map_divPos _ k (tail0 as) hpos q', RingHom.id_apply] at hu
      have hu' : if s then 0 < -pickRatBetween ls us +
          evalAffine (RingHom.id ℚ) k (tail0 as) q' / (-head0 as)
        else 0 ≤ -pickRatBetween ls us +
          evalAffine (RingHom.id ℚ) k (tail0 as) q' / (-head0 as) := by
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu ⊢ <;> linarith
      simpa [neg_mul] using holds_of_div hpos s hu'
    · have hz := hq' (k, tail0 as, s) (List.mem_append_left _
        (List.mem_filterMap.mpr ⟨(k, as, s), hc, by dsimp only; simp [ha]⟩))
      dsimp only [cHolds] at hz; rw [ha, zero_mul, zero_add]; exact hz
    · have hl := hlo _ (List.mem_map.mpr
        ⟨(rDivPos k (head0 as), (tail0 as).map (rDivPos · (head0 as)), s),
          List.mem_filterMap.mpr ⟨(k, as, s), hc, by dsimp only; simp [ha]⟩, rfl⟩)
      dsimp only at hl; rw [evalAffine_map_divPos _ k (tail0 as) ha q', RingHom.id_apply] at hl
      have hl' : if s then 0 < pickRatBetween ls us +
          evalAffine (RingHom.id ℚ) k (tail0 as) q' / head0 as
        else 0 ≤ pickRatBetween ls us +
          evalAffine (RingHom.id ℚ) k (tail0 as) q' / head0 as := by
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;> linarith
      exact holds_of_div ha s hl'

private lemma fmSat_complete :
    ∀ {n : ℕ} (cs : List (ℚ × List ℚ × Bool)),
      (∃ x : Fin n → ℝ, ∀ c ∈ cs, cHolds (Rat.castHom ℝ) c x) → fmSat n cs = true
  | 0, cs, ⟨x, hx⟩ => by
    rw [fmSat, List.all_eq_true]; intro c hc
    have hsat := hx c hc
    dsimp only [cHolds, evalAffine] at hsat; rw [Fin.sum_univ_zero, add_zero] at hsat
    cases hs : c.2.2 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at hsat ⊢ <;>
      exact decide_eq_true (by simpa using hsat)
  | m + 1, cs, ⟨x, hx⟩ => by
    refine fmSat_complete (fmProj cs) ⟨fun i ↦ x i.succ, fun c hc ↦ ?_⟩
    have hcons : Fin.cons (x 0) (fun i : Fin m ↦ x i.succ) = x := by
      ext i; cases i using Fin.cases <;> rfl
    rcases List.mem_append.mp hc with hzero | hpair
    · obtain ⟨⟨k, as, s⟩, hmem, hsome⟩ := List.mem_filterMap.mp hzero
      dsimp only at hsome; split_ifs at hsome with ha; obtain rfl := Option.some.inj hsome
      have hsat := hx (k, as, s) hmem; dsimp only [cHolds] at hsat ⊢
      rwa [← hcons, evalAffine_cons, beq_iff_eq.mp ha, map_zero, zero_mul, zero_add] at hsat
    · obtain ⟨⟨kl, tl, sl⟩, hlm, hmap⟩ := List.mem_flatMap.mp hpair
      obtain ⟨⟨ku, tu, su⟩, hum, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨⟨k₁, as₁, s₁⟩, hm₁, hs₁⟩ := List.mem_filterMap.mp hlm
      obtain ⟨⟨k₂, as₂, s₂⟩, hm₂, hs₂⟩ := List.mem_filterMap.mp hum
      dsimp only at hs₁ hs₂; split_ifs at hs₁ with ha₁; split_ifs at hs₂ with ha₂
      rcases Prod.mk.inj (Option.some.inj hs₁) with ⟨rfl, rfl, rfl⟩
      rcases Prod.mk.inj (Option.some.inj hs₂) with ⟨rfl, rfl, rfl⟩
      have hsat₁ := hx _ hm₁; have hsat₂ := hx _ hm₂
      dsimp only [cHolds] at hsat₁ hsat₂ ⊢; rw [← hcons, evalAffine_cons] at hsat₁ hsat₂
      have hlo := div_of_holds (Rat.cast_pos.mpr ha₁) sl hsat₁
      have hsat₂' : if su then 0 < -(Rat.castHom ℝ (head0 as₂)) * (-x 0) +
          evalAffine (Rat.castHom ℝ) k₂ (tail0 as₂) (fun i ↦ x i.succ)
        else 0 ≤ -(Rat.castHom ℝ (head0 as₂)) * (-x 0) +
          evalAffine (Rat.castHom ℝ) k₂ (tail0 as₂) (fun i ↦ x i.succ) := by
        simpa [neg_mul] using hsat₂
      have hhi := div_of_holds (neg_pos.mpr (Rat.cast_lt_zero.mpr ha₂)) su hsat₂'
      rw [evalAffine_zipAddR, evalAffine_map_divPos _ _ _ ha₁,
        evalAffine_map_divPos _ _ _ (neg_pos.mpr ha₂), map_neg]
      simp only [Rat.coe_castHom] at hlo hhi ⊢
      cases h1 : sl <;> cases h2 : su <;> simp only [h1, h2, Bool.or_false, Bool.or_true,
        ↓reduceIte, Bool.false_eq_true] at hlo hhi ⊢ <;> linarith

private lemma cubeBounds_iff :
    ∀ {n : ℕ} (x : Fin n → ℝ),
      (∀ c ∈ cubeBounds n, cHolds (Rat.castHom ℝ) c x) ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1
  | 0, _ => by simp [cubeBounds]
  | m + 1, x => by
    have hcons : Fin.cons (x 0) (fun i : Fin m ↦ x i.succ) = x := by
      ext i; cases i using Fin.cases <;> rfl
    have h0 : cHolds (Rat.castHom ℝ) (0, [1], false) x ↔ 0 ≤ x 0 := by
      simp [cHolds, evalAffine, Fin.sum_univ_succ]
    have h1 : cHolds (Rat.castHom ℝ) (1, [-1], false) x ↔ x 0 ≤ 1 := by
      simp [cHolds, evalAffine, Fin.sum_univ_succ]
    have ih := cubeBounds_iff (fun i : Fin m ↦ x i.succ)
    refine ⟨fun hall i ↦ ?_, fun hx c hc ↦ ?_⟩
    · cases i using Fin.cases with
      | zero => exact ⟨h0.mp (hall _ List.mem_cons_self),
          h1.mp (hall _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      | succ i =>
        refine ih.mp (fun c hc ↦ ?_) i
        have hm := hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨c, hc, rfl⟩)))
        dsimp only [cHolds] at hm ⊢
        rwa [← hcons, evalAffine_cons, head0, tail0, map_zero, zero_mul, zero_add] at hm
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact h0.mpr (hx 0).1
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact h1.mpr (hx 0).2
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          have hsub := ih.mpr (fun i ↦ hx i.succ) c' hc'; dsimp only [cHolds] at hsub ⊢
          rwa [← hcons, evalAffine_cons, head0, tail0, map_zero, zero_mul, zero_add]
private lemma evalBranches_sound {n : ℕ} (t : MVTerm (Fin n)) (x : Fin n → unitInterval) :
    ∀ p ∈ evalBranches t, (∀ c ∈ p.2, cHolds (Rat.castHom ℝ) c (fun i ↦ (x i : ℝ))) →
      ((t.eval x : unitInterval) : ℝ) =
        evalAffine (Rat.castHom ℝ) p.1.1 p.1.2 (fun i ↦ (x i : ℝ)) := by
  induction t with
  | var i =>
    intro p hp _; rcases List.mem_singleton.mp hp with rfl
    rw [evalAffine, map_zero, zero_add]; simp_rw [getD_basisList]
    rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [Fin.val_ne_of_ne]
  | zero =>
    intro p hp _; rcases List.mem_singleton.mp hp with rfl
    rw [evalAffine, map_zero, zero_add, MVTerm.eval_zero, coe_mvZero_icc]; simp_rw [getD_nil]; simp
  | neg a ih =>
    intro p hp hcs; obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hp
    rw [MVTerm.eval_neg, coe_mvNeg_icc, ih pa hpa hcs, evalAffine_map_neg, map_one]
  | add a b iha ihb =>
    intro p hp hcs
    obtain ⟨⟨ea, csa⟩, hpa, hp1⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨eb, csb⟩, hpb, hp2⟩ := List.mem_flatMap.mp hp1
    rcases List.mem_cons.mp hp2 with rfl | hp3
    · have ha := iha _ hpa fun c hc ↦ hcs c (List.mem_cons_of_mem _ (List.mem_append_left _ hc))
      have hb := ihb _ hpb fun c hc ↦ hcs c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
      have hself := hcs _ List.mem_cons_self; dsimp only [cHolds] at hself
      rw [evalAffine_map_neg, evalAffine_zipAddR, map_one, sub_nonneg, ← ha, ← hb] at hself
      rw [MVTerm.eval_add, coe_mvAdd_icc, inf_eq_left.mpr hself, evalAffine_zipAddR, ha, hb]
    · rcases List.mem_singleton.mp hp3 with rfl
      have ha := iha _ hpa fun c hc ↦ hcs c (List.mem_cons_of_mem _ (List.mem_append_left _ hc))
      have hb := ihb _ hpb fun c hc ↦ hcs c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
      have hself := hcs _ List.mem_cons_self; dsimp only [cHolds] at hself
      rw [evalAffine_sub_one, evalAffine_zipAddR, sub_nonneg, ← ha, ← hb] at hself
      rw [MVTerm.eval_add, coe_mvAdd_icc, inf_eq_right.mpr hself, evalAffine, map_one]
      simp_rw [getD_nil]; simp
private lemma evalBranches_complete {n : ℕ} (t : MVTerm (Fin n)) (x : Fin n → unitInterval) :
    ∃ p ∈ evalBranches t, ∀ c ∈ p.2, cHolds (Rat.castHom ℝ) c (fun i ↦ (x i : ℝ)) := by
  induction t with
  | var _ | zero => exact ⟨_, List.mem_singleton.mpr rfl, by simp⟩
  | neg _ ih => obtain ⟨pa, hpa, hcs⟩ := ih; exact ⟨_, List.mem_map.mpr ⟨pa, hpa, rfl⟩, hcs⟩
  | add a b iha ihb =>
    obtain ⟨⟨ea, csa⟩, hpa, hcsa⟩ := iha; obtain ⟨⟨eb, csb⟩, hpb, hcsb⟩ := ihb
    have ha := evalBranches_sound a x (ea, csa) hpa hcsa
    have hb := evalBranches_sound b x (eb, csb) hpb hcsb
    rcases le_total (((a.eval x : unitInterval) : ℝ) + ((b.eval x : unitInterval) : ℝ)) 1 with
      hle | hge
    · refine ⟨_, List.mem_flatMap.mpr ⟨(ea, csa), hpa, List.mem_flatMap.mpr ⟨(eb, csb), hpb,
        List.mem_cons_self⟩⟩, fun c hc ↦ (List.mem_cons.mp hc).elim (fun heq ↦ ?_)
        (fun hm ↦ (List.mem_append.mp hm).elim (hcsa c) (hcsb c))⟩
      rw [heq]; dsimp only [cHolds]
      rw [evalAffine_map_neg, evalAffine_zipAddR, map_one, ← ha, ← hb]; exact sub_nonneg.mpr hle
    · refine ⟨_, List.mem_flatMap.mpr ⟨(ea, csa), hpa, List.mem_flatMap.mpr ⟨(eb, csb), hpb,
        List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩⟩, fun c hc ↦ (List.mem_cons.mp hc).elim
        (fun heq ↦ ?_) (fun hm ↦ (List.mem_append.mp hm).elim (hcsa c) (hcsb c))⟩
      rw [heq]; dsimp only [cHolds]; rw [evalAffine_sub_one, evalAffine_zipAddR, ← ha, ← hb]
      exact sub_nonneg.mpr hge
private lemma ctxBranches_sound {n : ℕ} (ctx : List (MVTerm (Fin n))) (x : Fin n → unitInterval)
    {cs : List (ℚ × List ℚ × Bool)} (hmem : cs ∈ ctxBranches ctx)
    (hcs : ∀ c ∈ cs, cHolds (Rat.castHom ℝ) c (fun i ↦ (x i : ℝ))) :
    ∀ ψ ∈ ctx, ψ.eval x = MVAlgebra.mvOne := by
  induction ctx generalizing cs with
  | nil => intro ψ hψ; simp at hψ
  | cons ψ rest ih =>
    obtain ⟨⟨e, csψ⟩, he, hmap⟩ := List.mem_flatMap.mp hmem
    obtain ⟨cs', hcs', rfl⟩ := List.mem_map.mp hmap
    intro γ hγ; rcases List.mem_cons.mp hγ with rfl | hrest
    · have hψ := evalBranches_sound γ x (e, csψ) he fun c hc ↦
        hcs c (List.mem_cons_of_mem _ (List.mem_append_left _ hc))
      have hge := hcs _ List.mem_cons_self; dsimp only [cHolds] at hge
      rw [evalAffine_sub_one, ← hψ, sub_nonneg] at hge
      simp only [Bool.false_eq_true, ↓reduceIte] at hge
      exact Subtype.ext ((le_antisymm (γ.eval x).property.2 hge).trans coe_mvOne_icc.symm)
    · exact ih hcs' (fun c hc ↦ hcs c (List.mem_cons_of_mem _ (List.mem_append_right _ hc)))
        γ hrest
private lemma ctxBranches_complete {n : ℕ} (ctx : List (MVTerm (Fin n))) (x : Fin n → unitInterval)
    (hx : ∀ ψ ∈ ctx, ψ.eval x = MVAlgebra.mvOne) :
    ∃ cs ∈ ctxBranches ctx, ∀ c ∈ cs, cHolds (Rat.castHom ℝ) c (fun i ↦ (x i : ℝ)) := by
  induction ctx with
  | nil => exact ⟨[], List.mem_singleton.mpr rfl, by simp⟩
  | cons ψ rest ih =>
    obtain ⟨⟨e, csψ⟩, he, hcsψ⟩ := evalBranches_complete ψ x
    obtain ⟨cs', hcs', hrest⟩ := ih fun γ hγ ↦ hx γ (List.mem_cons_of_mem _ hγ)
    refine ⟨_, List.mem_flatMap.mpr ⟨(e, csψ), he, List.mem_map.mpr ⟨cs', hcs', rfl⟩⟩,
      fun c hc ↦ (List.mem_cons.mp hc).elim (fun heq ↦ ?_)
      (fun hm ↦ (List.mem_append.mp hm).elim (hcsψ c) (hrest c))⟩
    rw [heq]; dsimp only [cHolds]; have hψ := evalBranches_sound ψ x (e, csψ) he hcsψ
    rw [evalAffine_sub_one, ← hψ, hx ψ List.mem_cons_self, coe_mvOne_icc, sub_self]; simp
/-- **Soundness and completeness of `decideLukDerivable`**:
`decideLukDerivable ctx φ = true` if and only if `{ψ | ψ ∈ ctx} ⊢ φ`. -/
theorem decideLukDerivable_eq_true_iff {n : ℕ} (ctx : List (MVTerm (Fin n)))
    (φ : MVTerm (Fin n)) : decideLukDerivable ctx φ = true ↔ Derivable {ψ | ψ ∈ ctx} φ := by
  have hset : ({ψ | ψ ∈ ctx} : Set (MVTerm (Fin n))) = ↑ctx.toFinset := by ext ψ; simp
  rw [hset, derivable_finset_iff_forall_eval_eq_one]
  have hsem : (∀ x : Fin n → unitInterval, (∀ ψ ∈ ctx.toFinset, ψ.eval x = MVAlgebra.mvOne) →
      φ.eval x = MVAlgebra.mvOne) ↔ ¬ ∃ x : Fin n → unitInterval,
        (∀ ψ ∈ ctx, ψ.eval x = MVAlgebra.mvOne) ∧ φ.eval x ≠ MVAlgebra.mvOne := by
    simp only [List.mem_toFinset, not_exists, not_and, not_not]
  have hdec : decideLukDerivable ctx φ = true ↔
      ¬ ∃ csCtx ∈ ctxBranches ctx, ∃ p ∈ evalBranches φ,
        fmSat n (cubeBounds n ++ csCtx ++ (rSub 1 p.1.1, p.1.2.map (-·), true) :: p.2) = true := by
    rw [decideLukDerivable_def, List.all_eq_true]
    simp only [List.all_eq_true, Bool.not_eq_true', not_exists, not_and, Bool.not_eq_true]
  rw [hsem, hdec, not_iff_not]; constructor
  · rintro ⟨csCtx, hc, ⟨ePhi, csPhi⟩, hp, hsat⟩
    obtain ⟨q, hq⟩ := fmSat_sound _ hsat
    have hxr : ∀ c ∈ cubeBounds n ++ csCtx ++ (rSub 1 ePhi.1, ePhi.2.map (-·), true) :: csPhi,
        cHolds (Rat.castHom ℝ) c (fun i ↦ (q i : ℝ)) := fun c hm ↦ cHolds_cast (hq c hm)
    have hcb : ∀ i : Fin n, 0 ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ 1 :=
      (cubeBounds_iff _).mp fun c hc ↦ hxr c (List.mem_append_left _ (List.mem_append_left _ hc))
    let x : Fin n → unitInterval := fun i ↦ ⟨(q i : ℝ), (hcb i).1, (hcb i).2⟩
    have hphi_eq := evalBranches_sound φ x (ePhi, csPhi) hp fun c hcm ↦
      hxr c (List.mem_append_right _ (List.mem_cons_of_mem _ hcm))
    have hlt := hxr _ (List.mem_append_right _ List.mem_cons_self)
    dsimp only [cHolds] at hlt; rw [evalAffine_map_neg, map_one, ← hphi_eq, sub_pos] at hlt
    exact ⟨x, ctxBranches_sound ctx x hc fun c hm ↦
      hxr c (List.mem_append_left _ (List.mem_append_right _ hm)),
      fun heq ↦ by rw [heq, coe_mvOne_icc] at hlt; exact lt_irrefl 1 hlt⟩
  · rintro ⟨x, hctx, hne⟩
    obtain ⟨csCtx, hc, hcsCtx⟩ := ctxBranches_complete ctx x hctx
    obtain ⟨⟨ePhi, csPhi⟩, hp, hcsPhi⟩ := evalBranches_complete φ x
    refine ⟨csCtx, hc, (ePhi, csPhi), hp, fmSat_complete _ ⟨fun i ↦ (x i : ℝ), fun c hm ↦ ?_⟩⟩
    rcases List.mem_append.mp hm with hleft | hright
    · rcases List.mem_append.mp hleft with hcb | hctx_m
      · exact (cubeBounds_iff (fun i ↦ (x i : ℝ))).mpr (fun i ↦ (x i).property) c hcb
      · exact hcsCtx c hctx_m
    · rcases List.mem_cons.mp hright with rfl | hphi_m
      · dsimp only [cHolds]; have hphi_eq := evalBranches_sound φ x (ePhi, csPhi) hp hcsPhi
        rw [evalAffine_map_neg, map_one, ← hphi_eq, sub_pos]
        exact lt_of_le_of_ne (φ.eval x).property.2 fun heq ↦
          hne (Subtype.ext (heq.trans coe_mvOne_icc.symm))
      · exact hcsPhi c hphi_m
/-- **Soundness and completeness of `decideLukTheorem`**:
`decideLukTheorem φ = true` if and only if `IsTheorem φ`. -/
theorem decideLukTheorem_eq_true_iff {n : ℕ} (φ : MVTerm (Fin n)) :
    decideLukTheorem φ = true ↔ IsTheorem φ := by
  rw [decideLukTheorem_def, decideLukDerivable_eq_true_iff]
  have hnil : ({ψ | ψ ∈ ([] : List (MVTerm (Fin n)))} : Set (MVTerm (Fin n))) = ∅ := by
    ext ψ; simp
  rw [hnil, isTheorem_iff]
/-! ### Concrete Decision-Procedure Witnesses via `decide` -/
/-- Positive witness: `x → x` is a theorem of Łukasiewicz logic, proved via `decide`. -/
theorem isTheorem_imp_self_decide : IsTheorem (MVTerm.imp (.var (0 : Fin 1)) (.var 0)) := by
  rw [← decideLukTheorem_eq_true_iff]; decide
/-- Positive witness: double-negation elimination `¬¬x → x` is a theorem, proved via `decide`. -/
theorem isTheorem_neg_neg_imp_decide :
    IsTheorem (MVTerm.imp (.neg (.neg (.var (0 : Fin 1)))) (.var 0)) := by
  rw [← decideLukTheorem_eq_true_iff]; decide
/-- Negative witness: a bare propositional variable `x` is not a theorem, proved via `decide`. -/
theorem not_isTheorem_var_decide : ¬ IsTheorem (.var (0 : Fin 1)) := by
  rw [← decideLukTheorem_eq_true_iff]; decide
/-- Negative witness: `x ⊕ x → x` is not a theorem of Łukasiewicz logic, proved via `decide`. -/
theorem not_isTheorem_add_self_imp_decide :
    ¬ IsTheorem (MVTerm.imp (.add (.var (0 : Fin 1)) (.var 0)) (.var 0)) := by
  rw [← decideLukTheorem_eq_true_iff]; decide

end DecisionProcedure

end LukasiewiczLogic
