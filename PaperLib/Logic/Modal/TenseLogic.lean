module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Pairing
import Mathlib.Computability.Primrec.List

/-!
# Propositional Tense Logic, Kripke Semantics, Hilbert Systems, and Tabularity

This module develops foundational syntax, Kripke semantics, Hilbert proof theory, Gödel coding,
and tabularity for classical propositional tense logic (bimodal logic with future necessity
$\Box_0$ and past necessity $\Box_1$ over a relation $R$ and its converse $R^{-1}$), under
standard Lean axioms.

## Main declarations

- `TenseFormula`: universe-polymorphic tense formulas over `P` with primitive `var`, `bot`, `and`,
  `imp`, `box0`, `box1`, derived `neg`, `top`, `or`, `biimp`, `dia0`, `dia1`, `subst`, `map`, and
  `varFinset`.
- `TenseFormula.Satisfies`, `TenseFormula.FrameValid`, `TenseFormula.FrameValid.of_relIso`:
  Tarskian Kripke semantics, substitution invariance, and isomorphism invariance.
- `TenseFormula.IsPropTautology`, `TenseLogic.IsNormal`, `TenseLogic.isNormal_iff_hilbert`:
  semantic classical tautologies and Kalmár completeness equating `IsNormal` with the 11-axiom
  Hilbert system closed under MP, Nec0, Nec1, and uniform substitution.
- `TenseFormula.encode`, `TenseFormula.decode`, `TenseFormula.encode_injective`,
  `TenseFormula.instEncodable`, `TenseFormula.instPrimcodable`: pairing-based Gödel coding.
- `TenseLogic.Derives`, `TenseLogic.closure`, `TenseLogic.ktLogic`, `TenseLogic.frameLogic`,
  `TenseLogic.IsConsistent`, `TenseLogic.IsTabular`, `TenseLogic.isTabular_iff_exists_fin`,
  `TenseLogic.IsPretabular`: derivations, normal closure, tabularity, pretabularity, and concrete
  base-case frame witnesses.

## References

* Chagrov, A. & Shehtman, V. (1995), 'The undecidability of pretabularity in modal and tense
  logics' (Lemma 11) — cited only inline in TenseTabularity.lean docstring; missing full ##
  References entry and structured JSONL metadata.
* Chagrov, A. & Zakharyaschev, M. (1997), 'Modal Logic', Oxford University Press (or Blackburn,
  P., de Rijke, M., & Venema, Y., 2001, 'Modal Logic') — standard reference for minimal tense
  logic K_t, Kripke semantics, tabularity, and pretabularity missing from TenseLogic.lean and
  JSONL metadata.
* Juan P. Aguilera, Nick Bezhanishvili, Tenyo Takahashi, *The Cardinalities of Intervals of
  Equational Theories and Logics*, arXiv:2603.27203 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁ w₂

/-- Propositional tense formulas over a variable type `P`. -/
inductive TenseFormula (P : Type u) : Type u where
  /-- Propositional variable `p`. -/
  | var (p : P) : TenseFormula P
  /-- Falsum `⊥`. -/
  | bot : TenseFormula P
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : TenseFormula P) : TenseFormula P
  /-- Implication `φ → ψ`. -/
  | imp (φ ψ : TenseFormula P) : TenseFormula P
  /-- Future necessity `□₀ φ`. -/
  | box0 (φ : TenseFormula P) : TenseFormula P
  /-- Past necessity `□₁ φ`. -/
  | box1 (φ : TenseFormula P) : TenseFormula P
  deriving DecidableEq

namespace TenseFormula

variable {P : Type u} {Q : Type v} {R' : Type*} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-! ### Derived Connectives, Substitution, and Variable Support -/

/-- Classical negation `¬φ := φ → ⊥`. -/
def neg (φ : TenseFormula P) : TenseFormula P := φ.imp .bot

theorem neg_def : (neg : TenseFormula P → TenseFormula P) = fun φ ↦ φ.imp .bot := by rfl

theorem neg_eq (φ : TenseFormula P) : φ.neg = φ.imp .bot := by rfl

/-- Verum `⊤ := ¬⊥`. -/
def top : TenseFormula P := (.bot : TenseFormula P).neg

theorem top_def : (top : TenseFormula P) = (.bot : TenseFormula P).neg := by rfl

/-- Disjunction `φ ∨ ψ := ¬φ → ψ`. -/
def or (φ ψ : TenseFormula P) : TenseFormula P := φ.neg.imp ψ

theorem or_def :
    (or : TenseFormula P → TenseFormula P → TenseFormula P) = fun φ ψ ↦ φ.neg.imp ψ := by rfl

theorem or_eq (φ ψ : TenseFormula P) : φ.or ψ = φ.neg.imp ψ := by rfl

/-- Bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp (φ ψ : TenseFormula P) : TenseFormula P := (φ.imp ψ).and (ψ.imp φ)

theorem biimp_def : (biimp : TenseFormula P → TenseFormula P → TenseFormula P) =
    fun φ ψ ↦ (φ.imp ψ).and (ψ.imp φ) := by rfl

theorem biimp_eq (φ ψ : TenseFormula P) : φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Future possibility `◇₀ φ := ¬□₀ ¬φ`. -/
def dia0 (φ : TenseFormula P) : TenseFormula P := (box0 φ.neg).neg

theorem dia0_def :
    (dia0 : TenseFormula P → TenseFormula P) = fun φ ↦ (box0 φ.neg).neg := by rfl

theorem dia0_eq (φ : TenseFormula P) : φ.dia0 = (box0 φ.neg).neg := by rfl

/-- Past possibility `◇₁ φ := ¬□₁ ¬φ`. -/
def dia1 (φ : TenseFormula P) : TenseFormula P := (box1 φ.neg).neg

theorem dia1_def :
    (dia1 : TenseFormula P → TenseFormula P) = fun φ ↦ (box1 φ.neg).neg := by rfl

theorem dia1_eq (φ : TenseFormula P) : φ.dia1 = (box1 φ.neg).neg := by rfl

/-- Default tense formula `⊥`. -/
instance instInhabited (P : Type u) : Inhabited (TenseFormula P) := ⟨.bot⟩

/-- Falsum and verum are distinct tense formulas. -/
theorem bot_ne_top : (.bot : TenseFormula P) ≠ top := by
  rw [top_def, neg_eq]; rintro ⟨⟩

/-- The type of tense formulas over any variable type is nontrivial. -/
instance instNontrivial (P : Type u) : Nontrivial (TenseFormula P) :=
  ⟨⟨.bot, top, bot_ne_top⟩⟩

/-- Uniform substitution of `σ p` for each propositional variable `p`. -/
def subst (σ : P → TenseFormula Q) : TenseFormula P → TenseFormula Q
  | .var p => σ p
  | .bot => .bot
  | .and φ ψ => (subst σ φ).and (subst σ ψ)
  | .imp φ ψ => (subst σ φ).imp (subst σ ψ)
  | .box0 φ => .box0 (subst σ φ)
  | .box1 φ => .box1 (subst σ φ)

theorem subst_def (σ : P → TenseFormula Q) :
    subst σ = fun φ ↦ match φ with
      | .var p => σ p
      | .bot => .bot
      | .and ψ χ => (subst σ ψ).and (subst σ χ)
      | .imp ψ χ => (subst σ ψ).imp (subst σ χ)
      | .box0 ψ => .box0 (subst σ ψ)
      | .box1 ψ => .box1 (subst σ ψ) := by
  funext φ; cases φ <;> rfl

@[simp, grind =] theorem subst_var (σ : P → TenseFormula Q) (p : P) :
    (var p).subst σ = σ p := by rfl

@[simp, grind =] theorem subst_bot (σ : P → TenseFormula Q) :
    (.bot : TenseFormula P).subst σ = .bot := by rfl

@[simp, grind =] theorem subst_and (σ : P → TenseFormula Q) (φ ψ : TenseFormula P) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := by rfl

@[simp, grind =] theorem subst_imp (σ : P → TenseFormula Q) (φ ψ : TenseFormula P) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := by rfl

@[simp, grind =] theorem subst_box0 (σ : P → TenseFormula Q) (φ : TenseFormula P) :
    φ.box0.subst σ = (φ.subst σ).box0 := by rfl

@[simp, grind =] theorem subst_box1 (σ : P → TenseFormula Q) (φ : TenseFormula P) :
    φ.box1.subst σ = (φ.subst σ).box1 := by rfl

@[simp, grind =] theorem subst_neg (σ : P → TenseFormula Q) (φ : TenseFormula P) :
    φ.neg.subst σ = (φ.subst σ).neg := by rfl

@[simp, grind =] theorem subst_top (σ : P → TenseFormula Q) :
    (top : TenseFormula P).subst σ = top := by rfl

@[simp, grind =] theorem subst_or (σ : P → TenseFormula Q) (φ ψ : TenseFormula P) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := by rfl

@[simp, grind =] theorem subst_biimp (σ : P → TenseFormula Q) (φ ψ : TenseFormula P) :
    (φ.biimp ψ).subst σ = (φ.subst σ).biimp (ψ.subst σ) := by rfl

@[simp, grind =] theorem subst_dia0 (σ : P → TenseFormula Q) (φ : TenseFormula P) :
    φ.dia0.subst σ = (φ.subst σ).dia0 := by rfl

@[simp, grind =] theorem subst_dia1 (σ : P → TenseFormula Q) (φ : TenseFormula P) :
    φ.dia1.subst σ = (φ.subst σ).dia1 := by rfl

/-- Substituting `var` leaves every formula unchanged. -/
@[simp, grind =] theorem subst_var_id (φ : TenseFormula P) : φ.subst var = φ := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box0 _ ih | box1 _ ih => simp [ih]

/-- Composition of uniform substitutions. -/
theorem subst_comp (τ : Q → TenseFormula R') (σ : P → TenseFormula Q) (φ : TenseFormula P) :
    (φ.subst σ).subst τ = φ.subst (fun p ↦ (σ p).subst τ) := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box0 _ ih | box1 _ ih => simp [ih]

/-- Variable renaming along `f : P → Q`. -/
def map (f : P → Q) : TenseFormula P → TenseFormula Q := subst (var ∘ f)

theorem map_def (f : P → Q) : map f = subst (var ∘ f) := by rfl

@[simp, grind =] theorem map_apply (f : P → Q) (φ : TenseFormula P) :
    φ.map f = φ.subst (var ∘ f) := by rfl

/-- Finite set of propositional variables occurring in a tense formula. -/
def varFinset [DecidableEq P] : TenseFormula P → Finset P
  | .var p => {p}
  | .bot => ∅
  | .and φ ψ => varFinset φ ∪ varFinset ψ
  | .imp φ ψ => varFinset φ ∪ varFinset ψ
  | .box0 φ => varFinset φ
  | .box1 φ => varFinset φ

theorem varFinset_def [DecidableEq P] :
    (varFinset : TenseFormula P → Finset P) = fun φ ↦ match φ with
      | .var p => {p}
      | .bot => ∅
      | .and ψ χ => varFinset ψ ∪ varFinset χ
      | .imp ψ χ => varFinset ψ ∪ varFinset χ
      | .box0 ψ => varFinset ψ
      | .box1 ψ => varFinset ψ := by
  funext φ; cases φ <;> rfl

@[simp, grind =] theorem varFinset_var [DecidableEq P] (p : P) :
    (var p).varFinset = {p} := by rfl

@[simp, grind =] theorem varFinset_bot [DecidableEq P] :
    (.bot : TenseFormula P).varFinset = ∅ := by rfl

@[simp, grind =] theorem varFinset_and [DecidableEq P] (φ ψ : TenseFormula P) :
    (φ.and ψ).varFinset = φ.varFinset ∪ ψ.varFinset := by rfl

@[simp, grind =] theorem varFinset_imp [DecidableEq P] (φ ψ : TenseFormula P) :
    (φ.imp ψ).varFinset = φ.varFinset ∪ ψ.varFinset := by rfl

@[simp, grind =] theorem varFinset_box0 [DecidableEq P] (φ : TenseFormula P) :
    φ.box0.varFinset = φ.varFinset := by rfl

@[simp, grind =] theorem varFinset_box1 [DecidableEq P] (φ : TenseFormula P) :
    φ.box1.varFinset = φ.varFinset := by rfl

/-! ### Kripke Semantics -/

/-- Tarskian Kripke satisfaction at world `w` in `(W, R)` under valuation `V`, with `□₀` using `R`
and `□₁` using the converse `fun w u ↦ R u w`. -/
def Satisfies (R : W → W → Prop) (V : P → Set W) : W → TenseFormula P → Prop
  | w, .var p => w ∈ V p
  | _, .bot => False
  | w, .and φ ψ => Satisfies R V w φ ∧ Satisfies R V w ψ
  | w, .imp φ ψ => Satisfies R V w φ → Satisfies R V w ψ
  | w, .box0 φ => ∀ u, R w u → Satisfies R V u φ
  | w, .box1 φ => ∀ u, R u w → Satisfies R V u φ

theorem satisfies_def (R : W → W → Prop) (V : P → Set W) :
    Satisfies R V = fun w φ ↦ match φ with
      | .var p => w ∈ V p
      | .bot => False
      | .and ψ χ => Satisfies R V w ψ ∧ Satisfies R V w χ
      | .imp ψ χ => Satisfies R V w ψ → Satisfies R V w χ
      | .box0 ψ => ∀ u, R w u → Satisfies R V u ψ
      | .box1 ψ => ∀ u, R u w → Satisfies R V u ψ := by
  funext w φ; cases φ <;> rfl

@[simp, grind =] theorem satisfies_var (R : W → W → Prop) (V : P → Set W) (w : W) (p : P) :
    Satisfies R V w (.var p) ↔ w ∈ V p := by rfl

@[simp, grind =] theorem satisfies_bot (R : W → W → Prop) (V : P → Set W) (w : W) :
    Satisfies R V w .bot ↔ False := by rfl

@[simp, grind =] theorem satisfies_and (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ ψ : TenseFormula P) :
    Satisfies R V w (φ.and ψ) ↔ Satisfies R V w φ ∧ Satisfies R V w ψ := by rfl

@[simp, grind =] theorem satisfies_imp (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ ψ : TenseFormula P) :
    Satisfies R V w (φ.imp ψ) ↔ (Satisfies R V w φ → Satisfies R V w ψ) := by rfl

@[simp, grind =] theorem satisfies_box0 (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ : TenseFormula P) :
    Satisfies R V w φ.box0 ↔ ∀ u, R w u → Satisfies R V u φ := by rfl

@[simp, grind =] theorem satisfies_box1 (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ : TenseFormula P) :
    Satisfies R V w φ.box1 ↔ ∀ u, R u w → Satisfies R V u φ := by rfl

@[simp, grind =] theorem satisfies_neg (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ : TenseFormula P) : Satisfies R V w φ.neg ↔ ¬ Satisfies R V w φ := by rfl

@[simp, grind =] theorem satisfies_top (R : W → W → Prop) (V : P → Set W) (w : W) :
    Satisfies R V w top ↔ True := by simp [top_def, neg_eq]

@[simp, grind =] theorem satisfies_or (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ ψ : TenseFormula P) :
    Satisfies R V w (φ.or ψ) ↔ Satisfies R V w φ ∨ Satisfies R V w ψ := by
  rw [or_eq, satisfies_imp, satisfies_neg]
  exact ⟨fun h ↦ (Classical.em (Satisfies R V w φ)).imp id h,
    fun h hn ↦ h.elim (absurd · hn) id⟩

@[simp, grind =] theorem satisfies_biimp (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ ψ : TenseFormula P) :
    Satisfies R V w (φ.biimp ψ) ↔ (Satisfies R V w φ ↔ Satisfies R V w ψ) := by
  rw [biimp_eq, satisfies_and, satisfies_imp, satisfies_imp]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

@[simp, grind =] theorem satisfies_dia0 (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ : TenseFormula P) :
    Satisfies R V w φ.dia0 ↔ ∃ u, R w u ∧ Satisfies R V u φ := by
  rw [dia0_eq, satisfies_neg, satisfies_box0]; push Not; simp

@[simp, grind =] theorem satisfies_dia1 (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ : TenseFormula P) :
    Satisfies R V w φ.dia1 ↔ ∃ u, R u w ∧ Satisfies R V u φ := by
  rw [dia1_eq, satisfies_neg, satisfies_box1]; push Not; simp

/-- Satisfaction of `φ` depends only on the valuation on `φ.varFinset`. -/
theorem satisfies_congr [DecidableEq P] {R : W → W → Prop} {V₁ V₂ : P → Set W}
    {φ : TenseFormula P} (hV : ∀ p ∈ φ.varFinset, V₁ p = V₂ p) (w : W) :
    Satisfies R V₁ w φ ↔ Satisfies R V₂ w φ := by
  induction φ generalizing w with
  | var p => simp [hV p (by simp)]
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    simp only [satisfies_and]
    rw [ih₁ (fun p hp ↦ hV p (by simp [hp])), ih₂ (fun p hp ↦ hV p (by simp [hp]))]
  | imp _ _ ih₁ ih₂ =>
    simp only [satisfies_imp]
    rw [ih₁ (fun p hp ↦ hV p (by simp [hp])), ih₂ (fun p hp ↦ hV p (by simp [hp]))]
  | box0 _ ih =>
    simp only [satisfies_box0]
    exact forall₂_congr fun u _ ↦ ih (fun p hp ↦ hV p (by simpa using hp)) u
  | box1 _ ih =>
    simp only [satisfies_box1]
    exact forall₂_congr fun u _ ↦ ih (fun p hp ↦ hV p (by simpa using hp)) u

/-- Substitution lemma for Kripke satisfaction. -/
theorem satisfies_subst (R : W → W → Prop) (V : Q → Set W) (σ : P → TenseFormula Q)
    (w : W) (φ : TenseFormula P) :
    Satisfies R V w (φ.subst σ) ↔
      Satisfies R (fun p ↦ {u | Satisfies R V u (σ p)}) w φ := by
  induction φ generalizing w with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box0 _ ih => simp only [subst_box0, satisfies_box0]; exact forall₂_congr fun u _ ↦ ih u
  | box1 _ ih => simp only [subst_box1, satisfies_box1]; exact forall₂_congr fun u _ ↦ ih u

/-- Frame validity: `φ` holds at every world under every valuation on `(W, R)`. -/
def FrameValid (R : W → W → Prop) (φ : TenseFormula P) : Prop :=
  ∀ (V : P → Set W) (w : W), Satisfies R V w φ

theorem frameValid_def (R : W → W → Prop) :
    (FrameValid R : TenseFormula P → Prop) =
      fun φ ↦ ∀ (V : P → Set W) (w : W), Satisfies R V w φ := by rfl

@[grind =] theorem frameValid_iff (R : W → W → Prop) (φ : TenseFormula P) :
    FrameValid R φ ↔ ∀ (V : P → Set W) (w : W), Satisfies R V w φ := by rfl

/-- Frame validity is closed under uniform substitution. -/
theorem FrameValid.subst {R : W → W → Prop} {φ : TenseFormula P}
    (h : FrameValid R φ) (σ : P → TenseFormula Q) : FrameValid R (φ.subst σ) := by
  intro V w; rw [satisfies_subst]; exact h _ w

/-- Frame validity is closed under modus ponens. -/
theorem FrameValid.mp {R : W → W → Prop} {φ ψ : TenseFormula P}
    (h₁ : FrameValid R (φ.imp ψ)) (h₂ : FrameValid R φ) : FrameValid R ψ := by
  intro V w; exact h₁ V w (h₂ V w)

/-- Frame validity is closed under forward necessitation `□₀`. -/
theorem FrameValid.nec0 {R : W → W → Prop} {φ : TenseFormula P}
    (h : FrameValid R φ) : FrameValid R φ.box0 := by intro V _ u _; exact h V u

/-- Frame validity is closed under backward necessitation `□₁`. -/
theorem FrameValid.nec1 {R : W → W → Prop} {φ : TenseFormula P}
    (h : FrameValid R φ) : FrameValid R φ.box1 := by intro V _ u _; exact h V u

/-- Satisfaction is invariant under frame isomorphisms. -/
theorem satisfies_of_relIso {R₁ : W₁ → W₁ → Prop} {R₂ : W₂ → W₂ → Prop}
    (e : W₁ ≃ W₂) (he : ∀ x y, R₁ x y ↔ R₂ (e x) (e y))
    (V₂ : P → Set W₂) (w : W₁) (φ : TenseFormula P) :
    Satisfies R₁ (fun p ↦ e ⁻¹' V₂ p) w φ ↔ Satisfies R₂ V₂ (e w) φ := by
  induction φ generalizing w with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box0 _ ih =>
    simp only [satisfies_box0]
    refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ (ih u).mpr (h (e u) ((he w u).mp hu))⟩
    simpa using (ih (e.symm u)).mp (h (e.symm u) ((he w (e.symm u)).mpr (by simpa using hu)))
  | box1 _ ih =>
    simp only [satisfies_box1]
    refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ (ih u).mpr (h (e u) ((he u w).mp hu))⟩
    simpa using (ih (e.symm u)).mp (h (e.symm u) ((he (e.symm u) w).mpr (by simpa using hu)))

/-- Frame validity is invariant under frame isomorphisms. -/
theorem FrameValid.of_relIso {R₁ : W₁ → W₁ → Prop} {R₂ : W₂ → W₂ → Prop}
    (e : W₁ ≃ W₂) (he : ∀ x y, R₁ x y ↔ R₂ (e x) (e y)) (φ : TenseFormula P) :
    FrameValid R₁ φ ↔ FrameValid R₂ φ := by
  constructor
  · intro h V₂ w₂
    simpa using (satisfies_of_relIso e he V₂ (e.symm w₂) φ).mp
      (h (fun p ↦ e ⁻¹' V₂ p) (e.symm w₂))
  · intro h V₁ w₁
    have hV : (fun p ↦ e ⁻¹' (e.symm ⁻¹' V₁ p)) = V₁ := by funext p; ext x; simp
    have := (satisfies_of_relIso e he (fun p ↦ e.symm ⁻¹' V₁ p) w₁ φ).mpr
      (h (fun p ↦ e.symm ⁻¹' V₁ p) (e w₁))
    rwa [hV] at this

/-! ### Classical Propositional Tautologies and Fixed Tense Axioms -/

/-- Classical propositional tautology (treating modal subformulas as propositional atoms). -/
def IsPropTautology (φ : TenseFormula P) : Prop :=
  ∀ (v : TenseFormula P → Bool),
    v .bot = false →
    (∀ ψ χ, v (ψ.and χ) = (v ψ && v χ)) →
    (∀ ψ χ, v (ψ.imp χ) = (!v ψ || v χ)) →
    v φ = true

theorem isPropTautology_def :
    (IsPropTautology : TenseFormula P → Prop) =
      fun φ ↦ ∀ (v : TenseFormula P → Bool),
        v .bot = false →
        (∀ ψ χ, v (ψ.and χ) = (v ψ && v χ)) →
        (∀ ψ χ, v (ψ.imp χ) = (!v ψ || v χ)) → v φ = true := by rfl

@[grind =] theorem isPropTautology_iff (φ : TenseFormula P) :
    IsPropTautology φ ↔
      ∀ (v : TenseFormula P → Bool),
        v .bot = false →
        (∀ ψ χ, v (ψ.and χ) = (v ψ && v χ)) →
        (∀ ψ χ, v (ψ.imp χ) = (!v ψ || v χ)) → v φ = true := by rfl

/-- Every classical propositional tautology is valid on every Kripke frame. -/
theorem IsPropTautology.frameValid {R : W → W → Prop} {φ : TenseFormula P}
    (h : φ.IsPropTautology) : φ.FrameValid R := by
  classical
  intro V w
  let v : TenseFormula P → Bool := fun ψ ↦ decide (Satisfies R V w ψ)
  have hv := h v (by simp [v]) (fun _ _ ↦ by simp [v]) fun ψ χ ↦ by
    simp only [v, satisfies_imp]
    by_cases hψ : Satisfies R V w ψ <;> by_cases hχ : Satisfies R V w χ <;> simp [hψ, hχ]
  simpa [v] using hv

/-- Classical propositional tautologies are closed under uniform substitution. -/
theorem IsPropTautology.subst {φ : TenseFormula P} (h : φ.IsPropTautology)
    (σ : P → TenseFormula Q) : (φ.subst σ).IsPropTautology := by
  intro v hbot hand himp
  exact h (fun ψ ↦ v (ψ.subst σ)) (by simpa using hbot)
    (fun ψ χ ↦ by simpa using hand (ψ.subst σ) (χ.subst σ))
    (fun ψ χ ↦ by simpa using himp (ψ.subst σ) (χ.subst σ))

/-- Classical propositional tautologies are closed under modus ponens. -/
theorem IsPropTautology.mp {φ ψ : TenseFormula P}
    (h₁ : (φ.imp ψ).IsPropTautology) (h₂ : φ.IsPropTautology) : ψ.IsPropTautology := by
  intro v hbot hand himp
  have hi := h₁ v hbot hand himp
  rw [himp, h₂ v hbot hand himp] at hi; simpa using hi

/-- Hilbert axiom $K$: $p_0 \to (p_1 \to p_0)$. -/
def axiomK : TenseFormula ℕ := (var 0).imp ((var 1).imp (var 0))

theorem axiomK_def : axiomK = (var 0).imp ((var 1).imp (var 0)) := by rfl

/-- Hilbert axiom $S$: $(p_0 \to (p_1 \to p_2)) \to ((p_0 \to p_1) \to (p_0 \to p_2))$. -/
def axiomS : TenseFormula ℕ :=
  ((var 0).imp ((var 1).imp (var 2))).imp (((var 0).imp (var 1)).imp ((var 0).imp (var 2)))

theorem axiomS_def :
    axiomS = ((var 0).imp ((var 1).imp (var 2))).imp
      (((var 0).imp (var 1)).imp ((var 0).imp (var 2))) := by rfl

/-- Double-negation elimination axiom: $\neg\neg p_0 \to p_0$. -/
def axiomDNE : TenseFormula ℕ := (var 0).neg.neg.imp (var 0)

theorem axiomDNE_def : axiomDNE = (var 0).neg.neg.imp (var 0) := by rfl

/-- Ex falso quodlibet axiom: $\bot \to p_0$. -/
def axiomEFQ : TenseFormula ℕ := (.bot : TenseFormula ℕ).imp (var 0)

theorem axiomEFQ_def : axiomEFQ = (.bot : TenseFormula ℕ).imp (var 0) := by rfl

/-- Left conjunction elimination axiom: $(p_0 \land p_1) \to p_0$. -/
def axiomAnd1 : TenseFormula ℕ := ((var 0).and (var 1)).imp (var 0)

theorem axiomAnd1_def : axiomAnd1 = ((var 0).and (var 1)).imp (var 0) := by rfl

/-- Right conjunction elimination axiom: $(p_0 \land p_1) \to p_1$. -/
def axiomAnd2 : TenseFormula ℕ := ((var 0).and (var 1)).imp (var 1)

theorem axiomAnd2_def : axiomAnd2 = ((var 0).and (var 1)).imp (var 1) := by rfl

/-- Conjunction introduction axiom: $p_0 \to (p_1 \to (p_0 \land p_1))$. -/
def axiomAnd3 : TenseFormula ℕ := (var 0).imp ((var 1).imp ((var 0).and (var 1)))

theorem axiomAnd3_def : axiomAnd3 = (var 0).imp ((var 1).imp ((var 0).and (var 1))) := by rfl

/-- Future distribution axiom $K_0$: $\Box_0(p_0 \to p_1) \to (\Box_0 p_0 \to \Box_0 p_1)$. -/
def axiomK0 : TenseFormula ℕ :=
  (box0 ((var 0).imp (var 1))).imp ((box0 (var 0)).imp (box0 (var 1)))

theorem axiomK0_def :
    axiomK0 = (box0 ((var 0).imp (var 1))).imp ((box0 (var 0)).imp (box0 (var 1))) := by rfl

/-- Past distribution axiom $K_1$: $\Box_1(p_0 \to p_1) \to (\Box_1 p_0 \to \Box_1 p_1)$. -/
def axiomK1 : TenseFormula ℕ :=
  (box1 ((var 0).imp (var 1))).imp ((box1 (var 0)).imp (box1 (var 1)))

theorem axiomK1_def :
    axiomK1 = (box1 ((var 0).imp (var 1))).imp ((box1 (var 0)).imp (box1 (var 1))) := by rfl

/-- Forward-past interaction axiom $T_0$: $p_0 \to \Box_0 \Diamond_1 p_0$. -/
def axiomT0 : TenseFormula ℕ := (var 0).imp (box0 (dia1 (var 0)))

theorem axiomT0_def : axiomT0 = (var 0).imp (box0 (dia1 (var 0))) := by rfl

/-- Past-forward interaction axiom $T_1$: $p_0 \to \Box_1 \Diamond_0 p_0$. -/
def axiomT1 : TenseFormula ℕ := (var 0).imp (box1 (dia0 (var 0)))

theorem axiomT1_def : axiomT1 = (var 0).imp (box1 (dia0 (var 0))) := by rfl

theorem isPropTautology_axiomK : axiomK.IsPropTautology := by
  intro v _ _ himp; rw [axiomK_def]; simp only [himp]; cases v (var 0) <;> cases v (var 1) <;> rfl

theorem isPropTautology_axiomS : axiomS.IsPropTautology := by
  intro v _ _ himp; rw [axiomS_def]; simp only [himp]
  cases v (var 0) <;> cases v (var 1) <;> cases v (var 2) <;> rfl

theorem isPropTautology_axiomDNE : axiomDNE.IsPropTautology := by
  intro v hbot _ himp; rw [axiomDNE_def, neg_eq, neg_eq]; simp only [himp, hbot]
  cases v (var 0) <;> rfl

theorem isPropTautology_axiomEFQ : axiomEFQ.IsPropTautology := by
  intro v hbot _ himp; rw [axiomEFQ_def]; simp only [himp, hbot]; rfl

theorem isPropTautology_axiomAnd1 : axiomAnd1.IsPropTautology := by
  intro v _ hand himp; rw [axiomAnd1_def]; simp only [himp, hand]
  cases v (var 0) <;> cases v (var 1) <;> rfl

theorem isPropTautology_axiomAnd2 : axiomAnd2.IsPropTautology := by
  intro v _ hand himp; rw [axiomAnd2_def]; simp only [himp, hand]
  cases v (var 0) <;> cases v (var 1) <;> rfl

theorem isPropTautology_axiomAnd3 : axiomAnd3.IsPropTautology := by
  intro v _ hand himp; rw [axiomAnd3_def]; simp only [himp, hand]
  cases v (var 0) <;> cases v (var 1) <;> rfl

/-- Axiom $K_0$ is valid on every Kripke frame. -/
theorem FrameValid.axiomK0 (R : W → W → Prop) : FrameValid R axiomK0 := by
  rw [axiomK0_def]; intro V w h₁ h₂ u hu; exact h₁ u hu (h₂ u hu)

/-- Axiom $K_1$ is valid on every Kripke frame. -/
theorem FrameValid.axiomK1 (R : W → W → Prop) : FrameValid R axiomK1 := by
  rw [axiomK1_def]; intro V w h₁ h₂ u hu; exact h₁ u hu (h₂ u hu)

/-- Axiom $T_0$ is valid on every Kripke frame. -/
theorem FrameValid.axiomT0 (R : W → W → Prop) : FrameValid R axiomT0 := by
  rw [axiomT0_def]; intro V w hw u hu; rw [satisfies_dia1]; exact ⟨w, hu, hw⟩

/-- Axiom $T_1$ is valid on every Kripke frame. -/
theorem FrameValid.axiomT1 (R : W → W → Prop) : FrameValid R axiomT1 := by
  rw [axiomT1_def]; intro V w hw u hu; rw [satisfies_dia0]; exact ⟨w, hu, hw⟩

/-! ### Gödel Coding of `TenseFormula ℕ` -/

/-- Pairing-based Gödel encoding of tense formulas over `ℕ`. -/
def encode : TenseFormula ℕ → ℕ
  | .var p => Nat.pair 0 p
  | .bot => Nat.pair 1 0
  | .and φ ψ => Nat.pair 2 (Nat.pair (encode φ) (encode ψ))
  | .imp φ ψ => Nat.pair 3 (Nat.pair (encode φ) (encode ψ))
  | .box0 φ => Nat.pair 4 (encode φ)
  | .box1 φ => Nat.pair 5 (encode φ)

theorem encode_def :
    encode = fun φ ↦ match φ with
      | .var p => Nat.pair 0 p
      | .bot => Nat.pair 1 0
      | .and ψ χ => Nat.pair 2 (Nat.pair (encode ψ) (encode χ))
      | .imp ψ χ => Nat.pair 3 (Nat.pair (encode ψ) (encode χ))
      | .box0 ψ => Nat.pair 4 (encode ψ)
      | .box1 ψ => Nat.pair 5 (encode ψ) := by
  funext φ; cases φ <;> rfl

@[simp, grind =] theorem encode_var (p : ℕ) : encode (.var p) = Nat.pair 0 p := by rfl

@[simp, grind =] theorem encode_bot : encode (.bot : TenseFormula ℕ) = Nat.pair 1 0 := by rfl

@[simp, grind =] theorem encode_and (φ ψ : TenseFormula ℕ) :
    encode (φ.and ψ) = Nat.pair 2 (Nat.pair (encode φ) (encode ψ)) := by rfl

@[simp, grind =] theorem encode_imp (φ ψ : TenseFormula ℕ) :
    encode (φ.imp ψ) = Nat.pair 3 (Nat.pair (encode φ) (encode ψ)) := by rfl

@[simp, grind =] theorem encode_box0 (φ : TenseFormula ℕ) :
    encode φ.box0 = Nat.pair 4 (encode φ) := by rfl

@[simp, grind =] theorem encode_box1 (φ : TenseFormula ℕ) :
    encode φ.box1 = Nat.pair 5 (encode φ) := by rfl

private theorem snd_lt_of_fst_pos {n : ℕ} (h : 1 ≤ n.unpair.1) : n.unpair.2 < n := by
  have h1 := Nat.pair_unpair n
  have h2 : n.unpair.2 < Nat.pair n.unpair.1 n.unpair.2 := by
    rw [Nat.pair]
    split_ifs with hlt
    · have hb : 1 ≤ n.unpair.2 := le_trans h (le_of_lt hlt)
      have hsq : n.unpair.2 ≤ n.unpair.2 * n.unpair.2 := Nat.le_mul_self _
      omega
    · have hsq : 1 ≤ n.unpair.1 * n.unpair.1 := Nat.mul_pos h h
      omega
  rwa [h1] at h2

/-- Partial inverse of `TenseFormula.encode`. -/
def decode (n : ℕ) : Option (TenseFormula ℕ) :=
  if n.unpair.1 = 0 then some (.var n.unpair.2)
  else if n.unpair.1 = 1 then if n.unpair.2 = 0 then some .bot else none
  else if h2 : n.unpair.1 = 2 then
    have hm := snd_lt_of_fst_pos (by omega : 1 ≤ n.unpair.1)
    have _ := lt_of_le_of_lt (Nat.unpair_left_le _) hm
    have _ := lt_of_le_of_lt (Nat.unpair_right_le _) hm
    (decode n.unpair.2.unpair.1).bind fun φ ↦ (decode n.unpair.2.unpair.2).map (φ.and ·)
  else if h3 : n.unpair.1 = 3 then
    have hm := snd_lt_of_fst_pos (by omega : 1 ≤ n.unpair.1)
    have _ := lt_of_le_of_lt (Nat.unpair_left_le _) hm
    have _ := lt_of_le_of_lt (Nat.unpair_right_le _) hm
    (decode n.unpair.2.unpair.1).bind fun φ ↦ (decode n.unpair.2.unpair.2).map (φ.imp ·)
  else if h4 : n.unpair.1 = 4 then
    have _ := snd_lt_of_fst_pos (by omega : 1 ≤ n.unpair.1)
    (decode n.unpair.2).map .box0
  else if h5 : n.unpair.1 = 5 then
    have _ := snd_lt_of_fst_pos (by omega : 1 ≤ n.unpair.1)
    (decode n.unpair.2).map .box1
  else none
termination_by n

/-- Decoding reverses `TenseFormula.encode`. -/
@[simp, grind =] theorem decode_encode (φ : TenseFormula ℕ) : decode (encode φ) = some φ := by
  induction φ with
  | var _ => rw [encode_var, decode]; simp
  | bot => rw [encode_bot, decode]; simp
  | and _ _ ih₁ ih₂ => rw [encode_and, decode]; simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => rw [encode_imp, decode]; simp [ih₁, ih₂]
  | box0 _ ih => rw [encode_box0, decode]; simp [ih]
  | box1 _ ih => rw [encode_box1, decode]; simp [ih]

/-- The Gödel encoding `TenseFormula.encode` is injective. -/
theorem encode_injective : Function.Injective encode := fun φ ψ h ↦
  Option.some_injective _ (by rw [← decode_encode φ, h, decode_encode])

/-- Every decoded formula re-encodes to its input code. -/
theorem encode_of_decode_eq_some {n : ℕ} {φ : TenseFormula ℕ}
    (h : decode n = some φ) : encode φ = n := by
  induction n using Nat.strong_induction_on generalizing φ with
  | ind n ih =>
    rw [decode] at h
    by_cases h0 : n.unpair.1 = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq] at h
      subst h; rw [encode_var, ← h0, Nat.pair_unpair]
    · by_cases h1 : n.unpair.1 = 1
      · simp only [h1, Nat.one_ne_zero, ↓reduceIte] at h
        split_ifs at h with hm
        cases h; rw [encode_bot, ← h1, ← hm, Nat.pair_unpair]
      · by_cases h2 : n.unpair.1 = 2
        · simp only [h2, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte] at h
          have hm := snd_lt_of_fst_pos (by omega : 1 ≤ n.unpair.1)
          have hl := lt_of_le_of_lt (Nat.unpair_left_le _) hm
          have hr := lt_of_le_of_lt (Nat.unpair_right_le _) hm
          cases hd1 : decode n.unpair.2.unpair.1 <;>
            cases hd2 : decode n.unpair.2.unpair.2 <;>
            simp only [hd1, hd2, Option.bind_none, Option.bind_some, Option.map_none,
              Option.map_some, Option.some.injEq, reduceCtorEq] at h
          subst h; rw [encode_and, ih _ hl hd1, ih _ hr hd2, Nat.pair_unpair, ← h2, Nat.pair_unpair]
        · by_cases h3 : n.unpair.1 = 3
          · simp only [h3, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte] at h
            have hm := snd_lt_of_fst_pos (by omega : 1 ≤ n.unpair.1)
            have hl := lt_of_le_of_lt (Nat.unpair_left_le _) hm
            have hr := lt_of_le_of_lt (Nat.unpair_right_le _) hm
            cases hd1 : decode n.unpair.2.unpair.1 <;>
              cases hd2 : decode n.unpair.2.unpair.2 <;>
              simp only [hd1, hd2, Option.bind_none, Option.bind_some, Option.map_none,
                Option.map_some, Option.some.injEq, reduceCtorEq] at h
            subst h
            rw [encode_imp, ih _ hl hd1, ih _ hr hd2, Nat.pair_unpair, ← h3, Nat.pair_unpair]
          · by_cases h4 : n.unpair.1 = 4
            · simp only [h4, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte] at h
              have hm := snd_lt_of_fst_pos (by omega : 1 ≤ n.unpair.1)
              cases hd : decode n.unpair.2 <;>
                simp only [hd, Option.map_none, Option.map_some, Option.some.injEq,
                  reduceCtorEq] at h
              subst h; rw [encode_box0, ih _ hm hd, ← h4, Nat.pair_unpair]
            · by_cases h5 : n.unpair.1 = 5
              · simp only [h5, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte] at h
                have hm := snd_lt_of_fst_pos (by omega : 1 ≤ n.unpair.1)
                cases hd : decode n.unpair.2 <;>
                  simp only [hd, Option.map_none, Option.map_some, Option.some.injEq,
                    reduceCtorEq] at h
                subst h; rw [encode_box1, ih _ hm hd, ← h5, Nat.pair_unpair]
              · simp [h0, h1, h2, h3, h4, h5] at h

/-- Canonical `Encodable` instance on `TenseFormula ℕ` induced by `encode` and `decode`. -/
instance instEncodable : Encodable (TenseFormula ℕ) where
  encode := encode
  decode := decode
  encodek := decode_encode

private theorem isSome_decode_step (n : ℕ) :
    (decode n).isSome =
      if n.unpair.1 = 0 then true
      else if n.unpair.1 = 1 then decide (n.unpair.2 = 0)
      else if n.unpair.1 = 2 ∨ n.unpair.1 = 3 then
        (decode n.unpair.2.unpair.1).isSome && (decode n.unpair.2.unpair.2).isSome
      else if n.unpair.1 = 4 ∨ n.unpair.1 = 5 then (decode n.unpair.2).isSome
      else false := by
  conv_lhs => rw [decode]
  by_cases h0 : n.unpair.1 = 0
  · simp [h0]
  · by_cases h1 : n.unpair.1 = 1
    · by_cases hm : n.unpair.2 = 0 <;> simp [h1, hm]
    · by_cases h2 : n.unpair.1 = 2
      · simp only [h2, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte, true_or]
        cases decode n.unpair.2.unpair.1 <;> cases decode n.unpair.2.unpair.2 <;> rfl
      · by_cases h3 : n.unpair.1 = 3
        · simp only [h3, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte, or_true]
          cases decode n.unpair.2.unpair.1 <;> cases decode n.unpair.2.unpair.2 <;> rfl
        · by_cases h4 : n.unpair.1 = 4
          · simp only [h4, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte,
              or_self, true_or]
            cases decode n.unpair.2 <;> rfl
          · by_cases h5 : n.unpair.1 = 5
            · simp only [h5, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte,
                or_self, or_true]
              cases decode n.unpair.2 <;> rfl
            · simp [h0, h1, h2, h3, h4, h5]

private theorem primrec_isSome_decode : Primrec (fun n : ℕ ↦ (decode n).isSome) := by
  let g : Unit → List Bool → Option Bool := fun _ l ↦
    let k := l.length.unpair.1
    let m := l.length.unpair.2
    if k = 0 then some true
    else if k = 1 then some (if m = 0 then true else false)
    else if k = 2 ∨ k = 3 then
      some ((l[m.unpair.1]?.getD false) && (l[m.unpair.2]?.getD false))
    else if k = 4 ∨ k = 5 then some (l[m]?.getD false)
    else some false
  have hg : Primrec₂ g := by
    have hlen : Primrec (fun p : Unit × List Bool ↦ p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hk := Primrec.fst.comp (Primrec.unpair.comp hlen)
    have hm := Primrec.snd.comp (Primrec.unpair.comp hlen)
    have hm1 := Primrec.fst.comp (Primrec.unpair.comp hm)
    have hm2 := Primrec.snd.comp (Primrec.unpair.comp hm)
    have hget : ∀ (idx : Unit × List Bool → ℕ), Primrec idx →
        Primrec (fun p : Unit × List Bool ↦ (p.2[idx p]?).getD false) := fun idx hidx ↦
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hidx) (Primrec.const false)
    have hc0 := Primrec.eq.comp hk (Primrec.const 0)
    have hc1 := Primrec.eq.comp hk (Primrec.const 1)
    have hc23 := (Primrec.eq.comp hk (Primrec.const 2)).or (Primrec.eq.comp hk (Primrec.const 3))
    have hc45 := (Primrec.eq.comp hk (Primrec.const 4)).or (Primrec.eq.comp hk (Primrec.const 5))
    have hb1 := Primrec.ite (Primrec.eq.comp hm (Primrec.const 0))
      (Primrec.const true) (Primrec.const false)
    have hb23 := Primrec.and.comp (hget _ hm1) (hget _ hm2)
    exact Primrec.ite hc0 (Primrec.const (some true))
      (Primrec.ite hc1 (Primrec.option_some.comp hb1)
        (Primrec.ite hc23 (Primrec.option_some.comp hb23)
          (Primrec.ite hc45 (Primrec.option_some.comp (hget _ hm)) (Primrec.const (some false)))))
  have hrec := Primrec.nat_strong_rec (f := fun (_ : Unit) (n : ℕ) ↦ (decode n).isSome) hg
    fun _ n ↦ by
      simp only [g, List.length_map, List.length_range]
      rw [isSome_decode_step n]
      by_cases h0 : n.unpair.1 = 0
      · simp [h0]
      · by_cases h1 : n.unpair.1 = 1
        · by_cases hm0 : n.unpair.2 = 0 <;> simp [h1, hm0]
        · by_cases h23 : n.unpair.1 = 2 ∨ n.unpair.1 = 3
          · have hm := snd_lt_of_fst_pos (by omega : 1 ≤ n.unpair.1)
            have hl := lt_of_le_of_lt (Nat.unpair_left_le _) hm
            have hr := lt_of_le_of_lt (Nat.unpair_right_le _) hm
            simp [h0, h1, h23, hl, hr]
          · by_cases h45 : n.unpair.1 = 4 ∨ n.unpair.1 = 5
            · have hm := snd_lt_of_fst_pos (by omega : 1 ≤ n.unpair.1)
              simp [h0, h1, h23, h45, hm]
            · simp [h0, h1, h23, h45]
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- Canonical `Primcodable` instance on `TenseFormula ℕ`. -/
instance instPrimcodable : Primcodable (TenseFormula ℕ) where
  prim := by
    have hp : Primrec (fun n : ℕ ↦
        Encodable.encode (Encodable.decode (α := TenseFormula ℕ) n)) := by
      have heq : (fun n : ℕ ↦ Encodable.encode (Encodable.decode (α := TenseFormula ℕ) n)) =
          fun n ↦ if (decode n).isSome then n + 1 else 0 := by
        funext n; change Encodable.encode (decode n) = _
        cases hd : decode n with
        | none => simp [Encodable.encode]
        | some φ =>
          simp only [Option.isSome_some, ↓reduceIte]
          change encode φ + 1 = n + 1; rw [encode_of_decode_eq_some hd]
      rw [heq]
      exact Primrec.ite (Primrec.eq.comp primrec_isSome_decode (Primrec.const true))
        Primrec.succ (Primrec.const 0)
    exact Primrec.nat_iff.mp hp

end TenseFormula

namespace TenseLogic

open TenseFormula

/-! ### Kalmár Completeness for Classical Propositional Tautologies -/

private inductive PropDeriv (Γ : List (TenseFormula ℕ)) : TenseFormula ℕ → Prop where
  | hyp {φ : TenseFormula ℕ} : φ ∈ Γ → PropDeriv Γ φ
  | axK {φ ψ : TenseFormula ℕ} : PropDeriv Γ (φ.imp (ψ.imp φ))
  | axS {φ ψ χ : TenseFormula ℕ} :
      PropDeriv Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | axDNE {φ : TenseFormula ℕ} : PropDeriv Γ (φ.neg.neg.imp φ)
  | axEFQ {φ : TenseFormula ℕ} : PropDeriv Γ ((.bot : TenseFormula ℕ).imp φ)
  | axAnd1 {φ ψ : TenseFormula ℕ} : PropDeriv Γ ((φ.and ψ).imp φ)
  | axAnd2 {φ ψ : TenseFormula ℕ} : PropDeriv Γ ((φ.and ψ).imp ψ)
  | axAnd3 {φ ψ : TenseFormula ℕ} : PropDeriv Γ (φ.imp (ψ.imp (φ.and ψ)))
  | mp {φ ψ : TenseFormula ℕ} : PropDeriv Γ (φ.imp ψ) → PropDeriv Γ φ → PropDeriv Γ ψ

private theorem PropDeriv.mono {Γ Δ : List (TenseFormula ℕ)} {φ : TenseFormula ℕ}
    (hsub : ∀ x ∈ Γ, x ∈ Δ) (h : PropDeriv Γ φ) : PropDeriv Δ φ := by
  induction h with
  | hyp hx => exact .hyp (hsub _ hx)
  | axK => exact .axK | axS => exact .axS | axDNE => exact .axDNE | axEFQ => exact .axEFQ
  | axAnd1 => exact .axAnd1 | axAnd2 => exact .axAnd2 | axAnd3 => exact .axAnd3
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private theorem PropDeriv.id {Γ : List (TenseFormula ℕ)} (φ : TenseFormula ℕ) :
    PropDeriv Γ (φ.imp φ) := .mp (.mp .axS (.axK (ψ := φ.imp φ))) .axK

private theorem PropDeriv.deduction {Γ : List (TenseFormula ℕ)} {φ ψ : TenseFormula ℕ}
    (h : PropDeriv (φ :: Γ) ψ) : PropDeriv Γ (φ.imp ψ) := by
  induction h with
  | hyp hx =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .id _
    · exact .mp .axK (.hyp hx)
  | axK => exact .mp .axK .axK | axS => exact .mp .axK .axS
  | axDNE => exact .mp .axK .axDNE | axEFQ => exact .mp .axK .axEFQ
  | axAnd1 => exact .mp .axK .axAnd1 | axAnd2 => exact .mp .axK .axAnd2
  | axAnd3 => exact .mp .axK .axAnd3 | mp _ _ ih₁ ih₂ => exact .mp (.mp .axS ih₁) ih₂

private theorem PropDeriv.case_split {Γ : List (TenseFormula ℕ)} {φ ψ : TenseFormula ℕ}
    (h₁ : PropDeriv (φ :: Γ) ψ) (h₂ : PropDeriv (φ.neg :: Γ) ψ) : PropDeriv Γ ψ := by
  have h1' := h₁.deduction
  have h2' := h₂.deduction
  have hneg : PropDeriv (ψ.neg :: Γ) φ.neg := by
    rw [neg_eq]; apply PropDeriv.deduction
    have hψ : PropDeriv (φ :: ψ.neg :: Γ) ψ :=
      PropDeriv.mp (h1'.mono fun x hx ↦ by simp [hx]) (.hyp (by simp))
    have hψn : PropDeriv (φ :: ψ.neg :: Γ) (ψ.imp .bot) := by rw [← neg_eq]; exact .hyp (by simp)
    exact .mp hψn hψ
  have hbot : PropDeriv (ψ.neg :: Γ) .bot := by
    have hψn : PropDeriv (ψ.neg :: Γ) (ψ.imp .bot) := by rw [← neg_eq]; exact .hyp (by simp)
    exact .mp hψn (.mp (h2'.mono fun x hx ↦ by simp [hx]) hneg)
  have hnn : PropDeriv Γ ψ.neg.neg := by rw [neg_eq]; exact hbot.deduction
  exact .mp .axDNE hnn

private def propAtoms : TenseFormula ℕ → List (TenseFormula ℕ)
  | .var p => [.var p] | .bot => []
  | .and φ ψ => propAtoms φ ++ propAtoms ψ | .imp φ ψ => propAtoms φ ++ propAtoms ψ
  | .box0 φ => [.box0 φ] | .box1 φ => [.box1 φ]

private def evalBool (f : TenseFormula ℕ → Bool) : TenseFormula ℕ → Bool
  | .var p => f (.var p) | .bot => false
  | .and φ ψ => evalBool f φ && evalBool f ψ | .imp φ ψ => !evalBool f φ || evalBool f ψ
  | .box0 φ => f (.box0 φ) | .box1 φ => f (.box1 φ)

private def lit (v : TenseFormula ℕ → Bool) (φ : TenseFormula ℕ) : TenseFormula ℕ :=
  if v φ then φ else φ.neg

private theorem kalmar_eval (f : TenseFormula ℕ → Bool) {Γ : List (TenseFormula ℕ)}
    (φ : TenseFormula ℕ) (hΓ : ∀ a ∈ propAtoms φ, lit f a ∈ Γ) :
    PropDeriv Γ (lit (evalBool f) φ) := by
  induction φ with
  | var p =>
    have h := hΓ (var p) (by simp [propAtoms])
    change PropDeriv Γ (if f (var p) = true then var p else (var p).neg); exact .hyp h
  | bot =>
    change PropDeriv Γ (.bot : TenseFormula ℕ).neg
    rw [neg_eq]; exact PropDeriv.id (.bot : TenseFormula ℕ)
  | and ψ χ ih₁ ih₂ =>
    have h₁ := ih₁ fun a ha ↦ hΓ a (by simp [propAtoms, ha])
    have h₂ := ih₂ fun a ha ↦ hΓ a (by simp [propAtoms, ha])
    cases hψ : evalBool f ψ <;> cases hχ : evalBool f χ <;>
      simp only [lit, evalBool, hψ, hχ, Bool.and_true, Bool.and_false,
        ↓reduceIte, Bool.false_eq_true] at h₁ h₂ ⊢
    · rw [neg_eq]; apply PropDeriv.deduction
      have h1' : PropDeriv (ψ.and χ :: Γ) (ψ.imp .bot) := by
        rw [← neg_eq]; exact h₁.mono fun x hx ↦ by simp [hx]
      exact .mp h1' (.mp (.axAnd1 (φ := ψ) (ψ := χ)) (.hyp (by simp)))
    · rw [neg_eq]; apply PropDeriv.deduction
      have h1' : PropDeriv (ψ.and χ :: Γ) (ψ.imp .bot) := by
        rw [← neg_eq]; exact h₁.mono fun x hx ↦ by simp [hx]
      exact .mp h1' (.mp (.axAnd1 (φ := ψ) (ψ := χ)) (.hyp (by simp)))
    · rw [neg_eq]; apply PropDeriv.deduction
      have h2' : PropDeriv (ψ.and χ :: Γ) (χ.imp .bot) := by
        rw [← neg_eq]; exact h₂.mono fun x hx ↦ by simp [hx]
      exact .mp h2' (.mp (.axAnd2 (φ := ψ) (ψ := χ)) (.hyp (by simp)))
    · exact .mp (.mp .axAnd3 h₁) h₂
  | imp ψ χ ih₁ ih₂ =>
    have h₁ := ih₁ fun a ha ↦ hΓ a (by simp [propAtoms, ha])
    have h₂ := ih₂ fun a ha ↦ hΓ a (by simp [propAtoms, ha])
    cases hψ : evalBool f ψ <;> cases hχ : evalBool f χ <;>
      simp only [lit, evalBool, hψ, hχ, Bool.not_false, Bool.not_true, Bool.true_or,
        Bool.false_or, ↓reduceIte, Bool.false_eq_true] at h₁ h₂ ⊢
    · apply PropDeriv.deduction
      have h1' : PropDeriv (ψ :: Γ) (ψ.imp .bot) := by
        rw [← neg_eq]; exact h₁.mono fun x hx ↦ by simp [hx]
      exact .mp .axEFQ (.mp h1' (.hyp (by simp)))
    · exact .mp .axK h₂
    · rw [neg_eq]; apply PropDeriv.deduction
      have h2' : PropDeriv (ψ.imp χ :: Γ) (χ.imp .bot) := by
        rw [← neg_eq]; exact h₂.mono fun x hx ↦ by simp [hx]
      exact .mp h2' (.mp (.hyp (by simp)) (h₁.mono fun x hx ↦ by simp [hx]))
    · exact .mp .axK h₂
  | box0 ψ =>
    have h := hΓ (box0 ψ) (by simp [propAtoms])
    change PropDeriv Γ (if f (box0 ψ) = true then box0 ψ else (box0 ψ).neg); exact .hyp h
  | box1 ψ =>
    have h := hΓ (box1 ψ) (by simp [propAtoms])
    change PropDeriv Γ (if f (box1 ψ) = true then box1 ψ else (box1 ψ).neg); exact .hyp h

private theorem kalmar_elim : ∀ (l : List (TenseFormula ℕ)), l.Nodup →
    ∀ {Γ : List (TenseFormula ℕ)} {φ : TenseFormula ℕ},
      (∀ f : TenseFormula ℕ → Bool, PropDeriv (l.map (lit f) ++ Γ) φ) → PropDeriv Γ φ
  | [], _, _, _, h => by simpa using h (fun _ ↦ false)
  | a :: l, hnd, Γ, φ, h => by
    rw [List.nodup_cons] at hnd
    refine kalmar_elim l hnd.2 fun f ↦ ?_
    have h1 := h (Function.update f a true)
    have h0 := h (Function.update f a false)
    have heq : ∀ b, l.map (lit (Function.update f a b)) = l.map (lit f) := fun b ↦
      List.map_congr_left fun c hc ↦ by
        have hne : c ≠ a := fun hca ↦ hnd.1 (hca ▸ hc)
        simp [lit, Function.update, hne]
    simp only [List.map_cons, List.cons_append, lit, Function.update_self, ↓reduceIte,
      Bool.false_eq_true, heq] at h1 h0
    exact PropDeriv.case_split h1 h0

private theorem propDeriv_of_isPropTautology {φ : TenseFormula ℕ}
    (h : φ.IsPropTautology) : PropDeriv [] φ := by
  refine kalmar_elim (propAtoms φ).dedup (List.nodup_dedup _) fun f ↦ ?_
  have hev : evalBool f φ = true := h (evalBool f) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hmem : ∀ a ∈ propAtoms φ, lit f a ∈ (propAtoms φ).dedup.map (lit f) ++ [] := fun a ha ↦ by
    rw [List.append_nil]; exact List.mem_map_of_mem (List.mem_dedup.mpr ha)
  simpa [lit, hev] using kalmar_eval f φ hmem

private theorem mem_of_propDeriv {L : Set (TenseFormula ℕ)}
    (hK : axiomK ∈ L) (hS : axiomS ∈ L) (hDNE : axiomDNE ∈ L) (hEFQ : axiomEFQ ∈ L)
    (hA1 : axiomAnd1 ∈ L) (hA2 : axiomAnd2 ∈ L) (hA3 : axiomAnd3 ∈ L)
    (hMP : ∀ φ ψ, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L)
    (hSubst : ∀ φ σ, φ ∈ L → φ.subst σ ∈ L)
    {φ : TenseFormula ℕ} (h : PropDeriv [] φ) : φ ∈ L := by
  induction h with
  | hyp hx => simp at hx
  | @axK ψ χ =>
    simpa [axiomK_def] using hSubst axiomK (fun n ↦ if n = 0 then ψ else χ) hK
  | @axS ψ χ θ =>
    simpa [axiomS_def] using
      hSubst axiomS (fun n ↦ if n = 0 then ψ else if n = 1 then χ else θ) hS
  | @axDNE ψ => simpa [axiomDNE_def] using hSubst axiomDNE (fun _ ↦ ψ) hDNE
  | @axEFQ ψ => simpa [axiomEFQ_def] using hSubst axiomEFQ (fun _ ↦ ψ) hEFQ
  | @axAnd1 ψ χ =>
    simpa [axiomAnd1_def] using hSubst axiomAnd1 (fun n ↦ if n = 0 then ψ else χ) hA1
  | @axAnd2 ψ χ =>
    simpa [axiomAnd2_def] using hSubst axiomAnd2 (fun n ↦ if n = 0 then ψ else χ) hA2
  | @axAnd3 ψ χ =>
    simpa [axiomAnd3_def] using hSubst axiomAnd3 (fun n ↦ if n = 0 then ψ else χ) hA3
  | mp _ _ ih₁ ih₂ => exact hMP _ _ ih₁ ih₂

/-! ### Normal Tense Logics and Hilbert Systems -/

/-- A set of tense formulas over `ℕ` is a normal tense logic if it contains all classical
propositional tautologies and $K_0, K_1, T_0, T_1$, and is closed under MP, Nec0, Nec1, and
uniform substitution. -/
def IsNormal (L : Set (TenseFormula ℕ)) : Prop :=
  (∀ φ, φ.IsPropTautology → φ ∈ L) ∧
  axiomK0 ∈ L ∧ axiomK1 ∈ L ∧ axiomT0 ∈ L ∧ axiomT1 ∈ L ∧
  (∀ φ ψ, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧
  (∀ φ, φ ∈ L → φ.box0 ∈ L) ∧
  (∀ φ, φ ∈ L → φ.box1 ∈ L) ∧
  (∀ φ σ, φ ∈ L → φ.subst σ ∈ L)

theorem isNormal_def :
    IsNormal = fun L : Set (TenseFormula ℕ) ↦
      (∀ φ, φ.IsPropTautology → φ ∈ L) ∧
      axiomK0 ∈ L ∧ axiomK1 ∈ L ∧ axiomT0 ∈ L ∧ axiomT1 ∈ L ∧
      (∀ φ ψ, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧
      (∀ φ, φ ∈ L → φ.box0 ∈ L) ∧
      (∀ φ, φ ∈ L → φ.box1 ∈ L) ∧
      (∀ φ σ, φ ∈ L → φ.subst σ ∈ L) := by rfl

theorem isNormal_iff (L : Set (TenseFormula ℕ)) :
    IsNormal L ↔
      (∀ φ, φ.IsPropTautology → φ ∈ L) ∧
      axiomK0 ∈ L ∧ axiomK1 ∈ L ∧ axiomT0 ∈ L ∧ axiomT1 ∈ L ∧
      (∀ φ ψ, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧
      (∀ φ, φ ∈ L → φ.box0 ∈ L) ∧
      (∀ φ, φ ∈ L → φ.box1 ∈ L) ∧
      (∀ φ σ, φ ∈ L → φ.subst σ ∈ L) := by rfl

/-- Equivalence between the semantic propositional-tautology definition of `IsNormal` and the
11-axiom Hilbert system closed under MP, Nec0, Nec1, and uniform substitution. -/
theorem isNormal_iff_hilbert (L : Set (TenseFormula ℕ)) :
    IsNormal L ↔
      axiomK ∈ L ∧ axiomS ∈ L ∧ axiomDNE ∈ L ∧ axiomEFQ ∈ L ∧
      axiomAnd1 ∈ L ∧ axiomAnd2 ∈ L ∧ axiomAnd3 ∈ L ∧
      axiomK0 ∈ L ∧ axiomK1 ∈ L ∧ axiomT0 ∈ L ∧ axiomT1 ∈ L ∧
      (∀ φ ψ, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧
      (∀ φ, φ ∈ L → φ.box0 ∈ L) ∧
      (∀ φ, φ ∈ L → φ.box1 ∈ L) ∧
      (∀ φ σ, φ ∈ L → φ.subst σ ∈ L) := by
  constructor
  · rintro ⟨htaut, hK0, hK1, hT0, hT1, hMP, hN0, hN1, hSub⟩
    exact ⟨htaut _ isPropTautology_axiomK, htaut _ isPropTautology_axiomS,
      htaut _ isPropTautology_axiomDNE, htaut _ isPropTautology_axiomEFQ,
      htaut _ isPropTautology_axiomAnd1, htaut _ isPropTautology_axiomAnd2,
      htaut _ isPropTautology_axiomAnd3, hK0, hK1, hT0, hT1, hMP, hN0, hN1, hSub⟩
  · rintro ⟨hK, hS, hDNE, hEFQ, hA1, hA2, hA3, hK0, hK1, hT0, hT1, hMP, hN0, hN1, hSub⟩
    exact ⟨fun φ hφ ↦ mem_of_propDeriv hK hS hDNE hEFQ hA1 hA2 hA3 hMP hSub
      (propDeriv_of_isPropTautology hφ), hK0, hK1, hT0, hT1, hMP, hN0, hN1, hSub⟩

/-- A tense logic is consistent if it does not contain falsum `⊥`. -/
def IsConsistent (L : Set (TenseFormula ℕ)) : Prop := TenseFormula.bot ∉ L

theorem isConsistent_def :
    IsConsistent = fun L : Set (TenseFormula ℕ) ↦ TenseFormula.bot ∉ L := by rfl

@[simp, grind =] theorem isConsistent_iff (L : Set (TenseFormula ℕ)) :
    IsConsistent L ↔ TenseFormula.bot ∉ L := by rfl

/-- An inconsistent normal tense logic contains every formula. -/
theorem eq_univ_of_bot_mem {L : Set (TenseFormula ℕ)} (hL : IsNormal L)
    (hbot : TenseFormula.bot ∈ L) : L = Set.univ := by
  rcases (isNormal_iff_hilbert L).mp hL with
    ⟨_, _, _, hEFQ, _, _, _, _, _, _, _, hMP, _, _, hSub⟩
  ext φ; simp only [Set.mem_univ, iff_true]
  exact hMP _ _ (by simpa [axiomEFQ_def] using hSub axiomEFQ (fun _ ↦ φ) hEFQ) hbot

/-- A normal tense logic is consistent if and only if it is a proper subset of all formulas. -/
theorem isConsistent_iff_ne_univ {L : Set (TenseFormula ℕ)} (hL : IsNormal L) :
    IsConsistent L ↔ L ≠ Set.univ :=
  ⟨fun hcons huniv ↦ hcons (huniv ▸ Set.mem_univ _),
   fun hne hbot ↦ hne (eq_univ_of_bot_mem hL hbot)⟩

/-- Hilbert-style tense-logic derivability from an extra axiom set `Γ`. -/
inductive Derives (Γ : Set (TenseFormula ℕ)) : TenseFormula ℕ → Prop where
  | hyp {φ : TenseFormula ℕ} : φ ∈ Γ → Derives Γ φ
  | axK : Derives Γ axiomK
  | axS : Derives Γ axiomS
  | axDNE : Derives Γ axiomDNE
  | axEFQ : Derives Γ axiomEFQ
  | axAnd1 : Derives Γ axiomAnd1
  | axAnd2 : Derives Γ axiomAnd2
  | axAnd3 : Derives Γ axiomAnd3
  | axK0 : Derives Γ axiomK0
  | axK1 : Derives Γ axiomK1
  | axT0 : Derives Γ axiomT0
  | axT1 : Derives Γ axiomT1
  | mp {φ ψ : TenseFormula ℕ} : Derives Γ (φ.imp ψ) → Derives Γ φ → Derives Γ ψ
  | nec0 {φ : TenseFormula ℕ} : Derives Γ φ → Derives Γ φ.box0
  | nec1 {φ : TenseFormula ℕ} : Derives Γ φ → Derives Γ φ.box1
  | subst {φ : TenseFormula ℕ} (σ : ℕ → TenseFormula ℕ) : Derives Γ φ → Derives Γ (φ.subst σ)

/-- Normal tense-logic closure of a set of formulas `Γ`. -/
def closure (Γ : Set (TenseFormula ℕ)) : Set (TenseFormula ℕ) := {φ | Derives Γ φ}

theorem closure_def : closure = fun Γ : Set (TenseFormula ℕ) ↦ {φ | Derives Γ φ} := by rfl

@[simp, grind =] theorem mem_closure_iff (Γ : Set (TenseFormula ℕ)) (φ : TenseFormula ℕ) :
    φ ∈ closure Γ ↔ Derives Γ φ := by rfl

/-- The normal closure of any set of formulas is a normal tense logic. -/
theorem isNormal_closure (Γ : Set (TenseFormula ℕ)) : IsNormal (closure Γ) := by
  rw [isNormal_iff_hilbert]
  exact ⟨.axK, .axS, .axDNE, .axEFQ, .axAnd1, .axAnd2, .axAnd3,
    .axK0, .axK1, .axT0, .axT1, fun _ _ ↦ .mp, fun _ ↦ .nec0, fun _ ↦ .nec1,
    fun _ σ ↦ .subst σ⟩

/-- Every axiom set is contained in its normal closure. -/
theorem subset_closure (Γ : Set (TenseFormula ℕ)) : Γ ⊆ closure Γ := by
  intro _ h; exact .hyp h

/-- Closure is minimal among normal tense logics containing `Γ`. -/
theorem closure_minimal {Γ L : Set (TenseFormula ℕ)} (hsub : Γ ⊆ L) (hL : IsNormal L) :
    closure Γ ⊆ L := by
  rcases (isNormal_iff_hilbert L).mp hL with
    ⟨hK, hS, hDNE, hEFQ, hA1, hA2, hA3, hK0, hK1, hT0, hT1, hMP, hN0, hN1, hSub⟩
  intro φ hφ
  induction hφ with
  | hyp h => exact hsub h
  | axK => exact hK | axS => exact hS | axDNE => exact hDNE | axEFQ => exact hEFQ
  | axAnd1 => exact hA1 | axAnd2 => exact hA2 | axAnd3 => exact hA3
  | axK0 => exact hK0 | axK1 => exact hK1 | axT0 => exact hT0 | axT1 => exact hT1
  | mp _ _ ih₁ ih₂ => exact hMP _ _ ih₁ ih₂
  | nec0 _ ih => exact hN0 _ ih | nec1 _ ih => exact hN1 _ ih
  | subst σ _ ih => exact hSub _ σ ih

/-- Closure is monotone in the axiom set. -/
theorem closure_mono {Γ Δ : Set (TenseFormula ℕ)} (h : Γ ⊆ Δ) : closure Γ ⊆ closure Δ :=
  closure_minimal (h.trans (subset_closure Δ)) (isNormal_closure Δ)

/-- Every normal tense logic equals its own normal closure. -/
theorem closure_eq_self_of_isNormal {L : Set (TenseFormula ℕ)} (hL : IsNormal L) :
    closure L = L := Set.Subset.antisymm (closure_minimal Set.Subset.rfl hL) (subset_closure L)

/-- The minimal normal tense logic $\mathbf{K}_t$. -/
def ktLogic : Set (TenseFormula ℕ) := closure ∅

theorem ktLogic_def : ktLogic = closure ∅ := by rfl

theorem isNormal_ktLogic : IsNormal ktLogic := isNormal_closure ∅

theorem ktLogic_subset_of_isNormal {L : Set (TenseFormula ℕ)} (hL : IsNormal L) :
    ktLogic ⊆ L := closure_minimal (Set.empty_subset L) hL

/-! ### Frame Logics, Tabularity, Pretabularity, and Base-Case Witnesses -/

/-- The tense logic of a Kripke frame `(W, R)`: all formulas valid on `(W, R)`. -/
def frameLogic {W : Type w} (R : W → W → Prop) : Set (TenseFormula ℕ) := {φ | φ.FrameValid R}

theorem frameLogic_def {W : Type w} (R : W → W → Prop) :
    frameLogic R = {φ | φ.FrameValid R} := by rfl

@[simp, grind =] theorem mem_frameLogic_iff {W : Type w} (R : W → W → Prop) (φ : TenseFormula ℕ) :
    φ ∈ frameLogic R ↔ φ.FrameValid R := by rfl

/-- The logic of any Kripke frame is a normal tense logic. -/
theorem isNormal_frameLogic {W : Type w} (R : W → W → Prop) : IsNormal (frameLogic R) :=
  ⟨fun _ h ↦ h.frameValid, FrameValid.axiomK0 R, FrameValid.axiomK1 R,
   FrameValid.axiomT0 R, FrameValid.axiomT1 R,
   fun _ _ h₁ h₂ ↦ h₁.mp h₂, fun _ h ↦ h.nec0, fun _ h ↦ h.nec1, fun _ σ h ↦ h.subst σ⟩

/-- The logic of any nonempty Kripke frame is consistent. -/
theorem isConsistent_frameLogic {W : Type w} [Nonempty W] (R : W → W → Prop) :
    IsConsistent (frameLogic R) := by
  intro hbot; obtain ⟨w⟩ := ‹Nonempty W›; exact hbot (fun _ ↦ ∅) w

/-- Isomorphic Kripke frames have identical tense logics. -/
theorem frameLogic_eq_of_relIso {W₁ : Type w₁} {W₂ : Type w₂}
    {R₁ : W₁ → W₁ → Prop} {R₂ : W₂ → W₂ → Prop}
    (e : W₁ ≃ W₂) (he : ∀ x y, R₁ x y ↔ R₂ (e x) (e y)) :
    frameLogic R₁ = frameLogic R₂ := by ext φ; exact FrameValid.of_relIso e he φ

/-- A tense logic is tabular if it is the logic of a single nonempty finite Kripke frame. -/
def IsTabular (L : Set (TenseFormula ℕ)) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (R : W → W → Prop), L = frameLogic R

theorem isTabular_def :
    IsTabular = fun L : Set (TenseFormula ℕ) ↦
      ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (R : W → W → Prop), L = frameLogic R := by rfl

theorem isTabular_iff (L : Set (TenseFormula ℕ)) :
    IsTabular L ↔
      ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (R : W → W → Prop), L = frameLogic R := by rfl

/-- Every tabular tense logic is normal. -/
theorem IsTabular.isNormal {L : Set (TenseFormula ℕ)} (h : IsTabular L) : IsNormal L := by
  rcases h with ⟨_, _, _, R, rfl⟩; exact isNormal_frameLogic R

/-- Every tabular tense logic is consistent. -/
theorem IsTabular.isConsistent {L : Set (TenseFormula ℕ)} (h : IsTabular L) : IsConsistent L := by
  rcases h with ⟨_, _, _, R, rfl⟩; exact isConsistent_frameLogic R

/-- Tabularity is equivalent to being the logic of a frame on `Fin (n + 1)` for some `n : ℕ`. -/
theorem isTabular_iff_exists_fin (L : Set (TenseFormula ℕ)) :
    IsTabular L ↔ ∃ (n : ℕ) (R : Fin (n + 1) → Fin (n + 1) → Prop), L = frameLogic R := by
  constructor
  · rintro ⟨W, hfin, hne, R, rfl⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Fintype.card_pos (α := W)))
    let e : W ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
    exact ⟨n, fun i j ↦ R (e.symm i) (e.symm j), frameLogic_eq_of_relIso e fun x y ↦ by simp⟩
  · rintro ⟨n, R, rfl⟩; exact ⟨Fin (n + 1), inferInstance, inferInstance, R, rfl⟩

/-- The logic of any finite nonempty Kripke frame in any universe is tabular. -/
theorem isTabular_frameLogic {W : Type w} [Finite W] [Nonempty W] (R : W → W → Prop) :
    IsTabular (frameLogic R) := by
  let _ := Fintype.ofFinite W
  rw [isTabular_iff_exists_fin]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Fintype.card_pos (α := W)))
  let e : W ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  exact ⟨n, fun i j ↦ R (e.symm i) (e.symm j), frameLogic_eq_of_relIso e fun x y ↦ by simp⟩

/-- A tense logic is pretabular if it is normal, consistent, not tabular, and every proper
consistent normal extension of it is tabular. -/
def IsPretabular (L : Set (TenseFormula ℕ)) : Prop :=
  IsNormal L ∧ IsConsistent L ∧ ¬ IsTabular L ∧
    ∀ L', IsNormal L' → L ⊂ L' → IsConsistent L' → IsTabular L'

theorem isPretabular_def :
    IsPretabular = fun L : Set (TenseFormula ℕ) ↦
      IsNormal L ∧ IsConsistent L ∧ ¬ IsTabular L ∧
        ∀ L', IsNormal L' → L ⊂ L' → IsConsistent L' → IsTabular L' := by rfl

theorem isPretabular_iff (L : Set (TenseFormula ℕ)) :
    IsPretabular L ↔
      IsNormal L ∧ IsConsistent L ∧ ¬ IsTabular L ∧
        ∀ L', IsNormal L' → L ⊂ L' → IsConsistent L' → IsTabular L' := by rfl

/-- The one-point reflexive Kripke frame. -/
def reflOneFrame : Unit → Unit → Prop := fun _ _ ↦ True

theorem reflOneFrame_def : reflOneFrame = fun _ _ ↦ True := by rfl

/-- The one-point irreflexive Kripke frame. -/
def irreflOneFrame : Unit → Unit → Prop := fun _ _ ↦ False

theorem irreflOneFrame_def : irreflOneFrame = fun _ _ ↦ False := by rfl

theorem isNormal_frameLogic_reflOne : IsNormal (frameLogic reflOneFrame) :=
  isNormal_frameLogic reflOneFrame

theorem isConsistent_frameLogic_reflOne : IsConsistent (frameLogic reflOneFrame) :=
  isConsistent_frameLogic reflOneFrame

theorem isTabular_frameLogic_reflOne : IsTabular (frameLogic reflOneFrame) :=
  isTabular_frameLogic reflOneFrame

theorem var_zero_not_mem_frameLogic_reflOne :
    (.var 0 : TenseFormula ℕ) ∉ frameLogic reflOneFrame := by
  intro h; exact h (fun _ ↦ ∅) ()

theorem isNormal_frameLogic_irreflOne : IsNormal (frameLogic irreflOneFrame) :=
  isNormal_frameLogic irreflOneFrame

theorem isConsistent_frameLogic_irreflOne : IsConsistent (frameLogic irreflOneFrame) :=
  isConsistent_frameLogic irreflOneFrame

theorem isTabular_frameLogic_irreflOne : IsTabular (frameLogic irreflOneFrame) :=
  isTabular_frameLogic irreflOneFrame

theorem box0_bot_mem_frameLogic_irreflOne :
    (.bot : TenseFormula ℕ).box0 ∈ frameLogic irreflOneFrame := by
  intro _ _ _ h; exact h

theorem box0_bot_not_mem_frameLogic_reflOne :
    (.bot : TenseFormula ℕ).box0 ∉ frameLogic reflOneFrame := by
  intro h; exact h (fun _ ↦ ∅) () () trivial

theorem frameLogic_irreflOne_ne_reflOne :
    frameLogic irreflOneFrame ≠ frameLogic reflOneFrame := by
  intro h; exact box0_bot_not_mem_frameLogic_reflOne (h ▸ box0_bot_mem_frameLogic_irreflOne)

/-- The minimal tense logic $\mathbf{K}_t$ is consistent. -/
theorem isConsistent_ktLogic : IsConsistent ktLogic := by
  intro hbot
  exact isConsistent_frameLogic_reflOne
    (ktLogic_subset_of_isNormal isNormal_frameLogic_reflOne hbot)

end TenseLogic
