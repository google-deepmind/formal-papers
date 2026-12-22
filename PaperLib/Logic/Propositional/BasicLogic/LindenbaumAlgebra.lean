module

public import PaperLib.Logic.Propositional.BasicLogic.Filter
public import PaperLib.Logic.Propositional.BasicLogic.Formula
public import PaperLib.Logic.Propositional.BasicLogic.Specialization

/-!
# Lindenbaum Algebras, Universal Quotient Property, Completeness, and Subvariety Separation

This module completes the algebraic metatheory of propositional Basic Logic (`BLFormula` and
`BLProvable`) by connecting continuous triangular norm semantics on `[0, 1]`, syntactic refutations,
Lindenbaum–Tarski quotient algebras, functoriality, subvariety separation, and algebraic
completeness. We prove that algebraic formula evaluation `BLFormula.evalBL` in `TAlgebra T` for any
continuous triangular norm `T` agrees with numerical evaluation `BLFormula.eval T` (yielding
`[0, 1]` soundness), refute contraction `p → (p & p)` and double-negation elimination `¬ ¬ p → p`
over `∅`, construct the Lindenbaum `BLAlgebra` `LindenbaumAlgebra Γ` modulo provable bi-implication
with its universal homomorphism bijection `LindenbaumAlgebra.homEquiv`, establish functoriality
under theory inclusions (`LindenbaumAlgebra.ofSubset`) and variable renamings
(`LindenbaumAlgebra.mapEmpty`, `LindenbaumAlgebra.mapEmptyEquiv`), separate the free Lindenbaum
BL-algebra `LindenbaumAlgebra ∅` from both the Gödel and MV subvarieties whenever `P` is nonempty,
and prove algebraic soundness and completeness (`BLProvable.iff_forall_evalBL_eq_one` and
`BLProvable.iff_forall_evalBL_eq_one_ulift`).

## Main declarations

- `PaperLib.BLFormula.evalBL_tAlgebra`, `PaperLib.BLFormula.val_evalBL_tAlgebra`,
  `PaperLib.BLFormula.eval_meet`, `PaperLib.BLFormula.eval_join`, `PaperLib.BLProvable.eval_eq_one`:
  agreement of `BLFormula.evalBL` on `TAlgebra T` with `BLFormula.eval T` for continuous triangular
  norms and `[0, 1]` soundness of `BLProvable`.
- `PaperLib.BLProvable.not_blProvable_empty_impl_conj_self`,
  `PaperLib.BLProvable.not_blProvable_empty_neg_neg_impl`: syntactic unprovability of contraction
  and double-negation elimination from `∅` in Basic Logic.
- `PaperLib.lindenbaumSetoid`, `PaperLib.LindenbaumAlgebra`, `PaperLib.LindenbaumAlgebra.mk`,
  `PaperLib.LindenbaumAlgebra.instBLAlgebra`, `PaperLib.LindenbaumAlgebra.mk_eq_one_iff`,
  `PaperLib.LindenbaumAlgebra.nontrivial_iff_not_blProvable_bot`: Lindenbaum quotient `BLAlgebra`
  of a theory `Γ` and syntactic characterization of designated element `1` and nontriviality.
- `PaperLib.LindenbaumAlgebra.lift`, `PaperLib.LindenbaumAlgebra.eq_lift_hom`,
  `PaperLib.LindenbaumAlgebra.homEquiv`: descended evaluation homomorphisms and universal bijection
  with `Γ`-modeling valuations `v : P → L`.
- `PaperLib.LindenbaumAlgebra.ofSubset`,
  `PaperLib.LindenbaumAlgebra.isProperFilter_kerFilter_ofSubset`,
  `PaperLib.LindenbaumAlgebra.mapEmpty`, `PaperLib.LindenbaumAlgebra.mapEmptyEquiv`: functorial
  homomorphisms and isomorphisms of Lindenbaum algebras and properness of theory-extension kernels.
- `PaperLib.LindenbaumAlgebra.not_isGodelAlgebra_empty`,
  `PaperLib.LindenbaumAlgebra.not_isMVAlgebra_empty`: separation of the free Lindenbaum BL-algebra
  `LindenbaumAlgebra ∅` from Gödel and MV algebras.
- `PaperLib.BLProvable.iff_forall_evalBL_eq_one`,
  `PaperLib.BLProvable.iff_forall_evalBL_eq_one_ulift`: algebraic soundness and completeness of
  propositional Basic Logic.
-/

public section

namespace PaperLib

section TAlgebraSemanticsAndRefutations
open BLAlgebra
open scoped TAlgebra

namespace BLFormula
variable {P : Type*}

/-- For a continuous triangular norm `T`, evaluating `φ` in `TAlgebra T` under `p ↦ ⟨e₀ p⟩`
produces `⟨eval T e₀ φ⟩`. -/
@[simp, grind ←]
theorem evalBL_tAlgebra (T : TNorm)
    [Fact (Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))]
    (e₀ : P → unitInterval) (φ : BLFormula P) :
    evalBL (L := TAlgebra T) (fun p ↦ ⟨e₀ p⟩) φ = ⟨eval T e₀ φ⟩ := by
  induction φ with
  | atom _ => rw [evalBL_atom, eval_atom]
  | bot => rw [evalBL_bot, eval_bot]; rfl
  | conj _ _ ihφ ihψ => rw [evalBL_conj, eval_conj, ihφ, ihψ]; rfl
  | impl _ _ ihφ ihψ => rw [evalBL_impl, eval_impl, ihφ, ihψ]; rfl

/-- For a continuous triangular norm `T`, algebraic evaluation in `TAlgebra T` agrees on underlying
values in `[0, 1]` with `BLFormula.eval T e₀`. -/
@[grind ←]
theorem val_evalBL_tAlgebra (T : TNorm)
    [Fact (Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))]
    (e₀ : P → unitInterval) (φ : BLFormula P) :
    (evalBL (L := TAlgebra T) (fun p ↦ ⟨e₀ p⟩) φ).val = eval T e₀ φ :=
  congrArg TAlgebra.val (evalBL_tAlgebra T e₀ φ)

/-- For a continuous triangular norm `T`, `BLFormula.eval` sends defined meet `meet φ ψ` to
`min (eval T e₀ φ) (eval T e₀ ψ)`. -/
theorem eval_meet {T : TNorm}
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (e₀ : P → unitInterval) (φ ψ : BLFormula P) :
    eval T e₀ (meet φ ψ) = min (eval T e₀ φ) (eval T e₀ ψ) := by
  have : Fact (Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) := ⟨hT⟩
  rw [← val_evalBL_tAlgebra T e₀ (meet φ ψ), evalBL_meet, TAlgebra.val_inf,
    val_evalBL_tAlgebra T e₀ φ, val_evalBL_tAlgebra T e₀ ψ]

/-- For a continuous triangular norm `T`, `BLFormula.eval` sends defined join `join φ ψ` to
`max (eval T e₀ φ) (eval T e₀ ψ)`. -/
theorem eval_join {T : TNorm}
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (e₀ : P → unitInterval) (φ ψ : BLFormula P) :
    eval T e₀ (join φ ψ) = max (eval T e₀ φ) (eval T e₀ ψ) := by
  have : Fact (Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) := ⟨hT⟩
  rw [← val_evalBL_tAlgebra T e₀ (join φ ψ), evalBL_join, TAlgebra.val_sup,
    val_evalBL_tAlgebra T e₀ φ, val_evalBL_tAlgebra T e₀ ψ]

end BLFormula

namespace BLProvable
open BLFormula
variable {P : Type*} {Γ : Set (BLFormula P)}

/-- Soundness of `BLProvable` for continuous triangular norm semantics on `[0, 1]`: if `T` is a
continuous triangular norm and every formula in `Γ` evaluates to `1` under `e₀`, then every
`Γ`-provable formula evaluates to `1`. -/
theorem eval_eq_one {T : TNorm}
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) {φ : BLFormula P}
    (h : BLProvable Γ φ) (e₀ : P → unitInterval) (hΓ : ∀ ψ ∈ Γ, eval T e₀ ψ = 1) :
    eval T e₀ φ = 1 := by
  have : Fact (Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) := ⟨hT⟩
  rw [← val_evalBL_tAlgebra T e₀ φ]
  exact congrArg TAlgebra.val (h.evalBL_eq_one (L := TAlgebra T) (fun p ↦ ⟨e₀ p⟩)
    fun ψ hψ ↦ TAlgebra.ext ((val_evalBL_tAlgebra T e₀ ψ).trans (hΓ ψ hψ)))

/-- Contraction `atom p → (atom p & atom p)` is not provable from `∅` in Basic Logic (refuted in
the Łukasiewicz `t`-algebra on `[0, 1]`, witnessing failure of the classical Deduction Theorem). -/
theorem not_blProvable_empty_impl_conj_self (p : P) :
    ¬ BLProvable (∅ : Set (BLFormula P)) (impl (atom p) (conj (atom p) (atom p))) := fun h ↦
  not_isGodelAlgebra_tAlgebra_lukasiewicz <| isGodelAlgebra_iff_le_mul_self.mpr fun a ↦
    h.evalBL_le (L := TAlgebra TNorm.lukasiewicz) (fun _ ↦ a)
      fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)

/-- Double-negation elimination `¬ ¬ atom p → atom p` is not provable from `∅` in Basic Logic
(refuted in the Gödel `t`-algebra on `[0, 1]`). -/
theorem not_blProvable_empty_neg_neg_impl (p : P) :
    ¬ BLProvable (∅ : Set (BLFormula P))
        (impl (BLFormula.neg (BLFormula.neg (atom p))) (atom p)) :=
  fun h ↦ not_isMVAlgebra_tAlgebra_godel <| isMVAlgebra_iff_neg_neg_le.mpr fun a ↦ by
    have hle := h.evalBL_le (L := TAlgebra TNorm.godel) (fun _ ↦ a)
      fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)
    rwa [evalBL_neg, evalBL_neg, evalBL_atom] at hle

end BLProvable
end TAlgebraSemanticsAndRefutations

section LindenbaumQuotient
open BLAlgebra BLFormula

/-- The equivalence relation `Γ ⊢ φ ↔ ψ` on `BLFormula P` induced by provable bi-implication from
a theory `Γ`. -/
@[expose]
def lindenbaumSetoid {P : Type*} (Γ : Set (BLFormula P)) : Setoid (BLFormula P) where
  r φ ψ := BLProvable Γ (iff φ ψ)
  iseqv := {
    refl φ := BLProvable.iff_intro (BLProvable.impl_refl φ) (BLProvable.impl_refl φ)
    symm h := BLProvable.iff_intro (BLProvable.iff_elim_right h) (BLProvable.iff_elim_left h)
    trans h₁ h₂ := BLProvable.iff_intro
      (BLProvable.impl_trans (BLProvable.iff_elim_left h₁) (BLProvable.iff_elim_left h₂))
      (BLProvable.impl_trans (BLProvable.iff_elim_right h₂) (BLProvable.iff_elim_right h₁))
  }

/-- Two formulas `φ` and `ψ` are related by `lindenbaumSetoid Γ` if and only if `Γ ⊢ φ ↔ ψ`. -/
@[simp] lemma lindenbaumSetoid_r {P : Type*} {Γ : Set (BLFormula P)} {φ ψ : BLFormula P} :
    (lindenbaumSetoid Γ).r φ ψ ↔ BLProvable Γ (iff φ ψ) := Iff.rfl

/-- The Lindenbaum algebra `Form(P) / ≡_Γ` of equivalence classes of Basic Logic formulas modulo
`Γ`-provable bi-implication. -/
@[expose]
def LindenbaumAlgebra {P : Type*} (Γ : Set (BLFormula P)) : Type _ := Quotient (lindenbaumSetoid Γ)

namespace LindenbaumAlgebra
variable {P : Type*} {Γ : Set (BLFormula P)}

/-- Canonical quotient map sending a formula `φ` to its equivalence class `[φ]` in
`LindenbaumAlgebra Γ`. -/
@[expose]
def mk (Γ : Set (BLFormula P)) (φ : BLFormula P) : LindenbaumAlgebra Γ :=
  Quotient.mk (lindenbaumSetoid Γ) φ

/-- Definitional unfolding of `LindenbaumAlgebra.mk Γ φ` as `Quotient.mk`. -/
lemma mk_def (Γ : Set (BLFormula P)) (φ : BLFormula P) :
    mk Γ φ = Quotient.mk (lindenbaumSetoid Γ) φ := rfl

/-- Two equivalence classes `[φ]` and `[ψ]` in `LindenbaumAlgebra Γ` are equal if and only if
`Γ ⊢ φ ↔ ψ`. -/
@[simp, grind =] lemma mk_eq_mk_iff {φ ψ : BLFormula P} :
    mk Γ φ = mk Γ ψ ↔ BLProvable Γ (iff φ ψ) := Quotient.eq

/-- Partial order on `LindenbaumAlgebra Γ` induced by provable implication
`[φ] ≤ [ψ] ↔ Γ ⊢ φ → ψ`. -/
instance instPartialOrder : PartialOrder (LindenbaumAlgebra Γ) where
  le := Quotient.lift₂ (fun φ ψ ↦ BLProvable Γ (impl φ ψ)) fun _ _ _ _ hφ hψ ↦ propext
    ⟨fun h ↦ BLProvable.impl_trans (BLProvable.iff_elim_right hφ)
      (BLProvable.impl_trans h (BLProvable.iff_elim_left hψ)),
      fun h ↦ BLProvable.impl_trans (BLProvable.iff_elim_left hφ)
      (BLProvable.impl_trans h (BLProvable.iff_elim_right hψ))⟩
  le_refl a := Quotient.inductionOn a BLProvable.impl_refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ BLProvable.impl_trans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦
    Quotient.sound (BLProvable.iff_intro h₁ h₂)

/-- In `LindenbaumAlgebra Γ`, `[φ] ≤ [ψ]` holds if and only if `Γ ⊢ φ → ψ`. -/
@[simp, grind =] lemma mk_le_mk_iff {φ ψ : BLFormula P} :
    mk Γ φ ≤ mk Γ ψ ↔ BLProvable Γ (impl φ ψ) := Iff.rfl

/-- Lattice structure on `LindenbaumAlgebra Γ` induced by defined formula meet and join. -/
instance instLattice : Lattice (LindenbaumAlgebra Γ) where
  sup := Quotient.map₂ join fun φ₁ φ₂ hφ ψ₁ ψ₂ hψ ↦ by
    have h₁ := BLProvable.impl_trans (BLProvable.iff_elim_left hφ) (BLProvable.le_join_left φ₂ ψ₂)
    have h₂ := BLProvable.impl_trans (BLProvable.iff_elim_left hψ) (BLProvable.le_join_right φ₂ ψ₂)
    have h₃ := BLProvable.impl_trans (BLProvable.iff_elim_right hφ) (BLProvable.le_join_left φ₁ ψ₁)
    have h₄ := BLProvable.impl_trans (BLProvable.iff_elim_right hψ) (BLProvable.le_join_right φ₁ ψ₁)
    exact BLProvable.iff_intro (BLProvable.join_le h₁ h₂) (BLProvable.join_le h₃ h₄)
  le_sup_left a b := Quotient.inductionOn₂ a b BLProvable.le_join_left
  le_sup_right a b := Quotient.inductionOn₂ a b BLProvable.le_join_right
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ BLProvable.join_le
  inf := Quotient.map₂ meet fun φ₁ φ₂ hφ ψ₁ ψ₂ hψ ↦ by
    have h₁ := BLProvable.impl_trans (BLProvable.meet_le_left φ₁ ψ₁) (BLProvable.iff_elim_left hφ)
    have h₂ := BLProvable.impl_trans (BLProvable.meet_le_right φ₁ ψ₁) (BLProvable.iff_elim_left hψ)
    have h₃ := BLProvable.impl_trans (BLProvable.meet_le_left φ₂ ψ₂) (BLProvable.iff_elim_right hφ)
    have h₄ := BLProvable.impl_trans (BLProvable.meet_le_right φ₂ ψ₂) (BLProvable.iff_elim_right hψ)
    exact BLProvable.iff_intro (BLProvable.le_meet h₁ h₂) (BLProvable.le_meet h₃ h₄)
  inf_le_left a b := Quotient.inductionOn₂ a b BLProvable.meet_le_left
  inf_le_right a b := Quotient.inductionOn₂ a b BLProvable.meet_le_right
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ BLProvable.le_meet

/-- Bounded-order structure on `LindenbaumAlgebra Γ` with bottom `[bot]` and top `[top]`. -/
instance instBoundedOrder : BoundedOrder (LindenbaumAlgebra Γ) where
  bot := mk Γ bot
  bot_le a := Quotient.inductionOn a BLProvable.bot_impl
  top := mk Γ top
  le_top a := Quotient.inductionOn a BLProvable.impl_top

/-- Zero element `[bot]` in `LindenbaumAlgebra Γ`. -/
instance instZero : Zero (LindenbaumAlgebra Γ) where
  zero := mk Γ bot

/-- Commutative monoid structure on `LindenbaumAlgebra Γ` induced by strong conjunction `conj`. -/
instance instCommMonoid : CommMonoid (LindenbaumAlgebra Γ) where
  mul := Quotient.map₂ conj fun _ _ hφ _ _ hψ ↦
    BLProvable.iff_intro
      (BLProvable.conj_mono (BLProvable.iff_elim_left hφ) (BLProvable.iff_elim_left hψ))
      (BLProvable.conj_mono (BLProvable.iff_elim_right hφ) (BLProvable.iff_elim_right hψ))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun φ ψ χ ↦
    Quotient.sound (BLProvable.iff_intro
      (BLProvable.conj_assoc_left φ ψ χ) (BLProvable.conj_assoc_right φ ψ χ))
  one := mk Γ top
  one_mul a := Quotient.inductionOn a fun φ ↦
    Quotient.sound (BLProvable.iff_intro (BLProvable.top_conj φ) (BLProvable.conj_top_intro φ))
  mul_one a := Quotient.inductionOn a fun φ ↦
    Quotient.sound (BLProvable.iff_intro
      (BLProvable.impl_trans (BLProvable.conj_comm φ top) (BLProvable.top_conj φ))
      (BLProvable.impl_trans (BLProvable.conj_top_intro φ) (BLProvable.conj_comm top φ)))
  mul_comm a b := Quotient.inductionOn₂ a b fun φ ψ ↦
    Quotient.sound (BLProvable.iff_intro (BLProvable.conj_comm φ ψ) (BLProvable.conj_comm ψ φ))

/-- Canonical `BLAlgebra` structure on the Lindenbaum algebra `LindenbaumAlgebra Γ` of a theory
`Γ`. -/
instance instBLAlgebra : BLAlgebra (LindenbaumAlgebra Γ) where
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid := Quotient.map₂ impl fun _ _ hφ _ _ hψ ↦
    BLProvable.iff_intro
      (BLProvable.impl_mono (BLProvable.iff_elim_right hφ) (BLProvable.iff_elim_left hψ))
      (BLProvable.impl_mono (BLProvable.iff_elim_left hφ) (BLProvable.iff_elim_right hψ))
  le_resid_iff a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦
    ⟨BLProvable.resid_to_conj, BLProvable.conj_to_resid⟩
  inf_eq_mul_resid a b := Quotient.inductionOn₂ a b fun φ ψ ↦ congrArg (mk Γ) (meet_def φ ψ)
  resid_sup_resid a b := Quotient.inductionOn₂ a b fun φ ψ ↦
    le_antisymm (BLProvable.impl_top _) (BLProvable.prelin φ ψ)

/-- The zero element of `LindenbaumAlgebra Γ` is the equivalence class `mk Γ bot`. -/
@[grind ←] lemma zero_eq_mk_bot : (0 : LindenbaumAlgebra Γ) = mk Γ bot := rfl

/-- The unit element of `LindenbaumAlgebra Γ` is the equivalence class `mk Γ top`. -/
@[grind ←] lemma one_eq_mk_top : (1 : LindenbaumAlgebra Γ) = mk Γ top := rfl

/-- In `LindenbaumAlgebra Γ`, the lattice bottom `⊥` equals `0`. -/
@[simp] lemma bot_eq_zero : (⊥ : LindenbaumAlgebra Γ) = 0 := rfl

/-- In `LindenbaumAlgebra Γ`, the lattice top `⊤` equals `1`. -/
@[simp] lemma top_eq_one : (⊤ : LindenbaumAlgebra Γ) = 1 := rfl

/-- The equivalence class `mk Γ bot` equals `0` in `LindenbaumAlgebra Γ`. -/
@[simp, grind =] lemma mk_bot : mk Γ bot = 0 := rfl

/-- The equivalence class `mk Γ top` equals `1` in `LindenbaumAlgebra Γ`. -/
@[simp, grind =] lemma mk_top : mk Γ top = 1 := rfl

/-- Multiplication in `LindenbaumAlgebra Γ` is induced by strong conjunction `conj`. -/
@[simp, grind =] lemma mk_mul_mk (φ ψ : BLFormula P) : mk Γ φ * mk Γ ψ = mk Γ (conj φ ψ) := rfl

/-- Residuation in `LindenbaumAlgebra Γ` is induced by syntactic implication `impl`. -/
@[simp, grind =] lemma mk_resid_mk (φ ψ : BLFormula P) : (mk Γ φ ↠ mk Γ ψ) = mk Γ (impl φ ψ) := rfl

/-- Lattice meet in `LindenbaumAlgebra Γ` is induced by defined meet `meet`. -/
@[simp, grind =] lemma mk_inf_mk (φ ψ : BLFormula P) : mk Γ φ ⊓ mk Γ ψ = mk Γ (meet φ ψ) := rfl

/-- Lattice join in `LindenbaumAlgebra Γ` is induced by defined join `join`. -/
@[simp, grind =] lemma mk_sup_mk (φ ψ : BLFormula P) : mk Γ φ ⊔ mk Γ ψ = mk Γ (join φ ψ) := rfl

/-- Residual negation in `LindenbaumAlgebra Γ` is induced by syntactic negation `BLFormula.neg`. -/
@[simp, grind =]
lemma neg_mk (φ : BLFormula P) : BLAlgebra.neg (mk Γ φ) = mk Γ (BLFormula.neg φ) := by
  rw [BLAlgebra.neg_def, BLFormula.neg_def, ← mk_bot, mk_resid_mk]

/-- The Lindenbaum algebra `LindenbaumAlgebra ∅` of the empty theory is nontrivial
(`[bot] ≠ [top]`). -/
instance instNontrivialEmpty : Nontrivial (LindenbaumAlgebra (∅ : Set (BLFormula P))) where
  exists_pair_ne := by
    refine ⟨mk ∅ bot, mk ∅ top, fun h ↦ ?_⟩
    have hiff : BLProvable (∅ : Set (BLFormula P)) (iff bot top) := mk_eq_mk_iff.mp h
    exact BLProvable.not_blProvable_empty_bot
      (BLProvable.mp BLProvable.top (BLProvable.iff_elim_right hiff))

variable (Γ) in
/-- Every element of `LindenbaumAlgebra Γ` is the equivalence class `mk Γ φ` of some formula `φ`. -/
theorem surjective_mk : Function.Surjective (mk Γ) := Quotient.mk_surjective

variable (Γ) in
/-- Evaluating any formula `φ` in `LindenbaumAlgebra Γ` under the canonical atomic valuation
`p ↦ mk Γ (atom p)` recovers its equivalence class `mk Γ φ`. -/
@[simp]
theorem evalBL_mk_atom (φ : BLFormula P) : evalBL (fun p ↦ mk Γ (.atom p)) φ = mk Γ φ := by
  induction φ with
  | atom _ => rfl
  | bot => rw [evalBL_bot, zero_eq_mk_bot]
  | conj _ _ ih₁ ih₂ => rw [evalBL_conj, ih₁, ih₂, mk_mul_mk]
  | impl _ _ ih₁ ih₂ => rw [evalBL_impl, ih₁, ih₂, mk_resid_mk]

/-- The equivalence class `mk Γ φ` in `LindenbaumAlgebra Γ` equals `1` if and only if `Γ ⊢ φ`. -/
@[grind =]
theorem mk_eq_one_iff {φ : BLFormula P} : mk Γ φ = 1 ↔ BLProvable Γ φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ one_le_iff.mp ?_⟩
  · have hiff : BLProvable Γ (iff φ top) := mk_eq_mk_iff.mp (h.trans one_eq_mk_top)
    exact BLProvable.mp BLProvable.top (BLProvable.iff_elim_right hiff)
  · have htop : mk Γ φ = mk Γ (impl top φ) := by rw [← mk_resid_mk, ← one_eq_mk_top, one_resid]
    have himpl : BLProvable Γ (impl φ (impl top φ)) :=
      BLProvable.iff_elim_left (mk_eq_mk_iff.mp htop)
    rw [one_eq_mk_top, mk_le_mk_iff]
    exact BLProvable.mp h himpl

variable (Γ) in
/-- The Lindenbaum algebra `LindenbaumAlgebra Γ` is nontrivial if and only if `Γ` is syntactically
consistent (`¬ BLProvable Γ bot`). -/
theorem nontrivial_iff_not_blProvable_bot :
    Nontrivial (LindenbaumAlgebra Γ) ↔ ¬ BLProvable Γ bot := by
  refine ⟨fun h hbot ↦ @zero_ne_one_of_nontrivial (LindenbaumAlgebra Γ) _ h
      (zero_eq_mk_bot.trans (mk_eq_one_iff.mpr hbot)),
    fun hcons ↦ ⟨⟨0, 1, fun h01 ↦ hcons (mk_eq_one_iff.mp (zero_eq_mk_bot.symm.trans h01))⟩⟩⟩

/-- Canonical descended BL-algebra homomorphism `LindenbaumAlgebra Γ → L` induced by an atomic
valuation `v : P → L` modeling `Γ`. -/
@[expose]
def lift {L : Type*} [BLAlgebra L] (v : P → L) (hΓ : ∀ ψ ∈ Γ, evalBL v ψ = 1) :
    BLHom (LindenbaumAlgebra Γ) L where
  toFun := Quotient.lift (evalBL v) fun _ _ h ↦ h.evalBL_eq_of_iff v hΓ
  map_zero' := evalBL_bot v
  map_mul' a b := Quotient.inductionOn₂ a b fun φ ψ ↦ evalBL_conj v φ ψ
  map_resid' a b := Quotient.inductionOn₂ a b fun φ ψ ↦ evalBL_impl v φ ψ

/-- Definitional unfolding of the descended homomorphism `LindenbaumAlgebra.lift v hΓ`. -/
lemma lift_def {L : Type*} [BLAlgebra L] (v : P → L) (hΓ : ∀ ψ ∈ Γ, evalBL v ψ = 1) :
    lift v hΓ =
      ⟨Quotient.lift (evalBL v) fun _ _ h ↦ h.evalBL_eq_of_iff v hΓ, evalBL_bot v,
        fun a b ↦ Quotient.inductionOn₂ a b fun φ ψ ↦ evalBL_conj v φ ψ,
        fun a b ↦ Quotient.inductionOn₂ a b fun φ ψ ↦ evalBL_impl v φ ψ⟩ := rfl

/-- Evaluating `LindenbaumAlgebra.lift v hΓ` on `mk Γ φ` yields `evalBL v φ`. -/
@[simp, grind =] lemma lift_mk {L : Type*} [BLAlgebra L] (v : P → L) (hΓ : ∀ ψ ∈ Γ, evalBL v ψ = 1)
    (φ : BLFormula P) : lift v hΓ (mk Γ φ) = evalBL v φ := rfl

/-- Any map `f : LindenbaumAlgebra Γ → L` preserving `0`, `*`, and `↠` agrees on formula classes
`mk Γ φ` with `BLFormula.evalBL` for the restricted atomic assignment `p ↦ f (mk Γ (atom p))`. -/
theorem map_mk_eq_evalBL {L : Type*} [BLAlgebra L] (f : LindenbaumAlgebra Γ → L)
    (hf0 : f 0 = 0) (hfmul : ∀ a b, f (a * b) = f a * f b)
    (hfresid : ∀ a b, f (a ↠ b) = (f a ↠ f b)) (φ : BLFormula P) :
    f (mk Γ φ) = evalBL (fun p ↦ f (mk Γ (.atom p))) φ := by
  let fHom : BLHom (LindenbaumAlgebra Γ) L := ⟨f, hf0, hfmul, hfresid⟩
  calc
    f (mk Γ φ) = fHom (evalBL (fun p ↦ mk Γ (.atom p)) φ) := by rw [evalBL_mk_atom]; rfl
    _ = evalBL (fun p ↦ f (mk Γ (.atom p))) φ := fHom.map_evalBL (fun p ↦ mk Γ (.atom p)) φ

/-- Restricting any BL-algebra homomorphism `f : BLHom (LindenbaumAlgebra Γ) L` to atomic classes
yields an atomic valuation modeling every formula `ψ ∈ Γ`. -/
lemma evalBL_hom_mk_atom_eq_one {L : Type*} [BLAlgebra L]
    (f : BLHom (LindenbaumAlgebra Γ) L) {ψ : BLFormula P} (hψ : ψ ∈ Γ) :
    evalBL (fun p ↦ f (mk Γ (.atom p))) ψ = 1 := by
  rw [← f.map_evalBL (fun p ↦ mk Γ (.atom p)) ψ, evalBL_mk_atom,
    mk_eq_one_iff.mpr (BLProvable.ax_mem hψ), f.map_one]

/-- Uniqueness of `LindenbaumAlgebra.lift` on underlying functions: any map
`f : LindenbaumAlgebra Γ → L` preserving `0`, `*`, and `↠` and extending `v : P → L` on atomic
classes equals `LindenbaumAlgebra.lift v hΓ`. -/
theorem eq_lift {L : Type*} [BLAlgebra L] (v : P → L) (hΓ : ∀ ψ ∈ Γ, evalBL v ψ = 1)
    (f : LindenbaumAlgebra Γ → L) (hf0 : f 0 = 0)
    (hfmul : ∀ a b, f (a * b) = f a * f b)
    (hfresid : ∀ a b, f (a ↠ b) = (f a ↠ f b))
    (hfat : ∀ p : P, f (mk Γ (.atom p)) = v p) : f = ⇑(lift v hΓ) := by
  have hv : (fun p ↦ f (mk Γ (.atom p))) = v := funext hfat
  funext a
  obtain ⟨φ, rfl⟩ := surjective_mk Γ a
  rw [map_mk_eq_evalBL f hf0 hfmul hfresid φ, hv, lift_mk]

/-- Universal uniqueness of `LindenbaumAlgebra.lift`: any bundled BL-algebra homomorphism
`f : BLHom (LindenbaumAlgebra Γ) L` extending `v : P → L` on atomic classes equals
`LindenbaumAlgebra.lift v hΓ`. -/
theorem eq_lift_hom {L : Type*} [BLAlgebra L] (v : P → L) (hΓ : ∀ ψ ∈ Γ, evalBL v ψ = 1)
    (f : BLHom (LindenbaumAlgebra Γ) L) (hfat : ∀ p : P, f (mk Γ (.atom p)) = v p) :
    f = lift v hΓ :=
  BLHom.ext (congrFun (eq_lift v hΓ f f.map_zero f.map_mul f.map_resid hfat))

variable (Γ) in
/-- Canonical universal bijection between bundled BL-algebra homomorphisms
`BLHom (LindenbaumAlgebra Γ) L` and atomic valuations `v : P → L` modeling `Γ`. -/
@[expose]
def homEquiv (L : Type*) [BLAlgebra L] :
    BLHom (LindenbaumAlgebra Γ) L ≃ {v : P → L // ∀ ψ ∈ Γ, evalBL v ψ = 1} where
  toFun f := ⟨fun p ↦ f (mk Γ (.atom p)), fun _ hψ ↦ evalBL_hom_mk_atom_eq_one f hψ⟩
  invFun v := lift v.val v.property
  left_inv f := (eq_lift_hom (fun p ↦ f (mk Γ (.atom p)))
    (fun _ hψ ↦ evalBL_hom_mk_atom_eq_one f hψ) f fun _ ↦ rfl).symm
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

variable (Γ) in
/-- Definitional unfolding of the universal equivalence `LindenbaumAlgebra.homEquiv Γ L`. -/
lemma homEquiv_def (L : Type*) [BLAlgebra L] :
    homEquiv Γ L =
      ⟨fun f ↦ ⟨fun p ↦ f (mk Γ (.atom p)), fun _ hψ ↦ evalBL_hom_mk_atom_eq_one f hψ⟩,
        fun v ↦ lift v.val v.property,
        fun f ↦ (eq_lift_hom (fun p ↦ f (mk Γ (.atom p)))
          (fun _ hψ ↦ evalBL_hom_mk_atom_eq_one f hψ) f fun _ ↦ rfl).symm,
        fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩ := rfl

/-- Evaluating `LindenbaumAlgebra.homEquiv` at an atomic proposition `p : P` returns
`f (mk Γ (atom p))`. -/
@[simp, grind =] lemma homEquiv_apply {L : Type*} [BLAlgebra L]
    (f : BLHom (LindenbaumAlgebra Γ) L) (p : P) :
    (homEquiv Γ L f).val p = f (mk Γ (.atom p)) := rfl

/-- Evaluating the inverse of `LindenbaumAlgebra.homEquiv` applies `LindenbaumAlgebra.lift`. -/
@[simp, grind =] lemma homEquiv_symm_apply {L : Type*} [BLAlgebra L]
    (v : {v : P → L // ∀ ψ ∈ Γ, evalBL v ψ = 1}) :
    (homEquiv Γ L).symm v = lift v.val v.property := rfl

/-- Non-vacuity witness: whenever `P` is nonempty and `L` is a nontrivial BL-algebra, the space of
BL-algebra homomorphisms `BLHom (LindenbaumAlgebra ∅) L` is nontrivial. -/
instance instNontrivialBLHomEmpty [Nonempty P] {L : Type*} [BLAlgebra L] [Nontrivial L] :
    Nontrivial (BLHom (LindenbaumAlgebra (∅ : Set (BLFormula P))) L) where
  exists_pair_ne := by
    obtain ⟨p⟩ := ‹Nonempty P›
    refine ⟨lift (fun _ ↦ (0 : L)) fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem),
      lift (fun _ ↦ (1 : L)) fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem), fun h ↦ ?_⟩
    have hp := DFunLike.congr_fun h (mk ∅ (.atom p))
    rw [lift_mk, lift_mk, evalBL_atom, evalBL_atom] at hp
    exact zero_ne_one_of_nontrivial hp

end LindenbaumAlgebra
end LindenbaumQuotient

section LindenbaumFunctorialityAndSeparation
open BLAlgebra BLFormula

namespace LindenbaumAlgebra
variable {P Q R : Type*} {Γ₁ Γ₂ Γ₃ : Set (BLFormula P)}

/-- Theory-extension BL-algebra homomorphism `LindenbaumAlgebra Γ₁ → LindenbaumAlgebra Γ₂` induced
by `Γ₁ ⊆ Γ₂`. -/
@[expose]
def ofSubset (h : Γ₁ ⊆ Γ₂) : BLHom (LindenbaumAlgebra Γ₁) (LindenbaumAlgebra Γ₂) :=
  lift (fun p ↦ mk Γ₂ (.atom p)) fun ψ hψ ↦
    (evalBL_mk_atom Γ₂ ψ).trans (mk_eq_one_iff.mpr (BLProvable.ax_mem (h hψ)))

/-- Definitional unfolding of the theory-extension homomorphism `LindenbaumAlgebra.ofSubset h`. -/
lemma ofSubset_def (h : Γ₁ ⊆ Γ₂) :
    ofSubset h =
      lift (fun p ↦ mk Γ₂ (.atom p)) fun ψ hψ ↦
        (evalBL_mk_atom Γ₂ ψ).trans (mk_eq_one_iff.mpr (BLProvable.ax_mem (h hψ))) := rfl

/-- `LindenbaumAlgebra.ofSubset` maps `mk Γ₁ φ` to `mk Γ₂ φ`. -/
@[simp, grind =] lemma ofSubset_mk (h : Γ₁ ⊆ Γ₂) (φ : BLFormula P) :
    ofSubset h (mk Γ₁ φ) = mk Γ₂ φ := evalBL_mk_atom Γ₂ φ

/-- `LindenbaumAlgebra.ofSubset` along `Set.Subset.rfl` is the identity homomorphism. -/
@[simp, grind =]
theorem ofSubset_rfl : ofSubset (Set.Subset.rfl : Γ₁ ⊆ Γ₁) = BLHom.id (LindenbaumAlgebra Γ₁) := by
  ext a; obtain ⟨φ, rfl⟩ := surjective_mk Γ₁ a; exact ofSubset_mk Set.Subset.rfl φ

/-- `LindenbaumAlgebra.ofSubset` commutes with composition of theory inclusions. -/
@[grind =]
theorem ofSubset_trans (h₁₂ : Γ₁ ⊆ Γ₂) (h₂₃ : Γ₂ ⊆ Γ₃) :
    (ofSubset h₂₃).comp (ofSubset h₁₂) = ofSubset (h₁₂.trans h₂₃) := by
  ext a; obtain ⟨φ, rfl⟩ := surjective_mk Γ₁ a
  rw [BLHom.comp_apply, ofSubset_mk, ofSubset_mk, ofSubset_mk]

/-- For `Γ₁ ⊆ Γ₂`, the deductive kernel of `LindenbaumAlgebra.ofSubset h` is a proper filter of
`LindenbaumAlgebra Γ₁` if and only if `Γ₂` is consistent (`¬ BLProvable Γ₂ bot`). -/
theorem isProperFilter_kerFilter_ofSubset (h : Γ₁ ⊆ Γ₂) :
    IsProperFilter (ofSubset h).kerFilter ↔ ¬ BLProvable Γ₂ bot := by
  rw [isProperFilter_iff, and_iff_right (ofSubset h).isFilter_kerFilter, BLHom.mem_kerFilter_iff,
    (ofSubset h).map_zero, zero_eq_mk_bot, mk_eq_one_iff]

/-- Functorial BL-algebra homomorphism `LindenbaumAlgebra ∅ → LindenbaumAlgebra ∅` induced by a
variable renaming `f : P → Q`. -/
@[expose]
def mapEmpty (f : P → Q) :
    BLHom (LindenbaumAlgebra (∅ : Set (BLFormula P)))
      (LindenbaumAlgebra (∅ : Set (BLFormula Q))) :=
  lift (fun p ↦ mk ∅ (.atom (f p))) fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)

/-- Definitional unfolding of the renaming homomorphism `LindenbaumAlgebra.mapEmpty f`. -/
lemma mapEmpty_def (f : P → Q) :
    mapEmpty f =
      lift (fun p ↦ mk ∅ (.atom (f p))) fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem) := rfl

/-- `LindenbaumAlgebra.mapEmpty f` maps `mk ∅ φ` to `mk ∅ (φ.map f)`. -/
@[simp, grind =] lemma mapEmpty_mk (f : P → Q) (φ : BLFormula P) :
    mapEmpty f (mk ∅ φ) = mk ∅ (φ.map f) := by
  rw [mapEmpty_def, lift_mk, ← evalBL_mk_atom ∅ (φ.map f), evalBL_map]; rfl

/-- `LindenbaumAlgebra.mapEmpty` sends the identity map on `P` to `BLHom.id`. -/
@[simp, grind =]
theorem mapEmpty_id :
    mapEmpty (_root_.id : P → P) = BLHom.id (LindenbaumAlgebra (∅ : Set (BLFormula P))) := by
  ext a; obtain ⟨φ, rfl⟩ := surjective_mk ∅ a
  rw [mapEmpty_mk, BLFormula.map_id, BLHom.id_apply]

/-- `LindenbaumAlgebra.mapEmpty` commutes with function composition. -/
@[grind =]
theorem mapEmpty_comp (g : Q → R) (f : P → Q) :
    (mapEmpty g).comp (mapEmpty f) = mapEmpty (g ∘ f) := by
  ext a; obtain ⟨φ, rfl⟩ := surjective_mk ∅ a
  rw [BLHom.comp_apply, mapEmpty_mk, mapEmpty_mk, mapEmpty_mk, BLFormula.map_comp]

/-- Left inverse identity `mapEmpty e.symm (mapEmpty e a) = a` for a variable bijection
`e : P ≃ Q`. -/
lemma mapEmpty_symm_apply_apply (e : P ≃ Q)
    (a : LindenbaumAlgebra (∅ : Set (BLFormula P))) :
    mapEmpty (⇑e.symm) (mapEmpty (⇑e) a) = a := by
  change ((mapEmpty e.symm).comp (mapEmpty e)) a = BLHom.id _ a
  rw [mapEmpty_comp, e.symm_comp_self, mapEmpty_id, BLHom.id_apply]

/-- Bundled BL-algebra isomorphism between free Lindenbaum algebras `LindenbaumAlgebra ∅` induced
by a bijection `e : P ≃ Q` on atomic propositional variables. -/
@[expose]
def mapEmptyEquiv (e : P ≃ Q) :
    BLEquiv (LindenbaumAlgebra (∅ : Set (BLFormula P)))
      (LindenbaumAlgebra (∅ : Set (BLFormula Q))) where
  toEquiv :=
    { toFun := mapEmpty e
      invFun := mapEmpty e.symm
      left_inv := mapEmpty_symm_apply_apply e
      right_inv := mapEmpty_symm_apply_apply e.symm }
  __ := mapEmpty e

/-- Definitional unfolding of the free-algebra isomorphism `LindenbaumAlgebra.mapEmptyEquiv e`. -/
lemma mapEmptyEquiv_def (e : P ≃ Q) :
    mapEmptyEquiv e =
      { toEquiv :=
          ⟨mapEmpty e, mapEmpty e.symm,
            mapEmpty_symm_apply_apply e, mapEmpty_symm_apply_apply e.symm⟩
        __ := mapEmpty e } := rfl

/-- `LindenbaumAlgebra.mapEmptyEquiv e` maps `mk ∅ φ` to `mk ∅ (φ.map e)`. -/
@[simp, grind =] lemma mapEmptyEquiv_mk (e : P ≃ Q) (φ : BLFormula P) :
    mapEmptyEquiv e (mk ∅ φ) = mk ∅ (φ.map e) := mapEmpty_mk e φ

/-- The inverse of `LindenbaumAlgebra.mapEmptyEquiv e` maps `mk ∅ ψ` to `mk ∅ (ψ.map e.symm)`. -/
@[grind =] lemma mapEmptyEquiv_symm_mk (e : P ≃ Q) (ψ : BLFormula Q) :
    (mapEmptyEquiv e).symm (mk ∅ ψ) = mk ∅ (ψ.map e.symm) := mapEmpty_mk e.symm ψ

/-- `LindenbaumAlgebra.mapEmptyEquiv` sends `Equiv.refl P` to `BLEquiv.refl`. -/
@[simp, grind =]
theorem mapEmptyEquiv_refl :
    mapEmptyEquiv (Equiv.refl P) = BLEquiv.refl (LindenbaumAlgebra (∅ : Set (BLFormula P))) := by
  ext a; obtain ⟨φ, rfl⟩ := surjective_mk ∅ a
  rw [mapEmptyEquiv_mk, Equiv.coe_refl, BLFormula.map_id, BLEquiv.refl_apply]

/-- `LindenbaumAlgebra.mapEmptyEquiv` commutes with `Equiv.symm`. -/
@[simp, grind =]
theorem mapEmptyEquiv_symm (e : P ≃ Q) : (mapEmptyEquiv e).symm = mapEmptyEquiv e.symm := by
  ext; rfl

/-- `LindenbaumAlgebra.mapEmptyEquiv` commutes with `Equiv.trans`. -/
@[grind =]
theorem mapEmptyEquiv_trans (e₁ : P ≃ Q) (e₂ : Q ≃ R) :
    (mapEmptyEquiv e₁).trans (mapEmptyEquiv e₂) = mapEmptyEquiv (e₁.trans e₂) := by
  ext a; obtain ⟨φ, rfl⟩ := surjective_mk ∅ a
  rw [BLEquiv.trans_apply, mapEmptyEquiv_mk, mapEmptyEquiv_mk, mapEmptyEquiv_mk]
  exact congrArg (mk ∅) (BLFormula.map_comp e₂ e₁ φ).symm

/-- Whenever `P` is nonempty, the free Lindenbaum BL-algebra `LindenbaumAlgebra ∅` is not a Gödel
algebra. -/
theorem not_isGodelAlgebra_empty [Nonempty P] :
    ¬ IsGodelAlgebra (LindenbaumAlgebra (∅ : Set (BLFormula P))) := fun hG ↦ by
  obtain ⟨p⟩ := ‹Nonempty P›
  have hle : mk ∅ (atom p) ≤ mk ∅ (conj (atom p) (atom p)) :=
    isGodelAlgebra_iff_le_mul_self.mp hG (mk ∅ (atom p))
  exact BLProvable.not_blProvable_empty_impl_conj_self p (mk_le_mk_iff.mp hle)

/-- Whenever `P` is nonempty, the free Lindenbaum BL-algebra `LindenbaumAlgebra ∅` is not an
MV-algebra. -/
theorem not_isMVAlgebra_empty [Nonempty P] :
    ¬ IsMVAlgebra (LindenbaumAlgebra (∅ : Set (BLFormula P))) := fun hMV ↦ by
  obtain ⟨p⟩ := ‹Nonempty P›
  have hle : mk ∅ (BLFormula.neg (BLFormula.neg (atom p))) ≤ mk ∅ (atom p) := by
    rw [← neg_mk, ← neg_mk]
    exact isMVAlgebra_iff_neg_neg_le.mp hMV (mk ∅ (atom p))
  exact BLProvable.not_blProvable_empty_neg_neg_impl p (mk_le_mk_iff.mp hle)

end LindenbaumAlgebra
end LindenbaumFunctorialityAndSeparation

section Completeness
open BLAlgebra BLFormula

/-- Algebraic soundness and completeness of propositional Basic Logic: `Γ ⊢ φ` holds if and only if
`evalBL v φ = 1` in every `BLAlgebra L` (in the same universe as `P`) and every atomic valuation
`v : P → L` modeling `Γ`. -/
theorem BLProvable.iff_forall_evalBL_eq_one.{u} {P : Type u} {Γ : Set (BLFormula P)}
    {φ : BLFormula P} :
    BLProvable Γ φ ↔
      ∀ (L : Type u) [BLAlgebra L] (v : P → L), (∀ ψ ∈ Γ, evalBL v ψ = 1) → evalBL v φ = 1 := by
  refine ⟨fun h _ _ v hΓ ↦ h.evalBL_eq_one v hΓ, fun h ↦ ?_⟩
  have hmod : ∀ ψ ∈ Γ, evalBL (fun p ↦ LindenbaumAlgebra.mk Γ (.atom p)) ψ = 1 := fun ψ hψ ↦ by
    rw [LindenbaumAlgebra.evalBL_mk_atom]
    exact LindenbaumAlgebra.mk_eq_one_iff.mpr (BLProvable.ax_mem hψ)
  have hφ := h (LindenbaumAlgebra Γ) (fun p ↦ LindenbaumAlgebra.mk Γ (.atom p)) hmod
  rw [LindenbaumAlgebra.evalBL_mk_atom] at hφ
  exact LindenbaumAlgebra.mk_eq_one_iff.mp hφ

/-- Universe-polymorphic algebraic soundness and completeness of propositional Basic Logic across
`BLAlgebra` models in `Type (max u w)`. -/
theorem BLProvable.iff_forall_evalBL_eq_one_ulift.{u, w} {P : Type u} {Γ : Set (BLFormula P)}
    {φ : BLFormula P} :
    BLProvable Γ φ ↔
      ∀ (L : Type (max u w)) [BLAlgebra L] (v : P → L),
        (∀ ψ ∈ Γ, evalBL v ψ = 1) → evalBL v φ = 1 := by
  refine ⟨fun h _ _ v hΓ ↦ h.evalBL_eq_one v hΓ, fun h ↦ ?_⟩
  let upHom := ULift.upBLHom.{w, u} (LindenbaumAlgebra Γ)
  let v₀ : P → LindenbaumAlgebra Γ := fun p ↦ LindenbaumAlgebra.mk Γ (.atom p)
  have hmod : ∀ ψ ∈ Γ, evalBL (fun p ↦ upHom (v₀ p)) ψ = 1 := fun ψ hψ ↦ by
    rw [← upHom.map_evalBL v₀ ψ, LindenbaumAlgebra.evalBL_mk_atom,
      LindenbaumAlgebra.mk_eq_one_iff.mpr (BLProvable.ax_mem hψ), upHom.map_one]
  have hφ := h (_root_.ULift.{w, u} (LindenbaumAlgebra Γ)) (fun p ↦ upHom (v₀ p)) hmod
  rw [← upHom.map_evalBL v₀ φ, LindenbaumAlgebra.evalBL_mk_atom] at hφ
  exact LindenbaumAlgebra.mk_eq_one_iff.mp (congrArg _root_.ULift.down hφ)

end Completeness

end PaperLib
