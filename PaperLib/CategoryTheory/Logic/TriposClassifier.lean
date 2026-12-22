module

public import PaperLib.CategoryTheory.Logic.TriposLimits

import PaperLib.CategoryTheory.Logic.ClassifierAlgebra

/-!
# Subobject Classifier and Global Truth Values of `TriposSet P`

This module constructs the subobject classifier `CategoryTheory.TriposSet.omegaObj P` with truth
arrow `CategoryTheory.TriposSet.truthHom P : terminalObj P ⟶ omegaObj P` and characteristic
morphisms `CategoryTheory.TriposSet.charHom` in the tripos-to-topos category
`CategoryTheory.TriposSet P` for an arbitrary set-based tripos `P`, establishing
`CategoryTheory.TriposSet.classifier`, `CategoryTheory.TriposSet.instHasSubobjectClassifier`, and
the canonical bijections between `terminalObj P ⟶ omegaObj P`, `Subobject (terminalObj P)`, and the
terminal fiber `P.fiber PUnit`.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `CategoryTheory.TriposSet.omegaObj`, `CategoryTheory.TriposSet.truth`,
  `CategoryTheory.TriposSet.truthHom`, `CategoryTheory.TriposSet.mono_truthHom`: truth-value object
  `Ω = (P.genericCarrier, ↔)` and monic truth morphism `1 ⟶ Ω` in `TriposSet P`.
- `CategoryTheory.TriposSet.charRel`, `CategoryTheory.TriposSet.charHom`: characteristic functional
  relation and morphism classifying the existential image predicate of a morphism `U ⟶ X`.
- `CategoryTheory.TriposSet.classifier`, `CategoryTheory.TriposSet.instHasSubobjectClassifier`:
  subobject classifier datum and global `HasSubobjectClassifier (TriposSet P)` instance.
- `CategoryTheory.TriposSet.homTerminalOmegaEquiv`,
  `CategoryTheory.TriposSet.subobjectTerminalEquiv`: canonical bijections `(1 ⟶ Ω) ≃ P(1)` and
  `Subobject 1 ≃ P(1)`.

## References

- J. M. E. Hyland, P. T. Johnstone, and A. M. Pitts (1980), *Tripos theory*, Mathematical
  Proceedings of the Cambridge Philosophical Society 88(2), 205–231.
- A. M. Pitts (2002), *Tripos theory in retrospect*, Mathematical Structures in Computer Science
  12(3), 265–279.
- J. van Oosten (2008), *Realizability: An Introduction to its Categorical Side*, Studies in Logic
  and the Foundations of Mathematics 152, Elsevier.
* Samuele Maschio, *Implicative models of intuitionistic set theory*, arXiv:2301.11740 (2023)
  (source licensed under CC BY 4.0).
-/

public section

universe w u

namespace CategoryTheory

open Limits

namespace TriposSet

section SubobjectClassifier

/-- Subobject classifier object `Ω = (P.genericCarrier, ↔)` in `TriposSet P`. -/
@[expose, reducible]
def omegaObj (P : SetTripos.{w, u}) : TriposSet P where
  carrier := P.genericCarrier
  rel :=
    (P.subst (_root_.Prod.fst : P.genericCarrier × P.genericCarrier → P.genericCarrier)
        P.genericPred ⇨
      P.subst (_root_.Prod.snd : P.genericCarrier × P.genericCarrier → P.genericCarrier)
        P.genericPred) ⊓
    (P.subst (_root_.Prod.snd : P.genericCarrier × P.genericCarrier → P.genericCarrier)
        P.genericPred ⇨
      P.subst (_root_.Prod.fst : P.genericCarrier × P.genericCarrier → P.genericCarrier)
        P.genericPred)
  symm := by
    simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def,
      _root_.Prod.fst_swap, _root_.Prod.snd_swap]
    exact le_of_eq (inf_comm _ _)
  trans := by
    simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def]
    let T := P.genericCarrier × P.genericCarrier × P.genericCarrier
    refine le_inf ?_ ?_
    · rw [le_himp_iff]
      let p1 := P.subst (fun t : T ↦ t.1) P.genericPred
      let p2 := P.subst (fun t : T ↦ t.2.1) P.genericPred
      let p3 := P.subst (fun t : T ↦ t.2.2) P.genericPred
      calc ((p1 ⇨ p2) ⊓ (p2 ⇨ p1)) ⊓ ((p2 ⇨ p3) ⊓ (p3 ⇨ p2)) ⊓ p1
          ≤ ((p1 ⇨ p2) ⊓ p1) ⊓ (p2 ⇨ p3) :=
          le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right)
            (inf_le_left.trans (inf_le_right.trans inf_le_left))
        _ ≤ p2 ⊓ (p2 ⇨ p3) := inf_le_inf_right _ himp_inf_le
        _ ≤ p3 := by rw [inf_comm]; exact himp_inf_le
    · rw [le_himp_iff]
      let p1 := P.subst (fun t : T ↦ t.1) P.genericPred
      let p2 := P.subst (fun t : T ↦ t.2.1) P.genericPred
      let p3 := P.subst (fun t : T ↦ t.2.2) P.genericPred
      calc ((p1 ⇨ p2) ⊓ (p2 ⇨ p1)) ⊓ ((p2 ⇨ p3) ⊓ (p3 ⇨ p2)) ⊓ p3
          ≤ ((p3 ⇨ p2) ⊓ p3) ⊓ (p2 ⇨ p1) :=
          le_inf (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right)
            (inf_le_left.trans (inf_le_left.trans inf_le_right))
        _ ≤ p2 ⊓ (p2 ⇨ p1) := inf_le_inf_right _ himp_inf_le
        _ ≤ p1 := by rw [inf_comm]; exact himp_inf_le

lemma omegaObj_carrier (P : SetTripos.{w, u}) :
    (omegaObj P).carrier = P.genericCarrier := rfl

lemma omegaObj_rel (P : SetTripos.{w, u}) :
    (omegaObj P).rel =
      (P.subst (_root_.Prod.fst : P.genericCarrier × P.genericCarrier → P.genericCarrier)
          P.genericPred ⇨
        P.subst (_root_.Prod.snd : P.genericCarrier × P.genericCarrier → P.genericCarrier)
          P.genericPred) ⊓
      (P.subst (_root_.Prod.snd : P.genericCarrier × P.genericCarrier → P.genericCarrier)
          P.genericPred ⇨
        P.subst (_root_.Prod.fst : P.genericCarrier × P.genericCarrier → P.genericCarrier)
          P.genericPred) := rfl

lemma omegaObj_eqDiag (P : SetTripos.{w, u}) :
    (omegaObj P).eqDiag = ⊤ := by
  rw [eqDiag_def, omegaObj_rel]
  simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def, himp_self, inf_idem]

/-- Truth functional relation `terminalObj P ⟶ omegaObj P` in `TriposSet P`. -/
def truth (P : SetTripos.{w, u}) :
    FunctionalRel (terminalObj P) (omegaObj P) where
  rel := P.subst (_root_.Prod.snd : PUnit.{u + 1} × P.genericCarrier → P.genericCarrier)
    P.genericPred
  strict := by
    rw [terminalObj_eqDiag, omegaObj_eqDiag, P.subst_top, P.subst_top, inf_idem]
    exact le_top
  relExt := by
    rw [terminalObj_rel, omegaObj_rel]
    simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def]
    exact (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)).trans
      himp_inf_le
  singleValued := by
    rw [omegaObj_rel]
    simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def]
    refine le_inf ?_ ?_
    · rw [le_himp_iff]; exact inf_le_left.trans inf_le_right
    · rw [le_himp_iff]; exact inf_le_left.trans inf_le_left
  total := by
    obtain ⟨χ_true, hχ_true⟩ := P.classifies (⊤ : P.fiber PUnit.{u + 1})
    rw [terminalObj_eqDiag, ← P.subst_id
      (P.ex (_root_.Prod.fst : PUnit.{u + 1} × P.genericCarrier → PUnit.{u + 1}) _)]
    exact P.le_subst_ex_of_witness _root_.id
      (_root_.Prod.fst : PUnit.{u + 1} × P.genericCarrier → PUnit.{u + 1})
      (fun u ↦ (u, χ_true u)) rfl (by rw [← P.subst_comp]; exact le_of_eq hχ_true.symm)

@[simp]
lemma truth_rel (P : SetTripos.{w, u}) :
    (truth P).rel =
      P.subst (_root_.Prod.snd : PUnit.{u + 1} × P.genericCarrier → P.genericCarrier)
        P.genericPred := by
  rfl

/-- Truth morphism `terminalObj P ⟶ omegaObj P` in `TriposSet P`. -/
def truthHom (P : SetTripos.{w, u}) : terminalObj P ⟶ omegaObj P :=
  _root_.Quotient.mk (functionalRelSetoid (terminalObj P) (omegaObj P)) (truth P)

/-- The truth morphism `truthHom P : terminalObj P ⟶ omegaObj P` is a monomorphism. -/
instance mono_truthHom (P : SetTripos.{w, u}) : Mono (truthHom P) where
  right_cancellation _ _ _ := (isTerminalTerminalObj P).hom_ext _ _

/-- Characteristic functional relation `X ⟶ omegaObj P` of `M : FunctionalRel U X`. -/
def charRel {P : SetTripos.{w, u}} {U X : TriposSet P} (M : FunctionalRel U X) :
    FunctionalRel X (omegaObj P) where
  rel :=
    P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier) X.eqDiag ⊓
      ((P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
          (P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) M.rel) ⇨
        P.subst (_root_.Prod.snd : X.carrier × P.genericCarrier → P.genericCarrier)
          P.genericPred) ⊓
      (P.subst (_root_.Prod.snd : X.carrier × P.genericCarrier → P.genericCarrier)
          P.genericPred ⇨
        P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
          (P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) M.rel)))
  strict := by
    rw [omegaObj_eqDiag, P.subst_top]
    exact le_inf inf_le_left le_top
  relExt := by
    rw [omegaObj_rel]
    simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def]
    let T := X.carrier × X.carrier × P.genericCarrier × P.genericCarrier
    let φ := P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) M.rel
    have hφ_ext : ∀ (x₁ x₂ : T → X.carrier),
        P.subst x₁ φ ⊓ P.subst (fun t : T ↦ (x₁ t, x₂ t)) X.rel ≤ P.subst x₂ φ := fun x₁ x₂ ↦ by
      dsimp only [φ]
      refine P.subst_ex_inf_le x₁ (_root_.Prod.snd : U.carrier × X.carrier → X.carrier)
        M.rel _ _ ?_
      rw [← P.subst_comp, ← P.subst_comp]
      let Q := {q : T × (U.carrier × X.carrier) // x₁ q.1 = q.2.2}
      refine P.le_subst_ex_of_witness (fun q : Q ↦ x₂ q.val.1)
        (_root_.Prod.snd : U.carrier × X.carrier → X.carrier)
        (fun q : Q ↦ (q.val.2.1, x₂ q.val.1)) rfl ?_
      simp only [Function.comp_def]
      have hm : P.subst (fun q : Q ↦ (q.val.2.1, x₁ q.val.1)) M.rel =
          P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2)) M.rel := by
        congr 2; funext q; exact Prod.ext rfl q.property
      refine le_trans ?_
        (M.subst_relExt (fun q : Q ↦ q.val.2.1) (fun q ↦ q.val.2.1)
          (fun q ↦ x₁ q.val.1) (fun q ↦ x₂ q.val.1))
      rw [← hm]
      exact le_inf
        (le_inf
          (inf_le_left.trans (M.subst_strict_rel_left (fun q : Q ↦ q.val.2.1) (fun q ↦ x₁ q.val.1)))
          inf_le_left)
        inf_le_right
    refine le_inf ((inf_le_left.trans inf_le_left).trans (X.subst_rel_le_eqDiag_left _ _)) ?_
    refine le_inf ?_ ?_
    · rw [le_himp_iff]
      have h1 : P.subst (fun t : T ↦ (t.1, t.2.1)) X.rel ⊓ P.subst (fun t : T ↦ t.1) φ ≤
          P.subst (fun t : T ↦ t.2.1) φ :=
        (le_of_eq (inf_comm _ _)).trans (hφ_ext (fun t ↦ t.1) (fun t ↦ t.2.1))
      have h2 : P.subst (fun t : T ↦ t.2.1) φ ⊓
          (P.subst (fun t : T ↦ t.2.1) φ ⇨ P.subst (fun t : T ↦ t.2.2.1) P.genericPred) ≤
          P.subst (fun t : T ↦ t.2.2.1) P.genericPred :=
        (le_of_eq (inf_comm _ _)).trans himp_inf_le
      have h3 : P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⊓
          (P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨
            P.subst (fun t : T ↦ t.2.2.2) P.genericPred) ≤
          P.subst (fun t : T ↦ t.2.2.2) P.genericPred :=
        (le_of_eq (inf_comm _ _)).trans himp_inf_le
      calc (P.subst (fun t : T ↦ (t.1, t.2.1)) X.rel ⊓
              (P.subst (fun t : T ↦ t.2.1) X.eqDiag ⊓
                ((P.subst (fun t : T ↦ t.2.1) φ ⇨ P.subst (fun t : T ↦ t.2.2.1) P.genericPred) ⊓
                  (P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨ P.subst (fun t : T ↦ t.2.1) φ))) ⊓
              ((P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨
                  P.subst (fun t : T ↦ t.2.2.2) P.genericPred) ⊓
                (P.subst (fun t : T ↦ t.2.2.2) P.genericPred ⇨
                  P.subst (fun t : T ↦ t.2.2.1) P.genericPred))) ⊓
            P.subst (fun t : T ↦ t.1) φ
          ≤ ((P.subst (fun t : T ↦ (t.1, t.2.1)) X.rel ⊓ P.subst (fun t : T ↦ t.1) φ) ⊓
              (P.subst (fun t : T ↦ t.2.1) φ ⇨ P.subst (fun t : T ↦ t.2.2.1) P.genericPred)) ⊓
            (P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨
              P.subst (fun t : T ↦ t.2.2.2) P.genericPred) :=
          le_inf (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right)
            (inf_le_left.trans
              (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))))
            (inf_le_left.trans (inf_le_right.trans inf_le_left))
        _ ≤ (P.subst (fun t : T ↦ t.2.1) φ ⊓
              (P.subst (fun t : T ↦ t.2.1) φ ⇨ P.subst (fun t : T ↦ t.2.2.1) P.genericPred)) ⊓
            (P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨
              P.subst (fun t : T ↦ t.2.2.2) P.genericPred) :=
          inf_le_inf_right _ (inf_le_inf_right _ h1)
        _ ≤ P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⊓
              (P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨
                P.subst (fun t : T ↦ t.2.2.2) P.genericPred) :=
          inf_le_inf_right _ h2
        _ ≤ P.subst (fun t : T ↦ t.2.2.2) P.genericPred := h3
    · rw [le_himp_iff]
      have h1 : P.subst (fun t : T ↦ t.2.2.2) P.genericPred ⊓
          (P.subst (fun t : T ↦ t.2.2.2) P.genericPred ⇨
            P.subst (fun t : T ↦ t.2.2.1) P.genericPred) ≤
          P.subst (fun t : T ↦ t.2.2.1) P.genericPred :=
        (le_of_eq (inf_comm _ _)).trans himp_inf_le
      have h2 : P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⊓
          (P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨ P.subst (fun t : T ↦ t.2.1) φ) ≤
          P.subst (fun t : T ↦ t.2.1) φ :=
        (le_of_eq (inf_comm _ _)).trans himp_inf_le
      calc (P.subst (fun t : T ↦ (t.1, t.2.1)) X.rel ⊓
              (P.subst (fun t : T ↦ t.2.1) X.eqDiag ⊓
                ((P.subst (fun t : T ↦ t.2.1) φ ⇨ P.subst (fun t : T ↦ t.2.2.1) P.genericPred) ⊓
                  (P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨ P.subst (fun t : T ↦ t.2.1) φ))) ⊓
              ((P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨
                  P.subst (fun t : T ↦ t.2.2.2) P.genericPred) ⊓
                (P.subst (fun t : T ↦ t.2.2.2) P.genericPred ⇨
                  P.subst (fun t : T ↦ t.2.2.1) P.genericPred))) ⊓
            P.subst (fun t : T ↦ t.2.2.2) P.genericPred
          ≤ ((P.subst (fun t : T ↦ t.2.2.2) P.genericPred ⊓
              (P.subst (fun t : T ↦ t.2.2.2) P.genericPred ⇨
                P.subst (fun t : T ↦ t.2.2.1) P.genericPred)) ⊓
              (P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨ P.subst (fun t : T ↦ t.2.1) φ)) ⊓
            P.subst (fun t : T ↦ (t.2.1, t.1)) X.rel :=
          le_inf (le_inf (le_inf inf_le_right
            (inf_le_left.trans (inf_le_right.trans inf_le_right)))
            (inf_le_left.trans
              (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))))
            ((inf_le_left.trans (inf_le_left.trans inf_le_left)).trans (X.subst_swap_rel _ _))
        _ ≤ (P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⊓
              (P.subst (fun t : T ↦ t.2.2.1) P.genericPred ⇨ P.subst (fun t : T ↦ t.2.1) φ)) ⊓
            P.subst (fun t : T ↦ (t.2.1, t.1)) X.rel :=
          inf_le_inf_right _ (inf_le_inf_right _ h1)
        _ ≤ P.subst (fun t : T ↦ t.2.1) φ ⊓ P.subst (fun t : T ↦ (t.2.1, t.1)) X.rel :=
          inf_le_inf_right _ h2
        _ ≤ P.subst (fun t : T ↦ t.1) φ := hφ_ext (fun t ↦ t.2.1) (fun t ↦ t.1)
  singleValued := by
    rw [omegaObj_rel]
    simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def]
    let T := X.carrier × P.genericCarrier × P.genericCarrier
    let φ := P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) M.rel
    refine le_inf ?_ ?_
    · rw [le_himp_iff]
      calc (P.subst (fun t : T ↦ t.1) X.eqDiag ⊓
              ((P.subst (fun t : T ↦ t.1) φ ⇨ P.subst (fun t : T ↦ t.2.1) P.genericPred) ⊓
                (P.subst (fun t : T ↦ t.2.1) P.genericPred ⇨ P.subst (fun t : T ↦ t.1) φ))) ⊓
            (P.subst (fun t : T ↦ t.1) X.eqDiag ⊓
              ((P.subst (fun t : T ↦ t.1) φ ⇨ P.subst (fun t : T ↦ t.2.2) P.genericPred) ⊓
                (P.subst (fun t : T ↦ t.2.2) P.genericPred ⇨ P.subst (fun t : T ↦ t.1) φ))) ⊓
            P.subst (fun t : T ↦ t.2.1) P.genericPred
          ≤ (P.subst (fun t : T ↦ t.2.1) P.genericPred ⊓
              (P.subst (fun t : T ↦ t.2.1) P.genericPred ⇨ P.subst (fun t : T ↦ t.1) φ)) ⊓
            (P.subst (fun t : T ↦ t.1) φ ⇨ P.subst (fun t : T ↦ t.2.2) P.genericPred) :=
          le_inf (le_inf inf_le_right
            (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_right))))
            (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
        _ ≤ P.subst (fun t : T ↦ t.1) φ ⊓
              (P.subst (fun t : T ↦ t.1) φ ⇨ P.subst (fun t : T ↦ t.2.2) P.genericPred) :=
          inf_le_inf_right _ ((le_of_eq (inf_comm _ _)).trans himp_inf_le)
        _ ≤ P.subst (fun t : T ↦ t.2.2) P.genericPred :=
          (le_of_eq (inf_comm _ _)).trans himp_inf_le
    · rw [le_himp_iff]
      calc (P.subst (fun t : T ↦ t.1) X.eqDiag ⊓
              ((P.subst (fun t : T ↦ t.1) φ ⇨ P.subst (fun t : T ↦ t.2.1) P.genericPred) ⊓
                (P.subst (fun t : T ↦ t.2.1) P.genericPred ⇨ P.subst (fun t : T ↦ t.1) φ))) ⊓
            (P.subst (fun t : T ↦ t.1) X.eqDiag ⊓
              ((P.subst (fun t : T ↦ t.1) φ ⇨ P.subst (fun t : T ↦ t.2.2) P.genericPred) ⊓
                (P.subst (fun t : T ↦ t.2.2) P.genericPred ⇨ P.subst (fun t : T ↦ t.1) φ))) ⊓
            P.subst (fun t : T ↦ t.2.2) P.genericPred
          ≤ (P.subst (fun t : T ↦ t.2.2) P.genericPred ⊓
              (P.subst (fun t : T ↦ t.2.2) P.genericPred ⇨ P.subst (fun t : T ↦ t.1) φ)) ⊓
            (P.subst (fun t : T ↦ t.1) φ ⇨ P.subst (fun t : T ↦ t.2.1) P.genericPred) :=
          le_inf (le_inf inf_le_right
            (inf_le_left.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))
            (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_left)))
        _ ≤ P.subst (fun t : T ↦ t.1) φ ⊓
              (P.subst (fun t : T ↦ t.1) φ ⇨ P.subst (fun t : T ↦ t.2.1) P.genericPred) :=
          inf_le_inf_right _ ((le_of_eq (inf_comm _ _)).trans himp_inf_le)
        _ ≤ P.subst (fun t : T ↦ t.2.1) P.genericPred :=
          (le_of_eq (inf_comm _ _)).trans himp_inf_le
  total := by
    let φ := P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) M.rel
    obtain ⟨χ_m, hχ_m⟩ := P.classifies φ
    rw [← P.subst_id (P.ex (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier) _)]
    refine P.le_subst_ex_of_witness _root_.id
      (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier) (fun x ↦ (x, χ_m x)) rfl ?_
    simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def, P.subst_id]
    rw [hχ_m, himp_self, inf_idem, inf_top_eq]

@[simp]
lemma charRel_rel {P : SetTripos.{w, u}} {U X : TriposSet P} (M : FunctionalRel U X) :
    (charRel M).rel =
      P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier) X.eqDiag ⊓
        ((P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
            (P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) M.rel) ⇨
          P.subst (_root_.Prod.snd : X.carrier × P.genericCarrier → P.genericCarrier)
            P.genericPred) ⊓
        (P.subst (_root_.Prod.snd : X.carrier × P.genericCarrier → P.genericCarrier)
            P.genericPred ⇨
          P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
            (P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) M.rel))) := by
  rfl

/-- Characteristic morphism `X ⟶ omegaObj P` of `m : U ⟶ X` in `TriposSet P`. -/
def charHom {P : SetTripos.{w, u}} {U X : TriposSet P} (m : U ⟶ X) : X ⟶ omegaObj P :=
  _root_.Quotient.lift
    (fun M ↦ _root_.Quotient.mk (functionalRelSetoid X (omegaObj P)) (charRel M))
    (fun _ _ h ↦ by rw [functionalRelSetoid_rel_eq h]) m

@[simp]
lemma charHom_mk {P : SetTripos.{w, u}} {U X : TriposSet P} (M : FunctionalRel U X) :
    charHom (_root_.Quotient.mk (functionalRelSetoid U X) M) =
      _root_.Quotient.mk (functionalRelSetoid X (omegaObj P)) (charRel M) := by
  rfl

/-- Canonical subobject classifier `Subobject.Classifier (TriposSet P)` with truth-value object
`omegaObj P` and truth morphism `truthHom P`. -/
noncomputable def classifier (P : SetTripos.{w, u}) : Subobject.Classifier (TriposSet P) := by
  let t := isTerminalTerminalObj P
  let χ : ∀ {U X : TriposSet P} (m : U ⟶ X) [Mono m], X ⟶ omegaObj P :=
    fun m ↦ charHom m
  have hcomm_rel : ∀ {U X : TriposSet P} (M : FunctionalRel U X),
      FunctionalRel.comp M (charRel M) =
        FunctionalRel.comp (terminalFrom U) (truth P) :=
    fun {U X} M ↦ by
    refine FunctionalRel.eq_of_le ?_
    simp only [FunctionalRel.comp_rel, charRel_rel, terminalFrom_rel, truth_rel]
    rw [P.ex_le_iff]
    let T := U.carrier × X.carrier × P.genericCarrier
    refine P.le_subst_ex_of_witness
      (fun q : T ↦ (q.1, q.2.2))
      (fun s : U.carrier × (terminalObj P).carrier × P.genericCarrier ↦ (s.1, s.2.2))
      (fun q : T ↦ (q.1, PUnit.unit, q.2.2)) rfl ?_
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    have hMφ : P.subst (fun q : T ↦ (q.1, q.2.1)) M.rel ≤
        P.subst (fun q : T ↦ q.2.1) (P.ex _root_.Prod.snd M.rel) :=
      P.le_subst_ex_of_witness (fun q : T ↦ q.2.1) _root_.Prod.snd
        (fun q : T ↦ (q.1, q.2.1)) rfl le_rfl
    have hgen : P.subst (fun q : T ↦ (q.1, q.2.1)) M.rel ⊓
        (P.subst (fun q : T ↦ (q.2.1, q.2.2))
          ((P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
              (P.ex _root_.Prod.snd M.rel) ⇨
            P.subst (_root_.Prod.snd : X.carrier × P.genericCarrier → P.genericCarrier)
              P.genericPred) ⊓
          (P.subst (_root_.Prod.snd : X.carrier × P.genericCarrier → P.genericCarrier)
              P.genericPred ⇨
            P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
              (P.ex _root_.Prod.snd M.rel)))) ≤
        P.subst (fun q : T ↦ q.2.2) P.genericPred := by
      simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def]
      exact (inf_le_inf hMφ inf_le_left).trans ((le_of_eq (inf_comm _ _)).trans himp_inf_le)
    rw [P.subst_inf] at hgen
    exact le_inf ((inf_le_left.trans (M.subst_strict_rel_left _ _)).trans
      (U.subst_rel_le_eqDiag_left _ _))
      ((le_inf inf_le_left
        (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
          (inf_le_right.trans (inf_le_right.trans inf_le_right)))).trans hgen)
  have hcomm : ∀ {U X : TriposSet P} (m : U ⟶ X) [Mono m],
      m ≫ χ m = t.from U ≫ truthHom P := fun {U X} m _ ↦ by
    let m' : U ⟶ X := _root_.Quotient.mk _ m.out
    let c' : X ⟶ omegaObj P := _root_.Quotient.mk _ (charRel m.out)
    let u' : U ⟶ terminalObj P := _root_.Quotient.mk _ (terminalFrom U)
    have h0 : m' ≫ c' = u' ≫ truthHom P :=
      congrArg (_root_.Quotient.mk (functionalRelSetoid U (omegaObj P)))
        (hcomm_rel m.out)
    have hχ_eq : χ m = c' := by
      dsimp only [χ, c']
      conv_lhs => rw [← _root_.Quotient.out_eq m, charHom_mk]
    rw [t.hom_ext (t.from U) u', hχ_eq]
    simpa [m', _root_.Quotient.out_eq] using h0
  let pRel : ∀ {U X : TriposSet P} (m : U ⟶ X) [Mono m] (c : PullbackCone (χ m) (truthHom P)),
      FunctionalRel c.pt U := fun {U X} m _ c ↦
    { rel := P.ex (fun s : c.pt.carrier × U.carrier × X.carrier ↦ (s.1, s.2.1))
        (P.subst (fun s ↦ (s.1, s.2.2)) c.fst.out.rel ⊓
          P.subst (fun s ↦ (s.2.1, s.2.2)) m.out.rel)
      strict := by
        rw [P.ex_le_iff, P.subst_inf, ← P.subst_comp, ← P.subst_comp]
        exact le_inf (inf_le_left.trans (c.fst.out.subst_strict_left _ _))
          (inf_le_right.trans (m.out.subst_strict_left _ _))
      relExt := by
        let body := P.subst (fun s : c.pt.carrier × U.carrier × X.carrier ↦ (s.1, s.2.2))
            c.fst.out.rel ⊓
          P.subst (fun s : c.pt.carrier × U.carrier × X.carrier ↦ (s.2.1, s.2.2)) m.out.rel
        let π : c.pt.carrier × U.carrier × X.carrier → c.pt.carrier × U.carrier :=
          fun s ↦ (s.1, s.2.1)
        rw [inf_right_comm, inf_comm]
        refine P.subst_ex_inf_le
          (fun t : c.pt.carrier × c.pt.carrier × U.carrier × U.carrier ↦ (t.2.1, t.2.2.1))
          π body _ _ ?_
        rw [← P.subst_comp]
        let Q := {q : (c.pt.carrier × c.pt.carrier × U.carrier × U.carrier) ×
          (c.pt.carrier × U.carrier × X.carrier) // (q.1.2.1, q.1.2.2.1) = (q.2.1, q.2.2.1)}
        refine P.le_subst_ex_of_witness
          (fun q : Q ↦ (q.val.1.1, q.val.1.2.2.2))
          π (fun q : Q ↦ (q.val.1.1, q.val.1.2.2.2, q.val.2.2.2)) rfl ?_
        simp only [body, P.subst_inf, ← P.subst_comp, Function.comp_def]
        refine le_inf ?_ ?_
        · have hf : P.subst (fun q : Q ↦ (q.val.1.2.1, q.val.2.2.2)) c.fst.out.rel =
              P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2.2)) c.fst.out.rel := by
            congr 2; funext q; exact Prod.ext (Prod.ext_iff.mp q.property).1 rfl
          refine le_trans ?_
            (c.fst.out.subst_relExt (fun q : Q ↦ q.val.1.1) (fun q ↦ q.val.1.2.1)
              (fun q ↦ q.val.2.2.2) (fun q ↦ q.val.2.2.2))
          refine le_inf (le_inf (inf_le_right.trans inf_le_left) ?_) ?_
          · rw [hf]; exact inf_le_left.trans inf_le_left
          · exact (inf_le_left.trans inf_le_left).trans
              (c.fst.out.subst_strict_rel_right _ _)
        · have hm : P.subst (fun q : Q ↦ (q.val.1.2.2.1, q.val.2.2.2)) m.out.rel =
              P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.2.2.2)) m.out.rel := by
            congr 2; funext q; exact Prod.ext (Prod.ext_iff.mp q.property).2 rfl
          refine le_trans ?_
            (m.out.subst_relExt (fun q : Q ↦ q.val.1.2.2.2) (fun q ↦ q.val.1.2.2.1)
              (fun q ↦ q.val.2.2.2) (fun q ↦ q.val.2.2.2))
          refine le_inf (le_inf ((inf_le_right.trans inf_le_right).trans
            (U.subst_swap_rel _ _)) ?_) ?_
          · rw [hm]; exact inf_le_left.trans inf_le_right
          · exact (inf_le_left.trans inf_le_right).trans
              (m.out.subst_strict_rel_right _ _)
      singleValued := by
        let body := P.subst (fun s : c.pt.carrier × U.carrier × X.carrier ↦ (s.1, s.2.2))
            c.fst.out.rel ⊓
          P.subst (fun s : c.pt.carrier × U.carrier × X.carrier ↦ (s.2.1, s.2.2)) m.out.rel
        let π : c.pt.carrier × U.carrier × X.carrier → c.pt.carrier × U.carrier :=
          fun s ↦ (s.1, s.2.1)
        refine P.subst_ex_inf_le
          (fun t : c.pt.carrier × U.carrier × U.carrier ↦ (t.1, t.2.1)) π body _ _ ?_
        rw [inf_comm, ← P.subst_comp]
        refine P.subst_ex_inf_le _ π body _ _ ?_
        simp only [body, P.subst_inf, ← P.subst_comp, Function.comp_def]
        let Q₁ := {q : (c.pt.carrier × U.carrier × U.carrier) ×
          (c.pt.carrier × U.carrier × X.carrier) // (q.1.1, q.1.2.1) = (q.2.1, q.2.2.1)}
        let Q := {r : Q₁ × (c.pt.carrier × U.carrier × X.carrier) //
          (r.1.val.1.1, r.1.val.1.2.2) = (r.2.1, r.2.2.1)}
        have hinj := @injective_of_mono P U X m.out
          ((_root_.Quotient.out_eq m).symm ▸ ‹Mono m›)
        have hx : P.subst (fun r : Q ↦ (r.val.2.1, r.val.2.2.2)) c.fst.out.rel ⊓
            P.subst (fun r : Q ↦ (r.val.2.1, r.val.1.val.2.2.2)) c.fst.out.rel ≤
            P.subst (fun r : Q ↦ (r.val.2.2.2, r.val.1.val.2.2.2)) X.rel :=
          c.fst.out.subst_singleValued (fun r : Q ↦ r.val.2.1)
            (fun r ↦ r.val.2.2.2) (fun r ↦ r.val.1.val.2.2.2)
        have hf1 : P.subst (fun r : Q ↦ (r.val.1.val.2.1, r.val.1.val.2.2.2)) c.fst.out.rel =
            P.subst (fun r : Q ↦ (r.val.2.1, r.val.1.val.2.2.2)) c.fst.out.rel := by
          congr 2; funext r
          exact Prod.ext ((Prod.ext_iff.mp r.val.1.property).1.symm.trans
              (Prod.ext_iff.mp r.property).1) rfl
        have hm2 : P.subst (fun r : Q ↦ (r.val.2.2.1, r.val.2.2.2)) m.out.rel ⊓
            P.subst (fun r : Q ↦ (r.val.2.2.2, r.val.1.val.2.2.2)) X.rel ≤
            P.subst (fun r : Q ↦ (r.val.2.2.1, r.val.1.val.2.2.2)) m.out.rel := by
          refine le_trans ?_
            (m.out.subst_relExt (fun r : Q ↦ r.val.2.2.1) (fun r ↦ r.val.2.2.1)
              (fun r ↦ r.val.2.2.2) (fun r ↦ r.val.1.val.2.2.2))
          exact le_inf (le_inf (inf_le_left.trans (m.out.subst_strict_rel_left _ _)) inf_le_left)
            inf_le_right
        let k : Q → U.carrier × U.carrier × X.carrier :=
          fun r ↦ (r.val.1.val.2.2.1, r.val.2.2.1, r.val.1.val.2.2.2)
        have hsub := (P.subst k).monotone hinj
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, k] at hsub
        have hu_eq : P.subst (fun r : Q ↦ (r.val.1.val.2.2.1, r.val.2.2.1)) U.rel =
            P.subst (fun r : Q ↦ (r.val.1.val.1.2.1, r.val.1.val.1.2.2)) U.rel := by
          congr 2; funext r
          exact Prod.ext (Prod.ext_iff.mp r.val.1.property).2.symm
              (Prod.ext_iff.mp r.property).2.symm
        rw [← hu_eq]
        refine le_trans ?_ hsub
        refine le_inf (inf_le_right.trans inf_le_right) ?_
        refine (le_inf (inf_le_left.trans inf_le_right) ?_).trans hm2
        rw [hf1]
        exact (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_right.trans inf_le_left)).trans hx
      total := by
        have hcond : FunctionalRel.comp c.fst.out (charRel m.out) =
            FunctionalRel.comp c.snd.out (truth P) := by
          let f1 : c.pt ⟶ X := _root_.Quotient.mk _ c.fst.out
          let f2 : X ⟶ omegaObj P := _root_.Quotient.mk _ (charRel m.out)
          let g1 : c.pt ⟶ terminalObj P := _root_.Quotient.mk _ c.snd.out
          have hχ_eq : χ m = f2 := by
            dsimp only [χ, f2]
            conv_lhs => rw [← _root_.Quotient.out_eq m, charHom_mk]
          have h0 : f1 ≫ f2 = g1 ≫ truthHom P := by
            calc f1 ≫ f2 = c.fst ≫ χ m := by
                  rw [← hχ_eq]; dsimp only [f1]; rw [_root_.Quotient.out_eq]
              _ = c.snd ≫ truthHom P := c.condition
              _ = g1 ≫ truthHom P := by rw [t.hom_ext c.snd g1]
          exact functionalRelSetoid_rel_eq (_root_.Quotient.exact h0)
        let φ := P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) m.out.rel
        obtain ⟨χ_m, hχ_m⟩ := P.classifies φ
        have hF_le : c.fst.out.rel ≤ P.subst _root_.Prod.snd φ := by
          have h1 : c.fst.out.rel ≤
              P.subst (fun p : c.pt.carrier × X.carrier ↦ (p.1, χ_m p.2))
                (FunctionalRel.comp c.fst.out (charRel m.out)).rel := by
            simp only [FunctionalRel.comp_rel, charRel_rel]
            refine P.le_subst_ex_of_witness
              (fun p : c.pt.carrier × X.carrier ↦ (p.1, χ_m p.2))
              (fun t : c.pt.carrier × X.carrier × P.genericCarrier ↦ (t.1, t.2.2))
              (fun p : c.pt.carrier × X.carrier ↦ (p.1, p.2, χ_m p.2)) rfl ?_
            simp only [P.subst_inf]
            have hfst : P.subst (fun p : c.pt.carrier × X.carrier ↦ (p.1, p.2, χ_m p.2))
                (P.subst (fun t : c.pt.carrier × X.carrier × P.genericCarrier ↦ (t.1, t.2.1))
                  c.fst.out.rel) = c.fst.out.rel := by
              simp only [← P.subst_comp, Function.comp_def, P.subst_id]
            have hsnd_eq : P.subst (fun p : c.pt.carrier × X.carrier ↦ (p.1, p.2, χ_m p.2))
                (P.subst (fun t : c.pt.carrier × X.carrier × P.genericCarrier ↦ (t.2.1, t.2.2))
                  (P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
                    X.eqDiag)) =
                P.subst _root_.Prod.snd X.eqDiag := by
              rw [← P.subst_comp, ← P.subst_comp]
            have hsnd_imp1 : P.subst (fun p : c.pt.carrier × X.carrier ↦ (p.1, p.2, χ_m p.2))
                (P.subst (fun t : c.pt.carrier × X.carrier × P.genericCarrier ↦ (t.2.1, t.2.2))
                  (P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier) φ ⇨
                    P.subst (_root_.Prod.snd : X.carrier × P.genericCarrier → P.genericCarrier)
                      P.genericPred)) =
                (P.subst _root_.Prod.snd φ ⇨ P.subst _root_.Prod.snd φ) := by
              simp only [P.subst_himp, ← P.subst_comp, Function.comp_def]
              have hgp : P.subst (fun p : c.pt.carrier × X.carrier ↦ χ_m p.2) P.genericPred =
                  P.subst _root_.Prod.snd φ := by
                rw [← hχ_m, ← P.subst_comp]
              rw [hgp]
            have hsnd_imp2 : P.subst (fun p : c.pt.carrier × X.carrier ↦ (p.1, p.2, χ_m p.2))
                (P.subst (fun t : c.pt.carrier × X.carrier × P.genericCarrier ↦ (t.2.1, t.2.2))
                  (P.subst (_root_.Prod.snd : X.carrier × P.genericCarrier → P.genericCarrier)
                      P.genericPred ⇨
                    P.subst (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier) φ)) =
                (P.subst _root_.Prod.snd φ ⇨ P.subst _root_.Prod.snd φ) := by
              simp only [P.subst_himp, ← P.subst_comp, Function.comp_def]
              have hgp : P.subst (fun p : c.pt.carrier × X.carrier ↦ χ_m p.2) P.genericPred =
                  P.subst _root_.Prod.snd φ := by
                rw [← hχ_m, ← P.subst_comp]
              rw [hgp]
            rw [hfst, hsnd_eq, hsnd_imp1, hsnd_imp2, himp_self, inf_idem, inf_top_eq]
            exact le_inf le_rfl (c.fst.out.strict.trans inf_le_right)
          have h2 : P.subst (fun p : c.pt.carrier × X.carrier ↦ (p.1, χ_m p.2))
              (FunctionalRel.comp c.snd.out (truth P)).rel ≤
              P.subst _root_.Prod.snd φ := by
            simp only [FunctionalRel.comp_rel, truth_rel]
            rw [← P.subst_comp,
              ← inf_top_eq (P.subst (fun p : c.pt.carrier × X.carrier ↦ (p.1, χ_m p.2)) _)]
            refine P.subst_ex_inf_le (fun p : c.pt.carrier × X.carrier ↦ (p.1, χ_m p.2))
              (fun t : c.pt.carrier × (terminalObj P).carrier × P.genericCarrier ↦
                (t.1, t.2.2)) _ ⊤ _ ?_
            rw [P.subst_top, inf_top_eq, ← P.subst_comp]
            let Q := {q : (c.pt.carrier × X.carrier) ×
              (c.pt.carrier × (terminalObj P).carrier × P.genericCarrier) //
              (q.1.1, χ_m q.1.2) = (q.2.1, q.2.2.2)}
            simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
            have hgen : P.subst (fun q : Q ↦ q.val.2.2.2) P.genericPred =
                P.subst (fun q : Q ↦ q.val.1.2) (P.subst χ_m P.genericPred) := by
              rw [← P.subst_comp]; congr 2; funext q; exact (Prod.ext_iff.mp q.property).2.symm
            rw [hgen, hχ_m]
            exact inf_le_right
          exact h1.trans ((le_of_eq (congrArg (fun K ↦ P.subst _ K.rel) hcond)).trans h2)
        refine c.fst.out.total.trans ?_
        rw [P.ex_le_iff]
        have hF2 : c.fst.out.rel ≤ c.fst.out.rel ⊓ P.subst _root_.Prod.snd φ :=
          le_inf le_rfl hF_le
        refine hF2.trans ?_
        dsimp only [φ]
        rw [inf_comm]
        refine P.subst_ex_inf_le (_root_.Prod.snd : c.pt.carrier × X.carrier → X.carrier)
          (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) m.out.rel _ _ ?_
        rw [← P.subst_comp]
        let Q := {q : (c.pt.carrier × X.carrier) × (U.carrier × X.carrier) // q.1.2 = q.2.2}
        refine P.le_subst_ex_of_witness
          (_root_.Prod.fst ∘ fun q : Q ↦ q.val.1)
          (_root_.Prod.fst : c.pt.carrier × U.carrier → c.pt.carrier)
          (fun q : Q ↦ (q.val.1.1, q.val.2.1)) rfl ?_
        refine P.le_subst_ex_of_witness
          (fun q : Q ↦ (q.val.1.1, q.val.2.1))
          (fun s : c.pt.carrier × U.carrier × X.carrier ↦ (s.1, s.2.1))
          (fun q : Q ↦ (q.val.1.1, q.val.2.1, q.val.1.2)) rfl ?_
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        have hm : P.subst (fun q : Q ↦ (q.val.2.1, q.val.1.2)) m.out.rel =
            P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2)) m.out.rel := by
          congr 2; funext q; exact Prod.ext rfl q.property
        rw [hm]
        exact (le_of_eq (inf_comm _ _)).trans le_rfl }
  refine Subobject.Classifier.mkOfTerminalΩ₀ (terminalObj P) t
    (omegaObj P) (truthHom P) χ (fun {U X} m _ ↦ ?_) (fun {U X} m _ χ' hχ' ↦ ?_)
  · refine IsPullback.of_isLimit' ⟨hcomm m⟩ ?_
    refine PullbackCone.IsLimit.mk _
      (fun c ↦ _root_.Quotient.mk _ (pRel m c))
      (fun c ↦ by
        let p' : c.pt ⟶ U := _root_.Quotient.mk _ (pRel m c)
        let m' : U ⟶ X := _root_.Quotient.mk _ m.out
        let f' : c.pt ⟶ X := _root_.Quotient.mk _ c.fst.out
        have h0 : p' ≫ m' = f' := by
          refine congrArg (_root_.Quotient.mk (functionalRelSetoid c.pt X))
            (FunctionalRel.eq_of_le ?_)
          rw [FunctionalRel.comp_rel]
          dsimp only [pRel]
          rw [P.ex_le_iff]
          refine P.subst_ex_inf_le
            (fun t : c.pt.carrier × U.carrier × X.carrier ↦ (t.1, t.2.1))
            (fun s : c.pt.carrier × U.carrier × X.carrier ↦ (s.1, s.2.1)) _ _ _ ?_
          rw [← P.subst_comp]
          let Q := {q : (c.pt.carrier × U.carrier × X.carrier) ×
            (c.pt.carrier × U.carrier × X.carrier) // (q.1.1, q.1.2.1) = (q.2.1, q.2.2.1)}
          simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
          have hm1 : P.subst (fun q : Q ↦ (q.val.1.2.1, q.val.1.2.2)) m.out.rel =
              P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1.2.2)) m.out.rel :=
            congrArg (fun p ↦ P.subst p m.out.rel) (funext fun q ↦
              Prod.ext (Prod.ext_iff.mp q.property).2 rfl)
          have hX : P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.2.2.2)) m.out.rel ⊓
              P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1.2.2)) m.out.rel ≤
              P.subst (fun q : Q ↦ (q.val.2.2.2, q.val.1.2.2)) X.rel :=
            m.out.subst_singleValued (fun q : Q ↦ q.val.2.2.1)
              (fun q ↦ q.val.2.2.2) (fun q ↦ q.val.1.2.2)
          have hf : P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2.2)) c.fst.out.rel =
              P.subst (fun q : Q ↦ (q.val.1.1, q.val.2.2.2)) c.fst.out.rel :=
            congrArg (fun p ↦ P.subst p c.fst.out.rel) (funext fun q ↦
              Prod.ext (Prod.ext_iff.mp q.property).1.symm rfl)
          have hpt : P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.1)) c.pt.rel =
              P.subst (fun q : Q ↦ (q.val.1.1, q.val.1.1)) c.pt.rel :=
            congrArg (fun p ↦ P.subst p c.pt.rel) (funext fun q ↦
              Prod.ext (Prod.ext_iff.mp q.property).1.symm (Prod.ext_iff.mp q.property).1.symm)
          refine le_trans ?_
            (c.fst.out.subst_relExt (fun q : Q ↦ q.val.1.1) (fun q ↦ q.val.1.1)
              (fun q ↦ q.val.2.2.2) (fun q ↦ q.val.1.2.2))
          refine le_inf (le_inf ((inf_le_left.trans inf_le_left).trans
            ((c.fst.out.subst_strict_rel_left (fun q : Q ↦ q.val.2.1)
              (fun q : Q ↦ q.val.2.2.2)).trans (le_of_eq hpt))) ?_) ?_
          · rw [← hf]; exact inf_le_left.trans inf_le_left
          · rw [← hm1] at hX
            exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans hX
        simpa [p', m', f', _root_.Quotient.out_eq] using h0)
      (fun _ ↦ t.hom_ext _ _)
      (fun c k hk₁ _ ↦ by
        rw [← _root_.Quotient.out_eq k]
        refine congrArg (_root_.Quotient.mk (functionalRelSetoid c.pt U))
          (FunctionalRel.eq_of_le ?_)
        have hk : FunctionalRel.comp k.out m.out = c.fst.out := by
          let k' : c.pt ⟶ U := _root_.Quotient.mk _ k.out
          let m' : U ⟶ X := _root_.Quotient.mk _ m.out
          have h0 : k' ≫ m' = c.fst := by
            simpa [k', m', _root_.Quotient.out_eq] using hk₁
          rw [← _root_.Quotient.out_eq c.fst] at h0
          exact functionalRelSetoid_rel_eq (_root_.Quotient.exact h0)
        have h1 : k.out.rel ≤ P.subst _root_.Prod.snd U.eqDiag ⊓ k.out.rel :=
          le_inf (k.out.strict.trans inf_le_right) le_rfl
        refine h1.trans (m.out.subst_ex_of_total _root_.Prod.snd k.out.rel _ ?_)
        let T := (c.pt.carrier × U.carrier) × X.carrier
        refine P.le_subst_ex_of_witness
          (fun p : T ↦ p.1)
          (fun s : c.pt.carrier × U.carrier × X.carrier ↦ (s.1, s.2.1))
          (fun p : T ↦ (p.1.1, p.1.2, p.2)) rfl ?_
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        refine le_inf ?_ inf_le_left
        rw [← hk, FunctionalRel.comp_rel]
        refine P.le_subst_ex_of_witness
          (fun p : T ↦ (p.1.1, p.2))
          (fun s : c.pt.carrier × U.carrier × X.carrier ↦ (s.1, s.2.2))
          (fun p : T ↦ (p.1.1, p.1.2, p.2)) rfl ?_
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        exact le_inf inf_le_right inf_le_left)
  · dsimp only [χ]
    conv_rhs => rw [← _root_.Quotient.out_eq m, charHom_mk]
    rw [← _root_.Quotient.out_eq χ']
    refine congrArg (_root_.Quotient.mk (functionalRelSetoid X (omegaObj P)))
      (FunctionalRel.eq_of_le ?_)
    rw [charRel_rel]
    refine le_inf (χ'.out.strict.trans inf_le_left) ?_
    have hcomm' : FunctionalRel.comp m.out χ'.out =
        FunctionalRel.comp (terminalFrom U) (truth P) := by
      let m' : U ⟶ X := _root_.Quotient.mk _ m.out
      let c' : X ⟶ omegaObj P := _root_.Quotient.mk _ χ'.out
      let u' : U ⟶ terminalObj P := _root_.Quotient.mk _ (terminalFrom U)
      have hw := hχ'.w
      rw [t.hom_ext (t.from U) u'] at hw
      have h0 : m' ≫ c' = u' ≫ truthHom P := by
        simpa [m', c', _root_.Quotient.out_eq] using hw
      exact functionalRelSetoid_rel_eq (_root_.Quotient.exact h0)
    refine le_inf ?_ ?_
    · rw [le_himp_iff, inf_comm]
      refine P.subst_ex_inf_le (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
        (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) m.out.rel _ _ ?_
      rw [← P.subst_comp]
      let Q := {q : (X.carrier × P.genericCarrier) × (U.carrier × X.carrier) // q.1.1 = q.2.2}
      have h1 : P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2)) m.out.rel ⊓
          P.subst (fun q : Q ↦ (q.val.1.1, q.val.1.2)) χ'.out.rel ≤
          P.subst (fun q : Q ↦ (q.val.2.1, q.val.1.2))
            (FunctionalRel.comp m.out χ'.out).rel := by
        rw [FunctionalRel.comp_rel]
        refine P.le_subst_ex_of_witness
          (fun q : Q ↦ (q.val.2.1, q.val.1.2))
          (fun s : U.carrier × X.carrier × P.genericCarrier ↦ (s.1, s.2.2))
          (fun q : Q ↦ (q.val.2.1, q.val.2.2, q.val.1.2)) rfl ?_
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        have hc : P.subst (fun q : Q ↦ (q.val.2.2, q.val.1.2)) χ'.out.rel =
            P.subst (fun q : Q ↦ (q.val.1.1, q.val.1.2)) χ'.out.rel := by
          congr 2; funext q; exact Prod.ext q.property.symm rfl
        rw [hc]
      have h2 : P.subst (fun q : Q ↦ (q.val.2.1, q.val.1.2))
          (FunctionalRel.comp (terminalFrom U) (truth P)).rel ≤
          P.subst (fun q : Q ↦ q.val.1.2) P.genericPred := by
        simp only [FunctionalRel.comp_rel, terminalFrom_rel, truth_rel]
        rw [← P.subst_comp, ← inf_top_eq (P.subst (fun q : Q ↦ (q.val.2.1, q.val.1.2)) _)]
        refine P.subst_ex_inf_le (fun q : Q ↦ (q.val.2.1, q.val.1.2))
          (fun s : U.carrier × (terminalObj P).carrier × P.genericCarrier ↦ (s.1, s.2.2))
          _ ⊤ _ ?_
        rw [P.subst_top, inf_top_eq, ← P.subst_comp]
        let R := {r : Q × (U.carrier × (terminalObj P).carrier × P.genericCarrier) //
          (r.1.val.2.1, r.1.val.1.2) = (r.2.1, r.2.2.2)}
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        have hg : P.subst (fun r : R ↦ r.val.2.2.2) P.genericPred =
            P.subst (fun r : R ↦ r.val.1.val.1.2) P.genericPred := by
          congr 2; funext r; exact (Prod.ext_iff.mp r.property).2.symm
        rw [hg]
        exact inf_le_right
      exact h1.trans ((le_of_eq (congrArg (fun K ↦ P.subst _ K.rel) hcomm')).trans h2)
    · rw [le_himp_iff]
      let ψ : P.fiber X.carrier :=
        P.ex (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
          (χ'.out.rel ⊓ P.subst _root_.Prod.snd P.genericPred)
      have hψ_ext : ∀ {Γ : Type u} (x₁ x₂ : Γ → X.carrier),
          P.subst x₁ ψ ⊓ P.subst (fun γ ↦ (x₁ γ, x₂ γ)) X.rel ≤ P.subst x₂ ψ :=
        fun {Γ} x₁ x₂ ↦ by
        dsimp only [ψ]
        refine P.subst_ex_inf_le x₁ (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
          _ _ _ ?_
        rw [← P.subst_comp, ← P.subst_comp]
        let Q := {q : Γ × (X.carrier × P.genericCarrier) // x₁ q.1 = q.2.1}
        refine P.le_subst_ex_of_witness (fun q : Q ↦ x₂ q.val.1)
          (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier)
          (fun q : Q ↦ (x₂ q.val.1, q.val.2.2)) rfl ?_
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        refine le_inf ?_ (inf_le_left.trans inf_le_right)
        have hc : P.subst (fun q : Q ↦ (x₁ q.val.1, q.val.2.2)) χ'.out.rel =
            P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2)) χ'.out.rel := by
          congr 2; funext q; exact Prod.ext q.property rfl
        refine le_trans ?_
          (χ'.out.subst_relExt (fun q : Q ↦ x₂ q.val.1) (fun q ↦ x₁ q.val.1)
            (fun q ↦ q.val.2.2) (fun q ↦ q.val.2.2))
        rw [hc]
        exact le_inf (le_inf (inf_le_right.trans (X.subst_swap_rel _ _))
          (inf_le_left.trans inf_le_left))
          ((inf_le_left.trans inf_le_left).trans (χ'.out.subst_strict_rel_right _ _))
      let U' := restrictObj X ψ hψ_ext
      let incl' : U' ⟶ X := _root_.Quotient.mk _ (restrictIncl X ψ hψ_ext)
      have hcommU' : incl' ≫ χ' = t.from U' ≫ truthHom P := by
        let i' : U' ⟶ X := _root_.Quotient.mk _ (restrictIncl X ψ hψ_ext)
        let c' : X ⟶ omegaObj P := _root_.Quotient.mk _ χ'.out
        let u' : U' ⟶ terminalObj P := _root_.Quotient.mk _ (terminalFrom U')
        have h0 : i' ≫ c' = u' ≫ truthHom P := by
          refine congrArg
            (_root_.Quotient.mk (functionalRelSetoid U' (omegaObj P)))
            (FunctionalRel.eq_of_le ?_)
          dsimp only [U']
          simp only [FunctionalRel.comp_rel, restrictIncl_rel, terminalFrom_rel, truth_rel,
            eqDiag_def]
          rw [P.ex_le_iff]
          let T := X.carrier × X.carrier × P.genericCarrier
          refine P.le_subst_ex_of_witness
            (fun q : T ↦ (q.1, q.2.2))
            (fun s : X.carrier × (terminalObj P).carrier × P.genericCarrier ↦ (s.1, s.2.2))
            (fun q : T ↦ (q.1, PUnit.unit, q.2.2)) rfl ?_
          simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
          refine le_inf
            (le_inf
              ((inf_le_left.trans inf_le_left).trans
                (by
                  have hd := X.subst_rel_le_eqDiag_left (fun q : T ↦ q.1) (fun q ↦ q.2.1)
                  rw [eqDiag_def, ← P.subst_comp] at hd
                  exact hd))
              (inf_le_left.trans inf_le_right)) ?_
          have hψ2 : P.subst (fun q : T ↦ q.1) ψ ⊓
              P.subst (fun q : T ↦ (q.1, q.2.2)) χ'.out.rel ≤
              P.subst (fun q : T ↦ q.2.2) P.genericPred := by
            dsimp only [ψ]
            refine P.subst_ex_inf_le (fun q : T ↦ q.1)
              (_root_.Prod.fst : X.carrier × P.genericCarrier → X.carrier) _ _ _ ?_
            rw [← P.subst_comp]
            let Q := {q : T × (X.carrier × P.genericCarrier) // q.1.1 = q.2.1}
            simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
            have hc : P.subst (fun q : Q ↦ (q.val.2.1, q.val.1.2.2)) χ'.out.rel =
                P.subst (fun q : Q ↦ (q.val.1.1, q.val.1.2.2)) χ'.out.rel := by
              congr 2; funext q; exact Prod.ext q.property.symm rfl
            have hsv := χ'.out.subst_singleValued (fun q : Q ↦ q.val.2.1)
              (fun q ↦ q.val.2.2) (fun q ↦ q.val.1.2.2)
            rw [hc, omegaObj_rel] at hsv
            simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def] at hsv
            exact (le_inf (inf_le_left.trans inf_le_right)
              ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
                (hsv.trans inf_le_left))).trans ((le_of_eq (inf_comm _ _)).trans himp_inf_le)
          refine (le_inf (inf_le_left.trans inf_le_right) ?_).trans hψ2
          refine le_trans ?_
            (χ'.out.subst_relExt (fun q : T ↦ q.1) (fun q ↦ q.2.1)
              (fun q ↦ q.2.2) (fun q ↦ q.2.2))
          exact le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
            (inf_le_right.trans (χ'.out.subst_strict_rel_right _ _))
        rw [t.hom_ext (t.from U') u']
        simpa [i', c', incl', _root_.Quotient.out_eq] using h0
      let k : U' ⟶ U := hχ'.lift incl' (t.from U') hcommU'
      have hk : FunctionalRel.comp k.out m.out =
          restrictIncl X ψ hψ_ext := by
        let k' : U' ⟶ U := _root_.Quotient.mk _ k.out
        let m' : U ⟶ X := _root_.Quotient.mk _ m.out
        have h0 : k' ≫ m' = incl' := by
          dsimp only [k', m']
          rw [_root_.Quotient.out_eq, _root_.Quotient.out_eq]
          exact hχ'.lift_fst incl' (t.from U') hcommU'
        exact functionalRelSetoid_rel_eq (_root_.Quotient.exact h0)
      have hψ_le : ψ ≤ P.ex (_root_.Prod.snd : U.carrier × X.carrier → X.carrier) m.out.rel := by
        have hdiag : ψ ≤ P.subst (fun x : X.carrier ↦ (x, x))
            (restrictIncl X ψ hψ_ext).rel := by
          rw [restrictIncl_rel]
          dsimp only [ψ]
          rw [P.subst_inf, ← P.subst_comp, P.subst_id]
          refine le_inf ?_ le_rfl
          rw [P.ex_le_iff, ← P.subst_comp]
          have hst := χ'.out.strict
          rw [eqDiag_def, ← P.subst_comp] at hst
          exact inf_le_left.trans (hst.trans inf_le_left)
        rw [← hk, ← inf_top_eq (P.subst (fun x : X.carrier ↦ (x, x)) _),
          FunctionalRel.comp_rel] at hdiag
        rw [← P.subst_id (P.ex _root_.Prod.snd m.out.rel)]
        refine hdiag.trans (P.subst_ex_inf_le (fun x : X.carrier ↦ (x, x))
          (fun s : U'.carrier × U.carrier × X.carrier ↦ (s.1, s.2.2)) _ ⊤ _ ?_)
        rw [P.subst_top, inf_top_eq, ← P.subst_comp]
        let Q := {q : X.carrier × (U'.carrier × U.carrier × X.carrier) //
          (q.1, q.1) = (q.2.1, q.2.2.2)}
        refine P.le_subst_ex_of_witness (fun q : Q ↦ q.val.1) _root_.Prod.snd
          (fun q : Q ↦ (q.val.2.2.1, q.val.1)) rfl ?_
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        have hm : P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1)) m.out.rel =
            P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.2.2.2)) m.out.rel := by
          congr 2; funext q; exact Prod.ext rfl (Prod.ext_iff.mp q.property).2
        rw [hm]
        exact inf_le_right
      refine le_trans ?_ ((P.subst _root_.Prod.fst).monotone hψ_le)
      dsimp only [ψ]
      refine P.le_subst_ex_of_witness _root_.Prod.fst _root_.Prod.fst _root_.id rfl
        (by rw [P.subst_id])

/-- `TriposSet P` admits a subobject classifier for every set-based tripos `P`. -/
instance instHasSubobjectClassifier (P : SetTripos.{w, u}) :
    HasSubobjectClassifier (TriposSet P) :=
  ⟨⟨classifier P⟩⟩

private lemma terminal_extensional (P : SetTripos.{w, u}) (φ : P.fiber PUnit.{u + 1})
    {Γ : Type u} (a₁ a₂ : Γ → (terminalObj P).carrier) :
    P.subst a₁ φ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) (terminalObj P).rel ≤ P.subst a₂ φ := by
  have heq : a₁ = a₂ := funext fun _ ↦ Subsingleton.elim _ _
  rw [heq]
  exact inf_le_left

private lemma restrictIncl_terminal_ex (P : SetTripos.{w, u}) (φ : P.fiber PUnit.{u + 1}) :
    P.ex (_root_.Prod.snd : PUnit.{u + 1} × PUnit.{u + 1} → PUnit.{u + 1})
      (restrictIncl (terminalObj P) φ (terminal_extensional P φ)).rel = φ := by
  let π₂ : PUnit.{u + 1} × PUnit.{u + 1} → PUnit.{u + 1} := _root_.Prod.snd
  rw [restrictIncl_rel, terminalObj_rel, top_inf_eq]
  have hfst_snd : (_root_.Prod.fst : PUnit.{u + 1} × PUnit.{u + 1} → PUnit.{u + 1}) = π₂ :=
    funext fun _ ↦ Subsingleton.elim _ _
  rw [hfst_snd, ← top_inf_eq (P.subst π₂ φ), P.ex_inf_subst]
  have htop : (⊤ : P.fiber PUnit.{u + 1}) ≤ P.ex π₂ ⊤ := by
    rw [← P.subst_id (P.ex π₂ ⊤)]
    exact P.le_subst_ex_of_witness _root_.id π₂ (fun u ↦ (u, u)) rfl (by rw [P.subst_top])
  rw [top_unique htop, top_inf_eq]

/-- Canonical bijection `(terminalObj P ⟶ omegaObj P) ≃ P.fiber PUnit.{u + 1}` between global
truth-value morphisms `1 ⟶ Ω` in `TriposSet P` and predicates in the terminal fiber `P(1)`. -/
def homTerminalOmegaEquiv (P : SetTripos.{w, u}) :
    (terminalObj P ⟶ omegaObj P) ≃ P.fiber PUnit.{u + 1} where
  toFun := _root_.Quotient.lift
    (fun F ↦ P.ex (_root_.Prod.fst : PUnit.{u + 1} × P.genericCarrier → PUnit.{u + 1})
      (F.rel ⊓ P.subst _root_.Prod.snd P.genericPred))
    (fun _ _ h ↦ by rw [functionalRelSetoid_rel_eq h])
  invFun φ := charHom (_root_.Quotient.mk _
    (restrictIncl (terminalObj P) φ (terminal_extensional P φ)))
  left_inv := _root_.Quotient.ind fun F ↦ by
    let φ : P.fiber PUnit.{u + 1} :=
      P.ex (_root_.Prod.fst : PUnit.{u + 1} × P.genericCarrier → PUnit.{u + 1})
        (F.rel ⊓ P.subst _root_.Prod.snd P.genericPred)
    change charHom (_root_.Quotient.mk _
      (restrictIncl (terminalObj P) φ (terminal_extensional P φ))) = _root_.Quotient.mk _ F
    rw [charHom_mk]
    refine congrArg (_root_.Quotient.mk _) (FunctionalRel.eq_of_le ?_).symm
    rw [charRel_rel, terminalObj_eqDiag, P.subst_top, top_inf_eq, restrictIncl_terminal_ex]
    refine le_inf ?_ ?_
    · rw [le_himp_iff, inf_comm]
      refine P.subst_ex_inf_le
        (_root_.Prod.fst : PUnit.{u + 1} × P.genericCarrier → PUnit.{u + 1})
        (_root_.Prod.fst : PUnit.{u + 1} × P.genericCarrier → PUnit.{u + 1}) _ _ _ ?_
      rw [← P.subst_comp]
      let Q := {q : (PUnit.{u + 1} × P.genericCarrier) × (PUnit.{u + 1} × P.genericCarrier) //
        q.1.1 = q.2.1}
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      have hsv := F.subst_singleValued (fun q : Q ↦ q.val.2.1)
        (fun q ↦ q.val.2.2) (fun q ↦ q.val.1.2)
      rw [omegaObj_rel] at hsv
      simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def] at hsv
      exact (le_inf (inf_le_left.trans inf_le_right)
        ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
          (hsv.trans inf_le_left))).trans ((le_of_eq (inf_comm _ _)).trans himp_inf_le)
    · rw [le_himp_iff]
      exact P.le_subst_ex_of_witness _root_.Prod.fst _root_.Prod.fst _root_.id rfl
        (by rw [P.subst_id])
  right_inv φ := by
    change P.ex (_root_.Prod.fst : PUnit.{u + 1} × P.genericCarrier → PUnit.{u + 1})
      ((charRel (restrictIncl (terminalObj P) φ (terminal_extensional P φ))).rel ⊓
        P.subst _root_.Prod.snd P.genericPred) = φ
    rw [charRel_rel, terminalObj_eqDiag, P.subst_top, top_inf_eq, restrictIncl_terminal_ex]
    refine le_antisymm ?_ ?_
    · rw [P.ex_le_iff]
      exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
        ((le_of_eq (inf_comm _ _)).trans himp_inf_le)
    · obtain ⟨χ_φ, hχ_φ⟩ := P.classifies φ
      rw [← P.subst_id (P.ex _root_.Prod.fst _)]
      refine P.le_subst_ex_of_witness _root_.id _root_.Prod.fst (fun u ↦ (u, χ_φ u)) rfl ?_
      simp only [P.subst_inf, P.subst_himp, ← P.subst_comp, Function.comp_def, P.subst_id]
      rw [hχ_φ, himp_self, inf_idem, top_inf_eq]

/-- Canonical bijection `Subobject (terminalObj P) ≃ P.fiber PUnit.{u + 1}` identifying subobjects
of the terminal object in `TriposSet P` with predicates in the terminal fiber `P(1)`. -/
noncomputable def subobjectTerminalEquiv (P : SetTripos.{w, u}) :
    Subobject (terminalObj P) ≃ P.fiber PUnit.{u + 1} :=
  ((classifier P).predEquiv (terminalObj P)).symm.trans (homTerminalOmegaEquiv P)

end SubobjectClassifier

end TriposSet

end CategoryTheory
