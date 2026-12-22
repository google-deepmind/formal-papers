module

public import PaperLib.CategoryTheory.Logic.TriposToTopos

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Finite Limits, Subobject Restriction, and Monomorphisms in `TriposSet P`

This module constructs equalizers, finite limits, extensional predicate restrictions, and the
relational injectivity characterization of monomorphisms in the Hyland–Johnstone–Pitts
tripos-to-topos category `CategoryTheory.TriposSet P` for an arbitrary set-based tripos `P`:

- **Equalizers and finite limits**: `CategoryTheory.TriposSet.eqRel`,
  `CategoryTheory.TriposSet.eqObj`, `CategoryTheory.TriposSet.eqIncl`,
  `CategoryTheory.TriposSet.eqLift`, `CategoryTheory.TriposSet.isLimitEqObj`,
  `CategoryTheory.TriposSet.instHasEqualizers`, and `CategoryTheory.TriposSet.instHasFiniteLimits`.
- **Subobject restriction and monomorphisms**: `CategoryTheory.TriposSet.restrictObj`,
  `CategoryTheory.TriposSet.restrictIncl`, `CategoryTheory.TriposSet.mono_of_injective`, and
  `CategoryTheory.TriposSet.injective_of_mono`.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `CategoryTheory.TriposSet.eqRel`, `CategoryTheory.TriposSet.eqObj`,
  `CategoryTheory.TriposSet.eqIncl`, `CategoryTheory.TriposSet.eqLift`,
  `CategoryTheory.TriposSet.isLimitEqObj`: explicit equalizer cones and their universal property in
  `TriposSet P`.
- `CategoryTheory.TriposSet.instHasEqualizers`, `CategoryTheory.TriposSet.instHasFiniteLimits`:
  global equalizer and finite-limit instances on `TriposSet P`.
- `CategoryTheory.TriposSet.restrictObj`, `CategoryTheory.TriposSet.restrictIncl`: restriction of an
  object of `TriposSet P` to an extensional predicate together with its canonical inclusion.
- `CategoryTheory.TriposSet.mono_of_injective`, `CategoryTheory.TriposSet.injective_of_mono`:
  equivalence between categorical monomorphisms in `TriposSet P` and relationally injective
  functional relations.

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

section FiniteLimitsAndMonos

variable {P : SetTripos.{w, u}}

/-! ### 1. Equalizers and Finite Limits in `TriposSet P` -/

/-- The equalizer partial equivalence relation for two parallel functional relations
`F, G : FunctionalRel X Y` in `TriposSet P`. -/
def eqRel {X Y : TriposSet P} (F G : FunctionalRel X Y) :
    P.fiber (X.carrier × X.carrier) :=
  X.rel ⊓
    P.subst (_root_.Prod.fst : X.carrier × X.carrier → X.carrier)
      (P.ex (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) (F.rel ⊓ G.rel))

lemma eqRel_def {X Y : TriposSet P} (F G : FunctionalRel X Y) :
    eqRel F G =
      X.rel ⊓
        P.subst (_root_.Prod.fst : X.carrier × X.carrier → X.carrier)
          (P.ex (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) (F.rel ⊓ G.rel)) := by
  rfl

/-- Equalizer object of parallel functional relations `F, G : FunctionalRel X Y` in `TriposSet P`.
-/
@[expose, reducible]
def eqObj {X Y : TriposSet P} (F G : FunctionalRel X Y) : TriposSet P where
  carrier := X.carrier
  rel := eqRel F G
  symm := by
    rw [eqRel_def, P.subst_inf, ← P.subst_comp]
    refine le_inf (inf_le_left.trans X.symm) ?_
    rw [inf_comm]
    refine P.subst_ex_inf_le
      (_root_.Prod.snd : X.carrier × X.carrier → X.carrier)
      (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier)
      (F.rel ⊓ G.rel) (P.subst _root_.Prod.swap X.rel)
      (P.subst (_root_.Prod.fst : X.carrier × X.carrier → X.carrier)
        (P.ex (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) (F.rel ⊓ G.rel))) ?_
    simp only [← P.subst_comp, Function.comp_def]
    let Q := {p : (X.carrier × X.carrier) × (X.carrier × Y.carrier) // p.1.2 = p.2.1}
    refine P.le_subst_ex_of_witness
      (fun p : Q ↦ p.val.1.1)
      (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier)
      (fun p : Q ↦ (p.val.1.1, p.val.2.2)) rfl ?_
    simp only [P.subst_inf]
    refine le_inf ?_ ?_
    · refine le_trans ?_
        (F.subst_relExt (fun p : Q ↦ p.val.1.1) (fun p : Q ↦ p.val.1.2)
          (fun p : Q ↦ p.val.2.2) (fun p : Q ↦ p.val.2.2))
      have hF : P.subst (fun p : Q ↦ (p.val.1.2, p.val.2.2)) F.rel =
          P.subst (fun p : Q ↦ (p.val.2.1, p.val.2.2)) F.rel := by
        congr 2; funext p; exact Prod.ext p.property rfl
      refine le_inf (le_inf (inf_le_right.trans
        (X.subst_swap_rel (fun p : Q ↦ p.val.1.2) (fun p : Q ↦ p.val.1.1))) ?_) ?_
      · rw [hF]; exact inf_le_left.trans inf_le_left
      · exact (inf_le_left.trans inf_le_left).trans
          (F.subst_strict_rel_right (fun p : Q ↦ p.val.2.1) (fun p : Q ↦ p.val.2.2))
    · refine le_trans ?_
        (G.subst_relExt (fun p : Q ↦ p.val.1.1) (fun p : Q ↦ p.val.1.2)
          (fun p : Q ↦ p.val.2.2) (fun p : Q ↦ p.val.2.2))
      have hG : P.subst (fun p : Q ↦ (p.val.1.2, p.val.2.2)) G.rel =
          P.subst (fun p : Q ↦ (p.val.2.1, p.val.2.2)) G.rel := by
        congr 2; funext p; exact Prod.ext p.property rfl
      refine le_inf (le_inf (inf_le_right.trans
        (X.subst_swap_rel (fun p : Q ↦ p.val.1.2) (fun p : Q ↦ p.val.1.1))) ?_) ?_
      · rw [hG]; exact inf_le_left.trans inf_le_right
      · exact (inf_le_left.trans inf_le_right).trans
          (G.subst_strict_rel_right (fun p : Q ↦ p.val.2.1) (fun p : Q ↦ p.val.2.2))
  trans := by
    rw [eqRel_def]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    refine le_inf ?_ (inf_le_left.trans inf_le_right)
    exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans X.trans

lemma eqObj_carrier {X Y : TriposSet P} (F G : FunctionalRel X Y) :
    (eqObj F G).carrier = X.carrier := rfl

lemma eqObj_rel {X Y : TriposSet P} (F G : FunctionalRel X Y) :
    (eqObj F G).rel = eqRel F G := rfl

lemma eqObj_eqDiag {X Y : TriposSet P} (F G : FunctionalRel X Y) :
    (eqObj F G).eqDiag =
      P.ex (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) (F.rel ⊓ G.rel) := by
  rw [eqDiag_def, eqObj_rel, eqRel_def, P.subst_inf, ← P.subst_comp, P.subst_id]
  refine le_antisymm inf_le_right (le_inf ?_ le_rfl)
  rw [P.ex_le_iff]
  exact inf_le_left.trans (F.strict.trans inf_le_left)

/-- Canonical inclusion functional relation `eqObj F G ⟶ X` in `TriposSet P`. -/
def eqIncl {X Y : TriposSet P} (F G : FunctionalRel X Y) :
    FunctionalRel (eqObj F G) X where
  rel := eqRel (X := X) F G
  strict := by
    refine le_inf ?_ ?_
    · rw [eqObj_eqDiag, eqRel_def]; exact inf_le_right
    · rw [eqRel_def]
      refine inf_le_left.trans ?_
      rw [← P.subst_id X.rel]
      exact X.subst_rel_le_eqDiag_right _root_.Prod.fst _root_.Prod.snd
  relExt := by
    rw [eqObj_rel, eqRel_def]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := X.carrier × X.carrier × X.carrier × X.carrier
    refine le_inf ?_ (inf_le_left.trans (inf_le_left.trans inf_le_right))
    refine le_trans ?_
      (X.subst_trans_rel (fun t : T ↦ t.1) (fun t : T ↦ t.2.2.1) (fun t : T ↦ t.2.2.2))
    refine le_inf ?_ inf_le_right
    exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans
      (X.subst_trans_rel (fun t : T ↦ t.1) (fun t : T ↦ t.2.1) (fun t : T ↦ t.2.2.1))
  singleValued := by
    rw [eqRel_def]
    simp only [P.subst_inf]
    let T := X.carrier × X.carrier × X.carrier
    exact (le_inf ((inf_le_left.trans inf_le_left).trans
      (X.subst_swap_rel (fun t : T ↦ t.1) (fun t : T ↦ t.2.1)))
      (inf_le_right.trans inf_le_left)).trans
      (X.subst_trans_rel (fun t : T ↦ t.2.1) (fun t : T ↦ t.1) (fun t : T ↦ t.2.2))
  total := by
    rw [eqObj_eqDiag, ← P.subst_id
      (P.ex (_root_.Prod.fst : X.carrier × X.carrier → X.carrier) (eqRel F G))]
    refine P.le_subst_ex_of_witness _root_.id
      (_root_.Prod.fst : X.carrier × X.carrier → X.carrier) (fun x ↦ (x, x)) rfl ?_
    rw [eqRel_def, P.subst_inf, ← P.subst_comp, P.subst_id]
    refine le_inf ?_ le_rfl
    rw [P.ex_le_iff]
    exact inf_le_left.trans (F.strict.trans inf_le_left)

@[simp]
lemma eqIncl_rel {X Y : TriposSet P} (F G : FunctionalRel X Y) :
    (eqIncl F G).rel = eqRel F G := by
  rfl

private lemma eqIncl_comp_eq {X Y : TriposSet P} (F G : FunctionalRel X Y) :
    FunctionalRel.comp (eqIncl F G) F = FunctionalRel.comp (eqIncl F G) G := by
  suffices h : ∀ (F' G' : FunctionalRel X Y),
      (FunctionalRel.comp (eqIncl F' G') F').rel ≤
        (FunctionalRel.comp (eqIncl F' G') G').rel from
    FunctionalRel.eq_of_le (h F G)
  intro F' G'
  rw [FunctionalRel.comp_rel, FunctionalRel.comp_rel, eqIncl_rel, eqRel_def, P.ex_le_iff]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  rw [inf_right_comm, inf_comm]
  refine P.subst_ex_inf_le (fun t : X.carrier × X.carrier × Y.carrier ↦ t.1)
    (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) (F'.rel ⊓ G'.rel) _ _ ?_
  rw [← P.subst_comp]
  let Q := {p : (X.carrier × X.carrier × Y.carrier) × (X.carrier × Y.carrier) // p.1.1 = p.2.1}
  refine P.le_subst_ex_of_witness
    (fun q : Q ↦ (q.val.1.1, q.val.1.2.2))
    (fun t : X.carrier × X.carrier × Y.carrier ↦ (t.1, t.2.2))
    (fun q : Q ↦ (q.val.1.1, q.val.1.2.1, q.val.1.2.2)) rfl ?_
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  have hF0 : P.subst (fun q : Q ↦ (q.val.1.1, q.val.2.2)) F'.rel =
      P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2)) F'.rel := by
    congr 2; funext q; exact Prod.ext q.property rfl
  have hG0 : P.subst (fun q : Q ↦ (q.val.1.1, q.val.2.2)) G'.rel =
      P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2)) G'.rel := by
    congr 2; funext q; exact Prod.ext q.property rfl
  have hF1 : P.subst (fun q : Q ↦ (q.val.1.1, q.val.1.2.1)) X.rel ⊓
      P.subst (fun q : Q ↦ (q.val.1.2.1, q.val.1.2.2)) F'.rel ≤
      P.subst (fun q : Q ↦ (q.val.1.1, q.val.1.2.2)) F'.rel := by
    refine le_trans ?_
      (F'.subst_relExt (fun q : Q ↦ q.val.1.1) (fun q : Q ↦ q.val.1.2.1)
        (fun q : Q ↦ q.val.1.2.2) (fun q : Q ↦ q.val.1.2.2))
    refine le_inf (le_inf inf_le_left inf_le_right) ?_
    exact inf_le_right.trans
      (F'.subst_strict_rel_right (fun q : Q ↦ q.val.1.2.1) (fun q : Q ↦ q.val.1.2.2))
  have hY : P.subst (fun q : Q ↦ (q.val.1.1, q.val.2.2)) F'.rel ⊓
      P.subst (fun q : Q ↦ (q.val.1.1, q.val.1.2.2)) F'.rel ≤
      P.subst (fun q : Q ↦ (q.val.2.2, q.val.1.2.2)) Y.rel :=
    F'.subst_singleValued (fun q : Q ↦ q.val.1.1) (fun q : Q ↦ q.val.2.2) (fun q : Q ↦ q.val.1.2.2)
  have hG2 :
      (P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2)) F'.rel ⊓
        P.subst (fun q ↦ (q.val.2.1, q.val.2.2)) G'.rel) ⊓
      (P.subst (fun q ↦ (q.val.1.1, q.val.1.2.1)) X.rel ⊓
        P.subst (fun q ↦ (q.val.1.2.1, q.val.1.2.2)) F'.rel) ≤
      P.subst (fun q : Q ↦ (q.val.1.2.1, q.val.1.2.2)) G'.rel := by
    refine le_trans ?_
      (G'.subst_relExt (fun q : Q ↦ q.val.1.2.1) (fun q : Q ↦ q.val.1.1)
        (fun q : Q ↦ q.val.2.2) (fun q : Q ↦ q.val.1.2.2))
    refine le_inf (le_inf ?_ ?_) ?_
    · exact (inf_le_right.trans inf_le_left).trans
        (X.subst_swap_rel (fun q : Q ↦ q.val.1.1) (fun q : Q ↦ q.val.1.2.1))
    · rw [← hG0]; exact inf_le_left.trans inf_le_right
    · refine le_trans ?_ hY
      refine le_inf ?_ ?_
      · rw [hF0]; exact inf_le_left.trans inf_le_left
      · exact inf_le_right.trans hF1
  refine le_inf (le_inf (inf_le_right.trans inf_le_left) ?_) hG2
  refine P.le_subst_ex_of_witness (fun q : Q ↦ q.val.1.1)
    (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier)
    (fun q : Q ↦ (q.val.1.1, q.val.2.2)) rfl ?_
  rw [P.subst_inf, hF0, hG0]
  exact inf_le_left

/-- The inclusion `eqIncl F G` equalizes `F` and `G` in `TriposSet P`. -/
theorem eqIncl_comp {X Y : TriposSet P} (F G : FunctionalRel X Y) :
    CategoryStruct.comp (obj := TriposSet P) (X := eqObj F G) (Y := X) (Z := Y)
      (_root_.Quotient.mk (functionalRelSetoid (eqObj F G) X) (eqIncl F G))
      (_root_.Quotient.mk (functionalRelSetoid X Y) F) =
    CategoryStruct.comp (obj := TriposSet P) (X := eqObj F G) (Y := X) (Z := Y)
      (_root_.Quotient.mk (functionalRelSetoid (eqObj F G) X) (eqIncl F G))
      (_root_.Quotient.mk (functionalRelSetoid X Y) G) :=
  congrArg (_root_.Quotient.mk _) (eqIncl_comp_eq F G)

private lemma eqLift_bound {Z X Y : TriposSet P} {F G : FunctionalRel X Y}
    (H : FunctionalRel Z X)
    (h : FunctionalRel.comp H F = FunctionalRel.comp H G) :
    H.rel ≤ P.subst (_root_.Prod.snd : Z.carrier × X.carrier → X.carrier)
      (P.ex (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) (F.rel ⊓ G.rel)) := by
  have h1 : P.subst (_root_.Prod.snd : Z.carrier × X.carrier → X.carrier) X.eqDiag ≤
      P.subst (_root_.Prod.snd : Z.carrier × X.carrier → X.carrier)
        (P.ex (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) F.rel) :=
    (P.subst (_root_.Prod.snd : Z.carrier × X.carrier → X.carrier)).monotone F.total
  refine (le_inf ((H.strict.trans inf_le_right).trans h1) le_rfl).trans ?_
  refine P.subst_ex_inf_le
    (_root_.Prod.snd : Z.carrier × X.carrier → X.carrier)
    (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) F.rel H.rel
    (P.subst (_root_.Prod.snd : Z.carrier × X.carrier → X.carrier)
      (P.ex (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) (F.rel ⊓ G.rel))) ?_
  rw [← P.subst_comp]
  let Q := {p : (Z.carrier × X.carrier) × (X.carrier × Y.carrier) // p.1.2 = p.2.1}
  have hHF : P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2)) F.rel ⊓
      P.subst (fun q : Q ↦ (q.val.1.1, q.val.1.2)) H.rel ≤
      P.subst (fun q : Q ↦ (q.val.1.1, q.val.2.2))
        (FunctionalRel.comp H F).rel := by
    rw [FunctionalRel.comp_rel]
    refine P.le_subst_ex_of_witness
      (fun q : Q ↦ (q.val.1.1, q.val.2.2))
      (fun t : Z.carrier × X.carrier × Y.carrier ↦ (t.1, t.2.2))
      (fun q : Q ↦ (q.val.1.1, q.val.1.2, q.val.2.2)) rfl ?_
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    have hF : P.subst (fun q : Q ↦ (q.val.1.2, q.val.2.2)) F.rel =
        P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.2)) F.rel := by
      congr 2; funext q; exact Prod.ext q.property rfl
    rw [hF]
    exact le_inf inf_le_right inf_le_left
  have hHG : P.subst (fun q : Q ↦ (q.val.1.1, q.val.2.2))
      (FunctionalRel.comp H F).rel ≤
      P.subst (fun q : Q ↦ (q.val.1.1, q.val.2.2))
        (FunctionalRel.comp H G).rel :=
    le_of_eq (congrArg (fun K ↦ P.subst (fun q : Q ↦ (q.val.1.1, q.val.2.2)) K.rel) h)
  rw [FunctionalRel.comp_rel] at hHG
  refine (le_inf (le_inf (hHF.trans hHG) inf_le_left) inf_le_right).trans ?_
  rw [inf_assoc]
  refine P.subst_ex_inf_le
    (fun q : Q ↦ (q.val.1.1, q.val.2.2))
    (fun t : Z.carrier × X.carrier × Y.carrier ↦ (t.1, t.2.2))
    (P.subst (fun t : Z.carrier × X.carrier × Y.carrier ↦ (t.1, t.2.1)) H.rel ⊓
      P.subst (fun t : Z.carrier × X.carrier × Y.carrier ↦ (t.2.1, t.2.2)) G.rel)
    _ _ ?_
  simp only [← P.subst_comp, Function.comp_def]
  let R := {r : Q × (Z.carrier × X.carrier × Y.carrier) //
    (r.1.val.1.1, r.1.val.2.2) = (r.2.1, r.2.2.2)}
  refine P.le_subst_ex_of_witness
    (fun r : R ↦ r.val.1.val.1.2)
    (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier)
    (fun r : R ↦ (r.val.1.val.1.2, r.val.1.val.2.2)) rfl ?_
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  have hF : P.subst (fun r : R ↦ (r.val.1.val.1.2, r.val.1.val.2.2)) F.rel =
      P.subst (fun r : R ↦ (r.val.1.val.2.1, r.val.1.val.2.2)) F.rel := by
    congr 2; funext r
    exact Prod.ext r.val.1.property rfl
  have hH2 : P.subst (fun r : R ↦ (r.val.1.val.1.1, r.val.2.2.1)) H.rel =
      P.subst (fun r : R ↦ (r.val.2.1, r.val.2.2.1)) H.rel := by
    congr 2; funext r; exact Prod.ext (Prod.ext_iff.mp r.property).1 rfl
  have hG2 : P.subst (fun r : R ↦ (r.val.2.2.1, r.val.1.val.2.2)) G.rel =
      P.subst (fun r : R ↦ (r.val.2.2.1, r.val.2.2.2)) G.rel := by
    congr 2; funext r; exact Prod.ext rfl (Prod.ext_iff.mp r.property).2
  have hX : P.subst (fun r : R ↦ (r.val.1.val.1.1, r.val.1.val.1.2)) H.rel ⊓
      P.subst (fun r : R ↦ (r.val.2.1, r.val.2.2.1)) H.rel ≤
      P.subst (fun r : R ↦ (r.val.1.val.1.2, r.val.2.2.1)) X.rel := by
    refine le_trans ?_
      (H.subst_singleValued (fun r : R ↦ r.val.1.val.1.1) (fun r ↦ r.val.1.val.1.2)
          (fun r ↦ r.val.2.2.1))
    refine le_inf inf_le_left ?_
    rw [hH2]; exact inf_le_right
  have hG : (P.subst (fun r : R ↦ (r.val.1.val.1.1, r.val.1.val.1.2)) H.rel ⊓
      P.subst (fun r : R ↦ (r.val.2.1, r.val.2.2.1)) H.rel) ⊓
      P.subst (fun r : R ↦ (r.val.2.2.1, r.val.2.2.2)) G.rel ≤
      P.subst (fun r : R ↦ (r.val.1.val.1.2, r.val.1.val.2.2)) G.rel := by
    refine le_trans ?_
      (G.subst_relExt (fun r : R ↦ r.val.1.val.1.2) (fun r ↦ r.val.2.2.1)
        (fun r : R ↦ r.val.1.val.2.2) (fun r : R ↦ r.val.1.val.2.2))
    refine le_inf (le_inf (inf_le_left.trans hX) ?_) ?_
    · rw [hG2]; exact inf_le_right
    · have hY2 : P.subst (fun r : R ↦ (r.val.2.2.2, r.val.2.2.2)) Y.rel =
          P.subst (fun r : R ↦ (r.val.1.val.2.2, r.val.1.val.2.2)) Y.rel := by
        congr 2; funext r
        have hy : r.val.2.2.2 = r.val.1.val.2.2 := (Prod.ext_iff.mp r.property).2.symm
        exact Prod.ext hy hy
      rw [← hY2]
      exact inf_le_right.trans
        (G.subst_strict_rel_right (fun r : R ↦ r.val.2.2.1) (fun r : R ↦ r.val.2.2.2))
  refine le_inf ?_ ?_
  · rw [hF]
    exact inf_le_right.trans inf_le_left
  · exact (le_inf
      (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_left))
      (inf_le_left.trans inf_le_right)).trans hG

/-- Universal lift of a functional relation `H : FunctionalRel Z X` equalizing `F` and `G` into
`eqObj F G`. -/
def eqLift {Z X Y : TriposSet P} {F G : FunctionalRel X Y}
    (H : FunctionalRel Z X)
    (h : FunctionalRel.comp H F = FunctionalRel.comp H G) :
    FunctionalRel Z (eqObj F G) where
  rel := (H.rel : P.fiber (Z.carrier × (eqObj F G).carrier))
  strict := by
    refine le_inf (H.strict.trans inf_le_left) ?_
    rw [eqObj_eqDiag]
    exact eqLift_bound H h
  relExt := by
    rw [eqObj_rel, eqRel_def]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    refine le_trans ?_
      (H.subst_relExt (fun t : Z.carrier × Z.carrier × X.carrier × X.carrier ↦ t.1)
        (fun t ↦ t.2.1) (fun t ↦ t.2.2.1) (fun t ↦ t.2.2.2))
    exact le_inf inf_le_left (inf_le_right.trans inf_le_left)
  singleValued := by
    rw [eqObj_rel, eqRel_def]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    refine le_inf H.singleValued ?_
    have h1 : P.subst (fun t : Z.carrier × X.carrier × X.carrier ↦ (t.1, t.2.1)) H.rel ≤
        P.subst (fun t : Z.carrier × X.carrier × X.carrier ↦ t.2.1)
          (P.ex (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) (F.rel ⊓ G.rel)) := by
      simpa only [← P.subst_comp, Function.comp_def] using
        (P.subst (fun t : Z.carrier × X.carrier × X.carrier ↦ (t.1, t.2.1))).monotone
          (eqLift_bound H h)
    exact inf_le_left.trans h1
  total := H.total

@[simp]
lemma eqLift_rel {Z X Y : TriposSet P} {F G : FunctionalRel X Y}
    (H : FunctionalRel Z X) (h : FunctionalRel.comp H F = FunctionalRel.comp H G) :
    (eqLift H h).rel = H.rel := by
  rfl

/-- `eqObj F G` with `eqIncl F G` is a limit cone (equalizer) for `F` and `G` in `TriposSet P`. -/
noncomputable def isLimitEqObj {X Y : TriposSet P} (F G : FunctionalRel X Y) :
    IsLimit (Fork.ofι (X := X) (Y := Y)
      (f := _root_.Quotient.mk (functionalRelSetoid X Y) F)
      (g := _root_.Quotient.mk (functionalRelSetoid X Y) G)
      (P := eqObj F G)
      (_root_.Quotient.mk (functionalRelSetoid (eqObj F G) X) (eqIncl F G))
      (eqIncl_comp F G)) :=
  Fork.IsLimit.mk _
    (fun s ↦ _root_.Quotient.mk _ (eqLift s.ι.out (by
      have hs := s.condition
      rw [← _root_.Quotient.out_eq s.ι] at hs
      exact functionalRelSetoid_rel_eq (_root_.Quotient.exact hs))))
    (fun s ↦ by
      let sι : s.pt ⟶ X := s.ι
      have hs_eq : FunctionalRel.comp sι.out F = FunctionalRel.comp sι.out G := by
        have hs : CategoryStruct.comp (obj := TriposSet P) sι (_root_.Quotient.mk _ F) =
            CategoryStruct.comp (obj := TriposSet P) sι (_root_.Quotient.mk _ G) := s.condition
        rw [← _root_.Quotient.out_eq sι] at hs
        exact functionalRelSetoid_rel_eq (_root_.Quotient.exact hs)
      have hcomp : FunctionalRel.comp (eqLift sι.out hs_eq) (eqIncl F G) = sι.out := by
        refine FunctionalRel.eq_of_le ?_
        rw [FunctionalRel.comp_rel, eqLift_rel, eqIncl_rel, eqRel_def, P.ex_le_iff]
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        refine le_trans ?_
          (sι.out.subst_relExt (fun t : s.pt.carrier × X.carrier × X.carrier ↦ t.1)
            (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2))
        refine le_inf (le_inf ?_ inf_le_left) (inf_le_right.trans inf_le_left)
        exact inf_le_left.trans
          (sι.out.subst_strict_rel_left
            (fun t : s.pt.carrier × X.carrier × X.carrier ↦ t.1) (fun t ↦ t.2.1))
      change _root_.Quotient.mk _ _ = sι
      exact (congrArg (_root_.Quotient.mk _) hcomp).trans (_root_.Quotient.out_eq sι))
    (fun s m hm ↦ by
      let sι : s.pt ⟶ X := s.ι
      let mRel : FunctionalRel s.pt (eqObj F G) := m.out
      let sRel : FunctionalRel s.pt X := sι.out
      have hs_eq : FunctionalRel.comp sRel F = FunctionalRel.comp sRel G := by
        have hs : CategoryStruct.comp (obj := TriposSet P) sι (_root_.Quotient.mk _ F) =
            CategoryStruct.comp (obj := TriposSet P) sι (_root_.Quotient.mk _ G) := s.condition
        rw [← _root_.Quotient.out_eq sι] at hs
        exact functionalRelSetoid_rel_eq (_root_.Quotient.exact hs)
      have hm' : FunctionalRel.comp mRel (eqIncl F G) = sRel := by
        have h0 : m ≫ _root_.Quotient.mk _ (eqIncl F G) = sι := hm
        rw [← _root_.Quotient.out_eq m, ← _root_.Quotient.out_eq sι] at h0
        exact functionalRelSetoid_rel_eq (_root_.Quotient.exact h0)
      have hmeq : mRel = eqLift sRel hs_eq := by
        refine FunctionalRel.eq_of_le ?_
        rw [eqLift_rel, ← hm', FunctionalRel.comp_rel, eqIncl_rel, eqRel_def]
        rw [← P.subst_id (P.ex (fun t : s.pt.carrier × X.carrier × X.carrier ↦ (t.1, t.2.2)) _)]
        refine P.le_subst_ex_of_witness _root_.id
          (fun t : s.pt.carrier × X.carrier × X.carrier ↦ (t.1, t.2.2))
          (fun p : s.pt.carrier × X.carrier ↦ (p.1, p.2, p.2)) rfl ?_
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        have hs := mRel.strict
        rw [eqObj_eqDiag] at hs
        have hX_refl :
            P.subst (_root_.Prod.snd :
                s.pt.carrier × (eqObj F G).carrier → (eqObj F G).carrier)
              (P.ex (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) (F.rel ⊓ G.rel)) ≤
            P.subst (fun p : s.pt.carrier × (eqObj F G).carrier ↦ (p.2, p.2)) X.rel := by
          have hX0 :
              P.ex (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier) (F.rel ⊓ G.rel) ≤
                X.eqDiag := by
            rw [P.ex_le_iff]; exact inf_le_left.trans (F.strict.trans inf_le_left)
          have hX1 :=
            (P.subst (_root_.Prod.snd :
              s.pt.carrier × (eqObj F G).carrier → (eqObj F G).carrier)).monotone hX0
          rw [eqDiag_def, ← P.subst_comp] at hX1
          exact hX1
        have h_id : mRel.rel ≤
            P.subst (fun x : s.pt.carrier × X.carrier ↦ (x.1, x.2)) mRel.rel := by
          rw [show (fun x : s.pt.carrier × X.carrier ↦ (x.1, x.2)) = _root_.id from rfl, P.subst_id]
        exact le_inf h_id
          (le_inf ((hs.trans inf_le_right).trans hX_refl) (hs.trans inf_le_right))
      change m = _root_.Quotient.mk _ _
      rw [← _root_.Quotient.out_eq m]
      exact congrArg (_root_.Quotient.mk _) hmeq)

/-- `TriposSet P` has all equalizers. -/
instance instHasEqualizers : HasEqualizers (TriposSet P) where
  has_limit K := by
    let X := K.obj WalkingParallelPair.zero
    let Y := K.obj WalkingParallelPair.one
    have hpar : HasLimit
        (parallelPair (K.map WalkingParallelPairHom.left)
          (K.map WalkingParallelPairHom.right)) := by
      let f : X ⟶ Y := K.map WalkingParallelPairHom.left
      let g : X ⟶ Y := K.map WalkingParallelPairHom.right
      have hpar' : HasLimit
          (parallelPair (C := TriposSet P) (X := X) (Y := Y)
            (_root_.Quotient.mk (functionalRelSetoid X Y) f.out)
            (_root_.Quotient.mk (functionalRelSetoid X Y) g.out)) :=
        HasLimit.mk ⟨_, isLimitEqObj f.out g.out⟩
      rwa [_root_.Quotient.out_eq f, _root_.Quotient.out_eq g] at hpar'
    exact hasLimit_of_iso (diagramIsoParallelPair K).symm

/-- `TriposSet P` has all finite limits. -/
instance instHasFiniteLimits : HasFiniteLimits (TriposSet P) := by
  have : HasFiniteProducts (TriposSet P) := hasFiniteProducts_of_has_binary_and_terminal
  exact hasFiniteLimits_of_hasEqualizers_and_finite_products

/-! ### 2. Subobject Restriction and Monomorphisms in `TriposSet P` -/

/-- Sufficient condition for `[M] : U ⟶ X` in `TriposSet P` to be a monomorphism:
relational injectivity `M(u₁, x) ⊓ M(u₂, x) ≤ u₁ ~_U u₂`. -/
theorem mono_of_injective {U X : TriposSet P} (M : FunctionalRel U X)
    (hinj :
      P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.2)) M.rel ⊓
        P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.2.1, t.2.2)) M.rel ≤
      P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.1)) U.rel) :
    @Mono (TriposSet P) _ U X (_root_.Quotient.mk (functionalRelSetoid U X) M) where
  right_cancellation {Z} f g hfg := by
    let F := f.out
    let G := g.out
    have hFG : FunctionalRel.comp F M = FunctionalRel.comp G M := by
      let f' : Z ⟶ U := _root_.Quotient.mk _ F
      let g' : Z ⟶ U := _root_.Quotient.mk _ G
      let m' : U ⟶ X := _root_.Quotient.mk _ M
      have h0 : f' ≫ m' = g' ≫ m' := by
        simpa [f', g', m', F, G, _root_.Quotient.out_eq] using hfg
      exact functionalRelSetoid_rel_eq (_root_.Quotient.exact h0)
    have hle : F.rel ≤ G.rel := by
      have h1 : F.rel ≤ P.subst _root_.Prod.snd U.eqDiag ⊓ F.rel :=
        le_inf (F.strict.trans inf_le_right) le_rfl
      refine h1.trans (M.subst_ex_of_total _root_.Prod.snd F.rel G.rel ?_)
      let T := (Z.carrier × U.carrier) × X.carrier
      have hFM : P.subst (fun p : T ↦ (p.1.2, p.2)) M.rel ⊓
          P.subst _root_.Prod.fst F.rel ≤
          P.subst (fun p : T ↦ (p.1.1, p.2)) (FunctionalRel.comp F M).rel := by
        rw [FunctionalRel.comp_rel]
        refine P.le_subst_ex_of_witness
          (fun p : T ↦ (p.1.1, p.2))
          (fun t : Z.carrier × U.carrier × X.carrier ↦ (t.1, t.2.2))
          (fun p : T ↦ (p.1.1, p.1.2, p.2)) rfl ?_
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        exact le_inf inf_le_right inf_le_left
      have hGM : P.subst (fun p : T ↦ (p.1.1, p.2)) (FunctionalRel.comp F M).rel ≤
          P.subst (fun p : T ↦ (p.1.1, p.2)) (FunctionalRel.comp G M).rel :=
        le_of_eq (congrArg (fun K ↦ P.subst (fun p : T ↦ (p.1.1, p.2)) K.rel) hFG)
      rw [FunctionalRel.comp_rel] at hGM
      refine (le_inf (hFM.trans hGM) inf_le_left).trans ?_
      refine P.subst_ex_inf_le
        (fun p : T ↦ (p.1.1, p.2))
        (fun t : Z.carrier × U.carrier × X.carrier ↦ (t.1, t.2.2))
        (P.subst (fun t : Z.carrier × U.carrier × X.carrier ↦ (t.1, t.2.1)) G.rel ⊓
          P.subst (fun t : Z.carrier × U.carrier × X.carrier ↦ (t.2.1, t.2.2)) M.rel)
        _ _ ?_
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      let Q := {q : T × (Z.carrier × U.carrier × X.carrier) //
        (q.1.1.1, q.1.2) = (q.2.1, q.2.2.2)}
      refine le_trans ?_
        (G.subst_relExt (fun q : Q ↦ q.val.1.1.1) (fun q ↦ q.val.2.1)
          (fun q ↦ q.val.2.2.1) (fun q ↦ q.val.1.1.2))
      have hZ_eq : P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.1)) Z.rel =
          P.subst (fun q : Q ↦ (q.val.1.1.1, q.val.2.1)) Z.rel := by
        congr 2; funext q; exact Prod.ext (Prod.ext_iff.mp q.property).1.symm rfl
      have hM1_eq : P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.2.2.2)) M.rel =
          P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1.2)) M.rel := by
        congr 2; funext q; exact Prod.ext rfl (Prod.ext_iff.mp q.property).2.symm
      have hU_rel : P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1.2)) M.rel ⊓
          P.subst (fun q : Q ↦ (q.val.1.1.2, q.val.1.2)) M.rel ≤
          P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1.1.2)) U.rel := by
        let k : Q → U.carrier × U.carrier × X.carrier :=
          fun q ↦ (q.val.2.2.1, q.val.1.1.2, q.val.1.2)
        simpa only [P.subst_inf, ← P.subst_comp, Function.comp_def] using
          (P.subst k).monotone hinj
      refine le_inf (le_inf ?_ ?_) ?_
      · rw [← hZ_eq]
        exact (inf_le_left.trans inf_le_left).trans
          (G.subst_strict_rel_left (fun q : Q ↦ q.val.2.1) (fun q ↦ q.val.2.2.1))
      · exact inf_le_left.trans inf_le_left
      · exact (le_inf (hM1_eq ▸ (inf_le_left.trans inf_le_right)) inf_le_right).trans hU_rel
    rw [← _root_.Quotient.out_eq f, ← _root_.Quotient.out_eq g]
    exact congrArg (_root_.Quotient.mk _) (FunctionalRel.eq_of_le hle)

/-- Restriction of `A : TriposSet P` to an extensional predicate `φ : P.fiber A.carrier`. -/
@[expose, reducible]
def restrictObj (A : TriposSet P) (φ : P.fiber A.carrier)
    (hφ : ∀ {Γ : Type u} (a₁ a₂ : Γ → A.carrier),
      P.subst a₁ φ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) A.rel ≤ P.subst a₂ φ) : TriposSet P where
  carrier := A.carrier
  rel := A.rel ⊓ P.subst _root_.Prod.fst φ
  symm := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    refine le_inf (inf_le_left.trans A.symm) ?_
    rw [inf_comm]
    exact hφ _root_.Prod.snd _root_.Prod.fst
  trans := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := A.carrier × A.carrier × A.carrier
    exact le_inf
      ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
        (A.subst_trans_rel (fun t : T ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2)))
      (inf_le_left.trans inf_le_right)

lemma restrictObj_carrier (A : TriposSet P) (φ : P.fiber A.carrier)
    (hφ : ∀ {Γ : Type u} (a₁ a₂ : Γ → A.carrier),
      P.subst a₁ φ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) A.rel ≤ P.subst a₂ φ) :
    (restrictObj A φ hφ).carrier = A.carrier := rfl

lemma restrictObj_rel (A : TriposSet P) (φ : P.fiber A.carrier)
    (hφ : ∀ {Γ : Type u} (a₁ a₂ : Γ → A.carrier),
      P.subst a₁ φ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) A.rel ≤ P.subst a₂ φ) :
    (restrictObj A φ hφ).rel = A.rel ⊓ P.subst _root_.Prod.fst φ := rfl

lemma restrictObj_eqDiag (A : TriposSet P) (φ : P.fiber A.carrier)
    (hφ : ∀ {Γ : Type u} (a₁ a₂ : Γ → A.carrier),
      P.subst a₁ φ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) A.rel ≤ P.subst a₂ φ) :
    (restrictObj A φ hφ).eqDiag = A.eqDiag ⊓ φ := by
  rw [eqDiag_def, restrictObj_rel, P.subst_inf, ← P.subst_comp, P.subst_id, eqDiag_def]

/-- Canonical inclusion functional relation `restrictObj A φ hφ ⟶ A` in `TriposSet P`. -/
def restrictIncl (A : TriposSet P) (φ : P.fiber A.carrier)
    (hφ : ∀ {Γ : Type u} (a₁ a₂ : Γ → A.carrier),
      P.subst a₁ φ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) A.rel ≤ P.subst a₂ φ) :
    FunctionalRel (restrictObj A φ hφ) A where
  rel := A.rel ⊓ P.subst _root_.Prod.fst φ
  strict := by
    rw [restrictObj_eqDiag, P.subst_inf]
    refine le_inf (le_inf ?_ inf_le_right) ?_
    · rw [← P.subst_id A.rel]
      exact inf_le_left.trans (A.subst_rel_le_eqDiag_left _root_.Prod.fst _root_.Prod.snd)
    · rw [← P.subst_id A.rel]
      exact inf_le_left.trans (A.subst_rel_le_eqDiag_right _root_.Prod.fst _root_.Prod.snd)
  relExt := by
    rw [restrictObj_rel]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := A.carrier × A.carrier × A.carrier × A.carrier
    refine le_inf ?_ (inf_le_left.trans (inf_le_left.trans inf_le_right))
    exact (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans (inf_le_right.trans inf_le_left))) inf_le_right).trans
      ((inf_le_inf_right _
          (A.subst_trans_rel (fun t : T ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2.1))).trans
        (A.subst_trans_rel (fun t : T ↦ t.1) (fun t ↦ t.2.2.1) (fun t ↦ t.2.2.2)))
  singleValued := by
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := A.carrier × A.carrier × A.carrier
    exact (le_inf ((inf_le_left.trans inf_le_left).trans
      (A.subst_swap_rel (fun t : T ↦ t.1) (fun t ↦ t.2.1)))
      (inf_le_right.trans inf_le_left)).trans
      (A.subst_trans_rel (fun t : T ↦ t.2.1) (fun t ↦ t.1) (fun t ↦ t.2.2))
  total := by
    rw [restrictObj_eqDiag, ← P.subst_id (P.ex _root_.Prod.fst _)]
    exact P.le_subst_ex_of_witness _root_.id _root_.Prod.fst (fun a ↦ (a, a)) rfl
      (by rw [P.subst_inf, ← P.subst_comp, P.subst_id, ← eqDiag_def])

@[simp]
lemma restrictIncl_rel (A : TriposSet P) (φ : P.fiber A.carrier)
    (hφ : ∀ {Γ : Type u} (a₁ a₂ : Γ → A.carrier),
      P.subst a₁ φ ⊓ P.subst (fun γ ↦ (a₁ γ, a₂ γ)) A.rel ≤ P.subst a₂ φ) :
    (restrictIncl A φ hφ).rel = A.rel ⊓ P.subst _root_.Prod.fst φ := by
  rfl

/-- Necessary condition for a monomorphism `[M] : U ⟶ X` in `TriposSet P`:
relational injectivity `M(u₁, x) ⊓ M(u₂, x) ≤ u₁ ~_U u₂`. -/
theorem injective_of_mono {U X : TriposSet P} (M : FunctionalRel U X)
    [@Mono (TriposSet P) _ U X (_root_.Quotient.mk (functionalRelSetoid U X) M)] :
    P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.2)) M.rel ⊓
      P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.2.1, t.2.2)) M.rel ≤
    P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.1)) U.rel := by
  let witness : P.fiber (U.carrier × U.carrier) :=
    P.ex (fun t : (U.carrier × U.carrier) × X.carrier ↦ t.1)
      (P.subst (fun t : (U.carrier × U.carrier) × X.carrier ↦ (t.1.1, t.2)) M.rel ⊓
        P.subst (fun t : (U.carrier × U.carrier) × X.carrier ↦ (t.1.2, t.2)) M.rel)
  have hwitness_ext : ∀ {Γ : Type u} (p₁ p₂ : Γ → U.carrier × U.carrier),
      P.subst p₁ witness ⊓ P.subst (fun γ ↦ (p₁ γ, p₂ γ)) (prodObj U U).rel ≤
        P.subst p₂ witness := fun {Γ} p₁ p₂ ↦ by
    dsimp only [witness]
    refine P.subst_ex_inf_le p₁ (fun t : (U.carrier × U.carrier) × X.carrier ↦ t.1) _ _ _ ?_
    rw [← P.subst_comp, ← P.subst_comp]
    let Q := {q : Γ × ((U.carrier × U.carrier) × X.carrier) // p₁ q.1 = q.2.1}
    refine P.le_subst_ex_of_witness (fun q : Q ↦ p₂ q.val.1)
      (fun t : (U.carrier × U.carrier) × X.carrier ↦ t.1)
      (fun q : Q ↦ (p₂ q.val.1, q.val.2.2)) rfl ?_
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    have hm1 : P.subst (fun q : Q ↦ ((p₁ q.val.1).1, q.val.2.2)) M.rel =
        P.subst (fun q : Q ↦ (q.val.2.1.1, q.val.2.2)) M.rel := by
      congr 2; funext q; exact Prod.ext (Prod.ext_iff.mp q.property).1 rfl
    have hm2 : P.subst (fun q : Q ↦ ((p₁ q.val.1).2, q.val.2.2)) M.rel =
        P.subst (fun q : Q ↦ (q.val.2.1.2, q.val.2.2)) M.rel := by
      congr 2; funext q; exact Prod.ext (Prod.ext_iff.mp q.property).2 rfl
    refine le_inf ?_ ?_
    · refine le_trans ?_
        (M.subst_relExt (fun q : Q ↦ (p₂ q.val.1).1) (fun q ↦ (p₁ q.val.1).1)
          (fun q ↦ q.val.2.2) (fun q ↦ q.val.2.2))
      rw [hm1]
      refine le_inf (le_inf ((inf_le_right.trans inf_le_left).trans
        (U.subst_swap_rel _ _)) (inf_le_left.trans inf_le_left)) ?_
      exact (inf_le_left.trans inf_le_left).trans
        (M.subst_strict_rel_right (fun q : Q ↦ q.val.2.1.1) (fun q ↦ q.val.2.2))
    · refine le_trans ?_
        (M.subst_relExt (fun q : Q ↦ (p₂ q.val.1).2) (fun q ↦ (p₁ q.val.1).2)
          (fun q ↦ q.val.2.2) (fun q ↦ q.val.2.2))
      rw [hm2]
      refine le_inf (le_inf ((inf_le_right.trans inf_le_right).trans
        (U.subst_swap_rel _ _)) (inf_le_left.trans inf_le_right)) ?_
      exact (inf_le_left.trans inf_le_right).trans
        (M.subst_strict_rel_right (fun q : Q ↦ q.val.2.1.2) (fun q ↦ q.val.2.2))
  let K := restrictObj (prodObj U U) witness hwitness_ext
  let incl := restrictIncl (prodObj U U) witness hwitness_ext
  let K₁ := FunctionalRel.comp incl (prodFst U U)
  let K₂ := FunctionalRel.comp incl (prodSnd U U)
  have hK₁M : FunctionalRel.comp K₁ M = FunctionalRel.comp K₂ M := by
    refine FunctionalRel.eq_of_le ?_
    dsimp only [K₁, K₂, incl, witness]
    simp only [FunctionalRel.comp_rel, restrictIncl_rel, prodFst_rel, prodSnd_rel]
    rw [P.ex_le_iff]
    refine P.subst_ex_inf_le
      (fun t : (U.carrier × U.carrier) × U.carrier × X.carrier ↦ (t.1, t.2.1))
      (fun s : (U.carrier × U.carrier) × (U.carrier × U.carrier) × U.carrier ↦ (s.1, s.2.2))
      _ _ _ ?_
    rw [← P.subst_comp]
    let Q₁ := {q : ((U.carrier × U.carrier) × U.carrier × X.carrier) ×
      ((U.carrier × U.carrier) × (U.carrier × U.carrier) × U.carrier) //
      (q.1.1, q.1.2.1) = (q.2.1, q.2.2.2)}
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    rw [inf_assoc (P.subst (fun x : Q₁ ↦ (x.val.2.1.1, x.val.2.2.1.1)) U.rel ⊓
      P.subst (fun x : Q₁ ↦ (x.val.2.1.2, x.val.2.2.1.2)) U.rel), inf_left_comm, inf_assoc]
    refine P.subst_ex_inf_le
      (fun q : Q₁ ↦ q.val.2.1)
      (fun w : (U.carrier × U.carrier) × X.carrier ↦ w.1) _ _ _ ?_
    rw [← P.subst_comp]
    let Q := {r : Q₁ × ((U.carrier × U.carrier) × X.carrier) // r.1.val.2.1 = r.2.1}
    refine P.le_subst_ex_of_witness
      (fun r : Q ↦ (r.val.1.val.1.1, r.val.1.val.1.2.2))
      (fun t : (U.carrier × U.carrier) × U.carrier × X.carrier ↦ (t.1, t.2.2))
      (fun r : Q ↦ (r.val.1.val.1.1, r.val.1.val.2.1.2, r.val.1.val.1.2.2)) rfl ?_
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    have hM_u1 :
        P.subst (fun r : Q ↦ (r.val.1.val.2.1.1, r.val.1.val.2.2.1.1)) U.rel ⊓
          (P.subst (fun r : Q ↦ (r.val.1.val.2.2.1.1, r.val.1.val.2.2.2)) U.rel ⊓
            P.subst (fun r : Q ↦ (r.val.1.val.1.2.1, r.val.1.val.1.2.2)) M.rel) ≤
        P.subst (fun r : Q ↦ (r.val.2.1.1, r.val.1.val.1.2.2)) M.rel := by
      have hm1 : P.subst (fun r : Q ↦ (r.val.1.val.2.2.2, r.val.1.val.1.2.2)) M.rel =
          P.subst (fun r : Q ↦ (r.val.1.val.1.2.1, r.val.1.val.1.2.2)) M.rel :=
        congrArg (fun p ↦ P.subst p M.rel) (funext fun r ↦
          Prod.ext (Prod.ext_iff.mp r.val.1.property).2.symm rfl)
      have hm2 : P.subst (fun r : Q ↦ (r.val.1.val.2.1.1, r.val.1.val.1.2.2)) M.rel =
          P.subst (fun r : Q ↦ (r.val.2.1.1, r.val.1.val.1.2.2)) M.rel :=
        congrArg (fun p ↦ P.subst p M.rel) (funext fun r ↦
          Prod.ext (Prod.ext_iff.mp r.property).1 rfl)
      have hmid :
          P.subst (fun r : Q ↦ (r.val.1.val.2.2.1.1, r.val.1.val.2.2.2)) U.rel ⊓
            P.subst (fun r : Q ↦ (r.val.1.val.1.2.1, r.val.1.val.1.2.2)) M.rel ≤
          P.subst (fun r : Q ↦ (r.val.1.val.2.2.1.1, r.val.1.val.1.2.2)) M.rel := by
        refine le_trans ?_
          (M.subst_relExt (fun r : Q ↦ r.val.1.val.2.2.1.1) (fun r ↦ r.val.1.val.2.2.2)
            (fun r ↦ r.val.1.val.1.2.2) (fun r ↦ r.val.1.val.1.2.2))
        rw [hm1]
        exact le_inf (le_inf inf_le_left inf_le_right)
          (inf_le_right.trans (M.subst_strict_rel_right _ _))
      rw [← hm2]
      refine le_trans (inf_le_inf_left _ hmid) ?_
      refine le_trans ?_
        (M.subst_relExt (fun r : Q ↦ r.val.1.val.2.1.1) (fun r ↦ r.val.1.val.2.2.1.1)
          (fun r ↦ r.val.1.val.1.2.2) (fun r ↦ r.val.1.val.1.2.2))
      exact le_inf (le_inf inf_le_left inf_le_right)
        (inf_le_right.trans (M.subst_strict_rel_right _ _))
    have hX :
        P.subst (fun r : Q ↦ (r.val.1.val.2.1.1, r.val.1.val.2.2.1.1)) U.rel ⊓
          (P.subst (fun r : Q ↦ (r.val.1.val.2.2.1.1, r.val.1.val.2.2.2)) U.rel ⊓
            P.subst (fun r : Q ↦ (r.val.1.val.1.2.1, r.val.1.val.1.2.2)) M.rel) ⊓
          P.subst (fun r : Q ↦ (r.val.2.1.1, r.val.2.2)) M.rel ≤
        P.subst (fun r : Q ↦ (r.val.1.val.1.2.2, r.val.2.2)) X.rel :=
      (inf_le_inf_right _ hM_u1).trans
        (M.subst_singleValued (fun r : Q ↦ r.val.2.1.1)
          (fun r ↦ r.val.1.val.1.2.2) (fun r ↦ r.val.2.2))
    have hM_u2 :
        P.subst (fun r : Q ↦ (r.val.2.1.2, r.val.2.2)) M.rel ⊓
          (P.subst (fun r : Q ↦ (r.val.1.val.2.1.1, r.val.1.val.2.2.1.1)) U.rel ⊓
            (P.subst (fun r : Q ↦ (r.val.1.val.2.2.1.1, r.val.1.val.2.2.2)) U.rel ⊓
              P.subst (fun r : Q ↦ (r.val.1.val.1.2.1, r.val.1.val.1.2.2)) M.rel) ⊓
            P.subst (fun r : Q ↦ (r.val.2.1.1, r.val.2.2)) M.rel) ≤
        P.subst (fun r : Q ↦ (r.val.1.val.2.1.2, r.val.1.val.1.2.2)) M.rel := by
      have hm3 : P.subst (fun r : Q ↦ (r.val.2.1.2, r.val.2.2)) M.rel =
          P.subst (fun r : Q ↦ (r.val.1.val.2.1.2, r.val.2.2)) M.rel :=
        congrArg (fun p ↦ P.subst p M.rel) (funext fun r ↦
          Prod.ext (Prod.ext_iff.mp r.property).2.symm rfl)
      refine le_trans ?_
        (M.subst_relExt (fun r : Q ↦ r.val.1.val.2.1.2) (fun r ↦ r.val.1.val.2.1.2)
          (fun r ↦ r.val.2.2) (fun r ↦ r.val.1.val.1.2.2))
      rw [hm3]
      refine le_inf (le_inf ?_ inf_le_left) ((inf_le_right.trans hX).trans (X.subst_swap_rel _ _))
      exact inf_le_left.trans
        (M.subst_strict_rel_left (fun r : Q ↦ r.val.1.val.2.1.2) (fun r ↦ r.val.2.2))
    refine le_inf ?_ ?_
    · refine P.le_subst_ex_of_witness
        (fun r : Q ↦ (r.val.1.val.1.1, r.val.1.val.2.1.2))
        (fun s : (U.carrier × U.carrier) × (U.carrier × U.carrier) × U.carrier ↦ (s.1, s.2.2))
        (fun r : Q ↦ (r.val.1.val.1.1, r.val.1.val.2.2.1, r.val.1.val.2.1.2)) rfl ?_
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      have hconj1 :
          P.subst (fun r : Q ↦ (r.val.1.val.2.1.1, r.val.1.val.2.2.1.1)) U.rel ≤
          P.subst (fun r : Q ↦ (r.val.1.val.1.1.1, r.val.1.val.2.2.1.1)) U.rel :=
        le_of_eq (congrArg (fun p ↦ P.subst p U.rel) (funext fun r ↦
          Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp r.val.1.property).1).1.symm rfl))
      have hconj2 :
          P.subst (fun r : Q ↦ (r.val.1.val.2.1.2, r.val.1.val.2.2.1.2)) U.rel ≤
          P.subst (fun r : Q ↦ (r.val.1.val.1.1.2, r.val.1.val.2.2.1.2)) U.rel :=
        le_of_eq (congrArg (fun p ↦ P.subst p U.rel) (funext fun r ↦
          Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp r.val.1.property).1).2.symm rfl))
      have hconj3 :
          P.subst (fun r : Q ↦ (r.val.2.1.1, r.val.2.2)) M.rel ⊓
            P.subst (fun r : Q ↦ (r.val.2.1.2, r.val.2.2)) M.rel ≤
          P.subst (fun r : Q ↦ r.val.1.val.1.1) witness := by
        have hw_eq : P.subst (fun r : Q ↦ r.val.1.val.1.1) witness =
            P.subst (fun r : Q ↦ r.val.2.1) witness :=
          congrArg (fun p ↦ P.subst p witness) (funext fun r ↦
            ((Prod.ext_iff.mp r.val.1.property).1).trans r.property)
        rw [hw_eq]
        dsimp only [witness]
        refine P.le_subst_ex_of_witness (fun r : Q ↦ r.val.2.1)
          (fun t : (U.carrier × U.carrier) × X.carrier ↦ t.1)
          (fun r : Q ↦ (r.val.2.1, r.val.2.2)) rfl ?_
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        exact le_rfl
      refine le_inf (le_inf (le_inf ?_ ?_) ?_) (le_inf ?_ ?_)
      · exact (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))).trans hconj1
      · exact (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans hconj2
      · exact inf_le_left.trans hconj3
      · exact (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_left))).trans
          (U.subst_rel_le_eqDiag_left (fun r : Q ↦ r.val.1.val.2.2.1.1) (fun r ↦ r.val.1.val.2.2.2))
      · exact (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))).trans
          (U.subst_swap_rel (fun r : Q ↦ r.val.1.val.2.1.2) (fun r ↦ r.val.1.val.2.2.1.2))
    · refine (le_inf (inf_le_left.trans inf_le_right)
        (le_inf (le_inf (inf_le_right.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
          (le_inf (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans inf_le_left)))
            (inf_le_right.trans inf_le_right)))
          (inf_le_left.trans inf_le_left))).trans hM_u2
  have hK₁K₂ : K₁ = K₂ := by
    let k1 : K ⟶ U := _root_.Quotient.mk _ K₁
    let k2 : K ⟶ U := _root_.Quotient.mk _ K₂
    let m' : U ⟶ X := _root_.Quotient.mk _ M
    have h0 : k1 ≫ m' = k2 ≫ m' :=
      congrArg (_root_.Quotient.mk (functionalRelSetoid K X)) hK₁M
    have hq := (cancel_mono m').mp h0
    exact functionalRelSetoid_rel_eq (_root_.Quotient.exact hq)
  let g : U.carrier × U.carrier × X.carrier → K.carrier × U.carrier :=
    fun t ↦ ((t.1, t.2.1), t.1)
  have hrel_eq : P.subst g K₁.rel = P.subst g K₂.rel := congrArg (fun F ↦ P.subst g F.rel) hK₁K₂
  have hlhs : P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.2)) M.rel ⊓
      P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.2.1, t.2.2)) M.rel ≤
      P.subst g K₁.rel := by
    dsimp only [K₁, incl, witness, g]
    simp only [FunctionalRel.comp_rel, restrictIncl_rel, prodFst_rel]
    refine P.le_subst_ex_of_witness
      (fun t : U.carrier × U.carrier × X.carrier ↦ ((t.1, t.2.1), t.1))
      (fun s : (U.carrier × U.carrier) × (U.carrier × U.carrier) × U.carrier ↦ (s.1, s.2.2))
      (fun t : U.carrier × U.carrier × X.carrier ↦ ((t.1, t.2.1), (t.1, t.2.1), t.1)) rfl ?_
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    have hu1 : P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.2)) M.rel ⊓
        P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.2.1, t.2.2)) M.rel ≤
        P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.1)) U.rel :=
      inf_le_left.trans (M.subst_strict_rel_left
        (fun t : U.carrier × U.carrier × X.carrier ↦ t.1)
        (fun t : U.carrier × U.carrier × X.carrier ↦ t.2.2))
    have hu2 : P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.2)) M.rel ⊓
        P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.2.1, t.2.2)) M.rel ≤
        P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.2.1, t.2.1)) U.rel :=
      inf_le_right.trans (M.subst_strict_rel_left
        (fun t : U.carrier × U.carrier × X.carrier ↦ t.2.1)
        (fun t : U.carrier × U.carrier × X.carrier ↦ t.2.2))
    have hw : P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.2)) M.rel ⊓
        P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.2.1, t.2.2)) M.rel ≤
        P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.1))
          (P.ex (fun s : (U.carrier × U.carrier) × X.carrier ↦ s.1)
            (P.subst (fun s : (U.carrier × U.carrier) × X.carrier ↦ (s.1.1, s.2)) M.rel ⊓
              P.subst (fun s : (U.carrier × U.carrier) × X.carrier ↦ (s.1.2, s.2)) M.rel)) := by
      refine P.le_subst_ex_of_witness
        (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.1))
        (fun s : (U.carrier × U.carrier) × X.carrier ↦ s.1)
        (fun t : U.carrier × U.carrier × X.carrier ↦ ((t.1, t.2.1), t.2.2)) rfl ?_
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      exact le_rfl
    exact le_inf (le_inf (le_inf hu1 hu2) hw)
      (le_inf hu1 (hu2.trans (U.subst_rel_le_eqDiag_left _ _)))
  have hrhs : P.subst g K₂.rel ≤
      P.subst (fun t : U.carrier × U.carrier × X.carrier ↦ (t.1, t.2.1)) U.rel := by
    dsimp only [K₂, incl, g]
    simp only [FunctionalRel.comp_rel, restrictIncl_rel, prodSnd_rel]
    rw [← inf_top_eq (P.subst _ (P.ex _ _))]
    refine P.subst_ex_inf_le
      (fun t : U.carrier × U.carrier × X.carrier ↦ ((t.1, t.2.1), t.1))
      (fun s : (U.carrier × U.carrier) × (U.carrier × U.carrier) × U.carrier ↦ (s.1, s.2.2))
      _ ⊤ _ ?_
    rw [P.subst_top, inf_top_eq, ← P.subst_comp]
    let Q := {q : (U.carrier × U.carrier × X.carrier) ×
      ((U.carrier × U.carrier) × (U.carrier × U.carrier) × U.carrier) //
      ((q.1.1, q.1.2.1), q.1.1) = (q.2.1, q.2.2.2)}
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    have h1 : P.subst (fun q : Q ↦ (q.val.1.2.1, q.val.2.2.1.2)) U.rel =
        P.subst (fun q : Q ↦ (q.val.2.1.2, q.val.2.2.1.2)) U.rel := by
      congr 2; funext q
      exact Prod.ext (congrArg _root_.Prod.snd (Prod.ext_iff.mp q.property).1) rfl
    have h2 : P.subst (fun q : Q ↦ (q.val.2.2.1.2, q.val.2.2.2)) U.rel =
        P.subst (fun q : Q ↦ (q.val.2.2.1.2, q.val.1.1)) U.rel := by
      congr 2; funext q
      exact Prod.ext rfl (Prod.ext_iff.mp q.property).2.symm
    have htrans := U.subst_trans_rel (fun q : Q ↦ q.val.1.2.1) (fun q ↦ q.val.2.2.1.2)
      (fun q ↦ q.val.1.1)
    rw [h1] at htrans
    rw [h2]
    exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_right.trans inf_le_right)).trans (htrans.trans (U.subst_swap_rel _ _))
  exact (hlhs.trans (le_of_eq hrel_eq)).trans hrhs

end FiniteLimitsAndMonos

end TriposSet

end CategoryTheory
