module

public import PaperLib.CategoryTheory.Logic.TriposClassifier

/-!
# Exponential Objects, Elementary Topos Structure, and Tripos Equivalences for `TriposSet P`

This module completes the Hyland–Johnstone–Pitts tripos-to-topos theorem for an arbitrary set-based
tripos `P`, establishing exponential objects and Cartesian closure, Lawvere–Tierney elementary
topos and power-object instances, categorical equivalences induced by tripos isomorphisms, and
non-equivalence separation between implicative tripos topoi over distinct frames.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `CategoryTheory.TriposSet.expObj`, `CategoryTheory.TriposSet.expCurryRel`,
  `CategoryTheory.TriposSet.expUncurryRel`, `CategoryTheory.TriposSet.prodExpEquiv`,
  `CategoryTheory.TriposSet.expFunctor`, `CategoryTheory.TriposSet.prodAdjunction`: exponential
  objects `Y ^ X` on relation codes `X.carrier × Y.carrier → P.genericCarrier` and the right
  adjoint to `Limits.prod.functor.obj X`.
- `CategoryTheory.TriposSet.instIsElementaryTopos`, `CategoryTheory.TriposSet.instHasPowerObjects`:
  Lawvere–Tierney elementary topos and power-object instances on `TriposSet P`.
- `CategoryTheory.TriposIso.mapFunctionalRel`, `CategoryTheory.TriposIso.mapFunctor`,
  `CategoryTheory.TriposIso.toEquivalence`, `CategoryTheory.TriposIso.nonempty_equivalence`:
  equivalence of categories `TriposSet P ≌ TriposSet Q` induced by a tripos isomorphism.
- `CategoryTheory.TriposSet.not_nonempty_equivalence_bool_fin3`: categorical non-equivalence
  between the implicative tripos topoi over `Bool` and `Fin 3`.

## References

- J. M. E. Hyland, P. T. Johnstone, and A. M. Pitts (1980), *Tripos theory*, Mathematical
  Proceedings of the Cambridge Philosophical Society 88(2), 205–231.
- A. Miquel (2020), *Implicative algebras: a new foundation for realizability and forcing*,
  Mathematical Structures in Computer Science 30(5), 458–510.
- A. M. Pitts (2002), *Tripos theory in retrospect*, Mathematical Structures in Computer Science
  12(3), 265–279.
- J. van Oosten (2008), *Realizability: An Introduction to its Categorical Side*, Studies in Logic
  and the Foundations of Mathematics 152, Elsevier.
* Samuele Maschio, *Implicative models of intuitionistic set theory*, arXiv:2301.11740 (2023)
  (source licensed under CC BY 4.0).
-/

public section

universe w w' u

namespace CategoryTheory

open Limits

namespace TriposSet

section Exponentials

variable {P : SetTripos.{w, u}}

/-- Evaluation of a `P.genericCarrier`-valued relation code `f` at `(x, y)` in context `Γ`. -/
private abbrev appGen (P : SetTripos.{w, u}) (X Y : TriposSet P) {Γ : Type u}
    (f : Γ → X.carrier × Y.carrier → P.genericCarrier)
    (x : Γ → X.carrier) (y : Γ → Y.carrier) : P.fiber Γ :=
  P.subst (fun γ ↦ f γ (x γ, y γ)) P.genericPred

private def expStrictPred (X Y : TriposSet P) :
    P.fiber (X.carrier × Y.carrier → P.genericCarrier) :=
  let F := X.carrier × Y.carrier → P.genericCarrier
  P.fa (_root_.Prod.fst : F × X.carrier × Y.carrier → F)
    (appGen P X Y (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) ⇨
      (P.subst (fun p : F × X.carrier × Y.carrier ↦ p.2.1) X.eqDiag ⊓
        P.subst (fun p : F × X.carrier × Y.carrier ↦ p.2.2) Y.eqDiag))

private def expRelExtPred (X Y : TriposSet P) :
    P.fiber (X.carrier × Y.carrier → P.genericCarrier) :=
  let F := X.carrier × Y.carrier → P.genericCarrier
  let Δ := X.carrier × X.carrier × Y.carrier × Y.carrier
  P.fa (_root_.Prod.fst : F × Δ → F)
    ((P.subst (fun p : F × Δ ↦ (p.2.1, p.2.2.1)) X.rel ⊓
        appGen P X Y (fun p ↦ p.1) (fun p ↦ p.2.2.1) (fun p ↦ p.2.2.2.1) ⊓
        P.subst (fun p : F × Δ ↦ (p.2.2.2.1, p.2.2.2.2)) Y.rel) ⇨
      appGen P X Y (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.2.2))

private def expSingleValuedPred (X Y : TriposSet P) :
    P.fiber (X.carrier × Y.carrier → P.genericCarrier) :=
  let F := X.carrier × Y.carrier → P.genericCarrier
  let Δ := X.carrier × Y.carrier × Y.carrier
  P.fa (_root_.Prod.fst : F × Δ → F)
    ((appGen P X Y (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.1) ⊓
        appGen P X Y (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.2)) ⇨
      P.subst (fun p : F × Δ ↦ (p.2.2.1, p.2.2.2)) Y.rel)

private def expTotalPred (X Y : TriposSet P) :
    P.fiber (X.carrier × Y.carrier → P.genericCarrier) :=
  let F := X.carrier × Y.carrier → P.genericCarrier
  P.fa (_root_.Prod.fst : F × X.carrier → F)
    (P.subst (fun p : F × X.carrier ↦ p.2) X.eqDiag ⇨
      P.ex (fun t : F × X.carrier × Y.carrier ↦ (t.1, t.2.1))
        (appGen P X Y (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2)))

private def isFuncRelPred (X Y : TriposSet P) :
    P.fiber (X.carrier × Y.carrier → P.genericCarrier) :=
  expStrictPred X Y ⊓ expRelExtPred X Y ⊓ expSingleValuedPred X Y ⊓ expTotalPred X Y

private def extEqPred (X Y : TriposSet P) :
    P.fiber ((X.carrier × Y.carrier → P.genericCarrier) ×
      (X.carrier × Y.carrier → P.genericCarrier)) :=
  let F := X.carrier × Y.carrier → P.genericCarrier
  P.fa (_root_.Prod.fst : (F × F) × X.carrier × Y.carrier → F × F)
    ((appGen P X Y (fun p ↦ p.1.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) ⇨
        appGen P X Y (fun p ↦ p.1.2) (fun p ↦ p.2.1) (fun p ↦ p.2.2)) ⊓
      (appGen P X Y (fun p ↦ p.1.2) (fun p ↦ p.2.1) (fun p ↦ p.2.2) ⇨
        appGen P X Y (fun p ↦ p.1.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2)))

/-- Partial equivalence relation defining the exponential object `Y ^ X` in `TriposSet P`. -/
def expRel (X Y : TriposSet P) :
    P.fiber ((X.carrier × Y.carrier → P.genericCarrier) ×
      (X.carrier × Y.carrier → P.genericCarrier)) :=
  P.subst _root_.Prod.fst (isFuncRelPred X Y) ⊓ extEqPred X Y

private lemma le_subst_expStrictPred_iff {X Y : TriposSet P} {Γ : Type u}
    (f : Γ → X.carrier × Y.carrier → P.genericCarrier) (θ : P.fiber Γ) :
    θ ≤ P.subst f (expStrictPred X Y) ↔
      P.subst _root_.Prod.fst θ ⊓
        appGen P X Y (fun p : Γ × X.carrier × Y.carrier ↦ f p.1)
          (fun p ↦ p.2.1) (fun p ↦ p.2.2) ≤
      P.subst (fun p : Γ × X.carrier × Y.carrier ↦ p.2.1) X.eqDiag ⊓
        P.subst (fun p : Γ × X.carrier × Y.carrier ↦ p.2.2) Y.eqDiag := by
  dsimp only [expStrictPred, appGen]
  rw [P.le_subst_fa_himp_iff]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, _root_.Prod.map]

private lemma le_subst_expRelExtPred_iff {X Y : TriposSet P} {Γ : Type u}
    (f : Γ → X.carrier × Y.carrier → P.genericCarrier) (θ : P.fiber Γ) :
    θ ≤ P.subst f (expRelExtPred X Y) ↔
      P.subst _root_.Prod.fst θ ⊓
        (P.subst (fun p : Γ × X.carrier × X.carrier × Y.carrier × Y.carrier ↦ (p.2.1, p.2.2.1))
            X.rel ⊓
          appGen P X Y (fun p ↦ f p.1) (fun p ↦ p.2.2.1) (fun p ↦ p.2.2.2.1) ⊓
          P.subst (fun p : Γ × X.carrier × X.carrier × Y.carrier × Y.carrier ↦
              (p.2.2.2.1, p.2.2.2.2)) Y.rel) ≤
      appGen P X Y (fun p : Γ × X.carrier × X.carrier × Y.carrier × Y.carrier ↦ f p.1)
        (fun p ↦ p.2.1) (fun p ↦ p.2.2.2.2) := by
  dsimp only [expRelExtPred, appGen]
  rw [P.le_subst_fa_himp_iff]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, _root_.Prod.map]

private lemma le_subst_expSingleValuedPred_iff {X Y : TriposSet P} {Γ : Type u}
    (f : Γ → X.carrier × Y.carrier → P.genericCarrier) (θ : P.fiber Γ) :
    θ ≤ P.subst f (expSingleValuedPred X Y) ↔
      P.subst _root_.Prod.fst θ ⊓
        (appGen P X Y (fun p : Γ × X.carrier × Y.carrier × Y.carrier ↦ f p.1)
            (fun p ↦ p.2.1) (fun p ↦ p.2.2.1) ⊓
          appGen P X Y (fun p ↦ f p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.2)) ≤
      P.subst (fun p : Γ × X.carrier × Y.carrier × Y.carrier ↦ (p.2.2.1, p.2.2.2)) Y.rel := by
  dsimp only [expSingleValuedPred, appGen]
  rw [P.le_subst_fa_himp_iff]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, _root_.Prod.map]

private lemma le_subst_expTotalPred_iff {X Y : TriposSet P} {Γ : Type u}
    (f : Γ → X.carrier × Y.carrier → P.genericCarrier) (θ : P.fiber Γ) :
    θ ≤ P.subst f (expTotalPred X Y) ↔
      P.subst _root_.Prod.fst θ ⊓ P.subst (fun p : Γ × X.carrier ↦ p.2) X.eqDiag ≤
        P.ex (_root_.Prod.fst : (Γ × X.carrier) × Y.carrier → Γ × X.carrier)
          (appGen P X Y (fun t : (Γ × X.carrier) × Y.carrier ↦ f t.1.1)
            (fun t ↦ t.1.2) (fun t ↦ t.2)) := by
  dsimp only [expTotalPred, appGen]
  rw [P.le_subst_fa_himp_iff]
  simp only [← P.subst_comp, Function.comp_def, _root_.Prod.map]
  have hex : P.subst (fun x : Γ × X.carrier ↦ (f x.1, x.2))
      (P.ex (fun t : (X.carrier × Y.carrier → P.genericCarrier) × X.carrier × Y.carrier ↦
        (t.1, t.2.1)) (P.subst (fun t ↦ t.1 (t.2.1, t.2.2)) P.genericPred)) =
      P.ex (_root_.Prod.fst : (Γ × X.carrier) × Y.carrier → Γ × X.carrier)
        (P.subst (fun t : (Γ × X.carrier) × Y.carrier ↦ f t.1.1 (t.1.2, t.2)) P.genericPred) := by
    rw [P.subst_ex_of_types (fun t : (Γ × X.carrier) × Y.carrier ↦ (f t.1.1, t.1.2, t.2))
      _root_.Prod.fst
      (fun t : (X.carrier × Y.carrier → P.genericCarrier) × X.carrier × Y.carrier ↦ (t.1, t.2.1))
      (fun x : Γ × X.carrier ↦ (f x.1, x.2)) (fun _ ↦ rfl)
      (fun h1 h2 ↦ Prod.ext h2 (Prod.ext_iff.mp (Prod.ext_iff.mp h1).2).2)
      (fun ⟨_, _, y⟩ ⟨γ, x'⟩ heq ↦ ⟨((γ, x'), y), Prod.ext (Prod.ext_iff.mp heq).1.symm
        (Prod.ext (Prod.ext_iff.mp heq).2.symm rfl), rfl⟩), ← P.subst_comp]
  rw [hex]

private lemma le_subst_extEqPred_iff {X Y : TriposSet P} {Γ : Type u}
    (f g : Γ → X.carrier × Y.carrier → P.genericCarrier) (θ : P.fiber Γ) :
    θ ≤ P.subst (fun γ ↦ (f γ, g γ)) (extEqPred X Y) ↔
      (P.subst _root_.Prod.fst θ ⊓
        appGen P X Y (fun p : Γ × X.carrier × Y.carrier ↦ f p.1)
          (fun p ↦ p.2.1) (fun p ↦ p.2.2) ≤
        appGen P X Y (fun p ↦ g p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2)) ∧
      (P.subst _root_.Prod.fst θ ⊓
        appGen P X Y (fun p : Γ × X.carrier × Y.carrier ↦ g p.1)
          (fun p ↦ p.2.1) (fun p ↦ p.2.2) ≤
        appGen P X Y (fun p ↦ f p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2)) := by
  dsimp only [extEqPred, appGen]
  rw [P.subst_fa_of_types (_root_.Prod.map (fun γ ↦ (f γ, g γ)) id) _root_.Prod.fst
    _root_.Prod.fst (fun γ ↦ (f γ, g γ))
    (fun _ ↦ rfl)
    (fun h1 h2 ↦ Prod.ext h2 (Prod.ext_iff.mp h1).2)
    (fun ⟨⟨_, _⟩, d⟩ γ hbg ↦ ⟨(γ, d), Prod.ext hbg.symm rfl, rfl⟩),
    P.le_fa_iff, P.subst_inf, le_inf_iff, P.subst_himp, P.subst_himp, le_himp_iff, le_himp_iff]
  simp only [← P.subst_comp, Function.comp_def, _root_.Prod.map]

private lemma extEqPred_proj_bounds {X Y : TriposSet P} :
    let F := X.carrier × Y.carrier → P.genericCarrier
    (P.subst _root_.Prod.fst (extEqPred X Y) ⊓
      appGen P X Y (fun p : (F × F) × X.carrier × Y.carrier ↦ p.1.1)
        (fun p ↦ p.2.1) (fun p ↦ p.2.2) ≤
      appGen P X Y (fun p ↦ p.1.2) (fun p ↦ p.2.1) (fun p ↦ p.2.2)) ∧
    (P.subst _root_.Prod.fst (extEqPred X Y) ⊓
      appGen P X Y (fun p : (F × F) × X.carrier × Y.carrier ↦ p.1.2)
        (fun p ↦ p.2.1) (fun p ↦ p.2.2) ≤
      appGen P X Y (fun p ↦ p.1.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2)) :=
  (le_subst_extEqPred_iff _root_.Prod.fst _root_.Prod.snd (extEqPred X Y)).mp
    (by
      have h : (fun γ : (X.carrier × Y.carrier → P.genericCarrier) ×
          (X.carrier × Y.carrier → P.genericCarrier) ↦ (γ.1, γ.2)) = _root_.id :=
        funext fun _ ↦ rfl
      rw [h, P.subst_id])

private lemma isFuncRelPred_of_extEq {X Y : TriposSet P} {Γ : Type u}
    (f g : Γ → X.carrier × Y.carrier → P.genericCarrier) (θ : P.fiber Γ)
    (hf : θ ≤ P.subst f (isFuncRelPred X Y))
    (heq : θ ≤ P.subst (fun γ ↦ (f γ, g γ)) (extEqPred X Y)) :
    θ ≤ P.subst g (isFuncRelPred X Y) := by
  dsimp only [isFuncRelPred] at hf ⊢
  simp only [P.subst_inf] at hf ⊢
  obtain ⟨hfg, hgf⟩ := (le_subst_extEqPred_iff f g θ).mp heq
  refine le_inf (le_inf (le_inf ?_ ?_) ?_) ?_
  · rw [le_subst_expStrictPred_iff]
    have h1 := (le_subst_expStrictPred_iff f θ).mp
      (hf.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
    exact (le_inf inf_le_left hgf).trans h1
  · rw [le_subst_expRelExtPred_iff]
    have h1 := (le_subst_expRelExtPred_iff f θ).mp
      (hf.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    let Δ := X.carrier × X.carrier × Y.carrier × Y.carrier
    let k₁ : Γ × Δ → Γ × X.carrier × Y.carrier := fun p ↦ (p.1, p.2.2.1, p.2.2.2.1)
    let k₂ : Γ × Δ → Γ × X.carrier × Y.carrier := fun p ↦ (p.1, p.2.1, p.2.2.2.2)
    have hgf₁ : P.subst _root_.Prod.fst θ ⊓
        appGen P X Y (fun p : Γ × Δ ↦ g p.1) (fun p ↦ p.2.2.1) (fun p ↦ p.2.2.2.1) ≤
        appGen P X Y (fun p : Γ × Δ ↦ f p.1) (fun p ↦ p.2.2.1) (fun p ↦ p.2.2.2.1) := by
      simpa only [appGen, P.subst_inf, ← P.subst_comp, Function.comp_def, k₁] using
        (P.subst k₁).monotone hgf
    have hfg₂ : P.subst _root_.Prod.fst θ ⊓
        appGen P X Y (fun p : Γ × Δ ↦ f p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.2.2) ≤
        appGen P X Y (fun p : Γ × Δ ↦ g p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.2.2) := by
      simpa only [appGen, P.subst_inf, ← P.subst_comp, Function.comp_def, k₂] using
        (P.subst k₂).monotone hfg
    have hmid : P.subst _root_.Prod.fst θ ⊓
        (P.subst (fun p : Γ × Δ ↦ (p.2.1, p.2.2.1)) X.rel ⊓
          appGen P X Y (fun p ↦ g p.1) (fun p ↦ p.2.2.1) (fun p ↦ p.2.2.2.1) ⊓
          P.subst (fun p : Γ × Δ ↦ (p.2.2.2.1, p.2.2.2.2)) Y.rel) ≤
        appGen P X Y (fun p : Γ × Δ ↦ f p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.2.2) :=
      (le_inf inf_le_left
        (le_inf
          (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
            ((le_inf inf_le_left
              (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans hgf₁))
          (inf_le_right.trans inf_le_right))).trans h1
    exact (le_inf inf_le_left hmid).trans hfg₂
  · rw [le_subst_expSingleValuedPred_iff]
    have h1 := (le_subst_expSingleValuedPred_iff f θ).mp
      (hf.trans (inf_le_left.trans inf_le_right))
    let Δ := X.carrier × Y.carrier × Y.carrier
    let k₁ : Γ × Δ → Γ × X.carrier × Y.carrier := fun p ↦ (p.1, p.2.1, p.2.2.1)
    let k₂ : Γ × Δ → Γ × X.carrier × Y.carrier := fun p ↦ (p.1, p.2.1, p.2.2.2)
    have hgf₁ : P.subst _root_.Prod.fst θ ⊓
        appGen P X Y (fun p : Γ × Δ ↦ g p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.1) ≤
        appGen P X Y (fun p : Γ × Δ ↦ f p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.1) := by
      simpa only [appGen, P.subst_inf, ← P.subst_comp, Function.comp_def, k₁] using
        (P.subst k₁).monotone hgf
    have hgf₂ : P.subst _root_.Prod.fst θ ⊓
        appGen P X Y (fun p : Γ × Δ ↦ g p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.2) ≤
        appGen P X Y (fun p : Γ × Δ ↦ f p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2.2) := by
      simpa only [appGen, P.subst_inf, ← P.subst_comp, Function.comp_def, k₂] using
        (P.subst k₂).monotone hgf
    exact (le_inf inf_le_left
      (le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans hgf₁)
        ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans hgf₂))).trans h1
  · rw [le_subst_expTotalPred_iff]
    have h1 := (le_subst_expTotalPred_iff f θ).mp (hf.trans inf_le_right)
    refine (le_inf inf_le_left ((le_inf inf_le_left inf_le_right).trans h1)).trans ?_
    rw [inf_comm, ← P.subst_id (P.ex _root_.Prod.fst _)]
    refine P.subst_ex_inf_le _root_.id _root_.Prod.fst _ _ _ ?_
    let Q := {q : (Γ × X.carrier) × ((Γ × X.carrier) × Y.carrier) // q.1 = q.2.1}
    refine P.le_subst_ex_of_witness (fun q : Q ↦ q.val.1) _root_.Prod.fst
      (fun q : Q ↦ (q.val.1, q.val.2.2)) rfl ?_
    dsimp only [appGen] at hfg ⊢
    simp only [← P.subst_comp, Function.comp_def] at hfg ⊢
    let k : Q → Γ × X.carrier × Y.carrier := fun q ↦ (q.val.1.1, q.val.1.2, q.val.2.2)
    have hfg_k := (P.subst k).monotone hfg
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, k] at hfg_k
    have hf_eq : P.subst (fun q : Q ↦ f q.val.2.1.1 (q.val.2.1.2, q.val.2.2)) P.genericPred =
        P.subst (fun q : Q ↦ f q.val.1.1 (q.val.1.2, q.val.2.2)) P.genericPred := by
      congr 2; funext q
      rw [(Prod.ext_iff.mp q.property.symm).1, (Prod.ext_iff.mp q.property.symm).2]
    rw [hf_eq, inf_comm]
    exact hfg_k

/-- The exponential object `Y ^ X` in `TriposSet P`, with carrier
`X.carrier × Y.carrier → P.genericCarrier` and relation `expRel X Y`. -/
@[expose, reducible]
def expObj (X Y : TriposSet P) : TriposSet P where
  carrier := X.carrier × Y.carrier → P.genericCarrier
  rel := expRel X Y
  symm := by
    dsimp only [expRel]
    rw [P.subst_inf, ← P.subst_comp]
    let F := X.carrier × Y.carrier → P.genericCarrier
    have hswap : P.subst (_root_.Prod.swap : F × F → F × F) (extEqPred X Y) ≤ extEqPred X Y := by
      have hid := extEqPred_proj_bounds (X := X) (Y := Y)
      have h1' : (fun p : F × F ↦ (p.1, p.2)) = _root_.id := funext fun _ ↦ rfl
      rw [← P.subst_id (extEqPred X Y), ← h1', le_subst_extEqPred_iff]
      let sw : (F × F) × X.carrier × Y.carrier → (F × F) × X.carrier × Y.carrier :=
        fun p ↦ ((p.1.2, p.1.1), p.2)
      have h1 := (P.subst sw).monotone hid.2
      have h2 := (P.subst sw).monotone hid.1
      dsimp only [appGen] at h1 h2 ⊢
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, _root_.Prod.swap, sw] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    refine le_inf (isFuncRelPred_of_extEq (_root_.Prod.fst ∘ _root_.Prod.swap)
      (_root_.Prod.fst : F × F → F) _ inf_le_left inf_le_right)
      (inf_le_right.trans hswap)
  trans := by
    dsimp only [expRel]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    refine le_inf (inf_le_left.trans inf_le_left) ?_
    rw [le_subst_extEqPred_iff]
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    let T := (X.carrier × Y.carrier → P.genericCarrier) ×
      (X.carrier × Y.carrier → P.genericCarrier) ×
      (X.carrier × Y.carrier → P.genericCarrier)
    let k₁₂ : T × X.carrier × Y.carrier →
        ((X.carrier × Y.carrier → P.genericCarrier) ×
          (X.carrier × Y.carrier → P.genericCarrier)) × X.carrier × Y.carrier :=
      fun p ↦ ((p.1.1, p.1.2.1), p.2)
    let k₂₃ : T × X.carrier × Y.carrier →
        ((X.carrier × Y.carrier → P.genericCarrier) ×
          (X.carrier × Y.carrier → P.genericCarrier)) × X.carrier × Y.carrier :=
      fun p ↦ ((p.1.2.1, p.1.2.2), p.2)
    have h12 := extEqPred_proj_bounds (X := X) (Y := Y)
    have h12_f := (P.subst k₁₂).monotone h12.1
    have h12_b := (P.subst k₁₂).monotone h12.2
    have h23_f := (P.subst k₂₃).monotone h12.1
    have h23_b := (P.subst k₂₃).monotone h12.2
    simp only [appGen, P.subst_inf, ← P.subst_comp,
      Function.comp_def, k₁₂, k₂₃] at h12_f h12_b h23_f h23_b
    refine ⟨?_, ?_⟩
    · exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
        ((le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
          inf_le_right).trans h12_f)).trans h23_f
    · exact (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
        ((le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
          inf_le_right).trans h23_b)).trans h12_b

lemma expObj_carrier (X Y : TriposSet P) :
    (expObj X Y).carrier = (X.carrier × Y.carrier → P.genericCarrier) := rfl

lemma expObj_rel (X Y : TriposSet P) :
    (expObj X Y).rel = expRel X Y := rfl

/-- Exponential transpose `expCurryRel H : Z ⟶ expObj X Y` of `H : prodObj Z X ⟶ Y`. -/
noncomputable def expCurryRel {Z X Y : TriposSet P} (H : FunctionalRel (prodObj Z X) Y) :
    FunctionalRel Z (expObj X Y) :=
  let φ : P.fiber (Z.carrier × X.carrier × Y.carrier) :=
    P.subst (fun t : Z.carrier × X.carrier × Y.carrier ↦ ((t.1, t.2.1), t.2.2)) H.rel
  let χ_H := (P.classifies φ).choose
  let curryFn : Z.carrier → X.carrier × Y.carrier → P.genericCarrier := fun z p ↦ χ_H (z, p.1, p.2)
  have hχ : ∀ {Γ : Type u} (z : Γ → Z.carrier) (x : Γ → X.carrier) (y : Γ → Y.carrier),
      appGen P X Y (fun γ ↦ curryFn (z γ)) x y =
        P.subst (fun γ ↦ ((z γ, x γ), y γ)) H.rel := fun {Γ} z x y ↦ by
    dsimp only [appGen, curryFn]
    have h0 := congrArg (P.subst (fun γ ↦ (z γ, x γ, y γ))) (P.classifies φ).choose_spec
    dsimp only [φ] at h0
    simpa only [← P.subst_comp, Function.comp_def] using h0
  have hcurry_func : Z.eqDiag ≤ P.subst curryFn (isFuncRelPred X Y) := by
    dsimp only [isFuncRelPred]; simp only [P.subst_inf]
    refine le_inf (le_inf (le_inf ?_ ?_) ?_) ?_
    · rw [le_subst_expStrictPred_iff, hχ]
      have hst := (P.subst (fun p : Z.carrier × X.carrier × Y.carrier ↦
        ((p.1, p.2.1), p.2.2))).monotone H.strict
      rw [prodObj_eqDiag] at hst
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def] at hst ⊢
      exact inf_le_right.trans
        (le_inf ((hst.trans inf_le_left).trans inf_le_right) (hst.trans inf_le_right))
    · rw [le_subst_expRelExtPred_iff, hχ, hχ]
      let Δ := X.carrier × X.carrier × Y.carrier × Y.carrier
      refine le_trans ?_ (H.subst_relExt (fun p : Z.carrier × Δ ↦ (p.1, p.2.1))
        (fun p ↦ (p.1, p.2.2.1)) (fun p ↦ p.2.2.2.1) (fun p ↦ p.2.2.2.2))
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      have hz : P.subst _root_.Prod.fst Z.eqDiag ≤
          P.subst (fun p : Z.carrier × Δ ↦ (p.1, p.1)) Z.rel := by rw [eqDiag_def, ← P.subst_comp]
      exact le_inf (le_inf
        (le_inf (inf_le_left.trans hz) (inf_le_right.trans (inf_le_left.trans inf_le_left)))
        (inf_le_right.trans (inf_le_left.trans inf_le_right))) (inf_le_right.trans inf_le_right)
    · rw [le_subst_expSingleValuedPred_iff, hχ, hχ]
      let Δ := X.carrier × Y.carrier × Y.carrier
      exact inf_le_right.trans (H.subst_singleValued (fun p : Z.carrier × Δ ↦ (p.1, p.2.1))
        (fun p ↦ p.2.2.1) (fun p ↦ p.2.2.2))
    · rw [le_subst_expTotalPred_iff, hχ]
      have htot := (P.subst (fun p : Z.carrier × X.carrier ↦ (p.1, p.2))).monotone H.total
      rw [prodObj_eqDiag] at htot
      simp only [eqDiag_def, P.subst_inf, ← P.subst_comp, Function.comp_def] at htot ⊢
      refine htot.trans ?_
      rw [← inf_top_eq (P.subst (fun p : Z.carrier × X.carrier ↦ (p.1, p.2))
        (P.ex _root_.Prod.fst H.rel))]
      refine P.subst_ex_inf_le (fun p : Z.carrier × X.carrier ↦ (p.1, p.2))
        _root_.Prod.fst H.rel ⊤ _ ?_
      rw [P.subst_top, inf_top_eq]
      let Q := {q : (Z.carrier × X.carrier) × ((Z.carrier × X.carrier) × Y.carrier) // q.1 = q.2.1}
      refine P.le_subst_ex_of_witness (fun q : Q ↦ q.val.1) _root_.Prod.fst
        (fun q : Q ↦ (q.val.1, q.val.2.2)) rfl ?_
      rw [← P.subst_comp]; dsimp only [Function.comp_def]
      have heq : P.subst (fun q : Q ↦ ((q.val.1.1, q.val.1.2), q.val.2.2)) H.rel =
          P.subst (fun q : Q ↦ q.val.2) H.rel := by congr 2; funext q; exact Prod.ext q.property rfl
      rw [heq]
  { rel := P.subst _root_.Prod.fst Z.eqDiag ⊓
      P.subst (fun p : Z.carrier × (X.carrier × Y.carrier → P.genericCarrier) ↦
        (curryFn p.1, p.2)) (expObj X Y).rel
    strict := le_inf inf_le_left (inf_le_right.trans
      ((expObj X Y).subst_rel_le_eqDiag_right (fun p ↦ curryFn p.1) _root_.Prod.snd))
    relExt := by
      let T := Z.carrier × Z.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier) × (X.carrier × Y.carrier → P.genericCarrier)
      have hcurry_rel : P.subst (fun t : T ↦ (t.1, t.2.1)) Z.rel ≤
          P.subst (fun t : T ↦ (curryFn t.1, curryFn t.2.1)) (expObj X Y).rel := by
        dsimp only [expObj, expRel]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        refine le_inf ((Z.subst_rel_le_eqDiag_left (fun t : T ↦ t.1) (fun t ↦ t.2.1)).trans
          (by simpa only [← P.subst_comp, Function.comp_def] using
            (P.subst (fun t : T ↦ t.1)).monotone hcurry_func)) ?_
        rw [le_subst_extEqPred_iff, hχ, hχ]
        refine ⟨?_, ?_⟩
        · refine le_trans ?_ (H.subst_relExt (fun p : T × X.carrier × Y.carrier ↦ (p.1.2.1, p.2.1))
            (fun p ↦ (p.1.1, p.2.1)) (fun p ↦ p.2.2) (fun p ↦ p.2.2))
          simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
          exact le_inf (le_inf
            (le_inf (inf_le_left.trans (Z.subst_swap_rel _ _))
              ((inf_le_right.trans (H.subst_strict_rel_left _ _)).trans (by
                simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]; exact inf_le_right)))
            inf_le_right) (inf_le_right.trans (H.subst_strict_rel_right _ _))
        · refine le_trans ?_ (H.subst_relExt (fun p : T × X.carrier × Y.carrier ↦ (p.1.1, p.2.1))
            (fun p ↦ (p.1.2.1, p.2.1)) (fun p ↦ p.2.2) (fun p ↦ p.2.2))
          simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
          exact le_inf (le_inf
            (le_inf inf_le_left ((inf_le_right.trans (H.subst_strict_rel_left _ _)).trans (by
              simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]; exact inf_le_right)))
            inf_le_right) (inf_le_right.trans (H.subst_strict_rel_right _ _))
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      refine le_inf ((inf_le_left.trans inf_le_left).trans (Z.subst_rel_le_eqDiag_left _ _)) ?_
      have ht1 := (expObj X Y).subst_trans_rel (fun t : T ↦ curryFn t.1)
        (fun t ↦ curryFn t.2.1) (fun t ↦ t.2.2.1)
      have ht2 := (expObj X Y).subst_trans_rel (fun t : T ↦ curryFn t.1)
        (fun t ↦ t.2.2.1) (fun t ↦ t.2.2.2)
      exact (le_inf ((le_inf ((inf_le_left.trans inf_le_left).trans hcurry_rel)
        (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans ht1) inf_le_right).trans ht2
    singleValued := by
      let T := Z.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier) × (X.carrier × Y.carrier → P.genericCarrier)
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      have ht := (expObj X Y).subst_trans_rel (fun t : T ↦ t.2.1)
        (fun t ↦ curryFn t.1) (fun t ↦ t.2.2)
      exact (le_inf ((inf_le_left.trans inf_le_right).trans ((expObj X Y).subst_swap_rel _ _))
        (inf_le_right.trans inf_le_right)).trans ht
    total := by
      calc Z.eqDiag = P.subst _root_.id Z.eqDiag := (P.subst_id Z.eqDiag).symm
        _ ≤ P.subst _root_.id (P.ex _root_.Prod.fst _) :=
          P.le_subst_ex_of_witness _root_.id _root_.Prod.fst
            (fun z : Z.carrier ↦ (z, curryFn z)) rfl ?_
        _ = P.ex _root_.Prod.fst _ := P.subst_id _
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, P.subst_id]
      refine le_inf le_rfl (hcurry_func.trans ?_)
      dsimp only [expObj, expRel]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      exact le_inf le_rfl ((le_subst_extEqPred_iff _ _ _).mpr ⟨inf_le_right, inf_le_right⟩) }

/-- Uncurrying `expUncurryRel G : prodObj Z X ⟶ Y` of `G : Z ⟶ expObj X Y`. -/
def expUncurryRel {Z X Y : TriposSet P} (G : FunctionalRel Z (expObj X Y)) :
    FunctionalRel (prodObj Z X) Y where
  rel := P.ex (fun t : (Z.carrier × X.carrier) × Y.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier) ↦ (t.1, t.2.1))
      (P.subst (fun t : (Z.carrier × X.carrier) × Y.carrier ×
          (X.carrier × Y.carrier → P.genericCarrier) ↦ (t.1.1, t.2.2)) G.rel ⊓
        appGen P X Y (fun t ↦ t.2.2) (fun t ↦ t.1.2) (fun t ↦ t.2.1))
  strict := by
    rw [P.ex_le_iff]
    let T := (Z.carrier × X.carrier) × Y.carrier × (X.carrier × Y.carrier → P.genericCarrier)
    have hstr := (le_subst_expStrictPred_iff (fun t : T ↦ t.2.2)
      (P.subst (fun t : T ↦ (t.1.1, t.2.2)) G.rel)).mp
      ((G.subst_strict_rel_right (fun t : T ↦ t.1.1) (fun t ↦ t.2.2)).trans (by
        dsimp only [expObj, expRel, isFuncRelPred]
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))))
    let k : T → T × X.carrier × Y.carrier := fun t ↦ (t, t.1.2, t.2.1)
    have hsub := (P.subst k).monotone hstr
    rw [prodObj_eqDiag]; dsimp only [appGen] at hsub ⊢
    simp only [eqDiag_def, P.subst_inf, ← P.subst_comp, Function.comp_def, k] at hsub ⊢
    exact le_inf (le_inf (inf_le_left.trans (G.subst_strict_rel_left _ _)) (hsub.trans inf_le_left))
      (hsub.trans inf_le_right)
  relExt := by
    let Δ := (Z.carrier × X.carrier) × (Z.carrier × X.carrier) × Y.carrier × Y.carrier
    rw [inf_right_comm, inf_comm]
    refine P.subst_ex_inf_le (fun d : Δ ↦ (d.2.1, d.2.2.1))
      (fun t : (Z.carrier × X.carrier) × Y.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier) ↦ (t.1, t.2.1)) _ _ _ ?_
    rw [← P.subst_comp]
    let Q := {q : Δ × ((Z.carrier × X.carrier) × Y.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier)) // (q.1.2.1, q.1.2.2.1) = (q.2.1, q.2.2.1)}
    refine P.le_subst_ex_of_witness (fun q : Q ↦ (q.val.1.1, q.val.1.2.2.2))
      (fun t : (Z.carrier × X.carrier) × Y.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier) ↦ (t.1, t.2.1))
      (fun q : Q ↦ (q.val.1.1, q.val.1.2.2.2, q.val.2.2.2)) rfl ?_
    dsimp only [appGen]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    have hq_z : ∀ q : Q, q.val.1.2.1.1 = q.val.2.1.1 := fun q ↦
      (Prod.ext_iff.mp (Prod.ext_iff.mp q.property).1).1
    have hq_x : ∀ q : Q, q.val.1.2.1.2 = q.val.2.1.2 := fun q ↦
      (Prod.ext_iff.mp (Prod.ext_iff.mp q.property).1).2
    have hq_y : ∀ q : Q, q.val.1.2.2.1 = q.val.2.2.1 := fun q ↦ (Prod.ext_iff.mp q.property).2
    have hre := (le_subst_expRelExtPred_iff (fun q : Q ↦ q.val.2.2.2)
      (P.subst (fun q : Q ↦ (q.val.2.1.1, q.val.2.2.2)) G.rel)).mp
      ((G.subst_strict_rel_right (fun q : Q ↦ q.val.2.1.1) (fun q ↦ q.val.2.2.2)).trans (by
        dsimp only [expObj, expRel, isFuncRelPred]
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
    let k : Q → Q × X.carrier × X.carrier × Y.carrier × Y.carrier :=
      fun q ↦ (q, q.val.1.1.2, q.val.2.1.2, q.val.2.2.1, q.val.1.2.2.2)
    have hsub := (P.subst k).monotone hre
    dsimp only [appGen] at hsub
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, k] at hsub
    have hx_eq : P.subst (fun q : Q ↦ (q.val.1.1.2, q.val.2.1.2)) X.rel =
        P.subst (fun q : Q ↦ (q.val.1.1.2, q.val.1.2.1.2)) X.rel := by
      congr 2; funext q; exact Prod.ext rfl (hq_x q).symm
    have hy_eq : P.subst (fun q : Q ↦ (q.val.2.2.1, q.val.1.2.2.2)) Y.rel =
        P.subst (fun q : Q ↦ (q.val.1.2.2.1, q.val.1.2.2.2)) Y.rel := by
      congr 2; funext q; exact Prod.ext (hq_y q).symm rfl
    rw [hx_eq, hy_eq] at hsub
    have hG_lhs : P.subst (fun q : Q ↦ (q.val.2.1.1, q.val.2.2.2)) G.rel ⊓
        P.subst (fun q : Q ↦ (q.val.1.2.1.1, q.val.1.1.1)) Z.rel ≤
        P.subst (fun q : Q ↦ (q.val.1.1.1, q.val.2.2.2)) G.rel := by
      have heq : P.subst (fun q : Q ↦ (q.val.2.1.1, q.val.2.2.2)) G.rel =
          P.subst (fun q : Q ↦ (q.val.1.2.1.1, q.val.2.2.2)) G.rel := by
        congr 2; funext q; exact Prod.ext (hq_z q).symm rfl
      rw [heq]
      refine le_trans ?_ (G.subst_relExt (fun q : Q ↦ q.val.1.1.1) (fun q ↦ q.val.1.2.1.1)
        (fun q ↦ q.val.2.2.2) (fun q ↦ q.val.2.2.2))
      exact le_inf (le_inf (inf_le_right.trans (Z.subst_swap_rel _ _)) inf_le_left)
        (inf_le_left.trans (G.subst_strict_rel_right _ _))
    refine le_inf ((le_inf (inf_le_left.trans inf_le_left)
      ((inf_le_right.trans (inf_le_left.trans inf_le_left)).trans (Z.subst_swap_rel _ _))).trans
      hG_lhs) ?_
    exact (le_inf (inf_le_left.trans inf_le_left) (le_inf
      (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
        (inf_le_left.trans inf_le_right)) (inf_le_right.trans inf_le_right))).trans hsub
  singleValued := by
    let T := (Z.carrier × X.carrier) × Y.carrier × Y.carrier
    let body := P.subst (fun t : (Z.carrier × X.carrier) × Y.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier) ↦ (t.1.1, t.2.2)) G.rel ⊓
      appGen P X Y (fun t ↦ t.2.2) (fun t ↦ t.1.2) (fun t ↦ t.2.1)
    let π : (Z.carrier × X.carrier) × Y.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier) → (Z.carrier × X.carrier) × Y.carrier :=
      fun t ↦ (t.1, t.2.1)
    refine P.subst_ex_inf_le (fun t : T ↦ (t.1, t.2.1)) π body _ _ ?_
    rw [inf_comm, ← P.subst_comp]
    refine P.subst_ex_inf_le _ π body _ _ ?_
    simp only [body, appGen, P.subst_inf, ← P.subst_comp, Function.comp_def]
    let Q₁ := {q : T × ((Z.carrier × X.carrier) × Y.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier)) // (q.1.1, q.1.2.1) = (q.2.1, q.2.2.1)}
    let Q := {r : Q₁ × ((Z.carrier × X.carrier) × Y.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier)) //
      (r.1.val.1.1, r.1.val.1.2.2) = (r.2.1, r.2.2.1)}
    have hf_eq : P.subst (fun r : Q ↦ (r.val.1.val.2.2.2, r.val.2.2.2)) (expObj X Y).rel ≤
        P.subst (fun r : Q ↦ (r.val.1.val.2.2.2, r.val.2.2.2)) (extEqPred X Y) := by
      dsimp only [expObj, expRel]; simp only [P.subst_inf]; exact inf_le_right
    have hG_rel : P.subst (fun r : Q ↦ (r.val.2.1.1, r.val.2.2.2)) G.rel ⊓
        P.subst (fun r : Q ↦ (r.val.1.val.2.1.1, r.val.1.val.2.2.2)) G.rel ≤
        P.subst (fun r : Q ↦ (r.val.1.val.2.2.2, r.val.2.2.2)) (expObj X Y).rel := by
      have heq : P.subst (fun r : Q ↦ (r.val.1.val.2.1.1, r.val.1.val.2.2.2)) G.rel =
          P.subst (fun r : Q ↦ (r.val.2.1.1, r.val.1.val.2.2.2)) G.rel := by
        congr 2; funext r
        exact Prod.ext ((Prod.ext_iff.mp (Prod.ext_iff.mp r.val.1.property).1).1.symm.trans
          (Prod.ext_iff.mp (Prod.ext_iff.mp r.property).1).1) rfl
      rw [heq]
      exact (le_inf inf_le_right inf_le_left).trans (G.subst_singleValued (fun r : Q ↦ r.val.2.1.1)
        (fun r ↦ r.val.1.val.2.2.2) (fun r ↦ r.val.2.2.2))
    have h2_to_1 : P.subst (fun r : Q ↦ (r.val.1.val.2.2.2, r.val.2.2.2)) (extEqPred X Y) ⊓
        P.subst (fun r : Q ↦ r.val.2.2.2 (r.val.2.1.2, r.val.2.2.1)) P.genericPred ≤
        P.subst (fun r : Q ↦ r.val.1.val.2.2.2 (r.val.2.1.2, r.val.2.2.1)) P.genericPred := by
      have hb := (extEqPred_proj_bounds (X := X) (Y := Y)).2
      let k : Q → ((X.carrier × Y.carrier → P.genericCarrier) ×
          (X.carrier × Y.carrier → P.genericCarrier)) × X.carrier × Y.carrier :=
        fun r ↦ ((r.val.1.val.2.2.2, r.val.2.2.2), r.val.2.1.2, r.val.2.2.1)
      have hsub := (P.subst k).monotone hb
      dsimp only [appGen] at hsub
      simpa only [P.subst_inf, ← P.subst_comp, Function.comp_def, k] using hsub
    have hsv := (le_subst_expSingleValuedPred_iff (fun r : Q ↦ r.val.1.val.2.2.2)
      (P.subst (fun r : Q ↦ (r.val.1.val.2.1.1, r.val.1.val.2.2.2)) G.rel)).mp
      ((G.subst_strict_rel_right (fun r : Q ↦ r.val.1.val.2.1.1)
          (fun r ↦ r.val.1.val.2.2.2)).trans (by
        dsimp only [expObj, expRel, isFuncRelPred]
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        exact inf_le_left.trans (inf_le_left.trans inf_le_right)))
    let k : Q → Q × X.carrier × Y.carrier × Y.carrier :=
      fun r ↦ (r, r.val.2.1.2, r.val.2.2.1, r.val.1.val.2.2.1)
    have hsub := (P.subst k).monotone hsv
    dsimp only [appGen] at hsub
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, k] at hsub
    have hy1 : P.subst (fun r : Q ↦ (r.val.2.2.1, r.val.1.val.2.2.1)) Y.rel =
        P.subst (fun r : Q ↦ (r.val.1.val.1.2.2, r.val.1.val.1.2.1)) Y.rel := by
      congr 2; funext r
      exact Prod.ext (Prod.ext_iff.mp r.property).2.symm (Prod.ext_iff.mp r.val.1.property).2.symm
    have harg2 : P.subst (fun r : Q ↦ r.val.1.val.2.2.2
        (r.val.2.1.2, r.val.1.val.2.2.1)) P.genericPred =
        P.subst (fun r : Q ↦ r.val.1.val.2.2.2
            (r.val.1.val.2.1.2, r.val.1.val.2.2.1)) P.genericPred := by
      congr 2; funext r
      rw [← (Prod.ext_iff.mp (Prod.ext_iff.mp r.property).1).2,
        (Prod.ext_iff.mp (Prod.ext_iff.mp r.val.1.property).1).2]
    rw [hy1, harg2] at hsub
    refine le_trans ?_ (hsub.trans (Y.subst_swap_rel _ _))
    refine le_inf (inf_le_right.trans inf_le_left) (le_inf ?_ (inf_le_right.trans inf_le_right))
    exact (le_inf ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)).trans
      (hG_rel.trans hf_eq)) (inf_le_left.trans inf_le_right)).trans h2_to_1
  total := by
    rw [prodObj_eqDiag]
    simp only [eqDiag_def, ← P.subst_comp, Function.comp_def]
    have hGtot := (P.subst (fun p : Z.carrier × X.carrier ↦ p.1)).monotone G.total
    rw [eqDiag_def, ← P.subst_comp] at hGtot
    refine (inf_le_inf hGtot le_rfl).trans ?_
    refine P.subst_ex_inf_le (fun p : Z.carrier × X.carrier ↦ p.1) _root_.Prod.fst G.rel _ _ ?_
    let Q := {q : (Z.carrier × X.carrier) ×
      (Z.carrier × (X.carrier × Y.carrier → P.genericCarrier)) // q.1.1 = q.2.1}
    have hftot := (le_subst_expTotalPred_iff (fun q : Q ↦ q.val.2.2)
      (P.subst (fun q : Q ↦ q.val.2) G.rel)).mp
      ((G.subst_strict_rel_right (fun q : Q ↦ q.val.2.1) (fun q ↦ q.val.2.2)).trans (by
        dsimp only [expObj, expRel, isFuncRelPred]
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        exact inf_le_left.trans inf_le_right))
    let k : Q → Q × X.carrier := fun q ↦ (q, q.val.1.2)
    have hsub := (P.subst k).monotone hftot
    simp only [eqDiag_def, P.subst_inf, ← P.subst_comp, Function.comp_def, k] at hsub
    have htot2 : P.subst (fun q : Q ↦ q.val.2) G.rel ⊓
        P.subst (fun q : Q ↦ (q.val.1.2, q.val.1.2)) X.rel ≤
        P.ex (_root_.Prod.fst : Q × Y.carrier → Q)
          (appGen P X Y (fun t : Q × Y.carrier ↦ t.1.val.2.2)
            (fun t ↦ t.1.val.1.2) (fun t ↦ t.2)) := by
      refine hsub.trans ?_
      rw [P.subst_ex_of_types (fun t : Q × Y.carrier ↦ ((t.1, t.1.val.1.2), t.2))
        _root_.Prod.fst _root_.Prod.fst k (fun _ ↦ rfl)
        (fun h1 _ ↦ Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h1).1).1 (Prod.ext_iff.mp h1).2)
        (fun ⟨⟨_, _⟩, y⟩ q hqk ↦ ⟨(q, y), Prod.ext hqk.symm rfl, rfl⟩)]
      dsimp only [appGen]; simp only [← P.subst_comp, Function.comp_def]; exact le_rfl
    rw [P.subst_ex_of_types (fun t : Q × Y.carrier ↦ (t.1.val.1, t.2))
      _root_.Prod.fst _root_.Prod.fst (fun q : Q ↦ q.val.1) (fun _ ↦ rfl)
      (fun h1 h2 ↦ Prod.ext h2 (Prod.ext_iff.mp h1).2)
      (fun ⟨_, y⟩ q hq ↦ ⟨(q, y), Prod.ext hq.symm rfl, rfl⟩)]
    simp only [← P.subst_comp, Function.comp_def]
    refine (le_inf inf_le_left htot2).trans ?_
    rw [inf_comm, ← P.ex_inf_subst, P.ex_le_iff]
    refine le_trans ?_ ((P.ex_le_iff _ _ _).mp le_rfl)
    refine P.le_subst_ex_of_witness (fun t : Q × Y.carrier ↦ (t.1.val.1, t.2))
      (fun s : (Z.carrier × X.carrier) × Y.carrier ×
        (X.carrier × Y.carrier → P.genericCarrier) ↦ (s.1, s.2.1))
      (fun t : Q × Y.carrier ↦ (t.1.val.1, t.2, t.1.val.2.2)) rfl ?_
    dsimp only [appGen]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    have hG_eq : P.subst (fun t : Q × Y.carrier ↦ (t.1.val.1.1, t.1.val.2.2)) G.rel =
        P.subst (fun t : Q × Y.carrier ↦ t.1.val.2) G.rel := by
      congr 2; funext t; exact Prod.ext t.1.property rfl
    rw [hG_eq]; exact le_inf inf_le_right inf_le_left

/-- Uncurrying the exponential transpose of `H : prodObj Z X ⟶ Y` recovers `H`. -/
theorem expUncurry_curry {Z X Y : TriposSet P} (H : FunctionalRel (prodObj Z X) Y) :
    expUncurryRel (expCurryRel H) = H := by
  refine FunctionalRel.eq_of_le ?_
  dsimp only [expUncurryRel, expCurryRel, appGen]
  rw [P.ex_le_iff]
  let T := (Z.carrier × X.carrier) × Y.carrier × (X.carrier × Y.carrier → P.genericCarrier)
  let φ : P.fiber (Z.carrier × X.carrier × Y.carrier) :=
    P.subst (fun t : Z.carrier × X.carrier × Y.carrier ↦ ((t.1, t.2.1), t.2.2)) H.rel
  let χ_H := (P.classifies φ).choose
  have hχ : P.subst (fun t : T ↦ χ_H (t.1.1, t.1.2, t.2.1)) P.genericPred =
      P.subst (fun t : T ↦ (t.1, t.2.1)) H.rel := by
    have h0 := congrArg (P.subst (fun t : T ↦ (t.1.1, t.1.2, t.2.1))) (P.classifies φ).choose_spec
    dsimp only [φ] at h0
    simpa only [← P.subst_comp, Function.comp_def] using h0
  dsimp only [expObj, expRel]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  have hb := (extEqPred_proj_bounds (X := X) (Y := Y)).2
  let k : T → ((X.carrier × Y.carrier → P.genericCarrier) ×
      (X.carrier × Y.carrier → P.genericCarrier)) × X.carrier × Y.carrier :=
    fun t ↦ (((fun p ↦ χ_H (t.1.1, p.1, p.2)), t.2.2), t.1.2, t.2.1)
  have hsub := (P.subst k).monotone hb
  dsimp only [appGen] at hsub
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, k] at hsub
  rw [hχ] at hsub
  exact (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right)) inf_le_right).trans hsub

/-- Currying the uncurried form of `G : Z ⟶ expObj X Y` recovers `G`. -/
theorem expCurry_uncurry {Z X Y : TriposSet P} (G : FunctionalRel Z (expObj X Y)) :
    expCurryRel (expUncurryRel G) = G := by
  refine FunctionalRel.eq_of_le ?_
  dsimp only [expCurryRel, expUncurryRel, expObj, expRel, appGen]
  simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
  let φ : P.fiber (Z.carrier × X.carrier × Y.carrier) :=
    P.subst (fun t : Z.carrier × X.carrier × Y.carrier ↦ ((t.1, t.2.1), t.2.2))
      (P.ex (fun t : (Z.carrier × X.carrier) × Y.carrier ×
          (X.carrier × Y.carrier → P.genericCarrier) ↦ (t.1, t.2.1))
        (P.subst (fun t ↦ (t.1.1, t.2.2)) G.rel ⊓
          P.subst (fun t ↦ t.2.2 (t.1.2, t.2.1)) P.genericPred))
  let χ_G := (P.classifies φ).choose
  let curryFn : Z.carrier → X.carrier × Y.carrier → P.genericCarrier := fun z p ↦ χ_G (z, p.1, p.2)
  have hχ : ∀ {Γ : Type u} (z : Γ → Z.carrier) (x : Γ → X.carrier) (y : Γ → Y.carrier),
      P.subst (fun γ ↦ curryFn (z γ) (x γ, y γ)) P.genericPred =
        P.subst (fun γ ↦ ((z γ, x γ), y γ))
          (P.ex (fun t : (Z.carrier × X.carrier) × Y.carrier ×
              (X.carrier × Y.carrier → P.genericCarrier) ↦ (t.1, t.2.1))
            (P.subst (fun t ↦ (t.1.1, t.2.2)) G.rel ⊓
              P.subst (fun t ↦ t.2.2 (t.1.2, t.2.1)) P.genericPred)) := fun {Γ} z x y ↦ by
    dsimp only [curryFn]
    have h0 := congrArg (P.subst (fun γ ↦ (z γ, x γ, y γ))) (P.classifies φ).choose_spec
    dsimp only [φ] at h0
    simpa only [← P.subst_comp, Function.comp_def] using h0
  have hG_ext : ∀ {Γ : Type u} (z : Γ → Z.carrier)
      (f g : Γ → X.carrier × Y.carrier → P.genericCarrier),
      P.subst (fun γ ↦ (z γ, f γ)) G.rel ⊓
        P.subst (fun γ ↦ (f γ, g γ)) (extEqPred X Y) ≤
      P.subst (fun γ ↦ (z γ, g γ)) G.rel := fun {Γ} z f g ↦ by
    refine le_trans ?_ (G.subst_relExt z z f g)
    refine le_inf (le_inf (inf_le_left.trans (G.subst_strict_rel_left _ _)) inf_le_left) ?_
    have hf_func : P.subst (fun γ ↦ (z γ, f γ)) G.rel ≤ P.subst f (isFuncRelPred X Y) := by
      have h0 := G.subst_strict_rel_right z f
      dsimp only [expObj, expRel] at h0
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def] at h0
      exact h0.trans inf_le_left
    dsimp only [expObj, expRel]; simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    exact le_inf (inf_le_left.trans hf_func) inf_le_right
  conv_rhs => rw [show G.rel = P.subst (fun p : Z.carrier ×
      (X.carrier × Y.carrier → P.genericCarrier) ↦ (p.1, p.2)) G.rel by
    rw [show (fun p : Z.carrier × (X.carrier × Y.carrier → P.genericCarrier) ↦ (p.1, p.2)) =
      _root_.id from rfl, P.subst_id]]
  refine le_trans ?_ (hG_ext
    (fun p : Z.carrier × (X.carrier × Y.carrier → P.genericCarrier) ↦ p.1)
    (fun p ↦ curryFn p.1) (fun p ↦ p.2))
  refine le_inf ?_ (inf_le_right.trans inf_le_right)
  have hG_curry : Z.eqDiag ≤ P.subst (fun z : Z.carrier ↦ (z, curryFn z)) G.rel := by
    refine G.total.trans ?_
    rw [P.ex_le_iff, ← P.subst_comp]; dsimp only [Function.comp_def]
    let Q := Z.carrier × (X.carrier × Y.carrier → P.genericCarrier)
    refine le_trans ?_ (hG_ext (fun q : Q ↦ q.1) (fun q ↦ q.2) (fun q ↦ curryFn q.1))
    refine le_inf
      (by rw [show (fun q : Q ↦ (q.1, q.2)) = _root_.id from rfl, P.subst_id]) ?_
    rw [le_subst_extEqPred_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [appGen]; rw [hχ]
      refine P.le_subst_ex_of_witness
        (fun p : Q × X.carrier × Y.carrier ↦ ((p.1.1, p.2.1), p.2.2))
        (fun t : (Z.carrier × X.carrier) × Y.carrier ×
          (X.carrier × Y.carrier → P.genericCarrier) ↦ (t.1, t.2.1))
        (fun p : Q × X.carrier × Y.carrier ↦ ((p.1.1, p.2.1), p.2.2, p.1.2)) rfl ?_
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]; exact le_rfl
    · dsimp only [appGen]; rw [hχ, inf_comm]
      refine P.subst_ex_inf_le
        (fun p : Q × X.carrier × Y.carrier ↦ ((p.1.1, p.2.1), p.2.2))
        (fun t : (Z.carrier × X.carrier) × Y.carrier ×
          (X.carrier × Y.carrier → P.genericCarrier) ↦ (t.1, t.2.1)) _ _ _ ?_
      rw [← P.subst_comp]
      let R := {r : (Q × X.carrier × Y.carrier) × ((Z.carrier × X.carrier) × Y.carrier ×
          (X.carrier × Y.carrier → P.genericCarrier)) //
        ((r.1.1.1, r.1.2.1), r.1.2.2) = (r.2.1, r.2.2.1)}
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
      have hf_eq : P.subst (fun r : R ↦ (r.val.1.1.2, r.val.2.2.2)) (expObj X Y).rel ≤
          P.subst (fun r : R ↦ (r.val.1.1.2, r.val.2.2.2)) (extEqPred X Y) := by
        dsimp only [expObj, expRel]; simp only [P.subst_inf]; exact inf_le_right
      have hG_rel : P.subst (fun r : R ↦ (r.val.1.1.1, r.val.1.1.2)) G.rel ⊓
          P.subst (fun r : R ↦ (r.val.2.1.1, r.val.2.2.2)) G.rel ≤
          P.subst (fun r : R ↦ (r.val.1.1.2, r.val.2.2.2)) (expObj X Y).rel := by
        have heq : P.subst (fun r : R ↦ (r.val.2.1.1, r.val.2.2.2)) G.rel =
            P.subst (fun r : R ↦ (r.val.1.1.1, r.val.2.2.2)) G.rel := by
          congr 2; funext r
          exact Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp r.property).1).1.symm rfl
        rw [heq]
        exact G.subst_singleValued (fun r : R ↦ r.val.1.1.1)
          (fun r ↦ r.val.1.1.2) (fun r ↦ r.val.2.2.2)
      have hb := (extEqPred_proj_bounds (X := X) (Y := Y)).2
      let k : R → ((X.carrier × Y.carrier → P.genericCarrier) ×
          (X.carrier × Y.carrier → P.genericCarrier)) × X.carrier × Y.carrier :=
        fun r ↦ ((r.val.1.1.2, r.val.2.2.2), r.val.1.2.1, r.val.1.2.2)
      have hsub := (P.subst k).monotone hb
      dsimp only [appGen] at hsub
      simp only [P.subst_inf, ← P.subst_comp, Function.comp_def, k] at hsub
      have harg : P.subst (fun r : R ↦ r.val.2.2.2 (r.val.1.2.1, r.val.1.2.2)) P.genericPred =
          P.subst (fun r : R ↦ r.val.2.2.2 (r.val.2.1.2, r.val.2.2.1)) P.genericPred := by
        congr 2; funext r
        exact congrArg r.val.2.2.2
          (Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp r.property).1).2
              (Prod.ext_iff.mp r.property).2)
      rw [harg] at hsub
      exact (le_inf
        ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans (hG_rel.trans hf_eq))
        (inf_le_left.trans inf_le_right)).trans hsub
  have hsub := (P.subst (_root_.Prod.fst :
    Z.carrier × (X.carrier × Y.carrier → P.genericCarrier) → Z.carrier)).monotone hG_curry
  simp only [← P.subst_comp, Function.comp_def] at hsub
  exact inf_le_left.trans hsub

private lemma expCurry_natural {Z' Z X Y : TriposSet P}
    (h : Z' ⟶ Z) (g : prodObj Z X ⟶ Y) :
    (_root_.Quotient.mk (functionalRelSetoid Z' (expObj X Y))
        (expCurryRel
          (FunctionalRel.comp
            (prodLift (FunctionalRel.comp (prodFst Z' X) h.out) (prodSnd Z' X))
            g.out)) : Z' ⟶ expObj X Y) =
      CategoryStruct.comp (obj := TriposSet P) h
        (_root_.Quotient.mk (functionalRelSetoid Z (expObj X Y)) (expCurryRel g.out)) := by
  let H' := FunctionalRel.comp
    (prodLift (FunctionalRel.comp (prodFst Z' X) h.out) (prodSnd Z' X))
    g.out
  let L : FunctionalRel Z' (expObj X Y) := expCurryRel H'
  let R : FunctionalRel Z' (expObj X Y) := FunctionalRel.comp h.out (expCurryRel g.out)
  suffices hrel : L = R by
    have hq : _root_.Quotient.mk (functionalRelSetoid Z' (expObj X Y)) L =
        _root_.Quotient.mk (functionalRelSetoid Z' (expObj X Y)) R :=
      congrArg (_root_.Quotient.mk _) hrel
    have hR : _root_.Quotient.mk (functionalRelSetoid Z' (expObj X Y)) R =
        CategoryStruct.comp (obj := TriposSet P) h
          (_root_.Quotient.mk (functionalRelSetoid Z (expObj X Y)) (expCurryRel g.out)) := by
      conv_rhs => rw [← _root_.Quotient.out_eq h]
      rfl
    exact hq.trans hR
  refine FunctionalRel.eq_of_le ?_
  let φ' : P.fiber (Z'.carrier × X.carrier × Y.carrier) :=
    P.subst (fun t : Z'.carrier × X.carrier × Y.carrier ↦ ((t.1, t.2.1), t.2.2)) H'.rel
  let φ : P.fiber (Z.carrier × X.carrier × Y.carrier) :=
    P.subst (fun t : Z.carrier × X.carrier × Y.carrier ↦ ((t.1, t.2.1), t.2.2)) g.out.rel
  let χ' := (P.classifies φ').choose
  let χ := (P.classifies φ).choose
  let curry' : Z'.carrier → X.carrier × Y.carrier → P.genericCarrier :=
    fun z' p ↦ χ' (z', p.1, p.2)
  let curry : Z.carrier → X.carrier × Y.carrier → P.genericCarrier :=
    fun z p ↦ χ (z, p.1, p.2)
  have hχ' : ∀ {Γ : Type u} (z' : Γ → Z'.carrier) (x : Γ → X.carrier) (y : Γ → Y.carrier),
      appGen P X Y (fun γ ↦ curry' (z' γ)) x y =
        P.subst (fun γ ↦ ((z' γ, x γ), y γ)) H'.rel := fun {Γ} z' x y ↦ by
    dsimp only [appGen, curry', φ']
    have h0 := congrArg (P.subst (fun γ ↦ (z' γ, x γ, y γ))) (P.classifies φ').choose_spec
    dsimp only [φ'] at h0
    simpa only [← P.subst_comp, Function.comp_def] using h0
  have hχ : ∀ {Γ : Type u} (z : Γ → Z.carrier) (x : Γ → X.carrier) (y : Γ → Y.carrier),
      appGen P X Y (fun γ ↦ curry (z γ)) x y =
        P.subst (fun γ ↦ ((z γ, x γ), y γ)) g.out.rel := fun {Γ} z x y ↦ by
    dsimp only [appGen, curry, φ]
    have h0 := congrArg (P.subst (fun γ ↦ (z γ, x γ, y γ))) (P.classifies φ).choose_spec
    dsimp only [φ] at h0
    simpa only [← P.subst_comp, Function.comp_def] using h0
  let T := Z'.carrier × (X.carrier × Y.carrier → P.genericCarrier)
  have hL_le : P.subst (fun t : T ↦ t.1) Z'.eqDiag ⊓
      P.subst (fun t : T ↦ (curry' t.1, t.2)) (extEqPred X Y) ≤
      P.ex (fun s : Z'.carrier × Z.carrier × (X.carrier × Y.carrier → P.genericCarrier) ↦
        (s.1, s.2.2))
        (P.subst (fun s ↦ (s.1, s.2.1)) h.out.rel ⊓
          P.subst (fun s ↦ (s.2.1, s.2.2))
            (P.subst _root_.Prod.fst Z.eqDiag ⊓
              (P.subst (fun p ↦ curry p.1) (isFuncRelPred X Y) ⊓
                P.subst (fun p ↦ (curry p.1, p.2)) (extEqPred X Y)))) := by
    have hZ'tot := (P.subst (fun t : T ↦ t.1)).monotone h.out.total
    refine (inf_le_inf hZ'tot le_rfl).trans ?_
    refine P.subst_ex_inf_le (fun t : T ↦ t.1) _root_.Prod.fst h.out.rel _ _ ?_
    let Q := {q : T × (Z'.carrier × Z.carrier) // q.1.1 = q.2.1}
    refine P.le_subst_ex_of_witness (fun q : Q ↦ q.val.1)
      (fun s : Z'.carrier × Z.carrier × (X.carrier × Y.carrier → P.genericCarrier) ↦
        (s.1, s.2.2))
      (fun q : Q ↦ (q.val.1.1, q.val.2.2, q.val.1.2)) rfl ?_
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
    have hh_eq : P.subst (fun q : Q ↦ (q.val.1.1, q.val.2.2)) h.out.rel =
        P.subst (fun q : Q ↦ q.val.2) h.out.rel := by
      congr 2; funext q; exact Prod.ext q.property rfl
    rw [hh_eq]
    refine le_inf inf_le_left
      (le_inf (inf_le_left.trans (by
        rw [eqDiag_def, ← P.subst_comp]
        exact h.out.subst_strict_rel_right (fun q : Q ↦ q.val.2.1) (fun q ↦ q.val.2.2))) ?_)
    have hcurry_func : P.subst (fun q : Q ↦ q.val.2) h.out.rel ≤
        P.subst (fun q : Q ↦ curry q.val.2.2) (isFuncRelPred X Y) := by
      have h0 : P.subst (fun q : Q ↦ q.val.2) h.out.rel ≤
          P.subst (fun q : Q ↦ q.val.2.2) Z.eqDiag := by
        rw [eqDiag_def, ← P.subst_comp]
        exact h.out.subst_strict_rel_right (fun q : Q ↦ q.val.2.1) (fun q ↦ q.val.2.2)
      have hfun : Z.eqDiag ≤ P.subst curry (isFuncRelPred X Y) := by
        have h1 := (expCurryRel g.out).total
        dsimp only [expCurryRel, expObj, expRel] at h1
        exact h1.trans ((P.ex_le_iff _ _ _).mpr (by
          simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
          exact inf_le_right.trans inf_le_left))
      exact h0.trans (by
        simpa only [← P.subst_comp, Function.comp_def] using
          (P.subst (fun q : Q ↦ q.val.2.2)).monotone hfun)
    refine le_inf (inf_le_left.trans hcurry_func) ?_
    have hcc : P.subst (fun q : Q ↦ q.val.2) h.out.rel ≤
        P.subst (fun q : Q ↦ (curry q.val.2.2, curry' q.val.1.1)) (extEqPred X Y) := by
      rw [le_subst_extEqPred_iff, hχ, hχ']
      refine ⟨?_, ?_⟩
      · dsimp only [H']
        rw [FunctionalRel.comp_rel]
        refine P.le_subst_ex_of_witness
          (fun p : Q × X.carrier × Y.carrier ↦ ((p.1.val.1.1, p.2.1), p.2.2))
          (fun s : (Z'.carrier × X.carrier) × (Z.carrier × X.carrier) × Y.carrier ↦
            (s.1, s.2.2))
          (fun p : Q × X.carrier × Y.carrier ↦
            ((p.1.val.1.1, p.2.1), (p.1.val.2.2, p.2.1), p.2.2)) rfl ?_
        simp only [prodLift_rel, FunctionalRel.comp_rel, prodFst_rel, prodSnd_rel, eqDiag_def,
          P.subst_inf, ← P.subst_comp, Function.comp_def]
        have hZ'diag : P.subst (fun p : Q × X.carrier × Y.carrier ↦ p.1.val.2) h.out.rel ≤
            P.subst (fun p : Q × X.carrier × Y.carrier ↦ (p.1.val.1.1, p.1.val.1.1)) Z'.rel := by
          have hs := h.out.subst_strict_rel_left
            (fun p : Q × X.carrier × Y.carrier ↦ p.1.val.2.1) (fun p ↦ p.1.val.2.2)
          have heq : P.subst (fun p : Q × X.carrier × Y.carrier ↦
              (p.1.val.2.1, p.1.val.2.1)) Z'.rel =
              P.subst (fun p : Q × X.carrier × Y.carrier ↦ (p.1.val.1.1, p.1.val.1.1)) Z'.rel := by
            congr 2; funext p; exact Prod.ext p.1.property.symm p.1.property.symm
          exact heq ▸ hs
        have hXdiag : P.subst (fun p : Q × X.carrier × Y.carrier ↦ ((p.1.val.2.2, p.2.1), p.2.2))
            g.out.rel ≤
            P.subst (fun p : Q × X.carrier × Y.carrier ↦ (p.2.1, p.2.1)) X.rel := by
          refine (g.out.subst_strict_rel_left
            (fun p : Q × X.carrier × Y.carrier ↦ (p.1.val.2.2, p.2.1)) (fun p ↦ p.2.2)).trans ?_
          simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
          exact inf_le_right
        refine le_inf
          (le_inf ?_ (le_inf (inf_le_left.trans hZ'diag) (inf_le_right.trans hXdiag)))
          inf_le_right
        refine P.le_subst_ex_of_witness
          (fun p : Q × X.carrier × Y.carrier ↦ ((p.1.val.1.1, p.2.1), p.1.val.2.2))
          (fun s : (Z'.carrier × X.carrier) × Z'.carrier × Z.carrier ↦ (s.1, s.2.2))
          (fun p : Q × X.carrier × Y.carrier ↦
            ((p.1.val.1.1, p.2.1), p.1.val.1.1, p.1.val.2.2)) rfl ?_
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        have hh2 : P.subst (fun p : Q × X.carrier × Y.carrier ↦ (p.1.val.1.1, p.1.val.2.2))
            h.out.rel =
            P.subst (fun p : Q × X.carrier × Y.carrier ↦ p.1.val.2) h.out.rel := by
          congr 2; funext p; exact Prod.ext p.1.property rfl
        rw [hh2]
        exact le_inf (le_inf (inf_le_left.trans hZ'diag) (inf_le_right.trans hXdiag)) inf_le_left
      · dsimp only [H']
        rw [FunctionalRel.comp_rel, inf_comm]
        refine P.subst_ex_inf_le
          (fun p : Q × X.carrier × Y.carrier ↦ ((p.1.val.1.1, p.2.1), p.2.2))
          (fun s : (Z'.carrier × X.carrier) × (Z.carrier × X.carrier) × Y.carrier ↦
            (s.1, s.2.2)) _ _ _ ?_
        rw [← P.subst_comp]
        let U₀ := {u : (Q × X.carrier × Y.carrier) ×
            ((Z'.carrier × X.carrier) × (Z.carrier × X.carrier) × Y.carrier) //
          ((u.1.1.val.1.1, u.1.2.1), u.1.2.2) = (u.2.1, u.2.2.2)}
        simp only [prodLift_rel, FunctionalRel.comp_rel, prodFst_rel, prodSnd_rel, eqDiag_def,
          P.subst_inf, ← P.subst_comp, Function.comp_def]
        rw [inf_assoc, inf_assoc]
        refine P.subst_ex_inf_le
          (fun u : U₀ ↦ (u.val.2.1, u.val.2.2.1.1))
          (fun s : (Z'.carrier × X.carrier) × Z'.carrier × Z.carrier ↦ (s.1, s.2.2)) _ _ _ ?_
        rw [← P.subst_comp]
        let V₀ := {v : U₀ × ((Z'.carrier × X.carrier) × Z'.carrier × Z.carrier) //
          (v.1.val.2.1, v.1.val.2.2.1.1) = (v.2.1, v.2.2.2)}
        let q : V₀ → Q := fun v ↦ v.val.1.val.1.1
        let u : V₀ → (Z'.carrier × X.carrier) × (Z.carrier × X.carrier) × Y.carrier :=
          fun v ↦ v.val.1.val.2
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        have hh1 : P.subst (fun v : V₀ ↦ (v.val.2.1.1, v.val.2.2.1)) Z'.rel ⊓
            P.subst (fun v : V₀ ↦ v.val.2.2) h.out.rel ≤
            P.subst (fun v : V₀ ↦ ((q v).val.2.1, (u v).2.1.1)) h.out.rel := by
          have heq : P.subst (fun v : V₀ ↦ (v.val.2.1.1, v.val.2.2.2)) h.out.rel =
              P.subst (fun v : V₀ ↦ ((q v).val.2.1, (u v).2.1.1)) h.out.rel := by
            congr 2; funext v
            have hv1 : (u v).1 = v.val.2.1 := (Prod.ext_iff.mp v.property).1
            have hv2 : (u v).2.1.1 = v.val.2.2.2 := (Prod.ext_iff.mp v.property).2
            have hu1 : (q v).val.1.1 = (u v).1.1 :=
              (Prod.ext_iff.mp (Prod.ext_iff.mp v.val.1.property).1).1
            exact Prod.ext
              ((Prod.ext_iff.mp hv1).1.symm.trans (hu1.symm.trans (q v).property)) hv2.symm
          rw [← heq]
          refine le_trans ?_ (h.out.subst_relExt (fun v : V₀ ↦ v.val.2.1.1) (fun v ↦ v.val.2.2.1)
            (fun v ↦ v.val.2.2.2) (fun v ↦ v.val.2.2.2))
          exact le_inf (le_inf inf_le_left inf_le_right) (inf_le_right.trans
            (h.out.subst_strict_rel_right (fun v : V₀ ↦ v.val.2.2.1) (fun v ↦ v.val.2.2.2)))
        have hZ : P.subst (fun v : V₀ ↦ (q v).val.2) h.out.rel ⊓
            P.subst (fun v : V₀ ↦ ((q v).val.2.1, (u v).2.1.1)) h.out.rel ≤
            P.subst (fun v : V₀ ↦ ((q v).val.2.2, (u v).2.1.1)) Z.rel :=
          h.out.subst_singleValued (fun v : V₀ ↦ (q v).val.2.1)
            (fun v ↦ (q v).val.2.2) (fun v ↦ (u v).2.1.1)
        have hX_eq : P.subst (fun v : V₀ ↦ ((u v).1.2, (u v).2.1.2)) X.rel =
            P.subst (fun v : V₀ ↦ (v.val.1.val.1.2.1, (u v).2.1.2)) X.rel := by
          congr 2; funext v; exact Prod.ext (Prod.ext_iff.mp
              (Prod.ext_iff.mp v.val.1.property).1).2.symm rfl
        have hY_eq : P.subst (fun v : V₀ ↦ ((u v).2.2, (u v).2.2)) Y.rel =
            P.subst (fun v : V₀ ↦ ((u v).2.2, v.val.1.val.1.2.2)) Y.rel := by
          congr 2; funext v; exact Prod.ext rfl (Prod.ext_iff.mp v.val.1.property).2.symm
        have hrel_step := g.out.subst_relExt (fun v : V₀ ↦ ((q v).val.2.2, v.val.1.val.1.2.1))
          (fun v ↦ (u v).2.1) (fun v ↦ (u v).2.2) (fun v ↦ v.val.1.val.1.2.2)
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def] at hrel_step ⊢
        refine (le_inf (le_inf (le_inf
          ((le_inf (inf_le_right.trans (inf_le_right.trans inf_le_right))
            ((le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
              (inf_le_left.trans inf_le_right)).trans hh1)).trans hZ)
          (hX_eq ▸ (inf_le_right.trans (inf_le_left.trans inf_le_right))))
          (inf_le_right.trans (inf_le_right.trans inf_le_left))) ?_).trans hrel_step
        rw [← hY_eq]
        exact (inf_le_right.trans (inf_le_right.trans inf_le_left)).trans
          (g.out.subst_strict_rel_right (fun v : V₀ ↦ (u v).2.1) (fun v ↦ (u v).2.2))
    have hfun' : Z'.eqDiag ≤ P.subst curry' (isFuncRelPred X Y) := by
      have h1 := (expCurryRel H').total
      dsimp only [expCurryRel, expObj, expRel] at h1
      exact h1.trans ((P.ex_le_iff _ _ _).mpr (by
        simp only [P.subst_inf, ← P.subst_comp, Function.comp_def]
        exact inf_le_right.trans inf_le_left))
    have hcurry'_func : P.subst (fun q : Q ↦ q.val.2) h.out.rel ≤
        P.subst (fun q : Q ↦ curry' q.val.1.1) (isFuncRelPred X Y) := by
      have h0 : P.subst (fun q : Q ↦ q.val.2) h.out.rel ≤
          P.subst (fun q : Q ↦ q.val.1.1) Z'.eqDiag := by
        have hs := h.out.subst_strict_rel_left (fun q : Q ↦ q.val.2.1) (fun q ↦ q.val.2.2)
        have heq : P.subst (fun q : Q ↦ (q.val.2.1, q.val.2.1)) Z'.rel =
            P.subst (fun q : Q ↦ (q.val.1.1, q.val.1.1)) Z'.rel := by
          congr 2; funext q; exact Prod.ext q.property.symm q.property.symm
        rw [eqDiag_def, ← P.subst_comp]; exact heq ▸ hs
      exact h0.trans (by simpa only [← P.subst_comp, Function.comp_def] using
        (P.subst (fun q : Q ↦ q.val.1.1)).monotone hfun')
    have ht := (expObj X Y).subst_trans_rel (fun q : Q ↦ curry q.val.2.2)
      (fun q ↦ curry' q.val.1.1) (fun q ↦ q.val.1.2)
    dsimp only [expObj, expRel] at ht
    simp only [P.subst_inf, ← P.subst_comp, Function.comp_def] at ht
    exact ((le_inf (le_inf (inf_le_left.trans hcurry_func) (inf_le_left.trans hcc))
      (le_inf (inf_le_left.trans hcurry'_func) inf_le_right)).trans ht).trans inf_le_right
  dsimp only [L, R]; rw [FunctionalRel.comp_rel]
  dsimp only [expCurryRel, expObj, expRel, curry', curry] at hL_le ⊢
  simp only [eqDiag_def, P.subst_inf, ← P.subst_comp, Function.comp_def] at hL_le ⊢
  exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans hL_le

/-- Canonical isomorphism between `Limits.prod Z X` and `prodObj Z X` in `TriposSet P`. -/
noncomputable def prodIso (Z X : TriposSet P) : Limits.prod Z X ≅ prodObj Z X :=
  (limit.isLimit (pair Z X)).conePointUniqueUpToIso (isLimitProdObj Z X)

/-- Canonical isomorphism `(Limits.prod.functor.obj X).obj Z ≅ prodObj Z X` in `TriposSet P`. -/
noncomputable def leftProdIso (X Z : TriposSet P) :
    (Limits.prod.functor.obj X).obj Z ≅ prodObj Z X :=
  (Limits.prod.braiding X Z).trans (prodIso Z X)

/-- Hom-set currying equivalence `((Limits.prod.functor.obj X).obj Z ⟶ Y) ≃ (Z ⟶ expObj X Y)` in
`TriposSet P`. -/
noncomputable def prodExpEquiv (X Z Y : TriposSet P) :
    ((Limits.prod.functor.obj X).obj Z ⟶ Y) ≃ (Z ⟶ expObj X Y) where
  toFun g := _root_.Quotient.mk _ (expCurryRel (((leftProdIso X Z).inv ≫ g).out))
  invFun f := (leftProdIso X Z).hom ≫ _root_.Quotient.mk _ (expUncurryRel f.out)
  left_inv g := by
    have hq : (_root_.Quotient.mk (functionalRelSetoid Z (expObj X Y))
        (expCurryRel (((leftProdIso X Z).inv ≫ g).out))).out =
        expCurryRel (((leftProdIso X Z).inv ≫ g).out) :=
      functionalRelSetoid_rel_eq (_root_.Quotient.exact (by rw [_root_.Quotient.out_eq]))
    change (leftProdIso X Z).hom ≫
      _root_.Quotient.mk _ (expUncurryRel
        (_root_.Quotient.mk (functionalRelSetoid Z (expObj X Y))
          (expCurryRel (((leftProdIso X Z).inv ≫ g).out))).out) = g
    rw [hq, expUncurry_curry, _root_.Quotient.out_eq, Iso.hom_inv_id_assoc]
  right_inv f := by
    change _root_.Quotient.mk _ (expCurryRel
      (((leftProdIso X Z).inv ≫
        ((leftProdIso X Z).hom ≫
          _root_.Quotient.mk _ (expUncurryRel f.out))).out)) = f
    rw [Iso.inv_hom_id_assoc]
    have hq : (_root_.Quotient.mk (functionalRelSetoid (prodObj Z X) Y)
        (expUncurryRel f.out)).out = expUncurryRel f.out :=
      functionalRelSetoid_rel_eq (_root_.Quotient.exact (by rw [_root_.Quotient.out_eq]))
    rw [hq, expCurry_uncurry, _root_.Quotient.out_eq]

/-- Naturality of `prodExpEquiv` in the parameter object `Z`. -/
theorem prodExpEquiv_natural (X Z' Z Y : TriposSet P)
    (h : Z' ⟶ Z) (g : (Limits.prod.functor.obj X).obj Z ⟶ Y) :
    prodExpEquiv X Z' Y ((Limits.prod.functor.obj X).map h ≫ g) =
      h ≫ prodExpEquiv X Z Y g := by
  let mapRel : FunctionalRel (prodObj Z' X) (prodObj Z X) :=
    prodLift (FunctionalRel.comp (prodFst Z' X) h.out) (prodSnd Z' X)
  let mapHom : prodObj Z' X ⟶ prodObj Z X := _root_.Quotient.mk _ mapRel
  have hcomm : (leftProdIso X Z').inv ≫ (Limits.prod.functor.obj X).map h =
      mapHom ≫ (leftProdIso X Z).inv := by
    dsimp only [leftProdIso, Iso.trans_inv, Limits.prod.functor]
    rw [← Category.assoc]
    have hbr : (Limits.prod.braiding X Z').inv ≫ Limits.prod.map (𝟙 X) h =
        Limits.prod.map h (𝟙 X) ≫ (Limits.prod.braiding X Z).inv := by
      refine Limits.prod.hom_ext ?_ ?_ <;> simp
    rw [Category.assoc, hbr, ← Category.assoc]
    congr 1
    refine (limit.isLimit (pair Z X)).hom_ext fun j ↦ ?_
    rcases j with ⟨_ | _⟩
    · dsimp only [prodIso]
      simp only [Category.assoc, IsLimit.conePointUniqueUpToIso_inv_comp]
      change ((limit.isLimit (pair Z' X)).conePointUniqueUpToIso
          (isLimitProdObj Z' X)).inv ≫
        (Limits.prod.map h (𝟙 X) ≫ Limits.prod.fst) = _
      simp only [Limits.prod.map_fst, ← Category.assoc, limit.conePointUniqueUpToIso_inv_comp]
      let p1' : prodObj Z' X ⟶ Z' := _root_.Quotient.mk _ (prodFst Z' X)
      let p1 : prodObj Z X ⟶ Z := _root_.Quotient.mk _ (prodFst Z X)
      change p1' ≫ h = mapHom ≫ p1
      dsimp only [p1', p1, mapHom, mapRel]
      conv_lhs => rw [← _root_.Quotient.out_eq h]
      exact (congrArg (_root_.Quotient.mk _) (prodLift_fst_eq _ _)).symm
    · dsimp only [prodIso]
      simp only [Category.assoc, IsLimit.conePointUniqueUpToIso_inv_comp]
      change ((limit.isLimit (pair Z' X)).conePointUniqueUpToIso
          (isLimitProdObj Z' X)).inv ≫
        (Limits.prod.map h (𝟙 X) ≫ Limits.prod.snd) = _
      simp only [Limits.prod.map_snd, Category.comp_id, limit.conePointUniqueUpToIso_inv_comp]
      let p2' : prodObj Z' X ⟶ X := _root_.Quotient.mk _ (prodSnd Z' X)
      let p2 : prodObj Z X ⟶ X := _root_.Quotient.mk _ (prodSnd Z X)
      change p2' = mapHom ≫ p2
      exact (congrArg (_root_.Quotient.mk _) (prodLift_snd_eq _ _)).symm
  have h1 : ((leftProdIso X Z').inv ≫ ((Limits.prod.functor.obj X).map h ≫ g)).out =
      FunctionalRel.comp mapRel ((leftProdIso X Z).inv ≫ g).out := by
    have h2 : (leftProdIso X Z').inv ≫ ((Limits.prod.functor.obj X).map h ≫ g) =
        mapHom ≫ ((leftProdIso X Z).inv ≫ g) := by
      rw [← Category.assoc, hcomm, Category.assoc]
    have h3 : _root_.Quotient.mk (functionalRelSetoid (prodObj Z' X) Y)
          ((leftProdIso X Z').inv ≫ ((Limits.prod.functor.obj X).map h ≫ g)).out =
        _root_.Quotient.mk (functionalRelSetoid (prodObj Z' X) Y)
          (FunctionalRel.comp mapRel ((leftProdIso X Z).inv ≫ g).out) := by
      rw [_root_.Quotient.out_eq, h2]
      conv_lhs => rw [← _root_.Quotient.out_eq ((leftProdIso X Z).inv ≫ g)]
      rfl
    exact functionalRelSetoid_rel_eq (_root_.Quotient.exact h3)
  change _root_.Quotient.mk _
      (expCurryRel (((leftProdIso X Z').inv ≫ ((Limits.prod.functor.obj X).map h ≫ g)).out)) =
    h ≫ _root_.Quotient.mk _ (expCurryRel (((leftProdIso X Z).inv ≫ g).out))
  rw [h1]
  exact expCurry_natural h ((leftProdIso X Z).inv ≫ g)

/-- Right-adjoint exponential functor `Y ↦ expObj X Y` on `TriposSet P`. -/
noncomputable def expFunctor (X : TriposSet P) : TriposSet P ⥤ TriposSet P :=
  Adjunction.rightAdjointOfEquiv (F := Limits.prod.functor.obj X) (G_obj := fun Y ↦ expObj X Y)
    (prodExpEquiv X) (prodExpEquiv_natural X)

/-- Cartesian closed adjunction `Limits.prod.functor.obj X ⊣ expFunctor X` in `TriposSet P`. -/
noncomputable def prodAdjunction (X : TriposSet P) :
    Limits.prod.functor.obj X ⊣ expFunctor X :=
  Adjunction.adjunctionOfEquivRight (F := Limits.prod.functor.obj X) (G_obj := fun Y ↦ expObj X Y)
    (prodExpEquiv X) (prodExpEquiv_natural X)

/-- **Hyland–Johnstone–Pitts Tripos-to-Topos Theorem**: for every set-based tripos `P`, the
category `TriposSet P` is a Lawvere–Tierney elementary topos. -/
instance instIsElementaryTopos (P : SetTripos.{w, u}) :
    IsElementaryTopos (TriposSet P) where
  isLeftAdjoint_prod X := ⟨expFunctor X, ⟨prodAdjunction X⟩⟩

/-- Every tripos-to-topos category `TriposSet P` admits power objects for all objects. -/
instance instHasPowerObjects (P : SetTripos.{w, u}) :
    HasPowerObjects (TriposSet P) :=
  inferInstance

end Exponentials

end TriposSet

/-! ### 2. Categorical Equivalence from Tripos Isomorphisms and Frame Separation -/

section TriposEquivalenceAndSeparation

private lemma mapTriposSet_eqDiag {P : SetTripos.{w, u}} {Q : SetTripos.{w', u}}
    (e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine) (X : TriposSet P) :
    (show Q.fiber X.carrier from (e.mapTriposSet X).eqDiag) = e.fiberIso X.carrier X.eqDiag :=
  (e.reindex_natural (TypeCat.ofHom fun x : X.carrier ↦ (x, x)) X.rel).symm

/-- Transport a functional relation `F : FunctionalRel X Y` in `TriposSet P` along a tripos
isomorphism `e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine`. -/
def TriposIso.mapFunctionalRel {P : SetTripos.{w, u}} {Q : SetTripos.{w', u}}
    (e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine) {X Y : TriposSet P}
    (F : TriposSet.FunctionalRel X Y) :
    TriposSet.FunctionalRel (e.mapTriposSet X) (e.mapTriposSet Y) where
  rel := e.fiberIso (X.carrier × Y.carrier) F.rel
  strict := by
    change e.fiberIso (X.carrier × Y.carrier) F.rel ≤
      Q.subst (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier)
        (show Q.fiber X.carrier from (e.mapTriposSet X).eqDiag) ⊓
      Q.subst (_root_.Prod.snd : X.carrier × Y.carrier → Y.carrier)
        (show Q.fiber Y.carrier from (e.mapTriposSet Y).eqDiag)
    rw [mapTriposSet_eqDiag, mapTriposSet_eqDiag,
      ← e.reindex_natural (TypeCat.ofHom _root_.Prod.fst) X.eqDiag,
      ← e.reindex_natural (TypeCat.ofHom _root_.Prod.snd) Y.eqDiag, ← OrderIso.map_inf]
    exact (e.fiberIso _).monotone F.strict
  relExt := by
    let Δ := X.carrier × X.carrier × Y.carrier × Y.carrier
    change Q.subst (fun t : Δ ↦ (t.1, t.2.1)) (e.fiberIso _ X.rel) ⊓
        Q.subst (fun t : Δ ↦ (t.2.1, t.2.2.1)) (e.fiberIso _ F.rel) ⊓
        Q.subst (fun t : Δ ↦ (t.2.2.1, t.2.2.2)) (e.fiberIso _ Y.rel) ≤
      Q.subst (fun t : Δ ↦ (t.1, t.2.2.2)) (e.fiberIso _ F.rel)
    rw [← e.reindex_natural (TypeCat.ofHom fun t : Δ ↦ (t.1, t.2.1)) X.rel,
      ← e.reindex_natural (TypeCat.ofHom fun t : Δ ↦ (t.2.1, t.2.2.1)) F.rel,
      ← e.reindex_natural (TypeCat.ofHom fun t : Δ ↦ (t.2.2.1, t.2.2.2)) Y.rel,
      ← e.reindex_natural (TypeCat.ofHom fun t : Δ ↦ (t.1, t.2.2.2)) F.rel,
      ← OrderIso.map_inf, ← OrderIso.map_inf]
    exact (e.fiberIso _).monotone F.relExt
  singleValued := by
    let Δ := X.carrier × Y.carrier × Y.carrier
    change Q.subst (fun t : Δ ↦ (t.1, t.2.1)) (e.fiberIso _ F.rel) ⊓
        Q.subst (fun t : Δ ↦ (t.1, t.2.2)) (e.fiberIso _ F.rel) ≤
      Q.subst (fun t : Δ ↦ (t.2.1, t.2.2)) (e.fiberIso _ Y.rel)
    rw [← e.reindex_natural (TypeCat.ofHom fun t : Δ ↦ (t.1, t.2.1)) F.rel,
      ← e.reindex_natural (TypeCat.ofHom fun t : Δ ↦ (t.1, t.2.2)) F.rel,
      ← e.reindex_natural (TypeCat.ofHom fun t : Δ ↦ (t.2.1, t.2.2)) Y.rel,
      ← OrderIso.map_inf]
    exact (e.fiberIso _).monotone F.singleValued
  total := by
    change (show Q.fiber X.carrier from (e.mapTriposSet X).eqDiag) ≤
      Q.existsQuant (TypeCat.ofHom (_root_.Prod.fst : X.carrier × Y.carrier → X.carrier))
        (e.fiberIso (X.carrier × Y.carrier) F.rel)
    rw [mapTriposSet_eqDiag, ← e.existsQuant_natural (TypeCat.ofHom _root_.Prod.fst) F.rel]
    exact (e.fiberIso _).monotone F.total

@[simp]
lemma TriposIso.mapFunctionalRel_rel {P : SetTripos.{w, u}} {Q : SetTripos.{w', u}}
    (e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine) {X Y : TriposSet P}
    (F : TriposSet.FunctionalRel X Y) :
    (e.mapFunctionalRel F).rel = e.fiberIso (X.carrier × Y.carrier) F.rel := by
  rfl

/-- Functor `TriposSet P ⥤ TriposSet Q` induced by a tripos isomorphism `e`. -/
def TriposIso.mapFunctor {P : SetTripos.{w, u}} {Q : SetTripos.{w', u}}
    (e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine) :
    TriposSet P ⥤ TriposSet Q where
  obj := e.mapTriposSet
  map := _root_.Quotient.lift
    (fun F ↦ _root_.Quotient.mk _ (e.mapFunctionalRel F))
    (fun _ _ h ↦ by rw [TriposSet.functionalRelSetoid_rel_eq h])
  map_id X := congrArg (_root_.Quotient.mk _) (TriposSet.FunctionalRel.ext rfl)
  map_comp {X Y Z} := _root_.Quotient.ind fun F ↦ _root_.Quotient.ind fun G ↦
    congrArg (_root_.Quotient.mk _) <| TriposSet.FunctionalRel.ext <| by
      let T := X.carrier × Y.carrier × Z.carrier
      change e.fiberIso (X.carrier × Z.carrier)
          (P.ex (fun t : T ↦ (t.1, t.2.2))
            (P.subst (fun t : T ↦ (t.1, t.2.1)) F.rel ⊓
              P.subst (fun t : T ↦ (t.2.1, t.2.2)) G.rel)) =
        Q.ex (fun t : T ↦ (t.1, t.2.2))
          (Q.subst (fun t : T ↦ (t.1, t.2.1)) (e.fiberIso _ F.rel) ⊓
            Q.subst (fun t : T ↦ (t.2.1, t.2.2)) (e.fiberIso _ G.rel))
      rw [e.existsQuant_natural (TypeCat.ofHom fun t : T ↦ (t.1, t.2.2)), OrderIso.map_inf,
        e.reindex_natural (TypeCat.ofHom fun t : T ↦ (t.1, t.2.1)) F.rel,
        e.reindex_natural (TypeCat.ofHom fun t : T ↦ (t.2.1, t.2.2)) G.rel]

private def compRoundtripIso {P : SetTripos.{w, u}} {Q : SetTripos.{w', u}}
    (e₁ : TriposIso P.toHyperdoctrine Q.toHyperdoctrine)
    (e₂ : TriposIso Q.toHyperdoctrine P.toHyperdoctrine)
    (he : ∀ (Z : Type u) (φ : P.fiber Z), e₂.fiberIso Z (e₁.fiberIso Z φ) = φ) :
    𝟭 (TriposSet P) ≅ e₁.mapFunctor ⋙ e₂.mapFunctor := by
  have hrel : ∀ X : TriposSet P,
      (show P.fiber (X.carrier × X.carrier) from
        (e₂.mapTriposSet (e₁.mapTriposSet X)).rel) = X.rel :=
    fun X ↦ he _ X.rel
  have hdiag : ∀ X : TriposSet P,
      (show P.fiber X.carrier from
        (e₂.mapTriposSet (e₁.mapTriposSet X)).eqDiag) = X.eqDiag :=
    fun X ↦ congrArg (P.subst fun x : X.carrier ↦ (x, x)) (hrel X)
  let fwdRel : ∀ X : TriposSet P,
      TriposSet.FunctionalRel X (e₂.mapTriposSet (e₁.mapTriposSet X)) := fun X ↦
    { rel := X.rel
      strict := by
        change X.rel ≤ P.subst (_root_.Prod.fst : X.carrier × X.carrier → X.carrier) X.eqDiag ⊓
          P.subst (_root_.Prod.snd : X.carrier × X.carrier → X.carrier)
            (show P.fiber X.carrier from (e₂.mapTriposSet (e₁.mapTriposSet X)).eqDiag)
        rw [hdiag X]; exact (TriposSet.FunctionalRel.id X).strict
      relExt := by
        let Δ := X.carrier × X.carrier × X.carrier × X.carrier
        change P.subst (fun t : Δ ↦ (t.1, t.2.1)) X.rel ⊓
            P.subst (fun t : Δ ↦ (t.2.1, t.2.2.1)) X.rel ⊓
            P.subst (fun t : Δ ↦ (t.2.2.1, t.2.2.2))
              (show P.fiber (X.carrier × X.carrier) from
                (e₂.mapTriposSet (e₁.mapTriposSet X)).rel) ≤
          P.subst (fun t : Δ ↦ (t.1, t.2.2.2)) X.rel
        rw [hrel X]; exact (TriposSet.FunctionalRel.id X).relExt
      singleValued := by
        let Δ := X.carrier × X.carrier × X.carrier
        change P.subst (fun t : Δ ↦ (t.1, t.2.1)) X.rel ⊓
            P.subst (fun t : Δ ↦ (t.1, t.2.2)) X.rel ≤
          P.subst (fun t : Δ ↦ (t.2.1, t.2.2))
            (show P.fiber (X.carrier × X.carrier) from
              (e₂.mapTriposSet (e₁.mapTriposSet X)).rel)
        rw [hrel X]; exact (TriposSet.FunctionalRel.id X).singleValued
      total := (TriposSet.FunctionalRel.id X).total }
  let bwdRel : ∀ X : TriposSet P,
      TriposSet.FunctionalRel (e₂.mapTriposSet (e₁.mapTriposSet X)) X := fun X ↦
    { rel := X.rel
      strict := by
        change X.rel ≤ P.subst (_root_.Prod.fst : X.carrier × X.carrier → X.carrier)
            (show P.fiber X.carrier from (e₂.mapTriposSet (e₁.mapTriposSet X)).eqDiag) ⊓
          P.subst (_root_.Prod.snd : X.carrier × X.carrier → X.carrier) X.eqDiag
        rw [hdiag X]; exact (TriposSet.FunctionalRel.id X).strict
      relExt := by
        let Δ := X.carrier × X.carrier × X.carrier × X.carrier
        change P.subst (fun t : Δ ↦ (t.1, t.2.1))
              (show P.fiber (X.carrier × X.carrier) from
                (e₂.mapTriposSet (e₁.mapTriposSet X)).rel) ⊓
            P.subst (fun t : Δ ↦ (t.2.1, t.2.2.1)) X.rel ⊓
            P.subst (fun t : Δ ↦ (t.2.2.1, t.2.2.2)) X.rel ≤
          P.subst (fun t : Δ ↦ (t.1, t.2.2.2)) X.rel
        rw [hrel X]; exact (TriposSet.FunctionalRel.id X).relExt
      singleValued := (TriposSet.FunctionalRel.id X).singleValued
      total := by
        change (show P.fiber X.carrier from (e₂.mapTriposSet (e₁.mapTriposSet X)).eqDiag) ≤
          P.ex (_root_.Prod.fst : X.carrier × X.carrier → X.carrier) X.rel
        rw [hdiag X]; exact (TriposSet.FunctionalRel.id X).total }
  refine NatIso.ofComponents
    (fun X ↦
      { hom := _root_.Quotient.mk _ (fwdRel X)
        inv := _root_.Quotient.mk _ (bwdRel X)
        hom_inv_id := congrArg (_root_.Quotient.mk _) <| TriposSet.FunctionalRel.ext <| by
          change (TriposSet.FunctionalRel.comp (TriposSet.FunctionalRel.id X)
            (TriposSet.FunctionalRel.id X)).rel = X.rel
          rw [TriposSet.FunctionalRel.id_comp_eq, TriposSet.FunctionalRel.id_rel]
        inv_hom_id := congrArg (_root_.Quotient.mk _) <| TriposSet.FunctionalRel.ext <| by
          change (TriposSet.FunctionalRel.comp (TriposSet.FunctionalRel.id X)
              (TriposSet.FunctionalRel.id X)).rel =
            (show P.fiber (X.carrier × X.carrier) from
              (e₂.mapTriposSet (e₁.mapTriposSet X)).rel)
          rw [TriposSet.FunctionalRel.id_comp_eq, TriposSet.FunctionalRel.id_rel, hrel X] })
    (fun {X Y} ↦ _root_.Quotient.ind fun F ↦
      congrArg (_root_.Quotient.mk _) <| TriposSet.FunctionalRel.ext <| by
        change (TriposSet.FunctionalRel.comp F (TriposSet.FunctionalRel.id Y)).rel =
          P.ex (fun t : X.carrier × X.carrier × Y.carrier ↦ (t.1, t.2.2))
            (P.subst (fun t ↦ (t.1, t.2.1)) X.rel ⊓
              P.subst (fun t ↦ (t.2.1, t.2.2)) (e₂.fiberIso _ (e₁.fiberIso _ F.rel)))
        rw [he _ F.rel, ← TriposSet.FunctionalRel.id_rel X,
          ← TriposSet.FunctionalRel.comp_rel (TriposSet.FunctionalRel.id X) F,
          TriposSet.FunctionalRel.comp_id_eq, TriposSet.FunctionalRel.id_comp_eq])

/-- Every tripos isomorphism `e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine` induces an
equivalence of elementary topoi `TriposSet P ≌ TriposSet Q`. -/
def TriposIso.toEquivalence {P : SetTripos.{w, u}} {Q : SetTripos.{w', u}}
    (e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine) :
    TriposSet P ≌ TriposSet Q :=
  Equivalence.mk e.mapFunctor e.symm.mapFunctor
    (compRoundtripIso e e.symm (fun Z φ ↦ (e.fiberIso Z).symm_apply_apply φ))
    (compRoundtripIso e.symm e (fun Z ψ ↦ (e.fiberIso Z).apply_symm_apply ψ)).symm

/-- Nonempty categorical equivalence `Nonempty (TriposSet P ≌ TriposSet Q)` from a tripos
isomorphism `e`. -/
theorem TriposIso.nonempty_equivalence {P : SetTripos.{w, u}} {Q : SetTripos.{w', u}}
    (e : TriposIso P.toHyperdoctrine Q.toHyperdoctrine) :
    Nonempty (TriposSet P ≌ TriposSet Q) :=
  ⟨e.toEquivalence⟩

private lemma implicativeOfFrame_entails_iff {H : Type u} [Order.Frame H] {X : Type*}
    (φ ψ : X → (ImplicativeAlgebra.ofFrame H).carrier) :
    (ImplicativeAlgebra.ofFrame H).entails φ ψ ↔ ∀ x : X, (φ x : H) ≤ (ψ x : H) := by
  let φ' : X → H := φ
  let ψ' : X → H := ψ
  change (⨅ x : X, φ' x ⇨ ψ' x) = (⊤ : H) ↔ ∀ x : X, φ' x ≤ ψ' x
  rw [iInf_eq_top]
  exact forall_congr' fun x ↦ himp_eq_top_iff

private def implicativeOfFrameUnitEquiv (H : Type 0) [Order.Frame H] :
    (SetTripos.implicativeTripos (ImplicativeAlgebra.ofFrame H)).fiber PUnit.{1} ≃ H where
  toFun := _root_.Quotient.lift
    (fun φ : PUnit.{1} → (ImplicativeAlgebra.ofFrame H).carrier ↦ (φ PUnit.unit : H))
    (fun φ ψ h ↦ le_antisymm
      (((implicativeOfFrame_entails_iff φ ψ).mp h.1) PUnit.unit)
      (((implicativeOfFrame_entails_iff ψ φ).mp h.2) PUnit.unit))
  invFun a := _root_.Quotient.mk ((ImplicativeAlgebra.ofFrame H).equivSetoid PUnit.{1})
    (fun _ : PUnit.{1} ↦ (a : (ImplicativeAlgebra.ofFrame H).carrier))
  left_inv := _root_.Quotient.ind fun _ ↦
    congrArg (_root_.Quotient.mk _) (funext fun ⟨⟩ ↦ rfl)
  right_inv _ := rfl

private lemma mono_map_of_equivalence {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (E : C₁ ≌ C₂) {A B : C₁} (f : A ⟶ B) [Mono f] : Mono (E.functor.map f) where
  right_cancellation {Z} g₁ g₂ hg := by
    apply E.inverse.map_injective
    have h0 := congrArg E.inverse.map hg
    simp only [Functor.map_comp, E.inv_fun_map, ← Category.assoc] at h0
    rw [cancel_mono (E.unit.app B), cancel_mono f, cancel_mono (E.unitInv.app A)] at h0
    exact h0

private noncomputable def subobjectMapOfEquivalence {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (E : C₁ ≌ C₂) (X : C₁) (S : Subobject X) : Subobject (E.functor.obj X) :=
  @Subobject.mk _ _ (E.functor.obj X) _ (E.functor.map S.arrow) (mono_map_of_equivalence E S.arrow)

private lemma subobjectMapOfEquivalence_injective {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    (E : C₁ ≌ C₂) (X : C₁) :
    Function.Injective (subobjectMapOfEquivalence E X) := by
  have hret : ∀ S : Subobject X,
      (Subobject.map (E.unitInv.app X)).obj
        (subobjectMapOfEquivalence E.symm (E.functor.obj X)
          (subobjectMapOfEquivalence E X S)) = S := fun S ↦ by
    let m : E.functor.obj (S : C₁) ⟶ E.functor.obj X := E.functor.map S.arrow
    have hm : Mono m := mono_map_of_equivalence E S.arrow
    have hm' : Mono (E.inverse.map (@Subobject.mk _ _ _ _ m hm).arrow) :=
      mono_map_of_equivalence E.symm (@Subobject.mk _ _ _ _ m hm).arrow
    change (Subobject.map (E.unitInv.app X)).obj
        (@Subobject.mk _ _ _ _ (E.inverse.map (@Subobject.mk _ _ _ _ m hm).arrow) hm') = S
    rw [@Subobject.map_mk _ _ _ _ _ _ hm' (E.unitInv.app X) _]
    conv_rhs => rw [← Subobject.mk_arrow S]
    refine Subobject.mk_eq_mk_of_comm _ _
      (E.inverse.mapIso (@Subobject.underlyingIso _ _ _ _ m hm) ≪≫ (E.unitIso.app (S : C₁)).symm)
      ?_
    dsimp
    rw [Category.assoc, ← E.unitInv_naturality S.arrow, ← Category.assoc, ← E.inverse.map_comp,
      @Subobject.underlyingIso_hom_comp_eq_mk _ _ _ _ m hm]
  intro S₁ S₂ h; rw [← hret S₁, ← hret S₂, h]

/-- **Frame Separation for Implicative Tripos Topoi**: the tripos-to-topos categories associated to
the two-element Boolean frame `Bool` and the three-element Heyting chain `Fin 3` are not
categorically equivalent. -/
theorem TriposSet.not_nonempty_equivalence_bool_fin3 :
    ¬ Nonempty
      (TriposSet (SetTripos.implicativeTripos (ImplicativeAlgebra.ofFrame Bool)) ≌
        TriposSet (SetTripos.implicativeTripos (ImplicativeAlgebra.ofFrame (Fin 3)))) := by
  rintro ⟨E⟩
  let PB := SetTripos.implicativeTripos (ImplicativeAlgebra.ofFrame Bool)
  let PF := SetTripos.implicativeTripos (ImplicativeAlgebra.ofFrame (Fin 3))
  let tB := TriposSet.isTerminalTerminalObj PB
  let tF := TriposSet.isTerminalTerminalObj PF
  have htInv : IsTerminal (E.inverse.obj (TriposSet.terminalObj PF)) :=
    IsTerminal.ofUniqueHom
      (fun Z ↦ E.unit.app Z ≫ E.inverse.map (tF.from (E.functor.obj Z)))
      (fun Z g ↦ E.functor.map_injective <| by
        rw [← cancel_mono (E.counit.app (TriposSet.terminalObj PF))]
        exact tF.hom_ext _ _)
  let eTerm : E.symm.functor.obj (TriposSet.terminalObj PF) ≅ TriposSet.terminalObj PB :=
    htInv.uniqueUpToIso tB
  let emb : Fin 3 → Bool :=
    fun k ↦ implicativeOfFrameUnitEquiv Bool
      (TriposSet.subobjectTerminalEquiv PB
        ((Subobject.map eTerm.hom).obj
          (subobjectMapOfEquivalence E.symm (TriposSet.terminalObj PF)
            ((TriposSet.subobjectTerminalEquiv PF).symm
              ((implicativeOfFrameUnitEquiv (Fin 3)).symm k)))))
  have hemb : Function.Injective emb :=
    (implicativeOfFrameUnitEquiv Bool).injective.comp <|
      (TriposSet.subobjectTerminalEquiv PB).injective.comp <|
        (Subobject.map_obj_injective eTerm.hom).comp <|
          (subobjectMapOfEquivalence_injective E.symm (TriposSet.terminalObj PF)).comp <|
            (TriposSet.subobjectTerminalEquiv PF).symm.injective.comp
              (implicativeOfFrameUnitEquiv (Fin 3)).symm.injective
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card Bool :=
    Fintype.card_le_of_injective emb hemb
  exact absurd hcard (by decide)

end TriposEquivalenceAndSeparation

end CategoryTheory
