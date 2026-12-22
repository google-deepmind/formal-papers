/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Finset.Basic
import Mathlib.Order.Setoid.Basic

/-!
# Multi-Agent S5 Epistemic Kripke Structures, Bisimulations, and Epistemic Logic

Let `A` be a type of agents and `P` a type of propositional atoms. A multi-agent **epistemic Kripke
structure** `M = (S, ~, V)` over state type `S` equips each agent `a : A` with an
indistinguishability `Setoid S` (`M.Rel a : S → S → Prop`) and each atom `p : P` with a valuation
`M.val p : Set S`.

This module develops multi-agent S5 epistemic Kripke structures, submodel restrictions,
`Q`-restricted and full bisimulations, bounded `n`-bisimulations, and the syntax and
Hennessy–Milner invariance theory of multi-agent epistemic logic, proved unconditionally under
standard Lean axioms:

1. **Kripke operations**: submodel restriction `EpistemicKripke.restrict` to an arbitrary state
   subset `T : Set S`, atom pullback `EpistemicKripke.comapVal`, and the one-world structure
   `EpistemicKripke.singleton`.
2. **Bisimulations and `n`-bisimulations**: `Q`-restricted bisimulations (`IsQBisimulation`,
   `QBisimilar`), full bisimulations (`IsBisimulation`, `Bisimilar`), and bounded `n`-bisimulations
   (`IsQNBisimulation`, `QNBisimilar`, `NBisimilar`), together with reflexivity, symmetry,
   transitivity, atom-set and depth monotonicity, and preservation of bisimilarity under agreement
   submodel restrictions.
3. **Multi-agent epistemic logic**: formulas `EpistemicFormula A P`, truth evaluation
   `EpistemicKripke.SatisfiesEl`, modal depth `EpistemicFormula.modalDepth`, and invariance of
   epistemic satisfaction under `Q`-bisimilarity (`QBisimilar.satisfiesEl_iff`) and bounded
   `Q`-`n`-bisimilarity (`QNBisimilar.satisfiesEl_iff`).

## Main definitions

* `PaperLib.EpistemicKripke`: multi-agent S5 Kripke structure with `Setoid` accessibility relations
  and propositional valuations.
* `PaperLib.EpistemicKripke.restrict`: submodel restriction to `T : Set S`.
* `PaperLib.EpistemicKripke.comapVal`: valuation pullback along `f : P → Q`.
* `PaperLib.EpistemicKripke.singleton`: single-world epistemic Kripke structure on `PUnit`.
* `PaperLib.EpistemicKripke.IsQBisimulation`, `PaperLib.EpistemicKripke.IsBisimulation`,
  `PaperLib.EpistemicKripke.QBisimilar`, `PaperLib.EpistemicKripke.Bisimilar`: `Q`-restricted and
  full bisimulations and pointed bisimilarity across arbitrary state universes.
* `PaperLib.EpistemicKripke.IsQNBisimulation`, `PaperLib.EpistemicKripke.QNBisimilar`,
  `PaperLib.EpistemicKripke.NBisimilar`: bounded `Q`-`n`-bisimulations and `n`-bisimilarity.
* `PaperLib.EpistemicFormula`, `PaperLib.EpistemicKripke.SatisfiesEl`: multi-agent epistemic logic
  formulas and satisfaction relation.

## Main results

* `PaperLib.EpistemicKripke.QBisimilar.refl`, `PaperLib.EpistemicKripke.QBisimilar.symm`,
  `PaperLib.EpistemicKripke.QBisimilar.trans`: equivalence-relation properties of `Q`-bisimilarity.
* `PaperLib.EpistemicKripke.bisimilar_restrict_of_agree`: bisimilarity lifts to submodel
  restrictions whose defining subsets agree across related worlds.
* `PaperLib.EpistemicKripke.QBisimilar.satisfiesEl_iff`,
  `PaperLib.EpistemicKripke.Bisimilar.satisfiesEl_iff`: `Q`-bisimulation and full bisimulation
  invariance of multi-agent epistemic logic.
* `PaperLib.EpistemicKripke.QNBisimilar.satisfiesEl_iff`,
  `PaperLib.EpistemicKripke.NBisimilar.satisfiesEl_iff`: `n`-bisimulation invariance of multi-agent
  epistemic formulas of modal depth at most `n`.

## References

* [R. Fagin, J. Y. Halpern, Y. Moses, and M. Y. Vardi, *Reasoning About Knowledge*][fagin1995]
  (1995), MIT Press, Cambridge, MA, Ch. 2–3, ISBN 978-0-262-06162-9.
* [H. van Ditmarsch, W. van der Hoek, and B. Kooi, *Dynamic Epistemic Logic*][vanditmarsch2007]
  (2007), Synthese Library, Vol. 337, Springer, Dordrecht, Ch. 2 & Ch. 4,
  doi:10.1007/978-1-4020-5839-4.
* Hans van Ditmarsch, Tim French, *Quantifying over Boolean announcements*, arXiv:1712.05310
  (2017) (source licensed under CC BY 4.0).

## Tags

epistemic logic, Kripke structure, S5 modal logic, bisimulation, n-bisimulation, submodel
-/

public section

namespace PaperLib

universe u v w w₁ w₂ w₃

/-- A multi-agent S5 epistemic Kripke structure `M = (S, ~, V)` over agent type `A`, atom type `P`,
and state type `S`, equipping each agent `a : A` with an indistinguishability `Setoid S` and each
atom `p : P` with a valuation `val p : Set S`. -/
structure EpistemicKripke (A : Type u) (P : Type v) (S : Type w) where
  /-- Indistinguishability equivalence relation (`Setoid S`) for each agent `a : A`. -/
  setoid : A → Setoid S
  /-- Propositional valuation `V : P → Set S`. -/
  val : P → Set S

namespace EpistemicKripke

section Basic

variable {A : Type u} {P : Type v} {S : Type w}

/-- Accessibility relation `s ~_a t` for agent `a : A` in `M`. -/
@[expose]
def Rel (M : EpistemicKripke A P S) (a : A) (s t : S) : Prop :=
  (M.setoid a).r s t

/-- Constructor building an `EpistemicKripke` structure from explicit equivalence relations. -/
@[expose]
def ofEquiv (rel : A → S → S → Prop) (hequiv : ∀ a, Equivalence (rel a)) (val : P → Set S) :
    EpistemicKripke A P S where
  setoid a := ⟨rel a, hequiv a⟩
  val := val

@[simp]
lemma ofEquiv_rel (rel : A → S → S → Prop) (hequiv : ∀ a, Equivalence (rel a)) (val : P → Set S)
    (a : A) (s t : S) :
    (ofEquiv rel hequiv val).Rel a s t ↔ rel a s t := by rfl

@[simp]
lemma ofEquiv_val (rel : A → S → S → Prop) (hequiv : ∀ a, Equivalence (rel a)) (val : P → Set S)
    (p : P) :
    (ofEquiv rel hequiv val).val p = val p := by rfl

/-- Extensionality for `EpistemicKripke`: two structures are equal when they have the same agent
accessibility relations and atom valuations. -/
@[ext]
lemma ext {M₁ M₂ : EpistemicKripke A P S}
    (hrel : ∀ a s t, M₁.Rel a s t ↔ M₂.Rel a s t)
    (hval : ∀ p, M₁.val p = M₂.val p) : M₁ = M₂ := by
  cases M₁ with
  | mk setoid₁ val₁ =>
    cases M₂ with
    | mk setoid₂ val₂ =>
      congr
      · funext a
        exact Setoid.ext (hrel a)
      · funext p
        exact hval p

instance instInhabited : Inhabited (EpistemicKripke A P S) :=
  ⟨ofEquiv (fun _ ↦ Eq) (fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩)
    (fun _ ↦ ∅)⟩

/-- Equivalence proof for `M.Rel a`. -/
lemma equiv_rel (M : EpistemicKripke A P S) (a : A) : Equivalence (M.Rel a) :=
  (M.setoid a).iseqv

/-- Reflexivity of `M.Rel a`. -/
lemma rel_refl (M : EpistemicKripke A P S) (a : A) (s : S) : M.Rel a s s :=
  (M.setoid a).iseqv.refl s

/-- Symmetry of `M.Rel a`. -/
lemma rel_symm (M : EpistemicKripke A P S) {a : A} {s t : S} (h : M.Rel a s t) : M.Rel a t s :=
  (M.setoid a).iseqv.symm h

/-- Transitivity of `M.Rel a`. -/
lemma rel_trans (M : EpistemicKripke A P S) {a : A} {s t r : S}
    (h₁ : M.Rel a s t) (h₂ : M.Rel a t r) : M.Rel a s r :=
  (M.setoid a).iseqv.trans h₁ h₂

/-- Restrict an epistemic Kripke structure `M` to a subset `T : Set S` of states. -/
@[expose]
def restrict (M : EpistemicKripke A P S) (T : Set S) : EpistemicKripke A P T :=
  ofEquiv (fun a s t ↦ M.Rel a s.val t.val)
    (fun a ↦ ⟨fun s ↦ M.rel_refl a s.val, fun h ↦ M.rel_symm h, fun h₁ h₂ ↦ M.rel_trans h₁ h₂⟩)
    (fun p ↦ {s : T | s.val ∈ M.val p})

@[simp]
lemma restrict_rel (M : EpistemicKripke A P S) (T : Set S) (a : A) (s t : T) :
    (M.restrict T).Rel a s t ↔ M.Rel a s.val t.val := by rfl

@[simp]
lemma restrict_val (M : EpistemicKripke A P S) (T : Set S) (p : P) (s : T) :
    s ∈ (M.restrict T).val p ↔ s.val ∈ M.val p := by rfl

/-- Pull back the valuation of an epistemic Kripke structure along an atom map `f : P → Q`. -/
@[expose]
def comapVal {Q : Type*} (M : EpistemicKripke A Q S) (f : P → Q) : EpistemicKripke A P S where
  setoid := M.setoid
  val p := M.val (f p)

@[simp]
lemma comapVal_rel {Q : Type*} (M : EpistemicKripke A Q S) (f : P → Q) (a : A) (s t : S) :
    (M.comapVal f).Rel a s t ↔ M.Rel a s t := by rfl

@[simp]
lemma comapVal_val {Q : Type*} (M : EpistemicKripke A Q S) (f : P → Q) (p : P) :
    (M.comapVal f).val p = M.val (f p) := by rfl

/-- Valuation pullback commutes definitionally with submodel restriction. -/
lemma comapVal_restrict {Q : Type*} (M : EpistemicKripke A Q S) (f : P → Q) (T : Set S) :
    (M.restrict T).comapVal f = (M.comapVal f).restrict T := by rfl

/-- Singleton epistemic Kripke structure on `PUnit` with universal accessibility and valuation
`v`. -/
@[expose]
def singleton (v : P → Prop) : EpistemicKripke A P PUnit :=
  ofEquiv (fun _ _ _ ↦ True)
    (fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩)
    (fun p ↦ Set.ofPred fun _ ↦ v p)

@[simp]
lemma singleton_rel (v : P → Prop) (a : A) (s t : PUnit) :
    (singleton (A := A) v).Rel a s t := by trivial

@[simp]
lemma singleton_val (v : P → Prop) (p : P) (s : PUnit) :
    s ∈ (singleton (A := A) v).val p ↔ v p := by rfl

end Basic

section Bisimulation

variable {A : Type u} {P : Type v}

/-- A `Q`-restricted bisimulation between epistemic Kripke structures `M` and `N`. -/
structure IsQBisimulation {S : Type w₁} {S' : Type w₂}
    (Q : Set P) (M : EpistemicKripke A P S) (N : EpistemicKripke A P S')
    (R : S → S' → Prop) : Prop where
  /-- The bisimulation relation is nonempty. -/
  nonempty : ∃ s s', R s s'
  /-- Related states agree on all atoms in `Q`. -/
  atoms : ∀ ⦃s s'⦄, R s s' → ∀ p ∈ Q, s ∈ M.val p ↔ s' ∈ N.val p
  /-- Forth condition for every agent `a : A`. -/
  forth : ∀ ⦃s s'⦄, R s s' → ∀ a t, M.Rel a s t → ∃ t', N.Rel a s' t' ∧ R t t'
  /-- Back condition for every agent `a : A`. -/
  back : ∀ ⦃s s'⦄, R s s' → ∀ a t', N.Rel a s' t' → ∃ t, M.Rel a s t ∧ R t t'

/-- A full bisimulation between `M` and `N`, i.e., a `Set.univ`-bisimulation. -/
@[expose]
def IsBisimulation {S : Type w₁} {S' : Type w₂}
    (M : EpistemicKripke A P S) (N : EpistemicKripke A P S') (R : S → S' → Prop) : Prop :=
  IsQBisimulation Set.univ M N R

/-- `Q`-restricted bisimilarity `M_s ↔_Q N_{s'}` between pointed epistemic Kripke structures. -/
@[expose]
def QBisimilar {S : Type w₁} {S' : Type w₂}
    (Q : Set P) (M : EpistemicKripke A P S) (s : S) (N : EpistemicKripke A P S') (s' : S') : Prop :=
  ∃ R : S → S' → Prop, IsQBisimulation Q M N R ∧ R s s'

/-- Full bisimilarity `M_s ↔ N_{s'}` between pointed epistemic Kripke structures. -/
@[expose]
def Bisimilar {S : Type w₁} {S' : Type w₂}
    (M : EpistemicKripke A P S) (s : S) (N : EpistemicKripke A P S') (s' : S') : Prop :=
  QBisimilar Set.univ M s N s'

/-- Characterization of `IsBisimulation` as `IsQBisimulation Set.univ`. -/
lemma isBisimulation_iff {S : Type w₁} {S' : Type w₂}
    (M : EpistemicKripke A P S) (N : EpistemicKripke A P S') (R : S → S' → Prop) :
    IsBisimulation M N R ↔ IsQBisimulation Set.univ M N R := by rfl

/-- Characterization of `Bisimilar` as `QBisimilar Set.univ`. -/
lemma bisimilar_iff_qBisimilar_univ {S : Type w₁} {S' : Type w₂}
    (M : EpistemicKripke A P S) (s : S) (N : EpistemicKripke A P S') (s' : S') :
    Bisimilar M s N s' ↔ QBisimilar Set.univ M s N s' := by rfl

/-- Antitone monotonicity of `IsQBisimulation` in the restricted atom set `Q`. -/
lemma IsQBisimulation.mono {S : Type w₁} {S' : Type w₂} {Q₁ Q₂ : Set P}
    {M : EpistemicKripke A P S} {N : EpistemicKripke A P S'} {R : S → S' → Prop}
    (hQ : Q₁ ⊆ Q₂) (hR : IsQBisimulation Q₂ M N R) : IsQBisimulation Q₁ M N R :=
  ⟨hR.nonempty, fun _ _ hr p hp ↦ hR.atoms hr p (hQ hp), hR.forth, hR.back⟩

/-- Antitone monotonicity of `QBisimilar` in `Q`. -/
lemma QBisimilar.mono {S : Type w₁} {S' : Type w₂} {Q₁ Q₂ : Set P}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'}
    (hQ : Q₁ ⊆ Q₂) : QBisimilar Q₂ M s N s' → QBisimilar Q₁ M s N s' :=
  fun ⟨R, hR, hrs⟩ ↦ ⟨R, hR.mono hQ, hrs⟩

/-- Reflexivity of `QBisimilar`. -/
lemma QBisimilar.refl {S : Type w₁} (Q : Set P) (M : EpistemicKripke A P S) (s : S) :
    QBisimilar Q M s M s :=
  ⟨Eq, ⟨⟨s, s, rfl⟩, fun _ _ h _ _ ↦ h ▸ Iff.rfl, fun _ _ h _ t ht ↦ ⟨t, h ▸ ht, rfl⟩,
    fun _ _ h _ t ht ↦ ⟨t, h.symm ▸ ht, rfl⟩⟩, rfl⟩

/-- Symmetry of `QBisimilar`. -/
lemma QBisimilar.symm {S : Type w₁} {S' : Type w₂} {Q : Set P}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'} :
    QBisimilar Q M s N s' → QBisimilar Q N s' M s :=
  fun ⟨R, hR, hrs⟩ ↦ ⟨fun x y ↦ R y x, ⟨⟨s', s, hrs⟩, fun _ _ hr p hp ↦ (hR.atoms hr p hp).symm,
    fun _ _ hr a t ht ↦ hR.back hr a t ht, fun _ _ hr a t ht ↦ hR.forth hr a t ht⟩, hrs⟩

/-- Transitivity of `QBisimilar`. -/
lemma QBisimilar.trans {S₁ : Type w₁} {S₂ : Type w₂} {S₃ : Type w₃} {Q : Set P}
    {M₁ : EpistemicKripke A P S₁} {s₁ : S₁} {M₂ : EpistemicKripke A P S₂} {s₂ : S₂}
    {M₃ : EpistemicKripke A P S₃} {s₃ : S₃} :
    QBisimilar Q M₁ s₁ M₂ s₂ → QBisimilar Q M₂ s₂ M₃ s₃ → QBisimilar Q M₁ s₁ M₃ s₃ := by
  rintro ⟨R₁, hR₁, hr₁⟩ ⟨R₂, hR₂, hr₂⟩
  refine ⟨fun x z ↦ ∃ y, R₁ x y ∧ R₂ y z, ⟨⟨s₁, s₃, s₂, hr₁, hr₂⟩, ?_, ?_, ?_⟩, ⟨s₂, hr₁, hr₂⟩⟩
  · rintro _ _ ⟨y, hxy, hyz⟩ p hp
    exact (hR₁.atoms hxy p hp).trans (hR₂.atoms hyz p hp)
  · rintro _ _ ⟨y, hxy, hyz⟩ a x' hxx'
    rcases hR₁.forth hxy a x' hxx' with ⟨y', hyy', hx'y'⟩
    rcases hR₂.forth hyz a y' hyy' with ⟨z', hzz', hy'z'⟩
    exact ⟨z', hzz', y', hx'y', hy'z'⟩
  · rintro _ _ ⟨y, hxy, hyz⟩ a z' hzz'
    rcases hR₂.back hyz a z' hzz' with ⟨y', hyy', hy'z'⟩
    rcases hR₁.back hxy a y' hyy' with ⟨x', hxx', hx'y'⟩
    exact ⟨x', hxx', y', hx'y', hy'z'⟩

/-- Reflexivity of `Bisimilar`. -/
lemma Bisimilar.refl {S : Type w₁} (M : EpistemicKripke A P S) (s : S) : Bisimilar M s M s :=
  QBisimilar.refl Set.univ M s

/-- Symmetry of `Bisimilar`. -/
lemma Bisimilar.symm {S : Type w₁} {S' : Type w₂}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'} :
    Bisimilar M s N s' → Bisimilar N s' M s := QBisimilar.symm

/-- Transitivity of `Bisimilar`. -/
lemma Bisimilar.trans {S₁ : Type w₁} {S₂ : Type w₂} {S₃ : Type w₃}
    {M₁ : EpistemicKripke A P S₁} {s₁ : S₁} {M₂ : EpistemicKripke A P S₂} {s₂ : S₂}
    {M₃ : EpistemicKripke A P S₃} {s₃ : S₃} :
    Bisimilar M₁ s₁ M₂ s₂ → Bisimilar M₂ s₂ M₃ s₃ → Bisimilar M₁ s₁ M₃ s₃ := QBisimilar.trans

/-- A `Q`-bisimulation `R` whose related states agree on membership in `T` and `T'` restricts to a
`Q`-bisimulation between `M.restrict T` and `N.restrict T'`. -/
lemma qBisimilar_restrict_of_agree {S : Type w₁} {S' : Type w₂} {Q : Set P}
    {M : EpistemicKripke A P S} {N : EpistemicKripke A P S'} {T : Set S} {T' : Set S'}
    {R : S → S' → Prop} (hR : IsQBisimulation Q M N R)
    (hagree : ∀ ⦃t t'⦄, R t t' → (t ∈ T ↔ t' ∈ T'))
    {s : S} {s' : S'} (hrs : R s s') (hs : s ∈ T) (hs' : s' ∈ T') :
    QBisimilar Q (M.restrict T) ⟨s, hs⟩ (N.restrict T') ⟨s', hs'⟩ :=
  ⟨fun x y ↦ R x.val y.val, ⟨⟨⟨s, hs⟩, ⟨s', hs'⟩, hrs⟩, fun _ _ hxy p hp ↦ hR.atoms hxy p hp,
    fun _ _ hxy a t ht ↦ let ⟨t', ht', htt'⟩ := hR.forth hxy a t.val ht
      ⟨⟨t', (hagree htt').mp t.property⟩, ht', htt'⟩,
    fun _ _ hxy a t' ht' ↦ let ⟨t, ht, htt'⟩ := hR.back hxy a t'.val ht'
      ⟨⟨t, (hagree htt').mpr t'.property⟩, ht, htt'⟩⟩, hrs⟩

/-- Full bisimulation version of `qBisimilar_restrict_of_agree`. -/
lemma bisimilar_restrict_of_agree {S : Type w₁} {S' : Type w₂}
    {M : EpistemicKripke A P S} {N : EpistemicKripke A P S'} {T : Set S} {T' : Set S'}
    {R : S → S' → Prop} (hR : IsBisimulation M N R)
    (hagree : ∀ ⦃t t'⦄, R t t' → (t ∈ T ↔ t' ∈ T'))
    {s : S} {s' : S'} (hrs : R s s') (hs : s ∈ T) (hs' : s' ∈ T') :
    Bisimilar (M.restrict T) ⟨s, hs⟩ (N.restrict T') ⟨s', hs'⟩ :=
  qBisimilar_restrict_of_agree hR hagree hrs hs hs'

/-- `Q`-restricted `n`-bisimulation between pointed epistemic Kripke structures. -/
@[expose, simp]
def IsQNBisimulation {S : Type w₁} {S' : Type w₂}
    (Q : Set P) (M : EpistemicKripke A P S) (N : EpistemicKripke A P S')
    (R : S → S' → Prop) : ℕ → S → S' → Prop
  | 0, s, s' => R s s' ∧ ∀ p ∈ Q, s ∈ M.val p ↔ s' ∈ N.val p
  | n + 1, s, s' =>
      R s s' ∧ (∀ p ∈ Q, s ∈ M.val p ↔ s' ∈ N.val p) ∧
      (∀ a t, M.Rel a s t → ∃ t', N.Rel a s' t' ∧ IsQNBisimulation Q M N R n t t') ∧
      (∀ a t', N.Rel a s' t' → ∃ t, M.Rel a s t ∧ IsQNBisimulation Q M N R n t t')

/-- `Q`-restricted `n`-bisimilarity `M_s ↔_Q^n N_{s'}`. -/
@[expose]
def QNBisimilar {S : Type w₁} {S' : Type w₂}
    (Q : Set P) (n : ℕ) (M : EpistemicKripke A P S) (s : S)
    (N : EpistemicKripke A P S') (s' : S') : Prop :=
  ∃ R : S → S' → Prop, IsQNBisimulation Q M N R n s s'

/-- Full `n`-bisimilarity `M_s ↔^n N_{s'}`. -/
@[expose]
def NBisimilar {S : Type w₁} {S' : Type w₂}
    (n : ℕ) (M : EpistemicKripke A P S) (s : S) (N : EpistemicKripke A P S') (s' : S') : Prop :=
  QNBisimilar Set.univ n M s N s'

/-- `IsQNBisimulation` implies agreement on `Q`-atoms. -/
lemma IsQNBisimulation.atoms {S : Type w₁} {S' : Type w₂} {Q : Set P}
    {M : EpistemicKripke A P S} {N : EpistemicKripke A P S'} {R : S → S' → Prop}
    {n : ℕ} {s : S} {s' : S'} (h : IsQNBisimulation Q M N R n s s') :
    ∀ p ∈ Q, s ∈ M.val p ↔ s' ∈ N.val p := by
  cases n
  exacts [h.2, h.2.1]

/-- `IsQNBisimulation` implies membership in the underlying relation `R`. -/
lemma IsQNBisimulation.rel_mem {S : Type w₁} {S' : Type w₂} {Q : Set P}
    {M : EpistemicKripke A P S} {N : EpistemicKripke A P S'} {R : S → S' → Prop}
    {n : ℕ} {s : S} {s' : S'} (h : IsQNBisimulation Q M N R n s s') : R s s' := by
  cases n <;> exact h.1

/-- Symmetry of `IsQNBisimulation`. -/
lemma IsQNBisimulation.symm {S : Type w₁} {S' : Type w₂} {Q : Set P}
    {M : EpistemicKripke A P S} {N : EpistemicKripke A P S'} {R : S → S' → Prop}
    {n : ℕ} {s : S} {s' : S'} (h : IsQNBisimulation Q M N R n s s') :
    IsQNBisimulation Q N M (fun x y ↦ R y x) n s' s := by
  induction n generalizing s s' with
  | zero => exact ⟨h.1, fun p hp ↦ (h.2 p hp).symm⟩
  | succ n ih =>
    refine ⟨h.1, fun p hp ↦ (h.2.1 p hp).symm, fun a t' ht' ↦ ?_, fun a t ht ↦ ?_⟩
    · rcases h.2.2.2 a t' ht' with ⟨t, ht, hrec⟩
      exact ⟨t, ht, ih hrec⟩
    · rcases h.2.2.1 a t ht with ⟨t', ht', hrec⟩
      exact ⟨t', ht', ih hrec⟩

/-- Antitone monotonicity of `IsQNBisimulation` in `Q`. -/
lemma IsQNBisimulation.mono {S : Type w₁} {S' : Type w₂} {Q₁ Q₂ : Set P}
    {M : EpistemicKripke A P S} {N : EpistemicKripke A P S'} {R : S → S' → Prop}
    (hQ : Q₁ ⊆ Q₂) {n : ℕ} {s : S} {s' : S'}
    (h : IsQNBisimulation Q₂ M N R n s s') : IsQNBisimulation Q₁ M N R n s s' := by
  induction n generalizing s s' with
  | zero => exact ⟨h.1, fun p hp ↦ h.2 p (hQ hp)⟩
  | succ n ih =>
    refine ⟨h.1, fun p hp ↦ h.2.1 p (hQ hp), fun a t ht ↦ ?_, fun a t' ht' ↦ ?_⟩
    · rcases h.2.2.1 a t ht with ⟨t', ht', hrec⟩
      exact ⟨t', ht', ih hrec⟩
    · rcases h.2.2.2 a t' ht' with ⟨t, ht, hrec⟩
      exact ⟨t, ht, ih hrec⟩

/-- Downward monotonicity of `IsQNBisimulation` in the depth `n`. -/
lemma IsQNBisimulation.of_le {S : Type w₁} {S' : Type w₂} {Q : Set P}
    {M : EpistemicKripke A P S} {N : EpistemicKripke A P S'} {R : S → S' → Prop}
    {m n : ℕ} (hmn : m ≤ n) {s : S} {s' : S'}
    (h : IsQNBisimulation Q M N R n s s') : IsQNBisimulation Q M N R m s s' := by
  induction m generalizing n s s' with
  | zero => exact ⟨h.rel_mem, h.atoms⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hmn' := Nat.le_of_succ_le_succ hmn
      refine ⟨h.1, h.2.1, fun a t ht ↦ ?_, fun a t' ht' ↦ ?_⟩
      · rcases h.2.2.1 a t ht with ⟨t', ht', hrec⟩
        exact ⟨t', ht', ih hmn' hrec⟩
      · rcases h.2.2.2 a t' ht' with ⟨t, ht, hrec⟩
        exact ⟨t, ht, ih hmn' hrec⟩

/-- Every `Q`-bisimulation is a `Q`-`n`-bisimulation for all `n`. -/
lemma IsQBisimulation.to_isQNBisimulation {S : Type w₁} {S' : Type w₂} {Q : Set P}
    {M : EpistemicKripke A P S} {N : EpistemicKripke A P S'} {R : S → S' → Prop}
    (hR : IsQBisimulation Q M N R) (n : ℕ) {s : S} {s' : S'} (hrs : R s s') :
    IsQNBisimulation Q M N R n s s' := by
  induction n generalizing s s' with
  | zero => exact ⟨hrs, hR.atoms hrs⟩
  | succ n ih =>
    refine ⟨hrs, hR.atoms hrs, fun a t ht ↦ ?_, fun a t' ht' ↦ ?_⟩
    · rcases hR.forth hrs a t ht with ⟨t', ht', htt'⟩
      exact ⟨t', ht', ih htt'⟩
    · rcases hR.back hrs a t' ht' with ⟨t, ht, htt'⟩
      exact ⟨t, ht, ih htt'⟩

/-- `Q`-bisimilarity implies `Q`-`n`-bisimilarity for every `n`. -/
lemma QBisimilar.to_qNBisimilar {S : Type w₁} {S' : Type w₂} {Q : Set P}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'}
    (h : QBisimilar Q M s N s') (n : ℕ) : QNBisimilar Q n M s N s' :=
  let ⟨R, hR, hrs⟩ := h
  ⟨R, hR.to_isQNBisimulation n hrs⟩

/-- Full bisimilarity implies `n`-bisimilarity for every `n`. -/
lemma Bisimilar.to_nBisimilar {S : Type w₁} {S' : Type w₂}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'}
    (h : Bisimilar M s N s') (n : ℕ) : NBisimilar n M s N s' :=
  QBisimilar.to_qNBisimilar h n

/-- Reflexivity of `QNBisimilar`. -/
lemma QNBisimilar.refl {S : Type w₁} (Q : Set P) (n : ℕ) (M : EpistemicKripke A P S) (s : S) :
    QNBisimilar Q n M s M s :=
  (QBisimilar.refl Q M s).to_qNBisimilar n

/-- Symmetry of `QNBisimilar`. -/
lemma QNBisimilar.symm {S : Type w₁} {S' : Type w₂} {Q : Set P} {n : ℕ}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'} :
    QNBisimilar Q n M s N s' → QNBisimilar Q n N s' M s :=
  fun ⟨_, hR⟩ ↦ ⟨_, hR.symm⟩

/-- Antitone monotonicity of `QNBisimilar` in `Q`. -/
lemma QNBisimilar.mono {S : Type w₁} {S' : Type w₂} {Q₁ Q₂ : Set P} {n : ℕ}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'} (hQ : Q₁ ⊆ Q₂) :
    QNBisimilar Q₂ n M s N s' → QNBisimilar Q₁ n M s N s' :=
  fun ⟨R, hR⟩ ↦ ⟨R, hR.mono hQ⟩

/-- Downward monotonicity of `QNBisimilar` in `n`. -/
lemma QNBisimilar.of_le {S : Type w₁} {S' : Type w₂} {Q : Set P} {m n : ℕ}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'} (hmn : m ≤ n) :
    QNBisimilar Q n M s N s' → QNBisimilar Q m M s N s' :=
  fun ⟨R, hR⟩ ↦ ⟨R, hR.of_le hmn⟩

/-- Reflexivity of `NBisimilar`. -/
lemma NBisimilar.refl {S : Type w₁} (n : ℕ) (M : EpistemicKripke A P S) (s : S) :
    NBisimilar n M s M s :=
  QNBisimilar.refl Set.univ n M s

/-- Symmetry of `NBisimilar`. -/
lemma NBisimilar.symm {S : Type w₁} {S' : Type w₂} {n : ℕ}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'} :
    NBisimilar n M s N s' → NBisimilar n N s' M s :=
  QNBisimilar.symm

/-- Downward monotonicity of `NBisimilar` in `n`. -/
lemma NBisimilar.of_le {S : Type w₁} {S' : Type w₂} {m n : ℕ}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'} (hmn : m ≤ n) :
    NBisimilar n M s N s' → NBisimilar m M s N s' :=
  QNBisimilar.of_le hmn

end Bisimulation

end EpistemicKripke

/-- Formulas of multi-agent epistemic logic over agent type `A` and atom type `P`. -/
inductive EpistemicFormula (A : Type u) (P : Type v) : Type (max u v)
  | atom (p : P)
  | neg (φ : EpistemicFormula A P)
  | and (φ ψ : EpistemicFormula A P)
  | know (a : A) (φ : EpistemicFormula A P)
  deriving DecidableEq

namespace EpistemicFormula

variable {A : Type u} {P : Type v}

instance instInhabited [Inhabited P] : Inhabited (EpistemicFormula A P) :=
  ⟨.atom default⟩

/-- Material implication `φ → ψ` on epistemic formulas, defined as `¬(φ ∧ ¬ψ)`. -/
@[expose]
def imp (φ ψ : EpistemicFormula A P) : EpistemicFormula A P :=
  (φ.and ψ.neg).neg

/-- Disjunction `φ ∨ ψ` on epistemic formulas, defined as `¬(¬φ ∧ ¬ψ)`. -/
@[expose]
def or (φ ψ : EpistemicFormula A P) : EpistemicFormula A P :=
  (φ.neg.and ψ.neg).neg

/-- Biconditional `φ ↔ ψ` on epistemic formulas. -/
@[expose]
def iff (φ ψ : EpistemicFormula A P) : EpistemicFormula A P :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Dual epistemic possibility modality `K̂_a φ`, defined as `¬K_a ¬φ`. -/
@[expose]
def hatK (a : A) (φ : EpistemicFormula A P) : EpistemicFormula A P :=
  (know a φ.neg).neg

/-- Set of propositional variables occurring in an epistemic formula. -/
@[expose, simp]
def varSet : EpistemicFormula A P → Set P
  | .atom p => {p}
  | .neg φ => φ.varSet
  | .and φ ψ => φ.varSet ∪ ψ.varSet
  | .know _ φ => φ.varSet

/-- Finite set of propositional variables occurring in an epistemic formula. -/
@[expose, simp]
def vars [DecidableEq P] : EpistemicFormula A P → Finset P
  | .atom p => {p}
  | .neg φ => φ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars
  | .know _ φ => φ.vars

/-- Modal depth `d(φ)` of an epistemic formula. -/
@[expose, simp]
def modalDepth : EpistemicFormula A P → ℕ
  | .atom _ => 0
  | .neg φ => φ.modalDepth
  | .and φ ψ => max φ.modalDepth ψ.modalDepth
  | .know _ φ => φ.modalDepth + 1

@[simp]
lemma varSet_imp (φ ψ : EpistemicFormula A P) : (φ.imp ψ).varSet = φ.varSet ∪ ψ.varSet := by rfl

@[simp]
lemma varSet_or (φ ψ : EpistemicFormula A P) : (φ.or ψ).varSet = φ.varSet ∪ ψ.varSet := by rfl

@[simp]
lemma varSet_hatK (a : A) (φ : EpistemicFormula A P) : (hatK a φ).varSet = φ.varSet := by rfl

@[simp]
lemma modalDepth_imp (φ ψ : EpistemicFormula A P) :
    (φ.imp ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by rfl

@[simp]
lemma modalDepth_or (φ ψ : EpistemicFormula A P) :
    (φ.or ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by rfl

@[simp]
lemma modalDepth_hatK (a : A) (φ : EpistemicFormula A P) :
    (hatK a φ).modalDepth = φ.modalDepth + 1 := by rfl

/-- Membership in `vars` agrees with membership in `varSet`. -/
lemma mem_vars_iff_mem_varSet [DecidableEq P] (φ : EpistemicFormula A P) (p : P) :
    p ∈ φ.vars ↔ p ∈ φ.varSet := by
  induction φ <;> simp_all

end EpistemicFormula

namespace EpistemicKripke

section EpistemicSemantics

variable {A : Type u} {P : Type v} {S : Type w}

/-- Truth evaluation `M_s ⊨ φ` of a multi-agent epistemic formula `φ` at world `s` of `M`. -/
@[expose, simp]
def SatisfiesEl (M : EpistemicKripke A P S) (s : S) : EpistemicFormula A P → Prop
  | .atom p => s ∈ M.val p
  | .neg φ => ¬ M.SatisfiesEl s φ
  | .and φ ψ => M.SatisfiesEl s φ ∧ M.SatisfiesEl s ψ
  | .know a φ => ∀ t, M.Rel a s t → M.SatisfiesEl t φ

@[simp]
lemma satisfiesEl_imp (M : EpistemicKripke A P S) (s : S) (φ ψ : EpistemicFormula A P) :
    M.SatisfiesEl s (φ.imp ψ) ↔ (M.SatisfiesEl s φ → M.SatisfiesEl s ψ) := by
  simp [EpistemicFormula.imp]

@[simp]
lemma satisfiesEl_or (M : EpistemicKripke A P S) (s : S) (φ ψ : EpistemicFormula A P) :
    M.SatisfiesEl s (φ.or ψ) ↔ M.SatisfiesEl s φ ∨ M.SatisfiesEl s ψ := by
  simp only [EpistemicFormula.or, SatisfiesEl]
  tauto

@[simp]
lemma satisfiesEl_iff (M : EpistemicKripke A P S) (s : S) (φ ψ : EpistemicFormula A P) :
    M.SatisfiesEl s (φ.iff ψ) ↔ (M.SatisfiesEl s φ ↔ M.SatisfiesEl s ψ) := by
  simp [EpistemicFormula.iff, iff_iff_implies_and_implies]

@[simp]
lemma satisfiesEl_hatK (M : EpistemicKripke A P S) (s : S) (a : A) (φ : EpistemicFormula A P) :
    M.SatisfiesEl s (.hatK a φ) ↔ ∃ t, M.Rel a s t ∧ M.SatisfiesEl t φ := by
  simp [EpistemicFormula.hatK]

/-- `Q`-restricted bisimilarity preserves truth of all epistemic formulas whose occurring atoms
lie in `Q`. -/
theorem QBisimilar.satisfiesEl_iff {S' : Type w₂} {Q : Set P}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'}
    (h : QBisimilar Q M s N s') {φ : EpistemicFormula A P} (hQ : φ.varSet ⊆ Q) :
    M.SatisfiesEl s φ ↔ N.SatisfiesEl s' φ := by
  induction φ generalizing s s' with
  | atom p =>
    rcases h with ⟨R, hR, hrs⟩
    exact hR.atoms hrs p (hQ (Set.mem_singleton p))
  | neg _ ih =>
    simp only [SatisfiesEl]
    exact not_congr (ih h hQ)
  | and _ _ ih₁ ih₂ =>
    simp only [EpistemicFormula.varSet, Set.union_subset_iff] at hQ
    simp only [SatisfiesEl]
    exact and_congr (ih₁ h hQ.1) (ih₂ h hQ.2)
  | know a _ ih =>
    rcases h with ⟨R, hR, hrs⟩
    simp only [SatisfiesEl]
    refine ⟨fun hM t' ht' ↦ ?_, fun hN t ht ↦ ?_⟩
    · rcases hR.back hrs a t' ht' with ⟨t, ht, htt'⟩
      exact (ih ⟨R, hR, htt'⟩ hQ).mp (hM t ht)
    · rcases hR.forth hrs a t ht with ⟨t', ht', htt'⟩
      exact (ih ⟨R, hR, htt'⟩ hQ).mpr (hN t' ht')

/-- Full bisimilarity preserves truth of all epistemic formulas across arbitrary state types. -/
theorem Bisimilar.satisfiesEl_iff {S' : Type w₂}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'}
    (h : Bisimilar M s N s') (φ : EpistemicFormula A P) :
    M.SatisfiesEl s φ ↔ N.SatisfiesEl s' φ :=
  QBisimilar.satisfiesEl_iff h (Set.subset_univ _)

/-- `Q`-restricted `n`-bisimilarity preserves truth of epistemic formulas of modal depth at most
`n` whose occurring atoms lie in `Q`. -/
theorem QNBisimilar.satisfiesEl_iff {S' : Type w₂} {Q : Set P} {n : ℕ}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'}
    (h : QNBisimilar Q n M s N s') {φ : EpistemicFormula A P}
    (hQ : φ.varSet ⊆ Q) (hd : φ.modalDepth ≤ n) :
    M.SatisfiesEl s φ ↔ N.SatisfiesEl s' φ := by
  induction φ generalizing n s s' with
  | atom p =>
    rcases h with ⟨R, hR⟩
    exact hR.atoms p (hQ (Set.mem_singleton p))
  | neg _ ih =>
    simp only [SatisfiesEl]
    exact not_congr (ih h hQ hd)
  | and _ _ ih₁ ih₂ =>
    simp only [EpistemicFormula.varSet, Set.union_subset_iff] at hQ
    simp only [EpistemicFormula.modalDepth, max_le_iff] at hd
    simp only [SatisfiesEl]
    exact and_congr (ih₁ h hQ.1 hd.1) (ih₂ h hQ.2 hd.2)
  | know a _ ih =>
    cases n with
    | zero => simp at hd
    | succ n =>
      have hd' := Nat.le_of_succ_le_succ hd
      rcases h with ⟨R, hR⟩
      simp only [SatisfiesEl]
      refine ⟨fun hM t' ht' ↦ ?_, fun hN t ht ↦ ?_⟩
      · rcases hR.2.2.2 a t' ht' with ⟨t, ht, hrec⟩
        exact (ih ⟨R, hrec⟩ hQ hd').mp (hM t ht)
      · rcases hR.2.2.1 a t ht with ⟨t', ht', hrec⟩
        exact (ih ⟨R, hrec⟩ hQ hd').mpr (hN t' ht')

/-- Full `n`-bisimilarity preserves truth of epistemic formulas of modal depth at most `n`. -/
theorem NBisimilar.satisfiesEl_iff {S' : Type w₂} {n : ℕ}
    {M : EpistemicKripke A P S} {s : S} {N : EpistemicKripke A P S'} {s' : S'}
    (h : NBisimilar n M s N s') {φ : EpistemicFormula A P} (hd : φ.modalDepth ≤ n) :
    M.SatisfiesEl s φ ↔ N.SatisfiesEl s' φ :=
  QNBisimilar.satisfiesEl_iff h (Set.subset_univ _) hd

private example :
    let M : EpistemicKripke Bool Bool Bool :=
      ofEquiv (fun a x y ↦ if a then True else x = y)
        (fun a ↦ by
          cases a
          · exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
          · exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩)
        (fun p ↦ if p then {true} else Set.univ)
    M.SatisfiesEl true (.know false (.atom true)) ∧
      ¬ M.SatisfiesEl true (.know true (.atom true)) := by
  refine ⟨fun t ht ↦ ?_, fun h ↦ ?_⟩
  · change true = t at ht
    subst ht
    simp [ofEquiv]
  · simpa [ofEquiv] using h false trivial

end EpistemicSemantics

end EpistemicKripke

end PaperLib
