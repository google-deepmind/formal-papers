module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Types
public import Mathlib.ModelTheory.Order
public import Mathlib.Order.Setoid.Basic
import Mathlib.ModelTheory.Topology.Types
import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.Encoding
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Separation
import TauCeti.ModelTheory.ModelExistence.OmittingTypes
import TauCeti.ModelTheory.BackAndForth.Countable

/-!
# Oligomorphic Automorphism Groups and the Engeler–Ryll-Nardzewski–Svenonius Theorem

This module develops automorphism orbits, oligomorphicity, $\omega$-categoricity, and the
no-algebraicity property for countable first-order structures:

1. **Automorphism orbits and invariance**: coordinatewise action of `M ≃[L] M` on tuples
   `α → M`, orbit equivalence `autOrbitSetoid`, invariant relations `IsAutInvariant`, and
   oligomorphicity `HasFinitelyManyOrbits`.
2. **Type isolation and the Engeler–Ryll-Nardzewski–Svenonius theorem**: equivalence between
   `IsOmegaCategorical`, finiteness of complete $n$-type spaces `(L.completeTheory M).CompleteType`,
   first-order $\emptyset$-definability of all `Aut(M)`-invariant finitary relations, and
   `HasFinitelyManyOrbits`, proved under standard Lean axioms via the first-order omitting types
   theorem, compactness of Stone type spaces, and countable back-and-forth systems.
3. **First-order expansions, dense linear orders, and no algebraicity**: preservation of
   oligomorphicity and $\omega$-categoricity under first-order $\emptyset$-definable relational
   expansions, $\omega$-categoricity and no algebraicity of $(\mathbb{Q}; \le)$, and the infinite
   pointwise-stabilizer orbit characterization of `HasNoAlgebraicity`.

## Main definitions

* `PaperLib.ModelTheory.autOrbit`: orbit of a tuple `a : α → M` under `M ≃[L] M`.
* `PaperLib.ModelTheory.autOrbitSetoid`: orbit equivalence relation on `α → M`.
* `PaperLib.ModelTheory.IsAutInvariant`: invariance of `R : Set (α → M)` under `M ≃[L] M`.
* `PaperLib.ModelTheory.HasFinitelyManyOrbits`: oligomorphicity of `M ≃[L] M` on all finite powers.
* `PaperLib.ModelTheory.IsOmegaCategorical`: countably infinite structure whose complete theory has
  a unique countable model up to isomorphism.
* `PaperLib.ModelTheory.IsPreservedByAllPermutations`: structure invariant under every bijection of
  its carrier.
* `PaperLib.ModelTheory.HasNoAlgebraicity`: structure in which every parameter-definable unary set
  is contained in the parameter set or infinite.

## Main results

* `PaperLib.ModelTheory.ryllNardzewski_tfae`: equivalence of $\omega$-categoricity, finite complete
  $n$-type spaces, $\emptyset$-definability of `Aut`-invariant relations, and oligomorphicity.
* `PaperLib.ModelTheory.definable_autOrbit_of_isOmegaCategorical`: every `Aut(M)`-orbit on
  `Fin n → M` is $\emptyset$-definable in an $\omega$-categorical structure.
* `PaperLib.ModelTheory.HasFinitelyManyOrbits.of_definable_relational_expansion`: oligomorphicity
  transfers to any relational structure whose relations are $\emptyset$-definable in an oligomorphic
  base structure.
* `PaperLib.ModelTheory.isOmegaCategorical_rat_order`: $(\mathbb{Q}; \le)$ is $\omega$-categorical.
* `PaperLib.ModelTheory.hasNoAlgebraicity_rat_order`: $(\mathbb{Q}; \le)$ has no algebraicity.
* `PaperLib.ModelTheory.HasNoAlgebraicity.infinite_stabilizer_orbit`: under $\omega$-categoricity
  and `HasNoAlgebraicity`, every element outside a finite parameter tuple has an infinite orbit
  under the pointwise stabilizer of that tuple.

## References

* W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, Vol. 42,
  Cambridge University Press, 1993, Theorem 7.3.1.
* D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, Vol. 217,
  Springer-Verlag, 2002, Theorem 4.3.18.
* P. J. Cameron, *Oligomorphic Permutation Groups*, London Mathematical Society Lecture Note
  Series, Vol. 152, Cambridge University Press, 1990.
-/

public section

universe u v w w'

namespace PaperLib.ModelTheory

open FirstOrder FirstOrder.Language

section Orbits

/-- The orbit equivalence relation on tuples `α → M` induced by `M ≃[L] M`. -/
@[expose] def autOrbitSetoid (L : Language.{u, v}) (M : Type w) [L.Structure M] (α : Type*) :
    Setoid (α → M) where
  r a b := ∃ g : M ≃[L] M, g ∘ a = b
  iseqv := by
    refine ⟨fun a => ⟨Language.Equiv.refl L M, rfl⟩, ?_, ?_⟩
    · rintro a b ⟨g, rfl⟩
      exact ⟨g.symm, funext fun i => g.symm_apply_apply (a i)⟩
    · rintro a b c ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
      exact ⟨g₂.comp g₁, rfl⟩

/-- A structure `M` has finitely many orbits (`Aut(M)` is oligomorphic) if `M ≃[L] M` has finitely
many orbits on `Fin n → M` for every `n : ℕ`. -/
@[expose] def HasFinitelyManyOrbits (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ n : ℕ, Finite (Quotient (autOrbitSetoid L M (Fin n)))

variable (L : Language.{u, v}) {M : Type w} [L.Structure M]

/-- The orbit of a tuple `a : α → M` under the automorphism group `M ≃[L] M`. -/
@[expose] def autOrbit {α : Type*} (a : α → M) : Set (α → M) :=
  {b | ∃ g : M ≃[L] M, g ∘ a = b}

/-- A relation `R : Set (α → M)` is invariant under automorphisms of `M` when coordinatewise
application of any `g : M ≃[L] M` maps `R` into itself. -/
@[expose] def IsAutInvariant {α : Type*} (R : Set (α → M)) : Prop :=
  ∀ (g : M ≃[L] M) {a : α → M}, a ∈ R → g ∘ a ∈ R

variable {L}

theorem mem_autOrbit_iff {α : Type*} {a b : α → M} :
    b ∈ autOrbit L a ↔ ∃ g : M ≃[L] M, g ∘ a = b :=
  Iff.rfl

@[simp]
theorem mem_autOrbit_self {α : Type*} (a : α → M) : a ∈ autOrbit L a :=
  ⟨Language.Equiv.refl L M, rfl⟩

theorem autOrbit_eq_iff {α : Type*} {a b : α → M} :
    autOrbit L a = autOrbit L b ↔ b ∈ autOrbit L a := by
  constructor
  · intro h
    rw [h]
    exact mem_autOrbit_self b
  · rintro ⟨g, rfl⟩
    ext c
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.comp g.symm, funext fun i => by simp⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h.comp g, rfl⟩

theorem isAutInvariant_autOrbit {α : Type*} (a : α → M) :
    IsAutInvariant L (autOrbit L a) := by
  rintro g b ⟨h, rfl⟩
  exact ⟨g.comp h, rfl⟩

theorem IsAutInvariant.autOrbit_subset {α : Type*} {R : Set (α → M)}
    (hR : IsAutInvariant L R) {a : α → M} (ha : a ∈ R) : autOrbit L a ⊆ R := by
  rintro b ⟨g, rfl⟩
  exact hR g ha

theorem isAutInvariant_of_definable {α : Type*} {R : Set (α → M)}
    (hR : (∅ : Set M).Definable L R) : IsAutInvariant L R := by
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp hR
  intro g a ha
  exact (StrongHomClass.realize_formula g φ).mpr ha

theorem hasFinitelyManyOrbits_iff_range_finite :
    HasFinitelyManyOrbits L M ↔
      ∀ n : ℕ, (Set.range (autOrbit L (M := M) (α := Fin n))).Finite := by
  constructor
  · intro h n
    have := h n
    let f : Quotient (autOrbitSetoid L M (Fin n)) → Set (Fin n → M) :=
      Quotient.lift (autOrbit L) fun a b hab => autOrbit_eq_iff.mpr hab
    have hrange : Set.range (autOrbit L (M := M) (α := Fin n)) = Set.range f := by
      ext S
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨Quotient.mk _ a, rfl⟩
      · rintro ⟨q, rfl⟩
        exact Quotient.inductionOn q fun a => ⟨a, rfl⟩
    rw [hrange]
    exact Set.finite_range f
  · intro h n
    have hfin := h n
    let e : Quotient (autOrbitSetoid L M (Fin n)) →
        Set.range (autOrbit L (M := M) (α := Fin n)) :=
      Quotient.lift (fun a => ⟨autOrbit L a, a, rfl⟩) fun a b hab =>
        Subtype.ext (autOrbit_eq_iff.mpr hab)
    have hinj : Function.Injective e := by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_) hq
      have hset : autOrbit L a = autOrbit L b := congrArg Subtype.val hab
      exact Quotient.sound (autOrbit_eq_iff.mp hset)
    have : Finite (Set.range (autOrbit L (M := M) (α := Fin n))) := hfin.to_subtype
    exact Finite.of_injective e hinj

end Orbits

section OmegaCategoricity

/-- A countably infinite `L`-structure `M` is $\omega$-categorical if every countable nonempty
model of `L.completeTheory M` in the same universe is `L`-isomorphic to `M`. -/
@[expose] def IsOmegaCategorical (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  Countable M ∧ Infinite M ∧
    ∀ (N : Type w) [L.Structure N] [Countable N] [Nonempty N],
      N ⊨ L.completeTheory M → Nonempty (N ≃[L] M)

/-- Every model of the complete theory of an infinite structure is infinite. -/
theorem infinite_of_models_completeTheory {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Infinite M] {N : Type w'} [L.Structure N] [N ⊨ L.completeTheory M] : Infinite N := by
  have hM : M ⊨ L.infiniteTheory := (model_infiniteTheory_iff L).mpr ‹Infinite M›
  have hsub : L.infiniteTheory ⊆ L.completeTheory M :=
    Theory.model_iff_subset_completeTheory.mp hM
  have hN : N ⊨ L.infiniteTheory := Theory.Model.mono ‹N ⊨ L.completeTheory M› hsub
  exact (model_infiniteTheory_iff L).mp hN

/-- An $\omega$-categorical structure is isomorphic to every countable nonempty model of its
complete theory in any universe `w'`. -/
theorem IsOmegaCategorical.nonempty_equiv_univ {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hcat : IsOmegaCategorical L M) (N : Type w') [L.Structure N]
    [Countable N] (hN : N ⊨ L.completeTheory M) : Nonempty (N ≃[L] M) := by
  rcases hcat with ⟨hMc, hMi, hiso⟩
  have : Countable M := hMc
  have : Infinite M := hMi
  have : N ⊨ L.completeTheory M := hN
  have : Infinite N := infinite_of_models_completeTheory (L := L) (M := M)
  let _ : Encodable N := Encodable.ofCountable N
  let _ : Encodable M := Encodable.ofCountable M
  let e : N ≃ ULift.{0} M := (Denumerable.ofEncodableOfInfinite N).eqv.trans
    ((Denumerable.ofEncodableOfInfinite M).eqv.symm.trans _root_.Equiv.ulift.symm)
  let _ : L.Structure (ULift.{0} M) := _root_.Equiv.inducedStructure e
  let iso : N ≃[L] ULift.{0} M := _root_.Equiv.inducedStructureEquiv e
  have hM' : ULift.{0} M ⊨ L.completeTheory M := by
    rw [Theory.model_iff]
    intro φ hφ
    have hNφ : N ⊨ φ := hN.realize_of_mem φ hφ
    exact (StrongHomClass.realize_sentence iso φ).mp hNφ
  obtain ⟨g⟩ := hiso (ULift.{0} M) hM'
  exact ⟨g.comp iso⟩

private theorem typeOf_comp_equiv {L : Language.{u, v}} {T : L.Theory}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type w'} [L.Structure N] [Nonempty N] [N ⊨ T]
    (e : M ≃[L] N) {α : Type*} (a : α → M) :
    T.typeOf (e ∘ a) = T.typeOf a := by
  refine SetLike.ext fun φ => ?_
  simp only [Theory.CompleteType.mem_typeOf]
  exact StrongHomClass.realize_formula e (Formula.equivSentence.symm φ)

/-- Complete types of tuples in a model are invariant under `L`-automorphisms. -/
theorem typeOf_autOrbit_invariant {L : Language.{u, v}} {T : L.Theory}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    (g : M ≃[L] M) {α : Type*} (a : α → M) :
    T.typeOf (g ∘ a) = T.typeOf a :=
  typeOf_comp_equiv g a

private theorem dense_realizedTypes_completeTheory {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] [M ⊨ L.completeTheory M] {n : ℕ} :
    Dense ((L.completeTheory M).realizedTypes M (Fin n)) := by
  rw [CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
  rintro _ ⟨φ, rfl⟩ ⟨q, hq⟩
  rw [Theory.CompleteType.mem_typesWith_iff] at hq
  obtain ⟨N, v, rfl⟩ := Theory.exists_modelType_is_realized_in (L.completeTheory M) q
  rw [Theory.CompleteType.mem_typeOf] at hq
  let ψ : L.Formula (Fin n) := Formula.equivSentence.symm φ
  let σ : L.Sentence := (BoundedFormula.relabel Sum.inr ψ).exs
  have hexN : Sentence.Realize N σ := by
    dsimp [σ]
    rw [Sentence.Realize, BoundedFormula.realize_exs]
    exact ⟨v, (Formula.realize_relabel_sumInr ψ).mpr hq⟩
  have hmemT : σ ∈ L.completeTheory M := by
    rcases (completeTheory.isMaximal L M).mem_or_not_mem σ with h | h
    · exact h
    · exfalso
      exact (N.is_model.realize_of_mem _ h) hexN
  have hexM : Sentence.Realize M σ := hmemT
  dsimp [σ] at hexM
  rw [Sentence.Realize, BoundedFormula.realize_exs] at hexM
  obtain ⟨a, ha⟩ := hexM
  have ha' : ψ.Realize a :=
    (Formula.realize_relabel_sumInr ψ (v := default) (x := a)).mp ha
  refine ⟨(L.completeTheory M).typeOf a, ⟨?_, a, rfl⟩⟩
  rw [Theory.CompleteType.mem_typesWith_iff, Theory.CompleteType.mem_typeOf]
  exact ha'

/-- If `Aut(M)` has finitely many orbits on `Fin n → M`, then `(L.completeTheory M).CompleteType`
on `Fin n` is finite. -/
theorem finite_completeType_of_hasFinitelyManyOrbits {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] (horb : HasFinitelyManyOrbits L M) (n : ℕ) :
    Finite ((L.completeTheory M).CompleteType (Fin n)) := by
  let T := L.completeTheory M
  have : M ⊨ T := Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl
  have : Finite (Quotient (autOrbitSetoid L M (Fin n))) := horb n
  let f : Quotient (autOrbitSetoid L M (Fin n)) → T.CompleteType (Fin n) :=
    Quotient.lift T.typeOf fun a b ⟨g, hg⟩ => by
      rw [← hg]
      exact (typeOf_autOrbit_invariant g a).symm
  have hrange : T.realizedTypes M (Fin n) = Set.range f := by
    ext q
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨Quotient.mk _ a, rfl⟩
    · rintro ⟨x, rfl⟩
      exact Quotient.inductionOn x fun a => ⟨a, rfl⟩
  have hfin : (T.realizedTypes M (Fin n)).Finite := by
    rw [hrange]
    exact Set.finite_range f
  have hclosed : IsClosed (T.realizedTypes M (Fin n)) := hfin.isClosed
  have hdense : Dense (T.realizedTypes M (Fin n)) := dense_realizedTypes_completeTheory
  have huniv : T.realizedTypes M (Fin n) = Set.univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  exact Set.finite_univ_iff.mp (huniv ▸ hfin)

/-- In a finite complete-type space, every complete type is isolated by a single formula. -/
theorem exists_isolating_formula_of_finite_completeType {L : Language.{u, v}} (T : L.Theory)
    {n : ℕ} [Finite (T.CompleteType (Fin n))] (q : T.CompleteType (Fin n)) :
    ∃ θ : L.Formula (Fin n),
      T.typesWith (Formula.equivSentence θ) = {q} := by
  classical
  let _ : Fintype (T.CompleteType (Fin n)) := Fintype.ofFinite _
  have hsep : ∀ r : T.CompleteType (Fin n), r ≠ q →
      ∃ ψ : L[[Fin n]].Sentence, ψ ∈ q ∧ ψ ∉ r := by
    intro r hrq
    by_contra! hsub
    apply hrq
    refine SetLike.ext fun ψ => ?_
    constructor
    · intro hψr
      by_contra hψq
      have hnotq : ψ.not ∈ q := (q.not_mem_iff ψ).mpr hψq
      have hnotr : ψ.not ∈ r := hsub ψ.not hnotq
      exact ((r.not_mem_iff ψ).mp hnotr) hψr
    · exact hsub ψ
  let others : Finset (T.CompleteType (Fin n)) := Finset.univ.erase q
  choose ψ hψq hψr using fun r : others => hsep r.val (Finset.ne_of_mem_erase r.property)
  let S : Finset L[[Fin n]].Sentence := Finset.univ.image ψ
  let σ : L[[Fin n]].Sentence := S.toList.foldr (· ⊓ ·) ⊤
  have hσq : σ ∈ q := by
    rw [Theory.CompleteType.toList_foldr_inf_mem]
    intro ξ hξ
    rcases Finset.mem_image.mp hξ with ⟨r, _, rfl⟩
    exact hψq r
  refine ⟨Formula.equivSentence.symm σ, ?_⟩
  rw [_root_.Equiv.apply_symm_apply]
  ext r
  rw [Theory.CompleteType.mem_typesWith_iff, Set.mem_singleton_iff]
  constructor
  · intro hσr
    by_contra hrq
    have hmem : (S : L[[Fin n]].Theory) ⊆ ↑r :=
      Theory.CompleteType.toList_foldr_inf_mem.mp hσr
    exact hψr ⟨r, Finset.mem_erase.mpr ⟨hrq, Finset.mem_univ r⟩⟩
      (hmem (Finset.mem_image_of_mem ψ (Finset.mem_univ _)))
  · rintro rfl
    exact hσq

private noncomputable def fgEquivOfSameType {L : Language.{u, v}} {T : L.Theory}
    {N₁ : Type w} [L.Structure N₁] [Nonempty N₁] [N₁ ⊨ T]
    {N₂ : Type w'} [L.Structure N₂] [Nonempty N₂] [N₂ ⊨ T]
    {n : ℕ} (a : Fin n → N₁) (b : Fin n → N₂)
    (htype : T.typeOf a = T.typeOf b) : L.FGEquiv N₁ N₂ := by
  classical
  let domSub : L.Substructure N₁ := Substructure.closure L (Set.range a)
  let codSub : L.Substructure N₂ := Substructure.closure L (Set.range b)
  have hdom : ∀ x ∈ domSub, ∃ t : L.Term (Fin n), Term.realize a t = x := by
    intro x hx
    rw [Substructure.mem_closure_iff_exists_term] at hx
    obtain ⟨t, rfl⟩ := hx
    refine ⟨t.relabel fun s => s.property.choose, ?_⟩
    rw [Term.realize_relabel]
    congr 1
    ext s
    exact s.property.choose_spec
  have hcod : ∀ y ∈ codSub, ∃ t : L.Term (Fin n), Term.realize b t = y := by
    intro y hy
    rw [Substructure.mem_closure_iff_exists_term] at hy
    obtain ⟨t, rfl⟩ := hy
    refine ⟨t.relabel fun s => s.property.choose, ?_⟩
    rw [Term.realize_relabel]
    congr 1
    ext s
    exact s.property.choose_spec
  have hterm_eq : ∀ t₁ t₂ : L.Term (Fin n),
      Term.realize a t₁ = Term.realize a t₂ ↔ Term.realize b t₁ = Term.realize b t₂ := by
    intro t₁ t₂
    rw [← Formula.realize_equal, ← Theory.CompleteType.formula_mem_typeOf (T := T), htype,
      Theory.CompleteType.formula_mem_typeOf, Formula.realize_equal]
  have hb_mem : ∀ t : L.Term (Fin n), Term.realize b t ∈ codSub :=
    fun t => Term.realize_mem t b fun i => Substructure.subset_closure ⟨i, rfl⟩
  have ha_mem : ∀ t : L.Term (Fin n), Term.realize a t ∈ domSub :=
    fun t => Term.realize_mem t a fun i => Substructure.subset_closure ⟨i, rfl⟩
  let toFun : domSub → codSub := fun x =>
    ⟨Term.realize b (hdom x.val x.property).choose, hb_mem _⟩
  let invFun : codSub → domSub := fun y =>
    ⟨Term.realize a (hcod y.val y.property).choose, ha_mem _⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    dsimp [toFun, invFun]
    have h1 := (hcod (Term.realize b (hdom x.val x.property).choose) (hb_mem _)).choose_spec
    exact ((hterm_eq _ _).mpr h1).trans (hdom x.val x.property).choose_spec
  have hright : Function.RightInverse invFun toFun := by
    intro y
    apply Subtype.ext
    dsimp [toFun, invFun]
    have h1 := (hdom (Term.realize a (hcod y.val y.property).choose) (ha_mem _)).choose_spec
    exact ((hterm_eq _ _).mp h1).trans (hcod y.val y.property).choose_spec
  refine ⟨⟨domSub, codSub, {
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_fun' := ?_
    map_rel' := ?_
  }⟩, Substructure.fg_closure (Set.finite_range a)⟩
  · intro k f xs
    apply Subtype.ext
    change Term.realize b _ =
      Structure.funMap f fun i => Term.realize b (hdom (xs i).val (xs i).property).choose
    have hxs : Term.realize a (Term.func f fun i => (hdom (xs i).val (xs i).property).choose) =
        (Structure.funMap f xs : domSub).val := by
      change (Structure.funMap f fun i => Term.realize a (hdom (xs i).val (xs i).property).choose) =
        Structure.funMap f fun i => (xs i).val
      congr 1
      ext i
      exact (hdom (xs i).val (xs i).property).choose_spec
    have h2 :=
      (hdom (Structure.funMap f xs : domSub).val (Structure.funMap f xs).property).choose_spec
    have heq := (hterm_eq _ _).mp (h2.trans hxs.symm)
    simpa only [Term.realize] using heq
  · intro k R xs
    change Structure.RelMap R (fun i => Term.realize b (hdom (xs i).val (xs i).property).choose) ↔
      Structure.RelMap R fun i => (xs i).val
    let ts : Fin k → L.Term (Fin n) := fun i => (hdom (xs i).val (xs i).property).choose
    have hrel : (R.formula ts).Realize b ↔ (R.formula ts).Realize a := by
      rw [← Theory.CompleteType.formula_mem_typeOf (T := T), ← htype,
        Theory.CompleteType.formula_mem_typeOf]
    simp only [Formula.realize_rel] at hrel
    refine hrel.trans ?_
    refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun i => ?_))
    exact (hdom (xs i).val (xs i).property).choose_spec

private theorem fgEquivOfSameType_apply {L : Language.{u, v}} {T : L.Theory}
    {N₁ : Type w} [L.Structure N₁] [Nonempty N₁] [N₁ ⊨ T]
    {N₂ : Type w'} [L.Structure N₂] [Nonempty N₂] [N₂ ⊨ T]
    {n : ℕ} (a : Fin n → N₁) (b : Fin n → N₂)
    (htype : T.typeOf a = T.typeOf b) (i : Fin n) :
    ((fgEquivOfSameType a b htype).val.toEquiv
      ⟨a i, Substructure.subset_closure ⟨i, rfl⟩⟩).val = b i := by
  classical
  change Term.realize b _ = b i
  let domSub : L.Substructure N₁ := Substructure.closure L (Set.range a)
  have hdom : ∀ x ∈ domSub, ∃ t : L.Term (Fin n), Term.realize a t = x := by
    intro x hx
    rw [Substructure.mem_closure_iff_exists_term] at hx
    obtain ⟨t, rfl⟩ := hx
    refine ⟨t.relabel fun s => s.property.choose, ?_⟩
    rw [Term.realize_relabel]
    congr 1
    ext s
    exact s.property.choose_spec
  have hspec := (hdom (a i) (Substructure.subset_closure ⟨i, rfl⟩)).choose_spec
  have h1 : Term.realize a (hdom (a i) (Substructure.subset_closure ⟨i, rfl⟩)).choose =
      Term.realize a (Term.var i : L.Term (Fin n)) := hspec
  rw [← Formula.realize_equal (L := L), ← Theory.CompleteType.formula_mem_typeOf (T := T), htype,
    Theory.CompleteType.formula_mem_typeOf, Formula.realize_equal] at h1
  exact h1

private theorem fgEquivOfSameType_le_snoc {L : Language.{u, v}} {T : L.Theory}
    {N₁ : Type w} [L.Structure N₁] [Nonempty N₁] [N₁ ⊨ T]
    {N₂ : Type w'} [L.Structure N₂] [Nonempty N₂] [N₂ ⊨ T]
    {k : ℕ} (u : Fin k → N₁) (v : Fin k → N₂) (h : T.typeOf u = T.typeOf v)
    (m : N₁) (m' : N₂) (hm : T.typeOf (Fin.snoc u m) = T.typeOf (Fin.snoc v m')) :
    fgEquivOfSameType u v h ≤ fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm := by
  have hdom_le : (fgEquivOfSameType u v h).val.dom ≤
      (fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm).val.dom := by
    apply Substructure.closure_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, by simp⟩
  refine ⟨hdom_le, ?_⟩
  let sSub : Set.range u → (fgEquivOfSameType u v h).val.dom :=
    fun s => ⟨s.val, Substructure.subset_closure s.property⟩
  have hterm_all : ∀ t : L.Term (Set.range u),
      Term.realize ((↑) : Set.range u → N₁) t =
        ((Term.realize sSub t : (fgEquivOfSameType u v h).val.dom) : N₁) := by
    intro t
    induction t with
    | var s => rfl
    | func f ts ih =>
      change _ = Structure.funMap f fun j => ((Term.realize sSub (ts j) : _) : N₁)
      simp only [Term.realize]
      congr 1
      ext j
      exact ih j
  ext x
  have hx : x.val ∈ Substructure.closure L (Set.range u) := x.property
  rw [Substructure.mem_closure_iff_exists_term] at hx
  obtain ⟨t, htx⟩ := hx
  have hterm := hterm_all t
  let g1 : (fgEquivOfSameType u v h).val.dom →[L] N₂ :=
    (Substructure.subtype _).toHom.comp
      ((fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm).val.toEquiv.toHom.comp
        (Substructure.inclusion hdom_le).toHom)
  let g2 : (fgEquivOfSameType u v h).val.dom →[L] N₂ :=
    (Substructure.subtype _).toHom.comp (fgEquivOfSameType u v h).val.toEquiv.toHom
  have hg12_gen : ∀ s : Set.range u, g1 (sSub s) = g2 (sSub s) := by
    intro s
    obtain ⟨i, hi⟩ := s.property
    have hgi2 := fgEquivOfSameType_apply u v h i
    change ((fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm).val.toEquiv
      ⟨s.val, _⟩).val = ((fgEquivOfSameType u v h).val.toEquiv ⟨s.val, _⟩).val
    have hsnoc_u : Fin.snoc (α := fun _ => N₁) u m i.castSucc = u i := by simp
    have hs1 : (⟨s.val, hdom_le (Substructure.subset_closure s.property)⟩ :
        (fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm).val.dom) =
        ⟨Fin.snoc (α := fun _ => N₁) u m i.castSucc,
          Substructure.subset_closure ⟨i.castSucc, rfl⟩⟩ :=
      Subtype.ext (hi.symm.trans hsnoc_u.symm)
    have hs2 : (⟨s.val, Substructure.subset_closure s.property⟩ :
        (fgEquivOfSameType u v h).val.dom) =
        ⟨u i, Substructure.subset_closure ⟨i, rfl⟩⟩ :=
      Subtype.ext hi.symm
    rw [hs1, hs2, fgEquivOfSameType_apply, hgi2]
    simp
  have hreal1 := HomClass.realize_term g1 (t := t) (v := sSub)
  have hreal2 := HomClass.realize_term g2 (t := t) (v := sSub)
  have hcomp : g1 ∘ sSub = g2 ∘ sSub := funext hg12_gen
  have heq_t : g1 (Term.realize sSub t) = g2 (Term.realize sSub t) := by
    rw [← hreal1, hcomp, hreal2]
  have hsub_eq : x = Term.realize sSub t := Subtype.ext (htx.symm.trans hterm)
  exact congrArg g1 hsub_eq |>.trans (heq_t.trans (congrArg g2 hsub_eq.symm))

private theorem exists_snoc_sameType_of_finite {L : Language.{u, v}} {T : L.Theory}
    {N₁ : Type w} [L.Structure N₁] [Nonempty N₁] [N₁ ⊨ T]
    {N₂ : Type w'} [L.Structure N₂] [Nonempty N₂] [N₂ ⊨ T]
    {n : ℕ} [Finite (T.CompleteType (Fin (n + 1)))]
    (a : Fin n → N₁) (b : Fin n → N₂) (htype : T.typeOf a = T.typeOf b) (m : N₁) :
    ∃ m' : N₂, T.typeOf (Fin.snoc a m) = T.typeOf (Fin.snoc b m') := by
  let q := T.typeOf (Fin.snoc a m)
  obtain ⟨θ, hθ⟩ := exists_isolating_formula_of_finite_completeType T q
  have hθa : θ.Realize (Fin.snoc a m) := by
    have hmem : Formula.equivSentence θ ∈ q := by
      have : q ∈ T.typesWith (Formula.equivSentence θ) := by rw [hθ]; rfl
      exact this
    exact (Theory.CompleteType.formula_mem_typeOf (T := T)).mp hmem
  let eVar : Fin (n + 1) → Fin n ⊕ Fin 1 :=
    Fin.lastCases (Sum.inr 0) Sum.inl
  let θ' : L.Formula (Fin n ⊕ Fin 1) := θ.relabel eVar
  let exθ : L.Formula (Fin n) := θ'.iExs (Fin 1)
  have hexa : exθ.Realize a := by
    rw [Formula.realize_iExs]
    refine ⟨![m], ?_⟩
    dsimp [θ']
    rw [Formula.realize_relabel]
    convert hθa using 2
    ext j
    cases j using Fin.lastCases <;> simp [eVar]
  have hexb : exθ.Realize b := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := T), ← htype,
      Theory.CompleteType.formula_mem_typeOf]
    exact hexa
  rw [Formula.realize_iExs] at hexb
  obtain ⟨u, hu⟩ := hexb
  refine ⟨u 0, ?_⟩
  have hθb : θ.Realize (Fin.snoc b (u 0)) := by
    dsimp [θ'] at hu
    rw [Formula.realize_relabel] at hu
    convert hu using 2
    ext j
    cases j using Fin.lastCases <;> simp [eVar]
  have hmem' : T.typeOf (Fin.snoc b (u 0)) ∈ T.typesWith (Formula.equivSentence θ) := by
    rw [Theory.CompleteType.mem_typesWith_iff, Theory.CompleteType.formula_mem_typeOf]
    exact hθb
  rw [hθ, Set.mem_singleton_iff] at hmem'
  exact hmem'.symm

/-- Between countable nonempty models of a theory with finite complete $n$-type spaces, every
tuple correspondence preserving complete types extends to an isomorphism. -/
theorem exists_equiv_extending_of_finite_completeType {L : Language.{u, v}} {T : L.Theory}
    (hfin : ∀ k : ℕ, Finite (T.CompleteType (Fin k)))
    {N₁ : Type w} [L.Structure N₁] [Countable N₁] [Nonempty N₁] [N₁ ⊨ T]
    {N₂ : Type w'} [L.Structure N₂] [Countable N₂] [Nonempty N₂] [N₂ ⊨ T]
    {n : ℕ} (a : Fin n → N₁) (b : Fin n → N₂) (htype : T.typeOf a = T.typeOf b) :
    ∃ e : N₁ ≃[L] N₂, e ∘ a = b := by
  let S : Set (L.FGEquiv N₁ N₂) :=
    {f | ∃ (k : ℕ) (u : Fin k → N₁) (v : Fin k → N₂) (h : T.typeOf u = T.typeOf v),
      f = fgEquivOfSameType u v h}
  have hforth : ∀ f ∈ S, ∀ m : N₁, ∃ g ∈ S, m ∈ g.val.dom ∧ f ≤ g := by
    rintro _ ⟨k, u, v, h, rfl⟩ m
    have := hfin (k + 1)
    obtain ⟨m', hm'⟩ := exists_snoc_sameType_of_finite u v h m
    exact ⟨fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm',
      ⟨k + 1, Fin.snoc u m, Fin.snoc v m', hm', rfl⟩,
      Substructure.subset_closure ⟨Fin.last k, by simp⟩,
      fgEquivOfSameType_le_snoc u v h m m' hm'⟩
  have hback : ∀ f ∈ S, ∀ m' : N₂, ∃ g ∈ S, m' ∈ g.val.cod ∧ f ≤ g := by
    rintro _ ⟨k, u, v, h, rfl⟩ m'
    have := hfin (k + 1)
    obtain ⟨m, hm⟩ := exists_snoc_sameType_of_finite v u h.symm m'
    exact ⟨fgEquivOfSameType (Fin.snoc u m) (Fin.snoc v m') hm.symm,
      ⟨k + 1, Fin.snoc u m, Fin.snoc v m', hm.symm, rfl⟩,
      Substructure.subset_closure ⟨Fin.last k, by simp⟩,
      fgEquivOfSameType_le_snoc u v h m m' hm.symm⟩
  obtain ⟨e, he⟩ := TauCeti.exists_le_equiv_of_cg hforth hback ⟨n, a, b, htype, rfl⟩
    Structure.cg_of_countable Structure.cg_of_countable
  refine ⟨e, funext fun i => ?_⟩
  rcases he with ⟨hdom_le, heq⟩
  have happ := congrFun (congrArg DFunLike.coe heq)
    ⟨a i, Substructure.subset_closure ⟨i, rfl⟩⟩
  have hlhs : ((Substructure.subtype _).comp
      (e.toEmbedding.toPartialEquiv.toEquiv.toEmbedding.comp (Substructure.inclusion hdom_le)))
      ⟨a i, Substructure.subset_closure ⟨i, rfl⟩⟩ = e (a i) := rfl
  have hrhs : ((Substructure.subtype _).comp (fgEquivOfSameType a b htype).val.toEquiv.toEmbedding)
      ⟨a i, Substructure.subset_closure ⟨i, rfl⟩⟩ = b i :=
    fgEquivOfSameType_apply a b htype i
  exact hlhs.symm.trans (happ.trans hrhs)

/-- If `(L.completeTheory M).CompleteType (Fin n)` is finite for all `n`, then a countably
infinite structure `M` is $\omega$-categorical. -/
theorem isOmegaCategorical_of_finite_completeType {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] [Infinite M]
    (hfin : ∀ n : ℕ, Finite ((L.completeTheory M).CompleteType (Fin n))) :
    IsOmegaCategorical L M := by
  refine ⟨‹Countable M›, ‹Infinite M›, fun N _ _ _ hN => ?_⟩
  let T := L.completeTheory M
  have : M ⊨ T := Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl
  have : N ⊨ T := hN
  have h0 : T.typeOf (Fin.elim0 : Fin 0 → N) = T.typeOf (Fin.elim0 : Fin 0 → M) := by
    refine SetLike.ext fun φ => ?_
    simp only [Theory.CompleteType.mem_typeOf]
    let ψ : L.Sentence := (Formula.equivSentence.symm φ).relabel Fin.elim0
    have hNψ : (Formula.equivSentence.symm φ).Realize (Fin.elim0 : Fin 0 → N) ↔
        Sentence.Realize N ψ := by
      rw [Sentence.Realize, Formula.realize_relabel]
      exact iff_of_eq (congrArg _ (funext fun i => i.elim0))
    have hMψ : (Formula.equivSentence.symm φ).Realize (Fin.elim0 : Fin 0 → M) ↔
        Sentence.Realize M ψ := by
      rw [Sentence.Realize, Formula.realize_relabel]
      exact iff_of_eq (congrArg _ (funext fun i => i.elim0))
    rw [hNψ, hMψ]
    rcases (completeTheory.isMaximal L M).mem_or_not_mem ψ with hm | hm
    · exact iff_of_true (hN.realize_of_mem ψ hm) hm
    · exact iff_of_false (hN.realize_of_mem ψ.not hm) hm
  obtain ⟨e, _⟩ := exists_equiv_extending_of_finite_completeType hfin
    (Fin.elim0 : Fin 0 → N) (Fin.elim0 : Fin 0 → M) h0
  exact ⟨e⟩

/-- Under finite complete $n$-type spaces, every `Aut(M)`-invariant relation on `Fin n → M` is
$\emptyset$-definable in `M`. -/
theorem definable_of_isAutInvariant_of_finite_completeType {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] [Nonempty M]
    (hfin : ∀ k : ℕ, Finite ((L.completeTheory M).CompleteType (Fin k)))
    {n : ℕ} {R : Set (Fin n → M)} (hR : IsAutInvariant L R) :
    (∅ : Set M).Definable L R := by
  classical
  let T := L.completeTheory M
  have : M ⊨ T := Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl
  have : Finite (T.CompleteType (Fin n)) := hfin n
  let _ : Fintype (T.CompleteType (Fin n)) := Fintype.ofFinite _
  choose θ hθ using fun q : T.CompleteType (Fin n) =>
    exists_isolating_formula_of_finite_completeType T q
  let Q : Finset (T.CompleteType (Fin n)) :=
    Finset.univ.filter fun q => ∃ a ∈ R, T.typeOf a = q
  have hdef_q : ∀ q : T.CompleteType (Fin n),
      (∅ : Set M).Definable L {b : Fin n → M | T.typeOf b = q} := by
    intro q
    rw [Set.empty_definable_iff]
    refine ⟨θ q, ?_⟩
    ext b
    simp only [Set.mem_ofPred_eq,
      ← Theory.CompleteType.formula_mem_typeOf (T := T),
      ← Theory.CompleteType.mem_typesWith_iff, hθ q, Set.mem_singleton_iff]
  have hR_eq : R = ⋃ q ∈ Q, {b : Fin n → M | T.typeOf b = q} := by
    ext b
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Q]
    constructor
    · intro hb
      exact ⟨T.typeOf b, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨a, ha, rfl⟩, hba⟩
      obtain ⟨e, rfl⟩ := exists_equiv_extending_of_finite_completeType hfin a b hba.symm
      exact hR e ha
  rw [hR_eq]
  exact Set.definable_biUnion_finset hdef_q Q

private theorem card_language_le_aleph0 (L : Language.{u, v})
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)] :
    L.card ≤ Cardinal.aleph0 :=
  Cardinal.mk_le_aleph0 (α := L.Symbols)

private theorem countable_formula_of_countable_language (L : Language.{u, v})
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    (α : Type*) [Countable α] : Countable (L.Formula α) := by
  have hcard : L.card ≤ Cardinal.aleph0 := card_language_le_aleph0 L
  have hsigma : Cardinal.mk (Σ n, L.BoundedFormula α n) ≤ Cardinal.aleph0 := by
    refine BoundedFormula.card_le.trans ?_
    rw [max_le_iff]
    refine ⟨le_rfl, Cardinal.add_le_aleph0.mpr ⟨?_, ?_⟩⟩
    · exact Cardinal.lift_le_aleph0.mpr (Cardinal.mk_le_aleph0 (α := α))
    · exact Cardinal.lift_le_aleph0.mpr hcard
  have : Countable (Σ n, L.BoundedFormula α n) := Cardinal.mk_le_aleph0_iff.mp hsigma
  exact Function.Injective.countable (f := fun φ : L.Formula α =>
    (⟨0, φ⟩ : Σ n, L.BoundedFormula α n)) fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

private theorem compactSpace_completeType {L : Language.{u, v}} (T : L.Theory) (α : Type*) :
    CompactSpace (T.CompleteType α) := by
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro F _
  refine ⟨⟨{φ | T.typesWith φ ∈ F}, ?_, ?_⟩, Set.mem_univ _, ?_⟩
  · intro φ x
    exact F.mem_of_superset Filter.univ_mem fun p _ => p.subset x
  · rw [Theory.IsMaximal, Theory.isSatisfiable_iff_isFinitelySatisfiable]
    refine ⟨?_, ?_⟩
    · rw [Theory.IsFinitelySatisfiable]
      intro x hx
      have hmem : ∀ φ ∈ x, T.typesWith φ ∈ F.toFilter := fun φ hφ => hx hφ
      rw [← Filter.biInter_finset_mem x] at hmem
      obtain ⟨p, hp⟩ := F.neBot.nonempty_of_mem hmem
      have hsub : (x : Set _) ⊆ p.toTheory := by rwa [Set.mem_iInter₂] at hp
      exact p.isMaximal.1.mono hsub
    · intro φ
      simp only [Set.mem_ofPred_eq, Theory.CompleteType.typesWith_not]
      exact Ultrafilter.mem_or_compl_mem F (T.typesWith φ)
  · rw [TopologicalSpace.nhds_generateFrom]
    apply le_iInf₂
    rintro _ ⟨hφ, φ, rfl⟩
    rwa [Filter.le_principal_iff]

/-- Over a countable signature, if every `Aut(M)`-invariant finitary relation on `M` is
$\emptyset$-definable, then `Aut(M)` has finitely many orbits on all `Fin n → M`. -/
theorem hasFinitelyManyOrbits_of_definable_isAutInvariant {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    (hdef : ∀ (n : ℕ) (R : Set (Fin n → M)), IsAutInvariant L R → (∅ : Set M).Definable L R) :
    HasFinitelyManyOrbits L M := by
  intro n
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  have : Infinite (Quotient (autOrbitSetoid L M (Fin n))) := hinf
  have : Countable (L.Formula (Fin n)) := countable_formula_of_countable_language L (Fin n)
  let pull : Set (Quotient (autOrbitSetoid L M (Fin n))) → Set (Fin n → M) :=
    fun S => Quotient.mk (autOrbitSetoid L M (Fin n)) ⁻¹' S
  have hpull_inv : ∀ S, IsAutInvariant L (pull S) := by
    intro S g a ha
    change Quotient.mk _ (g ∘ a) ∈ S
    have heq : Quotient.mk (autOrbitSetoid L M (Fin n)) (g ∘ a) = Quotient.mk _ a :=
      Quotient.sound ⟨g.symm, funext fun i => g.symm_apply_apply (a i)⟩
    rwa [heq]
  have hpull_inj : Function.Injective pull :=
    Set.preimage_injective.mpr Quotient.mk_surjective
  choose φ hφ using fun S => Set.empty_definable_iff.mp (hdef n (pull S) (hpull_inv S))
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ heq
    apply hpull_inj
    rw [hφ S₁, hφ S₂, heq]
  have hcnt : Countable (Set (Quotient (autOrbitSetoid L M (Fin n)))) := hφ_inj.countable
  have hcard1 : Cardinal.mk (Set (Quotient (autOrbitSetoid L M (Fin n)))) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hcnt
  have hcard2 : Cardinal.aleph0 < Cardinal.mk (Set (Quotient (autOrbitSetoid L M (Fin n)))) := by
    calc Cardinal.aleph0
      _ ≤ Cardinal.mk (Quotient (autOrbitSetoid L M (Fin n))) := Cardinal.aleph0_le_mk _
      _ < 2 ^ Cardinal.mk (Quotient (autOrbitSetoid L M (Fin n))) := Cardinal.cantor _
      _ = Cardinal.mk (Set (Quotient (autOrbitSetoid L M (Fin n)))) := Cardinal.mk_set.symm
  exact not_lt_of_ge hcard1 hcard2

/-- Over a countable signature, $\omega$-categoricity implies that
`(L.completeTheory M).CompleteType` on `Fin n` is finite for every `n : ℕ`. -/
theorem finite_completeType_of_isOmegaCategorical {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    (hcat : IsOmegaCategorical L M) (n : ℕ) :
    Finite ((L.completeTheory M).CompleteType (Fin n)) := by
  rcases hcat with ⟨hMc, hMi, hiso⟩
  have : Countable M := hMc
  have : Infinite M := hMi
  let T := L.completeTheory M
  have : M ⊨ T := Theory.model_iff_subset_completeTheory.mpr Set.Subset.rfl
  have hcardL : L.card ≤ Cardinal.aleph0 := card_language_le_aleph0 L
  have hrealM : ∀ q : T.CompleteType (Fin n), q ∈ T.realizedTypes M (Fin n) := by
    intro q
    obtain ⟨N₀, v, rfl⟩ := Theory.exists_modelType_is_realized_in T q
    have : Infinite N₀ := infinite_of_models_completeTheory (L := L) (M := M)
    obtain ⟨S, hvS, hScard⟩ := exists_elementarySubstructure_card_eq L (Set.range v)
      Cardinal.aleph0.{0} le_rfl
      (by
        rw [Cardinal.lift_aleph0]
        have : Finite (Set.range v) := Set.finite_range v
        exact Cardinal.lift_le_aleph0.mpr (Cardinal.mk_lt_aleph0 _).le)
      (by
        rw [Cardinal.lift_aleph0]
        exact Cardinal.lift_le_aleph0.mpr hcardL)
      (by
        rw [Cardinal.lift_aleph0, Cardinal.aleph0_le_lift]
        exact Cardinal.aleph0_le_mk N₀)
    have hS_cnt : Countable S := by
      rw [Cardinal.lift_aleph0] at hScard
      exact Cardinal.mk_le_aleph0_iff.mp (Cardinal.lift_le_aleph0.mp hScard.le)
    have : Countable S := hS_cnt
    have hST : (S : Type (max u v)) ⊨ T :=
      (S.theory_model_iff T).mpr N₀.is_model
    obtain ⟨e⟩ := IsOmegaCategorical.nonempty_equiv_univ ⟨hMc, hMi, hiso⟩ S hST
    let vS : Fin n → S := fun i => ⟨v i, hvS ⟨i, rfl⟩⟩
    refine ⟨e ∘ vS, ?_⟩
    rw [typeOf_comp_equiv e vS]
    refine SetLike.ext fun φ => ?_
    simp only [Theory.CompleteType.mem_typeOf]
    exact (S.isElementary (Formula.equivSentence.symm φ) vS).symm
  have hiso_open : ∀ q : T.CompleteType (Fin n), IsOpen ({q} : Set (T.CompleteType (Fin n))) := by
    intro q
    obtain ⟨a₀, rfl⟩ := hrealM q
    let p : Set (L.BoundedFormula Empty n) := {ψ | ψ.Realize Empty.elim a₀}
    have hisol : ∃ φ : L.BoundedFormula Empty n,
        (insert φ.exs T).IsSatisfiable ∧ ∀ ψ ∈ p, T ⊨ᵇ (φ.imp ψ).alls := by
      by_contra hnp
      obtain ⟨N, _, hNc, hNne, hNT, homit⟩ :=
        Theory.exists_countable_model_omitting.{u, v, w} (L := L) (T := T)
          (completeTheory.isSatisfiable L M)
          (fun _ : Unit => p) (fun _ => Theory.isolatesFO_iff.not.mpr hnp)
      have : Countable N := hNc
      have : Nonempty N := hNne
      obtain ⟨e⟩ := hiso N hNT
      obtain ⟨ψ, hψp, hnot⟩ := omitsFOType_iff.mp (homit ()) (e.symm ∘ a₀)
      apply hnot
      have hψN := (StrongHomClass.realize_boundedFormula e.symm ψ
        (v := Empty.elim) (xs := a₀)).mpr hψp
      simpa [Subsingleton.elim (e.symm ∘ Empty.elim) Empty.elim] using hψN
    obtain ⟨φ, hsat, hent⟩ := hisol
    let φF : L.Formula (Fin n) := φ.toFormula.relabel (Sum.elim Empty.elim id)
    have hφF_realize_M : ∀ x : Fin n → M,
        φF.Realize x ↔ φ.Realize Empty.elim x := by
      intro x
      dsimp [φF]
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
      exact iff_of_eq (congrArg₂ _ (funext fun e => e.elim) (funext fun _ => rfl))
    have hφ_a₀ : φ.Realize Empty.elim a₀ := by
      by_contra hnotφ
      have hnot_mem : φ.not ∈ p := hnotφ
      have hall := hent φ.not hnot_mem
      rcases hsat with ⟨N⟩
      have hexN : Sentence.Realize N φ.exs :=
        N.is_model.realize_of_mem _ (Set.mem_insert _ _)
      have hNT : (N : Type (max u v)) ⊨ T := N.is_model.mono (Set.subset_insert _ _)
      let Nmod : T.ModelType := @Theory.ModelType.of L T N _ hNT inferInstance
      have hallN : Sentence.Realize Nmod (φ.imp φ.not).alls := hall Nmod default default
      rw [Sentence.Realize, BoundedFormula.realize_exs] at hexN
      rw [Sentence.Realize, BoundedFormula.realize_alls] at hallN
      obtain ⟨x, hx⟩ := hexN
      have himp := hallN x
      exact (BoundedFormula.realize_imp.mp himp hx) hx
    have hentM : ∀ σ : L.Sentence, (T ⊨ᵇ σ) → Sentence.Realize M σ := by
      intro σ hσ
      rcases completeTheory.isSatisfiable L M with ⟨N₀⟩
      have hN₀ : Sentence.Realize N₀ σ := hσ N₀ default default
      rcases (completeTheory.isMaximal L M).mem_or_not_mem σ with hm | hm
      · exact hm
      · exact False.elim ((N₀.is_model.realize_of_mem _ hm) hN₀)
    have hsingleton : T.typesWith (Formula.equivSentence φF) = {T.typeOf a₀} := by
      ext r
      rw [Theory.CompleteType.mem_typesWith_iff, Set.mem_singleton_iff]
      constructor
      · intro hr
        obtain ⟨c, rfl⟩ := hrealM r
        have hc : φ.Realize Empty.elim c :=
          (hφF_realize_M c).mp ((Theory.CompleteType.formula_mem_typeOf (T := T)).mp hr)
        apply le_antisymm
        · intro ξ hξ
          by_contra hξa
          have hnot_a : ξ.not ∈ T.typeOf a₀ := ((T.typeOf a₀).not_mem_iff ξ).mpr hξa
          let θ : L.Formula (Fin n) := Formula.equivSentence.symm ξ.not
          let ψ : L.BoundedFormula Empty n := BoundedFormula.relabel Sum.inr θ
          have hψp : ψ ∈ p :=
            (Formula.realize_relabel_sumInr θ).mpr (Theory.CompleteType.mem_typeOf.mp hnot_a)
          have hallM : Sentence.Realize M (φ.imp ψ).alls := hentM _ (hent ψ hψp)
          rw [Sentence.Realize, BoundedFormula.realize_alls] at hallM
          have hdef : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
          have hψc : ψ.Realize Empty.elim c :=
            BoundedFormula.realize_imp.mp (hdef ▸ hallM c) hc
          have hnot_c : ξ.not ∈ T.typeOf c :=
            Theory.CompleteType.mem_typeOf.mpr ((Formula.realize_relabel_sumInr θ).mp hψc)
          exact (((T.typeOf c).not_mem_iff ξ).mp hnot_c) hξ
        · intro ξ hξ
          let θ : L.Formula (Fin n) := Formula.equivSentence.symm ξ
          let ψ : L.BoundedFormula Empty n := BoundedFormula.relabel Sum.inr θ
          have hψp : ψ ∈ p :=
            (Formula.realize_relabel_sumInr θ).mpr (Theory.CompleteType.mem_typeOf.mp hξ)
          have hallM : Sentence.Realize M (φ.imp ψ).alls := hentM _ (hent ψ hψp)
          rw [Sentence.Realize, BoundedFormula.realize_alls] at hallM
          have hdef : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
          have hψc : ψ.Realize Empty.elim c :=
            BoundedFormula.realize_imp.mp (hdef ▸ hallM c) hc
          exact Theory.CompleteType.mem_typeOf.mpr ((Formula.realize_relabel_sumInr θ).mp hψc)
      · rintro rfl
        exact (Theory.CompleteType.formula_mem_typeOf (T := T)).mpr
          ((hφF_realize_M a₀).mpr hφ_a₀)
    rw [← hsingleton]
    exact CompleteType.isOpen_typesWith _
  have : CompactSpace (T.CompleteType (Fin n)) := compactSpace_completeType T (Fin n)
  have : DiscreteTopology (T.CompleteType (Fin n)) :=
    discreteTopology_iff_isOpen_singleton.mpr hiso_open
  exact finite_of_compact_of_discrete

/-- **The Engeler–Ryll-Nardzewski–Svenonius Theorem.** For a countably infinite structure `M`
over a countable signature `L`, the following four conditions are equivalent:
1. `M` is $\omega$-categorical (`IsOmegaCategorical L M`).
2. For every `n : ℕ`, the space of complete $n$-types `(L.completeTheory M).CompleteType (Fin n)`
   is finite.
3. For every `n : ℕ` and `R : Set (Fin n → M)`, `R` is `Aut(M)`-invariant if and only if `R` is
   first-order definable without parameters in `M`.
4. `Aut(M)` has finitely many orbits on `Fin n → M` for every `n : ℕ`
   (`HasFinitelyManyOrbits L M`). -/
theorem ryllNardzewski_tfae {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    [Countable M] [Infinite M] :
    List.TFAE [
      IsOmegaCategorical L M,
      ∀ n : ℕ, Finite ((L.completeTheory M).CompleteType (Fin n)),
      ∀ (n : ℕ) (R : Set (Fin n → M)), IsAutInvariant L R ↔ (∅ : Set M).Definable L R,
      HasFinitelyManyOrbits L M
    ] := by
  tfae_have 1 → 2 := finite_completeType_of_isOmegaCategorical
  tfae_have 2 → 1 := isOmegaCategorical_of_finite_completeType
  tfae_have 2 → 3 := fun hfin n R =>
    ⟨definable_of_isAutInvariant_of_finite_completeType hfin, isAutInvariant_of_definable⟩
  tfae_have 3 → 4 := fun hiff =>
    hasFinitelyManyOrbits_of_definable_isAutInvariant fun n R hR => (hiff n R).mp hR
  tfae_have 4 → 2 := finite_completeType_of_hasFinitelyManyOrbits
  tfae_finish

/-- In an $\omega$-categorical structure over a countable signature, `Aut(M)` has finitely many
orbits on `Fin n → M` for every `n : ℕ`. -/
theorem IsOmegaCategorical.hasFinitelyManyOrbits {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    (hcat : IsOmegaCategorical L M) : HasFinitelyManyOrbits L M := by
  have : Countable M := hcat.1
  have : Infinite M := hcat.2.1
  have hfin := finite_completeType_of_isOmegaCategorical hcat
  exact hasFinitelyManyOrbits_of_definable_isAutInvariant fun _ _ hR =>
    definable_of_isAutInvariant_of_finite_completeType hfin hR

/-- Over a countable signature, a countably infinite oligomorphic structure is
$\omega$-categorical. -/
theorem HasFinitelyManyOrbits.isOmegaCategorical {L : Language.{u, v}} {M : Type w}
    [L.Structure M]
    [Countable M] [Infinite M] (horb : HasFinitelyManyOrbits L M) :
    IsOmegaCategorical L M :=
  isOmegaCategorical_of_finite_completeType (finite_completeType_of_hasFinitelyManyOrbits horb)

/-- Every `Aut(M)`-orbit of `n`-tuples in an $\omega$-categorical structure over a countable
signature is $\emptyset$-definable. -/
theorem definable_autOrbit_of_isOmegaCategorical {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    (hcat : IsOmegaCategorical L M) {n : ℕ} (a : Fin n → M) :
    (∅ : Set M).Definable L (autOrbit L a) := by
  have : Countable M := hcat.1
  have : Infinite M := hcat.2.1
  exact definable_of_isAutInvariant_of_finite_completeType
    (finite_completeType_of_isOmegaCategorical hcat) (isAutInvariant_autOrbit a)

/-- In an $\omega$-categorical structure over a countable signature, two `n`-tuples lie in the same
`Aut(M)`-orbit if and only if they have the same complete type over `L.completeTheory M`. -/
theorem mem_autOrbit_iff_typeOf_eq {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    [Nonempty M] [M ⊨ L.completeTheory M]
    (hcat : IsOmegaCategorical L M) {n : ℕ} (a b : Fin n → M) :
    b ∈ autOrbit L a ↔ (L.completeTheory M).typeOf a = (L.completeTheory M).typeOf b := by
  have : Countable M := hcat.1
  constructor
  · rintro ⟨g, rfl⟩
    exact (typeOf_autOrbit_invariant g a).symm
  · intro htype
    have hfin := finite_completeType_of_isOmegaCategorical hcat
    exact exists_equiv_extending_of_finite_completeType hfin a b htype

end OmegaCategoricity

section ExpansionsAndDLO

/-- If `L` is relational and every relation of `M` in `L` is $\emptyset$-definable in a base
structure `(L₀, M)`, then every `L₀`-automorphism of `M` is also an `L`-automorphism of `M`. -/
def autOfDefinableRelationalExpansion {L₀ : Language} {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} [Language.Structure L₀ M] [Language.Structure L M]
    (hdef : ∀ {k : ℕ} (R : L.Relations k),
      (∅ : Set M).Definable L₀ {x : Fin k → M | Structure.RelMap R x})
    (g : M ≃[L₀] M) : M ≃[L] M where
  toEquiv := g.toEquiv
  map_fun' {_} f := isEmptyElim f
  map_rel' {_} R x := by
    have hinv := isAutInvariant_of_definable (hdef R)
    constructor
    · intro hx
      have hx' : g ∘ x ∈ {y : Fin _ → M | Structure.RelMap R y} := hx
      have hback := hinv g.symm hx'
      have hcomp : g.symm ∘ (g ∘ x) = x := funext fun i => g.symm_apply_apply (x i)
      rwa [hcomp] at hback
    · intro hx
      exact hinv g hx

/-- Oligomorphicity transfers from `(L₀, M)` to any relational structure `(L, M)` whose relations
are $\emptyset$-definable in `(L₀, M)`. -/
theorem HasFinitelyManyOrbits.of_definable_relational_expansion
    {L₀ : Language} {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} [Language.Structure L₀ M] [Language.Structure L M]
    (horb : HasFinitelyManyOrbits L₀ M)
    (hdef : ∀ {k : ℕ} (R : L.Relations k),
      (∅ : Set M).Definable L₀ {x : Fin k → M | Structure.RelMap R x}) :
    HasFinitelyManyOrbits L M := by
  intro n
  have := horb n
  let liftQuot : Quotient (autOrbitSetoid L₀ M (Fin n)) → Quotient (autOrbitSetoid L M (Fin n)) :=
    Quotient.lift (fun a => Quotient.mk _ a) fun a b ⟨g, hg⟩ =>
      Quotient.sound ⟨autOfDefinableRelationalExpansion hdef g, hg⟩
  have hsurj : Function.Surjective liftQuot := fun q =>
    Quotient.inductionOn q fun a => ⟨Quotient.mk _ a, rfl⟩
  exact Finite.of_surjective liftQuot hsurj

/-- The rational dense linear order $(\mathbb{Q}; \le)$ is $\omega$-categorical. -/
theorem isOmegaCategorical_rat_order :
    @IsOmegaCategorical Language.order ℚ (orderStructure ℚ) := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  refine ⟨inferInstance, inferInstance, fun N _ _ _ hN => ?_⟩
  have hdloQ : ℚ ⊨ Language.order.dlo := inferInstance
  have hsub : Language.order.dlo ⊆ Language.order.completeTheory ℚ :=
    Theory.model_iff_subset_completeTheory.mp hdloQ
  have : N ⊨ Language.order.dlo := Theory.Model.mono hN hsub
  exact (isFraisseLimit_of_countable_nonempty_dlo N).nonempty_equiv
    (isFraisseLimit_of_countable_nonempty_dlo ℚ)

end ExpansionsAndDLO

section NoAlgebraicity

/-- A structure `M` is preserved by all permutations if every bijection of `M` underlies an
`L`-automorphism of `M`. -/
@[expose] def IsPreservedByAllPermutations (L : Language.{u, v}) (M : Type w)
    [L.Structure M] : Prop :=
  ∀ σ : M ≃ M, ∃ g : M ≃[L] M, ∀ x : M, g x = σ x

/-- A structure `M` has **no algebraicity** if every set defined by a first-order formula over `M`
with parameters from a finite set `B` is either contained in `B` or infinite. -/
@[expose] def HasNoAlgebraicity (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (B : Finset M) (S : Set M), (B : Set M).Definable₁ L S → S ⊆ (B : Set M) ∨ S.Infinite

theorem hasNoAlgebraicity_iff_forall_set {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    HasNoAlgebraicity L M ↔
      ∀ (B : Set M) (S : Set M), B.Definable₁ L S → S ⊆ B ∨ S.Infinite := by
  constructor
  · intro h B S hdef
    obtain ⟨B₀, hB₀, hdef₀⟩ := Set.definable_iff_finitely_definable.mp hdef
    rcases h B₀ S hdef₀ with hsub | hinf
    · exact Or.inl (hsub.trans hB₀)
    · exact Or.inr hinf
  · intro h B S hdef
    exact h (B : Set M) S hdef

/-- If every element outside a finite parameter set has an infinite orbit under the pointwise
stabilizer of that parameter set, then `M` has no algebraicity. -/
theorem hasNoAlgebraicity_of_infinite_stabilizer_orbit {L : Language.{u, v}} {M : Type w}
    [L.Structure M]
    (horb : ∀ (B : Finset M) (a : M), a ∉ B →
      {b : M | ∃ g : M ≃[L] M, (∀ p ∈ B, g p = p) ∧ g a = b}.Infinite) :
    HasNoAlgebraicity L M := by
  intro B S hdef
  by_cases hsub : S ⊆ (B : Set M)
  · exact Or.inl hsub
  · right
    obtain ⟨a, haS, haB⟩ := Set.not_subset.mp hsub
    obtain ⟨φ, hφ⟩ := hdef
    refine (horb B a haB).mono ?_
    rintro b ⟨g, hfix, rfl⟩
    let _ : (constantsOn (B : Set M)).Structure M := constantsOn.structure Subtype.val
    let gB : M ≃[L[[(B : Set M)]]] M := {
      toEquiv := g.toEquiv
      map_fun' := fun {k} f xs => by
        rcases f with f | c
        · exact g.map_fun' f xs
        · cases k with
          | zero => exact hfix c.val c.property
          | succ k => exact isEmptyElim c
      map_rel' := fun {k} R xs => by
        rcases R with R | r
        · exact g.map_rel' R xs
        · exact isEmptyElim r
    }
    have ha_real : φ.Realize ![a] := by
      have : (![a] : Fin 1 → M) ∈ {x : Fin 1 → M | x 0 ∈ S} := haS
      rwa [hφ] at this
    have hb_real : φ.Realize ![g a] := by
      have htr := (StrongHomClass.realize_formula gB φ (v := ![a])).mpr ha_real
      have hga : gB ∘ ![a] = ![g a] := funext fun i => by
        rw [Subsingleton.elim i 0]
        rfl
      rwa [hga] at htr
    have hb_mem : (![g a] : Fin 1 → M) ∈ Set.ofPred φ.Realize := hb_real
    rw [← hφ] at hb_mem
    exact hb_mem

/-- Every infinite structure preserved by all permutations has no algebraicity. -/
theorem IsPreservedByAllPermutations.hasNoAlgebraicity {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Infinite M] (hperm : IsPreservedByAllPermutations L M) :
    HasNoAlgebraicity L M := by
  classical
  apply hasNoAlgebraicity_of_infinite_stabilizer_orbit
  intro B a haB
  refine B.finite_toSet.infinite_compl.mono ?_
  intro b hbB
  obtain ⟨g, hg⟩ := hperm (_root_.Equiv.swap a b)
  refine ⟨g, fun p hp => ?_, ?_⟩
  · rw [hg]
    exact _root_.Equiv.swap_apply_of_ne_of_ne
      (fun hpa => haB (hpa ▸ hp))
      (fun hpb => hbB (hpb ▸ hp))
  · rw [hg, _root_.Equiv.swap_apply_left]

/-- In an $\omega$-categorical structure with no algebraicity over a countable signature, every
element outside a finite parameter tuple `c : Fin m → M` has an infinite orbit under the pointwise
stabilizer of `c` in `M ≃[L] M`. -/
theorem HasNoAlgebraicity.infinite_stabilizer_orbit {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)]
    (hcat : IsOmegaCategorical L M) (hna : HasNoAlgebraicity L M)
    {m : ℕ} (c : Fin m → M) {a : M} (ha : a ∉ Set.range c) :
    {b : M | ∃ g : M ≃[L] M, g ∘ c = c ∧ g a = b}.Infinite := by
  classical
  let O := {b : M | ∃ g : M ≃[L] M, g ∘ c = c ∧ g a = b}
  have hO_eq : O = {b : M | Fin.snoc c b ∈ autOrbit L (Fin.snoc c a)} := by
    ext b
    simp only [O, Set.mem_ofPred_eq, mem_autOrbit_iff]
    constructor
    · rintro ⟨g, hgc, rfl⟩
      refine ⟨g, ?_⟩
      ext j
      cases j using Fin.lastCases with
      | last => simp
      | cast i => simpa using congrFun hgc i
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_, ?_⟩
      · ext i
        simpa using congrFun hg i.castSucc
      · simpa using congrFun hg (Fin.last m)
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp
    (definable_autOrbit_of_isOmegaCategorical hcat (Fin.snoc c a))
  let B : Finset M := Finset.univ.image c
  have hdefO : (B : Set M).Definable₁ L O := by
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
    let substMap : Fin (m + 1) → (B : Set M) ⊕ Fin 1 :=
      Fin.lastCases (Sum.inr 0)
        fun i => Sum.inl ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
    refine ⟨φ.relabel substMap, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, hO_eq, hφ, Formula.realize_relabel]
    refine iff_of_eq (congrArg φ.Realize (funext fun j => ?_))
    cases j using Fin.lastCases <;> simp [substMap]
  rcases hna B O hdefO with hsub | hinf
  · exfalso
    have haO : a ∈ O := ⟨Language.Equiv.refl L M, rfl, rfl⟩
    have haB : a ∈ (B : Set M) := hsub haO
    rcases Finset.mem_image.mp haB with ⟨i, _, hci⟩
    exact ha ⟨i, hci⟩
  · exact hinf

/-- Every first-order relational expansion of an $\omega$-categorical structure with no
algebraicity also has no algebraicity. -/
theorem HasNoAlgebraicity.of_definable_relational_expansion
    {L₀ : Language} {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ l, L₀.Functions l)] [Countable (Σ l, L₀.Relations l)]
    {M : Type w} [Language.Structure L₀ M] [Language.Structure L M]
    (hcat₀ : IsOmegaCategorical L₀ M) (hna₀ : HasNoAlgebraicity L₀ M)
    (hdef : ∀ {k : ℕ} (R : L.Relations k),
      (∅ : Set M).Definable L₀ {x : Fin k → M | Structure.RelMap R x}) :
    HasNoAlgebraicity L M := by
  classical
  apply hasNoAlgebraicity_of_infinite_stabilizer_orbit
  intro B a haB
  let eB : Fin B.card ≃ B := B.equivFin.symm
  let c : Fin B.card → M := fun i => (eB i).val
  have ha_range : a ∉ Set.range c := by
    rintro ⟨i, rfl⟩
    exact haB (eB i).property
  have hinf₀ := hna₀.infinite_stabilizer_orbit hcat₀ c ha_range
  refine hinf₀.mono ?_
  rintro b ⟨g₀, hfix₀, rfl⟩
  refine ⟨autOfDefinableRelationalExpansion hdef g₀, ?_, rfl⟩
  intro p hp
  have hi : c (eB.symm ⟨p, hp⟩) = p := by simp [c]
  have hgc := congrFun hfix₀ (eB.symm ⟨p, hp⟩)
  change g₀ p = p
  simpa [Function.comp_apply, hi] using hgc

/-- The rational dense linear order $(\mathbb{Q}; \le)$ has no algebraicity, proved via
ultrahomogeneity of $(\mathbb{Q}; \le)$. -/
theorem hasNoAlgebraicity_rat_order :
    @HasNoAlgebraicity Language.order ℚ (orderStructure ℚ) := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  have hultra : Language.order.IsUltrahomogeneous ℚ :=
    (isFraisseLimit_of_countable_nonempty_dlo ℚ).ultrahomogeneous
  apply hasNoAlgebraicity_of_infinite_stabilizer_orbit
  intro B y₁ hy₁B
  let B' : Finset ℚ := B ∪ {y₁ - 1, y₁ + 1}
  let Lset : Finset ℚ := B'.filter (· < y₁)
  let Uset : Finset ℚ := B'.filter (y₁ < ·)
  have hLne : Lset.Nonempty :=
    ⟨y₁ - 1, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp), by linarith⟩⟩
  have hUne : Uset.Nonempty :=
    ⟨y₁ + 1, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp), by linarith⟩⟩
  let a := Lset.max' hLne
  let b := Uset.min' hUne
  have hy₁a : a < y₁ := (Finset.mem_filter.mp (Finset.max'_mem Lset hLne)).2
  have hy₁b : y₁ < b := (Finset.mem_filter.mp (Finset.min'_mem Uset hUne)).2
  have hab : a < b := hy₁a.trans hy₁b
  have hB_out : ∀ p ∈ B, p ≤ a ∨ b ≤ p := by
    intro p hp
    rcases lt_trichotomy p y₁ with hlt | rfl | hgt
    · exact Or.inl (Finset.le_max' Lset p
        (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, hlt⟩))
    · exact False.elim (hy₁B hp)
    · exact Or.inr (Finset.min'_le Uset p
        (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, hgt⟩))
  have hIoo_sub : Set.Ioo a b ⊆
      {y₂ : ℚ | ∃ g : ℚ ≃[Language.order] ℚ, (∀ p ∈ B, g p = p) ∧ g y₁ = y₂} := by
    rintro y₂ ⟨hy₂a, hy₂b⟩
    let S : Language.order.Substructure ℚ :=
      Substructure.closure Language.order ((insert y₁ B : Finset ℚ) : Set ℚ)
    have hS_fg : S.FG := Substructure.fg_closure (Finset.finite_toSet _)
    have hS_coe : (S : Set ℚ) = (insert y₁ B : Finset ℚ) :=
      Substructure.closure_eq_of_isRelational Language.order _
    let fFun : S → ℚ := fun x => if x.val = y₁ then y₂ else x.val
    have hf_mono : StrictMono fFun := by
      intro u v huv
      have hu_s : u.val ∈ ((insert y₁ B : Finset ℚ) : Set ℚ) := hS_coe ▸ u.property
      have hv_s : v.val ∈ ((insert y₁ B : Finset ℚ) : Set ℚ) := hS_coe ▸ v.property
      have hu_mem : u.val = y₁ ∨ u.val ∈ B := Finset.mem_insert.mp hu_s
      have hv_mem : v.val = y₁ ∨ v.val ∈ B := Finset.mem_insert.mp hv_s
      change (if u.val = y₁ then y₂ else u.val) < (if v.val = y₁ then y₂ else v.val)
      have huv' : u.val < v.val := huv
      rcases hu_mem with hu1 | huB <;> rcases hv_mem with hv1 | hvB
      · exfalso; linarith
      · have hne : v.val ≠ y₁ := fun h => hy₁B (h ▸ hvB)
        simp only [hu1, ↓reduceIte, hne]
        rcases hB_out v.val hvB with hv_le | hv_ge <;> linarith
      · have hne : u.val ≠ y₁ := fun h => hy₁B (h ▸ huB)
        simp only [hne, ↓reduceIte, hv1]
        rcases hB_out u.val huB with hu_le | hu_ge <;> linarith
      · have hne_u : u.val ≠ y₁ := fun h => hy₁B (h ▸ huB)
        have hne_v : v.val ≠ y₁ := fun h => hy₁B (h ▸ hvB)
        simp only [hne_u, hne_v, ↓reduceIte]
        exact huv'
    let fOrd : S ↪o ℚ := OrderEmbedding.ofStrictMono fFun hf_mono
    let fEmb : S ↪[Language.order] ℚ := StrongHomClass.toEmbedding fOrd
    obtain ⟨g, hg⟩ := hultra S hS_fg fEmb
    refine ⟨g, ?_, ?_⟩
    · intro p hp
      have hpS : p ∈ S := Substructure.subset_closure (Finset.mem_insert_of_mem hp)
      have happ := congrFun (congrArg DFunLike.coe hg) ⟨p, hpS⟩
      have hne : p ≠ y₁ := fun h => hy₁B (h ▸ hp)
      change g p = p
      have : fEmb ⟨p, hpS⟩ = p := by change fFun ⟨p, hpS⟩ = p; simp [fFun, hne]
      exact happ.symm.trans this
    · have hyS : y₁ ∈ S := Substructure.subset_closure (Finset.mem_insert_self y₁ B)
      have happ := congrFun (congrArg DFunLike.coe hg) ⟨y₁, hyS⟩
      change g y₁ = y₂
      have : fEmb ⟨y₁, hyS⟩ = y₂ := by change fFun ⟨y₁, hyS⟩ = y₂; simp [fFun]
      exact happ.symm.trans this
  have hIoo_inf : (Set.Ioo a b).Infinite := by
    let pts : ℕ → Set.Ioo a b := fun n =>
      ⟨a + (b - a) / ((n : ℚ) + 2), by
        have hpos : (0 : ℚ) < (n : ℚ) + 2 := by positivity
        have hba : 0 < b - a := sub_pos.mpr hab
        refine ⟨by linarith [div_pos hba hpos], ?_⟩
        have hlt1 : (b - a) / ((n : ℚ) + 2) < b - a :=
          div_lt_self hba (by linarith [Nat.cast_nonneg (α := ℚ) n])
        linarith⟩
    have hinj : Function.Injective pts := by
      intro m n hmn
      have heq := congrArg Subtype.val hmn
      dsimp [pts] at heq
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      have hm_pos : ((m : ℚ) + 2) ≠ 0 := by positivity
      have hn_pos : ((n : ℚ) + 2) ≠ 0 := by positivity
      have hdiv : (b - a) / ((m : ℚ) + 2) = (b - a) / ((n : ℚ) + 2) := by linarith
      rw [div_eq_div_iff hm_pos hn_pos, mul_eq_mul_left_iff] at hdiv
      rcases hdiv with h1 | h0
      · exact Nat.cast_injective (R := ℚ) (by linarith)
      · exact False.elim (hba h0)
    have : Infinite (Set.Ioo a b) := Infinite.of_injective pts hinj
    exact Set.infinite_coe_iff.mp this
  exact hIoo_inf.mono hIoo_sub

example : @IsOmegaCategorical Language.order ℚ (orderStructure ℚ) ∧
    @HasNoAlgebraicity Language.order ℚ (orderStructure ℚ) :=
  ⟨isOmegaCategorical_rat_order, hasNoAlgebraicity_rat_order⟩

end NoAlgebraicity

end PaperLib.ModelTheory
