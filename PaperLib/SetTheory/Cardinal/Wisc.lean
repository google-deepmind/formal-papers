module

public import Mathlib.Basic.UnivLE
public import Mathlib.Logic.Function.Basic

/-!
# Weakly Initial Sets of Covers (WISC)

This module develops the constructive Weakly Initial Set of Covers (`Set.IsWiscFor`) property and
the WISC axiom (`Set.WiscAxiom`, also known as $\mathrm{TTCA}_f$ or the Axiom of Multiple Choice)
at full universe generality `{u, v}`:

- `Set.IsWiscFor X E`: a family of sets `(E c)_{c : C}` in `Type u` is a weakly initial set of
  covers for `X : Type u` (with respect to `Type v`-valued covers) if every surjection
  `f : Y → X` with `Y : Type v` is refined by `f ∘ g` for some index `c : C` and map `g : E c → Y`
  such that `f ∘ g` remains surjective;
- `Set.WiscAxiom.{u, v}`: every `X : Type u` admits a weakly initial set of covers in `Type u`
  relative to covers in `Type v`;
- transport along equivalences (`Set.IsWiscFor.of_equiv`, `Set.isWiscFor_equiv_iff`), universe
  lowering (`Set.IsWiscFor.of_univLE`, `Set.WiscAxiom.of_univLE`), sigma-amalgamation along a
  surjective index reparametrization (`Set.IsWiscFor.sigma_of_surjective`), constructive witnesses
  on `PEmpty`, `PUnit`, `Bool`, and `Fin n` without `Classical.choice`, classical derivation
  `Set.wiscAxiom_of_classical`, and sharpness counterexamples (`Set.not_isWiscFor_of_isEmpty`,
  `Set.not_isWiscFor_pempty_fiber_of_nonempty`).

## Main declarations

- `Set.IsWiscFor`, `Set.isWiscFor_def`, `Set.isWiscFor_iff`: weakly initial set of covers predicate.
- `Set.WiscAxiom`, `Set.wiscAxiom_def`, `Set.wiscAxiom_iff`: the two-universe WISC axiom.
- `Set.IsWiscFor.of_equiv`, `Set.isWiscFor_equiv_iff`, `Set.IsWiscFor.of_univLE`,
  `Set.WiscAxiom.of_univLE`: equivalence invariance and cover-universe monotonicity.
- `Set.IsWiscFor.sigma_of_surjective`: indexed sigma union of WISC families along a surjection.
- `Set.isWiscFor_pempty`, `Set.isWiscFor_punit`, `Set.isWiscFor_bool`, `Set.isWiscFor_fin`:
  constructive WISC witnesses without classical choice.
- `Set.wiscAxiom_of_classical`: classical consequence of the Axiom of Choice (`Function.surjInv`).
- `Set.not_isWiscFor_of_isEmpty`, `Set.not_isWiscFor_pempty_fiber_of_nonempty`: sharpness
  obstructions for empty index sets and empty cover fibers.

## References

* Andrew M. Pitts, S. C. Steenkamp, *Constructing Initial Algebras Using Inflationary
  Iteration*, arXiv:2105.03252 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w u'

namespace Set

section Core

/-- A family of sets `(E c)_{c : C}` in `Type u` is a *weakly initial set of covers* (WISC) for
`X : Type u` relative to `Type v`-covers if for every surjection `f : Y → X` with `Y : Type v`,
there exist an index `c : C` and a function `g : E c → Y` such that `f ∘ g : E c → X` is
surjective. -/
def IsWiscFor (X : Type u) {C : Type u} (E : C → Type u) : Prop :=
  ∀ (Y : Type v) (f : Y → X), Function.Surjective f →
    ∃ (c : C) (g : E c → Y), Function.Surjective (f ∘ g)

/-- Definitional characterization of `Set.IsWiscFor`. -/
theorem isWiscFor_def (X : Type u) {C : Type u} (E : C → Type u) :
    IsWiscFor.{u, v} X E ↔
      ∀ (Y : Type v) (f : Y → X), Function.Surjective f →
        ∃ (c : C) (g : E c → Y), Function.Surjective (f ∘ g) :=
  Iff.rfl

/-- Unfolding characterization of `Set.IsWiscFor`. -/
@[simp, grind =]
lemma isWiscFor_iff (X : Type u) {C : Type u} (E : C → Type u) :
    IsWiscFor.{u, v} X E ↔
      ∀ (Y : Type v) (f : Y → X), Function.Surjective f →
        ∃ (c : C) (g : E c → Y), Function.Surjective (f ∘ g) :=
  Iff.rfl

/-- The two-universe *Weakly Initial Set of Covers* (WISC) axiom for `Type u` and `Type v`: every
`X : Type u` admits an indexed family `(E c)_{c : C}` in `Type u` that is a WISC for `X` with
respect to `Type v`-valued covers. -/
def WiscAxiom : Prop :=
  ∀ X : Type u, ∃ (C : Type u) (E : C → Type u), IsWiscFor.{u, v} X E

/-- Definitional characterization of `Set.WiscAxiom`. -/
theorem wiscAxiom_def :
    WiscAxiom.{u, v} ↔
      ∀ X : Type u, ∃ (C : Type u) (E : C → Type u), IsWiscFor.{u, v} X E :=
  Iff.rfl

/-- Unfolding characterization of `Set.WiscAxiom`. -/
@[simp, grind =]
lemma wiscAxiom_iff :
    WiscAxiom.{u, v} ↔
      ∀ X : Type u, ∃ (C : Type u) (E : C → Type u), IsWiscFor.{u, v} X E :=
  Iff.rfl

end Core

section TransportAndClosure

/-- Transporting `Set.IsWiscFor` along equivalences on the base type, index type, and cover
fibers. -/
theorem IsWiscFor.of_equiv {X X' C C' : Type u} {E : C → Type u} {E' : C' → Type u}
    (h : IsWiscFor.{u, v} X E) (eX : X ≃ X') (eC : C ≃ C')
    (eE : ∀ c : C, E c ≃ E' (eC c)) : IsWiscFor.{u, v} X' E' := by
  intro Y f hf
  obtain ⟨c, g, hg⟩ := h Y (eX.symm ∘ f) (eX.symm.surjective.comp hf)
  refine ⟨eC c, g ∘ (eE c).symm, fun x' ↦ ?_⟩
  obtain ⟨e, he⟩ := hg (eX.symm x')
  refine ⟨eE c e, ?_⟩
  have hstep : eX.symm (f (g ((eE c).symm (eE c e)))) = eX.symm x' := by
    simpa [Equiv.symm_apply_apply] using he
  exact eX.symm.injective hstep

/-- Equivalence invariance of `Set.IsWiscFor` under equivalences on the base type, index type,
and cover fibers. -/
theorem isWiscFor_equiv_iff {X X' C C' : Type u} {E : C → Type u} {E' : C' → Type u}
    (eX : X ≃ X') (eC : C ≃ C') (eE : ∀ c : C, E c ≃ E' (eC c)) :
    IsWiscFor.{u, v} X E ↔ IsWiscFor.{u, v} X' E' :=
  ⟨fun h ↦ h.of_equiv eX eC eE,
   fun h ↦ h.of_equiv eX.symm eC.symm fun c' ↦
     ((Equiv.cast (congrArg E' (eC.apply_symm_apply c')) :
       E' (eC (eC.symm c')) ≃ E' c')).symm.trans (eE (eC.symm c')).symm⟩

/-- Lowering the cover universe in `Set.IsWiscFor` along `[UnivLE.{w, v}]` using `Shrink`. -/
theorem IsWiscFor.of_univLE {X : Type u} {C : Type u} {E : C → Type u} [UnivLE.{w, v}]
    (h : IsWiscFor.{u, v} X E) : IsWiscFor.{u, w} X E := by
  intro Y f hf
  let f' : Shrink.{v} Y → X := f ∘ (equivShrink.{v} Y).symm
  have hf' : Function.Surjective f' := hf.comp (equivShrink.{v} Y).symm.surjective
  obtain ⟨c, g, hg⟩ := h (Shrink.{v} Y) f' hf'
  refine ⟨c, (equivShrink.{v} Y).symm ∘ g, fun x ↦ ?_⟩
  obtain ⟨e, he⟩ := hg x
  exact ⟨e, he⟩

/-- Specialization of `Set.IsWiscFor.of_univLE` to explicit `max` / `ULift` cover lowering from
`Type (max w v)` to `Type w`. -/
theorem IsWiscFor.lower {X : Type u} {C : Type u} {E : C → Type u}
    (h : IsWiscFor.{u, max w v} X E) : IsWiscFor.{u, w} X E :=
  h.of_univLE

/-- Lowering the cover universe in `Set.WiscAxiom` along `[UnivLE.{w, v}]`. -/
theorem WiscAxiom.of_univLE [UnivLE.{w, v}] (h : WiscAxiom.{u, v}) : WiscAxiom.{u, w} := by
  intro X
  obtain ⟨C, E, hE⟩ := h X
  exact ⟨C, E, hE.of_univLE⟩

/-- A `Sigma`-amalgamation of WISC families indexed along a surjection `e : J → I` is a common
WISC for every fiber `X i`. -/
theorem IsWiscFor.sigma_of_surjective {I J : Type u} (X : I → Type u)
    {C : J → Type u} (E : ∀ j : J, C j → Type u) {e : J → I} (he : Function.Surjective e)
    (hW : ∀ j : J, IsWiscFor.{u, v} (X (e j)) (E j)) (i : I) :
    IsWiscFor.{u, v} (X i) (fun jc : Σ j : J, C j ↦ E jc.1 jc.2) := by
  intro Y f hf
  obtain ⟨j, rfl⟩ := he i
  obtain ⟨c, g, hg⟩ := hW j Y f hf
  exact ⟨⟨j, c⟩, g, hg⟩

/-- Adding indices to a cover family preserves `Set.IsWiscFor`. -/
theorem IsWiscFor.of_comp_index {X C C' : Type u} {E : C → Type u} {E' : C' → Type u}
    (h : IsWiscFor.{u, v} X E) (ι : C → C')
    (hι : ∀ c : C, ∃ s : E' (ι c) → E c, Function.Surjective s) : IsWiscFor.{u, v} X E' := by
  intro Y f hf
  obtain ⟨c, g, hg⟩ := h Y f hf
  obtain ⟨s, hs⟩ := hι c
  exact ⟨ι c, g ∘ s, hg.comp hs⟩

end TransportAndClosure

section WitnessesAndSharpness

/-- Constructive WISC witness for the empty type `PEmpty.{u + 1}`: a singleton index family
pointing to `PEmpty` works because every map into `PEmpty` has empty domain. -/
theorem isWiscFor_pempty :
    IsWiscFor.{u, v} PEmpty.{u + 1} (fun _ : PUnit.{u + 1} ↦ PEmpty.{u + 1}) := by
  intro Y f _
  refine ⟨PUnit.unit, fun e ↦ PEmpty.elim e, fun x ↦ PEmpty.elim x⟩

/-- Constructive WISC witness for `PUnit.{u + 1}`: the singleton cover by `PUnit` suffices for
every surjection onto `PUnit` in any universe `v`. -/
theorem isWiscFor_punit :
    IsWiscFor.{u, v} PUnit.{u + 1} (fun _ : PUnit.{u + 1} ↦ PUnit.{u + 1}) := by
  intro Y f hf
  obtain ⟨y, _⟩ := hf PUnit.unit
  refine ⟨PUnit.unit, fun _ ↦ y, fun x ↦ ?_⟩
  cases x
  exact ⟨PUnit.unit, rfl⟩

/-- Constructive WISC witness for `ULift.{u} Bool` without `Classical.choice`, built by finite
case elimination on `true` and `false`. -/
theorem isWiscFor_bool :
    IsWiscFor.{u, v} (ULift.{u} Bool) (fun _ : PUnit.{u + 1} ↦ ULift.{u} Bool) := by
  intro Y f hf
  obtain ⟨yTrue, hyTrue⟩ := hf (ULift.up true)
  obtain ⟨yFalse, hyFalse⟩ := hf (ULift.up false)
  refine ⟨PUnit.unit, fun b ↦ if b.down then yTrue else yFalse, fun x ↦ ?_⟩
  rcases x with ⟨b⟩
  cases b
  · exact ⟨ULift.up false, hyFalse⟩
  · exact ⟨ULift.up true, hyTrue⟩

/-- Constructive WISC witness for `ULift.{u} (Fin n)` without `Classical.choice`, obtained by
induction on `n`. -/
theorem isWiscFor_fin (n : Nat) :
    IsWiscFor.{u, v} (ULift.{u} (Fin n)) (fun _ : PUnit.{u + 1} ↦ ULift.{u} (Fin n)) := by
  intro Y f hf
  have hsec : ∀ k ≤ n, ∃ g : ∀ i : Fin n, i.val < k → Y,
      ∀ i : Fin n, (hi : i.val < k) → f (g i hi) = ULift.up i := by
    intro k hk
    induction k with
    | zero => exact ⟨fun i hi ↦ False.elim (Nat.not_lt_zero i.val hi), fun i hi ↦ by simp at hi⟩
    | succ k ih =>
      obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨yk, hyk⟩ := hf (ULift.up ⟨k, hk⟩)
      refine ⟨fun i hi ↦ if h : i.val < k then g i h else yk, fun i hi ↦ ?_⟩
      by_cases hlt : i.val < k
      · simp only [hlt, ↓reduceDIte]
        exact hg i hlt
      · simp only [hlt, ↓reduceDIte]
        have heq : i.val = k := Nat.eq_of_lt_succ_of_not_lt hi hlt
        have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
        rw [hi_eq]
        exact hyk
  obtain ⟨g, hg⟩ := hsec n (Nat.le_refl n)
  refine ⟨PUnit.unit, fun i ↦ g i.down i.down.isLt, fun x ↦ ?_⟩
  exact ⟨x, hg x.down x.down.isLt⟩

/-- Under classical choice (`Function.surjInv`), every type `X : Type u` admits a singleton WISC
indexed by `PUnit.{u + 1}` with fiber `X`. -/
theorem wiscAxiom_of_classical : WiscAxiom.{u, v} := by
  intro X
  refine ⟨PUnit.{u + 1}, fun _ ↦ X, fun Y f hf ↦ ?_⟩
  exact ⟨PUnit.unit, Function.surjInv hf, Function.surjective_iff_hasRightInverse.mpr
    ⟨_root_.id, fun x ↦ Function.surjInv_eq hf x⟩⟩

/-- Sharpness obstruction: when `UnivLE.{u, v}` holds so `X : Type u` admits a `Type v`-copy
`Shrink.{v} X`, no empty index family `(E c)_{c : C}` can be a WISC for `X`. -/
theorem not_isWiscFor_of_isEmpty (X : Type u) {C : Type u} [IsEmpty C] (E : C → Type u)
    [UnivLE.{u, v}] : ¬ IsWiscFor.{u, v} X E := by
  intro h
  obtain ⟨c, _, _⟩ := h (Shrink.{v} X) (equivShrink.{v} X).symm (equivShrink.{v} X).symm.surjective
  exact IsEmpty.false c

/-- Sharpness obstruction: when `UnivLE.{u, v}` holds, a singleton family whose fiber is empty
cannot be a WISC for any nonempty type `X`. -/
theorem not_isWiscFor_pempty_fiber_of_nonempty (X : Type u) [Nonempty X] [UnivLE.{u, v}] :
    ¬ IsWiscFor.{u, v} X (fun _ : PUnit.{u + 1} ↦ PEmpty.{u + 1}) := by
  intro h
  obtain ⟨_, g, hg⟩ := h (Shrink.{v} X) (equivShrink.{v} X).symm (equivShrink.{v} X).symm.surjective
  obtain ⟨e, _⟩ := hg (Classical.arbitrary X)
  exact PEmpty.elim e

end WitnessesAndSharpness

end Set
