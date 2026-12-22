module

public import PaperLib.ModelTheory.ManySorted.Algebra.Basic
public import Mathlib.Logic.Relation

/-!
# Initial Many-Sorted Algebras and Conditional-Equational Quotients

Initiality predicates (`MSAlgebra.IsInitialFor`, `MSAlgebra.IsInitialPoly`, `MSAlgebra.IsInitial`,
`MSAlgebra.IsInitialIn`), uniqueness of initial algebras up to isomorphism in arbitrary classes,
initiality of the ground term algebra `termAlgebra sig`, inductive conditional-equational
congruence `EqCon E`, soundness of `EqCon E` in all models of `E`, and construction and universal
property of the quotient initial algebra `initialAlgebra E = T_sig / EqCon E` under standard Lean
axioms.

## Main declarations

- `ManySortedAlgebra.MSAlgebra.IsInitialFor`, `ManySortedAlgebra.MSAlgebra.IsInitialPoly`,
  `ManySortedAlgebra.MSAlgebra.IsInitial`, `ManySortedAlgebra.MSAlgebra.IsInitialIn`
- `ManySortedAlgebra.msIso_of_isInitialFor`, `ManySortedAlgebra.msIso_of_isInitial`,
  `ManySortedAlgebra.msIso_of_isInitial'`, `ManySortedAlgebra.msIso_of_isInitialIn`
- `ManySortedAlgebra.termAlgebra.evalHom`, `ManySortedAlgebra.isInitial_termAlgebra`,
  `ManySortedAlgebra.isInitial_termAlgebra'`
- `ManySortedAlgebra.EqCon`, `ManySortedAlgebra.eqCon_sound`,
  `ManySortedAlgebra.initialAlgebra`, `ManySortedAlgebra.initialAlgebra_eval_eq`,
  `ManySortedAlgebra.initialAlgebra_mk_eq_iff`, `ManySortedAlgebra.initialAlgebra_models_condEq`,
  `ManySortedAlgebra.initialAlgebra.quotHom`, `ManySortedAlgebra.initialAlgebra.lift`,
  `ManySortedAlgebra.initialAlgebra.uniqueHom`, `ManySortedAlgebra.isInitial_initialAlgebra`,
  `ManySortedAlgebra.isInitial_initialAlgebra_empty`

## References

* Răzvan Diaconescu, *Non-determinsitic algebraic rewriting as adjunction*, arXiv:2204.12133
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace ManySortedAlgebra

universe u v v' v₁ v₂

namespace MSAlgebra

/-- Initiality of `A` in an arbitrary class `C : MSAlgebra.{u, v} sig → Prop` of `sig`-algebras. -/
@[expose] def IsInitialFor {sig : MSASignature.{u}} (C : MSAlgebra.{u, v} sig → Prop)
    (A : MSAlgebra.{u, v} sig) : Prop :=
  C A ∧ ∀ (B : MSAlgebra.{u, v} sig), C B → Nonempty (Unique (MSHom A B))

lemma isInitialFor_iff {sig : MSASignature.{u}}
    (C : MSAlgebra.{u, v} sig → Prop) (A : MSAlgebra.{u, v} sig) :
    A.IsInitialFor C ↔
      C A ∧ ∀ (B : MSAlgebra.{u, v} sig), C B → Nonempty (Unique (MSHom A B)) := Iff.rfl

/-- Universe-polymorphic initiality of `A` into `sig`-algebras in universe `v'`. -/
@[expose] def IsInitialPoly {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) : Prop :=
  ∀ (B : MSAlgebra.{u, v'} sig), Nonempty (Unique (MSHom A B))

/-- Fixed-universe initiality of `A` in `MSAlgebra.{u, v} sig`. -/
@[expose] def IsInitial {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) : Prop :=
  ∀ (B : MSAlgebra.{u, v} sig), Nonempty (Unique (MSHom A B))

/-- Universe-polymorphic initiality among `sig`-algebras satisfying conditional equations `E`. -/
@[expose] def IsInitialIn {sig : MSASignature.{u}} (E : Set (CondEq sig))
    (A : MSAlgebra.{u, v} sig) : Prop :=
  (∀ c ∈ E, c.HoldsIn A) ∧
    ∀ (B : MSAlgebra.{u, v'} sig), (∀ c ∈ E, c.HoldsIn B) → Nonempty (Unique (MSHom A B))

/-- Extracts fixed-universe initiality from universe-polymorphic initiality. -/
lemma IsInitialPoly.isInitial {sig : MSASignature.{u}} {A : MSAlgebra.{u, v} sig}
    (h : A.IsInitialPoly.{u, v, v}) : A.IsInitial := h

end MSAlgebra

private def isoOfUniqueHoms {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (uAB : Unique (MSHom A B)) (uBA : Unique (MSHom B A))
    (uAA : Unique (MSHom A A)) (uBB : Unique (MSHom B B)) : MSIso A B where
  hom := uAB.default; inv := uBA.default
  hom_inv_id := (uAA.uniq (uBA.default.comp uAB.default)).trans (uAA.uniq (MSHom.id A)).symm
  inv_hom_id := (uBB.uniq (uAB.default.comp uBA.default)).trans (uBB.uniq (MSHom.id B)).symm

/-- Any two algebras initial for the same class `C` of `sig`-algebras are isomorphic. -/
theorem msIso_of_isInitialFor {sig : MSASignature.{u}} {C : MSAlgebra.{u, v} sig → Prop}
    {A B : MSAlgebra.{u, v} sig} (hA : A.IsInitialFor C) (hB : B.IsInitialFor C) :
    Nonempty (MSIso A B) := by
  obtain ⟨uAB⟩ := hA.2 B hB.1; obtain ⟨uBA⟩ := hB.2 A hA.1
  obtain ⟨uAA⟩ := hA.2 A hA.1; obtain ⟨uBB⟩ := hB.2 B hB.1
  exact ⟨isoOfUniqueHoms uAB uBA uAA uBB⟩

/-- Any two universe-polymorphic initial `sig`-algebras are isomorphic. -/
theorem msIso_of_isInitial {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (hAB : A.IsInitialPoly.{u, v₁, v₂})
    (hAA : A.IsInitialPoly.{u, v₁, v₁}) (hBA : B.IsInitialPoly.{u, v₂, v₁})
    (hBB : B.IsInitialPoly.{u, v₂, v₂}) : Nonempty (MSIso A B) := by
  obtain ⟨uAB⟩ := hAB B; obtain ⟨uBA⟩ := hBA A; obtain ⟨uAA⟩ := hAA A; obtain ⟨uBB⟩ := hBB B
  exact ⟨isoOfUniqueHoms uAB uBA uAA uBB⟩

/-- Any two fixed-universe initial `sig`-algebras are isomorphic. -/
theorem msIso_of_isInitial' {sig : MSASignature.{u}} {A B : MSAlgebra.{u, v} sig}
    (hA : A.IsInitial) (hB : B.IsInitial) : Nonempty (MSIso A B) :=
  msIso_of_isInitial hA hA hB hB

/-- Any two `E`-initial `sig`-algebras are isomorphic. -/
theorem msIso_of_isInitialIn {sig : MSASignature.{u}} (E : Set (CondEq sig))
    {A : MSAlgebra.{u, v₁} sig} {B : MSAlgebra.{u, v₂} sig}
    (hAB : A.IsInitialIn.{u, v₁, v₂} E) (hAA : A.IsInitialIn.{u, v₁, v₁} E)
    (hBA : B.IsInitialIn.{u, v₂, v₁} E) (hBB : B.IsInitialIn.{u, v₂, v₂} E) :
    Nonempty (MSIso A B) := by
  obtain ⟨uAB⟩ := hAB.2 B hBA.1; obtain ⟨uBA⟩ := hBA.2 A hAB.1
  obtain ⟨uAA⟩ := hAA.2 A hAB.1; obtain ⟨uBB⟩ := hBB.2 B hBA.1
  exact ⟨isoOfUniqueHoms uAB uBA uAA uBB⟩

/-- Evaluation homomorphism from `termAlgebra sig` into any `sig`-algebra `B`. -/
@[expose] def termAlgebra.evalHom {sig : MSASignature.{u}} (B : MSAlgebra.{u, v} sig) :
    MSHom (termAlgebra sig) B where
  toFun _ t := B.eval t
  map_op' f (args : ArgList (GroundTerm sig) _) := by
    change B.eval (.app f args) = B.op f (args.map (fun _ t ↦ B.eval t))
    rw [MSAlgebra.eval_app, MSAlgebra.evalArgList_eq_map]

@[simp] lemma termAlgebra.evalHom_apply {sig : MSASignature.{u}} (B : MSAlgebra.{u, v} sig)
    {s : sig.Sorts} (t : GroundTerm sig s) : termAlgebra.evalHom B s t = B.eval t := rfl

/-- `termAlgebra sig` is universe-polymorphically initial among all `sig`-algebras. -/
theorem isInitial_termAlgebra (sig : MSASignature.{u}) :
    (termAlgebra sig).IsInitialPoly.{u, u, v} := by
  intro B; refine ⟨{ default := termAlgebra.evalHom B, uniq := fun h ↦ ?_ }⟩
  ext s (t : GroundTerm sig s); change h s t = B.eval t
  conv_lhs => rw [← termAlgebra_eval_eq sig t]
  exact h.term_pres t

/-- `termAlgebra sig` is initial in `MSAlgebra.{u, u} sig`. -/
theorem isInitial_termAlgebra' (sig : MSASignature.{u}) : (termAlgebra sig).IsInitial :=
  (isInitial_termAlgebra sig).isInitial

/-- Inductive congruence generated on `GroundTerm sig` by a set `E` of conditional equations. -/
inductive EqCon {sig : MSASignature.{u}} (E : Set (CondEq sig)) :
    ∀ s : sig.Sorts, GroundTerm sig s → GroundTerm sig s → Prop where
  /-- Reflexivity of `E`-congruence. -/
  | refl {s : sig.Sorts} (t : GroundTerm sig s) : EqCon E s t t
  /-- Symmetry of `E`-congruence. -/
  | symm {s : sig.Sorts} {t₁ t₂ : GroundTerm sig s} : EqCon E s t₁ t₂ → EqCon E s t₂ t₁
  /-- Transitivity of `E`-congruence. -/
  | trans {s : sig.Sorts} {t₁ t₂ t₃ : GroundTerm sig s} :
      EqCon E s t₁ t₂ → EqCon E s t₂ t₃ → EqCon E s t₁ t₃
  /-- Compatibility with operation symbols. -/
  | cong {w : List sig.Sorts} {s : sig.Sorts} (f : sig.op w s)
      {args₁ args₂ : ArgList (GroundTerm sig) w} :
      ArgList.All₂ (EqCon E) args₁ args₂ → EqCon E s (.app f args₁) (.app f args₂)
  /-- Closure under ground instances of conditional equations in `E`. -/
  | rule {c : CondEq sig} (hc : c ∈ E) (σ : ∀ s, c.vars s → GroundTerm sig s) :
      (∀ a ∈ c.premises,
        EqCon E a.sort
          (((MSTerm.equivGroundAddConstants sig c.vars a.sort).symm a.lhs).subst σ)
          (((MSTerm.equivGroundAddConstants sig c.vars a.sort).symm a.rhs).subst σ)) →
      EqCon E c.sort
        (((MSTerm.equivGroundAddConstants sig c.vars c.sort).symm c.lhs).subst σ)
        (((MSTerm.equivGroundAddConstants sig c.vars c.sort).symm c.rhs).subst σ)

private lemma eqvGen_eqCon_iff {sig : MSASignature.{u}} (E : Set (CondEq sig))
    {s : sig.Sorts} {t₁ t₂ : GroundTerm sig s} :
    Relation.EqvGen (EqCon E s) t₁ t₂ ↔ EqCon E s t₁ t₂ := by
  refine ⟨fun h ↦ ?_, Relation.EqvGen.rel _ _⟩
  induction h with
  | rel _ _ h => exact h | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm ih | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Soundness of `EqCon E` in any `sig`-algebra modeling `E`. -/
theorem eqCon_sound {sig : MSASignature.{u}} {E : Set (CondEq sig)}
    {B : MSAlgebra.{u, v} sig} (hB : ∀ c ∈ E, c.HoldsIn B)
    {s : sig.Sorts} {t₁ t₂ : GroundTerm sig s} (h : EqCon E s t₁ t₂) :
    B.eval t₁ = B.eval t₂ := by
  induction h using EqCon.rec
    (motive_2 := fun {w} xs ys _ ↦ B.evalArgList xs = B.evalArgList ys) with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong f _ ih => simp only [MSAlgebra.eval_app, ih]
  | @rule c hc σ _ ih =>
      have hconcl := hB c hc (fun s x ↦ B.eval (σ s x)) (fun a ha ↦ by
        rw [B.expandConstants_eval_subst σ a.lhs, B.expandConstants_eval_subst σ a.rhs]
        exact ih a ha)
      rwa [B.expandConstants_eval_subst σ c.lhs, B.expandConstants_eval_subst σ c.rhs] at hconcl
  | nil => rfl
  | cons _ _ ih₁ ih₂ => simp only [MSAlgebra.evalArgList_cons]; rw [ih₁, ih₂]

/-- Quotient initial algebra `T_sig / EqCon E` for conditional equations `E`. -/
@[expose] def initialAlgebra {sig : MSASignature.{u}} (E : Set (CondEq sig)) :
    MSAlgebra.{u, u} sig where
  carrier s := Quot (EqCon E s)
  op {w s} f := ArgList.quotLift (w := w) (EqCon E) (fun _ ↦ EqCon.refl)
    (fun args ↦ Quot.mk (EqCon E s) (.app f args))
    (fun _ _ hargs ↦ Quot.sound (.cong f hargs))

@[simp] theorem initialAlgebra_eval_eq {sig : MSASignature.{u}} (E : Set (CondEq sig)) :
    ∀ {s : sig.Sorts} (t : GroundTerm sig s),
      (initialAlgebra E).eval t = Quot.mk (EqCon E s) t := by
  intro s t; induction t using MSTerm.recOn_term with
  | hvar e => exact PEmpty.elim e
  | happ _ args ih =>
      rw [MSAlgebra.eval_app, MSAlgebra.evalArgList_eq_map, ArgList.map_congr ih]
      exact ArgList.quotLift_map _ _ _ _ args

/-- Equality of quotient classes in `initialAlgebra E` is equivalent to `EqCon E`. -/
theorem initialAlgebra_mk_eq_iff {sig : MSASignature.{u}} (E : Set (CondEq sig))
    {s : sig.Sorts} {t₁ t₂ : GroundTerm sig s} :
    Quot.mk (EqCon E s) t₁ = Quot.mk (EqCon E s) t₂ ↔ EqCon E s t₁ t₂ :=
  Quot.eq.trans (eqvGen_eqCon_iff E)

/-- The quotient initial algebra `initialAlgebra E` models every conditional equation in `E`. -/
theorem initialAlgebra_models_condEq {sig : MSASignature.{u}} (E : Set (CondEq sig)) :
    ∀ c ∈ E, c.HoldsIn (initialAlgebra E) := by
  intro c hc θ hprem
  have hrep : ∀ s (x : c.vars s), ∃ t : GroundTerm sig s, Quot.mk (EqCon E s) t = θ s x :=
    fun s x ↦ Quot.exists_rep (θ s x)
  choose σ hσ using hrep
  have hθ : θ = fun s x ↦ (initialAlgebra E).eval (σ s x) := by
    funext s x; rw [initialAlgebra_eval_eq, hσ s x]
  rw [hθ] at hprem ⊢
  rw [(initialAlgebra E).expandConstants_eval_subst σ c.lhs,
    (initialAlgebra E).expandConstants_eval_subst σ c.rhs,
    initialAlgebra_eval_eq, initialAlgebra_eval_eq]
  apply Quot.sound
  refine EqCon.rule hc σ fun a ha ↦ ?_
  have ha' := hprem a ha
  rw [(initialAlgebra E).expandConstants_eval_subst σ a.lhs,
    (initialAlgebra E).expandConstants_eval_subst σ a.rhs] at ha'
  let s₀ : sig.Sorts := a.sort
  let lhs' : GroundTerm sig s₀ :=
    ((MSTerm.equivGroundAddConstants sig c.vars s₀).symm a.lhs).subst σ
  let rhs' : GroundTerm sig s₀ :=
    ((MSTerm.equivGroundAddConstants sig c.vars s₀).symm a.rhs).subst σ
  have ha'' : (initialAlgebra E).eval lhs' = (initialAlgebra E).eval rhs' := ha'
  rw [initialAlgebra_eval_eq (E := E) lhs', initialAlgebra_eval_eq (E := E) rhs'] at ha''
  exact (eqvGen_eqCon_iff E).mp (Quot.eq.mp ha'')

/-- Canonical quotient homomorphism from `termAlgebra sig` onto `initialAlgebra E`. -/
@[expose] def initialAlgebra.quotHom {sig : MSASignature.{u}} (E : Set (CondEq sig)) :
    MSHom (termAlgebra sig) (initialAlgebra E) where
  toFun s t := Quot.mk (EqCon E s) t
  map_op' {w s} f (args : ArgList (GroundTerm sig) w) :=
    (ArgList.quotLift_map (EqCon E) (fun _ ↦ EqCon.refl)
      (fun xs ↦ Quot.mk (EqCon E s) (.app f xs))
      (fun _ _ hxs ↦ Quot.sound (.cong f hxs)) args).symm

@[simp] lemma initialAlgebra.quotHom_apply {sig : MSASignature.{u}} (E : Set (CondEq sig))
    {s : sig.Sorts} (t : GroundTerm sig s) :
    initialAlgebra.quotHom E s t = Quot.mk (EqCon E s) t := rfl

/-- Universal homomorphism out of `initialAlgebra E` into any `sig`-algebra `B` modeling `E`. -/
@[expose] def initialAlgebra.lift {sig : MSASignature.{u}} (E : Set (CondEq sig))
    {B : MSAlgebra.{u, v} sig} (hB : ∀ c ∈ E, c.HoldsIn B) :
    MSHom (initialAlgebra E) B where
  toFun _ := Quot.lift B.eval (fun _ _ h ↦ eqCon_sound hB h)
  map_op' {w s} f qs := by
    obtain ⟨args, rfl⟩ := ArgList.exists_map_quotMk (EqCon E) qs
    change Quot.lift B.eval _ (ArgList.quotLift (w := w) (EqCon E) (fun _ ↦ EqCon.refl)
      (fun xs ↦ Quot.mk (EqCon E s) (.app f xs)) (fun _ _ hxs ↦ Quot.sound (.cong f hxs))
      (args.map (fun _ ↦ Quot.mk _))) =
      B.op f ((args.map (fun _ ↦ Quot.mk _)).map (fun _ ↦ Quot.lift B.eval _))
    rw [ArgList.quotLift_map]; simp only [ArgList.map_comp, MSAlgebra.eval_app,
      MSAlgebra.evalArgList_eq_map]

@[simp] lemma initialAlgebra.lift_mk {sig : MSASignature.{u}} (E : Set (CondEq sig))
    {B : MSAlgebra.{u, v} sig} (hB : ∀ c ∈ E, c.HoldsIn B) {s : sig.Sorts}
    (t : GroundTerm sig s) : initialAlgebra.lift E hB s (Quot.mk (EqCon E s) t) = B.eval t := rfl

/-- Uniqueness of homomorphisms from `initialAlgebra E` to any `B` modeling `E`. -/
theorem initialAlgebra.uniqueHom {sig : MSASignature.{u}} (E : Set (CondEq sig))
    {B : MSAlgebra.{u, v} sig} (hB : ∀ c ∈ E, c.HoldsIn B) :
    Nonempty (Unique (MSHom (initialAlgebra E) B)) := by
  refine ⟨{ default := initialAlgebra.lift E hB, uniq := fun h ↦ ?_ }⟩
  ext s q
  obtain ⟨t, rfl⟩ := Quot.exists_rep (q : Quot (EqCon E s))
  rw [initialAlgebra.lift_mk, ← initialAlgebra_eval_eq E t, h.term_pres]

/-- `initialAlgebra E` is universe-polymorphically initial among all `sig`-algebras modeling `E`. -/
theorem isInitial_initialAlgebra {sig : MSASignature.{u}} (E : Set (CondEq sig)) :
    (initialAlgebra E).IsInitialIn.{u, u, v} E :=
  ⟨initialAlgebra_models_condEq E, fun _ hB ↦ initialAlgebra.uniqueHom E hB⟩

/-- For empty `E`, `initialAlgebra ∅` is universe-polymorphically initial in `MSAlgebra sig`. -/
theorem isInitial_initialAlgebra_empty (sig : MSASignature.{u}) :
    (initialAlgebra (∅ : Set (CondEq sig))).IsInitialPoly.{u, u, v} :=
  fun _ ↦ initialAlgebra.uniqueHom ∅ (fun _ h ↦ False.elim h)

end ManySortedAlgebra
