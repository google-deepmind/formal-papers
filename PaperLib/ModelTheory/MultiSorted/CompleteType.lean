module

public import PaperLib.ModelTheory.MultiSorted.WithConstants
public import Mathlib.Topology.Separation.Connected

import PaperLib.ModelTheory.MultiSorted.ElementaryMap

/-!
# Multi-Sorted Definable Sets and Stone Spaces of Complete Types

This module develops parameter-definable tuple sets (`MSDefinable`, `MSDefinableSet`) and
single-sort definable sets (`MSDefinable₁`) with their Boolean algebra structure, automorphism
invariance, and finite-support characterization, together with maximal consistent theories
(`MSTheory.IsMaximal`) and the Hausdorff totally disconnected Stone space `MSTheory.CompleteType`
of complete multi-sorted types.

## Main declarations

- `FirstOrder.MSLanguage.MSDefinable`, `FirstOrder.MSLanguage.MSDefinableSet`,
  `FirstOrder.MSLanguage.MSDefinable₁`: parameter-definable sets, Boolean algebra structure,
  automorphism invariance, and finite-support characterization.
- `FirstOrder.MSLanguage.MSTheory.IsMaximal`, `FirstOrder.MSLanguage.MSTheory.CompleteType`,
  `FirstOrder.MSLanguage.MSTheory.typeOf`, `FirstOrder.MSLanguage.CompleteTypeOver`: maximal
  satisfiable theories, complete types over theories and parameter subsets, clopen formula
  cylinders, `T2Space`, and `TotallyDisconnectedSpace`.
-/

@[expose] public section

section DefinableSets

/- Explicit universe variables parameterize symbol, sort, carrier, and arity universes. -/
universe u v u' v' w w₁ z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} (L : MSLanguage.{u, v, w} S) {M : S → Type w₁} [MSStructure L M]

/-- A set of `α`-tuples `X : Set (∀ s, α s → M s)` is `A`-definable in `M` if it is the
realization set of an `L[[fun s ↦ ↥(A s)]]`-formula in free variables `α`. -/
def MSDefinable (A : ∀ s, Set (M s)) {α : S → Type z₁} (X : Set (∀ s, α s → M s)) : Prop :=
  ∃ φ : L[[fun s ↦ ↥(A s)]].MSFormula α, X = { v | φ.Realize v }

/-- Single-sort `A`-definability of a subset `X : Set (M s)` by a `1`-variable bounded formula in
context `[s]` over `L[[fun r ↦ ↥(A r)]]`. -/
def MSDefinable₁ (A : ∀ s, Set (M s)) (s : S) (X : Set (M s)) : Prop :=
  ∃ φ : L[[fun r ↦ ↥(A r)]].MSBoundedFormula (fun _ ↦ Empty) [s],
    X = { x : M s | φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil) }

variable {L}

/-- Definitional unfolding of `MSDefinable`. -/
lemma msDefinable_def (A : ∀ s, Set (M s)) {α : S → Type z₁}
    (X : Set (∀ s, α s → M s)) :
    L.MSDefinable A X =
      (∃ φ : L[[fun s ↦ ↥(A s)]].MSFormula α, X = { v | φ.Realize v }) := rfl

/-- Characterization of `MSDefinable` via realization of an `L[[A]]`-formula. -/
@[grind =] lemma msDefinable_iff {A : ∀ s, Set (M s)} {α : S → Type z₁}
    {X : Set (∀ s, α s → M s)} :
    L.MSDefinable A X ↔ ∃ φ : L[[fun s ↦ ↥(A s)]].MSFormula α, X = { v | φ.Realize v } := Iff.rfl

/-- Definitional unfolding of `MSDefinable₁`. -/
lemma msDefinable₁_def (A : ∀ s, Set (M s)) (s : S) (X : Set (M s)) :
    L.MSDefinable₁ A s X =
      (∃ φ : L[[fun r ↦ ↥(A r)]].MSBoundedFormula (fun _ ↦ Empty) [s],
        X = { x : M s | φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil) }) := rfl

/-- Characterization of `MSDefinable₁` via realization of a single-variable `L[[A]]`-formula. -/
@[grind =] lemma msDefinable₁_iff {A : ∀ s, Set (M s)} {s : S} {X : Set (M s)} :
    L.MSDefinable₁ A s X ↔
      ∃ φ : L[[fun r ↦ ↥(A r)]].MSBoundedFormula (fun _ ↦ Empty) [s],
        X = { x : M s | φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil) } := Iff.rfl

/-- The empty set of `α`-tuples is `A`-definable. -/
lemma MSDefinable.empty {A : ∀ s, Set (M s)} {α : S → Type z₁} :
    L.MSDefinable A (∅ : Set (∀ s, α s → M s)) :=
  ⟨⊥, Set.ext fun _ ↦ by simp [MSFormula.realize_iff]⟩

/-- The universal set of `α`-tuples is `A`-definable. -/
lemma MSDefinable.univ {A : ∀ s, Set (M s)} {α : S → Type z₁} :
    L.MSDefinable A (Set.univ : Set (∀ s, α s → M s)) :=
  ⟨⊤, Set.ext fun _ ↦ by simp [MSFormula.realize_iff]⟩

/-- Complements preserve `MSDefinable`. -/
lemma MSDefinable.compl {A : ∀ s, Set (M s)} {α : S → Type z₁}
    {X : Set (∀ s, α s → M s)} (hX : L.MSDefinable A X) : L.MSDefinable A Xᶜ := by
  obtain ⟨φ, rfl⟩ := hX; exact ⟨∼φ, Set.ext fun _ ↦ by simp [MSFormula.realize_iff]⟩

/-- Binary intersections preserve `MSDefinable`. -/
lemma MSDefinable.inter {A : ∀ s, Set (M s)} {α : S → Type z₁}
    {X Y : Set (∀ s, α s → M s)} (hX : L.MSDefinable A X) (hY : L.MSDefinable A Y) :
    L.MSDefinable A (X ∩ Y) := by
  obtain ⟨φ, rfl⟩ := hX; obtain ⟨ψ, rfl⟩ := hY
  exact ⟨φ ⊓ ψ, Set.ext fun _ ↦ by simp [MSFormula.realize_iff]⟩

/-- Binary unions preserve `MSDefinable`. -/
lemma MSDefinable.union {A : ∀ s, Set (M s)} {α : S → Type z₁}
    {X Y : Set (∀ s, α s → M s)} (hX : L.MSDefinable A X) (hY : L.MSDefinable A Y) :
    L.MSDefinable A (X ∪ Y) := by
  obtain ⟨φ, rfl⟩ := hX; obtain ⟨ψ, rfl⟩ := hY
  exact ⟨φ ⊔ ψ, Set.ext fun _ ↦ by simp [MSFormula.realize_iff]⟩

/-- Set differences preserve `MSDefinable`. -/
lemma MSDefinable.sdiff {A : ∀ s, Set (M s)} {α : S → Type z₁}
    {X Y : Set (∀ s, α s → M s)} (hX : L.MSDefinable A X) (hY : L.MSDefinable A Y) :
    L.MSDefinable A (X \ Y) := hX.inter hY.compl

/-- Heyting implication preserves `MSDefinable`. -/
lemma MSDefinable.himp {A : ∀ s, Set (M s)} {α : S → Type z₁}
    {X Y : Set (∀ s, α s → M s)} (hX : L.MSDefinable A X) (hY : L.MSDefinable A Y) :
    L.MSDefinable A (X ⇨ Y) := by rw [himp_eq]; exact hY.union hX.compl

/-- `MSDefinable` is monotone with respect to enlarging the parameter family `A`. -/
lemma MSDefinable.mono {A B : ∀ s, Set (M s)} (hAB : A ≤ B) {α : S → Type z₁}
    {X : Set (∀ s, α s → M s)} (hX : L.MSDefinable A X) : L.MSDefinable B X := by
  obtain ⟨φ, rfl⟩ := hX
  let ι := LHom.mapConstants L (fun s (a : ↥(A s)) ↦ (⟨a.val, hAB s a.property⟩ : ↥(B s)))
  exact ⟨ι.onBoundedFormula φ, Set.ext fun v ↦ (ι.realize_onBoundedFormula φ v BVar.elimNil).symm⟩

variable (L) in
/-- Bundled `A`-definable subsets of `∀ s, α s → M s`, forming a `BooleanAlgebra`. -/
@[ext] structure MSDefinableSet (A : ∀ s, Set (M s)) (α : S → Type z₁) where
  /-- Underlying subset of `∀ s, α s → M s`. -/
  carrier : Set (∀ s, α s → M s)
  /-- Witness that `carrier` is `A`-definable in `L`. -/
  isDefinable' : L.MSDefinable A carrier

namespace MSDefinableSet

variable {A : ∀ s, Set (M s)} {α : S → Type z₁}

/- Global `SetLike` instance on `MSDefinableSet`. -/
/-- Coercion of an `MSDefinableSet` to `Set (∀ s, α s → M s)`. -/
instance instSetLike : SetLike (L.MSDefinableSet A α) (∀ s, α s → M s) where
  coe := MSDefinableSet.carrier
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr

/-- Subset partial order on `A`-definable sets. -/
instance instPartialOrder : PartialOrder (L.MSDefinableSet A α) :=
  .ofSetLike (L.MSDefinableSet A α)

/-- Universal `A`-definable set `⊤`. -/
instance instTop : Top (L.MSDefinableSet A α) := ⟨⟨Set.univ, MSDefinable.univ⟩⟩

/-- Empty `A`-definable set `⊥`. -/
instance instBot : Bot (L.MSDefinableSet A α) := ⟨⟨∅, MSDefinable.empty⟩⟩

/-- Union of `A`-definable sets. -/
instance instSup : Max (L.MSDefinableSet A α) :=
    ⟨fun D₁ D₂ ↦ ⟨D₁.carrier ∪ D₂.carrier, D₁.isDefinable'.union D₂.isDefinable'⟩⟩

/-- Intersection of `A`-definable sets. -/
instance instInf : Min (L.MSDefinableSet A α) :=
    ⟨fun D₁ D₂ ↦ ⟨D₁.carrier ∩ D₂.carrier, D₁.isDefinable'.inter D₂.isDefinable'⟩⟩

/-- Complement of an `A`-definable set. -/
instance instCompl : Compl (L.MSDefinableSet A α) := ⟨fun D ↦ ⟨D.carrierᶜ, D.isDefinable'.compl⟩⟩

/-- Set difference of `A`-definable sets. -/
instance instSDiff : SDiff (L.MSDefinableSet A α) :=
    ⟨fun D₁ D₂ ↦ ⟨D₁.carrier \ D₂.carrier, D₁.isDefinable'.sdiff D₂.isDefinable'⟩⟩

/-- Heyting implication on `A`-definable sets. -/
noncomputable instance instHImp : HImp (L.MSDefinableSet A α) :=
  ⟨fun D₁ D₂ ↦ ⟨D₁.carrier ⇨ D₂.carrier, D₁.isDefinable'.himp D₂.isDefinable'⟩⟩

/-- `L.MSDefinableSet A α` forms a Boolean algebra under set-theoretic operations. -/
noncomputable instance instBooleanAlgebra : BooleanAlgebra (L.MSDefinableSet A α) :=
  Function.Injective.booleanAlgebra SetLike.coe SetLike.coe_injective .rfl .rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Default `⊥` inhabitant of `L.MSDefinableSet A α`. -/
instance instInhabited : Inhabited (L.MSDefinableSet A α) := ⟨⊥⟩

/-- Coercion of `⊤ : L.MSDefinableSet A α` to `Set.univ`. -/
@[simp, norm_cast] lemma coe_top :
    ((⊤ : L.MSDefinableSet A α) : Set (∀ s, α s → M s)) = Set.univ := rfl

/-- Coercion of `⊥ : L.MSDefinableSet A α` to `∅`. -/
@[simp, norm_cast] lemma coe_bot :
    ((⊥ : L.MSDefinableSet A α) : Set (∀ s, α s → M s)) = ∅ := rfl

/-- Coercion of `D₁ ⊔ D₂` to the union `↑D₁ ∪ ↑D₂`. -/
@[simp, norm_cast] lemma coe_sup (D₁ D₂ : L.MSDefinableSet A α) :
    ((D₁ ⊔ D₂ : L.MSDefinableSet A α) : Set (∀ s, α s → M s)) = ↑D₁ ∪ ↑D₂ := rfl

/-- Coercion of `D₁ ⊓ D₂` to the intersection `↑D₁ ∩ ↑D₂`. -/
@[simp, norm_cast] lemma coe_inf (D₁ D₂ : L.MSDefinableSet A α) :
    ((D₁ ⊓ D₂ : L.MSDefinableSet A α) : Set (∀ s, α s → M s)) = ↑D₁ ∩ ↑D₂ := rfl

/-- Coercion of `Dᶜ` to the set complement `(↑D)ᶜ`. -/
@[simp, norm_cast] lemma coe_compl (D : L.MSDefinableSet A α) :
    ((Dᶜ : L.MSDefinableSet A α) : Set (∀ s, α s → M s)) = (↑D)ᶜ := rfl

/-- Coercion of `D₁ \ D₂` to the set difference `↑D₁ \ ↑D₂`. -/
@[simp, norm_cast] lemma coe_sdiff (D₁ D₂ : L.MSDefinableSet A α) :
    ((D₁ \ D₂ : L.MSDefinableSet A α) : Set (∀ s, α s → M s)) = ↑D₁ \ ↑D₂ := rfl

end MSDefinableSet

/-- The empty subset of `M s` is single-sort `A`-definable. -/
lemma MSDefinable₁.empty {A : ∀ s, Set (M s)} {s : S} :
    L.MSDefinable₁ A s (∅ : Set (M s)) := ⟨⊥, Set.ext fun _ ↦ by simp⟩

/-- The universal subset of `M s` is single-sort `A`-definable. -/
lemma MSDefinable₁.univ {A : ∀ s, Set (M s)} {s : S} :
    L.MSDefinable₁ A s (Set.univ : Set (M s)) := ⟨⊤, Set.ext fun _ ↦ by simp⟩

/-- Complements preserve `MSDefinable₁`. -/
lemma MSDefinable₁.compl {A : ∀ s, Set (M s)} {s : S} {X : Set (M s)}
    (hX : L.MSDefinable₁ A s X) : L.MSDefinable₁ A s Xᶜ := by
  obtain ⟨φ, rfl⟩ := hX; exact ⟨∼φ, Set.ext fun _ ↦ by simp⟩

/-- Binary intersections preserve `MSDefinable₁`. -/
lemma MSDefinable₁.inter {A : ∀ s, Set (M s)} {s : S} {X Y : Set (M s)}
    (hX : L.MSDefinable₁ A s X) (hY : L.MSDefinable₁ A s Y) : L.MSDefinable₁ A s (X ∩ Y) := by
  obtain ⟨φ, rfl⟩ := hX; obtain ⟨ψ, rfl⟩ := hY; exact ⟨φ ⊓ ψ, Set.ext fun _ ↦ by simp⟩

/-- Binary unions preserve `MSDefinable₁`. -/
lemma MSDefinable₁.union {A : ∀ s, Set (M s)} {s : S} {X Y : Set (M s)}
    (hX : L.MSDefinable₁ A s X) (hY : L.MSDefinable₁ A s Y) : L.MSDefinable₁ A s (X ∪ Y) := by
  obtain ⟨φ, rfl⟩ := hX; obtain ⟨ψ, rfl⟩ := hY; exact ⟨φ ⊔ ψ, Set.ext fun _ ↦ by simp⟩

/-- Any singleton `{a}` with `a ∈ A s` is single-sort `A`-definable. -/
lemma MSDefinable₁.singleton_of_mem {A : ∀ s, Set (M s)} {s : S} {a : M s} (ha : a ∈ A s) :
    L.MSDefinable₁ A s {a} := by
  refine ⟨.equal (.var (Sum.inr .zero)) (conTerm (⟨a, ha⟩ : ↥(A s))), Set.ext fun x ↦ ?_⟩
  change x = a ↔ x ∈ ({a} : Set (M s)); exact Set.mem_singleton_iff.symm

/-- `MSDefinable₁` is monotone with respect to enlarging the parameter family `A`. -/
lemma MSDefinable₁.mono {A B : ∀ s, Set (M s)} (hAB : A ≤ B) {s : S} {X : Set (M s)}
    (hX : L.MSDefinable₁ A s X) : L.MSDefinable₁ B s X := by
  obtain ⟨φ, rfl⟩ := hX
  let ι := LHom.mapConstants L (fun r (a : ↥(A r)) ↦ (⟨a.val, hAB r a.property⟩ : ↥(B r)))
  exact ⟨ι.onBoundedFormula φ, Set.ext fun x ↦
    (ι.realize_onBoundedFormula φ (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil)).symm⟩

/-- Language expansion preserves single-sort `A`-definability. -/
theorem LHom.msDefinable₁_of_isExpansionOn {L' : MSLanguage.{u', v', w} S} [MSStructure L' M]
    (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] {A : ∀ s, Set (M s)} {s : S} {X : Set (M s)}
    (hX : L.MSDefinable₁ A s X) : L'.MSDefinable₁ A s X := by
  obtain ⟨φ, rfl⟩ := hX
  exact ⟨(ϕ.addConstants (fun r ↦ ↥(A r))).onBoundedFormula φ, Set.ext fun x ↦
    ((ϕ.addConstants (fun r ↦ ↥(A r))).realize_onBoundedFormula φ
      (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil)).symm⟩

/-- Extensionality for sort-indexed bound-variable valuations `∀ ⦃r⦄, BVar Γ r → M₀ r`. -/
lemma bvarVal_ext {Γ : List S} {M₀ : S → Type*} {f₁ f₂ : ∀ ⦃r⦄, BVar Γ r → M₀ r}
    (h : ∀ {r} (u : BVar Γ r), f₁ u = f₂ u) : f₁ = f₂ := by
  funext r u; exact h u

/-- Post-composition of a singleton bound-variable valuation `BVar.cons x BVar.elimNil` with `h`. -/
lemma bvar_map_cons {M₁ M₂ : S → Type*} (h : ∀ r, M₁ r → M₂ r) {s : S} (x : M₁ s) :
    (fun ⦃r⦄ (u : BVar [s] r) ↦ h r (BVar.cons x BVar.elimNil u)) =
      BVar.cons (h s x) BVar.elimNil :=
  bvarVal_ext fun u ↦ match u with | .zero => rfl

/-- Decomposes single-sort `C`-definability into an `L`-formula evaluated at a `BVar Δ`-tuple. -/
theorem msDefinable₁_iff_exists_bvar_tuple {C : ∀ r, Set (M r)} {s : S} {X : Set (M s)} :
    L.MSDefinable₁ C s X ↔
      ∃ (Δ : List S) (c : ∀ ⦃r⦄, BVar Δ r → M r) (_ : ∀ ⦃r⦄ (u : BVar Δ r), c u ∈ C r)
        (ψ₀ : L.MSBoundedFormula (BVar Δ) [s]),
        X = { x : M s | ψ₀.Realize (fun _ u ↦ c u) (BVar.cons x BVar.elimNil) } := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨Δ, c, hc, ψ₀, hX⟩ ↦ ?_⟩
  · subst hφ
    let ψ := MSBoundedFormula.constantsVarsEquiv φ
    obtain ⟨Δ, g, ψ₀, hψ₀⟩ := MSBoundedFormula.exists_bvar_relabelFree ψ
    let c : ∀ ⦃r⦄, BVar Δ r → M r := fun ⦃_⦄ u ↦ (g u).elim Subtype.val Empty.elim
    have hc : ∀ ⦃r⦄ (u : BVar Δ r), c u ∈ C r := fun ⦃_⦄ u ↦ by
      dsimp [c]; cases g u with | inl a => exact a.property | inr e => exact e.elim
    refine ⟨Δ, c, hc, ψ₀, Set.ext fun x ↦ ?_⟩
    change φ.Realize _ _ ↔ ψ₀.Realize _ _
    refine (MSBoundedFormula.realize_constantsVarsEquiv (L := L)
      (fun _ (a : ↥(C _)) ↦ a.val) φ (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil)).symm.trans ?_
    change MSBoundedFormula.Realize ψ _ _ ↔ _
    rw [hψ₀, MSBoundedFormula.realize_relabelFree]
  · subst hX
    let φ : L[[fun r ↦ ↥(C r)]].MSBoundedFormula (fun _ ↦ Empty) [s] :=
      MSBoundedFormula.constantsVarsEquiv.symm (ψ₀.relabelFree fun ⦃_⦄ u ↦ Sum.inl ⟨c u, hc u⟩)
    refine ⟨φ, Set.ext fun x ↦ ?_⟩
    change ψ₀.Realize _ _ ↔ φ.Realize _ _
    refine Iff.symm <| (MSBoundedFormula.realize_constantsVarsEquiv (L := L)
      (fun _ (a : ↥(C _)) ↦ a.val) φ (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil)).symm.trans ?_
    rw [_root_.Equiv.apply_symm_apply, MSBoundedFormula.realize_relabelFree]
    rfl

/-- Finite-character characterization of `MSDefinable`: a tuple set is `A`-definable if and only if
it is `B`-definable for a finite parameter subset `B ≤ A`. -/
theorem msDefinable_iff_finitely_msDefinable {A : ∀ s, Set (M s)} {α : S → Type z₁}
    {X : Set (∀ s, α s → M s)} :
    L.MSDefinable A X ↔ ∃ B ≤ A, Finite (Σ s, ↥(B s)) ∧ L.MSDefinable B X := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨B, hBA, _, hB⟩ ↦ hB.mono hBA⟩
  subst hφ
  let ψ : L.MSFormula (fun r ↦ ↥(A r) ⊕ α r) := MSBoundedFormula.constantsVarsEquiv φ
  obtain ⟨Δ, g, ψ₀, hψ₀⟩ := MSBoundedFormula.exists_bvar_relabelFree ψ
  let toOpt : (Σ s, BVar Δ s) → Option (Σ s, M s) := fun ⟨s, u⟩ ↦
    match g u with | Sum.inl a => some ⟨s, a.val⟩ | Sum.inr _ => none
  let B : ∀ s, Set (M s) := fun s ↦ { m : M s | m ∈ A s ∧ some ⟨s, m⟩ ∈ Set.range toOpt }
  have hfin : Finite (Σ s, ↥(B s)) := by
    refine Finite.of_injective (fun ⟨s, ⟨m, hm⟩⟩ ↦ (⟨some ⟨s, m⟩, hm.2⟩ : ↥(Set.range toOpt)))
      fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h ↦ ?_
    cases Option.some.inj (Subtype.ext_iff.mp h); rfl
  let gB : ∀ ⦃r⦄, BVar Δ r → ↥(B r) ⊕ α r := fun ⦃r⦄ u ↦
    match hgu : g u with
    | Sum.inl a => Sum.inl ⟨a.val, a.property, ⟨⟨r, u⟩, by dsimp [toOpt]; rw [hgu]⟩⟩
    | Sum.inr b => Sum.inr b
  let φB : L[[fun s ↦ ↥(B s)]].MSFormula α :=
    MSBoundedFormula.constantsVarsEquiv.symm (ψ₀.relabelFree gB)
  refine ⟨B, fun _ _ hm ↦ hm.1, hfin, φB, Set.ext fun v ↦ ?_⟩
  change φ.Realize v ↔ φB.Realize v
  refine (MSBoundedFormula.realize_constantsVarsEquiv (L := L)
    (fun _ (a : ↥(A _)) ↦ a.val) φ v BVar.elimNil).symm.trans (Iff.trans ?_
    (MSBoundedFormula.realize_constantsVarsEquiv (L := L)
      (fun _ (b : ↥(B _)) ↦ b.val) φB v BVar.elimNil))
  change MSBoundedFormula.Realize ψ (fun r ↦ Sum.elim Subtype.val (v r)) BVar.elimNil ↔ _
  rw [_root_.Equiv.apply_symm_apply, hψ₀,
    MSBoundedFormula.realize_relabelFree, MSBoundedFormula.realize_relabelFree]
  exact Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize ψ₀)
    (funext fun _ ↦ funext fun u ↦ by dsimp [gB]; split <;> rename_i hgu <;> simp [hgu]) rfl)

/-- Finite-character characterization of `MSDefinable₁`: a subset of `M s` is `A`-definable if and
only if it is `B`-definable for a finite parameter subset `B ≤ A`. -/
theorem msDefinable₁_iff_finitely_msDefinable₁ {A : ∀ s, Set (M s)} {s : S} {X : Set (M s)} :
    L.MSDefinable₁ A s X ↔ ∃ B ≤ A, Finite (Σ r, ↥(B r)) ∧ L.MSDefinable₁ B s X := by
  refine ⟨fun hX ↦ ?_, fun ⟨B, hBA, _, hB⟩ ↦ hB.mono hBA⟩
  obtain ⟨Δ, c, hc, ψ₀, hXeq⟩ := msDefinable₁_iff_exists_bvar_tuple.mp hX
  let f : (Σ r, BVar Δ r) → Σ r, M r := fun ⟨r, u⟩ ↦ ⟨r, c u⟩
  let B : ∀ r, Set (M r) := fun r ↦ { m : M r | m ∈ A r ∧ (⟨r, m⟩ : Σ q, M q) ∈ Set.range f }
  have hfin : Finite (Σ r, ↥(B r)) := by
    refine Finite.of_injective (fun ⟨r, ⟨m, hm⟩⟩ ↦ (⟨⟨r, m⟩, hm.2⟩ : ↥(Set.range f)))
      fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ h ↦ ?_
    cases Subtype.ext_iff.mp h; rfl
  exact ⟨B, fun _ _ hm ↦ hm.1, hfin, msDefinable₁_iff_exists_bvar_tuple.mpr
    ⟨Δ, c, fun ⦃r⦄ u ↦ ⟨hc u, ⟨⟨r, u⟩, rfl⟩⟩, ψ₀, hXeq⟩⟩

/-- Automorphisms of `M` fixing `A` pointwise preserve every `A`-definable subset of `M s`. -/
theorem Equiv.mem_of_msDefinable₁ (g : M ≃[L] M) {A : ∀ s, Set (M s)}
    (hfix : ∀ r (a : M r), a ∈ A r → g r a = a)
    {s : S} {X : Set (M s)} (hX : L.MSDefinable₁ A s X) {x : M s} (hx : x ∈ X) :
    g s x ∈ X := by
  obtain ⟨Δ, c, hc, ψ₀, rfl⟩ := msDefinable₁_iff_exists_bvar_tuple.mp hX
  have hg := (g.realize_boundedFormula ψ₀ (fun r u ↦ c u) (BVar.cons x BVar.elimNil)).mpr hx
  exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀)
    (funext fun r ↦ funext fun u ↦ hfix r (c u) (hc u))
    (bvar_map_cons (fun r ↦ g r) x)) hg

@[instance_reducible] private def emptyBoolMSStructure :
    (MSLanguage.empty.{u, v, w} (ULift.{w} ℕ)).MSStructure (fun _ ↦ ULift.{w₁} Bool) :=
  ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} r ↦ r.elim⟩

private def uliftBoolNegEquiv : ULift.{w₁} Bool ≃ ULift.{w₁} Bool where
  toFun b := ⟨!b.down⟩
  invFun b := ⟨!b.down⟩
  left_inv := fun ⟨b⟩ ↦ by cases b <;> rfl
  right_inv := fun ⟨b⟩ ↦ by cases b <;> rfl

/-- Positive witness for `MSDefinable₁`: a nonempty proper subset of a nontrivial carrier is
parameter-definable. -/
theorem exists_msDefinable₁ :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M)
      (A : ∀ s, Set (M s)) (s : S) (X : Set (M s)) (_ : X.Nonempty) (_ : X ≠ Set.univ),
        L.MSDefinable₁ A s X := by
  let L₀ := MSLanguage.empty.{u, v, w} (ULift.{w} ℕ)
  let M₀ : ULift.{w} ℕ → Type w₁ := fun _ ↦ ULift.{w₁} Bool
  let inst₀ : L₀.MSStructure M₀ := emptyBoolMSStructure.{u, v, w, w₁}
  let _ : L₀.MSStructure M₀ := inst₀
  let s₀ : ULift.{w} ℕ := ULift.up 0
  let A₀ : ∀ r : ULift.{w} ℕ, Set (M₀ r) := fun _ ↦ {ULift.up true}
  have hproper : ({ULift.up true} : Set (M₀ s₀)) ≠ Set.univ := fun h ↦
    Bool.noConfusion (ULift.up.inj ((h.symm ▸ trivial :
      (ULift.up false : M₀ s₀) ∈ ({ULift.up true} : Set (M₀ s₀)))))
  exact ⟨ULift.{w} ℕ, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_bool,
    inst₀, A₀, s₀, {ULift.up true}, ⟨ULift.up true, rfl⟩, hproper,
    MSDefinable₁.singleton_of_mem (L := L₀) (A := A₀) (s := s₀) rfl⟩

/-- Negative witness for `MSDefinable₁`: `{true}` in `Bool` is not `∅`-definable over the empty
language. -/
theorem exists_not_msDefinable₁ :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M)
      (s : S) (Y : Set (M s)), ¬ L.MSDefinable₁ (fun _ ↦ ∅) s Y := by
  let L₀ := MSLanguage.empty.{u, v, w} (ULift.{w} ℕ)
  let M₀ : ULift.{w} ℕ → Type w₁ := fun _ ↦ ULift.{w₁} Bool
  let inst₀ : L₀.MSStructure M₀ := emptyBoolMSStructure.{u, v, w, w₁}
  let _ : L₀.MSStructure M₀ := inst₀
  let g : M₀ ≃[L₀] M₀ := ⟨fun _ ↦ uliftBoolNegEquiv, fun f _ ↦ f.elim, fun r _ ↦ r.elim⟩
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_bool,
    inst₀, ULift.up 0, {ULift.up true}, fun hdef ↦ ?_⟩
  have hmem := g.mem_of_msDefinable₁ (fun _ _ ha ↦ False.elim ha) hdef (x := ULift.up true) rfl
  exact Bool.noConfusion (ULift.up.inj hmem)

/-- Positive witness for `MSDefinable`: a nonempty proper tuple set over nontrivial carriers and
nontrivial variable index types is parameter-definable. -/
theorem exists_msDefinable :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M)
      (A : ∀ s, Set (M s)) (α : S → Type z₁) (_ : ∀ s, Nontrivial (α s))
      (X : Set (∀ s, α s → M s)) (_ : X.Nonempty) (_ : X ≠ Set.univ),
        L.MSDefinable A X := by
  let L₀ := MSLanguage.empty.{u, v, w} (ULift.{w} ℕ)
  let M₀ : ULift.{w} ℕ → Type w₁ := fun _ ↦ ULift.{w₁} Bool
  let inst₀ : L₀.MSStructure M₀ := emptyBoolMSStructure.{u, v, w, w₁}
  let _ : L₀.MSStructure M₀ := inst₀
  let s₀ : ULift.{w} ℕ := ULift.up 0
  let A₀ : ∀ r : ULift.{w} ℕ, Set (M₀ r) := fun _ ↦ {ULift.up true}
  let α₀ : ULift.{w} ℕ → Type z₁ := fun _ ↦ ULift.{z₁} ℕ
  let X₀ : Set (∀ s, α₀ s → M₀ s) := { v | v s₀ (ULift.up 0) = ULift.up true }
  have hproper : X₀ ≠ Set.univ := fun h ↦
    Bool.noConfusion (ULift.up.inj ((h.symm ▸ trivial : (fun _ _ ↦ ULift.up false) ∈ X₀)))
  let φ : (L₀.withConstants (fun r ↦ ↥(A₀ r))).MSFormula α₀ :=
    .equal (s := s₀) (.var (Sum.inl (ULift.up 0)))
      (conTerm (L := L₀) (⟨ULift.up true, rfl⟩ : ↥(A₀ s₀)))
  exact ⟨ULift.{w} ℕ, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_bool,
    inst₀, A₀, α₀, fun _ ↦ nontrivial_ulift_nat, X₀, ⟨fun _ _ ↦ ULift.up true, rfl⟩,
    hproper, φ, rfl⟩

/-- Negative witness for `MSDefinable`: a nontrivial coordinate fiber in `Bool` is not
`∅`-definable over the empty language. -/
theorem exists_not_msDefinable :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M)
      (α : S → Type z₁) (_ : ∀ s, Nontrivial (α s))
      (Y : Set (∀ s, α s → M s)), ¬ L.MSDefinable (fun _ ↦ ∅) Y := by
  let L₀ := MSLanguage.empty.{u, v, w} (ULift.{w} ℕ)
  let M₀ : ULift.{w} ℕ → Type w₁ := fun _ ↦ ULift.{w₁} Bool
  let inst₀ : L₀.MSStructure M₀ := emptyBoolMSStructure.{u, v, w, w₁}
  let _ : L₀.MSStructure M₀ := inst₀
  let A₀ : ∀ r : ULift.{w} ℕ, Set (M₀ r) := fun _ ↦ ∅
  let α₀ : ULift.{w} ℕ → Type z₁ := fun _ ↦ ULift.{z₁} ℕ
  let Y₀ : Set (∀ s, α₀ s → M₀ s) := { v | v (ULift.up 0) (ULift.up 0) = ULift.up true }
  let g : M₀ ≃[L₀] M₀ := ⟨fun _ ↦ uliftBoolNegEquiv, fun f _ ↦ f.elim, fun r _ ↦ r.elim⟩
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_bool, inst₀,
    α₀, fun _ ↦ nontrivial_ulift_nat, Y₀, fun ⟨φ, hφ⟩ ↦ ?_⟩
  let vt : ∀ s, α₀ s → M₀ s := fun _ _ ↦ ULift.up true
  let vf : ∀ s, α₀ s → M₀ s := fun _ _ ↦ ULift.up false
  have hvt : φ.Realize vt := (Set.ext_iff.mp hφ vt).mp rfl
  have htr : (MSBoundedFormula.constantsVarsEquiv φ).Realize
      (fun r ↦ Sum.elim Subtype.val (vt r)) (BVar.elimNil (M := M₀)) :=
    (MSBoundedFormula.realize_constantsVarsEquiv (L := L₀) (M := M₀)
      (fun r (a : ↥(A₀ r)) ↦ a.val) φ vt (BVar.elimNil (M := M₀))).mpr hvt
  have hgf := (g.realize_boundedFormula (MSBoundedFormula.constantsVarsEquiv φ)
    (fun r ↦ Sum.elim Subtype.val (vt r)) BVar.elimNil).mpr htr
  have heq : (fun r (x : ↥(A₀ r) ⊕ α₀ r) ↦ g r (Sum.elim Subtype.val (vt r) x)) =
      fun r ↦ Sum.elim Subtype.val (vf r) := by
    funext r x; cases x with
    | inl a => exact False.elim a.property
    | inr _ => rfl
  have hxs : (fun ⦃s⦄ (u : BVar [] s) ↦ g s (BVar.elimNil u)) = BVar.elimNil :=
    BVar.eq_elimNil _
  rw [heq, hxs] at hgf
  have hvf : φ.Realize vf := (MSBoundedFormula.realize_constantsVarsEquiv (L := L₀) (M := M₀)
    (fun r (a : ↥(A₀ r)) ↦ a.val) φ vf (BVar.elimNil (M := M₀))).mp hgf
  exact Bool.noConfusion (ULift.up.inj ((Set.ext_iff.mp hφ vf).mpr hvf))

end FirstOrder.MSLanguage

end DefinableSets

section CompleteTypesAndStoneSpace

/- Explicit universe variables parameterize symbol, sort, carrier, and variable universes. -/
universe u v w w₁ z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- A multi-sorted theory `T : L.MSTheory` is maximal consistent (`IsMaximal`) when it is
satisfiable and contains `φ` or `∼φ` for every `L`-sentence `φ`. -/
def MSTheory.IsMaximal (T : L.MSTheory) : Prop :=
  T.IsSatisfiable ∧ ∀ φ : L.MSSentence, φ ∈ T ∨ ∼φ ∈ T

/-- Definitional unfolding of `MSTheory.IsMaximal`. -/
lemma MSTheory.isMaximal_def (T : L.MSTheory) :
    T.IsMaximal = (T.IsSatisfiable ∧ ∀ φ : L.MSSentence, φ ∈ T ∨ ∼φ ∈ T) := rfl

/-- Characterization of `MSTheory.IsMaximal` via satisfiability and syntactic completeness. -/
@[grind =] lemma MSTheory.isMaximal_iff {T : L.MSTheory} :
    T.IsMaximal ↔ T.IsSatisfiable ∧ ∀ φ : L.MSSentence, φ ∈ T ∨ ∼φ ∈ T := Iff.rfl

/-- Every maximal consistent multi-sorted theory is complete. -/
theorem MSTheory.IsMaximal.isComplete {T : L.MSTheory} (hT : T.IsMaximal) : T.IsComplete := by
  refine ⟨hT.1, fun φ ↦ (hT.2 φ).imp (fun hφ M _ hM v xs ↦ ?_) (fun hφ M _ hM v xs ↦ ?_)⟩
  · rw [BVar.eq_elimNil xs, Subsingleton.elim v (fun _ ↦ Empty.elim)]; exact hM φ hφ
  · rw [BVar.eq_elimNil xs, Subsingleton.elim v (fun _ ↦ Empty.elim)]; exact hM (∼φ) hφ

/-- The complete theory of any small multi-sorted structure `M` is maximal consistent. -/
lemma isMaximal_completeTheory (M : S → Type w₁) [L.MSStructure M]
    [∀ s, Small.{max u v w} (M s)] : (L.completeTheory M).IsMaximal :=
  ⟨(isComplete_completeTheory (L := L) (M := M)).1, fun φ ↦ em (M ⊨ φ)⟩

/-- Positive witness for `MSTheory.IsMaximal` via a nontrivial carrier family over a nontrivial
sort type. -/
theorem MSTheory.exists_isMaximal :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M),
        (@completeTheory _ L M inst).IsMaximal := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type (max u v w) := fun _ ↦ ULift.{max u v w} ℕ
  let inst₀ : L₀.MSStructure M₀ :=
    ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} _ ↦ { x | ∀ i, x i = ULift.up 0 }⟩
  exact ⟨S₀, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_nat, inst₀,
    @isMaximal_completeTheory _ L₀ M₀ inst₀ (fun _ ↦ small_self _)⟩

/-- Negative witness for `MSTheory.IsMaximal`: the inconsistent theory `{⊥}` is not maximal. -/
theorem MSTheory.exists_not_isMaximal :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory), ¬ T.IsMaximal :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, binaryRelLang _, {(⊥ : _)},
    fun h ↦ MSTheory.not_isSatisfiable_singleton_bot h.1⟩

/-- A complete `α`-type over a multi-sorted theory `T : L.MSTheory` is a maximal consistent
`L[[α]]`-theory containing `(L.lhomWithConstants α).onTheory T`. -/
@[ext] structure MSTheory.CompleteType (T : L.MSTheory) (α : S → Type z₁) where
  /-- Underlying set of `L[[α]]`-sentences in the type. -/
  toTheory : L[[α]].MSTheory
  /-- Inclusion of `T` along `L →ᴸ L[[α]]`. -/
  subset' : (L.lhomWithConstants α).onTheory T ⊆ toTheory
  /-- Maximality and satisfiability of `toTheory`. -/
  isMaximal' : toTheory.IsMaximal

namespace MSTheory.CompleteType

variable {T : L.MSTheory} {α : S → Type z₁}

/- Global `SetLike` instance on `MSTheory.CompleteType T α`. -/
/-- Coercion of a complete type to `Set L[[α]].MSSentence`. -/
instance instSetLike : SetLike (T.CompleteType α) L[[α]].MSSentence where
  coe := CompleteType.toTheory
  coe_injective p q h := by cases p; cases q; congr

/-- Every complete type `p : T.CompleteType α` has a satisfiable underlying theory. -/
lemma isSatisfiable (p : T.CompleteType α) : p.toTheory.IsSatisfiable := p.isMaximal'.1

/-- Every sentence `φ` or its negation `∼φ` belongs to a complete type `p`. -/
lemma mem_or_not_mem (p : T.CompleteType α) (φ : L[[α]].MSSentence) :
    φ ∈ p ∨ ∼φ ∈ p := p.isMaximal'.2 φ

/-- Negation membership in a complete type `p`: `∼φ ∈ p ↔ φ ∉ p`. -/
@[simp] lemma mem_not_iff (p : T.CompleteType α) (φ : L[[α]].MSSentence) :
    ∼φ ∈ p ↔ φ ∉ p := by
  refine ⟨fun hnot hφ ↦ ?_, fun hnot ↦ (p.mem_or_not_mem φ).resolve_left hnot⟩
  obtain ⟨M₀, inst₀, hM₀⟩ := p.isSatisfiable
  let _ : L[[α]].MSStructure M₀ := inst₀
  exact hM₀ (∼φ) hnot (hM₀ φ hφ)

/-- Distinct complete types `p ≠ q` are separated by some sentence `φ ∈ p` with `∼φ ∈ q`. -/
lemma exists_mem_and_not_mem_of_ne {p q : T.CompleteType α} (hpq : p ≠ q) :
    ∃ φ : L[[α]].MSSentence, φ ∈ p ∧ ∼φ ∈ q := by
  have hex : ∃ ψ : L[[α]].MSSentence, ¬ (ψ ∈ p ↔ ψ ∈ q) := by
    by_contra hall; simp only [not_exists, Classical.not_not] at hall
    exact hpq (SetLike.ext hall)
  obtain ⟨ψ, hψ⟩ := hex
  by_cases hp : ψ ∈ p
  · exact ⟨ψ, hp, (q.mem_not_iff ψ).mpr fun hq ↦ hψ ⟨fun _ ↦ hq, fun _ ↦ hp⟩⟩
  · have hq : ψ ∈ q := by
      by_contra hq; exact hψ ⟨fun h ↦ False.elim (hp h), fun h ↦ False.elim (hq h)⟩
    exact ⟨∼ψ, (p.mem_not_iff ψ).mpr hp,
      (q.mem_not_iff (∼ψ)).mpr fun hnq ↦ (q.mem_not_iff ψ).mp hnq hq⟩

/- Global Stone `TopologicalSpace` instance on `T.CompleteType α`. -/
/-- Stone topology on `T.CompleteType α` generated by basic formula cylinders `{p | φ ∈ p}`. -/
instance instTopologicalSpace : TopologicalSpace (T.CompleteType α) :=
  TopologicalSpace.generateFrom (Set.range fun φ : L[[α]].MSSentence ↦ {p | φ ∈ p})

/-- Every formula cylinder `{p : T.CompleteType α | φ ∈ p}` is open in the Stone topology. -/
lemma isOpen_setOf_mem (φ : L[[α]].MSSentence) : IsOpen {p : T.CompleteType α | φ ∈ p} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨φ, rfl⟩

/-- The complement of the formula cylinder `{p | φ ∈ p}` is `{p | ∼φ ∈ p}`. -/
lemma compl_setOf_mem (φ : L[[α]].MSSentence) :
    ({p : T.CompleteType α | φ ∈ p})ᶜ = {p : T.CompleteType α | ∼φ ∈ p} := by ext; simp

/-- Every formula cylinder `{p : T.CompleteType α | φ ∈ p}` is clopen in the Stone topology. -/
theorem isClopen_setOf_mem (φ : L[[α]].MSSentence) : IsClopen {p : T.CompleteType α | φ ∈ p} :=
  ⟨isOpen_compl_iff.mp (by rw [compl_setOf_mem]; exact isOpen_setOf_mem (∼φ)),
    isOpen_setOf_mem φ⟩

/-- The space `T.CompleteType α` of complete multi-sorted types is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (T.CompleteType α) where
  t2 _ _ hpq := by
    obtain ⟨φ, hp, hq⟩ := exists_mem_and_not_mem_of_ne hpq
    refine ⟨{r | φ ∈ r}, {r | ∼φ ∈ r}, isOpen_setOf_mem φ, isOpen_setOf_mem (∼φ), hp, hq, ?_⟩
    rw [Set.disjoint_left]; intro r hr₁ hr₂; exact (r.mem_not_iff φ).mp hr₂ hr₁

/-- The space `T.CompleteType α` of complete multi-sorted types is totally disconnected. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (T.CompleteType α) where
  isTotallyDisconnected_univ C _ hC p hp q hq := by
    by_contra hpq
    obtain ⟨φ, hp', hq'⟩ := exists_mem_and_not_mem_of_ne hpq
    obtain ⟨r, _, hr₁, hr₂⟩ := hC _ _ (isOpen_setOf_mem φ) (isOpen_setOf_mem (∼φ))
      (fun r _ ↦ r.mem_or_not_mem φ) ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
    exact (r.mem_not_iff φ).mp hr₂ hr₁

end MSTheory.CompleteType

/-- Realized `α`-type `tp^M(v / T)` of a tuple `v : ∀ s, α s → M s` in a small model `M ⊨ T`. -/
def MSTheory.typeOf (T : L.MSTheory) {M : S → Type w₁} [L.MSStructure M] (hT : M ⊨ T)
    {α : S → Type z₁} [∀ s, Small.{max u v w z₁} (M s)] (v : ∀ s, α s → M s) :
    T.CompleteType α :=
  let _ : L[[α]].MSStructure M := MSStructure.withConstants (L := L) v
  have _ : (L.lhomWithConstants α).IsExpansionOn M := LHom.isExpansionOn_withConstants (L := L) v
  { toTheory := L[[α]].completeTheory M
    subset' := by
      rintro _ ⟨φ, hφ, rfl⟩; exact ((L.lhomWithConstants α).realize_onSentence φ).mpr (hT φ hφ)
    isMaximal' := isMaximal_completeTheory M }

/-- The underlying theory of `T.typeOf hT v` is the complete `L[[α]]`-theory of `M` expanded by
`v`. -/
lemma MSTheory.typeOf_toTheory (T : L.MSTheory) {M : S → Type w₁} [L.MSStructure M] (hT : M ⊨ T)
    {α : S → Type z₁} [∀ s, Small.{max u v w z₁} (M s)] (v : ∀ s, α s → M s) :
    (T.typeOf hT v).toTheory = @completeTheory S L[[α]] M (MSStructure.withConstants (L := L) v) :=
  rfl

/-- Membership in the realized type `T.typeOf hT v` is equivalent to satisfaction in `M` expanded
by `v`. -/
@[simp, grind =] lemma MSTheory.mem_typeOf_iff (T : L.MSTheory) {M : S → Type w₁}
    [L.MSStructure M] (hT : M ⊨ T) {α : S → Type z₁} [∀ s, Small.{max u v w z₁} (M s)]
    (v : ∀ s, α s → M s) (φ : L[[α]].MSSentence) :
    φ ∈ T.typeOf hT v ↔ @MSSentence.Realize S L[[α]] M (MSStructure.withConstants (L := L) v) φ :=
  Iff.rfl

/-- Space $S_\alpha^M(A)$ of complete `α`-types over a parameter subset `A : ∀ s, Set (M s)` in a
multi-sorted `L`-structure `M`. -/
abbrev CompleteTypeOver (L : MSLanguage.{u, v, w} S) {M : S → Type w₁} [L.MSStructure M]
    (A : ∀ s, Set (M s)) (α : S → Type z₁) : Type (max u v w w₁ z₁) :=
  (L[[fun s ↦ ↥(A s)]].completeTheory M).CompleteType α

end FirstOrder.MSLanguage

end CompleteTypesAndStoneSpace
