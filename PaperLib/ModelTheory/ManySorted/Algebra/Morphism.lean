module

public import PaperLib.ModelTheory.ManySorted.Algebra.Basic
public import Mathlib.Logic.Equiv.Basic

/-!
# Many-Sorted Signature Morphisms, Model Reducts, and Satisfaction Invariance

Signature morphisms (`MSASignatureHom`), category structure on `MSASignature`, variable pushforward
(`PushVar`), sentence and conditional-equation translations (`mapGroundTerm`, `mapEqAtom`,
`mapCondEq`, `mapSentence`), contravariant reduct functors on algebras and homomorphisms
(`MSAlgebra.reduct`, `MSHom.reduct`) with identity and composition laws (`reduct_id`,
`reduct_comp`), the Many-Sorted Satisfaction Lemma (`msSentence_realize_map`,
`condEq_holdsIn_map`), and concrete non-degenerate witnesses over naturals and lists under
standard Lean axioms.

## Main declarations

- `ManySortedAlgebra.MSASignatureHom`, `ManySortedAlgebra.instCategoryMSASignature`
- `ManySortedAlgebra.PushVar`, `ManySortedAlgebra.MSASignatureHom.addConstants`,
  `ManySortedAlgebra.MSASignatureHom.mapGroundTerm`,
  `ManySortedAlgebra.MSASignatureHom.mapEqAtom`, `ManySortedAlgebra.MSASignatureHom.mapCondEq`,
  `ManySortedAlgebra.MSASignatureHom.mapSentence`
- `ManySortedAlgebra.MSAlgebra.reduct`, `ManySortedAlgebra.MSAlgebra.reduct_id`,
  `ManySortedAlgebra.MSAlgebra.reduct_comp`, `ManySortedAlgebra.MSHom.reduct`,
  `ManySortedAlgebra.msSentence_realize_map`, `ManySortedAlgebra.condEq_holdsIn_map`
- `ManySortedAlgebra.NatListSort`, `ManySortedAlgebra.NatListOp`, `ManySortedAlgebra.natListSig`,
  `ManySortedAlgebra.natListAlg`, `ManySortedAlgebra.natListSnocAlg`,
  `ManySortedAlgebra.exists_nontrivial_msIso`,
  `ManySortedAlgebra.succInjCondEq_holdsIn_natListAlg`,
  `ManySortedAlgebra.not_consCommCondEq_holdsIn_natListAlg`,
  `ManySortedAlgebra.exists_bijection_not_msHom`

## References

* Răzvan Diaconescu, *Non-determinsitic algebraic rewriting as adjunction*, arXiv:2204.12133
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ManySortedAlgebra

universe u u₁ u₂ u₃ v v₁ v₂

/-- Morphism of many-sorted algebraic signatures `sig₁ → sig₂`. -/
@[ext] structure MSASignatureHom (sig₁ sig₂ : MSASignature.{u}) : Type u where
  /-- Map on sorts. -/
  onSort : sig₁.Sorts → sig₂.Sorts
  /-- Map on operation symbols, transporting arity list and output sort along `onSort`. -/
  onOp : ∀ {w : List sig₁.Sorts} {s : sig₁.Sorts},
    sig₁.op w s → sig₂.op (w.map onSort) (onSort s)

namespace MSASignatureHom

/-- Identity signature morphism on `sig`. -/
protected def id (sig : MSASignature.{u}) : MSASignatureHom sig sig where
  onSort := _root_.id
  onOp {w s} f := cast (congrArg (fun w' ↦ sig.op w' s) (List.map_id w).symm) f

@[simp] lemma id_onSort (sig : MSASignature.{u}) :
    (MSASignatureHom.id sig).onSort = _root_.id := rfl

@[simp] lemma id_onOp (sig : MSASignature.{u}) {w : List sig.Sorts} {s : sig.Sorts}
    (f : sig.op w s) :
    (MSASignatureHom.id sig).onOp f =
      cast (congrArg (fun w' ↦ sig.op w' s) (List.map_id w).symm) f := rfl

/-- Composition of signature morphisms `ψ ∘ φ`. -/
def comp {sig₁ sig₂ sig₃ : MSASignature.{u}}
    (ψ : MSASignatureHom sig₂ sig₃) (φ : MSASignatureHom sig₁ sig₂) :
    MSASignatureHom sig₁ sig₃ where
  onSort := ψ.onSort ∘ φ.onSort
  onOp {w s} f :=
    cast (congrArg (fun w' ↦ sig₃.op w' (ψ.onSort (φ.onSort s)))
      (List.map_map (g := ψ.onSort) (f := φ.onSort) (l := w))) (ψ.onOp (φ.onOp f))

@[simp] lemma comp_onSort {sig₁ sig₂ sig₃ : MSASignature.{u}}
    (ψ : MSASignatureHom sig₂ sig₃) (φ : MSASignatureHom sig₁ sig₂) :
    (ψ.comp φ).onSort = ψ.onSort ∘ φ.onSort := rfl

@[simp] lemma comp_onOp {sig₁ sig₂ sig₃ : MSASignature.{u}}
    (ψ : MSASignatureHom sig₂ sig₃) (φ : MSASignatureHom sig₁ sig₂)
    {w : List sig₁.Sorts} {s : sig₁.Sorts} (f : sig₁.op w s) :
    (ψ.comp φ).onOp f =
      cast (congrArg (fun w' ↦ sig₃.op w' (ψ.onSort (φ.onSort s)))
        (List.map_map (g := ψ.onSort) (f := φ.onSort) (l := w))) (ψ.onOp (φ.onOp f)) := rfl

private lemma onOp_cast {sig₁ sig₂ : MSASignature.{u}} (ψ : MSASignatureHom sig₁ sig₂)
    {w₁ w₂ : List sig₁.Sorts} (hw : w₁ = w₂) {s : sig₁.Sorts} (f : sig₁.op w₁ s) :
    HEq (ψ.onOp (cast (congrArg (fun w ↦ sig₁.op w s) hw) f)) (ψ.onOp f) := by subst hw; rfl

/-- Extensionality helper for `MSASignatureHom` via heterogeneous equality on `onOp`. -/
lemma ext_onOp {sig₁ sig₂ : MSASignature.{u}} {φ ψ : MSASignatureHom sig₁ sig₂}
    (hsort : φ.onSort = ψ.onSort)
    (hop : ∀ {w : List sig₁.Sorts} {s : sig₁.Sorts} (f : sig₁.op w s),
      HEq (φ.onOp f) (ψ.onOp f)) : φ = ψ := by
  cases φ with | mk s₁ o₁ => cases ψ with | mk s₂ o₂ =>
  dsimp at hsort; subst hsort; congr 1; funext w s f; exact eq_of_heq (hop f)

lemma congr_heq_onOp {sig₁ sig₂ : MSASignature.{u}} {φ ψ : MSASignatureHom sig₁ sig₂}
    (h : φ = ψ) {w : List sig₁.Sorts} {s : sig₁.Sorts} (f : sig₁.op w s) :
    HEq (φ.onOp f) (ψ.onOp f) := by subst h; rfl

@[simp] lemma id_comp {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂) :
    (MSASignatureHom.id sig₂).comp φ = φ := by
  refine ext_onOp rfl fun {w s} f ↦ ?_
  simp only [comp, id_onSort, id_onOp]
  exact (cast_heq _ _).trans (cast_heq _ (φ.onOp f))

@[simp] lemma comp_id {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂) :
    φ.comp (MSASignatureHom.id sig₁) = φ := by
  refine ext_onOp rfl fun {w s} f ↦ ?_
  simp only [comp, id_onSort, id_onOp]
  exact (cast_heq _ _).trans (onOp_cast φ (List.map_id w).symm f)

@[simp] lemma comp_assoc {sig₁ sig₂ sig₃ sig₄ : MSASignature.{u}}
    (χ : MSASignatureHom sig₃ sig₄) (ψ : MSASignatureHom sig₂ sig₃)
    (φ : MSASignatureHom sig₁ sig₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  refine ext_onOp rfl fun {w s} f ↦ ?_
  simp only [comp]
  let x := χ.onOp (ψ.onOp (φ.onOp f))
  have hl : HEq
      (cast (congrArg (fun w' ↦ sig₄.op w' (χ.onSort (ψ.onSort (φ.onSort s))))
        (List.map_map (g := χ.onSort ∘ ψ.onSort) (f := φ.onSort) (l := w)))
        (cast (congrArg (fun w' ↦ sig₄.op w' (χ.onSort (ψ.onSort (φ.onSort s))))
          (List.map_map (g := χ.onSort) (f := ψ.onSort) (l := w.map φ.onSort))) x)) x :=
    (cast_heq _ _).trans (cast_heq _ x)
  have hr : HEq
      (cast (congrArg (fun w' ↦ sig₄.op w' (χ.onSort (ψ.onSort (φ.onSort s))))
        (List.map_map (g := χ.onSort) (f := ψ.onSort ∘ φ.onSort) (l := w)))
        (χ.onOp (cast (congrArg (fun w' ↦ sig₃.op w' (ψ.onSort (φ.onSort s)))
          (List.map_map (g := ψ.onSort) (f := φ.onSort) (l := w))) (ψ.onOp (φ.onOp f))))) x :=
    (cast_heq _ _).trans
      (onOp_cast χ (List.map_map (g := ψ.onSort) (f := φ.onSort) (l := w)) (ψ.onOp (φ.onOp f)))
  exact hl.trans hr.symm

end MSASignatureHom

/-- Category structure on `MSASignature.{u}`. -/
instance instCategoryMSASignature :
    CategoryTheory.Category.{u, u + 1} MSASignature.{u} where
  Hom := MSASignatureHom; id := MSASignatureHom.id; comp φ ψ := MSASignatureHom.comp ψ φ
  id_comp _ := MSASignatureHom.comp_id _; comp_id _ := MSASignatureHom.id_comp _
  assoc _ _ _ := (MSASignatureHom.comp_assoc _ _ _).symm

/-- Covariant pushforward of a sort-indexed variable family `X` along `ρ : S₁ → S₂`. -/
inductive PushVar {S₁ : Type u₁} {S₂ : Type u₂} (ρ : S₁ → S₂) (X : S₁ → Type u₃) :
    S₂ → Type (max u₁ u₂ u₃) where
  /-- Canonical insertion `X s → PushVar ρ X (ρ s)`. -/
  | mk {s : S₁} : X s → PushVar ρ X (ρ s)

namespace PushVar

/-- Canonical equivalence between valuations of `PushVar ρ X` in `M` and of `X` in `M ∘ ρ`. -/
@[simps] def equivVal {S₁ : Type u₁} {S₂ : Type u₂} (ρ : S₁ → S₂) (X : S₁ → Type u₃)
    (M : S₂ → Type v) : (∀ t, PushVar ρ X t → M t) ≃ (∀ s, X s → M (ρ s)) where
  toFun v s x := v (ρ s) (.mk x)
  invFun u | _, .mk x => u _ x
  left_inv v := funext fun _ ↦ funext fun y ↦ by cases y; rfl
  right_inv _ := rfl

@[simp] lemma equivVal_symm_mk {S₁ : Type u₁} {S₂ : Type u₂} (ρ : S₁ → S₂) (X : S₁ → Type u₃)
    (M : S₂ → Type v) (u : ∀ s, X s → M (ρ s)) {s : S₁} (x : X s) :
    (equivVal ρ X M).symm u (ρ s) (.mk x) = u s x := rfl

end PushVar

namespace MSASignatureHom

/-- Extends `φ` to `sig₁.addConstants X → sig₂.addConstants (PushVar φ.onSort X)`. -/
def addConstants {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (X : sig₁.Sorts → Type u) :
    MSASignatureHom (sig₁.addConstants X) (sig₂.addConstants (PushVar φ.onSort X)) where
  onSort := φ.onSort
  onOp {w s} f := match w, s, f with
    | [], _, Sum.inl f => Sum.inl (φ.onOp f)
    | [], _, Sum.inr x => Sum.inr (.mk x)
    | _ :: _, _, f => φ.onOp f

@[simp] lemma addConstants_onSort {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (X : sig₁.Sorts → Type u) : (φ.addConstants X).onSort = φ.onSort := rfl

@[simp] lemma addConstants_onOp_inl {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (X : sig₁.Sorts → Type u) {s : sig₁.Sorts}
    (f : sig₁.op [] s) :
    (φ.addConstants X).onOp (w := []) (Sum.inl f : (sig₁.addConstants X).op [] s) =
      Sum.inl (φ.onOp f) := rfl

@[simp] lemma addConstants_onOp_inr {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (X : sig₁.Sorts → Type u) {s : sig₁.Sorts} (x : X s) :
    (φ.addConstants X).onOp (w := []) (Sum.inr x : (sig₁.addConstants X).op [] s) =
      Sum.inr (.mk x) := rfl

@[simp] lemma addConstants_onOp_injOp {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (X : sig₁.Sorts → Type u) {w : List sig₁.Sorts}
    {s : sig₁.Sorts} (f : sig₁.op w s) :
    (φ.addConstants X).onOp (sig₁.injOp f) = sig₂.injOp (φ.onOp f) := by cases w <;> rfl

mutual
  /-- Translates a ground term along `φ : MSASignatureHom sig₁ sig₂`. -/
  def mapGroundTerm {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂) :
      ∀ {s : sig₁.Sorts}, GroundTerm sig₁ s → GroundTerm sig₂ (φ.onSort s)
    | _, .var e => PEmpty.elim e
    | _, .app f args => .app (φ.onOp f) (mapGroundTermList φ args)

  /-- Translates an `ArgList` of ground terms along `φ : MSASignatureHom sig₁ sig₂`. -/
  def mapGroundTermList {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂) :
      ∀ {w : List sig₁.Sorts},
        ArgList (GroundTerm sig₁) w → ArgList (GroundTerm sig₂) (w.map φ.onSort)
    | _, .nil => .nil
    | _, .cons t ts => .cons (φ.mapGroundTerm t) (mapGroundTermList φ ts)
end

private lemma mapGroundTermList_eq_mapSort {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) :
    ∀ {w : List sig₁.Sorts} (args : ArgList (GroundTerm sig₁) w),
      mapGroundTermList φ args = args.mapSort φ.onSort (fun _ t ↦ φ.mapGroundTerm t)
  | _, .nil => rfl
  | _, .cons t ts => by simp [mapGroundTermList, mapGroundTermList_eq_mapSort φ ts]

@[simp] lemma mapGroundTerm_app {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    {w : List sig₁.Sorts} {s : sig₁.Sorts} (f : sig₁.op w s) (args : ArgList (GroundTerm sig₁) w) :
    φ.mapGroundTerm (.app f args) =
      .app (φ.onOp f) (args.mapSort φ.onSort (fun _ t ↦ φ.mapGroundTerm t)) := by
  rw [mapGroundTerm, mapGroundTermList_eq_mapSort]

/-- Translates a closed atomic equation along `φ : MSASignatureHom sig₁ sig₂`. -/
def mapEqAtom {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (a : EqAtom sig₁) : EqAtom sig₂ where
  sort := φ.onSort a.sort; lhs := φ.mapGroundTerm a.lhs; rhs := φ.mapGroundTerm a.rhs

@[simp] lemma mapEqAtom_sort {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (a : EqAtom sig₁) : (φ.mapEqAtom a).sort = φ.onSort a.sort := rfl

@[simp] lemma mapEqAtom_lhs {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (a : EqAtom sig₁) : (φ.mapEqAtom a).lhs = φ.mapGroundTerm a.lhs := rfl

@[simp] lemma mapEqAtom_rhs {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (a : EqAtom sig₁) : (φ.mapEqAtom a).rhs = φ.mapGroundTerm a.rhs := rfl

/-- Translates a conditional equation along `φ : MSASignatureHom sig₁ sig₂`. -/
def mapCondEq {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (c : CondEq sig₁) : CondEq sig₂ where
  vars := PushVar φ.onSort c.vars
  premises := c.premises.map (φ.addConstants c.vars).mapEqAtom
  sort := φ.onSort c.sort
  lhs := (φ.addConstants c.vars).mapGroundTerm c.lhs
  rhs := (φ.addConstants c.vars).mapGroundTerm c.rhs

@[simp] lemma mapCondEq_vars {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (c : CondEq sig₁) : (φ.mapCondEq c).vars = PushVar φ.onSort c.vars := rfl

@[simp] lemma mapCondEq_premises {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (c : CondEq sig₁) :
    (φ.mapCondEq c).premises = c.premises.map (φ.addConstants c.vars).mapEqAtom := rfl

@[simp] lemma mapCondEq_sort {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (c : CondEq sig₁) : (φ.mapCondEq c).sort = φ.onSort c.sort := rfl

@[simp] lemma mapCondEq_lhs {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (c : CondEq sig₁) :
    (φ.mapCondEq c).lhs = (φ.addConstants c.vars).mapGroundTerm c.lhs := rfl

@[simp] lemma mapCondEq_rhs {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (c : CondEq sig₁) :
    (φ.mapCondEq c).rhs = (φ.addConstants c.vars).mapGroundTerm c.rhs := rfl

/-- Translates a many-sorted sentence along `φ : MSASignatureHom sig₁ sig₂`. -/
def mapSentence : ∀ {sig₁ sig₂ : MSASignature.{u}}, MSASignatureHom sig₁ sig₂ →
    MSSentence sig₁ → MSSentence sig₂
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, φ, .eq a => .eq (φ.mapEqAtom a)
  | _, _, φ, .conj ρ₁ ρ₂ => .conj (φ.mapSentence ρ₁) (φ.mapSentence ρ₂)
  | _, _, φ, .disj ρ₁ ρ₂ => .disj (φ.mapSentence ρ₁) (φ.mapSentence ρ₂)
  | _, _, φ, .imp ρ₁ ρ₂ => .imp (φ.mapSentence ρ₁) (φ.mapSentence ρ₂)
  | _, _, φ, .neg ρ => .neg (φ.mapSentence ρ)
  | _, _, φ, .all X ρ => .all (PushVar φ.onSort X) ((φ.addConstants X).mapSentence ρ)
  | _, _, φ, .ex X ρ => .ex (PushVar φ.onSort X) ((φ.addConstants X).mapSentence ρ)

@[simp] lemma mapSentence_top {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂) :
    φ.mapSentence .top = .top := rfl

@[simp] lemma mapSentence_bot {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂) :
    φ.mapSentence .bot = .bot := rfl

@[simp] lemma mapSentence_eq {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (a : EqAtom sig₁) : φ.mapSentence (.eq a) = .eq (φ.mapEqAtom a) := rfl

@[simp] lemma mapSentence_conj {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (ρ₁ ρ₂ : MSSentence sig₁) :
    φ.mapSentence (.conj ρ₁ ρ₂) = .conj (φ.mapSentence ρ₁) (φ.mapSentence ρ₂) := rfl

@[simp] lemma mapSentence_disj {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (ρ₁ ρ₂ : MSSentence sig₁) :
    φ.mapSentence (.disj ρ₁ ρ₂) = .disj (φ.mapSentence ρ₁) (φ.mapSentence ρ₂) := rfl

@[simp] lemma mapSentence_imp {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (ρ₁ ρ₂ : MSSentence sig₁) :
    φ.mapSentence (.imp ρ₁ ρ₂) = .imp (φ.mapSentence ρ₁) (φ.mapSentence ρ₂) := rfl

@[simp] lemma mapSentence_neg {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (ρ : MSSentence sig₁) : φ.mapSentence (.neg ρ) = .neg (φ.mapSentence ρ) := rfl

@[simp] lemma mapSentence_all {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (X : sig₁.Sorts → Type u) (ρ : MSSentence (sig₁.addConstants X)) :
    φ.mapSentence (.all X ρ) =
      .all (PushVar φ.onSort X) ((φ.addConstants X).mapSentence ρ) := rfl

@[simp] lemma mapSentence_ex {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (X : sig₁.Sorts → Type u) (ρ : MSSentence (sig₁.addConstants X)) :
    φ.mapSentence (.ex X ρ) =
      .ex (PushVar φ.onSort X) ((φ.addConstants X).mapSentence ρ) := rfl

private lemma mapSentence_foldr_imp {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (ps : List (EqAtom sig₁)) (concl : MSSentence sig₁) :
    φ.mapSentence (ps.foldr (fun a acc ↦ .imp (.eq a) acc) concl) =
      (ps.map φ.mapEqAtom).foldr (fun a acc ↦ .imp (.eq a) acc) (φ.mapSentence concl) := by
  induction ps with | nil => rfl | cons a ps ih => simp [ih]

@[simp] lemma mapSentence_toMSSentence {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (c : CondEq sig₁) :
    φ.mapSentence c.toMSSentence = (φ.mapCondEq c).toMSSentence := by
  simp only [CondEq.toMSSentence_def, mapSentence_all, mapSentence_foldr_imp, mapSentence_eq,
    mapCondEq_vars, mapCondEq_premises, mapCondEq_sort, mapCondEq_lhs, mapCondEq_rhs]; rfl

end MSASignatureHom

/-- Contravariant reduct `A'|_φ` of a `sig₂`-algebra `A'` along `φ : MSASignatureHom sig₁ sig₂`. -/
def MSAlgebra.reduct {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    (A' : MSAlgebra.{u, v} sig₂) : MSAlgebra.{u, v} sig₁ where
  carrier s := A'.carrier (φ.onSort s)
  op f args := A'.op (φ.onOp f) (args.mapSort φ.onSort (fun _ x ↦ x))

@[simp] lemma MSAlgebra.reduct_carrier {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (A' : MSAlgebra.{u, v} sig₂) (s : sig₁.Sorts) :
    (A'.reduct φ).carrier s = A'.carrier (φ.onSort s) := rfl

@[simp] lemma MSAlgebra.reduct_op {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (A' : MSAlgebra.{u, v} sig₂)
    {w : List sig₁.Sorts} {s : sig₁.Sorts} (f : sig₁.op w s)
    (args : ArgList (A'.reduct φ).carrier w) :
    (A'.reduct φ).op f args = A'.op (φ.onOp f) (args.mapSort φ.onSort (fun _ x ↦ x)) := rfl

private lemma argList_cons_heq {S : Type u} {M : S → Type v} {s : S} {w₁ w₂ : List S}
    (hw : w₁ = w₂) (x : M s) {xs₁ : ArgList M w₁} {xs₂ : ArgList M w₂} (hxs : HEq xs₁ xs₂) :
    HEq (ArgList.cons x xs₁) (ArgList.cons x xs₂) := by
  subst hw; cases eq_of_heq hxs; rfl

private lemma mapSort_id_heq {S : Type u} {M : S → Type v} :
    ∀ {w : List S} (args : ArgList M w),
      HEq (args.mapSort (_root_.id : S → S) (fun _ x ↦ x)) args
  | [], .nil => HEq.rfl
  | _ :: w, .cons x xs => argList_cons_heq (List.map_id w) x (mapSort_id_heq xs)

private lemma mapSort_comp_heq {S₁ : Type u₁} {S₂ : Type u₂} {S₃ : Type u₃}
    (ψ : S₂ → S₃) (φ : S₁ → S₂) {M : S₃ → Type v} :
    ∀ {w : List S₁} (args : ArgList (fun s ↦ M (ψ (φ s))) w),
      HEq ((args.mapSort φ (fun _ x ↦ x)).mapSort ψ (fun _ x ↦ x))
        (args.mapSort (ψ ∘ φ) (fun _ x ↦ x))
  | [], .nil => HEq.rfl
  | _ :: w, .cons x xs =>
      argList_cons_heq (List.map_map (g := ψ) (f := φ) (l := w)) x (mapSort_comp_heq ψ φ xs)

/-- Reduct along the identity signature morphism is the identity on `MSAlgebra`. -/
@[simp] theorem MSAlgebra.reduct_id {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) :
    A.reduct (MSASignatureHom.id sig) = A := by
  refine MSAlgebra.ext rfl (heq_of_eq ?_)
  funext w s f args
  dsimp [MSAlgebra.reduct]
  have hop : ∀ (w₁ w₂ : List sig.Sorts) (hw : w₁ = w₂)
      (f₁ : sig.op w₁ s) (f₂ : sig.op w₂ s)
      (a₁ : ArgList A.carrier w₁) (a₂ : ArgList A.carrier w₂),
      HEq f₁ f₂ → HEq a₁ a₂ → A.op f₁ a₁ = A.op f₂ a₂ := by
    intro w₁ w₂ hw f₁ f₂ a₁ a₂ hf' ha'
    subst hw; cases eq_of_heq hf'; cases eq_of_heq ha'; rfl
  exact hop _ _ (List.map_id w) _ _ _ _ (cast_heq _ f) (mapSort_id_heq args)

/-- Reduct along a composite signature morphism `ψ ∘ φ` equals the iterated reduct
`(A.reduct ψ).reduct φ`. -/
@[simp] theorem MSAlgebra.reduct_comp {sig₁ sig₂ sig₃ : MSASignature.{u}}
    (ψ : MSASignatureHom sig₂ sig₃) (φ : MSASignatureHom sig₁ sig₂)
    (A : MSAlgebra.{u, v} sig₃) :
    (A.reduct ψ).reduct φ = A.reduct (ψ.comp φ) := by
  refine MSAlgebra.ext rfl (heq_of_eq ?_)
  funext w s f args
  dsimp [MSAlgebra.reduct]
  have hop : ∀ (w₁ w₂ : List sig₃.Sorts) (hw : w₁ = w₂)
      (f₁ : sig₃.op w₁ (ψ.onSort (φ.onSort s))) (f₂ : sig₃.op w₂ (ψ.onSort (φ.onSort s)))
      (a₁ : ArgList A.carrier w₁) (a₂ : ArgList A.carrier w₂),
      HEq f₁ f₂ → HEq a₁ a₂ → A.op f₁ a₁ = A.op f₂ a₂ := by
    intro w₁ w₂ hw f₁ f₂ a₁ a₂ hf' ha'
    subst hw; cases eq_of_heq hf'; cases eq_of_heq ha'; rfl
  exact hop _ _ (List.map_map (g := ψ.onSort) (f := φ.onSort) (l := w)) _ _ _ _
    (cast_heq _ _).symm (mapSort_comp_heq ψ.onSort φ.onSort args)

/-- Reduct of a `sig₂`-algebra homomorphism along `φ : MSASignatureHom sig₁ sig₂`. -/
def MSHom.reduct {sig₁ sig₂ : MSASignature.{u}} (φ : MSASignatureHom sig₁ sig₂)
    {A' : MSAlgebra.{u, v₁} sig₂} {B' : MSAlgebra.{u, v₂} sig₂} (h : MSHom A' B') :
    MSHom (A'.reduct φ) (B'.reduct φ) where
  toFun s x := h (φ.onSort s) x
  map_op' f args := by
    simp only [MSAlgebra.reduct_op, h.map_op]; congr 1; clear f
    induction args with | nil => rfl | cons _ _ ih => exact congrArg₂ ArgList.cons rfl ih

@[simp] lemma MSHom.reduct_apply {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) {A' : MSAlgebra.{u, v₁} sig₂}
    {B' : MSAlgebra.{u, v₂} sig₂} (h : MSHom A' B') (s : sig₁.Sorts)
    (x : A'.carrier (φ.onSort s)) : h.reduct φ s x = h (φ.onSort s) x := rfl

@[simp] lemma eval_mapGroundTerm {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (A' : MSAlgebra.{u, v} sig₂) :
    ∀ {s : sig₁.Sorts} (t : GroundTerm sig₁ s),
      A'.eval (φ.mapGroundTerm t) = (A'.reduct φ).eval t := by
  intro s t; induction t using MSTerm.recOn_term with
  | hvar e => exact PEmpty.elim e
  | happ f args ih =>
      simp only [MSASignatureHom.mapGroundTerm_app, MSAlgebra.eval_app, MSAlgebra.reduct_op,
        MSAlgebra.evalArgList_eq_map]
      congr 1; clear f
      induction args with
      | nil => rfl
      | cons x xs ih' =>
          cases ih with
          | cons h₁ h₂ =>
              let vx : A'.carrier (φ.onSort _) := (A'.reduct φ).eval x
              have hl : ArgList.map (fun _ t ↦ A'.eval t)
                  (ArgList.mapSort φ.onSort (fun _ t ↦ φ.mapGroundTerm t) (.cons x xs)) =
                  ArgList.cons (A'.eval (φ.mapGroundTerm x)) (ArgList.map (fun _ t ↦ A'.eval t)
                    (ArgList.mapSort φ.onSort (fun _ t ↦ φ.mapGroundTerm t) xs)) := rfl
              have hr : ArgList.mapSort φ.onSort (fun _ x ↦ x)
                  (ArgList.map (fun _ t ↦ (A'.reduct φ).eval t) (.cons x xs)) =
                  ArgList.cons vx (ArgList.mapSort φ.onSort (fun _ x ↦ x)
                    (ArgList.map (fun _ t ↦ (A'.reduct φ).eval t) xs)) := rfl
              rw [hl, hr, h₁]; exact congrArg (ArgList.cons vx) (ih' h₂)

lemma expandConstants_reduct_addConstants {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (X : sig₁.Sorts → Type u)
    (A' : MSAlgebra.{u, v} sig₂) (θ : ∀ t, PushVar φ.onSort X t → A'.carrier t) :
    (A'.expandConstants θ).reduct (φ.addConstants X) =
      (A'.reduct φ).expandConstants (PushVar.equivVal φ.onSort X A'.carrier θ) := by
  refine MSAlgebra.ext rfl ?_
  refine heq_of_eq (funext fun w ↦ funext fun s ↦ funext fun f ↦ funext fun args ↦ ?_)
  cases w with | nil => cases args; rcases f with f | x <;> rfl | cons a w' => rfl

/-- Satisfaction Lemma for many-sorted sentences along signature morphisms. -/
theorem msSentence_realize_map {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (A' : MSAlgebra.{u, v} sig₂) :
    ∀ (ρ : MSSentence sig₁), (φ.mapSentence ρ).Realize A' ↔ ρ.Realize (A'.reduct φ)
  | .top => by simp
  | .bot => by simp
  | .eq a => by simp
  | .conj ρ₁ ρ₂ => by simp [msSentence_realize_map φ A' ρ₁, msSentence_realize_map φ A' ρ₂]
  | .disj ρ₁ ρ₂ => by simp [msSentence_realize_map φ A' ρ₁, msSentence_realize_map φ A' ρ₂]
  | .imp ρ₁ ρ₂ => by simp [msSentence_realize_map φ A' ρ₁, msSentence_realize_map φ A' ρ₂]
  | .neg ρ => by simp [msSentence_realize_map φ A' ρ]
  | .all X ρ => by
      simp only [MSASignatureHom.mapSentence_all, MSSentence.realize_all]
      refine (PushVar.equivVal φ.onSort X A'.carrier).forall_congr fun θ ↦ ?_
      rw [msSentence_realize_map (φ.addConstants X) (A'.expandConstants θ) ρ,
        expandConstants_reduct_addConstants]
  | .ex X ρ => by
      simp only [MSASignatureHom.mapSentence_ex, MSSentence.realize_ex]
      refine (PushVar.equivVal φ.onSort X A'.carrier).exists_congr fun θ ↦ ?_
      rw [msSentence_realize_map (φ.addConstants X) (A'.expandConstants θ) ρ,
        expandConstants_reduct_addConstants]

/-- Satisfaction Lemma for conditional equations along signature morphisms. -/
theorem condEq_holdsIn_map {sig₁ sig₂ : MSASignature.{u}}
    (φ : MSASignatureHom sig₁ sig₂) (A' : MSAlgebra.{u, v} sig₂) (c : CondEq sig₁) :
    (φ.mapCondEq c).HoldsIn A' ↔ c.HoldsIn (A'.reduct φ) := by
  rw [← CondEq.realize_toMSSentence_iff, ← CondEq.realize_toMSSentence_iff,
    ← MSASignatureHom.mapSentence_toMSSentence]
  exact msSentence_realize_map φ A' c.toMSSentence

/-! ### Concrete Non-Degenerate Positive and Negative Witnesses -/

/-- Two-sort index type for natural numbers and lists of naturals. -/
inductive NatListSort : Type where
  /-- Sort of natural numbers. -/
  | nat : NatListSort
  /-- Sort of lists of natural numbers. -/
  | list : NatListSort

/-- Operation symbols over `NatListSort`: `zero`, `succ`, `nil`, and `cons`. -/
inductive NatListOp : List NatListSort → NatListSort → Type where
  /-- Constant `0 : nat`. -/
  | zero : NatListOp [] .nat
  /-- Unary successor `succ : nat → nat`. -/
  | succ : NatListOp [.nat] .nat
  /-- Empty list `nil : list`. -/
  | nil : NatListOp [] .list
  /-- List prepend `cons : nat × list → list`. -/
  | cons : NatListOp [.nat, .list] .list

/-- Two-sort signature over `NatListSort` and `NatListOp`. -/
@[reducible] def natListSig : MSASignature.{0} := ⟨NatListSort, NatListOp⟩

/-- Standard two-sorted algebra of `ℕ` and `List ℕ` over `natListSig`. -/
@[reducible] def natListAlg : MSAlgebra.{0, 0} natListSig where
  carrier
    | .nat => ℕ
    | .list => List ℕ
  op {w s} f args := match w, s, f, args with
    | _, _, .zero, _ => (0 : ℕ)
    | _, _, .succ, .cons n .nil => n + 1
    | _, _, .nil, _ => ([] : List ℕ)
    | _, _, .cons, .cons n (.cons xs .nil) => n :: xs

/-- Snoc-list two-sorted algebra of `ℕ` and `List ℕ` over `natListSig`. -/
@[reducible] def natListSnocAlg : MSAlgebra.{0, 0} natListSig where
  carrier
    | .nat => ℕ
    | .list => List ℕ
  op {w s} f args := match w, s, f, args with
    | _, _, .zero, _ => (0 : ℕ)
    | _, _, .succ, .cons n .nil => n + 1
    | _, _, .nil, _ => ([] : List ℕ)
    | _, _, .cons, .cons n (.cons xs .nil) => xs ++ [n]

@[simp] lemma natListAlg_zero : natListAlg.op NatListOp.zero .nil = (0 : ℕ) := rfl

@[simp] lemma natListAlg_succ (n : ℕ) :
    natListAlg.op NatListOp.succ (.cons n .nil) = n + 1 := rfl

@[simp] lemma natListAlg_nil : natListAlg.op NatListOp.nil .nil = ([] : List ℕ) := rfl

@[simp] lemma natListAlg_cons (n : ℕ) (xs : List ℕ) :
    natListAlg.op NatListOp.cons (.cons n (.cons xs .nil)) = n :: xs := rfl

/-- Reversing lists yields a bijective homomorphism `natListAlg → natListSnocAlg`. -/
def natListRevHom : MSHom natListAlg natListSnocAlg where
  toFun
    | .nat, n => n
    | .list, xs => xs.reverse
  map_op' {w s} f args := match w, s, f, args with
    | _, _, .zero, .nil => rfl
    | _, _, .succ, .cons _ .nil => rfl
    | _, _, .nil, .nil => rfl
    | _, _, .cons, .cons _ (.cons _ .nil) => List.reverse_cons

/-- Positive witness: `natListAlg` and `natListSnocAlg` are isomorphic via `msIso_iff_bijective`. -/
theorem exists_nontrivial_msIso : Nonempty (MSIso natListAlg natListSnocAlg) := by
  refine (msIso_iff_bijective natListAlg natListSnocAlg).mpr ⟨natListRevHom, fun s ↦ ?_⟩
  cases s
  · exact Function.bijective_id
  · exact List.reverse_involutive.bijective

private lemma natListAlg_eval_succVar {X : NatListSort → Type}
    (θ : ∀ s, X s → natListAlg.carrier s) (x : X .nat) :
    (natListAlg.expandConstants θ).eval
      (.app (natListSig.injOp NatListOp.succ) (.cons (.app (natListSig.varOp x) .nil) .nil)) =
      θ .nat x + 1 := rfl

private lemma natListAlg_eval_cons2 {X : NatListSort → Type}
    (θ : ∀ s, X s → natListAlg.carrier s) (x y : X .nat) (xs : X .list) :
    (natListAlg.expandConstants θ).eval
      (.app (natListSig.injOp NatListOp.cons) (.cons (.app (natListSig.varOp x) .nil)
        (.cons (.app (natListSig.injOp NatListOp.cons)
          (.cons (.app (natListSig.varOp y) .nil)
            (.cons (.app (natListSig.varOp xs) .nil) .nil))) .nil))) =
      [θ .nat x, θ .nat y] ++ θ .list xs := rfl

/-- Conditional equation asserting injectivity of `succ`: `succ(x) = succ(y) → x = y`. -/
def succInjCondEq : CondEq natListSig where
  vars | .nat => Bool | .list => PEmpty
  premises :=
    [ { sort := NatListSort.nat
        lhs := .app (natListSig.injOp NatListOp.succ)
          (.cons (.app (natListSig.varOp true) .nil) .nil)
        rhs := .app (natListSig.injOp NatListOp.succ)
          (.cons (.app (natListSig.varOp false) .nil) .nil) } ]
  sort := NatListSort.nat
  lhs := .app (natListSig.varOp true) .nil
  rhs := .app (natListSig.varOp false) .nil

/-- Positive witness: `succInjCondEq` holds in `natListAlg` (and its sentence is realized). -/
theorem succInjCondEq_holdsIn_natListAlg :
    succInjCondEq.HoldsIn natListAlg ∧ succInjCondEq.toMSSentence.Realize natListAlg := by
  have h : succInjCondEq.HoldsIn natListAlg := by
    intro θ hprem
    let θ' : ∀ s, (fun | .nat => Bool | .list => PEmpty) s → natListAlg.carrier s := θ
    have h1 : (natListAlg.expandConstants θ').eval
        (.app (natListSig.injOp NatListOp.succ) (.cons (.app (natListSig.varOp true) .nil) .nil)) =
        (natListAlg.expandConstants θ').eval
          (.app (natListSig.injOp NatListOp.succ)
            (.cons (.app (natListSig.varOp false) .nil) .nil)) :=
      hprem _ (List.mem_singleton.mpr rfl)
    rw [natListAlg_eval_succVar, natListAlg_eval_succVar] at h1
    change θ' .nat true = θ' .nat false
    exact Nat.succ.inj h1
  exact ⟨h, (CondEq.realize_toMSSentence_iff natListAlg succInjCondEq).mpr h⟩

/-- Unconditional equation asserting `cons(x, cons(y, xs)) = cons(y, cons(x, xs))`. -/
def consCommCondEq : CondEq natListSig where
  vars | .nat => Bool | .list => Unit
  premises := []
  sort := NatListSort.list
  lhs := .app (natListSig.injOp NatListOp.cons) (.cons (.app (natListSig.varOp true) .nil)
    (.cons (.app (natListSig.injOp NatListOp.cons)
      (.cons (.app (natListSig.varOp false) .nil)
        (.cons (.app (natListSig.varOp ()) .nil) .nil))) .nil))
  rhs := .app (natListSig.injOp NatListOp.cons) (.cons (.app (natListSig.varOp false) .nil)
    (.cons (.app (natListSig.injOp NatListOp.cons)
      (.cons (.app (natListSig.varOp true) .nil)
        (.cons (.app (natListSig.varOp ()) .nil) .nil))) .nil))

private def consCommVal : ∀ s, consCommCondEq.vars s → natListAlg.carrier s
  | .nat, true => (0 : ℕ) | .nat, false => (1 : ℕ) | .list, () => ([] : List ℕ)

/-- Negative witness: `consCommCondEq` fails in `natListAlg`. -/
theorem not_consCommCondEq_holdsIn_natListAlg : ¬ consCommCondEq.HoldsIn natListAlg := by
  intro h
  let val' : ∀ s, (fun | .nat => Bool | .list => Unit) s → natListAlg.carrier s := consCommVal
  have h0 : (natListAlg.expandConstants val').eval
      (.app (natListSig.injOp NatListOp.cons) (.cons (.app (natListSig.varOp true) .nil)
        (.cons (.app (natListSig.injOp NatListOp.cons)
          (.cons (.app (natListSig.varOp false) .nil)
            (.cons (.app (natListSig.varOp ()) .nil) .nil))) .nil))) =
      (natListAlg.expandConstants val').eval
        (.app (natListSig.injOp NatListOp.cons) (.cons (.app (natListSig.varOp false) .nil)
          (.cons (.app (natListSig.injOp NatListOp.cons)
            (.cons (.app (natListSig.varOp true) .nil)
              (.cons (.app (natListSig.varOp ()) .nil) .nil))) .nil))) :=
    h consCommVal (fun _ hm ↦ nomatch hm)
  rw [natListAlg_eval_cons2, natListAlg_eval_cons2] at h0
  exact Nat.zero_ne_one (List.cons.inj h0).1

private def natListSwapZeroOne : ∀ s, natListAlg.carrier s → natListAlg.carrier s
  | .nat => Equiv.swap (0 : ℕ) 1 | .list => _root_.id

/-- Negative witness: swapping `0` and `1` on `.nat` is a sort-wise bijection on `natListAlg`
that cannot be realized by any `MSHom natListAlg natListAlg`. -/
theorem exists_bijection_not_msHom :
    ∃ f : (∀ s, natListAlg.carrier s → natListAlg.carrier s),
      (∀ s, Function.Bijective (f s)) ∧
      ¬ ∃ h : MSHom natListAlg natListAlg,
        (h : ∀ s, natListAlg.carrier s → natListAlg.carrier s) = f := by
  refine ⟨natListSwapZeroOne, fun s ↦ ?_, fun ⟨h, hf⟩ ↦ ?_⟩
  · cases s
    · dsimp [natListSwapZeroOne]; exact (Equiv.swap (0 : ℕ) 1).bijective
    · dsimp [natListSwapZeroOne]; exact Function.bijective_id
  · have hzero : h .nat (0 : ℕ) = (0 : ℕ) := h.map_op NatListOp.zero .nil
    have hf0 : h .nat (0 : ℕ) = natListSwapZeroOne .nat (0 : ℕ) :=
      congrArg (fun g ↦ g .nat (0 : ℕ)) hf
    change h .nat (0 : ℕ) = (1 : ℕ) at hf0
    exact Nat.zero_ne_one (hzero.symm.trans hf0)

end ManySortedAlgebra
