module

public import PaperLib.ModelTheory.MultiSorted.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Defs

/-!
# Many-Sorted Algebraic Signatures, Argument Lists, Terms, and Sentences

Core syntactic foundations for many-sorted equational and first-order algebra under standard Lean
axioms: many-sorted algebraic signatures (`MSASignature`), variable-constant extensions
(`MSASignature.addConstants`), bridge to `FirstOrder.MSLanguage` (`MSASignature.toMSLanguage`),
heterogeneously sorted argument lists (`ArgList`) with finite-tuple equivalence (`ArgList.equivFn`)
and quotient lifting (`ArgList.quotLift`), open and ground terms (`MSTerm`, `GroundTerm`),
variable relabeling and substitution (`MSTerm.relabel`, `MSTerm.subst`), equivalence with ground
terms over constant extensions (`MSTerm.equivGroundAddConstants`), atomic and conditional
equations (`EqAtom`, `CondEq`), and many-sorted first-order sentences (`MSSentence`) with the
quantifier-free predicate (`MSSentence.IsQF`).

## Main declarations

- `ManySortedAlgebra.MSASignature`, `ManySortedAlgebra.MSASignature.Constants`,
  `ManySortedAlgebra.MSASignature.TotalOp`, `ManySortedAlgebra.MSASignature.addConstants`,
  `ManySortedAlgebra.MSASignature.toMSLanguage`, `ManySortedAlgebra.isAlgebraic_toMSLanguage`
- `ManySortedAlgebra.ArgList`, `ManySortedAlgebra.ArgList.map`,
  `ManySortedAlgebra.ArgList.mapSort`, `ManySortedAlgebra.ArgList.append`,
  `ManySortedAlgebra.ArgList.equivFn`, `ManySortedAlgebra.ArgList.All₂`,
  `ManySortedAlgebra.ArgList.quotLift`
- `ManySortedAlgebra.MSTerm`, `ManySortedAlgebra.GroundTerm`, `ManySortedAlgebra.MSTerm.relabel`,
  `ManySortedAlgebra.MSTerm.subst`, `ManySortedAlgebra.MSTerm.equivGroundAddConstants`
- `ManySortedAlgebra.EqAtom`, `ManySortedAlgebra.CondEq`,
  `ManySortedAlgebra.CondEq.IsUnconditional`, `ManySortedAlgebra.MSSentence`,
  `ManySortedAlgebra.MSSentence.IsQF`, `ManySortedAlgebra.CondEq.toMSSentence`

## References

* Răzvan Diaconescu, *Non-determinsitic algebraic rewriting as adjunction*, arXiv:2204.12133
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ManySortedAlgebra

universe u u₁ u₂ u₃ v v₁ v₂ v₃ w w₁ w₂

/-! ### 1. Many-Sorted Algebraic Signatures -/

/-- A many-sorted algebraic signature consists of a type `Sorts` of sorts and an operation
symbol family `op w s` for each input sort list `w : List Sorts` and output sort `s : Sorts`. -/
@[ext] structure MSASignature : Type (u + 1) where
  /-- Type of sorts. -/
  Sorts : Type u
  /-- Operation symbols of input sort list `w` and output sort `s`. -/
  op : List Sorts → Sorts → Type u

namespace MSASignature

/-- Empty many-sorted algebraic signature over `PEmpty`. -/
protected def empty : MSASignature.{u} := ⟨PEmpty, fun _ _ ↦ PEmpty⟩

/-- Default `Inhabited` instance on `MSASignature` given by `MSASignature.empty`. -/
instance instInhabited : Inhabited MSASignature.{u} := ⟨MSASignature.empty⟩

/-- Constant symbols (`[]`-ary operations) of sort `s` in `sig`. -/
abbrev Constants (sig : MSASignature.{u}) (s : sig.Sorts) : Type u := sig.op [] s

/-- Total dependent sum of all operation symbols of `sig`. -/
abbrev TotalOp (sig : MSASignature.{u}) : Type u :=
  Σ (w : List sig.Sorts) (s : sig.Sorts), sig.op w s

/-- Extends `sig` by adjoining `X s` as new constant symbols (`[]`-ary operations) of sort `s`. -/
def addConstants (sig : MSASignature.{u}) (X : sig.Sorts → Type u) : MSASignature.{u} where
  Sorts := sig.Sorts
  op
    | [], s => sig.op [] s ⊕ X s
    | a :: w, s => sig.op (a :: w) s

@[simp] lemma addConstants_sorts (sig : MSASignature.{u}) (X : sig.Sorts → Type u) :
    (sig.addConstants X).Sorts = sig.Sorts := rfl

@[simp] lemma addConstants_op_nil (sig : MSASignature.{u}) (X : sig.Sorts → Type u)
    (s : sig.Sorts) : (sig.addConstants X).op [] s = (sig.op [] s ⊕ X s) := rfl

@[simp] lemma addConstants_op_cons (sig : MSASignature.{u}) (X : sig.Sorts → Type u)
    (a : sig.Sorts) (w : List sig.Sorts) (s : sig.Sorts) :
    (sig.addConstants X).op (a :: w) s = sig.op (a :: w) s := rfl

/-- Embeds an operation symbol of `sig` into `sig.addConstants X`. -/
def injOp {sig : MSASignature.{u}} {X : sig.Sorts → Type u} :
    ∀ {w : List sig.Sorts} {s : sig.Sorts}, sig.op w s → (sig.addConstants X).op w s
  | [], _, f => Sum.inl f
  | _ :: _, _, f => f

/-- Embeds a variable `x : X s` as a constant symbol in `sig.addConstants X`. -/
def varOp {sig : MSASignature.{u}} {X : sig.Sorts → Type u} {s : sig.Sorts} (x : X s) :
    (sig.addConstants X).op [] s := Sum.inr x

@[simp] lemma injOp_nil {sig : MSASignature.{u}} {X : sig.Sorts → Type u} {s : sig.Sorts}
    (f : sig.op [] s) : (sig.injOp f : (sig.addConstants X).op [] s) = Sum.inl f := rfl

@[simp] lemma injOp_cons {sig : MSASignature.{u}} {X : sig.Sorts → Type u}
    {a : sig.Sorts} {w : List sig.Sorts} {s : sig.Sorts} (f : sig.op (a :: w) s) :
    (sig.injOp f : (sig.addConstants X).op (a :: w) s) = f := rfl

@[simp] lemma varOp_def {sig : MSASignature.{u}} {X : sig.Sorts → Type u} {s : sig.Sorts}
    (x : X s) : (sig.varOp x : (sig.addConstants X).op [] s) = Sum.inr x := rfl

/-- Converts a many-sorted algebraic signature into a relation-free `FirstOrder.MSLanguage`. -/
def toMSLanguage (sig : MSASignature.{u}) : FirstOrder.MSLanguage.{u, 0, u} sig.Sorts where
  Functions _ σ s := sig.op (List.ofFn σ) s
  Relations _ _ := PEmpty

@[simp] lemma toMSLanguage_functions (sig : MSASignature.{u}) (n : ℕ) (σ : Fin n → sig.Sorts)
    (s : sig.Sorts) : sig.toMSLanguage.Functions n σ s = sig.op (List.ofFn σ) s := rfl

@[simp] lemma toMSLanguage_relations (sig : MSASignature.{u}) (n : ℕ) (σ : Fin n → sig.Sorts) :
    sig.toMSLanguage.Relations n σ = PEmpty := rfl

end MSASignature

/-- Every `FirstOrder.MSLanguage` induced by an `MSASignature` is algebraic. -/
theorem isAlgebraic_toMSLanguage (sig : MSASignature.{u}) : sig.toMSLanguage.IsAlgebraic :=
  fun _ _ ↦ ⟨PEmpty.elim⟩

/-! ### 2. Sorted Argument Lists -/

/-- Heterogeneously typed argument lists indexed by a list of sorts `w : List S`. -/
inductive ArgList {S : Type u} (M : S → Type v) : List S → Type (max u v) where
  /-- Empty argument list. -/
  | nil : ArgList M []
  /-- Prepends an element of sort `s` to an argument list over `w`. -/
  | cons {s : S} {w : List S} : M s → ArgList M w → ArgList M (s :: w)

namespace ArgList

/-- Maps a sort-indexed family of functions over an `ArgList`. -/
def map {S : Type u} {M : S → Type v₁} {N : S → Type v₂} (f : ∀ s, M s → N s) :
    ∀ {w : List S}, ArgList M w → ArgList N w
  | _, .nil => .nil
  | _, .cons x xs => .cons (f _ x) (xs.map f)

@[simp, grind =] lemma map_nil {S : Type u} {M : S → Type v₁} {N : S → Type v₂}
    (f : ∀ s, M s → N s) : (ArgList.nil : ArgList M []).map f = .nil := rfl

@[simp, grind =] lemma map_cons {S : Type u} {M : S → Type v₁} {N : S → Type v₂}
    (f : ∀ s, M s → N s) {s : S} {w : List S} (x : M s) (xs : ArgList M w) :
    (ArgList.cons x xs).map f = .cons (f s x) (xs.map f) := rfl

@[simp, grind =] lemma map_id {S : Type u} {M : S → Type v} {w : List S} (xs : ArgList M w) :
    xs.map (fun _ x ↦ x) = xs := by induction xs with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] lemma map_comp {S : Type u} {M : S → Type v₁} {N : S → Type v₂}
    {P : S → Type v₃} (g : ∀ s, N s → P s) (f : ∀ s, M s → N s) {w : List S}
    (xs : ArgList M w) : (xs.map f).map g = xs.map (fun s x ↦ g s (f s x)) := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

/-- Maps a sort-changing family of functions `f : ∀ s, M₁ s → M₂ (ρ s)` over an `ArgList`. -/
def mapSort {S₁ : Type u₁} {S₂ : Type u₂} (ρ : S₁ → S₂)
    {M₁ : S₁ → Type v₁} {M₂ : S₂ → Type v₂} (f : ∀ s, M₁ s → M₂ (ρ s)) :
    ∀ {w : List S₁}, ArgList M₁ w → ArgList M₂ (w.map ρ)
  | _, .nil => .nil
  | _, .cons x xs => .cons (f _ x) (xs.mapSort ρ f)

@[simp, grind =] lemma mapSort_nil {S₁ : Type u₁} {S₂ : Type u₂} (ρ : S₁ → S₂)
    {M₁ : S₁ → Type v₁} {M₂ : S₂ → Type v₂} (f : ∀ s, M₁ s → M₂ (ρ s)) :
    (ArgList.nil : ArgList M₁ []).mapSort ρ f = .nil := rfl

@[simp, grind =] lemma mapSort_cons {S₁ : Type u₁} {S₂ : Type u₂} (ρ : S₁ → S₂)
    {M₁ : S₁ → Type v₁} {M₂ : S₂ → Type v₂} (f : ∀ s, M₁ s → M₂ (ρ s))
    {s : S₁} {w : List S₁} (x : M₁ s) (xs : ArgList M₁ w) :
    (ArgList.cons x xs).mapSort ρ f = .cons (f s x) (xs.mapSort ρ f) := rfl

@[simp, grind =] lemma map_mapSort {S₁ : Type u₁} {S₂ : Type u₂} (ρ : S₁ → S₂)
    {M₁ : S₁ → Type v₁} {M₂ : S₂ → Type v₂} {M₃ : S₂ → Type v₃}
    (g : ∀ t, M₂ t → M₃ t) (f : ∀ s, M₁ s → M₂ (ρ s)) {w : List S₁} (xs : ArgList M₁ w) :
    (xs.mapSort ρ f).map g = xs.mapSort ρ (fun s x ↦ g (ρ s) (f s x)) := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

@[simp, grind =] lemma mapSort_map {S₁ : Type u₁} {S₂ : Type u₂} (ρ : S₁ → S₂)
    {M₁ : S₁ → Type v₁} {M₂ : S₁ → Type v₂} {M₃ : S₂ → Type v₃}
    (g : ∀ s, M₂ s → M₃ (ρ s)) (f : ∀ s, M₁ s → M₂ s) {w : List S₁} (xs : ArgList M₁ w) :
    (xs.map f).mapSort ρ g = xs.mapSort ρ (fun s x ↦ g s (f s x)) := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

/-- Concatenates two `ArgList`s along `w₁ ++ w₂`. -/
def append {S : Type u} {M : S → Type v} :
    ∀ {w₁ w₂ : List S}, ArgList M w₁ → ArgList M w₂ → ArgList M (w₁ ++ w₂)
  | _, _, .nil, ys => ys
  | _, _, .cons x xs, ys => .cons x (xs.append ys)

@[simp, grind =] lemma nil_append {S : Type u} {M : S → Type v} {w : List S}
    (ys : ArgList M w) : (ArgList.nil : ArgList M []).append ys = ys := rfl

@[simp, grind =] lemma cons_append {S : Type u} {M : S → Type v} {s : S} {w₁ w₂ : List S}
    (x : M s) (xs : ArgList M w₁) (ys : ArgList M w₂) :
    (ArgList.cons x xs).append ys = .cons x (xs.append ys) := rfl

/-- Canonical equivalence between `ArgList M w` and dependent tuples over `Fin w.length`. -/
def equivGet {S : Type u} (M : S → Type v) :
    ∀ (w : List S), ArgList M w ≃ (∀ i : Fin w.length, M (w.get i))
  | [] =>
      { toFun := fun _ i ↦ i.elim0
        invFun := fun _ ↦ .nil
        left_inv := fun xs ↦ by cases xs; rfl
        right_inv := fun x ↦ funext fun i ↦ i.elim0 }
  | a :: w =>
      { toFun := fun
          | .cons x xs, ⟨0, _⟩ => x
          | .cons _ xs, ⟨i + 1, hi⟩ => equivGet M w xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        invFun := fun f ↦ .cons (f ⟨0, Nat.zero_lt_succ _⟩)
          ((equivGet M w).symm (fun i ↦ f i.succ))
        left_inv := fun
          | .cons x xs => congrArg (ArgList.cons x) ((equivGet M w).symm_apply_apply xs)
        right_inv := fun f ↦ funext fun
          | ⟨0, _⟩ => rfl
          | ⟨i + 1, hi⟩ =>
              congrFun ((equivGet M w).apply_symm_apply (fun j ↦ f j.succ))
                ⟨i, Nat.lt_of_succ_lt_succ hi⟩ }

/-- Canonical equivalence between `ArgList M (List.ofFn σ)` and `(∀ i : Fin n, M (σ i))`. -/
def equivFn {S : Type u} (M : S → Type v) {n : ℕ} (σ : Fin n → S) :
    ArgList M (List.ofFn σ) ≃ (∀ i : Fin n, M (σ i)) :=
  (equivGet M (List.ofFn σ)).trans
    { toFun := fun f i ↦
        cast (congrArg M (by simp)) (f ⟨i.val, by simp [i.isLt]⟩)
      invFun := fun g j ↦
        cast (congrArg M (by simp)) (g ⟨j.val, by simpa using j.isLt⟩)
      left_inv := fun f ↦ funext fun j ↦ by
        dsimp
        exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ (f j)))
      right_inv := fun g ↦ funext fun i ↦ by
        dsimp
        exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ (g i))) }

@[simp] lemma equivFn_apply {S : Type u} (M : S → Type v) {n : ℕ} (σ : Fin n → S)
    (args : ArgList M (List.ofFn σ)) (i : Fin n) :
    equivFn M σ args i =
      cast (congrArg M (by simp)) (equivGet M (List.ofFn σ) args ⟨i.val, by simp [i.isLt]⟩) := rfl

/-- Pointwise lifting of a sort-indexed binary relation `R` to `ArgList`s. -/
inductive All₂ {S : Type u} {M : S → Type v₁} {N : S → Type v₂}
    (R : ∀ s, M s → N s → Prop) : ∀ {w : List S}, ArgList M w → ArgList N w → Prop where
  /-- Empty argument lists are pointwise related. -/
  | nil : All₂ R .nil .nil
  /-- Cons cells are related when heads and tails are related. -/
  | cons {s : S} {w : List S} {x : M s} {xs : ArgList M w} {y : N s} {ys : ArgList N w} :
      R s x y → All₂ R xs ys → All₂ R (.cons x xs) (.cons y ys)

@[simp, grind =] lemma all₂_nil {S : Type u} {M : S → Type v₁} {N : S → Type v₂}
    (R : ∀ s, M s → N s → Prop) : All₂ R (ArgList.nil : ArgList M []) .nil ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ .nil⟩

@[simp, grind =] lemma all₂_cons {S : Type u} {M : S → Type v₁} {N : S → Type v₂}
    (R : ∀ s, M s → N s → Prop) {s : S} {w : List S} (x : M s) (xs : ArgList M w)
    (y : N s) (ys : ArgList N w) :
    All₂ R (ArgList.cons x xs) (ArgList.cons y ys) ↔ R s x y ∧ All₂ R xs ys :=
  ⟨fun | .cons h₁ h₂ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .cons h₁ h₂⟩

lemma all₂_refl {S : Type u} {M : S → Type v}
    {R : ∀ s, M s → M s → Prop} (hrefl : ∀ s x, R s x x) :
    ∀ {w : List S} (xs : ArgList M w), All₂ R xs xs
  | _, .nil => .nil
  | _, .cons x xs => .cons (hrefl _ x) (all₂_refl hrefl xs)

@[simp, grind =] lemma all₂_refl_iff {S : Type u} {M : S → Type v}
    {R : ∀ s, M s → M s → Prop} (hrefl : ∀ s x, R s x x) {w : List S} (xs : ArgList M w) :
    All₂ R xs xs ↔ True := iff_true_intro (all₂_refl hrefl xs)

lemma all₂_symm {S : Type u} {M : S → Type v₁} {N : S → Type v₂}
    {R₁ : ∀ s, M s → N s → Prop} {R₂ : ∀ s, N s → M s → Prop}
    (hsymm : ∀ s x y, R₁ s x y → R₂ s y x) {w : List S} {xs : ArgList M w} {ys : ArgList N w}
    (h : All₂ R₁ xs ys) : All₂ R₂ ys xs := by
  induction h with | nil => exact .nil | cons h₁ _ ih => exact .cons (hsymm _ _ _ h₁) ih

lemma all₂_trans {S : Type u} {M : S → Type v₁} {N : S → Type v₂} {P : S → Type v₃}
    {R₁ : ∀ s, M s → N s → Prop} {R₂ : ∀ s, N s → P s → Prop} {R₃ : ∀ s, M s → P s → Prop}
    (htrans : ∀ s x y z, R₁ s x y → R₂ s y z → R₃ s x z) :
    ∀ {w : List S} {xs : ArgList M w} {ys : ArgList N w} {zs : ArgList P w},
      All₂ R₁ xs ys → All₂ R₂ ys zs → All₂ R₃ xs zs
  | _, .nil, .nil, .nil, .nil, .nil => .nil
  | _, .cons _ _, .cons _ _, .cons _ _, .cons h₁ hs₁, .cons h₂ hs₂ =>
      .cons (htrans _ _ _ _ h₁ h₂) (all₂_trans htrans hs₁ hs₂)

@[simp, grind =] lemma all₂_append {S : Type u} {M : S → Type v₁} {N : S → Type v₂}
    (R : ∀ s, M s → N s → Prop) :
    ∀ {w₁ w₂ : List S} (xs₁ : ArgList M w₁) (xs₂ : ArgList M w₂)
      (ys₁ : ArgList N w₁) (ys₂ : ArgList N w₂),
      All₂ R (xs₁.append xs₂) (ys₁.append ys₂) ↔ All₂ R xs₁ ys₁ ∧ All₂ R xs₂ ys₂
  | _, _, .nil, _, .nil, _ => by simp
  | _, _, .cons _ xs₁, xs₂, .cons _ ys₁, ys₂ => by
      simp [all₂_append R xs₁ xs₂ ys₁ ys₂, and_assoc]

@[simp, grind =] lemma all₂_map {S : Type u} {M₁ : S → Type v₁} {M₂ : S → Type v₂}
    {N₁ : S → Type w₁} {N₂ : S → Type w₂} (R : ∀ s, N₁ s → N₂ s → Prop)
    (f : ∀ s, M₁ s → N₁ s) (g : ∀ s, M₂ s → N₂ s) :
    ∀ {w : List S} (xs : ArgList M₁ w) (ys : ArgList M₂ w),
      All₂ R (xs.map f) (ys.map g) ↔ All₂ (fun s x y ↦ R s (f s x) (g s y)) xs ys
  | _, .nil, .nil => by simp
  | _, .cons _ xs, .cons _ ys => by simp [all₂_map R f g xs ys]

@[simp, grind =] lemma all₂_eq_iff {S : Type u} {M : S → Type v} :
    ∀ {w : List S} (xs ys : ArgList M w), All₂ (fun _ ↦ Eq) xs ys ↔ xs = ys
  | _, .nil, .nil => by simp
  | _, .cons _ xs, .cons _ ys => by simp [all₂_eq_iff xs ys]

lemma map_congr {S : Type u} {M : S → Type v₁} {N : S → Type v₂} {f g : ∀ s, M s → N s}
    {w : List S} {xs : ArgList M w} (h : All₂ (fun s x _ ↦ f s x = g s x) xs xs) :
    xs.map f = xs.map g := by
  induction xs with | nil => rfl | cons _ _ ih => cases h with | cons h₁ h₂ => simp [h₁, ih h₂]

lemma mapSort_congr {S₁ : Type u₁} {S₂ : Type u₂} (ρ : S₁ → S₂)
    {M₁ : S₁ → Type v₁} {M₂ : S₂ → Type v₂} {f g : ∀ s, M₁ s → M₂ (ρ s)}
    {w : List S₁} {xs : ArgList M₁ w} (h : All₂ (fun s x _ ↦ f s x = g s x) xs xs) :
    xs.mapSort ρ f = xs.mapSort ρ g := by
  induction xs with | nil => rfl | cons _ _ ih => cases h with | cons h₁ h₂ => simp [h₁, ih h₂]

/-- Auxiliary recursion helper for `ArgList.quotLift` preserving congruence. -/
def quotLiftAux {S : Type u} {A : S → Type v} (R : ∀ s, A s → A s → Prop)
    (hrefl : ∀ s x, R s x x) {B : Type w} :
    ∀ (w : List S),
      { lift : ∀ (f : ArgList A w → B), (∀ xs ys, All₂ R xs ys → f xs = f ys) →
          ArgList (fun s ↦ Quot (R s)) w → B //
        ∀ (f₁ f₂ : ArgList A w → B) hf₁ hf₂, (∀ xs ys, All₂ R xs ys → f₁ xs = f₂ ys) →
          ∀ (qs : ArgList (fun s ↦ Quot (R s)) w), lift f₁ hf₁ qs = lift f₂ hf₂ qs }
  | [] => ⟨fun f _ .nil ↦ f .nil, fun _ _ _ _ h₁₂ .nil ↦ h₁₂ .nil .nil .nil⟩
  | s :: w' =>
      let rec_w := quotLiftAux R hrefl w'
      ⟨fun f hf (.cons q qs) ↦ Quot.lift
          (fun x : A s ↦
            rec_w.val (fun xs ↦ f (.cons x xs)) (fun _ _ hxy ↦ hf _ _ (.cons (hrefl s x) hxy)) qs)
          (fun x y hxy ↦ rec_w.property (fun xs ↦ f (.cons x xs)) (fun xs ↦ f (.cons y xs))
            _ _ (fun _ _ hrest ↦ hf _ _ (.cons hxy hrest)) qs) q,
       fun f₁ f₂ _ _ h₁₂ (.cons q qs) ↦ Quot.inductionOn q fun x ↦
          rec_w.property (fun xs ↦ f₁ (.cons x xs)) (fun xs ↦ f₂ (.cons x xs))
            _ _ (fun _ _ hrest ↦ h₁₂ _ _ (.cons (hrefl s x) hrest)) qs⟩

/-- Lifts a congruence-respecting function `ArgList A w → B` to `ArgList (fun s ↦ Quot (R s)) w`. -/
def quotLift {S : Type u} {A : S → Type v} (R : ∀ s, A s → A s → Prop)
    (hrefl : ∀ s x, R s x x) {B : Type w} {w : List S} (f : ArgList A w → B)
    (hf : ∀ xs ys, All₂ R xs ys → f xs = f ys) (qs : ArgList (fun s ↦ Quot (R s)) w) : B :=
  (quotLiftAux R hrefl w).val f hf qs

@[simp] lemma quotLift_map {S : Type u} {A : S → Type v} (R : ∀ s, A s → A s → Prop)
    (hrefl : ∀ s x, R s x x) {B : Type w} :
    ∀ {w : List S} (f : ArgList A w → B) (hf : ∀ xs ys, All₂ R xs ys → f xs = f ys)
      (xs : ArgList A w), quotLift R hrefl f hf (xs.map (fun _ ↦ Quot.mk _)) = f xs
  | [], _, _, .nil => rfl
  | _ :: _, f, hf, .cons x xs =>
      quotLift_map R hrefl (fun ys ↦ f (.cons x ys)) (fun _ _ hy ↦ hf _ _ (.cons (hrefl _ x) hy)) xs

lemma exists_map_quotMk {S : Type u} {A : S → Type v} (R : ∀ s, A s → A s → Prop) :
    ∀ {w : List S} (qs : ArgList (fun s ↦ Quot (R s)) w),
      ∃ xs : ArgList A w, qs = xs.map (fun _ ↦ Quot.mk _)
  | [], .nil => ⟨.nil, rfl⟩
  | _ :: _, .cons q qs => by
      obtain ⟨x, rfl⟩ := Quot.exists_rep q; obtain ⟨xs, rfl⟩ := exists_map_quotMk R qs
      exact ⟨.cons x xs, rfl⟩

end ArgList

/-! ### 3. Terms, Ground Terms, Relabeling, and Substitutions -/

/-- Many-sorted terms over signature `sig` with variables in `X : sig.Sorts → Type v`. -/
inductive MSTerm (sig : MSASignature.{u}) (X : sig.Sorts → Type v) :
    sig.Sorts → Type (max u v) where
  /-- Variable term of sort `s`. -/
  | var {s : sig.Sorts} : X s → MSTerm sig X s
  /-- Operation application `f(args)` of sort `s`. -/
  | app {w : List sig.Sorts} {s : sig.Sorts} :
      sig.op w s → ArgList (MSTerm sig X) w → MSTerm sig X s

/-- Closed (ground) terms over `sig`, having variables in `PEmpty`. -/
abbrev GroundTerm (sig : MSASignature.{u}) : sig.Sorts → Type u :=
  MSTerm sig (fun _ ↦ PEmpty.{1})

namespace MSTerm

/-- Induction principle for `MSTerm sig X` with pointwise hypothesis on argument lists. -/
lemma recOn_term {sig : MSASignature.{u}} {X : sig.Sorts → Type v}
    {P : ∀ s, MSTerm sig X s → Prop}
    (hvar : ∀ {s} (x : X s), P s (.var x))
    (happ : ∀ {w s} (op : sig.op w s) (args : ArgList (MSTerm sig X) w),
      ArgList.All₂ (fun s t _ ↦ P s t) args args → P s (.app op args)) :
    ∀ {s} (t : MSTerm sig X s), P s t := by
  let rec go : ∀ {s} (t : MSTerm sig X s), P s t
    | _, .var x => hvar x
    | _, .app op args =>
        let rec goList : ∀ {w'} (ts : ArgList (MSTerm sig X) w'),
            ArgList.All₂ (fun s t _ ↦ P s t) ts ts
          | _, .nil => .nil
          | _, .cons t ts => .cons (go t) (goList ts)
        happ op args (goList args)
  exact @go

mutual
  /-- Relabels variables in a term along `f : ∀ s, X s → Y s`. -/
  def relabel {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁} {Y : sig.Sorts → Type v₂}
      (f : ∀ s, X s → Y s) : ∀ {s : sig.Sorts}, MSTerm sig X s → MSTerm sig Y s
    | _, .var x => .var (f _ x)
    | _, .app op args => .app op (relabelList f args)

  /-- Relabels variables across an `ArgList` of terms along `f : ∀ s, X s → Y s`. -/
  def relabelList {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁}
      {Y : sig.Sorts → Type v₂} (f : ∀ s, X s → Y s) :
      ∀ {w : List sig.Sorts}, ArgList (MSTerm sig X) w → ArgList (MSTerm sig Y) w
    | _, .nil => .nil
    | _, .cons t ts => .cons (t.relabel f) (relabelList f ts)
end

private lemma relabelList_eq_map {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁}
    {Y : sig.Sorts → Type v₂} (f : ∀ s, X s → Y s) :
    ∀ {w : List sig.Sorts} (args : ArgList (MSTerm sig X) w),
      relabelList f args = args.map (fun _ t ↦ t.relabel f)
  | _, .nil => rfl
  | _, .cons t ts => by simp [relabelList, relabelList_eq_map f ts]

@[simp] lemma relabel_var {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁}
    {Y : sig.Sorts → Type v₂} (f : ∀ s, X s → Y s) {s : sig.Sorts} (x : X s) :
    (MSTerm.var x : MSTerm sig X s).relabel f = .var (f s x) := rfl

@[simp] lemma relabel_app {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁}
    {Y : sig.Sorts → Type v₂} (f : ∀ s, X s → Y s) {w : List sig.Sorts} {s : sig.Sorts}
    (op : sig.op w s) (args : ArgList (MSTerm sig X) w) :
    (MSTerm.app op args).relabel f = .app op (args.map (fun _ t ↦ t.relabel f)) := by
  rw [relabel, relabelList_eq_map]

@[simp] lemma relabel_id {sig : MSASignature.{u}} {X : sig.Sorts → Type v} :
    ∀ {s : sig.Sorts} (t : MSTerm sig X s), t.relabel (fun _ x ↦ x) = t := by
  intro s t; induction t using recOn_term with
  | hvar _ => rfl | happ _ _ ih => simp [ArgList.map_congr ih]

@[simp] lemma relabel_comp {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁}
    {Y : sig.Sorts → Type v₂} {Z : sig.Sorts → Type v₃}
    (g : ∀ s, Y s → Z s) (f : ∀ s, X s → Y s) :
    ∀ {s : sig.Sorts} (t : MSTerm sig X s),
      (t.relabel f).relabel g = t.relabel (fun s x ↦ g s (f s x)) := by
  intro s t; induction t using recOn_term with
  | hvar _ => rfl | happ _ _ ih => simp [ArgList.map_comp, ArgList.map_congr ih]

mutual
  /-- Substitutes terms `σ s : X s → MSTerm sig Y s` for variables in a term. -/
  def subst {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁} {Y : sig.Sorts → Type v₂}
      (σ : ∀ s, X s → MSTerm sig Y s) : ∀ {s : sig.Sorts}, MSTerm sig X s → MSTerm sig Y s
    | _, .var x => σ _ x
    | _, .app op args => .app op (substList σ args)

  /-- Substitutes terms `σ s : X s → MSTerm sig Y s` across an `ArgList` of terms. -/
  def substList {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁}
      {Y : sig.Sorts → Type v₂} (σ : ∀ s, X s → MSTerm sig Y s) :
      ∀ {w : List sig.Sorts}, ArgList (MSTerm sig X) w → ArgList (MSTerm sig Y) w
    | _, .nil => .nil
    | _, .cons t ts => .cons (t.subst σ) (substList σ ts)
end

private lemma substList_eq_map {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁}
    {Y : sig.Sorts → Type v₂} (σ : ∀ s, X s → MSTerm sig Y s) :
    ∀ {w : List sig.Sorts} (args : ArgList (MSTerm sig X) w),
      substList σ args = args.map (fun _ t ↦ t.subst σ)
  | _, .nil => rfl
  | _, .cons t ts => by simp [substList, substList_eq_map σ ts]

@[simp] lemma subst_var {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁}
    {Y : sig.Sorts → Type v₂} (σ : ∀ s, X s → MSTerm sig Y s) {s : sig.Sorts} (x : X s) :
    (MSTerm.var x : MSTerm sig X s).subst σ = σ s x := rfl

@[simp] lemma subst_app {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁}
    {Y : sig.Sorts → Type v₂} (σ : ∀ s, X s → MSTerm sig Y s) {w : List sig.Sorts}
    {s : sig.Sorts} (op : sig.op w s) (args : ArgList (MSTerm sig X) w) :
    (MSTerm.app op args).subst σ = .app op (args.map (fun _ t ↦ t.subst σ)) := by
  rw [subst, substList_eq_map]

@[simp] lemma subst_var_id {sig : MSASignature.{u}} {X : sig.Sorts → Type v} :
    ∀ {s : sig.Sorts} (t : MSTerm sig X s), t.subst (fun _ ↦ MSTerm.var) = t := by
  intro s t; induction t using recOn_term with
  | hvar _ => rfl | happ _ _ ih => simp [ArgList.map_congr ih]

lemma relabel_eq_subst {sig : MSASignature.{u}} {X : sig.Sorts → Type v₁}
    {Y : sig.Sorts → Type v₂} (f : ∀ s, X s → Y s) :
    ∀ {s : sig.Sorts} (t : MSTerm sig X s), t.relabel f = t.subst (fun s x ↦ .var (f s x)) := by
  intro s t; induction t using recOn_term with
  | hvar _ => rfl | happ _ _ ih => simp [ArgList.map_congr ih]

mutual
  /-- Embeds an open term `MSTerm sig X s` into `GroundTerm (sig.addConstants X) s`. -/
  def toGroundAddConstants {sig : MSASignature.{u}} {X : sig.Sorts → Type u} :
      ∀ {s : sig.Sorts}, MSTerm sig X s → GroundTerm (sig.addConstants X) s
    | _, .var x => .app (sig.varOp x) .nil
    | _, .app op args => .app (sig.injOp op) (toGroundAddConstantsList args)

  /-- Embeds an `ArgList` of open terms into `ArgList (GroundTerm (sig.addConstants X)) w`. -/
  def toGroundAddConstantsList {sig : MSASignature.{u}} {X : sig.Sorts → Type u} :
      ∀ {w : List sig.Sorts},
        ArgList (MSTerm sig X) w → ArgList (GroundTerm (sig.addConstants X)) w
    | _, .nil => .nil
    | _, .cons t ts => .cons (toGroundAddConstants t) (toGroundAddConstantsList ts)
end

private lemma toGroundAddConstantsList_eq_map {sig : MSASignature.{u}} {X : sig.Sorts → Type u} :
    ∀ {w : List sig.Sorts} (args : ArgList (MSTerm sig X) w),
      toGroundAddConstantsList args = args.map (fun _ t ↦ toGroundAddConstants t)
  | _, .nil => rfl
  | _, .cons t ts => by simp [toGroundAddConstantsList, toGroundAddConstantsList_eq_map ts]

mutual
  /-- Converts a closed term `GroundTerm (sig.addConstants X) s` back to `MSTerm sig X s`. -/
  def ofGroundAddConstants {sig : MSASignature.{u}} {X : sig.Sorts → Type u} :
      ∀ {s : sig.Sorts}, GroundTerm (sig.addConstants X) s → MSTerm sig X s
    | _, .var e => PEmpty.elim e
    | _, @MSTerm.app _ _ [] _ op .nil =>
        match op with | Sum.inl f => .app f .nil | Sum.inr x => .var x
    | _, @MSTerm.app _ _ (_ :: _) _ op args => .app op (ofGroundAddConstantsList args)

  /-- Converts an `ArgList` of closed terms over `sig.addConstants X` back to `MSTerm sig X`. -/
  def ofGroundAddConstantsList {sig : MSASignature.{u}} {X : sig.Sorts → Type u} :
      ∀ {w : List sig.Sorts},
        ArgList (GroundTerm (sig.addConstants X)) w → ArgList (MSTerm sig X) w
    | _, .nil => .nil
    | _, .cons g gs => .cons (ofGroundAddConstants g) (ofGroundAddConstantsList gs)
end

private lemma ofGroundAddConstantsList_eq_map {sig : MSASignature.{u}} {X : sig.Sorts → Type u} :
    ∀ {w : List sig.Sorts} (args : ArgList (GroundTerm (sig.addConstants X)) w),
      ofGroundAddConstantsList args = args.map (fun _ g ↦ ofGroundAddConstants g)
  | _, .nil => rfl
  | _, .cons g gs => by
      rw [ofGroundAddConstantsList, ofGroundAddConstantsList_eq_map gs]; rfl

lemma ofGround_toGround {sig : MSASignature.{u}} {X : sig.Sorts → Type u} :
    ∀ {s : sig.Sorts} (t : MSTerm sig X s),
      ofGroundAddConstants (toGroundAddConstants t) = t := by
  intro s t; induction t using recOn_term with
  | hvar _ => rfl
  | happ op args ih =>
      cases args with
      | nil => rfl
      | cons a as =>
          have hstep : ofGroundAddConstants (toGroundAddConstants (.app op (.cons a as))) =
              .app op (.cons (ofGroundAddConstants (toGroundAddConstants a))
                (ofGroundAddConstantsList (toGroundAddConstantsList as))) := rfl
          erw [hstep, toGroundAddConstantsList_eq_map, ofGroundAddConstantsList_eq_map,
            ArgList.map_comp]
          cases ih with | cons h₁ h₂ => erw [h₁, ArgList.map_congr h₂, ArgList.map_id]

lemma toGround_ofGround {sig : MSASignature.{u}} {X : sig.Sorts → Type u} :
    ∀ {s : sig.Sorts} (g : GroundTerm (sig.addConstants X) s),
      toGroundAddConstants (ofGroundAddConstants g) = g := by
  intro s g
  induction g using recOn_term (sig := sig.addConstants X) (X := fun _ ↦ PEmpty.{1}) with
  | hvar e => exact PEmpty.elim e
  | happ op args ih =>
      cases args with
      | nil => rcases op with f | x <;> rfl
      | cons b bs =>
          have hstep : toGroundAddConstants (ofGroundAddConstants (.app op (.cons b bs))) =
              .app (sig.injOp op) (.cons (toGroundAddConstants (ofGroundAddConstants b))
                (toGroundAddConstantsList (ofGroundAddConstantsList bs))) := rfl
          erw [hstep, ofGroundAddConstantsList_eq_map, toGroundAddConstantsList_eq_map,
            ArgList.map_comp]
          cases ih with | cons h₁ h₂ => erw [h₁, ArgList.map_congr h₂, ArgList.map_id]; rfl

/-- Equivalence between `MSTerm sig X s` and closed terms `GroundTerm (sig.addConstants X) s`. -/
def equivGroundAddConstants (sig : MSASignature.{u}) (X : sig.Sorts → Type u) (s : sig.Sorts) :
    MSTerm sig X s ≃ GroundTerm (sig.addConstants X) s where
  toFun := toGroundAddConstants; invFun := ofGroundAddConstants
  left_inv := ofGround_toGround; right_inv := toGround_ofGround

@[simp] lemma equivGroundAddConstants_var (sig : MSASignature.{u}) (X : sig.Sorts → Type u)
    {s : sig.Sorts} (x : X s) :
    equivGroundAddConstants sig X s (.var x) = .app (sig.varOp x) .nil := rfl

@[simp] lemma equivGroundAddConstants_app (sig : MSASignature.{u}) (X : sig.Sorts → Type u)
    {w : List sig.Sorts} {s : sig.Sorts} (op : sig.op w s) (args : ArgList (MSTerm sig X) w) :
    equivGroundAddConstants sig X s (.app op args) =
      .app (sig.injOp op) (args.map (fun s' t ↦ equivGroundAddConstants sig X s' t)) := by
  rw [equivGroundAddConstants, Equiv.coe_fn_mk, toGroundAddConstants,
    toGroundAddConstantsList_eq_map]; rfl

@[simp] lemma equivGroundAddConstants_symm_inl (sig : MSASignature.{u}) (X : sig.Sorts → Type u)
    {s : sig.Sorts} (f : sig.op [] s) :
    (equivGroundAddConstants sig X s).symm
      (.app (w := ([] : List (sig.addConstants X).Sorts)) (Sum.inl f) .nil) =
      .app f .nil := rfl

@[simp] lemma equivGroundAddConstants_symm_inr (sig : MSASignature.{u}) (X : sig.Sorts → Type u)
    {s : sig.Sorts} (x : X s) :
    (equivGroundAddConstants sig X s).symm
      (.app (w := ([] : List (sig.addConstants X).Sorts)) (Sum.inr x) .nil) = .var x := rfl

@[simp] lemma equivGroundAddConstants_symm_cons (sig : MSASignature.{u})
    (X : sig.Sorts → Type u) {a : sig.Sorts} {w : List sig.Sorts} {s : sig.Sorts}
    (op : sig.op (a :: w) s) (args : ArgList (GroundTerm (sig.addConstants X)) (a :: w)) :
    (equivGroundAddConstants sig X s).symm
      (.app (w := (a :: w : List (sig.addConstants X).Sorts)) op args) =
      .app op (args.map (fun s' g ↦ (equivGroundAddConstants sig X s').symm g)) := by
  rw [equivGroundAddConstants, Equiv.coe_fn_symm_mk]
  erw [ofGroundAddConstants, ofGroundAddConstantsList_eq_map]; rfl

end MSTerm

/-! ### 4. Atomic Equations, Conditional Equations, and Sentences -/

/-- Closed atomic equation `lhs = rhs` of sort `sort` over `sig`. -/
@[ext] structure EqAtom (sig : MSASignature.{u}) : Type u where
  /-- Sort of both sides of the equation. -/
  sort : sig.Sorts
  /-- Left-hand side ground term. -/
  lhs : GroundTerm sig sort
  /-- Right-hand side ground term. -/
  rhs : GroundTerm sig sort

/-- Conditional equation `∀ vars, (⋀ premises) → lhs = rhs` over `sig`. -/
@[ext] structure CondEq (sig : MSASignature.{u}) : Type (u + 1) where
  /-- Universally quantified sort-indexed variable family. -/
  vars : sig.Sorts → Type u
  /-- List of equational premises in the extended signature `sig.addConstants vars`. -/
  premises : List (EqAtom (sig.addConstants vars))
  /-- Sort of the conclusion equation. -/
  sort : sig.Sorts
  /-- Left-hand side of the conclusion equation. -/
  lhs : GroundTerm (sig.addConstants vars) sort
  /-- Right-hand side of the conclusion equation. -/
  rhs : GroundTerm (sig.addConstants vars) sort

namespace CondEq

/-- A conditional equation is unconditional if its premise list is empty. -/
def IsUnconditional {sig : MSASignature.{u}} (c : CondEq sig) : Prop := c.premises = []

@[simp, grind =] lemma isUnconditional_iff {sig : MSASignature.{u}} (c : CondEq sig) :
    c.IsUnconditional ↔ c.premises = [] := Iff.rfl

end CondEq

/-- Many-sorted first-order sentences over `sig`, quantifying via constant extensions. -/
inductive MSSentence : MSASignature.{u} → Type (u + 1) where
  /-- Truth constant `⊤`. -/
  | top {sig : MSASignature.{u}} : MSSentence sig
  /-- Falsity constant `⊥`. -/
  | bot {sig : MSASignature.{u}} : MSSentence sig
  /-- Atomic equation `lhs = rhs`. -/
  | eq {sig : MSASignature.{u}} : EqAtom sig → MSSentence sig
  /-- Conjunction `ρ₁ ∧ ρ₂`. -/
  | conj {sig : MSASignature.{u}} : MSSentence sig → MSSentence sig → MSSentence sig
  /-- Disjunction `ρ₁ ∨ ρ₂`. -/
  | disj {sig : MSASignature.{u}} : MSSentence sig → MSSentence sig → MSSentence sig
  /-- Implication `ρ₁ → ρ₂`. -/
  | imp {sig : MSASignature.{u}} : MSSentence sig → MSSentence sig → MSSentence sig
  /-- Negation `¬ ρ`. -/
  | neg {sig : MSASignature.{u}} : MSSentence sig → MSSentence sig
  /-- Universal block quantification `∀ X, ρ`. -/
  | all {sig : MSASignature.{u}} (X : sig.Sorts → Type u) :
      MSSentence (sig.addConstants X) → MSSentence sig
  /-- Existential block quantification `∃ X, ρ`. -/
  | ex {sig : MSASignature.{u}} (X : sig.Sorts → Type u) :
      MSSentence (sig.addConstants X) → MSSentence sig

namespace MSSentence

/-- Predicate characterizing quantifier-free many-sorted sentences. -/
def IsQF : ∀ {sig : MSASignature.{u}}, MSSentence sig → Prop
  | _, .top => True
  | _, .bot => True
  | _, .eq _ => True
  | _, .conj ρ₁ ρ₂ => ρ₁.IsQF ∧ ρ₂.IsQF
  | _, .disj ρ₁ ρ₂ => ρ₁.IsQF ∧ ρ₂.IsQF
  | _, .imp ρ₁ ρ₂ => ρ₁.IsQF ∧ ρ₂.IsQF
  | _, .neg ρ => ρ.IsQF
  | _, .all _ _ => False
  | _, .ex _ _ => False

@[simp, grind =] lemma isQF_top {sig : MSASignature.{u}} :
    (MSSentence.top : MSSentence sig).IsQF ↔ True := Iff.rfl

@[simp, grind =] lemma isQF_bot {sig : MSASignature.{u}} :
    (MSSentence.bot : MSSentence sig).IsQF ↔ True := Iff.rfl

@[simp, grind =] lemma isQF_eq {sig : MSASignature.{u}} (a : EqAtom sig) :
    (MSSentence.eq a).IsQF ↔ True := Iff.rfl

@[simp, grind =] lemma isQF_conj {sig : MSASignature.{u}} (ρ₁ ρ₂ : MSSentence sig) :
    (MSSentence.conj ρ₁ ρ₂).IsQF ↔ ρ₁.IsQF ∧ ρ₂.IsQF := Iff.rfl

@[simp, grind =] lemma isQF_disj {sig : MSASignature.{u}} (ρ₁ ρ₂ : MSSentence sig) :
    (MSSentence.disj ρ₁ ρ₂).IsQF ↔ ρ₁.IsQF ∧ ρ₂.IsQF := Iff.rfl

@[simp, grind =] lemma isQF_imp {sig : MSASignature.{u}} (ρ₁ ρ₂ : MSSentence sig) :
    (MSSentence.imp ρ₁ ρ₂).IsQF ↔ ρ₁.IsQF ∧ ρ₂.IsQF := Iff.rfl

@[simp, grind =] lemma isQF_neg {sig : MSASignature.{u}} (ρ : MSSentence sig) :
    (MSSentence.neg ρ).IsQF ↔ ρ.IsQF := Iff.rfl

@[simp, grind =] lemma isQF_all {sig : MSASignature.{u}} (X : sig.Sorts → Type u)
    (ρ : MSSentence (sig.addConstants X)) : (MSSentence.all X ρ).IsQF ↔ False := Iff.rfl

@[simp, grind =] lemma isQF_ex {sig : MSASignature.{u}} (X : sig.Sorts → Type u)
    (ρ : MSSentence (sig.addConstants X)) : (MSSentence.ex X ρ).IsQF ↔ False := Iff.rfl

end MSSentence

/-- Translates a conditional equation into a universally quantified `MSSentence`. -/
def CondEq.toMSSentence {sig : MSASignature.{u}} (c : CondEq sig) : MSSentence sig :=
  .all c.vars (c.premises.foldr (fun a acc ↦ .imp (.eq a) acc) (.eq ⟨c.sort, c.lhs, c.rhs⟩))

lemma CondEq.toMSSentence_def {sig : MSASignature.{u}} (c : CondEq sig) :
    c.toMSSentence =
      .all c.vars (c.premises.foldr (fun a acc ↦ .imp (.eq a) acc) (.eq ⟨c.sort, c.lhs, c.rhs⟩)) :=
  rfl

end ManySortedAlgebra
