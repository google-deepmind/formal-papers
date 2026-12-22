module

public import PaperLib.ModelTheory.ManySorted.Algebra.Syntax
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso

/-!
# Many-Sorted Algebras, Homomorphisms, Isomorphisms, and Tarski Satisfaction

Semantic foundations for many-sorted equational and first-order algebra under standard Lean
axioms: many-sorted algebras (`MSAlgebra`), canonical equivalence with multi-sorted first-order
structures (`MSAlgebra.equivMSStructure`), open and closed term evaluation (`MSAlgebra.evalTerm`,
`MSAlgebra.eval`), constant expansions (`MSAlgebra.expandConstants`), the absolutely free ground
term algebra (`termAlgebra`), homomorphisms (`MSHom`), term preservation (`MSHom.term_pres`),
category structure (`instCategoryMSAlgebra`), isomorphisms and their characterization via sortwise
bijectivity (`MSIso`, `MSHom.isIso_iff_bijective`, `msIso_iff_bijective`, `msIsoEquivCatIso`), and
Tarski satisfaction (`MSSentence.Realize`, `MSTheory.Models`, `CondEq.HoldsIn`).

## Main declarations

- `ManySortedAlgebra.MSAlgebra`, `ManySortedAlgebra.MSAlgebra.toMSStructure`,
  `ManySortedAlgebra.MSAlgebra.equivMSStructure`, `ManySortedAlgebra.MSAlgebra.eval`,
  `ManySortedAlgebra.MSAlgebra.evalTerm`, `ManySortedAlgebra.MSAlgebra.expandConstants`,
  `ManySortedAlgebra.termAlgebra`, `ManySortedAlgebra.termAlgebra_eval_eq`
- `ManySortedAlgebra.MSHom`, `ManySortedAlgebra.MSHom.evalTerm_pres`,
  `ManySortedAlgebra.MSHom.term_pres`, `ManySortedAlgebra.instCategoryMSAlgebra`
- `ManySortedAlgebra.MSIso`, `ManySortedAlgebra.msIsoOfBijective`,
  `ManySortedAlgebra.MSHom.isIso_iff_bijective`, `ManySortedAlgebra.msIso_iff_bijective`,
  `ManySortedAlgebra.msIsoEquivCatIso`
- `ManySortedAlgebra.MSSentence.Realize`, `ManySortedAlgebra.MSSentence.realize_ex_iff_not_all_neg`,
  `ManySortedAlgebra.MSTheory.Models`, `ManySortedAlgebra.CondEq.HoldsIn`,
  `ManySortedAlgebra.CondEq.realize_toMSSentence_iff`

## References

* Răzvan Diaconescu, *Non-determinsitic algebraic rewriting as adjunction*, arXiv:2204.12133
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ManySortedAlgebra

universe u v v₁ v₂ v₃ w w₁ w₂

/-! ### 1. Algebras, First-Order Bridge, Evaluation, and Constant Expansions -/

/-- A many-sorted algebra over `sig` consists of a sort-indexed carrier family and an
interpretation `op f` for every operation symbol `f : sig.op w s`. -/
@[ext] structure MSAlgebra (sig : MSASignature.{u}) : Type (max u (v + 1)) where
  /-- Carrier type at each sort `s : sig.Sorts`. -/
  carrier : sig.Sorts → Type v
  /-- Operation interpretation for each symbol `f : sig.op w s`. -/
  op : ∀ {w : List sig.Sorts} {s : sig.Sorts}, sig.op w s → ArgList carrier w → carrier s

namespace MSAlgebra

/-- Terminal one-element `sig`-algebra in universe `v`. -/
def punit (sig : MSASignature.{u}) : MSAlgebra.{u, v} sig where
  carrier _ := PUnit; op _ _ := PUnit.unit

/-- Default `Inhabited` instance on `MSAlgebra sig` given by `MSAlgebra.punit`. -/
instance instInhabited (sig : MSASignature.{u}) : Inhabited (MSAlgebra.{u, v} sig) :=
  ⟨MSAlgebra.punit sig⟩

/-- Canonical `FirstOrder.MSLanguage.MSStructure` induced by an `MSAlgebra sig`. -/
@[instance_reducible] def toMSStructure {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) :
    sig.toMSLanguage.MSStructure A.carrier where
  funMap f x := A.op f ((ArgList.equivFn A.carrier _).symm x)
  relMap r := PEmpty.elim r

/-- Reconstructs an `MSAlgebra sig` from a multi-sorted structure over `sig.toMSLanguage`. -/
def ofMSStructure {sig : MSASignature.{u}} (M : sig.Sorts → Type v)
    (str : sig.toMSLanguage.MSStructure M) : MSAlgebra.{u, v} sig where
  carrier := M
  op {w s} f args :=
    str.funMap (n := w.length) (σ := w.get)
      (cast (congrArg (fun w' ↦ sig.op w' s) (List.ofFn_get w).symm) f)
      (ArgList.equivGet M w args)

private lemma fin_heq_val_eq {n m : ℕ} (h : n = m) {i : Fin n} {j : Fin m} (hij : HEq i j) :
    i.val = j.val := by
  subst h; cases eq_of_heq hij; rfl

private lemma equivFn_symm_equivGet_heq {S : Type u} {M : S → Type v} (w : List S)
    (args : ArgList M w) :
    HEq ((ArgList.equivFn M w.get).symm (ArgList.equivGet M w args)) args := by
  have hcast : (ArgList.equivFn M w.get).symm (ArgList.equivGet M w args) =
      cast (congrArg (ArgList M) (List.ofFn_get w).symm) args := by
    apply (ArgList.equivFn M w.get).injective
    rw [Equiv.apply_symm_apply]
    funext i
    rw [ArgList.equivFn_apply]
    have hget : ∀ (w₁ w₂ : List S) (hw : w₁ = w₂) (a₁ : ArgList M w₁) (a₂ : ArgList M w₂)
        (i₁ : Fin w₁.length) (i₂ : Fin w₂.length),
        HEq a₁ a₂ → i₁.val = i₂.val →
        HEq (ArgList.equivGet M w₁ a₁ i₁) (ArgList.equivGet M w₂ a₂ i₂) := by
      intro w₁ w₂ hw a₁ a₂ i₁ i₂ ha hi
      subst hw; cases eq_of_heq ha; cases Fin.ext hi; rfl
    exact eq_of_heq (((cast_heq _ _).trans
      (hget _ _ (List.ofFn_get w) _ args ⟨i.val, by simp [i.isLt]⟩ i (cast_heq _ args) rfl)).symm)
  rw [hcast]
  exact cast_heq _ args

private lemma equivGet_equivFn_symm {S : Type u} {M : S → Type v} {n : ℕ} (σ : Fin n → S)
    (x : ∀ i : Fin n, M (σ i)) :
    HEq (ArgList.equivGet M (List.ofFn σ) ((ArgList.equivFn M σ).symm x)) x := by
  refine Function.hfunext (congrArg Fin List.length_ofFn) fun i j hij ↦ ?_
  have hval : i.val = j.val := fin_heq_val_eq List.length_ofFn hij
  have happ := congrFun ((ArgList.equivFn M σ).apply_symm_apply x) j
  rw [ArgList.equivFn_apply] at happ
  have hi : i = ⟨j.val, by simp [j.isLt]⟩ := Fin.ext hval
  subst hi
  exact (cast_heq _ _).symm.trans (heq_of_eq happ)

/-- Canonical equivalence between `MSAlgebra sig` and carrier-bundled structures over
`sig.toMSLanguage`. -/
def equivMSStructure (sig : MSASignature.{u}) :
    MSAlgebra.{u, v} sig ≃ Σ (M : sig.Sorts → Type v), sig.toMSLanguage.MSStructure M where
  toFun A := ⟨A.carrier, A.toMSStructure⟩
  invFun S := ofMSStructure S.1 S.2
  left_inv A := by
    refine MSAlgebra.ext rfl (heq_of_eq ?_)
    funext w s f args
    dsimp [ofMSStructure, toMSStructure]
    have hop : ∀ (w₁ w₂ : List sig.Sorts) (hw : w₁ = w₂)
        (f₁ : sig.op w₁ s) (f₂ : sig.op w₂ s)
        (a₁ : ArgList A.carrier w₁) (a₂ : ArgList A.carrier w₂),
        HEq f₁ f₂ → HEq a₁ a₂ → A.op f₁ a₁ = A.op f₂ a₂ := by
      intro w₁ w₂ hw f₁ f₂ a₁ a₂ hf' ha'
      subst hw; cases eq_of_heq hf'; cases eq_of_heq ha'; rfl
    exact hop _ _ (List.ofFn_get w) _ f _ args (cast_heq _ f)
      (equivFn_symm_equivGet_heq w args)
  right_inv := fun ⟨M, str⟩ ↦ by
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext n σ s f x
    · dsimp [toMSStructure, ofMSStructure]
      have hw : List.length (List.ofFn σ) = n := List.length_ofFn
      have hσ : HEq (List.ofFn σ).get σ := by
        refine Function.hfunext (congrArg Fin hw) fun i j hij ↦ ?_
        have hval : i.val = j.val := fin_heq_val_eq hw hij
        have hget : (List.ofFn σ).get i = σ (Fin.cast hw i) := List.get_ofFn σ i
        have hj : Fin.cast hw i = j := Fin.ext hval
        exact heq_of_eq (hget.trans (congrArg σ hj))
      have hfun : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (σ₁ : Fin n₁ → sig.Sorts)
          (σ₂ : Fin n₂ → sig.Sorts) (hσ' : HEq σ₁ σ₂)
          (f₁ : sig.toMSLanguage.Functions n₁ σ₁ s) (f₂ : sig.toMSLanguage.Functions n₂ σ₂ s)
          (x₁ : ∀ i, M (σ₁ i)) (x₂ : ∀ i, M (σ₂ i)),
          HEq f₁ f₂ → HEq x₁ x₂ → str.funMap f₁ x₁ = str.funMap f₂ x₂ := by
        intro n₁ n₂ hn σ₁ σ₂ hσ' f₁ f₂ x₁ x₂ hf' hx'
        subst hn; cases eq_of_heq hσ'; cases eq_of_heq hf'; cases eq_of_heq hx'; rfl
      exact hfun _ _ hw _ _ hσ _ f _ x (cast_heq _ f) (equivGet_equivFn_symm σ x)
    · exact PEmpty.elim ‹_›

mutual
  /-- Universe-lifted open term evaluation helper for `MSAlgebra.evalTerm`. -/
  def evalTermULift {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
      {X : sig.Sorts → Type w} (θ : ∀ s, X s → A.carrier s) :
      ∀ {s : sig.Sorts}, MSTerm sig X s → ULift.{u} (A.carrier s)
    | _, .var x => ⟨θ _ x⟩
    | _, .app f args => ⟨A.op f (evalTermArgList A θ args)⟩

  /-- Evaluates an `ArgList` of open terms in `A` under variable assignment `θ`. -/
  def evalTermArgList {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
      {X : sig.Sorts → Type w} (θ : ∀ s, X s → A.carrier s) :
      ∀ {w : List sig.Sorts}, ArgList (MSTerm sig X) w → ArgList A.carrier w
    | _, .nil => .nil
    | _, .cons t ts => .cons (evalTermULift A θ t).down (evalTermArgList A θ ts)
end

/-- Evaluates an open term `MSTerm sig X s` in `A` under variable assignment `θ`. -/
def evalTerm {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) {X : sig.Sorts → Type w}
    (θ : ∀ s, X s → A.carrier s) {s : sig.Sorts} (t : MSTerm sig X s) : A.carrier s :=
  (evalTermULift A θ t).down

private lemma evalTermArgList_eq_map {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type w} (θ : ∀ s, X s → A.carrier s) :
    ∀ {w : List sig.Sorts} (args : ArgList (MSTerm sig X) w),
      evalTermArgList A θ args = args.map (fun _ t ↦ A.evalTerm θ t)
  | _, .nil => rfl
  | _, .cons t ts => by rw [evalTermArgList, evalTermArgList_eq_map A θ ts]; rfl

@[simp] lemma evalTerm_var {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type w} (θ : ∀ s, X s → A.carrier s) {s : sig.Sorts} (x : X s) :
    A.evalTerm θ (.var x) = θ s x := rfl

@[simp] lemma evalTerm_app {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type w} (θ : ∀ s, X s → A.carrier s) {w : List sig.Sorts} {s : sig.Sorts}
    (f : sig.op w s) (args : ArgList (MSTerm sig X) w) :
    A.evalTerm θ (.app f args) = A.op f (args.map (fun _ t ↦ A.evalTerm θ t)) := by
  rw [evalTerm, evalTermULift, evalTermArgList_eq_map]

/-- Evaluates a closed term `GroundTerm sig s` in `A`. -/
def eval {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) {s : sig.Sorts}
    (t : GroundTerm sig s) : A.carrier s := A.evalTerm (fun _ e ↦ PEmpty.elim e) t

/-- Evaluates an `ArgList` of closed terms in `A`. -/
def evalArgList {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) {w : List sig.Sorts}
    (args : ArgList (GroundTerm sig) w) : ArgList A.carrier w :=
  evalTermArgList A (fun _ e ↦ PEmpty.elim e) args

lemma evalArgList_eq_map {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {w : List sig.Sorts} (args : ArgList (GroundTerm sig) w) :
    A.evalArgList args = args.map (fun _ t ↦ A.eval t) :=
  evalTermArgList_eq_map A (fun _ e ↦ PEmpty.elim e) args

@[simp] lemma eval_app {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {w : List sig.Sorts} {s : sig.Sorts} (f : sig.op w s) (args : ArgList (GroundTerm sig) w) :
    A.eval (.app f args) = A.op f (A.evalArgList args) := rfl

@[simp] lemma evalArgList_nil {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) :
    A.evalArgList .nil = .nil := rfl

@[simp] lemma evalArgList_cons {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {s : sig.Sorts} {w : List sig.Sorts} (t : GroundTerm sig s) (ts : ArgList (GroundTerm sig) w) :
    A.evalArgList (.cons t ts) = .cons (A.eval t) (A.evalArgList ts) := rfl

lemma eval_eq_evalTerm {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {s : sig.Sorts} (t : GroundTerm sig s) :
    A.eval t = A.evalTerm (fun _ e ↦ PEmpty.elim e) t := rfl

/-- Expands `A : MSAlgebra sig` to `sig.addConstants X` via `θ : ∀ s, X s → A.carrier s`. -/
def expandConstants {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type u} (θ : ∀ s, X s → A.carrier s) :
    MSAlgebra.{u, v} (sig.addConstants X) where
  carrier := A.carrier
  op {w s} f args := match w, s, f, args with
    | [], _, Sum.inl f, args => A.op f args
    | [], s, Sum.inr x, _ => θ s x
    | _ :: _, _, f, args => A.op f args

@[simp] lemma expandConstants_carrier {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type u} (θ : ∀ s, X s → A.carrier s) :
    (A.expandConstants θ).carrier = A.carrier := rfl

@[simp] lemma expandConstants_op_inl {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type u} (θ : ∀ s, X s → A.carrier s) {s : sig.Sorts}
    (f : sig.op [] s) (args : ArgList A.carrier []) :
    (A.expandConstants θ).op (w := []) (Sum.inl f) args = A.op f args := rfl

@[simp] lemma expandConstants_op_inr {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type u} (θ : ∀ s, X s → A.carrier s) {s : sig.Sorts}
    (x : X s) (args : ArgList A.carrier []) :
    (A.expandConstants θ).op (w := []) (Sum.inr x) args = θ s x := rfl

@[simp] lemma expandConstants_op_cons {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type u} (θ : ∀ s, X s → A.carrier s) {a : sig.Sorts}
    {w : List sig.Sorts} {s : sig.Sorts} (f : sig.op (a :: w) s)
    (args : ArgList A.carrier (a :: w)) :
    (A.expandConstants θ).op (w := a :: w) f args = A.op f args := rfl

@[simp] lemma expandConstants_op_injOp {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type u} (θ : ∀ s, X s → A.carrier s) {w : List sig.Sorts}
    {s : sig.Sorts} (f : sig.op w s) (args : ArgList A.carrier w) :
    (A.expandConstants θ).op (sig.injOp f) args = A.op f args := by cases w <;> rfl

@[simp] lemma expandConstants_eval_equivGroundAddConstants {sig : MSASignature.{u}}
    (A : MSAlgebra.{u, v} sig) {X : sig.Sorts → Type u} (θ : ∀ s, X s → A.carrier s) :
    ∀ {s : sig.Sorts} (t : MSTerm sig X s),
      (A.expandConstants θ).eval (MSTerm.equivGroundAddConstants sig X s t) = A.evalTerm θ t := by
  intro s t; induction t using MSTerm.recOn_term with
  | hvar _ => rfl
  | happ op args ih =>
      rw [MSTerm.equivGroundAddConstants_app, evalTerm_app]
      have h1 : (A.expandConstants θ).eval
          (.app (sig.injOp op) (args.map (fun s' t ↦ MSTerm.equivGroundAddConstants sig X s' t))) =
          (A.expandConstants θ).op (sig.injOp op)
            ((args.map (fun s' t ↦ MSTerm.equivGroundAddConstants sig X s' t)).map
              (fun _ g ↦ (A.expandConstants θ).eval g)) := by
        erw [eval_app, evalArgList_eq_map]; rfl
      rw [h1]
      erw [expandConstants_op_injOp, ArgList.map_comp]
      congr 1; exact ArgList.map_congr ih

lemma evalTerm_subst {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type w₁} {Y : sig.Sorts → Type w₂}
    (θ : ∀ s, Y s → A.carrier s) (σ : ∀ s, X s → MSTerm sig Y s) :
    ∀ {s : sig.Sorts} (t : MSTerm sig X s),
      A.evalTerm θ (t.subst σ) = A.evalTerm (fun s x ↦ A.evalTerm θ (σ s x)) t := by
  intro s t; induction t using MSTerm.recOn_term with
  | hvar _ => simp | happ _ _ ih => simp [ArgList.map_comp, ArgList.map_congr ih]

lemma expandConstants_eval_subst {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    {X : sig.Sorts → Type u} (σ : ∀ s, X s → GroundTerm sig s)
    {s : sig.Sorts} (g : GroundTerm (sig.addConstants X) s) :
    (A.expandConstants (fun s x ↦ A.eval (σ s x))).eval g =
      A.eval (((MSTerm.equivGroundAddConstants sig X s).symm g).subst σ) := by
  have hg : g = MSTerm.equivGroundAddConstants sig X s
      ((MSTerm.equivGroundAddConstants sig X s).symm g) :=
    ((MSTerm.equivGroundAddConstants sig X s).apply_symm_apply g).symm
  conv_lhs => rw [hg]
  rw [expandConstants_eval_equivGroundAddConstants, eval_eq_evalTerm, evalTerm_subst]; rfl

end MSAlgebra

/-- The absolutely free ground term algebra over `sig`. -/
def termAlgebra (sig : MSASignature.{u}) : MSAlgebra.{u, u} sig where
  carrier := GroundTerm sig; op f args := .app f args

@[simp] lemma termAlgebra_carrier (sig : MSASignature.{u}) :
    (termAlgebra sig).carrier = GroundTerm sig := rfl

@[simp] lemma termAlgebra_op (sig : MSASignature.{u}) {w : List sig.Sorts} {s : sig.Sorts}
    (f : sig.op w s) (args : ArgList (GroundTerm sig) w) :
    (termAlgebra sig).op f args = .app f args := rfl

/-- Evaluating a ground term `t` in `termAlgebra sig` returns `t` itself. -/
@[simp] theorem termAlgebra_eval_eq (sig : MSASignature.{u}) :
    ∀ {s : sig.Sorts} (t : GroundTerm sig s), (termAlgebra sig).eval t = t := by
  intro s t; induction t using MSTerm.recOn_term with
  | hvar e => exact PEmpty.elim e
  | happ _ args ih =>
      simp only [MSAlgebra.eval_app, MSAlgebra.evalArgList_eq_map]
      congr 1; exact (ArgList.map_congr ih).trans (ArgList.map_id args)

/-! ### 2. Homomorphisms, Categories, and Isomorphisms -/

/-- Homomorphism between many-sorted `sig`-algebras `A` and `B`. -/
@[ext] structure MSHom {sig : MSASignature.{u}} (A : MSAlgebra.{u, v₁} sig)
    (B : MSAlgebra.{u, v₂} sig) : Type (max u v₁ v₂) where
  /-- Underlying family of functions on each sort `s : sig.Sorts`. -/
  toFun : ∀ s, A.carrier s → B.carrier s
  /-- Commutation with all operation symbols `f : sig.op w s`. -/
  map_op' : ∀ {w : List sig.Sorts} {s : sig.Sorts} (f : sig.op w s)
    (args : ArgList A.carrier w), toFun s (A.op f args) = B.op f (args.map toFun)

namespace MSHom

/-- Coercion from an `MSHom A B` to its sort-indexed family of carrier functions. -/
instance instCoeFun {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} : CoeFun (MSHom A B) (fun _ ↦ ∀ s, A.carrier s → B.carrier s) :=
  ⟨MSHom.toFun⟩

@[simp] lemma map_op {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (h : MSHom A B) {w : List sig.Sorts} {s : sig.Sorts}
    (f : sig.op w s) (args : ArgList A.carrier w) :
    h s (A.op f args) = B.op f (args.map h) := h.map_op' f args

/-- Identity homomorphism on `A`. -/
protected def id {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) : MSHom A A where
  toFun _ x := x; map_op' _ _ := by simp

@[simp] lemma id_apply {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) (s : sig.Sorts)
    (x : A.carrier s) : MSHom.id A s x = x := rfl

/-- Composition of algebra homomorphisms `g ∘ f`. -/
def comp {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig} {B : MSAlgebra.{u, v₂} sig}
    {C : MSAlgebra.{u, v₃} sig} (g : MSHom B C) (f : MSHom A B) : MSHom A C where
  toFun s x := g s (f s x); map_op' _ _ := by simp [ArgList.map_comp]

@[simp] lemma comp_apply {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} {C : MSAlgebra.{u, v₃} sig} (g : MSHom B C) (f : MSHom A B)
    (s : sig.Sorts) (x : A.carrier s) : g.comp f s x = g s (f s x) := rfl

@[simp] lemma id_comp {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (f : MSHom A B) : (MSHom.id B).comp f = f := rfl

@[simp] lemma comp_id {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (f : MSHom A B) : f.comp (MSHom.id A) = f := rfl

@[simp] lemma comp_assoc {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} {C : MSAlgebra.{u, v₃} sig} {D : MSAlgebra.{u, w} sig}
    (h : MSHom C D) (g : MSHom B C) (f : MSHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Homomorphisms preserve open term evaluation. -/
theorem evalTerm_pres {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (h : MSHom A B) {X : sig.Sorts → Type w}
    (θ : ∀ s, X s → A.carrier s) :
    ∀ {s : sig.Sorts} (t : MSTerm sig X s),
      h s (A.evalTerm θ t) = B.evalTerm (fun s x ↦ h s (θ s x)) t := by
  intro s t; induction t using MSTerm.recOn_term with
  | hvar _ => simp | happ _ _ ih => simp [ArgList.map_comp, ArgList.map_congr ih]

/-- Homomorphisms preserve closed term evaluation. -/
@[simp] theorem term_pres {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (h : MSHom A B) {s : sig.Sorts} (t : GroundTerm sig s) :
    h s (A.eval t) = B.eval t := by
  rw [A.eval_eq_evalTerm, B.eval_eq_evalTerm, h.evalTerm_pres]
  congr 1; funext _ e; exact PEmpty.elim e

/-- Lifts a homomorphism `h : MSHom A B` to constant expansions over `X`. -/
def expandConstants {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (h : MSHom A B) {X : sig.Sorts → Type u}
    (θ : ∀ s, X s → A.carrier s) :
    MSHom (A.expandConstants θ) (B.expandConstants (fun s x ↦ h s (θ s x))) where
  toFun := h
  map_op' {w _} f args := by
    cases w with
    | nil => rcases f with f | _ <;> [exact h.map_op f args; rfl]
    | cons _ _ => exact h.map_op f args

@[simp] lemma expandConstants_apply {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (h : MSHom A B) {X : sig.Sorts → Type u}
    (θ : ∀ s, X s → A.carrier s) (s : sig.Sorts) (x : A.carrier s) :
    h.expandConstants θ s x = h s x := rfl

end MSHom

/-- Category structure on `MSAlgebra.{u, v} sig`. -/
instance instCategoryMSAlgebra (sig : MSASignature.{u}) :
    CategoryTheory.Category.{max u v, max u (v + 1)} (MSAlgebra.{u, v} sig) where
  Hom A B := MSHom A B; id A := MSHom.id A; comp f g := MSHom.comp g f
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

@[simp] lemma cat_id_eq {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) :
    (CategoryTheory.CategoryStruct.id A : MSHom A A) = MSHom.id A := rfl

@[simp] lemma cat_comp_eq {sig : MSASignature.{u}} {A B C : MSAlgebra.{u, v} sig}
    (f : A ⟶ B) (g : B ⟶ C) :
    (CategoryTheory.CategoryStruct.comp f g : MSHom A C) = g.comp f := rfl

/-- Isomorphism between many-sorted `sig`-algebras `A` and `B`. -/
@[ext] structure MSIso {sig : MSASignature.{u}} (A : MSAlgebra.{u, v₁} sig)
    (B : MSAlgebra.{u, v₂} sig) : Type (max u v₁ v₂) where
  /-- Forward homomorphism. -/
  hom : MSHom A B
  /-- Inverse homomorphism. -/
  inv : MSHom B A
  /-- Left inverse law `inv ∘ hom = id`. -/
  hom_inv_id : inv.comp hom = MSHom.id A
  /-- Right inverse law `hom ∘ inv = id`. -/
  inv_hom_id : hom.comp inv = MSHom.id B

namespace MSIso

/-- Reflexive isomorphism on `A`. -/
protected def refl {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) : MSIso A A :=
  ⟨MSHom.id A, MSHom.id A, rfl, rfl⟩

/-- Symmetry of algebra isomorphisms. -/
protected def symm {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (e : MSIso A B) : MSIso B A :=
  ⟨e.inv, e.hom, e.inv_hom_id, e.hom_inv_id⟩

/-- Transitivity of algebra isomorphisms. -/
protected def trans {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} {C : MSAlgebra.{u, v₃} sig}
    (e₁ : MSIso A B) (e₂ : MSIso B C) : MSIso A C where
  hom := e₂.hom.comp e₁.hom; inv := e₁.inv.comp e₂.inv
  hom_inv_id := by
    rw [MSHom.comp_assoc, ← MSHom.comp_assoc e₂.inv, e₂.hom_inv_id, MSHom.id_comp, e₁.hom_inv_id]
  inv_hom_id := by
    rw [MSHom.comp_assoc, ← MSHom.comp_assoc e₁.hom, e₁.inv_hom_id, MSHom.id_comp, e₂.inv_hom_id]

@[simp] lemma hom_inv_apply {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (e : MSIso A B) (s : sig.Sorts) (x : A.carrier s) :
    e.inv s (e.hom s x) = x :=
  congrFun (congrArg (fun h : MSHom A A ↦ h.toFun s) e.hom_inv_id) x

@[simp] lemma inv_hom_apply {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (e : MSIso A B) (s : sig.Sorts) (y : B.carrier s) :
    e.hom s (e.inv s y) = y :=
  congrFun (congrArg (fun h : MSHom B B ↦ h.toFun s) e.inv_hom_id) y

lemma bijective {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (e : MSIso A B) (s : sig.Sorts) :
    Function.Bijective (e.hom s) :=
  Function.bijective_iff_has_inverse.mpr ⟨e.inv s, e.hom_inv_apply s, e.inv_hom_apply s⟩

end MSIso

/-- Constructs an `MSIso A B` from a sort-wise bijective homomorphism using `Equiv.ofBijective`. -/
noncomputable def msIsoOfBijective {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (h : MSHom A B) (hb : ∀ s, Function.Bijective (h s)) :
    MSIso A B :=
  let e : ∀ s, A.carrier s ≃ B.carrier s := fun s ↦ Equiv.ofBijective (h s) (hb s)
  { hom := h
    inv :=
      { toFun := fun s y ↦ (e s).symm y
        map_op' := fun {w s} f args ↦ (e s).injective (by
          have h1 : (e s) ((e s).symm (B.op f args)) = B.op f args := (e s).apply_symm_apply _
          change (e s) ((e s).symm (B.op f args)) =
            h s (A.op f (args.map (fun s' y ↦ (e s').symm y)))
          rw [h1, h.map_op]; congr 1; clear f h1
          induction args with
          | nil => rfl
          | cons y ys ih => exact congrArg₂ ArgList.cons ((e _).apply_symm_apply y).symm ih) }
    hom_inv_id := by ext s x; exact (e s).symm_apply_apply x
    inv_hom_id := by ext s y; exact (e s).apply_symm_apply y }

/-- A homomorphism `h : MSHom A B` admits a two-sided inverse homomorphism iff `h s` is bijective
for every sort `s`. -/
theorem MSHom.isIso_iff_bijective {sig : MSASignature.{u}} {A : MSAlgebra.{u, v₁} sig}
    {B : MSAlgebra.{u, v₂} sig} (h : MSHom A B) :
    (∃ g : MSHom B A, g.comp h = MSHom.id A ∧ h.comp g = MSHom.id B) ↔
      ∀ s, Function.Bijective (h s) :=
  ⟨fun ⟨g, hgh, hhg⟩ s ↦ (MSIso.mk h g hgh hhg).bijective s,
   fun hb ↦ let e := msIsoOfBijective h hb; ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩

/-- Two many-sorted algebras are isomorphic iff there exists a sort-wise bijective homomorphism. -/
theorem msIso_iff_bijective {sig : MSASignature.{u}} (A : MSAlgebra.{u, v₁} sig)
    (B : MSAlgebra.{u, v₂} sig) :
    Nonempty (MSIso A B) ↔ ∃ h : MSHom A B, ∀ s, Function.Bijective (h s) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.hom, e.bijective⟩, fun ⟨h, hb⟩ ↦ ⟨msIsoOfBijective h hb⟩⟩

/-- Equivalence between `MSIso A B` and categorical isomorphisms `A ≅ B` in `MSAlgebra sig`. -/
def msIsoEquivCatIso {sig : MSASignature.{u}} (A B : MSAlgebra.{u, v} sig) :
    MSIso A B ≃ (A ≅ B) where
  toFun e := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  invFun e := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  left_inv _ := rfl; right_inv _ := rfl

@[simp] lemma msIsoEquivCatIso_hom {sig : MSASignature.{u}} {A B : MSAlgebra.{u, v} sig}
    (e : MSIso A B) : (msIsoEquivCatIso A B e).hom = e.hom := rfl

@[simp] lemma msIsoEquivCatIso_inv {sig : MSASignature.{u}} {A B : MSAlgebra.{u, v} sig}
    (e : MSIso A B) : (msIsoEquivCatIso A B e).inv = e.inv := rfl

/-! ### 3. Tarski Satisfaction -/

namespace MSSentence

/-- Tarski satisfaction of a many-sorted sentence `ρ : MSSentence sig` in `A : MSAlgebra sig`. -/
def Realize : ∀ {sig : MSASignature.{u}}, MSAlgebra.{u, v} sig → MSSentence sig → Prop
  | _, _, .top => True
  | _, _, .bot => False
  | _, A, .eq a => A.eval a.lhs = A.eval a.rhs
  | _, A, .conj ρ₁ ρ₂ => ρ₁.Realize A ∧ ρ₂.Realize A
  | _, A, .disj ρ₁ ρ₂ => ρ₁.Realize A ∨ ρ₂.Realize A
  | _, A, .imp ρ₁ ρ₂ => ρ₁.Realize A → ρ₂.Realize A
  | _, A, .neg ρ => ¬ ρ.Realize A
  | _, A, .all X ρ => ∀ θ : (∀ s, X s → A.carrier s), ρ.Realize (A.expandConstants θ)
  | _, A, .ex X ρ => ∃ θ : (∀ s, X s → A.carrier s), ρ.Realize (A.expandConstants θ)

@[simp] lemma realize_top {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) :
    (MSSentence.top : MSSentence sig).Realize A ↔ True := Iff.rfl

@[simp] lemma realize_bot {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) :
    (MSSentence.bot : MSSentence sig).Realize A ↔ False := Iff.rfl

@[simp] lemma realize_eq {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) (a : EqAtom sig) :
    (MSSentence.eq a).Realize A ↔ A.eval a.lhs = A.eval a.rhs := Iff.rfl

@[simp] lemma realize_conj {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    (ρ₁ ρ₂ : MSSentence sig) :
    (MSSentence.conj ρ₁ ρ₂).Realize A ↔ ρ₁.Realize A ∧ ρ₂.Realize A := Iff.rfl

@[simp] lemma realize_disj {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    (ρ₁ ρ₂ : MSSentence sig) :
    (MSSentence.disj ρ₁ ρ₂).Realize A ↔ ρ₁.Realize A ∨ ρ₂.Realize A := Iff.rfl

@[simp] lemma realize_imp {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    (ρ₁ ρ₂ : MSSentence sig) :
    (MSSentence.imp ρ₁ ρ₂).Realize A ↔ (ρ₁.Realize A → ρ₂.Realize A) := Iff.rfl

@[simp] lemma realize_neg {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    (ρ : MSSentence sig) : (MSSentence.neg ρ).Realize A ↔ ¬ ρ.Realize A := Iff.rfl

@[simp] lemma realize_all {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    (X : sig.Sorts → Type u) (ρ : MSSentence (sig.addConstants X)) :
    (MSSentence.all X ρ).Realize A ↔
      ∀ θ : (∀ s, X s → A.carrier s), ρ.Realize (A.expandConstants θ) := Iff.rfl

@[simp] lemma realize_ex {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    (X : sig.Sorts → Type u) (ρ : MSSentence (sig.addConstants X)) :
    (MSSentence.ex X ρ).Realize A ↔
      ∃ θ : (∀ s, X s → A.carrier s), ρ.Realize (A.expandConstants θ) := Iff.rfl

/-- Classical duality `A ⊨ ∃ X, ρ ↔ ¬ (A ⊨ ∀ X, ¬ ρ)`. -/
theorem realize_ex_iff_not_all_neg {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    (X : sig.Sorts → Type u) (ρ : MSSentence (sig.addConstants X)) :
    (MSSentence.ex X ρ).Realize A ↔ ¬ (MSSentence.all X (.neg ρ)).Realize A := by
  classical
  simp

end MSSentence

namespace MSTheory

/-- A many-sorted algebra `A` models a set `T` of sentences iff `A` realizes every `ρ ∈ T`. -/
def Models {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) (T : Set (MSSentence sig)) :
    Prop := ∀ ρ ∈ T, ρ.Realize A

@[simp, grind =] lemma models_iff {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    (T : Set (MSSentence sig)) : MSTheory.Models A T ↔ ∀ ρ ∈ T, ρ.Realize A := Iff.rfl

end MSTheory

namespace CondEq

/-- A conditional equation `c` holds in `A` iff every variable valuation satisfying all premises
of `c` also satisfies the conclusion `c.lhs = c.rhs`. -/
def HoldsIn {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig) (c : CondEq sig) : Prop :=
  ∀ θ : (∀ s, c.vars s → A.carrier s),
    (∀ a ∈ c.premises, (A.expandConstants θ).eval a.lhs = (A.expandConstants θ).eval a.rhs) →
      (A.expandConstants θ).eval c.lhs = (A.expandConstants θ).eval c.rhs

@[simp, grind =] lemma holdsIn_iff {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    (c : CondEq sig) :
    c.HoldsIn A ↔
      ∀ θ : (∀ s, c.vars s → A.carrier s),
        (∀ a ∈ c.premises, (A.expandConstants θ).eval a.lhs = (A.expandConstants θ).eval a.rhs) →
          (A.expandConstants θ).eval c.lhs = (A.expandConstants θ).eval c.rhs := Iff.rfl

private lemma realize_foldr_imp {sig : MSASignature.{u}} (B : MSAlgebra.{u, v} sig)
    (ps : List (EqAtom sig)) (concl : MSSentence sig) :
    (ps.foldr (fun a acc ↦ .imp (.eq a) acc) concl).Realize B ↔
      ((∀ a ∈ ps, B.eval a.lhs = B.eval a.rhs) → concl.Realize B) := by
  induction ps with
  | nil => simp
  | cons _ _ ih =>
      simp only [List.foldr_cons, MSSentence.realize_imp, MSSentence.realize_eq,
        List.mem_cons, forall_eq_or_imp]
      rw [ih]; tauto

/-- Satisfaction of `CondEq.toMSSentence c` in `A` is equivalent to `c.HoldsIn A`. -/
@[simp] theorem realize_toMSSentence_iff {sig : MSASignature.{u}} (A : MSAlgebra.{u, v} sig)
    (c : CondEq sig) : (CondEq.toMSSentence c).Realize A ↔ c.HoldsIn A := by
  simp only [toMSSentence_def, MSSentence.realize_all, realize_foldr_imp,
    MSSentence.realize_eq, holdsIn_iff]

end CondEq

end ManySortedAlgebra
