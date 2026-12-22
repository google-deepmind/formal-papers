module

public import PaperLib.Algebra.Universal.Clone.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases

/-!
# Abstract Clones, Graded Homomorphisms, Models, and Universal Constructions

This module develops the universal-algebraic theory of abstract clones (Lawvere theories in
Taylor's graded-operation presentation), following Walter Taylor (1973), *Characterizing
Mal'cev conditions* (Algebra Universalis 3, 351–397), P. M. Cohn (1981), *Universal Algebra*,
and S. Burris and H. P. Sankappanavar (1981), *A Course in Universal Algebra*:

1. **Abstract clones and variable reindexing**: the universe-polymorphic carrier
   `PaperLib.Algebra.AbstractClone` of graded operations `op : ℕ → Type u` (including `n = 0`),
   coordinate projections `proj`, and associative, unital superposition `comp`, together with
   variable reindexing `PaperLib.Algebra.AbstractClone.reindex`.
2. **Graded hom sets and endomorphism clones**: graded function spaces
   `PaperLib.Algebra.AbstractClone.homGraded`, pre- and post-composition
   (`PaperLib.Algebra.AbstractClone.precomp`, `PaperLib.Algebra.AbstractClone.postcomp`), and the
   endomorphism clone `PaperLib.Algebra.AbstractClone.endClone`.
3. **Clone homomorphisms and isomorphisms**: morphisms `PaperLib.Algebra.AbstractClone.Hom` and
   isomorphisms `PaperLib.Algebra.AbstractClone.Equiv` across arbitrary universe levels.
4. **Models and model homomorphisms**: models `PaperLib.Algebra.AbstractClone.ModelType` via
   actions into `endClone`, and model homomorphisms `PaperLib.Algebra.AbstractClone.ModelType.Hom`
   via the graded-hom commutative square.
5. **Universal constructions and bridge to function clones**: indexed products of abstract
   clones `PaperLib.Algebra.AbstractClone.prod`, universe lifting
   `PaperLib.Algebra.AbstractClone.ulift`, the initial projection clone
   `PaperLib.Algebra.AbstractClone.projClone`, the terminal trivial clone
   `PaperLib.Algebra.AbstractClone.terminalClone`, the canonical bridge
   `PaperLib.Algebra.AbstractClone.ModelType.toFunctionClone` to `PaperLib.Clone` (recovering `⊤`
   for `endClone` and `⊥` for `projClone`), and concrete benchmarks on `endClone Bool` and
   `endClone ℤ`.

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Algebra.AbstractClone`, `PaperLib.Algebra.AbstractClone.comp_congr`,
  `PaperLib.Algebra.AbstractClone.reindex`, `PaperLib.Algebra.AbstractClone.reindex_id`,
  `PaperLib.Algebra.AbstractClone.reindex_comp`, `PaperLib.Algebra.AbstractClone.reindex_proj`.
- `PaperLib.Algebra.AbstractClone.homGraded`, `PaperLib.Algebra.AbstractClone.precomp`,
  `PaperLib.Algebra.AbstractClone.postcomp`, `PaperLib.Algebra.AbstractClone.precomp_postcomp`,
  `PaperLib.Algebra.AbstractClone.endClone`, `PaperLib.Algebra.AbstractClone.endClone_proj`,
  `PaperLib.Algebra.AbstractClone.endClone_comp`.
- `PaperLib.Algebra.AbstractClone.Hom`, `PaperLib.Algebra.AbstractClone.Hom.id`,
  `PaperLib.Algebra.AbstractClone.Hom.comp`, `PaperLib.Algebra.AbstractClone.Hom.map_reindex`,
  `PaperLib.Algebra.AbstractClone.Equiv`, `PaperLib.Algebra.AbstractClone.Equiv.refl`,
  `PaperLib.Algebra.AbstractClone.Equiv.symm`, `PaperLib.Algebra.AbstractClone.Equiv.trans`,
  `PaperLib.Algebra.AbstractClone.Equiv.toEquivAt`,
  `PaperLib.Algebra.AbstractClone.Equiv.ofBijective`,
  `PaperLib.Algebra.AbstractClone.Equiv.ofBijective_toEquivAt`,
  `PaperLib.Algebra.AbstractClone.Equiv.exists_toHom_eq_iff_bijective`.
- `PaperLib.Algebra.AbstractClone.ModelType`, `PaperLib.Algebra.AbstractClone.ModelType.Hom`,
  `PaperLib.Algebra.AbstractClone.ModelType.Hom.map_act`,
  `PaperLib.Algebra.AbstractClone.ModelType.Hom.ofMapAct`,
  `PaperLib.Algebra.AbstractClone.ModelType.Hom.id`,
  `PaperLib.Algebra.AbstractClone.ModelType.Hom.comp`.
- `PaperLib.Algebra.AbstractClone.prod`, `PaperLib.Algebra.AbstractClone.prodProj`,
  `PaperLib.Algebra.AbstractClone.prodLift`, `PaperLib.Algebra.AbstractClone.prod_universal`,
  `PaperLib.Algebra.AbstractClone.ulift`, `PaperLib.Algebra.AbstractClone.uliftEquiv`,
  `PaperLib.Algebra.AbstractClone.projClone`, `PaperLib.Algebra.AbstractClone.projCloneTo`,
  `PaperLib.Algebra.AbstractClone.projClone_initial`,
  `PaperLib.Algebra.AbstractClone.terminalClone`,
  `PaperLib.Algebra.AbstractClone.toTerminalClone`,
  `PaperLib.Algebra.AbstractClone.terminalClone_terminal`.
- `PaperLib.Algebra.AbstractClone.ModelType.toFunctionClone`,
  `PaperLib.Algebra.AbstractClone.ModelType.mem_toFunctionClone_ops_iff`,
  `PaperLib.Algebra.AbstractClone.endClone_toFunctionClone_eq_top`,
  `PaperLib.Algebra.AbstractClone.projClone_toFunctionClone_eq_bot`,
  `PaperLib.Algebra.AbstractClone.projClone_toFunctionClone_lt_endClone_bool`,
  `PaperLib.Algebra.AbstractClone.not_nonempty_equiv_projClone_endClone_bool`,
  `PaperLib.Algebra.AbstractClone.projClone_toFunctionClone_lt_endClone_int`.

## References

* Soichiro Fujii, *Introduction to universal algebra and clones*, arXiv:2004.10983 (2020)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

universe u v w x y

namespace Algebra

/-- An abstract clone (Lawvere theory in graded-operation presentation) consists of a graded
family `op n` of `n`-ary abstract operations (`n : ℕ`, including `n = 0`), distinguished
coordinate projections `proj i`, and an associative, unital superposition operation `comp`. -/
structure AbstractClone : Type (u + 1) where
  /-- For each arity `n : ℕ`, the type of `n`-ary abstract operations. -/
  op : ℕ → Type u
  /-- Distinguished `i`-th `n`-ary projection symbol `pᵢ⁽ⁿ⁾` for `i : Fin n`. -/
  proj : ∀ {n : ℕ}, Fin n → op n
  /-- Superposition `comp φ θ` of a `k`-ary operation `φ` with a `k`-tuple `θ` of `n`-ary
  operations. -/
  comp : ∀ {k n : ℕ}, op k → (Fin k → op n) → op n
  /-- Left projection law `(CA1)`: composing projection `j` with `θ` selects `θ j`. -/
  comp_proj_left : ∀ {k n : ℕ} (j : Fin k) (θ : Fin k → op n), comp (proj j) θ = θ j
  /-- Right projection law `(CA2)`: composing `θ` with all projections returns `θ`. -/
  comp_proj_right : ∀ {n : ℕ} (θ : op n), comp θ proj = θ
  /-- Associativity of superposition `(CA3)`. -/
  comp_assoc : ∀ {l k n : ℕ} (ψ : op l) (φ : Fin l → op k) (θ : Fin k → op n),
    comp ψ (fun i ↦ comp (φ i) θ) = comp (comp ψ φ) θ

attribute [simp] AbstractClone.comp_proj_left AbstractClone.comp_proj_right

namespace AbstractClone

section Reindex

/-- Congruence for superposition `T.comp` in both arguments. -/
theorem comp_congr {T : AbstractClone.{u}} {k n : ℕ} {φ₁ φ₂ : T.op k} {θ₁ θ₂ : Fin k → T.op n}
    (hφ : φ₁ = φ₂) (hθ : ∀ i, θ₁ i = θ₂ i) : T.comp φ₁ θ₁ = T.comp φ₂ θ₂ := by
  subst hφ; congr 1; exact funext hθ

/-- Reindexing (variable substitution / minor) of an abstract `k`-ary operation `θ` along
`σ : Fin k → Fin n`. -/
def reindex (T : AbstractClone.{u}) {k n : ℕ} (σ : Fin k → Fin n) (θ : T.op k) : T.op n :=
  T.comp θ (fun i ↦ T.proj (σ i))

/-- Definitional unfolding of `AbstractClone.reindex`. -/
lemma reindex_def (T : AbstractClone.{u}) {k n : ℕ} (σ : Fin k → Fin n) (θ : T.op k) :
    T.reindex σ θ = T.comp θ (fun i ↦ T.proj (σ i)) := by rfl

/-- Reindexing along the identity index map fixes every operation. -/
@[simp, grind =]
theorem reindex_id (T : AbstractClone.{u}) {n : ℕ} (θ : T.op n) :
    T.reindex id θ = θ :=
  T.comp_proj_right θ

/-- Reindexing along `τ` then `σ` equals reindexing along `σ ∘ τ`. -/
@[simp, grind =]
theorem reindex_comp (T : AbstractClone.{u}) {k l n : ℕ} (τ : Fin k → Fin l)
    (σ : Fin l → Fin n) (θ : T.op k) :
    T.reindex σ (T.reindex τ θ) = T.reindex (σ ∘ τ) θ := by
  rw [reindex_def, reindex_def, ← T.comp_assoc]
  simp [reindex_def, Function.comp_apply]

/-- Reindexing a projection `T.proj i` along `σ` yields `T.proj (σ i)`. -/
@[simp, grind =]
theorem reindex_proj (T : AbstractClone.{u}) {k n : ℕ} (σ : Fin k → Fin n) (i : Fin k) :
    T.reindex σ (T.proj i) = T.proj (σ i) :=
  T.comp_proj_left i (fun j ↦ T.proj (σ j))

/-- Reindexing distributes on the outside over superposition. -/
theorem reindex_comp_op (T : AbstractClone.{u}) {l k n : ℕ} (σ : Fin k → Fin n)
    (φ : T.op l) (θ : Fin l → T.op k) :
    T.reindex σ (T.comp φ θ) = T.comp φ (fun i ↦ T.reindex σ (θ i)) := by
  rw [reindex_def, ← T.comp_assoc]
  rfl

end Reindex

section GradedHomAndEndClone

/-- The graded set of `n`-ary maps `(Fin n → A) → B`. -/
@[expose] def homGraded (A : Type u) (B : Type v) (n : ℕ) : Type (max u v) :=
  (Fin n → A) → B

/-- Definitional unfolding of `AbstractClone.homGraded`. -/
lemma homGraded_def (A : Type u) (B : Type v) (n : ℕ) :
    homGraded A B n = ((Fin n → A) → B) := by rfl

/-- Contravariant precomposition on graded hom sets induced by `f : A' → A`. -/
def precomp {A : Type u} {A' : Type v} {B : Type w} (f : A' → A) (n : ℕ) :
    homGraded A B n → homGraded A' B n :=
  fun h a ↦ h (f ∘ a)

/-- Definitional unfolding of `AbstractClone.precomp`. -/
lemma precomp_def {A : Type u} {A' : Type v} {B : Type w} (f : A' → A) (n : ℕ) :
    precomp (B := B) f n = fun h a ↦ h (f ∘ a) := by rfl

/-- Evaluation rule for `AbstractClone.precomp`. -/
@[simp, grind =]
lemma precomp_apply {A : Type u} {A' : Type v} {B : Type w} (f : A' → A) (n : ℕ)
    (h : homGraded A B n) (a : Fin n → A') :
    precomp f n h a = h (f ∘ a) := by rfl

/-- Precomposition by the identity map is the identity. -/
@[simp]
theorem precomp_id (A : Type u) (B : Type v) (n : ℕ) :
    precomp (id : A → A) (B := B) n = id := by rfl

/-- Precomposition reverses composition of maps. -/
@[simp]
theorem precomp_comp {A : Type u} {A' : Type v} {A'' : Type w} {B : Type x}
    (f : A' → A) (g : A'' → A') (n : ℕ) (h : homGraded A B n) :
    precomp g n (precomp f n h) = precomp (f ∘ g) n h := by rfl

/-- Covariant postcomposition on graded hom sets induced by `g : B → B'`. -/
def postcomp {A : Type u} {B : Type v} {B' : Type w} (g : B → B') (n : ℕ) :
    homGraded A B n → homGraded A B' n :=
  fun h a ↦ g (h a)

/-- Definitional unfolding of `AbstractClone.postcomp`. -/
lemma postcomp_def {A : Type u} {B : Type v} {B' : Type w} (g : B → B') (n : ℕ) :
    postcomp (A := A) g n = fun h a ↦ g (h a) := by rfl

/-- Evaluation rule for `AbstractClone.postcomp`. -/
@[simp, grind =]
lemma postcomp_apply {A : Type u} {B : Type v} {B' : Type w} (g : B → B') (n : ℕ)
    (h : homGraded A B n) (a : Fin n → A) :
    postcomp g n h a = g (h a) := by rfl

/-- Postcomposition by the identity map is the identity. -/
@[simp]
theorem postcomp_id (A : Type u) (B : Type v) (n : ℕ) :
    postcomp (id : B → B) (A := A) n = id := by rfl

/-- Postcomposition respects composition of maps. -/
@[simp]
theorem postcomp_comp {A : Type u} {B : Type v} {B' : Type w} {B'' : Type x}
    (g₁ : B → B') (g₂ : B' → B'') (n : ℕ) (h : homGraded A B n) :
    postcomp g₂ n (postcomp g₁ n h) = postcomp (g₂ ∘ g₁) n h := by rfl

/-- Precomposition and postcomposition on graded hom sets commute. -/
theorem precomp_postcomp {A : Type u} {A' : Type v} {B : Type w} {B' : Type x}
    (f : A' → A) (g : B → B') (n : ℕ) (h : homGraded A B n) :
    precomp f n (postcomp g n h) = postcomp g n (precomp f n h) := by rfl

/-- The full endomorphism clone on a type `A`, with `n`-ary operations `homGraded A A n`,
coordinate projections, and function superposition. -/
@[expose] def endClone (A : Type u) : AbstractClone.{u} where
  op := homGraded A A
  proj i a := a i
  comp g fs a := g (fun i ↦ fs i a)
  comp_proj_left _ _ := rfl
  comp_proj_right _ := rfl
  comp_assoc _ _ _ := rfl

/-- Definitional unfolding of the operation family of `endClone A`. -/
lemma endClone_op_def (A : Type u) (n : ℕ) :
    (endClone A).op n = homGraded A A n := by rfl

/-- Definitional unfolding of a projection in `endClone A`. -/
lemma endClone_proj_def (A : Type u) {n : ℕ} (i : Fin n) :
    (endClone A).proj i = fun a ↦ a i := by rfl

/-- Evaluation of a projection in `endClone A`. -/
@[simp, grind =]
lemma endClone_proj (A : Type u) {n : ℕ} (i : Fin n) (a : Fin n → A) :
    (endClone A).proj i a = a i := by rfl

/-- Definitional unfolding of composition in `endClone A`. -/
lemma endClone_comp_def (A : Type u) {k n : ℕ} (g : (endClone A).op k)
    (fs : Fin k → (endClone A).op n) :
    (endClone A).comp g fs = fun a ↦ g (fun i ↦ fs i a) := by rfl

/-- Evaluation of composition in `endClone A`. -/
@[simp, grind =]
lemma endClone_comp (A : Type u) {k n : ℕ} (g : (endClone A).op k)
    (fs : Fin k → (endClone A).op n) (a : Fin n → A) :
    (endClone A).comp g fs a = g (fun i ↦ fs i a) := by rfl

/-- Reindexing in `endClone A` coincides with `minorOp` on finitary operations. -/
theorem endClone_reindex_eq_minorOp (A : Type u) {k n : ℕ} (σ : Fin k → Fin n)
    (g : (endClone A).op k) :
    (endClone A).reindex σ g = minorOp g σ := by rfl

/-- Evaluation of reindexing in `endClone A`. -/
@[simp, grind =]
lemma endClone_reindex_apply (A : Type u) {k n : ℕ} (σ : Fin k → Fin n)
    (g : (endClone A).op k) (a : Fin n → A) :
    (endClone A).reindex σ g a = g (a ∘ σ) := by rfl

end GradedHomAndEndClone

section HomAndEquiv

/-- A homomorphism of abstract clones `T → T'` is an arity-preserving family of maps preserving
projections and superposition. -/
@[ext]
structure Hom (T : AbstractClone.{u}) (T' : AbstractClone.{v}) : Type (max u v) where
  /-- Action of the homomorphism on `n`-ary operations. -/
  app : ∀ n : ℕ, T.op n → T'.op n
  /-- Preservation of coordinate projections. -/
  map_proj : ∀ {n : ℕ} (i : Fin n), app n (T.proj i) = T'.proj i
  /-- Preservation of superposition. -/
  map_comp : ∀ {k n : ℕ} (φ : T.op k) (θ : Fin k → T.op n),
    app n (T.comp φ θ) = T'.comp (app k φ) (fun i ↦ app n (θ i))

attribute [simp] Hom.map_proj Hom.map_comp

namespace Hom

/-- Extensionality for clone homomorphisms in terms of pointwise agreement on every arity. -/
theorem ext_app {T : AbstractClone.{u}} {T' : AbstractClone.{v}} {f g : Hom T T'}
    (h : ∀ n θ, f.app n θ = g.app n θ) : f = g := by
  ext n θ; exact h n θ

/-- The identity clone homomorphism on `T`. -/
def id (T : AbstractClone.{u}) : Hom T T where
  app _ θ := θ
  map_proj _ := rfl
  map_comp _ _ := rfl

/-- Definitional unfolding of `Hom.id`. -/
lemma id_def (T : AbstractClone.{u}) (n : ℕ) : (Hom.id T).app n = _root_.id := by rfl

/-- Evaluation of the identity clone homomorphism. -/
@[simp, grind =]
lemma id_app (T : AbstractClone.{u}) (n : ℕ) (θ : T.op n) : (Hom.id T).app n θ = θ := by rfl

/-- Composition of clone homomorphisms `g : Hom T₂ T₃` and `f : Hom T₁ T₂`. -/
def comp {T₁ : AbstractClone.{u}} {T₂ : AbstractClone.{v}} {T₃ : AbstractClone.{w}}
    (g : Hom T₂ T₃) (f : Hom T₁ T₂) : Hom T₁ T₃ where
  app n θ := g.app n (f.app n θ)
  map_proj i := by rw [f.map_proj, g.map_proj]
  map_comp φ θ := by rw [f.map_comp, g.map_comp]

/-- Definitional unfolding of `Hom.comp`. -/
lemma comp_def {T₁ : AbstractClone.{u}} {T₂ : AbstractClone.{v}} {T₃ : AbstractClone.{w}}
    (g : Hom T₂ T₃) (f : Hom T₁ T₂) (n : ℕ) :
    (g.comp f).app n = g.app n ∘ f.app n := by rfl

/-- Evaluation of a composite clone homomorphism. -/
@[simp, grind =]
lemma comp_app {T₁ : AbstractClone.{u}} {T₂ : AbstractClone.{v}} {T₃ : AbstractClone.{w}}
    (g : Hom T₂ T₃) (f : Hom T₁ T₂) (n : ℕ) (θ : T₁.op n) :
    (g.comp f).app n θ = g.app n (f.app n θ) := by rfl

/-- Right identity law for clone homomorphism composition. -/
@[simp]
theorem comp_id {T₁ : AbstractClone.{u}} {T₂ : AbstractClone.{v}} (f : Hom T₁ T₂) :
    f.comp (Hom.id T₁) = f := by
  ext n θ; rfl

/-- Left identity law for clone homomorphism composition. -/
@[simp]
theorem id_comp {T₁ : AbstractClone.{u}} {T₂ : AbstractClone.{v}} (f : Hom T₁ T₂) :
    (Hom.id T₂).comp f = f := by
  ext n θ; rfl

/-- Associativity of clone homomorphism composition. -/
theorem comp_assoc {T₁ : AbstractClone.{u}} {T₂ : AbstractClone.{v}} {T₃ : AbstractClone.{w}}
    {T₄ : AbstractClone.{x}} (h : Hom T₃ T₄) (g : Hom T₂ T₃) (f : Hom T₁ T₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext n θ; rfl

/-- Clone homomorphisms commute with variable reindexing. -/
@[simp]
theorem map_reindex {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (f : Hom T T')
    {k n : ℕ} (σ : Fin k → Fin n) (θ : T.op k) :
    f.app n (T.reindex σ θ) = T'.reindex σ (f.app k θ) := by
  rw [reindex_def, reindex_def, f.map_comp]
  simp only [f.map_proj]

end Hom

/-- An isomorphism (equivalence) of abstract clones `T` and `T'`. -/
@[ext]
structure Equiv (T : AbstractClone.{u}) (T' : AbstractClone.{v}) : Type (max u v) extends
    Hom T T' where
  /-- Inverse aritywise map from `T'.op n` to `T.op n`. -/
  invApp : ∀ n : ℕ, T'.op n → T.op n
  /-- Left inverse property at every arity. -/
  left_inv : ∀ {n : ℕ} (θ : T.op n), invApp n (app n θ) = θ
  /-- Right inverse property at every arity. -/
  right_inv : ∀ {n : ℕ} (θ : T'.op n), app n (invApp n θ) = θ

namespace Equiv

/-- The underlying forward homomorphism determines a clone equivalence uniquely. -/
theorem toHom_injective {T : AbstractClone.{u}} {T' : AbstractClone.{v}} :
    Function.Injective (Equiv.toHom : Equiv T T' → Hom T T') := by
  intro e₁ e₂ h
  ext n θ
  · exact congrArg (fun f ↦ f.app n θ) h
  · calc
      e₁.invApp n θ = e₁.invApp n (e₂.app n (e₂.invApp n θ)) := by rw [e₂.right_inv]
      _ = e₁.invApp n (e₁.app n (e₂.invApp n θ)) := by
        rw [congrArg (fun f ↦ f.app n (e₂.invApp n θ)) h.symm]
      _ = e₂.invApp n θ := e₁.left_inv _

/-- Extensionality for clone equivalences in terms of `app`. -/
theorem ext_app {T : AbstractClone.{u}} {T' : AbstractClone.{v}} {e₁ e₂ : Equiv T T'}
    (h : ∀ n θ, e₁.app n θ = e₂.app n θ) : e₁ = e₂ :=
  toHom_injective (Hom.ext_app h)

/-- Left cancellation `e.invApp n (e.app n θ) = θ`. -/
@[simp, grind =]
theorem invApp_app {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T')
    {n : ℕ} (θ : T.op n) :
    e.invApp n (e.app n θ) = θ :=
  e.left_inv θ

/-- Right cancellation `e.app n (e.invApp n θ) = θ`. -/
@[simp, grind =]
theorem app_invApp {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T')
    {n : ℕ} (θ : T'.op n) :
    e.app n (e.invApp n θ) = θ :=
  e.right_inv θ

/-- The identity equivalence on an abstract clone `T`. -/
def refl (T : AbstractClone.{u}) : Equiv T T where
  toHom := Hom.id T
  invApp _ θ := θ
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Equiv.refl`. -/
@[grind =]
lemma refl_app (T : AbstractClone.{u}) (n : ℕ) (θ : T.op n) :
    (Equiv.refl T).app n θ = θ := by rfl

/-- Evaluation of `(Equiv.refl T).invApp`. -/
@[simp, grind =]
lemma refl_invApp (T : AbstractClone.{u}) (n : ℕ) (θ : T.op n) :
    (Equiv.refl T).invApp n θ = θ := by rfl

/-- Underlying homomorphism of `Equiv.refl`. -/
@[simp]
lemma refl_toHom (T : AbstractClone.{u}) : (Equiv.refl T).toHom = Hom.id T := by rfl

/-- The inverse equivalence `Equiv T' T` of `e : Equiv T T'`. -/
def symm {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T') : Equiv T' T where
  app := e.invApp
  map_proj {n} i := by
    calc
      e.invApp n (T'.proj i) = e.invApp n (e.app n (T.proj i)) := by rw [e.map_proj]
      _ = T.proj i := e.left_inv _
  map_comp {k n} φ θ := by
    calc
      e.invApp n (T'.comp φ θ)
          = e.invApp n
              (T'.comp (e.app k (e.invApp k φ)) (fun i ↦ e.app n (e.invApp n (θ i)))) := by
        simp only [e.app_invApp]
      _ = e.invApp n (e.app n (T.comp (e.invApp k φ) (fun i ↦ e.invApp n (θ i)))) := by
        rw [← e.map_comp]
      _ = T.comp (e.invApp k φ) (fun i ↦ e.invApp n (θ i)) := e.left_inv _
  invApp := e.app
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Evaluation of `e.symm.app`. -/
@[simp, grind =]
lemma symm_app {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T')
    (n : ℕ) (θ : T'.op n) :
    e.symm.app n θ = e.invApp n θ := by rfl

/-- Evaluation of `e.symm.invApp`. -/
@[simp, grind =]
lemma symm_invApp {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T')
    (n : ℕ) (θ : T.op n) :
    e.symm.invApp n θ = e.app n θ := by rfl

/-- Symmetry of clone equivalences is involutive. -/
@[simp]
theorem symm_symm {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T') :
    e.symm.symm = e :=
  ext_app fun _ _ ↦ rfl

/-- Composing `e.symm.toHom` with `e.toHom` gives `Hom.id T`. -/
@[simp]
theorem symm_comp_toHom {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T') :
    e.symm.toHom.comp e.toHom = Hom.id T := by
  ext n θ; exact e.left_inv θ

/-- Composing `e.toHom` with `e.symm.toHom` gives `Hom.id T'`. -/
@[simp]
theorem toHom_comp_symm {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T') :
    e.toHom.comp e.symm.toHom = Hom.id T' := by
  ext n θ; exact e.right_inv θ

/-- Composition (transitivity) of clone equivalences. -/
def trans {T₁ : AbstractClone.{u}} {T₂ : AbstractClone.{v}} {T₃ : AbstractClone.{w}}
    (e₁ : Equiv T₁ T₂) (e₂ : Equiv T₂ T₃) : Equiv T₁ T₃ where
  toHom := e₂.toHom.comp e₁.toHom
  invApp n θ := e₁.invApp n (e₂.invApp n θ)
  left_inv θ := by simp
  right_inv θ := by simp

/-- Evaluation of `(e₁.trans e₂).app`. -/
@[grind =]
lemma trans_app {T₁ : AbstractClone.{u}} {T₂ : AbstractClone.{v}} {T₃ : AbstractClone.{w}}
    (e₁ : Equiv T₁ T₂) (e₂ : Equiv T₂ T₃) (n : ℕ) (θ : T₁.op n) :
    (e₁.trans e₂).app n θ = e₂.app n (e₁.app n θ) := by rfl

/-- Evaluation of `(e₁.trans e₂).invApp`. -/
@[simp, grind =]
lemma trans_invApp {T₁ : AbstractClone.{u}} {T₂ : AbstractClone.{v}} {T₃ : AbstractClone.{w}}
    (e₁ : Equiv T₁ T₂) (e₂ : Equiv T₂ T₃) (n : ℕ) (θ : T₃.op n) :
    (e₁.trans e₂).invApp n θ = e₁.invApp n (e₂.invApp n θ) := by rfl

/-- Underlying homomorphism of `e₁.trans e₂`. -/
@[simp]
lemma trans_toHom {T₁ : AbstractClone.{u}} {T₂ : AbstractClone.{v}} {T₃ : AbstractClone.{w}}
    (e₁ : Equiv T₁ T₂) (e₂ : Equiv T₂ T₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by rfl

/-- The bijection `T.op n ≃ T'.op n` at arity `n` induced by `e : Equiv T T'`. -/
def toEquivAt {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T') (n : ℕ) :
    T.op n ≃ T'.op n where
  toFun := e.app n
  invFun := e.invApp n
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Evaluation of `e.toEquivAt n`. -/
@[simp, grind =]
lemma toEquivAt_apply {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T')
    (n : ℕ) (θ : T.op n) :
    e.toEquivAt n θ = e.app n θ := by rfl

/-- Evaluation of `(e.toEquivAt n).symm`. -/
@[simp, grind =]
lemma toEquivAt_symm_apply {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T')
    (n : ℕ) (θ : T'.op n) :
    (e.toEquivAt n).symm θ = e.invApp n θ := by rfl

/-- Every clone equivalence is bijective at every arity `n : ℕ`. -/
theorem app_bijective {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T') (n : ℕ) :
    Function.Bijective (e.app n) :=
  (e.toEquivAt n).bijective

/-- An abstract clone homomorphism `h : Hom T T'` that is bijective at every arity `n : ℕ`
promotes to a `PaperLib.Algebra.AbstractClone.Equiv T T'`.

This constructor is specific to arity-graded abstract clones (Lawvere theories), assembling an
arity-indexed family of bijections `∀ n, Function.Bijective (h.app n)` via
`_root_.Equiv.ofBijective` at each arity `n` (see `ofBijective_toEquivAt`); it is mathematically
distinct from single-sorted equivalence constructors such as `KrasnerEquiv.ofBijective` for
Krasner hyperstructures. -/
noncomputable def ofBijective {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (h : Hom T T')
    (hb : ∀ n, Function.Bijective (h.app n)) : Equiv T T' where
  toHom := h
  invApp n := (_root_.Equiv.ofBijective (h.app n) (hb n)).symm
  left_inv θ := (_root_.Equiv.ofBijective (h.app _) (hb _)).left_inv θ
  right_inv θ := (_root_.Equiv.ofBijective (h.app _) (hb _)).right_inv θ

/-- Evaluation of `(Equiv.ofBijective h hb).app`. -/
@[simp, grind =]
lemma ofBijective_app {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (h : Hom T T')
    (hb : ∀ n, Function.Bijective (h.app n)) (n : ℕ) (θ : T.op n) :
    (ofBijective h hb).app n θ = h.app n θ := by rfl

/-- Evaluation of `(Equiv.ofBijective h hb).invApp`. -/
@[simp, grind =]
lemma ofBijective_invApp {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (h : Hom T T')
    (hb : ∀ n, Function.Bijective (h.app n)) (n : ℕ) (θ : T'.op n) :
    (ofBijective h hb).invApp n θ = (_root_.Equiv.ofBijective (h.app n) (hb n)).symm θ := by rfl

/-- Underlying homomorphism of `Equiv.ofBijective h hb`. -/
lemma ofBijective_toHom {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (h : Hom T T')
    (hb : ∀ n, Function.Bijective (h.app n)) :
    (ofBijective h hb).toHom = h := by rfl

/-- At each arity `n : ℕ`, `Equiv.ofBijective h hb` induces `_root_.Equiv.ofBijective` on
`h.app n`. -/
theorem ofBijective_toEquivAt {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (h : Hom T T')
    (hb : ∀ n, Function.Bijective (h.app n)) (n : ℕ) :
    (ofBijective h hb).toEquivAt n = _root_.Equiv.ofBijective (h.app n) (hb n) := by
  ext θ
  rfl

/-- Rebuilding a clone equivalence from its underlying homomorphism via `ofBijective` recovers
the original equivalence. -/
@[simp]
theorem ofBijective_toHom_self {T : AbstractClone.{u}} {T' : AbstractClone.{v}} (e : Equiv T T') :
    ofBijective e.toHom e.app_bijective = e :=
  ext_app fun _ _ ↦ rfl

/-- A clone homomorphism underlies a clone equivalence if and only if it is bijective at every
arity `n : ℕ`. -/
theorem exists_toHom_eq_iff_bijective {T : AbstractClone.{u}} {T' : AbstractClone.{v}}
    (h : Hom T T') :
    (∃ e : Equiv T T', e.toHom = h) ↔ ∀ n, Function.Bijective (h.app n) := by
  constructor
  · rintro ⟨e, rfl⟩ n
    exact e.app_bijective n
  · intro hb
    exact ⟨ofBijective h hb, ofBijective_toHom h hb⟩

end Equiv

end HomAndEquiv

section Models

/-- A model (or `T`-algebra) of an abstract clone `T` consists of a carrier type `carrier`
together with a clone homomorphism `act : T.Hom (endClone carrier)`. -/
structure ModelType (T : AbstractClone.{u}) : Type (max u (v + 1)) where
  /-- The underlying carrier set of the model. -/
  carrier : Type v
  /-- Interpretation of abstract `T`-operations as finitary operations on `carrier`. -/
  act : T.Hom (endClone carrier)

/-- Action of a coordinate projection in a model `A`. -/
theorem ModelType.act_proj {T : AbstractClone.{u}} (A : ModelType.{u, v} T) {n : ℕ} (i : Fin n)
    (a : Fin n → A.carrier) :
    A.act.app n (T.proj i) a = a i := by
  rw [A.act.map_proj i, endClone_proj]

/-- Action of a superposition in a model `A`. -/
theorem ModelType.act_comp {T : AbstractClone.{u}} (A : ModelType.{u, v} T) {k n : ℕ}
    (φ : T.op k) (θ : Fin k → T.op n) (a : Fin n → A.carrier) :
    A.act.app n (T.comp φ θ) a = A.act.app k φ (fun i ↦ A.act.app n (θ i) a) := by
  rw [A.act.map_comp φ θ, endClone_comp]

/-- Action of a reindexed operation in a model `A`. -/
theorem ModelType.act_reindex {T : AbstractClone.{u}} (A : ModelType.{u, v} T) {k n : ℕ}
    (σ : Fin k → Fin n) (θ : T.op k) (a : Fin n → A.carrier) :
    A.act.app n (T.reindex σ θ) a = A.act.app k θ (a ∘ σ) := by
  rw [A.act.map_reindex σ θ, endClone_reindex_apply]

namespace ModelType

/-- A homomorphism of `T`-models `A → B` is a carrier map `toFun` making the graded-hom square
`postcomp toFun n (A.act.app n θ) = precomp toFun n (B.act.app n θ)` commute for every `n` and
`θ : T.op n`. -/
@[ext]
structure Hom {T : AbstractClone.{u}} (A : ModelType.{u, v} T) (B : ModelType.{u, w} T) :
    Type (max v w) where
  /-- Underlying map between model carriers. -/
  toFun : A.carrier → B.carrier
  /-- Naturality square in graded hom sets for every `n`-ary operation `θ`. -/
  comm_diag : ∀ (n : ℕ) (θ : T.op n),
    postcomp toFun n (A.act.app n θ) = precomp toFun n (B.act.app n θ)

namespace Hom

/-- Pointwise operation-preservation law extracted from `comm_diag`. -/
@[simp, grind =]
theorem map_act {T : AbstractClone.{u}} {A : ModelType.{u, v} T} {B : ModelType.{u, w} T}
    (f : ModelType.Hom A B) {n : ℕ} (θ : T.op n) (a : Fin n → A.carrier) :
    f.toFun (A.act.app n θ a) = B.act.app n θ (f.toFun ∘ a) :=
  congrFun (f.comm_diag n θ) a

/-- Equivalence between the graded-hom commutative square and pointwise preservation of `act`. -/
theorem comm_diag_iff_forall {T : AbstractClone.{u}} {A : ModelType.{u, v} T}
    {B : ModelType.{u, w} T} (f : A.carrier → B.carrier) :
    (∀ (n : ℕ) (θ : T.op n),
      postcomp f n (A.act.app n θ) = precomp f n (B.act.app n θ)) ↔
      ∀ (n : ℕ) (θ : T.op n) (a : Fin n → A.carrier),
        f (A.act.app n θ a) = B.act.app n θ (f ∘ a) :=
  ⟨fun h n θ a ↦ congrFun (h n θ) a, fun h n θ ↦ funext fun a ↦ h n θ a⟩

/-- Construct a `T`-model homomorphism from a carrier map satisfying pointwise preservation. -/
def ofMapAct {T : AbstractClone.{u}} {A : ModelType.{u, v} T} {B : ModelType.{u, w} T}
    (f : A.carrier → B.carrier)
    (hf : ∀ (n : ℕ) (θ : T.op n) (a : Fin n → A.carrier),
      f (A.act.app n θ a) = B.act.app n θ (f ∘ a)) : ModelType.Hom A B where
  toFun := f
  comm_diag := (comm_diag_iff_forall f).mpr hf

/-- Underlying map of `ModelType.Hom.ofMapAct`. -/
@[simp, grind =]
lemma ofMapAct_toFun {T : AbstractClone.{u}} {A : ModelType.{u, v} T} {B : ModelType.{u, w} T}
    (f : A.carrier → B.carrier)
    (hf : ∀ (n : ℕ) (θ : T.op n) (a : Fin n → A.carrier),
      f (A.act.app n θ a) = B.act.app n θ (f ∘ a)) :
    (ofMapAct f hf).toFun = f := by rfl

/-- The identity homomorphism on a `T`-model `A`. -/
def id {T : AbstractClone.{u}} (A : ModelType.{u, v} T) : ModelType.Hom A A where
  toFun := _root_.id
  comm_diag _ _ := rfl

/-- Definitional unfolding of `ModelType.Hom.id`. -/
lemma id_def {T : AbstractClone.{u}} (A : ModelType.{u, v} T) :
    (ModelType.Hom.id A).toFun = _root_.id := by rfl

/-- Underlying map of `ModelType.Hom.id`. -/
@[simp, grind =]
lemma id_toFun {T : AbstractClone.{u}} (A : ModelType.{u, v} T) :
    (ModelType.Hom.id A).toFun = _root_.id := by rfl

/-- Composition of `T`-model homomorphisms `g : ModelType.Hom B C` and `f : ModelType.Hom A B`. -/
def comp {T : AbstractClone.{u}} {A : ModelType.{u, v} T} {B : ModelType.{u, w} T}
    {C : ModelType.{u, x} T} (g : ModelType.Hom B C) (f : ModelType.Hom A B) :
    ModelType.Hom A C where
  toFun := g.toFun ∘ f.toFun
  comm_diag n θ := by
    calc
      postcomp (g.toFun ∘ f.toFun) n (A.act.app n θ)
          = postcomp g.toFun n (postcomp f.toFun n (A.act.app n θ)) := by rfl
      _ = postcomp g.toFun n (precomp f.toFun n (B.act.app n θ)) := by rw [f.comm_diag]
      _ = precomp f.toFun n (postcomp g.toFun n (B.act.app n θ)) := by rfl
      _ = precomp f.toFun n (precomp g.toFun n (C.act.app n θ)) := by rw [g.comm_diag]
      _ = precomp (g.toFun ∘ f.toFun) n (C.act.app n θ) := by rfl

/-- Definitional unfolding of `ModelType.Hom.comp`. -/
lemma comp_def {T : AbstractClone.{u}} {A : ModelType.{u, v} T} {B : ModelType.{u, w} T}
    {C : ModelType.{u, x} T} (g : ModelType.Hom B C) (f : ModelType.Hom A B) :
    (g.comp f).toFun = g.toFun ∘ f.toFun := by rfl

/-- Underlying map of a composite `T`-model homomorphism. -/
@[simp, grind =]
lemma comp_toFun {T : AbstractClone.{u}} {A : ModelType.{u, v} T} {B : ModelType.{u, w} T}
    {C : ModelType.{u, x} T} (g : ModelType.Hom B C) (f : ModelType.Hom A B) :
    (g.comp f).toFun = g.toFun ∘ f.toFun := by rfl

/-- Right identity law for `T`-model homomorphism composition. -/
@[simp]
theorem comp_id {T : AbstractClone.{u}} {A : ModelType.{u, v} T} {B : ModelType.{u, w} T}
    (f : ModelType.Hom A B) : f.comp (ModelType.Hom.id A) = f := by
  ext a; rfl

/-- Left identity law for `T`-model homomorphism composition. -/
@[simp]
theorem id_comp {T : AbstractClone.{u}} {A : ModelType.{u, v} T} {B : ModelType.{u, w} T}
    (f : ModelType.Hom A B) : (ModelType.Hom.id B).comp f = f := by
  ext a; rfl

/-- Associativity of `T`-model homomorphism composition. -/
theorem comp_assoc {T : AbstractClone.{u}} {A : ModelType.{u, v} T} {B : ModelType.{u, w} T}
    {C : ModelType.{u, x} T} {D : ModelType.{u, y} T} (h : ModelType.Hom C D)
    (g : ModelType.Hom B C) (f : ModelType.Hom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext a; rfl

end Hom

end ModelType

end Models

section UniversalConstructions

/-- Indexed product of a family of abstract clones `T : ι → AbstractClone.{u}`. -/
@[expose] def prod {ι : Type w} (T : ι → AbstractClone.{u}) : AbstractClone.{max u w} where
  op n := ∀ i : ι, (T i).op n
  proj i j := (T j).proj i
  comp φ θ j := (T j).comp (φ j) (fun i ↦ θ i j)
  comp_proj_left _ _ := funext fun j ↦ (T j).comp_proj_left _ _
  comp_proj_right _ := funext fun j ↦ (T j).comp_proj_right _
  comp_assoc _ _ _ := funext fun j ↦ (T j).comp_assoc _ _ _

/-- Definitional unfolding of the operation family of `AbstractClone.prod`. -/
lemma prod_op_def {ι : Type w} (T : ι → AbstractClone.{u}) (n : ℕ) :
    (prod T).op n = ∀ i : ι, (T i).op n := by rfl

/-- Projections in `AbstractClone.prod`. -/
@[simp, grind =]
lemma prod_proj {ι : Type w} (T : ι → AbstractClone.{u}) {n : ℕ} (i : Fin n) (j : ι) :
    (prod T).proj i j = (T j).proj i := by rfl

/-- Superposition in `AbstractClone.prod`. -/
@[simp, grind =]
lemma prod_comp {ι : Type w} (T : ι → AbstractClone.{u}) {k n : ℕ}
    (φ : (prod T).op k) (θ : Fin k → (prod T).op n) (j : ι) :
    (prod T).comp φ θ j = (T j).comp (φ j) (fun i ↦ θ i j) := by rfl

/-- Canonical `i`-th projection homomorphism `(prod T).Hom (T i)`. -/
def prodProj {ι : Type w} (T : ι → AbstractClone.{u}) (i : ι) : (prod T).Hom (T i) where
  app _ θ := θ i
  map_proj _ := rfl
  map_comp _ _ := rfl

/-- Definitional unfolding of `AbstractClone.prodProj`. -/
lemma prodProj_def {ι : Type w} (T : ι → AbstractClone.{u}) (i : ι) (n : ℕ)
    (θ : (prod T).op n) :
    (prodProj T i).app n θ = θ i := by rfl

/-- Evaluation of `AbstractClone.prodProj`. -/
@[simp, grind =]
lemma prodProj_app {ι : Type w} (T : ι → AbstractClone.{u}) (i : ι) (n : ℕ)
    (θ : (prod T).op n) :
    (prodProj T i).app n θ = θ i := by rfl

/-- Pairing (universal lift) of a family of clone homomorphisms `f i : S.Hom (T i)`. -/
def prodLift {ι : Type w} {S : AbstractClone.{v}} {T : ι → AbstractClone.{u}}
    (f : ∀ i, S.Hom (T i)) : S.Hom (prod T) where
  app n θ i := (f i).app n θ
  map_proj j := funext fun i ↦ (f i).map_proj j
  map_comp φ θ := funext fun i ↦ (f i).map_comp φ θ

/-- Definitional unfolding of `AbstractClone.prodLift`. -/
lemma prodLift_def {ι : Type w} {S : AbstractClone.{v}} {T : ι → AbstractClone.{u}}
    (f : ∀ i, S.Hom (T i)) (n : ℕ) (θ : S.op n) (i : ι) :
    (prodLift f).app n θ i = (f i).app n θ := by rfl

/-- Evaluation of `AbstractClone.prodLift`. -/
@[simp, grind =]
lemma prodLift_app {ι : Type w} {S : AbstractClone.{v}} {T : ι → AbstractClone.{u}}
    (f : ∀ i, S.Hom (T i)) (n : ℕ) (θ : S.op n) (i : ι) :
    (prodLift f).app n θ i = (f i).app n θ := by rfl

/-- Projections recover the components of `prodLift`. -/
@[simp]
theorem prodProj_comp_prodLift {ι : Type w} {S : AbstractClone.{v}} {T : ι → AbstractClone.{u}}
    (f : ∀ i, S.Hom (T i)) (i : ι) :
    (prodProj T i).comp (prodLift f) = f i := by
  ext n θ; rfl

/-- Joint monicity of product projections `prodProj T i`. -/
theorem prod_hom_ext {ι : Type w} {S : AbstractClone.{v}} {T : ι → AbstractClone.{u}}
    {g₁ g₂ : S.Hom (prod T)} (h : ∀ i, (prodProj T i).comp g₁ = (prodProj T i).comp g₂) :
    g₁ = g₂ := by
  ext n θ
  funext i
  exact congrArg (fun f ↦ f.app n θ) (h i)

/-- Universal property of the indexed product `prod T`: existence and uniqueness of the pairing
homomorphism. -/
theorem prod_universal {ι : Type w} {S : AbstractClone.{v}} {T : ι → AbstractClone.{u}}
    (f : ∀ i, S.Hom (T i)) :
    ∃! g : S.Hom (prod T), ∀ i, (prodProj T i).comp g = f i := by
  refine ⟨prodLift f, fun i ↦ prodProj_comp_prodLift f i, fun g hg ↦ ?_⟩
  exact prod_hom_ext fun i ↦ by rw [hg i, prodProj_comp_prodLift]

/-- Universe lift of an abstract clone `T : AbstractClone.{u}` to `AbstractClone.{max u v}`. -/
@[expose] def ulift (T : AbstractClone.{u}) : AbstractClone.{max u v} where
  op n := ULift.{v, u} (T.op n)
  proj i := ULift.up (T.proj i)
  comp φ θ := ULift.up (T.comp φ.down (fun i ↦ (θ i).down))
  comp_proj_left j θ := by simp [T.comp_proj_left]
  comp_proj_right θ := by simp [T.comp_proj_right]
  comp_assoc ψ φ θ := by simp [T.comp_assoc]

/-- Definitional unfolding of `(ulift T).op`. -/
lemma ulift_op_def (T : AbstractClone.{u}) (n : ℕ) :
    (ulift.{u, v} T).op n = ULift.{v, u} (T.op n) := by rfl

/-- Projections in `ulift T`. -/
@[simp, grind =]
lemma ulift_proj (T : AbstractClone.{u}) {n : ℕ} (i : Fin n) :
    (ulift.{u, v} T).proj i = ULift.up (T.proj i) := by rfl

/-- Superposition in `ulift T`. -/
@[simp, grind =]
lemma ulift_comp (T : AbstractClone.{u}) {k n : ℕ}
    (φ : (ulift.{u, v} T).op k) (θ : Fin k → (ulift.{u, v} T).op n) :
    (ulift.{u, v} T).comp φ θ = ULift.up (T.comp φ.down (fun i ↦ (θ i).down)) := by rfl

/-- Canonical clone isomorphism between `T` and its universe lift `ulift.{u, v} T`. -/
def uliftEquiv (T : AbstractClone.{u}) : Equiv T (ulift.{u, v} T) where
  app _ θ := ULift.up θ
  map_proj _ := rfl
  map_comp _ _ := rfl
  invApp _ θ := θ.down
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `(uliftEquiv T).app`. -/
@[simp, grind =]
lemma uliftEquiv_app (T : AbstractClone.{u}) (n : ℕ) (θ : T.op n) :
    (uliftEquiv.{u, v} T).app n θ = ULift.up θ := by rfl

/-- Evaluation of `(uliftEquiv T).invApp`. -/
@[simp, grind =]
lemma uliftEquiv_invApp (T : AbstractClone.{u}) (n : ℕ) (θ : (ulift.{u, v} T).op n) :
    (uliftEquiv.{u, v} T).invApp n θ = θ.down := by rfl

/-- The initial abstract clone of pure projections, with `op n := Fin n`. -/
@[expose] def projClone : AbstractClone.{0} where
  op n := Fin n
  proj i := i
  comp i θ := θ i
  comp_proj_left _ _ := rfl
  comp_proj_right _ := rfl
  comp_assoc _ _ _ := rfl

/-- Definitional unfolding of `projClone.op`. -/
lemma projClone_op_def (n : ℕ) : projClone.op n = Fin n := by rfl

/-- Projections in `projClone`. -/
@[simp, grind =]
lemma projClone_proj {n : ℕ} (i : Fin n) : projClone.proj i = i := by rfl

/-- Superposition in `projClone`. -/
@[simp, grind =]
lemma projClone_comp {k n : ℕ} (i : Fin k) (θ : Fin k → Fin n) :
    projClone.comp i θ = θ i := by rfl

/-- Reindexing in `projClone` acts by evaluation. -/
@[simp, grind =]
lemma projClone_reindex {k n : ℕ} (σ : Fin k → Fin n) (i : Fin k) :
    projClone.reindex σ i = σ i := by rfl

/-- The unique clone homomorphism from `projClone` to any abstract clone `T`. -/
def projCloneTo (T : AbstractClone.{u}) : projClone.Hom T where
  app _ i := T.proj i
  map_proj _ := rfl
  map_comp φ θ := (T.comp_proj_left φ (fun i ↦ T.proj (θ i))).symm

/-- Definitional unfolding of `projCloneTo`. -/
lemma projCloneTo_def (T : AbstractClone.{u}) (n : ℕ) (i : Fin n) :
    (projCloneTo T).app n i = T.proj i := by rfl

/-- Evaluation of `projCloneTo`. -/
@[simp, grind =]
lemma projCloneTo_app (T : AbstractClone.{u}) (n : ℕ) (i : Fin n) :
    (projCloneTo T).app n i = T.proj i := by rfl

/-- `projClone` is initial in the category of abstract clones: every homomorphism
`projClone.Hom T` equals `projCloneTo T`. -/
theorem projClone_initial (T : AbstractClone.{u}) (f : projClone.Hom T) :
    f = projCloneTo T := by
  ext n i; exact f.map_proj i

/-- Any two clone homomorphisms out of `projClone` into `T` are equal. -/
theorem projClone_hom_unique (T : AbstractClone.{u}) (f g : projClone.Hom T) : f = g := by
  rw [projClone_initial T f, projClone_initial T g]

/-- The terminal abstract clone with a single operation at every arity (`op _ := PUnit`). -/
@[expose] def terminalClone : AbstractClone.{u} where
  op _ := PUnit.{u + 1}
  proj _ := PUnit.unit
  comp _ _ := PUnit.unit
  comp_proj_left _ _ := rfl
  comp_proj_right _ := rfl
  comp_assoc _ _ _ := rfl

/-- Definitional unfolding of `terminalClone.op`. -/
lemma terminalClone_op_def (n : ℕ) : terminalClone.{u}.op n = PUnit.{u + 1} := by rfl

/-- Projections in `terminalClone`. -/
@[simp, grind =]
lemma terminalClone_proj {n : ℕ} (i : Fin n) :
    terminalClone.{u}.proj i = PUnit.unit := by rfl

/-- Superposition in `terminalClone`. -/
@[simp, grind =]
lemma terminalClone_comp {k n : ℕ} (φ : terminalClone.{u}.op k)
    (θ : Fin k → terminalClone.{u}.op n) :
    terminalClone.{u}.comp φ θ = PUnit.unit := by rfl

/-- The unique clone homomorphism from any abstract clone `T` to `terminalClone`. -/
def toTerminalClone (T : AbstractClone.{u}) : T.Hom terminalClone.{v} where
  app _ _ := PUnit.unit
  map_proj _ := rfl
  map_comp _ _ := rfl

/-- Definitional unfolding of `toTerminalClone`. -/
lemma toTerminalClone_def (T : AbstractClone.{u}) (n : ℕ) (θ : T.op n) :
    (toTerminalClone.{u, v} T).app n θ = PUnit.unit := by rfl

/-- Evaluation of `toTerminalClone`. -/
@[simp, grind =]
lemma toTerminalClone_app (T : AbstractClone.{u}) (n : ℕ) (θ : T.op n) :
    (toTerminalClone.{u, v} T).app n θ = PUnit.unit := by rfl

/-- `terminalClone` is terminal in the category of abstract clones: every homomorphism
`T.Hom terminalClone` equals `toTerminalClone T`. -/
theorem terminalClone_terminal (T : AbstractClone.{u}) (f : T.Hom terminalClone.{v}) :
    f = toTerminalClone T := by
  ext n θ
  exact Subsingleton.elim (α := PUnit.{v + 1}) (f.app n θ) PUnit.unit

/-- Any two clone homomorphisms into `terminalClone` are equal. -/
theorem terminalClone_hom_unique (T : AbstractClone.{u}) (f g : T.Hom terminalClone.{v}) :
    f = g := by
  rw [terminalClone_terminal T f, terminalClone_terminal T g]

end UniversalConstructions

section BridgeToFunctionClone

/-- The concrete positive-arity function clone on `A.carrier` generated by the image of a
`T`-model `A`. -/
def ModelType.toFunctionClone {T : AbstractClone.{u}} (A : ModelType.{u, v} T) :
    Clone A.carrier where
  ops n := if n = 0 then ∅ else Set.range (A.act.app n)
  ops_zero := by simp
  proj_mem {n} i := by
    simp only [(Fin.pos i).ne', ↓reduceIte]
    exact ⟨T.proj i, A.act.map_proj i⟩
  comp_mem {n k f g} hf hg := by
    have hn : n ≠ 0 := fun h0 ↦ by subst h0; simp at hf
    simp only [hn, ↓reduceIte] at hf
    rcases hf with ⟨φ, rfl⟩
    have hk : k ≠ 0 := by
      have hg0 := hg ⟨0, Nat.pos_of_ne_zero hn⟩
      intro h0; subst h0; simp at hg0
    have hθ : ∀ i : Fin n, ∃ θᵢ : T.op k, A.act.app k θᵢ = g i := fun i ↦ by
      have hgi := hg i
      simp only [hk, ↓reduceIte] at hgi
      exact hgi
    choose θ hθ using hθ
    simp only [hk, ↓reduceIte]
    refine ⟨T.comp φ θ, funext fun x ↦ ?_⟩
    rw [A.act_comp]
    exact congrArg (A.act.app n φ) (funext fun i ↦ congrFun (hθ i) x)

/-- Definitional unfolding of `(ModelType.toFunctionClone A).ops`. -/
lemma ModelType.toFunctionClone_ops_def {T : AbstractClone.{u}} (A : ModelType.{u, v} T) (n : ℕ) :
    A.toFunctionClone.ops n = if n = 0 then ∅ else Set.range (A.act.app n) := by rfl

/-- Membership characterization for `ModelType.toFunctionClone`. -/
@[grind =]
theorem ModelType.mem_toFunctionClone_ops_iff {T : AbstractClone.{u}} {A : ModelType.{u, v} T}
    {n : ℕ} {f : (Fin n → A.carrier) → A.carrier} :
    f ∈ A.toFunctionClone.ops n ↔ 0 < n ∧ ∃ θ : T.op n, A.act.app n θ = f := by
  cases n with
  | zero =>
    rw [ModelType.toFunctionClone_ops_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    exact ⟨fun h ↦ False.elim h, fun ⟨h, _⟩ ↦ False.elim (Nat.not_lt_zero 0 h)⟩
  | succ m =>
    rw [ModelType.toFunctionClone_ops_def,
      ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.succ_ne_zero m h)]
    exact ⟨fun ⟨θ, hθ⟩ ↦ ⟨Nat.succ_pos m, θ, hθ⟩, fun ⟨_, θ, hθ⟩ ↦ ⟨θ, hθ⟩⟩

/-- Pulling a model back along a clone homomorphism shrinks its induced function clone. -/
theorem ModelType.comp_toFunctionClone_le {T : AbstractClone.{u}} {S : AbstractClone.{w}}
    (f : T.Hom S) (A : ModelType.{w, v} S) :
    (ModelType.mk A.carrier (A.act.comp f)).toFunctionClone ≤ A.toFunctionClone := by
  intro n g hg
  rw [ModelType.mem_toFunctionClone_ops_iff] at hg ⊢
  rcases hg with ⟨hn, θ, rfl⟩
  exact ⟨hn, f.app n θ, rfl⟩

/-- Pulling a model back along a clone isomorphism preserves its induced function clone. -/
theorem ModelType.comp_equiv_toFunctionClone_eq {T : AbstractClone.{u}} {S : AbstractClone.{w}}
    (e : Equiv T S) (A : ModelType.{w, v} S) :
    (ModelType.mk A.carrier (A.act.comp e.toHom)).toFunctionClone = A.toFunctionClone := by
  apply le_antisymm (ModelType.comp_toFunctionClone_le e.toHom A)
  intro n g hg
  rw [ModelType.mem_toFunctionClone_ops_iff] at hg ⊢
  rcases hg with ⟨hn, θ, rfl⟩
  exact ⟨hn, e.invApp n θ, by simp⟩

/-- The tautological model of `endClone A` recovers the full clone `⊤ : Clone A`. -/
theorem endClone_toFunctionClone_eq_top (A : Type u) :
    (ModelType.mk A (Hom.id (endClone A))).toFunctionClone = (⊤ : Clone A) := by
  ext n f
  rw [ModelType.mem_toFunctionClone_ops_iff, Clone.mem_top_ops_iff]
  exact ⟨fun ⟨hn, _⟩ ↦ hn, fun hn ↦ ⟨hn, f, rfl⟩⟩

/-- The canonical model of `projClone` on `A` recovers the projection clone `⊥ : Clone A`. -/
theorem projClone_toFunctionClone_eq_bot (A : Type v) :
    (ModelType.mk A (projCloneTo (endClone A))).toFunctionClone = (⊥ : Clone A) := by
  ext n f
  rw [ModelType.mem_toFunctionClone_ops_iff, Clone.mem_bot_ops_iff]
  exact ⟨fun ⟨_, i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨Fin.pos i, i, hi.symm⟩⟩

end BridgeToFunctionClone

section Benchmarks

/-- On `Bool`, the concrete clone of the projection model is strictly smaller than that of the
tautological endomorphism model. -/
theorem projClone_toFunctionClone_lt_endClone_bool :
    (ModelType.mk Bool (projCloneTo (endClone Bool))).toFunctionClone <
      (ModelType.mk Bool (Hom.id (endClone Bool))).toFunctionClone := by
  rw [projClone_toFunctionClone_eq_bot, endClone_toFunctionClone_eq_top]
  exact Clone.bot_lt_top_bool

/-- Boolean negation is a unary operation in `endClone Bool` outside the image of
`projCloneTo`. -/
theorem bool_not_notMem_range_projCloneTo :
    (fun x : Fin 1 → Bool ↦ !(x 0)) ∉ Set.range ((projCloneTo (endClone Bool)).app 1) := by
  rintro ⟨i, hi⟩
  change Fin 1 at i
  fin_cases i
  have h := congrFun hi (fun _ ↦ false)
  simp at h

/-- Boolean conjunction is a binary operation in `endClone Bool` outside the image of
`projCloneTo`. -/
theorem bool_and_notMem_range_projCloneTo :
    (fun x : Fin 2 → Bool ↦ x 0 && x 1) ∉ Set.range ((projCloneTo (endClone Bool)).app 2) := by
  rintro ⟨i, hi⟩
  change Fin 2 at i
  fin_cases i
  · have h := congrFun hi ![true, false]
    simp at h
  · have h := congrFun hi ![false, true]
    simp at h

/-- `projClone` and `endClone Bool` are not isomorphic as abstract clones. -/
theorem not_nonempty_equiv_projClone_endClone_bool :
    ¬ Nonempty (Equiv projClone (endClone Bool)) := by
  rintro ⟨e⟩
  have hhom : e.toHom = projCloneTo (endClone Bool) :=
    projClone_initial (endClone Bool) e.toHom
  apply bool_not_notMem_range_projCloneTo
  refine ⟨e.invApp 1 (fun x : Fin 1 → Bool ↦ !(x 0)), ?_⟩
  have happ := congrArg (fun f : projClone.Hom (endClone Bool) ↦
    f.app 1 (e.invApp 1 (fun x : Fin 1 → Bool ↦ !(x 0)))) hhom
  rw [← happ]
  exact e.right_inv _

/-- Double Boolean negation equals the unary projection in `endClone Bool`. -/
theorem endClone_bool_not_comp_not :
    (endClone Bool).comp (fun x : Fin 1 → Bool ↦ !(x 0))
        (fun _ ↦ fun x : Fin 1 → Bool ↦ !(x 0)) =
      (endClone Bool).proj (0 : Fin 1) := by
  funext x
  dsimp only [endClone]
  simp [Bool.not_not]

/-- Boolean conjunction is idempotent under diagonal superposition in `endClone Bool`. -/
theorem endClone_bool_and_diag :
    (endClone Bool).comp (fun x : Fin 2 → Bool ↦ x 0 && x 1)
        (fun _ ↦ (endClone Bool).proj (0 : Fin 1)) =
      (endClone Bool).proj (0 : Fin 1) := by
  funext x
  dsimp only [endClone]
  simp

/-- On `ℤ`, the concrete clone of the projection model is strictly smaller than that of the
tautological endomorphism model. -/
theorem projClone_toFunctionClone_lt_endClone_int :
    (ModelType.mk ℤ (projCloneTo (endClone ℤ))).toFunctionClone <
      (ModelType.mk ℤ (Hom.id (endClone ℤ))).toFunctionClone := by
  rw [projClone_toFunctionClone_eq_bot, endClone_toFunctionClone_eq_top]
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : (fun _ : Fin 1 → ℤ ↦ (0 : ℤ)) ∈ (⊥ : Clone ℤ).ops 1 := by
    rw [h]; exact Clone.mem_top_ops_iff.mpr Nat.one_pos
  rcases Clone.mem_bot_ops_iff.mp hmem with ⟨i, hi⟩
  simpa using congrFun hi (fun _ ↦ (1 : ℤ))

/-- Integer negation is a unary operation in `endClone ℤ` outside the image of `projCloneTo`. -/
theorem int_neg_notMem_range_projCloneTo :
    (fun x : Fin 1 → ℤ ↦ -x 0) ∉ Set.range ((projCloneTo (endClone ℤ)).app 1) := by
  rintro ⟨i, hi⟩
  change Fin 1 at i
  fin_cases i
  have h := congrFun hi (fun _ ↦ (1 : ℤ))
  simp at h

/-- Integer addition is a binary operation in `endClone ℤ` outside the image of `projCloneTo`. -/
theorem int_add_notMem_range_projCloneTo :
    (fun x : Fin 2 → ℤ ↦ x 0 + x 1) ∉ Set.range ((projCloneTo (endClone ℤ)).app 2) := by
  rintro ⟨i, hi⟩
  change Fin 2 at i
  fin_cases i
  · have h := congrFun hi ![1, 1]
    simp at h
  · have h := congrFun hi ![1, 1]
    simp at h

/-- Double integer negation equals the unary projection in `endClone ℤ`. -/
theorem endClone_int_neg_comp_neg :
    (endClone ℤ).comp (fun x : Fin 1 → ℤ ↦ -x 0)
        (fun _ ↦ fun x : Fin 1 → ℤ ↦ -x 0) =
      (endClone ℤ).proj (0 : Fin 1) := by
  funext x
  dsimp only [endClone]
  simp

/-- Superposing integer addition with `proj 0` and negation yields the zero operation in
`endClone ℤ`. -/
theorem endClone_int_add_neg_right :
    (endClone ℤ).comp (fun x : Fin 2 → ℤ ↦ x 0 + x 1)
        ![(endClone ℤ).proj (0 : Fin 1), fun x : Fin 1 → ℤ ↦ -x 0] =
      fun _ : Fin 1 → ℤ ↦ (0 : ℤ) := by
  funext x
  dsimp only [endClone]
  simp

end Benchmarks

end AbstractClone

end Algebra

end PaperLib
