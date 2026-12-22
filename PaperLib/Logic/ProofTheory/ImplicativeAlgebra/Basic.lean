module

public import Mathlib.Data.Fintype.Order

/-!
# Implicative Structures, Combinators, and Separators

Foundational order-algebraic theory of Miquel's implicative algebras (Miquel, 2020), formalized
under standard Lean axioms: implicative structures over complete lattices, residuation between
applicative product and implication, Church conjunction and disjunction encodings, formal
applicative expressions and combinatory completeness via bracket abstraction, intuitionistic and
classical separators, and the canonical complete Heyting algebra (`Order.Frame`) implicative
structure together with concrete `Bool` and `Fin 3` separation witnesses.

## Main declarations

- `ImplicativeAlgebra.ImplicativeStructure`, `ImplicativeAlgebra.ImplicativeStructure.imp_mono`,
  `ImplicativeAlgebra.ImplicativeStructure.imp_iInf`,
  `ImplicativeAlgebra.ImplicativeStructure.imp_top`,
  `ImplicativeAlgebra.ImplicativeStructure.imp_inf`, `ImplicativeAlgebra.ImplicativeStructure.app`,
  `ImplicativeAlgebra.ImplicativeStructure.app_def`, `ImplicativeAlgebra.ImplicativeStructure.lam`,
  `ImplicativeAlgebra.ImplicativeStructure.lam_def`,
  `ImplicativeAlgebra.ImplicativeStructure.kComb`,
  `ImplicativeAlgebra.ImplicativeStructure.kComb_def`,
  `ImplicativeAlgebra.ImplicativeStructure.sComb`,
  `ImplicativeAlgebra.ImplicativeStructure.sComb_def`,
  `ImplicativeAlgebra.ImplicativeStructure.ccComb`,
  `ImplicativeAlgebra.ImplicativeStructure.ccComb_def`,
  `ImplicativeAlgebra.ImplicativeStructure.iComb`,
  `ImplicativeAlgebra.ImplicativeStructure.iComb_def`,
  `ImplicativeAlgebra.ImplicativeStructure.churchAnd`,
  `ImplicativeAlgebra.ImplicativeStructure.churchAnd_def`,
  `ImplicativeAlgebra.ImplicativeStructure.churchOr`,
  `ImplicativeAlgebra.ImplicativeStructure.churchOr_def`.
- `ImplicativeAlgebra.ImplicativeStructure.app_le_iff`,
  `ImplicativeAlgebra.ImplicativeStructure.galoisConnection_app_imp`,
  `ImplicativeAlgebra.ImplicativeStructure.le_imp_app`,
  `ImplicativeAlgebra.ImplicativeStructure.app_imp_le`,
  `ImplicativeAlgebra.ImplicativeStructure.app_mono`,
  `ImplicativeAlgebra.ImplicativeStructure.app_lam_le`,
  `ImplicativeAlgebra.ImplicativeStructure.kComb_le`,
  `ImplicativeAlgebra.ImplicativeStructure.app_kComb_le`,
  `ImplicativeAlgebra.ImplicativeStructure.sComb_le`,
  `ImplicativeAlgebra.ImplicativeStructure.app_sComb_le`,
  `ImplicativeAlgebra.ImplicativeStructure.ccComb_le`,
  `ImplicativeAlgebra.ImplicativeStructure.iComb_le`,
  `ImplicativeAlgebra.ImplicativeStructure.app_iComb_le`,
  `ImplicativeAlgebra.ImplicativeStructure.sComb_kComb_kComb_le_iComb`.
- `ImplicativeAlgebra.CombExpr`, `ImplicativeAlgebra.CombExpr.eval`,
  `ImplicativeAlgebra.CombExpr.eval_var`, `ImplicativeAlgebra.CombExpr.eval_const`,
  `ImplicativeAlgebra.CombExpr.eval_app`, `ImplicativeAlgebra.CombExpr.occurs`,
  `ImplicativeAlgebra.CombExpr.occurs_var`, `ImplicativeAlgebra.CombExpr.occurs_const`,
  `ImplicativeAlgebra.CombExpr.occurs_app`, `ImplicativeAlgebra.CombExpr.consts`,
  `ImplicativeAlgebra.CombExpr.consts_var`, `ImplicativeAlgebra.CombExpr.consts_const`,
  `ImplicativeAlgebra.CombExpr.consts_app`, `ImplicativeAlgebra.CombExpr.abstract`,
  `ImplicativeAlgebra.CombExpr.abstractList`, `ImplicativeAlgebra.CombExpr.occurs_abstract`,
  `ImplicativeAlgebra.CombExpr.occurs_abstractList`,
  `ImplicativeAlgebra.CombExpr.consts_abstract_subset`,
  `ImplicativeAlgebra.CombExpr.consts_abstractList_subset`,
  `ImplicativeAlgebra.CombExpr.eval_update_of_occurs_eq_false`,
  `ImplicativeAlgebra.CombExpr.app_eval_abstract_le`,
  `ImplicativeAlgebra.CombExpr.foldl_app_eval_abstractList_le`.
- `ImplicativeAlgebra.IsSeparator`, `ImplicativeAlgebra.IsClassicalSeparator`,
  `ImplicativeAlgebra.isSeparator_iff`, `ImplicativeAlgebra.isClassicalSeparator_iff`,
  `ImplicativeAlgebra.IsSeparator.mem_of_le`, `ImplicativeAlgebra.IsSeparator.app_mem`,
  `ImplicativeAlgebra.isSeparator_of_app_mem`, `ImplicativeAlgebra.IsSeparator.iComb_mem`,
  `ImplicativeAlgebra.IsSeparator.top_mem`, `ImplicativeAlgebra.CombExpr.eval_mem_separator`,
  `ImplicativeAlgebra.CombExpr.eval_empty_mem_separator`,
  `ImplicativeAlgebra.CombExpr.eval_fin_zero_mem_separator`,
  `ImplicativeAlgebra.CombExpr.eval_abstractList_mem_separator`.
- `Order.Frame.toImplicativeStructure`, `Order.Frame.toImplicativeStructure_imp`,
  `Order.Frame.toImplicativeStructure_imp_apply`, `Order.Frame.isSeparator_singleton_top`,
  `Order.Frame.isClassicalSeparator_singleton_top_iff`,
  `Order.Frame.isClassicalSeparator_singleton_top`,
  `Order.Frame.bool_isClassicalSeparator_singleton_top`,
  `Order.Frame.bool_isSeparator_singleton_top`, `Order.Frame.fin3_isSeparator_singleton_top`,
  `Order.Frame.fin3_not_isClassicalSeparator_singleton_top`.

## References

* Alexandre Miquel, *Implicative algebras II: completeness w.r.t. Set-based triposes*,
  arXiv:2011.09085 (2020) (source licensed under CC BY 4.0).
-/

public section

/-! ### Implicative Structures, Combinators, and Residuation -/

namespace ImplicativeAlgebra

/-- An implicative structure is a complete lattice equipped with an implication operation
that is antitone in its first argument, monotone in its second argument, and preserves
arbitrary infima in its second argument. -/
class ImplicativeStructure (A : Type*) extends CompleteLattice A where
  /-- The implication operation `(→) : A → A → A` of an implicative structure. -/
  imp : A → A → A
  /-- Antitonicity of implication in its first argument. -/
  imp_anti_left : ∀ {a a' : A}, a' ≤ a → ∀ b : A, imp a b ≤ imp a' b
  /-- Monotonicity of implication in its second argument. -/
  imp_mono_right : ∀ (a : A) {b b' : A}, b ≤ b' → imp a b ≤ imp a b'
  /-- Continuity (preservation of arbitrary infima) in the second argument. -/
  imp_sInf : ∀ (a : A) (B : Set A), imp a (sInf B) = sInf (imp a '' B)

namespace ImplicativeStructure

section Combinators

/-- The `K` combinator `⨅ a b, imp a (imp b a)`. -/
def kComb (A : Type*) [ImplicativeStructure A] : A := ⨅ (a : A) (b : A), imp a (imp b a)

/-- Definitional unfolding of `ImplicativeStructure.kComb`. -/
lemma kComb_def (A : Type*) [ImplicativeStructure A] :
    kComb A = ⨅ (a : A) (b : A), imp a (imp b a) := by rfl

/-- The `S` combinator `⨅ a b c, imp (imp a (imp b c)) (imp (imp a b) (imp a c))`. -/
def sComb (A : Type*) [ImplicativeStructure A] : A :=
  ⨅ (a : A) (b : A) (c : A), imp (imp a (imp b c)) (imp (imp a b) (imp a c))

/-- Definitional unfolding of `ImplicativeStructure.sComb`. -/
lemma sComb_def (A : Type*) [ImplicativeStructure A] :
    sComb A = ⨅ (a : A) (b : A) (c : A), imp (imp a (imp b c)) (imp (imp a b) (imp a c)) := by rfl

/-- Peirce's combinator `cc` (`⨅ a b, imp (imp (imp a b) a) a`). -/
def ccComb (A : Type*) [ImplicativeStructure A] : A :=
  ⨅ (a : A) (b : A), imp (imp (imp a b) a) a

/-- Definitional unfolding of `ImplicativeStructure.ccComb`. -/
lemma ccComb_def (A : Type*) [ImplicativeStructure A] :
    ccComb A = ⨅ (a : A) (b : A), imp (imp (imp a b) a) a := by rfl

/-- The identity combinator `I` (`⨅ a, imp a a`). -/
def iComb (A : Type*) [ImplicativeStructure A] : A := ⨅ a : A, imp a a

/-- Definitional unfolding of `ImplicativeStructure.iComb`. -/
lemma iComb_def (A : Type*) [ImplicativeStructure A] : iComb A = ⨅ a : A, imp a a := by rfl

end Combinators

section StructureOps

variable {A : Type*} [ImplicativeStructure A]

/-- Mixed variance of implication: antitone on the left and monotone on the right. -/
theorem imp_mono {a a' b b' : A} (ha : a' ≤ a) (hb : b ≤ b') : imp a b ≤ imp a' b' :=
  (imp_anti_left ha b).trans (imp_mono_right a' hb)

/-- Preservation of arbitrary indexed infima in the second argument of `imp`. -/
theorem imp_iInf (a : A) {ι : Sort*} (f : ι → A) : imp a (⨅ i, f i) = ⨅ i, imp a (f i) := by
  simp only [iInf, imp_sInf, ← Set.range_comp]; rfl

/-- Implication into the top element evaluates to `⊤`. -/
@[simp, grind =]
theorem imp_top (a : A) : imp a ⊤ = ⊤ := by simpa using imp_sInf a ∅

/-- Preservation of binary meets in the second argument of `imp`. -/
theorem imp_inf (a b c : A) : imp a (b ⊓ c) = imp a b ⊓ imp a c := by
  rw [← sInf_pair, imp_sInf, Set.image_pair, sInf_pair]

/-- Applicative product `app a b := sInf {c | a ≤ imp b c}` of an implicative structure. -/
def app (a b : A) : A := sInf {c : A | a ≤ imp b c}

/-- Definitional unfolding of `ImplicativeStructure.app`. -/
lemma app_def (a b : A) : app a b = sInf {c : A | a ≤ imp b c} := by rfl

/-- Implicative abstraction `lam f := ⨅ a, imp a (f a)`. -/
def lam (f : A → A) : A := ⨅ a : A, imp a (f a)

/-- Definitional unfolding of `ImplicativeStructure.lam`. -/
lemma lam_def (f : A → A) : lam f = ⨅ a : A, imp a (f a) := by rfl

/-- Church conjunction `⨅ c, imp (imp a (imp b c)) c` in an implicative structure. -/
@[expose]
def churchAnd (a b : A) : A := ⨅ c : A, imp (imp a (imp b c)) c

/-- Definitional unfolding of `ImplicativeStructure.churchAnd`. -/
lemma churchAnd_def (a b : A) : churchAnd a b = ⨅ c : A, imp (imp a (imp b c)) c := rfl

/-- Church disjunction `⨅ c, imp (imp a c) (imp (imp b c) c)` in an implicative structure. -/
@[expose]
def churchOr (a b : A) : A := ⨅ c : A, imp (imp a c) (imp (imp b c) c)

/-- Definitional unfolding of `ImplicativeStructure.churchOr`. -/
lemma churchOr_def (a b : A) :
    churchOr a b = ⨅ c : A, imp (imp a c) (imp (imp b c) c) := rfl

/-- Residuation (Galois adjunction) between applicative product and implication. -/
@[simp, grind =]
theorem app_le_iff {a b c : A} : app a b ≤ c ↔ a ≤ imp b c := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le h⟩
  have hunit : a ≤ imp b (app a b) := by
    rw [app_def, imp_sInf]
    exact le_sInf fun y ⟨d, hd, hy⟩ ↦ hy ▸ hd
  exact hunit.trans (imp_mono_right b h)

/-- `fun a ↦ app a b` is left Galois adjoint to `imp b`. -/
theorem galoisConnection_app_imp (b : A) : GaloisConnection (fun a : A ↦ app a b) (imp b) :=
  fun _ _ ↦ app_le_iff

/-- Unit of the application–implication adjunction: `a ≤ imp b (app a b)`. -/
theorem le_imp_app (a b : A) : a ≤ imp b (app a b) := app_le_iff.mp le_rfl

/-- Counit (beta-modus-ponens inequality) of the adjunction: `app (imp a b) a ≤ b`. -/
theorem app_imp_le (a b : A) : app (imp a b) a ≤ b := app_le_iff.mpr le_rfl

/-- Monotonicity of `app` in both arguments. -/
theorem app_mono {a a' b b' : A} (ha : a ≤ a') (hb : b ≤ b') : app a b ≤ app a' b' :=
  app_le_iff.mpr <| ha.trans <| (le_imp_app a' b').trans (imp_anti_left hb _)

/-- Beta-reduction inequality for implicative abstraction: `app (lam f) a ≤ f a`. -/
theorem app_lam_le (f : A → A) (a : A) : app (lam f) a ≤ f a :=
  app_le_iff.mpr (iInf_le (fun x ↦ imp x (f x)) a)

/-- Specialization of `kComb A` at `a, b : A`. -/
theorem kComb_le (a b : A) : kComb A ≤ imp a (imp b a) := (iInf_le _ a).trans (iInf_le _ b)

/-- Reduction inequality for `kComb`: `app (app (kComb A) a) b ≤ a`. -/
theorem app_kComb_le (a b : A) : app (app (kComb A) a) b ≤ a :=
  app_le_iff.mpr (app_le_iff.mpr (kComb_le a b))

/-- Specialization of `sComb A` at `a, b, c : A`. -/
theorem sComb_le (a b c : A) : sComb A ≤ imp (imp a (imp b c)) (imp (imp a b) (imp a c)) :=
  (iInf_le _ a).trans ((iInf_le _ b).trans (iInf_le _ c))

/-- Reduction inequality for `sComb`:
`app (app (app (sComb A) a) b) c ≤ app (app a c) (app b c)`. -/
theorem app_sComb_le (a b c : A) :
    app (app (app (sComb A) a) b) c ≤ app (app a c) (app b c) := by
  have hb : b ≤ imp c (app b c) := le_imp_app b c
  have ha : a ≤ imp c (imp (app b c) (app (app a c) (app b c))) :=
    (le_imp_app a c).trans (imp_mono_right c (le_imp_app (app a c) (app b c)))
  have hs : sComb A ≤ imp a (imp b (imp c (app (app a c) (app b c)))) :=
    (sComb_le c (app b c) (app (app a c) (app b c))).trans (imp_mono ha (imp_anti_left hb _))
  exact app_le_iff.mpr (app_le_iff.mpr (app_le_iff.mpr hs))

/-- Specialization of `ccComb A` at `a, b : A`. -/
theorem ccComb_le (a b : A) : ccComb A ≤ imp (imp (imp a b) a) a :=
  (iInf_le _ a).trans (iInf_le _ b)

/-- Specialization of `iComb A` at `a : A`. -/
theorem iComb_le (a : A) : iComb A ≤ imp a a := iInf_le _ a

/-- Reduction inequality for `iComb`: `app (iComb A) a ≤ a`. -/
theorem app_iComb_le (a : A) : app (iComb A) a ≤ a := app_le_iff.mpr (iComb_le a)

/-- `S K K ≤ I` in every implicative structure. -/
theorem sComb_kComb_kComb_le_iComb :
    app (app (sComb A) (kComb A)) (kComb A) ≤ iComb A := by
  refine le_iInf fun a ↦ app_le_iff.mpr (app_le_iff.mpr ?_)
  exact (sComb_le a (imp a a) a).trans
    (imp_mono (kComb_le a (imp a a)) (imp_anti_left (kComb_le a a) _))

end StructureOps

end ImplicativeStructure

/-! ### Applicative Expressions and Bracket Abstraction -/

/-- Formal applicative expressions over variables in `V` and constants in `A`. -/
inductive CombExpr (V A : Type*) where
  /-- A variable occurrence `x : V`. -/
  | var (x : V) : CombExpr V A
  /-- A constant element `c : A`. -/
  | const (c : A) : CombExpr V A
  /-- Formal application of two expressions. -/
  | app (e₁ e₂ : CombExpr V A) : CombExpr V A

namespace CombExpr

section EvalAndAbstract

variable {V A : Type*}

/-- Denotational valuation of an applicative expression in an implicative structure `A`. -/
def eval [ImplicativeStructure A] (ρ : V → A) : CombExpr V A → A
  | var x => ρ x
  | const c => c
  | app e₁ e₂ => ImplicativeStructure.app (e₁.eval ρ) (e₂.eval ρ)

/-- Valuation of `var x` under `ρ`. -/
@[simp, grind =] lemma eval_var [ImplicativeStructure A] (ρ : V → A) (x : V) :
    (var x : CombExpr V A).eval ρ = ρ x := by rfl

/-- Valuation of `const c` under `ρ`. -/
@[simp, grind =] lemma eval_const [ImplicativeStructure A] (ρ : V → A) (c : A) :
    (const c : CombExpr V A).eval ρ = c := by rfl

/-- Valuation of `app e₁ e₂` under `ρ`. -/
@[simp, grind =] lemma eval_app [ImplicativeStructure A] (ρ : V → A) (e₁ e₂ : CombExpr V A) :
    (app e₁ e₂).eval ρ = ImplicativeStructure.app (e₁.eval ρ) (e₂.eval ρ) := by rfl

/-- Boolean occurrence check for whether variable `x : V` occurs in `e : CombExpr V A`. -/
def occurs [DecidableEq V] (x : V) : CombExpr V A → Bool
  | var y => decide (y = x)
  | const _ => false
  | app e₁ e₂ => e₁.occurs x || e₂.occurs x

/-- Occurrence check on `var y`. -/
@[simp, grind =] lemma occurs_var [DecidableEq V] (x y : V) :
    (var y : CombExpr V A).occurs x = decide (y = x) := by rfl

/-- Occurrence check on `const c`. -/
@[simp, grind =] lemma occurs_const [DecidableEq V] (x : V) (c : A) :
    (const c : CombExpr V A).occurs x = false := by rfl

/-- Occurrence check on `app e₁ e₂`. -/
@[simp, grind =] lemma occurs_app [DecidableEq V] (x : V) (e₁ e₂ : CombExpr V A) :
    (app e₁ e₂).occurs x = (e₁.occurs x || e₂.occurs x) := by rfl

/-- The set of constants from `A` appearing in an applicative expression. -/
def consts : CombExpr V A → Set A
  | var _ => ∅
  | const c => {c}
  | app e₁ e₂ => e₁.consts ∪ e₂.consts

/-- Constants of `var x`. -/
@[simp, grind =] lemma consts_var (x : V) : (var x : CombExpr V A).consts = ∅ := by rfl

/-- Constants of `const c`. -/
@[simp, grind =] lemma consts_const (c : A) : (const c : CombExpr V A).consts = {c} := by rfl

/-- Constants of `app e₁ e₂`. -/
@[simp, grind =] lemma consts_app (e₁ e₂ : CombExpr V A) :
    (app e₁ e₂).consts = e₁.consts ∪ e₂.consts := by rfl

/-- Bracket abstraction `[x] e` eliminating variable `x` in terms of `S` and `K`. -/
def abstract [ImplicativeStructure A] [DecidableEq V] (x : V) : CombExpr V A → CombExpr V A
  | var y =>
    if y = x then
      app (app (const (ImplicativeStructure.sComb A))
        (const (ImplicativeStructure.kComb A)))
        (const (ImplicativeStructure.kComb A))
    else
      app (const (ImplicativeStructure.kComb A)) (var y)
  | const c => app (const (ImplicativeStructure.kComb A)) (const c)
  | app e₁ e₂ =>
    if (app e₁ e₂).occurs x then
      app (app (const (ImplicativeStructure.sComb A)) (e₁.abstract x)) (e₂.abstract x)
    else
      app (const (ImplicativeStructure.kComb A)) (app e₁ e₂)

/-- Iterated bracket abstraction over a list of variables, abstracting rightmost first. -/
def abstractList [ImplicativeStructure A] [DecidableEq V] :
    List V → CombExpr V A → CombExpr V A
  | [], e => e
  | x :: xs, e => (e.abstractList xs).abstract x

/-- Iterated bracket abstraction over the empty variable list. -/
@[simp, grind =] lemma abstractList_nil [ImplicativeStructure A] [DecidableEq V]
    (e : CombExpr V A) : e.abstractList [] = e := by rfl

/-- Iterated bracket abstraction over `x :: xs`. -/
@[simp, grind =] lemma abstractList_cons [ImplicativeStructure A] [DecidableEq V]
    (x : V) (xs : List V) (e : CombExpr V A) :
    e.abstractList (x :: xs) = (e.abstractList xs).abstract x := by rfl

/-- Occurrence of variable `y` in `e.abstract x`. -/
@[simp]
theorem occurs_abstract [ImplicativeStructure A] [DecidableEq V] (x y : V) (e : CombExpr V A) :
    (e.abstract x).occurs y = (if y = x then false else e.occurs y) := by
  induction e with
  | var z =>
    by_cases hzx : z = x
    · subst hzx; by_cases hyx : y = z <;> simp [abstract, hyx, eq_comm]
    · by_cases hyx : y = x
      · subst hyx; simp [abstract, hzx]
      · simp [abstract, hzx, hyx]
  | const c => simp [abstract]
  | app e₁ e₂ ih₁ ih₂ =>
    by_cases hocc : (app e₁ e₂).occurs x
    · by_cases hyx : y = x
      · subst hyx; simp [abstract, hocc, ih₁, ih₂]
      · simp [abstract, hocc, ih₁, ih₂, hyx]
    · by_cases hyx : y = x
      · subst hyx; simp [abstract, hocc]
      · simp [abstract, hocc, hyx]

/-- Occurrence of variable `y` in `e.abstractList xs`. -/
@[simp]
theorem occurs_abstractList [ImplicativeStructure A] [DecidableEq V] (xs : List V) (y : V)
    (e : CombExpr V A) :
    (e.abstractList xs).occurs y = (if y ∈ xs then false else e.occurs y) := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases hyx : y = x <;> simp [ih, hyx]

/-- Constants of `e.abstract x` lie in `{kComb A, sComb A} ∪ e.consts`. -/
theorem consts_abstract_subset [ImplicativeStructure A] [DecidableEq V]
    (x : V) (e : CombExpr V A) :
    (e.abstract x).consts ⊆
      insert (ImplicativeStructure.kComb A) (insert (ImplicativeStructure.sComb A) e.consts) := by
  induction e with
  | var z => by_cases hzx : z = x <;> simp [abstract, hzx, Set.subset_def]
  | const c => simp [abstract, Set.subset_def]
  | app e₁ e₂ ih₁ ih₂ =>
    by_cases hocc : (app e₁ e₂).occurs x
    · intro c hc
      simp only [abstract, hocc, ↓reduceIte, consts_app, consts_const, Set.mem_union,
        Set.mem_singleton_iff] at hc
      rcases hc with (rfl | hc₁) | hc₂
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rcases ih₁ hc₁ with rfl | rfl | h'
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl h'))
      · rcases ih₂ hc₂ with rfl | rfl | h'
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr h'))
    · intro c hc
      simp only [abstract, hocc, Bool.false_eq_true, ↓reduceIte, consts_app, consts_const,
        Set.mem_union, Set.mem_singleton_iff] at hc
      rcases hc with rfl | h'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h')

/-- Constants of `e.abstractList xs` lie in `{kComb A, sComb A} ∪ e.consts`. -/
theorem consts_abstractList_subset [ImplicativeStructure A] [DecidableEq V]
    (xs : List V) (e : CombExpr V A) :
    (e.abstractList xs).consts ⊆
      insert (ImplicativeStructure.kComb A) (insert (ImplicativeStructure.sComb A) e.consts) := by
  induction xs with
  | nil => exact fun c hc ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hc)
  | cons x xs ih =>
    intro c hc
    rcases consts_abstract_subset x (e.abstractList xs) hc with rfl | rfl | hc'
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact ih hc'

/-- Updating an unused variable does not change the valuation of `e`. -/
theorem eval_update_of_occurs_eq_false [ImplicativeStructure A] [DecidableEq V]
    {e : CombExpr V A} {x : V} (h : e.occurs x = false) (ρ : V → A) (a : A) :
    e.eval (Function.update ρ x a) = e.eval ρ := by
  induction e with
  | var y =>
    have hyx : y ≠ x := by simpa [occurs] using h
    simp [Function.update_of_ne hyx]
  | const c => rfl
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [occurs_app, Bool.or_eq_false_iff] at h
    simp [ih₁ h.1, ih₂ h.2]

/-- Soundness of bracket abstraction: `app ((e.abstract x).eval ρ) a ≤ e.eval (update ρ x a)`. -/
theorem app_eval_abstract_le [ImplicativeStructure A] [DecidableEq V]
    (e : CombExpr V A) (x : V) (ρ : V → A) (a : A) :
    ImplicativeStructure.app ((e.abstract x).eval ρ) a ≤ e.eval (Function.update ρ x a) := by
  induction e with
  | var y =>
    by_cases hyx : y = x
    · subst hyx
      simp only [abstract, ↓reduceIte, eval_app, eval_const, eval_var, Function.update_self]
      exact (ImplicativeStructure.app_mono
        ImplicativeStructure.sComb_kComb_kComb_le_iComb le_rfl).trans
        (ImplicativeStructure.app_iComb_le a)
    · simp only [abstract, hyx, ↓reduceIte, eval_app, eval_const, eval_var,
        Function.update_of_ne hyx]
      exact ImplicativeStructure.app_kComb_le (ρ y) a
  | const c =>
    simp only [abstract, eval_app, eval_const]
    exact ImplicativeStructure.app_kComb_le c a
  | app e₁ e₂ ih₁ ih₂ =>
    by_cases hocc : (app e₁ e₂).occurs x
    · simp only [abstract, hocc, ↓reduceIte, eval_app, eval_const]
      exact (ImplicativeStructure.app_sComb_le ((e₁.abstract x).eval ρ)
        ((e₂.abstract x).eval ρ) a).trans (ImplicativeStructure.app_mono ih₁ ih₂)
    · have hfalse : (app e₁ e₂).occurs x = false := Bool.eq_false_iff.mpr hocc
      rw [eval_update_of_occurs_eq_false hfalse ρ a]
      simp only [abstract, hocc, Bool.false_eq_true, ↓reduceIte, eval_app, eval_const]
      exact ImplicativeStructure.app_kComb_le ((app e₁ e₂).eval ρ) a

private lemma foldl_app_mono [ImplicativeStructure A] {u v : A} (h : u ≤ v) (as : List A) :
    as.foldl ImplicativeStructure.app u ≤ as.foldl ImplicativeStructure.app v := by
  induction as generalizing u v with
  | nil => exact h
  | cons a as ih => exact ih (ImplicativeStructure.app_mono h le_rfl)

/-- Soundness of iterated bracket abstraction over a list of variable-value bindings. -/
theorem foldl_app_eval_abstractList_le [ImplicativeStructure A] [DecidableEq V]
    (e : CombExpr V A) (ps : List (V × A)) (ρ : V → A) :
    (ps.map Prod.snd).foldl ImplicativeStructure.app
        ((e.abstractList (ps.map Prod.fst)).eval ρ) ≤
      e.eval (ps.foldl (fun σ p ↦ Function.update σ p.1 p.2) ρ) := by
  induction ps generalizing ρ with
  | nil => exact le_rfl
  | cons p ps ih =>
    simpa only [List.map_cons, List.foldl_cons, abstractList_cons] using
      (foldl_app_mono (app_eval_abstract_le (e.abstractList (ps.map Prod.fst)) p.1 ρ p.2)
        (ps.map Prod.snd)).trans (ih (Function.update ρ p.1 p.2))

end EvalAndAbstract

end CombExpr

/-! ### Separators and Classical Separators -/

/-- A separator in an implicative structure `A` is an upward-closed subset containing `K` and `S`
and closed under modus ponens. -/
class IsSeparator (A : Type*) [ImplicativeStructure A] (S : Set A) : Prop where
  /-- Upward closure of the separator. -/
  upper : IsUpperSet S
  /-- Membership of the combinator `K`. -/
  kComb_mem : ImplicativeStructure.kComb A ∈ S
  /-- Membership of the combinator `S`. -/
  sComb_mem : ImplicativeStructure.sComb A ∈ S
  /-- Closure under modus ponens. -/
  modus_ponens : ∀ {a b : A}, ImplicativeStructure.imp a b ∈ S → a ∈ S → b ∈ S

/-- A classical separator is a separator containing Peirce's combinator `cc`. -/
class IsClassicalSeparator (A : Type*) [ImplicativeStructure A] (S : Set A) : Prop
    extends IsSeparator A S where
  /-- Membership of Peirce's combinator `cc`. -/
  ccComb_mem : ImplicativeStructure.ccComb A ∈ S

section Separators

variable {A : Type*} [ImplicativeStructure A]

/-- Characterization of `IsSeparator A S`. -/
@[simp, grind =]
theorem isSeparator_iff {S : Set A} :
    IsSeparator A S ↔
      IsUpperSet S ∧ ImplicativeStructure.kComb A ∈ S ∧ ImplicativeStructure.sComb A ∈ S ∧
        ∀ {a b : A}, ImplicativeStructure.imp a b ∈ S → a ∈ S → b ∈ S :=
  ⟨fun h ↦ ⟨h.upper, h.kComb_mem, h.sComb_mem, fun hab ha ↦ h.modus_ponens hab ha⟩,
    fun ⟨hu, hk, hs, hmp⟩ ↦ ⟨hu, hk, hs, fun hab ha ↦ hmp hab ha⟩⟩

/-- Characterization of `IsClassicalSeparator A S`. -/
@[simp, grind =]
theorem isClassicalSeparator_iff {S : Set A} :
    IsClassicalSeparator A S ↔ IsSeparator A S ∧ ImplicativeStructure.ccComb A ∈ S :=
  ⟨fun h ↦ ⟨h.toIsSeparator, h.ccComb_mem⟩, fun ⟨_, hcc⟩ ↦ ⟨hcc⟩⟩

/-- Upward closure of a separator `S` along `a ≤ b`. -/
theorem IsSeparator.mem_of_le {S : Set A} [IsSeparator A S] {a b : A}
    (ha : a ∈ S) (hab : a ≤ b) : b ∈ S :=
  IsSeparator.upper hab ha

/-- Every separator is closed under applicative product `ImplicativeStructure.app`. -/
theorem IsSeparator.app_mem {S : Set A} [IsSeparator A S] {a b : A}
    (ha : a ∈ S) (hb : b ∈ S) : ImplicativeStructure.app a b ∈ S :=
  IsSeparator.modus_ponens
    (IsSeparator.mem_of_le ha (ImplicativeStructure.le_imp_app a b)) hb

/-- Construct `IsSeparator` from upward closure, `K`, `S`, and closure under `app`. -/
theorem isSeparator_of_app_mem {S : Set A} (hupper : IsUpperSet S)
    (hk : ImplicativeStructure.kComb A ∈ S) (hs : ImplicativeStructure.sComb A ∈ S)
    (happ : ∀ {a b : A}, a ∈ S → b ∈ S → ImplicativeStructure.app a b ∈ S) :
    IsSeparator A S where
  upper := hupper
  kComb_mem := hk
  sComb_mem := hs
  modus_ponens hab ha := hupper (ImplicativeStructure.app_imp_le _ _) (happ hab ha)

/-- Every separator contains the identity combinator `iComb A`. -/
theorem IsSeparator.iComb_mem {S : Set A} [IsSeparator A S] :
    ImplicativeStructure.iComb A ∈ S :=
  IsSeparator.mem_of_le
    (IsSeparator.app_mem (IsSeparator.app_mem IsSeparator.sComb_mem IsSeparator.kComb_mem)
      IsSeparator.kComb_mem)
    ImplicativeStructure.sComb_kComb_kComb_le_iComb

/-- Every separator contains the top element `⊤`. -/
theorem IsSeparator.top_mem {S : Set A} [IsSeparator A S] : (⊤ : A) ∈ S :=
  IsSeparator.mem_of_le IsSeparator.kComb_mem le_top

end Separators

namespace CombExpr

section SeparatorMembership

variable {V A : Type*} [ImplicativeStructure A] {S : Set A} [IsSeparator A S]

/-- Any applicative expression whose constants and occurring variables evaluate into `S`
evaluates into `S`. -/
theorem eval_mem_separator [DecidableEq V] {e : CombExpr V A} {ρ : V → A}
    (hconst : e.consts ⊆ S) (hρ : ∀ x, e.occurs x = true → ρ x ∈ S) : e.eval ρ ∈ S := by
  induction e with
  | var x => exact hρ x (by simp)
  | const c => exact hconst (by simp)
  | app e₁ e₂ ih₁ ih₂ =>
    exact IsSeparator.app_mem
      (ih₁ (Set.Subset.trans Set.subset_union_left hconst) fun x hx ↦ hρ x (by simp [hx]))
      (ih₂ (Set.Subset.trans Set.subset_union_right hconst) fun x hx ↦ hρ x (by simp [hx]))

/-- Any closed expression over `Empty` whose constants lie in `S` evaluates into `S`. -/
theorem eval_empty_mem_separator {e : CombExpr Empty A} (hconst : e.consts ⊆ S)
    (ρ : Empty → A) : e.eval ρ ∈ S :=
  eval_mem_separator hconst (fun x ↦ Empty.elim x)

/-- Any closed expression over `Fin 0` whose constants lie in `S` evaluates into `S`. -/
theorem eval_fin_zero_mem_separator {e : CombExpr (Fin 0) A} (hconst : e.consts ⊆ S)
    (ρ : Fin 0 → A) : e.eval ρ ∈ S :=
  eval_mem_separator hconst (fun x ↦ Fin.elim0 x)

/-- Iterated bracket abstraction over a variable list covering all variables of `V` evaluates
into `S` whenever the constants of `e` lie in `S`. -/
theorem eval_abstractList_mem_separator [DecidableEq V] (e : CombExpr V A) (xs : List V)
    (hxs : ∀ x : V, x ∈ xs) (hconst : e.consts ⊆ S) (ρ : V → A) :
    (e.abstractList xs).eval ρ ∈ S :=
  eval_mem_separator
    ((consts_abstractList_subset xs e).trans <| by
      intro c hc
      rcases hc with rfl | rfl | h
      · exact IsSeparator.kComb_mem
      · exact IsSeparator.sComb_mem
      · exact hconst h)
    (fun x hx ↦ by simp [hxs x] at hx)

end SeparatorMembership

end CombExpr

end ImplicativeAlgebra

/-! ### Complete Heyting Algebra (Frame) Models and Concrete Benchmarks -/

namespace Order.Frame

open ImplicativeAlgebra

/-- Every complete Heyting algebra (`Order.Frame`) induces an implicative structure with
`imp := (· ⇨ ·)`. -/
@[expose, instance_reducible]
def toImplicativeStructure (H : Type*) [Order.Frame H] : ImplicativeStructure H where
  toCompleteLattice := inferInstance
  imp := (· ⇨ ·)
  imp_anti_left h _ := himp_le_himp_right h
  imp_mono_right _ _ _ h := himp_le_himp_left h
  imp_sInf a B := eq_of_forall_le_iff fun c ↦ by
    simp only [le_himp_iff, le_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]

/-- The implication operation of `Order.Frame.toImplicativeStructure H` is Heyting implication. -/
theorem toImplicativeStructure_imp (H : Type*) [Order.Frame H] :
    (toImplicativeStructure H).imp = (· ⇨ ·) := rfl

/-- Evaluation of `(toImplicativeStructure H).imp` on elements `a, b : H`. -/
@[simp, grind =]
theorem toImplicativeStructure_imp_apply (H : Type*) [Order.Frame H] (a b : H) :
    (toImplicativeStructure H).imp a b = a ⇨ b := rfl

section FrameModel

attribute [local instance] Order.Frame.toImplicativeStructure

/-- In any frame `H` viewed as an implicative structure, `{(⊤ : H)}` is a separator. -/
theorem isSeparator_singleton_top (H : Type*) [Order.Frame H] :
    ImplicativeAlgebra.IsSeparator H {(⊤ : H)} where
  upper _ _ hab ha := Set.mem_singleton_iff.mpr (top_unique (Set.mem_singleton_iff.mp ha ▸ hab))
  kComb_mem := by
    rw [Set.mem_singleton_iff, ImplicativeStructure.kComb_def]
    exact iInf_eq_top.mpr fun a ↦ iInf_eq_top.mpr fun b ↦
      himp_eq_top_iff.mpr (le_himp : a ≤ b ⇨ a)
  sComb_mem := by
    rw [Set.mem_singleton_iff, ImplicativeStructure.sComb_def]
    refine iInf_eq_top.mpr fun a ↦ iInf_eq_top.mpr fun b ↦ iInf_eq_top.mpr fun c ↦ ?_
    change (a ⇨ b ⇨ c) ⇨ (a ⇨ b) ⇨ a ⇨ c = ⊤
    rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
    calc
      (a ⇨ b ⇨ c) ⊓ (a ⇨ b) ⊓ a = ((a ⇨ b ⇨ c) ⊓ a) ⊓ ((a ⇨ b) ⊓ a) := by ac_rfl
      _ ≤ (b ⇨ c) ⊓ b := inf_le_inf himp_inf_le himp_inf_le
      _ ≤ c := himp_inf_le
  modus_ponens {a b} hab ha := by
    have hab' : a ⇨ b = ⊤ := hab
    have ha' : a = ⊤ := ha
    exact Set.mem_singleton_iff.mpr (top_unique (ha' ▸ himp_eq_top_iff.mp hab'))

/-- The singleton separator `{(⊤ : H)}` in a frame `H` is classical iff `a ⊔ aᶜ = ⊤` for all
`a : H`. -/
theorem isClassicalSeparator_singleton_top_iff (H : Type*) [Order.Frame H] :
    ImplicativeAlgebra.IsClassicalSeparator H {(⊤ : H)} ↔ ∀ a : H, a ⊔ aᶜ = ⊤ := by
  rw [ImplicativeAlgebra.isClassicalSeparator_iff]
  refine ⟨fun h a ↦ ?_, fun h ↦ ⟨isSeparator_singleton_top H, ?_⟩⟩
  · have hcc : ImplicativeStructure.ccComb H = ⊤ := h.2
    have hpeirce : ∀ u v : H, ((u ⇨ v) ⇨ u) ≤ u := fun u v ↦
      himp_eq_top_iff.mp (top_unique (hcc ▸ ImplicativeStructure.ccComb_le u v))
    let q : H := a ⊔ aᶜ
    have hq_top : (q ⇨ ⊥) ⇨ q = ⊤ := by
      rw [himp_bot, himp_eq_top_iff]; exact (compl_le_compl le_sup_left).trans le_sup_right
    exact top_unique (hq_top ▸ hpeirce q ⊥)
  · rw [Set.mem_singleton_iff, ImplicativeStructure.ccComb_def]
    refine iInf_eq_top.mpr fun a ↦ iInf_eq_top.mpr fun b ↦ ?_
    change ((a ⇨ b) ⇨ a) ⇨ a = ⊤
    rw [himp_eq_top_iff]
    calc
      (a ⇨ b) ⇨ a = ((a ⇨ b) ⇨ a) ⊓ (a ⊔ aᶜ) := by rw [h a, inf_top_eq]
      _ = (((a ⇨ b) ⇨ a) ⊓ a) ⊔ (((a ⇨ b) ⇨ a) ⊓ aᶜ) := inf_sup_left _ _ _
      _ ≤ a ⊔ (((a ⇨ b) ⇨ a) ⊓ (a ⇨ b)) :=
        sup_le_sup inf_le_right
          (inf_le_inf_left _ (by rw [← himp_bot]; exact himp_le_himp_left bot_le))
      _ ≤ a ⊔ a := sup_le_sup_left himp_inf_le a
      _ = a := sup_idem a

/-- For every complete Boolean algebra `B`, `{(⊤ : B)}` is a classical separator. -/
theorem isClassicalSeparator_singleton_top (B : Type*) [CompleteBooleanAlgebra B] :
    ImplicativeAlgebra.IsClassicalSeparator B {(⊤ : B)} := by
  have htop : (⊤ : B) = @Top.top B (toImplicativeStructure B).toTop := top_unique le_top
  rw [htop]
  exact (isClassicalSeparator_singleton_top_iff B).mpr fun _ ↦ sup_compl_eq_top

/-- On `Bool`, `{(⊤ : Bool)}` is a classical separator. -/
theorem bool_isClassicalSeparator_singleton_top :
    ImplicativeAlgebra.IsClassicalSeparator Bool {(⊤ : Bool)} :=
  isClassicalSeparator_singleton_top Bool

/-- On `Bool`, `{(⊤ : Bool)}` is a separator. -/
theorem bool_isSeparator_singleton_top :
    ImplicativeAlgebra.IsSeparator Bool {(⊤ : Bool)} :=
  bool_isClassicalSeparator_singleton_top.toIsSeparator

/-- On `Fin 3`, `{(⊤ : Fin 3)}` is a separator. -/
theorem fin3_isSeparator_singleton_top :
    ImplicativeAlgebra.IsSeparator (Fin 3) {(⊤ : Fin 3)} := by
  have htop : (⊤ : Fin 3) = @Top.top (Fin 3) (toImplicativeStructure (Fin 3)).toTop :=
    top_unique le_top
  rw [htop]; exact isSeparator_singleton_top (Fin 3)

/-- On `Fin 3`, `{(⊤ : Fin 3)}` is not a classical separator. -/
theorem fin3_not_isClassicalSeparator_singleton_top :
    ¬ ImplicativeAlgebra.IsClassicalSeparator (Fin 3) {(⊤ : Fin 3)} := by
  have htop : (⊤ : Fin 3) = @Top.top (Fin 3) (toImplicativeStructure (Fin 3)).toTop :=
    top_unique le_top
  rw [htop, isClassicalSeparator_singleton_top_iff]
  intro h; exact (by decide : (1 : Fin 3) ⊔ (1 : Fin 3)ᶜ ≠ ⊤) (h (1 : Fin 3))

end FrameModel

end Order.Frame
