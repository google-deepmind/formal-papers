module

public import PaperLib.Computability.Realizability.Assembly
public import Mathlib.Order.Heyting.Basic

/-!
# Realizability Predicates, Heyting Algebras, and Quantifier Adjunctions

This module develops the predicate logic of assemblies over a partial combinatory algebra (`A`)
equipped with an elementary subalgebra (`A' : ElementarySubPCA A`), following van Oosten,
*Realizability: An Introduction to its Categorical Side*, Sections 2.2–2.3 and 2.6.9.

## Main declarations

- `Realizability.rzTruthImp`, `Realizability.rzTruthEntails`: truth-value implication & entailment.
- `Realizability.RzPred`, `Realizability.RzPred.equivFun`, `Realizability.RzPred.Entails`,
  `Realizability.RzPred.RzEquiv`, `Realizability.rzPredSetoid`, `Realizability.RzPredQuot`,
  `Realizability.RzPredQuot.instPartialOrder`: realizability predicates and poset reflection.
- `Realizability.RzPred.bot`, `Realizability.RzPred.top`, `Realizability.RzPred.andPred`,
  `Realizability.RzPred.orPred`, `Realizability.RzPred.impPred`, `Realizability.RzPred.notPred`,
  `Realizability.RzPred.notNotPred`, `Realizability.RzPredQuot.instHeytingAlgebra`: Heyting
  connectives, unconditional Heyting algebra instance, and non-Booleanness on `nabla A Bool`.
- `Realizability.RzPred.reindex`, `Realizability.RzPred.Entails.reindex_hom`,
  `Realizability.RzPred.forallPred`, `Realizability.RzPred.existsPred`,
  `Realizability.RzPred.entails_forallPred_iff`, `Realizability.RzPred.existsPred_entails_iff`,
  `Realizability.RzPred.forallUnary`, `Realizability.RzPred.existsUnary`,
  `Realizability.RzPred.IsNotNotDense`, `Realizability.RzPred.isNotNotDense_iff_forall_nonempty`,
  `Realizability.Assembly.IsPartitioned.rzTruthEntails_forallUnary_existsUnary`,
  `Realizability.RzPred.eqPred`: substitution, quantifiers, `¬¬`-density, choice, and equality.

## References

* Andrej Bauer, *Instance reducibility and Weihrauch degrees*, arXiv:2106.01734 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace Realizability

universe u v w z
open PartialCombinatoryAlgebra

section EvalHelpers
variable {A : Type u} [PartialCombinatoryAlgebra A]
private lemma mem_eval_app {n : ℕ} {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b c : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hc : c ∈ papp a b) :
    c ∈ (PCATerm.app t₁ t₂).eval env := mem_pappPart_iff.mpr ⟨a, ha, b, hb, hc⟩

private lemma mem_eval_app₂ {n : ℕ} {t₀ t₁ t₂ : PCATerm A n} {env : Fin n → A} {f a b c : A}
    (hf : f ∈ t₀.eval env) (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hc : c ∈ papp₂ f a b) :
    c ∈ (PCATerm.app (.app t₀ t₁) t₂).eval env := by
  rcases mem_papp₂_iff.mp hc with ⟨m, hm, hmc⟩
  exact mem_eval_app (mem_eval_app hf ha hm) hb hmc

private lemma mem_eval_pair {n : ℕ} {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) :
    pair a b ∈ (PCATerm.app (.app (.const pairComb) t₁) t₂).eval env :=
  mem_eval_app₂ (Part.mem_some _) ha hb (by simp)
end EvalHelpers

/-! ### Realizability Truth-Value Operations on `Set A` -/

section TruthValues
variable {A : Type u} [PartialCombinatoryAlgebra A]

/-- Realizability truth-value implication $\xi \Rightarrow \theta$ on subsets of `A`. -/
def rzTruthImp (ξ θ : Set A) : Set A := {r : A | ∀ s ∈ ξ, ∃ w ∈ papp r s, w ∈ θ}

lemma rzTruthImp_def (ξ θ : Set A) :
    rzTruthImp ξ θ = {r : A | ∀ s ∈ ξ, ∃ w ∈ papp r s, w ∈ θ} := by rfl

@[simp, grind =] lemma mem_rzTruthImp_iff {ξ θ : Set A} {r : A} :
    r ∈ rzTruthImp ξ θ ↔ ∀ s ∈ ξ, ∃ w ∈ papp r s, w ∈ θ := by rfl

@[simp] lemma empty_rzTruthImp (θ : Set A) : rzTruthImp (∅ : Set A) θ = Set.univ := by ext; simp

/-- The identity combinator `iComb` realizes $\xi \Rightarrow \xi$ for every $\xi \subseteq A$. -/
theorem iComb_mem_rzTruthImp (ξ : Set A) : (iComb : A) ∈ rzTruthImp ξ ξ :=
  fun s hs ↦ ⟨s, by simp, hs⟩

/-- Composition via `bCombApp₂` composes realizers of truth-value implications. -/
theorem bCombApp₂_mem_rzTruthImp {ξ θ ζ : Set A} {r₁ r₂ : A}
    (hr₁ : r₁ ∈ rzTruthImp ξ θ) (hr₂ : r₂ ∈ rzTruthImp θ ζ) :
    bCombApp₂ r₂ r₁ ∈ rzTruthImp ξ ζ := fun s hs ↦ by
  obtain ⟨u, hu, huθ⟩ := hr₁ s hs; obtain ⟨w, hw, hwζ⟩ := hr₂ u huθ
  exact ⟨w, mem_papp_bCombApp₂ hu hw, hwζ⟩

/-- Relative truth-value entailment $\xi \vdash_{A'} \theta$ witnessed in `A'`. -/
def rzTruthEntails (A' : ElementarySubPCA A) (ξ θ : Set A) : Prop := ∃ r ∈ A', r ∈ rzTruthImp ξ θ

lemma rzTruthEntails_def (A' : ElementarySubPCA A) (ξ θ : Set A) :
    rzTruthEntails A' ξ θ = (∃ r ∈ A', r ∈ rzTruthImp ξ θ) := by rfl

lemma rzTruthEntails_iff {A' : ElementarySubPCA A} {ξ θ : Set A} :
    rzTruthEntails A' ξ θ ↔ ∃ r ∈ A', ∀ s ∈ ξ, ∃ w ∈ papp r s, w ∈ θ := by rfl

/-- Reflexivity of relative truth-value entailment, witnessed by `iComb ∈ A'`. -/
theorem rzTruthEntails_refl (A' : ElementarySubPCA A) (ξ : Set A) : rzTruthEntails A' ξ ξ :=
  ⟨iComb, iComb_mem A', iComb_mem_rzTruthImp ξ⟩

/-- Transitivity of relative truth-value entailment, witnessed by `bCombApp₂`. -/
theorem rzTruthEntails_trans {A' : ElementarySubPCA A} {ξ θ ζ : Set A}
    (h₁ : rzTruthEntails A' ξ θ) (h₂ : rzTruthEntails A' θ ζ) : rzTruthEntails A' ξ ζ := by
  rcases h₁ with ⟨r₁, hr₁, hξθ⟩; rcases h₂ with ⟨r₂, hr₂, hθζ⟩
  exact ⟨bCombApp₂ r₂ r₁, bCombApp₂_mem hr₂ hr₁, bCombApp₂_mem_rzTruthImp hξθ hθζ⟩

/-- Monotonicity of `rzTruthEntails` in the elementary sub-PCA `A'`. -/
theorem rzTruthEntails_mono_subPCA {A₁' A₂' : ElementarySubPCA A} (hA : A₁' ≤ A₂')
    {ξ θ : Set A} (h : rzTruthEntails A₁' ξ θ) : rzTruthEntails A₂' ξ θ := by
  rcases h with ⟨r, hr, hξθ⟩; exact ⟨r, hA hr, hξθ⟩

/-- Relative truth-value entailment preserves nonemptiness of truth values. -/
theorem rzTruthEntails_nonempty {A' : ElementarySubPCA A} {ξ θ : Set A}
    (h : rzTruthEntails A' ξ θ) (hξ : ξ.Nonempty) : θ.Nonempty := by
  rcases h with ⟨r, _, hr⟩; rcases hξ with ⟨s, hs⟩
  rcases hr s hs with ⟨w, _, hw⟩; exact ⟨w, hw⟩
end TruthValues

/-! ### Realizability Predicates, Connectives, Quantifiers, and Equality -/

/-- A realizability predicate on an assembly `S` assigns `φ x : Set A` to each `x : S.carrier`. -/
@[ext] structure RzPred {A : Type u} [PartialCombinatoryAlgebra A]
    (S : Assembly.{u, v} A) : Type (max u v) where
  /-- Underlying family of realizer sets $|S| \to \mathcal{P}(A)$. -/
  toFun : S.carrier → Set A

namespace RzPred

section CoreAndConnectives
variable {A : Type u} [PartialCombinatoryAlgebra A]
  {A' : ElementarySubPCA A} {S : Assembly.{u, v} A}

/-- Function coercion evaluating a realizability predicate `φ : RzPred S` at `x : S.carrier`. -/
instance instCoeFun : CoeFun (RzPred S) (fun _ ↦ S.carrier → Set A) := ⟨RzPred.toFun⟩

@[simp] lemma coe_mk (f : S.carrier → Set A) : ((⟨f⟩ : RzPred S) : S.carrier → Set A) = f := by rfl

lemma mk_apply (f : S.carrier → Set A) (x : S.carrier) : (⟨f⟩ : RzPred S) x = f x := by rfl

/-- Pointwise extensionality of realizability predicates on `S`. -/
theorem ext_apply {φ ψ : RzPred S} (h : ∀ x : S.carrier, φ x = ψ x) : φ = ψ :=
  RzPred.ext (funext h)

/-- Canonical equivalence between `RzPred S` and families `S.carrier → Set A`. -/
@[expose] def equivFun (S : Assembly.{u, v} A) : RzPred S ≃ (S.carrier → Set A) :=
  ⟨RzPred.toFun, RzPred.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equivFun_apply (φ : RzPred S) : equivFun S φ = φ := by rfl

@[simp, grind =] lemma equivFun_symm_apply (f : S.carrier → Set A) :
    (equivFun S).symm f = ⟨f⟩ := by rfl

/-- Relative entailment $\varphi \vdash_{A', S} \psi$ between realizability predicates on `S`. -/
def Entails (A' : ElementarySubPCA A) {S : Assembly.{u, v} A} (φ ψ : RzPred S) : Prop :=
  ∃ r ∈ A', ∀ (x : S.carrier) (s : A), S.Realizes s x → ∀ t ∈ φ x, ∃ w ∈ papp₂ r s t, w ∈ ψ x

lemma entails_def (A' : ElementarySubPCA A) (φ ψ : RzPred S) : Entails A' φ ψ =
    (∃ r ∈ A', ∀ (x : S.carrier) (s : A), S.Realizes s x →
      ∀ t ∈ φ x, ∃ w ∈ papp₂ r s t, w ∈ ψ x) := by rfl

@[simp, grind =] lemma entails_iff {φ ψ : RzPred S} : Entails A' φ ψ ↔
    ∃ r ∈ A', ∀ (x : S.carrier) (s : A), S.Realizes s x →
      ∀ t ∈ φ x, ∃ w ∈ papp₂ r s t, w ∈ ψ x := by rfl

/-- Reflexivity of relative predicate entailment, witnessed by `falseComb ∈ A'`. -/
theorem Entails.refl (A' : ElementarySubPCA A) (φ : RzPred S) : Entails A' φ φ :=
  ⟨falseComb, falseComb_mem A', fun _ _ _ t ht ↦ ⟨t, by simp, ht⟩⟩

/-- Transitivity of relative predicate entailment on `RzPred S`. -/
theorem Entails.trans {φ ψ χ : RzPred S} (h₁ : Entails A' φ ψ) (h₂ : Entails A' ψ χ) :
    Entails A' φ χ := by
  rcases h₁ with ⟨r₁, hr₁, hφψ⟩; rcases h₂ with ⟨r₂, hr₂, hψχ⟩
  let term : PCATerm A 2 :=
    .app (.app (.const r₂) (.var 0)) (.app (.app (.const r₁) (.var 0)) (.var 1))
  refine ⟨abst₂ term, abst₂_mem ⟨⟨hr₂, trivial⟩, ⟨hr₁, trivial⟩, trivial⟩, fun x s hs t ht ↦ ?_⟩
  obtain ⟨u, hu, huψ⟩ := hφψ x s hs t ht; obtain ⟨w, hw, hwχ⟩ := hψχ x s hs u huψ
  exact ⟨w, mem_papp₂_abst₂ (mem_eval_app₂ (Part.mem_some r₂) (Part.mem_some s)
    (mem_eval_app₂ (Part.mem_some r₁) (Part.mem_some s) (Part.mem_some t) hu) hw), hwχ⟩

/-- Monotonicity of relative predicate entailment along `A₁' ≤ A₂'`. -/
theorem Entails.mono_subPCA {A₁' A₂' : ElementarySubPCA A} (hA : A₁' ≤ A₂')
    {φ ψ : RzPred S} (h : Entails A₁' φ ψ) : Entails A₂' φ ψ := by
  rcases h with ⟨r, hr, hφψ⟩; exact ⟨r, hA hr, hφψ⟩

/-- Pointwise nonemptiness transfer along `Entails A' φ ψ`. -/
theorem Entails.nonempty {φ ψ : RzPred S} (h : Entails A' φ ψ) {x : S.carrier}
    (hx : (φ x).Nonempty) : (ψ x).Nonempty := by
  rcases h with ⟨r, _, hr⟩; rcases S.exists_realizer x with ⟨s, hs⟩
  rcases hx with ⟨t, ht⟩; rcases hr x s hs t ht with ⟨w, _, hw⟩; exact ⟨w, hw⟩

/-- Mutual relative entailment $\varphi \dashv\vdash_{A', S} \psi$ on `RzPred S`. -/
def RzEquiv (A' : ElementarySubPCA A) {S : Assembly.{u, v} A} (φ ψ : RzPred S) : Prop :=
  φ.Entails A' ψ ∧ ψ.Entails A' φ

lemma rzEquiv_def (A' : ElementarySubPCA A) (φ ψ : RzPred S) :
    RzEquiv A' φ ψ = (φ.Entails A' ψ ∧ ψ.Entails A' φ) := by rfl

@[simp, grind =] lemma rzEquiv_iff {φ ψ : RzPred S} :
    RzEquiv A' φ ψ ↔ φ.Entails A' ψ ∧ ψ.Entails A' φ := by rfl

/-- Reflexivity of `RzEquiv`. -/
theorem RzEquiv.refl (A' : ElementarySubPCA A) (φ : RzPred S) : RzEquiv A' φ φ :=
  ⟨Entails.refl A' φ, Entails.refl A' φ⟩

/-- Symmetry of `RzEquiv`. -/
theorem RzEquiv.symm {φ ψ : RzPred S} (h : RzEquiv A' φ ψ) : RzEquiv A' ψ φ :=
  ⟨(rzEquiv_iff.mp h).2, (rzEquiv_iff.mp h).1⟩

/-- Transitivity of `RzEquiv`. -/
theorem RzEquiv.trans {φ ψ χ : RzPred S} (h₁ : RzEquiv A' φ ψ) (h₂ : RzEquiv A' ψ χ) :
    RzEquiv A' φ χ := ⟨(rzEquiv_iff.mp h₁).1.trans (rzEquiv_iff.mp h₂).1,
      (rzEquiv_iff.mp h₂).2.trans (rzEquiv_iff.mp h₁).2⟩

/-- Monotonicity of `RzEquiv` in the elementary sub-PCA `A'`. -/
theorem RzEquiv.mono_subPCA {A₁' A₂' : ElementarySubPCA A} (hA : A₁' ≤ A₂')
    {φ ψ : RzPred S} (h : RzEquiv A₁' φ ψ) : RzEquiv A₂' φ ψ :=
  ⟨(rzEquiv_iff.mp h).1.mono_subPCA hA, (rzEquiv_iff.mp h).2.mono_subPCA hA⟩

/-- Falsity predicate $\bot_S(x) = \emptyset$ on an assembly `S`. -/
def bot (S : Assembly.{u, v} A) : RzPred S := ⟨fun _ ↦ ∅⟩

lemma bot_def (S : Assembly.{u, v} A) : bot S = ⟨fun _ ↦ ∅⟩ := by rfl

@[simp, grind =] lemma bot_apply (x : S.carrier) : bot S x = ∅ := by rfl

/-- Truth predicate $\top_S(x) = A$ on an assembly `S`. -/
def top (S : Assembly.{u, v} A) : RzPred S := ⟨fun _ ↦ Set.univ⟩

lemma top_def (S : Assembly.{u, v} A) : top S = ⟨fun _ ↦ Set.univ⟩ := by rfl

@[simp, grind =] lemma top_apply (x : S.carrier) : top S x = Set.univ := by rfl

/-- Conjunction $(\varphi \wedge \psi)(x)$ of realizability predicates on `S`. -/
def andPred (φ ψ : RzPred S) : RzPred S :=
  ⟨fun x ↦ {r : A | (∃ u ∈ papp fstComb r, u ∈ φ x) ∧ (∃ v ∈ papp sndComb r, v ∈ ψ x)}⟩

lemma andPred_def (φ ψ : RzPred S) : andPred φ ψ =
    ⟨fun x ↦ {r : A | (∃ u ∈ papp fstComb r, u ∈ φ x) ∧ (∃ v ∈ papp sndComb r, v ∈ ψ x)}⟩ := by rfl

@[simp, grind =] lemma mem_andPred_iff {φ ψ : RzPred S} {x : S.carrier} {r : A} :
    r ∈ andPred φ ψ x ↔
      (∃ u ∈ papp fstComb r, u ∈ φ x) ∧ (∃ v ∈ papp sndComb r, v ∈ ψ x) := by rfl

/-- Pairing `pair u v` realizes `(andPred φ ψ) x` whenever `u ∈ φ x` and `v ∈ ψ x`. -/
theorem pair_mem_andPred {φ ψ : RzPred S} {x : S.carrier} {u v : A}
    (hu : u ∈ φ x) (hv : v ∈ ψ x) : pair u v ∈ andPred φ ψ x :=
  ⟨⟨u, by simp, hu⟩, ⟨v, by simp, hv⟩⟩

/-- Disjunction $(\varphi \vee \psi)(x)$ of realizability predicates on `S`. -/
def orPred (φ ψ : RzPred S) : RzPred S := ⟨fun x ↦ {r : A |
  (papp fstComb r = Part.some (numeral 0) ∧ ∃ u ∈ papp sndComb r, u ∈ φ x) ∨
    (papp fstComb r = Part.some (numeral 1) ∧ ∃ v ∈ papp sndComb r, v ∈ ψ x)}⟩

lemma orPred_def (φ ψ : RzPred S) : orPred φ ψ = ⟨fun x ↦ {r : A |
    (papp fstComb r = Part.some (numeral 0) ∧ ∃ u ∈ papp sndComb r, u ∈ φ x) ∨
      (papp fstComb r = Part.some (numeral 1) ∧ ∃ v ∈ papp sndComb r, v ∈ ψ x)}⟩ := by rfl

@[simp, grind =] lemma mem_orPred_iff {φ ψ : RzPred S} {x : S.carrier} {r : A} :
    r ∈ orPred φ ψ x ↔
      (papp fstComb r = Part.some (numeral 0) ∧ ∃ u ∈ papp sndComb r, u ∈ φ x) ∨
        (papp fstComb r = Part.some (numeral 1) ∧ ∃ v ∈ papp sndComb r, v ∈ ψ x) := by rfl

/-- Left tagged pair `pair (numeral 0) u` realizes `(orPred φ ψ) x` when `u ∈ φ x`. -/
theorem pair_zero_mem_orPred (ψ : RzPred S) {φ : RzPred S} {x : S.carrier} {u : A}
    (hu : u ∈ φ x) : pair (numeral 0) u ∈ orPred φ ψ x :=
  Or.inl ⟨papp_fstComb_pair _ _, u, by simp, hu⟩

/-- Right tagged pair `pair (numeral 1) v` realizes `(orPred φ ψ) x` when `v ∈ ψ x`. -/
theorem pair_one_mem_orPred (φ : RzPred S) {ψ : RzPred S} {x : S.carrier} {v : A}
    (hv : v ∈ ψ x) : pair (numeral 1) v ∈ orPred φ ψ x :=
  Or.inr ⟨papp_fstComb_pair _ _, v, by simp, hv⟩

/-- Pointwise Heyting implication $(\varphi \to \psi)(x) = \varphi(x) \Rightarrow \psi(x)$. -/
def impPred (φ ψ : RzPred S) : RzPred S := ⟨fun x ↦ rzTruthImp (φ x) (ψ x)⟩

lemma impPred_def (φ ψ : RzPred S) : impPred φ ψ = ⟨fun x ↦ rzTruthImp (φ x) (ψ x)⟩ := by rfl

lemma impPred_apply (φ ψ : RzPred S) (x : S.carrier) :
    impPred φ ψ x = rzTruthImp (φ x) (ψ x) := by rfl

@[simp, grind =] lemma mem_impPred_iff {φ ψ : RzPred S} {x : S.carrier} {r : A} :
    r ∈ impPred φ ψ x ↔ ∀ s ∈ φ x, ∃ w ∈ papp r s, w ∈ ψ x := by rfl

/-- Negation predicate $\lnot \varphi = (\varphi \to \bot_S)$ on `RzPred S`. -/
def notPred (φ : RzPred S) : RzPred S := impPred φ (bot S)

lemma notPred_def (φ : RzPred S) : notPred φ = impPred φ (bot S) := by rfl

/-- An element `r : A` realizes `(notPred φ) x` if and only if `φ x = ∅`. -/
@[simp, grind =] theorem mem_notPred_iff {φ : RzPred S} {x : S.carrier} {r : A} :
    r ∈ notPred φ x ↔ φ x = ∅ := by
  simp only [notPred_def, mem_impPred_iff, bot_apply, Set.mem_empty_iff_false, and_false,
    exists_false, Set.eq_empty_iff_forall_notMem]

/-- Equivalent nonemptiness form: `r ∈ notPred φ x ↔ ¬ (φ x).Nonempty`. -/
theorem mem_notPred_iff_not_nonempty {φ : RzPred S} {x : S.carrier} {r : A} :
    r ∈ notPred φ x ↔ ¬ (φ x).Nonempty := by rw [mem_notPred_iff, Set.not_nonempty_iff_eq_empty]

/-- Double-negation predicate $\lnot\lnot \varphi = \lnot(\lnot \varphi)$ on `RzPred S`. -/
def notNotPred (φ : RzPred S) : RzPred S := notPred (notPred φ)

lemma notNotPred_def (φ : RzPred S) : notNotPred φ = notPred (notPred φ) := by rfl

/-- An element `r : A` realizes `(notNotPred φ) x` if and only if `(φ x).Nonempty`. -/
@[simp, grind =] theorem mem_notNotPred_iff {φ : RzPred S} {x : S.carrier} {r : A} :
    r ∈ notNotPred φ x ↔ (φ x).Nonempty := by
  rw [notNotPred_def, mem_notPred_iff, Set.eq_empty_iff_forall_notMem]; simp only [mem_notPred_iff]
  refine ⟨fun h ↦ Set.ne_empty_iff_nonempty.mp (h kComb), fun ⟨u, hu⟩ _ hφ ↦ ?_⟩
  rw [hφ] at hu; exact hu

/-- Ex falso quodlibet: `bot S` entails every predicate `φ` on `S`. -/
theorem bot_entails (A' : ElementarySubPCA A) (φ : RzPred S) : Entails A' (bot S) φ :=
  ⟨falseComb, falseComb_mem A', fun _ _ _ _ ht ↦ False.elim ht⟩

/-- Every predicate `φ` on `S` entails `top S`. -/
theorem entails_top (A' : ElementarySubPCA A) (φ : RzPred S) : Entails A' φ (top S) :=
  ⟨falseComb, falseComb_mem A', fun _ _ _ t _ ↦ ⟨t, by simp, trivial⟩⟩

/-- Left conjunction elimination `andPred φ ψ ⊢ φ`. -/
theorem andPred_entails_left (A' : ElementarySubPCA A) (φ ψ : RzPred S) :
    Entails A' (andPred φ ψ) φ :=
  ⟨abst₂ (.app (.const fstComb) (.var 1)), abst₂_mem ⟨fstComb_mem A', trivial⟩,
    fun _ _ _ _ ⟨⟨u, hu, huφ⟩, _⟩ ↦
      ⟨u, mem_papp₂_abst₂ (mem_eval_app (Part.mem_some _) (Part.mem_some _) hu), huφ⟩⟩

/-- Right conjunction elimination `andPred φ ψ ⊢ ψ`. -/
theorem andPred_entails_right (A' : ElementarySubPCA A) (φ ψ : RzPred S) :
    Entails A' (andPred φ ψ) ψ :=
  ⟨abst₂ (.app (.const sndComb) (.var 1)), abst₂_mem ⟨sndComb_mem A', trivial⟩,
    fun _ _ _ _ ⟨_, ⟨v, hv, hvψ⟩⟩ ↦
      ⟨v, mem_papp₂_abst₂ (mem_eval_app (Part.mem_some _) (Part.mem_some _) hv), hvψ⟩⟩

/-- Conjunction introduction: `χ ⊢ φ` and `χ ⊢ ψ` imply `χ ⊢ andPred φ ψ`. -/
theorem entails_andPred {φ ψ χ : RzPred S} (h₁ : Entails A' χ φ) (h₂ : Entails A' χ ψ) :
    Entails A' χ (andPred φ ψ) := by
  rcases h₁ with ⟨r₁, hr₁, hχφ⟩; rcases h₂ with ⟨r₂, hr₂, hχψ⟩
  let term : PCATerm A 2 := .app (.app (.const pairComb) (.app (.app (.const r₁) (.var 0))
    (.var 1))) (.app (.app (.const r₂) (.var 0)) (.var 1))
  refine ⟨abst₂ term, abst₂_mem ⟨⟨pairComb_mem A', ⟨hr₁, trivial⟩, trivial⟩, ⟨hr₂, trivial⟩,
    trivial⟩, fun x s hs t ht ↦ ?_⟩
  obtain ⟨u, hu, huφ⟩ := hχφ x s hs t ht; obtain ⟨v, hv, hvψ⟩ := hχψ x s hs t ht
  exact ⟨pair u v, mem_papp₂_abst₂ (mem_eval_pair
    (mem_eval_app₂ (Part.mem_some r₁) (Part.mem_some s) (Part.mem_some t) hu)
    (mem_eval_app₂ (Part.mem_some r₂) (Part.mem_some s) (Part.mem_some t) hv)),
    pair_mem_andPred huφ hvψ⟩

/-- Left disjunction introduction `φ ⊢ orPred φ ψ`. -/
theorem entails_orPred_left (A' : ElementarySubPCA A) (φ ψ : RzPred S) :
    Entails A' φ (orPred φ ψ) :=
  ⟨abst₂ (.app (.app (.const pairComb) (.const (numeral 0))) (.var 1)),
    abst₂_mem ⟨⟨pairComb_mem A', numeral_mem A' 0⟩, trivial⟩, fun _ _ _ t ht ↦
      ⟨pair (numeral 0) t, mem_papp₂_abst₂ (mem_eval_pair (Part.mem_some _) (Part.mem_some t)),
        pair_zero_mem_orPred ψ ht⟩⟩

/-- Right disjunction introduction `ψ ⊢ orPred φ ψ`. -/
theorem entails_orPred_right (A' : ElementarySubPCA A) (φ ψ : RzPred S) :
    Entails A' ψ (orPred φ ψ) :=
  ⟨abst₂ (.app (.app (.const pairComb) (.const (numeral 1))) (.var 1)),
    abst₂_mem ⟨⟨pairComb_mem A', numeral_mem A' 1⟩, trivial⟩, fun _ _ _ t ht ↦
      ⟨pair (numeral 1) t, mem_papp₂_abst₂ (mem_eval_pair (Part.mem_some _) (Part.mem_some t)),
        pair_one_mem_orPred φ ht⟩⟩

private def orBranchThunk (r : A) : PCATerm A 2 :=
  (PCATerm.app (.app (.const r) (.var (0 : Fin 2).castSucc))
    (.app (.const sndComb) (.var (1 : Fin 2).castSucc)) : PCATerm A 3).abstractLast

private lemma orBranchThunk_constsIn {r : A} (hr : r ∈ A') : (orBranchThunk r).ConstsIn A' :=
  PCATerm.constsIn_abstractLast ⟨⟨hr, trivial⟩, sndComb_mem A', trivial⟩

private lemma mem_papp_orBranchThunk {r s t a w : A}
    (ha : a ∈ papp sndComb t) (hw : w ∈ papp₂ r s a) :
    ∃ th ∈ (orBranchThunk r).eval ![s, t], w ∈ papp th iComb := by
  let u : PCATerm A 3 := .app (.app (.const r) (.var (0 : Fin 2).castSucc))
    (.app (.const sndComb) (.var (1 : Fin 2).castSucc))
  obtain ⟨th, hth⟩ := Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast u ![s, t])
  refine ⟨th, hth, ?_⟩
  have hev : w ∈ u.eval (Fin.snoc ![s, t] iComb) := by
    refine mem_eval_app₂ (Part.mem_some r) ?_ (mem_eval_app (Part.mem_some sndComb) ?_ ha) hw
    · simp only [PCATerm.eval_var, Fin.snoc_castSucc, Matrix.cons_val_zero, Part.mem_some_iff]
    · simp only [PCATerm.eval_var, Fin.snoc_castSucc, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Part.mem_some_iff]
  have hm := PCATerm.mem_eval_abstractLast_papp hev
  rwa [Part.eq_some_iff.mpr hth, Part.bind_some] at hm

private lemma mem_papp₂_branchZero_orPred {tF tG : PCATerm A 2} {s t m thF thG w : A}
    (hm : papp fstComb t = Part.some m) (hF : thF ∈ tF.eval ![s, t]) (hG : thG ∈ tG.eval ![s, t])
    (hw : w ∈ papp₃ branchZeroComb m thF thG) :
    w ∈ papp₂ (abst₂ (.app (.app (.app (.const branchZeroComb)
      (.app (.const fstComb) (.var 1))) tF) tG)) s t := by
  rcases mem_papp₃_iff.mp hw with ⟨u₂, hu₂, hwu⟩
  refine mem_papp₂_abst₂ (mem_eval_app (mem_eval_app₂ (Part.mem_some _) ?_ hF hu₂) hG hwu)
  exact mem_eval_app (Part.mem_some fstComb) (Part.mem_some t) (Part.eq_some_iff.mp hm)

/-- Unconditional disjunction elimination `orPred φ ψ ⊢ χ` over any PCA `A`. -/
theorem orPred_entails {φ ψ χ : RzPred S} (h₁ : Entails A' φ χ) (h₂ : Entails A' ψ χ) :
    Entails A' (orPred φ ψ) χ := by
  rcases h₁ with ⟨r₁, hr₁, hφχ⟩; rcases h₂ with ⟨r₂, hr₂, hψχ⟩
  let tF := orBranchThunk r₁; let tG := orBranchThunk r₂
  refine ⟨abst₂ (.app (.app (.app (.const branchZeroComb)
      (.app (.const fstComb) (.var 1))) tF) tG),
    abst₂_mem ⟨⟨⟨branchZeroComb_mem A', fstComb_mem A', trivial⟩,
      orBranchThunk_constsIn hr₁⟩, orBranchThunk_constsIn hr₂⟩, fun x s hs t ht ↦ ?_⟩
  rcases ht with ⟨hm, a, ha, haφ⟩ | ⟨hm, b, hb, hbψ⟩
  · obtain ⟨w, hw, hwχ⟩ := hφχ x s hs a haφ; obtain ⟨thF, hF, hwF⟩ := mem_papp_orBranchThunk ha hw
    obtain ⟨thG, hG⟩ := Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast _ ![s, t])
    exact ⟨w, mem_papp₂_branchZero_orPred hm hF hG (mem_papp₃_branchZeroComb_zero hwF), hwχ⟩
  · obtain ⟨w, hw, hwχ⟩ := hψχ x s hs b hbψ; obtain ⟨thG, hG, hwG⟩ := mem_papp_orBranchThunk hb hw
    obtain ⟨thF, hF⟩ := Part.dom_iff_mem.mp (PCATerm.dom_eval_abstractLast _ ![s, t])
    exact ⟨w, mem_papp₂_branchZero_orPred hm hF hG
      (mem_papp₃_branchZeroComb_succ (n := 0) hwG), hwχ⟩

/-- Heyting residuation on `RzPred S`: `andPred χ φ ⊢ ψ` holds iff `χ ⊢ impPred φ ψ`. -/
theorem andPred_entails_iff_entails_impPred {χ φ ψ : RzPred S} :
    Entails A' (andPred χ φ) ψ ↔ Entails A' χ (impPred φ ψ) := by
  refine ⟨fun ⟨r, hr, h⟩ ↦ ?_, fun ⟨r, hr, h⟩ ↦ ?_⟩
  · let tImp : PCATerm A 3 :=
      .app (.app (.const r) (.var 0)) (.app (.app (.const pairComb) (.var 1)) (.var 2))
    refine ⟨abst₃ tImp, abst₃_mem ⟨⟨hr, trivial⟩, ⟨pairComb_mem A', trivial⟩, trivial⟩,
      fun x s hs t ht ↦ ⟨abst₃App₂ tImp s t, by simp, fun u hu ↦ ?_⟩⟩
    obtain ⟨w, hw, hwψ⟩ := h x s hs (pair t u) (pair_mem_andPred ht hu)
    exact ⟨w, mem_papp_abst₃App₂ (mem_eval_app₂ (Part.mem_some r) (Part.mem_some s)
      (mem_eval_pair (Part.mem_some t) (Part.mem_some u)) hw), hwψ⟩
  · let tEv : PCATerm A 2 := .app (.app (.app (.const r) (.var 0))
      (.app (.const fstComb) (.var 1))) (.app (.const sndComb) (.var 1))
    refine ⟨abst₂ tEv, abst₂_mem ⟨⟨⟨hr, trivial⟩, fstComb_mem A', trivial⟩, sndComb_mem A',
      trivial⟩, fun x s hs p ⟨⟨t, ht, htχ⟩, ⟨u, hu, huφ⟩⟩ ↦ ?_⟩
    obtain ⟨q, hq, hqimp⟩ := h x s hs t htχ; obtain ⟨w, hw, hwψ⟩ := hqimp u huφ
    exact ⟨w, mem_papp₂_abst₂ (mem_eval_app (mem_eval_app₂ (Part.mem_some r) (Part.mem_some s)
      (mem_eval_app (Part.mem_some fstComb) (Part.mem_some p) ht) hq)
      (mem_eval_app (Part.mem_some sndComb) (Part.mem_some p) hu) hw), hwψ⟩

/-- Modus ponens `andPred (impPred φ ψ) φ ⊢ ψ` on `RzPred S`. -/
theorem impPred_andPred_entails (A' : ElementarySubPCA A) (φ ψ : RzPred S) :
    Entails A' (andPred (impPred φ ψ) φ) ψ :=
  andPred_entails_iff_entails_impPred.mpr (Entails.refl A' _)

/-- Double-negation introduction `φ ⊢ notNotPred φ` on `RzPred S`. -/
theorem entails_notNotPred (A' : ElementarySubPCA A) (φ : RzPred S) :
    Entails A' φ (notNotPred φ) :=
  ⟨falseComb, falseComb_mem A', fun _ _ _ t ht ↦ ⟨t, by simp, mem_notNotPred_iff.mpr ⟨t, ht⟩⟩⟩

/-- Monotonicity of `andPred` in both arguments with respect to `Entails A'`. -/
theorem andPred_mono {φ₁ φ₂ ψ₁ ψ₂ : RzPred S} (hφ : Entails A' φ₁ φ₂) (hψ : Entails A' ψ₁ ψ₂) :
    Entails A' (andPred φ₁ ψ₁) (andPred φ₂ ψ₂) :=
  entails_andPred ((andPred_entails_left A' φ₁ ψ₁).trans hφ)
    ((andPred_entails_right A' φ₁ ψ₁).trans hψ)

/-- Monotonicity of `orPred` in both arguments with respect to `Entails A'`. -/
theorem orPred_mono {φ₁ φ₂ ψ₁ ψ₂ : RzPred S} (hφ : Entails A' φ₁ φ₂) (hψ : Entails A' ψ₁ ψ₂) :
    Entails A' (orPred φ₁ ψ₁) (orPred φ₂ ψ₂) :=
  orPred_entails (hφ.trans (entails_orPred_left A' φ₂ ψ₂))
    (hψ.trans (entails_orPred_right A' φ₂ ψ₂))

/-- Contravariant-covariant monotonicity of `impPred` with respect to `Entails A'`. -/
theorem impPred_mono {φ₁ φ₂ ψ₁ ψ₂ : RzPred S} (hφ : Entails A' φ₂ φ₁) (hψ : Entails A' ψ₁ ψ₂) :
    Entails A' (impPred φ₁ ψ₁) (impPred φ₂ ψ₂) :=
  andPred_entails_iff_entails_impPred.mp <|
    ((andPred_mono (Entails.refl A' _) hφ).trans (impPred_andPred_entails A' φ₁ ψ₁)).trans hψ
end CoreAndConnectives

section QuantifiersAndEquality
variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {S : Assembly.{u, v} A} {T : Assembly.{u, w} A} {U : Assembly.{u, z} A}

/-- Reindexing (substitution) `(g^* ψ)(x) = ψ(g x)` along `g : S.carrier → T.carrier`. -/
def reindex (g : S.carrier → T.carrier) (ψ : RzPred T) : RzPred S := ⟨fun x ↦ ψ (g x)⟩

lemma reindex_def (g : S.carrier → T.carrier) (ψ : RzPred T) :
    ψ.reindex g = ⟨fun x ↦ ψ (g x)⟩ := by rfl

@[simp, grind =] lemma reindex_apply (g : S.carrier → T.carrier) (ψ : RzPred T) (x : S.carrier) :
    ψ.reindex g x = ψ (g x) := by rfl

@[simp] lemma reindex_id (φ : RzPred S) : φ.reindex _root_.id = φ := by rfl

lemma reindex_comp (f : S.carrier → T.carrier) (g : T.carrier → U.carrier) (χ : RzPred U) :
    χ.reindex (g ∘ f) = (χ.reindex g).reindex f := by rfl

@[simp] lemma bot_reindex (g : S.carrier → T.carrier) : (bot T).reindex g = bot S := by rfl

@[simp] lemma top_reindex (g : S.carrier → T.carrier) : (top T).reindex g = top S := by rfl

@[simp] lemma andPred_reindex (g : S.carrier → T.carrier) (φ ψ : RzPred T) :
    (φ.andPred ψ).reindex g = (φ.reindex g).andPred (ψ.reindex g) := by rfl

@[simp] lemma orPred_reindex (g : S.carrier → T.carrier) (φ ψ : RzPred T) :
    (φ.orPred ψ).reindex g = (φ.reindex g).orPred (ψ.reindex g) := by rfl

@[simp] lemma impPred_reindex (g : S.carrier → T.carrier) (φ ψ : RzPred T) :
    (φ.impPred ψ).reindex g = (φ.reindex g).impPred (ψ.reindex g) := by rfl

@[simp] lemma notPred_reindex (g : S.carrier → T.carrier) (φ : RzPred T) :
    φ.notPred.reindex g = (φ.reindex g).notPred := by rfl

@[simp] lemma notNotPred_reindex (g : S.carrier → T.carrier) (φ : RzPred T) :
    φ.notNotPred.reindex g = (φ.reindex g).notNotPred := by rfl

/-- Substitution along a tracked morphism `f : AssemblyHom A' S T` preserves relative entailment. -/
theorem Entails.reindex_hom (f : AssemblyHom A' S T) {φ ψ : RzPred T} (h : Entails A' φ ψ) :
    Entails A' (φ.reindex f) (ψ.reindex f) := by
  rcases h with ⟨r, hr, hφψ⟩
  let term : PCATerm A 2 := .app (.app (.const r) (.app (.const f.tracker) (.var 0))) (.var 1)
  refine ⟨abst₂ term, abst₂_mem ⟨⟨hr, f.tracker_mem, trivial⟩, trivial⟩, fun x s hs t ht ↦ ?_⟩
  obtain ⟨s', hs', hfs'⟩ := f.tracker_realizes hs; obtain ⟨w, hw, hwψ⟩ := hφψ (f x) s' hfs' t ht
  exact ⟨w, mem_papp₂_abst₂ (mem_eval_app₂ (Part.mem_some r)
    (mem_eval_app (Part.mem_some f.tracker) (Part.mem_some s) hs') (Part.mem_some t) hw), hwψ⟩

/-- Binary universal quantification $\forall_S \rho$ along `Prod.snd : (S.prodAsm T) → T`. -/
def forallPred (ρ : RzPred (S.prodAsm T)) : RzPred T := ⟨fun y ↦ {r : A |
  ∀ (s t : A) (x : S.carrier), S.Realizes s x → T.Realizes t y → ∃ w ∈ papp₂ r s t, w ∈ ρ (x, y)}⟩

lemma forallPred_def (ρ : RzPred (S.prodAsm T)) : forallPred ρ = ⟨fun y ↦ {r : A |
  ∀ (s t : A) (x : S.carrier),
    S.Realizes s x → T.Realizes t y → ∃ w ∈ papp₂ r s t, w ∈ ρ (x, y)}⟩ := by rfl

@[simp, grind =] lemma mem_forallPred_iff {ρ : RzPred (S.prodAsm T)} {y : T.carrier} {r : A} :
    r ∈ forallPred ρ y ↔ ∀ (s t : A) (x : S.carrier),
      S.Realizes s x → T.Realizes t y → ∃ w ∈ papp₂ r s t, w ∈ ρ (x, y) := by rfl

/-- Binary existential quantification $\exists_S \rho$ along `Prod.snd : (S.prodAsm T) → T`. -/
def existsPred (ρ : RzPred (S.prodAsm T)) : RzPred T := ⟨fun y ↦ {r : A |
  ∀ t : A, T.Realizes t y → ∃ u ∈ papp r t, ∃ x : S.carrier,
    (∃ v₁ ∈ papp fstComb u, S.Realizes v₁ x) ∧ (∃ v₂ ∈ papp sndComb u, v₂ ∈ ρ (x, y))}⟩

lemma existsPred_def (ρ : RzPred (S.prodAsm T)) : existsPred ρ = ⟨fun y ↦ {r : A |
  ∀ t : A, T.Realizes t y → ∃ u ∈ papp r t, ∃ x : S.carrier,
    (∃ v₁ ∈ papp fstComb u, S.Realizes v₁ x) ∧ (∃ v₂ ∈ papp sndComb u, v₂ ∈ ρ (x, y))}⟩ := by rfl

@[simp, grind =] lemma mem_existsPred_iff {ρ : RzPred (S.prodAsm T)} {y : T.carrier} {r : A} :
    r ∈ existsPred ρ y ↔ ∀ t : A, T.Realizes t y → ∃ u ∈ papp r t, ∃ x : S.carrier,
      (∃ v₁ ∈ papp fstComb u, S.Realizes v₁ x) ∧ (∃ v₂ ∈ papp sndComb u, v₂ ∈ ρ (x, y)) := by rfl

/-- Lawvere right adjunction `Entails A' ψ (forallPred ρ) ↔ Entails A' (ψ.reindex Prod.snd) ρ`. -/
theorem entails_forallPred_iff {ψ : RzPred T} {ρ : RzPred (S.prodAsm T)} :
    Entails A' ψ (forallPred ρ) ↔ Entails A' (ψ.reindex Prod.snd) ρ := by
  refine ⟨fun ⟨r, hr, h⟩ ↦ ?_, fun ⟨r, hr, h⟩ ↦ ?_⟩
  · let tSnd : PCATerm A 2 := .app (.const sndComb) (.var 0)
    let tFst : PCATerm A 2 := .app (.const fstComb) (.var 0)
    let term : PCATerm A 2 := .app (.app (.app (.app (.const r) tSnd) (.var 1)) tFst) tSnd
    refine ⟨abst₂ term, abst₂_mem ⟨⟨⟨⟨hr, sndComb_mem A', trivial⟩, trivial⟩, fstComb_mem A',
      trivial⟩, sndComb_mem A', trivial⟩, fun ⟨x, y⟩ p hp u hu ↦ ?_⟩
    rcases Assembly.realizes_prodAsm_iff.mp hp with ⟨⟨s, hs, hsx⟩, ⟨t, ht, hty⟩⟩
    obtain ⟨q, hq, hqall⟩ := h y t hty u hu; obtain ⟨w, hw, hwρ⟩ := hqall s t x hsx hty
    have ht_ev : t ∈ tSnd.eval ![p, u] := mem_eval_app (Part.mem_some _) (Part.mem_some p) ht
    have hs_ev : s ∈ tFst.eval ![p, u] := mem_eval_app (Part.mem_some _) (Part.mem_some p) hs
    exact ⟨w, mem_papp₂_abst₂ (mem_eval_app₂
      (mem_eval_app₂ (Part.mem_some r) ht_ev (Part.mem_some u) hq) hs_ev ht_ev hw), hwρ⟩
  · let inner : PCATerm A 3 :=
      .app (.app (.const r) (.app (.app (.const pairComb) (.var 1)) (.var 2))) (.var 0)
    have hinner : abst₃ inner ∈ A' :=
      abst₃_mem ⟨⟨hr, ⟨pairComb_mem A', trivial⟩, trivial⟩, trivial⟩
    refine ⟨abst₂ (.app (.const (abst₃ inner)) (.var 1)), abst₂_mem ⟨hinner, trivial⟩,
      fun y _ _ u hu ↦ ⟨abst₃App₁ inner u,
        mem_papp₂_abst₂ (mem_eval_app (Part.mem_some _) (Part.mem_some u) (by simp)),
        fun s' t' x hs' ht' ↦ ?_⟩⟩
    obtain ⟨w, hw, hwρ⟩ := h (x, y) (pair s' t') (Assembly.realizes_prodAsm_pair hs' ht') u hu
    refine ⟨w, ?_, hwρ⟩; rw [papp₂_def, papp_abst₃App₁, Part.bind_some]
    exact mem_papp_abst₃App₂ (mem_eval_app₂ (Part.mem_some r)
      (mem_eval_pair (Part.mem_some s') (Part.mem_some t')) (Part.mem_some u) hw)

/-- Lawvere left adjunction `Entails A' (existsPred ρ) ψ ↔ Entails A' ρ (ψ.reindex Prod.snd)`. -/
theorem existsPred_entails_iff {ρ : RzPred (S.prodAsm T)} {ψ : RzPred T} :
    Entails A' (existsPred ρ) ψ ↔ Entails A' ρ (ψ.reindex Prod.snd) := by
  refine ⟨fun ⟨r, hr, h⟩ ↦ ?_, fun ⟨r, hr, h⟩ ↦ ?_⟩
  · let tQ : PCATerm A 2 :=
      .app (.const kComb) (.app (.app (.const pairComb) (.app (.const fstComb) (.var 0))) (.var 1))
    let term : PCATerm A 2 := .app (.app (.const r) (.app (.const sndComb) (.var 0))) tQ
    refine ⟨abst₂ term, abst₂_mem ⟨⟨hr, sndComb_mem A', trivial⟩, A'.kComb_mem,
      ⟨pairComb_mem A', fstComb_mem A', trivial⟩, trivial⟩, fun ⟨x, y⟩ p hp v hv ↦ ?_⟩
    rcases Assembly.realizes_prodAsm_iff.mp hp with ⟨⟨s, hs, hsx⟩, ⟨t, ht, hty⟩⟩
    have hmem : kApp (pair s v) ∈ existsPred ρ y :=
      mem_existsPred_iff.mpr fun _ _ ↦ ⟨pair s v, by simp, x, ⟨s, by simp, hsx⟩, ⟨v, by simp, hv⟩⟩
    obtain ⟨w, hw, hwψ⟩ := h y t hty (kApp (pair s v)) hmem
    have hq_ev : kApp (pair s v) ∈ tQ.eval ![p, v] := mem_eval_app (Part.mem_some kComb)
      (mem_eval_pair (mem_eval_app (Part.mem_some fstComb) (Part.mem_some p) hs)
        (Part.mem_some v)) (by simp)
    exact ⟨w, mem_papp₂_abst₂ (mem_eval_app₂ (Part.mem_some r)
      (mem_eval_app (Part.mem_some sndComb) (Part.mem_some p) ht) hq_ev hw), hwψ⟩
  · let tU : PCATerm A 2 := .app (.var 1) (.var 0)
    let term : PCATerm A 2 := .app (.app (.const r) (.app (.app (.const pairComb)
      (.app (.const fstComb) tU)) (.var 0))) (.app (.const sndComb) tU)
    refine ⟨abst₂ term, abst₂_mem ⟨⟨hr, ⟨pairComb_mem A', fstComb_mem A', trivial, trivial⟩,
      trivial⟩, sndComb_mem A', trivial, trivial⟩, fun y t hty q hq ↦ ?_⟩
    obtain ⟨u, hu, x, ⟨v₁, hv₁, hv₁x⟩, ⟨v₂, hv₂, hv₂ρ⟩⟩ := mem_existsPred_iff.mp hq t hty
    obtain ⟨w, hw, hwψ⟩ := h (x, y) (pair v₁ t) (Assembly.realizes_prodAsm_pair hv₁x hty) v₂ hv₂ρ
    have hu_ev : u ∈ tU.eval ![t, q] := mem_eval_app (Part.mem_some q) (Part.mem_some t) hu
    exact ⟨w, mem_papp₂_abst₂ (mem_eval_app₂ (Part.mem_some r)
      (mem_eval_pair (mem_eval_app (Part.mem_some fstComb) hu_ev hv₁) (Part.mem_some t))
      (mem_eval_app (Part.mem_some sndComb) hu_ev hv₂) hw), hwψ⟩

/-- Monotonicity of `forallPred` with respect to `Entails A'`. -/
theorem forallPred_mono {ρ₁ ρ₂ : RzPred (S.prodAsm T)} (h : Entails A' ρ₁ ρ₂) :
    Entails A' (forallPred ρ₁) (forallPred ρ₂) :=
  entails_forallPred_iff.mpr ((entails_forallPred_iff.mp (Entails.refl A' _)).trans h)

/-- Monotonicity of `existsPred` with respect to `Entails A'`. -/
theorem existsPred_mono {ρ₁ ρ₂ : RzPred (S.prodAsm T)} (h : Entails A' ρ₁ ρ₂) :
    Entails A' (existsPred ρ₁) (existsPred ρ₂) :=
  existsPred_entails_iff.mpr (h.trans (existsPred_entails_iff.mp (Entails.refl A' _)))

/-- Unary universal truth value $\bigwedge_{x \in S} \varphi(x) \subseteq A$ of `φ : RzPred S`. -/
def forallUnary (φ : RzPred S) : Set A :=
  {r : A | ∀ (s : A) (x : S.carrier), S.Realizes s x → ∃ w ∈ papp r s, w ∈ φ x}

lemma forallUnary_def (φ : RzPred S) : forallUnary φ =
    {r : A | ∀ (s : A) (x : S.carrier), S.Realizes s x → ∃ w ∈ papp r s, w ∈ φ x} := by rfl

@[simp, grind =] lemma mem_forallUnary_iff {φ : RzPred S} {r : A} :
    r ∈ forallUnary φ ↔ ∀ (s : A) (x : S.carrier), S.Realizes s x → ∃ w ∈ papp r s, w ∈ φ x := by
  rfl

/-- Unary existential truth value $\bigvee_{x \in S} \varphi(x) \subseteq A$ of `φ : RzPred S`. -/
def existsUnary (φ : RzPred S) : Set A := {r : A | ∃ x : S.carrier,
  (∃ u ∈ papp fstComb r, S.Realizes u x) ∧ (∃ v ∈ papp sndComb r, v ∈ φ x)}

lemma existsUnary_def (φ : RzPred S) : existsUnary φ = {r : A | ∃ x : S.carrier,
    (∃ u ∈ papp fstComb r, S.Realizes u x) ∧ (∃ v ∈ papp sndComb r, v ∈ φ x)} := by rfl

@[simp, grind =] lemma mem_existsUnary_iff {φ : RzPred S} {r : A} :
    r ∈ existsUnary φ ↔ ∃ x : S.carrier,
      (∃ u ∈ papp fstComb r, S.Realizes u x) ∧ (∃ v ∈ papp sndComb r, v ∈ φ x) := by rfl

/-- Pairing `pair u v` realizes `existsUnary φ` whenever `u` realizes `x` and `v ∈ φ x`. -/
theorem pair_mem_existsUnary {φ : RzPred S} {x : S.carrier} {u v : A}
    (hu : S.Realizes u x) (hv : v ∈ φ x) : pair u v ∈ existsUnary φ :=
  ⟨x, ⟨u, by simp, hu⟩, ⟨v, by simp, hv⟩⟩

/-- Uniform `¬¬`-density of `φ : RzPred S` relative to `A'`: `∃ r ∈ A', r ∈ forallUnary ¬¬φ`. -/
def IsNotNotDense (A' : ElementarySubPCA A) {S : Assembly.{u, v} A} (φ : RzPred S) : Prop :=
  ∃ r ∈ A', r ∈ forallUnary φ.notNotPred

lemma isNotNotDense_def (A' : ElementarySubPCA A) (φ : RzPred S) :
    φ.IsNotNotDense A' = (∃ r ∈ A', r ∈ forallUnary φ.notNotPred) := by rfl

/-- `φ.IsNotNotDense A'` holds iff `(φ x).Nonempty` for every `x : S.carrier`. -/
theorem isNotNotDense_iff_forall_nonempty {φ : RzPred S} :
    φ.IsNotNotDense A' ↔ ∀ x : S.carrier, (φ x).Nonempty := by
  refine ⟨fun ⟨r, _, hr⟩ x ↦ ?_, fun h ↦ ⟨iComb, iComb_mem A', fun s x _ ↦
    ⟨s, by simp, mem_notNotPred_iff.mpr (h x)⟩⟩⟩
  obtain ⟨s, hs⟩ := S.exists_realizer x
  obtain ⟨w, _, hw⟩ := mem_forallUnary_iff.mp hr s x hs; exact mem_notNotPred_iff.mp hw

/-- `φ.IsNotNotDense A'` is equivalent to `Entails A' (top S) φ.notNotPred`. -/
theorem isNotNotDense_iff_entails_top_notNotPred {φ : RzPred S} :
    φ.IsNotNotDense A' ↔ Entails A' (top S) φ.notNotPred := by
  rw [isNotNotDense_iff_forall_nonempty]
  refine ⟨fun h ↦ ⟨falseComb, falseComb_mem A', fun x _ _ t _ ↦
    ⟨t, by simp, mem_notNotPred_iff.mpr (h x)⟩⟩, fun h x ↦ ?_⟩
  obtain ⟨w, hw⟩ := h.nonempty (x := x) ⟨kComb, trivial⟩; exact mem_notNotPred_iff.mp hw

/-- Equality predicate $\mathrm{Eq}_S(x, y) = \{r \in A \mid x = y\}$ on `S.prodAsm S`. -/
def eqPred (S : Assembly.{u, v} A) : RzPred (S.prodAsm S) := ⟨fun xy ↦ {_r : A | xy.1 = xy.2}⟩

lemma eqPred_def (S : Assembly.{u, v} A) : eqPred S = ⟨fun xy ↦ {_r : A | xy.1 = xy.2}⟩ := by rfl

@[simp, grind =] lemma mem_eqPred_iff {xy : S.carrier × S.carrier} {r : A} :
    r ∈ eqPred S xy ↔ xy.1 = xy.2 := by rfl

/-- Diagonal reflexivity of `eqPred S`: `top S ⊢ (eqPred S).reindex (fun x ↦ (x, x))`. -/
theorem entails_eqPred_refl (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) :
    Entails A' (top S) ((eqPred S).reindex fun x ↦ (x, x)) :=
  ⟨falseComb, falseComb_mem A', fun _ _ _ t _ ↦ ⟨t, by simp, by rfl⟩⟩

/-- Leibniz substitution `andPred (eqPred S) (φ.reindex Prod.fst) ⊢ φ.reindex Prod.snd`. -/
theorem andPred_eqPred_entails (A' : ElementarySubPCA A) (φ : RzPred S) :
    Entails A' ((eqPred S).andPred (φ.reindex Prod.fst)) (φ.reindex Prod.snd) := by
  refine ⟨abst₂ (.app (.const sndComb) (.var 1)), abst₂_mem ⟨sndComb_mem A', trivial⟩,
    fun xy _ _ t ht ↦ ?_⟩
  rcases mem_andPred_iff.mp ht with ⟨⟨_, _, hxy⟩, ⟨v, hv, hvφ⟩⟩
  have hvφ' : v ∈ φ xy.2 := (mem_eqPred_iff.mp hxy) ▸ hvφ
  exact ⟨v, mem_papp₂_abst₂ (mem_eval_app (Part.mem_some _) (Part.mem_some t) hv), hvφ'⟩

/-- Lawvere diagonal adjunction for `eqPred S`. -/
theorem andPred_eqPred_reindex_entails_iff {ψ : RzPred S} {ρ : RzPred (S.prodAsm S)} :
    Entails A' ((eqPred S).andPred (ψ.reindex Prod.fst)) ρ ↔
      Entails A' ψ (ρ.reindex fun x ↦ (x, x)) := by
  refine ⟨fun ⟨r, hr, h⟩ ↦ ?_, fun ⟨r, hr, h⟩ ↦ ?_⟩
  · let term : PCATerm A 2 := .app (.app (.const r) (.app (.app (.const pairComb) (.var 0))
      (.var 0))) (.app (.app (.const pairComb) (.var 1)) (.var 1))
    refine ⟨abst₂ term, abst₂_mem ⟨⟨hr, ⟨pairComb_mem A', trivial⟩, trivial⟩,
      ⟨pairComb_mem A', trivial⟩, trivial⟩, fun x s hs u hu ↦ ?_⟩
    obtain ⟨w, hw, hwρ⟩ := h (x, x) (pair s s) (Assembly.realizes_prodAsm_pair hs hs)
      (pair u u) (pair_mem_andPred (by rfl) hu)
    exact ⟨w, mem_papp₂_abst₂ (mem_eval_app₂ (Part.mem_some r)
      (mem_eval_pair (Part.mem_some s) (Part.mem_some s))
      (mem_eval_pair (Part.mem_some u) (Part.mem_some u)) hw), hwρ⟩
  · let term : PCATerm A 2 := .app (.app (.const r) (.app (.const fstComb) (.var 0)))
      (.app (.const sndComb) (.var 1))
    refine ⟨abst₂ term, abst₂_mem ⟨⟨hr, fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩,
      fun xy p hp t ht ↦ ?_⟩
    rcases Assembly.realizes_prodAsm_iff.mp hp with ⟨⟨s, hs, hsx⟩, _⟩
    rcases mem_andPred_iff.mp ht with ⟨⟨_, _, hxy⟩, ⟨u, hu, huψ⟩⟩
    obtain ⟨w, hw, hwρ⟩ := h xy.1 s hsx u huψ
    have hwρ' : w ∈ ρ xy := (Prod.ext rfl (mem_eqPred_iff.mp hxy) : (xy.1, xy.1) = xy) ▸ hwρ
    exact ⟨w, mem_papp₂_abst₂ (mem_eval_app₂ (Part.mem_some r)
      (mem_eval_app (Part.mem_some fstComb) (Part.mem_some p) hs)
      (mem_eval_app (Part.mem_some sndComb) (Part.mem_some t) hu) hw), hwρ'⟩
end QuantifiersAndEquality
end RzPred

/-! ### Internal Choice for Partitioned Assemblies -/

/-- Internal choice for partitioned assemblies: if `P` is partitioned (`hP : P.IsPartitioned`),
then $(\bigwedge_{z \in P} \bigvee_{x \in T} \rho(z, x)) \vdash_{A'}
\bigvee_{f \in T^P} \bigwedge_{z \in P} \rho(z, f(z))$. -/
theorem Assembly.IsPartitioned.rzTruthEntails_forallUnary_existsUnary
    {A : Type u} [PartialCombinatoryAlgebra A] (A' : ElementarySubPCA A)
    {P : Assembly.{u, v} A} (hP : P.IsPartitioned) {T : Assembly.{u, w} A}
    (ρ : RzPred (P.prodAsm T)) :
    rzTruthEntails A'
      (RzPred.forallUnary (S := P) ⟨fun z ↦ RzPred.existsUnary (S := T) ⟨fun x ↦ ρ (z, x)⟩⟩)
      (RzPred.existsUnary (S := P.expAsm T)
        ⟨fun f ↦ RzPred.forallUnary (S := P) ⟨fun z ↦ ρ (z, f.val z)⟩⟩) := by
  let tF : PCATerm A 2 := .app (.const fstComb) (.app (.var 0) (.var 1))
  let tW : PCATerm A 2 := .app (.const sndComb) (.app (.var 0) (.var 1))
  have htF : abst₂ tF ∈ A' := abst₂_mem ⟨fstComb_mem A', trivial, trivial⟩
  have htW : abst₂ tW ∈ A' := abst₂_mem ⟨sndComb_mem A', trivial, trivial⟩
  let tChoice : PCATerm A 1 := .app (.app (.const pairComb) (.app (.const (abst₂ tF)) (.var 0)))
    (.app (.const (abst₂ tW)) (.var 0))
  refine ⟨abst₁ tChoice, abst₁_mem ⟨⟨pairComb_mem A', htF, trivial⟩, htW, trivial⟩, fun e he ↦ ?_⟩
  have hex : ∀ z : P.carrier, ∃ x : T.carrier, ∃ q ∈ papp e (hP.realizerOf z),
      (∃ u ∈ papp fstComb q, T.Realizes u x) ∧ (∃ v ∈ papp sndComb q, v ∈ ρ (z, x)) := fun z ↦ by
    obtain ⟨q, hq, hqex⟩ := RzPred.mem_forallUnary_iff.mp he _ z (hP.realizes_realizerOf z)
    obtain ⟨x, hux, hvρ⟩ := RzPred.mem_existsUnary_iff.mp hqex; exact ⟨x, q, hq, hux, hvρ⟩
  choose g hg using hex
  have hrF : ∀ ⦃z : P.carrier⦄ ⦃s : A⦄, P.Realizes s z →
      ∃ u ∈ papp (abst₂App₁ tF e) s, T.Realizes u (g z) := fun z s hs ↦ by
    rw [hP.eq_realizerOf hs]; obtain ⟨q, hq, ⟨u, hu, hug⟩, _⟩ := hg z
    exact ⟨u, mem_papp_abst₂App₁ (mem_eval_app (Part.mem_some fstComb)
      (mem_eval_app (Part.mem_some e) (Part.mem_some _) hq) hu), hug⟩
  let f : (P.expAsm T).carrier := ⟨g, ⟨abst₂App₁ tF e, hrF⟩⟩
  refine ⟨pair (abst₂App₁ tF e) (abst₂App₁ tW e), mem_papp_abst₁ (mem_eval_pair
    (mem_eval_app (Part.mem_some _) (Part.mem_some e) (by simp))
    (mem_eval_app (Part.mem_some _) (Part.mem_some e) (by simp))),
    RzPred.pair_mem_existsUnary (x := f) (Assembly.realizes_expAsm_iff.mpr hrF)
      (RzPred.mem_forallUnary_iff.mpr fun s z hs ↦ ?_)⟩
  rw [hP.eq_realizerOf hs]; obtain ⟨q, hq, _, ⟨v, hv, hvρ⟩⟩ := hg z
  exact ⟨v, mem_papp_abst₂App₁ (mem_eval_app (Part.mem_some sndComb)
    (mem_eval_app (Part.mem_some e) (Part.mem_some _) hq) hv), hvρ⟩

/-! ### Quotient Poset, Unconditional Heyting Algebra, and Galois Connections -/

/-- Setoid of realizability predicates on `S` modulo mutual relative entailment `RzPred.RzEquiv`. -/
def rzPredSetoid {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) : Setoid (RzPred S) where
  r := RzPred.RzEquiv A'
  iseqv := ⟨RzPred.RzEquiv.refl A', RzPred.RzEquiv.symm, RzPred.RzEquiv.trans⟩

lemma rzPredSetoid_r {A : Type u} [PartialCombinatoryAlgebra A]
    {A' : ElementarySubPCA A} {S : Assembly.{u, v} A} {φ ψ : RzPred S} :
    (rzPredSetoid A' S).r φ ψ ↔ φ.RzEquiv A' ψ := by rfl

/-- Quotient poset $\mathrm{Pred}_{A'}(S)$ of realizability predicates modulo mutual entailment. -/
@[expose] def RzPredQuot {A : Type u} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) : Type (max u v) :=
  Quotient (rzPredSetoid A' S)

namespace RzPredQuot
variable {A : Type u} [PartialCombinatoryAlgebra A]
  {A' : ElementarySubPCA A} {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}

/-- Equivalence class $[\varphi] \in \mathrm{Pred}_{A'}(S)$ of a realizability predicate `φ`. -/
@[expose] def mk (A' : ElementarySubPCA A) {S : Assembly.{u, v} A} (φ : RzPred S) :
    RzPredQuot A' S := Quotient.mk (rzPredSetoid A' S) φ

/-- Quotient equality in `RzPredQuot A' S` coincides with mutual entailment `RzPred.RzEquiv A'`. -/
@[simp, grind =] theorem mk_eq_mk_iff {φ ψ : RzPred S} :
    mk A' φ = mk A' ψ ↔ φ.RzEquiv A' ψ := Quotient.eq (r := rzPredSetoid A' S)

private lemma mk_eq_of_entails {φ ψ : RzPred S} (h₁ : φ.Entails A' ψ) (h₂ : ψ.Entails A' φ) :
    mk A' φ = mk A' ψ := mk_eq_mk_iff.mpr (RzPred.rzEquiv_iff.mpr ⟨h₁, h₂⟩)

private lemma setoid_rel_iff {φ ψ : RzPred S} :
    (rzPredSetoid A' S).r φ ψ ↔ φ.Entails A' ψ ∧ ψ.Entails A' φ :=
  rzPredSetoid_r.trans RzPred.rzEquiv_iff

/-- Quotient induction principle for `RzPredQuot A' S`. -/
@[elab_as_elim] theorem ind {motive : RzPredQuot A' S → Prop}
    (h : ∀ φ : RzPred S, motive (mk A' φ)) (q : RzPredQuot A' S) : motive q := Quotient.ind h q

/-- Argument-first induction principle for `RzPredQuot A' S`. -/
@[elab_as_elim] theorem inductionOn {motive : RzPredQuot A' S → Prop}
    (q : RzPredQuot A' S) (h : ∀ φ : RzPred S, motive (mk A' φ)) : motive q :=
  Quotient.inductionOn q h

/-- Binary induction principle for `RzPredQuot` across two assemblies `S` and `T`. -/
@[elab_as_elim] theorem inductionOn₂ {motive : RzPredQuot A' S → RzPredQuot A' T → Prop}
    (q₁ : RzPredQuot A' S) (q₂ : RzPredQuot A' T)
    (h : ∀ (φ : RzPred S) (ψ : RzPred T), motive (mk A' φ) (mk A' ψ)) : motive q₁ q₂ :=
  Quotient.inductionOn₂ q₁ q₂ h

/-- Ternary induction principle for `RzPredQuot A' S`. -/
@[elab_as_elim] theorem inductionOn₃
    {motive : RzPredQuot A' S → RzPredQuot A' S → RzPredQuot A' S → Prop}
    (q₁ q₂ q₃ : RzPredQuot A' S)
    (h : ∀ φ ψ χ : RzPred S, motive (mk A' φ) (mk A' ψ) (mk A' χ)) : motive q₁ q₂ q₃ :=
  Quotient.inductionOn₃ q₁ q₂ q₃ h

/-- Partial order on `RzPredQuot A' S` induced by relative entailment `RzPred.Entails A'`. -/
instance instPartialOrder : PartialOrder (RzPredQuot A' S) where
  le := Quotient.lift₂ (s₁ := rzPredSetoid A' S) (s₂ := rzPredSetoid A' S)
    (RzPred.Entails A') fun _ _ _ _ h₁ h₂ ↦ by
      rcases setoid_rel_iff.mp h₁ with ⟨h₁₁, h₁₂⟩; rcases setoid_rel_iff.mp h₂ with ⟨h₂₁, h₂₂⟩
      exact propext ⟨fun h ↦ h₁₂.trans (h.trans h₂₁), fun h ↦ h₁₁.trans (h.trans h₂₂)⟩
  le_refl q := inductionOn q (RzPred.Entails.refl A')
  le_trans q₁ q₂ q₃ := inductionOn₃ q₁ q₂ q₃ fun _ _ _ h₁ h₂ ↦ RzPred.Entails.trans h₁ h₂
  le_antisymm q₁ q₂ := by exact inductionOn₂ q₁ q₂ fun _ _ ↦ mk_eq_of_entails

@[simp, grind =] lemma mk_le_mk_iff {φ ψ : RzPred S} :
    mk A' φ ≤ mk A' ψ ↔ φ.Entails A' ψ := by rfl

/-- Unconditional Heyting algebra structure on `RzPredQuot A' S` for every PCA `A` and `A'`. -/
instance instHeytingAlgebra : HeytingAlgebra (RzPredQuot A' S) :=
  { instPartialOrder with
    bot := mk A' (RzPred.bot S)
    top := mk A' (RzPred.top S)
    inf := Quotient.lift₂ (s₁ := rzPredSetoid A' S) (s₂ := rzPredSetoid A' S)
      (fun φ ψ ↦ mk A' (φ.andPred ψ)) fun _ _ _ _ h₁ h₂ ↦ by
        exact mk_eq_of_entails
          (RzPred.andPred_mono (setoid_rel_iff.mp h₁).1 (setoid_rel_iff.mp h₂).1)
          (RzPred.andPred_mono (setoid_rel_iff.mp h₁).2 (setoid_rel_iff.mp h₂).2)
    sup := Quotient.lift₂ (s₁ := rzPredSetoid A' S) (s₂ := rzPredSetoid A' S)
      (fun φ ψ ↦ mk A' (φ.orPred ψ)) fun _ _ _ _ h₁ h₂ ↦ by
        exact mk_eq_of_entails
          (RzPred.orPred_mono (setoid_rel_iff.mp h₁).1 (setoid_rel_iff.mp h₂).1)
          (RzPred.orPred_mono (setoid_rel_iff.mp h₁).2 (setoid_rel_iff.mp h₂).2)
    himp := Quotient.lift₂ (s₁ := rzPredSetoid A' S) (s₂ := rzPredSetoid A' S)
      (fun φ ψ ↦ mk A' (φ.impPred ψ)) fun _ _ _ _ h₁ h₂ ↦ by
        exact mk_eq_of_entails
          (RzPred.impPred_mono (setoid_rel_iff.mp h₁).2 (setoid_rel_iff.mp h₂).1)
          (RzPred.impPred_mono (setoid_rel_iff.mp h₁).1 (setoid_rel_iff.mp h₂).2)
    compl := Quotient.lift (s := rzPredSetoid A' S) (fun φ ↦ mk A' φ.notPred) fun _ _ h ↦ by
      exact mk_eq_of_entails
        (RzPred.impPred_mono (setoid_rel_iff.mp h).2 (RzPred.Entails.refl A' _))
        (RzPred.impPred_mono (setoid_rel_iff.mp h).1 (RzPred.Entails.refl A' _))
    bot_le q := inductionOn q (RzPred.bot_entails A')
    le_top q := inductionOn q (RzPred.entails_top A')
    inf_le_left q₁ q₂ := inductionOn₂ q₁ q₂ (RzPred.andPred_entails_left A')
    inf_le_right q₁ q₂ := inductionOn₂ q₁ q₂ (RzPred.andPred_entails_right A')
    le_inf q₁ q₂ q₃ := inductionOn₃ q₁ q₂ q₃ fun _ _ _ ↦ RzPred.entails_andPred
    le_sup_left q₁ q₂ := inductionOn₂ q₁ q₂ (RzPred.entails_orPred_left A')
    le_sup_right q₁ q₂ := inductionOn₂ q₁ q₂ (RzPred.entails_orPred_right A')
    sup_le q₁ q₂ q₃ := inductionOn₃ q₁ q₂ q₃ fun _ _ _ ↦ RzPred.orPred_entails
    le_himp_iff q₁ q₂ q₃ := inductionOn₃ q₁ q₂ q₃ fun _ _ _ ↦
      RzPred.andPred_entails_iff_entails_impPred.symm
    himp_bot q := inductionOn q fun φ ↦ by
      change mk A' (φ.impPred (RzPred.bot S)) = mk A' φ.notPred; rw [RzPred.notPred_def] }

@[simp, grind =] lemma mk_bot : mk A' (RzPred.bot S) = ⊥ := by rfl

@[simp, grind =] lemma mk_top : mk A' (RzPred.top S) = ⊤ := by rfl

@[simp, grind =] lemma mk_andPred (φ ψ : RzPred S) :
    mk A' (φ.andPred ψ) = mk A' φ ⊓ mk A' ψ := by rfl

@[simp, grind =] lemma mk_orPred (φ ψ : RzPred S) :
    mk A' (φ.orPred ψ) = mk A' φ ⊔ mk A' ψ := by rfl

@[simp, grind =] lemma mk_impPred (φ ψ : RzPred S) :
    mk A' (φ.impPred ψ) = mk A' φ ⇨ mk A' ψ := by rfl

@[simp, grind =] lemma mk_notPred (φ : RzPred S) : mk A' φ.notPred = (mk A' φ)ᶜ := by rfl

@[simp, grind =] lemma mk_notNotPred (φ : RzPred S) : mk A' φ.notNotPred = (mk A' φ)ᶜᶜ := by
  rw [RzPred.notNotPred_def, mk_notPred, mk_notPred]

/-- Over any inhabited assembly `S`, `(⊥ : RzPredQuot A' S) < ⊤`. -/
theorem bot_lt_top [Nonempty S.carrier] : (⊥ : RzPredQuot A' S) < ⊤ := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hent : RzPred.Entails A' (RzPred.top S) (RzPred.bot S) := by
    rw [← mk_le_mk_iff, mk_top, mk_bot, h]
  obtain ⟨x₀⟩ := ‹Nonempty S.carrier›
  obtain ⟨w, hw⟩ := hent.nonempty (x := x₀) ⟨kComb, trivial⟩; exact hw

/-- Nontriviality of `RzPredQuot A' S` whenever `S.carrier` is nonempty. -/
instance instNontrivial [Nonempty S.carrier] : Nontrivial (RzPredQuot A' S) :=
  ⟨⟨⊥, ⊤, bot_lt_top.ne⟩⟩

/-- Over any nontrivial PCA `A`, `RzPredQuot A' (Assembly.nabla A Bool)` is not Boolean. -/
theorem exists_sup_compl_ne_top_nabla [Nontrivial A] (A' : ElementarySubPCA A) :
    ∃ q : RzPredQuot A' (Assembly.nabla A Bool), q ⊔ qᶜ ≠ ⊤ := by
  let b₁ : (Assembly.nabla A Bool).carrier := true
  let b₀ : (Assembly.nabla A Bool).carrier := false
  let φ : RzPred (Assembly.nabla A Bool) := ⟨fun b ↦ match (b : Bool) with
    | true => {kComb} | false => ∅⟩
  refine ⟨mk A' φ, fun h ↦ ?_⟩
  have hent : RzPred.Entails A' (RzPred.top _) (φ.orPred φ.notPred) := by
    rw [← mk_le_mk_iff, mk_top, mk_orPred, mk_notPred, h]
  rcases hent with ⟨r, _, hr⟩
  obtain ⟨w₁, hw₁, hor₁⟩ := hr b₁ kComb (by simp [b₁]) kComb trivial
  obtain ⟨w₂, hw₂, hor₂⟩ := hr b₀ kComb (by simp [b₀]) kComb trivial
  cases Part.mem_unique hw₁ hw₂
  have htag₀ : papp fstComb w₁ = Part.some (numeral 0) := by
    rcases RzPred.mem_orPred_iff.mp hor₁ with ⟨h0, _⟩ | ⟨_, _, _, hv⟩
    · exact h0
    · rw [RzPred.mem_notPred_iff] at hv
      exact False.elim ((Set.singleton_nonempty (kComb : A)).ne_empty hv)
  have htag₁ : papp fstComb w₁ = Part.some (numeral 1) := by
    rcases RzPred.mem_orPred_iff.mp hor₂ with ⟨_, _, _, hu⟩ | ⟨h1, _⟩
    · exact False.elim hu
    · exact h1
  exact Nat.zero_ne_one (numeral_injective (Part.some_injective (htag₀.symm.trans htag₁)))

/-- In `RzPredQuot A' S`, `(mk A' φ)ᶜᶜ = ⊤` holds iff `(φ x).Nonempty` for every `x : S.carrier`. -/
theorem compl_compl_mk_eq_top_iff {φ : RzPred S} :
    (mk A' φ)ᶜᶜ = ⊤ ↔ ∀ x : S.carrier, (φ x).Nonempty := by
  rw [← mk_notNotPred, eq_top_iff, ← mk_top, mk_le_mk_iff,
    ← RzPred.isNotNotDense_iff_entails_top_notNotPred, RzPred.isNotNotDense_iff_forall_nonempty]

/-- Monotone substitution map $f^* : \mathrm{Pred}_{A'}(T) \to \mathrm{Pred}_{A'}(S)$ along `f`. -/
def reindexHom (f : AssemblyHom A' S T) : RzPredQuot A' T →o RzPredQuot A' S where
  toFun := Quotient.lift (s := rzPredSetoid A' T) (fun ψ ↦ mk A' (ψ.reindex f)) fun _ _ h ↦
    mk_eq_of_entails ((setoid_rel_iff.mp h).1.reindex_hom f)
      ((setoid_rel_iff.mp h).2.reindex_hom f)
  monotone' q₁ q₂ := inductionOn₂ q₁ q₂ fun _ _ h ↦
    mk_le_mk_iff.mpr ((mk_le_mk_iff.mp h).reindex_hom f)

@[simp, grind =] lemma reindexHom_mk (f : AssemblyHom A' S T) (ψ : RzPred T) :
    reindexHom f (mk A' ψ) = mk A' (ψ.reindex f) := by rfl

/-- Universal quantification $\forall_S : \mathrm{Pred}_{A'}(S \times T) \to \mathrm{Pred}_{A'}(T)$
on quotient posets. -/
def forallQuot (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    RzPredQuot A' (S.prodAsm T) →o RzPredQuot A' T where
  toFun := Quotient.lift (s := rzPredSetoid A' (S.prodAsm T)) (fun ρ ↦ mk A' ρ.forallPred)
    fun _ _ h ↦ mk_eq_of_entails (RzPred.forallPred_mono (setoid_rel_iff.mp h).1)
      (RzPred.forallPred_mono (setoid_rel_iff.mp h).2)
  monotone' q₁ q₂ := inductionOn₂ q₁ q₂ fun _ _ h ↦
    mk_le_mk_iff.mpr (RzPred.forallPred_mono (mk_le_mk_iff.mp h))

@[simp, grind =] lemma forallQuot_mk (ρ : RzPred (S.prodAsm T)) :
    forallQuot A' S T (mk A' ρ) = mk A' ρ.forallPred := by rfl

/-- Existential quantification $\exists_S : \mathrm{Pred}_{A'}(S \times T) \to
\mathrm{Pred}_{A'}(T)$ on quotient posets. -/
def existsQuot (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) (T : Assembly.{u, w} A) :
    RzPredQuot A' (S.prodAsm T) →o RzPredQuot A' T where
  toFun := Quotient.lift (s := rzPredSetoid A' (S.prodAsm T)) (fun ρ ↦ mk A' ρ.existsPred)
    fun _ _ h ↦ mk_eq_of_entails (RzPred.existsPred_mono (setoid_rel_iff.mp h).1)
      (RzPred.existsPred_mono (setoid_rel_iff.mp h).2)
  monotone' q₁ q₂ := inductionOn₂ q₁ q₂ fun _ _ h ↦
    mk_le_mk_iff.mpr (RzPred.existsPred_mono (mk_le_mk_iff.mp h))

@[simp, grind =] lemma existsQuot_mk (ρ : RzPred (S.prodAsm T)) :
    existsQuot A' S T (mk A' ρ) = mk A' ρ.existsPred := by rfl

/-- Galois connection $(\pi_2^*) \dashv \forall_S$ on `RzPredQuot`. -/
theorem gc_reindexHom_forallQuot :
    GaloisConnection (reindexHom (Assembly.sndHom A' S T)) (forallQuot A' S T) :=
  fun q₁ q₂ ↦ inductionOn₂ q₁ q₂ fun _ _ ↦ RzPred.entails_forallPred_iff.symm

/-- Galois connection $\exists_S \dashv (\pi_2^*)$ on `RzPredQuot`. -/
theorem gc_existsQuot_reindexHom :
    GaloisConnection (existsQuot A' S T) (reindexHom (Assembly.sndHom A' S T)) :=
  fun q₁ q₂ ↦ inductionOn₂ q₁ q₂ fun _ _ ↦ RzPred.existsPred_entails_iff

end RzPredQuot
end Realizability
end
