module

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import PaperLib.Logic.NonClassical.EsakiaDuality
public import PaperLib.Order.UpperLower.Functoriality
public import Mathlib.Order.Sigma

import PaperLib.Order.Heyting.Term
import Mathlib.Data.Fintype.Order

/-!
# Persistent Kripke Semantics, Finite Model Property, and Frame Correspondence

Persistent relational Kripke semantics, pseudo-epimorphism invariance, strong prime-filter Kripke
completeness, the Diego–McKay finite Heyting and finite Kripke model property, and exact
superintuitionistic frame correspondence over an arbitrary universe-polymorphic propositional
variable carrier `P : Type u`.

## Main declarations

- `PseudoEpimorphism.subtypeOfIsUpperSet`, `PseudoEpimorphism.subtypeIci`,
  `PseudoEpimorphism.fst`, `PseudoEpimorphism.snd`, `PseudoEpimorphismClass.fibration`:
  canonical preorder pseudo-epimorphism ($p$-morphism) constructors and upward fibration bridge.
- `IntFormula.Forces`, `IntFormula.Forces.mono`, `IntFormula.forcingUpperSet`,
  `IntFormula.eval_toDual_upperSet`, `IntFormula.mem_ofDual_eval_iff`: persistent Kripke forcing,
  heredity, and the dual upper-set Heyting evaluation bridge.
- `IntFormula.ValidInKripke`, `IntFormula.KripkeValidOn`, `IntFormula.KripkeEntails`,
  `IntFormula.forces_comap_iff`, `IntFormula.forcingUpperSet_comap`,
  `IntFormula.KripkeValidOn.of_surjective_pseudoEpimorphism`: model validity, frame validity,
  Kripke consequence, and pseudo-epimorphism invariance.
- `HeytingSpectrum.kripkeValuation`, `IntLindenbaum.spectrumValuation`,
  `IntLindenbaum.forces_spectrumValuation_iff`, `IntProvable.kripke_tfae`,
  `IntProvable.iff_kripkeEntails`, `IntProvable.iff_forall_partialOrder_validInKripke`: canonical
  spectrum Kripke model and strong Kripke completeness.
- `HeytingSpectrum.instFinite`, `IntProvable.exists_finite_heyting_countermodel_of_not_intProvable`,
  `IntProvable.exists_finite_kripke_countermodel_of_not_intProvable`,
  `IntProvable.iff_forall_finite_heyting_eval_eq_top`,
  `IntProvable.iff_forall_finite_poset_kripkeValidOn`, `IntProvable.fmp_tfae`: Diego–McKay finite
  Heyting and finite Kripke model property across `Type` and `Type v`.
- `Order.IsUpwardLinear`, `Order.IsUpwardDirectedAbove`, `IntFormula.dummett`, `IntFormula.weakEM`,
  `Order.isUpwardLinear_iff_forall_kripkeValidOn_dummett`,
  `Order.isUpwardDirectedAbove_iff_forall_kripkeValidOn_weakEM`,
  `IntFormula.symm_kripkeValidOn_tfae`, `Order.ForkPoset`: superintuitionistic frame
  correspondences and finite poset separation witnesses.

## References

* Kripke (1965), Semantical analysis of intuitionistic logic I, in Formal Systems and Recursive
  Functions (North-Holland), pp. 92-130 — canonical relational Kripke semantics and completeness
  for IPL.
* Diego (1966), Sur les algèbres de Hilbert, Collection de Logique Mathématique, Série A, 21 —
  local finiteness of implicative/Heyting reducts underlying the Diego-McKay FMP.
* McKay (1968), The decidability of certain intermediate propositional logics, J. Symbolic Logic
  33(2), 258-264 — finite Heyting and finite Kripke model property.
* Chagrov & Zakharyaschev (1997), Modal Logic, Oxford Logic Guides 35 — standard textbook
  reference for p-morphisms, prime-filter canonical models, Dummett's LC, and Jankov's KC frame
  correspondences.
* David Pym, Eike Ritter, Edmund Robinson, *Categorical Proof-Theoretic Semantics*,
  arXiv:2302.09031 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

/-! ### Preorder Pseudo-Epimorphisms ($p$-Morphisms) -/

section PseudoEpimorphismConstructors
variable {W W' : Type*} [Preorder W] [Preorder W']

namespace PseudoEpimorphism

/-- Subtype inclusion `Subtype.val : U → W` of an upper set `U` as a `PseudoEpimorphism`. -/
def subtypeOfIsUpperSet {U : Set W} (hU : IsUpperSet U) : PseudoEpimorphism U W where
  toOrderHom := ⟨Subtype.val, Subtype.val_monotone _⟩
  exists_map_eq_of_map_le' u u' hle := ⟨⟨u', hU hle u.property⟩, hle, rfl⟩

/-- Underlying coercion of `PseudoEpimorphism.subtypeOfIsUpperSet hU` is `Subtype.val`. -/
@[simp, grind =] lemma coe_subtypeOfIsUpperSet {U : Set W} (hU : IsUpperSet U) :
    (subtypeOfIsUpperSet hU : U → W) = Subtype.val := rfl

/-- Principal-upset inclusion `Subtype.val : Set.Ici w₀ → W` as a `PseudoEpimorphism`. -/
def subtypeIci (w₀ : W) : PseudoEpimorphism (Set.Ici w₀) W :=
  subtypeOfIsUpperSet (IsUpperSet.Ici w₀)

/-- Underlying coercion of `PseudoEpimorphism.subtypeIci w₀` is `Subtype.val`. -/
@[simp, grind =] lemma coe_subtypeIci (w₀ : W) :
    (subtypeIci w₀ : Set.Ici w₀ → W) = Subtype.val := rfl

/-- First coordinate projection `Prod.fst` as a `PseudoEpimorphism`. -/
def fst : PseudoEpimorphism (W × W') W where
  toOrderHom := OrderHom.fst
  exists_map_eq_of_map_le' := fun ⟨_, w'⟩ u hle ↦ ⟨(u, w'), ⟨hle, le_rfl⟩, rfl⟩

/-- Underlying coercion of `PseudoEpimorphism.fst` is `Prod.fst`. -/
@[simp, grind =] lemma coe_fst : (fst : W × W' → W) = Prod.fst := rfl

/-- Pointwise evaluation of `PseudoEpimorphism.fst` returns the first coordinate. -/
@[simp, grind =] lemma fst_apply (x : W × W') : fst x = x.1 := rfl

/-- Second coordinate projection `Prod.snd` as a `PseudoEpimorphism`. -/
def snd : PseudoEpimorphism (W × W') W' where
  toOrderHom := OrderHom.snd
  exists_map_eq_of_map_le' := fun ⟨w, _⟩ u' hle ↦ ⟨(w, u'), ⟨le_rfl, hle⟩, rfl⟩

/-- Underlying coercion of `PseudoEpimorphism.snd` is `Prod.snd`. -/
@[simp, grind =] lemma coe_snd : (snd : W × W' → W') = Prod.snd := rfl

/-- Pointwise evaluation of `PseudoEpimorphism.snd` returns the second coordinate. -/
@[simp, grind =] lemma snd_apply (x : W × W') : snd x = x.2 := rfl

end PseudoEpimorphism

/-- Every `PseudoEpimorphismClass` morphism is an upward `Relation.Fibration (· ≥ ·) (· ≥ ·)`. -/
theorem PseudoEpimorphismClass.fibration {F : Type*} [FunLike F W W']
    [PseudoEpimorphismClass F W W'] (f : F) : Relation.Fibration (· ≥ ·) (· ≥ ·) f :=
  exists_map_eq_of_map_le f

/-- Non-vacuity witness: `PseudoEpimorphism.fst : Bool × Bool → Bool` is a non-injective surjective
pseudo-epimorphism between nontrivial partial orders. -/
theorem exists_nontrivial_pseudoEpimorphism :
    ∃ (W W' : Type) (_ : PartialOrder W) (_ : PartialOrder W') (_ : Nontrivial W)
      (_ : Nontrivial W') (f : PseudoEpimorphism W W'),
      Function.Surjective f ∧ ¬ Function.Injective f :=
  ⟨Bool × Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    PseudoEpimorphism.fst, Prod.fst_surjective, fun hinj ↦ Bool.false_ne_true
      (congrArg Prod.snd (@hinj (false, false) (false, true) rfl))⟩

/-- Non-tautology witness: the constant map `fun _ ↦ false` on `Bool` does not underlie any
`PseudoEpimorphism Bool Bool`. -/
theorem not_exists_pseudoEpimorphism_const_false_bool :
    ¬ ∃ f : PseudoEpimorphism Bool Bool, (f : Bool → Bool) = fun _ ↦ false := by
  rintro ⟨f, hf⟩
  have hle : f false ≤ true := by simp [hf]
  obtain ⟨u, _, hu⟩ := exists_map_eq_of_map_le f hle
  have hfalse : f u = false := congrFun hf u
  exact Bool.false_ne_true (hfalse.symm.trans hu)

end PseudoEpimorphismConstructors

/-! ### Persistent Valuations, Intuitionistic Kripke Forcing, and Dual Upper-Set Evaluation -/

namespace IntFormula
section KripkeForcing
variable {P : Type u} {Q : Type v} {W W' : Type*} [Preorder W] [Preorder W']
/-- Intuitionistic Kripke forcing relation `Forces V w φ` ($w \Vdash_V \varphi$) at world `w : W`
under a persistent valuation `V : P → UpperSet W`. -/
def Forces (V : P → UpperSet W) : W → IntFormula P → Prop
  | w, var p => w ∈ V p | _, bot => False
  | w, and φ ψ => Forces V w φ ∧ Forces V w ψ | w, or φ ψ => Forces V w φ ∨ Forces V w ψ
  | w, imp φ ψ => ∀ ⦃u : W⦄, w ≤ u → Forces V u φ → Forces V u ψ

/-- Atomic forcing clause: `w` forces `var p` iff `w ∈ V p`. -/
@[simp, grind =] lemma forces_var (V : P → UpperSet W) (w : W) (p : P) :
    Forces V w (var p) ↔ w ∈ V p := Iff.rfl

/-- Falsum `bot` is never forced at any world. -/
@[simp] lemma forces_bot (V : P → UpperSet W) (w : W) : ¬ Forces V w (bot : IntFormula P) := id

/-- Conjunction forcing clause: `w` forces `φ.and ψ` iff `w` forces both `φ` and `ψ`. -/
@[simp, grind =] lemma forces_and (V : P → UpperSet W) (w : W) (φ ψ : IntFormula P) :
    Forces V w (φ.and ψ) ↔ Forces V w φ ∧ Forces V w ψ := Iff.rfl

/-- Disjunction forcing clause: `w` forces `φ.or ψ` iff `w` forces `φ` or `w` forces `ψ`. -/
@[simp, grind =] lemma forces_or (V : P → UpperSet W) (w : W) (φ ψ : IntFormula P) :
    Forces V w (φ.or ψ) ↔ Forces V w φ ∨ Forces V w ψ := Iff.rfl

/-- Implication forcing clause: `w` forces `φ.imp ψ` iff every `u ≥ w` forcing `φ` forces `ψ`. -/
@[simp, grind =] lemma forces_imp (V : P → UpperSet W) (w : W) (φ ψ : IntFormula P) :
    Forces V w (φ.imp ψ) ↔ ∀ ⦃u : W⦄, w ≤ u → Forces V u φ → Forces V u ψ := Iff.rfl

/-- Verum `IntFormula.top` is forced at every world under every persistent valuation. -/
@[simp] theorem forces_top (V : P → UpperSet W) (w : W) :
    Forces V w (top : IntFormula P) := fun _ _ h ↦ h

/-- Negation forcing clause: $w \Vdash_V \neg \varphi \iff \forall u \ge w, u \nVdash_V \varphi$. -/
@[simp, grind =] theorem forces_neg (V : P → UpperSet W) (w : W) (φ : IntFormula P) :
    Forces V w φ.neg ↔ ∀ ⦃u : W⦄, w ≤ u → ¬ Forces V u φ := Iff.rfl

/-- Bi-implication forcing clause: $w \Vdash_V \varphi \leftrightarrow \psi$ iff for every
$u \ge w$, $u \Vdash_V \varphi \iff u \Vdash_V \psi$. -/
@[simp, grind =] theorem forces_biimp (V : P → UpperSet W) (w : W) (φ ψ : IntFormula P) :
    Forces V w (φ.biimp ψ) ↔ ∀ ⦃u : W⦄, w ≤ u → (Forces V u φ ↔ Forces V u ψ) :=
  ⟨fun ⟨h₁, h₂⟩ _ hwu ↦ ⟨h₁ hwu, h₂ hwu⟩, fun h ↦ ⟨fun _ hwu ↦ (h hwu).mp, fun _ hwu ↦ (h hwu).mpr⟩⟩

/-- Persistence (heredity) of Kripke forcing: $w \le u$ and $w \Vdash_V \varphi$ imply
$u \Vdash_V \varphi$. -/
theorem Forces.mono {V : P → UpperSet W} {φ : IntFormula P} {w u : W} (hwu : w ≤ u)
    (h : Forces V w φ) : Forces V u φ := by
  induction φ generalizing w u with
  | var p => exact (V p).upper hwu h | bot => exact h.elim
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwu h.1, ih₂ hwu h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (ih₁ hwu) (ih₂ hwu)
  | imp _ _ _ _ => exact fun _ huv ↦ h (hwu.trans huv)

/-- Forcing of `φ` depends only on the restriction of `V` to `φ.varSet`. -/
theorem forces_congr {V₁ V₂ : P → UpperSet W} {w : W} {φ : IntFormula P}
    (h : ∀ p ∈ φ.varSet, V₁ p = V₂ p) : Forces V₁ w φ ↔ Forces V₂ w φ := by
  induction φ generalizing w with
  | var p => rw [forces_var, forces_var, h p (Set.mem_singleton p)] | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))
  | imp _ _ ih₁ ih₂ =>
    exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr
      (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp)) (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))

/-- Forcing a renamed formula `φ.map f` under `V` coincides with forcing `φ` under `V ∘ f`. -/
@[simp, grind =] theorem forces_map (f : P → Q) (V : Q → UpperSet W) (w : W) (φ : IntFormula P) :
    Forces V w (φ.map f) ↔ Forces (V ∘ f) w φ := by induction φ generalizing w <;> simp [*]

/-- Bundled truth upper set $\{w \in W \mid w \Vdash_V \varphi\} \in \mathcal{U}(W)$ of `φ`. -/
def forcingUpperSet (V : P → UpperSet W) (φ : IntFormula P) : UpperSet W :=
  ⟨{w : W | Forces V w φ}, fun _ _ hwu hw ↦ hw.mono hwu⟩

/-- Definitional unfolding of `IntFormula.forcingUpperSet`. -/
lemma forcingUpperSet_def (V : P → UpperSet W) (φ : IntFormula P) :
    forcingUpperSet V φ = ⟨{w : W | Forces V w φ}, fun _ _ hwu hw ↦ hw.mono hwu⟩ := rfl

/-- Underlying carrier set of `IntFormula.forcingUpperSet V φ`. -/
@[simp, grind =] lemma coe_forcingUpperSet (V : P → UpperSet W) (φ : IntFormula P) :
    (forcingUpperSet V φ : Set W) = {w : W | Forces V w φ} := rfl

/-- Membership in `IntFormula.forcingUpperSet V φ` is Kripke forcing `Forces V w φ`. -/
@[simp, grind =] lemma mem_forcingUpperSet_iff {V : P → UpperSet W} {φ : IntFormula P} {w : W} :
    w ∈ forcingUpperSet V φ ↔ Forces V w φ := Iff.rfl

/-- Truth upper set of an atomic variable `var p` equals `V p`. -/
@[simp, grind =] lemma forcingUpperSet_var (V : P → UpperSet W) (p : P) :
    forcingUpperSet V (var p) = V p := rfl

/-- Truth upper set of falsum `bot` is the empty upper set `⊤ : UpperSet W`. -/
@[simp, grind =] lemma forcingUpperSet_bot (V : P → UpperSet W) :
    forcingUpperSet V (bot : IntFormula P) = ⊤ := rfl

/-- Truth upper set of verum `top` is the universal upper set `⊥ : UpperSet W`. -/
@[simp, grind =] lemma forcingUpperSet_top (V : P → UpperSet W) :
    forcingUpperSet V (top : IntFormula P) = ⊥ := by ext w; simp

/-- Truth upper set of a conjunction is the intersection (`⊔` in `UpperSet W`). -/
@[simp, grind =] lemma forcingUpperSet_and (V : P → UpperSet W) (φ ψ : IntFormula P) :
    forcingUpperSet V (φ.and ψ) = forcingUpperSet V φ ⊔ forcingUpperSet V ψ := rfl

/-- Truth upper set of a disjunction is the union (`⊓` in `UpperSet W`). -/
@[simp, grind =] lemma forcingUpperSet_or (V : P → UpperSet W) (φ ψ : IntFormula P) :
    forcingUpperSet V (φ.or ψ) = forcingUpperSet V φ ⊓ forcingUpperSet V ψ := rfl

/-- Forcing `φ.bind σ` under `V` coincides with forcing `φ` under `p ↦ forcingUpperSet V (σ p)`. -/
@[simp, grind =] theorem forces_bind (σ : P → IntFormula Q) (V : Q → UpperSet W) (w : W)
    (φ : IntFormula P) :
    Forces V w (φ.bind σ) ↔ Forces (fun p ↦ forcingUpperSet V (σ p)) w φ := by
  induction φ generalizing w <;> simp [*]

/-- Dual upper-set Heyting algebra bridge: algebraic evaluation of `φ` in
`OrderDual (UpperSet W)` under `p ↦ OrderDual.toDual (V p)` equals
`OrderDual.toDual (forcingUpperSet V φ)`. -/
theorem eval_toDual_upperSet (V : P → UpperSet W) (φ : IntFormula P) :
    φ.eval (fun p ↦ OrderDual.toDual (V p)) = OrderDual.toDual (forcingUpperSet V φ) := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => rw [eval_and, ih₁, ih₂]; rfl | or _ _ ih₁ ih₂ => rw [eval_or, ih₁, ih₂]; rfl
  | imp _ _ ih₁ ih₂ => rw [eval_imp, ih₁, ih₂]; apply OrderDual.ofDual_inj.mp; ext w; simp

/-- Pointwise dual upper-set Heyting bridge: $w \Vdash_V \varphi$ holds if and only if $w$ belongs
to `OrderDual.ofDual (φ.eval (fun p ↦ OrderDual.toDual (V p)))`. -/
@[simp] theorem mem_ofDual_eval_iff (V : P → UpperSet W) (φ : IntFormula P) (w : W) :
    w ∈ (OrderDual.ofDual (φ.eval (fun p ↦ OrderDual.toDual (V p))) : UpperSet W) ↔
      Forces V w φ := by
  rw [eval_toDual_upperSet, OrderDual.ofDual_toDual, mem_forcingUpperSet_iff]

/-- Global validity of `φ` in a Kripke model `(W, ≤, V)`: every world `w : W` forces `φ`. -/
def ValidInKripke (V : P → UpperSet W) (φ : IntFormula P) : Prop := ∀ w : W, Forces V w φ

/-- Definitional unfolding of `IntFormula.ValidInKripke`. -/
lemma validInKripke_def (V : P → UpperSet W) (φ : IntFormula P) :
    ValidInKripke V φ = ∀ w : W, Forces V w φ := rfl

/-- Characterization of `IntFormula.ValidInKripke V φ` as forcing at every world `w : W`. -/
@[simp, grind =] theorem validInKripke_iff {V : P → UpperSet W} {φ : IntFormula P} :
    ValidInKripke V φ ↔ ∀ w : W, Forces V w φ := Iff.rfl

/-- A formula `φ` is valid in `(W, ≤, V)` if and only if its algebraic evaluation in
`OrderDual (UpperSet W)` equals `⊤`. -/
theorem validInKripke_iff_eval_eq_top (V : P → UpperSet W) (φ : IntFormula P) :
    ValidInKripke V φ ↔ φ.eval (fun p ↦ OrderDual.toDual (V p)) = ⊤ := by
  rw [eval_toDual_upperSet, ← OrderDual.ofDual_inj, OrderDual.ofDual_toDual]
  change (∀ w : W, Forces V w φ) ↔ forcingUpperSet V φ = ⊥
  rw [← UpperSet.coe_eq_univ, coe_forcingUpperSet, Set.eq_univ_iff_forall]; rfl

variable (W) in
/-- Frame validity of `φ : IntFormula P` on `(W, ≤)` across all `V : P → UpperSet W`. -/
def KripkeValidOn (φ : IntFormula P) : Prop := ∀ V : P → UpperSet W, ValidInKripke V φ

/-- Definitional unfolding of `IntFormula.KripkeValidOn`. -/
lemma kripkeValidOn_def (φ : IntFormula P) :
    KripkeValidOn W φ = ∀ V : P → UpperSet W, ValidInKripke V φ := rfl

/-- Characterization of `IntFormula.KripkeValidOn W φ` across persistent valuations. -/
@[simp, grind =] theorem kripkeValidOn_iff {φ : IntFormula P} :
    KripkeValidOn W φ ↔ ∀ V : P → UpperSet W, ValidInKripke V φ := Iff.rfl

/-- Local Kripke consequence `KripkeEntails Γ φ` across preorders `W : Type u` and worlds `w`. -/
def KripkeEntails (Γ : Set (IntFormula P)) (φ : IntFormula P) : Prop :=
  ∀ (W : Type u) [Preorder W] (V : P → UpperSet W) (w : W),
    (∀ ψ ∈ Γ, Forces V w ψ) → Forces V w φ

/-- Definitional unfolding of `IntFormula.KripkeEntails`. -/
lemma kripkeEntails_def (Γ : Set (IntFormula P)) (φ : IntFormula P) : KripkeEntails Γ φ =
    ∀ (W : Type u) [Preorder W] (V : P → UpperSet W) (w : W),
      (∀ ψ ∈ Γ, Forces V w ψ) → Forces V w φ := rfl

/-- Characterization of `IntFormula.KripkeEntails Γ φ` via local forcing across preorders. -/
@[simp, grind =] theorem kripkeEntails_iff {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    KripkeEntails Γ φ ↔ ∀ (W : Type u) [Preorder W] (V : P → UpperSet W) (w : W),
      (∀ ψ ∈ Γ, Forces V w ψ) → Forces V w φ := Iff.rfl

/-- Pseudo-epimorphism invariance of intuitionistic Kripke forcing: for any
`[PseudoEpimorphismClass F W W']` morphism `f : F` and persistent valuation `V : P → UpperSet W'`,
pulling `V` back along `f` preserves and reflects forcing at every world `w : W`. -/
theorem forces_comap_iff {F : Type*} [FunLike F W W'] [PseudoEpimorphismClass F W W'] (f : F)
    (V : P → UpperSet W') (w : W) (φ : IntFormula P) :
    Forces (fun p ↦ UpperSet.comap (OrderHom.ofClass f) (V p)) w φ ↔ Forces V (f w) φ := by
  induction φ generalizing w with
  | var _ => exact UpperSet.mem_comap
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ w) (ih₂ w)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ w) (ih₂ w)
  | imp _ _ ih₁ ih₂ =>
    refine ⟨fun h u' hfwu' hu'φ ↦ ?_, fun h u hwu huφ ↦ ?_⟩
    · obtain ⟨u, hwu, rfl⟩ := exists_map_eq_of_map_le f hfwu'
      exact (ih₂ u).mp (h hwu ((ih₁ u).mpr hu'φ))
    · exact (ih₂ u).mpr (h (OrderHomClass.monotone f hwu) ((ih₁ u).mp huφ))

/-- Equality of bundled truth upper sets under pullback along a pseudo-epimorphism. -/
theorem forcingUpperSet_comap {F : Type*} [FunLike F W W'] [PseudoEpimorphismClass F W W'] (f : F)
    (V : P → UpperSet W') (φ : IntFormula P) :
    forcingUpperSet (fun p ↦ UpperSet.comap (OrderHom.ofClass f) (V p)) φ =
      UpperSet.comap (OrderHom.ofClass f) (forcingUpperSet V φ) := by
  ext w; exact forces_comap_iff f V w φ

/-- Forcing on `Set.Ici w₀` under the restricted valuation coincides with forcing in `W`. -/
theorem forces_subtype_Ici_iff (V : P → UpperSet W) (w₀ : W) (u : Set.Ici w₀) (φ : IntFormula P) :
    Forces (fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.val_monotone _⟩ (V p)) u φ ↔
      Forces V u.val φ :=
  forces_comap_iff (PseudoEpimorphism.subtypeIci w₀) V u φ

/-- Surjective pseudo-epimorphisms preserve frame validity `IntFormula.KripkeValidOn`. -/
theorem KripkeValidOn.of_surjective_pseudoEpimorphism {F : Type*} [FunLike F W W']
    [PseudoEpimorphismClass F W W'] (f : F) (hsurj : Function.Surjective f) {φ : IntFormula P}
    (hvalid : KripkeValidOn W φ) : KripkeValidOn W' φ := fun V' w' ↦ by
  obtain ⟨w, rfl⟩ := hsurj w'
  exact (forces_comap_iff f V' w φ).mp
    (hvalid (fun p ↦ UpperSet.comap (OrderHom.ofClass f) (V' p)) w)

/-- Substitution invariance of frame validity `IntFormula.KripkeValidOn`. -/
theorem KripkeValidOn.bind {φ : IntFormula P} (hvalid : KripkeValidOn W φ)
    (σ : P → IntFormula Q) : KripkeValidOn W (φ.bind σ) := fun V w ↦
  (forces_bind σ V w φ).mpr (hvalid (fun p ↦ forcingUpperSet V (σ p)) w)
end KripkeForcing
end IntFormula

/-! ### Prime-Filter Spectrum Truth Lemma and Strong Kripke Completeness -/

namespace HeytingSpectrum
/-- The prime filter spectrum `HeytingSpectrum H` of any finite Heyting algebra `H` is finite. -/
instance instFinite {H : Type*} [HeytingAlgebra H] [Finite H] :
    Finite (HeytingSpectrum H) :=
  Finite.of_injective (fun F : HeytingSpectrum H ↦ (F : Set H)) SetLike.coe_injective

section SpectrumValuation
variable {P : Type u} {H : Type*} [HeytingAlgebra H]
/-- Persistent valuation on `HeytingSpectrum H` sending `p` to `{F | v p ∈ F}`. -/
def kripkeValuation (v : P → H) (p : P) : UpperSet (HeytingSpectrum H) :=
  ⟨HeytingSpectrum.basicOpen (v p), HeytingSpectrum.isUpperSet_basicOpen (v p)⟩

/-- Definitional unfolding of `HeytingSpectrum.kripkeValuation`. -/
lemma kripkeValuation_def (v : P → H) (p : P) :
    kripkeValuation v p =
      ⟨HeytingSpectrum.basicOpen (v p), HeytingSpectrum.isUpperSet_basicOpen (v p)⟩ := rfl

/-- Underlying carrier set of `HeytingSpectrum.kripkeValuation v p`. -/
@[simp, grind =] lemma coe_kripkeValuation (v : P → H) (p : P) :
    (kripkeValuation v p : Set (HeytingSpectrum H)) = HeytingSpectrum.basicOpen (v p) := rfl

/-- Membership of a prime filter `F` in `HeytingSpectrum.kripkeValuation v p` is `v p ∈ F`. -/
@[simp, grind =] lemma mem_kripkeValuation_iff {v : P → H} {p : P} {F : HeytingSpectrum H} :
    F ∈ kripkeValuation v p ↔ v p ∈ F := Iff.rfl

/-- Spectral truth lemma over an arbitrary Heyting algebra `H`: a prime filter
`F : HeytingSpectrum H` forces `φ` under `HeytingSpectrum.kripkeValuation v` if and only if
`φ.eval v ∈ F`. -/
@[simp, grind =] theorem forces_kripkeValuation_iff (v : P → H) (F : HeytingSpectrum H)
    (φ : IntFormula P) :
    IntFormula.Forces (kripkeValuation v) F φ ↔ φ.eval v ∈ F := by
  induction φ generalizing F with
  | var _ => rfl | bot => simp | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [IntFormula.forces_imp, IntFormula.eval_imp, HeytingSpectrum.himp_mem_iff]
    exact forall_congr' fun Q ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ Q) (ih₂ Q)

/-- Model validity of `φ` under `HeytingSpectrum.kripkeValuation v` holds iff `φ.eval v = ⊤`. -/
@[grind =] theorem validInKripke_kripkeValuation_iff (v : P → H) (φ : IntFormula P) :
    IntFormula.ValidInKripke (kripkeValuation v) φ ↔ φ.eval v = ⊤ := by
  refine ⟨fun h ↦ top_unique (Order.PFilter.le_iff_forall_isPrime_mem.mpr fun F hF _ ↦ ?_),
    fun h F ↦ (forces_kripkeValuation_iff v F φ).mpr (h ▸ F.top_mem)⟩
  exact (forces_kripkeValuation_iff v ⟨F, hF⟩ φ).mp (h ⟨F, hF⟩)
end SpectrumValuation
end HeytingSpectrum

namespace IntLindenbaum
section CanonicalKripke
variable {P : Type u}
/-- Canonical persistent valuation on `HeytingSpectrum (IntLindenbaum Γ)` (`p ↦ {F | [p] ∈ F}`). -/
def spectrumValuation (Γ : Set (IntFormula P)) : P → UpperSet (HeytingSpectrum (IntLindenbaum Γ)) :=
  HeytingSpectrum.kripkeValuation fun p ↦ mk Γ (.var p)

/-- Definitional unfolding of `IntLindenbaum.spectrumValuation`. -/
lemma spectrumValuation_def (Γ : Set (IntFormula P)) :
    spectrumValuation Γ = HeytingSpectrum.kripkeValuation fun p ↦ mk Γ (.var p) := rfl

/-- Membership of `F` in `IntLindenbaum.spectrumValuation Γ p` is `mk Γ (.var p) ∈ F`. -/
@[simp, grind =] lemma mem_spectrumValuation_iff {Γ : Set (IntFormula P)} {p : P}
    {F : HeytingSpectrum (IntLindenbaum Γ)} :
    F ∈ spectrumValuation Γ p ↔ mk Γ (.var p) ∈ F := Iff.rfl

/-- Canonical prime-filter truth lemma for `IntLindenbaum Γ`: a prime filter `F` forces `φ` under
`IntLindenbaum.spectrumValuation Γ` if and only if `[φ]_Γ ∈ F`. -/
@[simp, grind =] theorem forces_spectrumValuation_iff {Γ : Set (IntFormula P)}
    (F : HeytingSpectrum (IntLindenbaum Γ)) (φ : IntFormula P) :
    IntFormula.Forces (spectrumValuation Γ) F φ ↔ mk Γ φ ∈ F := by
  rw [spectrumValuation_def, HeytingSpectrum.forces_kripkeValuation_iff, eval_mk_var]

/-- Every `ψ ∈ Γ` is globally valid in `HeytingSpectrum (IntLindenbaum Γ)`. -/
theorem validInKripke_spectrumValuation_of_mem {Γ : Set (IntFormula P)} {ψ : IntFormula P}
    (hψ : ψ ∈ Γ) : IntFormula.ValidInKripke (spectrumValuation Γ) ψ := fun F ↦ by
  rw [forces_spectrumValuation_iff, mk_eq_top_iff.mpr (.hyp hψ)]; exact F.top_mem
end CanonicalKripke
end IntLindenbaum

namespace IntProvable
section StrongKripkeCompleteness
variable {P : Type u} {Γ : Set (IntFormula P)} {φ : IntFormula P}
/-- Local Kripke soundness: if `Γ ⊢_IPC φ` and `w₀` forces all of `Γ`, then `w₀` forces `φ`. -/
theorem forces_of_forall_forces {W : Type*} [Preorder W] {V : P → UpperSet W} {w₀ : W}
    (hprov : IntProvable Γ φ) (hΓ : ∀ ψ ∈ Γ, IntFormula.Forces V w₀ ψ) :
    IntFormula.Forces V w₀ φ := by
  let V₀ : P → UpperSet (Set.Ici w₀) :=
    fun p ↦ UpperSet.comap ⟨Subtype.val, Subtype.val_monotone _⟩ (V p)
  have hmod : IntFormula.ModelsTheory (fun p ↦ OrderDual.toDual (V₀ p)) Γ := fun ψ hψ ↦ by
    rw [← IntFormula.validInKripke_iff_eval_eq_top]
    exact fun u ↦ (IntFormula.forces_subtype_Ici_iff V w₀ u ψ).mpr ((hΓ ψ hψ).mono u.property)
  have hvalid : IntFormula.ValidInKripke V₀ φ :=
    (IntFormula.validInKripke_iff_eval_eq_top V₀ φ).mpr (hprov.eval_eq_top hmod)
  exact (IntFormula.forces_subtype_Ici_iff V w₀ ⟨w₀, le_rfl⟩ φ).mp (hvalid ⟨w₀, le_rfl⟩)

/-- Global Kripke model soundness of `IntProvable`. -/
theorem validInKripke_of_forall_validInKripke {W : Type*} [Preorder W] {V : P → UpperSet W}
    (hprov : IntProvable Γ φ) (hΓ : ∀ ψ ∈ Γ, IntFormula.ValidInKripke V ψ) :
    IntFormula.ValidInKripke V φ := fun w ↦ hprov.forces_of_forall_forces fun ψ hψ ↦ hΓ ψ hψ w

/-- Frame soundness of `IntProvable` on any preorder `W`. -/
theorem kripkeValidOn {W : Type*} [Preorder W] (hprov : IntProvable (∅ : Set (IntFormula P)) φ) :
    IntFormula.KripkeValidOn W φ := fun V ↦
  (IntFormula.validInKripke_iff_eval_eq_top V φ).mpr
    (hprov.eval_eq_top (IntFormula.modelsTheory_empty _))

/-- `IntProvable Γ φ` implies `IntFormula.KripkeEntails Γ φ`. -/
theorem kripkeEntails (hprov : IntProvable Γ φ) : IntFormula.KripkeEntails Γ φ :=
  fun _ _ _ _ hΓ ↦ hprov.forces_of_forall_forces hΓ

/-- Strong global Kripke completeness over partial orders: `Γ ⊢_IPC φ` iff in every partial order
`W : Type u` and persistent valuation `V` validating `Γ`, `φ` is globally valid. -/
theorem iff_forall_partialOrder_validInKripke :
    IntProvable Γ φ ↔
      ∀ (W : Type u) [PartialOrder W] (V : P → UpperSet W),
        (∀ ψ ∈ Γ, IntFormula.ValidInKripke V ψ) → IntFormula.ValidInKripke V φ := by
  refine ⟨fun h _ _ _ hΓ ↦ h.validInKripke_of_forall_validInKripke hΓ, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨F₀, hP, _, hnotMem⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le (a := ⊤)
    (fun hle ↦ hnot (IntLindenbaum.mk_eq_top_iff.mp (top_unique hle)))
  exact hnotMem <| (IntLindenbaum.forces_spectrumValuation_iff ⟨F₀, hP⟩ φ).mp <|
    h (HeytingSpectrum (IntLindenbaum Γ)) (IntLindenbaum.spectrumValuation Γ)
      (fun _ hψ ↦ IntLindenbaum.validInKripke_spectrumValuation_of_mem hψ) ⟨F₀, hP⟩

/-- Strong local Kripke completeness: `IntProvable Γ φ ↔ IntFormula.KripkeEntails Γ φ`. -/
theorem iff_kripkeEntails : IntProvable Γ φ ↔ IntFormula.KripkeEntails Γ φ :=
  ⟨kripkeEntails, fun h ↦ iff_forall_partialOrder_validInKripke.mpr fun W _ V hΓ w ↦
    h W V w fun ψ hψ ↦ hΓ ψ hψ w⟩

/-- Strong local Kripke completeness over partial orders `W : Type u`. -/
theorem iff_forall_partialOrder_forces :
    IntProvable Γ φ ↔
      ∀ (W : Type u) [PartialOrder W] (V : P → UpperSet W) (w : W),
        (∀ ψ ∈ Γ, IntFormula.Forces V w ψ) → IntFormula.Forces V w φ :=
  ⟨fun h _ _ _ _ hΓ ↦ h.forces_of_forall_forces hΓ,
    fun h ↦ iff_forall_partialOrder_validInKripke.mpr fun W _ V hΓ w ↦
      h W V w fun ψ hψ ↦ hΓ ψ hψ w⟩

/-- Four-way equivalence (`List.TFAE`) for strong Kripke completeness of `IntProvable Γ φ`:
provability, local preorder entailment, local poset entailment, and global poset entailment. -/
theorem kripke_tfae (Γ : Set (IntFormula P)) (φ : IntFormula P) :
    [IntProvable Γ φ,
      IntFormula.KripkeEntails Γ φ,
      ∀ (W : Type u) [PartialOrder W] (V : P → UpperSet W) (w : W),
        (∀ ψ ∈ Γ, IntFormula.Forces V w ψ) → IntFormula.Forces V w φ,
      ∀ (W : Type u) [PartialOrder W] (V : P → UpperSet W),
        (∀ ψ ∈ Γ, IntFormula.ValidInKripke V ψ) → IntFormula.ValidInKripke V φ].TFAE := by
  tfae_have 1 → 2 := kripkeEntails; tfae_have 2 → 3 := fun h W _ V w hΓ ↦ h W V w hΓ
  tfae_have 3 → 4 := fun h W _ V hΓ w ↦ h W V w fun ψ hψ ↦ hΓ ψ hψ w
  tfae_have 4 → 1 := iff_forall_partialOrder_validInKripke.mpr; tfae_finish
end StrongKripkeCompleteness
end IntProvable

/-! ### Diego–McKay Filtration and the Finite Heyting / Finite Kripke Model Property -/

section DiegoMcKayInternals
private noncomputable def intFormulaToHeytingTerm {P : Type u} (l : List P) :
    IntFormula P → HeytingAlgebra.Term
  | .var p => by classical exact .var (l.idxOf p)
  | .bot => .bot | .and φ ψ => .inf (intFormulaToHeytingTerm l φ) (intFormulaToHeytingTerm l ψ)
  | .or φ ψ => .sup (intFormulaToHeytingTerm l φ) (intFormulaToHeytingTerm l ψ)
  | .imp φ ψ => .himp (intFormulaToHeytingTerm l φ) (intFormulaToHeytingTerm l ψ)

private lemma intFormulaToHeytingTerm_impDepth {P : Type u} (l : List P) (φ : IntFormula P) :
    (intFormulaToHeytingTerm l φ).impDepth = φ.impDepth := by
  induction φ <;> simp [intFormulaToHeytingTerm, *]

private lemma intFormulaToHeytingTerm_vars_subset {P : Type u} (l : List P) {φ : IntFormula P}
    (hsub : ∀ p ∈ φ.varSet, p ∈ l) :
    (intFormulaToHeytingTerm l φ).vars ⊆ Finset.range l.length := by
  classical
  induction φ with
  | var p =>
    simp only [intFormulaToHeytingTerm, HeytingAlgebra.Term.vars_var, Finset.singleton_subset_iff,
      Finset.mem_range]
    exact List.idxOf_lt_length_of_mem (hsub p (Set.mem_singleton p))
  | bot => simp [intFormulaToHeytingTerm]
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [intFormulaToHeytingTerm, HeytingAlgebra.Term.vars_inf, HeytingAlgebra.Term.vars_sup,
      HeytingAlgebra.Term.vars_himp, Finset.union_subset_iff]
    exact ⟨iha fun p hp ↦ hsub p (Set.mem_union_left _ hp),
      ihb fun p hp ↦ hsub p (Set.mem_union_right _ hp)⟩

private lemma intFormulaToHeytingTerm_eval {P : Type u} {H : Type*} [HeytingAlgebra H]
    (l : List P) (v : P → H) {φ : IntFormula P} (hsub : ∀ p ∈ φ.varSet, p ∈ l) :
    (intFormulaToHeytingTerm l φ).eval (fun i ↦ if h : i < l.length then v l[i] else ⊥) =
      φ.eval v := by
  classical
  induction φ with
  | var p =>
    have hlt : l.idxOf p < l.length := List.idxOf_lt_length_of_mem (hsub p (Set.mem_singleton p))
    simp only [intFormulaToHeytingTerm, HeytingAlgebra.Term.eval_var, hlt, ↓reduceDIte,
      List.getElem_idxOf hlt, IntFormula.eval_var]
  | bot => simp [intFormulaToHeytingTerm]
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [intFormulaToHeytingTerm, HeytingAlgebra.Term.eval_inf, HeytingAlgebra.Term.eval_sup,
      HeytingAlgebra.Term.eval_himp, IntFormula.eval_and, IntFormula.eval_or, IntFormula.eval_imp,
      iha fun p hp ↦ hsub p (Set.mem_union_left _ hp),
      ihb fun p hp ↦ hsub p (Set.mem_union_right _ hp)]
end DiegoMcKayInternals

namespace IntProvable
section FiniteModelProperty
variable {P : Type u} {φ : IntFormula P}
/-- Diego–McKay finite Heyting countermodel existence: every intuitionistically unprovable formula
`φ` (`∅ ⊬_IPC φ`) fails to evaluate to `⊤` in some finite Heyting algebra `H : Type`. -/
theorem exists_finite_heyting_countermodel_of_not_intProvable
    (hnot : ¬ IntProvable (∅ : Set (IntFormula P)) φ) :
    ∃ (H : Type) (_ : HeytingAlgebra H) (_ : Finite H) (v : P → H), φ.eval v ≠ ⊤ := by
  classical
  let H₀ := IntLindenbaum (∅ : Set (IntFormula P))
  let v₀ : P → H₀ := fun p ↦ IntLindenbaum.mk ∅ (.var p)
  let l := φ.varList; let S := Finset.range l.length
  let u : ℕ → H₀ := fun i ↦ if h : i < l.length then v₀ l[i] else ⊥
  let D := {x : H₀ // x ∈ HeytingAlgebra.heytingBoundedSpan φ.impDepth u S}
  let : Max D := ⟨fun a b ↦ ⟨a.val ⊔ b.val, by
    rcases HeytingAlgebra.mem_heytingBoundedSpan_iff.mp a.property with ⟨t₁, hv₁, hd₁, he₁⟩
    rcases HeytingAlgebra.mem_heytingBoundedSpan_iff.mp b.property with ⟨t₂, hv₂, hd₂, he₂⟩
    exact HeytingAlgebra.mem_heytingBoundedSpan_iff.mpr
      ⟨.sup t₁ t₂, Finset.union_subset hv₁ hv₂, max_le hd₁ hd₂, by simp [he₁, he₂]⟩⟩⟩
  let : Min D := ⟨fun a b ↦ ⟨a.val ⊓ b.val, by
    rcases HeytingAlgebra.mem_heytingBoundedSpan_iff.mp a.property with ⟨t₁, hv₁, hd₁, he₁⟩
    rcases HeytingAlgebra.mem_heytingBoundedSpan_iff.mp b.property with ⟨t₂, hv₂, hd₂, he₂⟩
    exact HeytingAlgebra.mem_heytingBoundedSpan_iff.mpr
      ⟨.inf t₁ t₂, Finset.union_subset hv₁ hv₂, max_le hd₁ hd₂, by simp [he₁, he₂]⟩⟩⟩
  let : Top D := ⟨⟨⊤, HeytingAlgebra.mem_heytingBoundedSpan_iff.mpr
    ⟨.top, Finset.empty_subset S, Nat.zero_le _, rfl⟩⟩⟩
  let : Bot D := ⟨⟨⊥, HeytingAlgebra.mem_heytingBoundedSpan_iff.mpr
    ⟨.bot, Finset.empty_subset S, Nat.zero_le _, rfl⟩⟩⟩
  let : DistribLattice D :=
    Subtype.val_injective.distribLattice Subtype.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let : BoundedOrder D :=
    { le_top := fun x ↦ (le_top : x.val ≤ ⊤), bot_le := fun x ↦ (bot_le : ⊥ ≤ x.val) }
  let : Fintype D := (HeytingAlgebra.heytingBoundedSpan_finite φ.impDepth u S).fintype
  let : HeytingAlgebra D := (Fintype.toCompleteDistribLattice D).toHeytingAlgebra
  have hval_himp : ∀ (a b : D), a.val ⇨ b.val ∈ HeytingAlgebra.heytingBoundedSpan φ.impDepth u S →
      (a ⇨ b).val = a.val ⇨ b.val := fun a b hab ↦
    le_antisymm (le_himp_iff.mpr (show (a ⇨ b) ⊓ a ≤ b from himp_inf_le))
      (le_himp_iff.mpr (show (a.val ⇨ b.val) ⊓ a.val ≤ b.val from himp_inf_le) :
        (⟨a.val ⇨ b.val, hab⟩ : D) ≤ a ⇨ b)
  have hmem : ∀ {χ : IntFormula P}, IntFormula.IsSubformula χ φ →
      χ.eval v₀ ∈ HeytingAlgebra.heytingBoundedSpan φ.impDepth u S := fun {χ} hsub ↦ by
    have hvars : ∀ p ∈ χ.varSet, p ∈ l := fun p hp ↦
      IntFormula.mem_varList_iff.mpr (hsub.varSet_subset hp)
    exact HeytingAlgebra.mem_heytingBoundedSpan_iff.mpr
      ⟨intFormulaToHeytingTerm l χ, intFormulaToHeytingTerm_vars_subset l hvars,
        (intFormulaToHeytingTerm_impDepth l χ).trans_le hsub.impDepth_le,
        intFormulaToHeytingTerm_eval l v₀ hvars⟩
  have hvar : ∀ {p : P}, p ∈ φ.varSet → v₀ p ∈ HeytingAlgebra.heytingBoundedSpan φ.impDepth u S :=
    fun {p} hp ↦ have hl : ∀ q ∈ (IntFormula.var p).varSet, q ∈ l := fun q hq ↦
      IntFormula.mem_varList_iff.mpr ((Set.mem_singleton_iff.mp hq) ▸ hp)
    HeytingAlgebra.mem_heytingBoundedSpan_iff.mpr ⟨intFormulaToHeytingTerm l (.var p),
      intFormulaToHeytingTerm_vars_subset l hl, Nat.zero_le _, intFormulaToHeytingTerm_eval l v₀ hl⟩
  let vD : P → D := fun p ↦ if hp : p ∈ φ.varSet then ⟨v₀ p, hvar hp⟩ else ⊥
  have heval : ∀ {χ : IntFormula P}, IntFormula.IsSubformula χ φ → (χ.eval vD).val = χ.eval v₀ := by
    intro χ; induction χ with
    | var p => intro hsub; simp [vD, hsub.varSet_subset (Set.mem_singleton p)]
    | bot => intro _; rfl
    | and a b iha ihb =>
      intro hsub; change (a.eval vD).val ⊓ (b.eval vD).val = a.eval v₀ ⊓ b.eval v₀
      rw [iha (.trans (.and_left b (.refl a)) hsub), ihb (.trans (.and_right a (.refl b)) hsub)]
    | or a b iha ihb =>
      intro hsub; change (a.eval vD).val ⊔ (b.eval vD).val = a.eval v₀ ⊔ b.eval v₀
      rw [iha (.trans (.or_left b (.refl a)) hsub), ihb (.trans (.or_right a (.refl b)) hsub)]
    | imp a b iha ihb =>
      intro hsub
      have ha := iha (.trans (.imp_left b (.refl a)) hsub)
      have hb := ihb (.trans (.imp_right a (.refl b)) hsub)
      rw [IntFormula.eval_imp, hval_himp _ _ (by rw [ha, hb]; exact hmem hsub),
        ha, hb, IntFormula.eval_imp]
  have hneD : φ.eval vD ≠ ⊤ := fun htop ↦ by
    have hval : (φ.eval vD).val = ⊤ := congrArg Subtype.val htop
    rw [heval (.refl φ), IntLindenbaum.eval_mk_var, IntLindenbaum.mk_eq_top_iff] at hval
    exact hnot hval
  let e : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
  refine ⟨Fin (Fintype.card D), e.heytingAlgebra, inferInstance, e.symm ∘ vD, ?_⟩
  rw [IntFormula.eval_equiv_heytingAlgebra e vD φ]; exact fun htop ↦ hneD (e.symm.injective htop)

/-- Finite Kripke countermodel existence: every intuitionistically unprovable formula `φ`
(`∅ ⊬_IPC φ`) is refuted at some world of a finite partially ordered Kripke frame `W : Type`. -/
theorem exists_finite_kripke_countermodel_of_not_intProvable
    (hnot : ¬ IntProvable (∅ : Set (IntFormula P)) φ) :
    ∃ (W : Type) (_ : PartialOrder W) (_ : Finite W) (V : P → UpperSet W) (w : W),
      ¬ IntFormula.Forces V w φ := by
  obtain ⟨H, _, _, v, hne⟩ := exists_finite_heyting_countermodel_of_not_intProvable hnot
  obtain ⟨F, hF⟩ : ∃ F, ¬ IntFormula.Forces (HeytingSpectrum.kripkeValuation v) F φ := by
    by_contra! h; exact hne ((HeytingSpectrum.validInKripke_kripkeValuation_iff v φ).mp h)
  exact ⟨HeytingSpectrum H, inferInstance, inferInstance, HeytingSpectrum.kripkeValuation v, F, hF⟩

/-- Universe-polymorphic finite Heyting algebra completeness across `Type v`: `∅ ⊢_IPC φ` holds if
and only if `φ.eval v = ⊤` in every finite Heyting algebra `H : Type v`. -/
theorem iff_forall_finite_heyting_eval_eq_top_univ :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (H : Type v) [HeytingAlgebra H] [Finite H] (v : P → H), φ.eval v = ⊤ := by
  refine ⟨fun h _ _ _ v ↦ h.eval_eq_top (IntFormula.modelsTheory_empty v), fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨H, _, _, v, hne⟩ := exists_finite_heyting_countermodel_of_not_intProvable hnot
  let e : ULift.{v, 0} H ≃ H := Equiv.ulift
  have htop := @hall (ULift.{v, 0} H) e.heytingAlgebra inferInstance (e.symm ∘ v)
  exact hne (e.symm.injective ((IntFormula.eval_equiv_heytingAlgebra e v φ).symm.trans htop))

/-- Finite Heyting algebra completeness (`Type 0` formulation): `∅ ⊢_IPC φ` holds if and only if
`φ.eval v = ⊤` in every finite Heyting algebra `H : Type`. -/
theorem iff_forall_finite_heyting_eval_eq_top :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (H : Type) [HeytingAlgebra H] [Finite H] (v : P → H), φ.eval v = ⊤ :=
  iff_forall_finite_heyting_eval_eq_top_univ.{u, 0}

/-- Universe-polymorphic finite Kripke poset completeness across `Type v`: `∅ ⊢_IPC φ` holds if
and only if `φ` is Kripke-valid on every finite partially ordered frame `W : Type v`. -/
theorem iff_forall_finite_poset_kripkeValidOn_univ :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type v) [PartialOrder W] [Finite W], IntFormula.KripkeValidOn W φ := by
  refine ⟨fun h _ _ _ ↦ h.kripkeValidOn, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨W, _, _, V, w, hnw⟩ := exists_finite_kripke_countermodel_of_not_intProvable hnot
  let e : ULift.{v, 0} W ≃o W := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
  exact hnw (IntFormula.KripkeValidOn.of_surjective_pseudoEpimorphism
    e e.surjective (@hall (ULift.{v, 0} W) _ _) V w)

/-- Finite Kripke poset completeness (`Type 0` formulation): `∅ ⊢_IPC φ` holds if and only if `φ`
is Kripke-valid on every finite partially ordered frame `W : Type`. -/
theorem iff_forall_finite_poset_kripkeValidOn :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (W : Type) [PartialOrder W] [Finite W], IntFormula.KripkeValidOn W φ :=
  iff_forall_finite_poset_kripkeValidOn_univ.{u, 0}

/-- Five-way `List.TFAE` for the finite Heyting and Kripke model property of `IntProvable`. -/
theorem fmp_tfae (φ : IntFormula P) :
    [IntProvable (∅ : Set (IntFormula P)) φ,
      ∀ (H : Type) [HeytingAlgebra H] [Finite H] (v : P → H), φ.eval v = ⊤,
      ∀ (H : Type u) [HeytingAlgebra H] [Finite H] (v : P → H), φ.eval v = ⊤,
      ∀ (W : Type) [PartialOrder W] [Finite W], IntFormula.KripkeValidOn W φ,
      ∀ (W : Type u) [PartialOrder W] [Finite W], IntFormula.KripkeValidOn W φ].TFAE := by
  tfae_have 1 ↔ 2 := iff_forall_finite_heyting_eval_eq_top
  tfae_have 1 ↔ 3 := iff_forall_finite_heyting_eval_eq_top_univ
  tfae_have 1 ↔ 4 := iff_forall_finite_poset_kripkeValidOn
  tfae_have 1 ↔ 5 := iff_forall_finite_poset_kripkeValidOn_univ; tfae_finish
end FiniteModelProperty
end IntProvable

/-! ### Superintuitionistic Kripke Frame Correspondence and Finite Poset Separations -/

namespace Order
section FrameProperties
variable (W : Type*) [Preorder W]
/-- Upward linearity: whenever `w ≤ u` and `w ≤ v`, one has `u ≤ v` or `v ≤ u`. -/
def IsUpwardLinear : Prop := ∀ ⦃w u v : W⦄, w ≤ u → w ≤ v → u ≤ v ∨ v ≤ u

/-- Definitional unfolding of `Order.IsUpwardLinear`. -/
lemma isUpwardLinear_def : IsUpwardLinear W = ∀ ⦃w u v : W⦄, w ≤ u → w ≤ v → u ≤ v ∨ v ≤ u := rfl

/-- Characterization of `Order.IsUpwardLinear W` via comparability above every world `w`. -/
@[simp, grind =] theorem isUpwardLinear_iff :
    IsUpwardLinear W ↔ ∀ ⦃w u v : W⦄, w ≤ u → w ≤ v → u ≤ v ∨ v ≤ u := Iff.rfl

/-- Every linear order is upward linear. -/
theorem isUpwardLinear_of_linearOrder {L : Type*} [LinearOrder L] : IsUpwardLinear L :=
  fun _ u v _ _ ↦ le_total u v

/-- Upward directedness above every world: `w ≤ u` and `w ≤ v` admit a common upper bound `z`. -/
def IsUpwardDirectedAbove : Prop := ∀ ⦃w u v : W⦄, w ≤ u → w ≤ v → ∃ z : W, u ≤ z ∧ v ≤ z

/-- Definitional unfolding of `Order.IsUpwardDirectedAbove`. -/
lemma isUpwardDirectedAbove_def :
    IsUpwardDirectedAbove W = ∀ ⦃w u v : W⦄, w ≤ u → w ≤ v → ∃ z : W, u ≤ z ∧ v ≤ z := rfl

/-- Characterization of `Order.IsUpwardDirectedAbove W` via upper bounds above every world `w`. -/
@[simp, grind =] theorem isUpwardDirectedAbove_iff :
    IsUpwardDirectedAbove W ↔ ∀ ⦃w u v : W⦄, w ≤ u → w ≤ v → ∃ z : W, u ≤ z ∧ v ≤ z := Iff.rfl
variable {W}
/-- Every upward-linear preorder is upward directed above every world. -/
theorem IsUpwardLinear.isUpwardDirectedAbove (h : IsUpwardLinear W) : IsUpwardDirectedAbove W :=
  fun _ u v hwu hwv ↦ (h hwu hwv).elim (fun huv ↦ ⟨v, huv, le_rfl⟩) (fun hvu ↦ ⟨u, le_rfl, hvu⟩)

/-- Every semilattice-sup is upward directed above every world. -/
theorem isUpwardDirectedAbove_of_semilatticeSup {S : Type*} [SemilatticeSup S] :
    IsUpwardDirectedAbove S := fun _ u v _ _ ↦ ⟨u ⊔ v, le_sup_left, le_sup_right⟩
end FrameProperties
end Order

namespace IntFormula
section SuperintuitionisticFormulas
variable {P : Type u}
/-- Dummett's Gödel–Dummett prelinearity formula `(φ → ψ) ∨ (ψ → φ)`. -/
def dummett (φ ψ : IntFormula P) : IntFormula P := (φ.imp ψ).or (ψ.imp φ)

/-- Definitional unfolding of Dummett's formula `IntFormula.dummett`. -/
@[grind =] lemma dummett_def (φ ψ : IntFormula P) : dummett φ ψ = (φ.imp ψ).or (ψ.imp φ) := rfl

/-- Variable renaming commutes with `IntFormula.dummett`. -/
@[simp, grind =] lemma map_dummett {Q : Type v} (f : P → Q) (φ ψ : IntFormula P) :
    (dummett φ ψ).map f = dummett (φ.map f) (ψ.map f) := rfl

/-- Simultaneous substitution commutes with `IntFormula.dummett`. -/
@[simp, grind =] lemma bind_dummett {Q : Type v} (σ : P → IntFormula Q) (φ ψ : IntFormula P) :
    (dummett φ ψ).bind σ = dummett (φ.bind σ) (ψ.bind σ) := rfl

/-- Jankov–De Morgan weak excluded middle formula `¬φ ∨ ¬¬φ`. -/
def weakEM (φ : IntFormula P) : IntFormula P := φ.neg.or φ.neg.neg

/-- Definitional unfolding of weak excluded middle `IntFormula.weakEM`. -/
@[grind =] lemma weakEM_def (φ : IntFormula P) : weakEM φ = φ.neg.or φ.neg.neg := rfl

/-- Variable renaming commutes with `IntFormula.weakEM`. -/
@[simp, grind =] lemma map_weakEM {Q : Type v} (f : P → Q) (φ : IntFormula P) :
    (weakEM φ).map f = weakEM (φ.map f) := rfl

/-- Simultaneous substitution commutes with `IntFormula.weakEM`. -/
@[simp, grind =] lemma bind_weakEM {Q : Type v} (σ : P → IntFormula Q) (φ : IntFormula P) :
    (weakEM φ).bind σ = weakEM (φ.bind σ) := rfl
end SuperintuitionisticFormulas
end IntFormula

section FrameCorrespondence
variable {P : Type u} {W : Type*} [Preorder W]
/-- Dummett frame soundness: on an upward-linear preorder `W`, every instance `(φ → ψ) ∨ (ψ → φ)`
is Kripke-valid on `W`. -/
theorem Order.IsUpwardLinear.kripkeValidOn_dummett (hlin : Order.IsUpwardLinear W)
    (φ ψ : IntFormula P) : IntFormula.KripkeValidOn W (IntFormula.dummett φ ψ) := fun V w ↦ by
  classical
  rw [IntFormula.dummett_def, IntFormula.forces_or]
  by_contra hnot
  rw [not_or, IntFormula.forces_imp, IntFormula.forces_imp] at hnot; push Not at hnot
  rcases hnot with ⟨⟨u, hwu, huφ, huψ⟩, ⟨v, hwv, hvψ, hvφ⟩⟩
  exact (hlin hwu hwv).elim (fun huv ↦ hvφ (huφ.mono huv)) (fun hvu ↦ huψ (hvψ.mono hvu))

/-- Dummett frame completeness: if `p ≠ q` in `P` and `(p → q) ∨ (q → p)` is Kripke-valid on `W`,
then `W` is upward linear. -/
theorem IntFormula.isUpwardLinear_of_kripkeValidOn_dummett {p q : P} (hpq : p ≠ q)
    (hvalid : IntFormula.KripkeValidOn W (IntFormula.dummett (.var p) (.var q))) :
    Order.IsUpwardLinear W := fun w u v hwu hwv ↦ by
  classical
  let V : P → UpperSet W := fun r ↦
    if r = p then UpperSet.Ici u else if r = q then UpperSet.Ici v else ⊤
  have hVp : V p = UpperSet.Ici u := by simp [V]
  have hVq : V q = UpperSet.Ici v := by simp [V, hpq.symm]
  rcases hvalid V w with h₁ | h₂
  · exact Or.inr (by simpa [hVq] using (h₁ hwu (by simp [hVp]) : u ∈ V q))
  · exact Or.inl (by simpa [hVp] using (h₂ hwv (by simp [hVq]) : v ∈ V p))

/-- Bidirectional frame correspondence for Dummett's prelinearity law over `[Nontrivial P]`. -/
theorem Order.isUpwardLinear_iff_forall_kripkeValidOn_dummett (P : Type u) [Nontrivial P] :
    Order.IsUpwardLinear W ↔
      ∀ φ ψ : IntFormula P, IntFormula.KripkeValidOn W (IntFormula.dummett φ ψ) := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  exact ⟨fun h φ ψ ↦ h.kripkeValidOn_dummett φ ψ,
    fun hall ↦ IntFormula.isUpwardLinear_of_kripkeValidOn_dummett hpq (hall (.var p) (.var q))⟩

/-- Jankov–De Morgan frame soundness: on any preorder `W` upward directed above every world, every
instance `¬φ ∨ ¬¬φ` of weak excluded middle is Kripke-valid on `W`. -/
theorem Order.IsUpwardDirectedAbove.kripkeValidOn_weakEM (hdir : Order.IsUpwardDirectedAbove W)
    (φ : IntFormula P) : IntFormula.KripkeValidOn W (IntFormula.weakEM φ) := fun V w ↦ by
  classical
  rw [IntFormula.weakEM_def, IntFormula.forces_or]
  by_cases hneg : IntFormula.Forces V w φ.neg
  · exact Or.inl hneg
  · right; rw [IntFormula.forces_neg] at hneg ⊢; push Not at hneg; rcases hneg with ⟨u, hwu, huφ⟩
    exact fun v hwv hvneg ↦ let ⟨z, huz, hvz⟩ := hdir hwu hwv; hvneg hvz (huφ.mono huz)

/-- Jankov–De Morgan frame completeness: if `¬p ∨ ¬¬p` is Kripke-valid on `W` for some `p : P`,
then `W` is upward directed above every world. -/
theorem IntFormula.isUpwardDirectedAbove_of_kripkeValidOn_weakEM (p : P)
    (hvalid : IntFormula.KripkeValidOn W (IntFormula.weakEM (.var p))) :
    Order.IsUpwardDirectedAbove W := fun w u v hwu hwv ↦ by
  classical
  let V : P → UpperSet W := fun r ↦ if r = p then UpperSet.Ici u else ⊤
  have hVp : V p = UpperSet.Ici u := by simp [V]
  rcases hvalid V w with hneg | hnn
  · exact (hneg hwu (by simp [hVp])).elim
  · by_contra hno; push Not at hno
    exact hnn hwv fun z hvz hzp ↦ hno z (by simpa [IntFormula.forces_var, hVp] using hzp) hvz

/-- Exact bidirectional frame correspondence for weak excluded middle over `[Nonempty P]`. -/
theorem Order.isUpwardDirectedAbove_iff_forall_kripkeValidOn_weakEM (P : Type u) [Nonempty P] :
    Order.IsUpwardDirectedAbove W ↔
      ∀ φ : IntFormula P, IntFormula.KripkeValidOn W (IntFormula.weakEM φ) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨fun h φ ↦ h.kripkeValidOn_weakEM φ,
    fun hall ↦ IntFormula.isUpwardDirectedAbove_of_kripkeValidOn_weakEM p (hall (.var p))⟩

namespace IntFormula
/-- On a symmetric preorder `(W, ≤)`, every instance `φ ∨ ¬φ` of excluded middle is Kripke-valid. -/
theorem kripkeValidOn_em_of_symm (hsym : Std.Symm ((· ≤ ·) : W → W → Prop))
    (φ : IntFormula P) : KripkeValidOn W (φ.or φ.neg) := fun V w ↦ by
  classical
  exact if hw : Forces V w φ then Or.inl hw
    else Or.inr fun u hwu huφ ↦ hw (huφ.mono (hsym.symm w u hwu))

/-- On a symmetric preorder `(W, ≤)`, every instance `¬¬φ → φ` of double-negation elimination is
Kripke-valid. -/
theorem kripkeValidOn_dne_of_symm (hsym : Std.Symm ((· ≤ ·) : W → W → Prop))
    (φ : IntFormula P) : KripkeValidOn W (φ.neg.neg.imp φ) := fun V _ u _ hunn ↦ by
  classical
  by_contra hnu
  exact hunn le_rfl fun v huv hvφ ↦ hnu (hvφ.mono (hsym.symm u v huv))

/-- If `p ∨ ¬p` is Kripke-valid on `W` for some `p : P`, then `(W, ≤)` is symmetric. -/
theorem symm_of_kripkeValidOn_em (p : P)
    (hvalid : KripkeValidOn W ((var p).or (var p).neg)) :
    Std.Symm ((· ≤ ·) : W → W → Prop) := ⟨fun w u hwu ↦ by
  classical
  let V : P → UpperSet W := fun r ↦ if r = p then UpperSet.Ici u else ⊤
  have hVp : V p = UpperSet.Ici u := by simp [V]
  rcases hvalid V w with hwp | hwneg
  · simpa [Forces, hVp] using hwp
  · exact (hwneg hwu (by simp [Forces, hVp])).elim⟩

/-- If `¬¬p → p` is Kripke-valid on `W` for some `p : P`, then `(W, ≤)` is symmetric. -/
theorem symm_of_kripkeValidOn_dne (p : P)
    (hvalid : KripkeValidOn W ((var p).neg.neg.imp (var p))) :
    Std.Symm ((· ≤ ·) : W → W → Prop) := ⟨fun w u hwu ↦ by
  classical
  have hwu' : w ≤ u := hwu; by_contra hnot
  let U : UpperSet W := ⟨{z : W | ¬ z ≤ w}, fun a b hab ha hbw ↦ ha (hab.trans hbw)⟩
  let V : P → UpperSet W := fun r ↦ if r = p then U else ⊤; have hVp : V p = U := by simp [V]
  have hwnn : Forces V w (var p).neg.neg := fun v _ hvneg ↦ by
    by_cases hvw : v ≤ w
    · have huV : Forces V u (var p) := by rw [forces_var, hVp]; exact hnot
      exact @hvneg u (hvw.trans hwu') huV
    · have hvV : Forces V v (var p) := by rw [forces_var, hVp]; exact hvw
      exact @hvneg v le_rfl hvV
  have hwp : w ∈ U := by simpa [Forces, hVp] using hvalid V w le_rfl hwnn
  exact hwp le_rfl⟩

variable (W) in
/-- Four-way equivalence (`List.TFAE`) characterizing classical collapse on a preorder `(W, ≤)`
with `p : P`: symmetry of `(· ≤ ·)`, validity of `p ∨ ¬p`, validity of `¬¬p → p`, and validity of
all instances `φ ∨ ¬φ`. -/
theorem symm_kripkeValidOn_tfae (p : P) :
    [Std.Symm ((· ≤ ·) : W → W → Prop),
      KripkeValidOn W ((var p).or (var p).neg),
      KripkeValidOn W ((var p).neg.neg.imp (var p)),
      ∀ φ : IntFormula P, KripkeValidOn W (φ.or φ.neg)].TFAE := by
  tfae_have 1 → 4 := kripkeValidOn_em_of_symm; tfae_have 4 → 2 := fun h ↦ h (var p)
  tfae_have 2 → 1 := symm_of_kripkeValidOn_em p
  tfae_have 1 → 3 := fun h ↦ kripkeValidOn_dne_of_symm h (var p)
  tfae_have 3 → 1 := symm_of_kripkeValidOn_dne p; tfae_finish
end IntFormula
end FrameCorrespondence

/-! ### Concrete Finite Poset Separation Witnesses (`ForkPoset` and `Bool × Bool`) -/

namespace Order
/-- Three-world fork poset $W_{\mathrm{fork}} = \{\mathrm{root}, \mathrm{left}, \mathrm{right}\}$
realized canonically as `WithBot (Σ _ : Bool, PUnit)`, with $\mathrm{root} < \mathrm{left}$,
$\mathrm{root} < \mathrm{right}$, and $\mathrm{left}, \mathrm{right}$ incomparable. -/
abbrev ForkPoset : Type := WithBot (Σ _ : Bool, PUnit)

namespace ForkPoset
/-- Bottom root world below both `left` and `right`. -/
def root : ForkPoset := ⊥

/-- First incomparable maximal branch world. -/
def left : ForkPoset := (⟨false, ()⟩ : Σ _ : Bool, PUnit)

/-- Second incomparable maximal branch world. -/
def right : ForkPoset := (⟨true, ()⟩ : Σ _ : Bool, PUnit)

/-- The root world of `Order.ForkPoset` is below every world. -/
@[simp] lemma root_le (x : ForkPoset) : root ≤ x := bot_le

/-- `ForkPoset.left` is not below `ForkPoset.right`. -/
lemma not_left_le_right : ¬ (left ≤ right) := by
  rw [left, right, WithBot.coe_le_coe, Sigma.le_def]
  rintro ⟨h, _⟩
  exact Bool.false_ne_true h

/-- `ForkPoset.right` is not below `ForkPoset.left`. -/
lemma not_right_le_left : ¬ (right ≤ left) := by
  rw [left, right, WithBot.coe_le_coe, Sigma.le_def]
  rintro ⟨h, _⟩
  exact Bool.false_ne_true h.symm

/-- Characterization of worlds below `ForkPoset.left`: only `root` and `left`. -/
@[simp, grind =] lemma le_left_iff {x : ForkPoset} : x ≤ left ↔ x = root ∨ x = left := by
  induction x using WithBot.recBotCoe with
  | bot => simp [root]
  | coe a =>
    rcases a with ⟨b, ⟨⟩⟩
    cases b
    · simp [left]
    · simp [left, root, WithBot.coe_le_coe, Sigma.le_def]

/-- Characterization of worlds below `ForkPoset.right`: only `root` and `right`. -/
@[simp, grind =] lemma le_right_iff {x : ForkPoset} : x ≤ right ↔ x = root ∨ x = right := by
  induction x using WithBot.recBotCoe with
  | bot => simp [root]
  | coe a =>
    rcases a with ⟨b, ⟨⟩⟩
    cases b
    · simp [right, root, WithBot.coe_le_coe, Sigma.le_def]
    · simp [right]

/-- `Order.ForkPoset` is not upward directed above every world (`left` and `right` have no common
upper bound above `root`). -/
theorem not_isUpwardDirectedAbove : ¬ IsUpwardDirectedAbove ForkPoset := fun hdir ↦ by
  obtain ⟨z, hzl, hzr⟩ := hdir (root_le left) (root_le right)
  induction z using WithBot.recBotCoe with
  | bot => exact not_left_le_right (hzl.trans (root_le right))
  | coe a =>
    rcases a with ⟨b, ⟨⟩⟩
    cases b
    · exact not_right_le_left hzr
    · exact not_left_le_right hzl

/-- `Order.ForkPoset` is not upward linear (`left` and `right` are incomparable above `root`). -/
theorem not_isUpwardLinear : ¬ IsUpwardLinear ForkPoset :=
  fun hlin ↦ not_isUpwardDirectedAbove hlin.isUpwardDirectedAbove

/-- Weak excluded middle `¬p ∨ ¬¬p` fails on `Order.ForkPoset`. -/
theorem not_kripkeValidOn_weakEM {P : Type u} (p : P) :
    ¬ IntFormula.KripkeValidOn ForkPoset (IntFormula.weakEM (.var p)) :=
  fun h ↦ not_isUpwardDirectedAbove (IntFormula.isUpwardDirectedAbove_of_kripkeValidOn_weakEM p h)

/-- Dummett's law `(p → q) ∨ (q → p)` for `p ≠ q` fails on `Order.ForkPoset`. -/
theorem not_kripkeValidOn_dummett {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntFormula.KripkeValidOn ForkPoset (IntFormula.dummett (.var p) (.var q)) :=
  fun h ↦ not_isUpwardLinear (IntFormula.isUpwardLinear_of_kripkeValidOn_dummett hpq h)
end ForkPoset

/-- The four-world diamond poset `Bool × Bool` is upward directed above every world. -/
theorem isUpwardDirectedAbove_bool_prod : IsUpwardDirectedAbove (Bool × Bool) :=
  isUpwardDirectedAbove_of_semilatticeSup

/-- The four-world diamond poset `Bool × Bool` is not upward linear (`(true, false)` and
`(false, true)` are incomparable above `(false, false)`). -/
theorem not_isUpwardLinear_bool_prod : ¬ IsUpwardLinear (Bool × Bool) := fun hlin ↦ by
  rcases hlin (⟨Bool.false_le true, le_rfl⟩ : (false, false) ≤ (true, false))
    (⟨le_rfl, Bool.false_le true⟩ : (false, false) ≤ (false, true)) with hle | hge
  · exact (by decide : ¬ ((true : Bool) ≤ false)) hle.1
  · exact (by decide : ¬ ((true : Bool) ≤ false)) hge.2

/-- Every instance of weak excluded middle `¬φ ∨ ¬¬φ` is Kripke-valid on `Bool × Bool`. -/
theorem kripkeValidOn_weakEM_bool_prod {P : Type u} (φ : IntFormula P) :
    IntFormula.KripkeValidOn (Bool × Bool) (IntFormula.weakEM φ) :=
  isUpwardDirectedAbove_bool_prod.kripkeValidOn_weakEM φ

/-- Dummett's law `(p → q) ∨ (q → p)` for `p ≠ q` is refuted on `Bool × Bool`, separating the
Jankov–De Morgan logic $\mathbf{KC}$ from Gödel–Dummett logic $\mathbf{LC}$. -/
theorem not_kripkeValidOn_dummett_bool_prod {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntFormula.KripkeValidOn (Bool × Bool) (IntFormula.dummett (.var p) (.var q)) :=
  fun h ↦ not_isUpwardLinear_bool_prod (IntFormula.isUpwardLinear_of_kripkeValidOn_dummett hpq h)

/-- Positive `[Nontrivial]` witness for `Order.IsUpwardLinear` on `Bool`. -/
theorem exists_nontrivial_isUpwardLinear :
    ∃ (W : Type) (_ : PartialOrder W) (_ : Nontrivial W), IsUpwardLinear W :=
  ⟨Bool, inferInstance, inferInstance, isUpwardLinear_of_linearOrder⟩

/-- Negative `[Nontrivial]` witness for `Order.IsUpwardLinear` on `Bool × Bool`. -/
theorem exists_nontrivial_not_isUpwardLinear :
    ∃ (W : Type) (_ : PartialOrder W) (_ : Nontrivial W), ¬ IsUpwardLinear W :=
  ⟨Bool × Bool, inferInstance, inferInstance, not_isUpwardLinear_bool_prod⟩

/-- Positive `[Nontrivial]` witness for `Order.IsUpwardDirectedAbove` on `Bool × Bool`. -/
theorem exists_nontrivial_isUpwardDirectedAbove :
    ∃ (W : Type) (_ : PartialOrder W) (_ : Nontrivial W), IsUpwardDirectedAbove W :=
  ⟨Bool × Bool, inferInstance, inferInstance, isUpwardDirectedAbove_bool_prod⟩

/-- Negative `[Nontrivial]` witness for `Order.IsUpwardDirectedAbove` on `Order.ForkPoset`. -/
theorem exists_nontrivial_not_isUpwardDirectedAbove :
    ∃ (W : Type) (_ : PartialOrder W) (_ : Nontrivial W), ¬ IsUpwardDirectedAbove W :=
  ⟨ForkPoset, inferInstance,
    ⟨⟨ForkPoset.root, ForkPoset.left, WithBot.bot_ne_coe⟩⟩,
    ForkPoset.not_isUpwardDirectedAbove⟩

/-- Consequently, for `p ≠ q`, Dummett's formula `(p → q) ∨ (q → p)` is not intuitionistically
provable from `∅`. -/
theorem _root_.IntProvable.not_intProvable_empty_dummett {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬ IntProvable (∅ : Set (IntFormula P)) (IntFormula.dummett (.var p) (.var q)) :=
  fun h ↦ not_kripkeValidOn_dummett_bool_prod hpq h.kripkeValidOn

/-- Consequently, weak excluded middle `¬p ∨ ¬¬p` is not intuitionistically provable from `∅`. -/
theorem _root_.IntProvable.not_intProvable_empty_weakEM {P : Type u} (p : P) :
    ¬ IntProvable (∅ : Set (IntFormula P)) (IntFormula.weakEM (.var p)) :=
  fun h ↦ ForkPoset.not_kripkeValidOn_weakEM p h.kripkeValidOn
end Order
