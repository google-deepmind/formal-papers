module

public import PaperLib.ModelTheory.Semantics.Preservation
public import TauCeti.ModelTheory.Infinitary.QuantifierClass
public import TauCeti.ModelTheory.Infinitary.Theory

import PaperLib.ModelTheory.Infinitary.Basic
import TauCeti.ModelTheory.Infinitary.FormationClosed

/-!
# Semantic Equivalence, Positive Existential, Basic, and Positive-Primitive Infinitary Formulas

This module develops semantic equivalence (`EquivTo`, `EquivModTheory`), positive existential
syntax (`IsPositiveExistential`), and basic and positive-primitive formulas (`IsBasic`,
`IsPositivePrimitive`, `IsPrenexPP`) for infinitary first-order logic $\mathcal{L}_{\infty\omega}$
and $\mathcal{L}_{\omega_1\omega}$ built on `FirstOrder.Language.BoundedFormulaInf`, together with
exact bridges to finitary positive existential formulas and conjunctions of atoms along
`BoundedFormula.toInf` and `BoundedFormula.toOmega`.

## Main declarations

- `FirstOrder.Language.BoundedFormulaInf.EquivTo`,
  `FirstOrder.Language.BoundedFormulaInf.EquivModTheory`: universe-polymorphic logical equivalence
  across all $\mathcal{L}$-structures in universe $w$ and semantic equivalence modulo a set of
  $\mathcal{L}_{\infty\omega}$ sentences, with congruences and separation witnesses.
- `FirstOrder.Language.BoundedFormulaInf.IsPositiveExistential`,
  `FirstOrder.Language.BoundedFormulaInf.IsPositiveExistential.realize_hom`,
  `FirstOrder.Language.BoundedFormulaInf.IsPositiveExistential.realize_sentenceInf_hom`: positive
  existential $\mathcal{L}_{\infty\omega}$ formulas, closure rules, forward preservation along
  arbitrary $\mathcal{L}$-homomorphisms, and separation from `IsExistential` over every language.
- `FirstOrder.Language.BoundedFormulaInf.IsBasic`,
  `FirstOrder.Language.BoundedFormulaInf.IsPositivePrimitive`,
  `FirstOrder.Language.BoundedFormulaInf.IsPrenexPP`,
  `FirstOrder.Language.BoundedFormulaInf.countable_setOf_isBasic`,
  `FirstOrder.Language.BoundedFormulaInf.IsPositivePrimitive.exists_isPrenexPP_realize_iff`:
  basic, positive-primitive, and prenex positive-primitive formulas, countability over countable
  signatures, and the universe-polymorphic prenex positive-primitive normal form theorem.
- `FirstOrder.Language.BoundedFormula.IsPositiveExistential.toInf`,
  `FirstOrder.Language.BoundedFormula.IsPositiveExistential.toOmega`,
  `FirstOrder.Language.BoundedFormula.isPositiveExistential_toInf_iff`,
  `FirstOrder.Language.BoundedFormula.isPositiveExistential_toOmega_iff`,
  `FirstOrder.Language.BoundedFormula.IsConjAtoms.isBasic_toInf`,
  `FirstOrder.Language.BoundedFormula.isBasic_toInf_iff`,
  `FirstOrder.Language.BoundedFormula.isBasic_toOmega_iff`: exact `iff` bridges identifying
  finitary positive existential formulas and finitary conjunctions of atoms with their infinitary
  counterparts along `BoundedFormula.toInf` and `BoundedFormula.toOmega`.

## References

* Matthew Harrison-Trainor, Miles Kretschmer, *Infinitary Logic Has No Expressive Efficiency
  Over Finitary Logic*, arXiv:2209.05615 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.Language.BoundedFormulaInf

/-! ### 1. Semantic equivalence and equivalence modulo a theory -/

/-- Semantic equivalence of two infinitary bounded formulas across all $\mathcal{L}$-structures in
universe $w$. -/
def EquivTo.{u, v, uι, u', w} {L : Language.{u, v}} {ι : Type uι} {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormulaInf ι α n) : Prop :=
  ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
    φ.Realize v xs ↔ ψ.Realize v xs

section EquivTo
universe u v uι u' w
variable {L : Language.{u, v}} {ι : Type uι} {α : Type u'} {n : ℕ}

/-- Definitional unfolding of `EquivTo`. -/
theorem equivTo_def (φ ψ : L.BoundedFormulaInf ι α n) :
    EquivTo.{u, v, uι, u', w} φ ψ = ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
      φ.Realize v xs ↔ ψ.Realize v xs := rfl

/-- Characterization of semantic equivalence `EquivTo` across all structures in universe $w$. -/
@[grind =]
theorem equivTo_iff {φ ψ : L.BoundedFormulaInf ι α n} :
    EquivTo.{u, v, uι, u', w} φ ψ ↔ ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
      φ.Realize v xs ↔ ψ.Realize v xs := Iff.rfl

/-- Reflexivity of semantic equivalence `EquivTo`. -/
@[refl]
protected theorem EquivTo.refl (φ : L.BoundedFormulaInf ι α n) :
    EquivTo.{u, v, uι, u', w} φ φ :=
  fun _ _ _ _ ↦ Iff.rfl

/-- Symmetry of semantic equivalence `EquivTo`. -/
@[symm]
protected theorem EquivTo.symm {φ ψ : L.BoundedFormulaInf ι α n}
    (h : EquivTo.{u, v, uι, u', w} φ ψ) : EquivTo.{u, v, uι, u', w} ψ φ :=
  fun M _ v xs ↦ (h M v xs).symm

/-- Transitivity of semantic equivalence `EquivTo`. -/
@[trans]
protected theorem EquivTo.trans {φ ψ χ : L.BoundedFormulaInf ι α n}
    (h₁ : EquivTo.{u, v, uι, u', w} φ ψ) (h₂ : EquivTo.{u, v, uι, u', w} ψ χ) :
    EquivTo.{u, v, uι, u', w} φ χ :=
  fun M _ v xs ↦ (h₁ M v xs).trans (h₂ M v xs)

/-- Semantic equivalence across universe $w$ forms an equivalence relation on infinitary bounded
formulas. -/
theorem equivalence_equivTo : Equivalence (@EquivTo.{u, v, uι, u', w} L ι α n) :=
  ⟨EquivTo.refl, EquivTo.symm, EquivTo.trans⟩

/-- Negation congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.not {φ ψ : L.BoundedFormulaInf ι α n}
    (h : EquivTo.{u, v, uι, u', w} φ ψ) : EquivTo.{u, v, uι, u', w} φ.not ψ.not :=
  fun M _ v xs ↦ by simp only [realize_not, h M v xs]

/-- Implication congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.imp {φ₁ φ₂ ψ₁ ψ₂ : L.BoundedFormulaInf ι α n}
    (hφ : EquivTo.{u, v, uι, u', w} φ₁ φ₂) (hψ : EquivTo.{u, v, uι, u', w} ψ₁ ψ₂) :
    EquivTo.{u, v, uι, u', w} (φ₁.imp ψ₁) (φ₂.imp ψ₂) :=
  fun M _ v xs ↦ by simp only [realize_imp, hφ M v xs, hψ M v xs]

/-- Binary conjunction congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.inf {φ₁ φ₂ ψ₁ ψ₂ : L.BoundedFormulaInf ι α n}
    (hφ : EquivTo.{u, v, uι, u', w} φ₁ φ₂) (hψ : EquivTo.{u, v, uι, u', w} ψ₁ ψ₂) :
    EquivTo.{u, v, uι, u', w} (φ₁ ⊓ ψ₁) (φ₂ ⊓ ψ₂) :=
  fun M _ v xs ↦ by simp only [realize_inf, hφ M v xs, hψ M v xs]

/-- Binary disjunction congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.sup {φ₁ φ₂ ψ₁ ψ₂ : L.BoundedFormulaInf ι α n}
    (hφ : EquivTo.{u, v, uι, u', w} φ₁ φ₂) (hψ : EquivTo.{u, v, uι, u', w} ψ₁ ψ₂) :
    EquivTo.{u, v, uι, u', w} (φ₁ ⊔ ψ₁) (φ₂ ⊔ ψ₂) :=
  fun M _ v xs ↦ by simp only [realize_sup, hφ M v xs, hψ M v xs]

/-- Biconditional congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.iff {φ₁ φ₂ ψ₁ ψ₂ : L.BoundedFormulaInf ι α n}
    (hφ : EquivTo.{u, v, uι, u', w} φ₁ φ₂) (hψ : EquivTo.{u, v, uι, u', w} ψ₁ ψ₂) :
    EquivTo.{u, v, uι, u', w} (φ₁.iff ψ₁) (φ₂.iff ψ₂) :=
  fun M _ v xs ↦ by simp only [realize_iff, hφ M v xs, hψ M v xs]

/-- Infinitary conjunction congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.iInf {φs ψs : ι → L.BoundedFormulaInf ι α n}
    (h : ∀ i, EquivTo.{u, v, uι, u', w} (φs i) (ψs i)) :
    EquivTo.{u, v, uι, u', w} (iInf φs) (iInf ψs) :=
  fun M _ v xs ↦ by simp only [realize_iInf, forall_congr' fun i ↦ h i M v xs]

/-- Infinitary disjunction congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.iSup {φs ψs : ι → L.BoundedFormulaInf ι α n}
    (h : ∀ i, EquivTo.{u, v, uι, u', w} (φs i) (ψs i)) :
    EquivTo.{u, v, uι, u', w} (iSup φs) (iSup ψs) :=
  fun M _ v xs ↦ by simp only [realize_iSup, exists_congr fun i ↦ h i M v xs]

/-- Universal quantifier congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.all {φ ψ : L.BoundedFormulaInf ι α (n + 1)}
    (h : EquivTo.{u, v, uι, u', w} φ ψ) : EquivTo.{u, v, uι, u', w} φ.all ψ.all :=
  fun M _ v xs ↦ by simp only [realize_all, forall_congr' fun y ↦ h M v (Fin.snoc xs y)]

/-- Existential quantifier congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.ex {φ ψ : L.BoundedFormulaInf ι α (n + 1)}
    (h : EquivTo.{u, v, uι, u', w} φ ψ) : EquivTo.{u, v, uι, u', w} φ.ex ψ.ex :=
  fun M _ v xs ↦ by simp only [realize_ex, exists_congr fun y ↦ h M v (Fin.snoc xs y)]

/-- Full universal closure congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.alls {m : ℕ} : ∀ {φ ψ : L.BoundedFormulaInf ι α m},
    EquivTo.{u, v, uι, u', w} φ ψ → EquivTo.{u, v, uι, u', w} φ.alls ψ.alls := by
  induction m with
  | zero => intro _ _ h; simpa only [alls_zero] using h
  | succ _ ih => intro _ _ h; simpa only [alls_succ] using ih h.all

/-- Full existential closure congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.exs {m : ℕ} : ∀ {φ ψ : L.BoundedFormulaInf ι α m},
    EquivTo.{u, v, uι, u', w} φ ψ → EquivTo.{u, v, uι, u', w} φ.exs ψ.exs := by
  induction m with
  | zero => intro _ _ h; simpa only [exs_zero] using h
  | succ _ ih => intro _ _ h; simpa only [exs_succ] using ih h.ex

/-- Iterated trailing existential quantifier congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.exsLast {k : ℕ} : ∀ {φ ψ : L.BoundedFormulaInf ι α (n + k)},
    EquivTo.{u, v, uι, u', w} φ ψ → EquivTo.{u, v, uι, u', w} φ.exsLast ψ.exsLast := by
  induction k with
  | zero => intro _ _ h; simpa only [exsLast_zero] using h
  | succ _ ih => intro _ _ h; simpa only [exsLast_succ] using ih h.ex

/-- Bound-variable relabeling congruence for semantic equivalence `EquivTo`. -/
protected theorem EquivTo.mapBound {m k : ℕ} (f : Fin m → Fin k) {φ ψ : L.BoundedFormulaInf ι α m}
    (h : EquivTo.{u, v, uι, u', w} φ ψ) :
    EquivTo.{u, v, uι, u', w} (φ.mapBound f) (ψ.mapBound f) :=
  fun M _ v xs ↦ by simp only [realize_mapBound, h M v (xs ∘ f)]
end EquivTo

/-- Semantic equivalence of two infinitary bounded formulas modulo a set $T$ of
$\mathcal{L}_{\infty\omega}$ sentences across all models of $T$ in universe $w$. -/
def EquivModTheory.{u, v, uι, u', w} {L : Language.{u, v}} {ι : Type uι}
    (T : Set (L.SentenceInf ι)) {α : Type u'} {n : ℕ}
    (φ ψ : L.BoundedFormulaInf ι α n) : Prop :=
  ∀ (M : Type w) [L.Structure M],
    (∀ σ ∈ T, σ.Realize M) → ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs

section EquivModTheory
universe u v uι u' w
variable {L : Language.{u, v}} {ι : Type uι} {α : Type u'} {n : ℕ}

/-- Definitional unfolding of `EquivModTheory`. -/
theorem equivModTheory_def (T : Set (L.SentenceInf ι)) (φ ψ : L.BoundedFormulaInf ι α n) :
    EquivModTheory.{u, v, uι, u', w} T φ ψ = ∀ (M : Type w) [L.Structure M],
      (∀ σ ∈ T, σ.Realize M) → ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs :=
  rfl

/-- Characterization of semantic equivalence modulo a theory `EquivModTheory`. -/
@[grind =]
theorem equivModTheory_iff {T : Set (L.SentenceInf ι)}
    {φ ψ : L.BoundedFormulaInf ι α n} :
    EquivModTheory.{u, v, uι, u', w} T φ ψ ↔ ∀ (M : Type w) [L.Structure M],
      (∀ σ ∈ T, σ.Realize M) → ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs :=
  Iff.rfl

/-- For $\mathcal{L}_{\omega_1\omega}$ theories, `EquivModTheory` agrees with equivalence across all
`Theoryω.Model T M` structures in universe $w$. -/
theorem equivModTheory_theoryω_iff {T : L.Theoryω} {φ ψ : L.BoundedFormulaω α n} :
    EquivModTheory.{u, v, 0, u', w} T φ ψ ↔ ∀ (M : Type w) [L.Structure M],
      FirstOrder.Language.Theoryω.Model T M →
        ∀ (v : α → M) (xs : Fin n → M), φ.Realize v xs ↔ ψ.Realize v xs := by
  simp only [equivModTheory_iff, FirstOrder.Language.Theoryω.model_iff]

/-- Reflexivity of semantic equivalence modulo a theory `EquivModTheory`. -/
@[refl]
protected theorem EquivModTheory.refl (T : Set (L.SentenceInf ι))
    (φ : L.BoundedFormulaInf ι α n) : EquivModTheory.{u, v, uι, u', w} T φ φ :=
  fun _ _ _ _ _ ↦ Iff.rfl

/-- Symmetry of semantic equivalence modulo a theory `EquivModTheory`. -/
@[symm]
protected theorem EquivModTheory.symm {T : Set (L.SentenceInf ι)}
    {φ ψ : L.BoundedFormulaInf ι α n} (h : EquivModTheory.{u, v, uι, u', w} T φ ψ) :
    EquivModTheory.{u, v, uι, u', w} T ψ φ :=
  fun M _ hM v xs ↦ (h M hM v xs).symm

/-- Transitivity of semantic equivalence modulo a theory `EquivModTheory`. -/
@[trans]
protected theorem EquivModTheory.trans {T : Set (L.SentenceInf ι)}
    {φ ψ χ : L.BoundedFormulaInf ι α n} (h₁ : EquivModTheory.{u, v, uι, u', w} T φ ψ)
    (h₂ : EquivModTheory.{u, v, uι, u', w} T ψ χ) : EquivModTheory.{u, v, uι, u', w} T φ χ :=
  fun M _ hM v xs ↦ (h₁ M hM v xs).trans (h₂ M hM v xs)

/-- Logical equivalence across universe $w$ implies semantic equivalence modulo every set of
sentences across universe $w$. -/
theorem EquivTo.equivModTheory {φ ψ : L.BoundedFormulaInf ι α n}
    (h : EquivTo.{u, v, uι, u', w} φ ψ) (T : Set (L.SentenceInf ι)) :
    EquivModTheory.{u, v, uι, u', w} T φ ψ := fun M _ _ v xs ↦ h M v xs

/-- Semantic equivalence modulo the empty theory coincides with logical equivalence `EquivTo`. -/
theorem equivModTheory_empty_iff {φ ψ : L.BoundedFormulaInf ι α n} :
    EquivModTheory.{u, v, uι, u', w} ∅ φ ψ ↔ EquivTo.{u, v, uι, u', w} φ ψ :=
  ⟨fun h M _ v xs ↦ h M (fun _ hσ ↦ hσ.elim) v xs, fun h ↦ h.equivModTheory ∅⟩

/-- Non-vacuity witness for `EquivTo`: swapping the two bound variables in an equality atom yields
syntactically distinct yet semantically equivalent formulas across every universe $w$. -/
theorem ne_and_equivTo_equal_swap :
    (equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormulaInf ι α 2) ≠
      equal (.var (.inr 1)) (.var (.inr 0)) ∧
    EquivTo.{u, v, uι, u', w}
      (equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormulaInf ι α 2)
      (equal (.var (.inr 1)) (.var (.inr 0))) := by
  refine ⟨fun h ↦ ?_, fun M _ v xs ↦ by simp only [realize_equal, eq_comm]⟩
  have h₁ : (FirstOrder.Language.Term.var (Sum.inr 0) : L.Term (α ⊕ Fin 2)) =
      FirstOrder.Language.Term.var (Sum.inr 1) := by injection h
  have h₂ : (Sum.inr 0 : α ⊕ Fin 2) = Sum.inr 1 := by injection h₁
  have h₃ : (0 : Fin 2) = 1 := by injection h₂
  exact Fin.zero_ne_one h₃

/-- Non-tautology witness for `EquivTo`: the top and bottom formulas are never semantically
equivalent in any universe $w$. -/
theorem not_equivTo_top_bot : ¬ EquivTo.{u, v, uι, u', w} (⊤ : L.BoundedFormulaInf ι α n) ⊥ := by
  intro h
  let _ : L.Structure (ULift.{w} Bool) := FirstOrder.Language.Inhabited.trivialStructure L
  have hiff := h (ULift.{w} Bool) (fun _ ↦ ULift.up false) (fun _ ↦ ULift.up false)
  rwa [realize_top, realize_bot, true_iff] at hiff
end EquivModTheory

/-! ### 2. Positive existential, basic, and positive-primitive formulas -/

section PositiveExistential
universe u v u' u'' v' uι uκ w w'
variable {L : Language.{u, v}} {ι : Type uι} {α : Type u'}

/-- An infinitary bounded formula is **positive existential** when it is built from $\bot$, $\top$,
equality atoms, and relational atoms using binary and infinitary conjunctions and disjunctions and
existential quantification. -/
inductive IsPositiveExistential {ι : Type uι} {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormulaInf ι α n → Prop
  /-- Falsum $\bot$ is positive existential. -/
  | bot {n : ℕ} : IsPositiveExistential (⊥ : L.BoundedFormulaInf ι α n)
  /-- Verum $\top$ is positive existential. -/
  | top {n : ℕ} : IsPositiveExistential (⊤ : L.BoundedFormulaInf ι α n)
  /-- Every equality atom is positive existential. -/
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : IsPositiveExistential (.equal t₁ t₂)
  /-- Every relational atom is positive existential. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      IsPositiveExistential (.rel R ts)
  /-- Binary conjunction preserves `IsPositiveExistential`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormulaInf ι α n} :
      IsPositiveExistential φ → IsPositiveExistential ψ → IsPositiveExistential (φ ⊓ ψ)
  /-- Binary disjunction preserves `IsPositiveExistential`. -/
  | sup {n : ℕ} {φ ψ : L.BoundedFormulaInf ι α n} :
      IsPositiveExistential φ → IsPositiveExistential ψ → IsPositiveExistential (φ ⊔ ψ)
  /-- Infinitary conjunction preserves `IsPositiveExistential`. -/
  | iInf {n : ℕ} {φs : ι → L.BoundedFormulaInf ι α n} :
      (∀ i, IsPositiveExistential (φs i)) → IsPositiveExistential (.iInf φs)
  /-- Infinitary disjunction preserves `IsPositiveExistential`. -/
  | iSup {n : ℕ} {φs : ι → L.BoundedFormulaInf ι α n} :
      (∀ i, IsPositiveExistential (φs i)) → IsPositiveExistential (.iSup φs)
  /-- Existential quantification preserves `IsPositiveExistential`. -/
  | ex {n : ℕ} {φ : L.BoundedFormulaInf ι α (n + 1)} :
      IsPositiveExistential φ → IsPositiveExistential φ.ex

/-- Every atomic infinitary bounded formula is positive existential. -/
theorem IsAtomic.isPositiveExistential {n : ℕ} {φ : L.BoundedFormulaInf ι α n} (h : φ.IsAtomic) :
    φ.IsPositiveExistential := by
  cases h with | equal t₁ t₂ => exact .equal t₁ t₂ | rel R ts => exact .rel R ts

/-- Every positive existential formula belongs to the general existential class `IsExistential`. -/
theorem IsPositiveExistential.isExistential {n : ℕ} {φ : L.BoundedFormulaInf ι α n}
    (h : φ.IsPositiveExistential) : φ.IsExistential := by
  induction h with
  | bot | top | equal | rel => simp
  | inf _ _ ih₁ ih₂ => exact (universalSigned_inf false _ _).2 ⟨ih₁, ih₂⟩
  | sup _ _ ih₁ ih₂ => exact (universalSigned_sup false _ _).2 ⟨ih₁, ih₂⟩
  | iInf _ ih => exact (universalSigned_iInf false _).2 ih
  | iSup _ ih => exact (universalSigned_iSup false _).2 ih
  | ex _ ih => exact (universalSigned_ex false _).2 ⟨rfl, ih⟩

/-- Full existential closure `exs` preserves `IsPositiveExistential`. -/
theorem IsPositiveExistential.exs {n : ℕ} {φ : L.BoundedFormulaInf ι α n}
    (h : φ.IsPositiveExistential) : φ.exs.IsPositiveExistential := close_exs .ex h

/-- Quantifying the last `k` bound variables via `exsLast` preserves `IsPositiveExistential`. -/
theorem IsPositiveExistential.exsLast {n k : ℕ} {φ : L.BoundedFormulaInf ι α (n + k)}
    (h : φ.IsPositiveExistential) : φ.exsLast.IsPositiveExistential := close_exsLast .ex h

/-- Bound-variable term substitution `substBounds` preserves `IsPositiveExistential`. -/
theorem IsPositiveExistential.substBounds {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    {φ : L.BoundedFormulaInf ι α m} (h : φ.IsPositiveExistential) :
    (BoundedFormulaInf.substBounds σ φ).IsPositiveExistential := by
  induction h generalizing k with
  | bot => rw [substBounds_bot]; exact .bot | top => rw [substBounds_top]; exact .top
  | equal => rw [substBounds_equal]; exact .equal _ _ | rel => rw [substBounds_rel]; exact .rel _ _
  | inf _ _ ih₁ ih₂ => rw [substBounds_inf]; exact .inf (ih₁ σ) (ih₂ σ)
  | sup _ _ ih₁ ih₂ => rw [substBounds_sup]; exact .sup (ih₁ σ) (ih₂ σ)
  | iInf _ ih => rw [substBounds_iInf]; exact .iInf fun i ↦ ih i σ
  | iSup _ ih => rw [substBounds_iSup]; exact .iSup fun i ↦ ih i σ
  | ex _ ih => rw [substBounds_ex]; exact .ex (ih _)

/-- Bound-variable relabeling `mapBound` preserves `IsPositiveExistential`. -/
theorem IsPositiveExistential.mapBound {m n : ℕ} (f : Fin m → Fin n)
    {φ : L.BoundedFormulaInf ι α m} (h : φ.IsPositiveExistential) :
    (φ.mapBound f).IsPositiveExistential := by
  rw [mapBound_eq_substBounds]; exact h.substBounds _

/-- Weakening bound-variable arity via `castLE` preserves `IsPositiveExistential`. -/
theorem IsPositiveExistential.castLE {m n : ℕ} (hmn : m ≤ n) {φ : L.BoundedFormulaInf ι α m}
    (h : φ.IsPositiveExistential) : (φ.castLE hmn).IsPositiveExistential := by
  rw [castLE_def]; exact h.mapBound _

/-- Free-variable term substitution `TauCeti.BoundedFormulaInf.subst` preserves
`IsPositiveExistential`. -/
theorem IsPositiveExistential.subst {β : Type u''} (f : α → L.Term β)
    {n : ℕ} {φ : L.BoundedFormulaInf ι α n} (h : φ.IsPositiveExistential) :
    (TauCeti.BoundedFormulaInf.subst φ f).IsPositiveExistential := by
  induction h with
  | bot => rw [TauCeti.BoundedFormulaInf.subst_bot]; exact .bot
  | top => rw [TauCeti.BoundedFormulaInf.subst_top]; exact .top
  | equal => rw [TauCeti.BoundedFormulaInf.subst_equal]; exact .equal _ _
  | rel => rw [TauCeti.BoundedFormulaInf.subst_rel]; exact .rel _ _
  | inf _ _ ih₁ ih₂ => rw [TauCeti.BoundedFormulaInf.subst_inf]; exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => rw [TauCeti.BoundedFormulaInf.subst_sup]; exact .sup ih₁ ih₂
  | iInf _ ih => rw [TauCeti.BoundedFormulaInf.subst_iInf]; exact .iInf ih
  | iSup _ ih => rw [TauCeti.BoundedFormulaInf.subst_iSup]; exact .iSup ih
  | ex _ ih => rw [TauCeti.BoundedFormulaInf.subst_ex]; exact .ex ih

/-- Language homomorphisms preserve `IsPositiveExistential`. -/
theorem IsPositiveExistential.onBoundedFormulaInf {L' : Language.{u', v'}} (g : L →ᴸ L')
    {n : ℕ} {φ : L.BoundedFormulaInf ι α n} (h : φ.IsPositiveExistential) :
    (g.onBoundedFormulaInf φ).IsPositiveExistential := by
  induction h with
  | bot => rw [LHom.onBoundedFormulaInf_bot]; exact .bot
  | top => rw [LHom.onBoundedFormulaInf_top]; exact .top
  | equal => rw [LHom.onBoundedFormulaInf_equal]; exact .equal _ _
  | rel => rw [LHom.onBoundedFormulaInf_rel]; exact .rel _ _
  | inf _ _ ih₁ ih₂ => rw [LHom.onBoundedFormulaInf_inf]; exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => rw [LHom.onBoundedFormulaInf_sup]; exact .sup ih₁ ih₂
  | iInf _ ih => rw [LHom.onBoundedFormulaInf_iInf]; exact .iInf ih
  | iSup _ ih => rw [LHom.onBoundedFormulaInf_iSup]; exact .iSup ih
  | ex _ ih => rw [LHom.onBoundedFormulaInf_ex]; exact .ex ih

/-- Coded infinitary conjunction `iInfAlong c` preserves `IsPositiveExistential`. -/
theorem IsPositiveExistential.iInfAlong {κ : Type uκ} (c : TauCeti.IndexCoding κ ι)
    {n : ℕ} {φs : κ → L.BoundedFormulaInf ι α n} (h : ∀ k, (φs k).IsPositiveExistential) :
    (BoundedFormulaInf.iInfAlong c φs).IsPositiveExistential :=
  close_iInfAlong c .top .iInf h

/-- Coded infinitary disjunction `iSupAlong c` preserves `IsPositiveExistential`. -/
theorem IsPositiveExistential.iSupAlong {κ : Type uκ} (c : TauCeti.IndexCoding κ ι)
    {n : ℕ} {φs : κ → L.BoundedFormulaInf ι α n} (h : ∀ k, (φs k).IsPositiveExistential) :
    (BoundedFormulaInf.iSupAlong c φs).IsPositiveExistential :=
  close_iSupAlong c .bot .iSup h

/-- **Forward homomorphism preservation.** Every positive existential $\mathcal{L}_{\infty\omega}$
formula is preserved forward along any $\mathcal{L}$-homomorphism between $\mathcal{L}$-structures
in arbitrary universes. -/
theorem IsPositiveExistential.realize_hom {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] {F : Type*} [FunLike F M N] [FirstOrder.Language.HomClass L F M N] (f : F)
    {n : ℕ} {φ : L.BoundedFormulaInf ι α n} (hφ : φ.IsPositiveExistential)
    {v : α → M} {xs : Fin n → M} (h : φ.Realize v xs) : φ.Realize (f ∘ v) (f ∘ xs) := by
  induction hφ with
  | bot => simp only [realize_bot] at h
  | top => simp only [realize_top]
  | equal =>
    simp only [realize_equal] at h ⊢
    rw [← Sum.comp_elim, FirstOrder.Language.HomClass.realize_term,
      FirstOrder.Language.HomClass.realize_term, h]
  | rel R ts =>
    rw [realize_rel] at h ⊢
    convert FirstOrder.Language.HomClass.map_rel f R
      (fun i ↦ (ts i).realize (Sum.elim v xs)) h using 1
    funext i; rw [Function.comp_apply, ← FirstOrder.Language.HomClass.realize_term, Sum.comp_elim]
  | inf _ _ ih₁ ih₂ => rw [realize_inf] at h ⊢; exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [realize_sup] at h ⊢; exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁)) (fun h₂ ↦ Or.inr (ih₂ h₂))
  | iInf _ ih => rw [realize_iInf] at h ⊢; exact fun i ↦ ih i (h i)
  | iSup _ ih => rw [realize_iSup] at h ⊢; obtain ⟨i, hi⟩ := h; exact ⟨i, ih i hi⟩
  | ex _ ih =>
    rw [realize_ex] at h ⊢; obtain ⟨y, hy⟩ := h
    exact ⟨f y, by simpa only [Fin.comp_snoc] using ih hy⟩

/-- **Forward homomorphism preservation for sentences.** A positive existential
$\mathcal{L}_{\infty\omega}$ sentence satisfied in $M$ is satisfied in $N$ whenever there exists an
$\mathcal{L}$-homomorphism $M \to N$. -/
theorem IsPositiveExistential.realize_sentenceInf_hom {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] {F : Type*} [FunLike F M N] [FirstOrder.Language.HomClass L F M N] (f : F)
    {φ : L.SentenceInf ι} (hφ : φ.IsPositiveExistential) (h : φ.Realize M) : φ.Realize N := by
  simp only [FirstOrder.Language.SentenceInf.realize_def,
    FirstOrder.Language.FormulaInf.realize_def] at h ⊢
  simpa only [Subsingleton.elim (f ∘ (Empty.elim : Empty → M)) Empty.elim,
    Unique.eq_default (f ∘ (default : Fin 0 → M))] using hφ.realize_hom f h

/-- Positive witness for `IsPositiveExistential`: $\exists x_1,\, x_0 = x_1$ is positive
existential over every language. -/
theorem isPositiveExistential_ex_equal :
    ((equal (.var (.inr 0)) (.var (.inr 1)) :
      L.BoundedFormulaInf ι α 2).ex).IsPositiveExistential :=
  (IsPositiveExistential.equal _ _).ex

/-- Separation witness over every language: $\neg(x_0 = x_1)$ belongs to `IsExistential` yet never
to `IsPositiveExistential`, witnessed via the constant homomorphism `Bool →[L] PUnit`. -/
theorem isExistential_and_not_isPositiveExistential_not_equal :
    ((equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormulaInf ι α 2).not).IsExistential ∧
    ¬ ((equal (.var (.inr 0)) (.var (.inr 1)) :
        L.BoundedFormulaInf ι α 2).not).IsPositiveExistential := by
  refine ⟨by simp, fun hpos ↦ ?_⟩
  let _ : L.Structure Bool := FirstOrder.Language.Inhabited.trivialStructure L
  let _ : L.Structure PUnit.{1} := FirstOrder.Language.Inhabited.trivialStructure L
  let hom : FirstOrder.Language.Hom L Bool PUnit.{1} :=
    { toFun := fun _ ↦ PUnit.unit, map_fun' := fun _ _ ↦ rfl, map_rel' := fun _ _ h ↦ h }
  have hreal : ((equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormulaInf ι α 2).not).Realize
      (fun _ ↦ false) ![false, true] := by simp
  have himg := hpos.realize_hom hom hreal
  simp at himg
end PositiveExistential

/-! ### Basic, positive-primitive, and prenex positive-primitive formulas -/

section PositivePrimitive
universe u v u' v' uι w
variable {L : Language.{u, v}} {ι : Type uι} {α : Type u'}

/-- A **basic** formula is built from $\top$, equality atoms, and relational atoms using binary
conjunction $\sqcap$. -/
inductive IsBasic {ι : Type uι} {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormulaInf ι α n → Prop
  /-- Verum $\top$ is basic. -/
  | top {n : ℕ} : IsBasic (⊤ : L.BoundedFormulaInf ι α n)
  /-- Every equality atom is basic. -/
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : IsBasic (.equal t₁ t₂)
  /-- Every relational atom is basic. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : IsBasic (.rel R ts)
  /-- Binary conjunction preserves `IsBasic`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormulaInf ι α n} : IsBasic φ → IsBasic ψ → IsBasic (φ ⊓ ψ)

/-- A **positive-primitive** formula is built from $\top$, equality atoms, and relational atoms
using binary conjunction $\sqcap$ and existential quantification. -/
inductive IsPositivePrimitive {ι : Type uι} {α : Type u'} :
    ∀ {n : ℕ}, L.BoundedFormulaInf ι α n → Prop
  /-- Verum $\top$ is positive-primitive. -/
  | top {n : ℕ} : IsPositivePrimitive (⊤ : L.BoundedFormulaInf ι α n)
  /-- Every equality atom is positive-primitive. -/
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : IsPositivePrimitive (.equal t₁ t₂)
  /-- Every relational atom is positive-primitive. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      IsPositivePrimitive (.rel R ts)
  /-- Binary conjunction preserves `IsPositivePrimitive`. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormulaInf ι α n} :
      IsPositivePrimitive φ → IsPositivePrimitive ψ → IsPositivePrimitive (φ ⊓ ψ)
  /-- Existential quantification preserves `IsPositivePrimitive`. -/
  | ex {n : ℕ} {φ : L.BoundedFormulaInf ι α (n + 1)} :
      IsPositivePrimitive φ → IsPositivePrimitive φ.ex

/-- A formula is **prenex positive-primitive** when it is obtained from a basic formula in $n + k$
bound variables by existentially quantifying the last $k$ bound variables via `exsLast`. -/
def IsPrenexPP {n : ℕ} (φ : L.BoundedFormulaInf ι α n) : Prop :=
  ∃ (k : ℕ) (ψ : L.BoundedFormulaInf ι α (n + k)), ψ.IsBasic ∧ φ = ψ.exsLast

/-- Definitional unfolding of `IsPrenexPP`. -/
theorem isPrenexPP_def {n : ℕ} (φ : L.BoundedFormulaInf ι α n) :
    φ.IsPrenexPP = ∃ (k : ℕ) (ψ : L.BoundedFormulaInf ι α (n + k)), ψ.IsBasic ∧ φ = ψ.exsLast := rfl

/-- Characterization of prenex positive-primitive formulas via `IsBasic` and `exsLast`. -/
@[grind =]
theorem isPrenexPP_iff {n : ℕ} {φ : L.BoundedFormulaInf ι α n} :
    φ.IsPrenexPP ↔ ∃ (k : ℕ) (ψ : L.BoundedFormulaInf ι α (n + k)), ψ.IsBasic ∧ φ = ψ.exsLast :=
  Iff.rfl

/-- Every atomic formula is basic. -/
theorem IsAtomic.isBasic {n : ℕ} {φ : L.BoundedFormulaInf ι α n} (h : φ.IsAtomic) : φ.IsBasic := by
  cases h with | equal t₁ t₂ => exact .equal t₁ t₂ | rel R ts => exact .rel R ts

/-- Every basic formula is positive-primitive. -/
theorem IsBasic.isPositivePrimitive {n : ℕ} {φ : L.BoundedFormulaInf ι α n} (h : φ.IsBasic) :
    φ.IsPositivePrimitive := by
  induction h with
  | top => exact .top | equal t₁ t₂ => exact .equal t₁ t₂ | rel R ts => exact .rel R ts
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂

/-- Every basic formula is prenex positive-primitive (with zero existential quantifiers). -/
theorem IsBasic.isPrenexPP {n : ℕ} {φ : L.BoundedFormulaInf ι α n} (h : φ.IsBasic) :
    φ.IsPrenexPP := ⟨0, φ, h, (exsLast_zero φ).symm⟩

/-- Quantifying the last `k` bound variables via `exsLast` preserves `IsPositivePrimitive`. -/
theorem IsPositivePrimitive.exsLast {n k : ℕ} {φ : L.BoundedFormulaInf ι α (n + k)}
    (h : φ.IsPositivePrimitive) : φ.exsLast.IsPositivePrimitive := close_exsLast .ex h

/-- Every prenex positive-primitive formula is positive-primitive. -/
theorem IsPrenexPP.isPositivePrimitive {n : ℕ} {φ : L.BoundedFormulaInf ι α n}
    (h : φ.IsPrenexPP) : φ.IsPositivePrimitive := by
  obtain ⟨k, ψ, hψ, rfl⟩ := h; exact hψ.isPositivePrimitive.exsLast

/-- Every positive-primitive formula is positive existential. -/
theorem IsPositivePrimitive.isPositiveExistential {n : ℕ} {φ : L.BoundedFormulaInf ι α n}
    (h : φ.IsPositivePrimitive) : φ.IsPositiveExistential := by
  induction h with
  | top => exact .top | equal t₁ t₂ => exact .equal t₁ t₂ | rel R ts => exact .rel R ts
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | ex _ ih => exact .ex ih

/-- Separation witness: falsum $\bot$ is never positive-primitive (hence strictly separates
`IsPositiveExistential` from `IsPositivePrimitive`). -/
theorem not_isPositivePrimitive_bot {n : ℕ} :
    ¬ (⊥ : L.BoundedFormulaInf ι α n).IsPositivePrimitive := by
  intro h
  let _ : L.Structure PUnit.{1} := { funMap := fun _ _ ↦ PUnit.unit, RelMap := fun _ _ ↦ True }
  have hreal : ∀ {m : ℕ} {ψ : L.BoundedFormulaInf ι α m}, ψ.IsPositivePrimitive →
      ψ.Realize (fun _ ↦ PUnit.unit) (fun _ ↦ PUnit.unit) := by
    intro m ψ hψ; induction hψ with
    | top => simp only [realize_top] | equal => simp only [realize_equal]
    | rel => rw [realize_rel]; trivial
    | inf _ _ ih₁ ih₂ => exact realize_inf.2 ⟨ih₁, ih₂⟩
    | ex _ ih =>
      refine realize_ex.2 ⟨PUnit.unit, ?_⟩
      simpa only [Subsingleton.elim (Fin.snoc (fun _ ↦ PUnit.unit) PUnit.unit)
        (fun _ ↦ PUnit.unit)] using ih
  exact realize_bot.1 (hreal h)

/-- Separation witness: falsum $\bot$ is never basic. -/
theorem not_isBasic_bot {n : ℕ} : ¬ (⊥ : L.BoundedFormulaInf ι α n).IsBasic :=
  fun h ↦ not_isPositivePrimitive_bot h.isPositivePrimitive

/-- Bound-variable term substitution `substBounds` preserves `IsBasic`. -/
theorem IsBasic.substBounds {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    {φ : L.BoundedFormulaInf ι α m} (h : φ.IsBasic) :
    (BoundedFormulaInf.substBounds σ φ).IsBasic := by
  induction h generalizing k with
  | top => rw [substBounds_top]; exact .top | equal => rw [substBounds_equal]; exact .equal _ _
  | rel => rw [substBounds_rel]; exact .rel _ _
  | inf _ _ ih₁ ih₂ => rw [substBounds_inf]; exact .inf (ih₁ σ) (ih₂ σ)

/-- Bound-variable relabeling `mapBound` preserves `IsBasic`. -/
theorem IsBasic.mapBound {m n : ℕ} (f : Fin m → Fin n) {φ : L.BoundedFormulaInf ι α m}
    (h : φ.IsBasic) : (φ.mapBound f).IsBasic := by
  rw [mapBound_eq_substBounds]; exact h.substBounds _

/-- Weakening bound-variable arity via `castLE` preserves `IsBasic`. -/
theorem IsBasic.castLE {m n : ℕ} (hmn : m ≤ n) {φ : L.BoundedFormulaInf ι α m}
    (h : φ.IsBasic) : (φ.castLE hmn).IsBasic := by rw [castLE_def]; exact h.mapBound _

/-- Language homomorphisms preserve `IsBasic`. -/
theorem IsBasic.onBoundedFormulaInf {L' : Language.{u', v'}} (g : L →ᴸ L')
    {n : ℕ} {φ : L.BoundedFormulaInf ι α n} (h : φ.IsBasic) :
    (g.onBoundedFormulaInf φ).IsBasic := by
  induction h with
  | top => rw [LHom.onBoundedFormulaInf_top]; exact .top
  | equal => rw [LHom.onBoundedFormulaInf_equal]; exact .equal _ _
  | rel => rw [LHom.onBoundedFormulaInf_rel]; exact .rel _ _
  | inf _ _ ih₁ ih₂ => rw [LHom.onBoundedFormulaInf_inf]; exact .inf ih₁ ih₂

/-- Bound-variable term substitution `substBounds` preserves `IsPositivePrimitive`. -/
theorem IsPositivePrimitive.substBounds {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    {φ : L.BoundedFormulaInf ι α m} (h : φ.IsPositivePrimitive) :
    (BoundedFormulaInf.substBounds σ φ).IsPositivePrimitive := by
  induction h generalizing k with
  | top => rw [substBounds_top]; exact .top | equal => rw [substBounds_equal]; exact .equal _ _
  | rel => rw [substBounds_rel]; exact .rel _ _
  | inf _ _ ih₁ ih₂ => rw [substBounds_inf]; exact .inf (ih₁ σ) (ih₂ σ)
  | ex _ ih => rw [substBounds_ex]; exact .ex (ih _)

/-- Bound-variable relabeling `mapBound` preserves `IsPositivePrimitive`. -/
theorem IsPositivePrimitive.mapBound {m n : ℕ} (f : Fin m → Fin n)
    {φ : L.BoundedFormulaInf ι α m} (h : φ.IsPositivePrimitive) :
    (φ.mapBound f).IsPositivePrimitive := by
  rw [mapBound_eq_substBounds]; exact h.substBounds _

/-- Weakening bound-variable arity via `castLE` preserves `IsPositivePrimitive`. -/
theorem IsPositivePrimitive.castLE {m n : ℕ} (hmn : m ≤ n) {φ : L.BoundedFormulaInf ι α m}
    (h : φ.IsPositivePrimitive) : (φ.castLE hmn).IsPositivePrimitive := by
  rw [castLE_def]; exact h.mapBound _

/-- Language homomorphisms preserve `IsPositivePrimitive`. -/
theorem IsPositivePrimitive.onBoundedFormulaInf {L' : Language.{u', v'}} (g : L →ᴸ L')
    {n : ℕ} {φ : L.BoundedFormulaInf ι α n} (h : φ.IsPositivePrimitive) :
    (g.onBoundedFormulaInf φ).IsPositivePrimitive := by
  induction h with
  | top => rw [LHom.onBoundedFormulaInf_top]; exact .top
  | equal => rw [LHom.onBoundedFormulaInf_equal]; exact .equal _ _
  | rel => rw [LHom.onBoundedFormulaInf_rel]; exact .rel _ _
  | inf _ _ ih₁ ih₂ => rw [LHom.onBoundedFormulaInf_inf]; exact .inf ih₁ ih₂
  | ex _ ih => rw [LHom.onBoundedFormulaInf_ex]; exact .ex ih

private def basicStage {n : ℕ} : ℕ → Set (L.BoundedFormulaInf ι α n)
  | 0 => insert ⊤ {φ | φ.IsAtomic}
  | d + 1 => basicStage d ∪ Set.image2 (· ⊓ ·) (basicStage d) (basicStage d)

private theorem basicStage_mono {n : ℕ} :
    Monotone (basicStage (L := L) (ι := ι) (α := α) (n := n)) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

private theorem basicStage_countable {n : ℕ} [Countable α]
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)] :
    ∀ d, (basicStage (L := L) (ι := ι) (α := α) (n := n) d).Countable
  | 0 => countable_setOf_isAtomic.insert ⊤
  | d + 1 => let ih := basicStage_countable d; ih.union (ih.image2 ih (· ⊓ ·))

/-- Over a countable signature and a countable type of free variables, the set of basic formulas of
arity $n$ is countable at every branching carrier $\iota$. -/
theorem countable_setOf_isBasic {n : ℕ} [Countable α]
    [Countable (Σ l, L.Functions l)] [Countable (Σ l, L.Relations l)] :
    {φ : L.BoundedFormulaInf ι α n | φ.IsBasic}.Countable := by
  refine (Set.countable_iUnion (basicStage_countable (L := L) (ι := ι) (α := α) (n := n))).mono ?_
  intro φ hφ; rw [Set.mem_iUnion]; induction hφ with
  | top => exact ⟨0, Set.mem_insert _ _⟩
  | equal t₁ t₂ => exact ⟨0, Set.mem_insert_of_mem _ (.equal t₁ t₂)⟩
  | rel R ts => exact ⟨0, Set.mem_insert_of_mem _ (.rel R ts)⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁⟩ := ih₁; obtain ⟨d₂, hd₂⟩ := ih₂
    exact ⟨max d₁ d₂ + 1, Or.inr (Set.mem_image2_of_mem
      (basicStage_mono (le_max_left d₁ d₂) hd₁) (basicStage_mono (le_max_right d₁ d₂) hd₂))⟩

private theorem fin_append_comp_left {n k₁ k₂ : ℕ} {M : Type w}
    (xs : Fin n → M) (ys₁ : Fin k₁ → M) (ys₂ : Fin k₂ → M) :
    Fin.append xs (Fin.append ys₁ ys₂) ∘
        Fin.append (Fin.castAdd (k₁ + k₂)) (Fin.natAdd n ∘ Fin.castAdd k₂) =
      Fin.append xs ys₁ := by
  funext i; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right, Fin.append_left]

private theorem fin_append_comp_right {n k₁ k₂ : ℕ} {M : Type w}
    (xs : Fin n → M) (ys₁ : Fin k₁ → M) (ys₂ : Fin k₂ → M) :
    Fin.append xs (Fin.append ys₁ ys₂) ∘
        Fin.append (Fin.castAdd (k₁ + k₂)) (Fin.natAdd n ∘ Fin.natAdd k₁) =
      Fin.append xs ys₂ := by
  funext i; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

private theorem fin_snoc_append_comp {n k : ℕ} {M : Type w}
    (xs : Fin n → M) (y : M) (ys : Fin k → M) :
    Fin.append xs (Fin.snoc ys y) ∘
        Fin.append (Fin.snoc (Fin.castAdd (k + 1)) (Fin.natAdd n (Fin.last k)))
          (Fin.natAdd n ∘ Fin.castSucc) =
      Fin.append (Fin.snoc xs y) ys := by
  funext i; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Function.comp_apply, Fin.append_left, Fin.snoc_last, Fin.append_right]
    · simp only [Function.comp_apply, Fin.append_left, Fin.snoc_castSucc]
  · simp only [Function.comp_apply, Fin.append_right, Fin.snoc_castSucc]

/-- **Prenex positive-primitive normal form (universe-polymorphic).** Every positive-primitive
formula is logically equivalent across all structures in universe $w$ to a prenex
positive-primitive formula constructed uniformly from the syntax. -/
theorem IsPositivePrimitive.exists_isPrenexPP_realize_iff {n : ℕ}
    {φ : L.BoundedFormulaInf ι α n} (h : φ.IsPositivePrimitive) :
    ∃ χ : L.BoundedFormulaInf ι α n, χ.IsPrenexPP ∧
      ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        χ.Realize v xs ↔ φ.Realize v xs := by
  induction h with
  | top => exact ⟨⊤, IsBasic.top.isPrenexPP, fun _ _ _ _ ↦ Iff.rfl⟩
  | equal t₁ t₂ => exact ⟨.equal t₁ t₂, (IsBasic.equal t₁ t₂).isPrenexPP, fun _ _ _ _ ↦ Iff.rfl⟩
  | rel R ts => exact ⟨.rel R ts, (IsBasic.rel R ts).isPrenexPP, fun _ _ _ _ ↦ Iff.rfl⟩
  | @inf m φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨_, ⟨k₁, ψ₁, hψ₁, rfl⟩, heq₁⟩ := ih₁; obtain ⟨_, ⟨k₂, ψ₂, h₂, rfl⟩, heq₂⟩ := ih₂
    let f₁ : Fin (m + k₁) → Fin (m + (k₁ + k₂)) :=
      Fin.append (Fin.castAdd (k₁ + k₂)) (Fin.natAdd m ∘ Fin.castAdd k₂)
    let f₂ : Fin (m + k₂) → Fin (m + (k₁ + k₂)) :=
      Fin.append (Fin.castAdd (k₁ + k₂)) (Fin.natAdd m ∘ Fin.natAdd k₁)
    refine ⟨(ψ₁.mapBound f₁ ⊓ ψ₂.mapBound f₂).exsLast,
      ⟨k₁ + k₂, _, (hψ₁.mapBound f₁).inf (h₂.mapBound f₂), rfl⟩, fun M _ v xs ↦ ?_⟩
    rw [realize_exsLast, realize_inf, ← heq₁ M v xs, ← heq₂ M v xs,
      realize_exsLast, realize_exsLast]
    refine ⟨fun ⟨ys, hy⟩ ↦ ?_, fun ⟨⟨ys₁, hy₁⟩, ⟨ys₂, hy₂⟩⟩ ↦ ⟨Fin.append ys₁ ys₂, ?_⟩⟩
    · rw [realize_inf, realize_mapBound, realize_mapBound] at hy
      let ys₁ : Fin k₁ → M := ys ∘ Fin.castAdd k₂; let ys₂ : Fin k₂ → M := ys ∘ Fin.natAdd k₁
      have hys : ys = Fin.append ys₁ ys₂ := by
        funext j; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j <;> simp [ys₁, ys₂]
      rw [hys, fin_append_comp_left, fin_append_comp_right] at hy; exact ⟨⟨ys₁, hy.1⟩, ⟨ys₂, hy.2⟩⟩
    · rw [realize_inf, realize_mapBound, realize_mapBound,
        fin_append_comp_left, fin_append_comp_right]; exact ⟨hy₁, hy₂⟩
  | @ex m φ₀ _ ih =>
    obtain ⟨_, ⟨k, ψ, hψ, rfl⟩, heq⟩ := ih
    let g : Fin (m + 1 + k) → Fin (m + (k + 1)) :=
      Fin.append (Fin.snoc (Fin.castAdd (k + 1)) (Fin.natAdd m (Fin.last k)))
        (Fin.natAdd m ∘ Fin.castSucc)
    refine ⟨(ψ.mapBound g).exsLast, ⟨k + 1, _, hψ.mapBound g, rfl⟩, fun M _ v xs ↦ ?_⟩
    rw [realize_exsLast, realize_ex]
    refine ⟨fun ⟨ys, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · rw [realize_mapBound] at hy
      refine ⟨ys (Fin.last k), (heq M v (Fin.snoc xs (ys (Fin.last k)))).1 ?_⟩
      rw [realize_exsLast]; refine ⟨Fin.init ys, ?_⟩
      have hys : ys = Fin.snoc (Fin.init ys) (ys (Fin.last k)) := (Fin.snoc_init_self ys).symm
      rw [hys, fin_snoc_append_comp] at hy; exact hy
    · obtain ⟨ys, hys⟩ := realize_exsLast.1 ((heq M v (Fin.snoc xs y)).2 hy)
      exact ⟨Fin.snoc ys y, by rw [realize_mapBound, fin_snoc_append_comp]; exact hys⟩

/-- Every positive-primitive formula is `EquivTo` across universe $w$ a prenex positive-primitive
formula. -/
theorem IsPositivePrimitive.exists_isPrenexPP_equivTo {n : ℕ} {φ : L.BoundedFormulaInf ι α n}
    (h : φ.IsPositivePrimitive) :
    ∃ χ : L.BoundedFormulaInf ι α n, χ.IsPrenexPP ∧ EquivTo.{u, v, uι, u', w} φ χ := by
  obtain ⟨χ, hχ, heq⟩ := IsPositivePrimitive.exists_isPrenexPP_realize_iff.{u, v, u', uι, w} h
  exact ⟨χ, hχ, fun M _ v xs ↦ (heq M v xs).symm⟩

/-- Being semantically equivalent in universe $w$ to a prenex positive-primitive formula is
equivalent to being semantically equivalent in universe $w$ to a positive-primitive formula. -/
theorem exists_isPrenexPP_equivTo_iff {n : ℕ} {φ : L.BoundedFormulaInf ι α n} :
    (∃ χ : L.BoundedFormulaInf ι α n, χ.IsPrenexPP ∧ EquivTo.{u, v, uι, u', w} φ χ) ↔
      (∃ χ : L.BoundedFormulaInf ι α n,
        χ.IsPositivePrimitive ∧ EquivTo.{u, v, uι, u', w} φ χ) :=
  ⟨fun ⟨χ, hχ, heq⟩ ↦ ⟨χ, hχ.isPositivePrimitive, heq⟩,
    fun ⟨_, hχ, heq⟩ ↦
      let ⟨χ', hχ', heq'⟩ := hχ.exists_isPrenexPP_equivTo; ⟨χ', hχ', heq.trans heq'⟩⟩
end PositivePrimitive

end FirstOrder.Language.BoundedFormulaInf

/-! ### 3. Finitary–infinitary bridges along `BoundedFormula.toInf` and `BoundedFormula.toOmega` -/

namespace FirstOrder.Language.BoundedFormula

section FinitaryBridges

universe u v u' uι
variable {L : Language.{u, v}} {ι : Type uι} {α : Type u'}

private theorem toInf_bot_eq {n : ℕ} :
    ((⊥ : L.BoundedFormula α n).toInf : L.BoundedFormulaInf ι α n) = ⊥ := by
  change (falsum : L.BoundedFormula α n).toInf = _
  rw [toInf_falsum, BoundedFormulaInf.bot_def]

private theorem toInf_top_eq {n : ℕ} :
    ((⊤ : L.BoundedFormula α n).toInf : L.BoundedFormulaInf ι α n) = ⊤ := by
  change (falsum.not : L.BoundedFormula α n).toInf = _
  rw [toInf_not, toInf_falsum, BoundedFormulaInf.top_def]

private theorem toInf_inf_eq {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    ((φ ⊓ ψ).toInf : L.BoundedFormulaInf ι α n) = φ.toInf ⊓ ψ.toInf := by
  change ((φ.imp ψ.not).not : L.BoundedFormula α n).toInf = _
  rw [toInf_not, toInf_imp, toInf_not, BoundedFormulaInf.inf_def]

private theorem toInf_sup_eq {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    ((φ ⊔ ψ).toInf : L.BoundedFormulaInf ι α n) = φ.toInf ⊔ ψ.toInf := by
  change (φ.not.imp ψ : L.BoundedFormula α n).toInf = _
  rw [toInf_imp, toInf_not, BoundedFormulaInf.sup_def]

private theorem exists_of_toInf_eq_imp {n : ℕ} {χ : L.BoundedFormula α n}
    {φ ψ : L.BoundedFormulaInf ι α n} (h : χ.toInf = φ.imp ψ) :
    ∃ χ₁ χ₂ : L.BoundedFormula α n, χ₁.toInf = φ ∧ χ₂.toInf = ψ := by
  cases χ <;> simp only [toInf_falsum, toInf_equal, toInf_rel, toInf_imp, toInf_all,
    reduceCtorEq, BoundedFormulaInf.imp.injEq] at h
  exact ⟨_, _, h⟩

private theorem exists_of_toInf_eq_all {n : ℕ} {χ : L.BoundedFormula α n}
    {φ : L.BoundedFormulaInf ι α (n + 1)} (h : χ.toInf = φ.all) :
    ∃ χ₁ : L.BoundedFormula α (n + 1), χ₁.toInf = φ := by
  cases χ <;> simp only [toInf_falsum, toInf_equal, toInf_rel, toInf_imp, toInf_all,
    reduceCtorEq, BoundedFormulaInf.all.injEq] at h
  exact ⟨_, h⟩

private theorem exists_of_toInf_eq_inf {n : ℕ} {χ : L.BoundedFormula α n}
    {φ ψ : L.BoundedFormulaInf ι α n} (h : χ.toInf = φ ⊓ ψ) :
    ∃ χ₁ χ₂ : L.BoundedFormula α n, χ₁.toInf = φ ∧ χ₂.toInf = ψ ∧ χ = χ₁ ⊓ χ₂ := by
  obtain ⟨η₁, -, h₁, -⟩ := exists_of_toInf_eq_imp h
  obtain ⟨χ₁, η₂, hχ₁, h₂⟩ := exists_of_toInf_eq_imp h₁
  obtain ⟨χ₂, -, hχ₂, -⟩ := exists_of_toInf_eq_imp h₂
  exact ⟨χ₁, χ₂, hχ₁, hχ₂, toInf_injective (by rw [h, toInf_inf_eq, hχ₁, hχ₂])⟩

private theorem exists_of_toInf_eq_sup {n : ℕ} {χ : L.BoundedFormula α n}
    {φ ψ : L.BoundedFormulaInf ι α n} (h : χ.toInf = φ ⊔ ψ) :
    ∃ χ₁ χ₂ : L.BoundedFormula α n, χ₁.toInf = φ ∧ χ₂.toInf = ψ ∧ χ = χ₁ ⊔ χ₂ := by
  obtain ⟨η₁, χ₂, h₁, hχ₂⟩ := exists_of_toInf_eq_imp h
  obtain ⟨χ₁, -, hχ₁, -⟩ := exists_of_toInf_eq_imp h₁
  exact ⟨χ₁, χ₂, hχ₁, hχ₂, toInf_injective (by rw [h, toInf_sup_eq, hχ₁, hχ₂])⟩

private theorem exists_of_toInf_eq_ex {n : ℕ} {χ : L.BoundedFormula α n}
    {φ : L.BoundedFormulaInf ι α (n + 1)} (h : χ.toInf = φ.ex) :
    ∃ χ₀ : L.BoundedFormula α (n + 1), χ₀.toInf = φ ∧ χ = χ₀.ex := by
  obtain ⟨η₁, -, h₁, -⟩ := exists_of_toInf_eq_imp h
  obtain ⟨η₂, h₂⟩ := exists_of_toInf_eq_all h₁
  obtain ⟨χ₀, -, hχ₀, -⟩ := exists_of_toInf_eq_imp h₂
  exact ⟨χ₀, hχ₀, toInf_injective (by rw [h, toInf_ex, hχ₀])⟩

/-- Embedding a finitary positive existential bounded formula into $\mathcal{L}_{\infty\omega}$
yields an infinitary positive existential formula. -/
theorem IsPositiveExistential.toInf {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) : (φ.toInf (ι := ι)).IsPositiveExistential := by
  induction hφ with
  | bot => exact toInf_bot_eq ▸ .bot
  | top => exact toInf_top_eq ▸ .top
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ => exact (toInf_equal t₁ t₂) ▸ .equal t₁ t₂
    | rel R ts => exact (toInf_rel R ts) ▸ .rel R ts
  | inf _ _ ih₁ ih₂ => exact toInf_inf_eq _ _ ▸ .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact toInf_sup_eq _ _ ▸ .sup ih₁ ih₂
  | ex _ ih => rw [toInf_ex]; exact .ex ih

/-- Embedding a finitary positive existential bounded formula into $\mathcal{L}_{\omega_1\omega}$
yields an infinitary positive existential formula. -/
theorem IsPositiveExistential.toOmega {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) : φ.toOmega.IsPositiveExistential :=
  hφ.toInf

/-- A finitary bounded formula embeds into $\mathcal{L}_{\infty\omega}$ as a positive existential
infinitary formula if and only if it is finitary positive existential. -/
@[simp]
theorem isPositiveExistential_toInf_iff {n : ℕ} {φ : L.BoundedFormula α n} :
    (φ.toInf (ι := ι)).IsPositiveExistential ↔ φ.IsPositiveExistential := by
  refine ⟨fun h ↦ ?_, IsPositiveExistential.toInf⟩
  have aux : ∀ {m : ℕ} {ψ : L.BoundedFormulaInf ι α m}, ψ.IsPositiveExistential →
      ∀ {χ : L.BoundedFormula α m}, χ.toInf = ψ → χ.IsPositiveExistential := by
    intro m ψ hψ
    induction hψ with
    | bot => intro χ hχ; exact toInf_injective (hχ.trans toInf_bot_eq.symm) ▸ .bot
    | top => intro χ hχ; exact toInf_injective (hχ.trans toInf_top_eq.symm) ▸ .top
    | equal t₁ t₂ =>
      intro χ hχ
      exact toInf_injective (hχ.trans (toInf_equal t₁ t₂).symm) ▸ .of_isAtomic (.equal t₁ t₂)
    | rel R ts =>
      intro χ hχ
      exact toInf_injective (hχ.trans (toInf_rel R ts).symm) ▸ .of_isAtomic (.rel R ts)
    | inf _ _ ih₁ ih₂ =>
      intro χ hχ
      obtain ⟨χ₁, χ₂, h₁, h₂, rfl⟩ := exists_of_toInf_eq_inf hχ
      exact .inf (ih₁ h₁) (ih₂ h₂)
    | sup _ _ ih₁ ih₂ =>
      intro χ hχ
      obtain ⟨χ₁, χ₂, h₁, h₂, rfl⟩ := exists_of_toInf_eq_sup hχ
      exact .sup (ih₁ h₁) (ih₂ h₂)
    | iInf _ _ => intro χ hχ; cases χ <;> simp at hχ
    | iSup _ _ => intro χ hχ; cases χ <;> simp at hχ
    | ex _ ih =>
      intro χ hχ
      obtain ⟨χ₀, h₀, rfl⟩ := exists_of_toInf_eq_ex hχ
      exact .ex (ih h₀)
  exact aux h rfl

/-- A finitary bounded formula embeds into $\mathcal{L}_{\omega_1\omega}$ as a positive existential
infinitary formula if and only if it is finitary positive existential. -/
theorem isPositiveExistential_toOmega_iff {n : ℕ} {φ : L.BoundedFormula α n} :
    φ.toOmega.IsPositiveExistential ↔ φ.IsPositiveExistential :=
  isPositiveExistential_toInf_iff

/-- Embedding a finitary conjunction of atoms into $\mathcal{L}_{\infty\omega}$ yields an
infinitary basic formula. -/
theorem IsConjAtoms.isBasic_toInf {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsConjAtoms) :
    (φ.toInf (ι := ι)).IsBasic := by
  induction hφ with
  | top => exact toInf_top_eq ▸ .top
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ => exact (toInf_equal t₁ t₂) ▸ .equal t₁ t₂
    | rel R ts => exact (toInf_rel R ts) ▸ .rel R ts
  | inf _ _ ih₁ ih₂ => exact toInf_inf_eq _ _ ▸ .inf ih₁ ih₂

/-- A finitary bounded formula embeds into $\mathcal{L}_{\infty\omega}$ as a basic formula if and
only if it is a finitary conjunction of atoms. -/
@[simp]
theorem isBasic_toInf_iff {n : ℕ} {φ : L.BoundedFormula α n} :
    (φ.toInf (ι := ι)).IsBasic ↔ φ.IsConjAtoms := by
  refine ⟨fun h ↦ ?_, IsConjAtoms.isBasic_toInf⟩
  have aux : ∀ {m : ℕ} {ψ : L.BoundedFormulaInf ι α m}, ψ.IsBasic →
      ∀ {χ : L.BoundedFormula α m}, χ.toInf = ψ → χ.IsConjAtoms := by
    intro m ψ hψ
    induction hψ with
    | top => intro χ hχ; exact toInf_injective (hχ.trans toInf_top_eq.symm) ▸ .top
    | equal t₁ t₂ =>
      intro χ hχ
      exact toInf_injective (hχ.trans (toInf_equal t₁ t₂).symm) ▸ .of_isAtomic (.equal t₁ t₂)
    | rel R ts =>
      intro χ hχ
      exact toInf_injective (hχ.trans (toInf_rel R ts).symm) ▸ .of_isAtomic (.rel R ts)
    | inf _ _ ih₁ ih₂ =>
      intro χ hχ
      obtain ⟨χ₁, χ₂, h₁, h₂, rfl⟩ := exists_of_toInf_eq_inf hχ
      exact .inf (ih₁ h₁) (ih₂ h₂)
  exact aux h rfl

/-- A finitary bounded formula embeds into $\mathcal{L}_{\omega_1\omega}$ as a basic formula if and
only if it is a finitary conjunction of atoms. -/
theorem isBasic_toOmega_iff {n : ℕ} {φ : L.BoundedFormula α n} :
    φ.toOmega.IsBasic ↔ φ.IsConjAtoms :=
  isBasic_toInf_iff

end FinitaryBridges

end FirstOrder.Language.BoundedFormula
