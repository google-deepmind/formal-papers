module

public import PaperLib.ModelTheory.Infinitary.PositiveExistential

import PaperLib.ModelTheory.Infinitary.Basic
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Transfinite Positive and Infinitary Borel–Lévy Complexity Hierarchies for `L_{ω₁ω}`

This module develops the transfinite positive $\Sigma_\beta / \Pi_\beta$ hierarchy (`IsSigma1`,
`IsSigma`, `IsPi`) and the infinitary Borel / Lévy hierarchy (`IsLevySigma`, `IsLevyPi`) for
$\mathcal{L}_{\omega_1\omega}$ built on `FirstOrder.Language.BoundedFormulaω`, together with exact
bridges characterizing finitary positive existential formulas inside $\Sigma_1$ along
`BoundedFormula.toOmega`.

## Main declarations

- `FirstOrder.Language.BoundedFormulaInf.IsSigma1`,
  `FirstOrder.Language.BoundedFormulaInf.IsSigma`, `FirstOrder.Language.BoundedFormulaInf.IsPi`,
  `FirstOrder.Language.BoundedFormulaInf.IsPi.exists_isSigma_realize_not_iff`,
  `FirstOrder.Language.BoundedFormulaInf.exists_lt_omega_one_isSigma_realize_iff`: the transfinite
  positive $\Sigma_\beta / \Pi_\beta$ classes of $\mathcal{L}_{\omega_1\omega}$, syntactic closure
  laws, De Morgan negation duality, and exhaustiveness below $\omega_1$.
- `FirstOrder.Language.BoundedFormula.IsPositiveExistential.isSigma1_toOmega`,
  `FirstOrder.Language.BoundedFormula.isSigma1_toOmega_iff`,
  `FirstOrder.Language.BoundedFormula.isSigma_one_toOmega_iff`: exact `iff` bridges identifying
  finitary positive existential formulas with the finitary image of $\Sigma_1$ (and `IsSigma 1`)
  along `BoundedFormula.toOmega`.
- `FirstOrder.Language.BoundedFormulaInf.IsLevySigma`,
  `FirstOrder.Language.BoundedFormulaInf.IsLevyPi`,
  `FirstOrder.Language.BoundedFormulaInf.IsLevyPi.exists_isLevySigma_realize_not_iff`,
  `FirstOrder.Language.BoundedFormulaInf.IsLevySigma.exists_isLevyPi_realize_not_iff`,
  `FirstOrder.Language.BoundedFormulaInf.IsLevyPi.exists_isLevySigma_not_equivTo`,
  `FirstOrder.Language.BoundedFormulaInf.IsLevySigma.exists_isLevyPi_not_equivTo`,
  `FirstOrder.Language.BoundedFormulaInf.exists_isLevyPi_equivTo_iff_exists_isLevySigma_not_equivTo`
  and
  `FirstOrder.Language.BoundedFormulaInf.exists_isLevySigma_equivTo_iff_exists_isLevyPi_not_equivTo`
  alongside `FirstOrder.Language.BoundedFormulaInf.exists_lt_omega_one_isLevySigma_realize_iff` and
  `FirstOrder.Language.BoundedFormulaInf.exists_lt_omega_one_isLevySigma_equivTo`: the
  infinitary Borel / Lévy hierarchy generated from embedded finitary quantifier-free formulas,
  inclusions from `IsSigma`/`IsPi`, two-way De Morgan duality, and exhaustiveness below $\omega_1$.

## References

* Matthew Harrison-Trainor, Miles Kretschmer, *Infinitary Logic Has No Expressive Efficiency
  Over Finitary Logic*, arXiv:2209.05615 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
open scoped Ordinal
universe u v u' u'' v' uι uκ w w'

namespace FirstOrder.Language.BoundedFormulaInf

/-! ### 1. Transfinite positive hierarchy (`IsSigma1`, `IsSigma`, `IsPi`) on `BoundedFormulaω` -/

section PositiveHierarchy
variable {L : Language.{u, v}} {α : Type u'}

/-- The positive existential $\Sigma_1$ class of $\mathcal{L}_{\omega_1\omega}$, generated from
$\bot$, $\top$, equality atoms, and relational atoms under binary conjunction and disjunction,
countable disjunction, and existential quantification.

This is the positive existential $\Sigma_1$ class of $\mathcal{L}_{\omega_1\omega}$, distinct from
the finitary Lévy $\Sigma_1$ hierarchy `FirstOrder.Language.BoundedFormula.IsSigma1` of set
theory, which allows negation inside bounded $\Delta_0$ formulas. -/
inductive IsSigma1 {α : Type u'} : ∀ {n : ℕ}, L.BoundedFormulaω α n → Prop
  /-- Falsum $\bot$ belongs to $\Sigma_1$. -/
  | bot {n : ℕ} : IsSigma1 (⊥ : L.BoundedFormulaω α n)
  /-- Verum $\top$ belongs to $\Sigma_1$. -/
  | top {n : ℕ} : IsSigma1 (⊤ : L.BoundedFormulaω α n)
  /-- Every equality atom belongs to $\Sigma_1$. -/
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : IsSigma1 (.equal t₁ t₂)
  /-- Every relational atom belongs to $\Sigma_1$. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : IsSigma1 (.rel R ts)
  /-- Binary conjunction preserves $\Sigma_1$. -/
  | inf {n : ℕ} {φ ψ : L.BoundedFormulaω α n} : IsSigma1 φ → IsSigma1 ψ → IsSigma1 (φ ⊓ ψ)
  /-- Binary disjunction preserves $\Sigma_1$. -/
  | sup {n : ℕ} {φ ψ : L.BoundedFormulaω α n} : IsSigma1 φ → IsSigma1 ψ → IsSigma1 (φ ⊔ ψ)
  /-- Countable disjunction preserves $\Sigma_1$. -/
  | iSup {n : ℕ} {φs : ℕ → L.BoundedFormulaω α n} :
      (∀ i, IsSigma1 (φs i)) → IsSigma1 (.iSup φs)
  /-- Existential quantification preserves $\Sigma_1$. -/
  | ex {n : ℕ} {φ : L.BoundedFormulaω α (n + 1)} : IsSigma1 φ → IsSigma1 φ.ex

/-- Every $\Sigma_1$ formula of $\mathcal{L}_{\omega_1\omega}$ is positive existential. -/
theorem IsSigma1.isPositiveExistential {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsSigma1) :
    φ.IsPositiveExistential := by
  induction h with
  | bot => exact .bot | top => exact .top | equal t₁ t₂ => exact .equal t₁ t₂
  | rel R ts => exact .rel R ts | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂ | iSup _ ih => exact .iSup ih | ex _ ih => exact .ex ih

/-- Every $\Sigma_1$ formula of $\mathcal{L}_{\omega_1\omega}$ is preserved forward along arbitrary
$\mathcal{L}$-homomorphisms. -/
theorem IsSigma1.realize_hom {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [FirstOrder.Language.HomClass L F M N] (f : F)
    {n : ℕ} {φ : L.BoundedFormulaω α n} (hφ : φ.IsSigma1) {v : α → M} {xs : Fin n → M}
    (h : φ.Realize v xs) : φ.Realize (f ∘ v) (f ∘ xs) :=
  hφ.isPositiveExistential.realize_hom f h

/-- The negated equality $\neg(x_0 = x_1)$ is never in `IsSigma1`. -/
theorem not_isSigma1_not_equal :
    ¬ ((equal (.var (.inr 0)) (.var (.inr 1)) : L.BoundedFormulaω α 2).not).IsSigma1 :=
  fun h ↦ isExistential_and_not_isPositiveExistential_not_equal.2 h.isPositiveExistential

/-- The transfinite positive $\Sigma_\beta$ hierarchy of $\mathcal{L}_{\omega_1\omega}$ formulas,
indexed by nonzero ordinals $\beta \in \mathrm{Ordinal}_0$. -/
inductive IsSigma {α : Type u'} : Ordinal.{0} → ∀ {n : ℕ}, L.BoundedFormulaω α n → Prop
  /-- Falsum $\bot$ belongs to $\Sigma_\beta$ for $\beta \ge 1$. -/
  | bot {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} : IsSigma β (⊥ : L.BoundedFormulaω α n)
  /-- Verum $\top$ belongs to $\Sigma_\beta$ for $\beta \ge 1$. -/
  | top {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} : IsSigma β (⊤ : L.BoundedFormulaω α n)
  /-- Every equality atom belongs to $\Sigma_\beta$ for $\beta \ge 1$. -/
  | equal {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
      IsSigma β (.equal t₁ t₂)
  /-- Every relational atom belongs to $\Sigma_\beta$ for $\beta \ge 1$. -/
  | rel {β : Ordinal.{0}} (hβ : 1 ≤ β) {n l : ℕ} (R : L.Relations l)
      (ts : Fin l → L.Term (α ⊕ Fin n)) : IsSigma β (.rel R ts)
  /-- Negating a $\Sigma_\gamma$ formula ($1 \le \gamma < \beta$) yields a $\Sigma_\beta$
  formula. -/
  | neg {γ β : Ordinal.{0}} (hγ : 1 ≤ γ) (hγβ : γ < β) {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsSigma γ φ → IsSigma β φ.not
  /-- Binary conjunction preserves $\Sigma_\beta$. -/
  | inf {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsSigma β φ → IsSigma β ψ → IsSigma β (φ ⊓ ψ)
  /-- Binary disjunction preserves $\Sigma_\beta$. -/
  | sup {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsSigma β φ → IsSigma β ψ → IsSigma β (φ ⊔ ψ)
  /-- Countable disjunction preserves $\Sigma_\beta$ for $\beta \ge 1$. -/
  | iSup {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {φs : ℕ → L.BoundedFormulaω α n} :
      (∀ i, IsSigma β (φs i)) → IsSigma β (.iSup φs)
  /-- Existential quantification preserves $\Sigma_\beta$. -/
  | ex {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α (n + 1)} :
      IsSigma β φ → IsSigma β φ.ex
  /-- Cumulative upward monotonicity in the ordinal level. -/
  | mono {γ β : Ordinal.{0}} (hγβ : γ ≤ β) {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsSigma γ φ → IsSigma β φ

/-- The transfinite positive $\Pi_\beta$ hierarchy of $\mathcal{L}_{\omega_1\omega}$ formulas,
indexed by nonzero ordinals $\beta \in \mathrm{Ordinal}_0$. -/
inductive IsPi {α : Type u'} : Ordinal.{0} → ∀ {n : ℕ}, L.BoundedFormulaω α n → Prop
  /-- The negation of any $\Sigma_\beta$ formula belongs to $\Pi_\beta$. -/
  | negSigma {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsSigma β φ → IsPi β φ.not
  /-- Falsum $\bot$ belongs to $\Pi_\beta$ for $\beta \ge 1$. -/
  | bot {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} : IsPi β (⊥ : L.BoundedFormulaω α n)
  /-- Verum $\top$ belongs to $\Pi_\beta$ for $\beta \ge 1$. -/
  | top {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} : IsPi β (⊤ : L.BoundedFormulaω α n)
  /-- Implications between $\Sigma_\gamma$ formulas ($1 \le \gamma < \beta$) belong to
  $\Pi_\beta$. -/
  | impLower {γ β : Ordinal.{0}} (hγ : 1 ≤ γ) (hγβ : γ < β) {n : ℕ}
      {φ ψ : L.BoundedFormulaω α n} : IsSigma γ φ → IsSigma γ ψ → IsPi β (φ.imp ψ)
  /-- Binary conjunction preserves $\Pi_\beta$. -/
  | inf {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsPi β φ → IsPi β ψ → IsPi β (φ ⊓ ψ)
  /-- Binary disjunction preserves $\Pi_\beta$. -/
  | sup {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsPi β φ → IsPi β ψ → IsPi β (φ ⊔ ψ)
  /-- Countable conjunction preserves $\Pi_\beta$ for $\beta \ge 1$. -/
  | iInf {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {φs : ℕ → L.BoundedFormulaω α n} :
      (∀ i, IsPi β (φs i)) → IsPi β (.iInf φs)
  /-- Universal quantification preserves $\Pi_\beta$. -/
  | all {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α (n + 1)} :
      IsPi β φ → IsPi β φ.all
  /-- Cumulative upward monotonicity in the ordinal level. -/
  | mono {γ β : Ordinal.{0}} (hγβ : γ ≤ β) {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsPi γ φ → IsPi β φ

/-- Every $\Sigma_\beta$ membership has ordinal level $1 \le \beta$. -/
theorem IsSigma.one_le {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsSigma β) :
    1 ≤ β := by
  induction h with
  | bot hβ | top hβ | equal hβ | rel hβ | iSup hβ => exact hβ
  | neg hγ hγβ => exact hγ.trans hγβ.le
  | inf _ _ ih _ | sup _ _ ih _ | ex _ ih => exact ih
  | mono hγβ _ ih => exact ih.trans hγβ

/-- No formula belongs to $\Sigma_0$. -/
@[simp]
theorem not_isSigma_zero {n : ℕ} {φ : L.BoundedFormulaω α n} : ¬ φ.IsSigma 0 :=
  fun h ↦ not_le_of_gt zero_lt_one h.one_le

/-- Every $\Pi_\beta$ membership has ordinal level $1 \le \beta$. -/
theorem IsPi.one_le {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsPi β) :
    1 ≤ β := by
  induction h with
  | negSigma hφ => exact hφ.one_le | bot hβ | top hβ | iInf hβ => exact hβ
  | impLower hγ hγβ => exact hγ.trans hγβ.le
  | inf _ _ ih _ | sup _ _ ih _ | all _ ih => exact ih
  | mono hγβ _ ih => exact ih.trans hγβ

/-- No formula belongs to $\Pi_0$. -/
@[simp]
theorem not_isPi_zero {n : ℕ} {φ : L.BoundedFormulaω α n} : ¬ φ.IsPi 0 :=
  fun h ↦ not_le_of_gt zero_lt_one h.one_le

/-- Level $1$ of `IsSigma` coincides with the positive existential class `IsSigma1`. -/
@[simp, grind =]
theorem isSigma_one_iff {n : ℕ} {φ : L.BoundedFormulaω α n} : φ.IsSigma 1 ↔ φ.IsSigma1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have aux : ∀ {β : Ordinal.{0}} {m : ℕ} {ψ : L.BoundedFormulaω α m},
        ψ.IsSigma β → β ≤ 1 → ψ.IsSigma1 := by
      intro β m ψ hψ; induction hψ with
      | bot => exact fun _ ↦ .bot | top => exact fun _ ↦ .top
      | equal _ t₁ t₂ => exact fun _ ↦ .equal t₁ t₂ | rel _ R ts => exact fun _ ↦ .rel R ts
      | neg hγ hγβ => exact fun hβ ↦ absurd (hγ.trans_lt (hγβ.trans_le hβ)) (lt_irrefl 1)
      | inf _ _ ih₁ ih₂ => exact fun hβ ↦ .inf (ih₁ hβ) (ih₂ hβ)
      | sup _ _ ih₁ ih₂ => exact fun hβ ↦ .sup (ih₁ hβ) (ih₂ hβ)
      | iSup _ _ ih => exact fun hβ ↦ .iSup fun i ↦ ih i hβ
      | ex _ ih => exact fun hβ ↦ .ex (ih hβ)
      | mono hγβ _ ih => exact fun hβ ↦ ih (hγβ.trans hβ)
    exact aux h le_rfl
  · induction h with
    | bot => exact .bot le_rfl | top => exact .top le_rfl
    | equal t₁ t₂ => exact .equal le_rfl t₁ t₂ | rel R ts => exact .rel le_rfl R ts
    | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
    | iSup _ ih => exact .iSup le_rfl ih | ex _ ih => exact .ex ih

/-- Bound-variable term substitution `substBounds` preserves `IsSigma β`. -/
theorem IsSigma.substBounds {β : Ordinal.{0}} {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    {φ : L.BoundedFormulaω α m} (h : φ.IsSigma β) :
    (BoundedFormulaInf.substBounds σ φ).IsSigma β := by
  induction h generalizing k with
  | bot hβ => rw [substBounds_bot]; exact .bot hβ | top hβ => rw [substBounds_top]; exact .top hβ
  | equal hβ => rw [substBounds_equal]; exact .equal hβ _ _
  | rel hβ => rw [substBounds_rel]; exact .rel hβ _ _
  | neg hγ hγβ _ ih => rw [substBounds_not]; exact .neg hγ hγβ (ih σ)
  | inf _ _ ih₁ ih₂ => rw [substBounds_inf]; exact .inf (ih₁ σ) (ih₂ σ)
  | sup _ _ ih₁ ih₂ => rw [substBounds_sup]; exact .sup (ih₁ σ) (ih₂ σ)
  | iSup hβ _ ih => rw [substBounds_iSup]; exact .iSup hβ fun i ↦ ih i σ
  | ex _ ih => rw [substBounds_ex]; exact .ex (ih _)
  | mono hγβ _ ih => exact .mono hγβ (ih σ)

/-- Bound-variable term substitution `substBounds` preserves `IsPi β`. -/
theorem IsPi.substBounds {β : Ordinal.{0}} {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    {φ : L.BoundedFormulaω α m} (h : φ.IsPi β) :
    (BoundedFormulaInf.substBounds σ φ).IsPi β := by
  induction h generalizing k with
  | negSigma hφ => rw [substBounds_not]; exact .negSigma (hφ.substBounds σ)
  | bot hβ => rw [substBounds_bot]; exact .bot hβ | top hβ => rw [substBounds_top]; exact .top hβ
  | impLower hγ hγβ hφ hψ =>
    rw [substBounds_imp]; exact .impLower hγ hγβ (hφ.substBounds σ) (hψ.substBounds σ)
  | inf _ _ ih₁ ih₂ => rw [substBounds_inf]; exact .inf (ih₁ σ) (ih₂ σ)
  | sup _ _ ih₁ ih₂ => rw [substBounds_sup]; exact .sup (ih₁ σ) (ih₂ σ)
  | iInf hβ _ ih => rw [substBounds_iInf]; exact .iInf hβ fun i ↦ ih i σ
  | all _ ih => rw [substBounds_all]; exact .all (ih _)
  | mono hγβ _ ih => exact .mono hγβ (ih σ)

/-- Bound-variable relabeling `mapBound` preserves `IsSigma β`. -/
theorem IsSigma.mapBound {β : Ordinal.{0}} {m n : ℕ} (f : Fin m → Fin n)
    {φ : L.BoundedFormulaω α m} (h : φ.IsSigma β) : (φ.mapBound f).IsSigma β := by
  rw [mapBound_eq_substBounds]; exact h.substBounds _

/-- Bound-variable relabeling `mapBound` preserves `IsPi β`. -/
theorem IsPi.mapBound {β : Ordinal.{0}} {m n : ℕ} (f : Fin m → Fin n)
    {φ : L.BoundedFormulaω α m} (h : φ.IsPi β) : (φ.mapBound f).IsPi β := by
  rw [mapBound_eq_substBounds]; exact h.substBounds _

/-- Weakening bound-variable arity via `castLE` preserves `IsSigma β`. -/
theorem IsSigma.castLE {β : Ordinal.{0}} {m n : ℕ} (hmn : m ≤ n) {φ : L.BoundedFormulaω α m}
    (h : φ.IsSigma β) : (φ.castLE hmn).IsSigma β := by rw [castLE_def]; exact h.mapBound _

/-- Weakening bound-variable arity via `castLE` preserves `IsPi β`. -/
theorem IsPi.castLE {β : Ordinal.{0}} {m n : ℕ} (hmn : m ≤ n) {φ : L.BoundedFormulaω α m}
    (h : φ.IsPi β) : (φ.castLE hmn).IsPi β := by rw [castLE_def]; exact h.mapBound _

/-- Free-variable term substitution `TauCeti.BoundedFormulaInf.subst` preserves `IsSigma β`. -/
theorem IsSigma.subst {β : Ordinal.{0}} {γ : Type u''} (f : α → L.Term γ)
    {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsSigma β) :
    (TauCeti.BoundedFormulaInf.subst φ f).IsSigma β := by
  induction h with
  | bot hβ => rw [TauCeti.BoundedFormulaInf.subst_bot]; exact .bot hβ
  | top hβ => rw [TauCeti.BoundedFormulaInf.subst_top]; exact .top hβ
  | equal hβ => rw [TauCeti.BoundedFormulaInf.subst_equal]; exact .equal hβ _ _
  | rel hβ => rw [TauCeti.BoundedFormulaInf.subst_rel]; exact .rel hβ _ _
  | neg hγ hγβ _ ih => rw [TauCeti.BoundedFormulaInf.subst_not]; exact .neg hγ hγβ ih
  | inf _ _ ih₁ ih₂ => rw [TauCeti.BoundedFormulaInf.subst_inf]; exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => rw [TauCeti.BoundedFormulaInf.subst_sup]; exact .sup ih₁ ih₂
  | iSup hβ _ ih => rw [TauCeti.BoundedFormulaInf.subst_iSup]; exact .iSup hβ ih
  | ex _ ih => rw [TauCeti.BoundedFormulaInf.subst_ex]; exact .ex ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- Free-variable term substitution `TauCeti.BoundedFormulaInf.subst` preserves `IsPi β`. -/
theorem IsPi.subst {β : Ordinal.{0}} {γ : Type u''} (f : α → L.Term γ)
    {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsPi β) :
    (TauCeti.BoundedFormulaInf.subst φ f).IsPi β := by
  induction h with
  | negSigma hφ => rw [TauCeti.BoundedFormulaInf.subst_not]; exact .negSigma (hφ.subst f)
  | bot hβ => rw [TauCeti.BoundedFormulaInf.subst_bot]; exact .bot hβ
  | top hβ => rw [TauCeti.BoundedFormulaInf.subst_top]; exact .top hβ
  | impLower hγ hγβ hφ hψ =>
    rw [TauCeti.BoundedFormulaInf.subst_imp]; exact .impLower hγ hγβ (hφ.subst f) (hψ.subst f)
  | inf _ _ ih₁ ih₂ => rw [TauCeti.BoundedFormulaInf.subst_inf]; exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => rw [TauCeti.BoundedFormulaInf.subst_sup]; exact .sup ih₁ ih₂
  | iInf hβ _ ih => rw [TauCeti.BoundedFormulaInf.subst_iInf]; exact .iInf hβ ih
  | all _ ih => rw [TauCeti.BoundedFormulaInf.subst_all]; exact .all ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- Language homomorphisms preserve `IsSigma β`. -/
theorem IsSigma.onBoundedFormulaInf {L' : Language.{u'', v'}} (g : L →ᴸ L')
    {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsSigma β) :
    (g.onBoundedFormulaInf φ).IsSigma β := by
  induction h with
  | bot hβ => rw [LHom.onBoundedFormulaInf_bot]; exact .bot hβ
  | top hβ => rw [LHom.onBoundedFormulaInf_top]; exact .top hβ
  | equal hβ => rw [LHom.onBoundedFormulaInf_equal]; exact .equal hβ _ _
  | rel hβ => rw [LHom.onBoundedFormulaInf_rel]; exact .rel hβ _ _
  | neg hγ hγβ _ ih => rw [LHom.onBoundedFormulaInf_not]; exact .neg hγ hγβ ih
  | inf _ _ ih₁ ih₂ => rw [LHom.onBoundedFormulaInf_inf]; exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => rw [LHom.onBoundedFormulaInf_sup]; exact .sup ih₁ ih₂
  | iSup hβ _ ih => rw [LHom.onBoundedFormulaInf_iSup]; exact .iSup hβ ih
  | ex _ ih => rw [LHom.onBoundedFormulaInf_ex]; exact .ex ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- Language homomorphisms preserve `IsPi β`. -/
theorem IsPi.onBoundedFormulaInf {L' : Language.{u'', v'}} (g : L →ᴸ L')
    {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n} (h : φ.IsPi β) :
    (g.onBoundedFormulaInf φ).IsPi β := by
  induction h with
  | negSigma hφ => rw [LHom.onBoundedFormulaInf_not]; exact .negSigma (hφ.onBoundedFormulaInf g)
  | bot hβ => rw [LHom.onBoundedFormulaInf_bot]; exact .bot hβ
  | top hβ => rw [LHom.onBoundedFormulaInf_top]; exact .top hβ
  | impLower hγ hγβ hφ hψ =>
    rw [LHom.onBoundedFormulaInf_imp]
    exact .impLower hγ hγβ (hφ.onBoundedFormulaInf g) (hψ.onBoundedFormulaInf g)
  | inf _ _ ih₁ ih₂ => rw [LHom.onBoundedFormulaInf_inf]; exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => rw [LHom.onBoundedFormulaInf_sup]; exact .sup ih₁ ih₂
  | iInf hβ _ ih => rw [LHom.onBoundedFormulaInf_iInf]; exact .iInf hβ ih
  | all _ ih => rw [LHom.onBoundedFormulaInf_all]; exact .all ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- Full existential closure `exs` preserves `IsSigma β`. -/
theorem IsSigma.exs {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n}
    (h : φ.IsSigma β) : φ.exs.IsSigma β := close_exs .ex h

/-- Quantifying the last `k` bound variables via `exsLast` preserves `IsSigma β`. -/
theorem IsSigma.exsLast {β : Ordinal.{0}} {n k : ℕ} {φ : L.BoundedFormulaω α (n + k)}
    (h : φ.IsSigma β) : φ.exsLast.IsSigma β := close_exsLast .ex h

/-- Full universal closure `alls` preserves `IsPi β`. -/
theorem IsPi.alls {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n}
    (h : φ.IsPi β) : φ.alls.IsPi β := close_alls .all h

/-- Coded countable disjunction `iSupAlong c` preserves `IsSigma β` for $\beta \ge 1$. -/
theorem IsSigma.iSupAlong {κ : Type uκ} (c : TauCeti.IndexCoding κ ℕ)
    {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {φs : κ → L.BoundedFormulaω α n}
    (h : ∀ k, (φs k).IsSigma β) : (BoundedFormulaInf.iSupAlong c φs).IsSigma β :=
  close_iSupAlong c (.bot hβ) (.iSup hβ) h

/-- Coded countable conjunction `iInfAlong c` preserves `IsPi β` for $\beta \ge 1$. -/
theorem IsPi.iInfAlong {κ : Type uκ} (c : TauCeti.IndexCoding κ ℕ)
    {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {φs : κ → L.BoundedFormulaω α n}
    (h : ∀ k, (φs k).IsPi β) : (BoundedFormulaInf.iInfAlong c φs).IsPi β :=
  close_iInfAlong c (.top hβ) (.iInf hβ) h

/-- **De Morgan negation duality (universe-polymorphic).** Every $\Pi_\beta$ formula of
$\mathcal{L}_{\omega_1\omega}$ has a $\Sigma_\beta$ negation up to realization in every structure
in universe $w$, constructed uniformly from the syntax. -/
theorem IsPi.exists_isSigma_realize_not_iff {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} (h : φ.IsPi β) :
    ∃ ψ : L.BoundedFormulaω α n, ψ.IsSigma β ∧
      ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs := by
  induction h with
  | @negSigma _ _ φ₀ hφ =>
    exact ⟨φ₀, hφ, fun _ _ _ _ ↦ by simp only [realize_not, Classical.not_not]⟩
  | bot hβ =>
    exact ⟨⊤, .top hβ, fun _ _ _ _ ↦ by simp only [realize_top, realize_bot, not_false_eq_true]⟩
  | top hβ =>
    exact ⟨⊥, .bot hβ, fun _ _ _ _ ↦ by simp only [realize_bot, realize_top, not_true_eq_false]⟩
  | @impLower _ _ hγ hγβ _ φ₀ ψ₀ hφ hψ =>
    refine ⟨φ₀ ⊓ ψ₀.not, .inf (.mono hγβ.le hφ) (.neg hγ hγβ hψ), fun _ _ _ _ ↦ ?_⟩
    simp only [realize_inf, realize_not, realize_imp, Classical.not_imp]
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁; obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂
    exact ⟨ψ₁ ⊔ ψ₂, .sup hψ₁ hψ₂, fun M _ v xs ↦ by
      rw [realize_sup, realize_inf, not_and_or, heq₁ M v xs, heq₂ M v xs]⟩
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁; obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂
    exact ⟨ψ₁ ⊓ ψ₂, .inf hψ₁ hψ₂, fun M _ v xs ↦ by
      rw [realize_inf, realize_sup, not_or, heq₁ M v xs, heq₂ M v xs]⟩
  | iInf hβ _ ih =>
    choose ψs hψs heqs using ih; refine ⟨.iSup ψs, .iSup hβ hψs, fun M _ v xs ↦ ?_⟩
    rw [realize_iSup, realize_iInf, not_forall]; exact exists_congr fun i ↦ heqs i M v xs
  | all _ ih =>
    obtain ⟨ψ, hψ, heq⟩ := ih; refine ⟨ψ.ex, .ex hψ, fun M _ v xs ↦ ?_⟩
    rw [realize_ex, realize_all, not_forall]; exact exists_congr fun y ↦ heq M v (Fin.snoc xs y)
  | mono hγβ _ ih => obtain ⟨ψ, hψ, heq⟩ := ih; exact ⟨ψ, .mono hγβ hψ, heq⟩

/-- Every $\Pi_\beta$ formula is semantically equivalent (`EquivTo`) across universe $w$ to the
negation of a $\Sigma_\beta$ formula. -/
theorem IsPi.exists_isSigma_not_equivTo {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} (h : φ.IsPi β) :
    ∃ ψ : L.BoundedFormulaω α n, ψ.IsSigma β ∧ EquivTo.{u, v, 0, u', w} φ ψ.not := by
  obtain ⟨ψ, hψ, heq⟩ := IsPi.exists_isSigma_realize_not_iff.{u, v, u', w} h
  exact ⟨ψ, hψ, fun M _ v xs ↦ by rw [realize_not, heq M v xs, Classical.not_not]⟩

/-- A formula is semantically equivalent (`EquivTo`) across universe $w$ to a $\Pi_\beta$ formula
if and only if it is semantically equivalent across universe $w$ to the negation of a
$\Sigma_\beta$ formula. -/
theorem exists_isPi_equivTo_iff_exists_isSigma_not_equivTo {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} :
    (∃ χ : L.BoundedFormulaω α n, χ.IsPi β ∧ EquivTo.{u, v, 0, u', w} φ χ) ↔
      (∃ ψ : L.BoundedFormulaω α n, ψ.IsSigma β ∧ EquivTo.{u, v, 0, u', w} φ ψ.not) :=
  ⟨fun ⟨_, hχ, heq⟩ ↦ let ⟨ψ, hψ, heq'⟩ := hχ.exists_isSigma_not_equivTo; ⟨ψ, hψ, heq.trans heq'⟩,
    fun ⟨ψ, hψ, heq⟩ ↦ ⟨ψ.not, .negSigma hψ, heq⟩⟩

private theorem exists_lt_omega_one_isSigma_pair :
    ∀ {n : ℕ} (φ : L.BoundedFormulaω α n),
      ∃ (β : Ordinal.{0}) (ψpos ψneg : L.BoundedFormulaω α n),
        1 ≤ β ∧ β < ω₁ ∧ ψpos.IsSigma β ∧ ψneg.IsSigma β ∧
        (∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
          ψpos.Realize v xs ↔ φ.Realize v xs) ∧
        (∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
          ψneg.Realize v xs ↔ ¬ φ.Realize v xs) := by
  have h1lt : (1 : Ordinal.{0}) < ω₁ := Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one
  intro n φ; induction φ with
  | falsum =>
    exact ⟨1, ⊥, ⊤, le_rfl, h1lt, .bot le_rfl, .top le_rfl, fun _ _ _ _ ↦ Iff.rfl,
      fun _ _ _ _ ↦ by simp only [realize_top, realize_falsum, not_false_eq_true]⟩
  | equal t₁ t₂ =>
    exact ⟨Order.succ 1, BoundedFormulaInf.equal t₁ t₂, (BoundedFormulaInf.equal t₁ t₂).not,
      Order.le_succ 1, (Cardinal.isSuccLimit_omega 1).succ_lt h1lt,
      .equal (Order.le_succ 1) t₁ t₂, .neg le_rfl (Order.lt_succ 1) (.equal le_rfl t₁ t₂),
      fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩
  | rel R ts =>
    exact ⟨Order.succ 1, BoundedFormulaInf.rel R ts, (BoundedFormulaInf.rel R ts).not,
      Order.le_succ 1, (Cardinal.isSuccLimit_omega 1).succ_lt h1lt,
      .rel (Order.le_succ 1) R ts, .neg le_rfl (Order.lt_succ 1) (.rel le_rfl R ts),
      fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨β₁, p₁, q₁, h1₁, hlt₁, hp₁, hq₁, hp_eq₁, hq_eq₁⟩ := ih₁
    obtain ⟨β₂, p₂, q₂, _, hlt₂, hp₂, hq₂, hp_eq₂, hq_eq₂⟩ := ih₂
    refine ⟨max β₁ β₂, q₁ ⊔ p₂, p₁ ⊓ q₂, h1₁.trans (le_max_left β₁ β₂), max_lt hlt₁ hlt₂,
      .sup (.mono (le_max_left β₁ β₂) hq₁) (.mono (le_max_right β₁ β₂) hp₂),
      .inf (.mono (le_max_left β₁ β₂) hp₁) (.mono (le_max_right β₁ β₂) hq₂),
      fun M _ v xs ↦ ?_, fun M _ v xs ↦ ?_⟩
    · rw [realize_sup, realize_imp, hq_eq₁ M v xs, hp_eq₂ M v xs, imp_iff_not_or]
    · rw [realize_inf, realize_imp, hp_eq₁ M v xs, hq_eq₂ M v xs, Classical.not_imp]
  | all φ₀ ih =>
    obtain ⟨β₀, _, q₀, h1₀, hlt₀, _, hq₀, _, hq_eq₀⟩ := ih
    refine ⟨Order.succ β₀, q₀.ex.not, q₀.ex, h1₀.trans (Order.le_succ β₀),
      (Cardinal.isSuccLimit_omega 1).succ_lt hlt₀,
      .neg h1₀ (Order.lt_succ β₀) (.ex hq₀), .mono (Order.le_succ β₀) (.ex hq₀),
      fun M _ v xs ↦ ?_, fun M _ v xs ↦ ?_⟩
    · rw [realize_not, realize_ex, realize_all, not_exists]
      exact forall_congr' fun y ↦ by rw [hq_eq₀ M v (Fin.snoc xs y), Classical.not_not]
    · rw [realize_ex, realize_all, not_forall]
      exact exists_congr fun y ↦ hq_eq₀ M v (Fin.snoc xs y)
  | iSup φs ih =>
    choose βs ps _ h1s hlts hps _ hp_eqs _ using ih; let γ := ⨆ i, βs i
    have h1γ : 1 ≤ γ := (h1s 0).trans (Ordinal.le_iSup βs 0)
    have hsup : (BoundedFormulaInf.iSup ps).IsSigma γ :=
      .iSup h1γ fun i ↦ .mono (Ordinal.le_iSup βs i) (hps i)
    refine ⟨Order.succ γ, BoundedFormulaInf.iSup ps, (BoundedFormulaInf.iSup ps).not,
      h1γ.trans (Order.le_succ γ),
      (Cardinal.isSuccLimit_omega 1).succ_lt (Ordinal.iSup_lt_omega_one hlts),
      .mono (Order.le_succ γ) hsup, .neg h1γ (Order.lt_succ γ) hsup,
      fun M _ v xs ↦ ?_, fun M _ v xs ↦ ?_⟩
    · rw [realize_iSup, realize_iSup]; exact exists_congr fun i ↦ hp_eqs i M v xs
    · rw [realize_not, realize_iSup, realize_iSup]
      exact not_congr (exists_congr fun i ↦ hp_eqs i M v xs)
  | iInf φs ih =>
    choose βs _ qs h1s hlts _ hqs _ hq_eqs using ih; let γ := ⨆ i, βs i
    have h1γ : 1 ≤ γ := (h1s 0).trans (Ordinal.le_iSup βs 0)
    have hsup : (BoundedFormulaInf.iSup qs).IsSigma γ :=
      .iSup h1γ fun i ↦ .mono (Ordinal.le_iSup βs i) (hqs i)
    refine ⟨Order.succ γ, (BoundedFormulaInf.iSup qs).not, BoundedFormulaInf.iSup qs,
      h1γ.trans (Order.le_succ γ),
      (Cardinal.isSuccLimit_omega 1).succ_lt (Ordinal.iSup_lt_omega_one hlts),
      .neg h1γ (Order.lt_succ γ) hsup, .mono (Order.le_succ γ) hsup,
      fun M _ v xs ↦ ?_, fun M _ v xs ↦ ?_⟩
    · rw [realize_not, realize_iSup, realize_iInf, not_exists]
      exact forall_congr' fun i ↦ by rw [hq_eqs i M v xs, Classical.not_not]
    · rw [realize_iSup, realize_iInf, not_forall]; exact exists_congr fun i ↦ hq_eqs i M v xs

/-- **Countable exhaustiveness (universe-polymorphic).** Every $\mathcal{L}_{\omega_1\omega}$
formula is logically equivalent across all structures in universe $w$ to a $\Sigma_\beta$ formula
at some countable ordinal level $1 \le \beta < \omega_1$ constructed uniformly from the syntax. -/
theorem exists_lt_omega_one_isSigma_realize_iff {n : ℕ} (φ : L.BoundedFormulaω α n) :
    ∃ (β : Ordinal.{0}) (ψ : L.BoundedFormulaω α n), 1 ≤ β ∧ β < ω₁ ∧ ψ.IsSigma β ∧
      ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ φ.Realize v xs := by
  obtain ⟨β, ψpos, _, h1β, hltβ, hψpos, _, heq, _⟩ :=
    exists_lt_omega_one_isSigma_pair.{u, v, u', w} φ
  exact ⟨β, ψpos, h1β, hltβ, hψpos, heq⟩

/-- Every $\mathcal{L}_{\omega_1\omega}$ formula is `EquivTo` across universe $w$ a
$\Sigma_\beta$ formula at some countable ordinal level $1 \le \beta < \omega_1$. -/
theorem exists_lt_omega_one_isSigma_equivTo {n : ℕ} (φ : L.BoundedFormulaω α n) :
    ∃ (β : Ordinal.{0}) (ψ : L.BoundedFormulaω α n), 1 ≤ β ∧ β < ω₁ ∧ ψ.IsSigma β ∧
      EquivTo.{u, v, 0, u', w} φ ψ := by
  obtain ⟨β, ψ, h1β, hltβ, hψ, heq⟩ := exists_lt_omega_one_isSigma_realize_iff.{u, v, u', w} φ
  exact ⟨β, ψ, h1β, hltβ, hψ, fun M _ v xs ↦ (heq M v xs).symm⟩
end PositiveHierarchy

/-! ### 2. Infinitary Borel / Lévy hierarchy (`IsLevySigma`, `IsLevyPi`) on `BoundedFormulaω` -/

section LevyHierarchy
variable {L : Language.{u, v}} {α : Type u'}

mutual
/-- The infinitary Borel / Lévy $\Sigma_\beta^{\mathrm{inf}}$ class of
$\mathcal{L}_{\omega_1\omega}$ formulas, generated from embedded finitary quantifier-free formulas
(`BoundedFormula.IsQF`) and strictly lower $\Pi_\gamma^{\mathrm{inf}}$ levels ($\gamma < \beta$)
under binary conjunction and disjunction, countable disjunction, and existential quantification. -/
inductive IsLevySigma {α : Type u'} : Ordinal.{0} → ∀ {n : ℕ}, L.BoundedFormulaω α n → Prop
  /-- Every embedded finitary quantifier-free formula belongs to $\Sigma_\beta^{\mathrm{inf}}$
  for $\beta \ge 1$. -/
  | of_isQF {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {θ : L.BoundedFormula α n}
      (hθ : θ.IsQF) : IsLevySigma β θ.toOmega
  /-- Every $\Pi_\gamma^{\mathrm{inf}}$ formula ($1 \le \gamma < \beta$) embeds into
  $\Sigma_\beta^{\mathrm{inf}}$. -/
  | of_isLevyPi_lt {γ β : Ordinal.{0}} (hγ : 1 ≤ γ) (hγβ : γ < β) {n : ℕ}
      {φ : L.BoundedFormulaω α n} : IsLevyPi γ φ → IsLevySigma β φ
  /-- Negating a $\Sigma_\gamma^{\mathrm{inf}}$ formula ($1 \le \gamma < \beta$) yields a
  $\Sigma_\beta^{\mathrm{inf}}$ formula. -/
  | neg {γ β : Ordinal.{0}} (hγ : 1 ≤ γ) (hγβ : γ < β) {n : ℕ}
      {φ : L.BoundedFormulaω α n} : IsLevySigma γ φ → IsLevySigma β φ.not
  /-- Binary conjunction preserves $\Sigma_\beta^{\mathrm{inf}}$. -/
  | inf {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsLevySigma β φ → IsLevySigma β ψ → IsLevySigma β (φ ⊓ ψ)
  /-- Binary disjunction preserves $\Sigma_\beta^{\mathrm{inf}}$. -/
  | sup {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsLevySigma β φ → IsLevySigma β ψ → IsLevySigma β (φ ⊔ ψ)
  /-- Countable disjunction preserves $\Sigma_\beta^{\mathrm{inf}}$ for $\beta \ge 1$. -/
  | iSup {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {φs : ℕ → L.BoundedFormulaω α n} :
      (∀ i, IsLevySigma β (φs i)) → IsLevySigma β (.iSup φs)
  /-- Existential quantification preserves $\Sigma_\beta^{\mathrm{inf}}$. -/
  | ex {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α (n + 1)} :
      IsLevySigma β φ → IsLevySigma β φ.ex
  /-- Cumulative upward monotonicity in the ordinal level. -/
  | mono {γ β : Ordinal.{0}} (hγβ : γ ≤ β) {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsLevySigma γ φ → IsLevySigma β φ

/-- The infinitary Borel / Lévy $\Pi_\beta^{\mathrm{inf}}$ class of $\mathcal{L}_{\omega_1\omega}$
formulas, generated from embedded finitary quantifier-free formulas (`BoundedFormula.IsQF`),
negations of $\Sigma_\beta^{\mathrm{inf}}$ formulas, and strictly lower
$\Sigma_\gamma^{\mathrm{inf}}$ levels ($\gamma < \beta$) under binary conjunction and disjunction,
countable conjunction, and universal quantification. -/
inductive IsLevyPi {α : Type u'} : Ordinal.{0} → ∀ {n : ℕ}, L.BoundedFormulaω α n → Prop
  /-- Every embedded finitary quantifier-free formula belongs to $\Pi_\beta^{\mathrm{inf}}$ for
  $\beta \ge 1$. -/
  | of_isQF {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {θ : L.BoundedFormula α n}
      (hθ : θ.IsQF) : IsLevyPi β θ.toOmega
  /-- Every $\Sigma_\gamma^{\mathrm{inf}}$ formula ($1 \le \gamma < \beta$) embeds into
  $\Pi_\beta^{\mathrm{inf}}$. -/
  | of_isLevySigma_lt {γ β : Ordinal.{0}} (hγ : 1 ≤ γ) (hγβ : γ < β) {n : ℕ}
      {φ : L.BoundedFormulaω α n} : IsLevySigma γ φ → IsLevyPi β φ
  /-- The negation of any $\Sigma_\beta^{\mathrm{inf}}$ formula belongs to
  $\Pi_\beta^{\mathrm{inf}}$. -/
  | negSigma {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsLevySigma β φ → IsLevyPi β φ.not
  /-- Implications between $\Sigma_\gamma^{\mathrm{inf}}$ formulas ($1 \le \gamma < \beta$)
  belong to $\Pi_\beta^{\mathrm{inf}}$. -/
  | impLower {γ β : Ordinal.{0}} (hγ : 1 ≤ γ) (hγβ : γ < β) {n : ℕ}
      {φ ψ : L.BoundedFormulaω α n} : IsLevySigma γ φ → IsLevySigma γ ψ → IsLevyPi β (φ.imp ψ)
  /-- Binary conjunction preserves $\Pi_\beta^{\mathrm{inf}}$. -/
  | inf {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsLevyPi β φ → IsLevyPi β ψ → IsLevyPi β (φ ⊓ ψ)
  /-- Binary disjunction preserves $\Pi_\beta^{\mathrm{inf}}$. -/
  | sup {β : Ordinal.{0}} {n : ℕ} {φ ψ : L.BoundedFormulaω α n} :
      IsLevyPi β φ → IsLevyPi β ψ → IsLevyPi β (φ ⊔ ψ)
  /-- Countable conjunction preserves $\Pi_\beta^{\mathrm{inf}}$ for $\beta \ge 1$. -/
  | iInf {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {φs : ℕ → L.BoundedFormulaω α n} :
      (∀ i, IsLevyPi β (φs i)) → IsLevyPi β (.iInf φs)
  /-- Universal quantification preserves $\Pi_\beta^{\mathrm{inf}}$. -/
  | all {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α (n + 1)} :
      IsLevyPi β φ → IsLevyPi β φ.all
  /-- Cumulative upward monotonicity in the ordinal level. -/
  | mono {γ β : Ordinal.{0}} (hγβ : γ ≤ β) {n : ℕ} {φ : L.BoundedFormulaω α n} :
      IsLevyPi γ φ → IsLevyPi β φ
end

private theorem isLevy_ind
    {P Q : Ordinal.{0} → (n : ℕ) → L.BoundedFormulaω α n → Prop}
    (sqf : ∀ {β} (_ : 1 ≤ β) {n} {θ : L.BoundedFormula α n} (_ : θ.IsQF), P β n θ.toOmega)
    (slt : ∀ {γ β} (_ : 1 ≤ γ) (_ : γ < β) {n} {φ : L.BoundedFormulaω α n}, Q γ n φ → P β n φ)
    (sneg : ∀ {γ β} (_ : 1 ≤ γ) (_ : γ < β) {n} {φ : L.BoundedFormulaω α n},
      IsLevySigma γ φ → P γ n φ → P β n φ.not)
    (sinf : ∀ {β n} {φ ψ : L.BoundedFormulaω α n}, P β n φ → P β n ψ → P β n (φ ⊓ ψ))
    (ssup : ∀ {β n} {φ ψ : L.BoundedFormulaω α n}, P β n φ → P β n ψ → P β n (φ ⊔ ψ))
    (siSup : ∀ {β} (_ : 1 ≤ β) {n} {φs : ℕ → L.BoundedFormulaω α n},
      (∀ i, P β n (φs i)) → P β n (.iSup φs))
    (sex : ∀ {β n} {φ : L.BoundedFormulaω α (n + 1)}, P β (n + 1) φ → P β n φ.ex)
    (smono : ∀ {γ β} (_ : γ ≤ β) {n} {φ : L.BoundedFormulaω α n}, P γ n φ → P β n φ)
    (pqf : ∀ {β} (_ : 1 ≤ β) {n} {θ : L.BoundedFormula α n} (_ : θ.IsQF), Q β n θ.toOmega)
    (plt : ∀ {γ β} (_ : 1 ≤ γ) (_ : γ < β) {n} {φ : L.BoundedFormulaω α n}, P γ n φ → Q β n φ)
    (pneg : ∀ {β n} {φ : L.BoundedFormulaω α n}, IsLevySigma β φ → P β n φ → Q β n φ.not)
    (pimp : ∀ {γ β} (_ : 1 ≤ γ) (_ : γ < β) {n} {φ ψ : L.BoundedFormulaω α n},
      IsLevySigma γ φ → IsLevySigma γ ψ → P γ n φ → P γ n ψ → Q β n (φ.imp ψ))
    (pinf : ∀ {β n} {φ ψ : L.BoundedFormulaω α n}, Q β n φ → Q β n ψ → Q β n (φ ⊓ ψ))
    (psup : ∀ {β n} {φ ψ : L.BoundedFormulaω α n}, Q β n φ → Q β n ψ → Q β n (φ ⊔ ψ))
    (piInf : ∀ {β} (_ : 1 ≤ β) {n} {φs : ℕ → L.BoundedFormulaω α n},
      (∀ i, Q β n (φs i)) → Q β n (.iInf φs))
    (pall : ∀ {β n} {φ : L.BoundedFormulaω α (n + 1)}, Q β (n + 1) φ → Q β n φ.all)
    (pmono : ∀ {γ β} (_ : γ ≤ β) {n} {φ : L.BoundedFormulaω α n}, Q γ n φ → Q β n φ) :
    (∀ {β n} {φ : L.BoundedFormulaω α n}, φ.IsLevySigma β → P β n φ) ∧
      (∀ {β n} {φ : L.BoundedFormulaω α n}, φ.IsLevyPi β → Q β n φ) :=
  ⟨fun {β n φ} h ↦ @IsLevySigma.rec L α (fun β n φ _ ↦ P β n φ) (fun β n φ _ ↦ Q β n φ)
      (fun {_} hβ {_ _} hθ ↦ sqf hβ hθ) (fun {_ _} hγ hγβ {_ _ _} ih ↦ slt hγ hγβ ih)
      (fun {_ _} hγ hγβ {_ _} hφ ih ↦ sneg hγ hγβ hφ ih) (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ sinf ih₁ ih₂)
      (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ ssup ih₁ ih₂) (fun {_} hβ {_ _ _} ih ↦ siSup hβ ih)
      (fun {_ _ _ _} ih ↦ sex ih) (fun {_ _} hγβ {_ _ _} ih ↦ smono hγβ ih)
      (fun {_} hβ {_ _} hθ ↦ pqf hβ hθ) (fun {_ _} hγ hγβ {_ _ _} ih ↦ plt hγ hγβ ih)
      (fun {_ _ _} hφ ih ↦ pneg hφ ih)
      (fun {_ _} hγ hγβ {_ _ _} hφ hψ ih₁ ih₂ ↦ pimp hγ hγβ hφ hψ ih₁ ih₂)
      (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ pinf ih₁ ih₂) (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ psup ih₁ ih₂)
      (fun {_} hβ {_ _ _} ih ↦ piInf hβ ih) (fun {_ _ _ _} ih ↦ pall ih)
      (fun {_ _} hγβ {_ _ _} ih ↦ pmono hγβ ih) β n φ h,
    fun {β n φ} h ↦ @IsLevyPi.rec L α (fun β n φ _ ↦ P β n φ) (fun β n φ _ ↦ Q β n φ)
      (fun {_} hβ {_ _} hθ ↦ sqf hβ hθ) (fun {_ _} hγ hγβ {_ _ _} ih ↦ slt hγ hγβ ih)
      (fun {_ _} hγ hγβ {_ _} hφ ih ↦ sneg hγ hγβ hφ ih) (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ sinf ih₁ ih₂)
      (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ ssup ih₁ ih₂) (fun {_} hβ {_ _ _} ih ↦ siSup hβ ih)
      (fun {_ _ _ _} ih ↦ sex ih) (fun {_ _} hγβ {_ _ _} ih ↦ smono hγβ ih)
      (fun {_} hβ {_ _} hθ ↦ pqf hβ hθ) (fun {_ _} hγ hγβ {_ _ _} ih ↦ plt hγ hγβ ih)
      (fun {_ _ _} hφ ih ↦ pneg hφ ih)
      (fun {_ _} hγ hγβ {_ _ _} hφ hψ ih₁ ih₂ ↦ pimp hγ hγβ hφ hψ ih₁ ih₂)
      (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ pinf ih₁ ih₂) (fun {_ _ _ _ _ _} ih₁ ih₂ ↦ psup ih₁ ih₂)
      (fun {_} hβ {_ _ _} ih ↦ piInf hβ ih) (fun {_ _ _ _} ih ↦ pall ih)
      (fun {_ _} hγβ {_ _ _} ih ↦ pmono hγβ ih) β n φ h⟩

private theorem isLevy_one_le_pair :
    (∀ {β n} {φ : L.BoundedFormulaω α n}, φ.IsLevySigma β → 1 ≤ β) ∧
      (∀ {β n} {φ : L.BoundedFormulaω α n}, φ.IsLevyPi β → 1 ≤ β) :=
  isLevy_ind (P := fun β _ _ ↦ 1 ≤ β) (Q := fun β _ _ ↦ 1 ≤ β)
    (fun {_} hβ {_ _} _ ↦ hβ) (fun {_ _} hγ hγβ {_ _} _ ↦ hγ.trans hγβ.le)
    (fun {_ _} hγ hγβ {_ _} _ _ ↦ hγ.trans hγβ.le)
    (fun {_ _ _ _} ih _ ↦ ih) (fun {_ _ _ _} ih _ ↦ ih)
    (fun {_} hβ {_ _} _ ↦ hβ) (fun {_ _ _} ih ↦ ih) (fun {_ _} hγβ {_ _} ih ↦ ih.trans hγβ)
    (fun {_} hβ {_ _} _ ↦ hβ) (fun {_ _} hγ hγβ {_ _} _ ↦ hγ.trans hγβ.le)
    (fun {_ _ _} _ ih ↦ ih) (fun {_ _} hγ hγβ {_ _ _} _ _ _ _ ↦ hγ.trans hγβ.le)
    (fun {_ _ _ _} ih _ ↦ ih) (fun {_ _ _ _} ih _ ↦ ih)
    (fun {_} hβ {_ _} _ ↦ hβ) (fun {_ _ _} ih ↦ ih) (fun {_ _} hγβ {_ _} ih ↦ ih.trans hγβ)

/-- Every $\Sigma_\beta^{\mathrm{inf}}$ membership has ordinal level $1 \le \beta$. -/
theorem IsLevySigma.one_le {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n}
    (h : φ.IsLevySigma β) : 1 ≤ β := isLevy_one_le_pair.1 h

/-- Every $\Pi_\beta^{\mathrm{inf}}$ membership has ordinal level $1 \le \beta$. -/
theorem IsLevyPi.one_le {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n}
    (h : φ.IsLevyPi β) : 1 ≤ β := isLevy_one_le_pair.2 h

/-- No formula belongs to $\Sigma_0^{\mathrm{inf}}$. -/
@[simp]
theorem not_isLevySigma_zero {n : ℕ} {φ : L.BoundedFormulaω α n} : ¬ φ.IsLevySigma 0 :=
  fun h ↦ not_le_of_gt zero_lt_one h.one_le

/-- No formula belongs to $\Pi_0^{\mathrm{inf}}$. -/
@[simp]
theorem not_isLevyPi_zero {n : ℕ} {φ : L.BoundedFormulaω α n} : ¬ φ.IsLevyPi 0 :=
  fun h ↦ not_le_of_gt zero_lt_one h.one_le

private theorem toOmega_bot {n : ℕ} :
    ((⊥ : L.BoundedFormula α n).toOmega : L.BoundedFormulaω α n) = ⊥ := by
  change (FirstOrder.Language.BoundedFormula.falsum : L.BoundedFormula α n).toInf = ⊥
  rw [FirstOrder.Language.BoundedFormula.toInf_falsum, bot_def]

private theorem toOmega_top {n : ℕ} :
    ((⊤ : L.BoundedFormula α n).toOmega : L.BoundedFormulaω α n) = ⊤ := by
  change (FirstOrder.Language.BoundedFormula.not .falsum : L.BoundedFormula α n).toInf = ⊤
  rw [FirstOrder.Language.BoundedFormula.toInf_not,
    FirstOrder.Language.BoundedFormula.toInf_falsum, top_def]

/-- Falsum $\bot$ belongs to $\Sigma_\beta^{\mathrm{inf}}$ for $\beta \ge 1$. -/
theorem IsLevySigma.bot {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} :
    (⊥ : L.BoundedFormulaω α n).IsLevySigma β :=
  toOmega_bot ▸ .of_isQF hβ FirstOrder.Language.BoundedFormula.isQF_bot

/-- Verum $\top$ belongs to $\Sigma_\beta^{\mathrm{inf}}$ for $\beta \ge 1$. -/
theorem IsLevySigma.top {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} :
    (⊤ : L.BoundedFormulaω α n).IsLevySigma β :=
  toOmega_top ▸ .of_isQF hβ FirstOrder.Language.BoundedFormula.IsQF.top

/-- Falsum $\bot$ belongs to $\Pi_\beta^{\mathrm{inf}}$ for $\beta \ge 1$. -/
theorem IsLevyPi.bot {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} :
    (⊥ : L.BoundedFormulaω α n).IsLevyPi β :=
  toOmega_bot ▸ .of_isQF hβ FirstOrder.Language.BoundedFormula.isQF_bot

/-- Verum $\top$ belongs to $\Pi_\beta^{\mathrm{inf}}$ for $\beta \ge 1$. -/
theorem IsLevyPi.top {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} :
    (⊤ : L.BoundedFormulaω α n).IsLevyPi β :=
  toOmega_top ▸ .of_isQF hβ FirstOrder.Language.BoundedFormula.IsQF.top

/-- Every positive $\Sigma_\beta$ formula belongs to the Lévy class
$\Sigma_\beta^{\mathrm{inf}}$. -/
theorem IsSigma.isLevySigma {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n}
    (h : φ.IsSigma β) : φ.IsLevySigma β := by
  induction h with
  | bot hβ => exact .bot hβ | top hβ => exact .top hβ
  | @equal γ hγ _ t₁ t₂ =>
    have hq : ((t₁.bdEqual t₂).toOmega).IsLevySigma γ :=
      .of_isQF hγ (FirstOrder.Language.BoundedFormula.IsAtomic.equal t₁ t₂).isQF
    change ((FirstOrder.Language.BoundedFormula.equal t₁ t₂).toInf).IsLevySigma γ at hq
    rwa [FirstOrder.Language.BoundedFormula.toInf_equal] at hq
  | @rel γ hγ _ _ R ts =>
    have hq : ((R.boundedFormula ts).toOmega).IsLevySigma γ :=
      .of_isQF hγ (FirstOrder.Language.BoundedFormula.IsAtomic.rel R ts).isQF
    change ((FirstOrder.Language.BoundedFormula.rel R ts).toInf).IsLevySigma γ at hq
    rwa [FirstOrder.Language.BoundedFormula.toInf_rel] at hq
  | neg hγ hγβ _ ih => exact .neg hγ hγβ ih
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | iSup hβ _ ih => exact .iSup hβ ih | ex _ ih => exact .ex ih
  | mono hγβ _ ih => exact .mono hγβ ih

/-- Every positive $\Pi_\beta$ formula belongs to the Lévy class $\Pi_\beta^{\mathrm{inf}}$. -/
theorem IsPi.isLevyPi {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n}
    (h : φ.IsPi β) : φ.IsLevyPi β := by
  induction h with
  | negSigma hφ => exact .negSigma hφ.isLevySigma
  | bot hβ => exact .bot hβ | top hβ => exact .top hβ
  | impLower hγ hγβ hφ hψ => exact .impLower hγ hγβ hφ.isLevySigma hψ.isLevySigma
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂ | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | iInf hβ _ ih => exact .iInf hβ ih | all _ ih => exact .all ih
  | mono hγβ _ ih => exact .mono hγβ ih

private theorem exists_isQF_toOmega_eq_mapBound {m : ℕ} {θ : L.BoundedFormula α m} (hθ : θ.IsQF) :
    ∀ {k : ℕ} (f : Fin m → Fin k),
      ∃ θ' : L.BoundedFormula α k, θ'.IsQF ∧ θ'.toOmega = θ.toOmega.mapBound f := by
  induction hθ with
  | falsum =>
    intro k f; refine ⟨.falsum, .falsum, ?_⟩
    change (FirstOrder.Language.BoundedFormula.falsum : L.BoundedFormula α k).toInf =
      (FirstOrder.Language.BoundedFormula.falsum : L.BoundedFormula α m).toInf.mapBound f
    rw [FirstOrder.Language.BoundedFormula.toInf_falsum,
      FirstOrder.Language.BoundedFormula.toInf_falsum, mapBound_falsum]
  | of_isAtomic ha =>
    intro k f; cases ha with
    | equal t₁ t₂ =>
      refine ⟨(t₁.relabel (Sum.map id f)).bdEqual (t₂.relabel (Sum.map id f)),
        (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isQF, ?_⟩
      change (FirstOrder.Language.BoundedFormula.equal _ _).toInf =
        (FirstOrder.Language.BoundedFormula.equal t₁ t₂).toInf.mapBound f
      rw [FirstOrder.Language.BoundedFormula.toInf_equal,
        FirstOrder.Language.BoundedFormula.toInf_equal, mapBound_equal]
    | rel R ts =>
      refine ⟨R.boundedFormula (fun i ↦ (ts i).relabel (Sum.map id f)),
        (FirstOrder.Language.BoundedFormula.IsAtomic.rel _ _).isQF, ?_⟩
      change (FirstOrder.Language.BoundedFormula.rel _ _).toInf =
        (FirstOrder.Language.BoundedFormula.rel R ts).toInf.mapBound f
      rw [FirstOrder.Language.BoundedFormula.toInf_rel,
        FirstOrder.Language.BoundedFormula.toInf_rel, mapBound_rel]
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    intro k f; obtain ⟨θ₁', hθ₁', heq₁⟩ := ih₁ f; obtain ⟨θ₂', hθ₂', heq₂⟩ := ih₂ f
    refine ⟨θ₁'.imp θ₂', hθ₁'.imp hθ₂', ?_⟩
    change (θ₁'.imp θ₂').toInf = (φ₁.imp φ₂).toInf.mapBound f
    rw [FirstOrder.Language.BoundedFormula.toInf_imp,
      FirstOrder.Language.BoundedFormula.toInf_imp, mapBound_imp]
    exact congrArg₂ BoundedFormulaInf.imp heq₁ heq₂

private theorem isLevy_mapBound_pair :
    (∀ {β m} {φ : L.BoundedFormulaω α m}, φ.IsLevySigma β →
      ∀ {n : ℕ} (f : Fin m → Fin n), (φ.mapBound f).IsLevySigma β) ∧
    (∀ {β m} {φ : L.BoundedFormulaω α m}, φ.IsLevyPi β →
      ∀ {n : ℕ} (f : Fin m → Fin n), (φ.mapBound f).IsLevyPi β) :=
  isLevy_ind
    (P := fun β m φ ↦ ∀ {n : ℕ} (f : Fin m → Fin n), (φ.mapBound f).IsLevySigma β)
    (Q := fun β m φ ↦ ∀ {n : ℕ} (f : Fin m → Fin n), (φ.mapBound f).IsLevyPi β)
    (fun {_} hβ {_ _} hθ {_} f ↦ let ⟨θ', hθ', heq⟩ := exists_isQF_toOmega_eq_mapBound hθ f;
      heq ▸ .of_isQF hβ hθ')
    (fun {_ _} hγ hγβ {_ _} ih {_} f ↦ .of_isLevyPi_lt hγ hγβ (ih f))
    (fun {_ _} hγ hγβ {_ _} _ ih {_} f ↦ by rw [mapBound_not]; exact .neg hγ hγβ (ih f))
    (fun {_ _ _ _} ih₁ ih₂ {_} f ↦ by rw [mapBound_inf]; exact .inf (ih₁ f) (ih₂ f))
    (fun {_ _ _ _} ih₁ ih₂ {_} f ↦ by rw [mapBound_sup]; exact .sup (ih₁ f) (ih₂ f))
    (fun {_} hβ {_ _} ih {_} f ↦ by rw [mapBound_iSup]; exact .iSup hβ fun i ↦ ih i f)
    (fun {_ _ _} ih {_} f ↦ by rw [mapBound_ex]; exact .ex (ih _))
    (fun {_ _} hγβ {_ _} ih {_} f ↦ .mono hγβ (ih f))
    (fun {_} hβ {_ _} hθ {_} f ↦ let ⟨θ', hθ', heq⟩ := exists_isQF_toOmega_eq_mapBound hθ f;
      heq ▸ .of_isQF hβ hθ')
    (fun {_ _} hγ hγβ {_ _} ih {_} f ↦ .of_isLevySigma_lt hγ hγβ (ih f))
    (fun {_ _ _} _ ih {_} f ↦ by rw [mapBound_not]; exact .negSigma (ih f))
    (fun {_ _} hγ hγβ {_ _ _} _ _ ih₁ ih₂ {_} f ↦ by
      rw [mapBound_imp]; exact .impLower hγ hγβ (ih₁ f) (ih₂ f))
    (fun {_ _ _ _} ih₁ ih₂ {_} f ↦ by rw [mapBound_inf]; exact .inf (ih₁ f) (ih₂ f))
    (fun {_ _ _ _} ih₁ ih₂ {_} f ↦ by rw [mapBound_sup]; exact .sup (ih₁ f) (ih₂ f))
    (fun {_} hβ {_ _} ih {_} f ↦ by rw [mapBound_iInf]; exact .iInf hβ fun i ↦ ih i f)
    (fun {_ _ _} ih {_} f ↦ by rw [mapBound_all]; exact .all (ih _))
    (fun {_ _} hγβ {_ _} ih {_} f ↦ .mono hγβ (ih f))

/-- Bound-variable relabeling `mapBound` preserves `IsLevySigma β`. -/
theorem IsLevySigma.mapBound {β : Ordinal.{0}} {m n : ℕ} (f : Fin m → Fin n)
    {φ : L.BoundedFormulaω α m} (h : φ.IsLevySigma β) : (φ.mapBound f).IsLevySigma β :=
  isLevy_mapBound_pair.1 h f

/-- Bound-variable relabeling `mapBound` preserves `IsLevyPi β`. -/
theorem IsLevyPi.mapBound {β : Ordinal.{0}} {m n : ℕ} (f : Fin m → Fin n)
    {φ : L.BoundedFormulaω α m} (h : φ.IsLevyPi β) : (φ.mapBound f).IsLevyPi β :=
  isLevy_mapBound_pair.2 h f

/-- Full existential closure `exs` preserves `IsLevySigma β`. -/
theorem IsLevySigma.exs {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n}
    (h : φ.IsLevySigma β) : φ.exs.IsLevySigma β := close_exs .ex h

/-- Quantifying the last `k` bound variables via `exsLast` preserves `IsLevySigma β`. -/
theorem IsLevySigma.exsLast {β : Ordinal.{0}} {n k : ℕ} {φ : L.BoundedFormulaω α (n + k)}
    (h : φ.IsLevySigma β) : φ.exsLast.IsLevySigma β := close_exsLast .ex h

/-- Full universal closure `alls` preserves `IsLevyPi β`. -/
theorem IsLevyPi.alls {β : Ordinal.{0}} {n : ℕ} {φ : L.BoundedFormulaω α n}
    (h : φ.IsLevyPi β) : φ.alls.IsLevyPi β := close_alls .all h

/-- Coded countable disjunction `iSupAlong c` preserves `IsLevySigma β` for $\beta \ge 1$. -/
theorem IsLevySigma.iSupAlong {κ : Type uκ} (c : TauCeti.IndexCoding κ ℕ)
    {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {φs : κ → L.BoundedFormulaω α n}
    (h : ∀ k, (φs k).IsLevySigma β) : (BoundedFormulaInf.iSupAlong c φs).IsLevySigma β :=
  close_iSupAlong c (.bot hβ) (.iSup hβ) h

/-- Coded countable conjunction `iInfAlong c` preserves `IsLevyPi β` for $\beta \ge 1$. -/
theorem IsLevyPi.iInfAlong {κ : Type uκ} (c : TauCeti.IndexCoding κ ℕ)
    {β : Ordinal.{0}} (hβ : 1 ≤ β) {n : ℕ} {φs : κ → L.BoundedFormulaω α n}
    (h : ∀ k, (φs k).IsLevyPi β) : (BoundedFormulaInf.iInfAlong c φs).IsLevyPi β :=
  close_iInfAlong c (.top hβ) (.iInf hβ) h

private theorem isLevy_duality_pair :
    (∀ {β n} {φ : L.BoundedFormulaω α n}, φ.IsLevySigma β →
      ∃ ψ : L.BoundedFormulaω α n, ψ.IsLevyPi β ∧
        ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
          ψ.Realize v xs ↔ ¬ φ.Realize v xs) ∧
    (∀ {β n} {φ : L.BoundedFormulaω α n}, φ.IsLevyPi β →
      ∃ ψ : L.BoundedFormulaω α n, ψ.IsLevySigma β ∧
        ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
          ψ.Realize v xs ↔ ¬ φ.Realize v xs) :=
  isLevy_ind
    (P := fun β n φ ↦ ∃ ψ : L.BoundedFormulaω α n, ψ.IsLevyPi β ∧
      ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs)
    (Q := fun β n φ ↦ ∃ ψ : L.BoundedFormulaω α n, ψ.IsLevySigma β ∧
      ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs)
    (fun {_} hβ {_ θ} hθ ↦ ⟨(FirstOrder.Language.BoundedFormula.not θ).toOmega,
      .of_isQF hβ hθ.not, fun _ _ _ _ ↦ by
        change (FirstOrder.Language.BoundedFormula.not θ).toInf.Realize _ _ ↔
          ¬ θ.toInf.Realize _ _
        rw [FirstOrder.Language.BoundedFormula.toInf_not, realize_not]⟩)
    (fun {_ _} hγ hγβ {_ _} ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, .of_isLevySigma_lt hγ hγβ hψ, heq⟩)
    (fun {_ _} hγ hγβ {_ φ₀} hφ _ ↦ ⟨φ₀, .of_isLevySigma_lt hγ hγβ hφ,
      fun _ _ _ _ ↦ by simp only [realize_not, Classical.not_not]⟩)
    (fun {_ _ _ _} ⟨ψ₁, hψ₁, heq₁⟩ ⟨ψ₂, hψ₂, heq₂⟩ ↦ ⟨ψ₁ ⊔ ψ₂, .sup hψ₁ hψ₂, fun M _ v xs ↦ by
      rw [realize_sup, realize_inf, not_and_or, heq₁ M v xs, heq₂ M v xs]⟩)
    (fun {_ _ _ _} ⟨ψ₁, hψ₁, heq₁⟩ ⟨ψ₂, hψ₂, heq₂⟩ ↦ ⟨ψ₁ ⊓ ψ₂, .inf hψ₁ hψ₂, fun M _ v xs ↦ by
      rw [realize_inf, realize_sup, not_or, heq₁ M v xs, heq₂ M v xs]⟩)
    (fun {_} hβ {_ _} ih ↦ by
      choose ψs hψs heqs using ih; refine ⟨.iInf ψs, .iInf hβ hψs, fun M _ v xs ↦ ?_⟩
      rw [realize_iInf, realize_iSup, not_exists]; exact forall_congr' fun i ↦ heqs i M v xs)
    (fun {_ _ _} ⟨ψ, hψ, heq⟩ ↦ ⟨ψ.all, .all hψ, fun M _ v xs ↦ by
      rw [realize_all, realize_ex, not_exists]
      exact forall_congr' fun y ↦ heq M v (Fin.snoc xs y)⟩)
    (fun {_ _} hγβ {_ _} ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, .mono hγβ hψ, heq⟩)
    (fun {_} hβ {_ θ} hθ ↦ ⟨(FirstOrder.Language.BoundedFormula.not θ).toOmega,
      .of_isQF hβ hθ.not, fun _ _ _ _ ↦ by
        change (FirstOrder.Language.BoundedFormula.not θ).toInf.Realize _ _ ↔
          ¬ θ.toInf.Realize _ _
        rw [FirstOrder.Language.BoundedFormula.toInf_not, realize_not]⟩)
    (fun {_ _} hγ hγβ {_ _} ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, .of_isLevyPi_lt hγ hγβ hψ, heq⟩)
    (fun {_ _ φ₀} hφ _ ↦ ⟨φ₀, hφ, fun _ _ _ _ ↦ by simp only [realize_not, Classical.not_not]⟩)
    (fun {_ _} hγ hγβ {_ φ₀ ψ₀} hφ hψ _ _ ↦ ⟨φ₀ ⊓ ψ₀.not,
      .inf (.mono hγβ.le hφ) (.neg hγ hγβ hψ), fun _ _ _ _ ↦ by
        simp only [realize_inf, realize_not, realize_imp, Classical.not_imp]⟩)
    (fun {_ _ _ _} ⟨ψ₁, hψ₁, heq₁⟩ ⟨ψ₂, hψ₂, heq₂⟩ ↦ ⟨ψ₁ ⊔ ψ₂, .sup hψ₁ hψ₂, fun M _ v xs ↦ by
      rw [realize_sup, realize_inf, not_and_or, heq₁ M v xs, heq₂ M v xs]⟩)
    (fun {_ _ _ _} ⟨ψ₁, hψ₁, heq₁⟩ ⟨ψ₂, hψ₂, heq₂⟩ ↦ ⟨ψ₁ ⊓ ψ₂, .inf hψ₁ hψ₂, fun M _ v xs ↦ by
      rw [realize_inf, realize_sup, not_or, heq₁ M v xs, heq₂ M v xs]⟩)
    (fun {_} hβ {_ _} ih ↦ by
      choose ψs hψs heqs using ih; refine ⟨.iSup ψs, .iSup hβ hψs, fun M _ v xs ↦ ?_⟩
      rw [realize_iSup, realize_iInf, not_forall]; exact exists_congr fun i ↦ heqs i M v xs)
    (fun {_ _ _} ⟨ψ, hψ, heq⟩ ↦ ⟨ψ.ex, .ex hψ, fun M _ v xs ↦ by
      rw [realize_ex, realize_all, not_forall]
      exact exists_congr fun y ↦ heq M v (Fin.snoc xs y)⟩)
    (fun {_ _} hγβ {_ _} ⟨ψ, hψ, heq⟩ ↦ ⟨ψ, .mono hγβ hψ, heq⟩)

/-- **Two-way De Morgan duality for the Lévy hierarchy ($\Sigma_\beta^{\mathrm{inf}} \to
\Pi_\beta^{\mathrm{inf}}$).** Every $\Sigma_\beta^{\mathrm{inf}}$ formula has a
$\Pi_\beta^{\mathrm{inf}}$ negation up to realization in every structure in universe $w$,
constructed uniformly from the syntax. -/
theorem IsLevySigma.exists_isLevyPi_realize_not_iff {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} (h : φ.IsLevySigma β) :
    ∃ ψ : L.BoundedFormulaω α n, ψ.IsLevyPi β ∧
      ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs :=
  isLevy_duality_pair.{u, v, u', w}.1 h

/-- **Two-way De Morgan duality for the Lévy hierarchy ($\Pi_\beta^{\mathrm{inf}} \to
\Sigma_\beta^{\mathrm{inf}}$).** Every $\Pi_\beta^{\mathrm{inf}}$ formula has a
$\Sigma_\beta^{\mathrm{inf}}$ negation up to realization in every structure in universe $w$,
constructed uniformly from the syntax. -/
theorem IsLevyPi.exists_isLevySigma_realize_not_iff {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} (h : φ.IsLevyPi β) :
    ∃ ψ : L.BoundedFormulaω α n, ψ.IsLevySigma β ∧
      ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs :=
  isLevy_duality_pair.{u, v, u', w}.2 h

/-- Every $\Pi_\beta^{\mathrm{inf}}$ formula is semantically equivalent (`EquivTo`) across
universe $w$ to the negation of a $\Sigma_\beta^{\mathrm{inf}}$ formula. -/
theorem IsLevyPi.exists_isLevySigma_not_equivTo {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} (h : φ.IsLevyPi β) :
    ∃ ψ : L.BoundedFormulaω α n, ψ.IsLevySigma β ∧ EquivTo.{u, v, 0, u', w} φ ψ.not := by
  obtain ⟨ψ, hψ, heq⟩ := IsLevyPi.exists_isLevySigma_realize_not_iff.{u, v, u', w} h
  exact ⟨ψ, hψ, fun M _ v xs ↦ by rw [realize_not, heq M v xs, Classical.not_not]⟩

/-- Every $\Sigma_\beta^{\mathrm{inf}}$ formula is semantically equivalent (`EquivTo`) across
universe $w$ to the negation of a $\Pi_\beta^{\mathrm{inf}}$ formula. -/
theorem IsLevySigma.exists_isLevyPi_not_equivTo {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} (h : φ.IsLevySigma β) :
    ∃ ψ : L.BoundedFormulaω α n, ψ.IsLevyPi β ∧ EquivTo.{u, v, 0, u', w} φ ψ.not := by
  obtain ⟨ψ, hψ, heq⟩ := IsLevySigma.exists_isLevyPi_realize_not_iff.{u, v, u', w} h
  exact ⟨ψ, hψ, fun M _ v xs ↦ by rw [realize_not, heq M v xs, Classical.not_not]⟩

/-- A formula is semantically equivalent (`EquivTo`) across universe $w$ to a
$\Pi_\beta^{\mathrm{inf}}$ formula if and only if it is semantically equivalent across universe
$w$ to the negation of a $\Sigma_\beta^{\mathrm{inf}}$ formula. -/
theorem exists_isLevyPi_equivTo_iff_exists_isLevySigma_not_equivTo {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} :
    (∃ χ : L.BoundedFormulaω α n, χ.IsLevyPi β ∧ EquivTo.{u, v, 0, u', w} φ χ) ↔
      (∃ ψ : L.BoundedFormulaω α n, ψ.IsLevySigma β ∧ EquivTo.{u, v, 0, u', w} φ ψ.not) :=
  ⟨fun ⟨_, hχ, heq⟩ ↦
    let ⟨ψ, hψ, heq'⟩ := hχ.exists_isLevySigma_not_equivTo; ⟨ψ, hψ, heq.trans heq'⟩,
    fun ⟨ψ, hψ, heq⟩ ↦ ⟨ψ.not, .negSigma hψ, heq⟩⟩

/-- A formula is semantically equivalent (`EquivTo`) across universe $w$ to a
$\Sigma_\beta^{\mathrm{inf}}$ formula if and only if it is semantically equivalent across
universe $w$ to the negation of a $\Pi_\beta^{\mathrm{inf}}$ formula. -/
theorem exists_isLevySigma_equivTo_iff_exists_isLevyPi_not_equivTo {β : Ordinal.{0}} {n : ℕ}
    {φ : L.BoundedFormulaω α n} :
    (∃ χ : L.BoundedFormulaω α n, χ.IsLevySigma β ∧ EquivTo.{u, v, 0, u', w} φ χ) ↔
      (∃ ψ : L.BoundedFormulaω α n, ψ.IsLevyPi β ∧ EquivTo.{u, v, 0, u', w} φ ψ.not) :=
  ⟨fun ⟨_, hχ, heq⟩ ↦
    let ⟨ψ, hψ, heq'⟩ := hχ.exists_isLevyPi_not_equivTo; ⟨ψ, hψ, heq.trans heq'⟩,
    fun ⟨_, hψ, heq⟩ ↦
      let ⟨χ, hχ, hnot⟩ := IsLevyPi.exists_isLevySigma_realize_not_iff.{u, v, u', w} hψ
      ⟨χ, hχ, fun M _ v xs ↦ (heq M v xs).trans (by rw [realize_not, hnot M v xs])⟩⟩

/-- **Countable exhaustiveness of the Lévy hierarchy (universe-polymorphic).** Every
$\mathcal{L}_{\omega_1\omega}$ formula is logically equivalent across all structures in universe
$w$ to a $\Sigma_\beta^{\mathrm{inf}}$ formula at some countable ordinal level
$1 \le \beta < \omega_1$ constructed uniformly from the syntax. -/
theorem exists_lt_omega_one_isLevySigma_realize_iff {n : ℕ} (φ : L.BoundedFormulaω α n) :
    ∃ (β : Ordinal.{0}) (ψ : L.BoundedFormulaω α n), 1 ≤ β ∧ β < ω₁ ∧ ψ.IsLevySigma β ∧
      ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin n → M),
        ψ.Realize v xs ↔ φ.Realize v xs := by
  obtain ⟨β, ψ, h1β, hltβ, hψ, heq⟩ := exists_lt_omega_one_isSigma_realize_iff.{u, v, u', w} φ
  exact ⟨β, ψ, h1β, hltβ, hψ.isLevySigma, heq⟩

/-- Every $\mathcal{L}_{\omega_1\omega}$ formula is `EquivTo` across universe $w$ a
$\Sigma_\beta^{\mathrm{inf}}$ formula at some countable ordinal level
$1 \le \beta < \omega_1$. -/
theorem exists_lt_omega_one_isLevySigma_equivTo {n : ℕ} (φ : L.BoundedFormulaω α n) :
    ∃ (β : Ordinal.{0}) (ψ : L.BoundedFormulaω α n), 1 ≤ β ∧ β < ω₁ ∧ ψ.IsLevySigma β ∧
      EquivTo.{u, v, 0, u', w} φ ψ := by
  obtain ⟨β, ψ, h1β, hltβ, hψ, heq⟩ :=
    exists_lt_omega_one_isLevySigma_realize_iff.{u, v, u', w} φ
  exact ⟨β, ψ, h1β, hltβ, hψ, fun M _ v xs ↦ (heq M v xs).symm⟩
end LevyHierarchy

end FirstOrder.Language.BoundedFormulaInf

/-! ### 3. Finitary–$\Sigma_1$ bridges along `BoundedFormula.toOmega` -/

namespace FirstOrder.Language.BoundedFormula

section FinitarySigma1Bridges

variable {L : Language.{u, v}} {α : Type u'}

private theorem toOmega_inf_eq {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    ((φ ⊓ ψ).toOmega : L.BoundedFormulaω α n) = φ.toOmega ⊓ ψ.toOmega := by
  change ((φ.imp ψ.not).not : L.BoundedFormula α n).toInf = _
  rw [toInf_not, toInf_imp, toInf_not, BoundedFormulaInf.inf_def]

private theorem toOmega_sup_eq {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    ((φ ⊔ ψ).toOmega : L.BoundedFormulaω α n) = φ.toOmega ⊔ ψ.toOmega := by
  change (φ.not.imp ψ : L.BoundedFormula α n).toInf = _
  rw [toInf_imp, toInf_not, BoundedFormulaInf.sup_def]

/-- Embedding a finitary positive existential bounded formula into $\mathcal{L}_{\omega_1\omega}$
yields a $\Sigma_1$ formula. -/
theorem IsPositiveExistential.isSigma1_toOmega {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsPositiveExistential) : φ.toOmega.IsSigma1 := by
  induction hφ with
  | bot => exact BoundedFormulaInf.toOmega_bot ▸ .bot
  | top => exact BoundedFormulaInf.toOmega_top ▸ .top
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      change (equal t₁ t₂).toInf.IsSigma1
      rw [toInf_equal]; exact .equal t₁ t₂
    | rel R ts =>
      change (rel R ts).toInf.IsSigma1
      rw [toInf_rel]; exact .rel R ts
  | inf _ _ ih₁ ih₂ => exact toOmega_inf_eq _ _ ▸ .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact toOmega_sup_eq _ _ ▸ .sup ih₁ ih₂
  | ex _ ih =>
    change (BoundedFormula.ex _).toInf.IsSigma1
    rw [toInf_ex]; exact .ex ih

/-- A finitary bounded formula embeds into $\mathcal{L}_{\omega_1\omega}$ as a $\Sigma_1$ formula
if and only if it is finitary positive existential. -/
@[simp]
theorem isSigma1_toOmega_iff {n : ℕ} {φ : L.BoundedFormula α n} :
    φ.toOmega.IsSigma1 ↔ φ.IsPositiveExistential :=
  ⟨fun h ↦ isPositiveExistential_toOmega_iff.mp h.isPositiveExistential,
    IsPositiveExistential.isSigma1_toOmega⟩

/-- A finitary bounded formula embeds into $\mathcal{L}_{\omega_1\omega}$ at positive hierarchy
level $\Sigma_1$ (`IsSigma 1`) if and only if it is finitary positive existential. -/
theorem isSigma_one_toOmega_iff {n : ℕ} {φ : L.BoundedFormula α n} :
    φ.toOmega.IsSigma 1 ↔ φ.IsPositiveExistential :=
  BoundedFormulaInf.isSigma_one_iff.trans isSigma1_toOmega_iff

end FinitarySigma1Bridges

end FirstOrder.Language.BoundedFormula
