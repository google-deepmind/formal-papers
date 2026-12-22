module

public import PaperLib.ModelTheory.MultiSorted.ElementaryMap
public import PaperLib.ModelTheory.MultiSorted.WithConstants

import PaperLib.ModelTheory.MultiSorted.Compactness
import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation

/-!
# De Morgan Fragment Duality and Elementary Sandwich Steps

This module establishes De Morgan negation duality between universal and existential multi-sorted
bounded formulas (including over empty sort carriers), closure of existential and universal
fragments under variable relabelings and constant-variable bijections, existential-reflecting model
extensions for models of the $\forall\exists$-consequences of a theory, and the elementary
sandwich compactness step embedding `(M₂, a₂)` into an elementary extension of `(M₁, a₁)` whenever
existential formulas reflect from `(M₂, a₂)` to `(M₁, a₁)`.

## Main declarations

- `FirstOrder.MSLanguage.MSBoundedFormula.IsUniversal.exists_isExistential_not`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsExistential.exists_isUniversal_not`: De Morgan negation
  duality between universal and existential multi-sorted bounded formulas.
- `FirstOrder.MSLanguage.exists_model_reflecting_existential`: embedding any model of the
  $\forall\exists$-consequences of `T` into a model of `T` that reflects existential formulas.
- `FirstOrder.MSLanguage.exists_embedding_into_elementary_extension_of_existential_le`,
  `FirstOrder.MSLanguage.exists_elementary_sandwich_step`: existential-reflection elementary
  sandwich lemmas.
-/

@[expose] public section

section SandwichStep
/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Every negated universal bounded formula is logically equivalent (including over empty sort
carriers) to an existential bounded formula. -/
theorem MSBoundedFormula.IsUniversal.exists_isExistential_not {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsUniversal) :
    ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsExistential ∧
      ∀ (M : S → Type w₁) [L.MSStructure M] (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs := by
  induction hφ with
  | @of_isQF Γ' χ hq =>
    exact ⟨∼χ, .of_isQF hq.not, fun _ _ _ _ ↦ Iff.rfl⟩
  | bot => exact ⟨⊤, .top, fun _ _ _ _ ↦ by simp⟩
  | top => exact ⟨⊥, .bot, fun _ _ _ _ ↦ by simp⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁
    obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂
    refine ⟨ψ₁ ⊔ ψ₂, .sup hψ₁ hψ₂, fun M _ v xs ↦ ?_⟩
    rw [MSBoundedFormula.realize_sup, MSBoundedFormula.realize_inf, heq₁ M v xs, heq₂ M v xs]
    exact not_and_or.symm
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁
    obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂
    refine ⟨ψ₁ ⊓ ψ₂, .inf hψ₁ hψ₂, fun M _ v xs ↦ ?_⟩
    rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_sup, heq₁ M v xs, heq₂ M v xs,
      not_or]
  | all s _ ih =>
    obtain ⟨ψ, hψ, heq⟩ := ih
    refine ⟨ψ.ex s, .ex s hψ, fun M _ v xs ↦ ?_⟩
    rw [MSBoundedFormula.realize_ex, MSBoundedFormula.realize_all, Classical.not_forall]
    exact exists_congr fun a ↦ heq M v (BVar.cons a xs)

/-- Dual De Morgan lemma: every negated existential bounded formula is logically equivalent
(including over empty sort carriers) to a universal bounded formula. -/
theorem MSBoundedFormula.IsExistential.exists_isUniversal_not {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsExistential) :
    ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsUniversal ∧
      ∀ (M : S → Type w₁) [L.MSStructure M] (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s),
        ψ.Realize v xs ↔ ¬ φ.Realize v xs := by
  induction hφ with
  | @of_isQF Γ' χ hq =>
    exact ⟨∼χ, .of_isQF hq.not, fun _ _ _ _ ↦ Iff.rfl⟩
  | bot => exact ⟨⊤, .top, fun _ _ _ _ ↦ by simp⟩
  | top => exact ⟨⊥, .bot, fun _ _ _ _ ↦ by simp⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁
    obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂
    refine ⟨ψ₁ ⊔ ψ₂, .sup hψ₁ hψ₂, fun M _ v xs ↦ ?_⟩
    rw [MSBoundedFormula.realize_sup, MSBoundedFormula.realize_inf, heq₁ M v xs, heq₂ M v xs]
    exact not_and_or.symm
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁
    obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂
    refine ⟨ψ₁ ⊓ ψ₂, .inf hψ₁ hψ₂, fun M _ v xs ↦ ?_⟩
    rw [MSBoundedFormula.realize_inf, MSBoundedFormula.realize_sup, heq₁ M v xs, heq₂ M v xs,
      not_or]
  | ex s _ ih =>
    obtain ⟨ψ, hψ, heq⟩ := ih
    refine ⟨ψ.all s, .all s hψ, fun M _ v xs ↦ ?_⟩
    rw [MSBoundedFormula.realize_all, MSBoundedFormula.realize_ex, not_exists]
    exact forall_congr' fun a ↦ heq M v (BVar.cons a xs)

/-- Variable renaming `MSBoundedFormula.mapVars` preserves `IsExistential`. -/
lemma MSBoundedFormula.IsExistential.mapVars {L' : MSLanguage.{u, v, w} S}
    {α β : S → Type*} {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    {φ : L'.MSBoundedFormula α Γ} (hφ : φ.IsExistential) :
    (φ.mapVars g).IsExistential := by
  induction hφ generalizing Δ with
  | of_isQF hq => exact .of_isQF (hq.mapVars g)
  | bot => exact .bot
  | top => exact .top
  | inf _ _ ih₁ ih₂ => exact .inf (ih₁ g) (ih₂ g)
  | sup _ _ ih₁ ih₂ => exact .sup (ih₁ g) (ih₂ g)
  | ex s _ ih => exact .ex s (ih (BVar.liftVarMap g))

/-- Variable renaming `MSBoundedFormula.mapVars` preserves `IsUniversal`. -/
lemma MSBoundedFormula.IsUniversal.mapVars {L' : MSLanguage.{u, v, w} S}
    {α β : S → Type*} {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s)
    {φ : L'.MSBoundedFormula α Γ} (hφ : φ.IsUniversal) :
    (φ.mapVars g).IsUniversal := by
  induction hφ generalizing Δ with
  | of_isQF hq => exact .of_isQF (hq.mapVars g)
  | bot => exact .bot
  | top => exact .top
  | inf _ _ ih₁ ih₂ => exact .inf (ih₁ g) (ih₂ g)
  | sup _ _ ih₁ ih₂ => exact .sup (ih₁ g) (ih₂ g)
  | all s _ ih => exact .all s (ih (BVar.liftVarMap g))

/-- Converting constants to free variables via `constantsVarsEquiv` preserves `IsUniversal`. -/
lemma MSBoundedFormula.IsUniversal.constantsVarsEquiv {α β : S → Type*} {Γ : List S}
    {φ : L[[α]].MSBoundedFormula β Γ} (hφ : φ.IsUniversal) :
    (MSBoundedFormula.constantsVarsEquiv φ).IsUniversal := by
  induction hφ with
  | of_isQF hq => exact .of_isQF ((MSBoundedFormula.isQF_constantsVarsEquiv_iff _).mpr hq)
  | bot => exact .bot
  | top => exact .top
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | all s _ ih => exact .all s ih

/-- Converting constants to free variables via `constantsVarsEquiv` preserves `IsExistential`. -/
lemma MSBoundedFormula.IsExistential.constantsVarsEquiv {α β : S → Type*} {Γ : List S}
    {φ : L[[α]].MSBoundedFormula β Γ} (hφ : φ.IsExistential) :
    (MSBoundedFormula.constantsVarsEquiv φ).IsExistential := by
  induction hφ with
  | of_isQF hq => exact .of_isQF ((MSBoundedFormula.isQF_constantsVarsEquiv_iff _).mpr hq)
  | bot => exact .bot
  | top => exact .top
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | ex s _ ih => exact .ex s ih

/-- Converting free variables to constants via `varsToConstants` preserves `IsExistential`. -/
lemma MSBoundedFormula.IsExistential.varsToConstants {α β : S → Type*} {Γ : List S}
    {χ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ} (hχ : χ.IsExistential) :
    (MSBoundedFormula.varsToConstants (L := L) χ).IsExistential := by
  induction hχ with
  | of_isQF hq => exact .of_isQF ((MSBoundedFormula.isQF_varsToConstants_iff _).mpr hq)
  | bot => exact .bot
  | top => exact .top
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | ex s _ ih => exact .ex s ih

/-- Every universal bounded formula factors through a finite free-variable context `BVar Δ` via
`relabelFree` while remaining universal. -/
lemma MSBoundedFormula.IsUniversal.exists_bvar_relabelFree {α : S → Type*} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsUniversal) :
    ∃ (Δ : List S) (g : ∀ ⦃r⦄, BVar Δ r → α r) (ψ : L.MSBoundedFormula (BVar Δ) Γ),
      ψ.IsUniversal ∧ φ = ψ.relabelFree g := by
  induction hφ with
  | @of_isQF _ χ hq =>
    obtain ⟨Δ, g, ψ, hψ_eq⟩ := MSBoundedFormula.exists_bvar_relabelFree χ
    have hψ_qf : ψ.IsQF := by
      rw [hψ_eq, MSBoundedFormula.isQF_relabelFree_iff] at hq; exact hq
    exact ⟨Δ, g, ψ, .of_isQF hψ_qf, hψ_eq⟩
  | bot =>
    exact Exists.intro [] (Exists.intro (fun _ u ↦ by cases u) ⟨⊥, .bot, rfl⟩)
  | top =>
    exact Exists.intro [] (Exists.intro (fun _ u ↦ by cases u) ⟨⊤, .top, rfl⟩)
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, g₁, ψ₁, hψ₁, rfl⟩ := ih₁
    obtain ⟨Δ₂, g₂, ψ₂, hψ₂, rfl⟩ := ih₂
    let g_cat : ∀ ⦃r⦄, BVar (Δ₁ ++ Δ₂) r → α r :=
      fun {r} u ↦ BVar.appendVals (fun s w ↦ @g₁ s w) (fun s w ↦ @g₂ s w) r u
    let ψ₁' := ψ₁.relabelFree fun ⦃_⦄ u ↦ BVar.inlAppend (Δ₂ := Δ₂) u
    let ψ₂' := ψ₂.relabelFree fun ⦃_⦄ u ↦ BVar.inrAppend Δ₁ u
    refine ⟨Δ₁ ++ Δ₂, g_cat, ψ₁' ⊓ ψ₂', .inf (hψ₁.mapVars _) (hψ₂.mapVars _), ?_⟩
    rw [MSBoundedFormula.relabelFree_inf]
    congr 1
    · rw [MSBoundedFormula.relabelFree_relabelFree]; congr 1; funext r u; simp [g_cat]
    · rw [MSBoundedFormula.relabelFree_relabelFree]; congr 1; funext r u; simp [g_cat]
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, g₁, ψ₁, hψ₁, rfl⟩ := ih₁
    obtain ⟨Δ₂, g₂, ψ₂, hψ₂, rfl⟩ := ih₂
    let g_cat : ∀ ⦃r⦄, BVar (Δ₁ ++ Δ₂) r → α r :=
      fun {r} u ↦ BVar.appendVals (fun s w ↦ @g₁ s w) (fun s w ↦ @g₂ s w) r u
    let ψ₁' := ψ₁.relabelFree fun ⦃_⦄ u ↦ BVar.inlAppend (Δ₂ := Δ₂) u
    let ψ₂' := ψ₂.relabelFree fun ⦃_⦄ u ↦ BVar.inrAppend Δ₁ u
    refine ⟨Δ₁ ++ Δ₂, g_cat, ψ₁' ⊔ ψ₂', .sup (hψ₁.mapVars _) (hψ₂.mapVars _), ?_⟩
    rw [MSBoundedFormula.relabelFree_sup]
    congr 1
    · rw [MSBoundedFormula.relabelFree_relabelFree]; congr 1; funext r u; simp [g_cat]
    · rw [MSBoundedFormula.relabelFree_relabelFree]; congr 1; funext r u; simp [g_cat]
  | all s _ ih =>
    obtain ⟨Δ, g, ψ, hψ, rfl⟩ := ih
    exact ⟨Δ, g, ψ.all s, .all s hψ, (MSBoundedFormula.relabelFree_all g s ψ).symm⟩

/-- Every existential bounded formula factors through a finite free-variable context `BVar Δ` via
`relabelFree` while remaining existential. -/
lemma MSBoundedFormula.IsExistential.exists_bvar_relabelFree {α : S → Type*} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsExistential) :
    ∃ (Δ : List S) (g : ∀ ⦃r⦄, BVar Δ r → α r) (ψ : L.MSBoundedFormula (BVar Δ) Γ),
      ψ.IsExistential ∧ φ = ψ.relabelFree g := by
  induction hφ with
  | @of_isQF _ χ hq =>
    obtain ⟨Δ, g, ψ, hψ_eq⟩ := MSBoundedFormula.exists_bvar_relabelFree χ
    have hψ_qf : ψ.IsQF := by
      rw [hψ_eq, MSBoundedFormula.isQF_relabelFree_iff] at hq; exact hq
    exact ⟨Δ, g, ψ, .of_isQF hψ_qf, hψ_eq⟩
  | bot =>
    exact Exists.intro [] (Exists.intro (fun _ u ↦ by cases u) ⟨⊥, .bot, rfl⟩)
  | top =>
    exact Exists.intro [] (Exists.intro (fun _ u ↦ by cases u) ⟨⊤, .top, rfl⟩)
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, g₁, ψ₁, hψ₁, rfl⟩ := ih₁
    obtain ⟨Δ₂, g₂, ψ₂, hψ₂, rfl⟩ := ih₂
    let g_cat : ∀ ⦃r⦄, BVar (Δ₁ ++ Δ₂) r → α r :=
      fun {r} u ↦ BVar.appendVals (fun s w ↦ @g₁ s w) (fun s w ↦ @g₂ s w) r u
    let ψ₁' := ψ₁.relabelFree fun ⦃_⦄ u ↦ BVar.inlAppend (Δ₂ := Δ₂) u
    let ψ₂' := ψ₂.relabelFree fun ⦃_⦄ u ↦ BVar.inrAppend Δ₁ u
    refine ⟨Δ₁ ++ Δ₂, g_cat, ψ₁' ⊓ ψ₂', .inf (hψ₁.mapVars _) (hψ₂.mapVars _), ?_⟩
    rw [MSBoundedFormula.relabelFree_inf]
    congr 1
    · rw [MSBoundedFormula.relabelFree_relabelFree]; congr 1; funext r u; simp [g_cat]
    · rw [MSBoundedFormula.relabelFree_relabelFree]; congr 1; funext r u; simp [g_cat]
  | sup _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, g₁, ψ₁, hψ₁, rfl⟩ := ih₁
    obtain ⟨Δ₂, g₂, ψ₂, hψ₂, rfl⟩ := ih₂
    let g_cat : ∀ ⦃r⦄, BVar (Δ₁ ++ Δ₂) r → α r :=
      fun {r} u ↦ BVar.appendVals (fun s w ↦ @g₁ s w) (fun s w ↦ @g₂ s w) r u
    let ψ₁' := ψ₁.relabelFree fun ⦃_⦄ u ↦ BVar.inlAppend (Δ₂ := Δ₂) u
    let ψ₂' := ψ₂.relabelFree fun ⦃_⦄ u ↦ BVar.inrAppend Δ₁ u
    refine ⟨Δ₁ ++ Δ₂, g_cat, ψ₁' ⊔ ψ₂', .sup (hψ₁.mapVars _) (hψ₂.mapVars _), ?_⟩
    rw [MSBoundedFormula.relabelFree_sup]
    congr 1
    · rw [MSBoundedFormula.relabelFree_relabelFree]; congr 1; funext r u; simp [g_cat]
    · rw [MSBoundedFormula.relabelFree_relabelFree]; congr 1; funext r u; simp [g_cat]
  | ex s _ ih =>
    obtain ⟨Δ, g, ψ, hψ, rfl⟩ := ih
    exact ⟨Δ, g, ψ.ex s, .ex s hψ, (MSBoundedFormula.relabelFree_ex g s ψ).symm⟩

/-- Iterated universal quantification `alls Δ` preserves `IsUniversalExistential`. -/
lemma MSBoundedFormula.IsUniversalExistential.alls {α : S → Type z₁} :
    ∀ (Δ : List S) {Γ : List S} {φ : L.MSBoundedFormula α (Δ ++ Γ)},
      φ.IsUniversalExistential → (φ.alls Δ).IsUniversalExistential
  | [], _, _, hφ => hφ
  | s :: Δ, _, _, hφ => alls Δ (.all s hφ)

/-- Iterated existential quantification `exs Δ` preserves `IsExistential`. -/
lemma MSBoundedFormula.IsExistential.exs {α : S → Type z₁} :
    ∀ (Δ : List S) {Γ : List S} {φ : L.MSBoundedFormula α (Δ ++ Γ)},
      φ.IsExistential → (φ.exs Δ).IsExistential
  | [], _, _, hφ => hφ
  | s :: Δ, _, _, hφ => exs Δ (.ex s hφ)


private noncomputable def kernelDisjNotFormula {β : S → Type*} {Δ : List S}
    (k : ∀ r, BVar Δ r → β r) : L.MSBoundedFormula (fun _ ↦ Empty) Δ := by
  classical
  exact MSBoundedFormula.listSup
    (((BVar.sigmaList Δ).product (BVar.sigmaList Δ)).filterMap fun pq ↦
      if h : pq.1.1 = pq.2.1 then
        if k pq.1.1 pq.1.2 = k pq.1.1 (h ▸ pq.2.2) then
          some (∼(.equal (.var (Sum.inr pq.1.2)) (.var (Sum.inr (h ▸ pq.2.2)))))
        else none
      else none)

private lemma isQF_kernelDisjNotFormula {β : S → Type*} {Δ : List S}
    (k : ∀ r, BVar Δ r → β r) : (kernelDisjNotFormula (L := L) k).IsQF := by
  classical
  dsimp [kernelDisjNotFormula]
  refine MSBoundedFormula.IsQF.listSup fun φ hφ ↦ ?_
  rw [List.mem_filterMap] at hφ
  rcases hφ with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, hopt⟩
  dsimp only at hopt
  split_ifs at hopt with hr _
  cases hr
  cases Option.some.inj hopt
  rfl

private lemma realize_kernelDisjNotFormula_iff {M₀ : S → Type*} [L.MSStructure M₀]
    {β : S → Type*} {Δ : List S} (k : ∀ r, BVar Δ r → β r)
    (xs : ∀ ⦃r⦄, BVar Δ r → M₀ r) :
    (kernelDisjNotFormula (L := L) k).Realize (fun _ ↦ Empty.elim) xs ↔
      ¬ ∀ {r : S} (u v : BVar Δ r), k r u = k r v → xs u = xs v := by
  classical
  dsimp [kernelDisjNotFormula]
  rw [MSBoundedFormula.realize_listSup]
  refine ⟨fun ⟨φ, hφ, hrφ⟩ hall ↦ ?_, fun hnot ↦ ?_⟩
  · rw [List.mem_filterMap] at hφ
    rcases hφ with ⟨⟨⟨r₁, u₁⟩, ⟨r₂, u₂⟩⟩, _, hopt⟩
    dsimp only at hopt
    split_ifs at hopt with hr hk
    cases hr
    cases Option.some.inj hopt
    exact hrφ (hall u₁ u₂ hk)
  · push Not at hnot
    rcases hnot with ⟨r, u, v, hkuv, hxuv⟩
    refine ⟨∼(.equal (.var (Sum.inr u)) (.var (Sum.inr v))), ?_, hxuv⟩
    rw [List.mem_filterMap]
    refine ⟨(⟨r, u⟩, ⟨r, v⟩),
      List.mem_product.mpr ⟨BVar.mem_sigmaList _, BVar.mem_sigmaList _⟩, ?_⟩
    simp [hkuv]


private lemma isSatisfiable_union_neSorts_not_ae {T : L.MSTheory}
    (A₀ : S → Type (max u v w)) [L.MSStructure A₀]
    (hAE : ∀ φ : L.MSSentence, φ.IsUniversalExistential → (T ⊨ᵇ φ) → A₀ ⊨ φ)
    {σ_ae_core : L.MSSentence} (hσ_core_ae : σ_ae_core.IsUniversalExistential)
    (hσ_core_notA : ¬ (A₀ ⊨ σ_ae_core)) :
    (T ∪ { ξ | ∃ s : S, Nonempty (A₀ s) ∧
        ξ = MSBoundedFormula.ex s (.equal (.var (Sum.inr .zero)) (.var (Sum.inr .zero))) } ∪
      {∼σ_ae_core}).IsSatisfiable := by
  classical
  let NeSorts : Set L.MSSentence :=
    { ξ | ∃ s : S, Nonempty (A₀ s) ∧
        ξ = MSBoundedFormula.ex s (.equal (.var (Sum.inr .zero)) (.var (Sum.inr .zero))) }
  rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
  intro G₀ hG₀; by_contra hG₀_unsat
  let G_ne : Finset L.MSSentence := G₀.filter (· ∈ NeSorts)
  choose sf hsf_ne hsf_eq using fun ξ : ↥G_ne ↦ (Finset.mem_filter.mp ξ.property).2
  let big_ae : L.MSSentence :=
    MSBoundedFormula.listSup
      (G_ne.attach.toList.map fun ξ ↦ (MSBoundedFormula.all (sf ξ) ⊥ : L.MSSentence)) ⊔ σ_ae_core
  have hbig_ae : big_ae.IsUniversalExistential :=
    .sup (MSBoundedFormula.IsUniversalExistential.listSup fun φ hφ ↦ by
      rcases List.mem_map.mp hφ with ⟨ξ, _, rfl⟩; exact .all (sf ξ) .bot) hσ_core_ae
  have hT_big : T ⊨ᵇ big_ae := by
    intro M₀ inst₀ hM₀ v xs; let _ := inst₀
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ e.elim
    rw [hv, BVar.eq_elimNil xs]; by_contra hnot_big
    rw [MSBoundedFormula.realize_sup, not_or] at hnot_big
    refine hG₀_unsat ⟨M₀, inst₀, fun ξ hξ ↦ ?_⟩
    rcases hG₀ hξ with (hT_mem | hNe_mem) | rfl
    · exact hM₀ ξ hT_mem
    · have hξ_ne : ξ ∈ G_ne := Finset.mem_filter.mpr ⟨hξ, hNe_mem⟩
      have heq_ξ : ξ = _ := hsf_eq ⟨ξ, hξ_ne⟩
      rw [heq_ξ]; by_contra hno_x; apply hnot_big.1
      rw [MSBoundedFormula.realize_listSup]
      exact ⟨MSBoundedFormula.all (sf ⟨ξ, hξ_ne⟩) ⊥,
        List.mem_map.mpr ⟨⟨ξ, hξ_ne⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩,
        fun a ↦ hno_x (MSBoundedFormula.realize_ex.mpr ⟨a, rfl⟩)⟩
    · exact hnot_big.2
  have hA_big := hAE big_ae hbig_ae hT_big
  rw [MSSentence.realize_iff, MSBoundedFormula.realize_sup] at hA_big
  rcases hA_big with hlist_u | hcore_A
  · rw [MSBoundedFormula.realize_listSup] at hlist_u
    rcases hlist_u with ⟨φ, hφ_mem, hφ_A⟩
    rcases List.mem_map.mp hφ_mem with ⟨ξ, _, rfl⟩
    obtain ⟨a₀⟩ := hsf_ne ξ; exact False.elim (hφ_A a₀)
  · exact hσ_core_notA hcore_A

private lemma isSatisfiable_onTheory_union_not_existential {T : L.MSTheory}
    (A₀ : S → Type (max u v w)) [L.MSStructure A₀]
    (hAE : ∀ φ : L.MSSentence, φ.IsUniversalExistential → (T ⊨ᵇ φ) → A₀ ⊨ φ) :
    ((L.lhomWithConstants A₀).onTheory T ∪
      { χ : L[[A₀]].MSSentence | ∃ ε : L[[A₀]].MSSentence, ε.IsExistential ∧
          ¬ @MSSentence.Realize S L[[A₀]] A₀ (selfExpansion L A₀) ε ∧ χ = ∼ε }).IsSatisfiable := by
  classical
  let Θ_notE : Set L[[A₀]].MSSentence :=
    { χ | ∃ ε : L[[A₀]].MSSentence, ε.IsExistential ∧
        ¬ @MSSentence.Realize S L[[A₀]] A₀ (selfExpansion L A₀) ε ∧ χ = ∼ε }
  rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
  intro F hF
  let F_E : Finset L[[A₀]].MSSentence := F.filter (· ∈ Θ_notE)
  choose εf hεf_ex hεf_notA hεf_eq using fun χ : ↥F_E ↦ (Finset.mem_filter.mp χ.property).2
  let ε_disj : L[[A₀]].MSSentence := MSBoundedFormula.listSup (F_E.attach.toList.map εf)
  have hε_ex : ε_disj.IsExistential :=
    MSBoundedFormula.IsExistential.listSup fun s hs ↦ by
      rcases List.mem_map.mp hs with ⟨χ, _, rfl⟩; exact hεf_ex χ
  have hε_notA : ¬ @MSSentence.Realize S L[[A₀]] A₀ (selfExpansion L A₀) ε_disj := by
    let _ := selfExpansion L A₀
    rw [MSSentence.realize_iff, MSBoundedFormula.realize_listSup]
    rintro ⟨s, hs, hrs⟩
    rcases List.mem_map.mp hs with ⟨χ, _, rfl⟩
    exact hεf_notA χ hrs
  have hφ_E_ex : (MSSentence.constantsVarsEquiv ε_disj).IsExistential :=
    hε_ex.constantsVarsEquiv.mapVars _
  obtain ⟨Δ, g, ψ₀, hψ₀_ex, hψ₀_eq⟩ := hφ_E_ex.exists_bvar_relabelFree
  have hψ₀_notA : ¬ MSFormula.Realize (M := A₀) ψ₀ (fun r u ↦ @g r u) := by
    intro hA; apply hε_notA
    rw [selfExpansion_def, ← MSSentence.realize_constantsVarsEquiv (L := L) (fun _ x ↦ x) ε_disj,
      MSFormula.realize_iff, hψ₀_eq, MSBoundedFormula.realize_relabelFree]
    exact hA
  let ψ_bd : L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ []) :=
    ψ₀.mapVars fun ⦃_⦄ x ↦ x.elim (fun u ↦ Sum.inr (BVar.inlAppend u)) fun u ↦ nomatch u
  let ker_not : L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ []) :=
    (kernelDisjNotFormula (L := L) (fun r u ↦ @g r u)).mapVars fun ⦃_⦄ x ↦
      x.elim Empty.elim (fun u ↦ Sum.inr (BVar.inlAppend u))
  let σ_ae_core : L.MSSentence := (ψ_bd ⊔ ker_not).alls Δ
  have hσ_core_ae : σ_ae_core.IsUniversalExistential :=
    MSBoundedFormula.IsUniversalExistential.alls Δ
      (.of_isExistential (.sup (hψ₀_ex.mapVars _)
        (.of_isQF ((isQF_kernelDisjNotFormula _).mapVars _))))
  have hσ_core_notA : ¬ (A₀ ⊨ σ_ae_core) := by
    rw [MSSentence.realize_iff]; dsimp only [σ_ae_core]; rw [MSBoundedFormula.realize_alls]
    intro hall
    rcases MSBoundedFormula.realize_sup.mp (hall (fun r u ↦ @g r u)) with hψ | hker
    · dsimp [ψ_bd] at hψ; rw [MSBoundedFormula.realize_mapVars] at hψ
      refine hψ₀_notA (Eq.mp (congrArg₂ ψ₀.Realize ?_ (funext fun _ ↦ funext fun u ↦ nomatch u)) hψ)
      funext r u; simp
    · dsimp [ker_not] at hker; rw [MSBoundedFormula.realize_mapVars] at hker
      have hker' : (kernelDisjNotFormula (L := L) (fun r u ↦ @g r u)).Realize
          (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ @g r u) := by
        refine Eq.mp (congrArg₂ (kernelDisjNotFormula (fun r u ↦ @g r u)).Realize
          (funext fun _ ↦ funext fun e ↦ e.elim) ?_) hker
        funext r u; simp
      exact (realize_kernelDisjNotFormula_iff _ _).mp hker' fun _ _ h ↦ h
  obtain ⟨B₁, instB₁, hB₁⟩ :=
    isSatisfiable_union_neSorts_not_ae A₀ hAE hσ_core_ae hσ_core_notA
  let _ := instB₁
  have hne_B₁ : ∀ r, A₀ r → Nonempty (B₁ r) := fun r a₀ ↦ by
    obtain ⟨b₁, _⟩ := MSBoundedFormula.realize_ex.mp
      (hB₁ _ (Or.inl (Or.inr ⟨r, ⟨a₀⟩, rfl⟩)))
    exact ⟨b₁⟩
  have hnot_core : ¬ (B₁ ⊨ σ_ae_core) := hB₁ (∼σ_ae_core) (Or.inr rfl)
  rw [MSSentence.realize_iff] at hnot_core; dsimp only [σ_ae_core] at hnot_core
  rw [MSBoundedFormula.realize_alls, Classical.not_forall] at hnot_core
  obtain ⟨xs₁, hxs₁⟩ := hnot_core
  rw [MSBoundedFormula.realize_sup, not_or] at hxs₁
  have hker₁ : ∀ {r : S} (u v : BVar Δ r), @g r u = @g r v → xs₁ r u = xs₁ r v := by
    by_contra hnk; apply hxs₁.2
    dsimp [ker_not]; rw [MSBoundedFormula.realize_mapVars]
    have h' := (realize_kernelDisjNotFormula_iff (L := L) (fun r' u ↦ @g r' u)
      (fun ⦃r'⦄ u ↦ xs₁ r' u)).mpr hnk
    refine Eq.mp (congrArg₂ (kernelDisjNotFormula (fun r' u ↦ @g r' u)).Realize
      (funext fun _ ↦ funext fun e ↦ e.elim) ?_) h'
    funext r' u; simp
  let valB : ∀ r, A₀ r → B₁ r := fun r a ↦
    if hex : ∃ u : BVar Δ r, @g r u = a then xs₁ r hex.choose else Classical.choice (hne_B₁ r a)
  have hvalB_g : ∀ r (u : BVar Δ r), valB r (@g r u) = xs₁ r u := fun r u ↦ by
    have hex : ∃ w : BVar Δ r, @g r w = @g r u := ⟨u, rfl⟩
    dsimp only [valB]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hker₁ hex.choose u hex.choose_spec
  let instB_A : L[[A₀]].MSStructure B₁ := MSStructure.withConstants (L := L) valB
  have _ : (L.lhomWithConstants A₀).IsExpansionOn B₁ := LHom.isExpansionOn_withConstants valB
  have hnε_B : ¬ @MSSentence.Realize S L[[A₀]] B₁ instB_A ε_disj := by
    intro hεB
    rw [← MSSentence.realize_constantsVarsEquiv (L := L) valB ε_disj, MSFormula.realize_iff,
      hψ₀_eq, MSBoundedFormula.realize_relabelFree] at hεB
    apply hxs₁.1; dsimp [ψ_bd]; rw [MSBoundedFormula.realize_mapVars]
    refine Eq.mp (congrArg₂ ψ₀.Realize ?_ (funext fun _ ↦ funext fun u ↦ nomatch u)) hεB
    funext r u; rw [hvalB_g]; simp
  refine ⟨B₁, instB_A, fun χ hχ ↦ ?_⟩
  rcases hF hχ with ⟨ξ, hξ, rfl⟩ | hFE
  · let _ := instB_A
    exact ((L.lhomWithConstants A₀).realize_onSentence ξ).mpr (hB₁ ξ (Or.inl (Or.inl hξ)))
  · have hχE : χ ∈ F_E := Finset.mem_filter.mpr ⟨hχ, hFE⟩
    have heq_χ : χ = ∼(εf ⟨χ, hχE⟩) := hεf_eq ⟨χ, hχE⟩
    rw [heq_χ]; intro hε_χ; apply hnε_B
    let _ := instB_A
    rw [MSSentence.realize_iff, MSBoundedFormula.realize_listSup]
    exact ⟨εf ⟨χ, hχE⟩,
      List.mem_map.mpr ⟨⟨χ, hχE⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, hε_χ⟩


/-- Every multi-sorted `L`-structure `A₀` satisfying all universal-existential consequences of `T`
embeds into a model `B₀ ⊨ T` that reflects all existential `L`-formulas back to `A₀` (allowing
empty sort carriers unconditionally). -/
theorem exists_model_reflecting_existential {T : L.MSTheory}
    (A₀ : S → Type (max u v w)) [L.MSStructure A₀]
    (hAE : ∀ φ : L.MSSentence, φ.IsUniversalExistential → (T ⊨ᵇ φ) → A₀ ⊨ φ) :
    ∃ (B₀ : S → Type (max u v w)) (instB : L.MSStructure B₀)
      (e₀ : @Embedding S L A₀ B₀ _ instB),
      (@MSTheory.Models S L B₀ instB T) ∧
      (∀ {Δ : List S} (ψ : L.MSFormula (BVar Δ)) (_ : ψ.IsExistential)
        (v : ∀ s, BVar Δ s → A₀ s),
        @MSFormula.Realize S L B₀ instB _ ψ (fun s u ↦ e₀ s (v s u)) → ψ.Realize v) := by
  obtain ⟨B₀, instB_A₀, hB₀⟩ := isSatisfiable_onTheory_union_not_existential A₀ hAE
  let instB : L.MSStructure B₀ := (L.lhomWithConstants A₀).reduct B₀
  have _ : @LHom.IsExpansionOn S L L[[A₀]] (L.lhomWithConstants A₀) B₀ instB instB_A₀ :=
    @LHom.isExpansionOn_reduct S L L[[A₀]] (L.lhomWithConstants A₀) B₀ instB_A₀
  let eFun : ∀ s, A₀ s → B₀ s := fun s a ↦ @constantMap S L[[A₀]] B₀ instB_A₀ s (con a)
  have hwith_eq : @MSStructure.withConstants S L B₀ instB A₀ eFun = instB_A₀ :=
    MSStructure.withConstants_constantMap instB_A₀
  have hrefl_E : ∀ (ε : L[[A₀]].MSSentence), ε.IsExistential →
      @MSSentence.Realize S L[[A₀]] B₀ (@MSStructure.withConstants S L B₀ instB A₀ eFun) ε →
      @MSSentence.Realize S L[[A₀]] A₀ (selfExpansion L A₀) ε := by
    intro ε hε hB_ε
    rw [hwith_eq] at hB_ε
    by_contra hnA_ε
    exact hB₀ (∼ε) (Or.inr ⟨ε, hε, hnA_ε, rfl⟩) hB_ε
  have hqf_diag : @MSTheory.Models S L[[A₀]] B₀
      (@MSStructure.withConstants S L B₀ instB A₀ eFun) (qfreeDiagram L A₀) := by
    intro δ ⟨hqf, hδA⟩
    by_contra hnδB
    exact hrefl_E (∼δ) (.of_isQF hqf.not) hnδB hδA
  let e₀ : @Embedding S L A₀ B₀ _ instB :=
    @embeddingOfModelsQfreeDiagram S L A₀ B₀ _ instB eFun hqf_diag
  have hTB : @MSTheory.Models S L B₀ instB T := fun ξ hξ ↦ by
    let _ := instB; let _ := instB_A₀
    exact ((L.lhomWithConstants A₀).realize_onSentence ξ).mp (hB₀ _ (Or.inl ⟨ξ, hξ, rfl⟩))
  refine ⟨B₀, instB, e₀, hTB, fun {Δ} ψ hψ v hBψ ↦ ?_⟩
  let _ := instB
  let ε_v : L[[A₀]].MSSentence :=
    MSSentence.constantsVarsEquiv.symm (ψ.relabelFree fun ⦃s⦄ u ↦ v s u)
  have hε_v_ex : ε_v.IsExistential := by
    dsimp only [ε_v]; rw [MSSentence.constantsVarsEquiv_symm_apply]
    exact ((hψ.mapVars _).mapVars _).varsToConstants
  have hB_ε : @MSSentence.Realize S L[[A₀]] B₀
      (@MSStructure.withConstants S L B₀ instB A₀ eFun) ε_v := by
    rw [← @MSSentence.realize_constantsVarsEquiv S L A₀ B₀ instB eFun ε_v,
      _root_.Equiv.apply_symm_apply, MSFormula.realize_iff]
    exact MSBoundedFormula.realize_relabelFree.mpr hBψ
  have hA_ε := hrefl_E ε_v hε_v_ex hB_ε
  rw [selfExpansion_def, ← MSSentence.realize_constantsVarsEquiv (L := L) (fun _ x ↦ x) ε_v,
    _root_.Equiv.apply_symm_apply, MSFormula.realize_iff,
    MSBoundedFormula.realize_relabelFree] at hA_ε
  exact hA_ε


private lemma nonempty_dom_of_existential_le {β : S → Type z₁}
    {M₁ M₂ : S → Type (max u v w z₁)} [L.MSStructure M₁] [L.MSStructure M₂]
    {a₁ : ∀ s, β s → M₁ s} {a₂ : ∀ s, β s → M₂ s}
    (hex_le : ∀ {Δ : List S} (ψ : L.MSFormula (BVar Δ)), ψ.IsExistential →
      ∀ v : (∀ s, BVar Δ s → β s),
        ψ.Realize (M := M₂) (fun s u ↦ a₂ s (v s u)) →
        ψ.Realize (M := M₁) (fun s u ↦ a₁ s (v s u)))
    (r : S) (y₂ : M₂ r) : Nonempty (M₁ r) := by
  let ψ_ne : L.MSFormula (BVar []) :=
    MSBoundedFormula.ex r (.equal (.var (Sum.inr .zero)) (.var (Sum.inr .zero)))
  have h₂ : ψ_ne.Realize (M := M₂) (fun _ u ↦ nomatch u) :=
    MSBoundedFormula.realize_ex.mpr ⟨y₂, rfl⟩
  have h₁ := hex_le ψ_ne (.ex r (.of_isQF rfl)) (fun _ u ↦ nomatch u)
    (Eq.mp (congrArg ψ_ne.Realize (funext fun _ ↦ funext fun u ↦ nomatch u)) h₂)
  obtain ⟨x₁, _⟩ := MSBoundedFormula.realize_ex.mp h₁
  exact ⟨x₁⟩

private lemma exists_val_of_existential_le_qfree
    {β : S → Type z₁}
    {M₁ M₂ : S → Type (max u v w z₁)} [L.MSStructure M₁] [L.MSStructure M₂]
    (a₁ : ∀ s, β s → M₁ s) (a₂ : ∀ s, β s → M₂ s)
    (hex_le : ∀ {Δ : List S} (ψ : L.MSFormula (BVar Δ)), ψ.IsExistential →
      ∀ v : (∀ s, BVar Δ s → β s),
        ψ.Realize (M := M₂) (fun s u ↦ a₂ s (v s u)) →
        ψ.Realize (M := M₁) (fun s u ↦ a₁ s (v s u)))
    (δ_conj : L[[M₂]].MSSentence) (hδ_qf : δ_conj.IsQF)
    (hδ_M₂ : @MSSentence.Realize S L[[M₂]] M₂ (selfExpansion L M₂) δ_conj)
    (l₂ : List (Σ r, β r)) :
    ∃ valM₂ : ∀ r, M₂ r → M₁ r,
      @MSSentence.Realize S L[[M₂]] M₁ (MSStructure.withConstants (L := L) valM₂) δ_conj ∧
      ∀ c ∈ l₂, valM₂ c.1 (a₂ c.1 c.2) = a₁ c.1 c.2 := by
  classical
  let φ₂ : L.MSFormula M₂ := MSSentence.constantsVarsEquiv δ_conj
  have hφ₂_qf : φ₂.IsQF := (MSSentence.isQF_constantsVarsEquiv_iff δ_conj).mpr hδ_qf
  have hφ₂_real : φ₂.Realize (M := M₂) (fun _ y ↦ y) :=
    (MSSentence.realize_constantsVarsEquiv (L := L) (fun _ y ↦ y) δ_conj).mpr hδ_M₂
  obtain ⟨Δ₀, g₀, ψ₀, hψ₀_eq⟩ := MSBoundedFormula.exists_bvar_relabelFree φ₂
  have hψ₀_qf : ψ₀.IsQF := by
    rw [hψ₀_eq, MSBoundedFormula.isQF_relabelFree_iff] at hφ₂_qf; exact hφ₂_qf
  have hψ₀_M₂ : MSFormula.Realize (M := M₂) ψ₀ (fun r u ↦ @g₀ r u) := by
    rwa [MSFormula.realize_iff, hψ₀_eq, MSBoundedFormula.realize_relabelFree] at hφ₂_real
  let l₁ : List (Σ r, M₂ r) := (BVar.sigmaList Δ₀).map fun p ↦ ⟨p.1, @g₀ p.1 p.2⟩
  let Δ₁ := l₁.map Sigma.fst
  let Δ₂ := l₂.map Sigma.fst
  let y₁ : ∀ r, BVar Δ₁ r → M₂ r := fun _ u ↦ BVar.listToVal l₁ u
  let b₂ : ∀ r, BVar Δ₂ r → β r := fun _ u ↦ BVar.listToVal l₂ u
  have hu₁_ex : ∀ r (u : BVar Δ₀ r), ∃ u₁ : BVar Δ₁ r, y₁ r u₁ = @g₀ r u := fun r u ↦
    BVar.mem_exists_listToVal l₁ ⟨r, @g₀ r u⟩
      (List.mem_map.mpr ⟨⟨r, u⟩, BVar.mem_sigmaList _, rfl⟩)
  choose idx₁ hidx₁ using hu₁_ex
  let k_all : ∀ r, BVar (Δ₁ ++ Δ₂) r → M₂ r :=
    BVar.appendVals y₁ (fun r u₂ ↦ a₂ r (b₂ r u₂))
  let ψ_bd : L.MSBoundedFormula (BVar Δ₂) (Δ₁ ++ []) :=
    ψ₀.mapVars fun ⦃_⦄ x ↦
      x.elim (fun u ↦ Sum.inr (BVar.inlAppend (idx₁ _ u))) fun u ↦ nomatch u
  let ker_bd : L.MSBoundedFormula (BVar Δ₂) (Δ₁ ++ []) :=
    (MSBoundedFormula.bvarEqKernel (L := L) k_all).mapVars fun ⦃_⦄ x ↦ x.elim Empty.elim fun w ↦
      match BVar.splitAppend (Δ₁ := Δ₁) (Δ₂ := Δ₂) w with
      | Sum.inl u₁ => Sum.inr (BVar.inlAppend u₁)
      | Sum.inr u₂ => Sum.inl u₂
  let θ_ex : L.MSFormula (BVar Δ₂) := (ψ_bd ⊓ ker_bd).exs Δ₁
  have hθ_isE : θ_ex.IsExistential :=
    MSBoundedFormula.IsExistential.exs Δ₁
      (.inf (.of_isQF (hψ₀_qf.mapVars _))
        (.of_isQF ((MSBoundedFormula.isQF_bvarEqKernel k_all).mapVars _)))
  have hθ_M₂ : θ_ex.Realize (M := M₂) (fun r u₂ ↦ a₂ r (b₂ r u₂)) := by
    rw [MSFormula.realize_iff, MSBoundedFormula.realize_exs]
    refine ⟨y₁, MSBoundedFormula.realize_inf.mpr ⟨?_, ?_⟩⟩
    · dsimp [ψ_bd]; rw [MSBoundedFormula.realize_mapVars]
      refine Eq.mp (congrArg₂ ψ₀.Realize ?_ (funext fun _ ↦ funext fun u ↦ nomatch u)) hψ₀_M₂
      funext r u; simp [hidx₁ r u]
    · dsimp [ker_bd]; rw [MSBoundedFormula.realize_mapVars, MSBoundedFormula.realize_bvarEqKernel]
      intro r w₁ w₂ hkw
      rcases BVar.splitAppend_cases w₁ with ⟨u₁, rfl, hw₁⟩ | ⟨u₂, rfl, hw₁⟩ <;>
        rcases BVar.splitAppend_cases w₂ with ⟨v₁, rfl, hw₂⟩ | ⟨v₂, rfl, hw₂⟩ <;>
        simpa [hw₁, hw₂, k_all] using hkw
  have hθ_M₁ : θ_ex.Realize (M := M₁) (fun r u₂ ↦ a₁ r (b₂ r u₂)) :=
    hex_le θ_ex hθ_isE b₂ hθ_M₂
  rw [MSFormula.realize_iff, MSBoundedFormula.realize_exs] at hθ_M₁
  obtain ⟨x₁, hx₁⟩ := hθ_M₁
  rcases MSBoundedFormula.realize_inf.mp hx₁ with ⟨hx₁_ψ, hx₁_ker⟩
  let x_all : ∀ r, BVar (Δ₁ ++ Δ₂) r → M₁ r :=
    BVar.appendVals x₁ (fun r u₂ ↦ a₁ r (b₂ r u₂))
  have hker_M₁ : ∀ {r : S} (w₁ w₂ : BVar (Δ₁ ++ Δ₂) r),
      k_all r w₁ = k_all r w₂ → x_all r w₁ = x_all r w₂ := by
    intro r w₁ w₂ hkw
    dsimp [ker_bd] at hx₁_ker
    rw [MSBoundedFormula.realize_mapVars, MSBoundedFormula.realize_bvarEqKernel] at hx₁_ker
    have h := hx₁_ker w₁ w₂ hkw
    rcases BVar.splitAppend_cases w₁ with ⟨u₁, rfl, hw₁⟩ | ⟨u₂, rfl, hw₁⟩ <;>
      rcases BVar.splitAppend_cases w₂ with ⟨v₁, rfl, hw₂⟩ | ⟨v₂, rfl, hw₂⟩ <;>
      simpa [hw₁, hw₂, x_all] using h
  let valM₂ : ∀ r, M₂ r → M₁ r := fun r y ↦
    if hex : ∃ w : BVar (Δ₁ ++ Δ₂) r, k_all r w = y then x_all r hex.choose
    else Classical.choice (nonempty_dom_of_existential_le hex_le r y)
  have hval_k : ∀ r (w : BVar (Δ₁ ++ Δ₂) r), valM₂ r (k_all r w) = x_all r w := fun r w ↦ by
    have hex : ∃ w' : BVar (Δ₁ ++ Δ₂) r, k_all r w' = k_all r w := ⟨w, rfl⟩
    dsimp only [valM₂]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hker_M₁ hex.choose w hex.choose_spec
  refine ⟨valM₂, ?_, fun c hc ↦ ?_⟩
  · rw [← MSSentence.realize_constantsVarsEquiv (L := L) valM₂ δ_conj]
    have hφ_eq : MSSentence.constantsVarsEquiv δ_conj = ψ₀.relabelFree g₀ := hψ₀_eq
    rw [hφ_eq, MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]
    dsimp [ψ_bd] at hx₁_ψ; rw [MSBoundedFormula.realize_mapVars] at hx₁_ψ
    refine Eq.mp (congrArg₂ ψ₀.Realize ?_ (funext fun _ ↦ funext fun u ↦ nomatch u)) hx₁_ψ
    funext r u
    have hk_eq : @g₀ r u = k_all r (BVar.inlAppend (idx₁ r u)) := by
      simpa [k_all] using (hidx₁ r u).symm
    rw [hk_eq, hval_k]; simp [x_all]
  · obtain ⟨u₂, hu₂⟩ := BVar.mem_exists_listToVal l₂ c hc
    have hv := hval_k c.1 (BVar.inrAppend Δ₁ u₂)
    simpa [k_all, x_all, b₂, hu₂] using hv

private lemma isSatisfiable_sandwich_theory_of_existential_le
    {β : S → Type z₁}
    (M₁ M₂ : S → Type (max u v w z₁)) [L.MSStructure M₁] [L.MSStructure M₂]
    (a₁ : ∀ s, β s → M₁ s) (a₂ : ∀ s, β s → M₂ s)
    (hex_le : ∀ {Δ : List S} (ψ : L.MSFormula (BVar Δ)), ψ.IsExistential →
      ∀ v : (∀ s, BVar Δ s → β s),
        ψ.Realize (M := M₂) (fun s u ↦ a₂ s (v s u)) →
        ψ.Realize (M := M₁) (fun s u ↦ a₁ s (v s u))) :
    ((LHom.mapConstants L fun _ x ↦ (Sum.inl x : M₁ _ ⊕ M₂ _)).onTheory (elementaryDiagram L M₁) ∪
      (LHom.mapConstants L fun _ y ↦ (Sum.inr y : M₁ _ ⊕ M₂ _)).onTheory (qfreeDiagram L M₂) ∪
      { ξ | ∃ (s : S) (b : β s),
          ξ = MSBoundedFormula.equal
            (conTerm (L := L) (α := fun s ↦ M₁ s ⊕ M₂ s) (Sum.inr (a₂ s b)))
            (conTerm (L := L) (α := fun s ↦ M₁ s ⊕ M₂ s) (Sum.inl (a₁ s b))) }).IsSatisfiable := by
  classical
  let γ : S → Type (max u v w z₁) := fun s ↦ M₁ s ⊕ M₂ s
  let inlM : L[[M₁]] →ᴸ L[[γ]] := LHom.mapConstants L fun _ x ↦ Sum.inl x
  let inrM : L[[M₂]] →ᴸ L[[γ]] := LHom.mapConstants L fun _ y ↦ Sum.inr y
  let eqβ : Set L[[γ]].MSSentence :=
    { ξ | ∃ (s : S) (b : β s),
        ξ = MSBoundedFormula.equal
          (conTerm (L := L) (α := γ) (Sum.inr (a₂ s b)))
          (conTerm (L := L) (α := γ) (Sum.inl (a₁ s b))) }
  rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
  intro F hF
  let F_B : Finset L[[γ]].MSSentence := F.filter (· ∈ inrM.onTheory (qfreeDiagram L M₂))
  let F_eq : Finset L[[γ]].MSSentence := F.filter (· ∈ eqβ)
  choose δf hδf_in hδf_eq using fun ξ : ↥F_B ↦ (Finset.mem_filter.mp ξ.property).2
  have hce : ∀ ξ : ↥F_eq, ∃ c : Σ s : S, β s,
      ξ.val = MSBoundedFormula.equal
        (conTerm (L := L) (α := γ) (Sum.inr (a₂ c.1 c.2)))
        (conTerm (L := L) (α := γ) (Sum.inl (a₁ c.1 c.2))) :=
    fun ξ ↦ let ⟨s, b, hb⟩ := (Finset.mem_filter.mp ξ.property).2; ⟨⟨s, b⟩, hb⟩
  choose cf hcf_eq using hce
  let δ_conj : L[[M₂]].MSSentence := MSBoundedFormula.listInf (F_B.attach.toList.map δf)
  have hδ_qf : δ_conj.IsQF := MSBoundedFormula.IsQF.listInf fun _ hs ↦
    let ⟨ξ, _, hξ⟩ := List.mem_map.mp hs; hξ ▸ (hδf_in ξ).1
  have hδ_M₂ : @MSSentence.Realize S L[[M₂]] M₂ (selfExpansion L M₂) δ_conj := by
    let _ := selfExpansion L M₂
    rw [MSSentence.realize_iff, MSBoundedFormula.realize_listInf]
    intro _ hs; rcases List.mem_map.mp hs with ⟨ξ, _, rfl⟩; exact (hδf_in ξ).2
  obtain ⟨valM₂, hδ_M₁, hval_eq⟩ :=
    exists_val_of_existential_le_qfree a₁ a₂ hex_le δ_conj hδ_qf hδ_M₂ (F_eq.attach.toList.map cf)
  let valγ : ∀ r, γ r → M₁ r := fun r ↦ Sum.elim id (valM₂ r)
  let instγ : L[[γ]].MSStructure M₁ := MSStructure.withConstants (L := L) valγ
  let _ := instγ
  let _ : L[[M₁]].MSStructure M₁ := selfExpansion L M₁
  let _ : L[[M₂]].MSStructure M₁ := MSStructure.withConstants (L := L) valM₂
  have _ : inlM.IsExpansionOn M₁ :=
    LHom.isExpansionOn_mapConstants_withConstants (L := L) (fun _ x ↦ (Sum.inl x : γ _)) valγ
  have _ : inrM.IsExpansionOn M₁ :=
    LHom.isExpansionOn_mapConstants_withConstants (L := L) (fun _ y ↦ (Sum.inr y : γ _)) valγ
  refine ⟨M₁, instγ, fun χ hχ ↦ ?_⟩
  rcases hF hχ with (⟨ξ, hξ, rfl⟩ | hFB) | hFeq
  · exact (inlM.realize_onSentence ξ).mpr hξ
  · have hχB : χ ∈ F_B := Finset.mem_filter.mpr ⟨hχ, hFB⟩
    have heq_χ : inrM.onSentence (δf ⟨χ, hχB⟩) = χ := hδf_eq ⟨χ, hχB⟩
    rw [← heq_χ]
    refine (inrM.realize_onSentence _).mpr ?_
    rw [MSSentence.realize_iff, MSBoundedFormula.realize_listInf] at hδ_M₁
    exact hδ_M₁ _ (List.mem_map.mpr
      ⟨⟨χ, hχB⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
  · have hχeq : χ ∈ F_eq := Finset.mem_filter.mpr ⟨hχ, hFeq⟩
    have heq_χ : χ = _ := hcf_eq ⟨χ, hχeq⟩
    rw [heq_χ, MSSentence.realize_iff, MSBoundedFormula.realize_equal,
      realize_conTerm, realize_conTerm]
    have hv := hval_eq (cf ⟨χ, hχeq⟩)
      (List.mem_map.mpr ⟨⟨χ, hχeq⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
    simpa [valγ] using hv

/-- General compactness construction embedding `(M₂, a₂)` into an elementary extension `N₁` of
`(M₁, a₁)` over any parameter index family `β` whenever existential formulas transfer from
`(M₂, a₂)` to `(M₁, a₁)` (valid unconditionally across empty sort carriers). -/
theorem exists_embedding_into_elementary_extension_of_existential_le
    {β : S → Type z₁}
    (M₁ M₂ : S → Type (max u v w z₁)) [L.MSStructure M₁] [L.MSStructure M₂]
    (a₁ : ∀ s, β s → M₁ s) (a₂ : ∀ s, β s → M₂ s)
    (hex_le : ∀ {Δ : List S} (ψ : L.MSFormula (BVar Δ)), ψ.IsExistential →
      ∀ v : (∀ s, BVar Δ s → β s),
        ψ.Realize (M := M₂) (fun s u ↦ a₂ s (v s u)) →
        ψ.Realize (M := M₁) (fun s u ↦ a₁ s (v s u))) :
    ∃ (N₁ : S → Type (max u v w z₁)) (instN₁ : L.MSStructure N₁)
      (j : @ElementaryEmbedding S L M₁ N₁ _ instN₁)
      (g : @Embedding S L M₂ N₁ _ instN₁),
      ∀ s (b : β s), g s (a₂ s b) = j s (a₁ s b) := by
  let γ : S → Type (max u v w z₁) := fun s ↦ M₁ s ⊕ M₂ s
  let inlM : L[[M₁]] →ᴸ L[[γ]] := LHom.mapConstants L fun _ x ↦ Sum.inl x
  let inrM : L[[M₂]] →ᴸ L[[γ]] := LHom.mapConstants L fun _ y ↦ Sum.inr y
  obtain ⟨N₁, instN₁_γ, hN₁⟩ :=
    isSatisfiable_sandwich_theory_of_existential_le M₁ M₂ a₁ a₂ hex_le
  let instN₁ : L.MSStructure N₁ := (L.lhomWithConstants γ).reduct N₁
  let jFun : ∀ s, M₁ s → N₁ s :=
    fun s x ↦ @constantMap S L[[γ]] N₁ instN₁_γ s (con (Sum.inl x))
  let gFun : ∀ s, M₂ s → N₁ s :=
    fun s y ↦ @constantMap S L[[γ]] N₁ instN₁_γ s (con (Sum.inr y))
  have _ := LHom.isExpansionOn_mapConstants_reduct (L := L) instN₁_γ (fun _ x ↦ (Sum.inl x : γ _))
  have _ := LHom.isExpansionOn_mapConstants_reduct (L := L) instN₁_γ (fun _ y ↦ (Sum.inr y : γ _))
  let j : @ElementaryEmbedding S L M₁ N₁ _ instN₁ :=
    @elementaryEmbeddingOfModelsElementaryDiagram S L M₁ N₁ _ instN₁ jFun fun ξ hξ ↦ by
      let _ := @MSStructure.withConstants S L N₁ instN₁ M₁ jFun
      let _ := instN₁_γ
      exact (inlM.realize_onSentence ξ).mp (hN₁ _ (Or.inl (Or.inl ⟨ξ, hξ, rfl⟩)))
  let g : @Embedding S L M₂ N₁ _ instN₁ :=
    @embeddingOfModelsQfreeDiagram S L M₂ N₁ _ instN₁ gFun fun ξ hξ ↦ by
      let _ := @MSStructure.withConstants S L N₁ instN₁ M₂ gFun
      let _ := instN₁_γ
      exact (inrM.realize_onSentence ξ).mp (hN₁ _ (Or.inl (Or.inr ⟨ξ, hξ, rfl⟩)))
  refine ⟨N₁, instN₁, j, g, fun s b ↦ ?_⟩
  let _ := instN₁_γ
  have heq' := hN₁ _ (Or.inr ⟨s, b, rfl⟩)
  rwa [MSSentence.realize_iff, MSBoundedFormula.realize_equal, realize_conTerm,
    realize_conTerm] at heq'


/-- Embedding-specialization of `exists_embedding_into_elementary_extension_of_existential_le`:
whenever `e₀ : A₀ ↪[L] B₀` reflects all existential `L`-formulas from `B₀` to `A₀`, there exist an
elementary extension `j : A₀ ↪ₑ[L] A₁` and an `L`-embedding `g₀ : B₀ ↪[L] A₁` with
`g₀.comp e₀ = j.toEmbedding`. -/
theorem exists_elementary_sandwich_step
    (A₀ B₀ : S → Type (max u v w)) [L.MSStructure A₀] [L.MSStructure B₀]
    (e₀ : A₀ ↪[L] B₀)
    (hrefl : ∀ {Δ : List S} (ψ : L.MSFormula (BVar Δ)) (_ : ψ.IsExistential)
      (v : ∀ s, BVar Δ s → A₀ s),
      ψ.Realize (M := B₀) (fun s u ↦ e₀ s (v s u)) → ψ.Realize (M := A₀) v) :
    ∃ (A₁ : S → Type (max u v w)) (instA₁ : L.MSStructure A₁)
      (j : @ElementaryEmbedding S L A₀ A₁ _ instA₁)
      (g₀ : @Embedding S L B₀ A₁ _ instA₁),
      g₀.comp e₀ = j.toEmbedding := by
  obtain ⟨A₁, instA₁, j, g₀, hcomm⟩ :=
    exists_embedding_into_elementary_extension_of_existential_le.{u, v, w, max u v w}
      A₀ B₀ (fun _ a ↦ a) e₀ (fun ψ hψ v hB ↦ hrefl ψ hψ v hB)
  exact ⟨A₁, instA₁, j, g₀, by ext s a; exact hcomm s a⟩

end FirstOrder.MSLanguage

end SandwichStep
