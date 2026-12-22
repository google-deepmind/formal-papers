module

public import PaperLib.ModelTheory.MultiSorted.ChangLosSuszko
public import PaperLib.ModelTheory.MultiSorted.FlatSeparation

import PaperLib.ModelTheory.MultiSorted.Compactness
import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation
import PaperLib.ModelTheory.MultiSorted.SandwichStep

/-!
# Multi-Sorted Model Completeness and Robinson's Test

This module formalizes semantic equivalence of bounded formulas (`MSTheory.IffBoundedFormula`) and
theories (`MSTheory.SemanticallyEquivalent`), multi-sorted model completeness
(`MSTheory.IsModelComplete`), the Stone-space fragment equivalence criterion
(`MSTheory.exists_mem_iff_separatedByOnCompleteTypes`), Robinson's 4-way test for model completeness
(`MSTheory.isModelComplete_tfae`), universe-polymorphic existential and universal formula reductions
(`MSTheory.IsModelComplete.exists_isExistential`, `MSTheory.IsModelComplete.exists_isUniversal`),
and inductiveness of model-complete theories (`MSTheory.IsModelComplete.isInductive`) over an
arbitrary sort type `S : Type w` (allowing empty sort carriers unconditionally).

## Main declarations

- `FirstOrder.MSLanguage.MSTheory.IffBoundedFormula`,
  `FirstOrder.MSLanguage.MSTheory.SemanticallyEquivalent`: semantic equivalence of bounded formulas
  modulo `T` and semantic equivalence of multi-sorted theories.
- `FirstOrder.MSLanguage.MSTheory.IsModelComplete`,
  `FirstOrder.MSLanguage.MSTheory.IsModelComplete.toElementaryEmbedding`: model completeness and
  upgrading embeddings between models in arbitrary universes to elementary embeddings.
- `FirstOrder.MSLanguage.MSTheory.exists_mem_iff_separatedByOnCompleteTypes`,
  `FirstOrder.MSLanguage.MSTheory.CompleteType.exists_model_realize`,
  `FirstOrder.MSLanguage.MSBoundedFormula.shiftBoundedToFree`,
  `FirstOrder.MSLanguage.MSBoundedFormula.unshiftFreeToBounded`: Stone-space fragment equivalence,
  realization of complete types in models, and shifting bounded variables into free variables.
- `FirstOrder.MSLanguage.MSTheory.isModelComplete_tfae`,
  `FirstOrder.MSLanguage.MSTheory.IsModelComplete.exists_isExistential`,
  `FirstOrder.MSLanguage.MSTheory.IsModelComplete.exists_isUniversal`,
  `FirstOrder.MSLanguage.MSTheory.IsModelComplete.isInductive`: Robinson's 4-way characterization,
  universe-polymorphic syntactic reductions, and $\forall\exists$-axiomatizability.
-/

@[expose] public section

section ModelCompleteness

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ w₂ z₁

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Semantic equivalence of two bounded formulas modulo `T`: `T ⊨ᵇ (φ ⇔ ψ)`. -/
def MSTheory.IffBoundedFormula (T : L.MSTheory) {α : S → Type z₁} {Γ : List S}
    (φ ψ : L.MSBoundedFormula α Γ) : Prop :=
  T ⊨ᵇ (φ ⇔ ψ)

/-- Definitional unfolding of `MSTheory.IffBoundedFormula`. -/
lemma MSTheory.iffBoundedFormula_def (T : L.MSTheory) {α : S → Type z₁} {Γ : List S}
    (φ ψ : L.MSBoundedFormula α Γ) :
    T.IffBoundedFormula φ ψ = (T ⊨ᵇ (φ ⇔ ψ)) := rfl

/-- Characterization of `T.IffBoundedFormula φ ψ` as `T ⊨ᵇ (φ ⇔ ψ)`. -/
@[simp, grind =] lemma MSTheory.iffBoundedFormula_iff {T : L.MSTheory}
    {α : S → Type z₁} {Γ : List S} {φ ψ : L.MSBoundedFormula α Γ} :
    T.IffBoundedFormula φ ψ ↔ (T ⊨ᵇ (φ ⇔ ψ)) := Iff.rfl

/-- Reflexivity of semantic equivalence of bounded formulas modulo `T`. -/
theorem MSTheory.IffBoundedFormula.refl (T : L.MSTheory) {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) : T.IffBoundedFormula φ φ :=
  fun _ inst₀ _ _ _ ↦ by let _ := inst₀; exact MSBoundedFormula.realize_iff.mpr Iff.rfl

/-- Symmetry of semantic equivalence of bounded formulas modulo `T`. -/
theorem MSTheory.IffBoundedFormula.symm {T : L.MSTheory} {α : S → Type z₁} {Γ : List S}
    {φ ψ : L.MSBoundedFormula α Γ} (h : T.IffBoundedFormula φ ψ) :
    T.IffBoundedFormula ψ φ :=
  fun M₀ inst₀ hM₀ v xs ↦ by
    let _ := inst₀
    exact MSBoundedFormula.realize_iff.mpr
      (MSBoundedFormula.realize_iff.mp (h M₀ hM₀ v xs)).symm

/-- Transitivity of semantic equivalence of bounded formulas modulo `T`. -/
theorem MSTheory.IffBoundedFormula.trans {T : L.MSTheory} {α : S → Type z₁} {Γ : List S}
    {φ ψ χ : L.MSBoundedFormula α Γ} (h₁ : T.IffBoundedFormula φ ψ)
    (h₂ : T.IffBoundedFormula ψ χ) : T.IffBoundedFormula φ χ :=
  fun M₀ inst₀ hM₀ v xs ↦ by
    let _ := inst₀
    exact MSBoundedFormula.realize_iff.mpr
      ((MSBoundedFormula.realize_iff.mp (h₁ M₀ hM₀ v xs)).trans
        (MSBoundedFormula.realize_iff.mp (h₂ M₀ hM₀ v xs)))

/-- Semantic equivalence of two multi-sorted theories `T₁` and `T₂` across small models (hence all
models in every universe by Downward Löwenheim-Skolem). -/
def MSTheory.SemanticallyEquivalent (T₁ T₂ : L.MSTheory) : Prop :=
  ∀ (M : S → Type (max u v w)) [L.MSStructure M], M ⊨ T₁ ↔ M ⊨ T₂

/-- Definitional unfolding of `MSTheory.SemanticallyEquivalent`. -/
lemma MSTheory.semanticallyEquivalent_def (T₁ T₂ : L.MSTheory) :
    T₁.SemanticallyEquivalent T₂ =
      ∀ (M : S → Type (max u v w)) [L.MSStructure M], M ⊨ T₁ ↔ M ⊨ T₂ := rfl

/-- Characterization of `MSTheory.SemanticallyEquivalent` as having the same models in
`Type (max u v w)`. -/
@[grind =] lemma MSTheory.semanticallyEquivalent_iff {T₁ T₂ : L.MSTheory} :
    T₁.SemanticallyEquivalent T₂ ↔
      ∀ (M : S → Type (max u v w)) [L.MSStructure M], M ⊨ T₁ ↔ M ⊨ T₂ := Iff.rfl

/-- Reflexivity of `MSTheory.SemanticallyEquivalent`. -/
theorem MSTheory.SemanticallyEquivalent.refl (T : L.MSTheory) :
    T.SemanticallyEquivalent T := fun _ _ ↦ Iff.rfl

/-- Symmetry of `MSTheory.SemanticallyEquivalent`. -/
theorem MSTheory.SemanticallyEquivalent.symm {T₁ T₂ : L.MSTheory}
    (h : T₁.SemanticallyEquivalent T₂) : T₂.SemanticallyEquivalent T₁ :=
  fun M _ ↦ (h M).symm

/-- Transitivity of `MSTheory.SemanticallyEquivalent`. -/
theorem MSTheory.SemanticallyEquivalent.trans {T₁ T₂ T₃ : L.MSTheory}
    (h₁ : T₁.SemanticallyEquivalent T₂) (h₂ : T₂.SemanticallyEquivalent T₃) :
    T₁.SemanticallyEquivalent T₃ :=
  fun M _ ↦ (h₁ M).trans (h₂ M)

/-- Semantic equivalence of theories lifts from `Type (max u v w)` to structures in every carrier
universe `w₁` by Downward Löwenheim-Skolem. -/
theorem MSTheory.SemanticallyEquivalent.models_iff {T₁ T₂ : L.MSTheory}
    (heq : T₁.SemanticallyEquivalent T₂) (M : S → Type w₁) [L.MSStructure M] :
    M ⊨ T₁ ↔ M ⊨ T₂ := by
  obtain ⟨M₀, inst₀, ⟨g⟩⟩ := exists_small_elementaryEmbedding (L := L) M
  have h₁ : M ⊨ T₁ ↔ @MSTheory.Models S L M₀ inst₀ T₁ :=
    ⟨fun h φ hφ ↦ (g.map_sentence φ).mpr (h φ hφ),
      fun h φ hφ ↦ (g.map_sentence φ).mp (h φ hφ)⟩
  have h₂ : M ⊨ T₂ ↔ @MSTheory.Models S L M₀ inst₀ T₂ :=
    ⟨fun h φ hφ ↦ (g.map_sentence φ).mpr (h φ hφ),
      fun h φ hφ ↦ (g.map_sentence φ).mp (h φ hφ)⟩
  exact h₁.trans ((@heq M₀ inst₀).trans h₂.symm)

/-- A multi-sorted theory `T : L.MSTheory` is *model-complete* (`IsModelComplete`) when every
`L`-embedding `f : M ↪[L] N` between models of `T` in `Type (max u v w)` preserves and reflects all
`L`-formulas (i.e., is an elementary embedding). -/
def MSTheory.IsModelComplete (T : L.MSTheory) : Prop :=
  ∀ (M N : S → Type (max u v w)) [L.MSStructure M] [L.MSStructure N],
    M ⊨ T → N ⊨ T → ∀ (f : M ↪[L] N) {Δ : List S} (φ : L.MSFormula (BVar Δ))
      (v : ∀ s, BVar Δ s → M s),
      φ.Realize (fun s u ↦ f s (v s u)) ↔ φ.Realize v

/-- Definitional unfolding of `MSTheory.IsModelComplete`. -/
lemma MSTheory.isModelComplete_def (T : L.MSTheory) :
    T.IsModelComplete =
      ∀ (M N : S → Type (max u v w)) [L.MSStructure M] [L.MSStructure N],
        M ⊨ T → N ⊨ T → ∀ (f : M ↪[L] N) {Δ : List S} (φ : L.MSFormula (BVar Δ))
          (v : ∀ s, BVar Δ s → M s),
          φ.Realize (fun s u ↦ f s (v s u)) ↔ φ.Realize v := rfl

/-- Characterization of `MSTheory.IsModelComplete` as elementarity of every `L`-embedding between
models of `T` in `Type (max u v w)`. -/
@[grind =] lemma MSTheory.isModelComplete_iff {T : L.MSTheory} :
    T.IsModelComplete ↔
      ∀ (M N : S → Type (max u v w)) [L.MSStructure M] [L.MSStructure N],
        M ⊨ T → N ⊨ T → ∀ (f : M ↪[L] N) {Δ : List S} (φ : L.MSFormula (BVar Δ))
          (v : ∀ s, BVar Δ s → M s),
          φ.Realize (fun s u ↦ f s (v s u)) ↔ φ.Realize v := Iff.rfl

/-- Invariance of `MSTheory.IsModelComplete` under semantic equivalence of multi-sorted theories. -/
theorem MSTheory.SemanticallyEquivalent.isModelComplete_iff {T₁ T₂ : L.MSTheory}
    (heq : T₁.SemanticallyEquivalent T₂) :
    T₁.IsModelComplete ↔ T₂.IsModelComplete :=
  ⟨fun h M N _ _ hM hN ↦ h M N ((heq M).mpr hM) ((heq N).mpr hN),
   fun h M N _ _ hM hN ↦ h M N ((heq M).mp hM) ((heq N).mp hN)⟩

/-- Upgrading any `L`-embedding `f : M ↪[L] N` between models of a model-complete theory `T` in
arbitrary carrier universes `w₁, w₂` to an elementary embedding `M ↪ₑ[L] N` via Downward
Löwenheim-Skolem. -/
noncomputable def MSTheory.IsModelComplete.toElementaryEmbedding {T : L.MSTheory}
    (hMC : T.IsModelComplete) {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (hM : M ⊨ T) (hN : N ⊨ T) (f : M ↪[L] N) :
    M ↪ₑ[L] N where
  toFun := f
  map_formula' {Δ} φ v := by
    let XM : ∀ s, Set (M s) := fun s ↦ Set.range (v s)
    have : ∀ s, Small.{max u v w} (BVar Δ s) := fun s ↦
      small_of_injective (β := Fin Δ.length) (f := fun u ↦ BVar.sigmaToFin ⟨s, u⟩)
        fun u₁ u₂ h ↦ by
          rcases Sigma.mk.inj_iff.mp ((BVar.sigmaEquivFin Δ).injective h) with ⟨_, hu⟩
          exact eq_of_heq hu
    have : ∀ s, Small.{max u v w} ↥(XM s) := fun s ↦ by dsimp [XM]; infer_instance
    obtain ⟨EM, hXEM, hSmM⟩ :=
      exists_elementarySubstructure_le_small.{u, v, w, w₁, 0} (L := L) M XM
    let YN : ∀ s, Set (N s) := fun s ↦ f s '' EM.carrier s
    have : ∀ s, Small.{max u v w} ↥(YN s) := fun s ↦ by
      have : Small.{max u v w} ↥(EM.carrier s) := hSmM s
      dsimp [YN]; infer_instance
    obtain ⟨EN, hYEN, hSmN⟩ :=
      exists_elementarySubstructure_le_small.{u, v, w, w₂, 0} (L := L) N YN
    let eM : ∀ s, EM.Carrier s ≃ Shrink.{max u v w} (EM.Carrier s) :=
      fun s ↦ @equivShrink.{max u v w} (EM.Carrier s) (hSmM s)
    let eN : ∀ s, EN.Carrier s ≃ Shrink.{max u v w} (EN.Carrier s) :=
      fun s ↦ @equivShrink.{max u v w} (EN.Carrier s) (hSmN s)
    let M₀ : S → Type (max u v w) := fun s ↦ Shrink.{max u v w} (EM.Carrier s)
    let N₀ : S → Type (max u v w) := fun s ↦ Shrink.{max u v w} (EN.Carrier s)
    let instM₀ : L.MSStructure M₀ := Equiv.inducedStructure (L := L) eM
    let instN₀ : L.MSStructure N₀ := Equiv.inducedStructure (L := L) eN
    let _ := instM₀; let _ := instN₀
    let gM : M₀ ↪ₑ[L] M := EM.subtype.comp (Equiv.ofEquiv eM).symm.toElementaryEmbedding
    let gN : N₀ ↪ₑ[L] N := EN.subtype.comp (Equiv.ofEquiv eN).symm.toElementaryEmbedding
    have hM₀ : M₀ ⊨ T := fun ψ hψ ↦ (gM.map_sentence ψ).mpr (hM ψ hψ)
    have hN₀ : N₀ ⊨ T := fun ψ hψ ↦ (gN.map_sentence ψ).mpr (hN ψ hψ)
    let fSub : EM.Carrier ↪[L] EN.Carrier :=
      { toEmbedding := fun s ↦
          ⟨fun x ↦ ⟨f s x.val, hYEN s ⟨x.val, x.property, rfl⟩⟩,
            fun x₁ x₂ h ↦ Subtype.ext (f.injective s (Subtype.ext_iff.mp h))⟩
        map_fun' := fun fn xs ↦ Subtype.ext (f.map_fun fn fun i ↦ (xs i).val)
        map_rel' := fun R xs ↦ f.map_rel R fun i ↦ (xs i).val }
    let f₀ : M₀ ↪[L] N₀ :=
      ((Equiv.ofEquiv eN).toEmbedding.comp fSub).comp (Equiv.ofEquiv eM).symm.toEmbedding
    let v₀ : ∀ s, BVar Δ s → M₀ s := fun s u ↦ eM s ⟨v s u, hXEM s ⟨u, rfl⟩⟩
    have h₀ := hMC M₀ N₀ hM₀ hN₀ f₀ φ v₀
    have hvM : (fun s u ↦ gM s (v₀ s u)) = v := funext fun s ↦ funext fun u ↦
      congrArg Subtype.val ((eM s).symm_apply_apply ⟨v s u, hXEM s ⟨u, rfl⟩⟩)
    have hvN : (fun s u ↦ gN s (f₀ s (v₀ s u))) = fun s u ↦ f s (v s u) := by
      funext s u
      have h1 : (eM s).symm (eM s ⟨v s u, hXEM s ⟨u, rfl⟩⟩) = ⟨v s u, hXEM s ⟨u, rfl⟩⟩ :=
        (eM s).symm_apply_apply _
      have h2 : gN s (f₀ s (v₀ s u)) =
          ((eN s).symm (eN s (fSub s ((eM s).symm (eM s ⟨v s u, hXEM s ⟨u, rfl⟩⟩))))).val := rfl
      rw [h2, h1, (eN s).symm_apply_apply]; rfl
    rw [← hvN, gN.map_formula φ (fun s u ↦ f₀ s (v₀ s u)), h₀, ← gM.map_formula φ v₀, hvM]

/-- Definitional unfolding of `MSTheory.IsModelComplete.toElementaryEmbedding` as a function. -/
lemma MSTheory.IsModelComplete.toElementaryEmbedding_def {T : L.MSTheory}
    (hMC : T.IsModelComplete) {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (hM : M ⊨ T) (hN : N ⊨ T) (f : M ↪[L] N) :
    (hMC.toElementaryEmbedding hM hN f : ∀ s, M s → N s) = f := rfl

/-- Evaluation of `MSTheory.IsModelComplete.toElementaryEmbedding` agrees pointwise with `f`. -/
@[simp, grind =] lemma MSTheory.IsModelComplete.toElementaryEmbedding_apply {T : L.MSTheory}
    (hMC : T.IsModelComplete) {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (hM : M ⊨ T) (hN : N ⊨ T) (f : M ↪[L] N)
    (s : S) (x : M s) :
    hMC.toElementaryEmbedding hM hN f s x = f s x := rfl

/-- Stone-space fragment equivalence criterion: for a sentence set `Δ : Set L[[α]].MSSentence`
containing `⊤, ⊥` and closed under `⊓, ⊔`, a sentence `φ : L[[α]].MSSentence` is equivalent modulo
`(L.lhomWithConstants α).onTheory T` to some `δ ∈ Δ` if and only if `p ∩ Δ ⊆ q` and `φ ∈ p` imply
`φ ∈ q` for all `p, q : T.CompleteType α`. -/
theorem MSTheory.exists_mem_iff_separatedByOnCompleteTypes {T : L.MSTheory}
    {α : S → Type z₁} {Δ : Set L[[α]].MSSentence}
    (htop : (⊤ : L[[α]].MSSentence) ∈ Δ) (hbot : (⊥ : L[[α]].MSSentence) ∈ Δ)
    (hinf : ∀ a ∈ Δ, ∀ b ∈ Δ, a ⊓ b ∈ Δ) (hsup : ∀ a ∈ Δ, ∀ b ∈ Δ, a ⊔ b ∈ Δ)
    (φ : L[[α]].MSSentence) :
    (∃ δ ∈ Δ, ((L.lhomWithConstants α).onTheory T).IffBoundedFormula φ δ) ↔
      T.SeparatedByOnCompleteTypes Δ {φ} {φ} := by
  classical
  rw [← MSTheory.exists_subset_models_iff_separatedByOnCompleteTypes hbot hsup]
  refine ⟨fun ⟨δ, hδΔ, hiff⟩ ↦ ⟨{δ}, singleton_subset_iff.mpr hδΔ,
      fun _ h ↦ ?_, fun _ h ↦ ?_⟩, fun ⟨Θ, hΘΔ, hφΘ, hΘφ⟩ ↦ ?_⟩
  · subst h
    intro M₀ inst₀ hM₀ v xs
    let _ := inst₀
    have hT₀ : M₀ ⊨ (L.lhomWithConstants α).onTheory T := fun ξ hξ ↦ hM₀ ξ (Or.inl hξ)
    have hφM : M₀ ⊨ φ := hM₀ φ (Or.inr rfl)
    have heq := (MSBoundedFormula.realize_iff.mp (hiff M₀ hT₀ v xs)).mp
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ e.elim
    rw [hv, BVar.eq_elimNil xs] at heq ⊢
    exact heq hφM
  · subst h
    intro M₀ inst₀ hM₀ v xs
    let _ := inst₀
    have hT₀ : M₀ ⊨ (L.lhomWithConstants α).onTheory T := fun ξ hξ ↦ hM₀ ξ (Or.inl hξ)
    have hδM : M₀ ⊨ δ := hM₀ δ (Or.inr rfl)
    have heq := (MSBoundedFormula.realize_iff.mp (hiff M₀ hT₀ v xs)).mpr
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ e.elim
    rw [hv, BVar.eq_elimNil xs] at heq ⊢
    exact heq hδM
  · obtain ⟨F, hFsub, hFmod⟩ :=
      MSTheory.modelsBoundedFormula_iff_exists_finset.mp (hΘφ φ rfl)
    let FΘ : Finset L[[α]].MSSentence := F.filter (· ∈ Θ)
    have hlist : ∀ l : List L[[α]].MSSentence, (∀ ξ ∈ l, ξ ∈ Δ) →
        MSBoundedFormula.listInf l ∈ Δ := by
      intro l hl; induction l with
      | nil => exact htop
      | cons a tail ih => exact hinf a (hl a (.head _)) _ (ih fun x hx ↦ hl x (.tail _ hx))
    let δ : L[[α]].MSSentence := MSBoundedFormula.listInf FΘ.toList
    have hδΔ : δ ∈ Δ := hlist FΘ.toList fun ξ hξ ↦
      hΘΔ (Finset.mem_filter.mp (Finset.mem_toList.mp hξ)).2
    refine ⟨δ, hδΔ, fun M₀ inst₀ hM₀ v xs ↦ ?_⟩
    let _ := inst₀
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ e.elim
    rw [hv, BVar.eq_elimNil xs, MSBoundedFormula.realize_iff]
    refine ⟨fun hφM ↦ ?_, fun hδM ↦ ?_⟩
    · rw [MSBoundedFormula.realize_listInf]
      intro ξ hξ
      have hξΘ : ξ ∈ Θ := (Finset.mem_filter.mp (Finset.mem_toList.mp hξ)).2
      exact hφΘ ξ hξΘ M₀
        (fun χ hχ ↦ hχ.elim (hM₀ χ) fun h ↦ h ▸ hφM)
        (fun _ ↦ Empty.elim) BVar.elimNil
    · rw [MSBoundedFormula.realize_listInf] at hδM
      refine hFmod M₀ (fun ξ hξ ↦ ?_) (fun _ ↦ Empty.elim) BVar.elimNil
      rcases hFsub hξ with hT | hΘ_mem
      · exact hM₀ ξ hT
      · exact hδM ξ (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hξ, hΘ_mem⟩))

/-- Every complete `β`-type `p : T.CompleteType β` is realized by a parameter tuple
`a : ∀ s, β s → M s` in a model `M : S → Type (max u v w z₁)` of `T`. -/
theorem MSTheory.CompleteType.exists_model_realize {T : L.MSTheory} {β : S → Type z₁}
    (p : T.CompleteType β) :
    ∃ (M : S → Type (max u v w z₁)) (inst : L.MSStructure M),
      (@MSTheory.Models S L M inst T) ∧
      ∃ a : ∀ s, β s → M s, ∀ σ : L[[β]].MSSentence,
        σ ∈ p ↔ @MSSentence.Realize S L[[β]] M (@MSStructure.withConstants S L M inst β a) σ := by
  obtain ⟨M, instβ, hM⟩ := p.isMaximal'.1
  let inst : L.MSStructure M := (L.lhomWithConstants β).reduct M
  have _ : @LHom.IsExpansionOn S L L[[β]] (L.lhomWithConstants β) M inst instβ :=
    @LHom.isExpansionOn_reduct S L L[[β]] (L.lhomWithConstants β) M instβ
  let a : ∀ s, β s → M s := fun s b ↦ @constantMap S L[[β]] M instβ s (con b)
  have hwith : @MSStructure.withConstants S L M inst β a = instβ :=
    MSStructure.withConstants_constantMap instβ
  have hT : @MSTheory.Models S L M inst T := fun φ hφ ↦ by
    let _ := inst; let _ := instβ
    exact ((L.lhomWithConstants β).realize_onSentence φ).mp
      (hM _ (p.subset' ⟨φ, hφ, rfl⟩))
  refine ⟨M, inst, hT, a, fun σ ↦ ?_⟩
  rw [hwith]
  refine ⟨fun hσ ↦ hM σ hσ, fun hσ ↦ ?_⟩
  rcases p.mem_or_not_mem σ with h_in | h_not
  · exact h_in
  · exact False.elim (hM (∼σ) h_not hσ)

/-- Shifts all bounded variables `BVar Γ` of `φ : L.MSBoundedFormula α Γ` into the free variable
family `fun s ↦ α s ⊕ BVar Γ s`, yielding an open formula `L.MSFormula (fun s ↦ α s ⊕ BVar Γ s)`. -/
def MSBoundedFormula.shiftBoundedToFree {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s) :=
  φ.mapVars (fun ⦃_⦄ x ↦ Sum.inl x)

/-- Definitional unfolding of `MSBoundedFormula.shiftBoundedToFree`. -/
lemma MSBoundedFormula.shiftBoundedToFree_def {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) :
    φ.shiftBoundedToFree = φ.mapVars (fun ⦃_⦄ x ↦ Sum.inl x) := rfl

/-- Realization of `φ.shiftBoundedToFree` under `Sum.elim (v s) (@xs s)` agrees with
`φ.Realize v xs`. -/
@[simp] lemma MSBoundedFormula.realize_shiftBoundedToFree
    {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.shiftBoundedToFree.Realize (fun s ↦ Sum.elim (v s) (@xs s)) ↔ φ.Realize v xs := by
  rw [MSBoundedFormula.shiftBoundedToFree_def, MSFormula.realize_iff,
    MSBoundedFormula.realize_mapVars]
  rfl

/-- `shiftBoundedToFree` preserves the quantifier-free Boolean predicate `isQFBool`. -/
@[simp, grind =] lemma MSBoundedFormula.isQFBool_shiftBoundedToFree
    {α : S → Type z₁} {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    φ.shiftBoundedToFree.isQFBool = φ.isQFBool := by
  rw [Bool.eq_iff_iff, ← MSBoundedFormula.isQF_iff, ← MSBoundedFormula.isQF_iff,
    MSBoundedFormula.shiftBoundedToFree_def]
  exact MSBoundedFormula.isQF_mapVars_iff _ φ

/-- `shiftBoundedToFree` preserves `IsQF`. -/
lemma MSBoundedFormula.IsQF.shiftBoundedToFree {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsQF) : φ.shiftBoundedToFree.IsQF :=
  hφ.mapVars _

/-- `shiftBoundedToFree` preserves `IsUniversal`. -/
lemma MSBoundedFormula.IsUniversal.shiftBoundedToFree {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsUniversal) : φ.shiftBoundedToFree.IsUniversal :=
  hφ.mapVars _

/-- Unshifts free `BVar Γ` variables of `ψ : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s)` back into the
bounded variable context `Γ`, producing `L.MSBoundedFormula α Γ`. -/
def MSBoundedFormula.unshiftFreeToBounded {α : S → Type z₁} {Γ : List S}
    (ψ : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s)) : L.MSBoundedFormula α Γ :=
  ψ.mapVars (fun ⦃_⦄ x ↦ x.elim id fun u ↦ nomatch u)

/-- Definitional unfolding of `MSBoundedFormula.unshiftFreeToBounded`. -/
lemma MSBoundedFormula.unshiftFreeToBounded_def {α : S → Type z₁} {Γ : List S}
    (ψ : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s)) :
    MSBoundedFormula.unshiftFreeToBounded ψ =
      ψ.mapVars (fun ⦃_⦄ x ↦ x.elim id fun u ↦ nomatch u) := rfl

/-- Realization of `MSBoundedFormula.unshiftFreeToBounded ψ` agrees with `ψ.Realize` on
`Sum.elim (v s) (@xs s)`. -/
@[simp, grind =] lemma MSBoundedFormula.realize_unshiftFreeToBounded
    {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁} {Γ : List S}
    (ψ : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s)) (v : ∀ s, α s → M s)
    (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (MSBoundedFormula.unshiftFreeToBounded ψ).Realize v xs ↔
      ψ.Realize (fun s ↦ Sum.elim (v s) (@xs s)) := by
  rw [MSBoundedFormula.unshiftFreeToBounded_def, MSBoundedFormula.realize_mapVars,
    MSFormula.realize_iff]
  have heq : (fun ⦃s : S⦄ (u : BVar [] s) ↦
      Sum.elim (v s) (@xs s) ((Sum.elim id fun w : BVar [] s ↦ nomatch w) (Sum.inr u))) =
      BVar.elimNil := funext fun _ ↦ funext fun u ↦ by cases u
  exact Eq.to_iff (congrArg (MSBoundedFormula.Realize ψ _) heq)

/-- `unshiftFreeToBounded` preserves the quantifier-free Boolean predicate `isQFBool`. -/
@[simp, grind =] lemma MSBoundedFormula.isQFBool_unshiftFreeToBounded
    {α : S → Type z₁} {Γ : List S} (ψ : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s)) :
    (MSBoundedFormula.unshiftFreeToBounded ψ).isQFBool = ψ.isQFBool := by
  rw [Bool.eq_iff_iff, ← MSBoundedFormula.isQF_iff, ← MSBoundedFormula.isQF_iff,
    MSBoundedFormula.unshiftFreeToBounded_def]
  exact MSBoundedFormula.isQF_mapVars_iff _ ψ

/-- `unshiftFreeToBounded` preserves `IsQF`. -/
lemma MSBoundedFormula.IsQF.unshiftFreeToBounded {α : S → Type z₁} {Γ : List S}
    {ψ : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s)} (hψ : ψ.IsQF) :
    (MSBoundedFormula.unshiftFreeToBounded ψ).IsQF :=
  hψ.mapVars _

/-- `unshiftFreeToBounded` preserves `IsExistential`. -/
lemma MSBoundedFormula.IsExistential.unshiftFreeToBounded {α : S → Type z₁} {Γ : List S}
    {ψ : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s)} (hψ : ψ.IsExistential) :
    (MSBoundedFormula.unshiftFreeToBounded ψ).IsExistential :=
  hψ.mapVars _

/-- Core quantifier-elimination step of Robinson's test: if every embedding between models of `T`
in `Type (max u v w)` reflects existential formulas, then every universal bounded formula `φ` over
`α : S → Type z₁` is `T`-equivalent to an existential bounded formula. -/
private lemma exists_isExistential_iff_of_isUniversal {T : L.MSTheory}
    (hrefl : ∀ (M N : S → Type (max u v w)) [L.MSStructure M] [L.MSStructure N],
      M ⊨ T → N ⊨ T → ∀ (f : M ↪[L] N) {Δ : List S} (ψ : L.MSFormula (BVar Δ)),
        ψ.IsExistential → ∀ v : (∀ s, BVar Δ s → M s),
          ψ.Realize (fun s u ↦ f s (v s u)) → ψ.Realize v)
    {α : S → Type z₁} {Γ : List S} {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsUniversal) :
    ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsExistential ∧ T.IffBoundedFormula φ ψ := by
  obtain ⟨Δ_f, g_f, φ₀, hφ₀_U, rfl⟩ := hφ.exists_bvar_relabelFree
  let β : S → Type w := fun s ↦ BVar Δ_f s ⊕ BVar Γ s
  let σ₀ : L[[β]].MSSentence := MSSentence.constantsVarsEquiv.symm φ₀.shiftBoundedToFree
  let Δ_E : Set L[[β]].MSSentence := { δ | δ.IsExistential }
  have hex_E : ∃ δ ∈ Δ_E, ((L.lhomWithConstants β).onTheory T).IffBoundedFormula σ₀ δ := by
    rw [MSTheory.exists_mem_iff_separatedByOnCompleteTypes (Δ := Δ_E)
      MSBoundedFormula.IsExistential.top MSBoundedFormula.IsExistential.bot
      (fun _ ha _ hb ↦ ha.inf hb) (fun _ ha _ hb ↦ ha.sup hb)]
    intro p q hpq hσp χ hχ
    rcases Set.mem_singleton_iff.mp hχ with rfl
    have hσ₀p : σ₀ ∈ p := hσp rfl
    obtain ⟨M₁, inst₁, hT₁, a₁, ha₁_iff⟩ := p.exists_model_realize
    obtain ⟨M₂, inst₂, hT₂, a₂, ha₂_iff⟩ := q.exists_model_realize
    let _ := inst₁; let _ := inst₂
    have hex_le : ∀ {Δ : List S} (ψ : L.MSFormula (BVar Δ)), ψ.IsExistential →
        ∀ v : (∀ s, BVar Δ s → β s),
          ψ.Realize (M := M₁) (fun s u ↦ a₁ s (v s u)) →
          ψ.Realize (M := M₂) (fun s u ↦ a₂ s (v s u)) := by
      intro Δ ψ hψ v h₁
      let ε_β : L[[β]].MSSentence :=
        MSSentence.constantsVarsEquiv.symm (ψ.relabelFree fun ⦃s⦄ u ↦ v s u)
      have hε_ex : ε_β.IsExistential := by
        dsimp only [ε_β]; rw [MSSentence.constantsVarsEquiv_symm_apply]
        exact ((hψ.mapVars _).mapVars _).varsToConstants
      have hε_p : ε_β ∈ p := by
        rw [ha₁_iff,
          ← MSSentence.realize_constantsVarsEquiv (L := L) a₁ ε_β,
          _root_.Equiv.apply_symm_apply]
        exact MSBoundedFormula.realize_relabelFree.mpr h₁
      have hε_q := hpq ε_β hε_ex hε_p
      rwa [ha₂_iff,
        ← MSSentence.realize_constantsVarsEquiv (L := L) a₂ ε_β,
        _root_.Equiv.apply_symm_apply, MSFormula.realize_iff,
        MSBoundedFormula.realize_relabelFree] at hε_q
    obtain ⟨N₂, instN₂, j, g, hcomm⟩ :=
      exists_embedding_into_elementary_extension_of_existential_le.{u, v, w, w} M₂ M₁ a₂ a₁ hex_le
    let _ := instN₂
    have hTN₂ : N₂ ⊨ T := fun ξ hξ ↦ (j.map_sentence ξ).mp (hT₂ ξ hξ)
    have hφ_M₁ : φ₀.shiftBoundedToFree.Realize (M := M₁) a₁ := by
      rw [ha₁_iff,
        ← MSSentence.realize_constantsVarsEquiv (L := L) a₁ σ₀,
        _root_.Equiv.apply_symm_apply] at hσ₀p
      exact hσ₀p
    obtain ⟨Δ_u, h_u, ψ_u, hψ_u_U, hφ_eq_u⟩ :=
      hφ₀_U.shiftBoundedToFree.exists_bvar_relabelFree
    have hψ_u_M₁ : MSFormula.Realize (M := M₁) ψ_u (fun r u ↦ a₁ r (@h_u r u)) := by
      rwa [MSFormula.realize_iff, hφ_eq_u, MSBoundedFormula.realize_relabelFree] at hφ_M₁
    obtain ⟨θ_not, hθ_not_E, hθ_not_iff⟩ :=
      MSBoundedFormula.IsUniversal.exists_isExistential_not.{u, v, w, max u v w, w} hψ_u_U
    have hψ_u_N₂ : MSFormula.Realize (M := N₂) ψ_u (fun r u ↦ g r (a₁ r (@h_u r u))) := by
      by_contra hnN₂
      have hθ_N₂ : MSFormula.Realize (M := N₂) θ_not (fun r u ↦ g r (a₁ r (@h_u r u))) :=
        (hθ_not_iff N₂ _ BVar.elimNil).mpr hnN₂
      have hθ_M₁ := hrefl M₁ N₂ hT₁ hTN₂ g θ_not hθ_not_E (fun r u ↦ a₁ r (@h_u r u)) hθ_N₂
      exact ((hθ_not_iff M₁ _ BVar.elimNil).mp hθ_M₁) hψ_u_M₁
    have hψ_u_j : MSFormula.Realize (M := N₂) ψ_u (fun r u ↦ j r (a₂ r (@h_u r u))) := by
      refine Eq.mp (congrArg (MSFormula.Realize ψ_u) ?_) hψ_u_N₂
      funext r u; exact hcomm r (@h_u r u)
    have hψ_u_M₂ : MSFormula.Realize (M := M₂) ψ_u (fun r u ↦ a₂ r (@h_u r u)) :=
      (j.map_formula ψ_u (fun r u ↦ a₂ r (@h_u r u))).mp hψ_u_j
    refine (ha₂_iff σ₀).mpr ?_
    rw [← MSSentence.realize_constantsVarsEquiv (L := L) a₂ σ₀,
      _root_.Equiv.apply_symm_apply]
    rwa [MSFormula.realize_iff, hφ_eq_u, MSBoundedFormula.realize_relabelFree]
  obtain ⟨δ, hδ_E, hiff_δ⟩ := hex_E
  let ψ₀ : L.MSBoundedFormula (BVar Δ_f) Γ :=
    MSBoundedFormula.unshiftFreeToBounded (MSSentence.constantsVarsEquiv δ)
  have hψ₀_E : ψ₀.IsExistential :=
    (hδ_E.constantsVarsEquiv.mapVars _).unshiftFreeToBounded
  refine ⟨ψ₀.relabelFree g_f, hψ₀_E.mapVars _, fun M₀ inst₀ hM₀ v xs ↦ ?_⟩
  let _ := inst₀
  rw [MSBoundedFormula.realize_iff, MSBoundedFormula.realize_relabelFree,
    MSBoundedFormula.realize_relabelFree]
  let params : ∀ s, β s → M₀ s := fun s ↦ Sum.elim (fun u ↦ v s (@g_f s u)) (@xs s)
  let instβ : L[[β]].MSStructure M₀ := MSStructure.withConstants (L := L) params
  have _ : (L.lhomWithConstants β).IsExpansionOn M₀ := LHom.isExpansionOn_withConstants params
  have hT_β : @MSTheory.Models S L[[β]] M₀ instβ ((L.lhomWithConstants β).onTheory T) := by
    let _ := instβ
    exact ((L.lhomWithConstants β).models_onTheory T).mpr hM₀
  let _ := instβ
  have hr := MSTheory.ModelsBoundedFormula.realize hiff_δ
    M₀ hT_β (fun _ e ↦ e.elim) BVar.elimNil
  rw [MSBoundedFormula.realize_iff] at hr
  have hlhs : @MSSentence.Realize S L[[β]] M₀ instβ σ₀ ↔
      φ₀.Realize (fun s u ↦ v s (@g_f s u)) xs := by
    rw [← @MSSentence.realize_constantsVarsEquiv S L β M₀ inst₀ params σ₀,
      _root_.Equiv.apply_symm_apply]
    exact MSBoundedFormula.realize_shiftBoundedToFree φ₀ (fun s u ↦ v s (@g_f s u)) xs
  have hrhs : @MSSentence.Realize S L[[β]] M₀ instβ δ ↔
      ψ₀.Realize (fun s u ↦ v s (@g_f s u)) xs := by
    rw [← @MSSentence.realize_constantsVarsEquiv S L β M₀ inst₀ params δ]
    exact (MSBoundedFormula.realize_unshiftFreeToBounded (MSSentence.constantsVarsEquiv δ)
      (fun s u ↦ v s (@g_f s u)) xs).symm
  exact hlhs.symm.trans (hr.trans hrhs)

/-- **Robinson's Test for Multi-Sorted Model Completeness**: for any multi-sorted theory
`T : L.MSTheory`, the following are equivalent:
1. `T` is model-complete (`T.IsModelComplete`);
2. every `L`-embedding `f : M ↪[L] N` between models of `T` in `Type (max u v w)` reflects
   existential formulas (`ψ.Realize (f ∘ v) → ψ.Realize v` for `ψ.IsExistential`);
3. every bounded formula `φ : L.MSBoundedFormula α Γ` (with `α : S → Type w`) is `T`-equivalent to
   an existential bounded formula;
4. every bounded formula `φ : L.MSBoundedFormula α Γ` (with `α : S → Type w`) is `T`-equivalent to
   a universal bounded formula. -/
theorem MSTheory.isModelComplete_tfae (T : L.MSTheory) :
    List.TFAE
      [T.IsModelComplete,
       ∀ (M N : S → Type (max u v w)) [L.MSStructure M] [L.MSStructure N],
         M ⊨ T → N ⊨ T → ∀ (f : M ↪[L] N) {Δ : List S} (ψ : L.MSFormula (BVar Δ)),
           ψ.IsExistential → ∀ v : (∀ s, BVar Δ s → M s),
             ψ.Realize (fun s u ↦ f s (v s u)) → ψ.Realize v,
       ∀ (α : S → Type w) (Γ : List S) (φ : L.MSBoundedFormula α Γ),
         ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsExistential ∧ T.IffBoundedFormula φ ψ,
       ∀ (α : S → Type w) (Γ : List S) (φ : L.MSBoundedFormula α Γ),
         ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsUniversal ∧ T.IffBoundedFormula φ ψ] := by
  tfae_have 1 → 2 := fun hMC M N _ _ hM hN f _ ψ _ v h ↦ (hMC M N hM hN f ψ v).mp h
  tfae_have 2 → 4 := by
    intro hrefl α Γ φ
    induction φ with
    | falsum => exact ⟨⊥, .bot, T.iffBoundedFormula_iff.mpr fun _ inst₀ _ _ _ ↦ by
        let _ := inst₀; exact MSBoundedFormula.realize_iff.mpr Iff.rfl⟩
    | equal t₁ t₂ =>
      exact ⟨.equal t₁ t₂, .of_isQF (MSBoundedFormula.isAtomic_equal t₁ t₂).isQF,
        MSTheory.IffBoundedFormula.refl T _⟩
    | rel R ts =>
      exact ⟨.rel R ts, .of_isQF (MSBoundedFormula.isAtomic_rel R ts).isQF,
        MSTheory.IffBoundedFormula.refl T _⟩
    | imp φ₁ φ₂ ih₁ ih₂ =>
      obtain ⟨u₁, hu₁_U, hiff₁⟩ := ih₁
      obtain ⟨u₂, hu₂_U, hiff₂⟩ := ih₂
      obtain ⟨e₁, he₁_E, hiff_e₁⟩ := exists_isExistential_iff_of_isUniversal hrefl hu₁_U
      obtain ⟨nu₁, hnu₁_U, hnot_e₁⟩ :=
        MSBoundedFormula.IsExistential.exists_isUniversal_not.{u, v, w, max u v w, w} he₁_E
      refine ⟨nu₁ ⊔ u₂, .sup hnu₁_U hu₂_U, fun M₀ inst₀ hM₀ v xs ↦ ?_⟩
      let _ := inst₀
      have h₁ := MSBoundedFormula.realize_iff.mp (hiff₁ M₀ hM₀ v xs)
      have h₂ := MSBoundedFormula.realize_iff.mp (hiff₂ M₀ hM₀ v xs)
      have he := MSBoundedFormula.realize_iff.mp (hiff_e₁ M₀ hM₀ v xs)
      have hne := hnot_e₁ M₀ v xs
      rw [MSBoundedFormula.realize_iff, MSBoundedFormula.realize_imp,
        MSBoundedFormula.realize_sup, hne, ← he, ← h₁, ← h₂, imp_iff_not_or]
    | all s θ ih =>
      obtain ⟨u, hu_U, hiff⟩ := ih
      refine ⟨u.all s, .all s hu_U, fun M₀ inst₀ hM₀ v xs ↦ ?_⟩
      let _ := inst₀
      rw [MSBoundedFormula.realize_iff, MSBoundedFormula.realize_all, MSBoundedFormula.realize_all]
      exact forall_congr' fun a ↦
        MSBoundedFormula.realize_iff.mp (hiff M₀ hM₀ v (BVar.cons a xs))
  tfae_have 4 → 3 := by
    intro hU α Γ φ
    obtain ⟨u, hu_U, hiff_not⟩ := hU α Γ (∼φ)
    obtain ⟨ψ, hψ_E, hψ_not_u⟩ :=
      MSBoundedFormula.IsUniversal.exists_isExistential_not.{u, v, w, max u v w, w} hu_U
    refine ⟨ψ, hψ_E, fun M₀ inst₀ hM₀ v xs ↦ ?_⟩
    let _ := inst₀
    have h₁ := MSBoundedFormula.realize_iff.mp (hiff_not M₀ hM₀ v xs)
    rw [MSBoundedFormula.realize_not] at h₁
    rw [MSBoundedFormula.realize_iff, hψ_not_u M₀ v xs, ← h₁, Classical.not_not]
  tfae_have 3 → 1 := by
    intro hE M N _ _ hM hN f Δ φ v
    refine ⟨fun hN_φ ↦ ?_, fun hM_φ ↦ ?_⟩
    · obtain ⟨ψ, hψ_E, hiff_not⟩ := hE (BVar Δ) [] (∼φ)
      by_contra hnM_φ
      have hM_ψ : ψ.Realize v BVar.elimNil :=
        (MSBoundedFormula.realize_iff.mp (hiff_not M hM v BVar.elimNil)).mp hnM_φ
      have hN_ψ := f.realize_of_isExistential hψ_E v BVar.elimNil hM_ψ
      rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] at hN_ψ
      have hN_not_φ : (∼φ).Realize (fun s u ↦ f s (v s u)) BVar.elimNil :=
        (MSBoundedFormula.realize_iff.mp
          (hiff_not N hN (fun s u ↦ f s (v s u)) BVar.elimNil)).mpr hN_ψ
      exact hN_not_φ hN_φ
    · obtain ⟨ψ, hψ_E, hiff⟩ := hE (BVar Δ) [] φ
      have hM_ψ : ψ.Realize v BVar.elimNil :=
        (MSBoundedFormula.realize_iff.mp (hiff M hM v BVar.elimNil)).mp hM_φ
      have hN_ψ := f.realize_of_isExistential hψ_E v BVar.elimNil hM_ψ
      rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] at hN_ψ
      exact (MSBoundedFormula.realize_iff.mp
        (hiff N hN (fun s u ↦ f s (v s u)) BVar.elimNil)).mpr hN_ψ
  tfae_finish

/-- **Universe-Polymorphic Existential Reduction for Model-Complete Theories**: if `T` is
model-complete, then every bounded formula `φ : L.MSBoundedFormula α Γ` over an arbitrary variable
family `α : S → Type z₁` is `T`-equivalent to an existential bounded formula. -/
theorem MSTheory.IsModelComplete.exists_isExistential {T : L.MSTheory} (hMC : T.IsModelComplete)
    {α : S → Type z₁} {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsExistential ∧ T.IffBoundedFormula φ ψ := by
  obtain ⟨Δ, g, φ₀, hφ₀_eq⟩ := MSBoundedFormula.exists_bvar_relabelFree φ.shiftBoundedToFree
  have h3 := ((MSTheory.isModelComplete_tfae T).out 1 3).mp hMC
  obtain ⟨ψ₀, hψ₀_E, hiff₀⟩ := h3 (BVar Δ) [] φ₀
  let ψ : L.MSBoundedFormula α Γ := MSBoundedFormula.unshiftFreeToBounded (ψ₀.relabelFree g)
  refine ⟨ψ, (hψ₀_E.mapVars _).unshiftFreeToBounded, fun M₀ inst₀ hM₀ v xs ↦ ?_⟩
  let _ := inst₀
  rw [MSBoundedFormula.realize_iff]
  have h1 := (MSBoundedFormula.realize_shiftBoundedToFree φ v xs).symm
  rw [MSFormula.realize_iff, hφ₀_eq, MSBoundedFormula.realize_relabelFree] at h1
  have h0 := MSBoundedFormula.realize_iff.mp
    (MSTheory.ModelsBoundedFormula.realize hiff₀ M₀ hM₀
      (fun s u ↦ Sum.elim (v s) (@xs s) (@g s u)) BVar.elimNil)
  have h2 := MSBoundedFormula.realize_unshiftFreeToBounded (ψ₀.relabelFree g) v xs
  rw [MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree] at h2
  exact h1.trans (h0.trans h2.symm)

/-- **Universe-Polymorphic Universal Reduction for Model-Complete Theories**: if `T` is
model-complete, then every bounded formula `φ : L.MSBoundedFormula α Γ` over an arbitrary variable
family `α : S → Type z₁` is `T`-equivalent to a universal bounded formula. -/
theorem MSTheory.IsModelComplete.exists_isUniversal {T : L.MSTheory} (hMC : T.IsModelComplete)
    {α : S → Type z₁} {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsUniversal ∧ T.IffBoundedFormula φ ψ := by
  obtain ⟨e, he_E, hiff_not⟩ := hMC.exists_isExistential (∼φ)
  obtain ⟨ψ, hψ_U, hψ_not_e⟩ :=
    MSBoundedFormula.IsExistential.exists_isUniversal_not.{u, v, w, max u v w z₁, z₁} he_E
  refine ⟨ψ, hψ_U, fun M₀ inst₀ hM₀ v xs ↦ ?_⟩
  let _ := inst₀
  have h₁ := MSBoundedFormula.realize_iff.mp (hiff_not M₀ hM₀ v xs)
  rw [MSBoundedFormula.realize_not] at h₁
  rw [MSBoundedFormula.realize_iff, hψ_not_e M₀ v xs, ← h₁, Classical.not_not]

/-- Every model-complete multi-sorted theory is inductive ($\forall\exists$-axiomatizable). -/
theorem MSTheory.IsModelComplete.isInductive {T : L.MSTheory} (hMC : T.IsModelComplete) :
    T.IsInductive := by
  rw [MSTheory.isInductive_iff_isDirectedColimitClosed]
  intro ι _ _ _ G _ f hf hG
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have helem : ∀ i j (hij : i ≤ j) {Δ : List S} (φ : L.MSFormula (BVar Δ))
      (v : ∀ s, BVar Δ s → G i s),
      φ.Realize (fun s u ↦ f i j hij s (v s u)) ↔ φ.Realize v :=
    fun i j hij _ φ v ↦ hMC (G i) (G j) (hG i) (hG j) (f i j hij) φ v
  let g₀ := MSDirectLimit.ofElementary hf helem i₀
  exact fun φ hφ ↦ (g₀.map_sentence φ).mp (hG i₀ φ hφ)

private abbrev twoConstLangMC (S : Type w) : MSLanguage.{u, v, w} S :=
  (MSLanguage.empty.{u, v, w} S)[[fun _ : S ↦ Bool]]

@[instance_reducible] private def instTwoConstBoolMC (S : Type w) :
    (twoConstLangMC.{u, v, w} S).MSStructure (fun _ ↦ ULift.{max u v w} Bool) :=
  @MSStructure.withConstants S (MSLanguage.empty.{u, v, w} S) (fun _ ↦ ULift.{max u v w} Bool)
    ⟨fun f _ ↦ f.elim, fun r ↦ r.elim⟩ _ (fun _ b ↦ ULift.up b)

private def twoConstTermMC {S : Type w} {α : S → Type w} (s : S) (b : Bool) :
    (twoConstLangMC.{u, v, w} S).MSTerm α s :=
  .func (n := 0) (σ := Fin.elim0) (con (s := s) b) (fun i ↦ i.elim0)

private lemma realize_twoConstTermMC {S : Type w} {M : S → Type (max u v w)}
    [(twoConstLangMC.{u, v, w} S).MSStructure M] {α : S → Type w}
    (v : ∀ t, α t → M t) (s : S) (b : Bool) :
    (twoConstTermMC s b).realize v =
      MSStructure.funMap (L := twoConstLangMC.{u, v, w} S)
        (con (s := s) b) (fun i ↦ i.elim0) :=
  congrArg (MSStructure.funMap (L := twoConstLangMC.{u, v, w} S) (con (s := s) b))
    (funext fun i ↦ i.elim0)

private def twoConstTheoryMC (S : Type w) : (twoConstLangMC.{u, v, w} S).MSTheory :=
  { φ | ∃ s : S,
      φ = ∼(.equal (twoConstTermMC s false) (twoConstTermMC s true)) ∨
      φ = MSBoundedFormula.all s
        ((.equal (.var (Sum.inr .zero)) (twoConstTermMC s false)) ⊔
          (.equal (.var (Sum.inr .zero)) (twoConstTermMC s true))) }

@[instance_reducible] private def instBinRelBoolEmptyMC (S : Type w) :
    (binaryRelLang.{u, v, w} S).MSStructure (fun _ ↦ ULift.{max u v w} Bool) where
  funMap f _ := f.elim
  relMap _ := ∅

@[instance_reducible] private def instBinRelNatTwoMC (S : Type w) :
    (binaryRelLang.{u, v, w} S).MSStructure (fun _ ↦ ULift.{max u v w} ℕ) where
  funMap f _ := f.elim
  relMap {m _} _ :=
    { xs | if hm : m = 2 then (xs (hm ▸ 0)).down = 2 ∧ (xs (hm ▸ 1)).down = 2 else False }

attribute [local instance] instTwoConstBoolMC in
private lemma models_twoConstTheoryMC (S : Type w) :
    (fun _ : S ↦ ULift.{max u v w} Bool) ⊨ twoConstTheoryMC.{u, v, w} S := by
  rintro _ ⟨s, rfl | rfl⟩
  · exact fun h ↦ Bool.false_ne_true (ULift.up.inj h)
  · rintro ⟨false | true⟩
    · exact MSBoundedFormula.realize_sup.mpr (Or.inl rfl)
    · exact MSBoundedFormula.realize_sup.mpr (Or.inr rfl)

attribute [local instance] instTwoConstBoolMC in
/-- Positive witness for `MSTheory.IsModelComplete` on a satisfiable theory over nontrivial sort
and structure carriers: the theory of two distinct named constants exhausting every sort over
`ULift ℕ` is satisfiable on `ULift Bool` and model-complete. -/
theorem MSTheory.exists_isModelComplete :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : @MSTheory.Models S L M inst T),
      T.IsModelComplete := by
  let S₀ := ULift.{w} ℕ
  let L₀ := twoConstLangMC.{u, v, w} S₀
  let T₀ := twoConstTheoryMC.{u, v, w} S₀
  refine ⟨S₀, nontrivial_ulift_nat, L₀, T₀, _, fun _ ↦ nontrivial_ulift_bool,
    instTwoConstBoolMC S₀, models_twoConstTheoryMC S₀, ?_⟩
  intro M N _ _ hM hN f Δ φ v
  have hsurjf : ∀ s, Function.Surjective (f s) := fun s z ↦ by
    have hz := hN _ ⟨s, Or.inr rfl⟩ z
    rw [MSBoundedFormula.realize_sup] at hz
    rcases hz with h₀ | h₁
    · refine ⟨MSStructure.funMap (L := L₀) (M := M) (con (s := s) false) (fun i ↦ i.elim0), ?_⟩
      exact (f.map_fun (con (s := s) false) (fun i ↦ i.elim0)).trans
        ((congrArg (MSStructure.funMap (L := L₀) (con (s := s) false))
          (funext fun i ↦ i.elim0)).trans (h₀.trans (realize_twoConstTermMC _ s false)).symm)
    · refine ⟨MSStructure.funMap (L := L₀) (M := M) (con (s := s) true) (fun i ↦ i.elim0), ?_⟩
      exact (f.map_fun (con (s := s) true) (fun i ↦ i.elim0)).trans
        ((congrArg (MSStructure.funMap (L := L₀) (con (s := s) true))
          (funext fun i ↦ i.elim0)).trans (h₁.trans (realize_twoConstTermMC _ s true)).symm)
  let ef : M ≃[L₀] N :=
    { toEquiv := fun s ↦ _root_.Equiv.ofBijective (f s) ⟨f.injective s, hsurjf s⟩
      map_fun' := f.map_fun'
      map_rel' := f.map_rel' }
  have he := ef.realize_boundedFormula φ v BVar.elimNil
  rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ ef s (BVar.elimNil u))] at he
  exact he

attribute [local instance] instTwoConstBoolMC in
/-- Positive witness for `MSTheory.IffBoundedFormula` with distinct formulas `φ ≠ ψ` on a
satisfiable theory over nontrivial sort and structure carriers. -/
theorem MSTheory.exists_iffBoundedFormula :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : @MSTheory.Models S L M inst T)
      (φ ψ : L.MSSentence) (_ : φ ≠ ψ),
      T.IffBoundedFormula φ ψ := by
  let S₀ := ULift.{w} ℕ
  let s₀ : S₀ := ULift.up 0
  let L₀ := twoConstLangMC.{u, v, w} S₀
  let T₀ := twoConstTheoryMC.{u, v, w} S₀
  let φ₀ : L₀.MSSentence := ⊤
  let ψ₀ : L₀.MSSentence := MSBoundedFormula.all s₀
    ((.equal (.var (Sum.inr .zero)) (twoConstTermMC s₀ false)) ⊔
      (.equal (.var (Sum.inr .zero)) (twoConstTermMC s₀ true)))
  have hne : φ₀ ≠ ψ₀ := fun h ↦ by
    have hq : φ₀.IsQF := MSBoundedFormula.isQFBool_top
    rw [h] at hq
    exact MSBoundedFormula.not_all_isQF s₀ _ hq
  refine ⟨S₀, nontrivial_ulift_nat, L₀, T₀, _, fun _ ↦ nontrivial_ulift_bool,
    instTwoConstBoolMC S₀, models_twoConstTheoryMC S₀, φ₀, ψ₀, hne,
    fun K instK hK v xs ↦ ?_⟩
  let _ := instK
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ e.elim
  rw [hv, BVar.eq_elimNil xs, MSBoundedFormula.realize_iff]
  exact ⟨fun _ ↦ hK ψ₀ ⟨s₀, Or.inr rfl⟩, fun _ ↦ not_false⟩

attribute [local instance] instTwoConstBoolMC in
/-- Negative witness for `MSTheory.IffBoundedFormula` on a satisfiable theory over nontrivial sort
and structure carriers. -/
theorem MSTheory.exists_not_iffBoundedFormula :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : @MSTheory.Models S L M inst T)
      (φ ψ : L.MSSentence),
      ¬ T.IffBoundedFormula φ ψ := by
  let S₀ := ULift.{w} ℕ
  refine ⟨S₀, nontrivial_ulift_nat, twoConstLangMC S₀, twoConstTheoryMC S₀,
    _, fun _ ↦ nontrivial_ulift_bool, instTwoConstBoolMC S₀, models_twoConstTheoryMC S₀,
    ⊤, ⊥, fun hiff ↦ ?_⟩
  have hr := MSBoundedFormula.realize_iff.mp
    (hiff _ (models_twoConstTheoryMC S₀) (fun _ ↦ Empty.elim) BVar.elimNil)
  exact hr.mp not_false

attribute [local instance] instTwoConstBoolMC in
/-- Positive witness for `MSTheory.SemanticallyEquivalent` with distinct satisfiable theories
`T₁ ≠ T₂` over nontrivial sort and structure carriers. -/
theorem MSTheory.exists_semanticallyEquivalent :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T₁ T₂ : L.MSTheory) (_ : T₁ ≠ T₂)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : @MSTheory.Models S L M inst T₁),
      T₁.SemanticallyEquivalent T₂ := by
  let S₀ := ULift.{w} ℕ
  let s₀ : S₀ := ULift.up 0
  let L₀ := twoConstLangMC.{u, v, w} S₀
  let T₁ := twoConstTheoryMC.{u, v, w} S₀
  let σ_extra : L₀.MSSentence :=
    .equal (twoConstTermMC s₀ false) (twoConstTermMC s₀ false)
  let T₂ : L₀.MSTheory := insert σ_extra T₁
  have hnot_mem : σ_extra ∉ T₁ := by
    rintro ⟨s, h | h⟩
    · have hat : σ_extra.IsAtomic := MSBoundedFormula.isAtomic_equal _ _
      rw [h] at hat
      rcases hat with ⟨_, _, _, h'⟩ | ⟨_, _, _, _, h'⟩ <;> cases h'
    · have hq : σ_extra.IsQF := (MSBoundedFormula.isAtomic_equal _ _).isQF
      rw [h] at hq
      exact MSBoundedFormula.not_all_isQF s _ hq
  have hne : T₁ ≠ T₂ := fun heq ↦ hnot_mem (heq ▸ Set.mem_insert σ_extra T₁)
  refine ⟨S₀, nontrivial_ulift_nat, L₀, T₁, T₂, hne, _, fun _ ↦ nontrivial_ulift_bool,
    instTwoConstBoolMC S₀, models_twoConstTheoryMC S₀,
    fun K _ ↦ ⟨fun hK φ hφ ↦ ?_, fun hK φ hφ ↦ hK φ (Set.mem_insert_of_mem _ hφ)⟩⟩
  rcases Set.mem_insert_iff.mp hφ with rfl | hin
  · rfl
  · exact hK φ hin

attribute [local instance] instTwoConstBoolMC in
/-- Negative witness for `MSTheory.SemanticallyEquivalent` over nontrivial sort and structure
carriers. -/
theorem MSTheory.exists_not_semanticallyEquivalent :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T₁ T₂ : L.MSTheory), ¬ T₁.SemanticallyEquivalent T₂ := by
  let S₀ := ULift.{w} ℕ
  exact ⟨S₀, nontrivial_ulift_nat, twoConstLangMC S₀, twoConstTheoryMC S₀, {⊥},
    fun heq ↦ (heq _).mp (models_twoConstTheoryMC S₀) ⊥ rfl⟩

attribute [local instance] instBinRelBoolEmptyMC instBinRelNatTwoMC in
/-- Shared counterexample on nontrivial sort and structure carriers: over `binaryRelLang (ULift ℕ)`,
`(ULift Bool, ∅)` embeds into `(ULift ℕ, {(2, 2)})` without reflecting the existential sentence
`∃ x : s₀, R(x, x)`. -/
theorem exists_embedding_not_reflect_isExistential :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M₁ M₂ : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M₁ s)) (_ : ∀ s, Nontrivial (M₂ s))
      (inst₁ : L.MSStructure M₁) (inst₂ : L.MSStructure M₂)
      (emb : @Embedding S L M₁ M₂ inst₁ inst₂)
      (φ : L.MSFormula (BVar [])),
      φ.IsExistential ∧
      @MSFormula.Realize S L M₂ inst₂ _ φ (fun s u ↦ emb s (nomatch u)) ∧
      ¬ @MSFormula.Realize S L M₁ inst₁ _ φ (fun _ u ↦ nomatch u) := by
  let S₀ := ULift.{w} ℕ
  let s₀ : S₀ := ULift.up 0
  let L₀ := binaryRelLang.{u, v, w} S₀
  let R₀ : L₀.Relations 2 (fun _ ↦ s₀) := ULift.up (PLift.up rfl)
  let M₁ : S₀ → Type (max u v w) := fun _ ↦ ULift.{max u v w} Bool
  let M₂ : S₀ → Type (max u v w) := fun _ ↦ ULift.{max u v w} ℕ
  have hntM₁ : ∀ s : S₀, Nontrivial (M₁ s) := fun _ ↦
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ Bool.false_ne_true (ULift.up.inj h)⟩⟩
  let emb : M₁ ↪[L₀] M₂ :=
    { toEmbedding := fun _ ↦
        ⟨fun b ↦ ULift.up b.down.toNat,
          fun b₁ b₂ h ↦ by
            rcases b₁ with ⟨false | true⟩ <;> rcases b₂ with ⟨false | true⟩
            · rfl
            · cases ULift.up.inj h
            · cases ULift.up.inj h
            · rfl⟩
      map_fun' := fun f _ ↦ f.elim
      map_rel' := fun {m _} _ xs ↦ by
        dsimp only [MSStructure.relMap, instBinRelBoolEmptyMC, instBinRelNatTwoMC]
        rw [Set.mem_ofPred]
        split_ifs with hm
        · subst hm
          refine ⟨fun ⟨h0, _⟩ ↦ ?_, False.elim⟩
          have h0' : (xs 0).down.toNat = 2 := h0
          cases hd : (xs 0).down <;> rw [hd] at h0' <;> exact absurd h0' (by decide)
        · exact ⟨False.elim, False.elim⟩ }
  let φ_diag : L₀.MSFormula (BVar []) :=
    MSBoundedFormula.ex s₀ <|
      .rel R₀ (Fin.cases (.var (Sum.inr .zero)) (Fin.cases (.var (Sum.inr .zero)) fun i ↦ i.elim0))
  have hφ_E : φ_diag.IsExistential :=
    .ex s₀ (.of_isQF (MSBoundedFormula.isAtomic_rel R₀ _).isQF)
  have h₂ : φ_diag.Realize (M := M₂) (fun s u ↦ emb s (nomatch u)) := by
    rw [MSFormula.realize_iff]; dsimp only [φ_diag]
    rw [MSBoundedFormula.realize_ex]; refine ⟨ULift.up 2, ?_⟩
    rw [MSBoundedFormula.realize_rel]
    dsimp only [MSStructure.relMap, instBinRelNatTwoMC]; rw [Set.mem_ofPred]
    exact ⟨rfl, rfl⟩
  have hn₁ : ¬ φ_diag.Realize (M := M₁) (fun _ u ↦ nomatch u) := by
    intro h₁
    rw [MSFormula.realize_iff] at h₁; dsimp only [φ_diag] at h₁
    rw [MSBoundedFormula.realize_ex] at h₁; obtain ⟨_, hb⟩ := h₁
    rw [MSBoundedFormula.realize_rel] at hb; exact hb
  exact ⟨S₀, nontrivial_ulift_nat, L₀, M₁, M₂, hntM₁, fun _ ↦ nontrivial_ulift_nat,
    instBinRelBoolEmptyMC S₀, instBinRelNatTwoMC S₀, emb, φ_diag, hφ_E, h₂, hn₁⟩

/-- Negative witness: the empty theory over `binaryRelLang (ULift ℕ)` is not model-complete. -/
theorem MSTheory.exists_not_isModelComplete :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory),
      ¬ T.IsModelComplete := by
  obtain ⟨S₀, hS₀, L₀, M₁, M₂, _, _, inst₁, inst₂, emb, φ, _, h₂, hn₁⟩ :=
    exists_embedding_not_reflect_isExistential.{u, v, w}
  let _ := inst₁; let _ := inst₂
  refine ⟨S₀, hS₀, L₀, ∅, fun hMC ↦ hn₁ ?_⟩
  exact (hMC M₁ M₂ (fun _ h ↦ False.elim h) (fun _ h ↦ False.elim h)
    emb φ (fun _ u ↦ nomatch u)).mp h₂

end FirstOrder.MSLanguage

end ModelCompleteness
