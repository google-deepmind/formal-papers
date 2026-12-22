module

public import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation
public import PaperLib.ModelTheory.MultiSorted.ModelCompleteness

/-!
# Multi-Sorted Substructure Completeness and Quantifier Elimination

This module formalizes substructure completeness (`MSTheory.IsSubstructureComplete`) and quantifier
elimination (`MSTheory.HasQuantifierElimination`) for multi-sorted first-order theories over an
arbitrary sort type `S : Type w` (allowing empty sort carriers unconditionally), proves that both
imply model completeness (`MSTheory.HasQuantifierElimination.isModelComplete`,
`MSTheory.IsSubstructureComplete.isModelComplete`), establishes their equivalence
(`MSTheory.hasQuantifierElimination_iff_isSubstructureComplete`), lifts both properties to arbitrary
variable and carrier universes (`MSTheory.HasQuantifierElimination.exists_isQF`,
`MSTheory.IsSubstructureComplete.isPartialElementary`), and exhibits positive and negative witnesses
over nontrivial sort and structure carriers.

## Main declarations

- `FirstOrder.MSLanguage.MSTheory.IsSubstructureComplete`,
  `FirstOrder.MSLanguage.MSTheory.IsSubstructureComplete.isPartialElementary`: substructure
  completeness and its universe-polymorphic lift to arbitrary carrier universes.
- `FirstOrder.MSLanguage.MSTheory.HasQuantifierElimination`,
  `FirstOrder.MSLanguage.MSTheory.HasQuantifierElimination.exists_isQF`: quantifier elimination and
  its universe-polymorphic lift to arbitrary variable families.
- `FirstOrder.MSLanguage.MSTheory.HasQuantifierElimination.isModelComplete`,
  `FirstOrder.MSLanguage.MSTheory.IsSubstructureComplete.isModelComplete`,
  `FirstOrder.MSLanguage.MSTheory.hasQuantifierElimination_iff_isSubstructureComplete`:
  the substructure-completeness criterion for multi-sorted quantifier elimination and its bridges
  to model completeness.
- `FirstOrder.MSLanguage.MSTheory.hasQuantifierElimination_singleton_bot`,
  `FirstOrder.MSLanguage.MSTheory.exists_satisfiable_hasQuantifierElimination`,
  `FirstOrder.MSLanguage.MSTheory.exists_satisfiable_isSubstructureComplete`,
  `FirstOrder.MSLanguage.MSTheory.exists_not_hasQuantifierElimination`,
  `FirstOrder.MSLanguage.MSTheory.exists_not_isSubstructureComplete`: positive and negative
  witnesses.
-/

@[expose] public section

section QuantifierElimination

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ w₂ z₁

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- A multi-sorted theory `T : L.MSTheory` is *substructure-complete* (`IsSubstructureComplete`)
when for every model `M` of `T`, every substructure `A : L.Substructure M`, and every `L`-embedding
`f : A.Carrier ↪[L] N` into a model `N` of `T` (in `Type (max u v w)`), `f` is partial elementary
from `A.carrier` in `M` into `N`. -/
def MSTheory.IsSubstructureComplete (T : L.MSTheory) : Prop :=
  ∀ (M N : S → Type (max u v w)) [L.MSStructure M] [L.MSStructure N],
    M ⊨ T → N ⊨ T → ∀ (A : L.Substructure M) (f : A.Carrier ↪[L] N),
      IsPartialElementary L (A := A.carrier) f

/-- Definitional unfolding of `MSTheory.IsSubstructureComplete`. -/
lemma MSTheory.isSubstructureComplete_def (T : L.MSTheory) :
    T.IsSubstructureComplete =
      ∀ (M N : S → Type (max u v w)) [L.MSStructure M] [L.MSStructure N],
        M ⊨ T → N ⊨ T → ∀ (A : L.Substructure M) (f : A.Carrier ↪[L] N),
          IsPartialElementary L (A := A.carrier) f := rfl

/-- Characterization of `MSTheory.IsSubstructureComplete` as partial elementarity of embeddings
from substructures of models of `T` into models of `T` in `Type (max u v w)`. -/
@[grind =] lemma MSTheory.isSubstructureComplete_iff {T : L.MSTheory} :
    T.IsSubstructureComplete ↔
      ∀ (M N : S → Type (max u v w)) [L.MSStructure M] [L.MSStructure N],
        M ⊨ T → N ⊨ T → ∀ (A : L.Substructure M) (f : A.Carrier ↪[L] N),
          IsPartialElementary L (A := A.carrier) f := Iff.rfl

/-- Invariance of `MSTheory.IsSubstructureComplete` under semantic equivalence of theories. -/
theorem MSTheory.SemanticallyEquivalent.isSubstructureComplete_iff {T₁ T₂ : L.MSTheory}
    (heq : T₁.SemanticallyEquivalent T₂) :
    T₁.IsSubstructureComplete ↔ T₂.IsSubstructureComplete := by
  simp only [MSTheory.isSubstructureComplete_iff]
  exact ⟨fun h M N _ _ hM hN ↦
      h M N ((heq.models_iff M).mpr hM) ((heq.models_iff N).mpr hN),
    fun h M N _ _ hM hN ↦
      h M N ((heq.models_iff M).mp hM) ((heq.models_iff N).mp hN)⟩

/-- A multi-sorted theory `T : L.MSTheory` admits *quantifier elimination*
(`HasQuantifierElimination`) if every bounded formula `φ : L.MSBoundedFormula α Γ` (over
`α : S → Type w`) is `T`-equivalent to a quantifier-free bounded formula `ψ`. -/
def MSTheory.HasQuantifierElimination (T : L.MSTheory) : Prop :=
  ∀ (α : S → Type w) (Γ : List S) (φ : L.MSBoundedFormula α Γ),
    ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsQF ∧ T.IffBoundedFormula φ ψ

/-- Definitional unfolding of `MSTheory.HasQuantifierElimination`. -/
lemma MSTheory.hasQuantifierElimination_def (T : L.MSTheory) :
    T.HasQuantifierElimination =
      ∀ (α : S → Type w) (Γ : List S) (φ : L.MSBoundedFormula α Γ),
        ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsQF ∧ T.IffBoundedFormula φ ψ := rfl

/-- Characterization of `MSTheory.HasQuantifierElimination` as `T`-equivalence of every bounded
formula over `α : S → Type w` to a quantifier-free bounded formula. -/
@[grind =] lemma MSTheory.hasQuantifierElimination_iff {T : L.MSTheory} :
    T.HasQuantifierElimination ↔
      ∀ (α : S → Type w) (Γ : List S) (φ : L.MSBoundedFormula α Γ),
        ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsQF ∧ T.IffBoundedFormula φ ψ := Iff.rfl

/-- Invariance of `MSTheory.HasQuantifierElimination` under semantic equivalence of theories. -/
theorem MSTheory.SemanticallyEquivalent.hasQuantifierElimination_iff {T₁ T₂ : L.MSTheory}
    (heq : T₁.SemanticallyEquivalent T₂) :
    T₁.HasQuantifierElimination ↔ T₂.HasQuantifierElimination := by
  simp only [MSTheory.hasQuantifierElimination_iff, MSTheory.iffBoundedFormula_iff]
  refine ⟨fun h α Γ φ ↦ ?_, fun h α Γ φ ↦ ?_⟩
  · obtain ⟨ψ, hψ, hiff⟩ := h α Γ φ
    exact ⟨ψ, hψ, fun M instM hM ↦ @hiff M instM ((heq.models_iff M).mpr hM)⟩
  · obtain ⟨ψ, hψ, hiff⟩ := h α Γ φ
    exact ⟨ψ, hψ, fun M instM hM ↦ @hiff M instM ((heq.models_iff M).mp hM)⟩

/-- Every theory with quantifier elimination is model-complete. -/
theorem MSTheory.HasQuantifierElimination.isModelComplete {T : L.MSTheory}
    (hQE : T.HasQuantifierElimination) : T.IsModelComplete := by
  rw [MSTheory.isModelComplete_iff]
  intro M N _ _ hM hN f Δ φ v
  obtain ⟨ψ, hψ_qf, hiff⟩ := hQE (BVar Δ) [] φ
  have hiff' := MSTheory.iffBoundedFormula_iff.mp hiff
  have h₁ := MSBoundedFormula.realize_iff.mp (hiff' M hM v BVar.elimNil)
  have h₂ := MSBoundedFormula.realize_iff.mp (hiff' N hN (fun s u ↦ f s (v s u)) BVar.elimNil)
  have heq := f.realize_of_isQF hψ_qf v BVar.elimNil
  rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] at heq
  exact h₂.trans (heq.trans h₁.symm)

/-- Every substructure-complete theory is model-complete. -/
theorem MSTheory.IsSubstructureComplete.isModelComplete {T : L.MSTheory}
    (hSC : T.IsSubstructureComplete) : T.IsModelComplete := by
  rw [MSTheory.isModelComplete_iff]
  intro M N _ _ hM hN f Δ φ v
  let fTop : (⊤ : L.Substructure M).Carrier ↪[L] N :=
    f.comp (Substructure.topEquiv L M).toEmbedding
  exact (isPartialElementary_iff.mp (hSC M N hM hN ⊤ fTop) φ
    (fun s u ↦ (Substructure.topEquiv L M).symm s (v s u))).symm

private lemma separatedBy_qf_of_isSubstructureComplete {T : L.MSTheory}
    (hSC : T.IsSubstructureComplete) {β : S → Type w} (σ₀ : L[[β]].MSSentence) :
    T.SeparatedByOnCompleteTypes { δ : L[[β]].MSSentence | δ.IsQF } {σ₀} {σ₀} := by
  rw [MSTheory.separatedByOnCompleteTypes_iff]
  intro p q hpq hσp χ hχ
  rw [Set.mem_singleton_iff.mp hχ]
  have hσ₀p : σ₀ ∈ p := hσp rfl
  obtain ⟨M₁, inst₁, hT₁, a₁, ha₁_iff⟩ := p.exists_model_realize
  obtain ⟨M₂, inst₂, hT₂, a₂, ha₂_iff⟩ := q.exists_model_realize
  let _ := inst₁; let _ := inst₂
  have hterm_eq : ∀ {s : S} (t₁ t₂ : L.MSTerm β s),
      t₁.realize (M := M₁) a₁ = t₂.realize (M := M₁) a₁ ↔
        t₁.realize (M := M₂) a₂ = t₂.realize (M := M₂) a₂ := by
    intro s t₁ t₂
    let δ_eq : L[[β]].MSSentence :=
      MSSentence.constantsVarsEquiv.symm
        (.equal (t₁.relabel fun ⦃_⦄ x ↦ Sum.inl x) (t₂.relabel fun ⦃_⦄ x ↦ Sum.inl x))
    have hδ_qf : δ_eq.IsQF := by
      rw [← MSSentence.isQF_constantsVarsEquiv_iff, _root_.Equiv.apply_symm_apply]
      exact (MSBoundedFormula.isAtomic_equal _ _).isQF
    have h₁_iff : δ_eq ∈ p ↔ t₁.realize a₁ = t₂.realize a₁ := by
      rw [ha₁_iff, ← MSSentence.realize_constantsVarsEquiv (L := L) a₁ δ_eq,
        _root_.Equiv.apply_symm_apply]
      simp [MSFormula.realize_iff]
    have h₂_iff : δ_eq ∈ q ↔ t₁.realize a₂ = t₂.realize a₂ := by
      rw [ha₂_iff, ← MSSentence.realize_constantsVarsEquiv (L := L) a₂ δ_eq,
        _root_.Equiv.apply_symm_apply]
      simp [MSFormula.realize_iff]
    refine ⟨fun h1 ↦ h₂_iff.mp (hpq δ_eq hδ_qf (h₁_iff.mpr h1)), fun h2 ↦ ?_⟩
    by_contra hn1
    have hnp : ∼δ_eq ∈ p := (p.mem_not_iff δ_eq).mpr (mt h₁_iff.mp hn1)
    exact ((q.mem_not_iff δ_eq).mp (hpq (∼δ_eq) hδ_qf.not hnp)) (h₂_iff.mpr h2)
  let A₁ : L.Substructure M₁ := Substructure.closure L (fun s ↦ Set.range (a₁ s))
  have hA₁_mem : ∀ {s : S} (x : A₁.Carrier s),
      ∃ t : L.MSTerm β s, t.realize (M := M₁) a₁ = x.val := by
    intro s x
    have hm : x.val ∈ Set.range (MSTerm.realize (L := L) (M := M₁)
        (α := fun r ↦ ↥(Set.range (a₁ r))) (fun _ y ↦ y.val)) := by
      rw [← Substructure.carrier_closure_eq_range_term]; exact x.property
    rcases hm with ⟨t₀, ht₀⟩
    have hy_ex : ∀ {r : S} (y : ↥(Set.range (a₁ r))), ∃ b : β r, a₁ r b = y.val :=
        fun y ↦ y.property
    refine ⟨t₀.relabel fun ⦃_⦄ y ↦ Classical.choose (hy_ex y), ?_⟩
    rw [MSTerm.realize_relabel, ← ht₀]
    congr 1; funext r y; exact Classical.choose_spec (hy_ex y)
  choose tf htf using fun {s : S} (x : A₁.Carrier s) ↦ hA₁_mem x
  let fA : A₁.Carrier ↪[L] M₂ :=
    { toEmbedding := fun s ↦
        { toFun := fun x ↦ (tf x).realize a₂
          inj' := fun x y hxy ↦ Subtype.ext <| by
            rw [← htf x, ← htf y]; exact (hterm_eq (tf x) (tf y)).mpr hxy }
      map_fun' := fun {k τ s} fn xs ↦ by
        have heq₁ : (tf (MSStructure.funMap fn xs)).realize a₁ =
            (MSTerm.func fn (fun i ↦ tf (xs i))).realize a₁ := by
          rw [htf, ← A₁.subtype_apply, A₁.subtype.map_fun]; simp [htf]
        exact (hterm_eq _ _).mp heq₁
      map_rel' := fun {k τ} R xs ↦ by
        let δ_R : L[[β]].MSSentence :=
          MSSentence.constantsVarsEquiv.symm
            (.rel R (fun i ↦ (tf (xs i)).relabel fun ⦃_⦄ x ↦ Sum.inl x))
        have hδ_qf : δ_R.IsQF := by
          rw [← MSSentence.isQF_constantsVarsEquiv_iff, _root_.Equiv.apply_symm_apply]
          exact (MSBoundedFormula.isAtomic_rel _ _).isQF
        have h₁_iff : δ_R ∈ p ↔ xs ∈ MSStructure.relMap (M := A₁.Carrier) R := by
          rw [ha₁_iff, ← MSSentence.realize_constantsVarsEquiv (L := L) a₁ δ_R,
            _root_.Equiv.apply_symm_apply]
          simp only [MSFormula.realize_iff, MSBoundedFormula.realize_rel,
            MSTerm.realize_relabel, Sum.elim_inl, htf]
          exact A₁.subtype.map_rel R xs
        have h₂_iff : δ_R ∈ q ↔
            (fun i ↦ (tf (xs i)).realize a₂) ∈ MSStructure.relMap (M := M₂) R := by
          rw [ha₂_iff, ← MSSentence.realize_constantsVarsEquiv (L := L) a₂ δ_R,
            _root_.Equiv.apply_symm_apply]
          simp [MSFormula.realize_iff]
        refine ⟨fun h2 ↦ ?_, fun h1 ↦ h₂_iff.mp (hpq δ_R hδ_qf (h₁_iff.mpr h1))⟩
        by_contra hn1
        have hnp : ∼δ_R ∈ p := (p.mem_not_iff δ_R).mpr (mt h₁_iff.mp hn1)
        exact ((q.mem_not_iff δ_R).mp (hpq (∼δ_R) hδ_qf.not hnp)) (h₂_iff.mpr h2) }
  have hpe : IsPartialElementary L (A := A₁.carrier) fA := hSC M₁ M₂ hT₁ hT₂ A₁ fA
  let a₁_sub : ∀ s, β s → A₁.Carrier s := fun s b ↦ ⟨a₁ s b, Substructure.le_closure _ s ⟨b, rfl⟩⟩
  have hfA_a₁ : ∀ s (b : β s), fA s (a₁_sub s b) = a₂ s b := fun s b ↦ by
    have heq₁ : (tf (a₁_sub s b)).realize a₁ = (MSTerm.var (L := L) b).realize a₁ := by
      rw [htf (a₁_sub s b)]; rfl
    exact (hterm_eq (tf (a₁_sub s b)) (MSTerm.var b)).mp heq₁
  let φ_open : L.MSFormula β := MSSentence.constantsVarsEquiv σ₀
  have hφ_M₁ : MSBoundedFormula.Realize φ_open
      (fun s b ↦ (a₁_sub s b).val) (fun ⦃_⦄ u ↦ (BVar.elimNil u : A₁.Carrier _).val) := by
    rw [ha₁_iff, ← MSSentence.realize_constantsVarsEquiv (L := L) a₁ σ₀] at hσ₀p
    exact Eq.mp (congrArg (MSBoundedFormula.Realize φ_open _)
      (funext fun _ ↦ funext fun u ↦ by cases u)) hσ₀p
  have hφ_fA := (hpe.map_boundedFormula φ_open a₁_sub BVar.elimNil).mp hφ_M₁
  refine (ha₂_iff σ₀).mpr ?_
  rw [← MSSentence.realize_constantsVarsEquiv (L := L) a₂ σ₀, MSFormula.realize_iff]
  refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ_open) ?_ ?_) hφ_fA
  · funext s b; exact hfA_a₁ s b
  · funext s u; cases u

/-- **Substructure Completeness Criterion for Multi-Sorted Quantifier Elimination**: a multi-sorted
theory `T : L.MSTheory` admits quantifier elimination iff `T` is substructure-complete. -/
theorem MSTheory.hasQuantifierElimination_iff_isSubstructureComplete {T : L.MSTheory} :
    T.HasQuantifierElimination ↔ T.IsSubstructureComplete := by
  rw [MSTheory.hasQuantifierElimination_iff, MSTheory.isSubstructureComplete_iff]
  refine ⟨fun hQE M N _ _ hM hN A f ↦ ?_, fun hSC α Γ φ ↦ ?_⟩
  · rw [isPartialElementary_iff]
    intro Δ φ v
    obtain ⟨ψ, hψ_qf, hiff⟩ := hQE (BVar Δ) [] φ
    have hiff' := MSTheory.iffBoundedFormula_iff.mp hiff
    have h₁ := MSBoundedFormula.realize_iff.mp
      (hiff' M hM (fun s u ↦ (v s u).val) BVar.elimNil)
    have h₂ := MSBoundedFormula.realize_iff.mp
      (hiff' N hN (fun s u ↦ f s (v s u)) BVar.elimNil)
    have hA_M : ψ.Realize (M := A.Carrier) v BVar.elimNil ↔
        ψ.Realize (M := M) (fun s u ↦ (v s u).val) BVar.elimNil := by
      have heq := A.subtype.realize_of_isQF hψ_qf v BVar.elimNil
      rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ A.subtype s (BVar.elimNil u))] at heq
      exact heq.symm
    have hA_N : ψ.Realize (M := N) (fun s u ↦ f s (v s u)) BVar.elimNil ↔
        ψ.Realize (M := A.Carrier) v BVar.elimNil := by
      have heq := f.realize_of_isQF hψ_qf v BVar.elimNil
      rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] at heq
      exact heq
    exact h₁.trans (hA_M.symm.trans (hA_N.symm.trans h₂.symm))
  · let β : S → Type w := fun s ↦ α s ⊕ BVar Γ s
    let σ₀ : L[[β]].MSSentence := MSSentence.constantsVarsEquiv.symm φ.shiftBoundedToFree
    let Δ_QF : Set L[[β]].MSSentence := { δ | δ.IsQF }
    have htop_qf : (⊤ : L[[β]].MSSentence) ∈ Δ_QF :=
      MSBoundedFormula.isQF_iff.mpr MSBoundedFormula.isQFBool_top
    have hbot_qf : (⊥ : L[[β]].MSSentence) ∈ Δ_QF :=
      MSBoundedFormula.isQF_iff.mpr MSBoundedFormula.isQFBool_bot
    have hinf_qf : ∀ a ∈ Δ_QF, ∀ b ∈ Δ_QF, a ⊓ b ∈ Δ_QF := fun a ha b hb ↦ by
      simp only [Δ_QF, Set.mem_ofPred_eq, MSBoundedFormula.isQF_iff,
        MSBoundedFormula.isQFBool_inf, Bool.and_eq_true] at ha hb ⊢
      exact ⟨ha, hb⟩
    have hsup_qf : ∀ a ∈ Δ_QF, ∀ b ∈ Δ_QF, a ⊔ b ∈ Δ_QF := fun a ha b hb ↦ by
      simp only [Δ_QF, Set.mem_ofPred_eq, MSBoundedFormula.isQF_iff,
        MSBoundedFormula.isQFBool_sup, Bool.and_eq_true] at ha hb ⊢
      exact ⟨ha, hb⟩
    have hex_QF : ∃ δ ∈ Δ_QF, ((L.lhomWithConstants β).onTheory T).IffBoundedFormula σ₀ δ :=
      (MSTheory.exists_mem_iff_separatedByOnCompleteTypes
        htop_qf hbot_qf hinf_qf hsup_qf σ₀).mpr (separatedBy_qf_of_isSubstructureComplete hSC σ₀)
    obtain ⟨δ, hδ_qf, hiff_δ⟩ := hex_QF
    let ψ : L.MSBoundedFormula α Γ :=
      MSBoundedFormula.unshiftFreeToBounded (MSSentence.constantsVarsEquiv δ)
    have hψ_qf : ψ.IsQF :=
      ((MSSentence.isQF_constantsVarsEquiv_iff δ).mpr hδ_qf).unshiftFreeToBounded
    refine ⟨ψ, hψ_qf, MSTheory.iffBoundedFormula_iff.mpr fun M₀ inst₀ hM₀ v xs ↦ ?_⟩
    let _ := inst₀
    let params : ∀ s, β s → M₀ s := fun s ↦ Sum.elim (v s) (@xs s)
    let instβ : L[[β]].MSStructure M₀ := MSStructure.withConstants (L := L) params
    have _ : (L.lhomWithConstants β).IsExpansionOn M₀ := LHom.isExpansionOn_withConstants params
    have hT_β : @MSTheory.Models S L[[β]] M₀ instβ ((L.lhomWithConstants β).onTheory T) := by
      let _ := instβ
      exact ((L.lhomWithConstants β).models_onTheory T).mpr hM₀
    let _ := instβ
    have hr := MSTheory.ModelsBoundedFormula.realize
      (MSTheory.iffBoundedFormula_iff.mp hiff_δ) M₀ hT_β (fun _ e ↦ e.elim) BVar.elimNil
    rw [MSBoundedFormula.realize_iff] at hr ⊢
    have hlhs : @MSSentence.Realize S L[[β]] M₀ instβ σ₀ ↔ φ.Realize v xs := by
      rw [← @MSSentence.realize_constantsVarsEquiv S L β M₀ inst₀ params σ₀,
        _root_.Equiv.apply_symm_apply]
      exact MSBoundedFormula.realize_shiftBoundedToFree φ v xs
    have hrhs : @MSSentence.Realize S L[[β]] M₀ instβ δ ↔ ψ.Realize v xs := by
      rw [← @MSSentence.realize_constantsVarsEquiv S L β M₀ inst₀ params δ]
      exact (MSBoundedFormula.realize_unshiftFreeToBounded (MSSentence.constantsVarsEquiv δ)
        v xs).symm
    exact hlhs.symm.trans (hr.trans hrhs)

/-- **Universe-Polymorphic Quantifier Elimination**: if `T : L.MSTheory` admits quantifier
elimination, then every bounded formula `φ : L.MSBoundedFormula α Γ` over an arbitrary variable
family `α : S → Type z₁` is `T`-equivalent to a quantifier-free bounded formula. -/
theorem MSTheory.HasQuantifierElimination.exists_isQF {T : L.MSTheory}
    (hQE : T.HasQuantifierElimination) {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) :
    ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsQF ∧ T.IffBoundedFormula φ ψ := by
  obtain ⟨Δ, g, φ₀, hφ₀_eq⟩ := MSBoundedFormula.exists_bvar_relabelFree φ.shiftBoundedToFree
  obtain ⟨ψ₀, hψ₀_qf, hiff₀⟩ := hQE (BVar Δ) [] φ₀
  let ψ : L.MSBoundedFormula α Γ := MSBoundedFormula.unshiftFreeToBounded (ψ₀.relabelFree g)
  refine ⟨ψ, (hψ₀_qf.mapVars _).unshiftFreeToBounded,
    MSTheory.iffBoundedFormula_iff.mpr fun M₀ inst₀ hM₀ v xs ↦ ?_⟩
  let _ := inst₀
  rw [MSBoundedFormula.realize_iff]
  have h1 := (MSBoundedFormula.realize_shiftBoundedToFree φ v xs).symm
  rw [MSFormula.realize_iff, hφ₀_eq, MSBoundedFormula.realize_relabelFree] at h1
  have h0 := MSBoundedFormula.realize_iff.mp
    (MSTheory.ModelsBoundedFormula.realize (MSTheory.iffBoundedFormula_iff.mp hiff₀) M₀ hM₀
      (fun s u ↦ Sum.elim (v s) (@xs s) (@g s u)) BVar.elimNil)
  have h2 := MSBoundedFormula.realize_unshiftFreeToBounded (ψ₀.relabelFree g) v xs
  rw [MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree] at h2
  exact h1.trans (h0.trans h2.symm)

/-- **Universe-Polymorphic Substructure Completeness**: if `T` is substructure-complete,
then every `L`-embedding `f : A.Carrier ↪[L] N` from a substructure `A : L.Substructure M` of a
model `M : S → Type w₁` of `T` into a model `N : S → Type w₂` of `T` (in arbitrary carrier
universes `w₁, w₂`) is partial elementary. -/
theorem MSTheory.IsSubstructureComplete.isPartialElementary {T : L.MSTheory}
    (hSC : T.IsSubstructureComplete) {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (hM : M ⊨ T) (hN : N ⊨ T)
    (A : L.Substructure M) (f : A.Carrier ↪[L] N) :
    IsPartialElementary L (A := A.carrier) f := by
  have hQE := MSTheory.hasQuantifierElimination_iff_isSubstructureComplete.mpr hSC
  rw [isPartialElementary_iff]
  intro Δ φ v
  obtain ⟨ψ, hψ_qf, hiff⟩ := hQE.exists_isQF φ
  have hiff' := MSTheory.iffBoundedFormula_iff.mp hiff
  have h₁ := MSBoundedFormula.realize_iff.mp
    (MSTheory.ModelsBoundedFormula.realize hiff' M hM (fun s u ↦ (v s u).val) BVar.elimNil)
  have h₂ := MSBoundedFormula.realize_iff.mp
    (MSTheory.ModelsBoundedFormula.realize hiff' N hN (fun s u ↦ f s (v s u)) BVar.elimNil)
  have hA_M : ψ.Realize (M := A.Carrier) v BVar.elimNil ↔
      ψ.Realize (M := M) (fun s u ↦ (v s u).val) BVar.elimNil := by
    have heq := A.subtype.realize_of_isQF hψ_qf v BVar.elimNil
    rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ A.subtype s (BVar.elimNil u))] at heq
    exact heq.symm
  have hA_N : ψ.Realize (M := N) (fun s u ↦ f s (v s u)) BVar.elimNil ↔
      ψ.Realize (M := A.Carrier) v BVar.elimNil := by
    have heq := f.realize_of_isQF hψ_qf v BVar.elimNil
    rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] at heq
    exact heq
  exact h₁.trans (hA_M.symm.trans (hA_N.symm.trans h₂.symm))

/-- Positive witness: `{⊥}` is vacuously quantifier-eliminating (`HasQuantifierElimination`),
substructure-complete (`IsSubstructureComplete`), and model-complete (`IsModelComplete`). -/
theorem MSTheory.hasQuantifierElimination_singleton_bot :
    ({(⊥ : L.MSSentence)} : L.MSTheory).HasQuantifierElimination :=
  MSTheory.hasQuantifierElimination_iff.mpr fun _ _ _ ↦
    ⟨⊥, MSBoundedFormula.isQF_iff.mpr MSBoundedFormula.isQFBool_bot,
      MSTheory.iffBoundedFormula_iff.mpr fun _ inst₀ hM _ _ ↦
        False.elim (by let _ := inst₀; exact hM ⊥ rfl)⟩

private abbrev twoConstLangQE (S : Type w) : MSLanguage.{u, v, w} S :=
  (MSLanguage.empty.{u, v, w} S)[[fun _ : S ↦ Bool]]

@[instance_reducible] private def instTwoConstBoolQE (S : Type w) :
    (twoConstLangQE.{u, v, w} S).MSStructure (fun _ ↦ ULift.{max u v w} Bool) :=
  @MSStructure.withConstants S (MSLanguage.empty.{u, v, w} S) (fun _ ↦ ULift.{max u v w} Bool)
    ⟨fun f _ ↦ f.elim, fun r ↦ r.elim⟩ _ (fun _ b ↦ ULift.up b)

private def twoConstTermQE {S : Type w} {α : S → Type w} (s : S) (b : Bool) :
    (twoConstLangQE.{u, v, w} S).MSTerm α s :=
  .func (n := 0) (σ := Fin.elim0) (con (s := s) b) (fun i ↦ i.elim0)

private lemma realize_twoConstTermQE {S : Type w} {M : S → Type (max u v w)}
    [(twoConstLangQE.{u, v, w} S).MSStructure M] {α : S → Type w}
    (v : ∀ t, α t → M t) (s : S) (b : Bool) :
    (twoConstTermQE s b).realize v =
      MSStructure.funMap (L := twoConstLangQE.{u, v, w} S)
        (con (s := s) b) (fun i ↦ i.elim0) :=
  congrArg (MSStructure.funMap (L := twoConstLangQE.{u, v, w} S) (con (s := s) b))
    (funext fun i ↦ i.elim0)

private def twoConstTheoryQE (S : Type w) : (twoConstLangQE.{u, v, w} S).MSTheory :=
  { φ | ∃ s : S,
      φ = ∼(.equal (twoConstTermQE s false) (twoConstTermQE s true)) ∨
      φ = MSBoundedFormula.all s
        ((.equal (.var (Sum.inr .zero)) (twoConstTermQE s false)) ⊔
          (.equal (.var (Sum.inr .zero)) (twoConstTermQE s true))) }

attribute [local instance] instTwoConstBoolQE in
private lemma models_twoConstTheoryQE (S : Type w) :
    (fun _ : S ↦ ULift.{max u v w} Bool) ⊨ twoConstTheoryQE.{u, v, w} S := by
  rintro _ ⟨s, rfl | rfl⟩
  · exact fun h ↦ Bool.false_ne_true (ULift.up.inj h)
  · rintro ⟨false | true⟩
    · exact MSBoundedFormula.realize_sup.mpr (Or.inl rfl)
    · exact MSBoundedFormula.realize_sup.mpr (Or.inr rfl)

attribute [local instance] instTwoConstBoolQE in
/-- Positive witness on a satisfiable theory with nontrivial carriers: the theory of two distinct
named constants exhausting every sort over `ULift ℕ` is satisfiable on `ULift Bool` and admits
quantifier elimination (`HasQuantifierElimination`). -/
theorem MSTheory.exists_satisfiable_hasQuantifierElimination :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : @MSTheory.Models S L M inst T),
      T.HasQuantifierElimination := by
  let S₀ := ULift.{w} ℕ
  let L₀ := twoConstLangQE.{u, v, w} S₀
  let T₀ := twoConstTheoryQE.{u, v, w} S₀
  refine ⟨S₀, nontrivial_ulift_nat, L₀, T₀, _, fun _ ↦ nontrivial_ulift_bool,
    instTwoConstBoolQE S₀, models_twoConstTheoryQE S₀, ?_⟩
  rw [MSTheory.hasQuantifierElimination_iff_isSubstructureComplete,
    MSTheory.isSubstructureComplete_iff]
  intro M N _ _ hM hN A f
  rw [isPartialElementary_iff]
  intro Δ φ v
  have hcov : ∀ (K : S₀ → Type (max u v w)) [L₀.MSStructure K], K ⊨ T₀ →
      ∀ (s : S₀) (y : K s),
        y = MSStructure.funMap (L := L₀) (con (s := s) false) (fun i ↦ i.elim0) ∨
          y = MSStructure.funMap (L := L₀) (con (s := s) true) (fun i ↦ i.elim0) := by
    intro K _ hK s y
    have hy := hK _ ⟨s, Or.inr rfl⟩ y
    rw [MSBoundedFormula.realize_sup] at hy
    rcases hy with h₀ | h₁
    · exact Or.inl (h₀.trans (realize_twoConstTermQE _ s false))
    · exact Or.inr (h₁.trans (realize_twoConstTermQE _ s true))
  have hsurjA : ∀ s, Function.Surjective (A.subtype s) := fun s y ↦ by
    rcases hcov M hM s y with rfl | rfl
    · refine ⟨MSStructure.funMap (L := L₀) (M := A.Carrier) (con (s := s) false)
        (fun i ↦ i.elim0), ?_⟩
      exact (A.subtype.map_fun (con (s := s) false) (fun i ↦ i.elim0)).trans
        (congrArg (MSStructure.funMap (L := L₀) (con (s := s) false)) (funext fun i ↦ i.elim0))
    · refine ⟨MSStructure.funMap (L := L₀) (M := A.Carrier) (con (s := s) true)
        (fun i ↦ i.elim0), ?_⟩
      exact (A.subtype.map_fun (con (s := s) true) (fun i ↦ i.elim0)).trans
        (congrArg (MSStructure.funMap (L := L₀) (con (s := s) true)) (funext fun i ↦ i.elim0))
  have hsurjf : ∀ s, Function.Surjective (f s) := fun s z ↦ by
    rcases hcov N hN s z with rfl | rfl
    · refine ⟨MSStructure.funMap (L := L₀) (M := A.Carrier) (con (s := s) false)
        (fun i ↦ i.elim0), ?_⟩
      exact (f.map_fun (con (s := s) false) (fun i ↦ i.elim0)).trans
        (congrArg (MSStructure.funMap (L := L₀) (con (s := s) false)) (funext fun i ↦ i.elim0))
    · refine ⟨MSStructure.funMap (L := L₀) (M := A.Carrier) (con (s := s) true)
        (fun i ↦ i.elim0), ?_⟩
      exact (f.map_fun (con (s := s) true) (fun i ↦ i.elim0)).trans
        (congrArg (MSStructure.funMap (L := L₀) (con (s := s) true)) (funext fun i ↦ i.elim0))
  let eA : A.Carrier ≃[L₀] M :=
    { toEquiv := fun s ↦ _root_.Equiv.ofBijective (A.subtype s) ⟨A.subtype.injective s, hsurjA s⟩
      map_fun' := A.subtype.map_fun'
      map_rel' := A.subtype.map_rel' }
  let ef : A.Carrier ≃[L₀] N :=
    { toEquiv := fun s ↦ _root_.Equiv.ofBijective (f s) ⟨f.injective s, hsurjf s⟩
      map_fun' := f.map_fun'
      map_rel' := f.map_rel' }
  have h1 := eA.realize_boundedFormula φ v BVar.elimNil
  have h2 := ef.realize_boundedFormula φ v BVar.elimNil
  rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ eA s (BVar.elimNil u))] at h1
  rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ ef s (BVar.elimNil u))] at h2
  exact h1.trans h2.symm

/-- Positive witness for `MSTheory.IsSubstructureComplete` on a satisfiable theory with nontrivial
sort and structure carriers. -/
theorem MSTheory.exists_satisfiable_isSubstructureComplete :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : @MSTheory.Models S L M inst T),
      T.IsSubstructureComplete := by
  obtain ⟨S₀, hS₀, L₀, T₀, M₀, hnt, inst₀, hmod, hQE⟩ :=
    MSTheory.exists_satisfiable_hasQuantifierElimination.{u, v, w}
  exact ⟨S₀, hS₀, L₀, T₀, M₀, hnt, inst₀, hmod,
    MSTheory.hasQuantifierElimination_iff_isSubstructureComplete.mp hQE⟩


/-- Negative witness: there exists a multi-sorted theory over a nontrivial sort type that does not
admit quantifier elimination (`HasQuantifierElimination`). -/
theorem MSTheory.exists_not_hasQuantifierElimination :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory),
      ¬ T.HasQuantifierElimination := by
  obtain ⟨S₀, hS₀, L₀, T₀, hnMC⟩ := MSTheory.exists_not_isModelComplete.{u, v, w}
  exact ⟨S₀, hS₀, L₀, T₀, fun hQE ↦ hnMC hQE.isModelComplete⟩

/-- Negative witness: there exists a multi-sorted theory over a nontrivial sort type that is not
substructure-complete (`IsSubstructureComplete`). -/
theorem MSTheory.exists_not_isSubstructureComplete :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory),
      ¬ T.IsSubstructureComplete := by
  obtain ⟨S₀, hS₀, L₀, T₀, hnMC⟩ := MSTheory.exists_not_isModelComplete.{u, v, w}
  exact ⟨S₀, hS₀, L₀, T₀, fun hSC ↦ hnMC hSC.isModelComplete⟩

end FirstOrder.MSLanguage

end QuantifierElimination
