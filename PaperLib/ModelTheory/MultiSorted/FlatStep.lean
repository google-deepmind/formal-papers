module

public import PaperLib.ModelTheory.MultiSorted.ElementaryMap
public import PaperLib.ModelTheory.MultiSorted.FlatFormula

import PaperLib.ModelTheory.MultiSorted.Compactness

/-!
# Multi-Sorted Flat Elementary Equivalence and Diagram Extension Steps

This module defines `S₀`-flat elementary equivalence (`FlatEquivalent`) between multi-sorted
structures (allowing empty sort carriers), establishes basic equivalence and monotonicity laws
together with nontrivial positive and negative witnesses across independent carrier universes, and
proves the diagram-compactness flat elementary extension step theorems
(`exists_flat_elementary_map_into_extension` and `exists_flat_elementary_step`) over sublanguage
intersections `L₁ ⊓ L₂`.

## Main declarations

- `FirstOrder.MSLanguage.FlatEquivalent`: `S₀`-flat elementary equivalence between multi-sorted
  structures.
- `FirstOrder.MSLanguage.exists_flatEquivalent`,
  `FirstOrder.MSLanguage.exists_not_flatEquivalent`: positive and negative witnesses for
  `FlatEquivalent` on nontrivial carriers over a proper sort subset.
- `FirstOrder.MSLanguage.exists_flat_elementary_map_into_extension`: constructs an elementarily
  equivalent `L₂`-extension `M₂'` of `M₂` together with a sort-indexed map from `M₁` on `S₀`
  preserving all `S₀`-flat `(L₁ ⊓ L₂)`-bounded formulas.
- `FirstOrder.MSLanguage.exists_flat_elementary_step`: one-step back-and-forth diagram-compactness
  extension producing an `L₂`-elementary extension `M₀ ↪ₑ[L₂] M₂` and an `S₀`-flat-elementary map
  from `M₁` into `M₂` compatible with a prior map `e₀`.

## References

* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

section FlatEquivalentAPI

/- Explicit universe variables parameterize symbol, sort, and independent carrier universes. -/
universe u v w w₁ w₂ w₃

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Two structures `M : S → Type w₁` and `N : S → Type w₂` are *`S₀`-flat elementarily equivalent*
(`FlatEquivalent L S₀ M N`) when they satisfy the same `S₀`-flat `L`-sentences. -/
def FlatEquivalent (L : MSLanguage.{u, v, w} S) (S₀ : Set S)
    (M : S → Type w₁) (N : S → Type w₂) [L.MSStructure M] [L.MSStructure N] : Prop :=
  ∀ θ : L.MSSentence, θ.IsFlatFormula S₀ → (M ⊨ θ ↔ N ⊨ θ)

/-- Definitional unfolding of `FlatEquivalent`. -/
lemma flatEquivalent_def (L : MSLanguage.{u, v, w} S) (S₀ : Set S)
    (M : S → Type w₁) (N : S → Type w₂) [L.MSStructure M] [L.MSStructure N] :
    FlatEquivalent L S₀ M N = (∀ θ : L.MSSentence, θ.IsFlatFormula S₀ → (M ⊨ θ ↔ N ⊨ θ)) :=
  rfl

/-- Characterization of `FlatEquivalent` as agreement on all `S₀`-flat `L`-sentences. -/
@[grind =] lemma flatEquivalent_iff {S₀ : Set S}
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N] :
    FlatEquivalent L S₀ M N ↔ ∀ θ : L.MSSentence, θ.IsFlatFormula S₀ → (M ⊨ θ ↔ N ⊨ θ) :=
  Iff.rfl

/-- `S₀`-flat elementary equivalence is reflexive. -/
@[refl] lemma flatEquivalent_refl (S₀ : Set S) (M : S → Type w₁) [L.MSStructure M] :
    FlatEquivalent L S₀ M M := fun _ _ ↦ Iff.rfl

/-- `S₀`-flat elementary equivalence is symmetric. -/
@[symm] lemma FlatEquivalent.symm {S₀ : Set S} {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (h : FlatEquivalent L S₀ M N) :
    FlatEquivalent L S₀ N M := fun θ hθ ↦ (h θ hθ).symm

/-- `S₀`-flat elementary equivalence is transitive. -/
@[trans] lemma FlatEquivalent.trans {S₀ : Set S}
    {M : S → Type w₁} {N : S → Type w₂} {P : S → Type w₃}
    [L.MSStructure M] [L.MSStructure N] [L.MSStructure P]
    (h₁ : FlatEquivalent L S₀ M N) (h₂ : FlatEquivalent L S₀ N P) :
    FlatEquivalent L S₀ M P := fun θ hθ ↦ (h₁ θ hθ).trans (h₂ θ hθ)

/-- `FlatEquivalent` is antitonic in the sort-support set `S₀`. -/
lemma FlatEquivalent.of_subset {S₀ S₁ : Set S} {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (hS : S₀ ⊆ S₁) (h : FlatEquivalent L S₁ M N) :
    FlatEquivalent L S₀ M N := fun θ hθ ↦ h θ (hθ.mono hS)

/-- Positive witness for `FlatEquivalent` across independent carrier universes `w₁, w₂`:
nontrivial sort carriers over `ULift ℕ` on a proper sort subset `{0}`. -/
theorem exists_flatEquivalent :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (S₀ : Set S)
      (_ : S₀ ≠ Set.univ) (M : S → Type w₁) (N : S → Type w₂)
      (_ : ∀ s, Nontrivial (M s)) (_ : ∀ s, Nontrivial (N s))
      (instM : L.MSStructure M) (instN : L.MSStructure N),
      @FlatEquivalent S L S₀ M N instM instN := by
  let S_t := ULift.{w} ℕ
  let L₀ := MSLanguage.empty.{u, v, w} S_t
  let M : S_t → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let N : S_t → Type w₂ := fun _ ↦ ULift.{w₂} ℕ
  let instM : L₀.MSStructure M := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} r ↦ r.elim⟩
  let instN : L₀.MSStructure N := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} r ↦ r.elim⟩
  refine ⟨S_t, nontrivial_ulift_nat, L₀, {ULift.up 0}, ?_, M, N,
    fun _ ↦ nontrivial_ulift_nat, fun _ ↦ nontrivial_ulift_nat, instM, instN, ?_⟩
  · intro h
    have h1 : ULift.up 1 ∈ ({ULift.up 0} : Set S_t) := h ▸ Set.mem_univ _
    exact Nat.one_ne_zero (ULift.up.inj h1)
  · intro θ hθ
    let _ := instM; let _ := instN
    exact hθ.realize_restrictSorts (fun _ _ ↦ Equiv.ulift.trans Equiv.ulift.symm)
      (fun {n _ _} (f : L₀.Functions n _ _) ↦ f.elim)
      (fun {_ _} (r : L₀.Relations _ _) ↦ r.elim) (fun _ _ x ↦ x.elim) (fun _ _ u ↦ by cases u)

/-- Negative witness for `FlatEquivalent` across independent carrier universes `w₁, w₂`:
nontrivial sort carriers over `ULift ℕ` with opposing nullary relation interpretations on a proper
sort subset `{0}`. -/
theorem exists_not_flatEquivalent :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (S₀ : Set S)
      (_ : S₀ ≠ Set.univ) (M : S → Type w₁) (N : S → Type w₂)
      (_ : ∀ s, Nontrivial (M s)) (_ : ∀ s, Nontrivial (N s))
      (instM : L.MSStructure M) (instN : L.MSStructure N),
      ¬ @FlatEquivalent S L S₀ M N instM instN := by
  let S_t := ULift.{w} ℕ
  let L₀ : MSLanguage.{u, v, w} S_t :=
    { Functions := fun _ _ _ ↦ PEmpty, Relations := fun _ _ ↦ PUnit.{v + 1} }
  let M : S_t → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let N : S_t → Type w₂ := fun _ ↦ ULift.{w₂} ℕ
  let instM : L₀.MSStructure M := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} _ ↦ Set.univ⟩
  let instN : L₀.MSStructure N := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} _ ↦ ∅⟩
  refine ⟨S_t, nontrivial_ulift_nat, L₀, {ULift.up 0}, ?_, M, N,
    fun _ ↦ nontrivial_ulift_nat, fun _ ↦ nontrivial_ulift_nat, instM, instN, fun h ↦ ?_⟩
  · intro h_univ
    have h1 : ULift.up 1 ∈ ({ULift.up 0} : Set S_t) := h_univ ▸ Set.mem_univ _
    exact Nat.one_ne_zero (ULift.up.inj h1)
  · let θ : L₀.MSSentence :=
      MSBoundedFormula.rel (n := 0) (σ := Fin.elim0) PUnit.unit (fun i ↦ i.elim0)
    have hθ : θ.IsFlatFormula {ULift.up 0} :=
      MSBoundedFormula.IsFlatFormula.rel (L := L₀) PUnit.unit (fun i ↦ i.elim0)
    have hM : @MSSentence.Realize S_t L₀ M instM θ := Set.mem_univ _
    have hN : ¬ @MSSentence.Realize S_t L₀ N instN θ := fun hN' ↦ hN'
    exact hN ((h θ hθ).mp hM)

end FirstOrder.MSLanguage

end FlatEquivalentAPI

section FlatElementaryStep

/- Explicit universe variables parameterize symbol, sort, and compactness carrier universes. -/
universe u v w

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Iterated existential closure `exClosure φ` of a bounded formula
`φ : L.MSBoundedFormula (fun _ ↦ Empty) Δ`, producing a sentence in `L.MSSentence`. -/
private def exClosure : ∀ {Δ : List S}, L.MSBoundedFormula (fun _ ↦ Empty) Δ → L.MSSentence
  | [], φ => φ
  | s :: _, φ => exClosure (φ.ex s)

private lemma exClosure_isFlatFormula {S₀ : Set S} :
    ∀ {Δ : List S}, (∀ r, BVar Δ r → r ∈ S₀) →
      ∀ {φ : L.MSBoundedFormula (fun _ ↦ Empty) Δ},
      φ.IsFlatFormula S₀ → (exClosure φ).IsFlatFormula S₀
  | [], _, _, hφ => hφ
  | s :: _, hΔ, _, hφ =>
    exClosure_isFlatFormula (fun r u ↦ hΔ r (.succ u)) (hφ.ex (hΔ s .zero))

private lemma realize_exClosure {M₀ : S → Type*} [L.MSStructure M₀] :
    ∀ {Δ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Δ),
      M₀ ⊨ exClosure φ ↔ ∃ xs : ∀ ⦃r⦄, BVar Δ r → M₀ r, φ.Realize (fun _ ↦ Empty.elim) xs
  | [], φ => by
      change φ.Realize (fun _ ↦ Empty.elim) BVar.elimNil ↔ _
      exact ⟨fun h ↦ ⟨BVar.elimNil, h⟩,
        fun ⟨xs, h⟩ ↦ by rwa [BVar.eq_elimNil xs] at h⟩
  | s :: _, φ => by
      rw [exClosure, realize_exClosure]
      refine ⟨fun ⟨xs, hxs⟩ ↦ ?_, fun ⟨xs, hxs⟩ ↦ ?_⟩
      · obtain ⟨a, ha⟩ := MSBoundedFormula.realize_ex.mp hxs
        exact ⟨BVar.cons a xs, ha⟩
      · refine ⟨fun ⦃r⦄ u ↦ xs (.succ u), MSBoundedFormula.realize_ex.mpr ⟨xs .zero, ?_⟩⟩
        convert hxs using 1
        funext r u
        cases u <;> rfl

/-- Finite type structure on same-sort bound-variable pairs `(u, v)` in `BVar Δ`. -/
@[instance_reducible]
private noncomputable def bvarPairFintype (Δ : List S) : Fintype (Σ r, BVar Δ r × BVar Δ r) := by
  have : Finite (Σ r, BVar Δ r × BVar Δ r) := by
    have : Finite (Σ r, BVar Δ r) := BVar.instFiniteSigma Δ
    let f : (Σ r, BVar Δ r × BVar Δ r) → (Σ r, BVar Δ r) × (Σ r, BVar Δ r) :=
      fun p ↦ (⟨p.1, p.2.1⟩, ⟨p.1, p.2.2⟩)
    refine Finite.of_injective f fun ⟨r₁, u₁, v₁⟩ ⟨r₂, u₂, v₂⟩ hpq ↦ ?_
    have h₁ := congrArg Prod.fst hpq
    have h₂ := congrArg Prod.snd hpq
    dsimp [f] at h₁ h₂
    rcases Sigma.mk.inj_iff.mp h₁ with ⟨rfl, hu⟩
    rcases Sigma.mk.inj_iff.mp h₂ with ⟨_, hv⟩
    cases heq_iff_eq.mp hu
    cases heq_iff_eq.mp hv
    rfl
  exact Fintype.ofFinite _

/-- Conjunction of equality atoms `u = v` for all pairs of bound variables `(u, v)` of the same
sort mapped to the same value under `k : ∀ r, BVar Δ r → β r`. -/
private noncomputable def kernelEqFormula {β : S → Type*} {Δ : List S}
    (k : ∀ r, BVar Δ r → β r) : L.MSBoundedFormula (fun _ ↦ Empty) Δ := by
  classical
  let ft := bvarPairFintype Δ
  let P : Finset (Σ r, BVar Δ r × BVar Δ r) :=
    @Finset.filter _ (fun p ↦ k p.1 p.2.1 = k p.1 p.2.2) _ (@Finset.univ _ ft)
  exact MSBoundedFormula.listInf (P.toList.map fun p ↦
    .equal (.var (Sum.inr p.2.1)) (.var (Sum.inr p.2.2)))

private lemma kernelEqFormula_isFlatFormula {S₀ : Set S} {β : S → Type*} {Δ : List S}
    (hΔ : ∀ r, BVar Δ r → r ∈ S₀) (k : ∀ r, BVar Δ r → β r) :
    (kernelEqFormula (L := L) k).IsFlatFormula S₀ := by
  dsimp [kernelEqFormula]
  refine MSBoundedFormula.IsFlatFormula.listInf fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
  exact .equal (.var (hΔ p.1 p.2.1) _) (.var (hΔ p.1 p.2.2) _)

private lemma realize_kernelEqFormula_iff {M₀ : S → Type*} [L.MSStructure M₀]
    {β : S → Type*} {Δ : List S} (k : ∀ r, BVar Δ r → β r)
    (xs : ∀ ⦃r⦄, BVar Δ r → M₀ r) :
    (kernelEqFormula (L := L) k).Realize (fun _ ↦ Empty.elim) xs ↔
      ∀ {r : S} (u v : BVar Δ r), k r u = k r v → xs u = xs v := by
  classical
  dsimp [kernelEqFormula]
  rw [MSBoundedFormula.realize_listInf]
  refine ⟨fun h r u v huv ↦ ?_, fun h φ hφ ↦ ?_⟩
  · refine h (.equal (.var (Sum.inr u)) (.var (Sum.inr v))) ?_
    refine List.mem_map.mpr ⟨⟨r, u, v⟩, ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨@Finset.mem_univ _ (bvarPairFintype Δ) _, huv⟩
  · rcases List.mem_map.mp hφ with ⟨⟨r, u, v⟩, hp, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter] at hp
    exact h u v hp.2

private def evalBoundedSentence {L₀ : MSLanguage.{u, v, w} S} {S₀ : Set S}
    {M₁ : S → Type (max u v w)} {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
    (θ : L₀.MSBoundedFormula (fun _ ↦ Empty) Δ) (xs : ∀ ⦃r⦄, BVar Δ r → M₁ r) :
    L₀[[fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)]].MSSentence :=
  MSSentence.constantsVarsEquiv.symm
    (θ.mapVars fun ⦃r⦄ x ↦ x.elim Empty.elim fun u ↦ Sum.inl ⟨xs u, hΔ r u⟩)

private lemma evalBoundedSentence_isFlatFormula {L₀ : MSLanguage.{u, v, w} S}
    {S₀ : Set S} {M₁ : S → Type (max u v w)} {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
    {θ : L₀.MSBoundedFormula (fun _ ↦ Empty) Δ} (hθ : θ.IsFlatFormula S₀)
    (xs : ∀ ⦃r⦄, BVar Δ r → M₁ r) :
    (evalBoundedSentence hΔ θ xs).IsFlatFormula S₀ := by
  rw [← MSBoundedFormula.isFlatFormula_constantsToVars_iff]
  change (MSBoundedFormula.constantsVarsEquiv
    (MSBoundedFormula.constantsVarsEquiv.symm
      (MSBoundedFormula.relabelFree (fun ⦃_⦄ a ↦ Sum.inl a) _))).IsFlatFormula S₀
  rw [_root_.Equiv.apply_symm_apply, MSBoundedFormula.isFlatFormula_relabelFree_iff]
  exact (MSBoundedFormula.isFlatFormula_mapVars_iff _ θ).mpr hθ

private lemma realize_evalBoundedSentence_iff {L₀ : MSLanguage.{u, v, w} S}
    {S₀ : Set S} {M₁ N : S → Type (max u v w)} [strN : L₀.MSStructure N]
    (val : ∀ s, Subtype (fun (_ : M₁ s) ↦ s ∈ S₀) → N s)
    {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
    (θ : L₀.MSBoundedFormula (fun _ ↦ Empty) Δ) (xs : ∀ ⦃r⦄, BVar Δ r → M₁ r) :
    @MSSentence.Realize S L₀[[fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)]] N
      (MSStructure.withConstants val) (evalBoundedSentence hΔ θ xs) ↔
    θ.Realize (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ val r ⟨xs u, hΔ r u⟩) := by
  rw [← @MSSentence.realize_constantsVarsEquiv S L₀ _ N strN val (evalBoundedSentence hΔ θ xs)]
  dsimp only [evalBoundedSentence]
  rw [_root_.Equiv.apply_symm_apply]
  change MSBoundedFormula.Realize (θ.mapVars _) _ BVar.elimNil ↔ _
  rw [MSBoundedFormula.realize_mapVars]
  exact Eq.to_iff (congrArg₂ θ.Realize (by funext r e; exact e.elim) (by funext r u; rfl))

private lemma isExpansionOn_comp_addConstants {L₀ L' : MSLanguage.{u, v, w} S}
    {α β : S → Type (max u v w)} {M : S → Type (max u v w)}
    (ϕ : L₀ →ᴸ L') (g : ∀ s, α s → β s)
    (strL' : L'.MSStructure M) (instβ : L'[[β]].MSStructure M)
    (valα : ∀ s, α s → M s)
    [hexp : @LHom.IsExpansionOn S L' L'[[β]] (L'.lhomWithConstants β) M strL' instβ]
    (hval : ∀ s (a : α s), valα s a = @constantMap S L'[[β]] M instβ s (con (g s a))) :
    @LHom.IsExpansionOn S L₀[[α]] L'[[β]]
      ((LHom.mapConstants L' g).comp (ϕ.addConstants α)) M
      (@MSStructure.withConstants S L₀ M (@LHom.reduct S L₀ L' ϕ M strL') α valα) instβ := by
  let _ := strL'; let _ := instβ
  refine @LHom.IsExpansionOn.mk S L₀[[α]] L'[[β]]
    ((LHom.mapConstants L' g).comp (ϕ.addConstants α)) M
    (@MSStructure.withConstants S L₀ M (@LHom.reduct S L₀ L' ϕ M strL') α valα) instβ
    (fun {n σ s} sym x ↦ ?_) (fun {_ _} sym ↦ ?_)
  · cases sym with
    | inl f => exact (L'.lhomWithConstants β).map_onFunction (ϕ.onFunction f) x
    | inr c =>
      cases n with
      | zero =>
        cases (funext fun i : Fin 0 ↦ i.elim0 : σ = Fin.elim0)
        cases (funext fun i : Fin 0 ↦ i.elim0 : x = fun i ↦ i.elim0)
        exact (hval s c).symm
      | succ _ => exact c.elim
  · cases sym with
    | inl r => exact (L'.lhomWithConstants β).map_onRelation (ϕ.onRelation r)
    | inr e => exact e.elim

private lemma isExpansionOn_addConstants_of_reduct {L₀ L' : MSLanguage.{u, v, w} S}
    {α : S → Type (max u v w)} {M : S → Type (max u v w)}
    (ϕ : L₀ →ᴸ L') (strL' : L'.MSStructure M) (instα : L'[[α]].MSStructure M)
    (valα : ∀ s, α s → M s)
    [hexp : @LHom.IsExpansionOn S L' L'[[α]] (L'.lhomWithConstants α) M strL' instα]
    (hval : ∀ s (a : α s), valα s a = @constantMap S L'[[α]] M instα s (con a)) :
    @LHom.IsExpansionOn S L₀[[α]] L'[[α]] (ϕ.addConstants α) M
      (@MSStructure.withConstants S L₀ M (@LHom.reduct S L₀ L' ϕ M strL') α valα) instα := by
  have hcomp : ((LHom.mapConstants L' fun _ a ↦ a).comp (ϕ.addConstants α)) =
      ϕ.addConstants α := by
    refine LHom.ext ?_ (by funext _ _ sym; cases sym with | inl _ => rfl | inr e => exact e.elim)
    funext m _ _ sym
    cases sym with | inl _ => rfl | inr c => cases m <;> first | rfl | exact c.elim
  exact hcomp ▸ isExpansionOn_comp_addConstants ϕ (fun _ a ↦ a) strL' instα valα hval

private lemma isExpansionOn_mapConstants_of_reduct {L' : MSLanguage.{u, v, w} S}
    {α β : S → Type (max u v w)} {M : S → Type (max u v w)}
    (g : ∀ s, α s → β s) (strL' : L'.MSStructure M) (instβ : L'[[β]].MSStructure M)
    (valα : ∀ s, α s → M s)
    [hexp : @LHom.IsExpansionOn S L' L'[[β]] (L'.lhomWithConstants β) M strL' instβ]
    (hval : ∀ s (a : α s), valα s a = @constantMap S L'[[β]] M instβ s (con (g s a))) :
    @LHom.IsExpansionOn S L'[[α]] L'[[β]] (LHom.mapConstants L' g) M
      (@MSStructure.withConstants S L' M strL' α valα) instβ := by
  have hcomp : ((LHom.mapConstants L' g).comp ((LHom.id L').addConstants α)) =
      LHom.mapConstants L' g := by
    refine LHom.ext ?_ (by funext _ _ sym; cases sym with | inl _ => rfl | inr e => exact e.elim)
    funext m _ _ sym
    cases sym with | inl _ => rfl | inr c => cases m <;> first | rfl | exact c.elim
  exact hcomp ▸ isExpansionOn_comp_addConstants (LHom.id L') g strL' instβ valα hval

/-- Finite-diagram decomposition of an `S₀`-flat `L₀[[γ]]`-sentence into a pure bounded formula
`ψ₀` over bound variables `Δ` in `S₀`. -/
private lemma exists_flat_bvar_decomp {L₀ : MSLanguage.{u, v, w} S} {S₀ : Set S}
    {M₁ : S → Type (max u v w)} [str₁₀ : L₀.MSStructure M₁]
    {σ : L₀[[fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)]].MSSentence}
    (hσ_flat : σ.IsFlatFormula S₀)
    (hσ_M₁ : @MSSentence.Realize S L₀[[fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)]] M₁
      (@MSStructure.withConstants S L₀ M₁ str₁₀ _ (fun _ x ↦ x.val)) σ) :
    ∃ (Δ : List S) (g : ∀ ⦃r⦄, BVar Δ r → Subtype (fun (_ : M₁ r) ↦ r ∈ S₀))
      (ψ₀ : L₀.MSFormula (BVar Δ)),
      (∀ r, BVar Δ r → r ∈ S₀) ∧
      ψ₀.IsFlatFormula S₀ ∧
      MSSentence.constantsVarsEquiv σ = ψ₀.relabelFree g ∧
      @MSFormula.Realize S L₀ M₁ str₁₀ (BVar Δ) ψ₀ (fun r u ↦ (@g r u).val) := by
  let γ : S → Type (max u v w) := fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)
  let val₁ : ∀ s, γ s → M₁ s := fun _ x ↦ x.val
  let φ_vars : L₀.MSFormula γ := MSSentence.constantsVarsEquiv σ
  have hφ_flat : φ_vars.IsFlatFormula S₀ :=
    ((MSBoundedFormula.isFlatFormula_constantsToVars_iff σ).mpr hσ_flat).relabelFree _
  have hφ_M₁ : @MSFormula.Realize S L₀ M₁ str₁₀ γ φ_vars val₁ :=
    (@MSSentence.realize_constantsVarsEquiv S L₀ γ M₁ str₁₀ val₁ σ).mpr hσ_M₁
  obtain ⟨Δ, g, ψ₀, hψ₀_eq⟩ := MSBoundedFormula.exists_bvar_relabelFree φ_vars
  have hψ₀_flat : ψ₀.IsFlatFormula S₀ := by
    rwa [hψ₀_eq, MSBoundedFormula.isFlatFormula_relabelFree_iff] at hφ_flat
  have hψ₀_M₁ : @MSFormula.Realize S L₀ M₁ str₁₀ (BVar Δ) ψ₀ (fun r u ↦ (@g r u).val) := by
    rw [hψ₀_eq] at hφ_M₁
    change MSBoundedFormula.Realize (ψ₀.relabelFree g) val₁ BVar.elimNil at hφ_M₁
    rwa [MSBoundedFormula.realize_relabelFree] at hφ_M₁
  exact ⟨Δ, g, ψ₀, fun r u ↦ (@g r u).property, hψ₀_flat, hψ₀_eq, hψ₀_M₁⟩

/-- Constructs a constant assignment `val : ∀ r, γ r → M r` from a kernel-compatible bound-variable
tuple `xs_all`, transferring satisfaction of a relabeled bounded formula back to `σ`. -/
private lemma exists_withConstants_realize_of_bvar {L₀ : MSLanguage.{u, v, w} S}
    {γ M : S → Type (max u v w)} [str₀ : L₀.MSStructure M]
    (hne : ∀ r, γ r → Nonempty (M r))
    {σ : L₀[[γ]].MSSentence} {Δ Δ_ext : List S}
    (g : ∀ ⦃r⦄, BVar Δ r → γ r) (ψ₀ : L₀.MSFormula (BVar Δ))
    (hψ₀_eq : MSSentence.constantsVarsEquiv σ = ψ₀.relabelFree g)
    (g_all : ∀ r, BVar Δ_ext r → γ r) (xs_all : ∀ r, BVar Δ_ext r → M r)
    (emb : ∀ ⦃r⦄, BVar Δ r → BVar Δ_ext r)
    (hg_emb : ∀ r (u : BVar Δ r), g_all r (emb u) = @g r u)
    (hxs_ψ : @MSBoundedFormula.Realize S L₀ M str₀ _ Δ_ext
      (ψ₀.mapVars fun ⦃_⦄ x ↦ x.elim (fun u ↦ Sum.inr (emb u)) fun u ↦ by cases u)
      (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ xs_all r u))
    (hxs_ker : ∀ {r : S} (u v : BVar Δ_ext r), g_all r u = g_all r v → xs_all r u = xs_all r v) :
    ∃ val : ∀ r, γ r → M r,
      (∀ r (u : BVar Δ_ext r), val r (g_all r u) = xs_all r u) ∧
      @MSSentence.Realize S L₀[[γ]] M (@MSStructure.withConstants S L₀ M str₀ γ val) σ := by
  classical
  let val : ∀ r, γ r → M r := fun r c ↦
    if hex : ∃ u : BVar Δ_ext r, g_all r u = c then xs_all r hex.choose
    else Classical.choice (hne r c)
  have hval_all : ∀ r (u : BVar Δ_ext r), val r (g_all r u) = xs_all r u := fun r u ↦ by
    have hex : ∃ w : BVar Δ_ext r, g_all r w = g_all r u := ⟨u, rfl⟩
    dsimp only [val]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hxs_ker hex.choose u hex.choose_spec
  refine ⟨val, hval_all, ?_⟩
  refine (@MSSentence.realize_constantsVarsEquiv S L₀ γ M str₀ val σ).mp ?_
  rw [hψ₀_eq]
  change MSBoundedFormula.Realize (ψ₀.relabelFree g) val BVar.elimNil
  rw [MSBoundedFormula.realize_relabelFree]
  rw [MSBoundedFormula.realize_mapVars] at hxs_ψ
  refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀) ?_ ?_) hxs_ψ
  · funext r u
    change xs_all r (emb u) = val r (@g r u)
    rw [← hg_emb r u, hval_all r (emb u)]
  · funext r u; cases u

/-- Satisfiability of the combined complete `L₂`-theory of `M₂` and `S₀`-flat `(L₁ ⊓ L₂)`-diagram of
`M₁` when `M₁` and `M₂` are `S₀`-flat elementarily equivalent on `L₁ ⊓ L₂`. -/
private lemma isSatisfiable_flat_elementary_map_theory
    {L₁ L₂ : L.Sublanguage} {S₀ : Set S}
    (M₁ M₂ : S → Type (max u v w))
    [L₁.toLanguage.MSStructure M₁] [L₂.toLanguage.MSStructure M₂]
    (heq : @FlatEquivalent S (L₁ ⊓ L₂).toLanguage S₀ M₁ M₂
      ((Sublanguage.inclusion inf_le_left).reduct M₁)
      ((Sublanguage.inclusion inf_le_right).reduct M₂)) :
    let L₀ := (L₁ ⊓ L₂).toLanguage
    let γ : S → Type (max u v w) := fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)
    let i₂ : L₀ →ᴸ L₂.toLanguage := Sublanguage.inclusion inf_le_right
    let inst₁γ : L₀[[γ]].MSStructure M₁ :=
      @MSStructure.withConstants S L₀ M₁ ((Sublanguage.inclusion inf_le_left).reduct M₁)
        γ (fun _ x ↦ x.val)
    MSTheory.IsSatisfiable
      ((L₂.toLanguage.lhomWithConstants γ).onTheory (L₂.toLanguage.completeTheory M₂) ∪
        (i₂.addConstants γ).onTheory
          { σ | σ.IsFlatFormula S₀ ∧ @MSSentence.Realize S L₀[[γ]] M₁ inst₁γ σ }) := by
  classical
  let L₀ := (L₁ ⊓ L₂).toLanguage
  let i₁ : L₀ →ᴸ L₁.toLanguage := Sublanguage.inclusion inf_le_left
  let i₂ : L₀ →ᴸ L₂.toLanguage := Sublanguage.inclusion inf_le_right
  let str₁₀ : L₀.MSStructure M₁ := i₁.reduct M₁
  let str₂₀ : L₀.MSStructure M₂ := i₂.reduct M₂
  let γ : S → Type (max u v w) := fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)
  let inst₁γ : L₀[[γ]].MSStructure M₁ :=
      @MSStructure.withConstants S L₀ M₁ str₁₀ γ (fun _ x ↦ x.val)
  let Diag₁ : Set L₀[[γ]].MSSentence :=
    { σ | σ.IsFlatFormula S₀ ∧ @MSSentence.Realize S L₀[[γ]] M₁ inst₁γ σ }
  have hne₂ : ∀ r, γ r → Nonempty (M₂ r) := by
    intro r ⟨a₁, hr⟩
    let θ_ne : L₀.MSSentence :=
      MSBoundedFormula.ex r (.equal (.var (Sum.inr BVar.zero)) (.var (Sum.inr BVar.zero)))
    have hθ_M₁ : @MSSentence.Realize S L₀ M₁ str₁₀ θ_ne := by
      let _ := str₁₀; exact MSBoundedFormula.realize_ex.mpr ⟨a₁, rfl⟩
    have hθ_M₂ := (heq θ_ne (.ex hr (.equal (.var hr _) (.var hr _)))).mp hθ_M₁
    let _ := str₂₀; obtain ⟨a₂, _⟩ := MSBoundedFormula.realize_ex.mp hθ_M₂; exact ⟨a₂⟩
  rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
  intro F hF
  let F_diag : Finset L₂.toLanguage[[γ]].MSSentence :=
    F.filter fun χ ↦ χ ∈ (i₂.addConstants γ).onTheory Diag₁
  choose σf hσf_in hσf_eq using fun χ : ↥F_diag ↦ (Finset.mem_filter.mp χ.property).2
  let σ_conj : L₀[[γ]].MSSentence := MSBoundedFormula.listInf (F_diag.attach.toList.map σf)
  have hσ_flat : σ_conj.IsFlatFormula S₀ :=
    MSBoundedFormula.IsFlatFormula.listInf fun s hs ↦ by
      rcases List.mem_map.mp hs with ⟨χ, _, rfl⟩; exact (hσf_in χ).1
  have hσ_M₁ : @MSSentence.Realize S L₀[[γ]] M₁ inst₁γ σ_conj := by
    let _ := inst₁γ
    change MSBoundedFormula.Realize σ_conj (fun _ ↦ Empty.elim) BVar.elimNil
    rw [MSBoundedFormula.realize_listInf]
    intro s hs; rcases List.mem_map.mp hs with ⟨χ, _, rfl⟩; exact (hσf_in χ).2
  obtain ⟨Δ, g, ψ₀, hΔ_S₀, hψ₀_flat, hψ₀_eq, hψ₀_M₁⟩ :=
    @exists_flat_bvar_decomp S L₀ S₀ M₁ str₁₀ σ_conj hσ_flat hσ_M₁
  let ψ_bd : L₀.MSBoundedFormula (fun _ ↦ Empty) Δ :=
    ψ₀.mapVars fun ⦃_⦄ x ↦ x.elim Sum.inr fun u ↦ by cases u
  let ψ_full : L₀.MSBoundedFormula (fun _ ↦ Empty) Δ :=
    ψ_bd ⊓ kernelEqFormula (L := L₀) (fun r u ↦ (@g r u).val)
  have hψ_full_flat : ψ_full.IsFlatFormula S₀ :=
    ((MSBoundedFormula.isFlatFormula_mapVars_iff _ ψ₀).mpr hψ₀_flat).inf
      (kernelEqFormula_isFlatFormula hΔ_S₀ _)
  have hex_M₁ : @MSSentence.Realize S L₀ M₁ str₁₀ (exClosure ψ_full) := by
    let _ := str₁₀
    refine (realize_exClosure ψ_full).mpr ⟨fun ⦃r⦄ u ↦ (@g r u).val, ?_⟩
    rw [MSBoundedFormula.realize_inf]
    refine ⟨?_, (realize_kernelEqFormula_iff _ _).mpr fun _ _ h ↦ h⟩
    dsimp only [ψ_bd]; rw [MSBoundedFormula.realize_mapVars]
    refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀) rfl ?_) hψ₀_M₁
    funext r u; cases u
  have hex_M₂ : @MSSentence.Realize S L₀ M₂ str₂₀ (exClosure ψ_full) :=
    (heq (exClosure ψ_full) (exClosure_isFlatFormula hΔ_S₀ hψ_full_flat)).mp hex_M₁
  obtain ⟨xs₂, hxs₂⟩ := by let _ := str₂₀; exact (realize_exClosure ψ_full).mp hex_M₂
  have ⟨hxs₂_ψ, hxs₂_ker⟩ :
      @MSBoundedFormula.Realize S L₀ M₂ str₂₀ _ Δ ψ_bd (fun _ ↦ Empty.elim) xs₂ ∧
        (∀ {r : S} (u v : BVar Δ r), (@g r u).val = (@g r v).val → xs₂ u = xs₂ v) := by
    let _ := str₂₀; rwa [MSBoundedFormula.realize_inf, realize_kernelEqFormula_iff] at hxs₂
  obtain ⟨val₂, _, hσ_M₂⟩ := @exists_withConstants_realize_of_bvar S L₀ γ M₂ str₂₀ hne₂
    σ_conj Δ Δ g ψ₀ hψ₀_eq (fun r u ↦ @g r u) (fun r u ↦ xs₂ u) (fun ⦃_⦄ u ↦ u)
    (fun _ _ ↦ rfl) hxs₂_ψ (fun u v h ↦ hxs₂_ker u v (congrArg Subtype.val h))
  let inst₂_L₂γ : L₂.toLanguage[[γ]].MSStructure M₂ :=
    MSStructure.withConstants (L := L₂.toLanguage) val₂
  let inst₂_L₀γ : L₀[[γ]].MSStructure M₂ := @MSStructure.withConstants S L₀ M₂ str₂₀ γ val₂
  have _ : @LHom.IsExpansionOn S L₂.toLanguage L₂.toLanguage[[γ]]
      (L₂.toLanguage.lhomWithConstants γ) M₂ _ inst₂_L₂γ :=
    LHom.isExpansionOn_withConstants val₂
  have _ : @LHom.IsExpansionOn S L₀[[γ]] L₂.toLanguage[[γ]]
      (i₂.addConstants γ) M₂ inst₂_L₀γ inst₂_L₂γ :=
    isExpansionOn_addConstants_of_reduct i₂ _ inst₂_L₂γ val₂ (fun _ _ ↦ rfl)
  refine ⟨M₂, inst₂_L₂γ, fun χ hχ ↦ ?_⟩
  rcases hF hχ with ⟨ψ₂, hψ₂, rfl⟩ | hD
  · let _ := inst₂_L₂γ
    exact ((L₂.toLanguage.lhomWithConstants γ).realize_onSentence ψ₂).mpr hψ₂
  · have hχ_fd : χ ∈ F_diag := Finset.mem_filter.mpr ⟨hχ, hD⟩
    have heq_χ : (i₂.addConstants γ).onSentence (σf ⟨χ, hχ_fd⟩) = χ := hσf_eq ⟨χ, hχ_fd⟩
    rw [← heq_χ]
    let _ := inst₂_L₀γ; let _ := inst₂_L₂γ
    refine ((i₂.addConstants γ).realize_onSentence _).mpr ?_
    change MSBoundedFormula.Realize σ_conj (fun _ ↦ Empty.elim) BVar.elimNil at hσ_M₂
    rw [MSBoundedFormula.realize_listInf] at hσ_M₂
    exact hσ_M₂ _
      (List.mem_map.mpr ⟨⟨χ, hχ_fd⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)

/-- **Amalgamation Diagram Step**: for sublanguages `L₁, L₂ : L.Sublanguage` and a sort set
`S₀ : Set S`, if `M₁` (an `L₁`-structure) and `M₂` (an `L₂`-structure) are `S₀`-flat elementarily
equivalent on `L₁ ⊓ L₂`, then there exist an `L₂`-structure `M₂'` in `Type (max u v w)`
elementarily equivalent to `M₂` and a sort-indexed map `f : ∀ s, s ∈ S₀ → M₁ s → M₂' s` preserving
all `S₀`-flat `(L₁ ⊓ L₂)`-bounded formulas. -/
theorem exists_flat_elementary_map_into_extension
    {L₁ L₂ : L.Sublanguage} {S₀ : Set S}
    (M₁ M₂ : S → Type (max u v w))
    [L₁.toLanguage.MSStructure M₁] [L₂.toLanguage.MSStructure M₂]
    (heq : @FlatEquivalent S (L₁ ⊓ L₂).toLanguage S₀ M₁ M₂
      ((Sublanguage.inclusion inf_le_left).reduct M₁)
      ((Sublanguage.inclusion inf_le_right).reduct M₂)) :
    ∃ (M₂' : S → Type (max u v w)) (inst₂' : L₂.toLanguage.MSStructure M₂')
      (f : ∀ s, s ∈ S₀ → M₁ s → M₂' s),
      (∀ ψ : L₂.toLanguage.MSSentence,
        @MSSentence.Realize S L₂.toLanguage M₂ _ ψ ↔
          @MSSentence.Realize S L₂.toLanguage M₂' inst₂' ψ) ∧
      (∀ {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
        (θ : (L₁ ⊓ L₂).toLanguage.MSBoundedFormula (fun _ ↦ Empty) Δ),
        θ.IsFlatFormula S₀ → ∀ (xs : ∀ ⦃r⦄, BVar Δ r → M₁ r),
        @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage M₁
          ((Sublanguage.inclusion inf_le_left).reduct M₁) _ Δ θ (fun _ ↦ Empty.elim) xs ↔
        @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage M₂'
          (@LHom.reduct S _ _ (Sublanguage.inclusion inf_le_right) M₂' inst₂') _ Δ θ
          (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ f r (hΔ r u) (xs u))) := by
  let L₀ := (L₁ ⊓ L₂).toLanguage
  let i₁ : L₀ →ᴸ L₁.toLanguage := Sublanguage.inclusion inf_le_left
  let i₂ : L₀ →ᴸ L₂.toLanguage := Sublanguage.inclusion inf_le_right
  let str₁₀ : L₀.MSStructure M₁ := i₁.reduct M₁
  let γ : S → Type (max u v w) := fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)
  let val₁ : ∀ s, γ s → M₁ s := fun _ x ↦ x.val
  obtain ⟨M₂', inst₂'γ, hM₂'⟩ := isSatisfiable_flat_elementary_map_theory M₁ M₂ heq
  let inst₂' : L₂.toLanguage.MSStructure M₂' :=
    @LHom.reduct S _ _ (L₂.toLanguage.lhomWithConstants γ) M₂' inst₂'γ
  have _ : @LHom.IsExpansionOn S L₂.toLanguage L₂.toLanguage[[γ]]
      (L₂.toLanguage.lhomWithConstants γ) M₂' inst₂' inst₂'γ :=
    @LHom.isExpansionOn_reduct S _ _ (L₂.toLanguage.lhomWithConstants γ) M₂' inst₂'γ
  let f : ∀ s, s ∈ S₀ → M₁ s → M₂' s :=
    fun s hs a ↦ @constantMap S L₂.toLanguage[[γ]] M₂' inst₂'γ s (con ⟨a, hs⟩)
  refine ⟨M₂', inst₂', f, fun ψ ↦ ?_, fun {Δ} hΔ θ hθ_flat xs ↦ ?_⟩
  · let _ := inst₂'; let _ := inst₂'γ
    refine ⟨fun hψ ↦ ((L₂.toLanguage.lhomWithConstants γ).realize_onSentence ψ).mp
        (hM₂' _ (Or.inl ⟨ψ, hψ, rfl⟩)), fun hψ ↦ ?_⟩
    by_contra hnψ
    exact (((L₂.toLanguage.lhomWithConstants γ).realize_onSentence (∼ψ)).mp
      (hM₂' _ (Or.inl ⟨∼ψ, hnψ, rfl⟩))) hψ
  · let σθ : L₀[[γ]].MSSentence := evalBoundedSentence hΔ θ xs
    have hσθ_flat : σθ.IsFlatFormula S₀ := evalBoundedSentence_isFlatFormula hΔ hθ_flat xs
    have hreal₁ := @realize_evalBoundedSentence_iff S L₀ S₀ M₁ M₁ str₁₀ val₁ Δ hΔ θ xs
    let str₂'₀ : L₀.MSStructure M₂' := @LHom.reduct S _ _ i₂ M₂' inst₂'
    let val₂' : ∀ s, γ s → M₂' s := fun s c ↦ f s c.property c.val
    let inst₂'₀γ : L₀[[γ]].MSStructure M₂' := @MSStructure.withConstants S L₀ M₂' str₂'₀ γ val₂'
    have _ : @LHom.IsExpansionOn S L₀[[γ]] L₂.toLanguage[[γ]]
        (i₂.addConstants γ) M₂' inst₂'₀γ inst₂'γ :=
      isExpansionOn_addConstants_of_reduct i₂ inst₂' inst₂'γ val₂' (fun _ _ ↦ rfl)
    have hreal₂ := @realize_evalBoundedSentence_iff S L₀ S₀ M₁ M₂' str₂'₀ val₂' Δ hΔ θ xs
    let _ := inst₂'₀γ; let _ := inst₂'γ
    refine ⟨fun h₁ ↦ hreal₂.mp (((i₂.addConstants γ).realize_onSentence σθ).mp
        (hM₂' _ (Or.inr ⟨σθ, ⟨hσθ_flat, hreal₁.mpr h₁⟩, rfl⟩))), fun h₂ ↦ ?_⟩
    by_contra hn₁
    exact (((i₂.addConstants γ).realize_onSentence (∼σθ)).mp
      (hM₂' _ (Or.inr ⟨∼σθ, ⟨hσθ_flat.not, fun h ↦ hn₁ (hreal₁.mp h)⟩, rfl⟩))) (hreal₂.mpr h₂)

/-- Iterated existential quantification `exPrefix Δ₁ φ` of the leading bound variables `Δ₁` in
`BVar (Δ₁ ++ Δ₂)`, producing a bounded formula in `BVar Δ₂`. -/
private def exPrefix : ∀ (Δ₁ : List S) {Δ₂ : List S},
    L.MSBoundedFormula (fun _ ↦ Empty) (Δ₁ ++ Δ₂) → L.MSBoundedFormula (fun _ ↦ Empty) Δ₂
  | [], _, φ => φ
  | s :: Δ₁, _, φ => exPrefix Δ₁ (φ.ex s)

private lemma exPrefix_isFlatFormula {S₀ : Set S} :
    ∀ {Δ₁ Δ₂ : List S}, (∀ r, BVar Δ₁ r → r ∈ S₀) →
      ∀ {φ : L.MSBoundedFormula (fun _ ↦ Empty) (Δ₁ ++ Δ₂)},
      φ.IsFlatFormula S₀ → (exPrefix Δ₁ φ).IsFlatFormula S₀
  | [], _, _, _, hφ => hφ
  | s :: _, _, hΔ₁, _, hφ =>
    exPrefix_isFlatFormula (fun r u ↦ hΔ₁ r (.succ u)) (hφ.ex (hΔ₁ s .zero))

private lemma realize_exPrefix {M₀ : S → Type*} [L.MSStructure M₀] :
    ∀ {Δ₁ Δ₂ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) (Δ₁ ++ Δ₂))
      (xs₂ : ∀ ⦃r⦄, BVar Δ₂ r → M₀ r),
      (exPrefix Δ₁ φ).Realize (fun _ ↦ Empty.elim) xs₂ ↔
        ∃ xs₁ : ∀ r, BVar Δ₁ r → M₀ r,
          φ.Realize (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ BVar.appendVals xs₁ (fun _ w ↦ xs₂ w) r u)
  | [], _, φ, xs₂ => by
      dsimp [exPrefix]
      exact ⟨fun h ↦ Exists.intro (fun _ u ↦ by cases u) h, fun ⟨_, h⟩ ↦ h⟩
  | s :: Δ₁, _, φ, xs₂ => by
      dsimp [exPrefix]
      rw [realize_exPrefix]
      refine ⟨fun ⟨xs₁, h⟩ ↦ ?_, fun ⟨xs₁, h⟩ ↦ ?_⟩
      · obtain ⟨a, ha⟩ := MSBoundedFormula.realize_ex.mp h
        refine ⟨fun r u ↦ BVar.cons a (fun ⦃t⦄ w ↦ xs₁ t w) u, ?_⟩
        refine Eq.mp (congrArg₂ φ.Realize rfl ?_) ha
        funext r u; cases u <;> rfl
      · refine ⟨fun r u ↦ xs₁ r (.succ u), MSBoundedFormula.realize_ex.mpr ⟨xs₁ s .zero, ?_⟩⟩
        refine Eq.mp (congrArg₂ φ.Realize rfl ?_) h
        funext r u; cases u <;> rfl

private def listToBVar {S₀ : Set S} {M₀ : S → Type*} :
    ∀ (l : List (Σ s : S, PLift (s ∈ S₀) × M₀ s)) {r : S},
    BVar (l.map Sigma.fst) r → PLift (r ∈ S₀) × M₀ r
  | [], _, u => by cases u
  | p :: _, _, .zero => p.2
  | _ :: tail, _, .succ u => listToBVar tail u

private lemma mem_exists_bvar {S₀ : Set S} {M₀ : S → Type*} :
    ∀ (l : List (Σ s : S, PLift (s ∈ S₀) × M₀ s)) (p : Σ s : S, PLift (s ∈ S₀) × M₀ s),
      p ∈ l → ∃ u : BVar (l.map Sigma.fst) p.1, listToBVar l u = p.2
  | [], _, hp => by cases hp
  | _ :: tail, p, hp => by
      rcases List.mem_cons.mp hp with rfl | htail
      · exact ⟨.zero, rfl⟩
      · obtain ⟨u, hu⟩ := mem_exists_bvar tail p htail
        exact ⟨.succ u, hu⟩

private lemma appendVals_subtype_val {M₁ : S → Type*} {P : ∀ s, M₁ s → Prop} :
    ∀ (Λ Δ₂ : List S) (f₁ : ∀ t, BVar Λ t → Subtype (P t))
      (f₂ : ∀ t, BVar Δ₂ t → Subtype (P t)) {r : S} (w : BVar (Λ ++ Δ₂) r),
      (BVar.appendVals f₁ f₂ r w).val =
        BVar.appendVals (fun t z ↦ (f₁ t z).val) (fun t z ↦ (f₂ t z).val) r w
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, _, _, .zero => rfl
  | _ :: tail, Δ₂, f₁, f₂, _, .succ z =>
      appendVals_subtype_val tail Δ₂ (fun t v ↦ f₁ t (.succ v)) f₂ z

/-- Extracts an `L'`-elementary embedding `M₀ ↪ₑ[L'] M₂` from satisfaction of the complete
`M₀`-diagram along `LHom.mapConstants L' g`. -/
private noncomputable def elementaryEmbeddingOfCompleteDiagram {L' : MSLanguage.{u, v, w} S}
    {β : S → Type (max u v w)} {M₀ M₂ : S → Type (max u v w)}
    [str₀ : L'.MSStructure M₀] (inst₂_β : L'[[β]].MSStructure M₂)
    (g : ∀ s, M₀ s → β s)
    (hdiag : ∀ ξ : L'[[M₀]].MSSentence,
      @MSSentence.Realize S L'[[M₀]] M₀ (MSStructure.withConstants (fun _ x ↦ x)) ξ →
        @MSSentence.Realize S L'[[β]] M₂ inst₂_β ((LHom.mapConstants L' g).onSentence ξ)) :
    @ElementaryEmbedding S L' M₀ M₂ str₀
      (@LHom.reduct S L' L'[[β]] (L'.lhomWithConstants β) M₂ inst₂_β) := by
  let inst₂ : L'.MSStructure M₂ :=
    @LHom.reduct S L' L'[[β]] (L'.lhomWithConstants β) M₂ inst₂_β
  have _ : @LHom.IsExpansionOn S L' L'[[β]] (L'.lhomWithConstants β) M₂ inst₂ inst₂_β :=
    @LHom.isExpansionOn_reduct S L' L'[[β]] (L'.lhomWithConstants β) M₂ inst₂_β
  let jFun : ∀ s, M₀ s → M₂ s :=
    fun s x ↦ @constantMap S L'[[β]] M₂ inst₂_β s (con (g s x))
  let inst₀_M₀ : L'[[M₀]].MSStructure M₀ := MSStructure.withConstants (L := L') (fun _ x ↦ x)
  let inst₂_M₀ : L'[[M₀]].MSStructure M₂ := @MSStructure.withConstants S L' M₂ inst₂ M₀ jFun
  have _ : @LHom.IsExpansionOn S L'[[M₀]] L'[[β]] (LHom.mapConstants L' g)
      M₂ inst₂_M₀ inst₂_β :=
    isExpansionOn_mapConstants_of_reduct g inst₂ inst₂_β jFun (fun _ _ ↦ rfl)
  let _ := inst₂
  refine { toFun := jFun, map_formula' := fun {Δ₀} φ v ↦ ?_ }
  let σ_v : L'[[M₀]].MSSentence :=
    MSSentence.constantsVarsEquiv.symm (φ.relabelFree fun ⦃s⦄ u ↦ v s u)
  have h₀ : @MSSentence.Realize S L'[[M₀]] M₀ inst₀_M₀ σ_v ↔ φ.Realize v := by
    rw [← @MSSentence.realize_constantsVarsEquiv S L' M₀ M₀ str₀ (fun _ x ↦ x) σ_v,
      show MSSentence.constantsVarsEquiv σ_v = (φ.relabelFree fun ⦃s⦄ u ↦ v s u) from
        _root_.Equiv.apply_symm_apply _ _]
    exact MSBoundedFormula.realize_relabelFree
  have h₂ : @MSSentence.Realize S L'[[M₀]] M₂ inst₂_M₀ σ_v ↔
      @MSFormula.Realize S L' M₂ inst₂ (BVar Δ₀) φ (fun s a ↦ jFun s (v s a)) := by
    rw [← @MSSentence.realize_constantsVarsEquiv S L' M₀ M₂ inst₂ jFun σ_v,
      show MSSentence.constantsVarsEquiv σ_v = (φ.relabelFree fun ⦃s⦄ u ↦ v s u) from
        _root_.Equiv.apply_symm_apply _ _]
    exact MSBoundedFormula.realize_relabelFree
  let _ := inst₂_M₀; let _ := inst₂_β
  refine ⟨fun h ↦ ?_, fun h ↦ h₂.mp (((LHom.mapConstants L' g).realize_onSentence σ_v).mp
      (hdiag σ_v (h₀.mpr h)))⟩
  by_contra hn₀
  exact (((LHom.mapConstants L' g).realize_onSentence (∼σ_v)).mp
    (hdiag (∼σ_v) fun h' ↦ hn₀ (h₀.mp h'))) (h₂.mpr h)

/-- Given an `S₀`-flat sentence `σ_conj` realized in `M₁` and a finite list `eqList` of elements of
`M₀` on sorts in `S₀`, constructs an `M₀`-interpretation `val₀_γ₁` of the `S₀`-constants of `M₁`
realizing `σ_conj` and sending each `e₀ p` back to `p`. -/
private lemma exists_step_constant_interp
    {L₁ L₂ : L.Sublanguage} {S₀ : Set S}
    (M₀ M₁ : S → Type (max u v w))
    [L₂.toLanguage.MSStructure M₀] [L₁.toLanguage.MSStructure M₁]
    (e₀ : ∀ s, s ∈ S₀ → M₀ s → M₁ s)
    (he₀ : ∀ {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
      (θ : (L₁ ⊓ L₂).toLanguage.MSBoundedFormula (fun _ ↦ Empty) Δ),
      θ.IsFlatFormula S₀ → ∀ (xs : ∀ ⦃r⦄, BVar Δ r → M₀ r),
      @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage M₀
        ((Sublanguage.inclusion inf_le_right).reduct M₀) _ Δ θ (fun _ ↦ Empty.elim) xs ↔
      @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage M₁
        ((Sublanguage.inclusion inf_le_left).reduct M₁) _ Δ θ
        (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ e₀ r (hΔ r u) (xs u)))
    {σ_conj : (L₁ ⊓ L₂).toLanguage[[fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)]].MSSentence}
    (hσ_flat : σ_conj.IsFlatFormula S₀)
    (hσ_M₁ : @MSSentence.Realize S _ M₁
      (@MSStructure.withConstants S (L₁ ⊓ L₂).toLanguage M₁
        ((Sublanguage.inclusion inf_le_left).reduct M₁) _ (fun _ y ↦ y.val)) σ_conj)
    (eqList : List (Σ s : S, PLift (s ∈ S₀) × M₀ s)) :
    ∃ val₀_γ₁ : ∀ r, Subtype (fun (_ : M₁ r) ↦ r ∈ S₀) → M₀ r,
      @MSSentence.Realize S _ M₀
        (@MSStructure.withConstants S (L₁ ⊓ L₂).toLanguage M₀
          ((Sublanguage.inclusion inf_le_right).reduct M₀) _ val₀_γ₁) σ_conj ∧
      ∀ p ∈ eqList, val₀_γ₁ p.1 ⟨e₀ p.1 p.2.1.down p.2.2, p.2.1.down⟩ = p.2.2 := by
  let L₀ := (L₁ ⊓ L₂).toLanguage
  let str₀₀ : L₀.MSStructure M₀ := (Sublanguage.inclusion inf_le_right).reduct M₀
  let str₁₀ : L₀.MSStructure M₁ := (Sublanguage.inclusion inf_le_left).reduct M₁
  let γ₁ : S → Type (max u v w) := fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)
  have hne₀ : ∀ r, γ₁ r → Nonempty (M₀ r) := by
    intro r ⟨y₁, hr⟩
    let θ_ne : L₀.MSBoundedFormula (fun _ ↦ Empty) [] :=
      MSBoundedFormula.ex r (.equal (.var (Sum.inr BVar.zero)) (.var (Sum.inr BVar.zero)))
    have hθ_M₁ : @MSBoundedFormula.Realize S L₀ M₁ str₁₀ _ [] θ_ne (fun _ ↦ Empty.elim)
        (fun ⦃r'⦄ u ↦ e₀ r' (by cases u) (BVar.elimNil u)) := by
      let _ := str₁₀; exact MSBoundedFormula.realize_ex.mpr ⟨y₁, rfl⟩
    have hθ_M₀ := (he₀ (fun _ u ↦ by cases u) θ_ne
      (.ex hr (.equal (.var hr _) (.var hr _))) BVar.elimNil).mpr hθ_M₁
    let _ := str₀₀; obtain ⟨x₀, _⟩ := MSBoundedFormula.realize_ex.mp hθ_M₀; exact ⟨x₀⟩
  obtain ⟨Δ₁, g₁, ψ₀, hΔ₁_S₀, hψ₀_flat, hψ₀_eq, hψ₀_M₁⟩ :=
    @exists_flat_bvar_decomp S L₀ S₀ M₁ str₁₀ σ_conj hσ_flat hσ_M₁
  let Δ₂ : List S := eqList.map Sigma.fst
  have hΔ₂_S₀ : ∀ r, BVar Δ₂ r → r ∈ S₀ := fun r u ↦ (listToBVar eqList u).1.down
  let x₀_val : ∀ r, BVar Δ₂ r → M₀ r := fun r u ↦ (listToBVar eqList u).2
  let g₂ : ∀ r, BVar Δ₂ r → γ₁ r := fun r u ↦ ⟨e₀ r (hΔ₂_S₀ r u) (x₀_val r u), hΔ₂_S₀ r u⟩
  let g_all : ∀ r, BVar (Δ₁ ++ Δ₂) r → γ₁ r := BVar.appendVals (fun r u ↦ @g₁ r u) g₂
  let k_val : ∀ r, BVar (Δ₁ ++ Δ₂) r → M₁ r :=
    BVar.appendVals (fun r u ↦ (@g₁ r u).val) (fun r u ↦ (g₂ r u).val)
  have hk_eq : ∀ r u, (g_all r u).val = k_val r u :=
    fun _ u ↦ appendVals_subtype_val Δ₁ Δ₂ (fun r w ↦ @g₁ r w) g₂ u
  let ψ_bd : L₀.MSBoundedFormula (fun _ ↦ Empty) (Δ₁ ++ Δ₂) :=
    ψ₀.mapVars fun ⦃_⦄ x ↦ x.elim (fun u ↦ Sum.inr (BVar.inlAppend u)) fun u ↦ by cases u
  let ψ_full : L₀.MSBoundedFormula (fun _ ↦ Empty) (Δ₁ ++ Δ₂) :=
    ψ_bd ⊓ kernelEqFormula (L := L₀) k_val
  have hΔ_all : ∀ r, BVar (Δ₁ ++ Δ₂) r → r ∈ S₀ :=
    fun r u ↦ (BVar.appendVals (fun r w ↦ PLift.up (hΔ₁_S₀ r w))
      (fun r w ↦ PLift.up (hΔ₂_S₀ r w)) r u).down
  have hψ_full_flat : ψ_full.IsFlatFormula S₀ :=
    ((MSBoundedFormula.isFlatFormula_mapVars_iff _ ψ₀).mpr hψ₀_flat).inf
      (kernelEqFormula_isFlatFormula hΔ_all k_val)
  have hex_M₁ : @MSBoundedFormula.Realize S L₀ M₁ str₁₀ _ Δ₂ (exPrefix Δ₁ ψ_full)
      (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ e₀ r (hΔ₂_S₀ r u) (x₀_val r u)) := by
    let _ := str₁₀
    refine (realize_exPrefix ψ_full _).mpr ⟨fun r u ↦ (@g₁ r u).val, ?_⟩
    rw [MSBoundedFormula.realize_inf]
    refine ⟨?_, (realize_kernelEqFormula_iff _ _).mpr fun _ _ h ↦ h⟩
    dsimp only [ψ_bd]; rw [MSBoundedFormula.realize_mapVars]
    refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀) ?_ ?_) hψ₀_M₁
    · funext r u; simp
    · funext r u; cases u
  have hex_M₀ : @MSBoundedFormula.Realize S L₀ M₀ str₀₀ _ Δ₂ (exPrefix Δ₁ ψ_full)
      (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ x₀_val r u) :=
    (he₀ hΔ₂_S₀ (exPrefix Δ₁ ψ_full) (exPrefix_isFlatFormula hΔ₁_S₀ hψ_full_flat) _).mpr hex_M₁
  obtain ⟨xs₁, hxs₁⟩ := by let _ := str₀₀; exact (realize_exPrefix ψ_full _).mp hex_M₀
  let xs_all : ∀ r, BVar (Δ₁ ++ Δ₂) r → M₀ r := BVar.appendVals xs₁ x₀_val
  have ⟨hxs_ψ, hxs_ker⟩ :
      @MSBoundedFormula.Realize S L₀ M₀ str₀₀ _ (Δ₁ ++ Δ₂) ψ_bd
        (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ xs_all r u) ∧
      (∀ {r : S} (u v : BVar (Δ₁ ++ Δ₂) r),
        k_val r u = k_val r v → xs_all r u = xs_all r v) := by
    let _ := str₀₀; rwa [MSBoundedFormula.realize_inf, realize_kernelEqFormula_iff] at hxs₁
  obtain ⟨val₀_γ₁, hval₀_all, hσ_M₀⟩ := @exists_withConstants_realize_of_bvar S L₀ γ₁ M₀ str₀₀ hne₀
    σ_conj Δ₁ (Δ₁ ++ Δ₂) g₁ ψ₀ hψ₀_eq g_all xs_all (fun ⦃_⦄ u ↦ BVar.inlAppend u)
    (fun r u ↦ by simp [g_all]) hxs_ψ
    (fun u v h ↦ hxs_ker u v (by rw [← hk_eq, ← hk_eq, h]))
  refine ⟨val₀_γ₁, hσ_M₀, fun p hp ↦ ?_⟩
  obtain ⟨u₂, hu₂⟩ := mem_exists_bvar eqList p hp
  have hg₂_eq : g_all p.1 (BVar.inrAppend Δ₁ u₂) = ⟨e₀ p.1 p.2.1.down p.2.2, p.2.1.down⟩ := by
    simp [g_all, g₂, x₀_val, hu₂]
  rw [← hg₂_eq, hval₀_all]
  simp [xs_all, x₀_val, hu₂]

/-- Finite satisfiability of the combined elementary-diagram and flat-diagram step theory. -/
private lemma isSatisfiable_flat_elementary_step_theory
    {L₁ L₂ : L.Sublanguage} {S₀ : Set S}
    (M₀ M₁ : S → Type (max u v w))
    [strM₀ : L₂.toLanguage.MSStructure M₀] [strM₁ : L₁.toLanguage.MSStructure M₁]
    (e₀ : ∀ s, s ∈ S₀ → M₀ s → M₁ s)
    (he₀ : ∀ {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
      (θ : (L₁ ⊓ L₂).toLanguage.MSBoundedFormula (fun _ ↦ Empty) Δ),
      θ.IsFlatFormula S₀ → ∀ (xs : ∀ ⦃r⦄, BVar Δ r → M₀ r),
      @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage M₀
        ((Sublanguage.inclusion inf_le_right).reduct M₀) _ Δ θ (fun _ ↦ Empty.elim) xs ↔
      @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage M₁
        ((Sublanguage.inclusion inf_le_left).reduct M₁) _ Δ θ
        (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ e₀ r (hΔ r u) (xs u))) :
    let L₀ := (L₁ ⊓ L₂).toLanguage
    let γ₁ := fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)
    let β := fun s ↦ M₀ s ⊕ γ₁ s
    let inlMap : L₂.toLanguage[[M₀]] →ᴸ L₂.toLanguage[[β]] :=
      LHom.mapConstants L₂.toLanguage fun _ x ↦ Sum.inl x
    let inrMap : L₀[[γ₁]] →ᴸ L₂.toLanguage[[β]] :=
      (LHom.mapConstants L₂.toLanguage fun _ y ↦ Sum.inr y).comp
        ((Sublanguage.inclusion inf_le_right).addConstants γ₁)
    MSTheory.IsSatisfiable
      (inlMap.onTheory (@MSLanguage.completeTheory S L₂.toLanguage[[M₀]] M₀
          (MSStructure.withConstants (L := L₂.toLanguage) (fun _ x ↦ x))) ∪
        inrMap.onTheory { σ | σ.IsFlatFormula S₀ ∧ @MSSentence.Realize S L₀[[γ₁]] M₁
          (@MSStructure.withConstants S L₀ M₁
            ((Sublanguage.inclusion inf_le_left).reduct M₁) γ₁ (fun _ y ↦ y.val)) σ } ∪
        { χ | ∃ (s : S) (hs : s ∈ S₀) (x : M₀ s),
            χ = MSBoundedFormula.equal
              (conTerm (L := L₂.toLanguage) (α := β) (β := fun _ ↦ Empty ⊕ BVar [] _)
                (Sum.inr ⟨e₀ s hs x, hs⟩))
              (conTerm (L := L₂.toLanguage) (α := β) (β := fun _ ↦ Empty ⊕ BVar [] _)
                (Sum.inl x)) }) := by
  classical
  let L₀ := (L₁ ⊓ L₂).toLanguage
  let i₁ : L₀ →ᴸ L₁.toLanguage := Sublanguage.inclusion inf_le_left
  let i₂ : L₀ →ᴸ L₂.toLanguage := Sublanguage.inclusion inf_le_right
  let str₀₀ : L₀.MSStructure M₀ := i₂.reduct M₀
  let str₁₀ : L₀.MSStructure M₁ := i₁.reduct M₁
  let γ₁ : S → Type (max u v w) := fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)
  let β : S → Type (max u v w) := fun s ↦ M₀ s ⊕ γ₁ s
  let inst₁γ : L₀[[γ₁]].MSStructure M₁ :=
    @MSStructure.withConstants S L₀ M₁ str₁₀ γ₁ (fun _ y ↦ y.val)
  let Diag₁ : Set L₀[[γ₁]].MSSentence :=
    { σ | σ.IsFlatFormula S₀ ∧ @MSSentence.Realize S L₀[[γ₁]] M₁ inst₁γ σ }
  let inst₀_M₀ : L₂.toLanguage[[M₀]].MSStructure M₀ :=
    MSStructure.withConstants (L := L₂.toLanguage) (fun _ x ↦ x)
  let inlMap : L₂.toLanguage[[M₀]] →ᴸ L₂.toLanguage[[β]] :=
    LHom.mapConstants L₂.toLanguage fun _ x ↦ Sum.inl x
  let inrMap : L₀[[γ₁]] →ᴸ L₂.toLanguage[[β]] :=
    (LHom.mapConstants L₂.toLanguage fun _ y ↦ Sum.inr y).comp (i₂.addConstants γ₁)
  let eqLinks : Set L₂.toLanguage[[β]].MSSentence :=
    { χ | ∃ (s : S) (hs : s ∈ S₀) (x : M₀ s),
        χ = MSBoundedFormula.equal
          (conTerm (L := L₂.toLanguage) (α := β) (β := fun _ ↦ Empty ⊕ BVar [] _)
            (Sum.inr ⟨e₀ s hs x, hs⟩))
          (conTerm (L := L₂.toLanguage) (α := β) (β := fun _ ↦ Empty ⊕ BVar [] _)
            (Sum.inl x)) }
  rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
  intro F hF
  let F_diag : Finset L₂.toLanguage[[β]].MSSentence := F.filter fun χ ↦ χ ∈ inrMap.onTheory Diag₁
  let F_eq : Finset L₂.toLanguage[[β]].MSSentence := F.filter fun χ ↦ χ ∈ eqLinks
  choose σf hσf_in hσf_eq using fun χ : ↥F_diag ↦ (Finset.mem_filter.mp χ.property).2
  have hce : ∀ χ : ↥F_eq, ∃ (p : Σ s : S, PLift (s ∈ S₀) × M₀ s),
      χ.val = MSBoundedFormula.equal
        (conTerm (L := L₂.toLanguage) (Sum.inr ⟨e₀ p.1 p.2.1.down p.2.2, p.2.1.down⟩))
        (conTerm (L := L₂.toLanguage) (Sum.inl p.2.2)) := fun χ ↦ by
    obtain ⟨s, hs, x, hx⟩ := (Finset.mem_filter.mp χ.property).2; exact ⟨⟨s, PLift.up hs, x⟩, hx⟩
  choose pf hpf_eq using hce
  let σ_conj : L₀[[γ₁]].MSSentence := MSBoundedFormula.listInf (F_diag.attach.toList.map σf)
  have hσ_flat : σ_conj.IsFlatFormula S₀ :=
    MSBoundedFormula.IsFlatFormula.listInf fun s hs ↦ by
      rcases List.mem_map.mp hs with ⟨χ, _, rfl⟩; exact (hσf_in χ).1
  have hσ_M₁ : @MSSentence.Realize S L₀[[γ₁]] M₁ inst₁γ σ_conj := by
    let _ := inst₁γ
    change MSBoundedFormula.Realize σ_conj (fun _ ↦ Empty.elim) BVar.elimNil
    rw [MSBoundedFormula.realize_listInf]
    intro s hs; rcases List.mem_map.mp hs with ⟨χ, _, rfl⟩; exact (hσf_in χ).2
  let eqList : List (Σ s : S, PLift (s ∈ S₀) × M₀ s) := F_eq.attach.toList.map pf
  obtain ⟨val₀_γ₁, hσ_M₀, hval₀_eq⟩ :=
    exists_step_constant_interp M₀ M₁ e₀ he₀ hσ_flat hσ_M₁ eqList
  let val₀_β : ∀ r, β r → M₀ r := fun r ↦ Sum.elim id (val₀_γ₁ r)
  let inst₀_β : L₂.toLanguage[[β]].MSStructure M₀ :=
    MSStructure.withConstants (L := L₂.toLanguage) val₀_β
  let inst₀_γ₁ : L₀[[γ₁]].MSStructure M₀ := @MSStructure.withConstants S L₀ M₀ str₀₀ γ₁ val₀_γ₁
  have _ : @LHom.IsExpansionOn S L₂.toLanguage L₂.toLanguage[[β]]
      (L₂.toLanguage.lhomWithConstants β) M₀ strM₀ inst₀_β :=
    LHom.isExpansionOn_withConstants val₀_β
  have _ : @LHom.IsExpansionOn S L₂.toLanguage[[M₀]] L₂.toLanguage[[β]]
      inlMap M₀ inst₀_M₀ inst₀_β :=
    isExpansionOn_mapConstants_of_reduct (fun _ x ↦ Sum.inl x) strM₀ inst₀_β
      (fun _ x ↦ x) (fun _ _ ↦ rfl)
  have _ : @LHom.IsExpansionOn S L₀[[γ₁]] L₂.toLanguage[[β]]
      inrMap M₀ inst₀_γ₁ inst₀_β :=
    isExpansionOn_comp_addConstants i₂ (fun _ y ↦ Sum.inr y) strM₀ inst₀_β val₀_γ₁ (fun _ _ ↦ rfl)
  refine ⟨M₀, inst₀_β, fun χ hχ ↦ ?_⟩
  rcases hF hχ with (⟨ξ, hξ, rfl⟩ | hD) | hEq
  · let _ := inst₀_M₀; let _ := inst₀_β; exact (inlMap.realize_onSentence ξ).mpr hξ
  · have hχ_fd : χ ∈ F_diag := Finset.mem_filter.mpr ⟨hχ, hD⟩
    have heq_χ : inrMap.onSentence (σf ⟨χ, hχ_fd⟩) = χ := hσf_eq ⟨χ, hχ_fd⟩
    rw [← heq_χ]
    let _ := inst₀_γ₁; let _ := inst₀_β
    refine (inrMap.realize_onSentence _).mpr ?_
    change MSBoundedFormula.Realize σ_conj (fun _ ↦ Empty.elim) BVar.elimNil at hσ_M₀
    rw [MSBoundedFormula.realize_listInf] at hσ_M₀
    exact hσ_M₀ _
      (List.mem_map.mpr ⟨⟨χ, hχ_fd⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
  · have hχ_fe : χ ∈ F_eq := Finset.mem_filter.mpr ⟨hχ, hEq⟩
    let p := pf ⟨χ, hχ_fe⟩
    have hχ_eq : χ = _ := hpf_eq ⟨χ, hχ_fe⟩
    rw [hχ_eq]
    let _ := inst₀_β
    exact hval₀_eq p
      (List.mem_map.mpr ⟨⟨χ, hχ_fe⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)

/-- One-step elementary extension in `L₂` together with an `(L₁ ⊓ L₂)`-flat elementary map from
`M₁` extending a prior `(L₁ ⊓ L₂)`-flat elementary map `e₀ : ∀ s, s ∈ S₀ → M₀ s → M₁ s`. -/
theorem exists_flat_elementary_step
    {L₁ L₂ : L.Sublanguage} {S₀ : Set S}
    (M₀ M₁ : S → Type (max u v w))
    [L₂.toLanguage.MSStructure M₀] [L₁.toLanguage.MSStructure M₁]
    (e₀ : ∀ s, s ∈ S₀ → M₀ s → M₁ s)
    (he₀ : ∀ {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
      (θ : (L₁ ⊓ L₂).toLanguage.MSBoundedFormula (fun _ ↦ Empty) Δ),
      θ.IsFlatFormula S₀ → ∀ (xs : ∀ ⦃r⦄, BVar Δ r → M₀ r),
      @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage M₀
        ((Sublanguage.inclusion inf_le_right).reduct M₀) _ Δ θ (fun _ ↦ Empty.elim) xs ↔
      @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage M₁
        ((Sublanguage.inclusion inf_le_left).reduct M₁) _ Δ θ
        (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ e₀ r (hΔ r u) (xs u))) :
    ∃ (M₂ : S → Type (max u v w)) (inst₂ : L₂.toLanguage.MSStructure M₂)
      (j : @ElementaryEmbedding S L₂.toLanguage M₀ M₂ _ inst₂)
      (f : ∀ s, s ∈ S₀ → M₁ s → M₂ s),
      (∀ s (hs : s ∈ S₀) (x : M₀ s), f s hs (e₀ s hs x) = j.toFun s x) ∧
      (∀ {Δ : List S} (hΔ : ∀ r, BVar Δ r → r ∈ S₀)
        (θ : (L₁ ⊓ L₂).toLanguage.MSBoundedFormula (fun _ ↦ Empty) Δ),
        θ.IsFlatFormula S₀ → ∀ (xs : ∀ ⦃r⦄, BVar Δ r → M₁ r),
        @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage M₁
          ((Sublanguage.inclusion inf_le_left).reduct M₁) _ Δ θ (fun _ ↦ Empty.elim) xs ↔
        @MSBoundedFormula.Realize S (L₁ ⊓ L₂).toLanguage M₂
          (@LHom.reduct S _ _ (Sublanguage.inclusion inf_le_right) M₂ inst₂) _ Δ θ
          (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ f r (hΔ r u) (xs u))) := by
  let L₀ := (L₁ ⊓ L₂).toLanguage
  let i₁ : L₀ →ᴸ L₁.toLanguage := Sublanguage.inclusion inf_le_left
  let i₂ : L₀ →ᴸ L₂.toLanguage := Sublanguage.inclusion inf_le_right
  let str₁₀ : L₀.MSStructure M₁ := i₁.reduct M₁
  let γ₁ : S → Type (max u v w) := fun s ↦ Subtype (fun (_ : M₁ s) ↦ s ∈ S₀)
  let β : S → Type (max u v w) := fun s ↦ M₀ s ⊕ γ₁ s
  let val₁ : ∀ s, γ₁ s → M₁ s := fun _ y ↦ y.val
  let inrMap : L₀[[γ₁]] →ᴸ L₂.toLanguage[[β]] :=
    (LHom.mapConstants L₂.toLanguage fun _ y ↦ Sum.inr y).comp (i₂.addConstants γ₁)
  obtain ⟨M₂, inst₂_β, hM₂⟩ := isSatisfiable_flat_elementary_step_theory M₀ M₁ e₀ he₀
  let inst₂ : L₂.toLanguage.MSStructure M₂ :=
    @LHom.reduct S _ _ (L₂.toLanguage.lhomWithConstants β) M₂ inst₂_β
  have _ : @LHom.IsExpansionOn S L₂.toLanguage L₂.toLanguage[[β]]
      (L₂.toLanguage.lhomWithConstants β) M₂ inst₂ inst₂_β :=
    @LHom.isExpansionOn_reduct S _ _ (L₂.toLanguage.lhomWithConstants β) M₂ inst₂_β
  let j := elementaryEmbeddingOfCompleteDiagram inst₂_β (fun _ x ↦ Sum.inl x)
    fun ξ hξ ↦ hM₂ _ (Or.inl (Or.inl ⟨ξ, hξ, rfl⟩))
  let f : ∀ s, s ∈ S₀ → M₁ s → M₂ s :=
    fun s hs y ↦ @constantMap S L₂.toLanguage[[β]] M₂ inst₂_β s (con (Sum.inr ⟨y, hs⟩))
  refine ⟨M₂, inst₂, j, f, fun s hs x ↦ ?_, fun {Δ} hΔ θ hθ_flat xs ↦ ?_⟩
  · let _ := inst₂_β
    have hcon : ∀ c : β s,
        MSTerm.realize (L := L₂.toLanguage[[β]]) (M := M₂)
          (fun r ↦ Sum.elim Empty.elim (@BVar.elimNil S M₂ r))
          (conTerm (L := L₂.toLanguage) (α := β) (β := fun r ↦ Empty ⊕ BVar [] r) c) =
        constantMap (L := L₂.toLanguage[[β]]) (M := M₂) (con c) := fun c ↦
      congrArg (MSStructure.funMap (L := L₂.toLanguage[[β]]) (con c)) (funext fun i ↦ i.elim0)
    have heq' := hM₂ _ (Or.inr ⟨s, hs, x, rfl⟩)
    change MSTerm.realize (fun r ↦ Sum.elim Empty.elim (@BVar.elimNil S M₂ r)) _ =
      MSTerm.realize (fun r ↦ Sum.elim Empty.elim (@BVar.elimNil S M₂ r)) _ at heq'
    rwa [hcon, hcon] at heq'
  · let σθ : L₀[[γ₁]].MSSentence := evalBoundedSentence hΔ θ xs
    have hσθ_flat : σθ.IsFlatFormula S₀ := evalBoundedSentence_isFlatFormula hΔ hθ_flat xs
    have hreal₁ := @realize_evalBoundedSentence_iff S L₀ S₀ M₁ M₁ str₁₀ val₁ Δ hΔ θ xs
    let str₂₀ : L₀.MSStructure M₂ := @LHom.reduct S _ _ i₂ M₂ inst₂
    let val₂ : ∀ s, γ₁ s → M₂ s := fun s c ↦ f s c.property c.val
    let inst₂_γ₁ : L₀[[γ₁]].MSStructure M₂ := @MSStructure.withConstants S L₀ M₂ str₂₀ γ₁ val₂
    have _ : @LHom.IsExpansionOn S L₀[[γ₁]] L₂.toLanguage[[β]]
        inrMap M₂ inst₂_γ₁ inst₂_β :=
      isExpansionOn_comp_addConstants i₂ (fun _ y ↦ Sum.inr y) inst₂ inst₂_β val₂ (fun _ _ ↦ rfl)
    have hreal₂ := @realize_evalBoundedSentence_iff S L₀ S₀ M₁ M₂ str₂₀ val₂ Δ hΔ θ xs
    let _ := inst₂_γ₁; let _ := inst₂_β
    refine ⟨fun h₁ ↦ hreal₂.mp ((inrMap.realize_onSentence σθ).mp
        (hM₂ _ (Or.inl (Or.inr ⟨σθ, ⟨hσθ_flat, hreal₁.mpr h₁⟩, rfl⟩)))), fun h₂ ↦ ?_⟩
    by_contra hn₁
    exact ((inrMap.realize_onSentence (∼σθ)).mp
      (hM₂ _ (Or.inl (Or.inr ⟨∼σθ, ⟨hσθ_flat.not, fun h ↦ hn₁ (hreal₁.mp h)⟩, rfl⟩))))
      (hreal₂.mpr h₂)

end FirstOrder.MSLanguage

end FlatElementaryStep
