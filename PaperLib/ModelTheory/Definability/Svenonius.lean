module

public import PaperLib.ModelTheory.Saturation.ElementaryChain
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Satisfiability

import PaperLib.ModelTheory.Semantics.Diagram.Basic

/-!
# Svenonius's Definability Theorem

This module proves Svenonius's definability theorem for arbitrary single-sorted first-order
languages $L : \mathrm{Language}.\{u, v\}$ and structures $M : \mathrm{Type}\,w$ strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `FirstOrder.Language.addRelLang`, `FirstOrder.Language.addRelSymb`,
  `FirstOrder.Language.addRelLHom`, `FirstOrder.Language.addRelStructure`,
  `FirstOrder.Language.addRelPred`: expansion $L \cup \{P\}$ of a language $L$ by a fresh $n$-ary
  relation symbol $P$ at the same universe levels $(u, v)$.
- `FirstOrder.Language.exists_mixed_elementary_amalgamation`: mixed elementary amalgamation for an
  $(L \cup \{P\})$-structure $M_1$ and an $L$-structure $M_2$ sharing the same $L$-type on tuples
  $a : J \to M_1$ and $b : J \to M_2$.
- `FirstOrder.Language.svenonius_exists_equiv_not_preserve`,
  `FirstOrder.Language.svenonius_forward`,
  `FirstOrder.Language.svenonius_iff`: Svenonius's theorem characterizing $\emptyset$-definability
  of $R \subseteq M^n$ in $M$ via invariance of $S$ under all $L$-automorphisms of all
  $(L \cup \{P\})$-elementarily equivalent models $(N, S) \equiv_{L \cup \{P\}} (M, R)$ in
  $\mathrm{Type}\,(\max u\,v\,w)$.

## References

* Mike Stannett, *Definability from Factorised Symmetry in Ultrapowers*, arXiv:2607.29366 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

universe u v w z

section AddRelLang

/-- Expansion of `L : Language.{u, v}` by a single fresh `n`-ary relation symbol `P` at the same
universe levels `(u, v)`. -/
@[expose] def addRelLang (L : Language.{u, v}) (n : ℕ) : Language.{u, v} where
  Functions := L.Functions
  Relations m := L.Relations m ⊕ ULift.{v} { _u : Unit // m = n }

/-- The fresh `n`-ary relation symbol in `addRelLang L n`. -/
@[expose] def addRelSymb (L : Language.{u, v}) (n : ℕ) : (addRelLang L n).Relations n :=
  Sum.inr (ULift.up ⟨(), rfl⟩)

/-- Canonical inclusion `L →ᴸ addRelLang L n`. -/
@[expose] def addRelLHom (L : Language.{u, v}) (n : ℕ) : L →ᴸ addRelLang L n where
  onFunction := fun {_} f ↦ f
  onRelation := fun {_} r ↦ Sum.inl r

/-- Expanded `(addRelLang L n)`-structure on an `L`-structure `M` interpreting `addRelSymb L n` as
`R : Set (Fin n → M)`. -/
@[expose, instance_reducible]
def addRelStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (R : Set (Fin n → M)) : (addRelLang L n).Structure M where
  funMap := fun {_} f xs ↦ Structure.funMap (L := L) f xs
  RelMap {_} r xs :=
    match r with
    | Sum.inl r₀ => Structure.RelMap r₀ xs
    | Sum.inr u => (xs ∘ Fin.cast u.down.property.symm) ∈ R

/-- The predicate interpreting `addRelSymb L n` in an `(addRelLang L n)`-structure `N`. -/
@[expose] def addRelPred (L : Language.{u, v}) {n : ℕ} (N : Type*)
    [(addRelLang L n).Structure N] : Set (Fin n → N) :=
  { x | Structure.RelMap (addRelSymb L n) x }

@[simp]
theorem relMap_addRelSymb_addRelStructure (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {n : ℕ} (R : Set (Fin n → M)) (x : Fin n → M) :
    let _ := addRelStructure L M R
    Structure.RelMap (addRelSymb L n) x ↔ x ∈ R :=
  Iff.rfl

@[simp]
theorem addRelPred_addRelStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (R : Set (Fin n → M)) :
    @addRelPred L n M (addRelStructure L M R) = R :=
  rfl

theorem addRelLHom_isExpansionOn (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (R : Set (Fin n → M)) :
    let _ := addRelStructure L M R
    (addRelLHom L n).IsExpansionOn M :=
  let _ := addRelStructure L M R
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem addRelLHom_reduct_isExpansionOn {L : Language.{u, v}} {n : ℕ} (N : Type w)
    [(addRelLang L n).Structure N] :
    let _ := (addRelLHom L n).reduct N
    (addRelLHom L n).IsExpansionOn N :=
  LHom.isExpansionOn_reduct (addRelLHom L n) N

@[simp]
theorem addRelStructure_reduct {L : Language.{u, v}} {n : ℕ} (N : Type w)
    [instN : (addRelLang L n).Structure N] :
    @addRelStructure L N ((addRelLHom L n).reduct N) n (addRelPred L N) = instN := by
  let _ := (addRelLHom L n).reduct N
  have _ := addRelLHom_reduct_isExpansionOn (L := L) (n := n) N
  ext m r xs
  · have h := @LHom.map_onFunction L (addRelLang L n) (addRelLHom L n) N _ instN _ m r xs
    dsimp only [addRelLHom] at h
    exact h.symm
  · rcases r with r₀ | ⟨⟨⟨⟩, rfl⟩⟩
    · have h := @LHom.map_onRelation L (addRelLang L n) (addRelLHom L n) N _ instN _ m r₀ xs
      dsimp only [addRelLHom] at h
      exact Iff.of_eq h.symm
    · rfl

private def reductElementaryEmbedding {L : Language.{u, v}} {n : ℕ} {M₁ M₂ : Type*}
    [(addRelLang L n).Structure M₁] [(addRelLang L n).Structure M₂]
    (e : M₁ ↪ₑ[addRelLang L n] M₂) :
    let _ := (addRelLHom L n).reduct M₁
    let _ := (addRelLHom L n).reduct M₂
    M₁ ↪ₑ[L] M₂ :=
  let _ := (addRelLHom L n).reduct M₁
  let _ := (addRelLHom L n).reduct M₂
  have _ : (addRelLHom L n).IsExpansionOn M₁ := LHom.isExpansionOn_reduct (addRelLHom L n) M₁
  have _ : (addRelLHom L n).IsExpansionOn M₂ := LHom.isExpansionOn_reduct (addRelLHom L n) M₂
  { toFun := e
    map_formula' := fun {_} φ v ↦ by
      rw [← LHom.realize_onFormula (addRelLHom L n) φ,
        ← LHom.realize_onFormula (addRelLHom L n) φ]
      exact e.map_formula ((addRelLHom L n).onFormula φ) v }

end AddRelLang

section ConstSupport

private def termConsts {L : Language.{u, v}} {α β : Type*} [DecidableEq α] :
    L[[α]].Term β → Finset α
  | .var _ => ∅
  | .func (Sum.inl _) ts => Finset.univ.biUnion fun i ↦ termConsts (ts i)
  | .func (l := 0) (Sum.inr c) _ => {c}
  | .func (l := _ + 1) (Sum.inr e) _ => PEmpty.elim e

private def boundedFormulaConsts {L : Language.{u, v}} {α β : Type*} [DecidableEq α] :
    ∀ {k : ℕ}, L[[α]].BoundedFormula β k → Finset α
  | _, .falsum => ∅
  | _, .equal t₁ t₂ => termConsts t₁ ∪ termConsts t₂
  | _, .rel _ ts => Finset.univ.biUnion fun i ↦ termConsts (ts i)
  | _, .imp φ₁ φ₂ => boundedFormulaConsts φ₁ ∪ boundedFormulaConsts φ₂
  | _, .all φ => boundedFormulaConsts φ

private theorem lhomWithConstantsMap_onTerm_congr {L : Language.{u, v}} {α β γ : Type*}
    [DecidableEq α] {g₁ g₂ : α → γ} (t : L[[α]].Term β)
    (hg : ∀ a ∈ termConsts t, g₁ a = g₂ a) :
    (L.lhomWithConstantsMap g₁).onTerm t = (L.lhomWithConstantsMap g₂).onTerm t := by
  induction t with
  | var _ => rfl
  | @func n f ts ih =>
    rcases f with f | c
    · change Term.func (Sum.inl f) (fun i ↦ (L.lhomWithConstantsMap g₁).onTerm (ts i)) =
        Term.func (Sum.inl f) (fun i ↦ (L.lhomWithConstantsMap g₂).onTerm (ts i))
      congr 1
      ext i
      refine ih i fun a ha ↦ hg a ?_
      simp only [termConsts, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, ha⟩
    · cases n with
      | zero =>
        have hc : g₁ c = g₂ c :=
          hg c (by dsimp only [termConsts]; exact Finset.mem_singleton.mpr rfl)
        change Term.func ((L.lhomWithConstantsMap g₁).onFunction (Sum.inr c))
            (fun i ↦ (L.lhomWithConstantsMap g₁).onTerm (ts i)) =
          Term.func ((L.lhomWithConstantsMap g₂).onFunction (Sum.inr c))
            (fun i ↦ (L.lhomWithConstantsMap g₂).onTerm (ts i))
        have hf : (L.lhomWithConstantsMap g₁).onFunction (Sum.inr c) =
            (L.lhomWithConstantsMap g₂).onFunction (Sum.inr c) := by
          change (Sum.inr (g₁ c) : L[[γ]].Functions 0) = Sum.inr (g₂ c)
          rw [hc]
          rfl
        rw [hf]
        congr 1
        ext i
        exact i.elim0
      | succ _ => exact PEmpty.elim c

private theorem lhomWithConstantsMap_onBoundedFormula_congr {L : Language.{u, v}}
    {α β γ : Type*} [DecidableEq α] {g₁ g₂ : α → γ} :
    ∀ {k : ℕ} (φ : L[[α]].BoundedFormula β k),
      (∀ a ∈ boundedFormulaConsts φ, g₁ a = g₂ a) →
      (L.lhomWithConstantsMap g₁).onBoundedFormula φ =
        (L.lhomWithConstantsMap g₂).onBoundedFormula φ
  | _, .falsum, _ => rfl
  | _, .equal t₁ t₂, h => by
    simp only [LHom.onBoundedFormula, boundedFormulaConsts, Finset.mem_union] at h ⊢
    rw [lhomWithConstantsMap_onTerm_congr t₁ fun a ha ↦ h a (Or.inl ha),
      lhomWithConstantsMap_onTerm_congr t₂ fun a ha ↦ h a (Or.inr ha)]
  | _, .rel r ts, h => by
    simp only [LHom.onBoundedFormula, boundedFormulaConsts, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at h ⊢
    congr 1
    ext i
    exact lhomWithConstantsMap_onTerm_congr (ts i) fun a ha ↦ h a ⟨i, ha⟩
  | _, .imp φ₁ φ₂, h => by
    simp only [LHom.onBoundedFormula, boundedFormulaConsts, Finset.mem_union] at h ⊢
    rw [lhomWithConstantsMap_onBoundedFormula_congr φ₁ fun a ha ↦ h a (Or.inl ha),
      lhomWithConstantsMap_onBoundedFormula_congr φ₂ fun a ha ↦ h a (Or.inr ha)]
  | _, .all φ, h => by
    simp only [LHom.onBoundedFormula, boundedFormulaConsts] at h ⊢
    rw [lhomWithConstantsMap_onBoundedFormula_congr φ h]

private theorem realize_lhomWithConstantsMap_onSentence_of_eqOn {L : Language.{u, v}}
    {α β : Type*} [DecidableEq α] {M : Type w} [L.Structure M]
    (v₁ : α → M) (v₂ : β → M) (g : α → β) (σ : L[[α]].Sentence)
    (hg : ∀ a ∈ boundedFormulaConsts σ, v₂ (g a) = v₁ a) :
    let _ := @L.withConstantsStructure M _ α (constantsOn.structure v₁)
    let _ := @L.withConstantsStructure M _ β (constantsOn.structure v₂)
    M ⊨ (L.lhomWithConstantsMap g).onSentence σ ↔ M ⊨ σ := by
  let s₁ := @L.withConstantsStructure M _ α (constantsOn.structure v₁)
  let s₂ := @L.withConstantsStructure M _ β (constantsOn.structure v₂)
  have hcomp : (L.lhomWithConstantsMap (v₂ ∘ g)).onSentence σ =
      (L.lhomWithConstantsMap v₁).onSentence σ :=
    lhomWithConstantsMap_onBoundedFormula_congr σ hg
  let sM₁ : L[[M]].Structure M := @L.withConstantsStructure M _ M (constantsOn.structure id)
  have hExp₁ : @LHom.IsExpansionOn L[[α]] L[[M]] (L.lhomWithConstantsMap v₁) M s₁ sM₁ :=
    ⟨fun {m} f xs ↦ by
      rcases f with f | a
      · rfl
      · cases m with
        | zero => rfl
        | succ _ => exact PEmpty.elim a,
     fun r xs ↦ by rcases r with r | r <;> [rfl; exact Empty.elim r]⟩
  have hExp₂ : @LHom.IsExpansionOn L[[β]] L[[M]] (L.lhomWithConstantsMap v₂) M s₂ sM₁ :=
    ⟨fun {m} f xs ↦ by
      rcases f with f | b
      · rfl
      · cases m with
        | zero => rfl
        | succ _ => exact PEmpty.elim b,
     fun r xs ↦ by rcases r with r | r <;> [rfl; exact Empty.elim r]⟩
  have hLHS : @Sentence.Realize L[[β]] M s₂ ((L.lhomWithConstantsMap g).onSentence σ) ↔
      @Sentence.Realize L[[M]] M sM₁
        ((L.lhomWithConstantsMap (v₂ ∘ g)).onSentence σ) := by
    have hr := @LHom.realize_onSentence L[[β]] L[[M]] M s₂ sM₁ (L.lhomWithConstantsMap v₂) hExp₂
      ((L.lhomWithConstantsMap g).onSentence σ)
    have hcompMap :
        (L.lhomWithConstantsMap v₂).onSentence ((L.lhomWithConstantsMap g).onSentence σ) =
          (L.lhomWithConstantsMap (v₂ ∘ g)).onSentence σ := by
      have honTerm : ∀ {k : ℕ} (t : L[[α]].Term (Empty ⊕ Fin k)),
          (L.lhomWithConstantsMap v₂).onTerm ((L.lhomWithConstantsMap g).onTerm t) =
            (L.lhomWithConstantsMap (v₂ ∘ g)).onTerm t := by
        intro k t
        induction t with
        | var _ => rfl
        | @func m f ts ih =>
          rcases f with f | c
          · change @Term.func L[[M]] _ m (Sum.inl f) _ =
              @Term.func L[[M]] _ m (Sum.inl f) _
            congr 1
            ext i
            exact ih i
          · cases m with
            | zero =>
              change @Term.func L[[M]] _ 0 (Sum.inr (v₂ (g c))) _ =
                @Term.func L[[M]] _ 0 (Sum.inr (v₂ (g c))) _
              congr 1
              ext i
              exact i.elim0
            | succ _ => exact PEmpty.elim c
      have honBF : ∀ {k : ℕ} (ψ : L[[α]].BoundedFormula Empty k),
          (L.lhomWithConstantsMap v₂).onBoundedFormula
              ((L.lhomWithConstantsMap g).onBoundedFormula ψ) =
            (L.lhomWithConstantsMap (v₂ ∘ g)).onBoundedFormula ψ := by
        intro k ψ
        induction ψ with
        | falsum => rfl
        | equal t₁ t₂ =>
          change BoundedFormula.equal _ _ = BoundedFormula.equal _ _
          rw [honTerm t₁, honTerm t₂]
        | rel r ts =>
          rcases r with r | r
          · change @BoundedFormula.rel L[[M]] _ _ _ (Sum.inl r) _ =
              @BoundedFormula.rel L[[M]] _ _ _ (Sum.inl r) _
            congr 1
            ext i
            exact honTerm (ts i)
          · exact Empty.elim r
        | imp ψ₁ ψ₂ ih₁ ih₂ => simp [LHom.onBoundedFormula, ih₁, ih₂]
        | all ψ ih => simp [LHom.onBoundedFormula, ih]
      exact honBF σ
    rw [← hcompMap]
    exact hr.symm
  have hRHS : @Sentence.Realize L[[α]] M s₁ σ ↔
      @Sentence.Realize L[[M]] M sM₁ ((L.lhomWithConstantsMap v₁).onSentence σ) :=
    (@LHom.realize_onSentence L[[α]] L[[M]] M s₁ sM₁ (L.lhomWithConstantsMap v₁) hExp₁ σ).symm
  change @Sentence.Realize L[[β]] M s₂ ((L.lhomWithConstantsMap g).onSentence σ) ↔
    @Sentence.Realize L[[α]] M s₁ σ
  rw [hLHS, hRHS, hcomp]

private theorem realize_lhomWithConstantsMap_onSentence_eq_self {L : Language.{u, v}}
    {α β : Type*} {M : Type w} [L.Structure M]
    (v : β → M) (g : α → β) (σ : L[[α]].Sentence) :
    let _ := @L.withConstantsStructure M _ α (constantsOn.structure (v ∘ g))
    let _ := @L.withConstantsStructure M _ β (constantsOn.structure v)
    M ⊨ (L.lhomWithConstantsMap g).onSentence σ ↔ M ⊨ σ := by
  classical
  exact realize_lhomWithConstantsMap_onSentence_of_eqOn (v ∘ g) v g σ fun _ _ ↦ rfl

end ConstSupport

section CompactnessStep

private noncomputable def finsetConjFormula {L : Language.{u, v}} {α : Type*}
    (l : List (L.Formula α)) : L.Formula α :=
  l.foldr (· ⊓ ·) ⊤

private theorem realize_finsetConjFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} (l : List (L.Formula α)) (v : α → M) :
    (finsetConjFormula l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [finsetConjFormula]
  | cons φ l ih =>
    dsimp only [finsetConjFormula] at ih ⊢
    simp [ih]

private noncomputable def finsetDisjFormula {L : Language.{u, v}} {α : Type*}
    (l : List (L.Formula α)) : L.Formula α :=
  l.foldr (· ⊔ ·) ⊥

private theorem realize_finsetDisjFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} (l : List (L.Formula α)) (v : α → M) :
    (finsetDisjFormula l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [finsetDisjFormula]
  | cons φ l ih =>
    dsimp only [finsetDisjFormula] at ih ⊢
    simp [ih]

private theorem exists_fin_type_split_of_not_empty_definable {L : Language.{u, v}}
    {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ} {R : Set (Fin n → M)}
    (hndef : ¬ (∅ : Set M).Definable L R) :
    ∃ (N₀ : Type (max u v w)) (_ : (addRelLang L n).Structure N₀) (a₀ b₀ : Fin n → N₀),
      @ElementarilyEquivalent (addRelLang L n) M N₀ (addRelStructure L M R) _ ∧
      a₀ ∈ addRelPred L N₀ ∧ b₀ ∉ addRelPred L N₀ ∧
      ∀ φ : L.Formula (Fin n),
        (let _ := (addRelLHom L n).reduct N₀; φ.Realize a₀ ↔ φ.Realize b₀) := by
  classical
  let L' := addRelLang L n
  let sM : L'.Structure M := addRelStructure L M R
  let T : L'.Theory := @completeTheory L' M sM
  let Lcd := L'[[Fin n ⊕ Fin n]]
  let ι : L' →ᴸ Lcd := L'.lhomWithConstants (Fin n ⊕ Fin n)
  let c : Fin n → Fin n ⊕ Fin n := Sum.inl
  let d : Fin n → Fin n ⊕ Fin n := Sum.inr
  let pC : Lcd.Sentence :=
    Formula.equivSentence ((addRelSymb L n).formula fun i ↦ Term.var (c i))
  let pD : Lcd.Sentence :=
    (Formula.equivSentence ((addRelSymb L n).formula fun i ↦ Term.var (d i))).not
  let eqSent (φ : L.Formula (Fin n)) : Lcd.Sentence :=
    Formula.equivSentence
      (((addRelLHom L n).onFormula (φ.relabel c)).iff
        ((addRelLHom L n).onFormula (φ.relabel d)))
  let STh : Lcd.Theory := ι.onTheory T ∪ {pC, pD} ∪ Set.range eqSent
  have hSat : STh.IsSatisfiable := by
    by_contra hUnsat
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable] at hUnsat
    change ¬ ∀ (F : Finset Lcd.Sentence), (F : Lcd.Theory) ⊆ STh →
      Theory.IsSatisfiable (F : Lcd.Theory) at hUnsat
    push Not at hUnsat
    obtain ⟨F, hFsub, hFunsat⟩ := hUnsat
    let F_eq := F.filter fun σ ↦ ∃ φ : L.Formula (Fin n), eqSent φ = σ
    let s : Finset (L.Formula (Fin n)) := F_eq.attach.image fun p ↦
      (Finset.mem_filter.mp p.property).2.choose
    have hs_mem : ∀ {σ : Lcd.Sentence} {φ : L.Formula (Fin n)}, σ ∈ F → eqSent φ = σ →
        ∃ ψ ∈ s, eqSent ψ = σ := by
      intro σ φ hσF hφ
      have hF_eq : σ ∈ F_eq := Finset.mem_filter.mpr ⟨hσF, φ, hφ⟩
      let ψ := (Finset.mem_filter.mp hF_eq).2.choose
      have hψ_spec : eqSent ψ = σ := (Finset.mem_filter.mp hF_eq).2.choose_spec
      exact ⟨ψ, Finset.mem_image.mpr ⟨⟨σ, hF_eq⟩, Finset.mem_attach _ _, rfl⟩, hψ_spec⟩
    have hSameTypeImp : ∀ x y : Fin n → M,
        (∀ φ ∈ s, φ.Realize x ↔ φ.Realize y) → (x ∈ R → y ∈ R) := by
      intro x y hxy hxR
      by_contra hyR
      apply hFunsat
      let v : Fin n ⊕ Fin n → M := Sum.elim x y
      let _ : (constantsOn (Fin n ⊕ Fin n)).Structure M := constantsOn.structure v
      let sLcd : Lcd.Structure M := @L'.withConstantsStructure M sM (Fin n ⊕ Fin n) _
      let _ : Lcd.Structure M := sLcd
      have hExp : @LHom.IsExpansionOn L' Lcd ι M sM sLcd :=
        @LHom.sumInl_isExpansionOn L' (constantsOn (Fin n ⊕ Fin n)) M sM _
      have hCon : ∀ a : Fin n ⊕ Fin n, (L'.con a : M) = v a := fun _ ↦ rfl
      have hMod : @Theory.Model Lcd M sLcd (F : Lcd.Theory) := by
        rw [Theory.model_iff]
        intro σ hσF
        have hσS := hFsub hσF
        rcases hσS with (⟨τ, hτ, rfl⟩ | (rfl | rfl)) | ⟨φ, rfl⟩
        · rw [@LHom.realize_onSentence L' Lcd M sM sLcd ι hExp τ]
          exact (@mem_completeTheory L' M sM τ).mp hτ
        · have hr := @Formula.realize_equivSentence L' M sM (Fin n ⊕ Fin n) sLcd hExp
            ((addRelSymb L n).formula fun i ↦ Term.var (c i))
          rw [hr]
          simp only [Formula.realize_rel, Term.realize_var, hCon, c, v, Sum.elim_inl]
          exact hxR
        · change ¬ @Sentence.Realize Lcd M sLcd
            (Formula.equivSentence ((addRelSymb L n).formula fun i ↦ Term.var (d i)))
          have hr := @Formula.realize_equivSentence L' M sM (Fin n ⊕ Fin n) sLcd hExp
            ((addRelSymb L n).formula fun i ↦ Term.var (d i))
          rw [hr]
          simp only [Formula.realize_rel, Term.realize_var, hCon, d, v, Sum.elim_inr]
          exact hyR
        · obtain ⟨ψ, hψs, hψeq⟩ := hs_mem hσF rfl
          rw [← hψeq]
          have hr := @Formula.realize_equivSentence L' M sM (Fin n ⊕ Fin n) sLcd hExp
            (((addRelLHom L n).onFormula (ψ.relabel c)).iff
              ((addRelLHom L n).onFormula (ψ.relabel d)))
          rw [hr, Formula.realize_iff]
          let _ := sM
          have _ := addRelLHom_isExpansionOn L M R
          rw [LHom.realize_onFormula, LHom.realize_onFormula,
            Formula.realize_relabel, Formula.realize_relabel]
          have hvc : (fun a ↦ (L'.con a : M)) ∘ c = x :=
            funext fun i ↦ hCon (c i)
          have hvd : (fun a ↦ (L'.con a : M)) ∘ d = y :=
            funext fun i ↦ hCon (d i)
          rw [hvc, hvd]
          exact hxy ψ hψs
      exact @Theory.Model.isSatisfiable Lcd (F : Lcd.Theory) M ‹Nonempty M› sLcd hMod
    have hSameTypeIff : ∀ x y : Fin n → M,
        (∀ φ ∈ s, φ.Realize x ↔ φ.Realize y) → (x ∈ R ↔ y ∈ R) := fun x y hxy ↦
      ⟨hSameTypeImp x y hxy, hSameTypeImp y x fun φ hφ ↦ (hxy φ hφ).symm⟩
    let atomConj (t : Finset (L.Formula (Fin n))) : L.Formula (Fin n) :=
      finsetConjFormula (t.toList ++ (s \ t).toList.map Formula.not)
    have hAtomConj : ∀ (t : Finset (L.Formula (Fin n))) (ht : t ⊆ s) (x : Fin n → M),
        (atomConj t).Realize x ↔ ∀ φ ∈ s, (φ.Realize x ↔ φ ∈ t) := by
      intro t ht x
      simp only [atomConj, realize_finsetConjFormula, List.mem_append, Finset.mem_toList,
        List.mem_map, Finset.mem_sdiff]
      constructor
      · intro h φ hφs
        by_cases hφt : φ ∈ t
        · exact iff_of_true (h φ (Or.inl hφt)) hφt
        · have hnot : φ.not.Realize x := h φ.not (Or.inr ⟨φ, ⟨hφs, hφt⟩, rfl⟩)
          exact iff_of_false (Formula.realize_not.mp hnot) hφt
      · intro h ψ hψ
        rcases hψ with hψt | ⟨φ, ⟨hφs, hφnt⟩, rfl⟩
        · exact (h ψ (ht hψt)).mpr hψt
        · exact Formula.realize_not.mpr fun hx ↦ hφnt ((h φ hφs).mp hx)
    let good : Finset (Finset (L.Formula (Fin n))) :=
      s.powerset.filter fun t ↦ ∃ x ∈ R, (atomConj t).Realize x
    let ψ : L.Formula (Fin n) := finsetDisjFormula (good.toList.map atomConj)
    apply hndef
    rw [Set.empty_definable_iff]
    refine ⟨ψ, Set.ext fun y ↦ ?_⟩
    rw [Set.mem_ofPred_eq]
    change y ∈ R ↔ ψ.Realize y
    dsimp only [ψ]
    rw [realize_finsetDisjFormula]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset, good]
    constructor
    · intro hyR
      let t := s.filter fun φ ↦ φ.Realize y
      have hts : t ⊆ s := Finset.filter_subset _ s
      have hyAtom : (atomConj t).Realize y := (hAtomConj t hts y).mpr fun φ hφs ↦ by
        simp [t, hφs]
      exact ⟨atomConj t, ⟨t, ⟨hts, y, hyR, hyAtom⟩, rfl⟩, hyAtom⟩
    · rintro ⟨_, ⟨t, ⟨hts, x, hxR, hxAtom⟩, rfl⟩, hyAtom⟩
      have hx_spec := (hAtomConj t hts x).mp hxAtom
      have hy_spec := (hAtomConj t hts y).mp hyAtom
      have hxy : ∀ φ ∈ s, φ.Realize x ↔ φ.Realize y := fun φ hφs ↦
        (hx_spec φ hφs).trans (hy_spec φ hφs).symm
      exact (hSameTypeIff x y hxy).mp hxR
  obtain ⟨Nraw⟩ := hSat
  let N₀ : Type (max u v w) := ULift.{w} Nraw
  let _ : Lcd.Structure N₀ := Lcd.uliftStructure Nraw
  let eLift : Nraw ≃[Lcd] N₀ := Lcd.uliftStructureEquiv Nraw
  have hModN₀ : N₀ ⊨ STh :=
    (eLift.toElementaryEmbedding.theory_model_iff STh).mp (Theory.ModelType.is_model Nraw)
  let sN₀ : L'.Structure N₀ := ι.reduct N₀
  let a₀ : Fin n → N₀ := fun i ↦ (L'.con (c i) : N₀)
  let b₀ : Fin n → N₀ := fun i ↦ (L'.con (d i) : N₀)
  have hExpN₀ : @LHom.IsExpansionOn L' Lcd ι N₀ sN₀ inferInstance := LHom.isExpansionOn_reduct ι N₀
  have hT_N₀ : @Theory.Model L' N₀ sN₀ T := by
    rw [Theory.model_iff]
    intro τ hτ
    have hτS : ι.onSentence τ ∈ STh := Or.inl (Or.inl ⟨τ, hτ, rfl⟩)
    exact (@LHom.realize_onSentence L' Lcd N₀ sN₀ _ ι hExpN₀ τ).mp
      ((Theory.model_iff STh).mp hModN₀ _ hτS)
  have hEquiv : @ElementarilyEquivalent L' M N₀ sM sN₀ := by
    rw [elementarilyEquivalent_iff]
    intro τ
    exact (@realize_iff_of_model_completeTheory L' M N₀ sM sN₀ hT_N₀ τ).symm
  have ha₀ : a₀ ∈ @addRelPred L n N₀ sN₀ := by
    have hpC : N₀ ⊨ pC := (Theory.model_iff STh).mp hModN₀ pC (Or.inl (Or.inr (Or.inl rfl)))
    have hr := @Formula.realize_equivSentence L' N₀ sN₀ (Fin n ⊕ Fin n) _ hExpN₀
      ((addRelSymb L n).formula fun i ↦ Term.var (c i))
    rw [hr] at hpC
    simpa [a₀, c, addRelPred] using hpC
  have hb₀ : b₀ ∉ @addRelPred L n N₀ sN₀ := by
    have hpD : N₀ ⊨ pD := (Theory.model_iff STh).mp hModN₀ pD (Or.inl (Or.inr (Or.inr rfl)))
    change ¬ N₀ ⊨ Formula.equivSentence
      ((addRelSymb L n).formula fun i ↦ Term.var (d i)) at hpD
    have hr := @Formula.realize_equivSentence L' N₀ sN₀ (Fin n ⊕ Fin n) _ hExpN₀
      ((addRelSymb L n).formula fun i ↦ Term.var (d i))
    rw [hr] at hpD
    simpa [b₀, d, addRelPred] using hpD
  have hType : ∀ φ : L.Formula (Fin n),
      (let _ := (addRelLHom L n).reduct N₀; φ.Realize a₀ ↔ φ.Realize b₀) := by
    intro φ
    have hφS : eqSent φ ∈ STh := Or.inr ⟨φ, rfl⟩
    have hNφ := (Theory.model_iff STh).mp hModN₀ (eqSent φ) hφS
    have hr := @Formula.realize_equivSentence L' N₀ sN₀ (Fin n ⊕ Fin n) _ hExpN₀
      (((addRelLHom L n).onFormula (φ.relabel c)).iff
        ((addRelLHom L n).onFormula (φ.relabel d)))
    rw [hr, Formula.realize_iff] at hNφ
    let _ := sN₀
    let _ := (addRelLHom L n).reduct N₀
    have _ : (addRelLHom L n).IsExpansionOn N₀ := addRelLHom_reduct_isExpansionOn N₀
    rw [LHom.realize_onFormula, LHom.realize_onFormula,
      Formula.realize_relabel, Formula.realize_relabel] at hNφ
    exact hNφ
  exact ⟨N₀, sN₀, a₀, b₀, hEquiv, ha₀, hb₀, hType⟩

end CompactnessStep

section MixedAmalgamation

/-- **Mixed Elementary Amalgamation**: given an `(addRelLang L n)`-structure `M₁` and an
`L`-structure `M₂` (both in `Type (max u v w)` and nonempty) together with tuples `a : J → M₁`
and `b : J → M₂` having the same `L`-type, there exists an `(addRelLang L n)`-structure
`N : Type (max u v w)` with an `(addRelLang L n)`-elementary embedding
`e₁ : M₁ ↪ₑ[addRelLang L n] N` and an `L`-elementary embedding `e₂ : M₂ ↪ₑ[L] N` satisfying
`e₁ ∘ a = e₂ ∘ b`. -/
theorem exists_mixed_elementary_amalgamation {L : Language.{u, v}} {n : ℕ}
    (M₁ : Type (max u v w)) [Nonempty M₁] [(addRelLang L n).Structure M₁]
    (M₂ : Type (max u v w)) [Nonempty M₂] [L.Structure M₂]
    {J : Type z} (a : J → M₁) (b : J → M₂)
    (heq : ∀ φ : L.Formula J,
      (let _ := (addRelLHom L n).reduct M₁; φ.Realize a) ↔ φ.Realize b) :
    ∃ (N : Type (max u v w)) (_ : Nonempty N) (_ : (addRelLang L n).Structure N)
      (e₁ : M₁ ↪ₑ[addRelLang L n] N)
      (e₂ : let _ := (addRelLHom L n).reduct N; M₂ ↪ₑ[L] N),
      e₁ ∘ a = e₂ ∘ b := by
  classical
  let L' := addRelLang L n
  let L_am := L'[[M₁ ⊕ M₂]]
  let ι₁ : L'[[M₁]] →ᴸ L_am := L'.lhomWithConstantsMap Sum.inl
  let ι₂ : L[[M₂]] →ᴸ L_am :=
    { onFunction := fun {m} f ↦
        match f with
        | Sum.inl f₀ => Sum.inl f₀
        | Sum.inr y =>
          match m, y with
          | 0, y => Sum.inr (Sum.inr y)
          | _ + 1, e => PEmpty.elim e
      onRelation := fun {_} r ↦
        match r with
        | Sum.inl r₀ => Sum.inl (Sum.inl r₀)
        | Sum.inr r₀ => Empty.elim r₀ }
  let eqSent (j : J) : L_am.Sentence :=
    Formula.equivSentence
      ((Term.var (Sum.inl (a j)) : L'.Term (M₁ ⊕ M₂)).equal (Term.var (Sum.inr (b j))))
  let T_am : L_am.Theory :=
    ι₁.onTheory (L'.elementaryDiagram M₁) ∪
    ι₂.onTheory (L.elementaryDiagram M₂) ∪
    Set.range eqSent
  have hSat : T_am.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hFsub
    let F₂_raw := F.filter fun σ ↦ ∃ τ ∈ L.elementaryDiagram M₂, ι₂.onSentence τ = σ
    let tauList : List L[[M₂]].Sentence :=
      F₂_raw.attach.toList.map fun p ↦ (Finset.mem_filter.mp p.property).2.choose
    let τ_conj : L[[M₂]].Sentence := tauList.foldr (· ⊓ ·) ⊤
    have hτ_conj_M₂ : M₂ ⊨ τ_conj := by
      have hfold : ∀ (l : List L[[M₂]].Sentence), (∀ τ ∈ l, M₂ ⊨ τ) → M₂ ⊨ l.foldr (· ⊓ ·) ⊤ := by
        intro l hl
        induction l with
        | nil => exact Sentence.realize_top M₂
        | cons τ l ih =>
          rw [List.foldr_cons, Sentence.realize_inf]
          exact ⟨hl τ (by simp), ih fun τ' hτ' ↦ hl τ' (by simp [hτ'])⟩
      apply hfold
      intro τ hτ
      simp only [tauList, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and] at hτ
      rcases hτ with ⟨⟨σ, hσ⟩, rfl⟩
      exact (@mem_completeTheory L[[M₂]] M₂ _ _).mp
        ((Finset.mem_filter.mp hσ).2.choose_spec.1)
    have hF₂_imp : ∀ {σ : L_am.Sentence} {τ : L[[M₂]].Sentence}, σ ∈ F →
        τ ∈ L.elementaryDiagram M₂ → ι₂.onSentence τ = σ →
        ∀ {N : Type (max u v w)} [L_am.Structure N], N ⊨ ι₂.onSentence τ_conj → N ⊨ σ := by
      intro σ τ hσF hτ hτeq N _ hN
      have hσ_raw : σ ∈ F₂_raw := Finset.mem_filter.mpr ⟨hσF, τ, hτ, hτeq⟩
      let τ' := (Finset.mem_filter.mp hσ_raw).2.choose
      have hτ'_eq : ι₂.onSentence τ' = σ := (Finset.mem_filter.mp hσ_raw).2.choose_spec.2
      have hτ'_mem : τ' ∈ tauList := by
        simp only [tauList, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
        exact ⟨⟨σ, hσ_raw⟩, rfl⟩
      have hfold_mem : ∀ (l : List L[[M₂]].Sentence), τ' ∈ l →
          N ⊨ ι₂.onSentence (l.foldr (· ⊓ ·) ⊤) → N ⊨ ι₂.onSentence τ' := by
        intro l hl hNl
        induction l with
        | nil => contradiction
        | cons hd tl ih =>
          change N ⊨ (ι₂.onSentence hd ⊓ ι₂.onSentence (tl.foldr (· ⊓ ·) ⊤)) at hNl
          rw [Sentence.realize_inf] at hNl
          rcases List.mem_cons.mp hl with rfl | htl
          · exact hNl.1
          · exact ih htl hNl.2
      rw [← hτ'_eq]
      exact hfold_mem tauList hτ'_mem hN
    let F_eq := F.filter fun σ ↦ ∃ j : J, eqSent j = σ
    let s : Finset J := F_eq.attach.image fun p ↦ (Finset.mem_filter.mp p.property).2.choose
    have hs_mem : ∀ {σ : L_am.Sentence} {j : J}, σ ∈ F → eqSent j = σ →
        ∃ j' ∈ s, eqSent j' = σ := by
      intro σ j hσF hj
      have hσ_eq : σ ∈ F_eq := Finset.mem_filter.mpr ⟨hσF, j, hj⟩
      exact ⟨_, Finset.mem_image.mpr ⟨⟨σ, hσ_eq⟩, Finset.mem_attach _ _, rfl⟩,
        (Finset.mem_filter.mp hσ_eq).2.choose_spec⟩
    let supp : Finset M₂ := boundedFormulaConsts τ_conj
    let extras : Finset M₂ := supp.filter fun m ↦ ¬ ∃ j ∈ s, b j = m
    let r : ℕ := extras.card
    let e_ex : extras ≃ Fin r :=
      (Fintype.equivFin extras).trans (finCongr (Fintype.card_coe extras))
    let pick : M₂ → J ⊕ Fin (r + 1) := fun m ↦
      if h : ∃ j ∈ s, b j = m then Sum.inl h.choose
      else if hm : m ∈ extras then Sum.inr (e_ex ⟨m, hm⟩).castSucc
      else Sum.inr (Fin.last r)
    let val₂ : J ⊕ Fin (r + 1) → M₂ :=
      Sum.elim b fun k ↦
        if hk : k.val < r then (e_ex.symm ⟨k.val, hk⟩).val else Classical.arbitrary M₂
    have hval₂_pick : ∀ m ∈ supp, val₂ (pick m) = m := by
      intro m hm
      dsimp only [pick]
      split_ifs with h1 h2
      · simp only [val₂, Sum.elim_inl]
        exact h1.choose_spec.2
      · simp only [val₂, Sum.elim_inr, Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta]
        exact congrArg Subtype.val (e_ex.symm_apply_apply ⟨m, h2⟩)
      · exact absurd (Finset.mem_filter.mpr ⟨hm, h1⟩) h2
    let τ_lifted : L[[J ⊕ Fin (r + 1)]].Sentence := (L.lhomWithConstantsMap pick).onSentence τ_conj
    let τ_form : L.Formula (J ⊕ Fin (r + 1)) := Formula.equivSentence.symm τ_lifted
    have hτ_form_M₂ : τ_form.Realize val₂ := by
      rw [Formula.realize_equivSentence_symm]
      let _ : (constantsOn (J ⊕ Fin (r + 1))).Structure M₂ := constantsOn.structure val₂
      let _ : L[[J ⊕ Fin (r + 1)]].Structure M₂ :=
        @L.withConstantsStructure M₂ _ (J ⊕ Fin (r + 1)) _
      exact (realize_lhomWithConstantsMap_onSentence_of_eqOn id val₂ pick τ_conj hval₂_pick).mpr
        hτ_conj_M₂
    let χ : L.Formula J := τ_form.iExs (Fin (r + 1))
    have hχ_M₂ : χ.Realize b := by
      rw [Formula.realize_iExs]
      exact ⟨fun k ↦ val₂ (Sum.inr k), by simpa [val₂] using hτ_form_M₂⟩
    have hχ_M₁ : let _ := (addRelLHom L n).reduct M₁; χ.Realize a := (heq χ).mpr hχ_M₂
    let sM₁L : L.Structure M₁ := (addRelLHom L n).reduct M₁
    let _ := sM₁L
    rw [Formula.realize_iExs] at hχ_M₁
    obtain ⟨w, hw⟩ := hχ_M₁
    let val₁ : J ⊕ Fin (r + 1) → M₁ := Sum.elim a w
    have hτ_lifted_M₁ :
        let _ : (constantsOn (J ⊕ Fin (r + 1))).Structure M₁ := constantsOn.structure val₁
        @Sentence.Realize L[[J ⊕ Fin (r + 1)]] M₁
          (@L.withConstantsStructure M₁ sM₁L (J ⊕ Fin (r + 1)) _) τ_lifted :=
      (Formula.realize_equivSentence_symm M₁ τ_lifted val₁).mp hw
    let cMap : M₁ ⊕ M₂ → M₁ := Sum.elim id (fun m ↦ val₁ (pick m))
    let _ : (constantsOn (M₁ ⊕ M₂)).Structure M₁ := constantsOn.structure cMap
    let sLam : L_am.Structure M₁ := @L'.withConstantsStructure M₁ _ (M₁ ⊕ M₂) _
    let _ : L_am.Structure M₁ := sLam
    have hExp₁ : @LHom.IsExpansionOn L'[[M₁]] L_am ι₁ M₁
        (@L'.withConstantsStructure M₁ _ M₁ (constantsOn.structure id)) sLam :=
      ⟨fun {m} f xs ↦ by
        rcases f with f | x
        · rfl
        · cases m with
          | zero => simp [Subsingleton.elim xs default]; rfl
          | succ _ => exact PEmpty.elim x,
       fun r xs ↦ by rcases r with r | r <;> [rfl; exact Empty.elim r]⟩
    let _ : (constantsOn M₂).Structure M₁ := constantsOn.structure (cMap ∘ Sum.inr)
    let sLM₂_M₁ : L[[M₂]].Structure M₁ := @L.withConstantsStructure M₁ sM₁L M₂ _
    have hExpL' : @LHom.IsExpansionOn L' L_am (L'.lhomWithConstants (M₁ ⊕ M₂)) M₁ inferInstance
        sLam :=
      @LHom.sumInl_isExpansionOn L' (constantsOn (M₁ ⊕ M₂)) M₁ inferInstance _
    have hExpL₂_M₁ : @LHom.IsExpansionOn L L[[M₂]] (L.lhomWithConstants M₂) M₁ sM₁L sLM₂_M₁ :=
      @LHom.sumInl_isExpansionOn L (constantsOn M₂) M₁ sM₁L _
    have hExp₂ : @LHom.IsExpansionOn L[[M₂]] L_am ι₂ M₁ sLM₂_M₁ sLam :=
      ⟨fun {m} f xs ↦ by
        rcases f with f | y
        · change @Structure.funMap L_am M₁ sLam m (Sum.inl f) xs =
            @Structure.funMap L[[M₂]] M₁ sLM₂_M₁ m (Sum.inl f) xs
          rw [@withConstants_funMap_sumInl L M₁ sM₁L M₂ sLM₂_M₁ hExpL₂_M₁ m f xs,
            @withConstants_funMap_sumInl L' M₁ inferInstance (M₁ ⊕ M₂) sLam hExpL' m f xs]
          have _ : @LHom.IsExpansionOn L L' (addRelLHom L n) M₁ sM₁L inferInstance :=
            @LHom.isExpansionOn_reduct L L' (addRelLHom L n) M₁ _
          have hmap := @LHom.map_onFunction L L' (addRelLHom L n) M₁ sM₁L _ _ m f xs
          dsimp only [addRelLHom] at hmap
          exact hmap.symm
        · cases m with
          | zero =>
            change @Structure.funMap L_am M₁ sLam 0 (Sum.inr (Sum.inr y)) xs =
              @Structure.funMap L[[M₂]] M₁ sLM₂_M₁ 0 (Sum.inr y) xs
            simp [Subsingleton.elim xs default]
            rfl
          | succ _ => exact PEmpty.elim y,
       fun {m} r xs ↦ by
        rcases r with r | r
        · change @Structure.RelMap L_am M₁ sLam m (Sum.inl (Sum.inl r)) xs =
            @Structure.RelMap L[[M₂]] M₁ sLM₂_M₁ m (Sum.inl r) xs
          rw [@withConstants_relMap_sumInl L M₁ sM₁L M₂ sLM₂_M₁ hExpL₂_M₁ m r xs,
            @withConstants_relMap_sumInl L' M₁ inferInstance (M₁ ⊕ M₂) sLam hExpL' m
              (Sum.inl r) xs]
          have _ : @LHom.IsExpansionOn L L' (addRelLHom L n) M₁ sM₁L inferInstance :=
            @LHom.isExpansionOn_reduct L L' (addRelLHom L n) M₁ _
          have hmap := @LHom.map_onRelation L L' (addRelLHom L n) M₁ sM₁L _ _ m r xs
          dsimp only [addRelLHom] at hmap
          exact hmap.symm
        · exact Empty.elim r⟩
    have hCon : ∀ x : M₁ ⊕ M₂, (L'.con x : M₁) = cMap x := fun _ ↦ rfl
    have hMod : @Theory.Model L_am M₁ sLam (F : L_am.Theory) := by
      rw [Theory.model_iff]
      intro σ hσF
      rcases hFsub hσF with (⟨σ₁, hσ₁, rfl⟩ | ⟨τ, hτ, rfl⟩) | ⟨j, rfl⟩
      · rw [@LHom.realize_onSentence L'[[M₁]] L_am M₁ _ sLam ι₁ hExp₁ σ₁]
        exact (@mem_completeTheory L'[[M₁]] M₁ _ _).mp hσ₁
      · refine hF₂_imp hσF hτ rfl ?_
        rw [@LHom.realize_onSentence L[[M₂]] L_am M₁ sLM₂_M₁ sLam ι₂ hExp₂ τ_conj]
        have hEq₂ := @realize_lhomWithConstantsMap_onSentence_eq_self L M₂ (J ⊕ Fin (r + 1))
          M₁ sM₁L val₁ pick τ_conj
        exact hEq₂.mp hτ_lifted_M₁
      · obtain ⟨j', hj's, hj'eq⟩ := hs_mem hσF rfl
        rw [← hj'eq]
        have hr := @Formula.realize_equivSentence L' M₁ inferInstance (M₁ ⊕ M₂) sLam hExpL'
          ((Term.var (Sum.inl (a j')) : L'.Term (M₁ ⊕ M₂)).equal (Term.var (Sum.inr (b j'))))
        rw [hr, Formula.realize_equal]
        simp only [Term.realize_var, hCon, cMap, Sum.elim_inl, Sum.elim_inr]
        dsimp only [pick]
        have hex : ∃ j'' ∈ s, b j'' = b j' := ⟨j', hj's, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        simp only [val₁, Sum.elim_inl]
        have hEqJ : ((Term.var hex.choose : L.Term J).equal (Term.var j')).Realize a ↔
            ((Term.var hex.choose : L.Term J).equal (Term.var j')).Realize b := heq _
        simp only [Formula.realize_equal, Term.realize_var] at hEqJ
        exact (hEqJ.mpr hex.choose_spec.2).symm
    exact ⟨@Theory.ModelType.of L_am (F : L_am.Theory) M₁ sLam hMod inferInstance⟩
  obtain ⟨Nraw⟩ := hSat
  have hModN : Nraw ⊨ T_am := Theory.ModelType.is_model Nraw
  let sN : L'.Structure Nraw := (L'.lhomWithConstants (M₁ ⊕ M₂)).reduct Nraw
  have hExpL' :
      @LHom.IsExpansionOn L' L_am (L'.lhomWithConstants (M₁ ⊕ M₂)) Nraw sN inferInstance :=
    LHom.isExpansionOn_reduct _ Nraw
  let _ : (constantsOn M₁).Structure Nraw :=
    constantsOn.structure fun x ↦ (L'.con (Sum.inl x : M₁ ⊕ M₂) : Nraw)
  let sNM₁ : L'[[M₁]].Structure Nraw := @L'.withConstantsStructure Nraw sN M₁ _
  have hExp₁ : @LHom.IsExpansionOn L'[[M₁]] L_am ι₁ Nraw sNM₁ inferInstance :=
    ⟨fun {m} f xs ↦ by
      rcases f with f | x
      · rfl
      · cases m with
        | zero => simp [Subsingleton.elim xs default]; rfl
        | succ _ => exact PEmpty.elim x,
     fun r xs ↦ by rcases r with r | r <;> [rfl; exact Empty.elim r]⟩
  have hMod₁ : @Theory.Model L'[[M₁]] Nraw sNM₁ (L'.elementaryDiagram M₁) := by
    rw [Theory.model_iff]
    intro σ₁ hσ₁
    have hmem : ι₁.onSentence σ₁ ∈ T_am := Or.inl (Or.inl ⟨σ₁, hσ₁, rfl⟩)
    exact (@LHom.realize_onSentence L'[[M₁]] L_am Nraw sNM₁ _ ι₁ hExp₁ σ₁).mp
      ((Theory.model_iff T_am).mp hModN _ hmem)
  have hExpL'₁ : @LHom.IsExpansionOn L' L'[[M₁]] (L'.lhomWithConstants M₁) Nraw sN sNM₁ :=
    @LHom.sumInl_isExpansionOn L' (constantsOn M₁) Nraw sN _
  let e₁ : M₁ ↪ₑ[L'] Nraw :=
    @ElementaryEmbedding.ofModelsElementaryDiagram L' M₁ inferInstance Nraw sN sNM₁ hExpL'₁ hMod₁
  let sNL : L.Structure Nraw := @LHom.reduct L L' (addRelLHom L n) Nraw sN
  let _ : (constantsOn M₂).Structure Nraw :=
    constantsOn.structure fun y ↦ (L'.con (Sum.inr y : M₁ ⊕ M₂) : Nraw)
  let sNM₂ : L[[M₂]].Structure Nraw := @L.withConstantsStructure Nraw sNL M₂ _
  have hExpL₂ : @LHom.IsExpansionOn L L[[M₂]] (L.lhomWithConstants M₂) Nraw sNL sNM₂ :=
    @LHom.sumInl_isExpansionOn L (constantsOn M₂) Nraw sNL _
  have hExp₂ : @LHom.IsExpansionOn L[[M₂]] L_am ι₂ Nraw sNM₂ inferInstance :=
    ⟨fun {m} f xs ↦ by
      rcases f with f | y
      · change @Structure.funMap L_am Nraw _ m (Sum.inl f) xs =
          @Structure.funMap L[[M₂]] Nraw sNM₂ m (Sum.inl f) xs
        rw [@withConstants_funMap_sumInl L Nraw sNL M₂ sNM₂ hExpL₂ m f xs,
          @withConstants_funMap_sumInl L' Nraw sN (M₁ ⊕ M₂) inferInstance hExpL' m f xs]
        have _ : @LHom.IsExpansionOn L L' (addRelLHom L n) Nraw sNL sN :=
          @LHom.isExpansionOn_reduct L L' (addRelLHom L n) Nraw sN
        have hmap := @LHom.map_onFunction L L' (addRelLHom L n) Nraw sNL sN _ m f xs
        dsimp only [addRelLHom] at hmap
        exact hmap.symm
      · cases m with
        | zero =>
          change @Structure.funMap L_am Nraw _ 0 (Sum.inr (Sum.inr y)) xs =
            @Structure.funMap L[[M₂]] Nraw sNM₂ 0 (Sum.inr y) xs
          simp [Subsingleton.elim xs default]
          rfl
        | succ _ => exact PEmpty.elim y,
     fun {m} r xs ↦ by
      rcases r with r | r
      · change @Structure.RelMap L_am Nraw _ m (Sum.inl (Sum.inl r)) xs =
          @Structure.RelMap L[[M₂]] Nraw sNM₂ m (Sum.inl r) xs
        rw [@withConstants_relMap_sumInl L Nraw sNL M₂ sNM₂ hExpL₂ m r xs,
          @withConstants_relMap_sumInl L' Nraw sN (M₁ ⊕ M₂) inferInstance hExpL' m (Sum.inl r) xs]
        have _ : @LHom.IsExpansionOn L L' (addRelLHom L n) Nraw sNL sN :=
          @LHom.isExpansionOn_reduct L L' (addRelLHom L n) Nraw sN
        have hmap := @LHom.map_onRelation L L' (addRelLHom L n) Nraw sNL sN _ m r xs
        dsimp only [addRelLHom] at hmap
        exact hmap.symm
      · exact Empty.elim r⟩
  have hMod₂ : @Theory.Model L[[M₂]] Nraw sNM₂ (L.elementaryDiagram M₂) := by
    rw [Theory.model_iff]
    intro τ hτ
    have hmem : ι₂.onSentence τ ∈ T_am := Or.inl (Or.inr ⟨τ, hτ, rfl⟩)
    exact (@LHom.realize_onSentence L[[M₂]] L_am Nraw sNM₂ _ ι₂ hExp₂ τ).mp
      ((Theory.model_iff T_am).mp hModN _ hmem)
  let e₂ : M₂ ↪ₑ[L] Nraw :=
    @ElementaryEmbedding.ofModelsElementaryDiagram L M₂ inferInstance Nraw sNL sNM₂ hExpL₂ hMod₂
  have he_eq : e₁ ∘ a = e₂ ∘ b := by
    ext j
    have hmem : eqSent j ∈ T_am := Or.inr ⟨j, rfl⟩
    have hN := (Theory.model_iff T_am).mp hModN (eqSent j) hmem
    have hr := @Formula.realize_equivSentence L' Nraw sN (M₁ ⊕ M₂) _ hExpL'
      ((Term.var (Sum.inl (a j)) : L'.Term (M₁ ⊕ M₂)).equal (Term.var (Sum.inr (b j))))
    rw [hr, Formula.realize_equal] at hN
    change (L'.con (Sum.inl (a j) : M₁ ⊕ M₂) : Nraw) = (L'.con (Sum.inr (b j) : M₁ ⊕ M₂) : Nraw)
    exact hN
  exact ⟨Nraw, inferInstance, sN, e₁, e₂, he_eq⟩

end MixedAmalgamation

section ChainAndSvenonius

private structure PairState (L : Language.{u, v}) (n : ℕ) where
  Prev : Type (max u v w)
  Curr : Type (max u v w)
  nonemptyPrev : Nonempty Prev
  nonemptyCurr : Nonempty Curr
  structPrev : (addRelLang L n).Structure Prev
  structCurr : (addRelLang L n).Structure Curr
  embRel : @ElementaryEmbedding (addRelLang L n) Prev Curr structPrev structCurr
  embBase : @ElementaryEmbedding L Prev Curr
    (@LHom.reduct L (addRelLang L n) (addRelLHom L n) Prev structPrev)
    (@LHom.reduct L (addRelLang L n) (addRelLHom L n) Curr structCurr)

private theorem same_type_pairState {L : Language.{u, v}} {n : ℕ} (st : PairState.{u, v, w} L n)
    (φ : L.Formula st.Prev) :
    let _ := @LHom.reduct L (addRelLang L n) (addRelLHom L n) st.Curr st.structCurr
    φ.Realize st.embRel ↔ φ.Realize st.embBase := by
  let _ := st.structPrev
  let _ := st.structCurr
  let _ := @LHom.reduct L (addRelLang L n) (addRelLHom L n) st.Prev st.structPrev
  let _ := @LHom.reduct L (addRelLang L n) (addRelLHom L n) st.Curr st.structCurr
  have h1 : φ.Realize st.embRel ↔ φ.Realize id :=
    (reductElementaryEmbedding st.embRel).map_formula φ id
  have h2 : φ.Realize st.embBase ↔ φ.Realize id := st.embBase.map_formula φ id
  exact h1.trans h2.symm

private noncomputable def pairStep {L : Language.{u, v}} {n : ℕ}
    (st : PairState.{u, v, w} L n) : PairState.{u, v, w} L n :=
  let _ := st.nonemptyCurr
  let _ := st.structCurr
  let _ : L.Structure st.Curr := (addRelLHom L n).reduct st.Curr
  let hex := exists_mixed_elementary_amalgamation (L := L) (n := n)
    st.Curr st.Curr (st.embRel : st.Prev → st.Curr) (st.embBase : st.Prev → st.Curr)
    (same_type_pairState st)
  { Prev := st.Curr
    Curr := hex.choose
    nonemptyPrev := st.nonemptyCurr
    nonemptyCurr := hex.choose_spec.choose
    structPrev := st.structCurr
    structCurr := hex.choose_spec.choose_spec.choose
    embRel := hex.choose_spec.choose_spec.choose_spec.choose
    embBase := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose }

private theorem pairStep_comm {L : Language.{u, v}} {n : ℕ}
    (st : PairState.{u, v, w} L n) :
    ((pairStep st).embRel : st.Curr → (pairStep st).Curr) ∘ st.embRel =
      ((pairStep st).embBase : st.Curr → (pairStep st).Curr) ∘ st.embBase := by
  let _ := st.nonemptyCurr
  let _ := st.structCurr
  let _ : L.Structure st.Curr := (addRelLHom L n).reduct st.Curr
  exact (exists_mixed_elementary_amalgamation (L := L) (n := n)
    st.Curr st.Curr (st.embRel : st.Prev → st.Curr) (st.embBase : st.Prev → st.Curr)
    (same_type_pairState st)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

@[reducible]
private noncomputable def pairChain {L : Language.{u, v}} {n : ℕ}
    (st₀ : PairState.{u, v, w} L n) : ℕ → PairState.{u, v, w} L n
  | 0 => st₀
  | k + 1 => pairStep (pairChain st₀ k)

@[reducible]
private noncomputable def chainCarrier {L : Language.{u, v}} {n : ℕ}
    (st₀ : PairState.{u, v, w} L n) (k : ℕ) : Type (max u v w) :=
  (pairChain st₀ k).Prev

private theorem chain_comm {L : Language.{u, v}} {n : ℕ}
    (st₀ : PairState.{u, v, w} L n) (k : ℕ) :
    ((pairChain st₀ (k + 1)).embRel :
        chainCarrier st₀ (k + 1) → chainCarrier st₀ (k + 2)) ∘
      (pairChain st₀ k).embRel =
    ((pairChain st₀ (k + 1)).embBase :
        chainCarrier st₀ (k + 1) → chainCarrier st₀ (k + 2)) ∘
      (pairChain st₀ k).embBase :=
  pairStep_comm (pairChain st₀ k)

private theorem svenonius_of_nonempty {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] {n : ℕ} {R : Set (Fin n → M)}
    (hndef : ¬ (∅ : Set M).Definable L R) :
    ∃ (D : Type (max u v w)) (_ : (addRelLang L n).Structure D)
      (β : @Language.Equiv L D D ((addRelLHom L n).reduct D) ((addRelLHom L n).reduct D))
      (x : Fin n → D),
      @ElementarilyEquivalent (addRelLang L n) M D (addRelStructure L M R) _ ∧
      x ∈ addRelPred L D ∧ (β ∘ x) ∉ addRelPred L D := by
  classical
  let L' := addRelLang L n
  obtain ⟨N₀, sN₀, a₀, b₀, hEquivN₀, ha₀, hb₀, hType₀⟩ :=
    exists_fin_type_split_of_not_empty_definable hndef
  let _ : L'.Structure N₀ := sN₀
  have hNonN₀ : Nonempty N₀ :=
    @ElementarilyEquivalent.nonempty L' M N₀ (addRelStructure L M R) sN₀ ‹Nonempty M› hEquivN₀
  let _ : L.Structure N₀ := (addRelLHom L n).reduct N₀
  obtain ⟨N₁, hNonN₁, sN₁, e₀, h₀, hStep₀⟩ :=
    exists_mixed_elementary_amalgamation (L := L) (n := n) N₀ N₀ b₀ a₀ fun φ ↦ (hType₀ φ).symm
  let st₀ : PairState.{u, v, w} L n :=
    { Prev := N₀
      Curr := N₁
      nonemptyPrev := hNonN₀
      nonemptyCurr := hNonN₁
      structPrev := sN₀
      structCurr := sN₁
      embRel := e₀
      embBase := h₀ }
  let G : ℕ → Type (max u v w) := chainCarrier st₀
  let sG : ∀ k, L'.Structure (G k) := fun k ↦ (pairChain st₀ k).structPrev
  let _ : ∀ k, L'.Structure (G k) := sG
  let e : ∀ k, G k ↪ₑ[L'] G (k + 1) := fun k ↦ (pairChain st₀ k).embRel
  let sGL : ∀ k, L.Structure (G k) := fun k ↦ @LHom.reduct L L' (addRelLHom L n) (G k) (sG k)
  let h : ∀ k, @ElementaryEmbedding L (G k) (G (k + 1)) (sGL k) (sGL (k + 1)) :=
    fun k ↦ (pairChain st₀ k).embBase
  let f : ∀ i j, i ≤ j → G i ↪[L'] G j := fun i j hij ↦ (natElementaryChain e i j hij).toEmbedding
  let D : Type (max u v w) := DirectLimit G f
  let sDL : L.Structure D := @LHom.reduct L L' (addRelLHom L n) D _
  let ι : ∀ k, G k ↪ₑ[L'] D := fun k ↦ DirectLimit.ofElementary L' ℕ G (natElementaryChain e) k
  let ιL : ∀ k, @ElementaryEmbedding L (G k) D (sGL k) sDL :=
    fun k ↦ reductElementaryEmbedding (ι k)
  have hι_succ : ∀ (k : ℕ) (z : G k), ι (k + 1) (e k z) = ι k z := by
    intro k z
    have hof := DirectLimit.ofElementary_f G (natElementaryChain e) (Nat.le_succ k) z
    have hnat : natElementaryChain e k (k + 1) (Nat.le_succ k) z = e k z := by
      rw [natElementaryChain_succ e le_rfl, natElementaryChain_self]
      rfl
    rw [hnat] at hof
    exact hof
  have hComm : ∀ k z, e (k + 1) (e k z) = h (k + 1) (h k z) := fun k z ↦
    congrFun (chain_comm st₀ k) z
  let gEven (k : ℕ) : @Embedding L (G k) D (sGL k) sDL :=
    if k % 2 = 0 then (ιL (k + 1)).toEmbedding.comp (h k).toEmbedding
    else (ιL (k + 2)).toEmbedding.comp
      ((h (k + 1)).toEmbedding.comp (reductElementaryEmbedding (e k)).toEmbedding)
  have hgEven_succ : ∀ (k : ℕ) (z : G k), gEven (k + 1) (e k z) = gEven k z := by
    intro k z
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [gEven, hk, ↓reduceIte, hk1, Embedding.comp_apply,
        ElementaryEmbedding.coe_toEmbedding]
      change ι (k + 3) (h (k + 2) (e (k + 1) (e k z))) = ι (k + 1) (h k z)
      rw [hComm k z, ← hComm (k + 1) (h k z), hι_succ, hι_succ]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [gEven, hk, ↓reduceIte, hk1, Embedding.comp_apply,
        ElementaryEmbedding.coe_toEmbedding]
      rfl
  have hgEven_compat : ∀ {i j : ℕ} (hij : i ≤ j) (z : G i),
      gEven j (f i j hij z) = gEven i z := by
    intro i j hij z
    refine Nat.le_induction ?_ ?_ j hij
    · change gEven i (natElementaryChain e i i le_rfl z) = gEven i z
      rw [natElementaryChain_self]
      rfl
    · intro k hik ih
      have hsub : f i (k + 1) (Nat.le_succ_of_le hik) z = e k (f i k hik z) := by
        change natElementaryChain e i (k + 1) (Nat.le_succ_of_le hik) z = _
        rw [natElementaryChain_succ e hik]
        rfl
      rw [hsub, hgEven_succ, ih]
  let gOdd (k : ℕ) : @Embedding L (G k) D (sGL k) sDL :=
    if k % 2 = 1 then (ιL (k + 1)).toEmbedding.comp (h k).toEmbedding
    else (ιL (k + 2)).toEmbedding.comp
      ((h (k + 1)).toEmbedding.comp (reductElementaryEmbedding (e k)).toEmbedding)
  have hgOdd_succ : ∀ (k : ℕ) (z : G k), gOdd (k + 1) (e k z) = gOdd k z := by
    intro k z
    by_cases hk : k % 2 = 1
    · have hk1 : (k + 1) % 2 ≠ 1 := by omega
      simp only [gOdd, hk, ↓reduceIte, hk1, Embedding.comp_apply,
        ElementaryEmbedding.coe_toEmbedding]
      change ι (k + 3) (h (k + 2) (e (k + 1) (e k z))) = ι (k + 1) (h k z)
      rw [hComm k z, ← hComm (k + 1) (h k z), hι_succ, hι_succ]
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [gOdd, hk, ↓reduceIte, hk1, Embedding.comp_apply,
        ElementaryEmbedding.coe_toEmbedding]
      rfl
  have hgOdd_compat : ∀ {i j : ℕ} (hij : i ≤ j) (z : G i),
      gOdd j (f i j hij z) = gOdd i z := by
    intro i j hij z
    refine Nat.le_induction ?_ ?_ j hij
    · change gOdd i (natElementaryChain e i i le_rfl z) = gOdd i z
      rw [natElementaryChain_self]
      rfl
    · intro k hik ih
      have hsub : f i (k + 1) (Nat.le_succ_of_le hik) z = e k (f i k hik z) := by
        change natElementaryChain e i (k + 1) (Nat.le_succ_of_le hik) z = _
        rw [natElementaryChain_succ e hik]
        rfl
      rw [hsub, hgOdd_succ, ih]
  let βFun : D → D := Quotient.lift (fun p : Structure.Sigma f ↦ gEven p.1 p.2) <| by
    rintro ⟨i, z₁⟩ ⟨j, z₂⟩ ⟨k, ik, jk, hz⟩
    dsimp only at ik jk hz ⊢
    rw [← hgEven_compat ik z₁, ← hgEven_compat jk z₂, hz]
  let γFun : D → D := Quotient.lift (fun p : Structure.Sigma f ↦ gOdd p.1 p.2) <| by
    rintro ⟨i, z₁⟩ ⟨j, z₂⟩ ⟨k, ik, jk, hz⟩
    dsimp only at ik jk hz ⊢
    rw [← hgOdd_compat ik z₁, ← hgOdd_compat jk z₂, hz]
  have hβ_ι : ∀ (k : ℕ) (z : G k), βFun (ι k z) = gEven k z := fun _ _ ↦ rfl
  have hγ_ι : ∀ (k : ℕ) (z : G k), γFun (ι k z) = gOdd k z := fun _ _ ↦ rfl
  have hγβ : ∀ w : D, γFun (βFun w) = w := by
    intro w
    refine DirectLimit.inductionOn w fun k z ↦ ?_
    have hstep : ∀ (k : ℕ) (z : G k), k % 2 = 0 →
        γFun (βFun (DirectLimit.of L' ℕ G f k z)) = DirectLimit.of L' ℕ G f k z := by
      intro k z hk
      have hβ : βFun (DirectLimit.of L' ℕ G f k z) = ι (k + 1) (h k z) := by
        change βFun (ι k z) = _
        rw [hβ_ι]
        simp [gEven, hk]
        rfl
      have hk1 : (k + 1) % 2 = 1 := by omega
      rw [hβ, hγ_ι]
      simp only [gOdd, hk1, ↓reduceIte, Embedding.comp_apply, ElementaryEmbedding.coe_toEmbedding]
      change ι (k + 2) (h (k + 1) (h k z)) = ι k z
      rw [← hComm k z, hι_succ, hι_succ]
    by_cases hk : k % 2 = 0
    · exact hstep k z hk
    · have hk1 : (k + 1) % 2 = 0 := by omega
      rw [← DirectLimit.of_f (i := k) (j := k + 1) (hij := Nat.le_succ k) (x := z)]
      exact hstep (k + 1) (f k (k + 1) (Nat.le_succ k) z) hk1
  have hβγ : ∀ w : D, βFun (γFun w) = w := by
    intro w
    refine DirectLimit.inductionOn w fun k z ↦ ?_
    have hstep : ∀ (k : ℕ) (z : G k), k % 2 = 1 →
        βFun (γFun (DirectLimit.of L' ℕ G f k z)) = DirectLimit.of L' ℕ G f k z := by
      intro k z hk
      have hγ : γFun (DirectLimit.of L' ℕ G f k z) = ι (k + 1) (h k z) := by
        change γFun (ι k z) = _
        rw [hγ_ι]
        simp [gOdd, hk]
        rfl
      have hk1 : (k + 1) % 2 = 0 := by omega
      rw [hγ, hβ_ι]
      simp only [gEven, hk1, ↓reduceIte, Embedding.comp_apply, ElementaryEmbedding.coe_toEmbedding]
      change ι (k + 2) (h (k + 1) (h k z)) = ι k z
      rw [← hComm k z, hι_succ, hι_succ]
    by_cases hk : k % 2 = 1
    · exact hstep k z hk
    · have hk1 : (k + 1) % 2 = 1 := by omega
      rw [← DirectLimit.of_f (i := k) (j := k + 1) (hij := Nat.le_succ k) (x := z)]
      exact hstep (k + 1) (f k (k + 1) (Nat.le_succ k) z) hk1
  let β : @Language.Equiv L D D sDL sDL :=
    { toFun := βFun
      invFun := γFun
      left_inv := hγβ
      right_inv := hβγ
      map_fun' := fun {m} fn xs ↦ by
        obtain ⟨i, ys, hxs⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f xs
        have hxs' : xs = fun a ↦ ι i (ys a) := hxs
        rw [hxs']
        have _ : @LHom.IsExpansionOn L L' (addRelLHom L n) D sDL _ :=
          @LHom.isExpansionOn_reduct L L' (addRelLHom L n) D _
        have _ : @LHom.IsExpansionOn L L' (addRelLHom L n) (G i) (sGL i) (sG i) :=
          @LHom.isExpansionOn_reduct L L' (addRelLHom L n) (G i) (sG i)
        have hD_map :=
          @LHom.map_onFunction L L' (addRelLHom L n) D sDL _ _ m fn (fun a ↦ ι i (ys a))
        dsimp only [addRelLHom] at hD_map
        have hGi_map :=
          @LHom.map_onFunction L L' (addRelLHom L n) (G i) (sGL i) (sG i) _ m fn ys
        dsimp only [addRelLHom] at hGi_map
        have hlhs_L' : @Structure.funMap L' D _ m fn (fun a ↦ ι i (ys a)) =
            ι i (@Structure.funMap L' (G i) (sG i) m fn ys) :=
          DirectLimit.funMap_quotient_mk'_sigma_mk' G f
        have hlhs : @Structure.funMap L D sDL m fn (fun a ↦ ι i (ys a)) =
            ι i (@Structure.funMap L (G i) (sGL i) m fn ys) :=
          hD_map.symm.trans (hlhs_L'.trans (congrArg (ι i) hGi_map))
        have hrhs : (βFun ∘ fun a ↦ ι i (ys a)) = gEven i ∘ ys :=
          funext fun a ↦ hβ_ι i (ys a)
        change βFun (@Structure.funMap L D sDL m fn (fun a ↦ ι i (ys a))) =
          @Structure.funMap L D sDL m fn (βFun ∘ fun a ↦ ι i (ys a))
        rw [hlhs, hβ_ι, hrhs, @Embedding.map_fun L (G i) D (sGL i) sDL (gEven i) m fn ys]
      map_rel' := fun {m} rl xs ↦ by
        obtain ⟨i, ys, hxs⟩ := DirectLimit.exists_quotient_mk'_sigma_mk'_eq G f xs
        have hxs' : xs = fun a ↦ ι i (ys a) := hxs
        rw [hxs']
        have _ : @LHom.IsExpansionOn L L' (addRelLHom L n) D sDL _ :=
          @LHom.isExpansionOn_reduct L L' (addRelLHom L n) D _
        have _ : @LHom.IsExpansionOn L L' (addRelLHom L n) (G i) (sGL i) (sG i) :=
          @LHom.isExpansionOn_reduct L L' (addRelLHom L n) (G i) (sG i)
        have hD_map :=
          @LHom.map_onRelation L L' (addRelLHom L n) D sDL _ _ m rl (fun a ↦ ι i (ys a))
        dsimp only [addRelLHom] at hD_map
        have hGi_map :=
          @LHom.map_onRelation L L' (addRelLHom L n) (G i) (sGL i) (sG i) _ m rl ys
        dsimp only [addRelLHom] at hGi_map
        have hlhs_L' : @Structure.RelMap L' D _ m (Sum.inl rl) (fun a ↦ ι i (ys a)) =
            @Structure.RelMap L' (G i) (sG i) m (Sum.inl rl) ys :=
          DirectLimit.relMap_quotient_mk'_sigma_mk' G f
        have hlhs : @Structure.RelMap L D sDL m rl (fun a ↦ ι i (ys a)) =
            @Structure.RelMap L (G i) (sGL i) m rl ys :=
          hD_map.symm.trans (hlhs_L'.trans hGi_map)
        have hrhs : (βFun ∘ fun a ↦ ι i (ys a)) = gEven i ∘ ys :=
          funext fun a ↦ hβ_ι i (ys a)
        change @Structure.RelMap L D sDL m rl (βFun ∘ fun a ↦ ι i (ys a)) ↔
          @Structure.RelMap L D sDL m rl (fun a ↦ ι i (ys a))
        rw [hrhs, @Embedding.map_rel L (G i) D (sGL i) sDL (gEven i) m rl ys, hlhs] }
  let x : Fin n → D := (ι 0 : N₀ → D) ∘ a₀
  have hEquivD : @ElementarilyEquivalent L' M D (addRelStructure L M R) _ :=
    @ElementarilyEquivalent.trans L' M N₀ D (addRelStructure L M R) sN₀ _
      hEquivN₀ (ι 0).elementarilyEquivalent
  have hx_mem : x ∈ addRelPred L D := by
    change Structure.RelMap (addRelSymb L n) ((ι 0 : N₀ → D) ∘ a₀)
    rw [((ι 0 : N₀ ↪ₑ[L'] D)).map_rel]
    exact ha₀
  have hβx_eq : (β ∘ x) = (ι 0 : N₀ → D) ∘ b₀ := by
    ext k
    change βFun ((ι 0 : N₀ → D) (a₀ k)) = (ι 0 : N₀ → D) (b₀ k)
    rw [hβ_ι 0 (a₀ k)]
    simp only [gEven, Nat.zero_mod, ↓reduceIte, Embedding.comp_apply,
      ElementaryEmbedding.coe_toEmbedding]
    have hstepk : h 0 (a₀ k) = e 0 (b₀ k) := (congrFun hStep₀ k).symm
    change ι 1 (h 0 (a₀ k)) = (ι 0 : N₀ → D) (b₀ k)
    rw [hstepk, hι_succ 0 (b₀ k)]
  have hβx_notMem : (β ∘ x) ∉ addRelPred L D := by
    rw [hβx_eq]
    change ¬ Structure.RelMap (addRelSymb L n) ((ι 0 : N₀ → D) ∘ b₀)
    rw [((ι 0 : N₀ ↪ₑ[L'] D)).map_rel]
    exact hb₀
  exact ⟨D, inferInstance, β, x, hEquivD, hx_mem, hβx_notMem⟩

/-- **Svenonius's Definability Theorem (Contrapositive Witness Form)**: if an $n$-ary relation
$R \subseteq M^n$ is not $\emptyset$-definable in $M : \mathrm{Type}\,w$ (in language
$L : \mathrm{Language}.\{u, v\}$), then there exists an $(L \cup \{P\})$-elementarily equivalent
expansion $(D, S) \equiv_{L \cup \{P\}} (M, R)$ in $\mathrm{Type}\,(\max u\,v\,w)$ admitting an
$L$-automorphism $\beta : D \simeq_L D$ that fails to preserve $S$. -/
theorem svenonius_exists_equiv_not_preserve {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {R : Set (Fin n → M)} (hndef : ¬ (∅ : Set M).Definable L R) :
    ∃ (D : Type (max u v w)) (_ : (addRelLang L n).Structure D)
      (β : @Language.Equiv L D D ((addRelLHom L n).reduct D) ((addRelLHom L n).reduct D))
      (x : Fin n → D),
      @ElementarilyEquivalent (addRelLang L n) M D (addRelStructure L M R) _ ∧
      x ∈ addRelPred L D ∧ (β ∘ x) ∉ addRelPred L D := by
  rcases isEmpty_or_nonempty M with hE | hNE
  · exfalso
    apply hndef
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · by_cases hmem : (Fin.elim0 : Fin 0 → M) ∈ R
      · have hR : R = Set.univ := Set.eq_univ_of_forall fun x : Fin 0 → M ↦
          Subsingleton.elim x Fin.elim0 ▸ hmem
        rw [hR]
        exact Set.definable_univ
      · have hR : R = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
          hmem (Subsingleton.elim x Fin.elim0 ▸ hx)
        rw [hR]
        exact Set.definable_empty
    · have _ : IsEmpty (Fin n → M) := ⟨fun x ↦ isEmptyElim (x ⟨0, hn⟩)⟩
      have hR : R = ∅ := Set.eq_empty_of_forall_notMem fun x ↦ isEmptyElim x
      rw [hR]
      exact Set.definable_empty
  · exact svenonius_of_nonempty hndef

/-- **Svenonius's Definability Theorem (Forward Direction)**: if $R \subseteq M^n$ is
$\emptyset$-definable in $M$, then in every $(L \cup \{P\})$-elementarily equivalent model
$(D, S) \equiv_{L \cup \{P\}} (M, R)$, $S$ is preserved pointwise by every $L$-automorphism of
$D$. -/
theorem svenonius_forward {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {R : Set (Fin n → M)} (hdef : (∅ : Set M).Definable L R)
    {D : Type z} [(addRelLang L n).Structure D]
    (heq : @ElementarilyEquivalent (addRelLang L n) M D (addRelStructure L M R) _)
    (β : @Language.Equiv L D D ((addRelLHom L n).reduct D) ((addRelLHom L n).reduct D))
    (x : Fin n → D) :
    (β ∘ x) ∈ addRelPred L D ↔ x ∈ addRelPred L D := by
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp hdef
  let L' := addRelLang L n
  let φ' : L'.Formula (Fin n) := (addRelLHom L n).onFormula φ
  let ψ₀ : L'.Formula (Fin n) := ((addRelSymb L n).formula Term.var).iff φ'
  let σ_def : L'.Sentence := Formula.iAlls (Fin n) (ψ₀.relabel Sum.inr)
  have hM : @Sentence.Realize L' M (addRelStructure L M R) σ_def := by
    let _ := addRelStructure L M R
    have hExp : (addRelLHom L n).IsExpansionOn M := addRelLHom_isExpansionOn L M R
    change (Formula.iAlls (Fin n) (ψ₀.relabel Sum.inr)).Realize default
    rw [Formula.realize_iAlls]
    intro v
    rw [Formula.realize_relabel]
    change ψ₀.Realize (Sum.elim default v ∘ Sum.inr)
    have hcomp : Sum.elim (default : Empty → M) v ∘ Sum.inr = v := rfl
    rw [hcomp]
    simp only [ψ₀, Formula.realize_iff, Formula.realize_rel, Term.realize_var]
    have hLHS : @Structure.RelMap L' M (addRelStructure L M R) n (addRelSymb L n)
        (fun i ↦ v i) ↔ v ∈ R := Iff.rfl
    have hRHS : φ'.Realize v ↔ v ∈ R := by
      rw [LHom.realize_onFormula]
      simpa [Set.mem_ofPred_eq] using (Set.ext_iff.mp hφ v).symm
    exact hLHS.trans hRHS.symm
  have hD : @Sentence.Realize L' D _ σ_def :=
    ((@elementarilyEquivalent_iff L' M D (addRelStructure L M R) _).mp heq σ_def).mp hM
  let _ : L.Structure D := (addRelLHom L n).reduct D
  have hD_def : (∅ : Set D).Definable L (addRelPred (n := n) L D) := by
    have hExp : (addRelLHom L n).IsExpansionOn D := addRelLHom_reduct_isExpansionOn D
    rw [Set.empty_definable_iff]
    refine ⟨φ, Set.ext fun v ↦ ?_⟩
    rw [Set.mem_ofPred_eq]
    change (Formula.iAlls (Fin n) (ψ₀.relabel Sum.inr)).Realize default at hD
    rw [Formula.realize_iAlls] at hD
    have hDv := hD v
    rw [Formula.realize_relabel] at hDv
    have hcomp : Sum.elim (default : Empty → D) v ∘ Sum.inr = v := rfl
    change ψ₀.Realize (Sum.elim default v ∘ Sum.inr) at hDv
    rw [hcomp] at hDv
    simp only [ψ₀, Formula.realize_iff, Formula.realize_rel, Term.realize_var] at hDv
    have hLHS : @Structure.RelMap L' D _ n (addRelSymb L n) v ↔ v ∈ addRelPred L D := Iff.rfl
    have hRHS : φ'.Realize v ↔ φ.Realize v := LHom.realize_onFormula (addRelLHom L n) φ
    exact hLHS.symm.trans (hDv.trans hRHS)
  obtain ⟨ψ, hψ⟩ := Set.empty_definable_iff.mp hD_def
  have hψ' : ∀ v : Fin n → D, v ∈ addRelPred L D ↔ ψ.Realize v := fun v ↦
    (Set.ext_iff.mp hψ v).trans (Iff.of_eq Set.mem_ofPred_eq)
  rw [hψ', hψ']
  exact StrongHomClass.realize_formula β ψ

/-- **Svenonius's Definability Theorem**: an $n$-ary relation $R \subseteq M^n$ on an
$L$-structure $M : \mathrm{Type}\,w$ (with $L : \mathrm{Language}.\{u, v\}$) is
$\emptyset$-definable in $M$ if and only if in every $(L \cup \{P\})$-elementarily equivalent
structure $D : \mathrm{Type}\,(\max u\,v\,w)$, every $L$-automorphism of $D$ preserves the
interpretation of $P$. Proved strictly under standard Lean axioms. -/
theorem svenonius_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {R : Set (Fin n → M)} :
    (∅ : Set M).Definable L R ↔
      ∀ (D : Type (max u v w)) [(addRelLang L n).Structure D],
        @ElementarilyEquivalent (addRelLang L n) M D (addRelStructure L M R) _ →
        ∀ (β : @Language.Equiv L D D ((addRelLHom L n).reduct D) ((addRelLHom L n).reduct D))
          (x : Fin n → D),
          (β ∘ x) ∈ addRelPred L D ↔ x ∈ addRelPred L D := by
  constructor
  · intro hdef D _ heq β x
    exact svenonius_forward hdef heq β x
  · intro hinv
    by_contra hndef
    obtain ⟨D, sD, β, x, heq, hx, hβx⟩ := svenonius_exists_equiv_not_preserve hndef
    let _ := sD
    exact hβx ((hinv D heq β x).mpr hx)

end ChainAndSvenonius

end FirstOrder.Language
