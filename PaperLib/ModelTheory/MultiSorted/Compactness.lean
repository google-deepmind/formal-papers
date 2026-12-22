module

public import PaperLib.ModelTheory.MultiSorted.FlatFormula
public import PaperLib.ModelTheory.MultiSorted.WithConstants

import PaperLib.ModelTheory.MultiSorted.ElementaryMap
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Multi-Sorted Ultraproducts, Compactness, and Constant-Variable Flatness Invariance

This module establishes preservation and reflection of sort support and `S₀`-flatness under
constant-variable bijections `constantsToVars` / `varsToConstants`, constructs sort-wise
multi-sorted ultraproducts (allowing empty sort carriers and empty structures), proves Łoś's
theorem for bounded formulas and sentences, and deduces the multi-sorted compactness theorem for
theory satisfiability and bounded-formula semantic consequence.

## Main declarations

- `FirstOrder.MSLanguage.MSTerm.hasSortSupport_constantsToVars_iff`,
  `FirstOrder.MSLanguage.MSTerm.hasSortSupport_varsToConstants_iff`,
  `FirstOrder.MSLanguage.MSTerm.hasSortSupport_constantsVarsEquiv_iff`,
  `FirstOrder.MSLanguage.MSBoundedFormula.isFlatFormula_constantsToVars_iff`,
  `FirstOrder.MSLanguage.MSBoundedFormula.isFlatFormula_varsToConstants_iff`,
  `FirstOrder.MSLanguage.MSBoundedFormula.isFlatFormula_constantsVarsEquiv_iff`: sort-support and
  `S₀`-flatness invariance under constant-variable translations.
- `FirstOrder.MSLanguage.MSTheory.isSatisfiable_iff_isFinitelySatisfiable`: multi-sorted
  compactness theorem for theory satisfiability (allowing empty sorts and empty structures).
- `FirstOrder.MSLanguage.MSTheory.modelsBoundedFormula_iff_exists_finset`: compactness of semantic
  entailment `T ⊨ᵇ φ` for arbitrary multi-sorted bounded formulas.

## References

* Sean Cox, Jonathan Feigert, Mark Kamsma, Marcos Mazari-Armida, Jiří Rosický, *Cofibrant
  generation of pure monomorphisms in presheaf categories*, arXiv:2506.20278 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section ConstantsVarsFlatness

/- Explicit universe variables parameterize symbol, sort, and variable universes. -/
universe u v w z₁ z₂

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w}

/-- Converting constants `γ` to variables preserves `MSTerm.HasSortSupport S₀`. -/
lemma MSTerm.HasSortSupport.constantsToVars {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁}
    {α : S → Type z₂} {S₀ : Set S} {s : S} {t : L[[γ]].MSTerm α s}
    (ht : t.HasSortSupport S₀) : t.constantsToVars.HasSortSupport S₀ := by
  induction ht with
  | @var s₀ hs x => exact .var (β := fun r ↦ γ r ⊕ α r) hs (Sum.inr x)
  | @func n σ s₀ hs f _ _ ih =>
    rcases f with f₀ | c
    · exact .func hs f₀ ih
    · cases n with
      | zero => exact .var (β := fun r ↦ γ r ⊕ α r) hs (Sum.inl c)
      | succ _ => exact c.elim

/-- Converting variables `γ` to constants preserves `MSTerm.HasSortSupport S₀`. -/
lemma MSTerm.HasSortSupport.varsToConstants {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁}
    {α : S → Type z₂} {S₀ : Set S} {s : S} {t : L.MSTerm (fun r ↦ γ r ⊕ α r) s}
    (ht : t.HasSortSupport S₀) : t.varsToConstants.HasSortSupport S₀ := by
  induction ht with
  | var hs x =>
    rcases x with c | a
    · exact .func hs (con c) fun i ↦ i.elim0
    · exact .var hs a
  | func hs f _ ih =>
    exact .func hs ((L.lhomWithConstants γ).onFunction f) ih

/-- Converting constants `γ` to variables preserves and reflects `MSTerm.HasSortSupport S₀`. -/
@[simp, grind =] theorem MSTerm.hasSortSupport_constantsToVars_iff
    {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁} {α : S → Type z₂} {S₀ : Set S}
    {s : S} (t : L[[γ]].MSTerm α s) :
    t.constantsToVars.HasSortSupport S₀ ↔ t.HasSortSupport S₀ :=
  ⟨fun h ↦ by
    simpa using (MSTerm.constantsVarsEquiv (L := L) (α := γ) (β := α) (s := s)).left_inv t ▸
      h.varsToConstants,
   fun h ↦ h.constantsToVars⟩

/-- Converting variables `γ` to constants preserves and reflects `MSTerm.HasSortSupport S₀`. -/
@[simp, grind =] theorem MSTerm.hasSortSupport_varsToConstants_iff
    {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁} {α : S → Type z₂} {S₀ : Set S}
    {s : S} (t : L.MSTerm (fun r ↦ γ r ⊕ α r) s) :
    t.varsToConstants.HasSortSupport S₀ ↔ t.HasSortSupport S₀ := by
  rw [← hasSortSupport_constantsToVars_iff]
  exact Eq.to_iff (congrArg (HasSortSupport S₀)
    ((MSTerm.constantsVarsEquiv (L := L) (α := γ) (β := α) (s := s)).right_inv t))

/-- The term equivalence `MSTerm.constantsVarsEquiv` preserves and reflects
`MSTerm.HasSortSupport S₀`. -/
@[grind =] lemma MSTerm.hasSortSupport_constantsVarsEquiv_iff
    {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁} {α : S → Type z₂} {S₀ : Set S}
    {s : S} (t : L[[γ]].MSTerm α s) :
    (MSTerm.constantsVarsEquiv t).HasSortSupport S₀ ↔ t.HasSortSupport S₀ :=
  hasSortSupport_constantsToVars_iff t

/-- Converting constants `γ` to free variables preserves and reflects `IsFlatFormula S₀`. -/
@[simp, grind =] theorem MSBoundedFormula.isFlatFormula_constantsToVars_iff
    {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁} {α : S → Type z₂} {S₀ : Set S}
    {Γ : List S} (φ : L[[γ]].MSBoundedFormula α Γ) :
    φ.constantsToVars.IsFlatFormula S₀ ↔ φ.IsFlatFormula S₀ := by
  induction φ with
  | falsum =>
    exact ⟨fun _ ↦ .falsum, fun _ ↦ .falsum⟩
  | equal t₁ t₂ =>
    change IsFlatFormula S₀ (.equal _ _) ↔ IsFlatFormula S₀ (.equal t₁ t₂)
    simp
  | rel R ts =>
    cases R with
    | inl R₀ =>
      refine ⟨fun h ↦ .rel ((L.lhomWithConstants γ).onRelation R₀) fun i ↦ ?_,
        fun h ↦ .rel R₀ fun i ↦ ?_⟩
      · cases h with | rel _ hts => simpa using hts i
      · cases h with | rel _ hts => simpa using hts i
    | inr e => exact e.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change IsFlatFormula S₀ (φ₁.constantsToVars.imp φ₂.constantsToVars) ↔ _
    simp [ih₁, ih₂]
  | all s φ ih =>
    change IsFlatFormula S₀ (φ.constantsToVars.all s) ↔ _
    simp [ih]

/-- Converting free variables `γ` to constants preserves and reflects `IsFlatFormula S₀`. -/
@[simp, grind =] theorem MSBoundedFormula.isFlatFormula_varsToConstants_iff
    {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁} {α : S → Type z₂} {S₀ : Set S}
    {Γ : List S} (φ : L.MSBoundedFormula (fun r ↦ γ r ⊕ α r) Γ) :
    φ.varsToConstants.IsFlatFormula S₀ ↔ φ.IsFlatFormula S₀ := by
  rw [← isFlatFormula_constantsToVars_iff]
  exact Eq.to_iff (congrArg (IsFlatFormula S₀)
    ((MSBoundedFormula.constantsVarsEquiv (L := L) (α := γ) (β := α) (Γ := Γ)).right_inv φ))

/-- The bounded-formula equivalence `MSBoundedFormula.constantsVarsEquiv` preserves and reflects
`IsFlatFormula S₀`. -/
@[grind =] lemma MSBoundedFormula.isFlatFormula_constantsVarsEquiv_iff
    {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁} {α : S → Type z₂} {S₀ : Set S}
    {Γ : List S} (φ : L[[γ]].MSBoundedFormula α Γ) :
    (MSBoundedFormula.constantsVarsEquiv φ).IsFlatFormula S₀ ↔ φ.IsFlatFormula S₀ :=
  isFlatFormula_constantsToVars_iff φ

/-- The formula equivalence `MSFormula.constantsVarsEquiv` preserves and reflects
`IsFlatFormula S₀`. -/
@[grind =] lemma MSFormula.isFlatFormula_constantsVarsEquiv_iff
    {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁} {α : S → Type z₂} {S₀ : Set S}
    (φ : L[[γ]].MSFormula α) :
    (MSFormula.constantsVarsEquiv φ).IsFlatFormula S₀ ↔ φ.IsFlatFormula S₀ :=
  MSBoundedFormula.isFlatFormula_constantsToVars_iff φ

/-- The sentence equivalence `MSSentence.constantsVarsEquiv` preserves and reflects
`IsFlatFormula S₀`. -/
@[grind =] lemma MSSentence.isFlatFormula_constantsVarsEquiv_iff
    {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁} {S₀ : Set S}
    (φ : L[[γ]].MSSentence) :
    (MSSentence.constantsVarsEquiv φ).IsFlatFormula S₀ ↔ φ.IsFlatFormula S₀ := by
  simp [MSSentence.constantsVarsEquiv_apply]

/-- The inverse equivalence `MSSentence.constantsVarsEquiv.symm` preserves and reflects
`IsFlatFormula S₀`. -/
@[grind =] lemma MSSentence.isFlatFormula_constantsVarsEquiv_symm_iff
    {L : MSLanguage.{u, v, w} S} {γ : S → Type z₁} {S₀ : Set S}
    (ψ : L.MSFormula γ) :
    (MSSentence.constantsVarsEquiv.symm ψ).IsFlatFormula S₀ ↔ ψ.IsFlatFormula S₀ := by
  simp [MSSentence.constantsVarsEquiv_symm_apply]

end FirstOrder.MSLanguage

end ConstantsVarsFlatness

section UltraproductCompactness

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ z₁

namespace FirstOrder.MSLanguage

open Filter
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

private def UltraGerm {I : Type w₁} (U : Ultrafilter I) (M : I → S → Type w₁) (s : S) :
    Type w₁ :=
  Subtype (fun (_ : ∀ i, Nonempty (M i s) → M i s) ↦ {i | Nonempty (M i s)} ∈ (U : Filter I))

private def ultraSetoid {I : Type w₁} (U : Ultrafilter I) (M : I → S → Type w₁) (s : S) :
    Setoid (UltraGerm U M s) where
  r f g := ∀ᶠ i in (U : Filter I), ∀ h : Nonempty (M i s), f.val i h = g.val i h
  iseqv :=
    ⟨fun _ ↦ Eventually.of_forall fun _ _ ↦ rfl,
     fun h ↦ h.mono fun _ hi hne ↦ (hi hne).symm,
     fun h₁ h₂ ↦ (h₁.and h₂).mono fun _ ⟨ha, hb⟩ hne ↦ (ha hne).trans (hb hne)⟩

private def UltraCarrier {I : Type w₁} (U : Ultrafilter I) (M : I → S → Type w₁) (s : S) :
    Type w₁ :=
  Quotient (ultraSetoid U M s)

private noncomputable def ultraChoice {I : Type w₁} {U : Ultrafilter I} {M : I → S → Type w₁}
    {s : S} (x : UltraCarrier U M s) : UltraGerm U M s :=
  Quotient.out x

private lemma ultra_out_mk_eventually {I : Type w₁} {U : Ultrafilter I} {M : I → S → Type w₁}
    {s : S} (g : UltraGerm U M s) :
    ∀ᶠ i in (U : Filter I), ∀ h : Nonempty (M i s),
      (ultraChoice (Quotient.mk (ultraSetoid U M s) g)).val i h = g.val i h :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (ultraSetoid U M s) g))

private lemma ultra_eq_iff {I : Type w₁} {U : Ultrafilter I} {M : I → S → Type w₁}
    {s : S} (x y : UltraCarrier U M s) :
    x = y ↔ ∀ᶠ i in (U : Filter I), ∀ h : Nonempty (M i s),
      (ultraChoice x).val i h = (ultraChoice y).val i h := by
  refine ⟨fun h ↦ by subst h; exact Eventually.of_forall fun _ _ ↦ rfl, fun h ↦ ?_⟩
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  exact Quotient.sound h

@[instance_reducible]
private noncomputable def ultraStructure {I : Type w₁} (U : Ultrafilter I)
    (M : I → S → Type w₁) (str : ∀ i, L.MSStructure (M i)) :
    L.MSStructure (UltraCarrier U M) where
  funMap {n σ s} f xs := by
    classical
    have hmem : {i | Nonempty (M i s)} ∈ (U : Filter I) := by
      have hall : ∀ᶠ i in (U : Filter I), ∀ j : Fin n, Nonempty (M i (σ j)) :=
        eventually_all.mpr fun j ↦ (ultraChoice (xs j)).property
      exact hall.mono fun i hi ↦ ⟨(str i).funMap f fun j ↦ (ultraChoice (xs j)).val i (hi j)⟩
    exact Quotient.mk (ultraSetoid U M s)
      ⟨fun i hne ↦
        if hi : ∀ j : Fin n, Nonempty (M i (σ j)) then
          (str i).funMap f fun j ↦ (ultraChoice (xs j)).val i (hi j)
        else
          Classical.choice hne, hmem⟩
  relMap {n σ} R :=
    { xs | ∀ᶠ i in (U : Filter I), ∃ hi : ∀ j : Fin n, Nonempty (M i (σ j)),
        (fun j ↦ (ultraChoice (xs j)).val i (hi j)) ∈ (str i).relMap R }

private lemma ultra_bvar_nonempty {I : Type w₁} (U : Ultrafilter I)
    (M : I → S → Type w₁) {Γ : List S} (xs : ∀ ⦃s⦄, BVar Γ s → UltraCarrier U M s) :
    ∀ᶠ i in (U : Filter I), ∀ r, BVar Γ r → Nonempty (M i r) := by
  have : Finite (Σ r, BVar Γ r) := BVar.instFiniteSigma Γ
  cases nonempty_fintype (Σ r, BVar Γ r)
  exact (eventually_all.mpr fun p : Σ r, BVar Γ r ↦ (ultraChoice (xs p.2)).property).mono
    fun _ hi r u ↦ hi ⟨r, u⟩

private lemma ultra_term_realize_bvar {I : Type w₁} (U : Ultrafilter I)
    (M : I → S → Type w₁) (str : ∀ i, L.MSStructure (M i))
    {Γ : List S} (xs : ∀ ⦃s⦄, BVar Γ s → UltraCarrier U M s)
    {s : S} (t : L.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s) :
    ∀ᶠ i in (U : Filter I), ∀ (hΓ : ∀ r, BVar Γ r → Nonempty (M i r)) (hs : Nonempty (M i s)),
      (ultraChoice (@MSTerm.realize S L (UltraCarrier U M) (ultraStructure U M str)
        (fun r ↦ Empty ⊕ BVar Γ r) (fun r ↦ Sum.elim Empty.elim (@xs r)) s t)).val i hs =
      @MSTerm.realize S L (M i) (str i) (fun r ↦ Empty ⊕ BVar Γ r)
        (fun r ↦ Sum.elim Empty.elim (fun u ↦ (ultraChoice (xs u)).val i (hΓ r u))) s t := by
  induction t with
  | var x =>
    rcases x with e | u
    · exact e.elim
    · exact Eventually.of_forall fun _ _ _ ↦ rfl
  | @func n σ s₀ f ts ih =>
    have hall_ih := eventually_all.mpr ih
    let ys : ∀ j : Fin n, UltraCarrier U M (σ j) :=
      fun j ↦ @MSTerm.realize S L (UltraCarrier U M) (ultraStructure U M str)
        (fun r ↦ Empty ⊕ BVar Γ r) (fun r ↦ Sum.elim Empty.elim (@xs r)) (σ j) (ts j)
    have hall_ne : ∀ᶠ i in (U : Filter I), ∀ j : Fin n, Nonempty (M i (σ j)) :=
      eventually_all.mpr fun j ↦ (ultraChoice (ys j)).property
    have hmem : {i | Nonempty (M i s₀)} ∈ (U : Filter I) :=
      hall_ne.mono fun i hi ↦ ⟨(str i).funMap f fun j ↦ (ultraChoice (ys j)).val i (hi j)⟩
    let g : UltraGerm U M s₀ := by
      classical
      exact ⟨fun i hne ↦
        if hi : ∀ j : Fin n, Nonempty (M i (σ j)) then
          (str i).funMap f fun j ↦ (ultraChoice (ys j)).val i (hi j)
        else
          Classical.choice hne, hmem⟩
    have hout := ultra_out_mk_eventually (U := U) (M := M) g
    refine (hout.and (hall_ne.and hall_ih)).mono fun i ⟨ho, hne, heq⟩ hΓ hs ↦ ?_
    change (ultraChoice (Quotient.mk (ultraSetoid U M s₀) g)).val i hs = _
    rw [ho hs]
    dsimp only [g]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact congrArg ((str i).funMap f) (funext fun j ↦ heq j hΓ (hne j))

private lemma ultra_not_eventually_false {I : Type w₁} (U : Ultrafilter I) :
    ¬ (∀ᶠ _ : I in (U : Filter I), False) := by
  intro h
  have hne : Filter.NeBot (U : Filter I) := inferInstance
  exact hne.ne (Filter.empty_mem_iff_bot.mp h)

private lemma ultra_all_realize_step {I : Type w₁} (U : Ultrafilter I)
    (M : I → S → Type w₁) (str : ∀ i, L.MSStructure (M i))
    {Γ₀ : List S} {s₀ : S} (θ : L.MSBoundedFormula (fun _ ↦ Empty) (s₀ :: Γ₀))
    (ih : ∀ xs : ∀ ⦃s⦄, BVar (s₀ :: Γ₀) s → UltraCarrier U M s,
      @MSBoundedFormula.Realize S L (UltraCarrier U M) (ultraStructure U M str)
        (fun _ ↦ Empty) (s₀ :: Γ₀) θ (fun _ ↦ Empty.elim) xs ↔
      ∀ᶠ i in (U : Filter I), ∃ hΓ : ∀ r, BVar (s₀ :: Γ₀) r → Nonempty (M i r),
        @MSBoundedFormula.Realize S L (M i) (str i) (fun _ ↦ Empty) (s₀ :: Γ₀) θ
          (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ (ultraChoice (xs u)).val i (hΓ r u)))
    (xs : ∀ ⦃s⦄, BVar Γ₀ s → UltraCarrier U M s) :
    @MSBoundedFormula.Realize S L (UltraCarrier U M) (ultraStructure U M str)
      (fun _ ↦ Empty) Γ₀ (θ.all s₀) (fun _ ↦ Empty.elim) xs ↔
    ∀ᶠ i in (U : Filter I), ∃ hΓ : ∀ r, BVar Γ₀ r → Nonempty (M i r),
      @MSBoundedFormula.Realize S L (M i) (str i) (fun _ ↦ Empty) Γ₀ (θ.all s₀)
        (fun _ ↦ Empty.elim) (fun ⦃r⦄ u ↦ (ultraChoice (xs u)).val i (hΓ r u)) := by
  have hmem := ultra_bvar_nonempty U M xs
  let _ := ultraStructure U M str
  rw [MSBoundedFormula.realize_all]
  simp_rw [show ∀ i (hΓ : ∀ r, BVar Γ₀ r → Nonempty (M i r)),
      @MSBoundedFormula.Realize S L (M i) (str i) _ _ (θ.all s₀) (fun _ ↦ Empty.elim)
        (fun ⦃r⦄ u ↦ (ultraChoice (xs u)).val i (hΓ r u)) ↔
      ∀ a : M i s₀, @MSBoundedFormula.Realize S L (M i) (str i) _ _ θ (fun _ ↦ Empty.elim)
        (BVar.cons a fun ⦃r⦄ u ↦ (ultraChoice (xs u)).val i (hΓ r u)) from
    fun i _ ↦ @MSBoundedFormula.realize_all S L (M i) (str i) _ _ _ _ _ _]
  by_cases hs₀ : {i | Nonempty (M i s₀)} ∈ (U : Filter I)
  · refine ⟨fun hall ↦ ?_, fun hev a ↦ ?_⟩
    · by_contra hnot
      rw [← Ultrafilter.eventually_not] at hnot
      have hex : ∀ i, Nonempty (M i s₀) → (hΓ : ∀ r, BVar Γ₀ r → Nonempty (M i r)) →
          (¬ ∃ hΓ' : ∀ r, BVar Γ₀ r → Nonempty (M i r),
            ∀ a : M i s₀, @MSBoundedFormula.Realize S L (M i) (str i) _ _ θ
              (fun _ ↦ Empty.elim)
              (BVar.cons a fun ⦃r⦄ u ↦ (ultraChoice (xs u)).val i (hΓ' r u))) →
          ∃ a : M i s₀, ¬ @MSBoundedFormula.Realize S L (M i) (str i) _ _ θ
            (fun _ ↦ Empty.elim)
            (BVar.cons a fun ⦃r⦄ u ↦ (ultraChoice (xs u)).val i (hΓ r u)) := by
        intro i _ hΓ hn
        by_contra hall_a
        exact hn ⟨hΓ, fun a ↦ Classical.not_not.mp fun hna ↦ hall_a ⟨a, hna⟩⟩
      let g : UltraGerm U M s₀ := by
        classical
        exact ⟨fun i hne ↦
          if hc : ∃ hΓ : ∀ r, BVar Γ₀ r → Nonempty (M i r),
              ¬ ∃ hΓ' : ∀ r, BVar Γ₀ r → Nonempty (M i r),
                ∀ a : M i s₀, @MSBoundedFormula.Realize S L (M i) (str i) _ _ θ
                  (fun _ ↦ Empty.elim)
                  (BVar.cons a fun ⦃r⦄ u ↦ (ultraChoice (xs u)).val i (hΓ' r u)) then
            Classical.choose (hex i hne hc.choose hc.choose_spec)
          else
            Classical.choice hne, hs₀⟩
      let aU : UltraCarrier U M s₀ := Quotient.mk (ultraSetoid U M s₀) g
      have haU := (ih (BVar.cons aU xs)).mp (hall aU)
      have hout := ultra_out_mk_eventually (U := U) (M := M) g
      have hbad : ∀ᶠ i in (U : Filter I), False := by
        refine (haU.and (hout.and (hmem.and hnot))).mono fun i ⟨⟨hΓ₁, hθ⟩, ho, hΓ, hn⟩ ↦ ?_
        have hne : Nonempty (M i s₀) := hΓ₁ s₀ BVar.zero
        have hc : ∃ hΓ₀ : ∀ r, BVar Γ₀ r → Nonempty (M i r), _ := ⟨hΓ, hn⟩
        have hspec := Classical.choose_spec (hex i hne hc.choose hc.choose_spec)
        apply hspec
        convert hθ using 1
        funext r u
        cases u with
        | zero =>
          change Classical.choose _ = (ultraChoice aU).val i (hΓ₁ s₀ BVar.zero)
          rw [ho (hΓ₁ s₀ BVar.zero)]
          dsimp only [g]
          rw [dite_eq_left_of_eq_true (eq_true hc)]
        | succ w => rfl
      exact ultra_not_eventually_false U hbad
    · rw [ih (BVar.cons a xs)]
      have ha_ne : ∀ᶠ i in (U : Filter I), Nonempty (M i s₀) := (ultraChoice a).property
      refine (hev.and ha_ne).mono fun i ⟨⟨hΓ, hall_i⟩, hne⟩ ↦ ?_
      have hΓ₁ : ∀ r, BVar (s₀ :: Γ₀) r → Nonempty (M i r) := fun r u ↦ by
        cases u with
        | zero => exact hne
        | succ w => exact hΓ r w
      refine ⟨hΓ₁, ?_⟩
      convert hall_i ((ultraChoice a).val i hne) using 1
      funext r u
      cases u <;> rfl
  · have hEmptyU : IsEmpty (UltraCarrier U M s₀) :=
      ⟨fun x ↦ hs₀ (ultraChoice x).property⟩
    have hEmptyEv : ∀ᶠ i in (U : Filter I), IsEmpty (M i s₀) := by
      have hc : ∀ᶠ i in (U : Filter I), i ∈ {i | Nonempty (M i s₀)}ᶜ :=
        (Ultrafilter.mem_or_compl_mem U _).resolve_left hs₀
      exact hc.mono fun _ hi ↦ not_nonempty_iff.mp hi
    refine ⟨fun _ ↦ (hmem.and hEmptyEv).mono fun i ⟨hΓ, hE⟩ ↦ ⟨hΓ, fun a ↦ hE.elim a⟩,
      fun _ a ↦ hEmptyU.elim a⟩

private lemma ultra_boundedFormula_realize_empty {I : Type w₁} (U : Ultrafilter I)
    (M : I → S → Type w₁) (str : ∀ i, L.MSStructure (M i)) :
    ∀ {Γ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ)
      (xs : ∀ ⦃s⦄, BVar Γ s → UltraCarrier U M s),
      @MSBoundedFormula.Realize S L (UltraCarrier U M) (ultraStructure U M str)
        (fun _ ↦ Empty) Γ φ (fun _ ↦ Empty.elim) xs ↔
      ∀ᶠ i in (U : Filter I), ∃ hΓ : ∀ r, BVar Γ r → Nonempty (M i r),
        @MSBoundedFormula.Realize S L (M i) (str i) (fun _ ↦ Empty) Γ φ (fun _ ↦ Empty.elim)
          (fun ⦃r⦄ u ↦ (ultraChoice (xs u)).val i (hΓ r u)) := by
  intro Γ φ
  induction φ with
  | falsum =>
    intro xs
    exact ⟨False.elim, fun h ↦ ultra_not_eventually_false U (h.mono fun _ ⟨_, hf⟩ ↦ hf)⟩
  | @equal Γ₀ s₀ t₁ t₂ =>
    intro xs
    have hmem := ultra_bvar_nonempty U M xs
    have ht₁ := ultra_term_realize_bvar U M str xs t₁
    have ht₂ := ultra_term_realize_bvar U M str xs t₂
    let y₁ := @MSTerm.realize S L (UltraCarrier U M) (ultraStructure U M str) _
      (fun r ↦ Sum.elim Empty.elim (@xs r)) s₀ t₁
    have hs₀ : ∀ᶠ i in (U : Filter I), Nonempty (M i s₀) := (ultraChoice y₁).property
    let _ := ultraStructure U M str
    rw [MSBoundedFormula.realize_equal, ultra_eq_iff]
    refine ⟨fun heq ↦ ?_, fun hev ↦ ?_⟩
    · refine (heq.and (hmem.and (hs₀.and (ht₁.and ht₂)))).mono
        fun i ⟨he, hΓ, hs, h₁, h₂⟩ ↦ ⟨hΓ, ?_⟩
      let _ := str i
      rw [MSBoundedFormula.realize_equal, ← h₁ hΓ hs, ← h₂ hΓ hs, he hs]
    · refine (hev.and (ht₁.and ht₂)).mono fun i ⟨⟨hΓ, he⟩, h₁, h₂⟩ hs ↦ ?_
      let _ := str i
      rw [MSBoundedFormula.realize_equal] at he
      rw [h₁ hΓ hs, h₂ hΓ hs, he]
  | @rel Γ₀ n σ R ts =>
    intro xs
    have hmem := ultra_bvar_nonempty U M xs
    have hts : ∀ᶠ i in (U : Filter I), ∀ j : Fin n,
        ∀ (hΓ : ∀ r, BVar Γ₀ r → Nonempty (M i r)) (hj : Nonempty (M i (σ j))),
          (ultraChoice (@MSTerm.realize S L (UltraCarrier U M) (ultraStructure U M str) _
            (fun r ↦ Sum.elim Empty.elim (@xs r)) (σ j) (ts j))).val i hj =
          @MSTerm.realize S L (M i) (str i) _
            (fun r ↦ Sum.elim Empty.elim (fun u ↦ (ultraChoice (xs u)).val i (hΓ r u)))
            (σ j) (ts j) :=
      eventually_all.mpr fun j ↦ ultra_term_realize_bvar U M str xs (ts j)
    let ys : ∀ j : Fin n, UltraCarrier U M (σ j) :=
      fun j ↦ @MSTerm.realize S L (UltraCarrier U M) (ultraStructure U M str) _
        (fun r ↦ Sum.elim Empty.elim (@xs r)) (σ j) (ts j)
    have hne : ∀ᶠ i in (U : Filter I), ∀ j : Fin n, Nonempty (M i (σ j)) :=
      eventually_all.mpr fun j ↦ (ultraChoice (ys j)).property
    change (∀ᶠ i in (U : Filter I), ∃ hi : ∀ j : Fin n, Nonempty (M i (σ j)),
      (fun j ↦ (ultraChoice (ys j)).val i (hi j)) ∈ (str i).relMap R) ↔ _
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · refine (hr.and (hmem.and hts)).mono fun i ⟨⟨hi, hrm⟩, hΓ, heq⟩ ↦ ⟨hΓ, ?_⟩
      let _ := str i
      rw [MSBoundedFormula.realize_rel]
      convert hrm using 1
      funext j
      exact (heq j hΓ (hi j)).symm
    · refine (hr.and (hne.and hts)).mono fun i ⟨⟨hΓ, hrm⟩, hi, heq⟩ ↦ ⟨hi, ?_⟩
      let _ := str i
      rw [MSBoundedFormula.realize_rel] at hrm
      convert hrm using 1
      funext j
      exact heq j hΓ (hi j)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs
    have hmem := ultra_bvar_nonempty U M xs
    let _ := ultraStructure U M str
    rw [MSBoundedFormula.realize_imp, ih₁ xs, ih₂ xs, ← Ultrafilter.eventually_imp]
    refine eventually_congr (hmem.mono fun i hΓ ↦ ?_)
    let _ := str i
    exact ⟨fun h ↦ ⟨hΓ, fun h₁ ↦ (h ⟨hΓ, h₁⟩).2⟩, fun ⟨_, h⟩ ⟨_, h₁⟩ ↦ ⟨hΓ, h h₁⟩⟩
  | @all Γ₀ s₀ θ ih =>
    exact ultra_all_realize_step U M str θ ih

private lemma ultra_sentence_realize {I : Type w₁} (U : Ultrafilter I)
    (M : I → S → Type w₁) (str : ∀ i, L.MSStructure (M i)) (φ : L.MSSentence) :
    @MSSentence.Realize S L (UltraCarrier U M) (ultraStructure U M str) φ ↔
      ∀ᶠ i in (U : Filter I), @MSSentence.Realize S L (M i) (str i) φ := by
  change @MSBoundedFormula.Realize S L (UltraCarrier U M) (ultraStructure U M str)
      (fun _ ↦ Empty) [] φ (fun _ ↦ Empty.elim) BVar.elimNil ↔ _
  rw [ultra_boundedFormula_realize_empty U M str φ BVar.elimNil]
  refine eventually_congr (Eventually.of_forall fun i ↦ ?_)
  change (∃ hΓ : ∀ r, BVar [] r → Nonempty (M i r),
    @MSBoundedFormula.Realize S L (M i) (str i) (fun _ ↦ Empty) [] φ (fun _ ↦ Empty.elim)
      (fun ⦃r⦄ u ↦ (ultraChoice (BVar.elimNil u)).val i (hΓ r u))) ↔
    @MSBoundedFormula.Realize S L (M i) (str i) (fun _ ↦ Empty) [] φ (fun _ ↦ Empty.elim)
      BVar.elimNil
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ Exists.intro (fun _ u ↦ by cases u) ?_⟩
  · convert h using 1; funext r u; nomatch u
  · convert h using 1; funext r u; nomatch u

/-- **Multi-Sorted Compactness Theorem**: a multi-sorted theory `T : L.MSTheory` is satisfiable if
and only if every finite subset of `T` is satisfiable (allowing empty sorts and structures). -/
theorem MSTheory.isSatisfiable_iff_isFinitelySatisfiable {T : L.MSTheory} :
    T.IsSatisfiable ↔ T.IsFinitelySatisfiable := by
  refine ⟨MSTheory.IsSatisfiable.isFinitelySatisfiable, fun hfin ↦ ?_⟩
  classical
  let I : Type (max u v w) := { F : Finset L.MSSentence // (F : Set L.MSSentence) ⊆ T }
  let _ : SemilatticeSup I :=
    { sup := fun a b ↦ ⟨a.val ∪ b.val, by
        rw [Finset.coe_union]; exact Set.union_subset a.property b.property⟩
      le := fun a b ↦ a.val ⊆ b.val
      le_refl := fun _ ↦ Finset.Subset.refl _
      le_trans := fun _ _ _ ↦ Finset.Subset.trans
      le_antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (Finset.Subset.antisymm h₁ h₂)
      le_sup_left := fun _ _ ↦ Finset.subset_union_left
      le_sup_right := fun _ _ ↦ Finset.subset_union_right
      sup_le := fun _ _ _ ↦ Finset.union_subset }
  have _ : Nonempty I := ⟨⟨∅, by simp⟩⟩
  let U : Ultrafilter I := Ultrafilter.of (Filter.atTop : Filter I)
  have hle : (U : Filter I) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  have hI : ∀ i : I, MSTheory.IsSatisfiable (i.val : Set L.MSSentence) :=
      fun i ↦ hfin i.val i.property
  choose M str hM using hI
  refine ⟨UltraCarrier U M, ultraStructure U M str, fun φ hφ ↦ ?_⟩
  rw [ultra_sentence_realize U M str φ]
  have hat : ∀ᶠ i : I in Filter.atTop, @MSSentence.Realize S L (M i) (str i) φ :=
    Filter.eventually_atTop.mpr ⟨⟨{φ}, by simpa using hφ⟩,
      fun i hi ↦ hM i φ (hi (Finset.mem_singleton_self φ))⟩
  exact hle hat

private lemma mapVars_realize_sumInl {M₀ : S → Type w₁} [L.MSStructure M₀]
    {α : S → Type z₁} {Γ : List S} (φ : L.MSBoundedFormula α Γ)
    (params : ∀ s, (ULift.{w} (α s) ⊕ ULift.{z₁} (BVar Γ s)) → M₀ s) :
    MSFormula.Realize
      (φ.mapVars (fun ⦃_⦄ x ↦ Sum.inl (x.elim (Sum.inl ∘ ULift.up) (Sum.inr ∘ ULift.up))) :
        L.MSFormula (fun s ↦ ULift.{w} (α s) ⊕ ULift.{z₁} (BVar Γ s))) params ↔
    φ.Realize (fun s a ↦ params s (Sum.inl (ULift.up a)))
      (fun ⦃s⦄ u ↦ params s (Sum.inr (ULift.up u))) := by
  change MSBoundedFormula.Realize (φ.mapVars _) params BVar.elimNil ↔ _
  rw [MSBoundedFormula.realize_mapVars]
  exact Eq.to_iff (congrArg₂ φ.Realize (by funext s a; rfl) (by funext s u; rfl))

/-- Semantic consequence `T ⊨ᵇ φ` of a bounded formula `φ` over free variables `α` and bound
variables `Γ` holds if and only if some finite subset `T₀ ⊆ T` satisfies `T₀ ⊨ᵇ φ`. -/
theorem MSTheory.modelsBoundedFormula_iff_exists_finset {T : L.MSTheory}
    {α : S → Type z₁} {Γ : List S} {φ : L.MSBoundedFormula α Γ} :
    (T ⊨ᵇ φ) ↔ ∃ T₀ : Finset L.MSSentence, (T₀ : Set L.MSSentence) ⊆ T ∧
      ((T₀ : Set L.MSSentence) ⊨ᵇ φ) := by
  refine ⟨fun hmod ↦ ?_, fun ⟨T₀, hsub, hmod⟩ M₀ _ hM₀ v xs ↦
    hmod M₀ (fun ψ hψ ↦ hM₀ ψ (hsub hψ)) v xs⟩
  classical
  let β : S → Type (max w z₁) := fun s ↦ ULift.{w} (α s) ⊕ ULift.{z₁} (BVar Γ s)
  let φ_flat : L.MSFormula β :=
    φ.mapVars fun ⦃_⦄ x ↦ Sum.inl (x.elim (Sum.inl ∘ ULift.up) (Sum.inr ∘ ULift.up))
  let σneg : L[[β]].MSSentence := MSSentence.constantsVarsEquiv.symm (∼φ_flat)
  have hunsat : ¬ MSTheory.IsSatisfiable ((L.lhomWithConstants β).onTheory T ∪ {σneg}) := by
    rintro ⟨M₀, inst₀, hM₀⟩
    let strL : L.MSStructure M₀ := (L.lhomWithConstants β).reduct M₀
    have _ : @LHom.IsExpansionOn S L L[[β]] (L.lhomWithConstants β) M₀ strL inst₀ :=
      @LHom.isExpansionOn_reduct S L L[[β]] (L.lhomWithConstants β) M₀ inst₀
    have hT₀ : @MSTheory.Models S L M₀ strL T := by
      let _ := strL; let _ := inst₀
      exact fun ψ hψ ↦
        ((L.lhomWithConstants β).realize_onSentence ψ).mp (hM₀ _ (Or.inl ⟨ψ, hψ, rfl⟩))
    let params : ∀ s, β s → M₀ s := fun s b ↦ @constantMap S L[[β]] M₀ inst₀ s (con b)
    have hneg : @MSSentence.Realize S L[[β]] M₀ inst₀ σneg := hM₀ σneg (Or.inr rfl)
    rw [← MSStructure.withConstants_constantMap (L := L) inst₀] at hneg
    have hneg' := (@MSSentence.realize_constantsVarsEquiv S L β M₀ strL params σneg).mpr hneg
    let _ := strL
    rw [show MSSentence.constantsVarsEquiv σneg = ∼φ_flat from
      _root_.Equiv.apply_symm_apply _ _] at hneg'
    change MSBoundedFormula.Realize (∼φ_flat) params BVar.elimNil at hneg'
    rw [MSBoundedFormula.realize_not] at hneg'
    apply hneg'
    exact (mapVars_realize_sumInl φ params).mpr (hmod M₀ hT₀ _ _)
  have hnotfin : ¬ MSTheory.IsFinitelySatisfiable
      ((L.lhomWithConstants β).onTheory T ∪ {σneg}) :=
    mt MSTheory.isSatisfiable_iff_isFinitelySatisfiable.mpr hunsat
  simp only [MSTheory.isFinitelySatisfiable_iff, not_forall] at hnotfin
  obtain ⟨F, hFsub, hFunsat⟩ := hnotfin
  have hFmem : ∀ χ ∈ F, (∃ ψ ∈ T, (L.lhomWithConstants β).onSentence ψ = χ) ∨ χ = σneg :=
    fun χ hχ ↦ hFsub hχ
  let F₁ : Finset L[[β]].MSSentence := F.filter fun χ ↦ ∃ ψ ∈ T,
    (L.lhomWithConstants β).onSentence ψ = χ
  have hchoose : ∀ χ : ↥F₁, ∃ ψ ∈ T, (L.lhomWithConstants β).onSentence ψ = χ.val :=
    fun χ ↦ (Finset.mem_filter.mp χ.property).2
  choose g hgT hgeq using hchoose
  let T₀ : Finset L.MSSentence := F₁.attach.image g
  have hT₀_sub : (T₀ : Set L.MSSentence) ⊆ T := by
    intro ψ hψ
    rcases Finset.mem_image.mp hψ with ⟨χ, _, rfl⟩
    exact hgT χ
  refine ⟨T₀, hT₀_sub, fun M₀ str₀ hM₀ v xs ↦ ?_⟩
  by_contra hnv
  let e : ∀ s, M₀ s ≃ ULift.{w} (M₀ s) := fun _ ↦ Equiv.ulift.symm
  let M₁ : S → Type (max u v w z₁) := fun s ↦ ULift.{w} (M₀ s)
  let str₁ : L.MSStructure M₁ := Equiv.inducedStructure (L := L) e
  have hM₁ : @MSTheory.Models S L M₁ str₁ (T₀ : Set L.MSSentence) := fun ψ hψ ↦
    (@Equiv.realize_sentence S L M₀ M₁ str₀ str₁ (Equiv.ofEquiv e) ψ).mp (hM₀ ψ hψ)
  let params : ∀ s, β s → M₁ s :=
    fun s b ↦ b.elim (fun a ↦ e s (v s a.down)) (fun u ↦ e s (xs u.down))
  let inst₁ : L[[β]].MSStructure M₁ := @MSStructure.withConstants S L M₁ str₁ β params
  have _ : @LHom.IsExpansionOn S L L[[β]] (L.lhomWithConstants β) M₁ str₁ inst₁ :=
    @LHom.isExpansionOn_withConstants S L M₁ str₁ β params
  apply hFunsat
  refine ⟨M₁, inst₁, fun χ hχ ↦ ?_⟩
  rcases hFmem χ hχ with hex | rfl
  · have hχ₁ : χ ∈ F₁ := Finset.mem_filter.mpr ⟨hχ, hex⟩
    have hψT₀ : g ⟨χ, hχ₁⟩ ∈ T₀ := Finset.mem_image_of_mem g (Finset.mem_attach _ ⟨χ, hχ₁⟩)
    have hgeq' : (L.lhomWithConstants β).onSentence (g ⟨χ, hχ₁⟩) = χ := hgeq ⟨χ, hχ₁⟩
    rw [← hgeq']
    let _ := str₁; let _ := inst₁
    exact ((L.lhomWithConstants β).realize_onSentence _).mpr (hM₁ _ hψT₀)
  · refine (@MSSentence.realize_constantsVarsEquiv S L β M₁ str₁ params σneg).mp ?_
    let _ := str₁
    rw [show MSSentence.constantsVarsEquiv σneg = ∼φ_flat from
      _root_.Equiv.apply_symm_apply _ _]
    change MSBoundedFormula.Realize (∼φ_flat) params BVar.elimNil
    rw [MSBoundedFormula.realize_not]
    intro hr
    have hr' := (mapVars_realize_sumInl φ params).mp hr
    let _ := str₀; let _ := str₁
    exact hnv (((Equiv.ofEquiv e : M₀ ≃[L] M₁).realize_boundedFormula φ v xs).mp hr')

end FirstOrder.MSLanguage

end UltraproductCompactness
