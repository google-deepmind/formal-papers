module

public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.Computability.Automata.Recognisable
public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import PaperLib.Meta.Megatheorem
public import Mathlib.Geometry.Group.WordMetric

import PaperLib.GroupTheory.Equations.GeodesicLanguage

/-!
# Regular Geodesic Languages, Quasi-Isometrically Embeddable Constraints, and Hyperbolic Equations

This module develops the formal-language and decidability infrastructure for quasi-isometrically
embeddable rational constraints and systems of group equations in word-hyperbolic groups, together
with the proof (under standard Lean axioms) of Cannon's regular geodesic language theorem and the
Dahmani–Guirardel external pillar:

1. **Foundations (under standard Lean axioms)** (`Group.Generators.IsQIEmbedded`,
   `Group.Generators.IsQIEmbeddableRational`, `Group.Generators.EqConstraintSatisfiable`):
   quasi-isometrically embedded regular languages, quasi-isometrically embeddable rational
   subsets of a group, finite closure properties, and the unconditional reduction showing that every
   recognisable subset becomes quasi-isometrically embeddable rational whenever a regular language
   of geodesic representatives exists
   (`Group.Generators.IsRecognisable.isQIEmbeddableRational_of_exists_isRegular_geodesicLanguage`).
2. **Base cases (under standard Lean axioms) and hypothesis-sharpness witnesses** (unmarked, zero
   `.megatheoremAx` dependencies):
   - Unconditional decidability (`ComputablePred`) of constraint-system satisfiability for every
     finite group (`Group.Generators.computablePred_eqConstraintSatisfiable_of_finite`) and
     quasi-isometric embeddability of all subsets of a finite group
     (`Group.Generators.isQIEmbeddableRational_of_finite_group`).
   - Concrete separation witnesses showing that regularity of a representing language does not
     imply `IsQIEmbedded` (`Group.Generators.isRegular_alternating_not_isQIEmbedded`) and that
     `IsQIEmbeddableRational` is strictly broader than `IsRecognisable` on `Multiplicative ℤ`
     (`Group.Generators.isQIEmbeddableRational_singleton_one_int_not_isRecognisable`).
3. **Cannon's theorem (under standard Lean axioms) and the Dahmani–Guirardel megatheorem**:
   - **Cannon's theorem** (`TauCeti.IsWordHyperbolicGroup.exists_isRegular_geodesicLanguage`,
     proved under standard Lean axioms via `PaperLib.GroupTheory.Equations.GeodesicLanguage`):
     every word-hyperbolic group admits a regular language of geodesic word representatives over
     any finite generating family, yielding `isQIEmbeddableRational_of_isRecognisable`.
   - **Dahmani–Guirardel's theorem**
     (`TauCeti.IsWordHyperbolicGroup.computablePred_eqConstraintSatisfiable_qiRational`):
     decidability of finite systems of group equations with quasi-isometrically embeddable
     rational constraints in any word-hyperbolic group, specialized to recognisable constraints
     (`computablePred_eqConstraintSatisfiable_recognisable`) and finite-abelianization preimages
     (`computablePred_eqConstraintSatisfiable_abelianization`).

## Main declarations

* `Group.Generators.IsQIEmbedded`, `Group.Generators.isQIEmbedded_def`,
  `Group.Generators.isQIEmbedded_iff`, `Group.Generators.IsQIEmbedded.isRegular`,
  `Group.Generators.IsQIEmbedded.of_isGeodesic`, `Group.Generators.IsQIEmbedded.inter_left`.
* `Group.Generators.IsQIEmbeddableRational`, `Group.Generators.isQIEmbeddableRational_def`,
  `Group.Generators.isQIEmbeddableRational_iff`,
  `Group.Generators.IsQIEmbeddableRational.isRational`,
  `Group.Generators.isQIEmbeddableRational_empty`,
  `Group.Generators.isQIEmbeddableRational_singleton`,
  `Group.Generators.IsQIEmbeddableRational.union`,
  `Group.Generators.isQIEmbeddableRational_of_finite`,
  `Group.Generators.IsRecognisable.isQIEmbeddableRational_of_exists_isRegular_geodesicLanguage`.
* `Group.Generators.EqConstraintSatisfiable`, `Group.Generators.eqConstraintSatisfiable_def`,
  `Group.Generators.eqConstraintSatisfiable_iff`.
* `Group.Generators.isQIEmbeddableRational_of_finite_group`,
  `Group.Generators.computablePred_eqConstraintSatisfiable_of_finite`,
  `Group.Generators.isRegular_alternating_not_isQIEmbedded`,
  `Group.Generators.isQIEmbeddableRational_singleton_one_int_not_isRecognisable`.
* `TauCeti.IsWordHyperbolicGroup.exists_isRegular_geodesicLanguage`,
  `TauCeti.IsWordHyperbolicGroup.isQIEmbeddableRational_of_isRecognisable`,
  `TauCeti.IsWordHyperbolicGroup.computablePred_eqConstraintSatisfiable_qiRational`,
  `TauCeti.IsWordHyperbolicGroup.computablePred_eqConstraintSatisfiable_recognisable`,
  `TauCeti.IsWordHyperbolicGroup.computablePred_eqConstraintSatisfiable_abelianization`.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v

/-! ### 1. Definitions and Closure Properties (under standard Lean axioms) -/

namespace Group.Generators

section QIRational

variable {G : Type u} {ι : Type v} [Group G]

/-- A language `R : Language (ι × Bool)` is *quasi-isometrically embedded* in `G` with respect to
generating family `P : Group.Generators G ι` if `R` is regular and there exist `lam ≥ 1` and
`mu ≥ 0` such that `(w.length : ℝ) / lam - mu ≤ (P.wordLength (P.wordProd w) : ℝ)` for every
`w ∈ R`. -/
@[expose]
def IsQIEmbedded (P : Group.Generators G ι) (R : Language (ι × Bool)) : Prop :=
  R.IsRegular ∧ ∃ (lam mu : ℝ), 1 ≤ lam ∧ 0 ≤ mu ∧
    ∀ w ∈ R, (w.length : ℝ) / lam - mu ≤ (P.wordLength (P.wordProd w) : ℝ)

/-- Definitional unfolding of `Group.Generators.IsQIEmbedded`. -/
theorem isQIEmbedded_def (P : Group.Generators G ι) (R : Language (ι × Bool)) :
    P.IsQIEmbedded R = (R.IsRegular ∧ ∃ (lam mu : ℝ), 1 ≤ lam ∧ 0 ≤ mu ∧
      ∀ w ∈ R, (w.length : ℝ) / lam - mu ≤ (P.wordLength (P.wordProd w) : ℝ)) := rfl

/-- Characterization of `Group.Generators.IsQIEmbedded`. -/
@[simp, grind =]
theorem isQIEmbedded_iff (P : Group.Generators G ι) (R : Language (ι × Bool)) :
    P.IsQIEmbedded R ↔ R.IsRegular ∧ ∃ (lam mu : ℝ), 1 ≤ lam ∧ 0 ≤ mu ∧
      ∀ w ∈ R, (w.length : ℝ) / lam - mu ≤ (P.wordLength (P.wordProd w) : ℝ) := Iff.rfl

/-- Every quasi-isometrically embedded language is regular. -/
theorem IsQIEmbedded.isRegular {P : Group.Generators G ι} {R : Language (ι × Bool)}
    (h : P.IsQIEmbedded R) : R.IsRegular := h.1

/-- Any regular language consisting entirely of `P`-geodesic words is quasi-isometrically
embedded with constants `(1, 0)`. -/
theorem IsQIEmbedded.of_isGeodesic {P : Group.Generators G ι} {R : Language (ι × Bool)}
    (hreg : R.IsRegular) (hgeo : ∀ w ∈ R, P.IsGeodesic w) : P.IsQIEmbedded R := by
  refine ⟨hreg, 1, 0, le_rfl, le_rfl, fun w hw ↦ ?_⟩
  rw [div_one, sub_zero, (hgeo w hw).eq]

/-- Intersecting a quasi-isometrically embedded language on the left with a regular language
yields a quasi-isometrically embedded language. -/
theorem IsQIEmbedded.inter_left {P : Group.Generators G ι} {A Q : Language (ι × Bool)}
    (hA : A.IsRegular) (hQ : P.IsQIEmbedded Q) : P.IsQIEmbedded (A ⊓ Q) := by
  rcases hQ with ⟨hQreg, lam, mu, hlam, hmu, hbd⟩
  exact ⟨hA.inf hQreg, lam, mu, hlam, hmu, fun w hw ↦ hbd w hw.2⟩

/-- A subset `L : Set G` is *quasi-isometrically embeddable rational* with respect to
`P : Group.Generators G ι` if `L = P.wordProd '' R` for some quasi-isometrically embedded regular
language `R : Language (ι × Bool)`. -/
@[expose]
def IsQIEmbeddableRational (P : Group.Generators G ι) (L : Set G) : Prop :=
  ∃ R : Language (ι × Bool), P.IsQIEmbedded R ∧ L = P.wordProd '' R

/-- Definitional unfolding of `Group.Generators.IsQIEmbeddableRational`. -/
theorem isQIEmbeddableRational_def (P : Group.Generators G ι) (L : Set G) :
    P.IsQIEmbeddableRational L =
      ∃ R : Language (ι × Bool), P.IsQIEmbedded R ∧ L = P.wordProd '' R := rfl

/-- Characterization of `Group.Generators.IsQIEmbeddableRational`. -/
@[simp, grind =]
theorem isQIEmbeddableRational_iff (P : Group.Generators G ι) (L : Set G) :
    P.IsQIEmbeddableRational L ↔
      ∃ R : Language (ι × Bool), P.IsQIEmbedded R ∧ L = P.wordProd '' R := Iff.rfl

/-- Every quasi-isometrically embeddable rational subset is rational. -/
theorem IsQIEmbeddableRational.isRational {P : Group.Generators G ι} {L : Set G}
    (h : P.IsQIEmbeddableRational L) : P.IsRational L := by
  obtain ⟨R, hR, rfl⟩ := h
  exact ⟨R, hR.isRegular, rfl⟩

/-- The empty set `∅` is quasi-isometrically embeddable rational. -/
theorem isQIEmbeddableRational_empty (P : Group.Generators G ι) :
    P.IsQIEmbeddableRational ∅ := by
  have h0 : (0 : Language (ι × Bool)).IsRegular := P.isRecognisable_empty
  refine ⟨0, ⟨h0, 1, 0, le_rfl, le_rfl, fun w hw ↦ False.elim hw⟩, ?_⟩
  ext g
  simp only [Set.mem_empty_iff_false]
  exact ⟨False.elim, fun ⟨w, hw, _⟩ ↦ False.elim hw⟩

private theorem isRegular_singleton_word {α : Type*} (w : List α) :
    ({w} : Language α).IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  refine (Set.finite_range (fun n : Fin (w.length + 1) ↦ ({w.drop n} : Language α)) |>.insert
    (0 : Language α)).subset ?_
  rintro _ ⟨u, rfl⟩
  by_cases h : u <+: w
  · obtain ⟨v, hv⟩ := h
    have hlen : u.length < w.length + 1 := by
      have hlen_eq := congrArg List.length hv
      rw [List.length_append] at hlen_eq
      omega
    right
    refine ⟨⟨u.length, hlen⟩, Language.ext fun z ↦ ?_⟩
    simp only [Language.mem_leftQuotient]
    change z = w.drop u.length ↔ u ++ z = w
    have hdrop : w.drop u.length = v := by rw [← hv, List.drop_left]
    rw [hdrop, ← hv]
    exact ⟨fun hz ↦ by rw [hz], fun huz ↦ List.append_cancel_left huz⟩
  · left
    refine Language.ext fun z ↦ ?_
    simp only [Language.mem_leftQuotient]
    change u ++ z = w ↔ False
    exact ⟨fun huz ↦ h ⟨z, huz⟩, False.elim⟩

/-- Every singleton `{g}` is quasi-isometrically embeddable rational (via a geodesic word). -/
theorem isQIEmbeddableRational_singleton (P : Group.Generators G ι) (g : G) :
    P.IsQIEmbeddableRational {g} := by
  obtain ⟨w, hw_geo, rfl⟩ := P.exists_isGeodesic g
  refine ⟨({w} : Language (ι × Bool)), IsQIEmbedded.of_isGeodesic (isRegular_singleton_word w)
    (fun u hu ↦ ?_), ?_⟩
  · change u = w at hu; exact hu ▸ hw_geo
  · ext x
    exact ⟨fun hx ↦ ⟨w, rfl, hx.symm⟩, fun ⟨u, hu, hux⟩ ↦ hux ▸ congrArg P.wordProd hu⟩

/-- Quasi-isometrically embeddable rational subsets are closed under binary union. -/
theorem IsQIEmbeddableRational.union {P : Group.Generators G ι} {L₁ L₂ : Set G}
    (h₁ : P.IsQIEmbeddableRational L₁) (h₂ : P.IsQIEmbeddableRational L₂) :
    P.IsQIEmbeddableRational (L₁ ∪ L₂) := by
  obtain ⟨R₁, ⟨hreg₁, lam₁, mu₁, hlam₁, hmu₁, hbd₁⟩, rfl⟩ := h₁
  obtain ⟨R₂, ⟨hreg₂, lam₂, mu₂, hlam₂, hmu₂, hbd₂⟩, rfl⟩ := h₂
  let lam := max lam₁ lam₂
  let mu := max mu₁ mu₂
  have hlam : 1 ≤ lam := hlam₁.trans (le_max_left _ _)
  have hmu : 0 ≤ mu := hmu₁.trans (le_max_left _ _)
  refine ⟨R₁ + R₂, ⟨hreg₁.add hreg₂, lam, mu, hlam, hmu, fun w hw ↦ ?_⟩, ?_⟩
  · have hlen_nn : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    rcases (Language.mem_add R₁ R₂ w).mp hw with hw₁ | hw₂
    · have h1 := div_le_div_of_nonneg_left hlen_nn (by linarith) (le_max_left lam₁ lam₂)
      linarith [hbd₁ w hw₁, le_max_left mu₁ mu₂]
    · have h2 := div_le_div_of_nonneg_left hlen_nn (by linarith) (le_max_right lam₁ lam₂)
      linarith [hbd₂ w hw₂, le_max_right mu₁ mu₂]
  · ext g
    simp only [Set.mem_union]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨w, (Language.mem_add R₁ R₂ w).mpr (Or.inl hw), rfl⟩
      · exact ⟨w, (Language.mem_add R₁ R₂ w).mpr (Or.inr hw), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rcases (Language.mem_add R₁ R₂ w).mp hw with hw₁ | hw₂
      · exact Or.inl ⟨w, hw₁, rfl⟩
      · exact Or.inr ⟨w, hw₂, rfl⟩

/-- Every finite subset of a group is quasi-isometrically embeddable rational. -/
theorem isQIEmbeddableRational_of_finite (P : Group.Generators G ι) {L : Set G}
    (hL : L.Finite) : P.IsQIEmbeddableRational L := by
  induction L, hL using Set.Finite.induction_on with
  | empty => exact isQIEmbeddableRational_empty P
  | insert _ _ ih =>
    rw [Set.insert_eq]
    exact (isQIEmbeddableRational_singleton P _).union ih

/-- **Geodesic Recognisability Reduction** (under standard Lean axioms): if `P` admits a regular
language `Q` of geodesic words surjecting onto `G`, then every `P`-recognisable subset `L ⊆ G` is
quasi-isometrically embeddable rational (via `{w | P.wordProd w ∈ L} ⊓ Q`). -/
theorem IsRecognisable.isQIEmbeddableRational_of_exists_isRegular_geodesicLanguage
    {P : Group.Generators G ι} {L : Set G} (hL : P.IsRecognisable L)
    (hQ : ∃ Q : Language (ι × Bool),
      Q.IsRegular ∧ (∀ w ∈ Q, P.IsGeodesic w) ∧ P.wordProd '' Q = Set.univ) :
    P.IsQIEmbeddableRational L := by
  obtain ⟨Q, hQreg, hQgeo, hQsurj⟩ := hQ
  let A : Language (ι × Bool) := {w | P.wordProd w ∈ L}
  refine ⟨A ⊓ Q, IsQIEmbedded.inter_left hL (IsQIEmbedded.of_isGeodesic hQreg hQgeo), ?_⟩
  ext g
  constructor
  · intro hg
    have hmem : g ∈ P.wordProd '' Q := hQsurj ▸ Set.mem_univ g
    obtain ⟨w, hwQ, rfl⟩ := hmem
    exact ⟨w, ⟨hg, hwQ⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact hw.1

/-- Satisfaction of a finite system `(eqs, cons)` consisting of group equations
`w = 1` (`w ∈ eqs`, evaluated via `FreeGroup.lift (Sum.elim P.val σ)`) and unary membership
constraints `σ k ∈ L j` (`(k, j) ∈ cons`) for a family `L : Fin m → Set G`. -/
@[expose]
def EqConstraintSatisfiable (P : Group.Generators G ι) {m : ℕ} (L : Fin m → Set G)
    (sys : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m)) : Prop :=
  ∃ σ : ℕ → G,
    (∀ w ∈ sys.1, FreeGroup.lift (Sum.elim P.val σ) w = 1) ∧
    (∀ p ∈ sys.2, σ p.1 ∈ L p.2)

/-- Definitional unfolding of `Group.Generators.EqConstraintSatisfiable`. -/
theorem eqConstraintSatisfiable_def (P : Group.Generators G ι) {m : ℕ} (L : Fin m → Set G)
    (sys : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m)) :
    P.EqConstraintSatisfiable L sys =
      ∃ σ : ℕ → G,
        (∀ w ∈ sys.1, FreeGroup.lift (Sum.elim P.val σ) w = 1) ∧
        (∀ p ∈ sys.2, σ p.1 ∈ L p.2) := rfl

/-- Characterization of `Group.Generators.EqConstraintSatisfiable`. -/
@[simp, grind =]
theorem eqConstraintSatisfiable_iff (P : Group.Generators G ι) {m : ℕ} (L : Fin m → Set G)
    (sys : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m)) :
    P.EqConstraintSatisfiable L sys ↔
      ∃ σ : ℕ → G,
        (∀ w ∈ sys.1, FreeGroup.lift (Sum.elim P.val σ) w = 1) ∧
        (∀ p ∈ sys.2, σ p.1 ∈ L p.2) := Iff.rfl

end QIRational

/-! ### 2. Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Witnesses -/

section BaseCasesAndWitnesses

private lemma le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private def wordVarBound {ι : Type*} [Primcodable ι] (w : FreeGroup (ι ⊕ ℕ)) : ℕ :=
  (w.primToWord.map fun p ↦ match p.1 with | .inl _ => 0 | .inr v => v + 1).foldr max 0

private def sysVarBound {ι : Type*} [Primcodable ι] {m : ℕ}
    (sys : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m)) : ℕ :=
  max ((sys.1.map wordVarBound).foldr max 0)
    ((sys.2.map fun p ↦ p.1 + 1).foldr max 0)

private lemma primrec_of_finite {α β : Type*} [Finite α] [Primcodable α] [Primcodable β]
    (f : α → β) : Primrec f := by
  classical
  let instFin : Fintype α := Fintype.ofFinite α
  let L : List (α × β) := Finset.univ.toList.map fun x ↦ (x, f x)
  have hstep : Primrec₂ (fun (a : α) (q : (α × β) × Option β) ↦
      if q.1.1 = a then some q.1.2 else q.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  refine Primrec.option_some_iff.mp <|
    (Primrec.list_foldr (Primrec.const L) (Primrec.const none) hstep).of_eq fun a ↦ ?_
  suffices ∀ l : List α,
      (l.map fun x ↦ (x, f x)).foldr (fun p acc ↦ if p.1 = a then some p.2 else acc) none =
        if a ∈ l then some (f a) else none by
    simpa using this Finset.univ.toList
  intro l
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa, ne_comm.mp hxa, ih]

private lemma primrec₂_of_finite {α β γ : Type*} [Finite α] [Finite β]
    [Primcodable α] [Primcodable β] [Primcodable γ] (f : α → β → γ) : Primrec₂ f :=
  Primrec₂.mk <| primrec_of_finite (fun p : α × β ↦ f p.1 p.2)

private lemma primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma primrec_wordVarBound {ι : Type*} [Primcodable ι] :
    Primrec (wordVarBound (ι := ι)) := by
  have hmap : Primrec (fun p : (ι ⊕ ℕ) × Bool ↦
      match p.1 with | .inl _ => 0 | .inr v => v + 1) :=
    (Primrec.sumCasesOn Primrec.fst (Primrec.const 0).to₂
      (Primrec.succ.comp Primrec.snd).to₂).of_eq fun ⟨x, _⟩ ↦ by cases x <;> rfl
  have hfold : Primrec₂ (fun (_ : FreeGroup (ι ⊕ ℕ)) (p : ℕ × ℕ) ↦ max p.1 p.2) :=
    Primrec₂.mk <|
      Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr
    (Primrec.list_map FreeGroup.primrec_primToWord (hmap.comp Primrec.snd).to₂)
    (Primrec.const 0) hfold

private lemma primrec_sysVarBound {ι : Type*} [Primcodable ι] {m : ℕ} :
    Primrec (sysVarBound (ι := ι) (m := m)) :=
  have hfold : Primrec₂
      (fun (_ : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m)) (p : ℕ × ℕ) ↦ max p.1 p.2) :=
    Primrec₂.mk <|
      Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  Primrec.nat_max.comp
    (Primrec.list_foldr
      (Primrec.list_map Primrec.fst (primrec_wordVarBound.comp Primrec.snd).to₂)
      (Primrec.const 0) hfold)
    (Primrec.list_foldr
      (Primrec.list_map Primrec.snd (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to₂)
      (Primrec.const 0) hfold)

private lemma lift_congr_lt {G ι : Type*} [Group G] [Primcodable ι]
    (P : Group.Generators G ι) {σ₁ σ₂ : ℕ → G} {w : FreeGroup (ι ⊕ ℕ)}
    (h : ∀ v < wordVarBound w, σ₁ v = σ₂ v) :
    FreeGroup.lift (Sum.elim P.val σ₁) w = FreeGroup.lift (Sum.elim P.val σ₂) w := by
  rw [← FreeGroup.mk_primToWord w, FreeGroup.lift_mk, FreeGroup.lift_mk]
  congr 1
  refine List.map_congr_left fun ⟨x, b⟩ hp ↦ ?_
  rcases x with i | v
  · rfl
  · exact congrArg (fun g ↦ cond b g g⁻¹)
      (h v (Nat.lt_of_succ_le (le_foldr_max (List.mem_map.mpr ⟨_, hp, rfl⟩))))

/-- Base case (under standard Lean axioms): every subset of a finite group is quasi-isometrically
embeddable rational. -/
theorem isQIEmbeddableRational_of_finite_group {G : Type u} {ι : Type v} [Group G] [Finite G]
    (P : Group.Generators G ι) (L : Set G) : P.IsQIEmbeddableRational L :=
  isQIEmbeddableRational_of_finite P (Set.toFinite L)

/-- Base case (under standard Lean axioms): for every finite group `G`, finite `Primcodable`
generating family `P`, and finite family `L : Fin m → Set G`, satisfiability of finite
equation-constraint systems is unconditionally decidable (`ComputablePred`). -/
theorem computablePred_eqConstraintSatisfiable_of_finite {G : Type u} {ι : Type v}
    [Group G] [Finite G] [Finite ι] [Primcodable ι] (P : Group.Generators G ι)
    {m : ℕ} (L : Fin m → Set G) :
    ComputablePred (P.EqConstraintSatisfiable L) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let k : ℕ := Fintype.card G
  have hk_pos : 0 < k := Fintype.card_pos_iff.mpr ⟨1⟩
  let eG : G ≃ Fin k := Fintype.equivFin G
  let mulF : Fin k → Fin k → Fin k := fun a b ↦ eG (eG.symm a * eG.symm b)
  let invF : Fin k → Fin k := fun a ↦ eG (eG.symm a)⁻¹
  let oneF : Fin k := eG 1
  let genF : ι → Fin k := fun i ↦ eG (P.val i)
  let memF : Fin m → Fin k → Bool := fun j a ↦ decide (eG.symm a ∈ L j)
  let digit : ℕ → ℕ → Fin k := fun idx v ↦ ⟨(idx / k ^ v) % k, Nat.mod_lt _ hk_pos⟩
  let letterF : ℕ → (ι ⊕ ℕ) × Bool → Fin k := fun idx p ↦
    let g := match p.1 with | .inl i => genF i | .inr v => digit idx v
    cond p.2 g (invF g)
  let evalF : ℕ → FreeGroup (ι ⊕ ℕ) → Fin k := fun idx w ↦
    (w.primToWord.map (letterF idx)).foldr mulF oneF
  let checkPred : ℕ → List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m) → Prop := fun idx sys ↦
    (∀ w ∈ sys.1, evalF idx w = oneF) ∧ (∀ p ∈ sys.2, memF p.2 (digit idx p.1) = true)
  have hdigit : Primrec₂ digit :=
    Primrec₂.mk <| Primrec.fin_val_iff.mp <|
      Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.fst (primrec₂_pow.comp (Primrec.const k) Primrec.snd))
        (Primrec.const k)
  have hmulF : Primrec₂ mulF := primrec₂_of_finite mulF
  have hinvF : Primrec invF := primrec_of_finite invF
  have hgenF : Primrec genF := primrec_of_finite genF
  have hmemF : Primrec₂ memF := primrec₂_of_finite memF
  have hletter : Primrec₂ letterF := by
    have hbase : Primrec (fun q : ℕ × ((ι ⊕ ℕ) × Bool) ↦
        match q.2.1 with | .inl i => genF i | .inr v => digit q.1 v) :=
      (Primrec.sumCasesOn (Primrec.fst.comp Primrec.snd)
        (hgenF.comp Primrec.snd).to₂
        (hdigit.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
        fun ⟨idx, p⟩ ↦ by cases p.1 <;> rfl
    exact Primrec₂.mk <| (Primrec.cond (Primrec.snd.comp Primrec.snd) hbase
      (hinvF.comp hbase)).of_eq fun _ ↦ rfl
  have heval : Primrec₂ evalF := by
    have hfoldmul : Primrec₂
        (fun (_ : ℕ × FreeGroup (ι ⊕ ℕ)) (p : Fin k × Fin k) ↦ mulF p.1 p.2) :=
      Primrec₂.mk <| hmulF.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    exact Primrec₂.mk <| Primrec.list_foldr
      (Primrec.list_map (FreeGroup.primrec_primToWord.comp Primrec.snd)
        (hletter.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
      (Primrec.const oneF) hfoldmul
  have hcheck : PrimrecRel checkPred := by
    have h1 : PrimrecRel (fun (eqs : List (FreeGroup (ι ⊕ ℕ))) (idx : ℕ) ↦
        ∀ w ∈ eqs, evalF idx w = oneF) :=
      PrimrecRel.forall_mem_list
        (Primrec.eq.comp (heval.comp Primrec.snd Primrec.fst) (Primrec.const oneF))
    have h2 : PrimrecRel (fun (cons : List (ℕ × Fin m)) (idx : ℕ) ↦
        ∀ p ∈ cons, memF p.2 (digit idx p.1) = true) :=
      PrimrecRel.forall_mem_list
        (Primrec.eq.comp
          (hmemF.comp (Primrec.snd.comp Primrec.fst)
            (hdigit.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
          (Primrec.const true))
    exact (h1.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).and
      (h2.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  have heq : ∀ sys : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m),
      P.EqConstraintSatisfiable L sys ↔ ∃ idx < k ^ sysVarBound sys, checkPred idx sys := by
    intro sys
    have heval_eq : ∀ (idx : ℕ) (w : FreeGroup (ι ⊕ ℕ)),
        eG.symm (evalF idx w) =
          FreeGroup.lift (Sum.elim P.val fun v ↦ eG.symm (digit idx v)) w := by
      intro idx w
      have hfold_eq : ∀ l : List ((ι ⊕ ℕ) × Bool),
          eG.symm ((l.map (letterF idx)).foldr mulF oneF) =
            (l.map fun p ↦
              cond p.2 (Sum.elim P.val (fun v ↦ eG.symm (digit idx v)) p.1)
                (Sum.elim P.val (fun v ↦ eG.symm (digit idx v)) p.1)⁻¹).prod := by
        intro l
        induction l with
        | nil => simp [oneF]
        | cons p l ih =>
          rw [List.map_cons, List.foldr_cons, List.map_cons, List.prod_cons]
          have hmul_symm : ∀ a b : Fin k, eG.symm (mulF a b) = eG.symm a * eG.symm b :=
            fun a b ↦ eG.symm_apply_apply _
          rw [hmul_symm, ih]
          congr 1
          rcases p with ⟨i | v, b⟩ <;> cases b <;>
            simp [letterF, genF, invF, eG.symm_apply_apply]
      conv_rhs => rw [← FreeGroup.mk_primToWord w, FreeGroup.lift_mk]
      exact hfold_eq w.primToWord
    have hsum_lt : ∀ (N : ℕ) (g : ℕ → ℕ), (∀ v < N, g v < k) →
        ∑ v ∈ Finset.range N, g v * k ^ v < k ^ N := by
      intro N g hg
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, pow_succ']
        have h1 := ih (fun v hv ↦ hg v (Nat.lt_succ_of_lt hv))
        have h2 := hg N (Nat.lt_succ_self N)
        have h3 : (g N + 1) * k ^ N ≤ k * k ^ N := Nat.mul_le_mul_right (k ^ N) h2
        have h4 : k ^ N + g N * k ^ N = (g N + 1) * k ^ N := by ring
        linarith
    constructor
    · rintro ⟨σ, heqs, hcons⟩
      let B := sysVarBound sys
      let f : ℕ → ℕ := fun v ↦ if v < B then (eG (σ v)).val else 0
      let idx := ∑ v ∈ Finset.range B, f v * k ^ v
      have hidx_lt : idx < k ^ B :=
        hsum_lt B f fun v hv ↦ by simp [f, hv]
      have hdigit_eq : ∀ v < B, eG.symm (digit idx v) = σ v := fun v hv ↦ by
        have hsum_split : idx = (∑ j ∈ Finset.range v, f j * k ^ j) +
            f v * k ^ v + k ^ (v + 1) * (∑ j ∈ Finset.Ico (v + 1) B, f j * k ^ (j - (v + 1))) := by
          have h1 : Finset.range B = Finset.range (v + 1) ∪ Finset.Ico (v + 1) B := by
            ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range (v + 1)) (Finset.Ico (v + 1) B) := by
            rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
          rw [show idx = ∑ j ∈ Finset.range B, f j * k ^ j from rfl, h1,
            Finset.sum_union hdisj, Finset.sum_range_succ, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjv : v + 1 ≤ j := (Finset.mem_Ico.mp hj).1
          rw [← mul_left_comm, ← pow_add, Nat.add_sub_cancel' hjv]
        have hlo : ∑ j ∈ Finset.range v, f j * k ^ j < k ^ v :=
          hsum_lt v f fun j hj ↦ by simp [f, hj.trans hv]
        have hkv_pos : 0 < k ^ v := pow_pos hk_pos v
        have hnum : idx = ∑ j ∈ Finset.range v, f j * k ^ j +
            k ^ v * (f v + k * ∑ j ∈ Finset.Ico (v + 1) B, f j * k ^ (j - (v + 1))) := by
          rw [hsum_split, pow_succ']; ring
        have hdiv :
            idx / k ^ v = f v + k * ∑ j ∈ Finset.Ico (v + 1) B, f j * k ^ (j - (v + 1)) := by
          rw [hnum, Nat.add_mul_div_left _ _ hkv_pos, Nat.div_eq_of_lt hlo, zero_add]
        have hfv_lt : f v < k := by simp [f, hv]
        have hmod : (idx / k ^ v) % k = f v := by
          rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hfv_lt]
        apply eG.injective
        ext
        rw [eG.apply_symm_apply]
        change (idx / k ^ v) % k = (eG (σ v)).val
        rw [hmod]
        simp [f, hv]
      refine ⟨idx, hidx_lt, fun w hw ↦ ?_, fun p hp ↦ ?_⟩
      · apply eG.symm.injective
        rw [heval_eq, show eG.symm oneF = 1 from eG.symm_apply_apply 1]
        rw [← heqs w hw]
        refine lift_congr_lt P fun v hv ↦ hdigit_eq v (lt_of_lt_of_le hv ?_)
        exact (le_foldr_max (List.mem_map.mpr ⟨w, hw, rfl⟩)).trans (le_max_left _ _)
      · simp only [memF, decide_eq_true_eq]
        have hmem_p : p.1 + 1 ∈ sys.2.map fun q ↦ q.1 + 1 :=
          List.mem_map.mpr ⟨p, hp, rfl⟩
        have hpB : p.1 < B :=
          Nat.lt_of_succ_le ((le_foldr_max hmem_p).trans (le_max_right _ _))
        rw [hdigit_eq p.1 hpB]
        exact hcons p hp
    · rintro ⟨idx, _, heqs_b, hcons_b⟩
      refine ⟨fun v ↦ eG.symm (digit idx v), fun w hw ↦ ?_, fun p hp ↦ ?_⟩
      · rw [← heval_eq, heqs_b w hw]
        exact eG.symm_apply_apply 1
      · simpa [memF] using hcons_b p hp
  have hbound : Primrec fun sys : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m) ↦
      k ^ sysVarBound sys :=
    primrec₂_pow.comp (Primrec.const k) primrec_sysVarBound
  have hpred : PrimrecPred fun sys : List (FreeGroup (ι ⊕ ℕ)) × List (ℕ × Fin m) ↦
      ∃ idx < k ^ sysVarBound sys, checkPred idx sys :=
    ((PrimrecRel.exists_mem_list hcheck).comp
      (Primrec.list_range.comp hbound) Primrec.id).of_eq fun sys ↦ by simp
  exact hpred.computablePred.of_eq fun sys ↦ (heq sys).symm

/-- Sharpness witness 1 (regularity does not imply `IsQIEmbedded`): over `Multiplicative ℤ` with
`intGenerators`, the regular language of alternating `((), true), ((), false)` pairs represents
`{1}`, yet is not quasi-isometrically embedded. -/
theorem isRegular_alternating_not_isQIEmbedded :
    ∃ R : Language (Unit × Bool),
      R.IsRegular ∧ intGenerators.wordProd '' R = ({1} : Set (Multiplicative ℤ)) ∧
        ¬ intGenerators.IsQIEmbedded R := by
  let M : FinDFA (Unit × Bool) :=
    { stateCount := 3
      step := fun q a ↦
        if q = 0 then (if a.2 then 1 else 2)
        else if q = 1 then (if !a.2 then 0 else 2)
        else 2
      start := 0
      accept := fun q ↦ q == 0 }
  have hval : intGenerators.val () = Multiplicative.ofAdd 1 := rfl
  refine ⟨M.accepts, M.isRegular_accepts, ?_, ?_⟩
  · have hprod_one : ∀ q : Fin 3, ∀ w : List (Unit × Bool),
        M.evalFrom q w = 0 →
        (q = 0 → intGenerators.wordProd w = 1) ∧
        (q = 1 → intGenerators.wordProd w = Multiplicative.ofAdd (-1)) := by
      intro q w hq
      induction w generalizing q with
      | nil =>
        simp only [FinDFA.evalFrom_nil] at hq
        subst hq
        exact ⟨fun _ ↦ rfl, fun h ↦ by cases h⟩
      | cons a w ih =>
        rw [FinDFA.evalFrom_cons] at hq
        have h2 : ∀ u : List (Unit × Bool), M.evalFrom 2 u = 2 := by
          intro u; induction u with | nil => rfl | cons _ _ ihu => exact ihu
        fin_cases q <;> dsimp only
        · rcases a with ⟨_, b⟩
          cases b
          · change M.evalFrom 2 w = 0 at hq; rw [h2] at hq; cases hq
          · have ih1 := (ih 1 hq).2 rfl
            refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
            rw [intGenerators.wordProd_cons, ih1, Bool.cond_true, hval, ← ofAdd_add]
            simp
        · rcases a with ⟨_, b⟩
          cases b
          · have ih0 := (ih 0 hq).1 rfl
            refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
            rw [intGenerators.wordProd_cons, ih0, Bool.cond_false, hval, mul_one, ← ofAdd_neg]
          · change M.evalFrom 2 w = 0 at hq; rw [h2] at hq; cases hq
        · change M.evalFrom 2 w = 0 at hq; rw [h2] at hq; cases hq
    ext g
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw0 : M.eval w = 0 := beq_iff_eq.mp hw
      exact (hprod_one 0 w hw0).1 rfl
    · rintro rfl
      exact ⟨[], rfl, rfl⟩
  · rintro ⟨_, lam, mu, hlam, hmu, hbd⟩
    let w : ℕ → List (Unit × Bool) := fun n ↦
      List.flatten (List.replicate n [((), true), ((), false)])
    have hw_acc : ∀ n : ℕ, w n ∈ M.accepts := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        change M.evalBool (w (n + 1)) = true
        rw [FinDFA.evalBool_def]
        have hstep : M.eval (w (n + 1)) = 0 := by
          change M.eval ([((), true), ((), false)] ++ w n) = 0
          rw [M.eval_append]
          have h0 : M.eval [((), true), ((), false)] = 0 := rfl
          rw [h0]
          exact beq_iff_eq.mp ih
        rw [hstep]; rfl
    have hw_len : ∀ n : ℕ, (w n).length = 2 * n := fun n ↦ by
      simp [w, List.length_flatten, mul_comm]
    have hw_prod : ∀ n : ℕ, intGenerators.wordProd (w n) = 1 := fun n ↦ by
      induction n with
      | zero => simp [w]
      | succ n ih =>
        change intGenerators.wordProd ([((), true), ((), false)] ++ w n) = 1
        rw [intGenerators.wordProd_append, ih, mul_one, intGenerators.wordProd_cons,
          intGenerators.wordProd_singleton, Bool.cond_true, Bool.cond_false, mul_inv_cancel]
    obtain ⟨n, hn⟩ := exists_nat_gt (lam * mu)
    have h := hbd (w n) (hw_acc n)
    rw [hw_len, hw_prod, intGenerators.wordLength_one, Nat.cast_zero, Nat.cast_mul,
      Nat.cast_ofNat] at h
    have hlam_pos : 0 < lam := by linarith
    have hmul := mul_le_mul_of_nonneg_left h hlam_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hlam_pos.ne'] at hmul
    linarith

/-- Sharpness witness 2: `{1}` in the word-hyperbolic group `Multiplicative ℤ` is
quasi-isometrically embeddable rational (under standard Lean axioms), yet is not recognisable. -/
theorem isQIEmbeddableRational_singleton_one_int_not_isRecognisable :
    TauCeti.IsWordHyperbolicGroup (Multiplicative ℤ) ∧
      intGenerators.IsQIEmbeddableRational ({1} : Set (Multiplicative ℤ)) ∧
      ¬ intGenerators.IsRecognisable ({1} : Set (Multiplicative ℤ)) :=
  ⟨TauCeti.isWordHyperbolicGroup_multiplicative_int,
   isQIEmbeddableRational_singleton intGenerators 1,
   not_isRecognisable_singleton_one_int⟩

end BaseCasesAndWitnesses

end Group.Generators

/-! ### 3. Cannon's Theorem (under standard Lean axioms) and Dahmani–Guirardel Megatheorem -/

namespace TauCeti.IsWordHyperbolicGroup

/-- **Cannon's Regular Geodesic Language Theorem** (Cannon 1984, *Geom. Dedicata* 16;
Epstein–Cannon–Holt–Levy–Paterson–Thurston 1992, *Word Processing in Groups*, Theorem 3.4.5;
Bridson–Haefliger 1999, Theorem III.$\Gamma$.2.6): for any word-hyperbolic group `G` and any
finite generating family `P : Group.Generators G ι`, there exists a regular language
`Q : Language (ι × Bool)` of `P`-geodesic words (`P.IsGeodesic`) surjecting onto `G`
(`P.wordProd '' Q = Set.univ`). -/
theorem exists_isRegular_geodesicLanguage
    {G : Type u} {ι : Type v} [Group G] (hG : IsWordHyperbolicGroup G)
    [Finite ι] (P : Group.Generators G ι) :
    ∃ Q : Language (ι × Bool),
      Q.IsRegular ∧ (∀ w ∈ Q, P.IsGeodesic w) ∧ P.wordProd '' Q = Set.univ :=
  P.exists_isRegular_geodesicLanguage_of_isWordHyperbolicGroup hG

/-- **Recognisable Subsets Are Quasi-Isometrically Embeddable Rational**: in any word-hyperbolic
group `G` with a finite generating family `P : Group.Generators G ι`, every recognisable subset
`L ⊆ G` is quasi-isometrically embeddable rational with respect to `P`. -/
theorem isQIEmbeddableRational_of_isRecognisable
    {G : Type u} {ι : Type v} [Group G] (hG : IsWordHyperbolicGroup G)
    [Finite ι] (P : Group.Generators G ι) {L : Set G} (hL : P.IsRecognisable L) :
    P.IsQIEmbeddableRational L :=
  hL.isQIEmbeddableRational_of_exists_isRegular_geodesicLanguage
    (hG.exists_isRegular_geodesicLanguage P)

/-- **Dahmani–Guirardel Theorem for Quasi-Isometrically Embeddable Rational Constraints**
(Dahmani–Guirardel 2010, *J. Topol.* 3(2), 343–404, Theorem 4.2 & Corollary 4.3; Dahmani 2009,
*Israel J. Math.* 173, 91–124): in any word-hyperbolic group `G` equipped with a finite
`Primcodable` generating family `P : Group.Generators G ι` and a finite family `L : Fin m → Set G`
of quasi-isometrically embeddable rational subsets, satisfiability of finite systems of group
equations with constraints `x_k ∈ L j` is decidable (`ComputablePred`). -/
megatheorem computablePred_eqConstraintSatisfiable_qiRational
    {G : Type u} {ι : Type v} [Group G] (hG : IsWordHyperbolicGroup G)
    [Finite ι] [Primcodable ι] (P : Group.Generators G ι)
    (m : ℕ) (L : Fin m → Set G) (hL : ∀ j : Fin m, P.IsQIEmbeddableRational (L j)) :
    ComputablePred (P.EqConstraintSatisfiable L)

/-- **Decidability with Recognisable Constraints in Word-Hyperbolic Groups**: in any
word-hyperbolic group `G` with finite `Primcodable` generating family `P` and finite family
`L : Fin m → Set G` of recognisable subsets, satisfiability of finite systems of group equations
with constraints `x_k ∈ L j` is decidable (`ComputablePred`). -/
@[megatheorem_corollary]
theorem computablePred_eqConstraintSatisfiable_recognisable
    {G : Type u} {ι : Type v} [Group G] (hG : IsWordHyperbolicGroup G)
    [Finite ι] [Primcodable ι] (P : Group.Generators G ι)
    (m : ℕ) (L : Fin m → Set G) (hL : ∀ j : Fin m, P.IsRecognisable (L j)) :
    ComputablePred (P.EqConstraintSatisfiable L) :=
  hG.computablePred_eqConstraintSatisfiable_qiRational P m L
    fun j ↦ hG.isQIEmbeddableRational_of_isRecognisable P (hL j)

/-- **Decidability with Finite-Abelianization Preimage Constraints in Word-Hyperbolic Groups**:
when `G` is word-hyperbolic with finite abelianization `Abelianization G`, satisfiability of
finite systems of group equations with constraints `x_k ∈ Abelianization.of ⁻¹' S j` for any
finite family `S : Fin m → Set (Abelianization G)` is decidable (`ComputablePred`). -/
@[megatheorem_corollary]
theorem computablePred_eqConstraintSatisfiable_abelianization
    {G : Type u} {ι : Type v} [Group G] (hG : IsWordHyperbolicGroup G)
    [Finite (Group.Abelianization G)] [Finite ι] [Primcodable ι] (P : Group.Generators G ι)
    (m : ℕ) (S : Fin m → Set (Group.Abelianization G)) :
    ComputablePred (P.EqConstraintSatisfiable fun j ↦ Group.Abelianization.of ⁻¹' S j) :=
  hG.computablePred_eqConstraintSatisfiable_recognisable P m _
    fun j ↦ P.isRecognisable_preimage_abelianization (S j)

end TauCeti.IsWordHyperbolicGroup

end
