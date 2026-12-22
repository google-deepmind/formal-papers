module

public import PaperLib.ModelTheory.Encoding.RelationalConfiguration.ProjectiveClass

import PaperLib.ModelTheory.Encoding.RelationalConfiguration.Scott
import TauCeti.ModelTheory.Interpolation.Craig

/-!
# Invariant Analytic Separation and the López–Escobar Definability Theorem

This module establishes the invariant separation and Borel definability theorems for spaces of
relational configurations `TauCeti.RelationalConfiguration L V`:

1. **Empty-carrier propositional Borel definability and general model-class invariance.**
   Every infinitary model class `modelsOf φ` is isomorphism invariant without countability
   assumptions. On an empty carrier `[IsEmpty V]`, every atom has arity `0` and every measurable
   subset of `RelationalConfiguration L V` is cut out by an `L_{ω₁ω}` sentence `θ : L.Sentenceω`,
   without any countability hypothesis on `L`.
2. **Invariant Lusin–López–Escobar separation of analytic sets.**
   Over a countable relational language `L` and a countable carrier `V`, combining the
   Vaught–Makkai projective representation (`pcMem_analyticAuxSentence_iff`) with Craig's
   `PC_{ω₁ω}` separation theorem (`FirstOrder.Language.pcSeparation_entails`) separates any two
   isomorphism-disjoint analytic sets `A, B` on `[Nonempty V]` by a single `L_{ω₁ω}` sentence `θ`
   uniformly across all universes. Together with Lusin separation and empty-carrier propositional
   definability when `IsEmpty V`, every pair of isomorphism-disjoint analytic sets on any countable
   carrier `V` is separated by `modelsOf θ`.
3. **The López–Escobar invariant Borel definability theorem.**
   Over a countable relational language `L` and any countable carrier `V`, a subset
   `B : Set (RelationalConfiguration L V)` is Borel (`MeasurableSet B`) and isomorphism invariant if
   and only if `B = modelsOf θ` for some `θ : L.Sentenceω`. Equivalently, the measurable sets of
   Mathlib's quotient σ-algebra on `Quotient (isoSetoid L V)` are precisely those whose preimages
   are `L_{ω₁ω}` model classes, and relatively invariant Borel/bianalytic subsets of analytic or
   model classes are cut out by intersecting with `modelsOf θ` (or conjoining `φ ⊓ θ`).
4. **Sharpness of both hypotheses and concrete witnesses.**
   The finitary sentence `simpleGraphSentence` cuts out `{c | IsSimpleGraph c}` on every carrier;
   dropping `IsomorphismInvariant` fails already for the clopen cylinder
   `{c | c.eval (adjAtom 0 1) = true}` on `Fin 2`; and dropping `MeasurableSet` fails on `ℕ` via
   non-smoothness of `isoSetoid Language.graph ℕ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.RelationalConfiguration.simpleGraphSentence`: finitary first-order sentence over
  `FirstOrder.Language.graph` axiomatizing irreflexive symmetric binary relations.

## Main results

Inside `PaperLib.RelationalConfiguration`:

- `isomorphismInvariant_modelsOf`, `exists_modelsOf_eq_of_isEmpty`: unconditional model-class
  invariance and propositional `L_{ω₁ω}` Borel definability on empty carriers.
- `exists_sentence_separating_of_analyticSet`, `exists_modelsOf_separating_of_analyticSet`,
  `exists_modelsOf_separating_of_disjoint_quotientMk`: cross-universe and coded `L_{ω₁ω}`
  separation of isomorphism-disjoint analytic sets.
- `exists_modelsOf_eq_of_measurableSet`,
  `measurableSet_and_isomorphismInvariant_iff_exists_modelsOf`,
  `measurableSet_quotient_isoSetoid_iff_exists_modelsOf`: López–Escobar theorem on configurations
  and in the isomorphism quotient σ-algebra.
- `exists_modelsOf_inter_eq_of_analyticSet`, `exists_eq_inter_modelsOf_of_analyticSet`,
  `exists_modelsOf_inter_eq_of_measurableSet`, `exists_modelsOf_inf_eq_inter_of_measurableSet`,
  `exists_modelsOf_inf_eq_of_measurableSet`,
  `measurableSet_and_isomorphismInvariant_iff_exists_modelsOf_inf`: relativized López–Escobar
  definability inside analytic and `L_{ω₁ω}` model classes.
- `simpleGraphSentence_def`, `realize_simpleGraphSentence`, `modelsOf_simpleGraphSentence`,
  `modelsOf_simpleGraphSentence_nonempty`, `modelsOf_simpleGraphSentence_ne_univ`,
  `measurableSet_setOf_eval_adjAtom_zero_one`, `ne_modelsOf_setOf_eval_adjAtom_zero_one`,
  `exists_measurableSet_forall_ne_modelsOf_graph_fin_two`,
  `exists_isomorphismInvariant_not_measurableSet_graph_nat`,
  `exists_isomorphismInvariant_forall_ne_modelsOf_graph_nat`: finitary positive witness and
  sharpness of both `IsomorphismInvariant` and `MeasurableSet`.

## References

- E. G. K. López–Escobar, *An interpolation theorem for denumerably long formulas* (1965),
  Fundamenta Mathematicae 57(3), 253–272, doi:10.4064/fm-57-3-253-272.
- H. J. Keisler, *Model Theory for Infinitary Logic* (1971), Studies in Logic and the
  Foundations of Mathematics 62, North-Holland, Amsterdam, ISBN 0-7204-2258-2.
- R. L. Vaught, *Invariant sets in topology and logic* (1974), Fundamenta Mathematicae 82(3),
  269–294, doi:10.4064/fm-82-3-269-294.
- A. S. Kechris, *Classical Descriptive Set Theory* (1995), Graduate Texts in Mathematics 156,
  Springer-Verlag, New York, ISBN 0-387-94374-9, doi:10.1007/978-1-4612-4190-4, MR1321597.
- S. Gao, *Invariant Descriptive Set Theory* (2008), Chapman & Hall/CRC,
  doi:10.1201/9781584887942.
* Matthew Harrison-Trainor, Miles Kretschmer, *Infinitary Logic Has No Expressive Efficiency
  Over Finitary Logic*, arXiv:2209.05615 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁ w₂ uι

open Cardinal FirstOrder FirstOrder.Language MeasureTheory Set

namespace PaperLib.RelationalConfiguration

open TauCeti TauCeti.RelationalConfiguration

/-! ### Empty-carrier propositional Borel definability and model-class invariance -/

section EmptyBorel

variable {L : Language.{u, v}} [L.IsRelational] {V : Type w} {ι : Type uι}

/-- Every infinitary model class `modelsOf φ` is isomorphism invariant on every carrier and for
every branching type `ι`. -/
theorem isomorphismInvariant_modelsOf (φ : L.SentenceInf ι) :
    IsomorphismInvariant (modelsOf (V := V) φ) := by
  rw [← pcModelsOf_id φ]
  exact isomorphismInvariant_pcModelsOf (LHom.id L) φ

private theorem exists_modelsOf_preimage_eval_of_isEmpty [IsEmpty V] (a : Atom L V) (T : Set Bool) :
    ∃ θ : L.Sentenceω, {c : RelationalConfiguration L V | c.eval a ∈ T} = modelsOf θ := by
  induction a using Atom.induction_atom with
  | h R x =>
    rename_i n
    cases n with
    | succ n => exact isEmptyElim (x 0)
    | zero =>
      let φ : L.Sentenceω := BoundedFormulaInf.rel R Fin.elim0
      have hφ : modelsOf (V := V) φ = {c | c.eval (atom R x) = true} := by
        ext c
        let _ : L.Structure V := c.toStructure
        rw [mem_modelsOf, SentenceInf.realize_def, FormulaInf.realize_def,
          BoundedFormulaInf.realize_rel, mem_ofPred_eq, ← toStructure_relMap]
        exact Iff.of_eq
          (congrArg (@Structure.RelMap L V c.toStructure 0 R) (Subsingleton.elim _ x))
      by_cases ht : true ∈ T <;> by_cases hf : false ∈ T
      · refine ⟨⊤, ?_⟩
        rw [modelsOf_top]
        ext c
        rcases Bool.dichotomy (c.eval (atom R x)) with h | h <;> rw [mem_ofPred_eq, h]
        · exact ⟨fun _ ↦ mem_univ _, fun _ ↦ hf⟩
        · exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ht⟩
      · refine ⟨φ, ?_⟩
        rw [hφ]
        ext c
        rcases Bool.dichotomy (c.eval (atom R x)) with h | h <;> simp [h, hf, ht]
      · refine ⟨φ.not, ?_⟩
        rw [modelsOf_not, hφ]
        ext c
        rcases Bool.dichotomy (c.eval (atom R x)) with h | h <;> simp [h, hf, ht]
      · refine ⟨⊥, ?_⟩
        rw [modelsOf_bot]
        ext c
        rcases Bool.dichotomy (c.eval (atom R x)) with h | h <;> simp [h, hf, ht]

/-- **Empty-carrier propositional Borel definability.** When `V` is empty and `L` is relational
(with no countability hypothesis on `L`), every measurable subset of
`RelationalConfiguration L V` is the model class `modelsOf θ` of an `L_{ω₁ω}` sentence
`θ : L.Sentenceω`. -/
theorem exists_modelsOf_eq_of_isEmpty [IsEmpty V] {B : Set (RelationalConfiguration L V)}
    (hB : MeasurableSet B) : ∃ θ : L.Sentenceω, B = modelsOf θ := by
  let toPi : RelationalConfiguration L V → (Atom L V → Bool) := fun c a ↦ c.eval a
  let mModels : MeasurableSpace (Atom L V → Bool) :=
    { MeasurableSet' S := ∃ θ : L.Sentenceω, toPi ⁻¹' S = modelsOf (V := V) θ
      measurableSet_empty := ⟨⊥, by simp [toPi]⟩
      measurableSet_compl := fun S ⟨θ, hθ⟩ ↦ ⟨θ.not, by rw [preimage_compl, hθ, modelsOf_not]⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose θ hθ using hf
        exact ⟨BoundedFormulaInf.iSup θ, by rw [preimage_iUnion, modelsOf_iSup]; simp [hθ]⟩ }
  have hle : (MeasurableSpace.pi : MeasurableSpace (Atom L V → Bool)) ≤ mModels := by
    refine iSup_le fun a S hS ↦ ?_
    rcases hS with ⟨T, -, rfl⟩
    exact exists_modelsOf_preimage_eval_of_isEmpty a T
  have hmk : MeasurableSet[MeasurableSpace.pi] (RelationalConfiguration.mk ⁻¹' B) :=
    measurable_mk hB
  obtain ⟨θ, hθ⟩ := hle (RelationalConfiguration.mk ⁻¹' B) hmk
  refine ⟨θ, ?_⟩
  have hcomp : toPi ⁻¹' (RelationalConfiguration.mk ⁻¹' B) = B := by
    ext c
    have hmkc : RelationalConfiguration.mk (toPi c) = c := ext fun a ↦ eval_mk _ a
    simp [hmkc]
  rwa [hcomp] at hθ

end EmptyBorel

/-! ### Invariant Lusin–López–Escobar separation of analytic sets -/

section AnalyticSeparation

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
  {V : Type w} [Countable V]

/-- **Cross-universe `L_{ω₁ω}` separation of analytic sets on nonempty carriers.** Given two
isomorphism-disjoint analytic sets `A, B` of configurations on a nonempty countable carrier `V`, a
single `L_{ω₁ω}` sentence `θ : L.Sentenceω` holds in every `L`-structure (in any universe `w₁`)
isomorphic to a member of `A` and fails in every `L`-structure (in any universe `w₂`) isomorphic to
a member of `B`. -/
theorem exists_sentence_separating_of_analyticSet [Nonempty V]
    {A B : Set (RelationalConfiguration L V)} (hA : AnalyticSet A) (hB : AnalyticSet B)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, ¬ isoSetoid L V a b) :
    ∃ θ : L.Sentenceω,
      (∀ (M : Type w₁) [iM : L.Structure M],
        (∃ a ∈ A, Nonempty (@Language.Equiv L V M a.toStructure iM)) →
          SentenceInf.Realize θ M) ∧
      (∀ (N : Type w₂) [iN : L.Structure N],
        (∃ b ∈ B, Nonempty (@Language.Equiv L V N b.toStructure iN)) →
          ¬ SentenceInf.Realize θ N) := by
  have hNoCommon : ∀ (M : Type w) [iM : L.Structure M] [Nonempty M] [Countable M],
      LHom.sumInl.PCMem (analyticAuxSentence hA) M →
        ¬ LHom.sumInl.PCMem (analyticAuxSentence hB) M := by
    intro M iM _ _ hMA hMB
    obtain ⟨a, ha, ⟨e₁⟩⟩ := (pcMem_analyticAuxSentence_iff hA M).mp hMA
    obtain ⟨b, hb, ⟨e₂⟩⟩ := (pcMem_analyticAuxSentence_iff hB M).mp hMB
    have hab : isoSetoid L V a b := isoSetoid_apply.mpr
      ⟨@Language.Equiv.comp L V M a.toStructure iM V b.toStructure
        (@Language.Equiv.symm L V M b.toStructure iM e₂) e₁⟩
    exact hdisj a ha b hb hab
  obtain ⟨θ, hEnt₁, hEnt₂⟩ :=
    FirstOrder.Language.pcSeparation_entails.{u, v, 0, 0, 0, 0, w}
      (analyticAuxSentence hA) (analyticAuxSentence hB) hNoCommon
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨θ, fun M iM ⟨a, ha, ⟨e⟩⟩ ↦ ?_, fun N iN ⟨b, hb, ⟨f⟩⟩ ↦ ?_⟩
  · have _ : Nonempty M := ⟨(@Language.Equiv.toEquiv L V M a.toStructure iM e) v₀⟩
    have hpc : LHom.sumInl.PCMem (analyticAuxSentence hA) M :=
      (pcMem_analyticAuxSentence_iff hA M).mpr ⟨a, ha, ⟨e⟩⟩
    exact hpc.realize_of_entails hEnt₁
  · have _ : Nonempty N := ⟨(@Language.Equiv.toEquiv L V N b.toStructure iN f) v₀⟩
    have hpc : LHom.sumInl.PCMem (analyticAuxSentence hB) N :=
      (pcMem_analyticAuxSentence_iff hB N).mpr ⟨b, hb, ⟨f⟩⟩
    have hnot : SentenceInf.Realize θ.not N :=
      hpc.realize_of_entails (φ := θ.not) (by simpa using hEnt₂)
    exact SentenceInf.realize_not.mp hnot

/-- **Invariant analytic separation by an `L_{ω₁ω}` model class.** On any countable carrier `V`
(including empty `V`), if `A` and `B` are analytic subsets of `RelationalConfiguration L V` such
that no configuration in `A` is isomorphic to a configuration in `B`, then there exists an
`L_{ω₁ω}` sentence `θ : L.Sentenceω` with `A ⊆ modelsOf θ` and `Disjoint (modelsOf θ) B`. -/
theorem exists_modelsOf_separating_of_analyticSet
    {A B : Set (RelationalConfiguration L V)} (hA : AnalyticSet A) (hB : AnalyticSet B)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, ¬ isoSetoid L V a b) :
    ∃ θ : L.Sentenceω, A ⊆ modelsOf θ ∧ Disjoint (modelsOf θ) B := by
  rcases isEmpty_or_nonempty V with _ | _
  · have hAB : Disjoint A B := disjoint_left.mpr fun c hcA hcB ↦
      hdisj c hcA c hcB ((isoSetoid L V).refl c)
    obtain ⟨C, hAC, hBC, hC⟩ := hA.measurablySeparable hB hAB
    obtain ⟨θ, rfl⟩ := exists_modelsOf_eq_of_isEmpty hC
    exact ⟨θ, hAC, hBC.symm⟩
  · obtain ⟨θ, hθA, hθB⟩ :=
      exists_sentence_separating_of_analyticSet.{u, v, w, w, w} hA hB hdisj
    refine ⟨θ, fun a ha ↦ ?_, disjoint_left.mpr fun b hbθ hbB ↦ ?_⟩
    · rw [mem_modelsOf]
      exact @hθA V a.toStructure ⟨a, ha, ⟨@Language.Equiv.refl L V a.toStructure⟩⟩
    · rw [mem_modelsOf] at hbθ
      exact @hθB V b.toStructure ⟨b, hbB, ⟨@Language.Equiv.refl L V b.toStructure⟩⟩ hbθ

/-- Quotient-disjointness formulation of invariant `L_{ω₁ω}` analytic separation: two analytic sets
with disjoint projections in `Quotient (isoSetoid L V)` are separated by `modelsOf θ`. -/
theorem exists_modelsOf_separating_of_disjoint_quotientMk
    {A B : Set (RelationalConfiguration L V)} (hA : AnalyticSet A) (hB : AnalyticSet B)
    (hAB : Disjoint (Quotient.mk (isoSetoid L V) '' A) (Quotient.mk (isoSetoid L V) '' B)) :
    ∃ θ : L.Sentenceω, A ⊆ modelsOf θ ∧ Disjoint (modelsOf θ) B :=
  exists_modelsOf_separating_of_analyticSet hA hB fun a ha b hb hab ↦
    disjoint_left.mp hAB ⟨a, ha, rfl⟩ ⟨b, hb, (Quotient.sound hab).symm⟩

end AnalyticSeparation

/-! ### The López–Escobar invariant Borel definability theorem -/

section LopezEscobar

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
  {V : Type w} [Countable V]

/-- **Hard direction of the López–Escobar theorem.** Every isomorphism-invariant Borel subset of
`RelationalConfiguration L V` on a countable carrier `V` is `modelsOf θ` for some
`θ : L.Sentenceω`. -/
theorem exists_modelsOf_eq_of_measurableSet {B : Set (RelationalConfiguration L V)}
    (hB : MeasurableSet B) (hinv : IsomorphismInvariant B) :
    ∃ θ : L.Sentenceω, B = modelsOf θ := by
  obtain ⟨θ, hsub, hdisj⟩ := exists_modelsOf_separating_of_analyticSet
    hB.analyticSet hB.compl.analyticSet fun a ha b hb hab ↦ hb ((hinv.mem_iff hab).mp ha)
  exact ⟨θ, Subset.antisymm hsub (disjoint_compl_right_iff_subset.mp hdisj)⟩

/-- **López–Escobar invariant Borel definability theorem.** Over a countable relational language `L`
and any countable carrier `V`, a subset `B : Set (RelationalConfiguration L V)` is Borel and
isomorphism invariant if and only if `B = modelsOf θ` for some `L_{ω₁ω}` sentence `θ`. -/
theorem measurableSet_and_isomorphismInvariant_iff_exists_modelsOf
    {B : Set (RelationalConfiguration L V)} :
    MeasurableSet B ∧ IsomorphismInvariant B ↔ ∃ θ : L.Sentenceω, B = modelsOf θ :=
  ⟨fun ⟨hB, hinv⟩ ↦ exists_modelsOf_eq_of_measurableSet hB hinv,
    fun ⟨θ, hθ⟩ ↦ hθ ▸ ⟨measurableSet_modelsOf θ, isomorphismInvariant_modelsOf θ⟩⟩

/-- **Quotient σ-algebra form of the López–Escobar theorem.** A set of isomorphism classes
`S : Set (Quotient (isoSetoid L V))` is measurable in Mathlib's quotient σ-algebra if and only if
its preimage in `RelationalConfiguration L V` is `modelsOf θ` for some `θ : L.Sentenceω`. -/
theorem measurableSet_quotient_isoSetoid_iff_exists_modelsOf
    {S : Set (Quotient (isoSetoid L V))} :
    MeasurableSet S ↔ ∃ θ : L.Sentenceω, Quotient.mk (isoSetoid L V) ⁻¹' S = modelsOf θ := by
  rw [measurableSet_quotient, Quotient.mk''_eq_mk]
  exact (and_iff_left (isomorphismInvariant_preimage_quotientMk S)).symm.trans
    measurableSet_and_isomorphismInvariant_iff_exists_modelsOf

/-- **Relativized bianalytic López–Escobar definability.** If `C ∩ B` and `C \ B` are analytic and
`B` is closed under isomorphism within `C`, then `C ∩ B = C ∩ modelsOf θ` for some
`θ : L.Sentenceω`. -/
theorem exists_modelsOf_inter_eq_of_analyticSet
    {B C : Set (RelationalConfiguration L V)}
    (hCB : AnalyticSet (C ∩ B)) (hCdiff : AnalyticSet (C \ B))
    (hinv : ∀ c ∈ C, ∀ d ∈ C, isoSetoid L V c d → c ∈ B → d ∈ B) :
    ∃ θ : L.Sentenceω, C ∩ B = C ∩ modelsOf θ := by
  obtain ⟨θ, h₁, h₂⟩ := exists_modelsOf_separating_of_analyticSet hCB hCdiff
    fun a ha b hb hab ↦ hb.2 (hinv a ha.1 b hb.1 hab ha.2)
  refine ⟨θ, Subset.antisymm (fun c hc ↦ ⟨hc.1, h₁ hc⟩) fun c hc ↦ ⟨hc.1, ?_⟩⟩
  by_contra hcB
  exact disjoint_left.mp h₂ hc.2 ⟨hc.1, hcB⟩

/-- Subset form of relativized bianalytic López–Escobar definability when `B ⊆ C`. -/
theorem exists_eq_inter_modelsOf_of_analyticSet
    {B C : Set (RelationalConfiguration L V)} (hBC : B ⊆ C)
    (hB : AnalyticSet B) (hCdiff : AnalyticSet (C \ B))
    (hinv : ∀ c ∈ C, ∀ d ∈ C, isoSetoid L V c d → c ∈ B → d ∈ B) :
    ∃ θ : L.Sentenceω, B = C ∩ modelsOf θ := by
  have hCB : C ∩ B = B := inter_eq_self_of_subset_right hBC
  obtain ⟨θ, hθ⟩ := exists_modelsOf_inter_eq_of_analyticSet (hCB.symm ▸ hB) hCdiff hinv
  exact ⟨θ, hCB ▸ hθ⟩

/-- **Relativized Borel López–Escobar definability on an analytic class.** If `C` is analytic, `B`
is Borel, and `B` is closed under isomorphism within `C`, then `C ∩ B = C ∩ modelsOf θ` for some
`θ : L.Sentenceω`. -/
theorem exists_modelsOf_inter_eq_of_measurableSet
    {B C : Set (RelationalConfiguration L V)} (hC : AnalyticSet C) (hB : MeasurableSet B)
    (hinv : ∀ c ∈ C, ∀ d ∈ C, isoSetoid L V c d → c ∈ B → d ∈ B) :
    ∃ θ : L.Sentenceω, C ∩ B = C ∩ modelsOf θ :=
  exists_modelsOf_inter_eq_of_analyticSet (hC.inter_measurableSet hB)
    (Set.sdiff_eq C B ▸ hC.inter_measurableSet hB.compl) hinv

/-- **Relativized Borel definability inside an `L_{ω₁ω}` model class (intersection form).** Any
Borel set `B` closed under isomorphism within `modelsOf φ` satisfies
`modelsOf φ ∩ B = modelsOf (φ ⊓ θ)` for some `θ : L.Sentenceω`. -/
theorem exists_modelsOf_inf_eq_inter_of_measurableSet (φ : L.Sentenceω)
    {B : Set (RelationalConfiguration L V)} (hB : MeasurableSet B)
    (hinv : ∀ c ∈ modelsOf (V := V) φ, ∀ d ∈ modelsOf (V := V) φ,
      isoSetoid L V c d → c ∈ B → d ∈ B) :
    ∃ θ : L.Sentenceω, modelsOf (V := V) φ ∩ B = modelsOf (φ ⊓ θ) := by
  obtain ⟨θ, hθ⟩ := exists_modelsOf_inter_eq_of_measurableSet
    (measurableSet_modelsOf (V := V) φ).analyticSet hB hinv
  exact ⟨θ, hθ.trans (modelsOf_inf φ θ).symm⟩

/-- **Relativized Borel definability inside an `L_{ω₁ω}` model class (submodel-class form).** If
`B ⊆ modelsOf φ` is Borel and closed under isomorphism within `modelsOf φ` (in particular if `B` is
isomorphism invariant), then `B = modelsOf (φ ⊓ θ)` for some `θ : L.Sentenceω`. -/
theorem exists_modelsOf_inf_eq_of_measurableSet (φ : L.Sentenceω)
    {B : Set (RelationalConfiguration L V)} (hBφ : B ⊆ modelsOf (V := V) φ) (hB : MeasurableSet B)
    (hinv : ∀ c ∈ modelsOf (V := V) φ, ∀ d ∈ modelsOf (V := V) φ,
      isoSetoid L V c d → c ∈ B → d ∈ B) :
    ∃ θ : L.Sentenceω, B = modelsOf (V := V) (φ ⊓ θ) := by
  obtain ⟨θ, hθ⟩ := exists_modelsOf_inf_eq_inter_of_measurableSet φ hB hinv
  exact ⟨θ, (inter_eq_self_of_subset_right hBφ).symm.trans hθ⟩

/-- **Equivalence form of relativized Borel definability inside an `L_{ω₁ω}` model class.** For any
`φ : L.Sentenceω` and any `B ⊆ modelsOf φ` on a countable carrier `V`, `B` is Borel and isomorphism
invariant if and only if `B = modelsOf (φ ⊓ θ)` for some `θ : L.Sentenceω`. -/
theorem measurableSet_and_isomorphismInvariant_iff_exists_modelsOf_inf (φ : L.Sentenceω)
    {B : Set (RelationalConfiguration L V)} (hBφ : B ⊆ modelsOf (V := V) φ) :
    MeasurableSet B ∧ IsomorphismInvariant B ↔
      ∃ θ : L.Sentenceω, B = modelsOf (V := V) (φ ⊓ θ) :=
  ⟨fun ⟨hB, hinv⟩ ↦ exists_modelsOf_inf_eq_of_measurableSet φ hBφ hB
      fun _ _ _ _ hcd hc ↦ (hinv.mem_iff hcd).mp hc,
    fun ⟨θ, hθ⟩ ↦ hθ ▸ ⟨measurableSet_modelsOf (φ ⊓ θ), isomorphismInvariant_modelsOf (φ ⊓ θ)⟩⟩

end LopezEscobar

/-! ### Sharpness of both hypotheses and concrete graph witnesses -/

section Sharpness

/-- The finitary first-order sentence over `FirstOrder.Language.graph` axiomatizing irreflexive
symmetric binary relations (simple graphs): `(∀ x, ¬ adj(x, x)) ∧ (∀ x y, adj(x, y) → adj(y, x))`.
-/
def simpleGraphSentence : Language.graph.Sentence :=
  Language.adj.irreflexive ⊓ Language.adj.symmetric

/-- Defining conjunction for `simpleGraphSentence`. -/
theorem simpleGraphSentence_def :
    simpleGraphSentence = Language.adj.irreflexive ⊓ Language.adj.symmetric :=
  (rfl)

/-- A `Language.graph`-structure models `simpleGraphSentence` iff its adjacency relation is
irreflexive and symmetric. -/
@[simp]
theorem realize_simpleGraphSentence {M : Type w} [Language.graph.Structure M] :
    M ⊨ simpleGraphSentence ↔
      (Std.Irrefl fun x y : M ↦ Structure.RelMap Language.adj ![x, y]) ∧
        (Std.Symm fun x y : M ↦ Structure.RelMap Language.adj ![x, y]) := by
  simp [simpleGraphSentence_def]

/-- On every vertex type `V` and at every infinitary branching carrier `ι`, the model class of
`simpleGraphSentence.toInf` is `{c | IsSimpleGraph c}`. -/
theorem modelsOf_simpleGraphSentence {V : Type w} {ι : Type uι} :
    modelsOf (V := V) (simpleGraphSentence.toInf (ι := ι)) =
      {c : RelationalConfiguration Language.graph V | IsSimpleGraph c} := by
  ext c
  let _ : Language.graph.Structure V := c.toStructure
  rw [mem_modelsOf, Sentence.realize_toInf, realize_simpleGraphSentence,
    ← Language.Theory.simpleGraph_model_iff, ← SimpleGraph.range_toRelationalConfiguration]
  constructor
  · intro hModel
    let G : SimpleGraph V := Language.simpleGraphOfStructure V
    refine ⟨G, ?_⟩
    have hstruct : G.toRelationalConfiguration.toStructure = c.toStructure := by
      rw [SimpleGraph.toStructure_toRelationalConfiguration]
      exact Language.structure_simpleGraphOfStructure
    calc
      G.toRelationalConfiguration
        = @ofStructure Language.graph V G.toRelationalConfiguration.toStructure :=
          (ofStructure_toStructure _).symm
      _ = @ofStructure Language.graph V c.toStructure := by rw [hstruct]
      _ = c := ofStructure_toStructure c
  · rintro ⟨G, rfl⟩
    rw [SimpleGraph.toStructure_toRelationalConfiguration]
    exact Language.simpleGraph_model G

/-- On every carrier `V` and at every branching type `ι`, `modelsOf simpleGraphSentence.toInf` is
nonempty (witnessed by the empty simple graph `⊥`). -/
theorem modelsOf_simpleGraphSentence_nonempty {V : Type w} {ι : Type uι} :
    (modelsOf (V := V) (simpleGraphSentence.toInf (ι := ι))).Nonempty := by
  rw [modelsOf_simpleGraphSentence]
  exact ⟨(⊥ : SimpleGraph V).toRelationalConfiguration,
    SimpleGraph.isSimpleGraph_toRelationalConfiguration ⊥⟩

/-- On every nonempty carrier `V` and at every branching type `ι`,
`modelsOf simpleGraphSentence.toInf` is a proper subset of `RelationalConfiguration Language.graph
V` (the all-`true` configuration fails irreflexivity). -/
theorem modelsOf_simpleGraphSentence_ne_univ {V : Type w} [Nonempty V] {ι : Type uι} :
    modelsOf (V := V) (simpleGraphSentence.toInf (ι := ι)) ≠ Set.univ := by
  rw [modelsOf_simpleGraphSentence]
  intro huniv
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hall : RelationalConfiguration.mk (fun _ ↦ true) ∈
      {c : RelationalConfiguration Language.graph V | IsSimpleGraph c} := by
    rw [huniv]
    exact mem_univ _
  have hloop := (isSimpleGraph_iff.mp hall).2 v₀
  simp at hloop

/-- The directed-edge cylinder `{c | c.eval (adjAtom 0 1) = true}` on `Fin 2` is Borel. -/
theorem measurableSet_setOf_eval_adjAtom_zero_one :
    MeasurableSet
      {c : RelationalConfiguration Language.graph (Fin 2) | c.eval (adjAtom 0 1) = true} :=
  measurableSet_setOf_eval (adjAtom (0 : Fin 2) 1) true

/-- **Sharpness of `IsomorphismInvariant`.** The Borel (clopen) cylinder
`{c | c.eval (adjAtom 0 1) = true}` on `Fin 2` is not equal to `modelsOf θ` for any branching type
`ι` and any sentence `θ : Language.graph.SentenceInf ι`. -/
theorem ne_modelsOf_setOf_eval_adjAtom_zero_one {ι : Type uι}
    (θ : Language.graph.SentenceInf ι) :
    {c : RelationalConfiguration Language.graph (Fin 2) | c.eval (adjAtom 0 1) = true} ≠
      modelsOf θ := by
  rw [← pcModelsOf_id θ]
  exact ne_pcModelsOf_setOf_eval_adjAtom_zero_one (LHom.id Language.graph) θ

/-- Existential witness that Borelness alone does not suffice in the López–Escobar theorem on
`Fin 2`. -/
theorem exists_measurableSet_forall_ne_modelsOf_graph_fin_two :
    ∃ B : Set (RelationalConfiguration Language.graph (Fin 2)),
      MeasurableSet B ∧ ∀ θ : Language.graph.Sentenceω, B ≠ modelsOf θ :=
  ⟨{c | c.eval (adjAtom 0 1) = true}, measurableSet_setOf_eval_adjAtom_zero_one,
    fun θ ↦ ne_modelsOf_setOf_eval_adjAtom_zero_one θ⟩

/-- **Existence of an isomorphism-invariant non-Borel set on `ℕ`.** Because `isoSetoid
Language.graph ℕ` is not smooth while its quotient has cardinality at most `𝔠 = #(ℕ → Bool)`, not
every isomorphism-invariant subset of `RelationalConfiguration Language.graph ℕ` is measurable. -/
theorem exists_isomorphismInvariant_not_measurableSet_graph_nat :
    ∃ B : Set (RelationalConfiguration Language.graph ℕ),
      IsomorphismInvariant B ∧ ¬ MeasurableSet B := by
  by_contra! hall
  have hcard : #(Quotient (isoSetoid Language.graph ℕ)) ≤ #(ℕ → Bool) := by
    have h₁ : #(Quotient (isoSetoid Language.graph ℕ)) ≤
        #(RelationalConfiguration Language.graph ℕ) := Cardinal.mk_quotient_le
    have h₂ : #(RelationalConfiguration Language.graph ℕ) ≤ Cardinal.continuum :=
      mk_le_continuum Language.graph ℕ
    have h₃ : #(ℕ → Bool) = Cardinal.continuum := by
      simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id,
        Cardinal.two_power_aleph0]
    exact h₁.trans (h₂.trans_eq h₃.symm)
  rw [Cardinal.le_def] at hcard
  obtain ⟨j⟩ := hcard
  let f : RelationalConfiguration Language.graph ℕ → (ℕ → Bool) :=
    fun c ↦ j (Quotient.mk (isoSetoid Language.graph ℕ) c)
  have hf_meas : Measurable f := fun U _ ↦
    hall (Quotient.mk (isoSetoid Language.graph ℕ) ⁻¹' (j ⁻¹' U))
      (isomorphismInvariant_preimage_quotientMk (j ⁻¹' U))
  have hf_iff : ∀ c d, isoSetoid Language.graph ℕ c d ↔ f c = f d := fun c d ↦
    Quotient.eq.symm.trans j.injective.eq_iff.symm
  exact not_isSmooth_isoSetoid_graph_nat (Setoid.isSmooth_iff.mpr ⟨f, hf_meas, hf_iff⟩)

/-- **Sharpness of `MeasurableSet`.** There exists an isomorphism-invariant subset of
`RelationalConfiguration Language.graph ℕ` that is not `modelsOf θ` for any `L_{ω₁ω}` sentence
`θ : Language.graph.Sentenceω`. -/
theorem exists_isomorphismInvariant_forall_ne_modelsOf_graph_nat :
    ∃ B : Set (RelationalConfiguration Language.graph ℕ),
      IsomorphismInvariant B ∧ ∀ θ : Language.graph.Sentenceω, B ≠ modelsOf θ := by
  obtain ⟨B, hinv, hnotB⟩ := exists_isomorphismInvariant_not_measurableSet_graph_nat
  exact ⟨B, hinv, fun θ hBθ ↦ hnotB (hBθ ▸ measurableSet_modelsOf θ)⟩

end Sharpness

end PaperLib.RelationalConfiguration
