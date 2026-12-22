module

public import TauCeti.Combinatorics.SimpleGraph.RelationalConfiguration
public import TauCeti.ModelTheory.Interpolation.PCClass
public import TauCeti.ModelTheory.RelationalConfiguration.LanguageMap

/-!
# Coded Projective Classes and the Vaught–Makkai Analytic Representation Theorem

For a relational base language `L`, an expansion language `L'`, a language map `g : L →ᴸ L'`, and
an infinitary sentence `Θ : L'.SentenceInf ι`, the **coded projective model class**
`PaperLib.RelationalConfiguration.pcModelsOf g Θ` on `V` consists of those configurations `c`
whose decoded structure `c.toStructure` expands along `g` on `V` to a model of `Θ`. At countable
branching `ι = ℕ`, membership agrees with `FirstOrder.Language.LHom.PCMem` on `c.toStructure`.

When `L'` is relational, `pcModelsOf g Θ` equals `g.reductConfiguration '' modelsOf Θ`, so for
countable `L'`, `V`, and `ι` it is an analytic (`𝚺¹₁`) isomorphism-invariant subset of
`RelationalConfiguration L V`. Conversely, the **Vaught–Makkai analytic representation theorem**
produces for any countable relational `L`, any countable carrier `V`, and any analytic set `A` a
single `L_{ω₁ω}` sentence `Θ` over `L.sum analyticAuxLanguage` whose projective class across all
universes consists of the `L`-structures isomorphic to `c.toStructure` for some `c ∈ A`. On `V`,
`pcModelsOf LHom.sumInl Θ` equals `⋃ σ : Equiv.Perm V, σ • A`, characterizing isomorphism-invariant
analytic subsets of `RelationalConfiguration L V` as coded `PC_{ω₁ω}` classes.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.RelationalConfiguration.pcModelsOf`: coded projective model class of an infinitary
  sentence along a language homomorphism `g : L →ᴸ L'`.
- `PaperLib.RelationalConfiguration.analyticAuxLanguage`: universal countable relational auxiliary
  vocabulary for Vaught–Makkai coding.
- `PaperLib.RelationalConfiguration.analyticAuxSentence`: `L_{ω₁ω}` sentence over
  `L.sum analyticAuxLanguage` representing the isomorphism class of an analytic set `A`.

## Main results

Inside `PaperLib.RelationalConfiguration`:

- `reductConfiguration_image_modelsOf`, `mem_pcModelsOf_iff_pcMem`,
  `mem_pcModelsOf_iff_of_equiv`, `isomorphismInvariant_pcModelsOf`, `pcModelsOf_id`,
  `pcModelsOf_bot`, `pcModelsOf_sumInl_top`, `pcModelsOf_comp`,
  `pcModelsOf_comp_onBoundedFormulaInf_subset`, `pcModelsOf_sumInl_inter`,
  `pcModelsOf_sumInl_union`, `analyticSet_pcModelsOf`: reduct-image characterization,
  isomorphism invariance, closure laws, and analyticity of coded projective classes.
- `pcMem_analyticAuxSentence_iff`, `exists_analyticAuxSentence_pcMem_iff`,
  `pcModelsOf_analyticAuxSentence`, `exists_analyticAuxSentence_pcModelsOf_eq_iUnion_smul`,
  `exists_analyticAuxSentence_pcModelsOf_eq_of_isomorphismInvariant`: universe-polymorphic
  Vaught–Makkai projective representation and orbit-saturation identities.
- `isomorphismInvariant_and_analyticSet_iff_exists_analyticAuxSentence`,
  `isomorphismInvariant_and_analyticSet_iff_exists_pcModelsOf`,
  `isomorphismInvariant_and_analyticSet_iff_exists_lhom_pcModelsOf`: exact `iff`
  characterizations of isomorphism-invariant analytic subsets of `RelationalConfiguration L V`.
- `exists_nontrivial_pcModelsOf_graph`, `exists_nontrivial_pcModelsOf_graph_nat`,
  `exists_nontrivial_pcModelsOf_graph_fin_two`,
  `not_isomorphismInvariant_setOf_eval_adjAtom_zero_one`,
  `ne_pcModelsOf_setOf_eval_adjAtom_zero_one`,
  `ne_pcModelsOf_setOf_eval_adjAtom_zero_one_nat`: nontrivial positive and negative witnesses over
  `FirstOrder.Language.graph` on `Fin 2` and `ℕ`.

## References

- R. L. Vaught, *Invariant sets in topology and logic* (1974), Fundamenta Mathematicae 82(3),
  269–294, doi:10.4064/fm-82-3-269-294.
- R. L. Vaught, *Descriptive set theory in $L_{\omega_1\omega}$* (1973), Cambridge Summer School
  in Mathematical Logic, Lecture Notes in Mathematics, doi:10.1007/bfb0066791.
- M. Makkai, *On the model theory of denumerably long formulas with finite strings of
  quantifiers* (1969), Journal of Symbolic Logic, doi:10.2307/2270908.
- M. Makkai, *Vaught sentences and Lindström's regular relations* (1973), Cambridge Summer School
  in Mathematical Logic, Lecture Notes in Mathematics, doi:10.1007/bfb0066794.
- H. J. Keisler, *Model Theory for Infinitary Logic* (1971), Studies in Logic and the
  Foundations of Mathematics 62, North-Holland, Amsterdam, ISBN 0-7204-2258-2.
- A. S. Kechris, *Classical Descriptive Set Theory* (1995), Graduate Texts in Mathematics 156,
  Springer-Verlag, New York, ISBN 0-387-94374-9, doi:10.1007/978-1-4612-4190-4, MR1321597.
- S. Gao, *Invariant Descriptive Set Theory* (2008), Chapman & Hall/CRC,
  doi:10.1201/9781584887942.
* Matthew Harrison-Trainor, Miles Kretschmer, *Infinitary Logic Has No Expressive Efficiency
  Over Finitary Logic*, arXiv:2209.05615 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v u' v' u'' v'' u₁ v₁ u₂ v₂ w w' uι

open FirstOrder FirstOrder.Language MeasureTheory Set
open scoped Pointwise

namespace PaperLib.RelationalConfiguration

open TauCeti TauCeti.RelationalConfiguration

/-! ### Projective model classes and reduct images -/

section ProjectiveModels

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}
  [L.IsRelational] {V : Type w} {W : Type w'} {ι : Type uι}

/-- The **coded projective model class** of an infinitary sentence `Θ : L'.SentenceInf ι` along a
language homomorphism `g : L →ᴸ L'`: the set of relational configurations on `V` whose decoded
`L`-structure admits an `L'`-expansion on `V` along `g` realizing `Θ`. -/
def pcModelsOf (g : L →ᴸ L') (Θ : L'.SentenceInf ι) : Set (RelationalConfiguration L V) :=
  {c | ∃ S : L'.Structure V, @LHom.IsExpansionOn L L' g V c.toStructure S ∧
    @SentenceInf.Realize L' ι Θ V S}

/-- Defining set-builder equation for `pcModelsOf`. -/
theorem pcModelsOf_def (g : L →ᴸ L') (Θ : L'.SentenceInf ι) :
    pcModelsOf (V := V) g Θ =
      {c | ∃ S : L'.Structure V, @LHom.IsExpansionOn L L' g V c.toStructure S ∧
        @SentenceInf.Realize L' ι Θ V S} :=
  (rfl)

/-- Membership characterization for `pcModelsOf g Θ` in terms of an `L'`-expansion realizing `Θ`. -/
theorem mem_pcModelsOf_iff {g : L →ᴸ L'} {Θ : L'.SentenceInf ι}
    {c : RelationalConfiguration L V} :
    c ∈ pcModelsOf g Θ ↔
      ∃ S : L'.Structure V, @LHom.IsExpansionOn L L' g V c.toStructure S ∧
        @SentenceInf.Realize L' ι Θ V S :=
  Iff.rfl

/-- At countable branching `ι = ℕ`, membership in `pcModelsOf g Θ` reduces to `g.PCMem Θ` on
`c.toStructure`. -/
@[simp]
theorem mem_pcModelsOf_iff_pcMem {g : L →ᴸ L'} {Θ : L'.Sentenceω}
    {c : RelationalConfiguration L V} :
    c ∈ pcModelsOf g Θ ↔ @LHom.PCMem L L' g Θ V c.toStructure :=
  (@LHom.pcMem_iff L L' g Θ V c.toStructure).symm

/-- For `L_{ω₁ω}` sentences (`ι = ℕ`), `pcModelsOf g Θ` is the set of configurations whose decoded
`L`-structure satisfies `g.PCMem Θ`. -/
theorem pcModelsOf_eq_setOf_pcMem (g : L →ᴸ L') (Θ : L'.Sentenceω) :
    pcModelsOf (V := V) g Θ = {c | @LHom.PCMem L L' g Θ V c.toStructure} :=
  Set.ext fun _ ↦ mem_pcModelsOf_iff_pcMem

/-- **Reduct-image identity.** When both `L` and `L'` are relational, the coded projective model
class of `Θ` along `g` is the direct image of `modelsOf Θ` under `g.reductConfiguration`. -/
theorem reductConfiguration_image_modelsOf [L'.IsRelational] (g : L →ᴸ L')
    (Θ : L'.SentenceInf ι) :
    g.reductConfiguration '' modelsOf (V := V) Θ = pcModelsOf g Θ := by
  ext c
  rw [mem_image, mem_pcModelsOf_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [mem_modelsOf] at hd
    refine ⟨d.toStructure, ?_, hd⟩
    rw [g.toStructure_reductConfiguration]
    let _ : L'.Structure V := d.toStructure
    exact LHom.isExpansionOn_reduct g V
  · rintro ⟨S, hS, hΘ⟩
    refine ⟨@ofStructure L' V S, ?_, ?_⟩
    · rw [mem_modelsOf, toStructure_ofStructure]
      exact hΘ
    · ext a
      induction a using Atom.induction_atom with
      | h R x =>
        rw [g.eval_reductConfiguration, LHom.onAtom_atom, Bool.eq_iff_iff,
          ← toStructure_relMap, toStructure_ofStructure, ← toStructure_relMap]
        exact Iff.of_eq (@LHom.IsExpansionOn.map_onRelation L L' g V c.toStructure S hS _ R x)

private theorem mem_pcModelsOf_of_equiv (g : L →ᴸ L') (Θ : L'.SentenceInf ι)
    {c : RelationalConfiguration L V} {d : RelationalConfiguration L W}
    (e : @Language.Equiv L V W c.toStructure d.toStructure) (hc : c ∈ pcModelsOf g Θ) :
    d ∈ pcModelsOf g Θ := by
  rw [mem_pcModelsOf_iff] at hc ⊢
  obtain ⟨S, hS, hΘ⟩ := hc
  let _ : L.Structure V := c.toStructure
  let _ : L.Structure W := d.toStructure
  let _ : L'.Structure V := S
  let T : L'.Structure W := e.toEquiv.inducedStructure
  let _ : L'.Structure W := T
  refine ⟨T, ⟨fun {n} f _ ↦ isEmptyElim f, fun {n} R x ↦ ?_⟩, ?_⟩
  · change @Structure.RelMap L' V S n (g.onRelation R) (e.toEquiv.symm ∘ x) =
      @Structure.RelMap L W d.toStructure n R x
    rw [@LHom.IsExpansionOn.map_onRelation L L' g V c.toStructure S hS n R]
    exact propext (@Language.Equiv.map_rel L W V d.toStructure c.toStructure e.symm n R x)
  · exact (@StrongHomClass.realize_sentenceInf L' ι V W S T _ _ _
      e.toEquiv.inducedStructureEquiv Θ).mp hΘ

/-- Configurations on possibly different carriers in any universes whose decoded `L`-structures are
isomorphic belong to the same coded projective model classes. -/
theorem mem_pcModelsOf_iff_of_equiv (g : L →ᴸ L') (Θ : L'.SentenceInf ι)
    {c : RelationalConfiguration L V} {d : RelationalConfiguration L W}
    (e : @Language.Equiv L V W c.toStructure d.toStructure) :
    c ∈ pcModelsOf g Θ ↔ d ∈ pcModelsOf g Θ :=
  ⟨mem_pcModelsOf_of_equiv g Θ e,
    mem_pcModelsOf_of_equiv g Θ (@Language.Equiv.symm L V W c.toStructure d.toStructure e)⟩

/-- Coded projective model classes are isomorphism invariant on every carrier and for every
infinitary branching index `ι`. -/
theorem isomorphismInvariant_pcModelsOf (g : L →ᴸ L') (Θ : L'.SentenceInf ι) :
    IsomorphismInvariant (pcModelsOf (V := V) g Θ) := by
  rw [isomorphismInvariant_iff]
  intro c d hcd hc
  obtain ⟨e⟩ := isoSetoid_apply.mp hcd
  exact mem_pcModelsOf_of_equiv g Θ e hc

/-- Along the identity language map, the coded projective model class of `φ` is `modelsOf φ`. -/
@[simp]
theorem pcModelsOf_id (φ : L.SentenceInf ι) :
    pcModelsOf (V := V) (LHom.id L) φ = modelsOf φ := by
  ext c
  rw [mem_pcModelsOf_iff, mem_modelsOf]
  constructor
  · rintro ⟨S, hS, hφ⟩
    have htr := @LHom.realize_sentenceInf_onBoundedFormulaInf L L ι (LHom.id L) V
      c.toStructure S hS φ
    rw [LHom.id_onBoundedFormulaInf] at htr
    exact htr.mp hφ
  · intro hφ
    exact ⟨c.toStructure, @LHom.id_isExpansionOn L V c.toStructure, hφ⟩

/-- The false sentence defines the empty coded projective model class along every language map. -/
@[simp]
theorem pcModelsOf_bot (g : L →ᴸ L') :
    pcModelsOf (V := V) g (⊥ : L'.SentenceInf ι) = ∅ := by
  ext c
  simp [mem_pcModelsOf_iff]

/-- Along `LHom.sumInl`, the true sentence defines the full configuration space whenever `L₁`
admits at least one structure on `V` (in particular whenever `L₁` is relational or `V` is
nonempty). -/
@[simp]
theorem pcModelsOf_sumInl_top {L₁ : Language.{u₁, v₁}} [Nonempty (L₁.Structure V)] :
    pcModelsOf (V := V) (LHom.sumInl : L →ᴸ L.sum L₁) (⊤ : (L.sum L₁).SentenceInf ι) =
      Set.univ := by
  ext c
  simp only [mem_pcModelsOf_iff, mem_univ, iff_true]
  let _ : L.Structure V := c.toStructure
  let _ : L₁.Structure V := Classical.arbitrary (L₁.Structure V)
  refine ⟨sumStructure L L₁ V, inferInstance, ?_⟩
  simp [SentenceInf.realize_def, FormulaInf.realize_def]

/-- **Composition of coded projective classes.** When `L` and `L'` are relational, the coded
projective model class of `Θ` along `h.comp g` is the image of `pcModelsOf h Θ` under
`g.reductConfiguration`. -/
theorem pcModelsOf_comp [L'.IsRelational] (g : L →ᴸ L') (h : L' →ᴸ L'')
    (Θ : L''.SentenceInf ι) :
    pcModelsOf (V := V) (h.comp g) Θ = g.reductConfiguration '' pcModelsOf h Θ := by
  ext c
  rw [mem_pcModelsOf_iff, mem_image]
  constructor
  · rintro ⟨T, hT, hΘ⟩
    let _ : L.Structure V := c.toStructure
    let _ : L''.Structure V := T
    let S : L'.Structure V := h.reduct V
    have hS : @LHom.IsExpansionOn L L' g V c.toStructure S :=
      @LHom.isExpansionOn_reduct_of_comp L L' L'' h g V c.toStructure T hT
    refine ⟨@ofStructure L' V S, ?_, ?_⟩
    · rw [mem_pcModelsOf_iff, toStructure_ofStructure]
      exact ⟨T, LHom.isExpansionOn_reduct h V, hΘ⟩
    · ext a
      induction a using Atom.induction_atom with
      | h R x =>
        rw [g.eval_reductConfiguration, LHom.onAtom_atom, Bool.eq_iff_iff,
          ← toStructure_relMap, toStructure_ofStructure, ← toStructure_relMap]
        exact Iff.of_eq (@LHom.IsExpansionOn.map_onRelation L L' g V c.toStructure S hS _ R x)
  · rintro ⟨d, hd, rfl⟩
    rw [mem_pcModelsOf_iff] at hd
    obtain ⟨T, hT, hΘ⟩ := hd
    refine ⟨T, ?_, hΘ⟩
    rw [g.toStructure_reductConfiguration]
    let _ : L'.Structure V := d.toStructure
    let _ : L''.Structure V := T
    let _ : L.Structure V := g.reduct V
    have _ : g.IsExpansionOn V := LHom.isExpansionOn_reduct g V
    exact LHom.comp_isExpansionOn h g V

/-- If a configuration lies in the coded projective model class of `h.onBoundedFormulaInf Θ` along
`h.comp g`, then it lies in `pcModelsOf g Θ`, without requiring `L'` to be relational. -/
theorem pcModelsOf_comp_onBoundedFormulaInf_subset (g : L →ᴸ L') (h : L' →ᴸ L'')
    (Θ : L'.SentenceInf ι) :
    pcModelsOf (V := V) (h.comp g) (h.onBoundedFormulaInf Θ) ⊆ pcModelsOf g Θ := by
  intro c hc
  rw [mem_pcModelsOf_iff] at hc ⊢
  obtain ⟨T, hT, hΘ⟩ := hc
  let _ : L.Structure V := c.toStructure
  let _ : L''.Structure V := T
  let S : L'.Structure V := h.reduct V
  have _ : @LHom.IsExpansionOn L' L'' h V S T := LHom.isExpansionOn_reduct h V
  exact ⟨S, @LHom.isExpansionOn_reduct_of_comp L L' L'' h g V c.toStructure T hT,
    (@LHom.realize_sentenceInf_onBoundedFormulaInf L' L'' ι h V S T _ Θ).mp hΘ⟩

/-- **Binary intersection of coded `PC_{ω₁ω}` classes along `LHom.sumInl`.** Keeping the two
auxiliary vocabularies `L₁` and `L₂` disjoint inside `L.sum (L₁.sum L₂)` expresses the intersection
as a single coded projective model class. -/
theorem pcModelsOf_sumInl_inter {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (Θ₁ : (L.sum L₁).Sentenceω) (Θ₂ : (L.sum L₂).Sentenceω) :
    pcModelsOf (V := V) (LHom.sumInl : L →ᴸ L.sum L₁) Θ₁ ∩
        pcModelsOf (V := V) (LHom.sumInl : L →ᴸ L.sum L₂) Θ₂ =
      pcModelsOf (V := V) (LHom.sumInl : L →ᴸ L.sum (L₁.sum L₂))
        (((LHom.id L).sumMap LHom.sumInl).onBoundedFormulaInf Θ₁ ⊓
          ((LHom.id L).sumMap LHom.sumInr).onBoundedFormulaInf Θ₂) := by
  ext c
  simpa only [mem_inter_iff, mem_pcModelsOf_iff_pcMem] using
    (@LHom.pcMem_sumInl_inf_iff L V c.toStructure L₁ L₂ Θ₁ Θ₂).symm

/-- **Binary union of coded `PC_{ω₁ω}` classes along `LHom.sumInl` for relational auxiliary
languages.** Since relational vocabularies carry `(mk fun _ ↦ false).toStructure` on every carrier
`V` (including empty `V`), the union is unconditionally a single coded projective model class. -/
theorem pcModelsOf_sumInl_union {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [L₁.IsRelational] [L₂.IsRelational]
    (Θ₁ : (L.sum L₁).Sentenceω) (Θ₂ : (L.sum L₂).Sentenceω) :
    pcModelsOf (V := V) (LHom.sumInl : L →ᴸ L.sum L₁) Θ₁ ∪
        pcModelsOf (V := V) (LHom.sumInl : L →ᴸ L.sum L₂) Θ₂ =
      pcModelsOf (V := V) (LHom.sumInl : L →ᴸ L.sum (L₁.sum L₂))
        (((LHom.id L).sumMap LHom.sumInl).onBoundedFormulaInf Θ₁ ⊔
          ((LHom.id L).sumMap LHom.sumInr).onBoundedFormulaInf Θ₂) := by
  have _ : Nonempty (L₁.Structure V) := ⟨(mk fun _ ↦ false).toStructure⟩
  have _ : Nonempty (L₂.Structure V) := ⟨(mk fun _ ↦ false).toStructure⟩
  ext c
  simpa only [mem_union, mem_pcModelsOf_iff_pcMem] using
    (@LHom.pcMem_sumInl_sup_iff L V c.toStructure L₁ L₂ _ _ Θ₁ Θ₂).symm

/-- **Analyticity of coded projective model classes.** When `L` and `L'` are relational, `L'` has
countably many relation symbols of each arity, and both `ι` and `V` are countable, `pcModelsOf g Θ`
is an analytic subset of `RelationalConfiguration L V`. -/
theorem analyticSet_pcModelsOf [L'.IsRelational] [∀ n, Countable (L'.Relations n)]
    [Countable ι] [Countable V] (g : L →ᴸ L') (Θ : L'.SentenceInf ι) :
    AnalyticSet (pcModelsOf (V := V) g Θ) := by
  rw [← reductConfiguration_image_modelsOf g Θ]
  exact (measurableSet_modelsOf (V := V) Θ).analyticSet.image_of_continuous
    g.continuous_reductConfiguration

end ProjectiveModels

/-! ### Universal analytic coding vocabulary and Vaught–Makkai representation -/

/-- The universal countable relational auxiliary language for the Vaught–Makkai analytic
representation theorem: no function symbols, nullary relation symbols indexed by `ℕ × ℕ` (encoding
the graph of a Baire-space witness `α : ℕ → ℕ`), unary relation symbols indexed by `ℕ` (encoding a
bijection from an encoded countable carrier), and no relation symbols of arity `≥ 2`. -/
@[expose]
def analyticAuxLanguage : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 0 => ℕ × ℕ
    | 1 => ℕ
    | _ + 2 => PEmpty

/-- `analyticAuxLanguage` has no function symbols of any arity. -/
instance instIsRelationalAnalyticAuxLanguage : analyticAuxLanguage.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- `analyticAuxLanguage` has countably many relation symbols of each arity. -/
instance instCountableRelationsAnalyticAuxLanguage (n : ℕ) :
    Countable (analyticAuxLanguage.Relations n) :=
  match n with
  | 0 => inferInstanceAs (Countable (ℕ × ℕ))
  | 1 => inferInstanceAs (Countable ℕ)
  | _ + 2 => inferInstanceAs (Countable PEmpty)

section VaughtMakkai

private def baireCylinder (w : List ℕ) : Set (ℕ → ℕ) :=
  {α | ∀ i : Fin w.length, α i.val = w[i]}

private theorem eq_biUnion_baireCylinder_of_isOpen {U : Set (ℕ → ℕ)} (hU : IsOpen U) :
    U = ⋃ w ∈ {v : List ℕ | baireCylinder v ⊆ U}, baireCylinder w := by
  refine Subset.antisymm (fun α hα ↦ ?_) (iUnion₂_subset fun _ hw ↦ hw)
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hU α hα
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range I
  let w : List ℕ := List.ofFn fun i : Fin N ↦ α i.val
  have hwU : baireCylinder w ⊆ U := fun β hβ ↦ hpi fun i hiI ↦ by
    have hi : i < N := Finset.mem_range.mp (hN hiI)
    have hlen : i < w.length := by simpa [w] using hi
    have hβi : β i = α i := by simpa [w] using hβ ⟨i, hlen⟩
    rw [hβi]
    exact (hu i hiI).2
  exact mem_iUnion₂.mpr ⟨w, hwU, fun i ↦ by simp [w]⟩

private def auxRelP (L : Language.{u, v}) (i k : ℕ) : (L.sum analyticAuxLanguage).Relations 0 :=
  Sum.inr (i, k)

private def auxRelE {V : Type w} (L : Language.{u, v}) (encV : Encodable V) (v : V) :
    (L.sum analyticAuxLanguage).Relations 1 :=
  Sum.inr (@Encodable.encode V encV v)

private theorem realize_rel_auxRelP {L : Language.{u, v}} {M : Type w'}
    [S : (L.sum analyticAuxLanguage).Structure M] {m : ℕ} (i k : ℕ) (xs : Fin m → M) :
    (BoundedFormulaInf.rel (auxRelP L i k) Fin.elim0 :
        (L.sum analyticAuxLanguage).BoundedFormulaω Empty m).Realize Empty.elim xs ↔
      @Structure.RelMap _ M S 0 (auxRelP L i k) default := by
  rw [BoundedFormulaInf.realize_rel]
  exact Iff.of_eq (congrArg (@Structure.RelMap _ M S 0 (auxRelP L i k))
    (Subsingleton.elim _ default))

private def cylFormula (L : Language.{u, v}) (m : ℕ) (w : List ℕ) :
    (L.sum analyticAuxLanguage).BoundedFormulaω Empty m :=
  (List.ofFn fun i : Fin w.length ↦
    (BoundedFormulaInf.rel (auxRelP L i.val w[i]) Fin.elim0 :
      (L.sum analyticAuxLanguage).BoundedFormulaω Empty m)).foldr (· ⊓ ·) ⊤

private theorem realize_cylFormula {L : Language.{u, v}} {M : Type w'}
    [S : (L.sum analyticAuxLanguage).Structure M] {α : ℕ → ℕ}
    (hP : ∀ i k : ℕ, @Structure.RelMap _ M S 0 (auxRelP L i k) default ↔ α i = k)
    (m : ℕ) (w : List ℕ) (xs : Fin m → M) :
    (cylFormula L m w).Realize Empty.elim xs ↔ α ∈ baireCylinder w := by
  simp only [cylFormula, BoundedFormulaInf.realize_foldr_inf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, realize_rel_auxRelP, hP, baireCylinder, mem_ofPred_eq]

private noncomputable def openFormula (L : Language.{u, v}) (m : ℕ) (U : Set (ℕ → ℕ)) :
    (L.sum analyticAuxLanguage).BoundedFormulaω Empty m :=
  BoundedFormulaInf.iSupAlong
    (IndexCoding.ofEncodableWith (Encodable.ofCountable {w : List ℕ // baireCylinder w ⊆ U}))
    fun w ↦ cylFormula L m w.val

private theorem realize_openFormula {L : Language.{u, v}} {M : Type w'}
    [S : (L.sum analyticAuxLanguage).Structure M] {α : ℕ → ℕ}
    (hP : ∀ i k : ℕ, @Structure.RelMap _ M S 0 (auxRelP L i k) default ↔ α i = k)
    (m : ℕ) {U : Set (ℕ → ℕ)} (hU : IsOpen U) (xs : Fin m → M) :
    (openFormula L m U).Realize Empty.elim xs ↔ α ∈ U := by
  simp only [openFormula, BoundedFormulaInf.realize_iSupAlong, realize_cylFormula hP,
    Subtype.exists]
  conv_rhs => rw [eq_biUnion_baireCylinder_of_isOpen hU]
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]

private def baireGraphSentence (L : Language.{u, v}) : (L.sum analyticAuxLanguage).Sentenceω :=
  (.iInf fun i : ℕ ↦ .iSup fun k : ℕ ↦ .rel (auxRelP L i k) Fin.elim0) ⊓
    (.iInf fun i : ℕ ↦ .iInf fun k₁ : ℕ ↦ .iInf fun k₂ : ℕ ↦
      if k₁ = k₂ then ⊤ else
        ((BoundedFormulaInf.rel (auxRelP L i k₁) Fin.elim0) ⊓
          (BoundedFormulaInf.rel (auxRelP L i k₂) Fin.elim0)).not)

private theorem realize_baireGraphSentence_iff {L : Language.{u, v}} {M : Type w'}
    [S : (L.sum analyticAuxLanguage).Structure M] :
    SentenceInf.Realize (baireGraphSentence L) M ↔
      ∃ α : ℕ → ℕ, ∀ i k : ℕ,
        @Structure.RelMap _ M S 0 (auxRelP L i k) default ↔ α i = k := by
  simp only [baireGraphSentence, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_inf, BoundedFormulaInf.realize_iInf, BoundedFormulaInf.realize_iSup,
    realize_rel_auxRelP]
  constructor
  · rintro ⟨htot, huniq⟩
    choose α hα using htot
    refine ⟨α, fun i k ↦ ⟨fun hik ↦ ?_, fun h ↦ h ▸ hα i⟩⟩
    by_contra hne
    have hu := huniq i (α i) k
    simp only [hne, ↓reduceIte, BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_inf,
      realize_rel_auxRelP] at hu
    exact hu ⟨hα i, hik⟩
  · rintro ⟨α, hα⟩
    refine ⟨fun i ↦ ⟨α i, (hα i (α i)).mpr rfl⟩, fun i k₁ k₂ ↦ ?_⟩
    by_cases hkk : k₁ = k₂
    · simp [hkk]
    · simp only [hkk, ↓reduceIte, BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_inf,
        realize_rel_auxRelP, hα i k₁, hα i k₂]
      rintro ⟨rfl, rfl⟩
      exact hkk rfl

private noncomputable def carrierBijectionSentence {V : Type w} (L : Language.{u, v})
    (encV : Encodable V) : (L.sum analyticAuxLanguage).Sentenceω :=
  let codV : IndexCoding V ℕ := IndexCoding.ofEncodableWith encV
  let _ : Countable V := encV.countable
  let codNeV : IndexCoding {p : V × V // p.1 ≠ p.2} ℕ :=
    IndexCoding.ofEncodableWith (Encodable.ofCountable _)
  let θEx : (L.sum analyticAuxLanguage).Sentenceω :=
    BoundedFormulaInf.iInfAlong codV fun v : V ↦
      (BoundedFormulaInf.rel (auxRelE L encV v) (fun _ ↦ Term.var (Sum.inr 0))).ex
  let θUniq : (L.sum analyticAuxLanguage).Sentenceω :=
    BoundedFormulaInf.iInfAlong codV fun v : V ↦
      (((BoundedFormulaInf.rel (auxRelE L encV v) (fun _ ↦ Term.var (Sum.inr 0)) ⊓
          BoundedFormulaInf.rel (auxRelE L encV v) (fun _ ↦ Term.var (Sum.inr 1))).imp
            (.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))).all).all
  let θDisj : (L.sum analyticAuxLanguage).Sentenceω :=
    BoundedFormulaInf.iInfAlong codNeV fun p ↦
      ((BoundedFormulaInf.rel (auxRelE L encV p.val.1) (fun _ ↦ Term.var (Sum.inr 0)) ⊓
        BoundedFormulaInf.rel (auxRelE L encV p.val.2) (fun _ ↦ Term.var (Sum.inr 0))).not).all
  let θSurj : (L.sum analyticAuxLanguage).Sentenceω :=
    (BoundedFormulaInf.iSupAlong codV fun v : V ↦
      BoundedFormulaInf.rel (auxRelE L encV v) (fun _ ↦ Term.var (Sum.inr 0))).all
  (θEx ⊓ θUniq) ⊓ (θDisj ⊓ θSurj)

private theorem realize_carrierBijectionSentence_iff {V : Type w} {L : Language.{u, v}}
    (encV : Encodable V) {M : Type w'} [S : (L.sum analyticAuxLanguage).Structure M] :
    SentenceInf.Realize (carrierBijectionSentence L encV) M ↔
      ∃ e : V ≃ M, ∀ (v : V) (y : M),
        @Structure.RelMap _ M S 1 (auxRelE L encV v) (fun _ ↦ y) ↔ e v = y := by
  simp only [carrierBijectionSentence, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_iInfAlong, BoundedFormulaInf.realize_ex,
    BoundedFormulaInf.realize_all, BoundedFormulaInf.realize_imp, BoundedFormulaInf.realize_inf,
    BoundedFormulaInf.realize_not, BoundedFormulaInf.realize_iSupAlong,
    BoundedFormulaInf.realize_rel, BoundedFormulaInf.realize_equal, Term.realize_var,
    Sum.elim_inr, Subtype.forall, Prod.forall]
  have hsnoc0 : ∀ x : M, @Fin.snoc 0 (fun _ ↦ M) default x 0 = x := fun x ↦
    @Fin.snoc_last 0 (fun _ ↦ M) x default
  have hsnoc20 : ∀ x y : M,
      @Fin.snoc 1 (fun _ ↦ M) (@Fin.snoc 0 (fun _ ↦ M) default x) y 0 = x := fun x y ↦ by
    change @Fin.snoc 1 (fun _ ↦ M) (@Fin.snoc 0 (fun _ ↦ M) default x) y (Fin.castSucc 0) = x
    rw [@Fin.snoc_castSucc 1 (fun _ ↦ M), hsnoc0]
  have hsnoc21 : ∀ x y : M,
      @Fin.snoc 1 (fun _ ↦ M) (@Fin.snoc 0 (fun _ ↦ M) default x) y 1 = y := fun x y ↦
    @Fin.snoc_last 1 (fun _ ↦ M) y (@Fin.snoc 0 (fun _ ↦ M) default x)
  simp only [hsnoc0, hsnoc20, hsnoc21]
  constructor
  · rintro ⟨⟨hex, huniq⟩, ⟨hdisj, hsurj⟩⟩
    choose toFun hto using hex
    choose invFun hinv using hsurj
    have hleft : Function.LeftInverse invFun toFun := fun v ↦ by
      by_contra hne
      exact hdisj (invFun (toFun v)) v hne (toFun v) ⟨hinv (toFun v), hto v⟩
    have hright : Function.RightInverse invFun toFun := fun y ↦
      huniq (invFun y) (toFun (invFun y)) y ⟨hto (invFun y), hinv y⟩
    refine ⟨⟨toFun, invFun, hleft, hright⟩, fun v y ↦ ?_⟩
    exact ⟨fun hy ↦ huniq v (toFun v) y ⟨hto v, hy⟩, fun hy ↦ hy ▸ hto v⟩
  · rintro ⟨e, he⟩
    simp only [he]
    refine ⟨⟨fun v ↦ ⟨e v, rfl⟩, fun _ _ _ ⟨h₁, h₂⟩ ↦ h₁.symm.trans h₂⟩,
      ⟨fun v₁ v₂ hne y ⟨h₁, h₂⟩ ↦ hne (e.injective (h₁.trans h₂.symm)),
        fun y ↦ ⟨e.symm y, e.apply_symm_apply y⟩⟩⟩

private noncomputable def atomSyncSentence {V : Type w} (L : Language.{u, v})
    (encV : Encodable V) (f : (ℕ → ℕ) → RelationalConfiguration L V) {n : ℕ}
    (R : L.Relations n) (t : Fin n → V) : (L.sum analyticAuxLanguage).Sentenceω :=
  let matchTuple : (L.sum analyticAuxLanguage).BoundedFormulaω Empty n :=
    (List.ofFn fun j : Fin n ↦
      BoundedFormulaInf.rel (auxRelE L encV (t j))
        (fun _ ↦ Term.var (Sum.inr j))).foldr (· ⊓ ·) ⊤
  let openBranch : (L.sum analyticAuxLanguage).BoundedFormulaω Empty n :=
    openFormula L n {α | (f α).eval (atom R t) = true}
  let baseRel : (L.sum analyticAuxLanguage).BoundedFormulaω Empty n :=
    BoundedFormulaInf.rel ((LHom.sumInl : L →ᴸ L.sum analyticAuxLanguage).onRelation R)
      (fun j ↦ Term.var (Sum.inr j))
  (matchTuple.imp (openBranch.iff baseRel)).alls

private theorem realize_atomSyncSentence_iff {V : Type w} {L : Language.{u, v}}
    (encV : Encodable V) {f : (ℕ → ℕ) → RelationalConfiguration L V} (hf : Continuous f)
    {M : Type w'} [iM : L.Structure M] [S : (L.sum analyticAuxLanguage).Structure M]
    [hExp : (LHom.sumInl : L →ᴸ L.sum analyticAuxLanguage).IsExpansionOn M]
    {α : ℕ → ℕ}
    (hP : ∀ i k : ℕ, @Structure.RelMap _ M S 0 (auxRelP L i k) default ↔ α i = k)
    {e : V ≃ M}
    (hE : ∀ (v : V) (y : M), @Structure.RelMap _ M S 1 (auxRelE L encV v) (fun _ ↦ y) ↔ e v = y)
    {n : ℕ} (R : L.Relations n) (t : Fin n → V) :
    SentenceInf.Realize (atomSyncSentence L encV f R t) M ↔
      ((f α).eval (atom R t) = true ↔ @Structure.RelMap L M iM n R (e ∘ t)) := by
  have hOpen : IsOpen {β : ℕ → ℕ | (f β).eval (atom R t) = true} :=
    (isClopen_setOf_eval (atom R t) true).isOpen.preimage hf
  simp only [atomSyncSentence, SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_alls, BoundedFormulaInf.realize_imp, BoundedFormulaInf.realize_iff,
    BoundedFormulaInf.realize_foldr_inf, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, BoundedFormulaInf.realize_rel, Term.realize_var, Sum.elim_inr, hE,
    realize_openFormula hP n hOpen, mem_ofPred_eq]
  have hRel : ∀ xs : Fin n → M,
      @Structure.RelMap _ M S n
        ((LHom.sumInl : L →ᴸ L.sum analyticAuxLanguage).onRelation R) xs ↔
        @Structure.RelMap L M iM n R xs := fun xs ↦
    Iff.of_eq (@LHom.IsExpansionOn.map_onRelation L (L.sum analyticAuxLanguage) LHom.sumInl M iM S
      hExp n R xs)
  simp only [hRel]
  exact ⟨fun hall ↦ hall (e ∘ t) fun _ ↦ rfl, fun hiff xs hxs ↦ by
    have hxeq : xs = e ∘ t := funext fun j ↦ (hxs j).symm
    rwa [hxeq]⟩

@[instance_reducible]
private def mkAnalyticAuxStructure {V : Type w} (encV : Encodable V) (M : Type w')
    (e : V ≃ M) (α : ℕ → ℕ) : analyticAuxLanguage.Structure M where
  funMap f := PEmpty.elim f
  RelMap {n} :=
    match n with
    | 0 => fun p _ ↦ α p.1 = p.2
    | 1 => fun k xs ↦ ∃ v : V, @Encodable.encode V encV v = k ∧ e v = xs 0
    | _ + 2 => fun R ↦ PEmpty.elim R

private noncomputable def analyticRangeSentence {V : Type w} (L : Language.{u, v})
    [∀ n, Countable (L.Relations n)] (encV : Encodable V)
    (f : (ℕ → ℕ) → RelationalConfiguration L V) : (L.sum analyticAuxLanguage).Sentenceω :=
  let _ : Countable V := encV.countable
  (baireGraphSentence L ⊓ carrierBijectionSentence L encV) ⊓
    .iInf fun n : ℕ ↦
      let codPair : IndexCoding (L.Relations n × (Fin n → V)) ℕ :=
        IndexCoding.ofEncodableWith (Encodable.ofCountable _)
      BoundedFormulaInf.iInfAlong codPair fun p ↦ atomSyncSentence L encV f p.1 p.2

private theorem pcMem_analyticRangeSentence_iff {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] {V : Type w} (encV : Encodable V)
    {f : (ℕ → ℕ) → RelationalConfiguration L V} (hf : Continuous f)
    (M : Type w') [iM : L.Structure M] :
    (LHom.sumInl : L →ᴸ L.sum analyticAuxLanguage).PCMem (analyticRangeSentence L encV f) M ↔
      ∃ α : ℕ → ℕ, Nonempty (@Language.Equiv L V M (f α).toStructure iM) := by
  let _ : Countable V := encV.countable
  rw [LHom.pcMem_iff]
  constructor
  · rintro ⟨S, hExp, hReal⟩
    let _ : (L.sum analyticAuxLanguage).Structure M := S
    rw [analyticRangeSentence] at hReal
    obtain ⟨hLeft, hAtoms⟩ := SentenceInf.realize_inf.mp hReal
    obtain ⟨hBaire, hBij⟩ := SentenceInf.realize_inf.mp hLeft
    obtain ⟨α, hP⟩ := (@realize_baireGraphSentence_iff L M S).mp hBaire
    obtain ⟨e, hE⟩ := (@realize_carrierBijectionSentence_iff V L encV M S).mp hBij
    simp only [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_iInf,
      BoundedFormulaInf.realize_iInfAlong, Prod.forall] at hAtoms
    let _ : L.Structure V := (f α).toStructure
    refine ⟨α, ⟨{ toEquiv := e, map_fun' := fun f _ ↦ isEmptyElim f, map_rel' := ?_ }⟩⟩
    intro n R t
    have ha' : SentenceInf.Realize (atomSyncSentence L encV f R t) M := by
      simpa only [SentenceInf.realize_def, FormulaInf.realize_def] using hAtoms n R t
    have ha := (@realize_atomSyncSentence_iff V L encV f hf M iM S hExp α hP e hE n R t).mp ha'
    simpa only [Equiv.toFun_as_coe, toStructure_relMap] using ha.symm
  · rintro ⟨α, ⟨e₀⟩⟩
    let e : V ≃ M := @Language.Equiv.toEquiv L V M (f α).toStructure iM e₀
    let S₂ : analyticAuxLanguage.Structure M := mkAnalyticAuxStructure encV M e α
    let _ : analyticAuxLanguage.Structure M := S₂
    let S : (L.sum analyticAuxLanguage).Structure M := sumStructure L analyticAuxLanguage M
    let _ : (L.sum analyticAuxLanguage).Structure M := S
    have hExp : (LHom.sumInl : L →ᴸ L.sum analyticAuxLanguage).IsExpansionOn M := inferInstance
    have hP : ∀ i k : ℕ, @Structure.RelMap _ M S 0 (auxRelP L i k) default ↔ α i = k :=
      fun _ _ ↦ Iff.rfl
    have hE : ∀ (v : V) (y : M),
        @Structure.RelMap _ M S 1 (auxRelE L encV v) (fun _ ↦ y) ↔ e v = y := fun v y ↦ by
      change (∃ v' : V, @Encodable.encode V encV v' = @Encodable.encode V encV v ∧ e v' = y) ↔
        e v = y
      exact ⟨fun ⟨v', hv', hy⟩ ↦ (@Encodable.encode_injective V encV _ _ hv') ▸ hy,
        fun hy ↦ ⟨v, rfl, hy⟩⟩
    refine ⟨S, hExp, ?_⟩
    rw [analyticRangeSentence, SentenceInf.realize_inf, SentenceInf.realize_inf]
    refine ⟨⟨(@realize_baireGraphSentence_iff L M S).mpr ⟨α, hP⟩,
      (@realize_carrierBijectionSentence_iff V L encV M S).mpr ⟨e, hE⟩⟩, ?_⟩
    simp only [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_iInf,
      BoundedFormulaInf.realize_iInfAlong, Prod.forall]
    intro n R t
    rw [← FormulaInf.realize_def, ← SentenceInf.realize_def]
    apply (@realize_atomSyncSentence_iff V L encV f hf M iM S hExp α hP e hE n R t).mpr
    rw [← toStructure_relMap]
    exact (@Language.Equiv.map_rel L V M (f α).toStructure iM e₀ n R t).symm

private theorem exists_baire_continuous_range {L : Language.{u, v}} {V : Type w}
    {A : Set (RelationalConfiguration L V)} (hA : AnalyticSet A) (hne : A.Nonempty) :
    ∃ f : (ℕ → ℕ) → RelationalConfiguration L V, Continuous f ∧ range f = A := by
  obtain ⟨γ, tγ, pγ, g₀, hg₀, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hA
  obtain ⟨_, ⟨y₀, rfl⟩⟩ := hne
  have _ : Nonempty γ := ⟨y₀⟩
  obtain ⟨p, hp_cont, hp_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective γ
  exact ⟨g₀ ∘ p, hg₀.comp hp_cont, hp_surj.range_comp g₀⟩

/-- **Vaught–Makkai representing sentence.** Given a language `L` with countably many relation
symbols of each arity, a countable carrier `V`, and an analytic set
`A : Set (RelationalConfiguration L V)`, `analyticAuxSentence hA` is an `L_{ω₁ω}` sentence in
`L.sum analyticAuxLanguage` whose projective class, when `L` is relational, consists across all
universes of the `L`-structures isomorphic to `c.toStructure` for some `c ∈ A`. -/
noncomputable def analyticAuxSentence {L : Language.{u, v}}
    [∀ n, Countable (L.Relations n)] {V : Type w} [Countable V]
    {A : Set (RelationalConfiguration L V)} (hA : AnalyticSet A) :
    (L.sum analyticAuxLanguage).Sentenceω := by
  classical
  exact if hne : A.Nonempty then
    analyticRangeSentence L (Encodable.ofCountable V)
      (exists_baire_continuous_range hA hne).choose
  else
    ⊥

/-- **Universe-polymorphic specification of `analyticAuxSentence`.** For every universe `w'` and
every `L`-structure `M : Type w'`, `M` lies in the projective class of `analyticAuxSentence hA`
along `LHom.sumInl` if and only if `M` is `L`-isomorphic to `c.toStructure` for some `c ∈ A`. -/
theorem pcMem_analyticAuxSentence_iff {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] {V : Type w} [Countable V]
    {A : Set (RelationalConfiguration L V)} (hA : AnalyticSet A)
    (M : Type w') [iM : L.Structure M] :
    (LHom.sumInl : L →ᴸ L.sum analyticAuxLanguage).PCMem (analyticAuxSentence hA) M ↔
      ∃ c ∈ A, Nonempty (@Language.Equiv L V M c.toStructure iM) := by
  classical
  by_cases hne : A.Nonempty
  · set f := (exists_baire_continuous_range hA hne).choose
    have hf : Continuous f := (exists_baire_continuous_range hA hne).choose_spec.1
    have hrange : range f = A := (exists_baire_continuous_range hA hne).choose_spec.2
    have hdef : analyticAuxSentence hA =
        analyticRangeSentence L (Encodable.ofCountable V) f := by
      simp [analyticAuxSentence, hne, f]
    rw [hdef, pcMem_analyticRangeSentence_iff (Encodable.ofCountable V) hf M]
    constructor
    · rintro ⟨α, hIso⟩
      exact ⟨f α, hrange ▸ mem_range_self α, hIso⟩
    · rintro ⟨c, hc, hIso⟩
      rw [← hrange] at hc
      obtain ⟨α, rfl⟩ := hc
      exact ⟨α, hIso⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    have hdef : analyticAuxSentence hA = ⊥ := by simp [analyticAuxSentence, hne]
    rw [hdef, hne, LHom.pcMem_iff]
    simp

/-- **Vaught–Makkai analytic representation theorem.** Over a countable relational language `L` and
any countable carrier `V`, every analytic set `A : Set (RelationalConfiguration L V)` admits an
`L_{ω₁ω}` sentence `Θ` over `L.sum analyticAuxLanguage` whose projective class along `LHom.sumInl`
consists, in any universe `w'`, of those `L`-structures `M : Type w'` isomorphic to `c.toStructure`
for some `c ∈ A`. -/
theorem exists_analyticAuxSentence_pcMem_iff {L : Language.{u, v}} [L.IsRelational]
    [∀ n, Countable (L.Relations n)] {V : Type w} [Countable V]
    {A : Set (RelationalConfiguration L V)} (hA : AnalyticSet A) :
    ∃ Θ : (L.sum analyticAuxLanguage).Sentenceω, ∀ (M : Type w') [iM : L.Structure M],
      (LHom.sumInl : L →ᴸ L.sum analyticAuxLanguage).PCMem Θ M ↔
        ∃ c ∈ A, Nonempty (@Language.Equiv L V M c.toStructure iM) :=
  ⟨analyticAuxSentence hA, fun M _ ↦ pcMem_analyticAuxSentence_iff hA M⟩

end VaughtMakkai

/-! ### Orbit saturation, Vaught–Makkai equivalence, and graph witnesses -/

section Corollaries

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]
  {V : Type w} [Countable V]

/-- On the carrier `V` itself, the coded projective model class of `analyticAuxSentence hA` along
`LHom.sumInl` equals the logic-action orbit saturation `⋃ σ : Equiv.Perm V, σ • A`. -/
theorem pcModelsOf_analyticAuxSentence {A : Set (RelationalConfiguration L V)}
    (hA : AnalyticSet A) :
    pcModelsOf (V := V) LHom.sumInl (analyticAuxSentence hA) =
      ⋃ σ : Equiv.Perm V, σ • A := by
  ext d
  rw [mem_pcModelsOf_iff_pcMem, @pcMem_analyticAuxSentence_iff L _ _ V _ A hA V d.toStructure]
  simp only [← isoSetoid_apply, isoSetoid_iff_exists_perm_smul_eq, mem_iUnion, mem_smul_set]
  exact ⟨fun ⟨c, hc, σ, hσ⟩ ↦ ⟨σ, c, hc, hσ⟩, fun ⟨σ, c, hc, hσ⟩ ↦ ⟨c, hc, σ, hσ⟩⟩

/-- Every analytic set of relational configurations on a countable carrier has its logic-action
saturation represented as `pcModelsOf LHom.sumInl Θ` for some `Θ` over
`L.sum analyticAuxLanguage`. -/
theorem exists_analyticAuxSentence_pcModelsOf_eq_iUnion_smul
    {A : Set (RelationalConfiguration L V)} (hA : AnalyticSet A) :
    ∃ Θ : (L.sum analyticAuxLanguage).Sentenceω,
      pcModelsOf (V := V) LHom.sumInl Θ = ⋃ σ : Equiv.Perm V, σ • A :=
  ⟨analyticAuxSentence hA, pcModelsOf_analyticAuxSentence hA⟩

/-- Every isomorphism-invariant analytic set of relational configurations on a countable carrier is
represented directly as `pcModelsOf LHom.sumInl Θ` for some `Θ` over
`L.sum analyticAuxLanguage`. -/
theorem exists_analyticAuxSentence_pcModelsOf_eq_of_isomorphismInvariant
    {A : Set (RelationalConfiguration L V)} (hA : AnalyticSet A)
    (hinv : IsomorphismInvariant A) :
    ∃ Θ : (L.sum analyticAuxLanguage).Sentenceω,
      A = pcModelsOf (V := V) LHom.sumInl Θ := by
  refine ⟨analyticAuxSentence hA, ?_⟩
  rw [pcModelsOf_analyticAuxSentence hA, ← preimage_image_quotientMk_eq_iUnion_smul,
    isomorphismInvariant_iff_preimage_image_quotientMk.mp hinv]

/-- **Vaught–Makkai equivalence (universal auxiliary language form).** Over a countable relational
language `L` and a countable carrier `V`, a set `A : Set (RelationalConfiguration L V)` is
isomorphism invariant and analytic if and only if `A = pcModelsOf LHom.sumInl Θ` for some `L_{ω₁ω}`
sentence `Θ` over `L.sum analyticAuxLanguage`. -/
theorem isomorphismInvariant_and_analyticSet_iff_exists_analyticAuxSentence
    {A : Set (RelationalConfiguration L V)} :
    IsomorphismInvariant A ∧ AnalyticSet A ↔
      ∃ Θ : (L.sum analyticAuxLanguage).Sentenceω, A = pcModelsOf LHom.sumInl Θ := by
  constructor
  · rintro ⟨hinv, hA⟩
    exact exists_analyticAuxSentence_pcModelsOf_eq_of_isomorphismInvariant hA hinv
  · rintro ⟨Θ, rfl⟩
    have _ : ∀ n, Countable ((L.sum analyticAuxLanguage).Relations n) :=
      fun n ↦ inferInstanceAs (Countable (L.Relations n ⊕ analyticAuxLanguage.Relations n))
    exact ⟨isomorphismInvariant_pcModelsOf LHom.sumInl Θ,
      analyticSet_pcModelsOf LHom.sumInl Θ⟩

/-- **Vaught–Makkai equivalence (existential countable relational vocabulary form).** Over a
countable relational language `L` and a countable carrier `V`, `A` is isomorphism invariant and
analytic if and only if `A = pcModelsOf LHom.sumInl Θ` for some countable relational language
`L' : Language.{0, 0}` and some `Θ : (L.sum L').Sentenceω`. -/
theorem isomorphismInvariant_and_analyticSet_iff_exists_pcModelsOf
    {A : Set (RelationalConfiguration L V)} :
    IsomorphismInvariant A ∧ AnalyticSet A ↔
      ∃ L' : Language.{0, 0}, L'.IsRelational ∧ (∀ n, Countable (L'.Relations n)) ∧
        ∃ Θ : (L.sum L').Sentenceω, A = pcModelsOf LHom.sumInl Θ := by
  rw [isomorphismInvariant_and_analyticSet_iff_exists_analyticAuxSentence]
  constructor
  · rintro ⟨Θ, hΘ⟩
    exact ⟨analyticAuxLanguage, inferInstance, inferInstance, Θ, hΘ⟩
  · rintro ⟨L', hrel, hcnt, Θ, rfl⟩
    have _ : L'.IsRelational := hrel
    have _ : ∀ n, Countable (L'.Relations n) := hcnt
    have _ : ∀ n, Countable ((L.sum L').Relations n) :=
      fun n ↦ inferInstanceAs (Countable (L.Relations n ⊕ L'.Relations n))
    exact isomorphismInvariant_and_analyticSet_iff_exists_analyticAuxSentence.mp
      ⟨isomorphismInvariant_pcModelsOf LHom.sumInl Θ, analyticSet_pcModelsOf LHom.sumInl Θ⟩

/-- **Vaught–Makkai equivalence (general countable relational expansion morphism form).** Over a
countable relational language `L` and a countable carrier `V`, `A` is isomorphism invariant and
analytic if and only if `A = pcModelsOf g Θ` for some relational language `L' : Language.{u, v}`
with countably many relation symbols of each arity, some language homomorphism `g : L →ᴸ L'`, and
some `Θ : L'.Sentenceω`. -/
theorem isomorphismInvariant_and_analyticSet_iff_exists_lhom_pcModelsOf
    {A : Set (RelationalConfiguration L V)} :
    IsomorphismInvariant A ∧ AnalyticSet A ↔
      ∃ L' : Language.{u, v}, L'.IsRelational ∧ (∀ n, Countable (L'.Relations n)) ∧
        ∃ (g : L →ᴸ L') (Θ : L'.Sentenceω), A = pcModelsOf g Θ := by
  rw [isomorphismInvariant_and_analyticSet_iff_exists_analyticAuxSentence]
  constructor
  · rintro ⟨Θ, hΘ⟩
    have hcnt : ∀ n, Countable ((L.sum analyticAuxLanguage).Relations n) :=
      fun n ↦ inferInstanceAs (Countable (L.Relations n ⊕ analyticAuxLanguage.Relations n))
    exact ⟨L.sum analyticAuxLanguage, inferInstance, hcnt, LHom.sumInl, Θ, hΘ⟩
  · rintro ⟨L', hrel, hcnt, g, Θ, rfl⟩
    have _ : L'.IsRelational := hrel
    have _ : ∀ n, Countable (L'.Relations n) := hcnt
    exact isomorphismInvariant_and_analyticSet_iff_exists_analyticAuxSentence.mp
      ⟨isomorphismInvariant_pcModelsOf g Θ, analyticSet_pcModelsOf g Θ⟩

end Corollaries

/-! ### Non-vacuity and non-tautology witnesses over `FirstOrder.Language.graph` -/

section GraphWitnesses

/-- The set of symmetric irreflexive graph configurations on any vertex type `U` is isomorphism
invariant. -/
theorem isomorphismInvariant_setOf_isSimpleGraph {U : Type w} :
    IsomorphismInvariant {c : RelationalConfiguration Language.graph U | IsSimpleGraph c} := by
  rw [isomorphismInvariant_iff]
  intro c d hcd hc
  obtain ⟨σ, rfl⟩ := isoSetoid_iff_exists_perm_smul_eq.mp hcd
  rw [mem_ofPred_eq] at hc ⊢
  rw [perm_smul_def]
  exact hc.restrict _

/-- On any countable vertex type `U`, the set of simple-graph configurations is analytic. -/
theorem analyticSet_setOf_isSimpleGraph {U : Type w} [Countable U] :
    AnalyticSet {c : RelationalConfiguration Language.graph U | IsSimpleGraph c} :=
  measurableSet_setOf_isSimpleGraph.analyticSet

/-- **Positive nontrivial Vaught–Makkai witness.** On any nontrivial countable vertex type `U` (such
as `Fin 2` or `ℕ`), the class of simple graphs is a nonempty proper subset of
`RelationalConfiguration Language.graph U` realized as `pcModelsOf LHom.sumInl Θ`. -/
theorem exists_nontrivial_pcModelsOf_graph (U : Type w) [Nontrivial U] [Countable U] :
    ∃ Θ : (Language.graph.sum analyticAuxLanguage).Sentenceω,
      (pcModelsOf (V := U) LHom.sumInl Θ).Nonempty ∧
        pcModelsOf (V := U) LHom.sumInl Θ ≠ Set.univ ∧
        {c : RelationalConfiguration Language.graph U | IsSimpleGraph c} =
          pcModelsOf (V := U) LHom.sumInl Θ := by
  obtain ⟨Θ, hΘ⟩ := exists_analyticAuxSentence_pcModelsOf_eq_of_isomorphismInvariant
    (analyticSet_setOf_isSimpleGraph (U := U)) isomorphismInvariant_setOf_isSimpleGraph
  refine ⟨Θ, ?_, ?_, hΘ⟩
  · rw [← hΘ]
    exact ⟨(⊤ : SimpleGraph U).toRelationalConfiguration,
      SimpleGraph.isSimpleGraph_toRelationalConfiguration ⊤⟩
  · rw [← hΘ]
    intro huniv
    obtain ⟨u, -⟩ := exists_pair_ne U
    have hall : mk (fun _ ↦ true) ∈
        {c : RelationalConfiguration Language.graph U | IsSimpleGraph c} := by
      rw [huniv]
      exact mem_univ _
    have hloop := (isSimpleGraph_iff.mp hall).2 u
    simp at hloop

/-- Concrete positive witness on the countably infinite carrier `ℕ`. -/
theorem exists_nontrivial_pcModelsOf_graph_nat :
    ∃ Θ : (Language.graph.sum analyticAuxLanguage).Sentenceω,
      (pcModelsOf (V := ℕ) LHom.sumInl Θ).Nonempty ∧
        pcModelsOf (V := ℕ) LHom.sumInl Θ ≠ Set.univ ∧
        {c : RelationalConfiguration Language.graph ℕ | IsSimpleGraph c} =
          pcModelsOf (V := ℕ) LHom.sumInl Θ :=
  exists_nontrivial_pcModelsOf_graph ℕ

/-- Concrete positive witness on the finite nontrivial carrier `Fin 2`. -/
theorem exists_nontrivial_pcModelsOf_graph_fin_two :
    ∃ Θ : (Language.graph.sum analyticAuxLanguage).Sentenceω,
      (pcModelsOf (V := Fin 2) LHom.sumInl Θ).Nonempty ∧
        pcModelsOf (V := Fin 2) LHom.sumInl Θ ≠ Set.univ ∧
        {c : RelationalConfiguration Language.graph (Fin 2) | IsSimpleGraph c} =
          pcModelsOf (V := Fin 2) LHom.sumInl Θ :=
  exists_nontrivial_pcModelsOf_graph (Fin 2)

/-- The directed-edge clopen cylinder `{c | c.eval (adjAtom 0 1) = true}` on `Fin 2` is analytic. -/
theorem analyticSet_setOf_eval_adjAtom_zero_one :
    AnalyticSet
      {c : RelationalConfiguration Language.graph (Fin 2) | c.eval (adjAtom 0 1) = true} :=
  (isClopen_setOf_eval (adjAtom (0 : Fin 2) 1) true).isClosed.measurableSet.analyticSet

/-- The directed-edge clopen cylinder `{c | c.eval (adjAtom 0 1) = true}` on `Fin 2` is not
isomorphism invariant, since swapping `0` and `1` sends the single directed edge `0 → 1` outside the
cylinder. -/
theorem not_isomorphismInvariant_setOf_eval_adjAtom_zero_one :
    ¬ IsomorphismInvariant
      {c : RelationalConfiguration Language.graph (Fin 2) | c.eval (adjAtom 0 1) = true} := by
  intro hinv
  let c₀ : RelationalConfiguration Language.graph (Fin 2) :=
    adjArrayEquiv.symm fun p ↦ p.1 == 0 && p.2 == 1
  have hc₀ : c₀ ∈ {c : RelationalConfiguration Language.graph (Fin 2) |
      c.eval (adjAtom 0 1) = true} := by
    simp [c₀]
  have hswap := (hinv.mem_iff (isoSetoid_perm_smul (Equiv.swap (0 : Fin 2) 1) c₀)).mp hc₀
  simp [c₀] at hswap

/-- **Negative witness on `Fin 2`.** Although `{c | c.eval (adjAtom 0 1) = true}` is clopen and
analytic in `RelationalConfiguration Language.graph (Fin 2)`, it is not equal to `pcModelsOf g Θ`
for any expansion language `L'`, branching type `ι`, language homomorphism `g`, and sentence `Θ`. -/
theorem ne_pcModelsOf_setOf_eval_adjAtom_zero_one {L' : Language.{u', v'}} {ι : Type uι}
    (g : Language.graph →ᴸ L') (Θ : L'.SentenceInf ι) :
    {c : RelationalConfiguration Language.graph (Fin 2) | c.eval (adjAtom 0 1) = true} ≠
      pcModelsOf g Θ := by
  intro heq
  apply not_isomorphismInvariant_setOf_eval_adjAtom_zero_one
  rw [heq]
  exact isomorphismInvariant_pcModelsOf g Θ

/-- **Negative witness on `ℕ`.** The clopen analytic cylinder `{c | c.eval (adjAtom 0 1) = true}` on
`ℕ` is not isomorphism invariant and hence equals no coded projective model class `pcModelsOf g Θ`
for any expansion language `L'`, branching type `ι`, language homomorphism `g`, and sentence `Θ`. -/
theorem ne_pcModelsOf_setOf_eval_adjAtom_zero_one_nat {L' : Language.{u', v'}} {ι : Type uι}
    (g : Language.graph →ᴸ L') (Θ : L'.SentenceInf ι) :
    {c : RelationalConfiguration Language.graph ℕ | c.eval (adjAtom 0 1) = true} ≠
      pcModelsOf g Θ := by
  intro heq
  have hinv : IsomorphismInvariant
      {c : RelationalConfiguration Language.graph ℕ | c.eval (adjAtom 0 1) = true} := by
    rw [heq]
    exact isomorphismInvariant_pcModelsOf g Θ
  let c₀ : RelationalConfiguration Language.graph ℕ :=
    adjArrayEquiv.symm fun p ↦ p.1 == 0 && p.2 == 1
  have hc₀ : c₀ ∈ {c : RelationalConfiguration Language.graph ℕ |
      c.eval (adjAtom 0 1) = true} := by
    simp [c₀]
  have hswap := (hinv.mem_iff (isoSetoid_perm_smul (Equiv.swap (0 : ℕ) 1) c₀)).mp hc₀
  simp [c₀] at hswap

end GraphWitnesses

end PaperLib.RelationalConfiguration
