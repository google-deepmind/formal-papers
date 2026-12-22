module

public import PaperLib.SetTheory.AntiFoundation.GraphPictures

/-!
# Classical Anti-Foundation Axioms, Root Extensions, and Maximum Bisimulation

This module develops semantic and internal graph relations, regularity, bisimulations,
parameterized anti-foundation axioms $\mathrm{AFA}^\sim$, syntactic sentence/formula combinators
for formula-defined graph relations, and the anti-foundation axioms of Boffa, Forti–Honsell, and
Aczel inside any model `(V : Type u) [Language.set.Structure V]` of `zfcMinusTheory`:

1. **Semantic graph relations and parameterized $\mathrm{AFA}^\sim$**: `IsGraphRel`,
   `IsRegularGraphRel`, `IsGraphSimExt`, `IsQuasiSimExt`, `IsAFASim₁`, `IsAFASim₂`, `IsAFASim`,
   `isNormalAFA_of_isAFASim`, and `IsBisimGraphRel`.
2. **Internal set-level relations on sets of APGs**: `IsRegularRelOn`, `IsBisimRelOn`,
   `IsRelSimExtOn`, and their universe-free `BoundedFormula` and `UniformFODef` combinators.
3. **Syntactic combinators for formula-defined graph relations**: `semGraphRel`,
   `BoundedFormula.isGraphSimExtB`, `BoundedFormula.isQuasiSimExtB`, `isGraphRelSentence`,
   `isRegularGraphRelSentence`, `isBisimGraphRelSentence`, `afaSim1Sentence`, `afaSim2Sentence`,
   and `afaSimSentence`.
4. **Classical anti-foundation axioms and canonical bisimulations**: `BA1`, `FAFA`, root
   extensions `rootExt` ($G^*$) and `starIso` ($\cong^*$), and the maximum bisimulation `maxBisim`
   ($\equiv_{\mathrm{M}}$) and `AFA`.

## Main declarations

* `FirstOrder.Language.IsGraphRel`, `IsRegularGraphRel`, `IsGraphSimExt`, `IsQuasiSimExt`,
  `IsAFASim₁`, `IsAFASim₂`, `IsAFASim`, `IsBisimGraphRel`.
* `FirstOrder.Language.IsRegularRelOn`, `IsBisimRelOn`, `IsRelSimExtOn`.
* `FirstOrder.Language.semGraphRel`, `isGraphRelSentence`, `isRegularGraphRelSentence`,
  `isBisimGraphRelSentence`, `afaSim1Sentence`, `afaSim2Sentence`, `afaSimSentence`.
* `FirstOrder.Language.BA1`, `ba1Sentence`, `FAFA`, `fafaSentence`.
* `FirstOrder.Language.rootExt`, `starIso`, `maxBisim`, `AFA`, `afaSentence`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 1. Semantic graph relations, regularity, bisimulations, and $\mathrm{AFA}^\sim$ -/

section SemanticGraphRels

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- A binary relation `sim` on `V` is a *graph relation* if it relates only accessible pointed
graphs in `V`. -/
def IsGraphRel (sim : V → V → Prop) : Prop :=
  ∀ g g' : V, sim g g' → IsAPG hV g ∧ IsAPG hV g'

@[simp]
theorem isGraphRel_iff {sim : V → V → Prop} :
    IsGraphRel hV sim ↔ ∀ g g' : V, sim g g' → IsAPG hV g ∧ IsAPG hV g' := Iff.rfl

theorem IsGraphRel.isAPG_left {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g g' : V}
    (h : IsGraphRel hV sim) (hgg' : sim g g') : IsAPG hV g := (h g g' hgg').1

theorem IsGraphRel.isAPG_right {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g g' : V}
    (h : IsGraphRel hV sim) (hgg' : sim g g') : IsAPG hV g' := (h g g' hgg').2

/-- A binary relation `sim` on `V` is a *regular graph relation* if it is an equivalence relation
on APGs that contains both `approxRel hV` ($\approx$) and `IsGraphIso hV` ($\cong$). -/
def IsRegularGraphRel (sim : V → V → Prop) : Prop :=
  IsGraphRel hV sim ∧
    (∀ g : V, IsAPG hV g → sim g g) ∧
    (∀ g g' : V, sim g g' → sim g' g) ∧
    (∀ g₁ g₂ g₃ : V, sim g₁ g₂ → sim g₂ g₃ → sim g₁ g₃) ∧
    (∀ g g' : V, approxRel hV g g' → sim g g') ∧
    (∀ g g' : V, IsGraphIso hV g g' → sim g g')

@[simp]
theorem isRegularGraphRel_iff {sim : V → V → Prop} :
    IsRegularGraphRel hV sim ↔
      IsGraphRel hV sim ∧
        (∀ g : V, IsAPG hV g → sim g g) ∧
        (∀ g g' : V, sim g g' → sim g' g) ∧
        (∀ g₁ g₂ g₃ : V, sim g₁ g₂ → sim g₂ g₃ → sim g₁ g₃) ∧
        (∀ g g' : V, approxRel hV g g' → sim g g') ∧
        (∀ g g' : V, IsGraphIso hV g g' → sim g g') := Iff.rfl

theorem IsRegularGraphRel.isGraphRel {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop}
    (h : IsRegularGraphRel hV sim) : IsGraphRel hV sim := h.1

theorem IsRegularGraphRel.refl {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g : V}
    (h : IsRegularGraphRel hV sim) (hg : IsAPG hV g) : sim g g := h.2.1 g hg

theorem IsRegularGraphRel.symm {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g g' : V}
    (h : IsRegularGraphRel hV sim) (hgg' : sim g g') : sim g' g := h.2.2.1 g g' hgg'

theorem IsRegularGraphRel.trans {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g₁ g₂ g₃ : V}
    (h : IsRegularGraphRel hV sim) (h₁₂ : sim g₁ g₂) (h₂₃ : sim g₂ g₃) : sim g₁ g₃ :=
  h.2.2.2.1 g₁ g₂ g₃ h₁₂ h₂₃

theorem IsRegularGraphRel.of_approxRel {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g g' : V}
    (h : IsRegularGraphRel hV sim) (hap : approxRel hV g g') : sim g g' := h.2.2.2.2.1 g g' hap

theorem IsRegularGraphRel.of_isGraphIso {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g g' : V}
    (h : IsRegularGraphRel hV sim) (hiso : IsGraphIso hV g g') : sim g g' := h.2.2.2.2.2 g g' hiso

/-- An APG `g` is *`sim`-extensional* if distinct vertices of `g` have `sim`-inequivalent
descendant subgraphs. -/
def IsGraphSimExt (sim : V → V → Prop) (g : V) : Prop :=
  IsAPG hV g ∧
    ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₂ ∈ₛ graphVert hV g →
      sim (descSubgraph hV g a₁) (descSubgraph hV g a₂) → a₁ = a₂

@[simp]
theorem isGraphSimExt_iff {sim : V → V → Prop} {g : V} :
    IsGraphSimExt hV sim g ↔
      IsAPG hV g ∧
        ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₂ ∈ₛ graphVert hV g →
          sim (descSubgraph hV g a₁) (descSubgraph hV g a₂) → a₁ = a₂ := Iff.rfl

theorem IsGraphSimExt.isAPG {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g : V}
    (h : IsGraphSimExt hV sim g) : IsAPG hV g := h.1

/-- For a regular graph relation `sim`, every `sim`-extensional APG is extensional. -/
theorem isGraphExt_of_isGraphSimExt {sim : V → V → Prop} {g : V}
    (hreg : IsRegularGraphRel hV sim) (hext : IsGraphSimExt hV sim g) : IsGraphExt hV g :=
  (isGraphExt_iff_approxExt hV).mpr ⟨hext.1, fun a₁ a₂ ha₁ ha₂ hap ↦
    hext.2 a₁ a₂ ha₁ ha₂ (hreg.of_approxRel hap)⟩

theorem IsGraphSimExt.isGraphExt {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g : V}
    (hext : IsGraphSimExt hV sim g) (hreg : IsRegularGraphRel hV sim) : IsGraphExt hV g :=
  isGraphExt_of_isGraphSimExt hV hreg hext

/-- For a regular graph relation `sim`, every `sim`-extensional APG is `≅`-extensional. -/
theorem isGraphIsoExt_of_isGraphSimExt {sim : V → V → Prop} {g : V}
    (hreg : IsRegularGraphRel hV sim) (hext : IsGraphSimExt hV sim g) : IsGraphIsoExt hV g :=
  ⟨hext.1, fun a₁ a₂ ha₁ ha₂ hiso ↦ hext.2 a₁ a₂ ha₁ ha₂ (hreg.of_isGraphIso hiso)⟩

theorem IsGraphSimExt.isGraphIsoExt {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g : V}
    (hext : IsGraphSimExt hV sim g) (hreg : IsRegularGraphRel hV sim) : IsGraphIsoExt hV g :=
  isGraphIsoExt_of_isGraphSimExt hV hreg hext

/-- For a regular graph relation `sim`, `IsGraphSimExt hV sim` is invariant under graph
isomorphism. -/
theorem isGraphSimExt_of_isGraphIso {sim : V → V → Prop} {g g' : V}
    (hreg : IsRegularGraphRel hV sim) (hiso : IsGraphIso hV g g')
    (hext : IsGraphSimExt hV sim g') : IsGraphSimExt hV sim g := by
  obtain ⟨hg, hg', f, hf⟩ := hiso
  refine ⟨hg, fun a₁ a₂ ha₁ ha₂ hsim ↦ ?_⟩
  have hiso₁ := isGraphIso_descSubgraph hV hg hg' hf ha₁
  have hiso₂ := isGraphIso_descSubgraph hV hg hg' hf ha₂
  have hsim' : sim (descSubgraph hV g' (fnApp hV f a₁))
      (descSubgraph hV g' (fnApp hV f a₂)) :=
    hreg.trans (hreg.symm (hreg.of_isGraphIso hiso₁))
      (hreg.trans hsim (hreg.of_isGraphIso hiso₂))
  have heq := hext.2 _ _
    (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha₁).2
    (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha₂).2 hsim'
  exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn a₁ a₂ ha₁ ha₂ heq

/-- Congruence of `IsGraphSimExt` along `IsGraphIso` for regular graph relations. -/
theorem isGraphSimExt_iff_of_isGraphIso {sim : V → V → Prop} {g g' : V}
    (hreg : IsRegularGraphRel hV sim) (hiso : IsGraphIso hV g g') :
    IsGraphSimExt hV sim g ↔ IsGraphSimExt hV sim g' :=
  ⟨isGraphSimExt_of_isGraphIso hV hreg (isGraphIso_symm hV hiso),
   isGraphSimExt_of_isGraphIso hV hreg hiso⟩

/-- Every descendant subgraph of a `sim`-extensional APG is `sim`-extensional. -/
theorem isGraphSimExt_descSubgraph {sim : V → V → Prop} {g a : V}
    (hext : IsGraphSimExt hV sim g) (ha : a ∈ₛ graphVert hV g) :
    IsGraphSimExt hV sim (descSubgraph hV g a) := by
  refine ⟨isAPG_descSubgraph hV hext.1.isDirectedGraph ha, fun b₁ b₂ hb₁ hb₂ hsim ↦ ?_⟩
  rw [descSubgraph_descSubgraph hV hext.1.isDirectedGraph ha hb₁,
    descSubgraph_descSubgraph hV hext.1.isDirectedGraph ha hb₂] at hsim
  exact hext.2 b₁ b₂
    ((setMem_graphVert_descSubgraph_iff hV).mp hb₁).1
    ((setMem_graphVert_descSubgraph_iff hV).mp hb₂).1 hsim

/-- An APG `g` is *quasi-`sim`-extensional* if `sim`-equivalence of descendant subgraphs identifies
non-root vertices `a₁, a₂ ≠ p_g`. -/
def IsQuasiSimExt (sim : V → V → Prop) (g : V) : Prop :=
  IsAPG hV g ∧
    ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₁ ≠ graphPoint hV g →
      a₂ ∈ₛ graphVert hV g → a₂ ≠ graphPoint hV g →
      sim (descSubgraph hV g a₁) (descSubgraph hV g a₂) → a₁ = a₂

@[simp]
theorem isQuasiSimExt_iff {sim : V → V → Prop} {g : V} :
    IsQuasiSimExt hV sim g ↔
      IsAPG hV g ∧
        ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₁ ≠ graphPoint hV g →
          a₂ ∈ₛ graphVert hV g → a₂ ≠ graphPoint hV g →
          sim (descSubgraph hV g a₁) (descSubgraph hV g a₂) → a₁ = a₂ := Iff.rfl

theorem IsGraphSimExt.isQuasiSimExt {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop} {g : V}
    (hext : IsGraphSimExt hV sim g) : IsQuasiSimExt hV sim g :=
  ⟨hext.1, fun a₁ a₂ ha₁ _ ha₂ _ hsim ↦ hext.2 a₁ a₂ ha₁ ha₂ hsim⟩

/-- Existence half $\mathrm{AFA}^\sim_1$: every `sim`-extensional APG is an exact picture. -/
def IsAFASim₁ (sim : V → V → Prop) : Prop :=
  ∀ g : V, IsAPG hV g → IsGraphSimExt hV sim g → IsExactPic hV g

@[simp]
theorem isAFASim₁_iff {sim : V → V → Prop} :
    IsAFASim₁ hV sim ↔ ∀ g : V, IsAPG hV g → IsGraphSimExt hV sim g → IsExactPic hV g := Iff.rfl

/-- Uniqueness/extensionality half $\mathrm{AFA}^\sim_2$: every exact picture is
`sim`-extensional. -/
def IsAFASim₂ (sim : V → V → Prop) : Prop :=
  ∀ g : V, IsAPG hV g → IsExactPic hV g → IsGraphSimExt hV sim g

@[simp]
theorem isAFASim₂_iff {sim : V → V → Prop} :
    IsAFASim₂ hV sim ↔ ∀ g : V, IsAPG hV g → IsExactPic hV g → IsGraphSimExt hV sim g := Iff.rfl

/-- Parameterized anti-foundation axiom $\mathrm{AFA}^\sim$: an APG is an exact picture if and only
if it is `sim`-extensional. -/
def IsAFASim (sim : V → V → Prop) : Prop :=
  ∀ g : V, IsAPG hV g → (IsExactPic hV g ↔ IsGraphSimExt hV sim g)

@[simp]
theorem isAFASim_iff {sim : V → V → Prop} :
    IsAFASim hV sim ↔ ∀ g : V, IsAPG hV g → (IsExactPic hV g ↔ IsGraphSimExt hV sim g) := Iff.rfl

/-- Decomposition $\mathrm{AFA}^\sim \iff \mathrm{AFA}^\sim_1 \wedge \mathrm{AFA}^\sim_2$. -/
theorem isAFASim_iff_and {sim : V → V → Prop} :
    IsAFASim hV sim ↔ IsAFASim₁ hV sim ∧ IsAFASim₂ hV sim :=
  ⟨fun h ↦ ⟨fun g hg hext ↦ (h g hg).mpr hext, fun g hg hex ↦ (h g hg).mp hex⟩,
   fun ⟨h₁, h₂⟩ g hg ↦ ⟨h₂ g hg, h₁ g hg⟩⟩

/-- For any regular graph relation `sim`, $\mathrm{AFA}^\sim$ implies normality (`IsNormalAFA`). -/
theorem isNormalAFA_of_isAFASim {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim)
    (hafa : IsAFASim hV sim) : IsNormalAFA hV :=
  (isNormalAFA_iff hV).mpr fun g hex ↦
    isGraphIsoExt_of_isGraphSimExt hV hreg ((hafa g hex.isAPG).mp hex)

theorem IsAFASim.isNormalAFA {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop}
    (hafa : IsAFASim hV sim) (hreg : IsRegularGraphRel hV sim) : IsNormalAFA hV :=
  isNormalAFA_of_isAFASim hV hreg hafa

/-- A graph relation `sim` is a *bisimulation* on APGs if `sim g g'` implies back-and-forth
matching of root-child descendant subgraphs under `sim`. -/
def IsBisimGraphRel (sim : V → V → Prop) : Prop :=
  IsGraphRel hV sim ∧
    ∀ g g' : V, sim g g' →
      (∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
        ∃ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
          sim (descSubgraph hV g a) (descSubgraph hV g' a')) ∧
      (∀ b' : V, b' ∈ₛ graphChildren hV g' (graphPoint hV g') →
        ∃ b : V, b ∈ₛ graphChildren hV g (graphPoint hV g) ∧
          sim (descSubgraph hV g b) (descSubgraph hV g' b'))

@[simp]
theorem isBisimGraphRel_iff {sim : V → V → Prop} :
    IsBisimGraphRel hV sim ↔
      IsGraphRel hV sim ∧
        ∀ g g' : V, sim g g' →
          (∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
            ∃ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
              sim (descSubgraph hV g a) (descSubgraph hV g' a')) ∧
          (∀ b' : V, b' ∈ₛ graphChildren hV g' (graphPoint hV g') →
            ∃ b : V, b ∈ₛ graphChildren hV g (graphPoint hV g) ∧
              sim (descSubgraph hV g b) (descSubgraph hV g' b')) := Iff.rfl

theorem IsBisimGraphRel.isGraphRel {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop}
    (h : IsBisimGraphRel hV sim) : IsGraphRel hV sim := h.1

/-- Converse of a bisimulation on APGs is a bisimulation. -/
theorem IsBisimGraphRel.symm {hV : V ⊨ zfcMinusTheory} {sim : V → V → Prop}
    (h : IsBisimGraphRel hV sim) : IsBisimGraphRel hV (fun x y ↦ sim y x) :=
  ⟨fun g g' hgg' ↦ ⟨(h.1 g' g hgg').2, (h.1 g' g hgg').1⟩,
   fun g g' hgg' ↦ ⟨(h.2 g' g hgg').2, (h.2 g' g hgg').1⟩⟩

/-- Relational composition of two bisimulations on APGs is a bisimulation. -/
theorem IsBisimGraphRel.comp {hV : V ⊨ zfcMinusTheory} {sim₁ sim₂ : V → V → Prop}
    (h₁ : IsBisimGraphRel hV sim₁) (h₂ : IsBisimGraphRel hV sim₂) :
    IsBisimGraphRel hV (fun x z ↦ ∃ y : V, sim₁ x y ∧ sim₂ y z) := by
  refine ⟨fun g g' ⟨y, hy₁, hy₂⟩ ↦ ⟨(h₁.1 g y hy₁).1, (h₂.1 y g' hy₂).2⟩,
    fun g g' ⟨y, hy₁, hy₂⟩ ↦ ⟨fun a ha ↦ ?_, fun c hc ↦ ?_⟩⟩
  · obtain ⟨b, hb, hsim₁⟩ := (h₁.2 g y hy₁).1 a ha
    obtain ⟨c, hc, hsim₂⟩ := (h₂.2 y g' hy₂).1 b hb
    exact ⟨c, hc, descSubgraph hV y b, hsim₁, hsim₂⟩
  · obtain ⟨b, hb, hsim₂⟩ := (h₂.2 y g' hy₂).2 c hc
    obtain ⟨a, ha, hsim₁⟩ := (h₁.2 g y hy₁).2 b hb
    exact ⟨a, ha, descSubgraph hV y b, hsim₁, hsim₂⟩

/-- `approxRel hV` is a bisimulation on APGs. -/
theorem isBisimGraphRel_approxRel : IsBisimGraphRel hV (approxRel hV) := by
  refine ⟨fun g g' h ↦ ⟨h.1, h.2.1⟩, fun g g' h ↦ ⟨fun a ha ↦ ?_, fun a' ha' ↦ ?_⟩⟩
  · obtain ⟨a', ha', heq⟩ := h.2.2.1 a ha
    have hapg := isAPG_descSubgraph hV h.1.isDirectedGraph ((setMem_graphChildren_iff hV).mp ha).1
    exact ⟨a', ha', heq ▸ approxRel_refl hV hapg⟩
  · obtain ⟨a, ha, heq⟩ := h.2.2.2 a' ha'
    have hapg := isAPG_descSubgraph hV h.1.isDirectedGraph ((setMem_graphChildren_iff hV).mp ha).1
    exact ⟨a, ha, heq ▸ approxRel_refl hV hapg⟩

/-- `IsGraphIso hV` is a bisimulation on APGs. -/
theorem isBisimGraphRel_isGraphIso : IsBisimGraphRel hV (IsGraphIso hV) := by
  have hfwd : ∀ g g' : V, IsGraphIso hV g g' →
      ∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
        ∃ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
          IsGraphIso hV (descSubgraph hV g a) (descSubgraph hV g' a') := by
    rintro g g' ⟨hg, hg', f, hf⟩ a ha
    have ha_v : a ∈ₛ graphVert hV g := ((setMem_graphChildren_iff hV).mp ha).1
    have hch : fnApp hV f a ∈ₛ graphChildren hV g' (graphPoint hV g') := by
      rw [← hf.2.1]
      exact (isGraphIsoFun_graphChildren hV hf hg.point_mem).mpr ⟨a, ha, rfl⟩
    exact ⟨fnApp hV f a, hch, isGraphIso_descSubgraph hV hg hg' hf ha_v⟩
  refine ⟨fun g g' h ↦ ⟨h.isAPG_left, h.isAPG_right⟩, fun g g' h ↦ ⟨hfwd g g' h, fun b' hb' ↦ ?_⟩⟩
  obtain ⟨b, hb, hiso⟩ := hfwd g' g (isGraphIso_symm hV h) b' hb'
  exact ⟨b, hb, isGraphIso_symm hV hiso⟩

end SemanticGraphRels

/-! ### 2. Internal set-level relations on a set `s : V` of APGs -/

section InternalSetRels

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- `b` is an internal regular relation on a set `s` of APGs inside `V`. -/
def IsRegularRelOn (b s : V) : Prop :=
  (∀ g : V, g ∈ₛ s → IsAPG hV g) ∧
    IsEquivOnRel hV b s ∧
    (∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → approxRel hV g g' → kuratowskiPair hV g g' ∈ₛ b) ∧
    (∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ b)

@[simp]
theorem isRegularRelOn_iff {b s : V} :
    IsRegularRelOn hV b s ↔
      (∀ g : V, g ∈ₛ s → IsAPG hV g) ∧
        IsEquivOnRel hV b s ∧
        (∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → approxRel hV g g' → kuratowskiPair hV g g' ∈ₛ b) ∧
        (∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ b) :=
  Iff.rfl

/-- `b` is an internal bisimulation relation on a set `s` of APGs inside `V`. -/
def IsBisimRelOn (b s : V) : Prop :=
  (∀ g : V, g ∈ₛ s → IsAPG hV g) ∧
    IsRelOn hV b s ∧
    ∀ g g' : V, kuratowskiPair hV g g' ∈ₛ b →
      (∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
        ∃ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
          kuratowskiPair hV (descSubgraph hV g a) (descSubgraph hV g' a') ∈ₛ b) ∧
      (∀ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') →
        ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
          kuratowskiPair hV (descSubgraph hV g a) (descSubgraph hV g' a') ∈ₛ b)

@[simp]
theorem isBisimRelOn_iff {b s : V} :
    IsBisimRelOn hV b s ↔
      (∀ g : V, g ∈ₛ s → IsAPG hV g) ∧
        IsRelOn hV b s ∧
        ∀ g g' : V, kuratowskiPair hV g g' ∈ₛ b →
          (∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
            ∃ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
              kuratowskiPair hV (descSubgraph hV g a) (descSubgraph hV g' a') ∈ₛ b) ∧
          (∀ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') →
            ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
              kuratowskiPair hV (descSubgraph hV g a) (descSubgraph hV g' a') ∈ₛ b) := Iff.rfl

/-- An APG `g` is extensional with respect to an internal relation set `b : V`. -/
def IsRelSimExtOn (b g : V) : Prop :=
  IsAPG hV g ∧
    ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₂ ∈ₛ graphVert hV g →
      kuratowskiPair hV (descSubgraph hV g a₁) (descSubgraph hV g a₂) ∈ₛ b → a₁ = a₂

@[simp]
theorem isRelSimExtOn_iff {b g : V} :
    IsRelSimExtOn hV b g ↔
      IsAPG hV g ∧
        ∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g → a₂ ∈ₛ graphVert hV g →
          kuratowskiPair hV (descSubgraph hV g a₁) (descSubgraph hV g a₂) ∈ₛ b → a₁ = a₂ := Iff.rfl

end InternalSetRels

namespace BoundedFormula

private theorem realize_plug2_empty {V : Type u} [Language.set.Structure V] {n : ℕ}
    (φ : Language.set.BoundedFormula Empty 2) (x y : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (plug2 φ x y).Realize v xs ↔ φ.Realize Empty.elim ![xs x, xs y] := by
  rw [realize_plug2, Subsingleton.elim v Empty.elim]

/-- Universe-free formula asserting `s = descSubgraphSet hV g`. -/
def eqDescSubgraphSetB {n : ℕ} (s g : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 (letExistsB (eqGraphVertB (Fin.last 2) (1 : Fin 2).castSucc)
    (((bmem (Fin.last 3) (0 : Fin 2).castSucc.castSucc).iff
      (bdExB (Fin.last 2).castSucc
        (eqDescSubgraphB (Fin.last 3).castSucc
          (1 : Fin 2).castSucc.castSucc.castSucc (Fin.last 4)))).all)) s g

@[simp]
theorem realize_eqDescSubgraphSetB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (s g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqDescSubgraphSetB s g).Realize v xs ↔ xs s = descSubgraphSet hV (xs g) := by
  simp only [eqDescSubgraphSetB, realize_plug2, realize_letExistsB, realize_eqGraphVertB hV,
    realize_all, realize_iff, realize_bmem, realize_bdExB, realize_eqDescSubgraphB hV,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨_, rfl, hmem⟩ ↦ ext_of_model hV fun z ↦
      (hmem z).trans (setMem_descSubgraphSet_iff hV).symm,
    fun hs ↦ ⟨graphVert hV (xs g), rfl, fun z ↦ by rw [hs, setMem_descSubgraphSet_iff hV]⟩⟩

/-- Universe-free formula asserting `IsRegularRelOn hV (xs b) (xs s)`. -/
def isRegularRelOnB {n : ℕ} (b s : Fin n) : Language.set.BoundedFormula Empty n :=
  let cApg := bdAllB (1 : Fin 2) (isAPGB (Fin.last 2))
  let cEqv := isEquivOnRelB (0 : Fin 2) (1 : Fin 2)
  let cApp := bdAllB (1 : Fin 2) (bdAllB (1 : Fin 2).castSucc
    (approxRelB (Fin.last 2).castSucc (Fin.last 3) ⟹
      isAppliedB (0 : Fin 2).castSucc.castSucc (Fin.last 2).castSucc (Fin.last 3)))
  let cIso := bdAllB (1 : Fin 2) (bdAllB (1 : Fin 2).castSucc
    (isGraphIsoB (Fin.last 2).castSucc (Fin.last 3) ⟹
      isAppliedB (0 : Fin 2).castSucc.castSucc (Fin.last 2).castSucc (Fin.last 3)))
  plug2 (cApg ⊓ (cEqv ⊓ (cApp ⊓ cIso))) b s

@[simp]
theorem realize_isRegularRelOnB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (b s : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isRegularRelOnB b s).Realize v xs ↔ IsRegularRelOn hV (xs b) (xs s) := by
  simp only [isRegularRelOnB, realize_plug2, realize_inf, realize_bdAllB, realize_isAPGB hV,
    realize_isEquivOnRelB hV, realize_imp, realize_approxRelB hV, realize_isGraphIsoB hV,
    realize_isAppliedB, isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, isRegularRelOn_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    ⟨fun h g g' hg hg' hap ↦ by obtain ⟨_, hp, rfl⟩ := h g hg g' hg' hap; exact hp,
     fun h g hg g' hg' hap ↦ ⟨_, h g g' hg hg' hap, rfl⟩⟩
    ⟨fun h g g' hg hg' hiso ↦ by obtain ⟨_, hp, rfl⟩ := h g hg g' hg' hiso; exact hp,
     fun h g hg g' hg' hiso ↦ ⟨_, h g g' hg hg' hiso, rfl⟩⟩

/-- Universe-free formula asserting `IsBisimRelOn hV (xs b) (xs s)`. -/
def isBisimRelOnB {n : ℕ} (b s : Fin n) : Language.set.BoundedFormula Empty n :=
  let b7 : Fin 7 := (0 : Fin 3).castSucc.castSucc.castSucc.castSucc
  let g7 : Fin 7 := (1 : Fin 3).castSucc.castSucc.castSucc.castSucc
  let g'7 : Fin 7 := (2 : Fin 3).castSucc.castSucc.castSucc.castSucc
  let cg7 : Fin 7 := (Fin.last 4).castSucc.castSucc
  let cg'7 : Fin 7 := Fin.last 6
  let fwd : Language.set.BoundedFormula Empty 7 :=
    bdAllB cg7 (bdExB cg'7.castSucc
      (letExistsB (eqDescSubgraphB (Fin.last 9) g7.castSucc.castSucc.castSucc
          (Fin.last 7).castSucc.castSucc)
        (letExistsB (eqDescSubgraphB (Fin.last 10) g'7.castSucc.castSucc.castSucc.castSucc
            (Fin.last 8).castSucc.castSucc)
          (isAppliedB b7.castSucc.castSucc.castSucc.castSucc
            (Fin.last 9).castSucc (Fin.last 10)))))
  let bwd : Language.set.BoundedFormula Empty 7 :=
    bdAllB cg'7 (bdExB cg7.castSucc
      (letExistsB (eqDescSubgraphB (Fin.last 9) g7.castSucc.castSucc.castSucc
          (Fin.last 8).castSucc)
        (letExistsB (eqDescSubgraphB (Fin.last 10) g'7.castSucc.castSucc.castSucc.castSucc
            (Fin.last 7).castSucc.castSucc.castSucc)
          (isAppliedB b7.castSucc.castSucc.castSucc.castSucc
            (Fin.last 9).castSucc (Fin.last 10)))))
  let step3 : Language.set.BoundedFormula Empty 3 :=
    letExistsB (eqGraphPointB (Fin.last 3) (1 : Fin 3).castSucc)
      (letExistsB (eqGraphChildrenB (Fin.last 4) (1 : Fin 3).castSucc.castSucc
          (Fin.last 3).castSucc)
        (letExistsB (eqGraphPointB (Fin.last 5) (2 : Fin 3).castSucc.castSucc.castSucc)
          (letExistsB (eqGraphChildrenB (Fin.last 6)
              (2 : Fin 3).castSucc.castSucc.castSucc.castSucc (Fin.last 5).castSucc)
            (fwd ⊓ bwd))))
  let cApg := bdAllB (1 : Fin 2) (isAPGB (Fin.last 2))
  let cRel := isRelOnB (0 : Fin 2) (1 : Fin 2)
  let cStep := ((isAppliedB (0 : Fin 2).castSucc.castSucc (Fin.last 2).castSucc (Fin.last 3) ⟹
      plug3 step3 (0 : Fin 2).castSucc.castSucc (Fin.last 2).castSucc
        (Fin.last 3)).all).all
  plug2 (cApg ⊓ (cRel ⊓ cStep)) b s

@[simp]
theorem realize_isBisimRelOnB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (b s : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isBisimRelOnB b s).Realize v xs ↔ IsBisimRelOn hV (xs b) (xs s) := by
  simp only [isBisimRelOnB, realize_plug2, realize_plug3, realize_inf,
    realize_bdAllB, realize_bdExB, realize_isAPGB hV, realize_isRelOnB hV, realize_all,
    realize_imp, realize_isAppliedB, realize_letExistsB, realize_eqGraphPointB hV,
    realize_eqGraphChildrenB hV, realize_eqDescSubgraphB hV, isKuratowskiPair_iff_eq hV,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, isBisimRelOn_iff]
  dsimp only [Matrix.vecHead, Matrix.vecTail]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun g ↦
    forall_congr' fun g' ↦ ⟨fun h hmem ↦ ?_, fun h ⟨_, hp, hpeq⟩ ↦ ?_⟩
  · obtain ⟨_, rfl, _, rfl, _, rfl, _, rfl, hfwd, hbwd⟩ := h ⟨_, hmem, rfl⟩
    refine ⟨fun a ha ↦ ?_, fun a' ha' ↦ ?_⟩
    · obtain ⟨a', ha', _, rfl, _, rfl, _, hp, rfl⟩ := hfwd a ha; exact ⟨a', ha', hp⟩
    · obtain ⟨a, ha, _, rfl, _, rfl, _, hp, rfl⟩ := hbwd a' ha'; exact ⟨a, ha, hp⟩
  · obtain ⟨hfwd, hbwd⟩ := h (hpeq ▸ hp)
    refine ⟨_, rfl, _, rfl, _, rfl, _, rfl, fun a ha ↦ ?_, fun a' ha' ↦ ?_⟩
    · obtain ⟨a', ha', hm⟩ := hfwd a ha; exact ⟨a', ha', _, rfl, _, rfl, _, hm, rfl⟩
    · obtain ⟨a, ha, hm⟩ := hbwd a' ha'; exact ⟨a, ha, _, rfl, _, rfl, _, hm, rfl⟩

/-- Universe-free formula asserting `IsRelSimExtOn hV (xs b) (xs g)`. -/
def isRelSimExtOnB {n : ℕ} (b g : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 (isAPGB (1 : Fin 2) ⊓
    letExistsB (eqGraphVertB (Fin.last 2) (1 : Fin 2).castSucc)
      (bdAllB (Fin.last 2) (bdAllB (Fin.last 2).castSucc
        (letExistsB (eqDescSubgraphB (Fin.last 5)
            (1 : Fin 2).castSucc.castSucc.castSucc.castSucc (Fin.last 3).castSucc.castSucc)
          (letExistsB (eqDescSubgraphB (Fin.last 6)
              (1 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc
              (Fin.last 4).castSucc.castSucc)
            (isAppliedB (0 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc
              (Fin.last 5).castSucc (Fin.last 6) ⟹
              beq (Fin.last 3).castSucc.castSucc.castSucc (Fin.last 4).castSucc.castSucc)))))) b g

@[simp]
theorem realize_isRelSimExtOnB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (b g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isRelSimExtOnB b g).Realize v xs ↔ IsRelSimExtOn hV (xs b) (xs g) := by
  simp only [isRelSimExtOnB, realize_plug2, realize_inf, realize_isAPGB hV, realize_letExistsB,
    realize_eqGraphVertB hV, realize_bdAllB, realize_eqDescSubgraphB hV, realize_imp,
    realize_isAppliedB, realize_beq, isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, isRelSimExtOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨vg, hvg, h⟩ a₁ a₂ ha₁ ha₂ hmem ↦ ?_,
    fun h ↦ ⟨_, rfl, fun a₁ ha₁ a₂ ha₂ ↦ ⟨_, rfl, _, rfl, fun ⟨_, hp, hpeq⟩ ↦
      h a₁ a₂ ha₁ ha₂ (hpeq ▸ hp)⟩⟩⟩
  obtain ⟨d₁, hd₁, d₂, hd₂, himp⟩ := h a₁ (hvg.symm ▸ ha₁) a₂ (hvg.symm ▸ ha₂)
  exact himp ⟨_, hd₁.symm ▸ hd₂.symm ▸ hmem, rfl⟩

end BoundedFormula

theorem UniformFODef.eq_descSubgraphSet {n : ℕ} (s g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs s = descSubgraphSet hV (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.eqDescSubgraphSetB s g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_eqDescSubgraphSetB hV s g _ _

theorem UniformFODef.isRegularRelOn {n : ℕ} (b s : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsRegularRelOn hV (xs b) (xs s)) :=
  (UniformFODef.of_formula (BoundedFormula.isRegularRelOnB b s)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isRegularRelOnB hV b s _ _

theorem UniformFODef.isBisimRelOn {n : ℕ} (b s : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsBisimRelOn hV (xs b) (xs s)) :=
  (UniformFODef.of_formula (BoundedFormula.isBisimRelOnB b s)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isBisimRelOnB hV b s _ _

theorem UniformFODef.isRelSimExtOn {n : ℕ} (b g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsRelSimExtOn hV (xs b) (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.isRelSimExtOnB b g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isRelSimExtOnB hV b g _ _

/-! ### 3. Syntactic formula combinators for formula-defined graph relations -/

/-- Semantic binary relation on `V` defined by a 2-variable set-theoretic formula `φ`. -/
def semGraphRel {V : Type u} [Language.set.Structure V] (_hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2) (g g' : V) : Prop :=
  φ.Realize Empty.elim ![g, g']

theorem semGraphRel_def {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2) :
    semGraphRel hV φ = fun x y ↦ φ.Realize Empty.elim ![x, y] := rfl

@[simp]
theorem semGraphRel_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2) {g g' : V} :
    semGraphRel hV φ g g' ↔ φ.Realize Empty.elim ![g, g'] := Iff.rfl

namespace BoundedFormula

/-- Universe-free formula asserting `IsGraphSimExt hV (fun x y ↦ φ.Realize Empty.elim ![x, y])`
at `xs g`. -/
def isGraphSimExtB (φ : Language.set.BoundedFormula Empty 2) {n : ℕ} (g : Fin n) :
    Language.set.BoundedFormula Empty n :=
  plug1 (isAPGB (0 : Fin 1) ⊓
    letExistsB (eqGraphVertB (Fin.last 1) (0 : Fin 1).castSucc)
      (bdAllB (Fin.last 1) (bdAllB (Fin.last 1).castSucc
        (letExistsB (eqDescSubgraphB (Fin.last 4)
            (0 : Fin 1).castSucc.castSucc.castSucc.castSucc (Fin.last 2).castSucc.castSucc)
          (letExistsB (eqDescSubgraphB (Fin.last 5)
              (0 : Fin 1).castSucc.castSucc.castSucc.castSucc.castSucc
              (Fin.last 3).castSucc.castSucc)
            (plug2 φ (Fin.last 4).castSucc (Fin.last 5) ⟹
              beq (Fin.last 2).castSucc.castSucc.castSucc (Fin.last 3).castSucc.castSucc)))))) g

@[simp]
theorem realize_isGraphSimExtB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) {n : ℕ} (g : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isGraphSimExtB φ g).Realize v xs ↔
      IsGraphSimExt hV (fun x y ↦ φ.Realize Empty.elim ![x, y]) (xs g) := by
  simp only [isGraphSimExtB, realize_plug1, realize_inf, realize_isAPGB hV, realize_letExistsB,
    realize_eqGraphVertB hV, realize_bdAllB, realize_eqDescSubgraphB hV, realize_imp,
    realize_plug2_empty, realize_beq, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero,
    isGraphSimExt_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨vg, hvg, h⟩ a₁ a₂ ha₁ ha₂ hφ ↦ ?_,
    fun h ↦ ⟨_, rfl, fun a₁ ha₁ a₂ ha₂ ↦ ⟨_, rfl, _, rfl, h a₁ a₂ ha₁ ha₂⟩⟩⟩
  obtain ⟨d₁, hd₁, d₂, hd₂, himp⟩ := h a₁ (hvg.symm ▸ ha₁) a₂ (hvg.symm ▸ ha₂)
  exact himp (hd₁.symm ▸ hd₂.symm ▸ hφ)

/-- Universe-free formula asserting `IsQuasiSimExt hV (fun x y ↦ φ.Realize Empty.elim ![x, y])`
at `xs g`. -/
def isQuasiSimExtB (φ : Language.set.BoundedFormula Empty 2) {n : ℕ} (g : Fin n) :
    Language.set.BoundedFormula Empty n :=
  plug1 (isAPGB (0 : Fin 1) ⊓
    letExistsB (eqGraphVertB (Fin.last 1) (0 : Fin 1).castSucc)
      (letExistsB (eqGraphPointB (Fin.last 2) (0 : Fin 1).castSucc.castSucc)
        (bdAllB (Fin.last 1).castSucc (bdAllB (Fin.last 1).castSucc.castSucc
          ((beq (Fin.last 3).castSucc (Fin.last 2).castSucc.castSucc).not ⟹
            (beq (Fin.last 4) (Fin.last 2).castSucc.castSucc).not ⟹
            letExistsB (eqDescSubgraphB (Fin.last 5)
                (0 : Fin 1).castSucc.castSucc.castSucc.castSucc.castSucc
                (Fin.last 3).castSucc.castSucc)
              (letExistsB (eqDescSubgraphB (Fin.last 6)
                  (0 : Fin 1).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                  (Fin.last 4).castSucc.castSucc)
                (plug2 φ (Fin.last 5).castSucc (Fin.last 6) ⟹
                  beq (Fin.last 3).castSucc.castSucc.castSucc
                    (Fin.last 4).castSucc.castSucc))))))) g

@[simp]
theorem realize_isQuasiSimExtB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) {n : ℕ} (g : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isQuasiSimExtB φ g).Realize v xs ↔
      IsQuasiSimExt hV (fun x y ↦ φ.Realize Empty.elim ![x, y]) (xs g) := by
  simp only [isQuasiSimExtB, realize_plug1, realize_inf, realize_isAPGB hV, realize_letExistsB,
    realize_eqGraphVertB hV, realize_eqGraphPointB hV, realize_bdAllB, realize_imp, realize_not,
    realize_beq, realize_eqDescSubgraphB hV, realize_plug2_empty, Fin.snoc_last,
    Fin.snoc_castSucc, Matrix.cons_val_zero, isQuasiSimExt_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨vg, hvg, pg, hpg, h⟩ a₁ a₂ ha₁ hne₁ ha₂ hne₂ hφ ↦ ?_,
    fun h ↦ ⟨_, rfl, _, rfl, fun a₁ ha₁ a₂ ha₂ hne₁ hne₂ ↦
      ⟨_, rfl, _, rfl, h a₁ a₂ ha₁ hne₁ ha₂ hne₂⟩⟩⟩
  obtain ⟨d₁, hd₁, d₂, hd₂, himp⟩ :=
    h a₁ (hvg.symm ▸ ha₁) a₂ (hvg.symm ▸ ha₂) (hpg.symm ▸ hne₁) (hpg.symm ▸ hne₂)
  exact himp (hd₁.symm ▸ hd₂.symm ▸ hφ)

end BoundedFormula

/-- Sentence asserting `IsGraphRel` for the relation defined by `φ`. -/
def isGraphRelSentence (φ : Language.set.BoundedFormula Empty 2) : Language.set.Sentence :=
  ((BoundedFormula.plug2 φ (Fin.last 0).castSucc (Fin.last 1) ⟹
    (BoundedFormula.isAPGB (Fin.last 0).castSucc ⊓
      BoundedFormula.isAPGB (Fin.last 1))).all).all

@[simp]
theorem realize_isGraphRelSentence {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) :
    (V ⊨ isGraphRelSentence φ) ↔
      IsGraphRel hV (fun x y ↦ φ.Realize Empty.elim ![x, y]) := by
  simp only [Sentence.Realize, Formula.Realize, isGraphRelSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_plug2_empty, BoundedFormula.realize_inf,
    BoundedFormula.realize_isAPGB hV, Fin.snoc_last, Fin.snoc_castSucc, isGraphRel_iff]

/-- Sentence asserting `IsRegularGraphRel` for the relation defined by `φ`. -/
def isRegularGraphRelSentence (φ : Language.set.BoundedFormula Empty 2) : Language.set.Sentence :=
  let sRefl := (BoundedFormula.isAPGB (Fin.last 0) ⟹
      BoundedFormula.plug2 φ (Fin.last 0) (Fin.last 0)).all
  let sSymm := ((BoundedFormula.plug2 φ (Fin.last 0).castSucc (Fin.last 1) ⟹
      BoundedFormula.plug2 φ (Fin.last 1) (Fin.last 0).castSucc).all).all
  let sTrans := (((BoundedFormula.plug2 φ (Fin.last 0).castSucc.castSucc (Fin.last 1).castSucc ⟹
      BoundedFormula.plug2 φ (Fin.last 1).castSucc (Fin.last 2) ⟹
      BoundedFormula.plug2 φ (Fin.last 0).castSucc.castSucc (Fin.last 2)).all).all).all
  let sApp := ((BoundedFormula.approxRelB (Fin.last 0).castSucc (Fin.last 1) ⟹
      BoundedFormula.plug2 φ (Fin.last 0).castSucc (Fin.last 1)).all).all
  let sIso := ((BoundedFormula.isGraphIsoB (Fin.last 0).castSucc (Fin.last 1) ⟹
      BoundedFormula.plug2 φ (Fin.last 0).castSucc (Fin.last 1)).all).all
  isGraphRelSentence φ ⊓ (sRefl ⊓ (sSymm ⊓ (sTrans ⊓ (sApp ⊓ sIso))))

@[simp]
theorem realize_isRegularGraphRelSentence {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) :
    (V ⊨ isRegularGraphRelSentence φ) ↔
      IsRegularGraphRel hV (fun x y ↦ φ.Realize Empty.elim ![x, y]) := by
  simp only [Sentence.Realize, Formula.Realize, isRegularGraphRelSentence, isGraphRelSentence,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_isAPGB hV, BoundedFormula.realize_plug2_empty,
    BoundedFormula.realize_approxRelB hV, BoundedFormula.realize_isGraphIsoB hV, Fin.snoc_last,
    Fin.snoc_castSucc, isRegularGraphRel_iff, isGraphRel_iff]

/-- Sentence asserting `IsBisimGraphRel` for the relation defined by `φ`. -/
def isBisimGraphRelSentence (φ : Language.set.BoundedFormula Empty 2) : Language.set.Sentence :=
  let g6 : Fin 6 := (Fin.last 0).castSucc.castSucc.castSucc.castSucc.castSucc
  let g'6 : Fin 6 := (Fin.last 1).castSucc.castSucc.castSucc.castSucc
  let cg6 : Fin 6 := (Fin.last 3).castSucc.castSucc
  let cg'6 : Fin 6 := Fin.last 5
  let fwd : Language.set.BoundedFormula Empty 6 :=
    BoundedFormula.bdAllB cg6 (BoundedFormula.bdExB cg'6.castSucc
      (BoundedFormula.letExistsB (BoundedFormula.eqDescSubgraphB (Fin.last 8)
          g6.castSucc.castSucc.castSucc (Fin.last 6).castSucc.castSucc)
        (BoundedFormula.letExistsB (BoundedFormula.eqDescSubgraphB (Fin.last 9)
            g'6.castSucc.castSucc.castSucc.castSucc (Fin.last 7).castSucc.castSucc)
          (BoundedFormula.plug2 φ (Fin.last 8).castSucc (Fin.last 9)))))
  let bwd : Language.set.BoundedFormula Empty 6 :=
    BoundedFormula.bdAllB cg'6 (BoundedFormula.bdExB cg6.castSucc
      (BoundedFormula.letExistsB (BoundedFormula.eqDescSubgraphB (Fin.last 8)
          g6.castSucc.castSucc.castSucc (Fin.last 7).castSucc)
        (BoundedFormula.letExistsB (BoundedFormula.eqDescSubgraphB (Fin.last 9)
            g'6.castSucc.castSucc.castSucc.castSucc (Fin.last 6).castSucc.castSucc.castSucc)
          (BoundedFormula.plug2 φ (Fin.last 8).castSucc (Fin.last 9)))))
  let step2 : Language.set.BoundedFormula Empty 2 :=
    BoundedFormula.letExistsB (BoundedFormula.eqGraphPointB (Fin.last 2)
        (Fin.last 0).castSucc.castSucc)
      (BoundedFormula.letExistsB (BoundedFormula.eqGraphChildrenB (Fin.last 3)
          (Fin.last 0).castSucc.castSucc.castSucc (Fin.last 2).castSucc)
        (BoundedFormula.letExistsB (BoundedFormula.eqGraphPointB (Fin.last 4)
            (Fin.last 1).castSucc.castSucc.castSucc)
          (BoundedFormula.letExistsB (BoundedFormula.eqGraphChildrenB (Fin.last 5)
              (Fin.last 1).castSucc.castSucc.castSucc.castSucc (Fin.last 4).castSucc)
            (fwd ⊓ bwd))))
  isGraphRelSentence φ ⊓
    ((BoundedFormula.plug2 φ (Fin.last 0).castSucc (Fin.last 1) ⟹ step2).all).all

@[simp]
theorem realize_isBisimGraphRelSentence {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) :
    (V ⊨ isBisimGraphRelSentence φ) ↔
      IsBisimGraphRel hV (fun x y ↦ φ.Realize Empty.elim ![x, y]) := by
  simp only [Sentence.Realize, Formula.Realize, isBisimGraphRelSentence, isGraphRelSentence,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_isAPGB hV, BoundedFormula.realize_plug2_empty,
    BoundedFormula.realize_letExistsB, BoundedFormula.realize_eqGraphPointB hV,
    BoundedFormula.realize_eqGraphChildrenB hV, BoundedFormula.realize_bdAllB,
    BoundedFormula.realize_bdExB, BoundedFormula.realize_eqDescSubgraphB hV, Fin.snoc_last,
    Fin.snoc_castSucc, isBisimGraphRel_iff, isGraphRel_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ forall_congr' fun g' ↦
    imp_congr_right fun _ ↦ ⟨fun ⟨pg, hpg, cg, hcg, pg', hpg', cg', hcg', hfwd, hbwd⟩ ↦ ?_,
      fun ⟨hfwd, hbwd⟩ ↦ ⟨_, rfl, _, rfl, _, rfl, _, rfl, fun a ha ↦ ?_, fun b' hb' ↦ ?_⟩⟩
  · subst hpg; subst hcg; subst hpg'; subst hcg'
    refine ⟨fun a ha ↦ ?_, fun b' hb' ↦ ?_⟩
    · obtain ⟨a', ha', d₁, hd₁, d₂, hd₂, hφ⟩ := hfwd a ha
      exact ⟨a', ha', hd₁ ▸ hd₂ ▸ hφ⟩
    · obtain ⟨b, hb, d₁, hd₁, d₂, hd₂, hφ⟩ := hbwd b' hb'
      exact ⟨b, hb, hd₁ ▸ hd₂ ▸ hφ⟩
  · obtain ⟨a', ha', hφ⟩ := hfwd a ha; exact ⟨a', ha', _, rfl, _, rfl, hφ⟩
  · obtain ⟨b, hb, hφ⟩ := hbwd b' hb'; exact ⟨b, hb, _, rfl, _, rfl, hφ⟩

/-- Sentence asserting $\mathrm{AFA}^\sim_1$ for the relation defined by `φ`. -/
def afaSim1Sentence (φ : Language.set.BoundedFormula Empty 2) : Language.set.Sentence :=
  (BoundedFormula.isAPGB (Fin.last 0) ⟹
    BoundedFormula.isGraphSimExtB φ (Fin.last 0) ⟹
    BoundedFormula.isExactPicB (Fin.last 0)).all

@[simp]
theorem realize_afaSim1Sentence {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) :
    (V ⊨ afaSim1Sentence φ) ↔
      IsAFASim₁ hV (fun x y ↦ φ.Realize Empty.elim ![x, y]) := by
  simp only [Sentence.Realize, Formula.Realize, afaSim1Sentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_isGraphSimExtB hV, BoundedFormula.realize_isExactPicB hV,
    Fin.snoc_last, isAFASim₁_iff]

/-- Sentence asserting $\mathrm{AFA}^\sim_2$ for the relation defined by `φ`. -/
def afaSim2Sentence (φ : Language.set.BoundedFormula Empty 2) : Language.set.Sentence :=
  (BoundedFormula.isAPGB (Fin.last 0) ⟹
    BoundedFormula.isExactPicB (Fin.last 0) ⟹
    BoundedFormula.isGraphSimExtB φ (Fin.last 0)).all

@[simp]
theorem realize_afaSim2Sentence {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) :
    (V ⊨ afaSim2Sentence φ) ↔
      IsAFASim₂ hV (fun x y ↦ φ.Realize Empty.elim ![x, y]) := by
  simp only [Sentence.Realize, Formula.Realize, afaSim2Sentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_isExactPicB hV, BoundedFormula.realize_isGraphSimExtB hV,
    Fin.snoc_last, isAFASim₂_iff]

/-- Sentence asserting $\mathrm{AFA}^\sim$ for the relation defined by `φ`. -/
def afaSimSentence (φ : Language.set.BoundedFormula Empty 2) : Language.set.Sentence :=
  (BoundedFormula.isAPGB (Fin.last 0) ⟹
    (BoundedFormula.isExactPicB (Fin.last 0)).iff
      (BoundedFormula.isGraphSimExtB φ (Fin.last 0))).all

@[simp]
theorem realize_afaSimSentence {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) :
    (V ⊨ afaSimSentence φ) ↔
      IsAFASim hV (fun x y ↦ φ.Realize Empty.elim ![x, y]) := by
  simp only [Sentence.Realize, Formula.Realize, afaSimSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_isExactPicB hV, BoundedFormula.realize_isGraphSimExtB hV,
    Fin.snoc_last, isAFASim_iff]

/-! ### 4. Classical anti-foundation axioms and root extensions ($G^*$, $\cong^*$) -/

/-- Boffa's first anti-foundation axiom $\mathrm{BA}_1$: an APG is an exact picture if and only if
it is extensional (`IsGraphExt`). -/
def BA1 {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) : Prop :=
  ∀ g : V, IsAPG hV g → (IsExactPic hV g ↔ IsGraphExt hV g)

@[simp]
theorem ba1_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) :
    BA1 hV ↔ ∀ g : V, IsAPG hV g → (IsExactPic hV g ↔ IsGraphExt hV g) := Iff.rfl

/-- Universe-free sentence expressing $\mathrm{BA}_1$. -/
def ba1Sentence : Language.set.Sentence :=
  (BoundedFormula.isAPGB (Fin.last 0) ⟹
    (BoundedFormula.isExactPicB (Fin.last 0)).iff
      (BoundedFormula.isGraphExtB (Fin.last 0))).all

@[simp]
theorem realize_ba1Sentence {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) :
    (V ⊨ ba1Sentence) ↔ BA1 hV := by
  simp only [Sentence.Realize, Formula.Realize, ba1Sentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_isExactPicB hV, BoundedFormula.realize_isGraphExtB hV, Fin.snoc_last,
    ba1_iff]

/-- Finsler–Forti–Honsell's anti-foundation axiom $\mathrm{FAFA}$: an APG is an exact picture if
and only if it is both extensional and `≅`-extensional. -/
def FAFA {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) : Prop :=
  ∀ g : V, IsAPG hV g → (IsExactPic hV g ↔ IsGraphExt hV g ∧ IsGraphIsoExt hV g)

@[simp]
theorem fafa_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) :
    FAFA hV ↔ ∀ g : V, IsAPG hV g → (IsExactPic hV g ↔ IsGraphExt hV g ∧ IsGraphIsoExt hV g) :=
  Iff.rfl

/-- $\mathrm{FAFA}$ implies normality (`IsNormalAFA`). -/
theorem isNormalAFA_of_fafa {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (hf : FAFA hV) : IsNormalAFA hV :=
  (isNormalAFA_iff hV).mpr fun g hex ↦ ((hf g hex.isAPG).mp hex).2

/-- Universe-free sentence expressing $\mathrm{FAFA}$. -/
def fafaSentence : Language.set.Sentence :=
  (BoundedFormula.isAPGB (Fin.last 0) ⟹
    (BoundedFormula.isExactPicB (Fin.last 0)).iff
      (BoundedFormula.isGraphExtB (Fin.last 0) ⊓
        BoundedFormula.isGraphIsoExtB (Fin.last 0))).all

@[simp]
theorem realize_fafaSentence {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) :
    (V ⊨ fafaSentence) ↔ FAFA hV := by
  simp only [Sentence.Realize, Formula.Realize, fafaSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    BoundedFormula.realize_isAPGB hV, BoundedFormula.realize_isExactPicB hV,
    BoundedFormula.realize_isGraphExtB hV, BoundedFormula.realize_isGraphIsoExtB hV,
    Fin.snoc_last, fafa_iff]

section RootExtSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private noncomputable def repointPath (p' n v : V) : V :=
  insertSet hV (kuratowskiPair hV (emptySet hV) p')
    (restrictFn hV v (sdiffSet hV (succSet hV n) (singletonSet hV (emptySet hV))))

private lemma repointPath_spec {p' n v A B : V} (hn : n ∈ₛ omegaSet hV) (hp' : p' ∈ₛ B)
    (hv : IsMapInto hV v (succSet hV n) A)
    (hB : ∀ k : V, k ∈ₛ succSet hV n → k ≠ emptySet hV → fnApp hV v k ∈ₛ B) :
    IsMapInto hV (repointPath hV p' n v) (succSet hV n) B ∧
      fnApp hV (repointPath hV p' n v) (emptySet hV) = p' ∧
      ∀ k : V, k ∈ₛ succSet hV n → k ≠ emptySet hV →
        fnApp hV (repointPath hV p' n v) k = fnApp hV v k := by
  let dom' := sdiffSet hV (succSet hV n) (singletonSet hV (emptySet hV))
  have hmap : IsMapInto hV (repointPath hV p' n v) (succSet hV n) B := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun k hk ↦ ?_⟩
    · rcases (setMem_insertSet_iff hV).mp hp with rfl | hpr
      · exact ⟨emptySet hV, p', omegaSet_zero_mem_succ hV hn, hp', rfl⟩
      · obtain ⟨hpv, x, y, hxd, rfl⟩ := (setMem_restrictFn_iff hV).mp hpr
        obtain ⟨hxs, hxne⟩ := (setMem_sdiffSet_iff hV).mp hxd
        rw [setMem_singletonSet_iff] at hxne
        have hy_eq := (fnApp_eq_of_mem hV (isMapInto_isFn hV hv) hpv).symm
        exact ⟨x, y, hxs, hy_eq ▸ hB x hxs hxne, rfl⟩
    · by_cases hk0 : k = emptySet hV
      · subst hk0
        refine ⟨p', (setMem_insertSet_iff hV).mpr (Or.inl rfl), fun y hy ↦ ?_⟩
        rcases (setMem_insertSet_iff hV).mp hy with heq | hpr
        · exact ((kuratowskiPair_inj hV).mp heq).2
        · obtain ⟨-, x, _, hxd, heq⟩ := (setMem_restrictFn_iff hV).mp hpr
          have hx0 := ((kuratowskiPair_inj hV).mp heq).1
          exact False.elim (((setMem_sdiffSet_iff hV).mp hxd).2
            ((setMem_singletonSet_iff hV).mpr hx0.symm))
      · have hkd : k ∈ₛ dom' := (setMem_sdiffSet_iff hV).mpr
          ⟨hk, fun hm ↦ hk0 ((setMem_singletonSet_iff hV).mp hm)⟩
        have hmem := (fnApp_mem_of_isMapInto hV hv hk).1
        refine ⟨fnApp hV v k, (setMem_insertSet_iff hV).mpr
          (Or.inr ((setMem_restrictFn_iff hV).mpr ⟨hmem, k, _, hkd, rfl⟩)), fun y hy ↦ ?_⟩
        rcases (setMem_insertSet_iff hV).mp hy with heq | hpr
        · exact False.elim (hk0 ((kuratowskiPair_inj hV).mp heq).1)
        · exact (isMapInto_isFn hV hv).2 k y _ ((setMem_restrictFn_iff hV).mp hpr).1 hmem
  refine ⟨hmap, fnApp_eq_of_mem hV (isMapInto_isFn hV hmap)
    ((setMem_insertSet_iff hV).mpr (Or.inl rfl)), fun k hk hkne ↦ ?_⟩
  have hkd : k ∈ₛ dom' := (setMem_sdiffSet_iff hV).mpr
    ⟨hk, fun hm ↦ hkne ((setMem_singletonSet_iff hV).mp hm)⟩
  exact fnApp_eq_of_mem hV (isMapInto_isFn hV hmap) ((setMem_insertSet_iff hV).mpr
    (Or.inr ((setMem_restrictFn_iff hV).mpr ⟨(fnApp_mem_of_isMapInto hV hv hk).1, k, _, hkd, rfl⟩)))

/-- Aczel's root extension $G^*$ of a pointed graph `g`, adjoining a fresh parentless point
`p^* := freshElem hV (graphVert hV g)` whenever `graphPoint hV g` has a parent in `g`. -/
noncomputable def rootExt (g : V) : V := by
  classical
  exact if HasParent hV g (graphPoint hV g) then
    let pStar := freshElem hV (graphVert hV g)
    let vStar := unionSet hV (graphVert hV g) (singletonSet hV pStar)
    let eStar := unionSet hV (graphEdge hV g)
      (cartProd hV (singletonSet hV pStar) (graphChildren hV g (graphPoint hV g)))
    mkGraph hV vStar eStar pStar
  else g

theorem rootExt_of_hasParent {g : V} (hp : HasParent hV g (graphPoint hV g)) :
    rootExt hV g =
      let pStar := freshElem hV (graphVert hV g)
      let vStar := unionSet hV (graphVert hV g) (singletonSet hV pStar)
      let eStar := unionSet hV (graphEdge hV g)
        (cartProd hV (singletonSet hV pStar) (graphChildren hV g (graphPoint hV g)))
      mkGraph hV vStar eStar pStar := by
  classical
  rw [rootExt]; exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

theorem rootExt_of_not_hasParent {g : V} (hp : ¬ HasParent hV g (graphPoint hV g)) :
    rootExt hV g = g := by
  classical
  rw [rootExt]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma mem_graphVert_rootExt_of_hasParent {g z : V}
    (hp : HasParent hV g (graphPoint hV g)) :
    z ∈ₛ graphVert hV (rootExt hV g) ↔
      z ∈ₛ graphVert hV g ∨ z = freshElem hV (graphVert hV g) := by
  rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff, setMem_singletonSet_iff]

private lemma pair_mem_graphEdge_rootExt_of_hasParent {g u w : V}
    (hp : HasParent hV g (graphPoint hV g)) :
    kuratowskiPair hV u w ∈ₛ graphEdge hV (rootExt hV g) ↔
      kuratowskiPair hV u w ∈ₛ graphEdge hV g ∨
        (u = freshElem hV (graphVert hV g) ∧
          w ∈ₛ graphChildren hV g (graphPoint hV g)) := by
  rw [rootExt_of_hasParent hV hp, graphEdge_mkGraph, setMem_unionSet_iff, setMem_cartProd_iff]
  refine or_congr_right ⟨?_, fun ⟨hu, hw⟩ ↦
    ⟨_, w, (setMem_singletonSet_iff hV).mpr hu, hw, rfl⟩⟩
  rintro ⟨x, y, hx, hy, heq⟩
  obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
  exact ⟨(setMem_singletonSet_iff hV).mp hx, hy⟩

/-- The root extension `rootExt hV g` of any APG `g` has a parentless point. -/
theorem hasParentlessPoint_rootExt {g : V} (hg : IsAPG hV g) :
    HasParentlessPoint hV (rootExt hV g) := by
  rw [hasParentlessPoint_iff]
  by_cases hp : HasParent hV g (graphPoint hV g)
  · rintro ⟨u, -, hed⟩
    have hpt : graphPoint hV (rootExt hV g) = freshElem hV (graphVert hV g) := by
      rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph]
    rw [hpt, pair_mem_graphEdge_rootExt_of_hasParent hV hp] at hed
    rcases hed with hed₀ | ⟨-, hch⟩
    · exact freshElem_not_setMem hV (graphVert hV g) (hg.edge_mem hed₀).2
    · exact freshElem_not_setMem hV (graphVert hV g) ((setMem_graphChildren_iff hV).mp hch).1
  · rwa [rootExt_of_not_hasParent hV hp]

/-- Idempotence of root extension on APGs: `(g^*)^* = g^*`. -/
theorem rootExt_idem {g : V} (hg : IsAPG hV g) :
    rootExt hV (rootExt hV g) = rootExt hV g :=
  rootExt_of_not_hasParent hV ((hasParentlessPoint_iff hV).mp (hasParentlessPoint_rootExt hV hg))

/-- The root extension `rootExt hV g` of any APG `g` is an APG. -/
theorem isAPG_rootExt {g : V} (hg : IsAPG hV g) : IsAPG hV (rootExt hV g) := by
  by_cases hp : HasParent hV g (graphPoint hV g)
  · let pStar := freshElem hV (graphVert hV g)
    let vStar := unionSet hV (graphVert hV g) (singletonSet hV pStar)
    let eStar := unionSet hV (graphEdge hV g)
      (cartProd hV (singletonSet hV pStar) (graphChildren hV g (graphPoint hV g)))
    have hrel : IsRelOn hV eStar vStar := (isRelOn_iff hV).mpr fun p hp_mem ↦ by
      rcases (setMem_unionSet_iff hV).mp hp_mem with hp₀ | hp₁
      · obtain ⟨u, w, hu, hw, rfl⟩ := ((isRelOn_iff hV).mp hg.edge_isRelOn) p hp₀
        exact ⟨u, w, (setMem_unionSet_iff hV).mpr (Or.inl hu),
          (setMem_unionSet_iff hV).mpr (Or.inl hw), rfl⟩
      · obtain ⟨u, w, hu, hw, rfl⟩ := (setMem_cartProd_iff hV).mp hp₁
        exact ⟨u, w, (setMem_unionSet_iff hV).mpr (Or.inr hu),
          (setMem_unionSet_iff hV).mpr (Or.inl ((setMem_graphChildren_iff hV).mp hw).1), rfl⟩
    have hpStar_mem : pStar ∈ₛ vStar :=
      (setMem_unionSet_iff hV).mpr (Or.inr ((setMem_singletonSet_iff hV).mpr rfl))
    have hreach_ne : ∀ b : V, b ∈ₛ graphVert hV g → b ≠ graphPoint hV g →
        ReachableInGraph hV (mkGraph hV vStar eStar pStar) pStar b := by
      intro b hb hbne
      obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := hg.reachable hb
      have hn_ne : n ≠ emptySet hV := fun h0 ↦ hbne (by rw [← hvn, h0, hv0])
      have h0_in_n : emptySet hV ∈ₛ n := by
        rcases mem_omegaSet_trichotomy hV (emptySet_mem_omegaSet hV) hn with h | h | h
        · exact h
        · exact False.elim (hn_ne h.symm)
        · exact False.elim (not_setMem_emptySet hV _ h)
      obtain ⟨wMap, hw0, hw_ne⟩ := repointPath_spec hV
        (B := graphVert hV (mkGraph hV vStar eStar pStar)) hn
        (by rw [graphVert_mkGraph]; exact hpStar_mem) hvMap
        (fun k hk _ ↦ by
          rw [graphVert_mkGraph, setMem_unionSet_iff]
          exact Or.inl (fnApp_mem_of_isMapInto hV hvMap hk).2)
      refine ⟨n, repointPath hV pStar n v, hn, wMap, hw0, ?_, fun k hk ↦ ?_⟩
      · rw [hw_ne n ((setMem_succSet_iff hV).mpr (Or.inr rfl)) hn_ne, hvn]
      · have hsk_ne : succSet hV k ≠ emptySet hV := fun h ↦
          not_setMem_emptySet hV k (h ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl))
        have hsk_mem : succSet hV k ∈ₛ succSet hV n := by
          rcases omegaSet_succ_mem_or_eq hV hn hk with h | h
          · exact (setMem_succSet_iff hV).mpr (Or.inl h)
          · exact (setMem_succSet_iff hV).mpr (Or.inr h)
        rw [graphEdge_mkGraph, setMem_unionSet_iff]
        by_cases hk0 : k = emptySet hV
        · subst hk0
          rw [hw0, hw_ne _ hsk_mem hsk_ne]
          refine Or.inr ((setMem_cartProd_iff hV).mpr ⟨pStar, _,
            (setMem_singletonSet_iff hV).mpr rfl, (setMem_graphChildren_iff hV).mpr
              ⟨(fnApp_mem_of_isMapInto hV hvMap hsk_mem).2, hv0 ▸ hvEdge _ h0_in_n⟩, rfl⟩)
        · rw [hw_ne k ((setMem_succSet_iff hV).mpr (Or.inl hk)) hk0, hw_ne _ hsk_mem hsk_ne]
          exact Or.inl (hvEdge k hk)
    rw [rootExt_of_hasParent hV hp]
    refine isAPG_mkGraph hV hrel hpStar_mem fun a ha ↦ ?_
    rcases (setMem_unionSet_iff hV).mp ha with ha₀ | ha₁
    · by_cases hane : a = graphPoint hV g
      · subst hane
        obtain ⟨u, hu, hu_ed⟩ := hp
        by_cases hup : u = graphPoint hV g
        · subst hup
          exact reachableInGraph_of_edge hV
            (by rw [graphVert_mkGraph]; exact hpStar_mem)
            (by rw [graphVert_mkGraph, setMem_unionSet_iff]; exact Or.inl hu)
            (by
              rw [graphEdge_mkGraph, setMem_unionSet_iff]
              exact Or.inr ((setMem_cartProd_iff hV).mpr ⟨pStar, _,
                (setMem_singletonSet_iff hV).mpr rfl,
                (setMem_graphChildren_iff hV).mpr ⟨hu, hu_ed⟩, rfl⟩))
        · exact reachableInGraph_step hV (hreach_ne u hu hup)
            (by rw [graphVert_mkGraph, setMem_unionSet_iff]; exact Or.inl ha₀)
            (by rw [graphEdge_mkGraph, setMem_unionSet_iff]; exact Or.inl hu_ed)
      · exact hreach_ne a ha₀ hane
    · rw [(setMem_singletonSet_iff hV).mp ha₁]
      exact reachableInGraph_self hV (by rw [graphVert_mkGraph]; exact hpStar_mem)
  · rwa [rootExt_of_not_hasParent hV hp]

/-- For any vertex `a ∈ₛ graphVert hV g`, the descendant subgraph of `a` in `rootExt hV g` agrees
with `descSubgraph hV g a`. -/
theorem descSubgraph_rootExt_of_mem {g a : V} (hg : IsAPG hV g) (ha : a ∈ₛ graphVert hV g)
    (hp : HasParent hV g (graphPoint hV g)) :
    descSubgraph hV (rootExt hV g) a = descSubgraph hV g a := by
  have hpStar_not : ¬ (freshElem hV (graphVert hV g) ∈ₛ graphVert hV g) :=
    freshElem_not_setMem hV (graphVert hV g)
  have hptStar : graphPoint hV (rootExt hV g) = freshElem hV (graphVert hV g) := by
    rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph]
  have hno_par : ¬ HasParent hV (rootExt hV g) (freshElem hV (graphVert hV g)) :=
    hptStar ▸ (hasParentlessPoint_iff hV).mp (hasParentlessPoint_rootExt hV hg)
  have hpath_iff : ∀ n b v : V,
      IsGraphPath hV (rootExt hV g) n a b v ↔ IsGraphPath hV g n a b v := by
    intro n b v
    constructor
    · rintro ⟨hn, hvMap, hv0, hvn, hvEdge⟩
      have hv_in_g : ∀ k : V, k ∈ₛ succSet hV n → fnApp hV v k ∈ₛ graphVert hV g := by
        intro k hk
        have hmem_ext := (fnApp_mem_of_isMapInto hV hvMap hk).2
        rcases (mem_graphVert_rootExt_of_hasParent hV hp).mp hmem_ext with hvg | heq
        · exact hvg
        · exfalso
          have hk_ne0 : k ≠ emptySet hV := fun hk0 ↦
            hpStar_not (by rw [← heq, hk0, hv0]; exact ha)
          have hk_om : k ∈ₛ omegaSet hV :=
            isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hn) k hk
          obtain ⟨j, -, rfl⟩ := (omegaSet_zero_or_succ hV hk_om).resolve_left hk_ne0
          have hjn : j ∈ₛ n := by
            rcases (setMem_succSet_iff hV).mp hk with hsn | hjeq
            · exact (mem_omegaSet_isTransitiveSet hV hn).mem_trans hsn
                ((setMem_succSet_iff hV).mpr (Or.inr rfl))
            · exact hjeq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)
          have hj_s : j ∈ₛ succSet hV n := (setMem_succSet_iff hV).mpr (Or.inl hjn)
          have hed := hvEdge j hjn
          rw [heq] at hed
          exact hno_par ⟨fnApp hV v j, (fnApp_mem_of_isMapInto hV hvMap hj_s).2, hed⟩
      refine ⟨hn, (isMapInto_iff hV).mpr
        ⟨fun p hpv ↦ ?_, fun x hx ↦ ((isMapInto_iff hV).mp hvMap).2 x hx⟩,
        hv0, hvn, fun k hk ↦ ?_⟩
      · obtain ⟨x, y, hx, -, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 p hpv
        have hy := fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hpv
        exact ⟨x, y, hx, hy ▸ hv_in_g x hx, rfl⟩
      · rcases (pair_mem_graphEdge_rootExt_of_hasParent hV hp).mp (hvEdge k hk) with hed | ⟨hu, -⟩
        · exact hed
        · have hvk := hv_in_g k ((setMem_succSet_iff hV).mpr (Or.inl hk))
          rw [hu] at hvk
          exact False.elim (hpStar_not hvk)
    · rintro ⟨hn, hvMap, hv0, hvn, hvEdge⟩
      refine ⟨hn, (isMapInto_iff hV).mpr
        ⟨fun p hpv ↦ ?_, fun x hx ↦ ((isMapInto_iff hV).mp hvMap).2 x hx⟩,
        hv0, hvn, fun k hk ↦ (pair_mem_graphEdge_rootExt_of_hasParent hV hp).mpr
          (Or.inl (hvEdge k hk))⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 p hpv
      exact ⟨x, y, hx, (mem_graphVert_rootExt_of_hasParent hV hp).mpr (Or.inl hy), rfl⟩
  have hreach_iff : ∀ b : V,
      ReachableInGraph hV (rootExt hV g) a b ↔ ReachableInGraph hV g a b :=
    fun b ↦ exists_congr fun n ↦ exists_congr fun v ↦ hpath_iff n b v
  have hvert_eq : graphVert hV (descSubgraph hV (rootExt hV g) a) =
      graphVert hV (descSubgraph hV g a) := by
    refine ext_of_model hV fun b ↦ ?_
    rw [setMem_graphVert_descSubgraph_iff, setMem_graphVert_descSubgraph_iff, hreach_iff]
    refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun ⟨hb, hr⟩ ↦
      ⟨(mem_graphVert_rootExt_of_hasParent hV hp).mpr (Or.inl hb), hr⟩⟩
    rcases hr with ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩
    exact ⟨hvn ▸ (fnApp_mem_of_isMapInto hV hvMap
      ((setMem_succSet_iff hV).mpr (Or.inr rfl))).2, ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩⟩
  have hedge_eq : graphEdge hV (descSubgraph hV (rootExt hV g) a) =
      graphEdge hV (descSubgraph hV g a) := by
    refine ext_of_model hV fun p ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · obtain ⟨u, w, hu, hw, rfl⟩ := ((isRelOn_iff hV).mp
        ((isDirectedGraph_descSubgraph hV (isAPG_rootExt hV hg).isDirectedGraph
          ((mem_graphVert_rootExt_of_hasParent hV hp).mpr (Or.inl ha))).edge_isRelOn)) p hm
      obtain ⟨hed, hu', hw'⟩ := (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hm
      rw [hvert_eq] at hu' hw'
      rcases (pair_mem_graphEdge_rootExt_of_hasParent hV hp).mp hed with hed₀ | ⟨hu_eq, -⟩
      · exact (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr ⟨hed₀, hu', hw'⟩
      · have hu_g := ((setMem_graphVert_descSubgraph_iff hV).mp hu').1
        rw [hu_eq] at hu_g
        exact False.elim (hpStar_not hu_g)
    · obtain ⟨u, w, hu, hw, rfl⟩ := ((isRelOn_iff hV).mp
        ((isDirectedGraph_descSubgraph hV hg.isDirectedGraph ha).edge_isRelOn)) p hm
      obtain ⟨hed, hu', hw'⟩ := (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hm
      rw [← hvert_eq] at hu' hw'
      exact (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr
        ⟨(pair_mem_graphEdge_rootExt_of_hasParent hV hp).mpr (Or.inl hed), hu', hw'⟩
  have hd₁ := (isDirectedGraph_descSubgraph hV (isAPG_rootExt hV hg).isDirectedGraph
    ((mem_graphVert_rootExt_of_hasParent hV hp).mpr (Or.inl ha))).mkGraph_eq
  have hd₂ := (isDirectedGraph_descSubgraph hV hg.isDirectedGraph ha).mkGraph_eq
  rw [← hd₁, ← hd₂, hvert_eq, hedge_eq, graphPoint_descSubgraph, graphPoint_descSubgraph]

/-- Every APG `g` satisfies `approxRel hV g (rootExt hV g)` ($G \approx G^*$). -/
theorem approxRel_rootExt {g : V} (hg : IsAPG hV g) : approxRel hV g (rootExt hV g) := by
  by_cases hp : HasParent hV g (graphPoint hV g)
  · have hch_eq : graphChildren hV (rootExt hV g) (graphPoint hV (rootExt hV g)) =
        graphChildren hV g (graphPoint hV g) := by
      have hpt : graphPoint hV (rootExt hV g) = freshElem hV (graphVert hV g) := by
        rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph]
      refine ext_of_model hV fun w ↦ ?_
      rw [hpt, setMem_graphChildren_iff, mem_graphVert_rootExt_of_hasParent hV hp,
        pair_mem_graphEdge_rootExt_of_hasParent hV hp]
      constructor
      · rintro ⟨_, hed₀ | ⟨-, hch⟩⟩
        · exact False.elim (freshElem_not_setMem hV (graphVert hV g) (hg.edge_mem hed₀).1)
        · exact hch
      · intro hch
        exact ⟨Or.inl ((setMem_graphChildren_iff hV).mp hch).1, Or.inr ⟨rfl, hch⟩⟩
    refine ⟨hg, isAPG_rootExt hV hg, fun a ha ↦ ?_, fun a' ha' ↦ ?_⟩
    · exact ⟨a, hch_eq.symm ▸ ha,
        (descSubgraph_rootExt_of_mem hV hg ((setMem_graphChildren_iff hV).mp ha).1 hp).symm⟩
    · rw [hch_eq] at ha'
      exact ⟨a', ha',
        (descSubgraph_rootExt_of_mem hV hg ((setMem_graphChildren_iff hV).mp ha').1 hp).symm⟩
  · rw [rootExt_of_not_hasParent hV hp]
    exact approxRel_refl hV hg

/-- Root-extended isomorphism relation $G \cong^* G'$ (`IsGraphIso hV (rootExt hV g)
(rootExt hV g')` on APGs). -/
def starIso (g g' : V) : Prop :=
  IsAPG hV g ∧ IsAPG hV g' ∧ IsGraphIso hV (rootExt hV g) (rootExt hV g')

@[simp]
theorem starIso_iff {g g' : V} :
    starIso hV g g' ↔ IsAPG hV g ∧ IsAPG hV g' ∧ IsGraphIso hV (rootExt hV g) (rootExt hV g') :=
  Iff.rfl

end RootExtSection

namespace BoundedFormula

/-- Universe-free formula asserting `xs r = rootExt hV (xs g)`. -/
def eqRootExtB {n : ℕ} (r g : Fin n) : Language.set.BoundedFormula Empty n :=
  let r11 : Fin 11 :=
    (0 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let posBody : Language.set.BoundedFormula Empty 3 :=
    letExistsB (eqGraphVertB (Fin.last 3) (1 : Fin 2).castSucc.castSucc)
      (letExistsB (eqGraphEdgeB (Fin.last 4) (1 : Fin 2).castSucc.castSucc.castSucc)
        (letExistsB (eqGraphChildrenB (Fin.last 5)
            (1 : Fin 2).castSucc.castSucc.castSucc.castSucc
            (Fin.last 2).castSucc.castSucc.castSucc)
          (letExistsB (isFreshElemB (Fin.last 6) (Fin.last 3).castSucc.castSucc.castSucc)
            (letExistsB (isPairSetB (Fin.last 7) (Fin.last 6).castSucc (Fin.last 6).castSucc)
              (letExistsB (isUnionB (Fin.last 8)
                  (Fin.last 3).castSucc.castSucc.castSucc.castSucc.castSucc
                  (Fin.last 7).castSucc)
                (letExistsB (isCartProdB (Fin.last 9) (Fin.last 7).castSucc.castSucc
                    (Fin.last 5).castSucc.castSucc.castSucc.castSucc)
                  (letExistsB (isUnionB (Fin.last 10)
                      (Fin.last 4).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
                      (Fin.last 9).castSucc)
                    (isTripleB r11 (Fin.last 8).castSucc.castSucc (Fin.last 10)
                      (Fin.last 6).castSucc.castSucc.castSucc.castSucc))))))))
  plug2 (letExistsB (eqGraphPointB (Fin.last 2) (1 : Fin 2).castSucc)
    ((hasParentB (1 : Fin 2).castSucc (Fin.last 2) ⊓ posBody) ⊔
      ((hasParentB (1 : Fin 2).castSucc (Fin.last 2)).not ⊓
        beq (0 : Fin 2).castSucc (1 : Fin 2).castSucc))) r g

@[simp]
theorem realize_eqRootExtB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (r g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqRootExtB r g).Realize v xs ↔ xs r = rootExt hV (xs g) := by
  simp only [eqRootExtB, realize_plug2, realize_letExistsB, realize_eqGraphPointB hV, realize_sup,
    realize_inf, realize_hasParentB hV, realize_eqGraphVertB hV, realize_eqGraphEdgeB hV,
    realize_eqGraphChildrenB hV, realize_isFreshElemB hV, realize_isPairSetB, realize_isUnionB,
    realize_isCartProdB hV, realize_isTripleB, realize_not, realize_beq, isKuratowskiPair_iff_eq hV,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨pg, hpg, ⟨hp, vg, rfl, eg, rfl, cg, rfl, pStar, rfl, sP, hsP, vS, hvS, cp, rfl, eS,
        heS, p, rfl, hr⟩ | ⟨hnp, hr⟩⟩
    · subst hpg
      have hsP_eq : sP = singletonSet hV (freshElem hV (graphVert hV (xs g))) :=
        ext_of_model hV fun z ↦ (hsP z).trans (by rw [setMem_singletonSet_iff, or_self])
      have hvS_eq : vS = unionSet hV (graphVert hV (xs g)) sP :=
        ext_of_model hV fun z ↦ (hvS z).trans (setMem_unionSet_iff hV).symm
      have heS_eq : eS = unionSet hV (graphEdge hV (xs g))
          (cartProd hV sP (graphChildren hV (xs g) (graphPoint hV (xs g)))) :=
        ext_of_model hV fun z ↦ (heS z).trans (setMem_unionSet_iff hV).symm
      rw [rootExt_of_hasParent hV hp, mkGraph_def, ← hsP_eq, ← hvS_eq, ← heS_eq, hr]
    · subst hpg; rw [rootExt_of_not_hasParent hV hnp, hr]
  · intro hr
    refine ⟨graphPoint hV (xs g), rfl, ?_⟩
    by_cases hp : HasParent hV (xs g) (graphPoint hV (xs g))
    · left
      let pStar := freshElem hV (graphVert hV (xs g))
      let sP := singletonSet hV pStar
      let vS := unionSet hV (graphVert hV (xs g)) sP
      let cp := cartProd hV sP (graphChildren hV (xs g) (graphPoint hV (xs g)))
      let eS := unionSet hV (graphEdge hV (xs g)) cp
      refine ⟨hp, _, rfl, _, rfl, _, rfl, pStar, rfl, sP, fun z ↦ ?_, vS,
        fun z ↦ setMem_unionSet_iff hV, cp, rfl, eS, fun z ↦ setMem_unionSet_iff hV,
        kuratowskiPair hV vS eS, rfl, ?_⟩
      · rw [setMem_singletonSet_iff, or_self]
      · rw [hr, rootExt_of_hasParent hV hp, mkGraph_def]
    · right
      exact ⟨hp, hr.trans (rootExt_of_not_hasParent hV hp)⟩

/-- Universe-free formula asserting `starIso hV (xs g) (xs g')`. -/
def starIsoB {n : ℕ} (g g' : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 (isAPGB (0 : Fin 2) ⊓ (isAPGB (1 : Fin 2) ⊓
    letExistsB (eqRootExtB (Fin.last 2) (0 : Fin 2).castSucc)
      (letExistsB (eqRootExtB (Fin.last 3) (1 : Fin 2).castSucc.castSucc)
        (isGraphIsoB (Fin.last 2).castSucc (Fin.last 3))))) g g'

@[simp]
theorem realize_starIsoB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g g' : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (starIsoB g g').Realize v xs ↔ starIso hV (xs g) (xs g') := by
  simp only [starIsoB, realize_plug2, realize_inf, realize_isAPGB hV, realize_letExistsB,
    realize_eqRootExtB hV, realize_isGraphIsoB hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, starIso_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, hr, _, hr', hiso⟩ ↦ hr ▸ hr' ▸ hiso, fun hiso ↦ ⟨_, rfl, _, rfl, hiso⟩⟩

end BoundedFormula

theorem UniformFODef.eq_rootExt {n : ℕ} (r g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs r = rootExt hV (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.eqRootExtB r g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_eqRootExtB hV r g _ _

theorem UniformFODef.starIso {n : ℕ} (g g' : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ starIso hV (xs g) (xs g')) :=
  (UniformFODef.of_formula (BoundedFormula.starIsoB g g')).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_starIsoB hV g g' _ _

/-! ### 5. Maximum bisimulation ($\equiv_{\mathrm{M}}$) and Aczel's $\mathrm{AFA}$ -/

/-- Maximum bisimulation $G \equiv_{\mathrm{M}} G'$ on APGs inside `V`, witnessed by an internal
bisimulation set `b` on `G[G] ∪ G'[G']`. -/
def maxBisim {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) (g g' : V) : Prop :=
  IsAPG hV g ∧ IsAPG hV g' ∧
    ∃ b : V, IsBisimRelOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
      kuratowskiPair hV g g' ∈ₛ b

@[simp] theorem maxBisim_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {g g' : V} : maxBisim hV g g' ↔ IsAPG hV g ∧ IsAPG hV g' ∧
      ∃ b : V, IsBisimRelOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        kuratowskiPair hV g g' ∈ₛ b := Iff.rfl

namespace BoundedFormula

/-- Universe-free formula asserting `maxBisim hV (xs g) (xs g')`. -/
def maxBisimB {n : ℕ} (g g' : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 (isAPGB (0 : Fin 2) ⊓ (isAPGB (1 : Fin 2) ⊓
    letExistsB (eqDescSubgraphSetB (Fin.last 2) (0 : Fin 2).castSucc)
      (letExistsB (eqDescSubgraphSetB (Fin.last 3) (1 : Fin 2).castSucc.castSucc)
        (letExistsB (isUnionB (Fin.last 4) (Fin.last 2).castSucc.castSucc (Fin.last 3).castSucc)
          ((isBisimRelOnB (Fin.last 5) (Fin.last 4).castSucc ⊓
            isAppliedB (Fin.last 5) (0 : Fin 2).castSucc.castSucc.castSucc.castSucc
              (1 : Fin 2).castSucc.castSucc.castSucc.castSucc).ex))))) g g'

@[simp] theorem realize_maxBisimB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g g' : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (maxBisimB g g').Realize v xs ↔ maxBisim hV (xs g) (xs g') := by
  simp only [maxBisimB, realize_plug2, realize_inf, realize_isAPGB hV, realize_letExistsB,
    realize_eqDescSubgraphSetB hV, realize_isUnionB, realize_ex, realize_isBisimRelOnB hV,
    realize_isAppliedB, isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, maxBisim_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨sg, rfl, sg', rfl, u, hu, b, hb, _, hmem, rfl⟩
    have hu_eq : u = unionSet hV (descSubgraphSet hV (xs g)) (descSubgraphSet hV (xs g')) :=
      ext_of_model hV fun z ↦ (hu z).trans (setMem_unionSet_iff hV).symm
    exact ⟨b, hu_eq ▸ hb, hmem⟩
  · rintro ⟨b, hb, hmem⟩
    exact ⟨_, rfl, _, rfl, _, fun z ↦ setMem_unionSet_iff hV, b, hb, _, hmem, rfl⟩

end BoundedFormula

theorem UniformFODef.maxBisim {n : ℕ} (g g' : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ maxBisim hV (xs g) (xs g')) :=
  (UniformFODef.of_formula (BoundedFormula.maxBisimB g g')).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_maxBisimB hV g g' _ _

section MaxBisimProps

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma mem_descSubgraphSet_self {g : V} (hg : IsAPG hV g) : g ∈ₛ descSubgraphSet hV g :=
  (setMem_descSubgraphSet_iff hV).mpr
    ⟨graphPoint hV g, hg.point_mem, (descSubgraph_point hV hg).symm⟩

private lemma isAPG_of_mem_descSubgraphSet {g h : V} (hg : IsAPG hV g)
    (hh : h ∈ₛ descSubgraphSet hV g) : IsAPG hV h := by
  obtain ⟨a, ha, rfl⟩ := (setMem_descSubgraphSet_iff hV).mp hh
  exact isAPG_descSubgraph hV hg.isDirectedGraph ha

private lemma descSubgraph_mem_descSubgraphSet {g h a : V} (hg : IsAPG hV g)
    (hh : h ∈ₛ descSubgraphSet hV g) (ha : a ∈ₛ graphVert hV h) :
    descSubgraph hV h a ∈ₛ descSubgraphSet hV g := by
  obtain ⟨x, hx, rfl⟩ := (setMem_descSubgraphSet_iff hV).mp hh
  rw [descSubgraph_descSubgraph hV hg.isDirectedGraph hx ha]
  exact (setMem_descSubgraphSet_iff hV).mpr
    ⟨a, ((setMem_graphVert_descSubgraph_iff hV).mp ha).1, rfl⟩

/-- Maximality of `maxBisim`: every first-order definable bisimulation `sim` on APGs in `V` is
contained in `maxBisim hV`. -/
theorem maxBisim_of_isBisimGraphRel {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hbisim : IsBisimGraphRel hV sim) {g g' : V} (h : sim g g') : maxBisim hV g g' := by
  obtain ⟨hg, hg'⟩ := hbisim.1 g g' h
  let S := unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')
  have hS_apg : ∀ x : V, x ∈ₛ S → IsAPG hV x := fun x hx ↦ by
    rcases (setMem_unionSet_iff hV).mp hx with hx₁ | hx₂
    · exact isAPG_of_mem_descSubgraphSet hV hg hx₁
    · exact isAPG_of_mem_descSubgraphSet hV hg' hx₂
  have hS_closed : ∀ x a : V, x ∈ₛ S → a ∈ₛ graphVert hV x → descSubgraph hV x a ∈ₛ S :=
    fun x a hx ha ↦ by
      rcases (setMem_unionSet_iff hV).mp hx with hx₁ | hx₂
      · exact (setMem_unionSet_iff hV).mpr (Or.inl (descSubgraph_mem_descSubgraphSet hV hg hx₁ ha))
      · exact (setMem_unionSet_iff hV).mpr (Or.inr (descSubgraph_mem_descSubgraphSet hV hg' hx₂ ha))
  have hP : FODefOn V (fun xs : Fin 1 → V ↦
      ∃ u w : V, xs 0 = kuratowskiPair hV u w ∧ sim u w) :=
    ((FODefOn.eq_kuratowskiPair hV 0 1 2).and (hdef.relabel ![1, 2])).ex.ex.congr fun _ ↦ Iff.rfl
  let b := FODefOn.sepSet hV hP ![] (cartProd hV S S)
  have hmem_b : ∀ u w : V, kuratowskiPair hV u w ∈ₛ b ↔ u ∈ₛ S ∧ w ∈ₛ S ∧ sim u w := by
    intro u w; rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]
    constructor
    · rintro ⟨⟨u', w', hu', hw', heq₁⟩, u'', w'', heq₂, hsim⟩
      change kuratowskiPair hV u w = kuratowskiPair hV u'' w'' at heq₂
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq₁
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq₂
      exact ⟨hu', hw', hsim⟩
    · rintro ⟨hu, hw, hsim⟩; exact ⟨⟨u, w, hu, hw, rfl⟩, u, w, rfl, hsim⟩
  have hrel : IsRelOn hV b S := (isRelOn_iff hV).mpr fun p hp ↦
    (setMem_cartProd_iff hV).mp ((FODefOn.setMem_sepSet_iff).mp hp).1
  refine ⟨hg, hg', b, ⟨hS_apg, hrel, fun u w huw ↦ ?_⟩,
    (hmem_b g g').mpr ⟨(setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV hg)),
      (setMem_unionSet_iff hV).mpr (Or.inr (mem_descSubgraphSet_self hV hg')), h⟩⟩
  obtain ⟨hu, hw, hsim⟩ := (hmem_b u w).mp huw
  obtain ⟨hfwd, hbwd⟩ := hbisim.2 u w hsim
  refine ⟨fun a ha ↦ ?_, fun a' ha' ↦ ?_⟩
  · obtain ⟨a', ha', hs'⟩ := hfwd a ha
    exact ⟨a', ha', (hmem_b _ _).mpr ⟨hS_closed u a hu ((setMem_graphChildren_iff hV).mp ha).1,
      hS_closed w a' hw ((setMem_graphChildren_iff hV).mp ha').1, hs'⟩⟩
  · obtain ⟨a, ha, hs'⟩ := hbwd a' ha'
    exact ⟨a, ha, (hmem_b _ _).mpr ⟨hS_closed u a hu ((setMem_graphChildren_iff hV).mp ha).1,
      hS_closed w a' hw ((setMem_graphChildren_iff hV).mp ha').1, hs'⟩⟩

/-- Formula-level specialization of `maxBisim_of_isBisimGraphRel`. -/
theorem maxBisim_of_formula_isBisimGraphRel (φ : Language.set.BoundedFormula Empty 2)
    (hbisim : IsBisimGraphRel hV (fun x y ↦ φ.Realize Empty.elim ![x, y])) {g g' : V}
    (h : φ.Realize Empty.elim ![g, g']) : maxBisim hV g g' :=
  maxBisim_of_isBisimGraphRel hV ((FODefOn.of_formula φ).congr fun xs ↦ by
    have hxs : (![xs 0, xs 1] : Fin 2 → V) = xs :=
      funext (Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j))
    rw [hxs]) hbisim h

/-- `maxBisim hV` is itself a bisimulation on APGs. -/
theorem isBisimGraphRel_maxBisim : IsBisimGraphRel hV (maxBisim hV) := by
  refine ⟨fun g g' h ↦ ⟨h.1, h.2.1⟩, fun g g' ⟨hg, hg', b, hb, hmem⟩ ↦ ?_⟩
  have hrestrict : ∀ u w : V, u ∈ₛ descSubgraphSet hV g → w ∈ₛ descSubgraphSet hV g' →
      kuratowskiPair hV u w ∈ₛ b → maxBisim hV u w := by
    intro u w hu hw huw
    have hu_apg := isAPG_of_mem_descSubgraphSet hV hg hu
    have hw_apg := isAPG_of_mem_descSubgraphSet hV hg' hw
    let S₁ := unionSet hV (descSubgraphSet hV u) (descSubgraphSet hV w)
    let b₁ := interSet hV b (cartProd hV S₁ S₁)
    have hS₁_sub : ∀ x : V, x ∈ₛ S₁ →
        x ∈ₛ unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g') := by
      intro x hx; rcases (setMem_unionSet_iff hV).mp hx with hx₁ | hx₂
      · obtain ⟨c, hc, rfl⟩ := (setMem_descSubgraphSet_iff hV).mp hx₁
        exact (setMem_unionSet_iff hV).mpr (Or.inl (descSubgraph_mem_descSubgraphSet hV hg hu hc))
      · obtain ⟨c, hc, rfl⟩ := (setMem_descSubgraphSet_iff hV).mp hx₂
        exact (setMem_unionSet_iff hV).mpr (Or.inr (descSubgraph_mem_descSubgraphSet hV hg' hw hc))
    have hS₁_closed : ∀ x c : V, x ∈ₛ S₁ → c ∈ₛ graphVert hV x → descSubgraph hV x c ∈ₛ S₁ :=
      fun x c hx hc ↦ by
        rcases (setMem_unionSet_iff hV).mp hx with hx₁ | hx₂
        · exact (setMem_unionSet_iff hV).mpr
            (Or.inl (descSubgraph_mem_descSubgraphSet hV hu_apg hx₁ hc))
        · exact (setMem_unionSet_iff hV).mpr
            (Or.inr (descSubgraph_mem_descSubgraphSet hV hw_apg hx₂ hc))
    have hpair_b₁ : ∀ x y : V,
        kuratowskiPair hV x y ∈ₛ b₁ ↔ kuratowskiPair hV x y ∈ₛ b ∧ x ∈ₛ S₁ ∧ y ∈ₛ S₁ := by
      intro x y; rw [setMem_interSet_iff, setMem_cartProd_iff]
      refine and_congr_right fun _ ↦ ⟨?_, fun ⟨hx, hy⟩ ↦ ⟨x, y, hx, hy, rfl⟩⟩
      rintro ⟨x', y', hx', hy', heq⟩
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq; exact ⟨hx', hy'⟩
    have hb₁_rel : IsRelOn hV b₁ S₁ := (isRelOn_iff hV).mpr fun p hp ↦
      (setMem_cartProd_iff hV).mp ((setMem_interSet_iff hV).mp hp).2
    refine ⟨hu_apg, hw_apg, b₁, ⟨fun x hx ↦ hb.1 x (hS₁_sub x hx), hb₁_rel, fun x y hxy ↦ ?_⟩,
      (hpair_b₁ u w).mpr ⟨huw,
        (setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV hu_apg)),
        (setMem_unionSet_iff hV).mpr (Or.inr (mem_descSubgraphSet_self hV hw_apg))⟩⟩
    obtain ⟨hxy_b, hx_S₁, hy_S₁⟩ := (hpair_b₁ x y).mp hxy
    obtain ⟨hfwd, hbwd⟩ := hb.2.2 x y hxy_b
    refine ⟨fun c hc ↦ ?_, fun c' hc' ↦ ?_⟩
    · obtain ⟨c', hc', hcb⟩ := hfwd c hc
      exact ⟨c', hc', (hpair_b₁ _ _).mpr ⟨hcb,
        hS₁_closed x c hx_S₁ ((setMem_graphChildren_iff hV).mp hc).1,
        hS₁_closed y c' hy_S₁ ((setMem_graphChildren_iff hV).mp hc').1⟩⟩
    · obtain ⟨c, hc, hcb⟩ := hbwd c' hc'
      exact ⟨c, hc, (hpair_b₁ _ _).mpr ⟨hcb,
        hS₁_closed x c hx_S₁ ((setMem_graphChildren_iff hV).mp hc).1,
        hS₁_closed y c' hy_S₁ ((setMem_graphChildren_iff hV).mp hc').1⟩⟩
  obtain ⟨hfwd, hbwd⟩ := hb.2.2 g g' hmem
  refine ⟨fun a ha ↦ ?_, fun b' hb' ↦ ?_⟩
  · obtain ⟨a', ha', hpair⟩ := hfwd a ha
    exact ⟨a', ha', hrestrict _ _
      ((setMem_descSubgraphSet_iff hV).mpr ⟨a, ((setMem_graphChildren_iff hV).mp ha).1, rfl⟩)
      ((setMem_descSubgraphSet_iff hV).mpr ⟨a', ((setMem_graphChildren_iff hV).mp ha').1, rfl⟩)
      hpair⟩
  · obtain ⟨a, ha, hpair⟩ := hbwd b' hb'
    exact ⟨a, ha, hrestrict _ _
      ((setMem_descSubgraphSet_iff hV).mpr ⟨a, ((setMem_graphChildren_iff hV).mp ha).1, rfl⟩)
      ((setMem_descSubgraphSet_iff hV).mpr ⟨b', ((setMem_graphChildren_iff hV).mp hb').1, rfl⟩)
      hpair⟩

/-- `maxBisim hV` is a regular graph relation on APGs. -/
theorem isRegularGraphRel_maxBisim : IsRegularGraphRel hV (maxBisim hV) := by
  have hap : ∀ g g' : V, approxRel hV g g' → maxBisim hV g g' := fun g g' h ↦
    maxBisim_of_isBisimGraphRel hV ((UniformFODef.approxRel 0 1).foDefOn V hV)
      (isBisimGraphRel_approxRel hV) h
  have hiso : ∀ g g' : V, IsGraphIso hV g g' → maxBisim hV g g' := fun g g' h ↦
    maxBisim_of_isBisimGraphRel hV ((UniformFODef.isGraphIso 0 1).foDefOn V hV)
      (isBisimGraphRel_isGraphIso hV) h
  have hsymm : ∀ g g' : V, maxBisim hV g g' → maxBisim hV g' g := fun g g' h ↦
    maxBisim_of_isBisimGraphRel hV (sim := fun x y ↦ maxBisim hV y x)
      ((UniformFODef.maxBisim 1 0).foDefOn V hV) (isBisimGraphRel_maxBisim hV).symm h
  have htrans : ∀ g₁ g₂ g₃ : V, maxBisim hV g₁ g₂ → maxBisim hV g₂ g₃ → maxBisim hV g₁ g₃ := by
    have hdef_comp : FODefOn V (fun xs : Fin 2 → V ↦
        ∃ y : V, maxBisim hV (xs 0) y ∧ maxBisim hV y (xs 1)) :=
      (((UniformFODef.maxBisim (n := 3) 0 2).and
        (UniformFODef.maxBisim 2 1)).ex.foDefOn V hV).congr fun _ ↦ Iff.rfl
    exact fun g₁ g₂ g₃ h₁₂ h₂₃ ↦ maxBisim_of_isBisimGraphRel hV hdef_comp
      ((isBisimGraphRel_maxBisim hV).comp (isBisimGraphRel_maxBisim hV)) ⟨g₂, h₁₂, h₂₃⟩
  exact ⟨fun g g' h ↦ ⟨h.1, h.2.1⟩, fun g hg ↦ hiso g g (isGraphIso_refl hV hg),
    hsymm, htrans, hap, hiso⟩

end MaxBisimProps

/-- Aczel's Anti-Foundation Axiom $\mathrm{AFA} := \mathrm{AFA}^{\equiv_{\mathrm{M}}}$. -/
def AFA {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) : Prop :=
  IsAFASim hV (maxBisim hV)

@[simp] theorem afa_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) :
    AFA hV ↔ IsAFASim hV (maxBisim hV) := Iff.rfl

/-- Universe-free sentence expressing Aczel's $\mathrm{AFA}$. -/
def afaSentence : Language.set.Sentence :=
  afaSimSentence (BoundedFormula.maxBisimB 0 1)

@[simp] theorem realize_afaSentence {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) : (V ⊨ afaSentence) ↔ AFA hV := by
  rw [afaSentence, realize_afaSimSentence hV, afa_iff, isAFASim_iff, isAFASim_iff]
  exact forall_congr' fun g ↦ imp_congr_right fun _ ↦ iff_congr Iff.rfl
    ⟨fun h ↦ ⟨h.1, fun a₁ a₂ ha₁ ha₂ hm ↦ h.2 a₁ a₂ ha₁ ha₂
        ((BoundedFormula.realize_maxBisimB hV 0 1 Empty.elim ![_, _]).mpr hm)⟩,
     fun h ↦ ⟨h.1, fun a₁ a₂ ha₁ ha₂ hm ↦ h.2 a₁ a₂ ha₁ ha₂
        ((BoundedFormula.realize_maxBisimB hV 0 1 Empty.elim ![_, _]).mp hm)⟩⟩

end FirstOrder.Language
