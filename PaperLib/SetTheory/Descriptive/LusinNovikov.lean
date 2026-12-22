module

public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Borel Linear Orders, Finite Subsets, and Bounded-Section Lusin–Novikov Uniformization

This module develops canonical Borel linear orders and Borel minima on standard Borel spaces via
`MeasureTheory.embeddingReal`, transfers `StandardBorelSpace` along measurable embeddings, equips
the space `Descriptive.BorelFinset X` of finite subsets of a standard Borel space $X$ with a
canonical standard Borel structure, proves the Borel measurability of cardinality, sorted element
indexing, membership, bounded quantifiers, `BorelFinset`-valued maps, and coordinate swap, and
establishes the bounded-section Lusin–Novikov domain measurability, uniformization, and Borel
graph-covering theorems via the Lusin–Souslin injective image theorem
(`MeasurableSet.image_of_measurable_injOn`).

## Main declarations

- `Descriptive.BorelLE`, `Descriptive.BorelLT`, `Descriptive.borelLinearOrder`,
  `Descriptive.measurableSet_borelLE`, `Descriptive.measurableSet_borelLT`,
  `Measurable.measurableSet_borelLE`, `Measurable.measurableSet_borelLT`,
  `Measurable.measurableSet_eq_of_standardBorel`: canonical Borel weak and strict linear orders on
  a standard Borel space $X$ pulled back from $\mathbb{R}$ along `MeasureTheory.embeddingReal X`,
  and measurability of order graphs and equalizers.
- `Descriptive.borelMin`, `Descriptive.existsUnique_mem_forall_borelLE`,
  `Descriptive.borelMin_mem`, `Descriptive.borelLE_borelMin`,
  `Descriptive.borelMin_eq_of_mem_of_forall_borelLE`: unique $\le_{\mathrm{B}}$-minimal element of
  any nonempty finite subset of a standard Borel space.
- `MeasurableEmbedding.standardBorel`, `Descriptive.BorelFinset`, `Descriptive.BorelFinset.card`,
  `Descriptive.finsetBorelCode`, `Descriptive.instMeasurableSpaceBorelFinset`,
  `Descriptive.measurableEmbedding_finsetBorelCode`,
  `Descriptive.instStandardBorelSpaceBorelFinset`, `Descriptive.standardBorelSpace_borelFinset`:
  transfer of `StandardBorelSpace` along measurable embeddings and the standard Borel space
  `BorelFinset X` of finite subsets of $X$.
- `Descriptive.finsetBorelElem`, `Descriptive.measurable_borelFinsetCard`,
  `Descriptive.measurable_finsetBorelElem`, `Measurable.measurableSet_mem_borelFinset`,
  `Measurable.measurableSet_exists_mem_borelFinset`,
  `Measurable.measurableSet_forall_mem_borelFinset`,
  `Descriptive.measurable_borelFinset_of_measurableSet_mem`, `Descriptive.borelFinsetSwap`,
  `Descriptive.measurable_borelFinsetSwap`: Borel measurability of sorted element indexing,
  cardinality, membership, bounded quantifiers, `BorelFinset`-valued maps, and coordinate swap.
- `Descriptive.verticalSection`, `Descriptive.orderedSectionTupleSet`,
  `Descriptive.borelSectionSelector`, `Descriptive.borelSectionFn`,
  `MeasurableSet.setOf_encard_verticalSection_le`,
  `MeasurableSet.setOf_encard_verticalSection_eq`,
  `MeasurableSet.setOf_le_encard_verticalSection`,
  `MeasurableSet.fst_image_of_encard_verticalSection_le`,
  `MeasurableSet.measurable_borelSectionSelector`, `MeasurableSet.measurable_borelSectionFn`,
  `Descriptive.range_borelSectionFn_eq_verticalSection`,
  `Descriptive.eq_iUnion_graph_borelSectionFn`: vertical sections, ordered $k$-tuple section sets,
  bounded-section Lusin–Novikov domain measurability, measurable section selectors, and finite Borel
  graph decomposition.

## References

* Riccardo Camerlo, Carla Massaza, *Reducibility by polynomial functions*, arXiv:2301.12771
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
open MeasureTheory
namespace Descriptive
section BorelLinearOrder
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
/-- On a standard Borel space `X`, the canonical Borel weak linear order `BorelLE x y` holds iff
`MeasureTheory.embeddingReal X x ≤ MeasureTheory.embeddingReal X y`. -/
def BorelLE (x y : X) : Prop := embeddingReal X x ≤ embeddingReal X y

theorem borelLE_def (x y : X) : BorelLE x y = (embeddingReal X x ≤ embeddingReal X y) := rfl

@[simp, grind =] theorem borelLE_iff {x y : X} :
    BorelLE x y ↔ embeddingReal X x ≤ embeddingReal X y := Iff.rfl

/-- On a standard Borel space `X`, the canonical Borel strict linear order `BorelLT x y` holds iff
`MeasureTheory.embeddingReal X x < MeasureTheory.embeddingReal X y`. -/
def BorelLT (x y : X) : Prop := embeddingReal X x < embeddingReal X y

theorem borelLT_def (x y : X) : BorelLT x y = (embeddingReal X x < embeddingReal X y) := rfl

@[simp, grind =] theorem borelLT_iff {x y : X} :
    BorelLT x y ↔ embeddingReal X x < embeddingReal X y := Iff.rfl

/-- Reflexivity of the canonical Borel weak linear order `BorelLE`. -/
theorem borelLE_refl (x : X) : BorelLE x x := le_rfl

/-- Transitivity of the canonical Borel weak linear order `BorelLE`. -/
theorem borelLE_trans {x y z : X} (hxy : BorelLE x y) (hyz : BorelLE y z) : BorelLE x z :=
  le_trans hxy hyz

/-- Antisymmetry of the canonical Borel weak linear order `BorelLE`. -/
theorem borelLE_antisymm {x y : X} (hxy : BorelLE x y) (hyx : BorelLE y x) : x = y :=
  (measurableEmbedding_embeddingReal X).injective (le_antisymm hxy hyx)

/-- Totality of the canonical Borel weak linear order `BorelLE`. -/
theorem borelLE_total (x y : X) : BorelLE x y ∨ BorelLE y x :=
  le_total (embeddingReal X x) (embeddingReal X y)

/-- Irreflexivity of the canonical Borel strict linear order `BorelLT`. -/
theorem borelLT_irrefl (x : X) : ¬ BorelLT x x := lt_irrefl (embeddingReal X x)

/-- Transitivity of the canonical Borel strict linear order `BorelLT`. -/
theorem borelLT_trans {x y z : X} (hxy : BorelLT x y) (hyz : BorelLT y z) : BorelLT x z :=
  lt_trans hxy hyz

/-- Asymmetry of the canonical Borel strict linear order `BorelLT`. -/
theorem borelLT_asymm {x y : X} (hxy : BorelLT x y) : ¬ BorelLT y x := lt_asymm hxy

/-- Characterization of `BorelLT` via `BorelLE` and negation of the reverse inequality. -/
theorem borelLT_iff_borelLE_and_not_borelLE {x y : X} :
    BorelLT x y ↔ BorelLE x y ∧ ¬ BorelLE y x := lt_iff_le_not_ge

/-- Characterization of `BorelLT` via `BorelLE` and inequality. -/
theorem borelLT_iff_borelLE_and_ne {x y : X} : BorelLT x y ↔ BorelLE x y ∧ x ≠ y := by
  simp only [borelLT_iff, borelLE_iff, lt_iff_le_and_ne, ne_eq,
    (measurableEmbedding_embeddingReal X).injective.eq_iff]

/-- Characterization of `BorelLE` as the disjunction of `BorelLT` and equality. -/
theorem borelLE_iff_borelLT_or_eq {x y : X} : BorelLE x y ↔ BorelLT x y ∨ x = y := by
  simp only [borelLE_iff, borelLT_iff, le_iff_lt_or_eq,
    (measurableEmbedding_embeddingReal X).injective.eq_iff]

/-- Trichotomy of the canonical Borel strict linear order `BorelLT`. -/
theorem borelLT_trichotomy (x y : X) : BorelLT x y ∨ x = y ∨ BorelLT y x := by
  rcases lt_trichotomy (embeddingReal X x) (embeddingReal X y) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl ((measurableEmbedding_embeddingReal X).injective heq))
  · exact Or.inr (Or.inr hgt)

/-- Negation of `BorelLE x y` is equivalent to `BorelLT y x`. -/
theorem not_borelLE {x y : X} : ¬ BorelLE x y ↔ BorelLT y x := not_le

/-- Negation of `BorelLT x y` is equivalent to `BorelLE y x`. -/
theorem not_borelLT {x y : X} : ¬ BorelLT x y ↔ BorelLE y x := not_lt

/-- Strict Borel inequality implies weak Borel inequality. -/
theorem borelLE_of_borelLT {x y : X} (h : BorelLT x y) : BorelLE x y := le_of_lt h

/-- Strict Borel inequality implies inequality. -/
theorem ne_of_borelLT {x y : X} (h : BorelLT x y) : x ≠ y := (borelLT_iff_borelLE_and_ne.mp h).2

variable (X) in
/-- Canonical `LinearOrder` structure on a standard Borel space `X` induced by
`MeasureTheory.embeddingReal X`. -/
@[instance_reducible] noncomputable def borelLinearOrder : LinearOrder X where
  le := BorelLE
  lt := BorelLT
  le_refl := borelLE_refl
  le_trans _ _ _ := borelLE_trans
  le_antisymm _ _ := borelLE_antisymm
  le_total := borelLE_total
  lt_iff_le_not_ge _ _ := borelLT_iff_borelLE_and_not_borelLE
  toDecidableLE x y := Classical.propDecidable (BorelLE x y)
  toDecidableEq x y := Classical.propDecidable (x = y)
  toDecidableLT x y := Classical.propDecidable (BorelLT x y)

/-- On a standard Borel space `X`, `{p : X × X | BorelLE p.1 p.2}` is measurable in `X × X`. -/
theorem measurableSet_borelLE : MeasurableSet {p : X × X | BorelLE p.1 p.2} :=
  measurableSet_le ((measurable_embeddingReal X).comp measurable_fst)
    ((measurable_embeddingReal X).comp measurable_snd)

/-- On a standard Borel space `X`, `{p : X × X | BorelLT p.1 p.2}` is measurable in `X × X`. -/
theorem measurableSet_borelLT : MeasurableSet {p : X × X | BorelLT p.1 p.2} :=
  measurableSet_lt ((measurable_embeddingReal X).comp measurable_fst)
    ((measurable_embeddingReal X).comp measurable_snd)

/-- For measurable maps `f, g : α → X` into a standard Borel space `X`,
`{a : α | BorelLE (f a) (g a)}` is measurable. -/
theorem _root_.Measurable.measurableSet_borelLE {α : Type*} [MeasurableSpace α] {f g : α → X}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a : α | BorelLE (f a) (g a)} :=
  measurableSet_le ((measurable_embeddingReal X).comp hf) ((measurable_embeddingReal X).comp hg)

/-- For measurable maps `f, g : α → X` into a standard Borel space `X`,
`{a : α | BorelLT (f a) (g a)}` is measurable. -/
theorem _root_.Measurable.measurableSet_borelLT {α : Type*} [MeasurableSpace α] {f g : α → X}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a : α | BorelLT (f a) (g a)} :=
  measurableSet_lt ((measurable_embeddingReal X).comp hf) ((measurable_embeddingReal X).comp hg)

/-- For measurable maps `f, g : α → X` into a standard Borel space `X`, the equalizer
`{a : α | f a = g a}` is measurable. -/
theorem _root_.Measurable.measurableSet_eq_of_standardBorel {α : Type*} [MeasurableSpace α]
    {f g : α → X} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a : α | f a = g a} := by
  have heq : {a : α | f a = g a} =
      {a : α | BorelLE (f a) (g a)} ∩ {a : α | BorelLE (g a) (f a)} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨h ▸ borelLE_refl _, h ▸ borelLE_refl _⟩, fun ⟨h₁, h₂⟩ ↦ borelLE_antisymm h₁ h₂⟩
  exact heq ▸ (hf.measurableSet_borelLE hg).inter (hg.measurableSet_borelLE hf)

/-- Canonical Borel minimum `borelMin s` of `s : Set X` on a nonempty standard Borel space `X`,
selecting the `BorelLE`-least element of `s` whenever one exists. -/
noncomputable def borelMin [Nonempty X] (s : Set X) : X :=
  Classical.epsilon (fun m : X ↦ m ∈ s ∧ ∀ x ∈ s, BorelLE m x)

theorem borelMin_def [Nonempty X] (s : Set X) :
    borelMin s = Classical.epsilon (fun m : X ↦ m ∈ s ∧ ∀ x ∈ s, BorelLE m x) := rfl

/-- Every nonempty finite subset `s` of a standard Borel space `X` admits a unique
`BorelLE`-minimal element. -/
theorem existsUnique_mem_forall_borelLE {s : Set X} (hne : s.Nonempty) (hfin : s.Finite) :
    ∃! m : X, m ∈ s ∧ ∀ x ∈ s, BorelLE m x := by
  let _ : LinearOrder X := borelLinearOrder X
  have hfin_ne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  exact ⟨hfin.toFinset.min' hfin_ne,
    ⟨hfin.mem_toFinset.mp (Finset.min'_mem _ hfin_ne),
      fun x hx ↦ Finset.min'_le _ x (hfin.mem_toFinset.mpr hx)⟩,
    fun y ⟨hys, hyle⟩ ↦
      borelLE_antisymm (hyle _ (hfin.mem_toFinset.mp (Finset.min'_mem _ hfin_ne)))
        (Finset.min'_le _ y (hfin.mem_toFinset.mpr hys))⟩

/-- For any nonempty finite subset `s` of a nonempty standard Borel space `X`, `borelMin s ∈ s`. -/
theorem borelMin_mem [Nonempty X] {s : Set X} (hne : s.Nonempty) (hfin : s.Finite) :
    borelMin s ∈ s := (Classical.epsilon_spec (existsUnique_mem_forall_borelLE hne hfin).exists).1

/-- For any nonempty finite subset `s` of a nonempty standard Borel space `X` and `x ∈ s`,
`BorelLE (borelMin s) x`. -/
theorem borelLE_borelMin [Nonempty X] {s : Set X} (hne : s.Nonempty) (hfin : s.Finite) {x : X}
    (hx : x ∈ s) : BorelLE (borelMin s) x :=
  (Classical.epsilon_spec (existsUnique_mem_forall_borelLE hne hfin).exists).2 x hx

/-- Uniqueness characterization of `borelMin s`: if `m ∈ s` satisfies `BorelLE m x` for all
`x ∈ s`, then `borelMin s = m`. -/
theorem borelMin_eq_of_mem_of_forall_borelLE [Nonempty X] {s : Set X} {m : X} (hm : m ∈ s)
    (hle : ∀ x ∈ s, BorelLE m x) : borelMin s = m := by
  have hex : ∃ y : X, y ∈ s ∧ ∀ x ∈ s, BorelLE y x := ⟨m, hm, hle⟩
  have hspec := Classical.epsilon_spec hex
  exact borelLE_antisymm (hspec.2 m hm) (hle (borelMin s) hspec.1)

@[simp, grind =] theorem borelMin_singleton [Nonempty X] (x : X) : borelMin {x} = x :=
  borelMin_eq_of_mem_of_forall_borelLE (Set.mem_singleton x) fun _ hy ↦
    Set.mem_singleton_iff.mp hy ▸ borelLE_refl x

/-- Any measurable space admitting a `MeasurableEmbedding` into a `StandardBorelSpace` is itself a
`StandardBorelSpace`. -/
theorem _root_.MeasurableEmbedding.standardBorel {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] {f : β → α} (hf : MeasurableEmbedding f) :
    StandardBorelSpace β := by
  have hs : StandardBorelSpace (Set.range f) := hf.measurableSet_range.standardBorel
  obtain ⟨τ, hb, hp⟩ := hs.polish
  let e : β ≃ Set.range f := Equiv.ofInjective f hf.injective
  let τβ : TopologicalSpace β := τ.induced e
  have hind : @Topology.IsInducing β (Set.range f) τβ τ e := ⟨rfl⟩
  have hhomeo : @Homeomorph β (Set.range f) τβ τ := e.toHomeomorphOfIsInducing hind
  refine ⟨τβ, ⟨?_⟩, hhomeo.isClosedEmbedding.polishSpace⟩
  have hcomap : ‹MeasurableSpace β› = MeasurableSpace.comap e Subtype.instMeasurableSpace := by
    rw [Subtype.instMeasurableSpace, MeasurableSpace.comap_comp]; exact hf.comap_eq.symm
  rw [hcomap, @BorelSpace.measurable_eq (Set.range f) τ _ hb, borel_comap]
end BorelLinearOrder

/-! ### Standard Borel space of finite subsets -/
/-- Type of finite subsets of `X`, carrying the standard Borel measurable space structure induced
by sorted real codes when `X` is a standard Borel space (distinct from `Finset X`, which carries an
unconditional discrete-like measurable space instance in Mathlib). -/
@[ext] structure BorelFinset (X : Type*) where
  /-- The underlying finite subset `Finset X`. -/
  toFinset : Finset X
namespace BorelFinset
variable {X : Type*}
/-- Membership in `BorelFinset X` is membership in the underlying `Finset X`. -/
instance instMembership : Membership X (BorelFinset X) := ⟨fun s x ↦ x ∈ s.toFinset⟩

theorem mem_def {s : BorelFinset X} {x : X} : x ∈ s ↔ x ∈ s.toFinset := Iff.rfl

@[simp, grind =] theorem mem_mk {s : Finset X} {x : X} : x ∈ (⟨s⟩ : BorelFinset X) ↔ x ∈ s :=
  Iff.rfl

/-- Empty finite subset `∅ : BorelFinset X`. -/
instance instEmptyCollection : EmptyCollection (BorelFinset X) := ⟨⟨∅⟩⟩

/-- Default element `∅ : BorelFinset X`. -/
instance instInhabited : Inhabited (BorelFinset X) := ⟨∅⟩

@[simp, grind =] theorem toFinset_empty : (∅ : BorelFinset X).toFinset = ∅ := rfl

@[simp, grind .] theorem notMem_empty (x : X) : x ∉ (∅ : BorelFinset X) := Finset.notMem_empty x

/-- Canonical equivalence between `BorelFinset X` and `Finset X`. -/
def equivFinset : BorelFinset X ≃ Finset X where
  toFun := toFinset
  invFun s := ⟨s⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivFinset_apply (s : BorelFinset X) : equivFinset s = s.toFinset := rfl

@[simp, grind =] theorem equivFinset_symm_apply (s : Finset X) : equivFinset.symm s = ⟨s⟩ := rfl

/-- Cardinality of `s : BorelFinset X`. -/
def card (s : BorelFinset X) : ℕ := s.toFinset.card

theorem card_def (s : BorelFinset X) : s.card = s.toFinset.card := rfl

@[simp, grind =] theorem card_mk (s : Finset X) : (⟨s⟩ : BorelFinset X).card = s.card := rfl

@[simp, grind =] theorem card_empty : (∅ : BorelFinset X).card = 0 := rfl

/-- Whenever `X` is nonempty, `BorelFinset X` is nontrivial (`∅ ≠ ⟨{x₀}⟩`). -/
instance instNontrivial [Nonempty X] : Nontrivial (BorelFinset X) :=
  ⟨∅, ⟨{Classical.arbitrary X}⟩, fun h ↦
    notMem_empty (Classical.arbitrary X) (h ▸ Finset.mem_singleton_self _)⟩
end BorelFinset
section BorelFinsetCode
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
variable (X) in
/-- Sorted real-sequence code of `s : BorelFinset X` in `ℕ × (ℕ → ℝ)`, recording `s.card` and
`embeddingReal X` of the `i`-th `BorelLT`-sorted element of `s` for `i < s.card` (`0` for
`s.card ≤ i`). -/
noncomputable def finsetBorelCode (s : BorelFinset X) : ℕ × (ℕ → ℝ) := (s.toFinset.card, fun i : ℕ ↦
    if h : i < s.toFinset.card then
      embeddingReal X (@Finset.orderEmbOfFin X (borelLinearOrder X) s.toFinset _ rfl ⟨i, h⟩)
    else 0)

theorem finsetBorelCode_def (s : BorelFinset X) :
    finsetBorelCode X s =
      (s.toFinset.card, fun i : ℕ ↦
        if h : i < s.toFinset.card then
          embeddingReal X (@Finset.orderEmbOfFin X (borelLinearOrder X) s.toFinset _ rfl ⟨i, h⟩)
        else 0) := rfl

@[simp, grind =] theorem fst_finsetBorelCode (s : BorelFinset X) :
    (finsetBorelCode X s).1 = s.card := rfl

/-- Injectivity of `finsetBorelCode X`. -/
theorem injective_finsetBorelCode : Function.Injective (finsetBorelCode X) := by
  let _ : LinearOrder X := borelLinearOrder X
  intro s₁ s₂ h
  have hcard : s₁.toFinset.card = s₂.toFinset.card := (Prod.ext_iff.mp h).1
  have hfun : ∀ i : ℕ, (finsetBorelCode X s₁).2 i = (finsetBorelCode X s₂).2 i :=
    fun i ↦ congr_fun (Prod.ext_iff.mp h).2 i
  have hsub : ∀ {a b : BorelFinset X}, a.toFinset.card = b.toFinset.card →
      (∀ i, (finsetBorelCode X a).2 i = (finsetBorelCode X b).2 i) →
      a.toFinset ⊆ b.toFinset := fun {a b} hc hf x hx ↦ by
    have hmem : x ∈ Set.range (a.toFinset.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := Set.mem_range.mp hmem
    have hi := hf i.val
    have hib : i.val < b.toFinset.card := hc ▸ i.isLt
    simp only [finsetBorelCode, i.isLt, hib, ↓reduceDIte] at hi
    rw [(measurableEmbedding_embeddingReal X).injective hi]
    exact Finset.orderEmbOfFin_mem b.toFinset rfl ⟨i.val, hib⟩
  exact BorelFinset.ext (Finset.Subset.antisymm (hsub hcard hfun)
    (hsub hcard.symm fun i ↦ (hfun i).symm))

/-- Explicit description of `Set.range (finsetBorelCode X)` inside `ℕ × (ℕ → ℝ)`. -/
theorem range_finsetBorelCode_eq :
    Set.range (finsetBorelCode X) =
      {p : ℕ × (ℕ → ℝ) | (∀ i : ℕ, i < p.1 → p.2 i ∈ Set.range (embeddingReal X)) ∧
        (∀ i j : ℕ, i < j → j < p.1 → p.2 i < p.2 j) ∧
        (∀ i : ℕ, p.1 ≤ i → p.2 i = 0)} := by
  let _ : LinearOrder X := borelLinearOrder X
  ext ⟨k, u⟩; simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs⟩
    have hk : s.toFinset.card = k := (Prod.ext_iff.mp hs).1
    have hu : ∀ i, (finsetBorelCode X s).2 i = u i := fun i ↦ congr_fun (Prod.ext_iff.mp hs).2 i
    refine ⟨fun i hi ↦ ?_, fun i j hij hjk ↦ ?_, fun i hi ↦ ?_⟩
    · have his : i < s.toFinset.card := hk.symm ▸ hi
      rw [← hu i]; simp only [finsetBorelCode, his, ↓reduceDIte]; exact Set.mem_range_self _
    · have hi : i < s.toFinset.card := hk.symm ▸ lt_trans hij hjk
      have hj : j < s.toFinset.card := hk.symm ▸ hjk
      rw [← hu i, ← hu j]; simp only [finsetBorelCode, hi, hj, ↓reduceDIte]
      exact (s.toFinset.orderEmbOfFin rfl).strictMono hij
    · have his : ¬ i < s.toFinset.card := by omega
      rw [← hu i]; simp [finsetBorelCode, his]
  · rintro ⟨hmem, hmono, hzero⟩
    choose f hf using fun i : Fin k ↦ hmem i.val i.isLt
    have hstrict : StrictMono f := fun i j hij ↦
      borelLT_iff.mpr (by rw [hf i, hf j]; exact hmono i.val j.val hij j.isLt)
    let s : Finset X := Finset.univ.map ⟨f, hstrict.injective⟩
    have hcard : s.card = k := by simp [s]
    have hord : ∀ i : Fin k, s.orderEmbOfFin hcard i = f i := fun i ↦
      congr_fun (Finset.orderEmbOfFin_unique hcard (fun j ↦ by simp [s]) hstrict).symm i
    refine ⟨⟨s⟩, Prod.ext hcard (funext fun i ↦ ?_)⟩
    dsimp only [finsetBorelCode]; split_ifs with hi
    · have hik : i < k := hcard ▸ hi
      have hcast : s.orderEmbOfFin rfl ⟨i, hi⟩ = s.orderEmbOfFin hcard ⟨i, hik⟩ := by congr!
      rw [hcast, hord ⟨i, hik⟩, hf ⟨i, hik⟩]
    · exact (hzero i (by omega)).symm

private lemma measurableSet_range_finsetBorelCode :
    MeasurableSet (Set.range (finsetBorelCode X)) := by
  rw [range_finsetBorelCode_eq, Set.ofPred_and, Set.ofPred_and]
  have h1 : MeasurableSet {p : ℕ × (ℕ → ℝ) |
      ∀ i : ℕ, i < p.1 → p.2 i ∈ Set.range (embeddingReal X)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.imp
      (measurable_fst (DiscreteMeasurableSpace.forall_measurableSet {k : ℕ | i < k}))
      (((measurable_pi_apply i).comp measurable_snd)
        (measurableEmbedding_embeddingReal X).measurableSet_range)
  have h2 : MeasurableSet {p : ℕ × (ℕ → ℝ) | ∀ i j : ℕ, i < j → j < p.1 → p.2 i < p.2 j} := by
    rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun i ↦ ?_; rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.imp (MeasurableSet.const (i < j))
      (MeasurableSet.imp
        (measurable_fst (DiscreteMeasurableSpace.forall_measurableSet {k : ℕ | j < k}))
        (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
          ((measurable_pi_apply j).comp measurable_snd)))
  have h3 : MeasurableSet {p : ℕ × (ℕ → ℝ) | ∀ i : ℕ, p.1 ≤ i → p.2 i = 0} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.imp
      (measurable_fst (DiscreteMeasurableSpace.forall_measurableSet {k : ℕ | k ≤ i}))
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd) measurable_const)
  exact h1.inter (h2.inter h3)

/-- Canonical `MeasurableSpace` on `BorelFinset X` pulled back along `finsetBorelCode X`. -/
noncomputable instance instMeasurableSpaceBorelFinset : MeasurableSpace (BorelFinset X) :=
  MeasurableSpace.comap (finsetBorelCode X) inferInstance

/-- The encoding `finsetBorelCode X : BorelFinset X → ℕ × (ℕ → ℝ)` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_finsetBorelCode : MeasurableEmbedding (finsetBorelCode X) where
  injective := injective_finsetBorelCode
  measurable := Measurable.of_comap_le le_rfl
  measurableSet_image' := by
    rintro _ ⟨s, hs, rfl⟩; rw [Set.image_preimage_eq_inter_range]
    exact hs.inter measurableSet_range_finsetBorelCode

/-- For any standard Borel space `X`, `BorelFinset X` is a `StandardBorelSpace`. -/
instance instStandardBorelSpaceBorelFinset : StandardBorelSpace (BorelFinset X) :=
  (measurableEmbedding_finsetBorelCode (X := X)).standardBorel

/-- Named theorem witness that `BorelFinset X` is a standard Borel space whenever `X` is. -/
theorem standardBorelSpace_borelFinset : StandardBorelSpace (BorelFinset X) := inferInstance
end BorelFinsetCode
section FinsetBorelMeasurability
variable {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
/-- The `i`-th element of `s : BorelFinset α` in `BorelLT`-increasing order when `i < s.card`, and
an arbitrary element of `α` when `s.card ≤ i`. -/
noncomputable def finsetBorelElem [Nonempty α] (i : ℕ) (s : BorelFinset α) : α :=
  let _ : LinearOrder α := borelLinearOrder α
  if h : i < s.toFinset.card then s.toFinset.orderEmbOfFin rfl ⟨i, h⟩ else Classical.arbitrary α

theorem finsetBorelElem_def [Nonempty α] (i : ℕ) (s : BorelFinset α) :
    finsetBorelElem i s =
      if h : i < s.toFinset.card then
        @Finset.orderEmbOfFin α (borelLinearOrder α) s.toFinset _ rfl ⟨i, h⟩
      else Classical.arbitrary α := rfl

/-- When `h : i < s.card`, `finsetBorelElem i s` equals the `i`-th `borelLinearOrder`-sorted
element of `s.toFinset`. -/
theorem finsetBorelElem_eq_orderEmbOfFin [Nonempty α] {i : ℕ} {s : BorelFinset α}
    (h : i < s.card) :
    finsetBorelElem i s =
      @Finset.orderEmbOfFin α (borelLinearOrder α) s.toFinset _ rfl ⟨i, h⟩ := by
  simp [finsetBorelElem_def, show i < s.toFinset.card from h]

/-- Evaluation of `embeddingReal α (finsetBorelElem i s)` in terms of `finsetBorelCode α s`. -/
theorem embeddingReal_finsetBorelElem [Nonempty α] (i : ℕ) (s : BorelFinset α) :
    embeddingReal α (finsetBorelElem i s) =
      if i < (finsetBorelCode α s).1 then (finsetBorelCode α s).2 i
      else embeddingReal α (Classical.arbitrary α) := by
  dsimp only [finsetBorelElem, finsetBorelCode]; split_ifs <;> rfl

/-- The cardinality map `BorelFinset.card : BorelFinset α → ℕ` is measurable. -/
theorem measurable_borelFinsetCard : Measurable (BorelFinset.card (X := α)) :=
  measurable_fst.comp (measurableEmbedding_finsetBorelCode (X := α)).measurable

/-- For every `i : ℕ`, the element selector `finsetBorelElem i : BorelFinset α → α` is
measurable. -/
theorem measurable_finsetBorelElem [Nonempty α] (i : ℕ) :
    Measurable (finsetBorelElem (α := α) i) := by
  rw [← (measurableEmbedding_embeddingReal α).measurable_comp_iff]
  have hcode : Measurable (finsetBorelCode α) :=
    (measurableEmbedding_finsetBorelCode (X := α)).measurable
  have heq : (embeddingReal α ∘ finsetBorelElem i) =
      fun s : BorelFinset α ↦ if i < (finsetBorelCode α s).1 then (finsetBorelCode α s).2 i
        else embeddingReal α (Classical.arbitrary α) := funext (embeddingReal_finsetBorelElem i)
  rw [heq]
  exact Measurable.ite
    ((measurable_fst.comp hcode) (DiscreteMeasurableSpace.forall_measurableSet {k : ℕ | i < k}))
    ((measurable_pi_apply i).comp (measurable_snd.comp hcode)) measurable_const

/-- Membership in `s : BorelFinset α` is equivalent to matching `finsetBorelElem i s` at some
`i < s.card`. -/
theorem mem_iff_exists_finsetBorelElem [Nonempty α] {s : BorelFinset α} {a : α} :
    a ∈ s ↔ ∃ i : ℕ, i < s.card ∧ finsetBorelElem i s = a := by
  let _ : LinearOrder α := borelLinearOrder α
  refine ⟨fun ha ↦ ?_, ?_⟩
  · have hmem : a ∈ Set.range (s.toFinset.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact ha
    obtain ⟨⟨i, hi⟩, rfl⟩ := Set.mem_range.mp hmem
    exact ⟨i, hi, by simp [finsetBorelElem, hi]⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < s.toFinset.card := hi
    simp only [finsetBorelElem, hi', ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem s.toFinset rfl ⟨i, hi'⟩
variable {β : Type*} [MeasurableSpace β]
/-- If `f : β → α` and `g : β → BorelFinset α` are measurable, `{b : β | f b ∈ g b}` is
measurable. -/
theorem _root_.Measurable.measurableSet_mem_borelFinset {f : β → α} {g : β → BorelFinset α}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {b : β | f b ∈ g b} := by
  by_cases hne : Nonempty α
  · have heq : {b : β | f b ∈ g b} =
        ⋃ i : ℕ, {b : β | i < (g b).card} ∩ {b : β | finsetBorelElem i (g b) = f b} := by
      ext b; simp [mem_iff_exists_finsetBorelElem]
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.inter
      ((measurable_borelFinsetCard.comp hg)
        (DiscreteMeasurableSpace.forall_measurableSet {k : ℕ | i < k}))
      (((measurable_finsetBorelElem i).comp hg).measurableSet_eq_of_standardBorel hf)
  · have heq : {b : β | f b ∈ g b} = ∅ := Set.eq_empty_of_forall_notMem fun b _ ↦ hne ⟨f b⟩
    exact heq ▸ MeasurableSet.empty

/-- Bounded existential quantification over a measurable `BorelFinset`-valued map preserves
measurability. -/
theorem _root_.Measurable.measurableSet_exists_mem_borelFinset {g : β → BorelFinset α}
    (hg : Measurable g) {P : Set (β × α)} (hP : MeasurableSet P) :
    MeasurableSet {b : β | ∃ a ∈ g b, (b, a) ∈ P} := by
  by_cases hne : Nonempty α
  · have heq : {b : β | ∃ a ∈ g b, (b, a) ∈ P} =
        ⋃ i : ℕ, {b : β | i < (g b).card} ∩ {b : β | (b, finsetBorelElem i (g b)) ∈ P} := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨a, ha, hbP⟩ ↦
          let ⟨i, hi, hia⟩ := mem_iff_exists_finsetBorelElem.mp ha; ⟨i, hi, hia ▸ hbP⟩,
        fun ⟨i, hi, hbP⟩ ↦
          ⟨finsetBorelElem i (g b), mem_iff_exists_finsetBorelElem.mpr ⟨i, hi, rfl⟩, hbP⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.inter
      ((measurable_borelFinsetCard.comp hg)
        (DiscreteMeasurableSpace.forall_measurableSet {k : ℕ | i < k}))
      ((measurable_id.prodMk ((measurable_finsetBorelElem i).comp hg)) hP)
  · have heq : {b : β | ∃ a ∈ g b, (b, a) ∈ P} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨a, _⟩ ↦ hne ⟨a⟩
    exact heq ▸ MeasurableSet.empty

/-- Bounded universal quantification over a measurable `BorelFinset`-valued map preserves
measurability. -/
theorem _root_.Measurable.measurableSet_forall_mem_borelFinset {g : β → BorelFinset α}
    (hg : Measurable g) {P : Set (β × α)} (hP : MeasurableSet P) :
    MeasurableSet {b : β | ∀ a ∈ g b, (b, a) ∈ P} :=
  (show {b : β | ∀ a ∈ g b, (b, a) ∈ P} = ({b : β | ∃ a ∈ g b, (b, a) ∈ Pᶜ})ᶜ by ext b; simp) ▸
    (hg.measurableSet_exists_mem_borelFinset hP.compl).compl
end FinsetBorelMeasurability

/-! ### Vertical sections, ordered section tuples, and `BorelFinset` map measurability -/

section VerticalSections
variable {X Y : Type*}
/-- Vertical section `{y : Y | (x, y) ∈ R}` of a relation `R : Set (X × Y)` at `x : X`. -/
def verticalSection (R : Set (X × Y)) (x : X) : Set Y := {y : Y | (x, y) ∈ R}

theorem verticalSection_def (R : Set (X × Y)) (x : X) :
    verticalSection R x = {y : Y | (x, y) ∈ R} := rfl

@[simp, grind =] theorem mem_verticalSection {R : Set (X × Y)} {x : X} {y : Y} :
    y ∈ verticalSection R x ↔ (x, y) ∈ R := Iff.rfl

@[simp, grind =] theorem verticalSection_empty (x : X) :
    verticalSection (∅ : Set (X × Y)) x = ∅ := by ext; simp

@[simp, grind =] theorem verticalSection_nonempty_iff {R : Set (X × Y)} {x : X} :
    (verticalSection R x).Nonempty ↔ x ∈ Prod.fst '' R := by simp [Set.Nonempty, Prod.exists]

/-- Outside `Prod.fst '' R`, `verticalSection R x` is empty. -/
theorem verticalSection_eq_empty_of_notMem_fst_image {R : Set (X × Y)} {x : X}
    (hx : x ∉ Prod.fst '' R) : verticalSection R x = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (hx ∘ verticalSection_nonempty_iff.mp)

private lemma setOf_encard_verticalSection_le_pred_eq_diff (R : Set (X × Y)) (k : ℕ) :
    {x : X | (verticalSection R x).encard ≤ k} =
      {x : X | (verticalSection R x).encard ≤ (k + 1 : ℕ)} \
        {x : X | (verticalSection R x).encard = (k + 1 : ℕ)} := by
  ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  generalize (verticalSection R x).encard = e
  cases e with
  | top => simp
  | coe n => simp only [ENat.natCast_le_natCast, ENat.natCast_inj]; omega
end VerticalSections
section OrderedSectionTuples
variable {X Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
/-- Set of pairs `(x, t) : X × (Fin k → Y)` whose coordinates lie in `verticalSection R x` in
strictly `BorelLT`-increasing order. -/
def orderedSectionTupleSet (R : Set (X × Y)) (k : ℕ) : Set (X × (Fin k → Y)) :=
  {p : X × (Fin k → Y) | (∀ i : Fin k, (p.1, p.2 i) ∈ R) ∧
    ∀ i j : Fin k, i < j → BorelLT (p.2 i) (p.2 j)}

theorem orderedSectionTupleSet_def (R : Set (X × Y)) (k : ℕ) :
    orderedSectionTupleSet R k =
      {p : X × (Fin k → Y) | (∀ i : Fin k, (p.1, p.2 i) ∈ R) ∧
        ∀ i j : Fin k, i < j → BorelLT (p.2 i) (p.2 j)} := rfl

@[simp, grind =] theorem mem_orderedSectionTupleSet {R : Set (X × Y)} {k : ℕ}
    {p : X × (Fin k → Y)} :
    p ∈ orderedSectionTupleSet R k ↔
      (∀ i : Fin k, (p.1, p.2 i) ∈ R) ∧ ∀ i j : Fin k, i < j → BorelLT (p.2 i) (p.2 j) := Iff.rfl

private lemma injective_snd_of_mem_orderedSectionTupleSet {R : Set (X × Y)} {k : ℕ}
    {p : X × (Fin k → Y)} (hp : p ∈ orderedSectionTupleSet R k) :
    Function.Injective p.2 := by
  let _ : LinearOrder Y := borelLinearOrder Y
  exact StrictMono.injective fun i j hij ↦ hp.2 i j hij

private lemma range_snd_subset_verticalSection {R : Set (X × Y)} {k : ℕ}
    {p : X × (Fin k → Y)} (hp : p ∈ orderedSectionTupleSet R k) :
    Set.range p.2 ⊆ verticalSection R p.1 := by rintro _ ⟨i, rfl⟩; exact hp.1 i

private lemma encard_range_snd_of_mem_orderedSectionTupleSet {R : Set (X × Y)} {k : ℕ}
    {p : X × (Fin k → Y)} (hp : p ∈ orderedSectionTupleSet R k) :
    (Set.range p.2).encard = k := by
  rw [(injective_snd_of_mem_orderedSectionTupleSet hp).encard_range, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

/-- The first projection of `orderedSectionTupleSet R k` is the locus where
`k ≤ (verticalSection R x).encard`. -/
theorem fst_image_orderedSectionTupleSet (R : Set (X × Y)) (k : ℕ) :
    Prod.fst '' orderedSectionTupleSet R k =
      {x : X | (k : ℕ∞) ≤ (verticalSection R x).encard} := by
  let _ : LinearOrder Y := borelLinearOrder Y
  ext x; simp only [Set.mem_image, Prod.exists, mem_orderedSectionTupleSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x', t, ⟨hmem, hmono⟩, rfl⟩
    have hp : (x', t) ∈ orderedSectionTupleSet R k := ⟨hmem, hmono⟩
    rw [← encard_range_snd_of_mem_orderedSectionTupleSet hp]
    exact Set.encard_le_encard (range_snd_subset_verticalSection hp)
  · intro hle
    obtain ⟨s, hsub, hcard⟩ := Set.exists_subset_encard_eq hle
    have hfin : s.Finite := Set.finite_of_encard_eq_coe hcard
    have htoFin : hfin.toFinset.card = k := by
      rw [← ENat.natCast_inj, ← hfin.encard_eq_coe_toFinset_card, hcard]
    exact ⟨x, ⇑(hfin.toFinset.orderEmbOfFin htoFin),
      ⟨fun i ↦ hsub (hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem hfin.toFinset htoFin i)),
        fun _ _ hij ↦ (hfin.toFinset.orderEmbOfFin htoFin).strictMono hij⟩, rfl⟩

private lemma range_snd_eq_verticalSection_of_encard_le {R : Set (X × Y)} {k : ℕ}
    {p : X × (Fin k → Y)} (hp : p ∈ orderedSectionTupleSet R k)
    (hle : (verticalSection R p.1).encard ≤ k) :
    Set.range p.2 = verticalSection R p.1 :=
  Set.Finite.eq_of_subset_of_encard_le (Set.finite_range p.2)
    (range_snd_subset_verticalSection hp) (by
      rw [encard_range_snd_of_mem_orderedSectionTupleSet hp]; exact hle)

/-- On any subset of `orderedSectionTupleSet R k` where `(verticalSection R p.1).encard ≤ k`, the
first projection `Prod.fst` is injective. -/
theorem injOn_fst_orderedSectionTupleSet_inter (R : Set (X × Y)) (k : ℕ)
    {s : Set (X × (Fin k → Y))}
    (hs : s ⊆ {p : X × (Fin k → Y) | p ∈ orderedSectionTupleSet R k ∧
      (verticalSection R p.1).encard ≤ k}) :
    Set.InjOn Prod.fst s := by
  let _ : LinearOrder Y := borelLinearOrder Y
  rintro ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ (rfl : x₁ = x₂)
  obtain ⟨hp₁, hle₁⟩ := hs h₁; obtain ⟨hp₂, _⟩ := hs h₂
  have hmono₁ : StrictMono t₁ := fun i j hij ↦ hp₁.2 i j hij
  have hmono₂ : StrictMono t₂ := fun i j hij ↦ hp₂.2 i j hij
  have hrng : Set.range t₁ = Set.range t₂ := by
    rw [range_snd_eq_verticalSection_of_encard_le hp₁ hle₁,
      range_snd_eq_verticalSection_of_encard_le hp₂ hle₁]
  rw [(StrictMono.range_inj_of_wellFoundedLT hmono₁ hmono₂).mp hrng]

private lemma fst_image_orderedSectionTupleSet_inter_encard_le (R : Set (X × Y)) (k : ℕ) :
    Prod.fst '' {p : X × (Fin k → Y) | p ∈ orderedSectionTupleSet R k ∧
      (verticalSection R p.1).encard ≤ k} =
      {x : X | (verticalSection R x).encard = k} := by
  ext x; simp only [Set.mem_image, Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x', t, ⟨hp, hle⟩, rfl⟩
    have hmem : x' ∈ Prod.fst '' orderedSectionTupleSet R k := ⟨(x', t), hp, rfl⟩
    rw [fst_image_orderedSectionTupleSet, Set.mem_ofPred_eq] at hmem
    exact le_antisymm hle hmem
  · intro heq
    have hmem : x ∈ {x' : X | (k : ℕ∞) ≤ (verticalSection R x').encard} := heq.symm.le
    rw [← fst_image_orderedSectionTupleSet] at hmem
    rcases hmem with ⟨⟨x', t⟩, hp, rfl⟩
    exact ⟨x', t, ⟨hp, heq.le⟩, rfl⟩

/-- Canonical Borel section selector `borelSectionSelector R : X → Y`, sending `x : X` to
`borelMin (verticalSection R x)`. -/
noncomputable def borelSectionSelector [Nonempty Y] (R : Set (X × Y)) (x : X) : Y :=
  borelMin (verticalSection R x)

theorem borelSectionSelector_def [Nonempty Y] (R : Set (X × Y)) (x : X) :
    borelSectionSelector R x = borelMin (verticalSection R x) := rfl

/-- When every vertical section of `R` has cardinality at most `M`, `borelSectionSelector R x`
belongs to `verticalSection R x` for all `x ∈ Prod.fst '' R`. -/
theorem borelSectionSelector_mem_verticalSection [Nonempty Y] {R : Set (X × Y)} {M : ℕ}
    (hM : ∀ x : X, (verticalSection R x).encard ≤ M) {x : X} (hx : x ∈ Prod.fst '' R) :
    borelSectionSelector R x ∈ verticalSection R x :=
  borelMin_mem (verticalSection_nonempty_iff.mpr hx) (Set.finite_of_encard_le_coe (hM x))

/-- When every vertical section of `R` has cardinality at most `M`,
`(x, borelSectionSelector R x) ∈ R` for all `x ∈ Prod.fst '' R`. -/
theorem mk_borelSectionSelector_mem [Nonempty Y] {R : Set (X × Y)} {M : ℕ}
    (hM : ∀ x : X, (verticalSection R x).encard ≤ M) {x : X} (hx : x ∈ Prod.fst '' R) :
    (x, borelSectionSelector R x) ∈ R := borelSectionSelector_mem_verticalSection hM hx

/-- When every vertical section of `R` has cardinality at most `M`, `borelSectionSelector R x` is
`BorelLE`-minimal in `verticalSection R x`. -/
theorem borelLE_borelSectionSelector [Nonempty Y] {R : Set (X × Y)} {M : ℕ}
    (hM : ∀ x : X, (verticalSection R x).encard ≤ M) {x : X} {y : Y} (hxy : (x, y) ∈ R) :
    BorelLE (borelSectionSelector R x) y :=
  borelLE_borelMin ⟨y, hxy⟩ (Set.finite_of_encard_le_coe (hM x)) hxy

private lemma borelSectionSelector_eq_of_mem_orderedSectionTupleSet [Nonempty Y] {R : Set (X × Y)}
    {k : ℕ} (hk : 0 < k) {p : X × (Fin k → Y)} (hp : p ∈ orderedSectionTupleSet R k)
    (hle : (verticalSection R p.1).encard ≤ k) :
    borelSectionSelector R p.1 = p.2 ⟨0, hk⟩ := by
  refine borelMin_eq_of_mem_of_forall_borelLE (hp.1 ⟨0, hk⟩) fun y hy ↦ ?_
  rw [← range_snd_eq_verticalSection_of_encard_le hp hle] at hy
  rcases hy with ⟨j, rfl⟩
  rcases eq_or_lt_of_le (Nat.zero_le j.val : (⟨0, hk⟩ : Fin k) ≤ j) with heq | hlt
  · rw [show (⟨0, hk⟩ : Fin k) = j from Fin.ext heq]; exact borelLE_refl _
  · exact borelLE_of_borelLT (hp.2 ⟨0, hk⟩ j hlt)

/-- The `i`-th Borel section enumerating function `borelSectionFn R M i : X → Y` (`i : Fin M`),
sending `x` to the `min i (|R_x| - 1)`-th `BorelLT`-sorted element of `verticalSection R x` when
`1 ≤ |R_x| ≤ M` and to `borelMin ∅` otherwise. -/
noncomputable def borelSectionFn [Nonempty Y] (R : Set (X × Y)) (M : ℕ) (i : Fin M) (x : X) : Y :=
  @dite _ ((verticalSection R x).Nonempty ∧ (verticalSection R x).encard ≤ M)
    (Classical.propDecidable _)
    (fun h ↦
      @Finset.orderEmbOfFin Y (borelLinearOrder Y)
        (Set.finite_of_encard_le_coe h.2).toFinset _ rfl
        ⟨min i.val ((Set.finite_of_encard_le_coe h.2).toFinset.card - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
            (Nat.sub_lt (Finset.card_pos.mpr
              ((Set.finite_of_encard_le_coe h.2).toFinset_nonempty.mpr h.1)) Nat.one_pos)⟩)
    (fun _ ↦ borelMin (∅ : Set Y))

/-- Outside `Prod.fst '' R`, `borelSectionFn R M i x` evaluates to `borelMin ∅`. -/
theorem borelSectionFn_of_notMem_fst_image [Nonempty Y] {R : Set (X × Y)} {M : ℕ} (i : Fin M)
    {x : X} (hx : x ∉ Prod.fst '' R) :
    borelSectionFn R M i x = borelMin (∅ : Set Y) := by
  have hnot : ¬ ((verticalSection R x).Nonempty ∧ (verticalSection R x).encard ≤ M) :=
    fun ⟨hne, _⟩ ↦ hx (verticalSection_nonempty_iff.mp hne)
  dsimp only [borelSectionFn]; split_ifs; rfl

private lemma borelSectionFn_eq_of_mem_orderedSectionTupleSet [Nonempty Y] {R : Set (X × Y)}
    {M k : ℕ} (hk : 0 < k) (hkM : k ≤ M) (i : Fin M) {p : X × (Fin k → Y)}
    (hp : p ∈ orderedSectionTupleSet R k) (hle : (verticalSection R p.1).encard ≤ k) :
    borelSectionFn R M i p.1 = p.2 ⟨min i.val (k - 1), by omega⟩ := by
  let _ : LinearOrder Y := borelLinearOrder Y
  have hne : (verticalSection R p.1).Nonempty := ⟨p.2 ⟨0, hk⟩, hp.1 ⟨0, hk⟩⟩
  have hleM : (verticalSection R p.1).encard ≤ M := le_trans hle (ENat.natCast_le_natCast.mpr hkM)
  have hcond : (verticalSection R p.1).Nonempty ∧ (verticalSection R p.1).encard ≤ M := ⟨hne, hleM⟩
  have hfin : (verticalSection R p.1).Finite := Set.finite_of_encard_le_coe hleM
  have hrng : Set.range p.2 = verticalSection R p.1 :=
    range_snd_eq_verticalSection_of_encard_le hp hle
  have hcard : hfin.toFinset.card = k := by
    rw [← ENat.natCast_inj, ← hfin.encard_eq_coe_toFinset_card, ← hrng,
      encard_range_snd_of_mem_orderedSectionTupleSet hp]
  have hord : p.2 = hfin.toFinset.orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun j ↦ hfin.mem_toFinset.mpr (hp.1 j))
      fun a b hab ↦ hp.2 a b hab
  dsimp only [borelSectionFn]; split_ifs; rw [hord]; congr!

/-- When every vertical section of `R` has cardinality at most `M`, the functions
`i ↦ borelSectionFn R M i x` (`i : Fin M`) enumerate `verticalSection R x` at every
`x ∈ Prod.fst '' R`. -/
theorem range_borelSectionFn_eq_verticalSection [Nonempty Y] {R : Set (X × Y)} {M : ℕ}
    (hM : ∀ x : X, (verticalSection R x).encard ≤ M) {x : X} (hx : x ∈ Prod.fst '' R) :
    Set.range (fun i : Fin M ↦ borelSectionFn R M i x) = verticalSection R x := by
  let _ : LinearOrder Y := borelLinearOrder Y
  have hne : (verticalSection R x).Nonempty := verticalSection_nonempty_iff.mpr hx
  have hle : (verticalSection R x).encard ≤ M := hM x
  have hcond : (verticalSection R x).Nonempty ∧ (verticalSection R x).encard ≤ M := ⟨hne, hle⟩
  have hfin : (verticalSection R x).Finite := Set.finite_of_encard_le_coe hle
  have hcard_le : hfin.toFinset.card ≤ M := by
    rw [← ENat.natCast_le_natCast, ← hfin.encard_eq_coe_toFinset_card]; exact hle
  ext y; simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    dsimp only [borelSectionFn]; split_ifs
    exact hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem hfin.toFinset rfl _)
  · intro hy
    have hyfin : y ∈ Set.range (hfin.toFinset.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hfin.mem_toFinset.mpr hy
    obtain ⟨j, rfl⟩ := Set.mem_range.mp hyfin
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard_le⟩, ?_⟩
    dsimp only [borelSectionFn]; split_ifs
    congr!; exact Nat.min_eq_left (Nat.le_sub_one_of_lt j.isLt)

/-- When every vertical section of `R` has cardinality at most `M`, `R` is the union over
`i : Fin M` of the images `(fun x ↦ (x, borelSectionFn R M i x)) '' (Prod.fst '' R)`. -/
theorem eq_iUnion_image_borelSectionFn [Nonempty Y] {R : Set (X × Y)} {M : ℕ}
    (hM : ∀ x : X, (verticalSection R x).encard ≤ M) :
    R = ⋃ i : Fin M, (fun x : X ↦ (x, borelSectionFn R M i x)) '' (Prod.fst '' R) := by
  ext ⟨x, y⟩; simp only [Set.mem_iUnion, Set.mem_image, Prod.mk.injEq]
  constructor
  · intro hxy
    have hx : x ∈ Prod.fst '' R := ⟨(x, y), hxy, rfl⟩
    have hy : y ∈ Set.range (fun i : Fin M ↦ borelSectionFn R M i x) :=
      (range_borelSectionFn_eq_verticalSection hM hx).symm ▸ hxy
    rcases hy with ⟨i, hi⟩; exact ⟨i, x, hx, rfl, hi⟩
  · rintro ⟨i, x', hx', ⟨rfl, rfl⟩⟩
    have hmem : borelSectionFn R M i x' ∈ Set.range (fun j : Fin M ↦ borelSectionFn R M j x') :=
      ⟨i, rfl⟩
    rwa [range_borelSectionFn_eq_verticalSection hM hx', mem_verticalSection] at hmem

/-- When every vertical section of `R` has cardinality at most `M`, `R` decomposes as the finite
union over `i : Fin M` of `{p : X × Y | p.1 ∈ Prod.fst '' R ∧ p.2 = borelSectionFn R M i p.1}`. -/
theorem eq_iUnion_graph_borelSectionFn [Nonempty Y] {R : Set (X × Y)} {M : ℕ}
    (hM : ∀ x : X, (verticalSection R x).encard ≤ M) :
    R = ⋃ i : Fin M, {p : X × Y | p.1 ∈ Prod.fst '' R ∧ p.2 = borelSectionFn R M i p.1} := by
  conv_lhs => rw [eq_iUnion_image_borelSectionFn hM]
  refine Set.iUnion_congr fun i ↦ ?_
  ext ⟨x, y⟩; simp [eq_comm]

private lemma exists_pos_card_orderedSectionTupleSet_of_mem_fst_image {R : Set (X × Y)} {M : ℕ}
    (hM : ∀ x : X, (verticalSection R x).encard ≤ M) {x : X} (hx : x ∈ Prod.fst '' R) :
    ∃ (k : Fin M) (t : Fin (k.val + 1) → Y),
      (x, t) ∈ orderedSectionTupleSet R (k.val + 1) ∧
      (verticalSection R x).encard ≤ (k.val + 1 : ℕ) := by
  have hne : (verticalSection R x).Nonempty := verticalSection_nonempty_iff.mpr hx
  have hle : (verticalSection R x).encard ≤ M := hM x
  have hfin : (verticalSection R x).Finite := Set.finite_of_encard_le_coe hle
  obtain ⟨c, he, hc_pos⟩ : ∃ c : ℕ, (verticalSection R x).encard = c ∧ 0 < c :=
    ⟨hfin.toFinset.card, hfin.encard_eq_coe_toFinset_card,
      Finset.card_pos.mpr (hfin.toFinset_nonempty.mpr hne)⟩
  have hc_le_M : c ≤ M := ENat.natCast_le_natCast.mp (he ▸ hle)
  have hcM : c - 1 < M := by omega
  have hc_eq : c - 1 + 1 = c := by omega
  have hmem : x ∈ {x' : X | (verticalSection R x').encard = ((c - 1 + 1 : ℕ) : ℕ∞)} := by
    simp only [Set.mem_ofPred_eq, he, hc_eq]
  rw [← fst_image_orderedSectionTupleSet_inter_encard_le] at hmem
  rcases hmem with ⟨⟨x', t⟩, ⟨hp, hle'⟩, rfl⟩
  exact ⟨⟨c - 1, hcM⟩, t, hp, hle'⟩

/-- If `R : Set (X × Y)` is measurable, `orderedSectionTupleSet R k` is measurable in
`X × (Fin k → Y)`. -/
theorem _root_.MeasurableSet.orderedSectionTupleSet [MeasurableSpace X] {R : Set (X × Y)}
    (hR : MeasurableSet R) (k : ℕ) :
    MeasurableSet (Descriptive.orderedSectionTupleSet R k) := by
  rw [orderedSectionTupleSet_def, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hR
  · rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun i ↦ ?_; rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.imp (MeasurableSet.const (i < j))
      (((measurable_pi_apply i).comp measurable_snd).measurableSet_borelLT
        ((measurable_pi_apply j).comp measurable_snd))
end OrderedSectionTuples
section FinsetMapAndSwap
variable {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
  [MeasurableSpace β] [StandardBorelSpace β]
/-- A map `g : β → BorelFinset α` between standard Borel spaces is measurable whenever its
membership graph `{p : β × α | p.2 ∈ g p.1}` is measurable and `b ↦ (g b).card` is measurable. -/
theorem measurable_borelFinset_of_measurableSet_mem {g : β → BorelFinset α}
    (hmem : MeasurableSet {p : β × α | p.2 ∈ g p.1})
    (hcard : Measurable (fun b : β ↦ (g b).card)) :
    Measurable g := by
  let _ : LinearOrder α := borelLinearOrder α
  rw [← (measurableEmbedding_finsetBorelCode (X := α)).measurable_comp_iff]
  refine Measurable.prodMk hcard (measurable_pi_iff.mpr fun i B hB ↦ ?_)
  let R : Set (β × α) := {p : β × α | p.2 ∈ g p.1}
  have hsec_encard : ∀ b : β, (verticalSection R b).encard = ((g b).card : ℕ∞) := fun b ↦ by
    have hsec : verticalSection R b = ((g b).toFinset : Set α) := rfl
    rw [hsec, Set.encard_coe_eq_coe_finsetCard, BorelFinset.card]
  have hpre : (fun b : β ↦ if h : i < (g b).toFinset.card then
        embeddingReal α (((g b).toFinset).orderEmbOfFin rfl ⟨i, h⟩) else 0) ⁻¹' B =
      (⋃ (k : ℕ) (hk : i < k), Prod.fst '' {p : β × (Fin k → α) |
        p ∈ orderedSectionTupleSet R k ∧ (g p.1).card = k ∧
          embeddingReal α (p.2 ⟨i, hk⟩) ∈ B}) ∪
      ({b : β | (g b).card ≤ i} ∩ {b : β | (0 : ℝ) ∈ B}) := by
    ext b; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq, BorelFinset.card]
    constructor
    · intro hb
      by_cases hi : i < (g b).toFinset.card
      · simp only [hi, ↓reduceDIte] at hb
        exact Or.inl ⟨(g b).toFinset.card, hi, (b, ⇑(((g b).toFinset).orderEmbOfFin rfl)),
          ⟨⟨fun j ↦ Finset.orderEmbOfFin_mem (g b).toFinset rfl j,
            fun _ _ hj ↦ ((g b).toFinset.orderEmbOfFin rfl).strictMono hj⟩, rfl, hb⟩, rfl⟩
      · simp only [hi, ↓reduceDIte] at hb; exact Or.inr ⟨Nat.le_of_not_lt hi, hb⟩
    · rintro (⟨k, hk, ⟨b', t⟩, ⟨hp, hcard_eq, htB⟩, rfl⟩ | ⟨hle, h0B⟩)
      · dsimp only at hcard_eq htB ⊢; subst hcard_eq; simp only [hk, ↓reduceDIte]
        have heq_t : t = ⇑(((g b').toFinset).orderEmbOfFin rfl) :=
          Finset.orderEmbOfFin_unique rfl (fun j ↦ hp.1 j) fun _ _ hj ↦ hp.2 _ _ hj
        rwa [← heq_t]
      · simp [not_lt_of_ge hle, h0B]
  rw [hpre]
  refine MeasurableSet.union (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun hk ↦ ?_)
    (MeasurableSet.inter (hcard (DiscreteMeasurableSpace.forall_measurableSet {k : ℕ | k ≤ i}))
      (MeasurableSet.const _))
  refine MeasurableSet.image_of_measurable_injOn ?_ measurable_fst ?_
  · rw [Set.ofPred_and, Set.ofPred_and]
    exact (hmem.orderedSectionTupleSet k).inter
      (((hcard.comp measurable_fst) (measurableSet_singleton k)).inter
        (((measurable_embeddingReal α).comp
          ((measurable_pi_apply (⟨i, hk⟩ : Fin k)).comp measurable_snd)) hB))
  · exact injOn_fst_orderedSectionTupleSet_inter R k fun p ⟨hp, hcard_eq, _⟩ ↦
      ⟨hp, by rw [hsec_encard p.1, hcard_eq]⟩

/-- Coordinate-swap involution `F ↦ Prod.swap '' F` on `BorelFinset (X × X)`. -/
def borelFinsetSwap {X : Type*} (F : BorelFinset (X × X)) : BorelFinset (X × X) :=
  ⟨F.toFinset.map ⟨Prod.swap, Prod.swap_injective⟩⟩

theorem borelFinsetSwap_def {X : Type*} (F : BorelFinset (X × X)) :
    borelFinsetSwap F = ⟨F.toFinset.map ⟨Prod.swap, Prod.swap_injective⟩⟩ := rfl

@[simp, grind =] theorem mem_borelFinsetSwap {X : Type*} {F : BorelFinset (X × X)} {p : X × X} :
    p ∈ borelFinsetSwap F ↔ p.swap ∈ F := by
  simp only [BorelFinset.mem_def, borelFinsetSwap, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨q, hq, hswap⟩ ↦ hswap ▸ hq, fun hp ↦ ⟨p.swap, hp, Prod.swap_swap p⟩⟩

@[simp, grind =] theorem card_borelFinsetSwap {X : Type*} (F : BorelFinset (X × X)) :
    (borelFinsetSwap F).card = F.card := Finset.card_map _

@[simp, grind =] theorem borelFinsetSwap_borelFinsetSwap {X : Type*} (F : BorelFinset (X × X)) :
    borelFinsetSwap (borelFinsetSwap F) = F := by
  ext p; exact mem_borelFinsetSwap.trans mem_borelFinsetSwap

/-- On any standard Borel space `α`, `borelFinsetSwap : BorelFinset (α × α) → BorelFinset (α × α)`
is measurable. -/
theorem measurable_borelFinsetSwap : Measurable (borelFinsetSwap (X := α)) := by
  refine measurable_borelFinset_of_measurableSet_mem ?_ ?_
  · have heq : {p : BorelFinset (α × α) × (α × α) | p.2 ∈ borelFinsetSwap p.1} =
        {p : BorelFinset (α × α) × (α × α) | p.2.swap ∈ p.1} := by ext p; simp
    rw [heq]
    exact (measurable_swap.comp measurable_snd).measurableSet_mem_borelFinset measurable_fst
  · have heq : (fun F : BorelFinset (α × α) ↦ (borelFinsetSwap F).card) = BorelFinset.card :=
      funext card_borelFinsetSwap
    rw [heq]; exact measurable_borelFinsetCard
end FinsetMapAndSwap

/-! ### Bounded-section Lusin–Novikov uniformization -/

section BoundedSectionLusinNovikov
open Set
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
/-- Every vertical section of a measurable set `R : Set (X × Y)` is measurable in `Y`. -/
theorem _root_.MeasurableSet.verticalSection {R : Set (X × Y)} (hR : MeasurableSet R) (x : X) :
    MeasurableSet (Descriptive.verticalSection R x) := measurable_prodMk_left hR
variable [StandardBorelSpace X] [StandardBorelSpace Y]
private lemma measurableSet_setOf_encard_verticalSection_eq_of_le {R : Set (X × Y)}
    (hR : MeasurableSet R) {k : ℕ}
    (hle : MeasurableSet {x : X | (verticalSection R x).encard ≤ k}) :
    MeasurableSet {x : X | (verticalSection R x).encard = k} := by
  rw [← fst_image_orderedSectionTupleSet_inter_encard_le R k]
  refine MeasurableSet.image_of_measurable_injOn ?_ measurable_fst
    (injOn_fst_orderedSectionTupleSet_inter R k Subset.rfl)
  rw [Set.ofPred_and]
  exact (hR.orderedSectionTupleSet k).inter (measurable_fst hle)

/-- If `R : Set (X × Y)` is measurable on a product of standard Borel spaces and every vertical
section has cardinality at most `M`, then `{x : X | (verticalSection R x).encard ≤ k}` is
measurable for every `k : ℕ`. -/
theorem _root_.MeasurableSet.setOf_encard_verticalSection_le {R : Set (X × Y)}
    (hR : MeasurableSet R) {M : ℕ} (hM : ∀ x : X, (verticalSection R x).encard ≤ M) (k : ℕ) :
    MeasurableSet {x : X | (verticalSection R x).encard ≤ k} := by
  by_cases hkm : M ≤ k
  · have heq : {x : X | (verticalSection R x).encard ≤ k} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ le_trans (hM x) (ENat.natCast_le_natCast.mpr hkm)
    exact heq ▸ MeasurableSet.univ
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = M - d := ⟨M - k, by omega⟩
    clear hkm
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      have heq : {x : X | (verticalSection R x).encard ≤ M} = Set.univ := Set.eq_univ_of_forall hM
      exact heq ▸ MeasurableSet.univ
    | succ d ih =>
      by_cases hd : M < d + 1
      · rwa [show M - (d + 1) = M - d by omega]
      · rw [show M - d = (M - (d + 1)) + 1 by omega] at ih
        rw [setOf_encard_verticalSection_le_pred_eq_diff]
        exact ih.diff (measurableSet_setOf_encard_verticalSection_eq_of_le hR ih)

/-- If `R : Set (X × Y)` is measurable on a product of standard Borel spaces and every vertical
section has cardinality at most `M`, then `{x : X | (verticalSection R x).encard = k}` is
measurable for every `k : ℕ`. -/
theorem _root_.MeasurableSet.setOf_encard_verticalSection_eq {R : Set (X × Y)}
    (hR : MeasurableSet R) {M : ℕ} (hM : ∀ x : X, (verticalSection R x).encard ≤ M) (k : ℕ) :
    MeasurableSet {x : X | (verticalSection R x).encard = k} :=
  measurableSet_setOf_encard_verticalSection_eq_of_le hR
    (hR.setOf_encard_verticalSection_le hM k)

/-- If `R : Set (X × Y)` is measurable on a product of standard Borel spaces and every vertical
section has cardinality at most `M`, then `{x : X | (k : ℕ∞) ≤ (verticalSection R x).encard}` is
measurable for every `k : ℕ`. -/
theorem _root_.MeasurableSet.setOf_le_encard_verticalSection {R : Set (X × Y)}
    (hR : MeasurableSet R) {M : ℕ} (hM : ∀ x : X, (verticalSection R x).encard ≤ M) (k : ℕ) :
    MeasurableSet {x : X | (k : ℕ∞) ≤ (verticalSection R x).encard} := by
  cases k with
  | zero =>
    have heq : {x : X | ((0 : ℕ) : ℕ∞) ≤ (verticalSection R x).encard} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ by simp
    exact heq ▸ MeasurableSet.univ
  | succ k =>
    have heq : {x : X | ((k + 1 : ℕ) : ℕ∞) ≤ (verticalSection R x).encard} =
        {x : X | (verticalSection R x).encard ≤ k}ᶜ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      generalize (verticalSection R x).encard = e
      cases e with
      | top => simp
      | coe n => simp only [ENat.natCast_le_natCast]; omega
    exact heq ▸ (hR.setOf_encard_verticalSection_le hM k).compl

/-- **Bounded-section Lusin–Novikov domain measurability**: if `R : Set (X × Y)` is measurable on
a product of standard Borel spaces and every vertical section has cardinality at most `M : ℕ`, then
`Prod.fst '' R` is measurable in `X`. -/
theorem _root_.MeasurableSet.fst_image_of_encard_verticalSection_le {R : Set (X × Y)}
    (hR : MeasurableSet R) {M : ℕ} (hM : ∀ x : X, (verticalSection R x).encard ≤ M) :
    MeasurableSet (Prod.fst '' R) := by
  have heq : Prod.fst '' R = {x : X | (verticalSection R x).encard ≤ (0 : ℕ)}ᶜ := by
    ext x
    rw [← verticalSection_nonempty_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.cast_zero,
      nonpos_iff_eq_zero, Set.encard_eq_zero, ← Set.ne_empty_iff_nonempty]
  exact heq ▸ (hR.setOf_encard_verticalSection_le hM 0).compl

private lemma measurableSet_preimage_coord_orderedSectionTupleSet {R : Set (X × Y)}
    (hR : MeasurableSet R) {M : ℕ} (hM : ∀ x : X, (verticalSection R x).encard ≤ M) (k : ℕ)
    (j : Fin k) {B : Set Y} (hB : MeasurableSet B) :
    MeasurableSet (Prod.fst '' {p : X × (Fin k → Y) |
      p ∈ orderedSectionTupleSet R k ∧ (verticalSection R p.1).encard ≤ k ∧ p.2 j ∈ B}) := by
  refine MeasurableSet.image_of_measurable_injOn ?_ measurable_fst
    (injOn_fst_orderedSectionTupleSet_inter R k fun _ ⟨hp, hle, _⟩ ↦ ⟨hp, hle⟩)
  rw [Set.ofPred_and, Set.ofPred_and]
  exact (hR.orderedSectionTupleSet k).inter
    ((measurable_fst (hR.setOf_encard_verticalSection_le hM k)).inter
      (((measurable_pi_apply j).comp measurable_snd) hB))

private lemma measurableSet_union_preimage_orderedSectionTupleSet [Nonempty Y] {R : Set (X × Y)}
    (hR : MeasurableSet R) {M : ℕ} (hM : ∀ x : X, (verticalSection R x).encard ≤ M)
    (idx : (k : Fin M) → Fin (k.val + 1)) {B : Set Y} (hB : MeasurableSet B) :
    MeasurableSet
      ((⋃ k : Fin M, Prod.fst '' {p : X × (Fin (k.val + 1) → Y) |
        p ∈ orderedSectionTupleSet R (k.val + 1) ∧
          (verticalSection R p.1).encard ≤ (k.val + 1 : ℕ) ∧ p.2 (idx k) ∈ B}) ∪
      ((Prod.fst '' R)ᶜ ∩ {_x : X | borelMin (∅ : Set Y) ∈ B})) := (MeasurableSet.iUnion fun k ↦
    measurableSet_preimage_coord_orderedSectionTupleSet hR hM (k.val + 1) (idx k) hB).union
    ((hR.fst_image_of_encard_verticalSection_le hM).compl.inter (MeasurableSet.const _))

/-- **Bounded-section Lusin–Novikov uniformization**: if `R : Set (X × Y)` is measurable on a
product of standard Borel spaces with `[Nonempty Y]` and every vertical section has cardinality at
most `M : ℕ`, then `borelSectionSelector R : X → Y` is measurable. -/
theorem _root_.MeasurableSet.measurable_borelSectionSelector [Nonempty Y] {R : Set (X × Y)}
    (hR : MeasurableSet R) {M : ℕ} (hM : ∀ x : X, (verticalSection R x).encard ≤ M) :
    Measurable (borelSectionSelector R) := fun B hB ↦ by
  have hpre : borelSectionSelector R ⁻¹' B =
      (⋃ k : Fin M, Prod.fst '' {p : X × (Fin (k.val + 1) → Y) |
        p ∈ orderedSectionTupleSet R (k.val + 1) ∧
          (verticalSection R p.1).encard ≤ (k.val + 1 : ℕ) ∧
          p.2 ⟨0, Nat.succ_pos k.val⟩ ∈ B}) ∪
      ((Prod.fst '' R)ᶜ ∩ {_x : X | borelMin (∅ : Set Y) ∈ B}) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff]
    constructor
    · intro hxB
      by_cases hx : x ∈ Prod.fst '' R
      · obtain ⟨k, t, hp, hle⟩ := exists_pos_card_orderedSectionTupleSet_of_mem_fst_image hM hx
        exact Or.inl ⟨k, (x, t), ⟨hp, hle,
          borelSectionSelector_eq_of_mem_orderedSectionTupleSet
            (Nat.succ_pos k.val) hp hle ▸ hxB⟩, rfl⟩
      · refine Or.inr ⟨hx, ?_⟩
        rw [Set.mem_ofPred_eq]
        rwa [borelSectionSelector, verticalSection_eq_empty_of_notMem_fst_image hx] at hxB
    · rintro (⟨k, ⟨x', t⟩, ⟨hp, hle, htB⟩, rfl⟩ | ⟨hx, h0B⟩)
      · rwa [borelSectionSelector_eq_of_mem_orderedSectionTupleSet (Nat.succ_pos k.val) hp hle]
      · rw [borelSectionSelector, verticalSection_eq_empty_of_notMem_fst_image hx]; exact h0B
  exact hpre ▸ measurableSet_union_preimage_orderedSectionTupleSet hR hM
    (fun k ↦ ⟨0, Nat.succ_pos k.val⟩) hB

/-- **Bounded-section Lusin–Novikov section enumeration**: if `R : Set (X × Y)` is measurable on a
product of standard Borel spaces with `[Nonempty Y]` and every vertical section has cardinality at
most `M : ℕ`, then `borelSectionFn R M i : X → Y` is measurable for every `i : Fin M`. -/
theorem _root_.MeasurableSet.measurable_borelSectionFn [Nonempty Y] {R : Set (X × Y)}
    (hR : MeasurableSet R) {M : ℕ} (hM : ∀ x : X, (verticalSection R x).encard ≤ M) (i : Fin M) :
    Measurable (borelSectionFn R M i) := fun B hB ↦ by
  have hpre : borelSectionFn R M i ⁻¹' B =
      (⋃ k : Fin M, Prod.fst '' {p : X × (Fin (k.val + 1) → Y) |
        p ∈ orderedSectionTupleSet R (k.val + 1) ∧
          (verticalSection R p.1).encard ≤ (k.val + 1 : ℕ) ∧
          p.2 ⟨min i.val (k.val + 1 - 1), by omega⟩ ∈ B}) ∪
      ((Prod.fst '' R)ᶜ ∩ {_x : X | borelMin (∅ : Set Y) ∈ B}) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff]
    constructor
    · intro hxB
      by_cases hx : x ∈ Prod.fst '' R
      · obtain ⟨k, t, hp, hle⟩ := exists_pos_card_orderedSectionTupleSet_of_mem_fst_image hM hx
        have hfn := borelSectionFn_eq_of_mem_orderedSectionTupleSet (Nat.succ_pos k.val)
          (by omega) i hp hle
        exact Or.inl ⟨k, (x, t), ⟨hp, hle, hfn ▸ hxB⟩, rfl⟩
      · refine Or.inr ⟨hx, ?_⟩
        rw [Set.mem_ofPred_eq]; rwa [borelSectionFn_of_notMem_fst_image i hx] at hxB
    · rintro (⟨k, ⟨x', t⟩, ⟨hp, hle, htB⟩, rfl⟩ | ⟨hx, h0B⟩)
      · have hfn := borelSectionFn_eq_of_mem_orderedSectionTupleSet (Nat.succ_pos k.val)
          (by omega) i hp hle
        rwa [hfn]
      · rwa [borelSectionFn_of_notMem_fst_image i hx]
  exact hpre ▸ measurableSet_union_preimage_orderedSectionTupleSet hR hM
    (fun k ↦ ⟨min i.val (k.val + 1 - 1), by omega⟩) hB

/-- Each piece `{p : X × Y | p.1 ∈ Prod.fst '' R ∧ p.2 = borelSectionFn R M i p.1}` in the
bounded-section Lusin–Novikov decomposition is a measurable subset of `X × Y`. -/
theorem _root_.MeasurableSet.measurableSet_graph_borelSectionFn [Nonempty Y] {R : Set (X × Y)}
    (hR : MeasurableSet R) {M : ℕ} (hM : ∀ x : X, (verticalSection R x).encard ≤ M) (i : Fin M) :
    MeasurableSet {p : X × Y | p.1 ∈ Prod.fst '' R ∧ p.2 = borelSectionFn R M i p.1} := by
  rw [Set.ofPred_and]
  exact (measurable_fst (hR.fst_image_of_encard_verticalSection_le hM)).inter
    (measurable_snd.measurableSet_eq_of_standardBorel
      ((hR.measurable_borelSectionFn hM i).comp measurable_fst))
end BoundedSectionLusinNovikov

/-! ### Non-vacuity and separation witnesses on `ℤ` and `ℤ × ℤ` -/

section NonVacuityExamples
/-- Positive witness on `[Nontrivial]` `ℤ`: there exist `x, y : ℤ` satisfying `BorelLT x y`. -/
theorem exists_borelLT_int : ∃ x y : ℤ, BorelLT x y := by
  rcases borelLT_trichotomy (0 : ℤ) 1 with hlt | heq | hgt
  · exact ⟨0, 1, hlt⟩
  · omega
  · exact ⟨1, 0, hgt⟩

/-- Negative witness on `[Nontrivial]` `ℤ`: there exist `x, y : ℤ` with `¬ BorelLE x y`. -/
theorem exists_not_borelLE_int : ∃ x y : ℤ, ¬ BorelLE x y := by
  obtain ⟨x, y, hlt⟩ := exists_borelLT_int
  exact ⟨y, x, (borelLT_iff_borelLE_and_not_borelLE.mp hlt).2⟩

/-- Concrete infinite-carrier instance witness: `BorelFinset (ℤ × ℤ)` is a `StandardBorelSpace`. -/
theorem standardBorelSpace_borelFinset_int_prod :
    StandardBorelSpace (BorelFinset (ℤ × ℤ)) := inferInstance

/-- Concrete measurability witness on `BorelFinset (ℤ × ℤ)`. -/
theorem measurable_borelFinsetSwap_int : Measurable (borelFinsetSwap (X := ℤ)) :=
  measurable_borelFinsetSwap

/-- Non-trivial action witness: `borelFinsetSwap ⟨{(0, 1)}⟩ ≠ ⟨{(0, 1)}⟩` on `ℤ × ℤ`. -/
theorem borelFinsetSwap_singleton_zero_one_ne :
    borelFinsetSwap (⟨{(0, 1)}⟩ : BorelFinset (ℤ × ℤ)) ≠ ⟨{(0, 1)}⟩ := by
  intro h
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ (⟨{(0, 1)}⟩ : BorelFinset (ℤ × ℤ)) := by
    rw [← h]; exact mem_borelFinsetSwap.mpr (Finset.mem_singleton_self _)
  simp at hmem

/-- Two-to-one test relation `{(x, y) : ℤ × ℤ | y = x ∨ y = -x}` with vertical sections of size at
most `2`. -/
def absRelInt : Set (ℤ × ℤ) := {p : ℤ × ℤ | p.2 = p.1 ∨ p.2 = -p.1}

theorem absRelInt_def : absRelInt = {p : ℤ × ℤ | p.2 = p.1 ∨ p.2 = -p.1} := rfl

@[simp, grind =] theorem mem_absRelInt {p : ℤ × ℤ} :
    p ∈ absRelInt ↔ p.2 = p.1 ∨ p.2 = -p.1 := Iff.rfl

private lemma encard_verticalSection_absRelInt_le (x : ℤ) :
    (verticalSection absRelInt x).encard ≤ (2 : ℕ) := by
  have hsub : verticalSection absRelInt x ⊆ ({x, -x} : Finset ℤ) := fun y hy ↦ by
    simpa [mem_verticalSection, mem_absRelInt] using hy
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact ENat.natCast_le_natCast.mpr Finset.card_le_two

/-- Active bounded-section Lusin–Novikov witness on `ℤ × ℤ`: `borelSectionSelector absRelInt` is
measurable and selects `1` or `-1` in `verticalSection absRelInt 1`. -/
theorem measurable_borelSectionSelector_absRelInt :
    Measurable (borelSectionSelector absRelInt) ∧
      (1, borelSectionSelector absRelInt 1) ∈ absRelInt :=
  ⟨(DiscreteMeasurableSpace.forall_measurableSet absRelInt).measurable_borelSectionSelector
      encard_verticalSection_absRelInt_le,
    mk_borelSectionSelector_mem encard_verticalSection_absRelInt_le ⟨(1, 1), Or.inl rfl, rfl⟩⟩
end NonVacuityExamples
end Descriptive
