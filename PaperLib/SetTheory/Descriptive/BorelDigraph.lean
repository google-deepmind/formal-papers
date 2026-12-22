module

public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.SetTheory.Descriptive.BorelColoring

import TauCeti.Topology.Bases

/-!
# Borel Directed Graphs and Borel Chromatic Numbers

This module develops directed graphs on topological and measurable spaces, their homomorphisms and
proper colorings, bridges to undirected `SimpleGraph` colorings and
`TauCeti.SetTheory.Descriptive.BorelColoring`, and the Kechris–Solecki–Todorcevic Borel chromatic
number:
1. Directed graphs (`Descriptive.RelDigraph`), adjacency (`Descriptive.RelDigraph.Adj`), order
   structure (`Bot`, `Top`, `PartialOrder`), irreflexivity (`Descriptive.RelDigraph.IsIrrefl`),
   Borel measurability (`Descriptive.RelDigraph.IsBorel`), induced subdigraphs
   (`Descriptive.RelDigraph.induce`), and continuous and Borel homomorphisms
   (`Descriptive.RelDigraph.IsHom`, `Descriptive.RelDigraph.HasContinuousHom`,
   `Descriptive.RelDigraph.HasBorelHom`).
2. Proper colorings (`Descriptive.RelDigraph.IsColoring`), Borel colorings
   (`Descriptive.RelDigraph.IsBorelColoring`), bridges to `SimpleGraph.Coloring` via
   `Descriptive.RelDigraph.ofSimpleGraph` and to `SetRel.IsIndependent` /
   `SetRel.HasCountableBorelColoring` from `TauCeti.SetTheory.Descriptive.BorelColoring`.
3. The Borel chromatic set `Descriptive.RelDigraph.borelChromaticSet` and Borel chromatic number
   `Descriptive.RelDigraph.borelChromaticNumber`, monotonicity along Borel homomorphisms and
   induced subdigraphs, cardinal characterizations (`≤ k`, `< ℵ₀`, `≤ ℵ₀`, `≤ 𝔠`), and concrete
   `[Nontrivial]` witnesses (`empty`, `complete`, `natSucc`).

## Main declarations

- `Descriptive.RelDigraph`, `Descriptive.RelDigraph.Adj`, `Descriptive.RelDigraph.empty`,
  `Descriptive.RelDigraph.complete`, `Descriptive.RelDigraph.natSucc`,
  `Descriptive.RelDigraph.IsIrrefl`, `Descriptive.RelDigraph.IsBorel`,
  `Descriptive.RelDigraph.induce`: directed graphs, standard examples, irreflexivity, Borel
  measurability, and induced subdigraphs.
- `Descriptive.RelDigraph.IsHom`, `Descriptive.RelDigraph.HasContinuousHom`,
  `Descriptive.RelDigraph.HasBorelHom`, `Descriptive.RelDigraph.IsColoring`,
  `Descriptive.RelDigraph.IsBorelColoring`, `Descriptive.RelDigraph.ofSimpleGraph`,
  `Descriptive.RelDigraph.hasCountableBorelColoring_edgeSet_iff`: digraph homomorphisms, proper and
  Borel colorings, and bridges to `SimpleGraph` and `SetRel.HasCountableBorelColoring`.
- `Descriptive.RelDigraph.borelChromaticSet`, `Descriptive.RelDigraph.borelChromaticNumber`,
  `Descriptive.RelDigraph.borelChromaticNumber_le_continuum_iff`,
  `Descriptive.RelDigraph.borelChromaticNumber_le_of_hasBorelHom`,
  `Descriptive.RelDigraph.borelChromaticNumber_induce_le`,
  `Descriptive.RelDigraph.borelChromaticNumber_induce_mono`,
  `Descriptive.RelDigraph.borelChromaticNumber_le_natCast_iff`,
  `Descriptive.RelDigraph.borelChromaticNumber_lt_aleph0_iff`,
  `Descriptive.RelDigraph.borelChromaticNumber_le_aleph0_iff`,
  `Descriptive.RelDigraph.borelChromaticNumber_le_aleph0_iff_hasCountableBorelColoring`,
  `Descriptive.RelDigraph.borelChromaticNumber_natSucc`: the Borel chromatic number, its
  monotonicity and cardinal characterizations, and exact evaluation on `natSucc`.
-/

@[expose] public section

namespace Descriptive

/-- A directed graph on a vertex type `X`, represented by its edge relation
`edgeSet : Set (X × X)`. -/
@[ext]
structure RelDigraph (X : Type*) where
  /-- The set of directed edges `(x, y)` of the directed graph. -/
  edgeSet : Set (X × X)

namespace RelDigraph

section Basic

open Set

/-- Adjacency relation `G.Adj x y` for a directed graph `G : RelDigraph X`. -/
def Adj {X : Type*} (G : RelDigraph X) (x y : X) : Prop :=
  (x, y) ∈ G.edgeSet

/-- Definitional unfolding of `RelDigraph.Adj`. -/
lemma adj_def {X : Type*} (G : RelDigraph X) (x y : X) : G.Adj x y = ((x, y) ∈ G.edgeSet) :=
  rfl

/-- Characterization of `RelDigraph.Adj` via membership in `G.edgeSet`. -/
@[simp low, grind =]
lemma adj_iff {X : Type*} {G : RelDigraph X} {x y : X} : G.Adj x y ↔ (x, y) ∈ G.edgeSet :=
  Iff.rfl

@[simp, grind =]
lemma adj_mk {X : Type*} (E : Set (X × X)) (x y : X) :
    (⟨E⟩ : RelDigraph X).Adj x y ↔ (x, y) ∈ E :=
  Iff.rfl

/-- Extensionality of directed graphs in terms of `RelDigraph.Adj`. -/
lemma ext_adj {X : Type*} {G₁ G₂ : RelDigraph X} (h : ∀ x y, G₁.Adj x y ↔ G₂.Adj x y) :
    G₁ = G₂ := by
  ext ⟨x, y⟩
  exact h x y

/-- The empty directed graph on `X`, with no directed edges. -/
def empty (X : Type*) : RelDigraph X :=
  ⟨∅⟩

lemma empty_def (X : Type*) : empty X = ⟨∅⟩ :=
  rfl

@[simp, grind =]
lemma edgeSet_empty (X : Type*) : (empty X).edgeSet = ∅ :=
  rfl

@[simp]
lemma not_adj_empty {X : Type*} (x y : X) : ¬ (empty X).Adj x y :=
  fun h ↦ h

/-- The complete directed graph on `X` (including self-loops). -/
def complete (X : Type*) : RelDigraph X :=
  ⟨univ⟩

lemma complete_def (X : Type*) : complete X = ⟨univ⟩ :=
  rfl

@[simp, grind =]
lemma edgeSet_complete (X : Type*) : (complete X).edgeSet = univ :=
  rfl

@[simp, grind .]
lemma adj_complete {X : Type*} (x y : X) : (complete X).Adj x y :=
  Set.mem_univ (x, y)

/-- The bottom element of `RelDigraph X` is `RelDigraph.empty X`. -/
instance instBot (X : Type*) : Bot (RelDigraph X) :=
  ⟨empty X⟩

@[simp, grind =]
lemma edgeSet_bot (X : Type*) : (⊥ : RelDigraph X).edgeSet = ∅ :=
  rfl

@[simp]
lemma not_adj_bot {X : Type*} (x y : X) : ¬ (⊥ : RelDigraph X).Adj x y :=
  fun h ↦ h

/-- The top element of `RelDigraph X` is `RelDigraph.complete X`. -/
instance instTop (X : Type*) : Top (RelDigraph X) :=
  ⟨complete X⟩

@[simp, grind =]
lemma edgeSet_top (X : Type*) : (⊤ : RelDigraph X).edgeSet = univ :=
  rfl

@[simp, grind .]
lemma adj_top {X : Type*} (x y : X) : (⊤ : RelDigraph X).Adj x y :=
  Set.mem_univ (x, y)

/-- On a nonempty vertex type `X`, `RelDigraph X` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial (X : Type*) [Nonempty X] : Nontrivial (RelDigraph X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨⟨⊥, ⊤, fun h ↦ not_adj_bot x x (h ▸ adj_top x x)⟩⟩

/-- Partial order on `RelDigraph X` induced by inclusion of directed edge sets. -/
instance instPartialOrder (X : Type*) : PartialOrder (RelDigraph X) :=
  PartialOrder.lift RelDigraph.edgeSet fun _ _ ↦ RelDigraph.ext

@[simp, grind =]
lemma le_iff_subset {X : Type*} {G₁ G₂ : RelDigraph X} :
    G₁ ≤ G₂ ↔ G₁.edgeSet ⊆ G₂.edgeSet :=
  Iff.rfl

/-- The successor directed graph on `ℕ`, with directed edges `(n, n + 1)` for all `n : ℕ`. -/
def natSucc : RelDigraph ℕ :=
  ⟨{p : ℕ × ℕ | p.2 = p.1 + 1}⟩

lemma natSucc_def : natSucc = ⟨{p : ℕ × ℕ | p.2 = p.1 + 1}⟩ :=
  rfl

@[simp, grind =]
lemma adj_natSucc_iff {m n : ℕ} : natSucc.Adj m n ↔ n = m + 1 :=
  Iff.rfl

/-- Every natural number `n` has a directed edge to `n + 1` in `RelDigraph.natSucc`. -/
lemma adj_natSucc (n : ℕ) : natSucc.Adj n (n + 1) :=
  rfl

/-- A directed graph `G` is **irreflexive** if `¬ G.Adj x x` for every `x : X`. -/
def IsIrrefl {X : Type*} (G : RelDigraph X) : Prop :=
  ∀ x : X, ¬ G.Adj x x

lemma isIrrefl_def {X : Type*} (G : RelDigraph X) : G.IsIrrefl = ∀ x : X, ¬ G.Adj x x :=
  rfl

@[simp, grind =]
lemma isIrrefl_iff {X : Type*} {G : RelDigraph X} : G.IsIrrefl ↔ ∀ x : X, ¬ G.Adj x x :=
  Iff.rfl

/-- The empty directed graph on `X` is irreflexive. -/
lemma isIrrefl_empty (X : Type*) : (empty X).IsIrrefl :=
  fun _ h ↦ h

/-- The successor directed graph `natSucc` on `ℕ` is irreflexive. -/
lemma isIrrefl_natSucc : natSucc.IsIrrefl := by
  intro n h
  simp only [adj_natSucc_iff] at h
  omega

/-- On any nonempty vertex type `X`, the complete directed graph is not irreflexive. -/
lemma not_isIrrefl_complete {X : Type*} [Nonempty X] : ¬ (complete X).IsIrrefl :=
  let ⟨x⟩ := ‹Nonempty X›
  fun h ↦ h x trivial

/-- The complete directed graph on `ℕ` is not irreflexive. -/
lemma not_isIrrefl_complete_nat : ¬ (complete ℕ).IsIrrefl :=
  not_isIrrefl_complete

/-- A directed graph `G : RelDigraph X` on a measurable space `X` is **Borel** if `G.edgeSet` is a
measurable subset of `X × X`. -/
def IsBorel {X : Type*} [MeasurableSpace X] (G : RelDigraph X) : Prop :=
  MeasurableSet G.edgeSet

lemma isBorel_def {X : Type*} [MeasurableSpace X] (G : RelDigraph X) :
    G.IsBorel = MeasurableSet G.edgeSet :=
  rfl

@[simp, grind =]
lemma isBorel_iff {X : Type*} [MeasurableSpace X] {G : RelDigraph X} :
    G.IsBorel ↔ MeasurableSet G.edgeSet :=
  Iff.rfl

/-- The empty directed graph on any measurable space `X` is Borel. -/
lemma isBorel_empty (X : Type*) [MeasurableSpace X] : (empty X).IsBorel :=
  MeasurableSet.empty

/-- The complete directed graph on any measurable space `X` is Borel. -/
lemma isBorel_complete (X : Type*) [MeasurableSpace X] : (complete X).IsBorel :=
  MeasurableSet.univ

/-- The successor directed graph `natSucc` on discrete `ℕ` is Borel. -/
lemma isBorel_natSucc : natSucc.IsBorel :=
  DiscreteMeasurableSpace.forall_measurableSet _

/-- There exists a nontrivial measurable space and a directed graph on it that is not Borel
measurable, providing a `[Nontrivial]` negative witness for `RelDigraph.IsBorel`. -/
lemma exists_nontrivial_not_isBorel :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X) (G : RelDigraph X), ¬ G.IsBorel := by
  let mBool : MeasurableSpace Bool := ⊥
  refine ⟨Bool, mBool, inferInstance, ⟨{((false, false) : Bool × Bool)}⟩, ?_⟩
  intro h
  let f : Bool → Bool × Bool := @Prod.mk Bool Bool false
  have hf : @Measurable Bool (Bool × Bool) mBool
      (@Prod.instMeasurableSpace Bool Bool mBool mBool) f :=
    @measurable_const Bool Bool mBool mBool false |>.prodMk (@measurable_id Bool mBool)
  have hpre := hf h
  have hbot : @MeasurableSet Bool ⊥ (f ⁻¹' {((false, false) : Bool × Bool)}) := hpre
  rw [MeasurableSpace.measurableSet_bot_iff] at hbot
  have hpre := hbot
  rcases hpre with h0 | h1
  · have hmem : false ∈ f ⁻¹' {((false, false) : Bool × Bool)} := rfl
    rw [h0] at hmem
    exact hmem
  · have hmem : true ∈ f ⁻¹' {((false, false) : Bool × Bool)} := by
      rw [h1]
      trivial
    simp [f] at hmem

/-- The induced subdigraph `G.induce F` on a subset `F : Set X`. -/
def induce {X : Type*} (G : RelDigraph X) (F : Set X) : RelDigraph F :=
  ⟨{p : F × F | G.Adj p.1.val p.2.val}⟩

lemma induce_def {X : Type*} (G : RelDigraph X) (F : Set X) :
    G.induce F = ⟨{p : F × F | G.Adj p.1.val p.2.val}⟩ :=
  rfl

@[simp, grind =]
lemma adj_induce_iff {X : Type*} {G : RelDigraph X} {F : Set X} {x y : F} :
    (G.induce F).Adj x y ↔ G.Adj x.val y.val :=
  Iff.rfl

/-- Any induced subdigraph of an irreflexive directed graph is irreflexive. -/
lemma IsIrrefl.induce {X : Type*} {G : RelDigraph X} (hG : G.IsIrrefl) (F : Set X) :
    (G.induce F).IsIrrefl :=
  fun x hx ↦ hG x.val hx

/-- Any induced subdigraph of a Borel digraph is Borel with respect to the subtype measurable
space. -/
lemma IsBorel.induce {X : Type*} [MeasurableSpace X] {G : RelDigraph X} (hG : G.IsBorel)
    (F : Set X) : (G.induce F).IsBorel :=
  (measurable_subtypeVal.prodMap measurable_subtypeVal) hG

end Basic

section HomAndColoring

open Set

/-- A map `h : X → X'` is a **digraph homomorphism** from `G` to `G'` if `G.Adj x y` implies
`G'.Adj (h x) (h y)` for all `x, y : X`. -/
def IsHom {X X' : Type*} (G : RelDigraph X) (G' : RelDigraph X') (h : X → X') : Prop :=
  ∀ ⦃x y : X⦄, G.Adj x y → G'.Adj (h x) (h y)

lemma isHom_def {X X' : Type*} (G : RelDigraph X) (G' : RelDigraph X') (h : X → X') :
    G.IsHom G' h = ∀ ⦃x y : X⦄, G.Adj x y → G'.Adj (h x) (h y) :=
  rfl

@[simp, grind =]
lemma isHom_iff {X X' : Type*} {G : RelDigraph X} {G' : RelDigraph X'} {h : X → X'} :
    G.IsHom G' h ↔ ∀ ⦃x y : X⦄, G.Adj x y → G'.Adj (h x) (h y) :=
  Iff.rfl

/-- The identity map is a digraph homomorphism on every directed graph `G`. -/
lemma isHom_id {X : Type*} (G : RelDigraph X) : G.IsHom G id :=
  fun _ _ h ↦ h

/-- Composition of digraph homomorphisms is a digraph homomorphism. -/
lemma IsHom.comp {X X' X'' : Type*} {G : RelDigraph X} {G' : RelDigraph X'}
    {G'' : RelDigraph X''} {f : X' → X''} {g : X → X'} (hf : G'.IsHom G'' f)
    (hg : G.IsHom G' g) : G.IsHom G'' (f ∘ g) :=
  fun _ _ h ↦ hf (hg h)

/-- A digraph homomorphism out of `G₂` restricts to a homomorphism out of any subdigraph `G₁ ≤ G₂`.
-/
lemma IsHom.mono_left {X X' : Type*} {G₁ G₂ : RelDigraph X} {G' : RelDigraph X'} {h : X → X'}
    (hle : G₁ ≤ G₂) (hh : G₂.IsHom G' h) : G₁.IsHom G' h :=
  fun _ _ hadj ↦ hh (hle hadj)

/-- A digraph homomorphism into `G₁'` is also a homomorphism into any superdigraph `G₁' ≤ G₂'`. -/
lemma IsHom.mono_right {X X' : Type*} {G : RelDigraph X} {G₁' G₂' : RelDigraph X'} {h : X → X'}
    (hle : G₁' ≤ G₂') (hh : G.IsHom G₁' h) : G.IsHom G₂' h :=
  fun _ _ hadj ↦ hle (hh hadj)

/-- The subtype inclusion `Subtype.val : F → X` is a digraph homomorphism `G.induce F → G`. -/
lemma isHom_subtypeVal_induce {X : Type*} (G : RelDigraph X) (F : Set X) :
    (G.induce F).IsHom G Subtype.val :=
  fun _ _ h ↦ h

/-- Successor shift `n ↦ n + 1` is a digraph endomorphism of `natSucc`. -/
lemma isHom_natSucc_add_one : natSucc.IsHom natSucc (fun n : ℕ ↦ n + 1) := by
  intro x y h
  simp only [adj_natSucc_iff] at h ⊢
  omega

/-- The identity map is not a digraph homomorphism from `complete ℕ` to `empty ℕ`. -/
lemma not_isHom_complete_empty_nat : ¬ (complete ℕ).IsHom (empty ℕ) id :=
  fun h ↦ h (adj_complete 0 0)

/-- Existence of a continuous digraph homomorphism from `G` to `G'`. -/
def HasContinuousHom {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    (G : RelDigraph X) (G' : RelDigraph X') : Prop :=
  ∃ h : X → X', Continuous h ∧ G.IsHom G' h

lemma hasContinuousHom_def {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    (G : RelDigraph X) (G' : RelDigraph X') :
    G.HasContinuousHom G' = ∃ h : X → X', Continuous h ∧ G.IsHom G' h :=
  rfl

@[simp, grind =]
lemma hasContinuousHom_iff {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {G : RelDigraph X} {G' : RelDigraph X'} :
    G.HasContinuousHom G' ↔ ∃ h : X → X', Continuous h ∧ G.IsHom G' h :=
  Iff.rfl

/-- Reflexivity of `RelDigraph.HasContinuousHom`. -/
@[refl]
lemma hasContinuousHom_refl {X : Type*} [TopologicalSpace X] (G : RelDigraph X) :
    G.HasContinuousHom G :=
  ⟨id, continuous_id, isHom_id G⟩

/-- Transitivity of `RelDigraph.HasContinuousHom`. -/
lemma HasContinuousHom.trans {X X' X'' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace X''] {G : RelDigraph X} {G' : RelDigraph X'} {G'' : RelDigraph X''}
    (h₁ : G.HasContinuousHom G') (h₂ : G'.HasContinuousHom G'') : G.HasContinuousHom G'' := by
  obtain ⟨f, hf_cont, hf_hom⟩ := h₁
  obtain ⟨g, hg_cont, hg_hom⟩ := h₂
  exact ⟨g ∘ f, hg_cont.comp hf_cont, hg_hom.comp hf_hom⟩

/-- There is no continuous digraph homomorphism from `complete ℕ` to `empty ℕ`. -/
lemma not_hasContinuousHom_complete_empty_nat : ¬ (complete ℕ).HasContinuousHom (empty ℕ) :=
  fun ⟨_, _, hh⟩ ↦ hh (adj_complete 0 0)

/-- Existence of a Borel-measurable digraph homomorphism from `G` to `G'`. -/
def HasBorelHom {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (G : RelDigraph X) (G' : RelDigraph X') : Prop :=
  ∃ h : X → X', Measurable h ∧ G.IsHom G' h

lemma hasBorelHom_def {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    (G : RelDigraph X) (G' : RelDigraph X') :
    G.HasBorelHom G' = ∃ h : X → X', Measurable h ∧ G.IsHom G' h :=
  rfl

@[simp, grind =]
lemma hasBorelHom_iff {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    {G : RelDigraph X} {G' : RelDigraph X'} :
    G.HasBorelHom G' ↔ ∃ h : X → X', Measurable h ∧ G.IsHom G' h :=
  Iff.rfl

/-- Reflexivity of `RelDigraph.HasBorelHom`. -/
@[refl]
lemma hasBorelHom_refl {X : Type*} [MeasurableSpace X] (G : RelDigraph X) :
    G.HasBorelHom G :=
  ⟨id, measurable_id, isHom_id G⟩

/-- Transitivity of `RelDigraph.HasBorelHom`. -/
lemma HasBorelHom.trans {X X' X'' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace X''] {G : RelDigraph X} {G' : RelDigraph X'} {G'' : RelDigraph X''}
    (h₁ : G.HasBorelHom G') (h₂ : G'.HasBorelHom G'') : G.HasBorelHom G'' := by
  obtain ⟨f, hf_meas, hf_hom⟩ := h₁
  obtain ⟨g, hg_meas, hg_hom⟩ := h₂
  exact ⟨g ∘ f, hg_meas.comp hf_meas, hg_hom.comp hf_hom⟩

/-- In topological spaces with Borel measurable opens and a Borel target space, every continuous
digraph homomorphism is a Borel homomorphism. -/
lemma HasContinuousHom.hasBorelHom {X X' : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X']
    {G : RelDigraph X} {G' : RelDigraph X'} (h : G.HasContinuousHom G') : G.HasBorelHom G' := by
  obtain ⟨f, hf_cont, hf_hom⟩ := h
  exact ⟨f, hf_cont.measurable, hf_hom⟩

/-- Every induced subdigraph `G.induce F` admits a Borel homomorphism into `G`. -/
lemma hasBorelHom_induce {X : Type*} [MeasurableSpace X] (G : RelDigraph X) (F : Set X) :
    (G.induce F).HasBorelHom G :=
  ⟨Subtype.val, measurable_subtypeVal, isHom_subtypeVal_induce G F⟩

/-- There is no Borel digraph homomorphism from `complete ℕ` to `empty ℕ`. -/
lemma not_hasBorelHom_complete_empty_nat : ¬ (complete ℕ).HasBorelHom (empty ℕ) :=
  fun ⟨_, _, hh⟩ ↦ hh (adj_complete 0 0)

/-- A map `c : X → Y` is a **proper coloring** of a directed graph `G : RelDigraph X` if
`G.Adj x₁ x₂ → c x₁ ≠ c x₂` for all `x₁, x₂ : X`. -/
def IsColoring {X Y : Type*} (G : RelDigraph X) (c : X → Y) : Prop :=
  ∀ ⦃x₁ x₂ : X⦄, G.Adj x₁ x₂ → c x₁ ≠ c x₂

lemma isColoring_def {X Y : Type*} (G : RelDigraph X) (c : X → Y) :
    G.IsColoring c = ∀ ⦃x₁ x₂ : X⦄, G.Adj x₁ x₂ → c x₁ ≠ c x₂ :=
  rfl

@[simp, grind =]
lemma isColoring_iff {X Y : Type*} {G : RelDigraph X} {c : X → Y} :
    G.IsColoring c ↔ ∀ ⦃x₁ x₂ : X⦄, G.Adj x₁ x₂ → c x₁ ≠ c x₂ :=
  Iff.rfl

/-- Bridge to `SetRel.IsIndependent` (`TauCeti.SetTheory.Descriptive.BorelColoring`): `c : X → Y`
is a proper coloring of `G` if and only if every color fiber `c ⁻¹' {y}` is
`G.edgeSet`-independent. -/
theorem isColoring_iff_forall_isIndependent_preimage {X Y : Type*} {G : RelDigraph X}
    {c : X → Y} :
    G.IsColoring c ↔ ∀ y : Y, SetRel.IsIndependent G.edgeSet (c ⁻¹' {y}) := by
  simp only [isColoring_iff, SetRel.isIndependent_iff, mem_preimage, mem_singleton_iff, adj_iff]
  exact ⟨fun hc y x₁ hx₁ x₂ hx₂ hadj ↦ hc hadj (hx₁.trans hx₂.symm),
    fun hind x₁ x₂ hadj heq ↦ hind (c x₂) heq rfl hadj⟩

/-- Pulling back a proper coloring along a digraph homomorphism yields a proper coloring. -/
lemma IsColoring.comp_isHom {X X' Y : Type*} {G : RelDigraph X} {G' : RelDigraph X'}
    {c : X' → Y} (hc : G'.IsColoring c) {h : X → X'} (hh : G.IsHom G' h) :
    G.IsColoring (c ∘ h) :=
  fun _ _ hadj ↦ hc (hh hadj)

/-- Post-composing a proper coloring with an injective map preserves properness. -/
lemma IsColoring.comp_injective {X Y Z : Type*} {G : RelDigraph X} {c : X → Y}
    (hc : G.IsColoring c) {e : Y → Z} (he : Function.Injective e) :
    G.IsColoring (e ∘ c) :=
  fun _ _ hadj hEq ↦ hc hadj (he hEq)

/-- A proper coloring of `G₂` is also a proper coloring of any subdigraph `G₁ ≤ G₂`. -/
lemma IsColoring.mono {X Y : Type*} {G₁ G₂ : RelDigraph X} {c : X → Y} (hle : G₁ ≤ G₂)
    (hc : G₂.IsColoring c) : G₁.IsColoring c :=
  fun _ _ hadj ↦ hc (hle hadj)

/-- Every map out of `X` is a proper coloring of `empty X`. -/
lemma isColoring_empty {X Y : Type*} (c : X → Y) : (empty X).IsColoring c :=
  fun _ _ h ↦ False.elim h

/-- Reduction modulo `2` is a proper coloring of `natSucc`. -/
lemma isColoring_natSucc_mod_two : natSucc.IsColoring (fun n : ℕ ↦ n % 2) := by
  intro x y h
  simp only [adj_natSucc_iff] at h
  subst h
  dsimp only
  omega

/-- No function `c : ℕ → ℕ` is a proper coloring of `complete ℕ`. -/
lemma not_isColoring_complete_nat (c : ℕ → ℕ) : ¬ (complete ℕ).IsColoring c :=
  fun h ↦ h (adj_complete 0 0) rfl

/-- The symmetric directed graph `(X, Γ.Adj)` associated to an undirected `SimpleGraph X`. -/
def ofSimpleGraph {X : Type*} (Γ : SimpleGraph X) : RelDigraph X :=
  ⟨{p : X × X | Γ.Adj p.1 p.2}⟩

lemma ofSimpleGraph_def {X : Type*} (Γ : SimpleGraph X) :
    ofSimpleGraph Γ = ⟨{p : X × X | Γ.Adj p.1 p.2}⟩ :=
  rfl

@[simp, grind =]
lemma edgeSet_ofSimpleGraph {X : Type*} (Γ : SimpleGraph X) :
    (ofSimpleGraph Γ).edgeSet = {p : X × X | Γ.Adj p.1 p.2} :=
  rfl

@[simp, grind =]
lemma adj_ofSimpleGraph_iff {X : Type*} {Γ : SimpleGraph X} {x y : X} :
    (ofSimpleGraph Γ).Adj x y ↔ Γ.Adj x y :=
  Iff.rfl

/-- The directed graph associated to any simple graph is irreflexive. -/
lemma isIrrefl_ofSimpleGraph {X : Type*} (Γ : SimpleGraph X) : (ofSimpleGraph Γ).IsIrrefl :=
  fun x ↦ Γ.loopless.irrefl x

/-- `ofSimpleGraph Γ` is Borel if and only if the adjacency relation of `Γ` is measurable on
`X × X`. -/
@[grind =]
theorem isBorel_ofSimpleGraph_iff {X : Type*} [MeasurableSpace X] {Γ : SimpleGraph X} :
    (ofSimpleGraph Γ).IsBorel ↔ MeasurableSet {p : X × X | Γ.Adj p.1 p.2} :=
  Iff.rfl

/-- Every proper vertex coloring `C : Γ.Coloring Y` of a simple graph `Γ` is a proper digraph
coloring of `ofSimpleGraph Γ`. -/
lemma isColoring_ofSimpleGraph_of_coloring {X Y : Type*} {Γ : SimpleGraph X}
    (C : Γ.Coloring Y) : (ofSimpleGraph Γ).IsColoring C :=
  fun _ _ hadj ↦ C.valid hadj

/-- Every proper digraph coloring `c : X → Y` of `ofSimpleGraph Γ` defines a `SimpleGraph.Coloring`
of `Γ`. -/
def IsColoring.toSimpleGraphColoring {X Y : Type*} {Γ : SimpleGraph X} {c : X → Y}
    (hc : (ofSimpleGraph Γ).IsColoring c) : Γ.Coloring Y :=
  SimpleGraph.Coloring.mk c fun hadj ↦ hc hadj

lemma IsColoring.toSimpleGraphColoring_def {X Y : Type*} {Γ : SimpleGraph X} {c : X → Y}
    (hc : (ofSimpleGraph Γ).IsColoring c) :
    hc.toSimpleGraphColoring = SimpleGraph.Coloring.mk c fun hadj ↦ hc hadj :=
  rfl

@[simp, grind =]
lemma IsColoring.toSimpleGraphColoring_apply {X Y : Type*} {Γ : SimpleGraph X} {c : X → Y}
    (hc : (ofSimpleGraph Γ).IsColoring c) (x : X) :
    hc.toSimpleGraphColoring x = c x :=
  rfl

/-- A map `c : X → Y` is a **Borel coloring** of `G` if `c` is measurable and `G.IsColoring c`. -/
def IsBorelColoring {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (G : RelDigraph X) (c : X → Y) : Prop :=
  Measurable c ∧ G.IsColoring c

lemma isBorelColoring_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (G : RelDigraph X) (c : X → Y) :
    G.IsBorelColoring c = (Measurable c ∧ G.IsColoring c) :=
  rfl

@[simp, grind =]
lemma isBorelColoring_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {G : RelDigraph X} {c : X → Y} :
    G.IsBorelColoring c ↔ Measurable c ∧ G.IsColoring c :=
  Iff.rfl

/-- Every Borel coloring is measurable. -/
lemma IsBorelColoring.measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {G : RelDigraph X} {c : X → Y} (hc : G.IsBorelColoring c) : Measurable c :=
  hc.1

/-- Every Borel coloring is a proper coloring. -/
lemma IsBorelColoring.isColoring {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {G : RelDigraph X} {c : X → Y} (hc : G.IsBorelColoring c) : G.IsColoring c :=
  hc.2

/-- Pulling back a Borel coloring along a Borel digraph homomorphism yields a Borel coloring. -/
lemma IsBorelColoring.comp_isHom {X X' Y : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace Y] {G : RelDigraph X} {G' : RelDigraph X'} {c : X' → Y}
    (hc : G'.IsBorelColoring c) {h : X → X'} (hh_meas : Measurable h) (hh_hom : G.IsHom G' h) :
    G.IsBorelColoring (c ∘ h) :=
  ⟨hc.1.comp hh_meas, hc.2.comp_isHom hh_hom⟩

/-- A Borel coloring of `G₂` is also a Borel coloring of any subdigraph `G₁ ≤ G₂`. -/
lemma IsBorelColoring.mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {G₁ G₂ : RelDigraph X} {c : X → Y} (hle : G₁ ≤ G₂) (hc : G₂.IsBorelColoring c) :
    G₁.IsBorelColoring c :=
  ⟨hc.1, hc.2.mono hle⟩

/-- Bridge to `SetRel.HasCountableBorelColoring` (`TauCeti.SetTheory.Descriptive.BorelColoring`):
`G.edgeSet` has a countable Borel coloring if and only if `G` admits a `ℕ`-valued Borel coloring. -/
theorem hasCountableBorelColoring_edgeSet_iff {X : Type*} [MeasurableSpace X] (G : RelDigraph X) :
    SetRel.HasCountableBorelColoring G.edgeSet ↔ ∃ c : X → ℕ, G.IsBorelColoring c :=
  SetRel.hasCountableBorelColoring_iff

/-- Bridge to `SimpleGraph.Coloring` for `ofSimpleGraph Γ`: `ofSimpleGraph Γ` admits a `Y`-valued
Borel coloring if and only if `Γ` admits a measurable `Γ.Coloring Y`. -/
theorem exists_isBorelColoring_ofSimpleGraph_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (Γ : SimpleGraph X) :
    (∃ c : X → Y, (ofSimpleGraph Γ).IsBorelColoring c) ↔
      ∃ C : Γ.Coloring Y, Measurable C :=
  ⟨fun ⟨_, hm, hc⟩ ↦ ⟨hc.toSimpleGraphColoring, hm⟩,
    fun ⟨C, hm⟩ ↦ ⟨C, hm, isColoring_ofSimpleGraph_of_coloring C⟩⟩

/-- The identity map is a Borel coloring of `empty X`. -/
lemma isBorelColoring_empty_id (X : Type*) [MeasurableSpace X] :
    (empty X).IsBorelColoring (id : X → X) :=
  ⟨measurable_id, isColoring_empty id⟩

/-- Reduction modulo `2` is a Borel coloring of `natSucc`. -/
lemma isBorelColoring_natSucc_mod_two : natSucc.IsBorelColoring (fun n : ℕ ↦ n % 2) :=
  ⟨measurable_of_countable _, isColoring_natSucc_mod_two⟩

/-- Parity indicator `n ↦ decide (n % 2 = 1)` is a digraph homomorphism from `natSucc` into
`ofSimpleGraph (⊤ : SimpleGraph Bool)`. -/
lemma isHom_natSucc_ofSimpleGraph_top_bool :
    natSucc.IsHom (ofSimpleGraph (⊤ : SimpleGraph Bool)) (fun n : ℕ ↦ decide (n % 2 = 1)) := by
  intro x y h
  simp only [adj_natSucc_iff] at h
  simp only [adj_ofSimpleGraph_iff, SimpleGraph.top_adj, ne_eq, decide_eq_decide]
  omega

/-- There exists a continuous digraph homomorphism from `natSucc` into
`ofSimpleGraph (⊤ : SimpleGraph Bool)`. -/
lemma hasContinuousHom_natSucc_ofSimpleGraph_top_bool :
    natSucc.HasContinuousHom (ofSimpleGraph (⊤ : SimpleGraph Bool)) :=
  ⟨fun n ↦ decide (n % 2 = 1), continuous_of_discreteTopology, isHom_natSucc_ofSimpleGraph_top_bool⟩

/-- There exists a Borel digraph homomorphism from `natSucc` into
`ofSimpleGraph (⊤ : SimpleGraph Bool)`. -/
lemma hasBorelHom_natSucc_ofSimpleGraph_top_bool :
    natSucc.HasBorelHom (ofSimpleGraph (⊤ : SimpleGraph Bool)) :=
  ⟨fun n ↦ decide (n % 2 = 1), measurable_of_countable _, isHom_natSucc_ofSimpleGraph_top_bool⟩

/-- No function `c : ℕ → ℕ` is a Borel coloring of `complete ℕ`. -/
lemma not_isBorelColoring_complete_nat (c : ℕ → ℕ) : ¬ (complete ℕ).IsBorelColoring c :=
  fun h ↦ not_isColoring_complete_nat c h.2

end HomAndColoring

section BorelChromaticNumber

open Set Cardinal

/-- The set of cardinalities `#(Set.range c)` of Borel colorings `c : X → Y` of `G` into Polish
Borel spaces `Y : Type`. -/
def borelChromaticSet {X : Type*} [MeasurableSpace X] (G : RelDigraph X) : Set Cardinal.{0} :=
  {κ : Cardinal.{0} | ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (c : X → Y),
    G.IsBorelColoring c ∧ #(range c) = κ}

lemma borelChromaticSet_def {X : Type*} [MeasurableSpace X] (G : RelDigraph X) :
    G.borelChromaticSet =
      {κ : Cardinal.{0} | ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
        (_ : MeasurableSpace Y) (_ : BorelSpace Y) (c : X → Y),
        G.IsBorelColoring c ∧ #(range c) = κ} :=
  rfl

@[simp, grind =]
lemma mem_borelChromaticSet_iff {X : Type*} [MeasurableSpace X] {G : RelDigraph X}
    {κ : Cardinal.{0}} :
    κ ∈ G.borelChromaticSet ↔
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
        (_ : MeasurableSpace Y) (_ : BorelSpace Y) (c : X → Y),
        G.IsBorelColoring c ∧ #(range c) = κ :=
  Iff.rfl

/-- The cardinality `#(Set.range c)` of any Borel coloring `c` into a Polish Borel space belongs to
`G.borelChromaticSet`. -/
lemma mem_borelChromaticSet_of_isBorelColoring {X : Type*} [MeasurableSpace X] {G : RelDigraph X}
    {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X → Y} (hc : G.IsBorelColoring c) : #(range c) ∈ G.borelChromaticSet :=
  ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, c, hc, rfl⟩

/-- Every cardinal in `G.borelChromaticSet` is bounded above by `𝔠`. -/
lemma le_continuum_of_mem_borelChromaticSet {X : Type*} [MeasurableSpace X] {G : RelDigraph X}
    {κ : Cardinal.{0}} (hκ : κ ∈ G.borelChromaticSet) : κ ≤ 𝔠 := by
  obtain ⟨Y, _, _, _, _, c, _, rfl⟩ := hκ
  exact TauCeti.mk_le_continuum_of_secondCountableTopology (range c)

/-- The **Borel chromatic number** `χ_B(G)` of a directed graph `G` on a measurable space `X`,
defined as the least cardinality `#(Set.range c)` of a Borel coloring `c : X → Y` into a Polish
Borel space `Y` when `G.borelChromaticSet` is nonempty, and `Order.succ 𝔠` (`𝔠⁺`) when no such
Borel coloring exists. -/
noncomputable def borelChromaticNumber {X : Type*} [MeasurableSpace X]
    (G : RelDigraph X) : Cardinal.{0} := by
  classical
  exact if G.borelChromaticSet.Nonempty then sInf G.borelChromaticSet else Order.succ 𝔠

lemma borelChromaticNumber_def {X : Type*} [MeasurableSpace X] (G : RelDigraph X) :
    G.borelChromaticNumber =
      (by classical exact if G.borelChromaticSet.Nonempty then sInf G.borelChromaticSet
        else Order.succ 𝔠) :=
  rfl

/-- When `G.borelChromaticSet` is nonempty, `G.borelChromaticNumber` equals its infimum. -/
lemma borelChromaticNumber_eq_sInf {X : Type*} [MeasurableSpace X] {G : RelDigraph X}
    (h : G.borelChromaticSet.Nonempty) : G.borelChromaticNumber = sInf G.borelChromaticSet := by
  classical
  rw [borelChromaticNumber_def]
  exact ite_eq_left h

/-- When `G.borelChromaticSet` is empty, `G.borelChromaticNumber` equals `Order.succ 𝔠`. -/
lemma borelChromaticNumber_eq_succ_continuum_of_not_nonempty {X : Type*} [MeasurableSpace X]
    {G : RelDigraph X} (h : ¬ G.borelChromaticSet.Nonempty) :
    G.borelChromaticNumber = Order.succ 𝔠 := by
  classical
  rw [borelChromaticNumber_def]
  exact ite_eq_right h

/-- When `G.borelChromaticSet` is nonempty, `G.borelChromaticNumber` attains its minimum in
`G.borelChromaticSet`. -/
lemma borelChromaticNumber_mem_of_nonempty {X : Type*} [MeasurableSpace X] {G : RelDigraph X}
    (h : G.borelChromaticSet.Nonempty) : G.borelChromaticNumber ∈ G.borelChromaticSet := by
  rw [borelChromaticNumber_eq_sInf h]
  exact csInf_mem h

/-- `G.borelChromaticNumber` is bounded above by every cardinal in `G.borelChromaticSet`. -/
lemma borelChromaticNumber_le_of_mem {X : Type*} [MeasurableSpace X] {G : RelDigraph X}
    {κ : Cardinal.{0}} (hκ : κ ∈ G.borelChromaticSet) : G.borelChromaticNumber ≤ κ := by
  rw [borelChromaticNumber_eq_sInf ⟨κ, hκ⟩]
  exact csInf_le' hκ

/-- `G.borelChromaticNumber` is at most `#(Set.range c)` for any Borel coloring `c` into a Polish
Borel space. -/
lemma borelChromaticNumber_le_of_isBorelColoring {X : Type*} [MeasurableSpace X] {G : RelDigraph X}
    {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X → Y} (hc : G.IsBorelColoring c) : G.borelChromaticNumber ≤ #(range c) :=
  borelChromaticNumber_le_of_mem (mem_borelChromaticSet_of_isBorelColoring hc)

/-- If `G.borelChromaticNumber ≤ 𝔠`, then `G.borelChromaticSet` is nonempty. -/
lemma borelChromaticSet_nonempty_of_borelChromaticNumber_le_continuum {X : Type*}
    [MeasurableSpace X] {G : RelDigraph X} (h : G.borelChromaticNumber ≤ 𝔠) :
    G.borelChromaticSet.Nonempty := by
  by_contra hne
  rw [borelChromaticNumber_eq_succ_continuum_of_not_nonempty hne] at h
  exact (Order.lt_succ 𝔠).not_ge h

/-- `G.borelChromaticNumber ≤ 𝔠` if and only if `G` admits a Borel coloring into some Polish Borel
space. -/
theorem borelChromaticNumber_le_continuum_iff {X : Type*} [MeasurableSpace X] (G : RelDigraph X) :
    G.borelChromaticNumber ≤ 𝔠 ↔ G.borelChromaticSet.Nonempty :=
  ⟨borelChromaticSet_nonempty_of_borelChromaticNumber_le_continuum,
    fun h ↦ le_continuum_of_mem_borelChromaticSet (borelChromaticNumber_mem_of_nonempty h)⟩

/-- **Monotonicity of `borelChromaticNumber` along Borel homomorphisms**: if `G.HasBorelHom G'`,
then `G.borelChromaticNumber ≤ G'.borelChromaticNumber`. -/
theorem borelChromaticNumber_le_of_hasBorelHom {X X' : Type*} [MeasurableSpace X]
    [MeasurableSpace X'] {G : RelDigraph X} {G' : RelDigraph X'} (h : G.HasBorelHom G') :
    G.borelChromaticNumber ≤ G'.borelChromaticNumber := by
  by_cases hne : G'.borelChromaticSet.Nonempty
  · obtain ⟨Y, _, _, _, _, c, hc, hcard⟩ := borelChromaticNumber_mem_of_nonempty hne
    obtain ⟨f, hf_meas, hf_hom⟩ := h
    have hc' : G.IsBorelColoring (c ∘ f) := hc.comp_isHom hf_meas hf_hom
    exact (borelChromaticNumber_le_of_isBorelColoring hc').trans
      ((Cardinal.mk_le_mk_of_subset (range_comp_subset_range f c)).trans hcard.le)
  · rw [borelChromaticNumber_eq_succ_continuum_of_not_nonempty hne]
    by_cases hneG : G.borelChromaticSet.Nonempty
    · exact (le_continuum_of_mem_borelChromaticSet
        (borelChromaticNumber_mem_of_nonempty hneG)).trans (Order.le_succ 𝔠)
    · rw [borelChromaticNumber_eq_succ_continuum_of_not_nonempty hneG]

/-- Monotonicity of `borelChromaticNumber` under edge-set inclusion `G₁ ≤ G₂`. -/
theorem borelChromaticNumber_mono {X : Type*} [MeasurableSpace X] {G₁ G₂ : RelDigraph X}
    (hle : G₁ ≤ G₂) : G₁.borelChromaticNumber ≤ G₂.borelChromaticNumber :=
  borelChromaticNumber_le_of_hasBorelHom ⟨id, measurable_id, fun _ _ h ↦ hle h⟩

/-- For every subset `F : Set X`, `(G.induce F).borelChromaticNumber ≤ G.borelChromaticNumber`. -/
theorem borelChromaticNumber_induce_le {X : Type*} [MeasurableSpace X] (G : RelDigraph X)
    (F : Set X) : (G.induce F).borelChromaticNumber ≤ G.borelChromaticNumber :=
  borelChromaticNumber_le_of_hasBorelHom (hasBorelHom_induce G F)

/-- Monotonicity of induced Borel chromatic numbers with respect to subset inclusion `S ⊆ T`. -/
theorem borelChromaticNumber_induce_mono {X : Type*} [MeasurableSpace X] (G : RelDigraph X)
    {S T : Set X} (hST : S ⊆ T) :
    (G.induce S).borelChromaticNumber ≤ (G.induce T).borelChromaticNumber :=
  borelChromaticNumber_le_of_hasBorelHom
    ⟨fun x : S ↦ ⟨x.val, hST x.property⟩, measurable_subtypeVal.subtype_mk, fun _ _ hadj ↦ hadj⟩

/-- Composing a Borel measurable map `c : X → Y` into a `T₁` Borel space `Y` with an injection
`e : range c → α` into a countable measurable space `α` yields a measurable map `X → α`. -/
lemma measurable_comp_rangeFactorization_of_injective
    {X Y α : Type*} [MeasurableSpace X] [TopologicalSpace Y] [T1Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace α] [Countable α]
    {c : X → Y} (hc : Measurable c) {e : range c → α} (he : Function.Injective e) :
    Measurable (fun x ↦ e (rangeFactorization c x)) := by
  intro S _
  have hS : (fun x ↦ e (rangeFactorization c x)) ⁻¹' S =
      ⋃ a : S, (fun x ↦ e (rangeFactorization c x)) ⁻¹' ({a.val} : Set α) := by
    ext x
    simp
  rw [hS]
  refine MeasurableSet.iUnion fun a ↦ ?_
  by_cases ha : a.val ∈ range e
  · obtain ⟨⟨y, hy⟩, hya⟩ := ha
    have hpre : (fun x ↦ e (rangeFactorization c x)) ⁻¹' {a.val} = c ⁻¹' {y} := by
      rw [← hya]
      ext x
      simp only [mem_preimage, mem_singleton_iff, he.eq_iff, Subtype.ext_iff]
      rfl
    rw [hpre]
    exact hc isClosed_singleton.measurableSet
  · have hpre : (fun x ↦ e (rangeFactorization c x)) ⁻¹' {a.val} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun hEq ↦ ha ⟨rangeFactorization c x, hEq⟩
    rw [hpre]
    exact MeasurableSet.empty

private lemma exists_isBorelColoring_of_cardinal_le {X : Type*} {α Y : Type} [MeasurableSpace X]
    {G : RelDigraph X} [MeasurableSpace α] [Countable α] [TopologicalSpace Y] [T1Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {c : X → Y} (hc : G.IsBorelColoring c)
    (hcard : #(range c) ≤ #α) : ∃ c' : X → α, G.IsBorelColoring c' := by
  obtain ⟨⟨e, he⟩⟩ := (Cardinal.le_def _ _).mp hcard
  exact ⟨_, measurable_comp_rangeFactorization_of_injective hc.1 he,
    fun _ _ h hE ↦ hc.2 h (congrArg Subtype.val (he hE))⟩

/-- For every `k : ℕ`, `G.borelChromaticNumber ≤ k` if and only if `G` admits a Borel coloring into
`Fin k`. -/
theorem borelChromaticNumber_le_natCast_iff {X : Type*} [MeasurableSpace X]
    (G : RelDigraph X) (k : ℕ) :
    G.borelChromaticNumber ≤ (k : Cardinal.{0}) ↔ ∃ c : X → Fin k, G.IsBorelColoring c := by
  constructor
  · intro hk
    have hle_cont : G.borelChromaticNumber ≤ 𝔠 :=
      hk.trans ((Cardinal.natCast_lt_aleph0 (n := k)).le.trans Cardinal.aleph0_le_continuum)
    obtain ⟨Y, _, _, _, _, c, hc, hcard⟩ :=
      borelChromaticNumber_mem_of_nonempty
        (borelChromaticSet_nonempty_of_borelChromaticNumber_le_continuum hle_cont)
    have hcard_le : #(range c) ≤ #(Fin k) := by
      rw [Cardinal.mk_fin, hcard]
      exact hk
    exact exists_isBorelColoring_of_cardinal_le hc hcard_le
  · rintro ⟨c, hc⟩
    have : PolishSpace (Fin k) := inferInstance
    exact (borelChromaticNumber_le_of_isBorelColoring hc).trans
      ((Cardinal.mk_subtype_le (· ∈ range c)).trans (by simp))

/-- `G.borelChromaticNumber < ℵ₀` if and only if `G` admits a Borel coloring into `Fin k` for some
`k : ℕ`. -/
theorem borelChromaticNumber_lt_aleph0_iff {X : Type*} [MeasurableSpace X] (G : RelDigraph X) :
    G.borelChromaticNumber < ℵ₀ ↔ ∃ (k : ℕ) (c : X → Fin k), G.IsBorelColoring c := by
  rw [Cardinal.lt_aleph0]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, (G.borelChromaticNumber_le_natCast_iff k).mp hk.le⟩,
    fun ⟨k, c, hc⟩ ↦ Cardinal.lt_aleph0.mp
      (lt_of_le_of_lt ((G.borelChromaticNumber_le_natCast_iff k).mpr ⟨c, hc⟩)
        Cardinal.natCast_lt_aleph0)⟩

/-- `G.borelChromaticNumber ≤ ℵ₀` if and only if `G` admits a Borel coloring into `ℕ`. -/
theorem borelChromaticNumber_le_aleph0_iff {X : Type*} [MeasurableSpace X] (G : RelDigraph X) :
    G.borelChromaticNumber ≤ ℵ₀ ↔ ∃ c : X → ℕ, G.IsBorelColoring c := by
  constructor
  · intro hk
    have hle_cont : G.borelChromaticNumber ≤ 𝔠 := hk.trans Cardinal.aleph0_le_continuum
    obtain ⟨Y, _, _, _, _, c, hc, hcard⟩ :=
      borelChromaticNumber_mem_of_nonempty
        (borelChromaticSet_nonempty_of_borelChromaticNumber_le_continuum hle_cont)
    have hcard_le : #(range c) ≤ #ℕ := by
      rw [Cardinal.mk_nat, hcard]
      exact hk
    exact exists_isBorelColoring_of_cardinal_le hc hcard_le
  · rintro ⟨c, hc⟩
    exact (borelChromaticNumber_le_of_isBorelColoring hc).trans
      ((Cardinal.mk_subtype_le (· ∈ range c)).trans (by simp))

/-- Bridge to `SetRel.HasCountableBorelColoring`: `G.borelChromaticNumber ≤ ℵ₀` if and only if
`G.edgeSet` has a countable Borel coloring. -/
theorem borelChromaticNumber_le_aleph0_iff_hasCountableBorelColoring {X : Type*}
    [MeasurableSpace X] (G : RelDigraph X) :
    G.borelChromaticNumber ≤ ℵ₀ ↔ SetRel.HasCountableBorelColoring G.edgeSet :=
  G.borelChromaticNumber_le_aleph0_iff.trans (hasCountableBorelColoring_edgeSet_iff G).symm

/-- On any nonempty measurable space `X`, `(empty X).borelChromaticNumber = 1`. -/
@[simp, grind =]
theorem borelChromaticNumber_empty (X : Type*) [MeasurableSpace X] [Nonempty X] :
    (empty X).borelChromaticNumber = 1 := by
  apply le_antisymm
  · simpa using ((empty X).borelChromaticNumber_le_natCast_iff 1).mpr
      ⟨fun _ ↦ 0, measurable_const, isColoring_empty _⟩
  · by_contra! hlt
    have h0 : (empty X).borelChromaticNumber ≤ (0 : ℕ) := by
      rcases Cardinal.lt_aleph0.mp (hlt.trans Cardinal.one_lt_aleph0) with ⟨k, hk_eq⟩
      rw [hk_eq] at hlt ⊢
      have hk1 : k < 1 := by exact_mod_cast hlt
      have hk0 : k ≤ 0 := by omega
      exact_mod_cast hk0
    obtain ⟨c, -⟩ := ((empty X).borelChromaticNumber_le_natCast_iff 0).mp h0
    obtain ⟨x⟩ := ‹Nonempty X›
    exact Fin.elim0 (c x)

/-- On any nonempty measurable space `X`, `(complete X).borelChromaticNumber = Order.succ 𝔠`. -/
@[simp, grind =]
theorem borelChromaticNumber_complete (X : Type*) [MeasurableSpace X] [Nonempty X] :
    (complete X).borelChromaticNumber = Order.succ 𝔠 := by
  refine borelChromaticNumber_eq_succ_continuum_of_not_nonempty ?_
  rintro ⟨_, _, _, _, _, _, c, hc, _⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  exact hc.2 (adj_complete x x) rfl

/-- The successor digraph `natSucc` on `ℕ` has Borel chromatic number `2`. -/
@[simp, grind =]
theorem borelChromaticNumber_natSucc : natSucc.borelChromaticNumber = 2 := by
  apply le_antisymm
  · simpa using (natSucc.borelChromaticNumber_le_natCast_iff 2).mpr
      ⟨fun n ↦ ⟨n % 2, Nat.mod_lt n (by omega)⟩, measurable_of_countable _, fun x y h heq ↦ by
        simp only [adj_natSucc_iff] at h
        have hval : x % 2 = y % 2 := congrArg Fin.val heq
        omega⟩
  · by_contra! hlt
    have hle1 : natSucc.borelChromaticNumber ≤ (1 : ℕ) := by
      rcases Cardinal.lt_aleph0.mp (hlt.trans (by norm_num : (2 : Cardinal.{0}) < ℵ₀)) with
        ⟨k, hk_eq⟩
      rw [hk_eq] at hlt ⊢
      have hk2 : k < 2 := by exact_mod_cast hlt
      have hk1 : k ≤ 1 := by omega
      exact_mod_cast hk1
    obtain ⟨c, hc⟩ := (natSucc.borelChromaticNumber_le_natCast_iff 1).mp hle1
    exact hc.2 (adj_natSucc 0) (Subsingleton.elim (c 0) (c 1))

end BorelChromaticNumber

end RelDigraph

end Descriptive
