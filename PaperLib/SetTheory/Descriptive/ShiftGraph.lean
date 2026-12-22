module

public import PaperLib.SetTheory.Descriptive.BorelDigraph
public import PaperLib.SetTheory.Descriptive.Defs
public import PaperLib.SetTheory.Descriptive.GalvinPrikry

/-!
# Functional Directed Graphs, the Shift Graph, and Miller's Characterization

This module develops functional directed graphs, the shift graph on the Ramsey space
$[\omega]^\infty$ (`Descriptive.InfSubNat`) of infinite subsets of $\mathbb{N}$, its classical
$2$-coloring and Galvin–Prikry Borel chromatic number $\aleph_0$, continuous and Borel homomorphism
obstructions into finite irreflexive digraphs, and Miller's characterization of shift-invariant
subspaces with finite Borel chromatic number:
1. Functional directed graphs `Descriptive.funDigraph` ($\mathcal{D}_f$) and symmetric functional
   graphs `Descriptive.funGraph` ($\mathcal{G}_f$), Borel regularity, symmetry invariance of
   colorings and $\chi_B$, and compatibility with restriction to $f$-invariant subsets.
2. The shift directed graph `Descriptive.shiftDigraphInf` ($\mathcal{D}_{\mathsf{S}}$), the shift
   graph `Descriptive.shiftGraphInf` ($\mathcal{G}_{\mathsf{S}}$), and its locally finite Borel
   `SimpleGraph` incarnation `Descriptive.shiftSimpleGraphInf` on $[\omega]^\infty$, classical
   $2$-colorability (`Descriptive.exists_isColoring_shiftGraphInf_bool`), countable Borel
   colorability via `InfSubNat.min`, absence of Borel/continuous homomorphisms into finite
   irreflexive digraphs, and the Galvin–Prikry theorem that
   $\chi_B(\mathcal{G}_{\mathsf{S}}) = \chi_B(\mathcal{D}_{\mathsf{S}}) = \aleph_0$.
3. Miller's four-way equivalence (`Descriptive.miller_shiftGraphInf_induce_tfae`) characterizing
   when a shift-invariant subset $F \subseteq [\omega]^\infty$ satisfies
   $\chi_B(\mathcal{G}_{\mathsf{S}}|_F) < \aleph_0$ in terms of
   $\chi_B(\mathcal{G}_{\mathsf{S}}|_F) \le 4$, Borel homomorphisms into $K_4$, and Borel orbit
   oscillation.

## Main declarations

- `Descriptive.funDigraph`, `Descriptive.funGraph`, `Descriptive.shiftDigraphInf`,
  `Descriptive.shiftGraphInf`, `Descriptive.shiftSimpleGraphInf`,
  `Descriptive.isLocallyFiniteBorelGraph_shiftSimpleGraphInf`: functional graphs and the locally
  finite Borel shift graph $\mathcal{G}_{\mathsf{S}}$ on $[\omega]^\infty$.
- `Descriptive.exists_isColoring_shiftGraphInf_bool`,
  `Descriptive.isBorelColoring_shiftGraphInf_min`,
  `Descriptive.hasCountableBorelColoring_shiftDigraphInf`,
  `Descriptive.not_isColoring_shiftGraphInf_of_forall_isRamseySet`,
  `Descriptive.not_hasBorelHom_shiftDigraphInf_of_finite`,
  `Descriptive.borelChromaticNumber_shiftDigraphInf`,
  `Descriptive.borelChromaticNumber_shiftGraphInf`: classical $2$-coloring, countable Borel
  coloring, Ramsey obstruction to finite colorings and homomorphisms, and
  $\chi_B(\mathcal{G}_{\mathsf{S}}) = \chi_B(\mathcal{D}_{\mathsf{S}}) = \aleph_0$.
- `Descriptive.borelChromaticNumber_shiftGraphInf_induce_le_four_of_exists_measurableSet`,
  `Descriptive.exists_measurableSet_of_isBorelColoring_shiftGraphInf_induce_fin`,
  `Descriptive.borelChromaticNumber_shiftGraphInf_induce_lt_aleph0_iff`,
  `Descriptive.borelChromaticNumber_shiftGraphInf_induce_le_four_iff`,
  `Descriptive.hasBorelHom_shiftGraphInf_induce_top_fin_four_iff`,
  `Descriptive.miller_shiftGraphInf_induce_tfae`: Miller's characterization (2008) of
  $\chi_B(\mathcal{G}_{\mathsf{S}}|_F) < \aleph_0$.
-/

@[expose] public section

namespace Descriptive

section FunctionalDigraph

/-- The functional directed graph $\mathcal{D}_f = (X, D_f)$ of a map $f : X \to X$, with
$x \mathrel{D_f} y \iff x \ne y \land f(x) = y$. -/
def funDigraph {X : Type*} (f : X → X) : RelDigraph X :=
  ⟨{p : X × X | p.1 ≠ p.2 ∧ f p.1 = p.2}⟩

/-- Definitional equality unfolding `funDigraph`. -/
lemma funDigraph_def {X : Type*} (f : X → X) :
    funDigraph f = ⟨{p : X × X | p.1 ≠ p.2 ∧ f p.1 = p.2}⟩ := rfl

/-- Adjacency characterization for `funDigraph f`: $x$ is adjacent to $y$ if and only if
`x ≠ y` and `f x = y`. -/
@[simp, grind =]
lemma adj_funDigraph_iff {X : Type*} {f : X → X} {x y : X} :
    (funDigraph f).Adj x y ↔ x ≠ y ∧ f x = y := Iff.rfl

/-- The symmetric functional graph $\mathcal{G}_f = (X, R_f)$ of a map $f : X \to X$, with
$x \mathrel{R_f} y \iff x \ne y \land (f(x) = y \lor f(y) = x)$. -/
def funGraph {X : Type*} (f : X → X) : RelDigraph X :=
  ⟨{p : X × X | p.1 ≠ p.2 ∧ (f p.1 = p.2 ∨ f p.2 = p.1)}⟩

/-- Definitional equality unfolding `funGraph`. -/
lemma funGraph_def {X : Type*} (f : X → X) :
    funGraph f = ⟨{p : X × X | p.1 ≠ p.2 ∧ (f p.1 = p.2 ∨ f p.2 = p.1)}⟩ := rfl

/-- Adjacency characterization for `funGraph f`: $x$ is adjacent to $y$ if and only if
`x ≠ y` and either `f x = y` or `f y = x`. -/
@[simp, grind =]
lemma adj_funGraph_iff {X : Type*} {f : X → X} {x y : X} :
    (funGraph f).Adj x y ↔ x ≠ y ∧ (f x = y ∨ f y = x) := Iff.rfl

/-- For the identity map `id : X → X`, `funDigraph id` is the empty digraph `RelDigraph.empty X`. -/
@[simp, grind =]
lemma funDigraph_id (X : Type*) : funDigraph (id : X → X) = RelDigraph.empty X :=
  RelDigraph.ext_adj fun _ _ ↦ by simp

/-- On `ℕ`, `funDigraph (· + 1)` coincides with `RelDigraph.natSucc`. -/
lemma funDigraph_nat_succ : funDigraph (fun n : ℕ ↦ n + 1) = RelDigraph.natSucc :=
  RelDigraph.ext_adj fun m n ↦ by
    simp only [adj_funDigraph_iff, RelDigraph.adj_natSucc_iff]
    omega

/-- For every `f : X → X`, `funDigraph f` is irreflexive. -/
theorem isIrrefl_funDigraph {X : Type*} (f : X → X) : (funDigraph f).IsIrrefl :=
  RelDigraph.isIrrefl_iff.mpr fun _ h ↦ h.1 rfl

/-- For every `f : X → X`, `funGraph f` is irreflexive. -/
theorem isIrrefl_funGraph {X : Type*} (f : X → X) : (funGraph f).IsIrrefl :=
  RelDigraph.isIrrefl_iff.mpr fun _ h ↦ h.1 rfl

/-- `funDigraph f` is bounded above by `funGraph f` in the edge-inclusion order. -/
lemma funDigraph_le_funGraph {X : Type*} (f : X → X) : funDigraph f ≤ funGraph f :=
  RelDigraph.le_iff_subset.mpr fun _ h ↦ ⟨h.1, Or.inl h.2⟩

/-- For any Borel measurable map `f : X → X` on a second-countable Hausdorff space with
`OpensMeasurableSpace X`, the functional directed graph `funDigraph f` is Borel. -/
theorem isBorel_funDigraph {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → X} (hf : Measurable f) :
    (funDigraph f).IsBorel := by
  rw [RelDigraph.isBorel_iff]
  have hdiag : MeasurableSet (Set.diagonal X) := isClosed_diagonal.measurableSet
  have hgraph : MeasurableSet {p : X × X | f p.1 = p.2} :=
    (hf.comp measurable_fst).prodMk measurable_snd hdiag
  exact hdiag.compl.inter hgraph

/-- For any Borel measurable map `f : X → X` on a second-countable Hausdorff space with
`OpensMeasurableSpace X`, the symmetric functional graph `funGraph f` is Borel. -/
theorem isBorel_funGraph {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → X} (hf : Measurable f) :
    (funGraph f).IsBorel := by
  rw [RelDigraph.isBorel_iff]
  have hdiag : MeasurableSet (Set.diagonal X) := isClosed_diagonal.measurableSet
  have h1 : MeasurableSet {p : X × X | f p.1 = p.2} :=
    (hf.comp measurable_fst).prodMk measurable_snd hdiag
  have h2 : MeasurableSet {p : X × X | f p.2 = p.1} :=
    (hf.comp measurable_snd).prodMk measurable_fst hdiag
  exact hdiag.compl.inter (h1.union h2)

/-- A map `c : X → Y` is a coloring of `funGraph f` if and only if it is a coloring of
`funDigraph f`. -/
@[grind =]
theorem isColoring_funGraph_iff {X Y : Type*} {f : X → X} {c : X → Y} :
    (funGraph f).IsColoring c ↔ (funDigraph f).IsColoring c := by
  simp only [RelDigraph.isColoring_iff, adj_funGraph_iff, adj_funDigraph_iff]
  constructor
  · intro hc x y h
    exact hc ⟨h.1, Or.inl h.2⟩
  · rintro hc x y ⟨hne, hfx | hfy⟩
    · exact hc ⟨hne, hfx⟩
    · exact Ne.symm (hc ⟨hne.symm, hfy⟩)

/-- A map `c : X → Y` is a Borel coloring of `funGraph f` if and only if it is a Borel coloring of
`funDigraph f`. -/
@[grind =]
theorem isBorelColoring_funGraph_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → X} {c : X → Y} :
    (funGraph f).IsBorelColoring c ↔ (funDigraph f).IsBorelColoring c := by
  simp only [RelDigraph.isBorelColoring_iff, isColoring_funGraph_iff]

/-- The Borel chromatic number of `funGraph f` equals the Borel chromatic number of
`funDigraph f`. -/
@[simp, grind =]
theorem borelChromaticNumber_funGraph_eq_funDigraph {X : Type*} [MeasurableSpace X]
    (f : X → X) : (funGraph f).borelChromaticNumber = (funDigraph f).borelChromaticNumber := by
  have hSet : (funGraph f).borelChromaticSet = (funDigraph f).borelChromaticSet := by
    ext κ
    simp only [RelDigraph.mem_borelChromaticSet_iff, isBorelColoring_funGraph_iff]
  rw [RelDigraph.borelChromaticNumber_def, RelDigraph.borelChromaticNumber_def, hSet]

/-- For an $f$-invariant subset `F : Set X`, `(funDigraph f).induce F` agrees with the functional
digraph of the restriction of $f$ to $F$. -/
theorem induce_funDigraph_eq {X : Type*} {f : X → X} {F : Set X} (hF : Set.MapsTo f F F) :
    (funDigraph f).induce F = funDigraph (hF.restrict f F F) :=
  RelDigraph.ext_adj fun _ _ ↦ by simp [Subtype.ext_iff]

/-- For an $f$-invariant subset `F : Set X`, `(funGraph f).induce F` agrees with the functional
graph of the restriction of $f$ to $F$. -/
theorem induce_funGraph_eq {X : Type*} {f : X → X} {F : Set X} (hF : Set.MapsTo f F F) :
    (funGraph f).induce F = funGraph (hF.restrict f F F) :=
  RelDigraph.ext_adj fun _ _ ↦ by simp [Subtype.ext_iff]

end FunctionalDigraph

section ShiftGraph

open Cardinal

/-- The shift directed graph $\mathcal{D}_{\mathsf{S}} = \mathrm{funDigraph}\;\mathsf{S}$ on
$[\omega]^\infty$. -/
noncomputable def shiftDigraphInf : RelDigraph InfSubNat := funDigraph shiftMap

/-- Definitional equality unfolding `shiftDigraphInf`. -/
lemma shiftDigraphInf_def : shiftDigraphInf = funDigraph shiftMap := rfl

/-- Adjacency characterization for `shiftDigraphInf`: $X$ is adjacent to $Y$ if and only if
`shiftMap X = Y`. -/
@[simp, grind =]
lemma adj_shiftDigraphInf_iff {X Y : InfSubNat} :
    shiftDigraphInf.Adj X Y ↔ shiftMap X = Y := by
  simp only [shiftDigraphInf, adj_funDigraph_iff, and_iff_right_iff_imp]
  rintro rfl
  exact (shiftMap_ne_self X).symm

/-- The shift graph $\mathcal{G}_{\mathsf{S}} = \mathrm{funGraph}\;\mathsf{S}$ on
$[\omega]^\infty$. -/
noncomputable def shiftGraphInf : RelDigraph InfSubNat := funGraph shiftMap

/-- Definitional equality unfolding `shiftGraphInf`. -/
lemma shiftGraphInf_def : shiftGraphInf = funGraph shiftMap := rfl

/-- Adjacency characterization for `shiftGraphInf`: $X$ is adjacent to $Y$ if and only if
`shiftMap X = Y` or `shiftMap Y = X`. -/
@[simp, grind =]
lemma adj_shiftGraphInf_iff {X Y : InfSubNat} :
    shiftGraphInf.Adj X Y ↔ shiftMap X = Y ∨ shiftMap Y = X := by
  simp only [shiftGraphInf, adj_funGraph_iff, and_iff_right_iff_imp]
  rintro (rfl | rfl)
  · exact (shiftMap_ne_self X).symm
  · exact shiftMap_ne_self Y

/-- The shift directed graph `shiftDigraphInf` is irreflexive. -/
theorem isIrrefl_shiftDigraphInf : shiftDigraphInf.IsIrrefl := isIrrefl_funDigraph shiftMap

/-- The shift graph `shiftGraphInf` is irreflexive. -/
theorem isIrrefl_shiftGraphInf : shiftGraphInf.IsIrrefl := isIrrefl_funGraph shiftMap

/-- The shift directed graph `shiftDigraphInf` on `InfSubNat` is a Borel directed graph. -/
theorem isBorel_shiftDigraphInf : shiftDigraphInf.IsBorel := isBorel_funDigraph measurable_shiftMap

/-- The shift graph `shiftGraphInf` on `InfSubNat` is a Borel directed graph. -/
theorem isBorel_shiftGraphInf : shiftGraphInf.IsBorel := isBorel_funGraph measurable_shiftMap

/-- The undirected shift simple graph on $[\omega]^\infty$ (`InfSubNat`), in which $X$ and $Y$ are
adjacent when $\mathsf{S}(X) = Y$ or $\mathsf{S}(Y) = X$. -/
noncomputable def shiftSimpleGraphInf : SimpleGraph InfSubNat where
  Adj X Y := shiftMap X = Y ∨ shiftMap Y = X
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun X h ↦ h.elim (shiftMap_ne_self X) (shiftMap_ne_self X)⟩

/-- Definitional equality unfolding `shiftSimpleGraphInf`. -/
lemma shiftSimpleGraphInf_def :
    shiftSimpleGraphInf =
      { Adj := fun X Y ↦ shiftMap X = Y ∨ shiftMap Y = X
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun X h ↦ h.elim (shiftMap_ne_self X) (shiftMap_ne_self X)⟩ } := rfl

/-- Adjacency characterization for `shiftSimpleGraphInf`. -/
@[simp, grind =]
lemma adj_shiftSimpleGraphInf_iff {X Y : InfSubNat} :
    shiftSimpleGraphInf.Adj X Y ↔ shiftMap X = Y ∨ shiftMap Y = X := Iff.rfl

/-- Viewing `shiftSimpleGraphInf` as a directed graph via `RelDigraph.ofSimpleGraph` recovers
`shiftGraphInf`. -/
@[simp, grind =]
theorem ofSimpleGraph_shiftSimpleGraphInf :
    RelDigraph.ofSimpleGraph shiftSimpleGraphInf = shiftGraphInf :=
  RelDigraph.ext_adj fun _ _ ↦ adj_shiftGraphInf_iff.symm

/-- The shift simple graph `shiftSimpleGraphInf` on `InfSubNat` is a locally finite Borel graph
(`SimpleGraph.IsLocallyFiniteBorelGraph`). -/
theorem isLocallyFiniteBorelGraph_shiftSimpleGraphInf :
    shiftSimpleGraphInf.IsLocallyFiniteBorelGraph := by
  rw [SimpleGraph.isLocallyFiniteBorelGraph_iff, SimpleGraph.isBorelGraph_iff]
  refine ⟨?_, fun X ↦ ?_⟩
  · rw [← RelDigraph.isBorel_ofSimpleGraph_iff, ofSimpleGraph_shiftSimpleGraphInf]
    exact isBorel_shiftGraphInf
  · have hsub : shiftSimpleGraphInf.neighborSet X =
        {shiftMap X} ∪ (shiftMap ⁻¹' {X}) := by
      ext Y
      simp [SimpleGraph.mem_neighborSet, eq_comm]
    rw [hsub]
    exact (Set.finite_singleton _).union (finite_preimage_shiftMap_singleton X)

/-- A map is a coloring of `shiftGraphInf` if and only if it is a coloring of `shiftDigraphInf`. -/
@[grind =]
theorem isColoring_shiftGraphInf_iff {Y : Type*} {c : InfSubNat → Y} :
    shiftGraphInf.IsColoring c ↔ shiftDigraphInf.IsColoring c := isColoring_funGraph_iff

/-- A map is a Borel coloring of `shiftGraphInf` if and only if it is a Borel coloring of
`shiftDigraphInf`. -/
@[grind =]
theorem isBorelColoring_shiftGraphInf_iff {Y : Type*} [MeasurableSpace Y] {c : InfSubNat → Y} :
    shiftGraphInf.IsBorelColoring c ↔ shiftDigraphInf.IsBorelColoring c :=
  isBorelColoring_funGraph_iff

/-- The Borel chromatic number of `shiftGraphInf` equals that of `shiftDigraphInf`. -/
@[grind =]
theorem borelChromaticNumber_shiftGraphInf_eq_shiftDigraphInf :
    shiftGraphInf.borelChromaticNumber = shiftDigraphInf.borelChromaticNumber :=
  borelChromaticNumber_funGraph_eq_funDigraph shiftMap

/-- For any shift-invariant subset $F \subseteq [\omega]^\infty$, the induced subgraph
`shiftGraphInf.induce F` has the same Borel chromatic number as `shiftDigraphInf.induce F`. -/
theorem borelChromaticNumber_shiftGraphInf_induce_eq {F : Set InfSubNat}
    (hF : InfSubNat.IsShiftInvariant F) :
    (shiftGraphInf.induce F).borelChromaticNumber =
      (shiftDigraphInf.induce F).borelChromaticNumber := by
  have hmaps : Set.MapsTo shiftMap F F := fun _ hX ↦ InfSubNat.isShiftInvariant_iff.mp hF hX
  rw [shiftGraphInf_def, shiftDigraphInf_def, induce_funGraph_eq hmaps, induce_funDigraph_eq hmaps,
    borelChromaticNumber_funGraph_eq_funDigraph]

/-- The shift graph $\mathcal{G}_{\mathsf{S}}$ admits a proper (non-Borel) $2$-coloring
$c : [\omega]^\infty \to \mathrm{Bool}$, witnessed by `shiftTailParityColor`. -/
theorem exists_isColoring_shiftGraphInf_bool :
    ∃ c : InfSubNat → Bool, shiftGraphInf.IsColoring c := by
  refine ⟨shiftTailParityColor, isColoring_shiftGraphInf_iff.mpr ?_⟩
  rw [RelDigraph.isColoring_iff]
  intro X Y hadj
  rw [adj_shiftDigraphInf_iff] at hadj
  subst hadj
  exact (shiftTailParityColor_shiftMap_ne X).symm

/-- `InfSubNat.min : InfSubNat → ℕ` is a Borel coloring of `shiftDigraphInf`. -/
theorem isBorelColoring_shiftDigraphInf_min : shiftDigraphInf.IsBorelColoring InfSubNat.min := by
  rw [RelDigraph.isBorelColoring_iff, RelDigraph.isColoring_iff]
  refine ⟨InfSubNat.measurable_min, ?_⟩
  intro X Y hadj
  rw [adj_shiftDigraphInf_iff] at hadj
  subst hadj
  exact (min_lt_min_shiftMap X).ne

/-- The minimum function `InfSubNat.min : InfSubNat → ℕ` is a Borel coloring of `shiftGraphInf`. -/
theorem isBorelColoring_shiftGraphInf_min : shiftGraphInf.IsBorelColoring InfSubNat.min :=
  isBorelColoring_shiftGraphInf_iff.mpr isBorelColoring_shiftDigraphInf_min

/-- `shiftDigraphInf.edgeSet` admits a countable Borel coloring. -/
theorem hasCountableBorelColoring_shiftDigraphInf :
    SetRel.HasCountableBorelColoring shiftDigraphInf.edgeSet :=
  (RelDigraph.hasCountableBorelColoring_edgeSet_iff shiftDigraphInf).mpr
    ⟨InfSubNat.min, isBorelColoring_shiftDigraphInf_min⟩

/-- `shiftGraphInf.edgeSet` admits a countable Borel coloring. -/
theorem hasCountableBorelColoring_shiftGraphInf :
    SetRel.HasCountableBorelColoring shiftGraphInf.edgeSet :=
  (RelDigraph.hasCountableBorelColoring_edgeSet_iff shiftGraphInf).mpr
    ⟨InfSubNat.min, isBorelColoring_shiftGraphInf_min⟩

/-- The Borel chromatic number of the shift graph $\mathcal{G}_{\mathsf{S}}$ on $[\omega]^\infty$
is at most $\aleph_0$. -/
theorem borelChromaticNumber_shiftGraphInf_le_aleph0 : shiftGraphInf.borelChromaticNumber ≤ ℵ₀ :=
  (shiftGraphInf.borelChromaticNumber_le_aleph0_iff).mpr
    ⟨InfSubNat.min, isBorelColoring_shiftGraphInf_min⟩

/-- For any finite set of colors `s : Finset α`, any coloring `c : InfSubNat → α` whose fibers on
$s$ are Ramsey sets, and any `Y : InfSubNat`, there exists `Z ⊆ Y` deciding each color class
`c ⁻¹' {a}` for `a ∈ s` on `infSubCube Z`. -/
lemma exists_infSubCube_forall_mem_finset_subset_or_subset_compl
    {α : Type*} {c : InfSubNat → α} (s : Finset α)
    (hc : ∀ a ∈ s, IsRamseySet (c ⁻¹' {a})) (Y : InfSubNat) :
    ∃ Z : InfSubNat, (Z : Set ℕ) ⊆ (Y : Set ℕ) ∧
      ∀ a ∈ s, infSubCube Z ⊆ c ⁻¹' {a} ∨ infSubCube Z ⊆ (c ⁻¹' {a})ᶜ := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty => exact ⟨Y, Set.Subset.rfl, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | insert a s _ ih =>
    obtain ⟨Z₁, hZ₁Y, hZ₁⟩ := ih (fun b hb ↦ hc b (Finset.mem_insert_of_mem hb)) Y
    obtain ⟨Z₂, hZ₂Z₁, hZ₂⟩ := isRamseySet_iff.mp (hc a (Finset.mem_insert_self a s)) Z₁
    refine ⟨Z₂, hZ₂Z₁.trans hZ₁Y, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · rcases hZ₂ with hsub | hdisj
      · exact Or.inl hsub
      · exact Or.inr (Set.subset_compl_iff_disjoint_right.mpr hdisj)
    · rcases hZ₁ b hbs with hsub | hsubc
      · exact Or.inl ((infSubCube_mono hZ₂Z₁).trans hsub)
      · exact Or.inr ((infSubCube_mono hZ₂Z₁).trans hsubc)

/-- No finite coloring of the shift graph $\mathcal{G}_{\mathsf{S}}$ can have Ramsey color
classes. -/
theorem not_isColoring_shiftGraphInf_of_forall_isRamseySet
    {α : Type*} [Finite α] {c : InfSubNat → α}
    (hc : ∀ a : α, IsRamseySet (c ⁻¹' {a})) : ¬ shiftGraphInf.IsColoring c := by
  cases nonempty_fintype α
  intro hcol
  rw [isColoring_shiftGraphInf_iff, RelDigraph.isColoring_iff] at hcol
  obtain ⟨Z, _, hZ⟩ :=
    exists_infSubCube_forall_mem_finset_subset_or_subset_compl
      (Finset.univ : Finset α) (fun a _ ↦ hc a) InfSubNat.univ
  have hZc : infSubCube Z ⊆ c ⁻¹' {c Z} := by
    rcases hZ (c Z) (Finset.mem_univ (c Z)) with hsub | hsubc
    · exact hsub
    · exact False.elim (hsubc (self_mem_infSubCube Z) rfl)
  exact hcol (adj_shiftDigraphInf_iff.mpr rfl)
    (hZc (mem_infSubCube_iff.mpr (shiftMap_subset Z))).symm

/-- By the Galvin–Prikry theorem, no finite Borel coloring of the shift graph `shiftGraphInf`
exists: `¬ (shiftGraphInf.borelChromaticNumber < ℵ₀)`. -/
theorem not_borelChromaticNumber_shiftGraphInf_lt_aleph0 :
    ¬ (shiftGraphInf.borelChromaticNumber < ℵ₀) := by
  rw [RelDigraph.borelChromaticNumber_lt_aleph0_iff]
  rintro ⟨k, c, hc⟩
  exact not_isColoring_shiftGraphInf_of_forall_isRamseySet
    (fun i ↦ (hc.measurable (MeasurableSet.singleton i)).isRamseySet) hc.isColoring

/-- By the Galvin–Prikry theorem, no finite Borel coloring of the shift digraph `shiftDigraphInf`
exists: `¬ (shiftDigraphInf.borelChromaticNumber < ℵ₀)`. -/
theorem not_borelChromaticNumber_shiftDigraphInf_lt_aleph0 :
    ¬ (shiftDigraphInf.borelChromaticNumber < ℵ₀) := by
  rw [← borelChromaticNumber_shiftGraphInf_eq_shiftDigraphInf]
  exact not_borelChromaticNumber_shiftGraphInf_lt_aleph0

/-- The Borel chromatic number of the shift graph $\mathcal{G}_{\mathsf{S}}$ on $[\omega]^\infty$ is
$\aleph_0$. -/
@[simp, grind =]
theorem borelChromaticNumber_shiftGraphInf : shiftGraphInf.borelChromaticNumber = ℵ₀ :=
  le_antisymm borelChromaticNumber_shiftGraphInf_le_aleph0
    (not_lt.mp not_borelChromaticNumber_shiftGraphInf_lt_aleph0)

/-- The Borel chromatic number of the shift digraph $\mathcal{D}_{\mathsf{S}}$ on $[\omega]^\infty$
is $\aleph_0$. -/
@[simp, grind =]
theorem borelChromaticNumber_shiftDigraphInf : shiftDigraphInf.borelChromaticNumber = ℵ₀ := by
  rw [← borelChromaticNumber_shiftGraphInf_eq_shiftDigraphInf, borelChromaticNumber_shiftGraphInf]

/-- The shift digraph `shiftDigraphInf` admits no Borel homomorphism into any finite irreflexive
digraph on a measurable space with measurable singletons. -/
theorem not_hasBorelHom_shiftDigraphInf_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {H : RelDigraph α} (hH : H.IsIrrefl) :
    ¬ shiftDigraphInf.HasBorelHom H := by
  rw [RelDigraph.hasBorelHom_iff]
  rintro ⟨f, hf_meas, hf_hom⟩
  have hcol : shiftGraphInf.IsColoring f := by
    rw [isColoring_shiftGraphInf_iff, RelDigraph.isColoring_iff]
    intro X Y hadj hEq
    have hadjH : H.Adj (f X) (f Y) := RelDigraph.isHom_iff.mp hf_hom hadj
    rw [hEq] at hadjH
    exact RelDigraph.isIrrefl_iff.mp hH (f Y) hadjH
  exact not_isColoring_shiftGraphInf_of_forall_isRamseySet
    (fun a ↦ (hf_meas (MeasurableSet.singleton a)).isRamseySet) hcol

/-- The shift digraph `shiftDigraphInf` admits no continuous homomorphism into any finite
irreflexive digraph on a `T₁` topological space. -/
theorem not_hasContinuousHom_shiftDigraphInf_of_finite {α : Type*} [Finite α]
    [TopologicalSpace α] [T1Space α] {H : RelDigraph α} (hH : H.IsIrrefl) :
    ¬ shiftDigraphInf.HasContinuousHom H := by
  rw [RelDigraph.hasContinuousHom_iff]
  rintro ⟨f, hf_cont, hf_hom⟩
  have hcol : shiftGraphInf.IsColoring f := by
    rw [isColoring_shiftGraphInf_iff, RelDigraph.isColoring_iff]
    intro X Y hadj hEq
    have hadjH : H.Adj (f X) (f Y) := RelDigraph.isHom_iff.mp hf_hom hadj
    rw [hEq] at hadjH
    exact RelDigraph.isIrrefl_iff.mp hH (f Y) hadjH
  exact not_isColoring_shiftGraphInf_of_forall_isRamseySet
    (fun a ↦ (isClosed_singleton.preimage hf_cont).isCompletelyRamsey.isRamseySet) hcol

/-- The diagonal subgraph on `InfSubNat` supported on `{X | shiftTailParityColor X = true}` is not
Borel measurable. -/
theorem not_isBorel_diagonal_shiftTailParityColor :
    ¬ (⟨{p : InfSubNat × InfSubNat | p.1 = p.2 ∧ shiftTailParityColor p.1 = true}⟩ :
        RelDigraph InfSubNat).IsBorel := by
  rw [RelDigraph.isBorel_iff]
  intro hBorel
  have hS : MeasurableSet {X : InfSubNat | shiftTailParityColor X = true} := by
    have hpre : (fun X : InfSubNat ↦ (X, X)) ⁻¹'
        {p : InfSubNat × InfSubNat | p.1 = p.2 ∧ shiftTailParityColor p.1 = true} =
        {X : InfSubNat | shiftTailParityColor X = true} := by ext X; simp
    rw [← hpre]
    exact (measurable_id.prodMk measurable_id) hBorel
  have hc_meas : Measurable shiftTailParityColor := by
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · have hf : shiftTailParityColor ⁻¹' {false} =
          {X : InfSubNat | shiftTailParityColor X = true}ᶜ := by
        ext X
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_ofPred_eq, Bool.not_eq_true]
      rw [hf]
      exact hS.compl
    · exact hS
  have hc_col : shiftGraphInf.IsBorelColoring shiftTailParityColor := by
    rw [RelDigraph.isBorelColoring_iff]
    refine ⟨hc_meas, isColoring_shiftGraphInf_iff.mpr ?_⟩
    rw [RelDigraph.isColoring_iff]
    intro X Y hadj
    rw [adj_shiftDigraphInf_iff] at hadj
    subst hadj
    exact (shiftTailParityColor_shiftMap_ne X).symm
  have hlt : shiftGraphInf.borelChromaticNumber < ℵ₀ :=
    lt_of_le_of_lt ((RelDigraph.borelChromaticNumber_le_of_isBorelColoring hc_col).trans
      (Cardinal.mk_subtype_le _)) (by simp)
  exact not_borelChromaticNumber_shiftGraphInf_lt_aleph0 hlt

end ShiftGraph

section MillerCharacterization

open Cardinal

/-- For every `k : ℕ`, `G.borelChromaticNumber ≤ k` if and only if `G` admits a Borel homomorphism
into the complete irreflexive digraph `RelDigraph.ofSimpleGraph (⊤ : SimpleGraph (Fin k))`. -/
theorem RelDigraph.borelChromaticNumber_le_natCast_iff_hasBorelHom_top
    {X : Type*} [MeasurableSpace X] (G : RelDigraph X) (k : ℕ) :
    G.borelChromaticNumber ≤ (k : Cardinal.{0}) ↔
      G.HasBorelHom (RelDigraph.ofSimpleGraph (⊤ : SimpleGraph (Fin k))) := by
  rw [G.borelChromaticNumber_le_natCast_iff k, RelDigraph.hasBorelHom_iff]
  refine exists_congr fun c ↦ ?_
  rw [RelDigraph.isBorelColoring_iff, RelDigraph.isColoring_iff, RelDigraph.isHom_iff]
  simp only [RelDigraph.adj_ofSimpleGraph_iff, SimpleGraph.top_adj]

/-- Let $F \subseteq [\omega]^\infty$ be shift-invariant and let $B \subseteq [\omega]^\infty$ be a
Borel set such that every $X \in F$ has shift iterates both inside and outside $B$. Then
$\chi_B(\mathcal{G}_{\mathsf{S}}|_F) \le 4$. -/
theorem borelChromaticNumber_shiftGraphInf_induce_le_four_of_exists_measurableSet
    {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F) {B : Set InfSubNat}
    (hB : MeasurableSet B)
    (hBF : ∀ X ∈ F, (∃ m : ℕ, (shiftMap^[m]) X ∈ B) ∧ (∃ n : ℕ, (shiftMap^[n]) X ∉ B)) :
    (shiftGraphInf.induce F).borelChromaticNumber ≤ 4 := by
  classical
  let P : InfSubNat → ℕ → Prop := fun X k ↦ 0 < k ∧ ((shiftMap^[k]) X ∈ B ↔ X ∉ B)
  have hP_meas : ∀ k : ℕ, MeasurableSet {X : InfSubNat | P X k} := by
    intro k
    by_cases hk : 0 < k
    · have hEq : {X : InfSubNat | P X k} =
          (((shiftMap^[k]) ⁻¹' B) ∩ Bᶜ) ∪ (((shiftMap^[k]) ⁻¹' B)ᶜ ∩ B) := by
        ext X
        simp only [P, hk, true_and, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_compl_iff]
        tauto
      rw [hEq]
      have hSk : MeasurableSet ((shiftMap^[k]) ⁻¹' B) :=
        (measurable_shiftMap.iterate k) hB
      exact (hSk.inter hB.compl).union (hSk.compl.inter hB)
    · have hEq : {X : InfSubNat | P X k} = ∅ := by
        ext X
        simp [P, hk]
      rw [hEq]
      exact MeasurableSet.empty
  have hex : ∀ x : F, ∃ k : ℕ, P x.val k := by
    intro x
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hBF x.val x.property
    by_cases hxB : x.val ∈ B
    · refine ⟨n, ?_, ?_⟩
      · by_contra! hn0
        rw [Nat.le_zero.mp hn0] at hn
        exact hn hxB
      · exact ⟨fun h ↦ False.elim (hn h), fun h ↦ False.elim (h hxB)⟩
    · refine ⟨m, ?_, ?_⟩
      · by_contra! hm0
        rw [Nat.le_zero.mp hm0] at hm
        exact hxB hm
      · exact ⟨fun _ ↦ hxB, fun _ ↦ hm⟩
  let kFn : F → ℕ := fun x ↦ Nat.find (hex x)
  have hkFn_meas : Measurable kFn := by
    refine measurable_to_countable' fun m ↦ ?_
    have hEq : kFn ⁻¹' {m} =
        (Subtype.val : F → InfSubNat) ⁻¹'
          ({X : InfSubNat | P X m} ∩ ⋂ j < m, {X : InfSubNat | P X j}ᶜ) := by
      ext x
      simp only [kFn, Set.mem_preimage, Set.mem_singleton_iff, Nat.find_eq_iff,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [hEq]
    refine measurable_subtypeVal ?_
    exact (hP_meas m).inter
      (MeasurableSet.biInter (Set.finite_lt_nat m).countable fun j _ ↦ (hP_meas j).compl)
  let cBool : F → Bool × Bool := fun x ↦ (decide (x.val ∈ B), decide (kFn x % 2 = 1))
  have hcBool_meas : Measurable cBool := by
    refine Measurable.prodMk ?_ ?_
    · have hpre : (fun x : F ↦ decide (x.val ∈ B)) =
          (fun X : InfSubNat ↦ decide (X ∈ B)) ∘ Subtype.val := rfl
      rw [hpre]
      refine (measurable_to_countable' fun b ↦ ?_).comp measurable_subtypeVal
      cases b
      · have hEq : (fun X : InfSubNat ↦ decide (X ∈ B)) ⁻¹' {false} = Bᶜ := by ext; simp
        rw [hEq]
        exact hB.compl
      · have hEq : (fun X : InfSubNat ↦ decide (X ∈ B)) ⁻¹' {true} = B := by ext; simp
        rw [hEq]
        exact hB
    · exact (measurable_from_top (f := fun n : ℕ ↦ decide (n % 2 = 1))).comp hkFn_meas
  have hcBool_col : (shiftGraphInf.induce F).IsColoring cBool := by
    have hmaps : Set.MapsTo shiftMap F F := fun _ hX ↦ InfSubNat.isShiftInvariant_iff.mp hF hX
    rw [shiftGraphInf_def, induce_funGraph_eq hmaps, isColoring_funGraph_iff,
      ← induce_funDigraph_eq hmaps, RelDigraph.isColoring_iff]
    intro x y hadj
    rw [RelDigraph.adj_induce_iff, ← shiftDigraphInf_def, adj_shiftDigraphInf_iff] at hadj
    intro hEq
    have hEq1 : decide (x.val ∈ B) = decide (y.val ∈ B) := congr_arg Prod.fst hEq
    have hEq2 : decide (kFn x % 2 = 1) = decide (kFn y % 2 = 1) := congr_arg Prod.snd hEq
    have hB_iff : x.val ∈ B ↔ y.val ∈ B := by
      simpa only [decide_eq_decide] using hEq1
    have hPy_iff : ∀ j : ℕ, P y.val j ↔ 0 < j ∧ P x.val (j + 1) := by
      intro j
      dsimp only [P]
      rw [← hB_iff, ← hadj, ← Function.iterate_succ_apply]
      exact ⟨fun ⟨hj, h⟩ ↦ ⟨hj, Nat.succ_pos j, h⟩, fun ⟨hj, _, h⟩ ↦ ⟨hj, h⟩⟩
    have hk_spec_x : P x.val (kFn x) := Nat.find_spec (hex x)
    have hk_min_x : ∀ j < kFn x, ¬ P x.val j := fun j hj ↦ Nat.find_min (hex x) hj
    have hk_gt_one : 1 < kFn x := by
      by_contra! hle
      have hk_pos : 0 < kFn x := hk_spec_x.1
      have hk1 : kFn x = 1 := by omega
      have hP1 : P x.val 1 := hk1 ▸ hk_spec_x
      have hyB : y.val ∈ B ↔ x.val ∉ B := by simpa [P, hadj] using hP1.2
      tauto
    have hk_eq : kFn y = kFn x - 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [hPy_iff]
        refine ⟨by omega, ?_⟩
        have hadd : kFn x - 1 + 1 = kFn x := by omega
        rwa [hadd]
      · rw [hPy_iff, not_and]
        intro hj_pos
        exact hk_min_x (j + 1) (by omega)
    have hmod_ne : kFn x % 2 ≠ kFn y % 2 := by omega
    by_cases h1 : kFn x % 2 = 1
    · have h2 : kFn y % 2 = 1 := of_decide_eq_true (hEq2.symm.trans (decide_eq_true h1))
      exact hmod_ne (h1.trans h2.symm)
    · have h2 : kFn y % 2 ≠ 1 := of_decide_eq_false (hEq2.symm.trans (decide_eq_false h1))
      omega
  let e4 : Bool × Bool ≃ Fin 4 :=
    (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv
  have hc4 : (shiftGraphInf.induce F).IsBorelColoring (e4 ∘ cBool) :=
    RelDigraph.isBorelColoring_iff.mpr
      ⟨Measurable.of_discrete.comp hcBool_meas, hcBool_col.comp_injective e4.injective⟩
  have hle4 :=
    ((shiftGraphInf.induce F).borelChromaticNumber_le_natCast_iff 4).mpr ⟨e4 ∘ cBool, hc4⟩
  simpa using hle4

/-- Let `k : ℕ` and let `F : Set InfSubNat` be a shift-invariant subset admitting a Borel coloring
`c : F → Fin k` of `shiftGraphInf.induce F`. Then there exists a Borel set `B : Set InfSubNat` such
that every `X ∈ F` has shift iterates both inside and outside $B$. -/
theorem exists_measurableSet_of_isBorelColoring_shiftGraphInf_induce_fin (k : ℕ) :
    ∀ {F : Set InfSubNat}, InfSubNat.IsShiftInvariant F →
      ∀ {c : F → Fin k}, (shiftGraphInf.induce F).IsBorelColoring c →
        ∃ B : Set InfSubNat, MeasurableSet B ∧
          ∀ X ∈ F, (∃ m : ℕ, (shiftMap^[m]) X ∈ B) ∧ (∃ n : ℕ, (shiftMap^[n]) X ∉ B) := by
  induction k with
  | zero =>
    intro F _ c _
    exact ⟨∅, MeasurableSet.empty, fun X hX ↦ Fin.elim0 (c ⟨X, hX⟩)⟩
  | succ k ih =>
    intro F hF c hc
    have hS : MeasurableSet (c ⁻¹' {Fin.last k}) :=
      hc.measurable (MeasurableSet.singleton (Fin.last k))
    obtain ⟨M, hM_meas, hM_eq⟩ := MeasurableSpace.measurableSet_comap.mp hS
    have hM_iff : ∀ x : F, x.val ∈ M ↔ c x = Fin.last k := fun x ↦ by
      have hx := Set.ext_iff.mp hM_eq x
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hx
    let A : Set InfSubNat := M \ (shiftMap ⁻¹' M)
    have hA_meas : MeasurableSet A := hM_meas.diff (measurable_shiftMap hM_meas)
    have hA_iff : ∀ x : F, x.val ∈ A ↔ c x = Fin.last k := by
      intro x
      have hxF' : shiftMap x.val ∈ F := InfSubNat.isShiftInvariant_iff.mp hF x.property
      simp only [A, Set.mem_sdiff, Set.mem_preimage, hM_iff x,
        hM_iff ⟨shiftMap x.val, hxF'⟩, and_iff_left_iff_imp]
      intro hcx hcsx
      have hadj : (shiftGraphInf.induce F).Adj x ⟨shiftMap x.val, hxF'⟩ := by
        rw [RelDigraph.adj_induce_iff, adj_shiftGraphInf_iff]
        exact Or.inl rfl
      exact RelDigraph.isColoring_iff.mp hc.isColoring hadj (hcx.trans hcsx.symm)
    have hA_indep : ∀ X : InfSubNat, X ∈ A → shiftMap X ∉ A :=
      fun _ hX hSX ↦ hX.2 hSX.1
    let D : Set InfSubNat := ⋃ m : ℕ, (shiftMap^[m]) ⁻¹' A
    have hD_meas : MeasurableSet D :=
      MeasurableSet.iUnion fun m ↦ (measurable_shiftMap.iterate m) hA_meas
    let F' : Set InfSubNat := F \ D
    have hF'_inv : InfSubNat.IsShiftInvariant F' := by
      rw [InfSubNat.isShiftInvariant_iff]
      intro X ⟨hXF, hXD⟩
      refine ⟨InfSubNat.isShiftInvariant_iff.mp hF hXF, fun hSXD ↦ hXD ?_⟩
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hSXD
      refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
      simpa only [Set.mem_preimage, Function.iterate_succ_apply] using hm
    let incl : F' → F := fun y ↦ ⟨y.val, y.property.1⟩
    have hincl_meas : Measurable incl := measurable_subtypeVal.subtype_mk
    have hc_ne_last : ∀ y : F', c (incl y) ≠ Fin.last k := by
      intro y hEq
      have hyA : y.val ∈ A := (hA_iff (incl y)).mpr hEq
      exact y.property.2 (Set.mem_iUnion.mpr ⟨0, hyA⟩)
    let c' : F' → Fin k := fun y ↦ ⟨(c (incl y)).val, Fin.val_lt_last (hc_ne_last y)⟩
    have hc'_borel : (shiftGraphInf.induce F').IsBorelColoring c' := by
      rw [RelDigraph.isBorelColoring_iff, RelDigraph.isColoring_iff]
      refine ⟨measurable_to_countable' fun i ↦ ?_, ?_⟩
      · have hpre : c' ⁻¹' {i} = (c ∘ incl) ⁻¹' {Fin.castSucc i} := by
          ext y
          simp only [c', Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, Fin.ext_iff,
            Fin.val_castSucc]
        rw [hpre]
        exact (hc.measurable.comp hincl_meas) (MeasurableSet.singleton (Fin.castSucc i))
      · intro y₁ y₂ hadj hEq
        rw [RelDigraph.adj_induce_iff] at hadj
        have hadjF : (shiftGraphInf.induce F).Adj (incl y₁) (incl y₂) :=
          RelDigraph.adj_induce_iff.mpr hadj
        exact RelDigraph.isColoring_iff.mp hc.isColoring hadjF
          (Fin.ext (congr_arg (Fin.val : Fin k → ℕ) hEq))
    obtain ⟨B', hB'_meas, hB'F'⟩ := ih hF'_inv hc'_borel
    let B : Set InfSubNat := A ∪ (B' \ D)
    have hB_meas : MeasurableSet B := hA_meas.union (hB'_meas.diff hD_meas)
    refine ⟨B, hB_meas, ?_⟩
    have hF'_iter_not_D : ∀ X ∈ F', ∀ m : ℕ, (shiftMap^[m]) X ∉ D :=
      fun X hX m ↦ (hF'_inv.iterate_mem hX m).2
    have hF'_B_iff : ∀ X ∈ F', ∀ m : ℕ, (shiftMap^[m]) X ∈ B ↔ (shiftMap^[m]) X ∈ B' := by
      intro X hX m
      have hnotD : (shiftMap^[m]) X ∉ D := hF'_iter_not_D X hX m
      have hnotA : (shiftMap^[m]) X ∉ A :=
        fun hA ↦ hnotD (Set.mem_iUnion.mpr ⟨0, hA⟩)
      simp only [B, Set.mem_union, Set.mem_sdiff, hnotA, hnotD, not_false_eq_true, and_true,
        false_or]
    have hF'_spec : ∀ X ∈ F',
        (∃ m : ℕ, (shiftMap^[m]) X ∈ B) ∧ (∃ n : ℕ, (shiftMap^[n]) X ∉ B) := by
      intro X hX
      obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hB'F' X hX
      exact ⟨⟨m, (hF'_B_iff X hX m).mpr hm⟩, ⟨n, mt (hF'_B_iff X hX n).mp hn⟩⟩
    intro X hXF
    by_cases hXD : X ∈ D
    · obtain ⟨m, hmA⟩ := Set.mem_iUnion.mp hXD
      refine ⟨⟨m, Or.inl hmA⟩, ?_⟩
      let Y : InfSubNat := (shiftMap^[m + 1]) X
      have hYF : Y ∈ F := hF.iterate_mem hXF (m + 1)
      have hYA : Y ∉ A := by
        dsimp only [Y]
        rw [Function.iterate_succ_apply']
        exact hA_indep ((shiftMap^[m]) X) hmA
      by_cases hYD : Y ∈ D
      · refine ⟨m + 1, ?_⟩
        rintro (hA | ⟨_, hnotD⟩)
        · exact hYA hA
        · exact hnotD hYD
      · obtain ⟨_, ⟨j, hj⟩⟩ := hF'_spec Y ⟨hYF, hYD⟩
        refine ⟨j + (m + 1), ?_⟩
        rwa [Function.iterate_add_apply]
    · exact hF'_spec X ⟨hXF, hXD⟩

/-- Miller's Characterization: for any shift-invariant subset
$F \subseteq [\omega]^\infty$, the restricted shift graph $\mathcal{G}_{\mathsf{S}}|_F$ has finite
Borel chromatic number ($\chi_B(\mathcal{G}_{\mathsf{S}}|_F) < \aleph_0$) if and only if there
exists a Borel subset $B \subseteq [\omega]^\infty$ such that every $X \in F$ has shift iterates
both inside and outside $B$. -/
theorem borelChromaticNumber_shiftGraphInf_induce_lt_aleph0_iff
    {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F) :
    (shiftGraphInf.induce F).borelChromaticNumber < ℵ₀ ↔
      ∃ B : Set InfSubNat, MeasurableSet B ∧
        ∀ X ∈ F, (∃ m : ℕ, (shiftMap^[m]) X ∈ B) ∧ (∃ n : ℕ, (shiftMap^[n]) X ∉ B) := by
  constructor
  · intro hlt
    obtain ⟨k, c, hc⟩ := (RelDigraph.borelChromaticNumber_lt_aleph0_iff _).mp hlt
    exact exists_measurableSet_of_isBorelColoring_shiftGraphInf_induce_fin k hF hc
  · rintro ⟨B, hB, hBF⟩
    exact lt_of_le_of_lt
      (borelChromaticNumber_shiftGraphInf_induce_le_four_of_exists_measurableSet hF hB hBF)
      (by simp)

/-- Collapse of finite Borel chromatic numbers on shift-invariant subspaces: for any
shift-invariant $F \subseteq [\omega]^\infty$, $\chi_B(\mathcal{G}_{\mathsf{S}}|_F) < \aleph_0$
holds if and only if $\chi_B(\mathcal{G}_{\mathsf{S}}|_F) \le 4$. -/
theorem borelChromaticNumber_shiftGraphInf_induce_lt_aleph0_iff_le_four
    {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F) :
    (shiftGraphInf.induce F).borelChromaticNumber < ℵ₀ ↔
      (shiftGraphInf.induce F).borelChromaticNumber ≤ 4 := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ lt_of_le_of_lt hle (by simp)⟩
  obtain ⟨B, hB, hBF⟩ := (borelChromaticNumber_shiftGraphInf_induce_lt_aleph0_iff hF).mp hlt
  exact borelChromaticNumber_shiftGraphInf_induce_le_four_of_exists_measurableSet hF hB hBF

/-- Characterization of $\chi_B(\mathcal{G}_{\mathsf{S}}|_F) \le 4$ for shift-invariant
$F \subseteq [\omega]^\infty$ in terms of a Borel subset visited both inside and outside along
every shift orbit. -/
theorem borelChromaticNumber_shiftGraphInf_induce_le_four_iff
    {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F) :
    (shiftGraphInf.induce F).borelChromaticNumber ≤ 4 ↔
      ∃ B : Set InfSubNat, MeasurableSet B ∧
        ∀ X ∈ F, (∃ m : ℕ, (shiftMap^[m]) X ∈ B) ∧ (∃ n : ℕ, (shiftMap^[n]) X ∉ B) := by
  rw [← borelChromaticNumber_shiftGraphInf_induce_lt_aleph0_iff_le_four hF,
    borelChromaticNumber_shiftGraphInf_induce_lt_aleph0_iff hF]

/-- Borel-homomorphism formulation of Miller's characterization: for shift-invariant
$F \subseteq [\omega]^\infty$, `shiftGraphInf.induce F` admits a Borel homomorphism into $K_4$ if
and only if $\chi_B(\mathcal{G}_{\mathsf{S}}|_F) < \aleph_0$. -/
theorem hasBorelHom_shiftGraphInf_induce_top_fin_four_iff
    {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F) :
    (shiftGraphInf.induce F).HasBorelHom (RelDigraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) ↔
      (shiftGraphInf.induce F).borelChromaticNumber < ℵ₀ := by
  have h4 : (4 : Cardinal.{0}) = ((4 : ℕ) : Cardinal.{0}) := by norm_num
  rw [borelChromaticNumber_shiftGraphInf_induce_lt_aleph0_iff_le_four hF, h4,
    RelDigraph.borelChromaticNumber_le_natCast_iff_hasBorelHom_top]

/-- Miller's four-way equivalence (`List.TFAE`) for shift-invariant subsets
$F \subseteq [\omega]^\infty$: $\chi_B(\mathcal{G}_{\mathsf{S}}|_F) < \aleph_0$,
$\chi_B(\mathcal{G}_{\mathsf{S}}|_F) \le 4$, existence of a Borel homomorphism into $K_4$, and
existence of a Borel subset $B \subseteq [\omega]^\infty$ visited both inside and outside along
every shift orbit in $F$ are equivalent. -/
theorem miller_shiftGraphInf_induce_tfae {F : Set InfSubNat}
    (hF : InfSubNat.IsShiftInvariant F) :
    List.TFAE
      [(shiftGraphInf.induce F).borelChromaticNumber < ℵ₀,
        (shiftGraphInf.induce F).borelChromaticNumber ≤ 4,
        (shiftGraphInf.induce F).HasBorelHom (RelDigraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))),
        ∃ B : Set InfSubNat, MeasurableSet B ∧
          ∀ X ∈ F, (∃ m : ℕ, (shiftMap^[m]) X ∈ B) ∧ (∃ n : ℕ, (shiftMap^[n]) X ∉ B)] := by
  tfae_have 1 → 4 := (borelChromaticNumber_shiftGraphInf_induce_lt_aleph0_iff hF).mp
  tfae_have 4 → 2 := fun ⟨B, hB, hBF⟩ ↦
    borelChromaticNumber_shiftGraphInf_induce_le_four_of_exists_measurableSet hF hB hBF
  tfae_have 2 → 3 := fun hle ↦ by
    have h4 : (4 : Cardinal.{0}) = ((4 : ℕ) : Cardinal.{0}) := by norm_num
    rwa [h4, RelDigraph.borelChromaticNumber_le_natCast_iff_hasBorelHom_top] at hle
  tfae_have 3 → 1 := (hasBorelHom_shiftGraphInf_induce_top_fin_four_iff hF).mp
  tfae_finish

end MillerCharacterization

end Descriptive
