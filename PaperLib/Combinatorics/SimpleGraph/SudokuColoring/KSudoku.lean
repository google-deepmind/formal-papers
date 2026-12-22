module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.Recoloring
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components
import TauCeti.Combinatorics.SimpleGraph.Bipartite.MooreBound

/-!
# $k$-Sudoku Colorings, Defining Sets, and Structural Obstructions

Reusable theory of extendable partial colorings, unique-extension defining partial colorings,
$k$-Sudoku colorings, chromatic Sudoku colorings, the $k$-Sudoku number $\mathrm{sn}(G, k)$,
the chromatic Sudoku number $\mathrm{sn}(G)$, and pendant-vertex / low-degree edge obstructions on
canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- **Extendable & unique-extension partial colorings**:
  `SimpleGraph.IsExtendablePartialColoring`, `SimpleGraph.isExtendablePartialColoring_def`,
  `SimpleGraph.isExtendablePartialColoring_iff`,
  `SimpleGraph.Coloring.isExtendablePartialColoring_induce`,
  `SimpleGraph.Iso.isExtendablePartialColoring_iff`,
  `SimpleGraph.IsExtendablePartialColoring.recolorOfEquiv`,
  `SimpleGraph.isExtendablePartialColoring_recolorOfEquiv_iff`,
  `SimpleGraph.IsUniqueExtensionColoring`, `SimpleGraph.isUniqueExtensionColoring_def`,
  `SimpleGraph.isUniqueExtensionColoring_iff`,
  `SimpleGraph.IsUniqueExtensionColoring.isExtendablePartialColoring`,
  `SimpleGraph.IsUniqueExtensionColoring.eq_of_extends`,
  `SimpleGraph.isUniqueExtensionColoring_univ`,
  `SimpleGraph.Coloring.isUniqueExtensionColoring_univ`,
  `SimpleGraph.IsUniqueExtensionColoring.mono_set`,
  `SimpleGraph.Iso.isUniqueExtensionColoring_iff`,
  `SimpleGraph.IsUniqueExtensionColoring.recolorOfEquiv`,
  `SimpleGraph.isUniqueExtensionColoring_recolorOfEquiv_iff`.
- **$k$-Sudoku & chromatic Sudoku colorings**: `SimpleGraph.IsKSudokuColoring`,
  `SimpleGraph.isKSudokuColoring_def`, `SimpleGraph.isKSudokuColoring_iff`,
  `SimpleGraph.isKSudokuColoring_iff_uniqueExtension`,
  `SimpleGraph.IsKSudokuColoring.isExtendablePartialColoring`,
  `SimpleGraph.IsKSudokuColoring.eq_of_extends`,
  `SimpleGraph.IsKSudokuColoring.existsUnique_extension`,
  `SimpleGraph.IsKSudokuColoring.mono_set`, `SimpleGraph.isKSudokuColoring_univ`,
  `SimpleGraph.Coloring.isKSudokuColoring_univ`, `SimpleGraph.Iso.isKSudokuColoring_iff`,
  `SimpleGraph.IsKSudokuColoring.recolorOfEquiv`,
  `SimpleGraph.isKSudokuColoring_recolorOfEquiv_iff`, `SimpleGraph.IsChromaticSudokuColoring`,
  `SimpleGraph.isChromaticSudokuColoring_def`, `SimpleGraph.isChromaticSudokuColoring_iff`,
  `SimpleGraph.isChromaticSudokuColoring_iff_kSudoku`,
  `SimpleGraph.IsChromaticSudokuColoring.isExtendablePartialColoring`,
  `SimpleGraph.IsChromaticSudokuColoring.eq_of_extends`.
- **$k$-Sudoku & chromatic Sudoku numbers**: `SimpleGraph.kSudokuNumber`,
  `SimpleGraph.kSudokuNumber_def`, `SimpleGraph.chromaticSudokuNumber`,
  `SimpleGraph.chromaticSudokuNumber_def`,
  `SimpleGraph.chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq`,
  `SimpleGraph.kSudokuNumber_eq_zero_of_not_colorable`,
  `SimpleGraph.exists_isKSudokuColoring_ncard_eq`,
  `SimpleGraph.exists_isChromaticSudokuColoring_ncard_eq`,
  `SimpleGraph.kSudokuNumber_le_of_isKSudokuColoring_of_finite`,
  `SimpleGraph.kSudokuNumber_le_of_isKSudokuColoring`, `SimpleGraph.le_kSudokuNumber_iff`,
  `SimpleGraph.kSudokuNumber_le_card`, `SimpleGraph.chromaticSudokuNumber_le_card`,
  `SimpleGraph.Iso.kSudokuNumber_eq`, `SimpleGraph.Iso.chromaticSudokuNumber_eq`,
  `SimpleGraph.kSudokuNumber_eq_one_of_preconnected_of_adj`,
  `SimpleGraph.chromaticSudokuNumber_eq_one_of_connected_of_chromaticNumber_eq_two`,
  `SimpleGraph.kSudokuNumber_top_self`, `SimpleGraph.chromaticSudokuNumber_top`.
- **Leaf & low-degree uncolored-edge obstructions and witnesses**:
  `SimpleGraph.not_isKSudokuColoring_of_isLeaf_notMem`,
  `SimpleGraph.not_isChromaticSudokuColoring_of_isLeaf_notMem`,
  `SimpleGraph.subset_of_isKSudokuColoring_of_three_le`,
  `SimpleGraph.ncard_leafSet_le_kSudokuNumber`, `SimpleGraph.card_leafFinset_le_kSudokuNumber`,
  `SimpleGraph.not_isKSudokuColoring_of_adj_degree_le`,
  `SimpleGraph.not_isChromaticSudokuColoring_of_adj_degree_le`,
  `SimpleGraph.kSudokuNumber_top_fin_three`, `SimpleGraph.chromaticSudokuNumber_top_fin_three`,
  `SimpleGraph.not_isKSudokuColoring_pathGraph_three_leaf_witness`.

## References

* Manju S Nair, Aparna Lakshmanan S, S Arumugam, *The k-Sudoku Number of Graphs*,
  arXiv:2505.04920 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Extendable and Unique-Extension Partial Colorings -/

section Definitions

variable {V W α β : Type*}

/-- A proper coloring `c₀` of the induced subgraph `G.induce S` is **extendable** to `G` if there
exists a global proper coloring `c : G.Coloring α` agreeing with `c₀` on `S`. -/
def IsExtendablePartialColoring (G : SimpleGraph V) {S : Set V}
    (c₀ : (G.induce S).Coloring α) : Prop :=
  ∃ c : G.Coloring α, ∀ x : S, c x.val = c₀ x

/-- Definitional expansion of `SimpleGraph.IsExtendablePartialColoring`. -/
lemma isExtendablePartialColoring_def (G : SimpleGraph V) {S : Set V}
    (c₀ : (G.induce S).Coloring α) :
    G.IsExtendablePartialColoring c₀ = (∃ c : G.Coloring α, ∀ x : S, c x.val = c₀ x) := by
  unfold IsExtendablePartialColoring; rfl

@[simp, grind =]
theorem isExtendablePartialColoring_iff {G : SimpleGraph V} {S : Set V}
    {c₀ : (G.induce S).Coloring α} :
    G.IsExtendablePartialColoring c₀ ↔ ∃ c : G.Coloring α, ∀ x : S, c x.val = c₀ x := Iff.rfl

/-- Restricting any global proper coloring `c : G.Coloring α` to `G.induce S` yields an extendable
partial coloring. -/
theorem Coloring.isExtendablePartialColoring_induce {G : SimpleGraph V}
    (c : G.Coloring α) (S : Set V) :
    G.IsExtendablePartialColoring (c.comap (Embedding.induce S).toHom) :=
  ⟨c, fun _ ↦ rfl⟩

private lemma extends_coloringCongr_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : α ≃ β) {S : Set V} {T : Set W} (he : Set.BijOn e S T)
    (c : G.Coloring α) (c₀ : (G.induce S).Coloring α) :
    (∀ x : S, c x.val = c₀ x) ↔
      ∀ y : T, coloringCongr e g c y.val = coloringCongr (e.induce he) g c₀ y := by
  refine ⟨fun h y ↦ ?_, fun h x ↦ g.injective ?_⟩
  · exact congrArg g (h ((e.induce he).symm y))
  · have hy := h (e.induce he x)
    have h1 : coloringCongr e g c (e x.val) = g (c x.val) := by
      change g (c (e.symm (e x.val))) = g (c x.val)
      rw [e.symm_apply_apply]
    have h2 : coloringCongr (e.induce he) g c₀ (e.induce he x) = g (c₀ x) := by
      change g (c₀ ((e.induce he).symm (e.induce he x))) = g (c₀ x)
      rw [(e.induce he).symm_apply_apply]
    exact h1.symm.trans (hy.trans h2)

/-- Graph isomorphisms and color-palette equivalences preserve and reflect extendable partial
colorings. -/
theorem Iso.isExtendablePartialColoring_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : α ≃ β) {S : Set V} {T : Set W} (he : Set.BijOn e S T)
    {c₀ : (G.induce S).Coloring α} :
    H.IsExtendablePartialColoring (coloringCongr (e.induce he) g c₀) ↔
      G.IsExtendablePartialColoring c₀ := by
  rw [SimpleGraph.isExtendablePartialColoring_iff, SimpleGraph.isExtendablePartialColoring_iff]
  exact ((coloringCongr e g).exists_congr fun c ↦ extends_coloringCongr_iff e g he c c₀).symm

/-- Reindexing the color palette along `g : α ≃ β` preserves extendable partial colorings. -/
theorem IsExtendablePartialColoring.recolorOfEquiv {G : SimpleGraph V} {S : Set V}
    {c₀ : (G.induce S).Coloring α} (h : G.IsExtendablePartialColoring c₀) (g : α ≃ β) :
    G.IsExtendablePartialColoring ((G.induce S).recolorOfEquiv g c₀) := by
  obtain ⟨c, hc⟩ := isExtendablePartialColoring_iff.mp h
  exact isExtendablePartialColoring_iff.mpr ⟨G.recolorOfEquiv g c, fun x ↦ congrArg g (hc x)⟩

/-- Reindexing the color palette along `g : α ≃ β` preserves and reflects extendable partial
colorings. -/
theorem isExtendablePartialColoring_recolorOfEquiv_iff {G : SimpleGraph V} {S : Set V}
    (g : α ≃ β) {c₀ : (G.induce S).Coloring α} :
    G.IsExtendablePartialColoring ((G.induce S).recolorOfEquiv g c₀) ↔
      G.IsExtendablePartialColoring c₀ :=
  ⟨fun h ↦ by simpa using h.recolorOfEquiv g.symm, fun h ↦ h.recolorOfEquiv g⟩

/-- A proper coloring `c₀` of `G.induce S` has a **unique extension** (is a defining partial
coloring) if there exists a unique global proper coloring `c : G.Coloring α` agreeing with `c₀` on
`S`. -/
def IsUniqueExtensionColoring (G : SimpleGraph V) {S : Set V}
    (c₀ : (G.induce S).Coloring α) : Prop :=
  ∃! c : G.Coloring α, ∀ x : S, c x.val = c₀ x

/-- Definitional expansion of `SimpleGraph.IsUniqueExtensionColoring`. -/
lemma isUniqueExtensionColoring_def (G : SimpleGraph V) {S : Set V}
    (c₀ : (G.induce S).Coloring α) :
    G.IsUniqueExtensionColoring c₀ = (∃! c : G.Coloring α, ∀ x : S, c x.val = c₀ x) := by
  unfold IsUniqueExtensionColoring; rfl

@[simp, grind =]
theorem isUniqueExtensionColoring_iff {G : SimpleGraph V} {S : Set V}
    {c₀ : (G.induce S).Coloring α} :
    G.IsUniqueExtensionColoring c₀ ↔ ∃! c : G.Coloring α, ∀ x : S, c x.val = c₀ x := Iff.rfl

/-- Every uniquely extendable partial coloring is extendable. -/
theorem IsUniqueExtensionColoring.isExtendablePartialColoring {G : SimpleGraph V} {S : Set V}
    {c₀ : (G.induce S).Coloring α} (h : G.IsUniqueExtensionColoring c₀) :
    G.IsExtendablePartialColoring c₀ :=
  let ⟨c, hc, _⟩ := isUniqueExtensionColoring_iff.mp h
  isExtendablePartialColoring_iff.mpr ⟨c, hc⟩

/-- Any two global proper colorings extending a uniquely extendable partial coloring coincide. -/
theorem IsUniqueExtensionColoring.eq_of_extends {G : SimpleGraph V} {S : Set V}
    {c₀ : (G.induce S).Coloring α} (h : G.IsUniqueExtensionColoring c₀)
    {c₁ c₂ : G.Coloring α} (hc₁ : ∀ x : S, c₁ x.val = c₀ x) (hc₂ : ∀ x : S, c₂ x.val = c₀ x) :
    c₁ = c₂ :=
  let ⟨_, _, huniq⟩ := isUniqueExtensionColoring_iff.mp h
  (huniq c₁ hc₁).trans (huniq c₂ hc₂).symm

/-- Every proper coloring on `G.induce Set.univ` extends uniquely to `G`. -/
theorem isUniqueExtensionColoring_univ (G : SimpleGraph V)
    (c₀ : (G.induce Set.univ).Coloring α) :
    G.IsUniqueExtensionColoring c₀ :=
  isUniqueExtensionColoring_iff.mpr
    ⟨c₀.comap G.induceUnivIso.symm.toHom, fun _ ↦ rfl, fun _ hc' ↦
      DFunLike.ext _ _ fun v ↦ hc' ⟨v, trivial⟩⟩

/-- Restricting any global proper coloring `c : G.Coloring α` to `Set.univ` yields a uniquely
extendable partial coloring. -/
theorem Coloring.isUniqueExtensionColoring_univ {G : SimpleGraph V} (c : G.Coloring α) :
    G.IsUniqueExtensionColoring (c.comap (Embedding.induce Set.univ).toHom) :=
  SimpleGraph.isUniqueExtensionColoring_univ G _

/-- Monotonicity of unique extendability under subset enlargement `S ⊆ T`. -/
theorem IsUniqueExtensionColoring.mono_set {G : SimpleGraph V} {S T : Set V}
    {c₀ : (G.induce S).Coloring α} (hS : G.IsUniqueExtensionColoring c₀) (hST : S ⊆ T)
    {c₁ : (G.induce T).Coloring α} (hext : G.IsExtendablePartialColoring c₁)
    (hres : ∀ x : S, c₁ ⟨x.val, hST x.property⟩ = c₀ x) :
    G.IsUniqueExtensionColoring c₁ := by
  obtain ⟨c, hc⟩ := isExtendablePartialColoring_iff.mp hext
  refine isUniqueExtensionColoring_iff.mpr ⟨c, hc, fun c' hc' ↦ hS.eq_of_extends (fun x ↦ ?_)
    (fun x ↦ ?_)⟩
  · rw [hc' ⟨x.val, hST x.property⟩, hres x]
  · rw [hc ⟨x.val, hST x.property⟩, hres x]

/-- Graph isomorphisms and color-palette equivalences preserve and reflect uniquely extendable
partial colorings. -/
theorem Iso.isUniqueExtensionColoring_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (g : α ≃ β) {S : Set V} {T : Set W} (he : Set.BijOn e S T)
    {c₀ : (G.induce S).Coloring α} :
    H.IsUniqueExtensionColoring (coloringCongr (e.induce he) g c₀) ↔
      G.IsUniqueExtensionColoring c₀ := by
  rw [SimpleGraph.isUniqueExtensionColoring_iff, SimpleGraph.isUniqueExtensionColoring_iff]
  exact ((coloringCongr e g).existsUnique_congr
    fun c ↦ extends_coloringCongr_iff e g he c c₀).symm

/-- Reindexing the color palette along `g : α ≃ β` preserves uniquely extendable partial
colorings. -/
theorem IsUniqueExtensionColoring.recolorOfEquiv {G : SimpleGraph V} {S : Set V}
    {c₀ : (G.induce S).Coloring α} (h : G.IsUniqueExtensionColoring c₀) (g : α ≃ β) :
    G.IsUniqueExtensionColoring ((G.induce S).recolorOfEquiv g c₀) := by
  obtain ⟨c, hc, huniq⟩ := isUniqueExtensionColoring_iff.mp h
  refine isUniqueExtensionColoring_iff.mpr
    ⟨G.recolorOfEquiv g c, fun x ↦ congrArg g (hc x), fun c' hc' ↦ ?_⟩
  have hsymm : G.recolorOfEquiv g.symm c' = c :=
    huniq (G.recolorOfEquiv g.symm c') fun x ↦ by simpa using congrArg g.symm (hc' x)
  ext v
  simpa using congrArg g (DFunLike.congr_fun hsymm v)

/-- Reindexing the color palette along `g : α ≃ β` preserves and reflects uniquely extendable
partial colorings. -/
theorem isUniqueExtensionColoring_recolorOfEquiv_iff {G : SimpleGraph V} {S : Set V}
    (g : α ≃ β) {c₀ : (G.induce S).Coloring α} :
    G.IsUniqueExtensionColoring ((G.induce S).recolorOfEquiv g c₀) ↔
      G.IsUniqueExtensionColoring c₀ :=
  ⟨fun h ↦ by simpa using h.recolorOfEquiv g.symm, fun h ↦ h.recolorOfEquiv g⟩

/-- A proper `Fin k`-coloring `c₀` of `G.induce S` is a **$k$-Sudoku coloring** of `G` if `c₀`
extends uniquely to a global proper `Fin k`-coloring of `G`. -/
def IsKSudokuColoring (G : SimpleGraph V) (k : ℕ) {S : Set V}
    (c₀ : (G.induce S).Coloring (Fin k)) : Prop :=
  ∃! c : G.Coloring (Fin k), ∀ x : S, c x.val = c₀ x

/-- Definitional expansion of `SimpleGraph.IsKSudokuColoring`. -/
lemma isKSudokuColoring_def (G : SimpleGraph V) (k : ℕ) {S : Set V}
    (c₀ : (G.induce S).Coloring (Fin k)) :
    G.IsKSudokuColoring k c₀ = (∃! c : G.Coloring (Fin k), ∀ x : S, c x.val = c₀ x) := by
  unfold IsKSudokuColoring; rfl

@[simp, grind =]
theorem isKSudokuColoring_iff {G : SimpleGraph V} {k : ℕ} {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin k)} :
    G.IsKSudokuColoring k c₀ ↔ ∃! c : G.Coloring (Fin k), ∀ x : S, c x.val = c₀ x := Iff.rfl

/-- Equivalence between `k`-Sudoku colorings and uniquely extendable partial `Fin k`-colorings. -/
theorem isKSudokuColoring_iff_uniqueExtension {G : SimpleGraph V} {k : ℕ} {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin k)} :
    G.IsKSudokuColoring k c₀ ↔ G.IsUniqueExtensionColoring c₀ := Iff.rfl

/-- Every `k`-Sudoku coloring of `G` is extendable to a proper `Fin k`-coloring of `G`. -/
theorem IsKSudokuColoring.isExtendablePartialColoring {G : SimpleGraph V} {k : ℕ}
    {S : Set V} {c₀ : (G.induce S).Coloring (Fin k)} (h : G.IsKSudokuColoring k c₀) :
    G.IsExtendablePartialColoring c₀ :=
  IsUniqueExtensionColoring.isExtendablePartialColoring
    (isKSudokuColoring_iff_uniqueExtension.mp h)

/-- Any two global `Fin k`-colorings extending a `k`-Sudoku coloring coincide. -/
theorem IsKSudokuColoring.eq_of_extends {G : SimpleGraph V} {k : ℕ} {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin k)} (h : G.IsKSudokuColoring k c₀)
    {c₁ c₂ : G.Coloring (Fin k)} (hc₁ : ∀ x : S, c₁ x.val = c₀ x)
    (hc₂ : ∀ x : S, c₂ x.val = c₀ x) :
    c₁ = c₂ :=
  IsUniqueExtensionColoring.eq_of_extends (isKSudokuColoring_iff_uniqueExtension.mp h) hc₁ hc₂

/-- Every `k`-Sudoku coloring admits a unique global extension `c : G.Coloring (Fin k)`. -/
theorem IsKSudokuColoring.existsUnique_extension {G : SimpleGraph V} {k : ℕ} {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin k)} (h : G.IsKSudokuColoring k c₀) :
    ∃! c : G.Coloring (Fin k), ∀ x : S, c x.val = c₀ x :=
  isKSudokuColoring_iff.mp h

/-- Monotonicity of `k`-Sudoku colorings under subset enlargement `S ⊆ T`. -/
theorem IsKSudokuColoring.mono_set {G : SimpleGraph V} {k : ℕ} {S T : Set V}
    {c₀ : (G.induce S).Coloring (Fin k)} (hS : G.IsKSudokuColoring k c₀) (hST : S ⊆ T)
    {c₁ : (G.induce T).Coloring (Fin k)} (hext : G.IsExtendablePartialColoring c₁)
    (hres : ∀ x : S, c₁ ⟨x.val, hST x.property⟩ = c₀ x) :
    G.IsKSudokuColoring k c₁ :=
  isKSudokuColoring_iff_uniqueExtension.mpr
    ((isKSudokuColoring_iff_uniqueExtension.mp hS).mono_set hST hext hres)

/-- Every proper `Fin k`-coloring on `G.induce Set.univ` is a `k`-Sudoku coloring of `G`. -/
theorem isKSudokuColoring_univ (G : SimpleGraph V) (k : ℕ)
    (c₀ : (G.induce Set.univ).Coloring (Fin k)) :
    G.IsKSudokuColoring k c₀ :=
  isKSudokuColoring_iff_uniqueExtension.mpr (isUniqueExtensionColoring_univ G c₀)

/-- Restricting any proper `Fin k`-coloring `c` to `Set.univ` yields a `k`-Sudoku coloring. -/
theorem Coloring.isKSudokuColoring_univ {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin k)) :
    G.IsKSudokuColoring k (c.comap (Embedding.induce Set.univ).toHom) :=
  SimpleGraph.isKSudokuColoring_univ G k _

/-- Graph isomorphisms preserve and reflect `k`-Sudoku colorings. -/
theorem Iso.isKSudokuColoring_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {S : Set V} {T : Set W} (he : Set.BijOn e S T)
    {c₀ : (G.induce S).Coloring (Fin k)} :
    H.IsKSudokuColoring k (coloringCongr (e.induce he) (Equiv.refl (Fin k)) c₀) ↔
      G.IsKSudokuColoring k c₀ :=
  e.isUniqueExtensionColoring_iff (Equiv.refl (Fin k)) he

/-- Reindexing the color palette along `g : Fin k ≃ Fin k` preserves `k`-Sudoku colorings. -/
theorem IsKSudokuColoring.recolorOfEquiv {G : SimpleGraph V} {k : ℕ} {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin k)} (h : G.IsKSudokuColoring k c₀)
    (g : Fin k ≃ Fin k) :
    G.IsKSudokuColoring k ((G.induce S).recolorOfEquiv g c₀) :=
  isKSudokuColoring_iff_uniqueExtension.mpr
    ((isKSudokuColoring_iff_uniqueExtension.mp h).recolorOfEquiv g)

/-- Reindexing `Fin k` along `g : Fin k ≃ Fin k` preserves and reflects `k`-Sudoku colorings. -/
theorem isKSudokuColoring_recolorOfEquiv_iff {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (g : Fin k ≃ Fin k) {c₀ : (G.induce S).Coloring (Fin k)} :
    G.IsKSudokuColoring k ((G.induce S).recolorOfEquiv g c₀) ↔
      G.IsKSudokuColoring k c₀ :=
  isUniqueExtensionColoring_recolorOfEquiv_iff g

/-- A **chromatic Sudoku coloring** of a simple graph `G` is a `k`-Sudoku coloring at palette size
`k = G.chromaticNumber.toNat`. -/
def IsChromaticSudokuColoring (G : SimpleGraph V) {S : Set V}
    (c₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)) : Prop :=
  ∃! c : G.Coloring (Fin G.chromaticNumber.toNat), ∀ x : S, c x.val = c₀ x

/-- Definitional expansion of `SimpleGraph.IsChromaticSudokuColoring`. -/
lemma isChromaticSudokuColoring_def (G : SimpleGraph V) {S : Set V}
    (c₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)) :
    G.IsChromaticSudokuColoring c₀ =
      (∃! c : G.Coloring (Fin G.chromaticNumber.toNat), ∀ x : S, c x.val = c₀ x) := by
  unfold IsChromaticSudokuColoring; rfl

@[simp, grind =]
theorem isChromaticSudokuColoring_iff {G : SimpleGraph V} {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)} :
    G.IsChromaticSudokuColoring c₀ ↔
      ∃! c : G.Coloring (Fin G.chromaticNumber.toNat), ∀ x : S, c x.val = c₀ x := Iff.rfl

/-- Equivalence between chromatic Sudoku colorings and `k`-Sudoku colorings at
`k = G.chromaticNumber.toNat`. -/
theorem isChromaticSudokuColoring_iff_kSudoku {G : SimpleGraph V} {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)} :
    G.IsChromaticSudokuColoring c₀ ↔ G.IsKSudokuColoring G.chromaticNumber.toNat c₀ := Iff.rfl

/-- Every chromatic Sudoku coloring of `G` is extendable to a global proper coloring. -/
theorem IsChromaticSudokuColoring.isExtendablePartialColoring {G : SimpleGraph V} {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)}
    (h : G.IsChromaticSudokuColoring c₀) :
    G.IsExtendablePartialColoring c₀ :=
  (isChromaticSudokuColoring_iff_kSudoku.mp h).isExtendablePartialColoring

/-- Any two global colorings extending a chromatic Sudoku coloring coincide. -/
theorem IsChromaticSudokuColoring.eq_of_extends {G : SimpleGraph V} {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)}
    (h : G.IsChromaticSudokuColoring c₀)
    {c₁ c₂ : G.Coloring (Fin G.chromaticNumber.toNat)}
    (hc₁ : ∀ x : S, c₁ x.val = c₀ x) (hc₂ : ∀ x : S, c₂ x.val = c₀ x) :
    c₁ = c₂ :=
  (isChromaticSudokuColoring_iff_kSudoku.mp h).eq_of_extends hc₁ hc₂

/-- The **$k$-Sudoku number** of a simple graph `G` is the minimum cardinality `S.ncard` of a
finite vertex subset `S : Set V` admitting a `k`-Sudoku coloring of `G` (equal to `0` by the
natural-number `sInf ∅ = 0` convention when no finite `k`-Sudoku coloring support exists). -/
noncomputable def kSudokuNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ (S : Set V) (c₀ : (G.induce S).Coloring (Fin k)),
    S.Finite ∧ S.ncard = m ∧ G.IsKSudokuColoring k c₀}

/-- Definitional expansion of `SimpleGraph.kSudokuNumber`. -/
lemma kSudokuNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.kSudokuNumber k = sInf {m : ℕ | ∃ (S : Set V) (c₀ : (G.induce S).Coloring (Fin k)),
      S.Finite ∧ S.ncard = m ∧ G.IsKSudokuColoring k c₀} := by
  unfold kSudokuNumber; rfl

/-- The **chromatic Sudoku number** of a simple graph `G` is its `k`-Sudoku number at
`k = G.chromaticNumber.toNat`. -/
noncomputable def chromaticSudokuNumber (G : SimpleGraph V) : ℕ :=
  G.kSudokuNumber G.chromaticNumber.toNat

/-- Definitional expansion of `SimpleGraph.chromaticSudokuNumber`. -/
lemma chromaticSudokuNumber_def (G : SimpleGraph V) :
    G.chromaticSudokuNumber = G.kSudokuNumber G.chromaticNumber.toNat := by
  unfold chromaticSudokuNumber; rfl

/-- When `G.chromaticNumber = k`, `G.chromaticSudokuNumber` coincides with `G.kSudokuNumber k`. -/
theorem chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq {G : SimpleGraph V}
    {k : ℕ} (h : G.chromaticNumber = k) :
    G.chromaticSudokuNumber = G.kSudokuNumber k := by
  rw [chromaticSudokuNumber_def, h, ENat.toNat_natCast]

end Definitions

/-! ### 2. Guards, Attainment, Isomorphism Invariance, and Canonical Evaluations -/

section BasicProperties

variable {V W : Type*}

/-- Totalized-value guard: if `G` is not `k`-colorable, then `G.kSudokuNumber k = 0`. -/
theorem kSudokuNumber_eq_zero_of_not_colorable {G : SimpleGraph V} {k : ℕ}
    (h : ¬ G.Colorable k) :
    G.kSudokuNumber k = 0 := by
  have hempty : {m : ℕ | ∃ (S : Set V) (c₀ : (G.induce S).Coloring (Fin k)),
      S.Finite ∧ S.ncard = m ∧ G.IsKSudokuColoring k c₀} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro S c₀ _ _ hS
    obtain ⟨c, _⟩ := isExtendablePartialColoring_iff.mp hS.isExtendablePartialColoring
    exact h ⟨c⟩
  rw [kSudokuNumber_def, hempty, Nat.sInf_empty]

/-- When `G` is a finite `k`-colorable simple graph, the infimum defining `G.kSudokuNumber k` is
attained by some subset `S : Set V` and `k`-Sudoku coloring `c₀`. -/
theorem exists_isKSudokuColoring_ncard_eq [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.Colorable k) :
    ∃ (S : Set V) (c₀ : (G.induce S).Coloring (Fin k)),
      S.ncard = G.kSudokuNumber k ∧ G.IsKSudokuColoring k c₀ := by
  obtain ⟨c⟩ := h
  have hne : {m : ℕ | ∃ (S : Set V) (c₀ : (G.induce S).Coloring (Fin k)),
      S.Finite ∧ S.ncard = m ∧ G.IsKSudokuColoring k c₀}.Nonempty :=
    ⟨(Set.univ : Set V).ncard, Set.univ, c.comap (Embedding.induce Set.univ).toHom,
      Set.toFinite Set.univ, rfl, c.isKSudokuColoring_univ⟩
  obtain ⟨S, c₀, _, hcard, hS⟩ := Nat.sInf_mem hne
  exact ⟨S, c₀, hcard, hS⟩

/-- For every finite simple graph `G`, `G.chromaticSudokuNumber` is attained by some subset
`S : Set V` and chromatic Sudoku coloring `c₀`. -/
theorem exists_isChromaticSudokuColoring_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ (S : Set V) (c₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)),
      S.ncard = G.chromaticSudokuNumber ∧ G.IsChromaticSudokuColoring c₀ := by
  cases nonempty_fintype V
  obtain ⟨S, c₀, hcard, hS⟩ :=
    exists_isKSudokuColoring_ncard_eq G.colorable_chromaticNumber_of_fintype
  exact ⟨S, c₀, hcard, isChromaticSudokuColoring_iff_kSudoku.mpr hS⟩

/-- Every `k`-Sudoku coloring on a finite set `S` bounds `G.kSudokuNumber k` above by `S.ncard`. -/
theorem kSudokuNumber_le_of_isKSudokuColoring_of_finite {G : SimpleGraph V} {k : ℕ}
    {S : Set V} {c₀ : (G.induce S).Coloring (Fin k)}
    (hfin : S.Finite) (h : G.IsKSudokuColoring k c₀) :
    G.kSudokuNumber k ≤ S.ncard :=
  Nat.sInf_le ⟨S, c₀, hfin, rfl, h⟩

/-- On a finite graph `G`, every `k`-Sudoku coloring on `S` bounds `G.kSudokuNumber k` above by
`S.ncard`. -/
theorem kSudokuNumber_le_of_isKSudokuColoring [Finite V] {G : SimpleGraph V} {k : ℕ}
    {S : Set V} {c₀ : (G.induce S).Coloring (Fin k)} (h : G.IsKSudokuColoring k c₀) :
    G.kSudokuNumber k ≤ S.ncard :=
  kSudokuNumber_le_of_isKSudokuColoring_of_finite (Set.toFinite S) h

/-- When `G` is a finite `k`-colorable graph, `m ≤ G.kSudokuNumber k` holds iff every `k`-Sudoku
coloring of `G` has support of cardinality at least `m`. -/
theorem le_kSudokuNumber_iff [Finite V] {G : SimpleGraph V} {k m : ℕ}
    (hcol : G.Colorable k) :
    m ≤ G.kSudokuNumber k ↔
      ∀ (S : Set V) (c₀ : (G.induce S).Coloring (Fin k)),
        G.IsKSudokuColoring k c₀ → m ≤ S.ncard := by
  refine ⟨fun hm S c₀ hS ↦ hm.trans (kSudokuNumber_le_of_isKSudokuColoring hS), fun h ↦ ?_⟩
  obtain ⟨S, c₀, hcard, hS⟩ := exists_isKSudokuColoring_ncard_eq hcol
  exact hcard ▸ h S c₀ hS

/-- For every finite simple graph `G` and every `k : ℕ`, `G.kSudokuNumber k ≤ Fintype.card V`. -/
theorem kSudokuNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kSudokuNumber k ≤ Fintype.card V := by
  by_cases hcol : G.Colorable k
  · obtain ⟨c⟩ := hcol
    have hle := kSudokuNumber_le_of_isKSudokuColoring c.isKSudokuColoring_univ
    simpa [Set.ncard_univ] using hle
  · simp [kSudokuNumber_eq_zero_of_not_colorable hcol]

/-- For every finite simple graph `G`, `G.chromaticSudokuNumber ≤ Fintype.card V`. -/
theorem chromaticSudokuNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.chromaticSudokuNumber ≤ Fintype.card V :=
  G.kSudokuNumber_le_card G.chromaticNumber.toNat

private lemma kSudokuNumber_set_subset_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    {m : ℕ | ∃ (S : Set V) (c₀ : (G.induce S).Coloring (Fin k)),
      S.Finite ∧ S.ncard = m ∧ G.IsKSudokuColoring k c₀} ⊆
    {m : ℕ | ∃ (T : Set W) (d₀ : (H.induce T).Coloring (Fin k)),
      T.Finite ∧ T.ncard = m ∧ H.IsKSudokuColoring k d₀} := by
  rintro m ⟨S, c₀, hfin, rfl, hS⟩
  refine ⟨e '' S, coloringCongr (e.induce e.injective.bijOn_image) (Equiv.refl (Fin k)) c₀,
    hfin.image e, Set.ncard_image_of_injective S e.injective, ?_⟩
  exact (e.isKSudokuColoring_iff e.injective.bijOn_image).mpr hS

/-- Graph isomorphisms preserve the `k`-Sudoku number for every `k : ℕ`. -/
theorem Iso.kSudokuNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.kSudokuNumber k = H.kSudokuNumber k := by
  rw [kSudokuNumber_def, kSudokuNumber_def]
  exact congrArg sInf (Set.Subset.antisymm (kSudokuNumber_set_subset_of_iso e k)
    (kSudokuNumber_set_subset_of_iso e.symm k))

/-- Graph isomorphisms preserve the chromatic Sudoku number. -/
theorem Iso.chromaticSudokuNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.chromaticSudokuNumber = H.chromaticSudokuNumber := by
  rw [chromaticSudokuNumber_def, chromaticSudokuNumber_def, chromaticNumber_congr e,
    e.kSudokuNumber_eq]

/-- Every finite preconnected bipartite graph containing at least one edge has `2`-Sudoku number
equal to `1`. -/
theorem kSudokuNumber_eq_one_of_preconnected_of_adj [Finite V] {G : SimpleGraph V}
    (hpre : G.Preconnected) {u v : V} (huv : G.Adj u v) (hbip : G.IsBipartite) :
    G.kSudokuNumber 2 = 1 := by
  have ⟨c⟩ := hbip
  apply le_antisymm
  · have hS : G.IsKSudokuColoring 2 (c.comap (Embedding.induce {u}).toHom) := by
      rw [isKSudokuColoring_iff]
      refine ⟨c, fun _ ↦ rfl, fun c' hc' ↦ ?_⟩
      have hcu : c' u = c u := hc' ⟨u, rfl⟩
      let b : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c
      let b' : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv c'
      rcases Coloring.eq_or_eq_recolorOfEquiv_boolNot hpre b b' with hsame | hflip
      · exact (G.recolorOfEquiv finTwoEquiv).injective hsame
      · exfalso
        have hu : b' u = !b u := by simpa [b'] using DFunLike.congr_fun hflip u
        have heq : b' u = b u := congrArg finTwoEquiv hcu
        rw [heq] at hu
        cases hb : b u <;> simp_all
    simpa using kSudokuNumber_le_of_isKSudokuColoring hS
  · rw [le_kSudokuNumber_iff hbip]
    intro S c₀ hS
    by_contra hlt
    have hempty : S = ∅ := (Set.ncard_eq_zero (s := S)).mp (by omega)
    obtain ⟨c₁, hc₁⟩ := isExtendablePartialColoring_iff.mp hS.isExtendablePartialColoring
    let c₂ : G.Coloring (Fin 2) := G.recolorOfEquiv (Equiv.swap (c₁ u) (c₁ v)) c₁
    have hc₂ : ∀ x : S, c₂ x.val = c₀ x := fun x ↦ by
      have hx : x.val ∈ (∅ : Set V) := hempty ▸ x.property
      exact False.elim hx
    have hsw : c₁ v = c₁ u := by
      have heq := DFunLike.congr_fun (hS.eq_of_extends hc₂ hc₁) u
      simpa [c₂] using heq
    exact c₁.valid huv hsw.symm

/-- Every finite connected graph with chromatic number `2` has chromatic Sudoku number `1`. -/
theorem chromaticSudokuNumber_eq_one_of_connected_of_chromaticNumber_eq_two [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hχ : G.chromaticNumber = 2) :
    G.chromaticSudokuNumber = 1 := by
  have hbip : G.IsBipartite := chromaticNumber_le_iff_colorable.mp (by rw [hχ]; rfl)
  have hne : G ≠ ⊥ := two_le_chromaticNumber_iff_ne_bot.mp (by rw [hχ])
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hne
  rw [chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq (k := 2) (by simpa using hχ)]
  exact kSudokuNumber_eq_one_of_preconnected_of_adj hconn.preconnected huv hbip

/-- On any nonempty finite vertex type `V`, the `Fintype.card V`-Sudoku number of the complete
graph `⊤` is `Fintype.card V - 1`. -/
theorem kSudokuNumber_top_self [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).kSudokuNumber (Fintype.card V) = Fintype.card V - 1 := by
  classical
  let n := Fintype.card V
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let e : V ≃ Fin n := Fintype.equivFin V
  let c : (⊤ : SimpleGraph V).Coloring (Fin n) := Coloring.mk e fun h ↦ e.injective.ne h
  apply le_antisymm
  · have hS : (⊤ : SimpleGraph V).IsKSudokuColoring n
        (c.comap (Embedding.induce {v₀}ᶜ).toHom) := by
      rw [isKSudokuColoring_iff]
      refine ⟨c, fun _ ↦ rfl, fun c' hc' ↦ DFunLike.ext _ _ fun v ↦ ?_⟩
      by_cases hv : v = v₀
      · subst hv
        by_contra hne
        let u := e.symm (c' v)
        have huv : u ≠ v := fun huv ↦ hne <| by
          have he : e u = e v := congrArg e huv
          rw [e.apply_symm_apply] at he
          exact he
        have hcu : c' u = c' v := by
          have hu_eq : c' u = e u := hc' ⟨u, huv⟩
          rw [hu_eq, e.apply_symm_apply]
        exact c'.valid huv hcu
      · exact hc' ⟨v, hv⟩
    have hle := kSudokuNumber_le_of_isKSudokuColoring hS
    have hcard : ({v₀}ᶜ : Set V).ncard = n - 1 := by
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
    exact hcard ▸ hle
  · rw [le_kSudokuNumber_iff (colorable_of_fintype (⊤ : SimpleGraph V))]
    intro S c₀ hS
    by_contra hlt
    have hcompl : 1 < (Finset.univ \ S.toFinset).card := by
      have hsub : S.toFinset.card ≤ n := by simpa [n] using Finset.card_le_univ S.toFinset
      have hscard : S.toFinset.card = S.ncard := (Set.ncard_eq_toFinset_card' S).symm
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcompl
    have hxS : x ∉ S := by simpa using (Finset.mem_sdiff.mp hx).2
    have hyS : y ∉ S := by simpa using (Finset.mem_sdiff.mp hy).2
    obtain ⟨c₁, hc₁⟩ := isExtendablePartialColoring_iff.mp hS.isExtendablePartialColoring
    let c₂ : (⊤ : SimpleGraph V).Coloring (Fin n) :=
      Coloring.mk (fun z ↦ c₁ (Equiv.swap x y z)) fun {a b} hab ↦
        c₁.valid ((Equiv.swap x y).injective.ne hab)
    have hc₂ : ∀ z : S, c₂ z.val = c₀ z := fun z ↦ by
      have hzx : z.val ≠ x := fun h ↦ hxS (h ▸ z.property)
      have hzy : z.val ≠ y := fun h ↦ hyS (h ▸ z.property)
      change c₁ (Equiv.swap x y z.val) = c₀ z
      rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, hc₁ z]
    have heq := DFunLike.congr_fun (hS.eq_of_extends hc₂ hc₁) x
    have hxy_col : c₁ y = c₁ x := by
      change c₁ (Equiv.swap x y x) = c₁ x at heq
      rwa [Equiv.swap_apply_left] at heq
    exact c₁.valid hxy hxy_col.symm

/-- On any nonempty finite vertex type `V`, the chromatic Sudoku number of the complete graph `⊤`
is `Fintype.card V - 1`. -/
theorem chromaticSudokuNumber_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).chromaticSudokuNumber = Fintype.card V - 1 := by
  rw [chromaticSudokuNumber_eq_kSudokuNumber_of_chromaticNumber_eq chromaticNumber_top,
    kSudokuNumber_top_self]

end BasicProperties

/-! ### 3. Leaf and Low-Degree Uncolored-Edge Obstructions -/

section Obstructions

variable {V : Type*}

/-- **Pendant-vertex obstruction**: for `3 ≤ k`, an extendable `Fin k`-coloring of `G.induce S`
omitting a leaf `v ∉ S` is never a `k`-Sudoku coloring of `G`. -/
theorem not_isKSudokuColoring_of_isLeaf_notMem {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) {S : Set V} {c₀ : (G.induce S).Coloring (Fin k)}
    (hext : G.IsExtendablePartialColoring c₀) {v : V} (hv : G.IsLeaf v) (hvS : v ∉ S) :
    ¬ G.IsKSudokuColoring k c₀ := by
  classical
  intro hS
  obtain ⟨c, hc⟩ := isExtendablePartialColoring_iff.mp hext
  obtain ⟨w, _, huniq⟩ := isLeaf_iff.mp hv
  have hcard : ({c v, c w} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
    have hle : ({c v, c w} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    simpa using lt_of_le_of_lt hle (by omega)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  have hw_avoid : ∀ u, G.Adj v u → c u ≠ a := fun u hvu heq ↦ ha.2 (huniq u hvu ▸ heq.symm)
  have hc' : ∀ x : S, c.recolorVertex v a hw_avoid x.val = c₀ x := fun x ↦ by
    have hxv : x.val ≠ v := fun h : x.val = v ↦ hvS (h ▸ x.property)
    rw [c.recolorVertex_of_ne v a hw_avoid hxv, hc x]
  have heq := DFunLike.congr_fun (hS.eq_of_extends hc' hc) v
  rw [c.recolorVertex_self] at heq
  exact ha.1 heq

/-- Chromatic specialization of the pendant-vertex obstruction: when `3 ≤ G.chromaticNumber` on a
finite graph `G`, no extendable partial coloring omitting a leaf `v ∉ S` is a chromatic Sudoku
coloring of `G`. -/
theorem not_isChromaticSudokuColoring_of_isLeaf_notMem [Finite V] {G : SimpleGraph V}
    (hχ : 3 ≤ G.chromaticNumber) {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)}
    (hext : G.IsExtendablePartialColoring c₀) {v : V} (hv : G.IsLeaf v) (hvS : v ∉ S) :
    ¬ G.IsChromaticSudokuColoring c₀ := by
  cases nonempty_fintype V
  have htop : G.chromaticNumber ≠ ⊤ :=
    (lt_of_le_of_lt G.chromaticNumber_le_card (ENat.natCast_lt_top _)).ne
  have hk : 3 ≤ G.chromaticNumber.toNat := by
    have := ENat.toNat_le_toNat hχ htop
    simpa using this
  intro hS
  exact not_isKSudokuColoring_of_isLeaf_notMem hk hext hv hvS
    (isChromaticSudokuColoring_iff_kSudoku.mp hS)

/-- For `3 ≤ k`, every `k`-Sudoku coloring of `G` contains all leaves of `G` in its pre-colored
support `S`. -/
theorem subset_of_isKSudokuColoring_of_three_le {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) {S : Set V} {c₀ : (G.induce S).Coloring (Fin k)}
    (h : G.IsKSudokuColoring k c₀) :
    G.leafSet ⊆ S := fun _ hv ↦
  Classical.byContradiction fun hvS ↦
    not_isKSudokuColoring_of_isLeaf_notMem hk h.isExtendablePartialColoring
      (mem_leafSet_iff.mp hv) hvS h

/-- For a finite `k`-colorable graph `G` and `3 ≤ k`, the number of leaves `G.leafSet.ncard` is at
most `G.kSudokuNumber k`. -/
theorem ncard_leafSet_le_kSudokuNumber [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hcol : G.Colorable k) (hk : 3 ≤ k) :
    G.leafSet.ncard ≤ G.kSudokuNumber k := by
  obtain ⟨S, c₀, hcard, hS⟩ := exists_isKSudokuColoring_ncard_eq hcol
  exact hcard ▸ Set.ncard_le_ncard (subset_of_isKSudokuColoring_of_three_le hk hS)

/-- Finset version of the leaf lower bound: for a finite `k`-colorable graph `G` and `3 ≤ k`,
`G.leafFinset.card ≤ G.kSudokuNumber k`. -/
theorem card_leafFinset_le_kSudokuNumber [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hcol : G.Colorable k) (hk : 3 ≤ k) :
    G.leafFinset.card ≤ G.kSudokuNumber k := by
  rw [card_leafFinset_eq_ncard_leafSet]
  exact ncard_leafSet_le_kSudokuNumber hcol hk

/-- **Low-degree uncolored-edge obstruction**: for `2 ≤ k`, if an edge `G.Adj x y` has both
endpoints outside `S` with `G.degree x ≤ k - 1` and `G.degree y ≤ k - 1`, then no extendable
`Fin k`-coloring of `G.induce S` is a `k`-Sudoku coloring of `G`. -/
theorem not_isKSudokuColoring_of_adj_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) {S : Set V} {c₀ : (G.induce S).Coloring (Fin k)}
    (hext : G.IsExtendablePartialColoring c₀) {x y : V} (hxy : G.Adj x y) (hxS : x ∉ S)
    (hyS : y ∉ S) (hdx : G.degree x ≤ k - 1) (hdy : G.degree y ≤ k - 1) :
    ¬ G.IsKSudokuColoring k c₀ := by
  classical
  intro hS
  obtain ⟨c, hc⟩ := isExtendablePartialColoring_iff.mp hext
  let Nx := (G.neighborFinset x).erase y
  let Ny := (G.neighborFinset y).erase x
  have hNx_card : Nx.card ≤ k - 2 := by
    have hy_mem : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    have hcard_eq : Nx.card = G.degree x - 1 := by
      change ((G.neighborFinset x).erase y).card = G.degree x - 1
      rw [Finset.card_erase_of_mem hy_mem, card_neighborFinset_eq_degree]
    omega
  have hNy_card : Ny.card ≤ k - 2 := by
    have hx_mem : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
    have hcard_eq : Ny.card = G.degree y - 1 := by
      change ((G.neighborFinset y).erase x).card = G.degree y - 1
      rw [Finset.card_erase_of_mem hx_mem, card_neighborFinset_eq_degree]
    omega
  have ha_lt : (insert (c x) (Nx.image c)).card < (Finset.univ : Finset (Fin k)).card := by
    have hle : (insert (c x) (Nx.image c)).card ≤ Nx.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    simpa using lt_of_le_of_lt hle (by omega)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card ha_lt
  rw [Finset.mem_insert, not_or] at ha
  have hb_lt : (insert a (Ny.image c)).card < (Finset.univ : Finset (Fin k)).card := by
    have hle : (insert a (Ny.image c)).card ≤ Ny.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    simpa using lt_of_le_of_lt hle (by omega)
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hb_lt
  rw [Finset.mem_insert, not_or] at hb
  let c' : G.Coloring (Fin k) :=
    Coloring.mk (fun z ↦ if z = x then a else if z = y then b else c z) fun {u w} huw ↦ by
      have huw_ne : u ≠ w := G.ne_of_adj huw
      by_cases hux : u = x
      · rw [ite_eq_left hux, ite_eq_right (hux ▸ huw_ne.symm)]
        by_cases hwy : w = y
        · rw [ite_eq_left hwy]; exact Ne.symm hb.1
        · rw [ite_eq_right hwy]
          have hwNx : w ∈ Nx :=
            Finset.mem_erase.mpr ⟨hwy, (G.mem_neighborFinset x w).mpr (hux ▸ huw)⟩
          exact fun h ↦ ha.2 (h ▸ Finset.mem_image_of_mem c hwNx)
      · rw [ite_eq_right hux]
        by_cases hwx : w = x
        · rw [ite_eq_left hwx]
          by_cases huy : u = y
          · rw [ite_eq_left huy]; exact hb.1
          · rw [ite_eq_right huy]
            have huNx : u ∈ Nx :=
              Finset.mem_erase.mpr ⟨huy, (G.mem_neighborFinset x u).mpr (hwx ▸ huw.symm)⟩
            exact fun h ↦ ha.2 (h.symm ▸ Finset.mem_image_of_mem c huNx)
        · rw [ite_eq_right hwx]
          by_cases huy : u = y
          · rw [ite_eq_left huy, ite_eq_right (huy ▸ huw_ne.symm)]
            have hwNy : w ∈ Ny :=
              Finset.mem_erase.mpr ⟨hwx, (G.mem_neighborFinset y w).mpr (huy ▸ huw)⟩
            exact fun h ↦ hb.2 (h ▸ Finset.mem_image_of_mem c hwNy)
          · rw [ite_eq_right huy]
            by_cases hwy : w = y
            · rw [ite_eq_left hwy]
              have huNy : u ∈ Ny :=
                Finset.mem_erase.mpr ⟨hux, (G.mem_neighborFinset y u).mpr (hwy ▸ huw.symm)⟩
              exact fun h ↦ hb.2 (h.symm ▸ Finset.mem_image_of_mem c huNy)
            · rw [ite_eq_right hwy]; exact c.valid huw
  have hc' : ∀ z : S, c' z.val = c₀ z := fun z ↦ by
    have hzx : z.val ≠ x := fun h ↦ hxS (h ▸ z.property)
    have hzy : z.val ≠ y := fun h ↦ hyS (h ▸ z.property)
    change (if z.val = x then a else if z.val = y then b else c z.val) = c₀ z
    rw [ite_eq_right hzx, ite_eq_right hzy, hc z]
  have heq := DFunLike.congr_fun (hS.eq_of_extends hc' hc) x
  have hax : a = c x := by
    change (if x = x then a else if x = y then b else c x) = c x at heq
    rwa [ite_eq_left rfl] at heq
  exact ha.1 hax

/-- Chromatic specialization of the low-degree uncolored-edge obstruction for
`G.chromaticNumber = k` and `3 ≤ k`. -/
theorem not_isChromaticSudokuColoring_of_adj_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hχ : G.chromaticNumber = k) (hk : 3 ≤ k) {S : Set V}
    {c₀ : (G.induce S).Coloring (Fin G.chromaticNumber.toNat)}
    (hext : G.IsExtendablePartialColoring c₀) {x y : V} (hxy : G.Adj x y) (hxS : x ∉ S)
    (hyS : y ∉ S) (hdx : G.degree x ≤ k - 1) (hdy : G.degree y ≤ k - 1) :
    ¬ G.IsChromaticSudokuColoring c₀ := by
  have hk_eq : G.chromaticNumber.toNat = k := by rw [hχ, ENat.toNat_natCast]
  intro hS
  exact not_isKSudokuColoring_of_adj_degree_le (by omega) hext hxy hxS hyS
    (hk_eq.symm ▸ hdx) (hk_eq.symm ▸ hdy) (isChromaticSudokuColoring_iff_kSudoku.mp hS)

end Obstructions

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- On the triangle `completeGraph (Fin 3)`, the `3`-Sudoku number equals `2`. -/
theorem kSudokuNumber_top_fin_three : (⊤ : SimpleGraph (Fin 3)).kSudokuNumber 3 = 2 := by
  simpa using kSudokuNumber_top_self (V := Fin 3)

/-- On the triangle `completeGraph (Fin 3)`, the chromatic Sudoku number equals `2`. -/
theorem chromaticSudokuNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).chromaticSudokuNumber = 2 := by
  simpa using chromaticSudokuNumber_top (V := Fin 3)

/-- Sharpness witness for the pendant-vertex obstruction at `k = 3`: on `pathGraph 3`, the
extendable `Fin 3`-coloring of `({(1 : Fin 3)} : Set (Fin 3))` omits leaf `0` and fails to be a
`3`-Sudoku coloring. -/
theorem not_isKSudokuColoring_pathGraph_three_leaf_witness :
    ∃ c₀ : ((pathGraph 3).induce ({(1 : Fin 3)} : Set (Fin 3))).Coloring (Fin 3),
      (pathGraph 3).IsExtendablePartialColoring c₀ ∧ (pathGraph 3).IsLeaf (0 : Fin 3) ∧
        (0 : Fin 3) ∉ ({(1 : Fin 3)} : Set (Fin 3)) ∧
        ¬ (pathGraph 3).IsKSudokuColoring 3 c₀ := by
  let c : (pathGraph 3).Coloring (Fin 3) :=
    Coloring.mk (fun i ↦ if i.val % 2 = 0 then 0 else 1) fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
  let c₀ := c.comap (Embedding.induce ({(1 : Fin 3)} : Set (Fin 3))).toHom
  have hleaf : (pathGraph 3).IsLeaf (0 : Fin 3) := by
    rw [isLeaf_iff]
    refine ⟨1, pathGraph_adj.mpr (Or.inl rfl), fun w hw ↦ ?_⟩
    rcases pathGraph_adj.mp hw with h | h <;> exact Fin.ext (by dsimp at h ⊢; omega)
  refine ⟨c₀, c.isExtendablePartialColoring_induce _, hleaf, by decide, ?_⟩
  exact not_isKSudokuColoring_of_isLeaf_notMem (by omega)
    (c.isExtendablePartialColoring_induce _) hleaf (by decide)

end Witnesses

end SimpleGraph
