module

public import PaperLib.Combinatorics.Digraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.Compactness

/-!
# Proper Vertex Colorings, Box Products, and Compactness for Digraphs

This module develops proper vertex colorings and chromatic numbers for arbitrary directed graphs
`Digraph V` (permitting self-loops), bridges them to `SimpleGraph.Coloring` and
`SimpleGraph.chromaticNumber`, establishes **Sabidussi's product formula** for Cartesian (box)
products `Digraph.boxProd` (imported from `PaperLib.Combinatorics.Digraph.BoxProduct`), and
proves the **de Bruijn–Erdős compactness theorem** for digraph colorability and chromatic numbers
on arbitrary vertex types:

1. **Proper colorings and chromatic numbers**: `Digraph.ProperColoring`,
   `Digraph.ProperColorable`, and `Digraph.properChromaticNumber: ℕ∞`, with monotonicity under
   digraph homomorphisms (`Digraph.ProperColorable.of_hom`,
   `Digraph.properChromaticNumber_le_of_hom`), isomorphism invariance, uncolorability of looped
   digraphs (`Digraph.properChromaticNumber_eq_top_of_not_isLoopless`), and exact boundary values
   on `IsEmpty V` (`0`) and `⊥` (`1`).
2. **Bridge to `SimpleGraph`**: `SimpleGraph.properColoringEquivColoring`,
   `SimpleGraph.toDigraph_properChromaticNumber`, and equivalence with
   `D.toSimpleGraphInclusive.chromaticNumber` whenever `D.IsLoopless`.
3. **Cartesian product factor maps and Sabidussi's theorem**: coordinate adjacency lemmas
   `Digraph.boxProd_adj_left` and `Digraph.boxProd_adj_right`, canonical factor embeddings and
   homomorphisms `Digraph.boxProdLeft`, `Digraph.boxProdLeftHom`, `Digraph.boxProdRight`, and
   `Digraph.boxProdRightHom`, `Digraph.ProperColorable.boxProd`,
   `Digraph.properChromaticNumber_boxProd`, and `SimpleGraph.chromaticNumber_boxProd`.
4. **De Bruijn–Erdős compactness**: `Digraph.properColorable_of_forall_finite_induce` via
   `Finset.rado_selection_subtype`, `Digraph.properChromaticNumber_eq_iSup_finite_induce`, and
   realization by a finite induced subdigraph when finitely colorable.

### Boundary regimes
Any digraph containing a self-loop admits no proper coloring (`properChromaticNumber = ⊤`). On an
empty vertex type `IsEmpty V`, every digraph has `properChromaticNumber = 0`. Sabidussi's equality
`(D.boxProd E).properChromaticNumber = max D.properChromaticNumber E.properChromaticNumber`
requires `[Nonempty V] [Nonempty W]` because an empty factor forces the product to be empty with
chromatic number `0` even if the other factor has positive or infinite chromatic number.

## Main declarations

- `Digraph.ProperColoring`, `Digraph.ProperColorable`, `Digraph.properChromaticNumber`
- `SimpleGraph.properColoringEquivColoring`, `SimpleGraph.toDigraph_properChromaticNumber`,
  `Digraph.IsLoopless.properChromaticNumber_eq_toSimpleGraphInclusive`
- `Digraph.boxProd_adj_left`, `Digraph.boxProd_adj_right`, `Digraph.boxProdLeft`,
  `Digraph.boxProdLeftHom`, `Digraph.boxProdRightHom`, `Digraph.boxProdRight`,
  `Digraph.ProperColorable.boxProd`, `Digraph.properChromaticNumber_boxProd`,
  `SimpleGraph.colorable_boxProd`, `SimpleGraph.chromaticNumber_boxProd`
- `Digraph.properColorable_of_forall_finite_induce`,
  `Digraph.properChromaticNumber_eq_iSup_finite_induce`,
  `Digraph.exists_finite_induce_properChromaticNumber_eq`

## References

* Jonathan Cervantes, Mike Krebs, *Chromatic numbers of Cayley graphs of abelian groups: A
  matrix method*, arXiv:2303.06262 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function

namespace Digraph

section ProperColoring

variable {V W α β : Type*}

/-- A proper `α`-vertex coloring of a digraph `D` assigns distinct colors to the endpoints of
every directed arc (in particular forcing `D` to be loopless). -/
abbrev ProperColoring (D : Digraph V) (α : Type*) := D.Hom (⊤ : SimpleGraph α).toDigraph

/-- Construct a `Digraph.ProperColoring` from a vertex map sending adjacent vertices to distinct
colors. -/
def ProperColoring.mk {D : Digraph V} (color : V → α)
    (valid : ∀ {v w : V}, D.Adj v w → color v ≠ color w) : D.ProperColoring α :=
  ⟨color, fun h ↦ @valid _ _ h⟩

/-- Evaluation of `Digraph.ProperColoring.mk` on a vertex. -/
@[simp] theorem ProperColoring.mk_apply {D : Digraph V} (color : V → α)
    (valid : ∀ {v w : V}, D.Adj v w → color v ≠ color w) (v : V) :
    ProperColoring.mk color valid v = color v := by rfl

/-- Adjacent vertices in `D` receive distinct colors under any `D.ProperColoring α`. -/
theorem ProperColoring.valid {D : Digraph V} (c : D.ProperColoring α) {u v : V}
    (h : D.Adj u v) : c u ≠ c v :=
  (SimpleGraph.toDigraph_adj (⊤ : SimpleGraph α) (c u) (c v)).mp (c.map_rel h)

/-- Any digraph admitting a proper vertex coloring is loopless. -/
theorem ProperColoring.isLoopless {D : Digraph V} (c : D.ProperColoring α) : D.IsLoopless :=
  fun _ hv ↦ c.valid hv rfl

/-- The unique proper coloring of a digraph on an empty vertex type. -/
def ProperColoring.ofIsEmpty [IsEmpty V] (D : Digraph V) : D.ProperColoring α :=
  ProperColoring.mk isEmptyElim fun {v} ↦ isEmptyElim v

/-- Pull back a proper coloring along a digraph homomorphism. -/
def ProperColoring.comap {D : Digraph V} {E : Digraph W} (c : E.ProperColoring α)
    (f : D.Hom E) : D.ProperColoring α :=
  c.comp f

/-- Evaluation of `ProperColoring.comap`. -/
@[simp] theorem ProperColoring.comap_apply {D : Digraph V} {E : Digraph W}
    (c : E.ProperColoring α) (f : D.Hom E) (v : V) : c.comap f v = c (f v) := by rfl

/-- Recolor a proper coloring along an injective map between color types. -/
def ProperColoring.compEmbedding {D : Digraph V} (c : D.ProperColoring α) (f : α ↪ β) :
    D.ProperColoring β :=
  ProperColoring.mk (f ∘ c) fun hadj ↦ f.injective.ne (c.valid hadj)

/-- Evaluation of `ProperColoring.compEmbedding`. -/
@[simp] theorem ProperColoring.compEmbedding_apply {D : Digraph V} (c : D.ProperColoring α)
    (f : α ↪ β) (v : V) : c.compEmbedding f v = f (c v) := by rfl

/-- Restrict a proper coloring of `D` to an induced subdigraph `D.induce S`. -/
def ProperColoring.induce {D : Digraph V} (c : D.ProperColoring α) (S : Set V) :
    (D.induce S).ProperColoring α :=
  ProperColoring.mk (fun v : S ↦ c v.val) fun hadj ↦ c.valid (induce_adj.mp hadj)

/-- Evaluation of `ProperColoring.induce`. -/
@[simp] theorem ProperColoring.induce_apply {D : Digraph V} (c : D.ProperColoring α)
    (S : Set V) (v : S) : c.induce S v = c v.val := by rfl

/-- A digraph `D` is properly `n`-colorable if it admits a proper coloring with `Fin n`. -/
def ProperColorable (D : Digraph V) (n : ℕ) : Prop := Nonempty (D.ProperColoring (Fin n))

/-- Definitional unfolding of `Digraph.ProperColorable`. -/
theorem properColorable_def (D : Digraph V) (n : ℕ) :
    D.ProperColorable n = Nonempty (D.ProperColoring (Fin n)) := by rfl

/-- Characterization of `Digraph.ProperColorable`. -/
theorem properColorable_iff {D : Digraph V} {n : ℕ} :
    D.ProperColorable n ↔ Nonempty (D.ProperColoring (Fin n)) := by rfl

/-- Proper `n`-colorability is monotone in the number of colors `n`. -/
theorem ProperColorable.mono {D : Digraph V} {m n : ℕ} (h : D.ProperColorable m)
    (hmn : m ≤ n) : D.ProperColorable n :=
  ⟨h.some.compEmbedding (Fin.castLEEmb hmn)⟩

/-- Any properly `n`-colorable digraph is loopless. -/
theorem ProperColorable.isLoopless {D : Digraph V} {n : ℕ} (h : D.ProperColorable n) :
    D.IsLoopless :=
  h.some.isLoopless

/-- Every digraph on an empty vertex type is properly `n`-colorable for every `n`. -/
theorem ProperColorable.of_isEmpty [IsEmpty V] (D : Digraph V) (n : ℕ) :
    D.ProperColorable n :=
  ⟨ProperColoring.ofIsEmpty D⟩

/-- A digraph is properly `0`-colorable if and only if its vertex type is empty. -/
@[simp] theorem properColorable_zero_iff {D : Digraph V} :
    D.ProperColorable 0 ↔ IsEmpty V :=
  ⟨fun ⟨c⟩ ↦ ⟨fun v ↦ Fin.elim0 (c v)⟩, fun _ ↦ ProperColorable.of_isEmpty D 0⟩

/-- A digraph is properly `1`-colorable if and only if it has no arcs (`D = ⊥`). -/
@[simp] theorem properColorable_one_iff {D : Digraph V} : D.ProperColorable 1 ↔ D = ⊥ := by
  refine ⟨fun ⟨c⟩ ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    simp only [bot_adj, iff_false]
    intro huv
    exact c.valid huv (Subsingleton.elim (c u) (c v))
  · subst h
    exact ⟨ProperColoring.mk (fun _ ↦ 0) fun hadj ↦ False.elim hadj⟩

/-- Proper `n`-colorability pulls back along a digraph homomorphism. -/
theorem ProperColorable.of_hom {D : Digraph V} {E : Digraph W} {n : ℕ} (f : D.Hom E)
    (h : E.ProperColorable n) : D.ProperColorable n :=
  ⟨h.some.comap f⟩

/-- Proper `n`-colorability is downward monotone in the digraph order. -/
theorem ProperColorable.mono_left {D₁ D₂ : Digraph V} {n : ℕ} (hle : D₁ ≤ D₂)
    (h : D₂.ProperColorable n) : D₁.ProperColorable n :=
  h.of_hom ⟨id, fun hab ↦ hle hab⟩

/-- Digraph isomorphisms preserve proper `n`-colorability. -/
theorem Iso.properColorable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {n : ℕ} :
    D.ProperColorable n ↔ E.ProperColorable n :=
  ⟨fun h ↦ h.of_hom φ.symm.toRelEmbedding.toRelHom, fun h ↦ h.of_hom φ.toRelEmbedding.toRelHom⟩

/-- Proper `n`-colorability passes to induced subdigraphs. -/
theorem ProperColorable.induce {D : Digraph V} {n : ℕ} (h : D.ProperColorable n)
    (S : Set V) : (D.induce S).ProperColorable n :=
  ⟨h.some.induce S⟩

/-- Every loopless digraph on a finite vertex type `V` is properly `(Nat.card V)`-colorable. -/
theorem properColorable_of_finite [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.ProperColorable (Nat.card V) := by
  have e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  exact ⟨ProperColoring.mk e fun {u v} huv ↦ e.injective.ne (hD.ne_of_adj huv)⟩

/-- Any proper coloring with a finite color type `α` yields `(Fintype.card α)`-colorability. -/
theorem ProperColoring.properColorable [Fintype α] {D : Digraph V} (c : D.ProperColoring α) :
    D.ProperColorable (Fintype.card α) :=
  ⟨c.compEmbedding (Fintype.equivFin α).toEmbedding⟩

/-- The extended-natural proper chromatic number of a digraph `D`, equal to `⊤` when `D` is
not finitely colorable (in particular whenever `D` has a self-loop). -/
noncomputable def properChromaticNumber (D : Digraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred D.ProperColorable, (n : ℕ∞)

/-- Definitional unfolding of `Digraph.properChromaticNumber`. -/
theorem properChromaticNumber_def (D : Digraph V) :
    D.properChromaticNumber = ⨅ n ∈ Set.ofPred D.ProperColorable, (n : ℕ∞) := by rfl

/-- Lower bound characterization for `Digraph.properChromaticNumber`. -/
theorem le_properChromaticNumber_iff {D : Digraph V} {k : ℕ∞} :
    k ≤ D.properChromaticNumber ↔ ∀ n : ℕ, D.ProperColorable n → k ≤ (n : ℕ∞) := by
  rw [properChromaticNumber_def]
  simp only [le_iInf_iff, Set.mem_ofPred_eq]

/-- A proper `n`-coloring bounds `D.properChromaticNumber` above by `n`. -/
theorem ProperColorable.properChromaticNumber_le {D : Digraph V} {n : ℕ}
    (h : D.ProperColorable n) : D.properChromaticNumber ≤ n := by
  rw [properChromaticNumber_def]
  exact iInf₂_le n h

/-- `D.properChromaticNumber` is finite if and only if `D` is finitely properly colorable. -/
theorem properChromaticNumber_ne_top_iff {D : Digraph V} :
    D.properChromaticNumber ≠ ⊤ ↔ ∃ n : ℕ, D.ProperColorable n := by
  rw [properChromaticNumber_def]
  simp only [ne_eq, iInf_eq_top, ENat.natCast_ne_top, imp_false, Set.mem_ofPred_eq, not_forall,
    not_not]

/-- `D.properChromaticNumber = ⊤` if and only if `D` admits no finite proper coloring. -/
theorem properChromaticNumber_eq_top_iff {D : Digraph V} :
    D.properChromaticNumber = ⊤ ↔ ∀ n : ℕ, ¬ D.ProperColorable n := by
  have h := (properChromaticNumber_ne_top_iff (D := D)).not
  push Not at h
  exact h

/-- Any digraph with a self-loop has proper chromatic number `⊤`. -/
theorem properChromaticNumber_eq_top_of_not_isLoopless {D : Digraph V} (h : ¬ D.IsLoopless) :
    D.properChromaticNumber = ⊤ :=
  properChromaticNumber_eq_top_iff.mpr fun _ hc ↦ h hc.isLoopless

/-- `D.properChromaticNumber ≤ n` holds if and only if `D` is properly `n`-colorable. -/
theorem properChromaticNumber_le_iff {D : Digraph V} {n : ℕ} :
    D.properChromaticNumber ≤ n ↔ D.ProperColorable n := by
  refine ⟨fun h ↦ ?_, ProperColorable.properChromaticNumber_le⟩
  have hne : D.properChromaticNumber ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨m, hm⟩ := properChromaticNumber_ne_top_iff.mp hne
  have hs : ((sInf {k : ℕ | D.ProperColorable k} : ℕ) : ℕ∞) = D.properChromaticNumber := by
    rw [ENat.natCast_sInf ⟨m, hm⟩, properChromaticNumber_def]
  rw [← hs, Nat.cast_le] at h
  exact (Nat.sInf_mem (⟨m, hm⟩ : {k : ℕ | D.ProperColorable k}.Nonempty)).mono h

/-- `D.properChromaticNumber = n + 1` holds if and only if `D` is `(n + 1)`-colorable and not
`n`-colorable. -/
theorem properChromaticNumber_eq_add_one_iff {D : Digraph V} {n : ℕ} :
    D.properChromaticNumber = n + 1 ↔ D.ProperColorable (n + 1) ∧ ¬ D.ProperColorable n := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top n), ← not_le,
    properChromaticNumber_le_iff, ← Nat.cast_add_one, properChromaticNumber_le_iff]

/-- If `D.properChromaticNumber ≠ ⊤`, it equals `sInf {n | D.ProperColorable n}`. -/
theorem properChromaticNumber_eq_sInf {D : Digraph V} (h : D.properChromaticNumber ≠ ⊤) :
    D.properChromaticNumber = (sInf {n : ℕ | D.ProperColorable n} : ℕ) := by
  obtain ⟨m, hm⟩ := properChromaticNumber_ne_top_iff.mp h
  rw [ENat.natCast_sInf ⟨m, hm⟩, properChromaticNumber_def]

/-- If `D.properChromaticNumber ≠ ⊤`, `D` is properly colorable with `toNat` colors. -/
theorem properColorable_properChromaticNumber_of_ne_top {D : Digraph V}
    (h : D.properChromaticNumber ≠ ⊤) : D.ProperColorable D.properChromaticNumber.toNat := by
  rw [← properChromaticNumber_le_iff, ENat.natCast_toNat h]

/-- `D.properChromaticNumber = 0` holds if and only if `V` is empty. -/
@[simp] theorem properChromaticNumber_eq_zero_iff {D : Digraph V} :
    D.properChromaticNumber = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, properChromaticNumber_le_iff, properColorable_zero_iff]

/-- Every digraph on an empty vertex type has proper chromatic number `0`. -/
@[simp] theorem properChromaticNumber_eq_zero_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.properChromaticNumber = 0 :=
  properChromaticNumber_eq_zero_iff.mpr inferInstance

/-- `D.properChromaticNumber = 1` holds if and only if `D = ⊥` and `V` is nonempty. -/
theorem properChromaticNumber_eq_one_iff {D : Digraph V} :
    D.properChromaticNumber = 1 ↔ D = ⊥ ∧ Nonempty V := by
  have h1 : (1 : ℕ∞) = ((0 : ℕ) : ℕ∞) + 1 := rfl
  rw [h1, properChromaticNumber_eq_add_one_iff, zero_add, properColorable_one_iff,
    properColorable_zero_iff, not_isEmpty_iff]

/-- Any directed arc in `D` forces `2 ≤ D.properChromaticNumber`. -/
theorem two_le_properChromaticNumber_of_adj {D : Digraph V} {u v : V} (hadj : D.Adj u v) :
    2 ≤ D.properChromaticNumber := by
  refine le_properChromaticNumber_iff.mpr fun m hm ↦ ?_
  norm_cast
  by_contra hlt
  have hm1 : m ≤ 1 := by omega
  have h1 : D.ProperColorable 1 := hm.mono hm1
  rw [properColorable_one_iff] at h1
  rw [h1] at hadj
  exact hadj

/-- `Digraph.properChromaticNumber` is monotone under spanning subdigraph inclusion. -/
@[gcongr, mono]
theorem properChromaticNumber_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.properChromaticNumber ≤ D₂.properChromaticNumber :=
  le_properChromaticNumber_iff.mpr fun _ hm ↦ (hm.mono_left h).properChromaticNumber_le

/-- A digraph homomorphism `D.Hom E` yields `D.properChromaticNumber ≤ E.properChromaticNumber`. -/
theorem properChromaticNumber_le_of_hom {D : Digraph V} {E : Digraph W} (f : D.Hom E) :
    D.properChromaticNumber ≤ E.properChromaticNumber :=
  le_properChromaticNumber_iff.mpr fun _ hm ↦ (hm.of_hom f).properChromaticNumber_le

/-- Digraph isomorphisms preserve `Digraph.properChromaticNumber`. -/
theorem Iso.properChromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.properChromaticNumber = E.properChromaticNumber :=
  le_antisymm (properChromaticNumber_le_of_hom φ.toRelEmbedding.toRelHom)
    (properChromaticNumber_le_of_hom φ.symm.toRelEmbedding.toRelHom)

/-- Induced subdigraphs have proper chromatic number at most that of the ambient digraph. -/
theorem properChromaticNumber_induce_le (D : Digraph V) (S : Set V) :
    (D.induce S).properChromaticNumber ≤ D.properChromaticNumber :=
  le_properChromaticNumber_iff.mpr fun _ hm ↦ (hm.induce S).properChromaticNumber_le

/-- Arc reversal preserves `Digraph.properChromaticNumber`. -/
@[simp] theorem properChromaticNumber_reverse (D : Digraph V) :
    D.reverse.properChromaticNumber = D.properChromaticNumber := by
  have hiff : ∀ n : ℕ, D.reverse.ProperColorable n ↔ D.ProperColorable n := fun n ↦
    ⟨fun ⟨c⟩ ↦ ⟨ProperColoring.mk c fun h ↦ (c.valid h).symm⟩,
     fun ⟨c⟩ ↦ ⟨ProperColoring.mk c fun h ↦ (c.valid h).symm⟩⟩
  refine le_antisymm (le_properChromaticNumber_iff.mpr fun m hm ↦ ?_)
    (le_properChromaticNumber_iff.mpr fun m hm ↦ ?_)
  · exact ((hiff m).mpr hm).properChromaticNumber_le
  · exact ((hiff m).mp hm).properChromaticNumber_le

end ProperColoring

end Digraph

namespace SimpleGraph

variable {V α : Type*}

/-- Canonical equivalence between proper colorings of `G.toDigraph` and `G.Coloring α`. -/
def properColoringEquivColoring (G : SimpleGraph V) (α : Type*) :
    G.toDigraph.ProperColoring α ≃ G.Coloring α where
  toFun c := SimpleGraph.Coloring.mk c fun h ↦ c.valid h
  invFun c := Digraph.ProperColoring.mk c fun h ↦ c.valid h
  left_inv c := by ext v; rfl
  right_inv c := by ext v; rfl

/-- Evaluation of `SimpleGraph.properColoringEquivColoring`. -/
@[simp] theorem properColoringEquivColoring_apply (G : SimpleGraph V) (α : Type*)
    (c : G.toDigraph.ProperColoring α) (v : V) :
    G.properColoringEquivColoring α c v = c v := by rfl

/-- Evaluation of `(SimpleGraph.properColoringEquivColoring).symm`. -/
@[simp] theorem properColoringEquivColoring_symm_apply (G : SimpleGraph V) (α : Type*)
    (c : G.Coloring α) (v : V) :
    (G.properColoringEquivColoring α).symm c v = c v := by rfl

/-- `G.toDigraph` is properly `n`-colorable if and only if `G` is `n`-colorable. -/
@[simp] theorem toDigraph_properColorable_iff (G : SimpleGraph V) (n : ℕ) :
    G.toDigraph.ProperColorable n ↔ G.Colorable n :=
  ⟨fun ⟨c⟩ ↦ ⟨G.properColoringEquivColoring (Fin n) c⟩,
   fun ⟨c⟩ ↦ ⟨(G.properColoringEquivColoring (Fin n)).symm c⟩⟩

/-- The proper chromatic number of `G.toDigraph` equals `G.chromaticNumber`. -/
@[simp] theorem toDigraph_properChromaticNumber (G : SimpleGraph V) :
    G.toDigraph.properChromaticNumber = G.chromaticNumber := by
  refine le_antisymm ?_ ?_
  · rw [G.chromaticNumber_eq_biInf]
    simp only [le_iInf_iff, Set.mem_ofPred_eq]
    intro n hn
    exact ((G.toDigraph_properColorable_iff n).mpr hn).properChromaticNumber_le
  · refine Digraph.le_properChromaticNumber_iff.mpr fun n hn ↦ ?_
    exact ((G.toDigraph_properColorable_iff n).mp hn).chromaticNumber_le

end SimpleGraph

namespace Digraph

section SimpleGraphBridge

variable {V : Type*}

/-- For a loopless digraph `D`, proper `n`-colorability coincides with `n`-colorability of the
underlying simple graph `D.toSimpleGraphInclusive`. -/
theorem IsLoopless.properColorable_iff_toSimpleGraphInclusive {D : Digraph V}
    (hD : D.IsLoopless) (n : ℕ) :
    D.ProperColorable n ↔ D.toSimpleGraphInclusive.Colorable n := by
  refine ⟨fun ⟨c⟩ ↦ ⟨SimpleGraph.Coloring.mk c fun {u v} huv ↦ ?_⟩,
    fun ⟨c⟩ ↦ ⟨ProperColoring.mk c fun {u v} huv ↦ ?_⟩⟩
  · rcases huv.2 with h | h
    · exact c.valid h
    · exact (c.valid h).symm
  · exact c.valid ⟨hD.ne_of_adj huv, Or.inl huv⟩

/-- For a loopless digraph `D`, `D.properChromaticNumber` equals the chromatic number of
`D.toSimpleGraphInclusive`. -/
theorem IsLoopless.properChromaticNumber_eq_toSimpleGraphInclusive {D : Digraph V}
    (hD : D.IsLoopless) :
    D.properChromaticNumber = D.toSimpleGraphInclusive.chromaticNumber := by
  refine le_antisymm ?_ ?_
  · rw [D.toSimpleGraphInclusive.chromaticNumber_eq_biInf]
    simp only [le_iInf_iff, Set.mem_ofPred_eq]
    intro n hn
    exact ((hD.properColorable_iff_toSimpleGraphInclusive n).mpr hn).properChromaticNumber_le
  · refine le_properChromaticNumber_iff.mpr fun n hn ↦ ?_
    exact ((hD.properColorable_iff_toSimpleGraphInclusive n).mp hn).chromaticNumber_le

end SimpleGraphBridge

section BoxProd

variable {V W : Type*}

/-- Left-coordinate adjacency in `D.boxProd E` when the second coordinate is fixed. -/
theorem boxProd_adj_left (D : Digraph V) (E : Digraph W) (hE : E.IsLoopless)
    (u₁ u₂ : V) (w : W) : (D.boxProd E).Adj (u₁, w) (u₂, w) ↔ D.Adj u₁ u₂ := by
  simp [hE.not_adj_self w]

/-- Right-coordinate adjacency in `D.boxProd E` when the first coordinate is fixed. -/
theorem boxProd_adj_right (D : Digraph V) (E : Digraph W) (hD : D.IsLoopless)
    (v : V) (w₁ w₂ : W) : (D.boxProd E).Adj (v, w₁) (v, w₂) ↔ E.Adj w₁ w₂ := by
  simp [hD.not_adj_self v]

/-- Canonical embedding of `D` into `D.boxProd E` at a fixed second coordinate `w : W`, valid
whenever `E` has no loop at `w`. -/
def boxProdLeft (D : Digraph V) (E : Digraph W) (w : W) (hw : ¬ E.Adj w w) :
    D.Embedding (D.boxProd E) where
  toFun v := (v, w)
  inj' _ _ h := (Prod.ext_iff.mp h).1
  map_rel_iff' := by
    intro u v
    change (D.boxProd E).Adj (u, w) (v, w) ↔ D.Adj u v
    simp [boxProd_adj, hw]

/-- Evaluation of `Digraph.boxProdLeft`. -/
@[simp] theorem boxProdLeft_apply (D : Digraph V) (E : Digraph W) (w : W)
    (hw : ¬ E.Adj w w) (v : V) : boxProdLeft D E w hw v = (v, w) := by rfl

/-- Canonical homomorphism from `D` into `D.boxProd E` at an arbitrary `w : W` (not requiring
looplessness of `E`). -/
def boxProdLeftHom (D : Digraph V) (E : Digraph W) (w : W) : D.Hom (D.boxProd E) where
  toFun v := (v, w)
  map_rel' hadj := (boxProd_adj D E _ _).mpr (Or.inl ⟨hadj, rfl⟩)

/-- Evaluation of `Digraph.boxProdLeftHom`. -/
@[simp] theorem boxProdLeftHom_apply (D : Digraph V) (E : Digraph W) (w : W) (v : V) :
    boxProdLeftHom D E w v = (v, w) := by rfl

/-- Canonical homomorphism from `E` into `D.boxProd E` at an arbitrary `v : V`. -/
def boxProdRightHom (D : Digraph V) (E : Digraph W) (v : V) : E.Hom (D.boxProd E) where
  toFun w := (v, w)
  map_rel' hadj := (boxProd_adj D E _ _).mpr (Or.inr ⟨rfl, hadj⟩)

/-- Evaluation of `Digraph.boxProdRightHom`. -/
@[simp] theorem boxProdRightHom_apply (D : Digraph V) (E : Digraph W) (v : V) (w : W) :
    boxProdRightHom D E v w = (v, w) := by rfl

/-- Canonical embedding of `E` into `D.boxProd E` at a fixed first coordinate `v : V`, valid
whenever `D` has no loop at `v`. -/
def boxProdRight (D : Digraph V) (E : Digraph W) (v : V) (hv : ¬ D.Adj v v) :
    E.Embedding (D.boxProd E) where
  toFun w := (v, w)
  inj' _ _ h := (Prod.ext_iff.mp h).2
  map_rel_iff' := by
    intro w₁ w₂
    change (D.boxProd E).Adj (v, w₁) (v, w₂) ↔ E.Adj w₁ w₂
    simp [boxProd_adj, hv]

/-- Evaluation of `Digraph.boxProdRight`. -/
@[simp] theorem boxProdRight_apply (D : Digraph V) (E : Digraph W) (v : V)
    (hv : ¬ D.Adj v v) (w : W) : boxProdRight D E v hv w = (v, w) := by rfl

/-- Proper colorability of `D.boxProd E` with `max n m` colors (Sabidussi's product coloring). -/
theorem ProperColorable.boxProd {D : Digraph V} {E : Digraph W} {n m : ℕ}
    (hD : D.ProperColorable n) (hE : E.ProperColorable m) :
    (D.boxProd E).ProperColorable (max n m) := by
  by_cases hV : IsEmpty V
  · have : IsEmpty (V × W) := inferInstance
    exact (ProperColorable.of_isEmpty (D.boxProd E) 0).mono (Nat.zero_le _)
  · by_cases hW : IsEmpty W
    · have : IsEmpty (V × W) := inferInstance
      exact (ProperColorable.of_isEmpty (D.boxProd E) 0).mono (Nat.zero_le _)
    · rw [not_isEmpty_iff] at hV hW
      obtain ⟨c₁⟩ := hD
      obtain ⟨c₂⟩ := hE
      have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0; exact not_isEmpty_iff.mpr hV (properColorable_zero_iff.mp ⟨c₁⟩)
      have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0; exact not_isEmpty_iff.mpr hW (properColorable_zero_iff.mp ⟨c₂⟩)
      let k := max n m
      have hk : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le hn (le_max_left n m))⟩
      refine ⟨ProperColoring.mk
        (fun p : V × W ↦
          Fin.castLE (le_max_left n m) (c₁ p.1) + Fin.castLE (le_max_right n m) (c₂ p.2))
        fun {p q} hpq ↦ ?_⟩
      rcases hpq with ⟨hadj, h2⟩ | ⟨h1, hadj⟩
      · rw [h2]
        intro h
        have hne : c₁ p.1 ≠ c₁ q.1 := c₁.valid hadj
        apply hne
        exact Fin.castLE_injective (le_max_left n m) (add_right_cancel h)
      · rw [h1]
        intro h
        have hne : c₂ p.2 ≠ c₂ q.2 := c₂.valid hadj
        apply hne
        exact Fin.castLE_injective (le_max_right n m) (add_left_cancel h)

/-- **Sabidussi's product theorem** for digraphs: for nonempty vertex types `V` and `W`,
`(D.boxProd E).properChromaticNumber = max D.properChromaticNumber E.properChromaticNumber`. -/
theorem properChromaticNumber_boxProd [Nonempty V] [Nonempty W]
    (D : Digraph V) (E : Digraph W) :
    (D.boxProd E).properChromaticNumber = max D.properChromaticNumber E.properChromaticNumber := by
  refine le_antisymm ?_ ?_
  · by_cases htop : D.properChromaticNumber = ⊤ ∨ E.properChromaticNumber = ⊤
    · rcases htop with h | h <;> simp [h]
    · push Not at htop
      obtain ⟨n, hn⟩ := properChromaticNumber_ne_top_iff.mp htop.1
      obtain ⟨m, hm⟩ := properChromaticNumber_ne_top_iff.mp htop.2
      have hcD := properColorable_properChromaticNumber_of_ne_top htop.1
      have hcE := properColorable_properChromaticNumber_of_ne_top htop.2
      have hbox := hcD.boxProd hcE
      calc
        (D.boxProd E).properChromaticNumber
          ≤ (max D.properChromaticNumber.toNat E.properChromaticNumber.toNat : ℕ) :=
            hbox.properChromaticNumber_le
        _ = max (D.properChromaticNumber.toNat : ℕ∞) (E.properChromaticNumber.toNat : ℕ∞) :=
            (Nat.mono_cast (α := ℕ∞)).map_max
        _ = max D.properChromaticNumber E.properChromaticNumber := by
            rw [ENat.natCast_toNat htop.1, ENat.natCast_toNat htop.2]
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨w⟩ := ‹Nonempty W›
    exact max_le (properChromaticNumber_le_of_hom (boxProdLeftHom D E w))
      (properChromaticNumber_le_of_hom (boxProdRightHom D E v))

end BoxProd

section DeBruijnErdos

variable {V : Type*}

/-- **De Bruijn–Erdős compactness theorem** for digraph proper colorability: a digraph `D` on an
arbitrary vertex type `V` is properly `k`-colorable whenever every finite induced subdigraph
`D.induce (S : Set V)` is properly `k`-colorable. -/
theorem properColorable_of_forall_finite_induce {D : Digraph V} {k : ℕ}
    (h : ∀ S : Finset V, (D.induce (S : Set V)).ProperColorable k) : D.ProperColorable k := by
  classical
  let g : (S : Finset V) → (x : S) → Fin k := fun S x ↦ (h S).some ⟨x.val, x.property⟩
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin k) g
  refine ⟨ProperColoring.mk χ fun {u v} hadj ↦ ?_⟩
  let S : Finset V := {u, v}
  obtain ⟨T, hST, hagree⟩ := hχ S
  have huS : u ∈ S := Finset.mem_insert_self u {v}
  have hvS : v ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hu := hagree ⟨u, huS⟩
  have hv := hagree ⟨v, hvS⟩
  rw [hu, hv]
  exact (h T).some.valid (u := ⟨u, hST huS⟩) (v := ⟨v, hST hvS⟩) (induce_adj.mpr hadj)

/-- A digraph `D` is properly `k`-colorable if and only if every finite induced subdigraph is
properly `k`-colorable. -/
theorem properColorable_iff_forall_finite_induce {D : Digraph V} {k : ℕ} :
    D.ProperColorable k ↔ ∀ S : Finset V, (D.induce (S : Set V)).ProperColorable k :=
  ⟨fun h S ↦ h.induce S, properColorable_of_forall_finite_induce⟩

/-- The proper chromatic number of an arbitrary digraph equals the supremum of the proper
chromatic numbers of its finite induced subdigraphs. -/
theorem properChromaticNumber_eq_iSup_finite_induce (D : Digraph V) :
    D.properChromaticNumber = ⨆ S : Finset V, (D.induce (S : Set V)).properChromaticNumber := by
  refine le_antisymm ?_ (iSup_le fun S ↦ D.properChromaticNumber_induce_le S)
  by_cases htop : ⨆ S : Finset V, (D.induce (S : Set V)).properChromaticNumber = ⊤
  · simp [htop]
  · let m : ℕ := (⨆ S : Finset V, (D.induce (S : Set V)).properChromaticNumber).toNat
    have hm_coe : (m : ℕ∞) = ⨆ S : Finset V, (D.induce (S : Set V)).properChromaticNumber :=
      ENat.natCast_toNat htop
    have hfin : ∀ S : Finset V, (D.induce (S : Set V)).ProperColorable m := fun S ↦ by
      rw [← properChromaticNumber_le_iff, hm_coe]
      exact le_iSup (fun T : Finset V ↦ (D.induce (T : Set V)).properChromaticNumber) S
    rw [← hm_coe, properChromaticNumber_le_iff]
    exact properColorable_of_forall_finite_induce hfin

/-- When `D` has finite proper chromatic number, some finite induced subdigraph achieves the exact
same proper chromatic number. -/
theorem exists_finite_induce_properChromaticNumber_eq {D : Digraph V}
    (h : D.properChromaticNumber ≠ ⊤) :
    ∃ S : Finset V, D.properChromaticNumber = (D.induce (S : Set V)).properChromaticNumber := by
  let m : ℕ := D.properChromaticNumber.toNat
  have hm : D.properChromaticNumber = m := (ENat.natCast_toNat h).symm
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hz : D.properChromaticNumber = 0 := by simpa [hm0] using hm
    have hempty : IsEmpty V := properChromaticNumber_eq_zero_iff.mp hz
    refine ⟨∅, ?_⟩
    rw [hz, eq_comm, properChromaticNumber_eq_zero_iff]
    exact ⟨fun x ↦ hempty.false x.val⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hmpos)
    have hm' : D.properChromaticNumber = (k : ℕ∞) + 1 := by
      rw [hm, hk]; norm_cast
    have hnot : ¬ D.ProperColorable k := (properChromaticNumber_eq_add_one_iff.mp hm').2
    have hnot' : ∃ S : Finset V, ¬ (D.induce (S : Set V)).ProperColorable k := by
      by_contra hfor
      push Not at hfor
      exact hnot (properColorable_of_forall_finite_induce hfor)
    obtain ⟨S, hS⟩ := hnot'
    refine ⟨S, le_antisymm ?_ (D.properChromaticNumber_induce_le S)⟩
    have hlt : (k : ℕ∞) < (D.induce (S : Set V)).properChromaticNumber := by
      by_contra hle
      exact hS (properChromaticNumber_le_iff.mp (not_lt.mp hle))
    have hk1 : (k : ℕ∞) + 1 ≤ (D.induce (S : Set V)).properChromaticNumber :=
      (ENat.add_one_le_iff (ENat.natCast_ne_top k)).mpr hlt
    rwa [hm']

end DeBruijnErdos

end Digraph

namespace SimpleGraph

variable {V W : Type*}

/-- A Cartesian product `G.boxProd H` of `n`-colorable and `m`-colorable simple graphs is
`(max n m)`-colorable. -/
theorem colorable_boxProd {G : SimpleGraph V} {H : SimpleGraph W} {n m : ℕ}
    (hG : G.Colorable n) (hH : H.Colorable m) : (G.boxProd H).Colorable (max n m) := by
  rw [← SimpleGraph.toDigraph_properColorable_iff, SimpleGraph.toDigraph_boxProd]
  exact Digraph.ProperColorable.boxProd ((G.toDigraph_properColorable_iff n).mpr hG)
    ((H.toDigraph_properColorable_iff m).mpr hH)

/-- **Sabidussi's product theorem** for simple graphs: for nonempty vertex types `V` and `W`,
`(G.boxProd H).chromaticNumber = max G.chromaticNumber H.chromaticNumber`. -/
theorem chromaticNumber_boxProd [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.boxProd H).chromaticNumber = max G.chromaticNumber H.chromaticNumber := by
  rw [← G.toDigraph_properChromaticNumber, ← H.toDigraph_properChromaticNumber,
    ← (G.boxProd H).toDigraph_properChromaticNumber, SimpleGraph.toDigraph_boxProd,
    Digraph.properChromaticNumber_boxProd]

end SimpleGraph

namespace Digraph

section Witnesses

/-- Concrete finite witnesses for `Digraph.properChromaticNumber`: a single-vertex looped digraph
has proper chromatic number `⊤`, a `3`-vertex edgeless digraph has proper chromatic number `1`, and
the box product `K₃ □ K₂` has proper chromatic number `3`. -/
theorem exists_properChromaticNumber_witnesses :
    (⊤ : Digraph Unit).properChromaticNumber = ⊤ ∧
      (⊥ : Digraph (Fin 3)).properChromaticNumber = 1 ∧
      ((SimpleGraph.completeGraph (Fin 3)).boxProd
        (SimpleGraph.completeGraph (Fin 2))).chromaticNumber = 3 := by
  refine ⟨properChromaticNumber_eq_top_of_not_isLoopless (fun h ↦ h () trivial),
    properChromaticNumber_eq_one_iff.mpr ⟨rfl, ⟨0⟩⟩, ?_⟩
  rw [SimpleGraph.chromaticNumber_boxProd, SimpleGraph.chromaticNumber_top,
    SimpleGraph.chromaticNumber_top]
  norm_num

end Witnesses

end Digraph
