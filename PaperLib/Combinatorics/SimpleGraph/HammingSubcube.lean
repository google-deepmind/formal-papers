module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Set.Card

/-!
# Subcubes of Hamming Graphs: Face Order, Dimension, Distance, and Bootstrap Closure

This module develops subcubes of the $q$-ary Hamming graph `SimpleGraph.hammingGraph ι α` over an
arbitrary coordinate index type `ι` and alphabet `α` (without finiteness or decidability
assumptions for the carrier and order structure). A nonempty subcube is represented by a partial
assignment `coeff : ι → Option α`, where `none` denotes a free coordinate `*` and `some a` fixes
coordinate `i` to `a`.

## Main declarations

- `SimpleGraph.HammingSubcube`, `SimpleGraph.HammingSubcube.vertex`,
  `SimpleGraph.HammingSubcube.verts`, `SimpleGraph.HammingSubcube.vertFinset`:
  subcube carrier with `DFunLike`, `PartialOrder`, `OrderTop`, and `SemilatticeSup`, together with
  vertex subcubes and vertex subsets.
- `SimpleGraph.HammingSubcube.freeSet`, `SimpleGraph.HammingSubcube.freeFinset`,
  `SimpleGraph.HammingSubcube.dim`, `SimpleGraph.HammingSubcube.card_vertFinset`:
  free coordinate sets, combinatorial dimension, and exact vertex cardinality
  `|V(c)| = |α| ^ c.dim`.
- `SimpleGraph.HammingSubcube.coordDist`, `SimpleGraph.HammingSubcube.subcubeDist`,
  `SimpleGraph.HammingSubcube.dim_sup_add_card_commonFree`,
  `SimpleGraph.HammingSubcube.subcubeDist_le_hammingDist`,
  `SimpleGraph.HammingSubcube.exists_mem_verts_hammingDist_eq_subcubeDist`:
  coordinatewise and total Hamming distance between subcubes, the exact dimension--distance join
  identity, and Hamming distance realization.
- `SimpleGraph.HammingSubcube.congr`, `SimpleGraph.HammingSubcube.vertEmbedding`,
  `SimpleGraph.HammingSubcube.neighborBootstrapStep_two_vertFinset`,
  `SimpleGraph.HammingSubcube.not_isNeighborPercolating_vertFinset`:
  order isomorphisms induced by coordinate and alphabet bijections, induced subgraph embeddings
  from `hammingGraph c.freeFinset α` into `hammingGraph ι α`, and `r`-neighbor bootstrap
  closedness of subcubes for `r ≥ 2`.

## References

* Fengxing Zhu, *Maximum Percolation Time on the q-ary Hypercube*, arXiv:2503.00990 (2025)
  (source licensed under CC BY 4.0).
-/

namespace SimpleGraph

/-- A nonempty subcube of the Hamming cube `ι → α`, represented by its coordinate assignment
`coeff : ι → Option α` in which `none` marks a free coordinate `*` and `some a` fixes
coordinate `i` to `a`. -/
public structure HammingSubcube (ι α : Type*) where
  /-- Coordinate assignment: `none` denotes a free coordinate `*`, `some a` fixes coordinate `i`
  to `a`. -/
  coeff : ι → Option α

public section

open Finset

namespace HammingSubcube

section Carrier
variable {ι α : Type*}

/-- Coercion of a Hamming subcube to its coordinate assignment `ι → Option α`. -/
instance instDFunLike : DFunLike (HammingSubcube ι α) ι (fun _ ↦ Option α) where
  coe := HammingSubcube.coeff
  coe_injective := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- Evaluating a coerced `HammingSubcube` constructed from `f` recovers `f`. -/
@[simp, grind =]
lemma coe_mk (f : ι → Option α) : ⇑(⟨f⟩ : HammingSubcube ι α) = f := by rfl

/-- The `coeff` projection coincides with the `DFunLike` coercion. -/
lemma coeff_eq_coe (c : HammingSubcube ι α) : c.coeff = ⇑c := by rfl

/-- Two Hamming subcubes are equal if they agree at every coordinate. -/
@[ext (iff := false)]
theorem ext {c₁ c₂ : HammingSubcube ι α} (h : ∀ i, c₁ i = c₂ i) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

/-- Two Hamming subcubes are equal if and only if they agree at every coordinate. -/
theorem ext_iff {c₁ c₂ : HammingSubcube ι α} : c₁ = c₂ ↔ ∀ i, c₁ i = c₂ i :=
  ⟨fun h _ ↦ h ▸ rfl, ext⟩

/-- Canonical equivalence between `HammingSubcube ι α` and coordinate assignments
`ι → Option α`. -/
def equivPiOption : HammingSubcube ι α ≃ (ι → Option α) where
  toFun c := ⇑c
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `equivPiOption` to `c` returns its coordinate function `⇑c`. -/
@[simp, grind =]
lemma equivPiOption_apply (c : HammingSubcube ι α) : equivPiOption c = ⇑c := by rfl

/-- Applying `equivPiOption.symm` to `f` wraps `f` into `⟨f⟩`. -/
@[simp, grind =]
lemma equivPiOption_symm_apply (f : ι → Option α) : equivPiOption.symm f = ⟨f⟩ := by rfl

/-- Equality of Hamming subcubes over a finite index type and decidable alphabet is decidable. -/
instance instDecidableEq [Fintype ι] [DecidableEq α] : DecidableEq (HammingSubcube ι α) :=
  Equiv.decidableEq equivPiOption

/-- The type of Hamming subcubes over finite `ι` and `α` is finite. -/
noncomputable instance instFintype [Fintype ι] [Fintype α] : Fintype (HammingSubcube ι α) :=
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  Fintype.ofEquiv (ι → Option α) equivPiOption.symm

/-- Default Hamming subcube on `ι` and `α`, given by the full cube with all coordinates free. -/
instance instInhabited : Inhabited (HammingSubcube ι α) := ⟨⟨fun _ ↦ none⟩⟩

/-- Over nonempty `ι` and `α`, `HammingSubcube ι α` has at least two distinct elements. -/
instance instNontrivial [Nonempty ι] [Nonempty α] : Nontrivial (HammingSubcube ι α) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨a₀⟩ := ‹Nonempty α›
  refine ⟨⟨⟨fun _ ↦ none⟩, ⟨fun _ ↦ some a₀⟩, fun h ↦ ?_⟩⟩
  have hi := congrArg (fun c : HammingSubcube ι α ↦ c i₀) h
  simp at hi

/-- The `0`-dimensional Hamming subcube concentrated at a single vertex `x : ι → α`. -/
def vertex (x : ι → α) : HammingSubcube ι α := ⟨fun i ↦ some (x i)⟩

/-- Definitional expansion of `HammingSubcube.vertex`. -/
lemma vertex_def (x : ι → α) : vertex x = ⟨fun i ↦ some (x i)⟩ := by rfl

/-- At coordinate `i`, `vertex x` fixes the coordinate to `some (x i)`. -/
@[simp, grind =]
lemma vertex_apply (x : ι → α) (i : ι) : vertex x i = some (x i) := by rfl

/-- Sending a vertex `x : ι → α` to `vertex x` is injective. -/
theorem vertex_injective : Function.Injective (@vertex ι α) := by
  intro x y h
  ext i
  exact Option.some_injective α (congrArg (fun c : HammingSubcube ι α ↦ c i) h)

/-- Two vertex subcubes `vertex x` and `vertex y` are equal if and only if `x = y`. -/
@[simp]
theorem vertex_inj {x y : ι → α} : vertex x = vertex y ↔ x = y := vertex_injective.eq_iff

end Carrier

section OrderAndVerts
variable {ι α : Type*}

/-- The set of Hamming cube vertices `x : ι → α` belonging to a subcube `c`. -/
def verts (c : HammingSubcube ι α) : Set (ι → α) :=
  {x | ∀ i a, c i = some a → x i = a}

/-- Definitional expansion of `HammingSubcube.verts`. -/
lemma verts_def (c : HammingSubcube ι α) : c.verts = {x | ∀ i a, c i = some a → x i = a} := by rfl

/-- Membership characterization for `HammingSubcube.verts`. -/
@[simp, grind =]
lemma mem_verts_iff {c : HammingSubcube ι α} {x : ι → α} :
    x ∈ c.verts ↔ ∀ i a, c i = some a → x i = a := by rfl

/-- Over any nonempty alphabet `α`, every `HammingSubcube ι α` has a nonempty vertex set. -/
theorem verts_nonempty [Nonempty α] (c : HammingSubcube ι α) : c.verts.Nonempty :=
  ⟨fun i ↦ (c i).getD (Classical.arbitrary α), fun _ _ hi ↦ by simp [hi]⟩

/-- The vertex set of `vertex x` is the singleton `{x}`. -/
@[simp]
theorem verts_vertex (x : ι → α) : (vertex x).verts = {x} := by ext y; simp [funext_iff]

/-- The finite set of vertices `x : ι → α` belonging to `c` over finite `ι` and `α`. -/
noncomputable def vertFinset [Fintype ι] [Fintype α] (c : HammingSubcube ι α) :
    Finset (ι → α) := by
  classical exact Finset.univ.filter (· ∈ c.verts)

/-- Definitional expansion of `HammingSubcube.vertFinset`. -/
theorem vertFinset_def [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (c : HammingSubcube ι α) :
    c.vertFinset = Finset.univ.filter (fun x : ι → α ↦ ∀ i a, c i = some a → x i = a) := by
  classical ext x; simp [vertFinset]

/-- Membership characterization for `HammingSubcube.vertFinset`. -/
@[simp, grind =]
theorem mem_vertFinset_iff [Fintype ι] [Fintype α] {c : HammingSubcube ι α} {x : ι → α} :
    x ∈ c.vertFinset ↔ x ∈ c.verts := by
  classical simp [vertFinset]

/-- Coercing `c.vertFinset` to `Set (ι → α)` recovers `c.verts`. -/
@[simp]
theorem coe_vertFinset [Fintype ι] [Fintype α] (c : HammingSubcube ι α) :
    (c.vertFinset : Set (ι → α)) = c.verts := by ext x; simp

/-- Face inclusion order on `HammingSubcube ι α`: `c₁ ≤ c₂` iff every coordinate fixed in `c₂` is
fixed to the same value in `c₁`. -/
instance instPartialOrder : PartialOrder (HammingSubcube ι α) where
  le c₁ c₂ := ∀ i a, c₂ i = some a → c₁ i = some a
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ i a h₃ := h₁₂ i a (h₂₃ i a h₃)
  le_antisymm c₁ c₂ h₁₂ h₂₁ := ext fun i ↦ by
    cases hc₁ : c₁ i with
    | none =>
      cases hc₂ : c₂ i with
      | none => rfl
      | some a => exact hc₁.symm.trans (h₁₂ i a hc₂)
    | some a => exact (h₂₁ i a hc₁).symm

/-- Definitional expansion of face inclusion `≤` on `HammingSubcube ι α`. -/
lemma le_def {c₁ c₂ : HammingSubcube ι α} :
    (c₁ ≤ c₂) = (∀ i a, c₂ i = some a → c₁ i = some a) := by rfl

/-- Characterization of face inclusion `c₁ ≤ c₂` in terms of fixed coordinates. -/
lemma le_iff {c₁ c₂ : HammingSubcube ι α} :
    c₁ ≤ c₂ ↔ ∀ i a, c₂ i = some a → c₁ i = some a := by rfl

/-- Coordinatewise characterization of face inclusion: `c₁ ≤ c₂` iff at every coordinate either
`c₁ i = c₂ i` or `c₂ i = none`. -/
theorem le_iff_forall_eq_or_eq_none {c₁ c₂ : HammingSubcube ι α} :
    c₁ ≤ c₂ ↔ ∀ i, c₁ i = c₂ i ∨ c₂ i = none := by
  rw [le_iff]; refine forall_congr' fun i ↦ ?_; cases c₂ i <;> simp

/-- The top subcube `⊤` is the ambient Hamming cube with all coordinates free (`none`). -/
instance instOrderTop : OrderTop (HammingSubcube ι α) where
  top := ⟨fun _ ↦ none⟩
  le_top _ _ _ h := nomatch h

/-- Definitional expansion of `⊤ : HammingSubcube ι α`. -/
lemma top_def : (⊤ : HammingSubcube ι α) = ⟨fun _ ↦ none⟩ := by rfl

/-- Every coordinate of `⊤ : HammingSubcube ι α` is free (`none`). -/
@[simp, grind =]
lemma top_apply (i : ι) : (⊤ : HammingSubcube ι α) i = none := by rfl

/-- The vertex set of `⊤ : HammingSubcube ι α` is `Set.univ`. -/
@[simp]
theorem verts_top : (⊤ : HammingSubcube ι α).verts = Set.univ := by ext x; simp

/-- The finite vertex set of `⊤ : HammingSubcube ι α` is `Finset.univ`. -/
@[simp]
theorem vertFinset_top [Fintype ι] [DecidableEq ι] [Fintype α] :
    (⊤ : HammingSubcube ι α).vertFinset = Finset.univ := by ext x; simp

/-- Face inclusion implies inclusion of underlying vertex sets. -/
theorem verts_subset_verts_of_le {c₁ c₂ : HammingSubcube ι α} (h : c₁ ≤ c₂) :
    c₁.verts ⊆ c₂.verts :=
  fun _ hx i a hc₂ ↦ hx i a (h i a hc₂)

/-- Over a nontrivial alphabet `α`, face inclusion coincides with inclusion of vertex sets. -/
theorem le_iff_verts_subset [Nontrivial α] {c₁ c₂ : HammingSubcube ι α} :
    c₁ ≤ c₂ ↔ c₁.verts ⊆ c₂.verts := by
  refine ⟨verts_subset_verts_of_le, fun h i a hc₂ ↦ ?_⟩
  obtain ⟨b, hba⟩ := exists_ne a
  let x : ι → α := fun j ↦ (c₁ j).getD b
  have hx : x ∈ c₁.verts := fun j a' hj ↦ by simp [x, hj]
  have hxa : x i = a := h hx i a hc₂
  cases hc₁ : c₁ i with
  | none => simp only [x, hc₁, Option.getD_none] at hxa; exact (hba hxa).elim
  | some a' => simp only [x, hc₁, Option.getD_some] at hxa; rw [hxa]

/-- Over a nontrivial alphabet `α`, a Hamming subcube is uniquely determined by its vertex set. -/
theorem verts_injective [Nontrivial α] : Function.Injective (@verts ι α) :=
  fun _ _ h ↦ le_antisymm
    (le_iff_verts_subset.mpr h.subset) (le_iff_verts_subset.mpr h.symm.subset)

/-- `vertex x` is a face of `c` if and only if `x ∈ c.verts`. -/
@[simp, grind =]
theorem vertex_le_iff {x : ι → α} {c : HammingSubcube ι α} : vertex x ≤ c ↔ x ∈ c.verts :=
  ⟨fun h i a hc ↦ Option.some.inj ((vertex_apply x i).symm.trans (h i a hc)),
    fun h i a hc ↦ (vertex_apply x i).trans (congrArg some (h i a hc))⟩

/-- The only subcube face of `vertex x` is `vertex x` itself. -/
@[simp]
theorem le_vertex_iff {c : HammingSubcube ι α} {x : ι → α} : c ≤ vertex x ↔ c = vertex x :=
  ⟨fun h ↦ ext fun i ↦ h i (x i) rfl, fun h ↦ h ▸ le_rfl⟩

/-- Pointwise cubical join on `HammingSubcube ι α`: `(c₁ ⊔ c₂) i` retains a fixed value when
`c₁ i = c₂ i` and frees coordinate `i` (`none`) whenever `c₁` and `c₂` disagree. -/
noncomputable instance instSemilatticeSup : SemilatticeSup (HammingSubcube ι α) where
  sup c₁ c₂ := ⟨fun i ↦ @ite _ (c₁ i = c₂ i) (Classical.propDecidable _) (c₁ i) none⟩
  le_sup_left c₁ c₂ i a h := by
    change @ite _ (c₁ i = c₂ i) (Classical.propDecidable _) (c₁ i) none = some a at h
    split_ifs at h; exact h
  le_sup_right c₁ c₂ i a h := by
    change @ite _ (c₁ i = c₂ i) (Classical.propDecidable _) (c₁ i) none = some a at h
    split_ifs at h with heq; exact heq.symm.trans h
  sup_le c₁ c₂ c₃ h₁₃ h₂₃ i a h₃ := by
    change @ite _ (c₁ i = c₂ i) (Classical.propDecidable _) (c₁ i) none = some a
    rw [h₁₃ i a h₃, h₂₃ i a h₃]
    exact (@ite_eq_left_iff (Option α) (some a = some a) (Classical.propDecidable _)
      (some a) none).mpr fun hne ↦ (hne rfl).elim

/-- Definitional expansion of the join `c₁ ⊔ c₂` on `HammingSubcube ι α`. -/
lemma sup_def (c₁ c₂ : HammingSubcube ι α) :
    c₁ ⊔ c₂ = ⟨fun i ↦ @ite _ (c₁ i = c₂ i) (Classical.propDecidable _) (c₁ i) none⟩ := by rfl

/-- Coordinatewise formula for the join `c₁ ⊔ c₂`. -/
@[simp]
theorem sup_apply [DecidableEq α] (c₁ c₂ : HammingSubcube ι α) (i : ι) :
    (c₁ ⊔ c₂) i = if c₁ i = c₂ i then c₁ i else none := by
  change @ite _ (c₁ i = c₂ i) (Classical.propDecidable _) (c₁ i) none =
    if c₁ i = c₂ i then c₁ i else none
  by_cases h : c₁ i = c₂ i <;> simp [h]

/-- When `c₁` and `c₂` agree at coordinate `i`, their join retains that coordinate value. -/
theorem sup_apply_of_eq {c₁ c₂ : HammingSubcube ι α} {i : ι} (h : c₁ i = c₂ i) :
    (c₁ ⊔ c₂) i = c₁ i := by
  change @ite _ (c₁ i = c₂ i) (Classical.propDecidable _) (c₁ i) none = c₁ i
  exact (@ite_eq_left_iff (Option α) (c₁ i = c₂ i) (Classical.propDecidable _)
    (c₁ i) none).mpr fun hne ↦ (hne h).elim

/-- When `c₁` and `c₂` disagree at coordinate `i`, their join frees coordinate `i` (`none`). -/
theorem sup_apply_of_ne {c₁ c₂ : HammingSubcube ι α} {i : ι} (h : c₁ i ≠ c₂ i) :
    (c₁ ⊔ c₂) i = none := by
  change @ite _ (c₁ i = c₂ i) (Classical.propDecidable _) (c₁ i) none = none
  exact (@ite_eq_right_iff (Option α) (c₁ i = c₂ i) (Classical.propDecidable _)
    (c₁ i) none).mpr fun heq ↦ (h heq).elim

/-- The vertex set of `c₁` is contained in the vertex set of `c₁ ⊔ c₂`. -/
theorem verts_subset_verts_sup_left (c₁ c₂ : HammingSubcube ι α) :
    c₁.verts ⊆ (c₁ ⊔ c₂).verts := verts_subset_verts_of_le le_sup_left

/-- The vertex set of `c₂` is contained in the vertex set of `c₁ ⊔ c₂`. -/
theorem verts_subset_verts_sup_right (c₁ c₂ : HammingSubcube ι α) :
    c₂.verts ⊆ (c₁ ⊔ c₂).verts := verts_subset_verts_of_le le_sup_right

/-- The union of `c₁.verts` and `c₂.verts` is contained in `(c₁ ⊔ c₂).verts`. -/
theorem verts_union_subset_verts_sup (c₁ c₂ : HammingSubcube ι α) :
    c₁.verts ∪ c₂.verts ⊆ (c₁ ⊔ c₂).verts :=
  Set.union_subset (verts_subset_verts_sup_left c₁ c₂) (verts_subset_verts_sup_right c₁ c₂)

end OrderAndVerts

section DimensionAndDistance
variable {ι α : Type*}

/-- The set of free coordinates `{i | c i = none}` of a Hamming subcube `c`. -/
def freeSet (c : HammingSubcube ι α) : Set ι := {i | c i = none}

/-- Definitional expansion of `HammingSubcube.freeSet`. -/
lemma freeSet_def (c : HammingSubcube ι α) : c.freeSet = {i | c i = none} := by rfl

/-- Membership characterization for `HammingSubcube.freeSet`. -/
@[simp, grind =]
lemma mem_freeSet_iff {c : HammingSubcube ι α} {i : ι} : i ∈ c.freeSet ↔ c i = none := by rfl

/-- A vertex subcube `vertex x` has no free coordinates. -/
@[simp] theorem freeSet_vertex (x : ι → α) : (vertex x).freeSet = ∅ := by ext i; simp

/-- All coordinates are free in `⊤ : HammingSubcube ι α`. -/
@[simp] theorem freeSet_top : (⊤ : HammingSubcube ι α).freeSet = Set.univ := by ext i; simp

/-- Larger subcubes have larger sets of free coordinates. -/
theorem freeSet_mono {c₁ c₂ : HammingSubcube ι α} (h : c₁ ≤ c₂) : c₁.freeSet ⊆ c₂.freeSet := by
  intro i hi; rw [mem_freeSet_iff] at hi ⊢
  cases hc₂ : c₂ i with
  | none => rfl
  | some a => exact (Option.some_ne_none a ((h i a hc₂).symm.trans hi)).elim

/-- The finite set of free coordinates of a Hamming subcube `c` over `[Fintype ι]`. -/
def freeFinset [Fintype ι] (c : HammingSubcube ι α) : Finset ι :=
  Finset.univ.filter fun i ↦ (c i).isNone

/-- Definitional expansion of `HammingSubcube.freeFinset`. -/
lemma freeFinset_def [Fintype ι] (c : HammingSubcube ι α) :
    c.freeFinset = Finset.univ.filter fun i ↦ (c i).isNone := by rfl

/-- Membership characterization for `HammingSubcube.freeFinset`. -/
@[simp, grind =]
theorem mem_freeFinset_iff [Fintype ι] {c : HammingSubcube ι α} {i : ι} :
    i ∈ c.freeFinset ↔ c i = none := by simp [freeFinset, Option.isNone_iff_eq_none]

/-- Coercing `c.freeFinset` to `Set ι` recovers `c.freeSet`. -/
@[simp]
theorem coe_freeFinset [Fintype ι] (c : HammingSubcube ι α) :
    (c.freeFinset : Set ι) = c.freeSet := by ext i; simp

/-- A vertex subcube `vertex x` has empty `freeFinset`. -/
@[simp] theorem freeFinset_vertex [Fintype ι] (x : ι → α) : (vertex x).freeFinset = ∅ := by
  ext i; simp

/-- All coordinates lie in `(⊤ : HammingSubcube ι α).freeFinset`. -/
@[simp] theorem freeFinset_top [Fintype ι] :
    (⊤ : HammingSubcube ι α).freeFinset = Finset.univ := by ext i; simp

/-- Larger subcubes have larger finite sets of free coordinates. -/
theorem freeFinset_mono [Fintype ι] {c₁ c₂ : HammingSubcube ι α} (h : c₁ ≤ c₂) :
    c₁.freeFinset ⊆ c₂.freeFinset := by
  intro i hi; rw [mem_freeFinset_iff] at hi ⊢; exact freeSet_mono h hi

/-- Combinatorial dimension of a Hamming subcube `c`, defined as `c.freeSet.ncard`. -/
noncomputable def dim (c : HammingSubcube ι α) : ℕ := c.freeSet.ncard

/-- Definitional expansion of `HammingSubcube.dim`. -/
lemma dim_def (c : HammingSubcube ι α) : c.dim = c.freeSet.ncard := by rfl

/-- Over `[Fintype ι]`, `c.dim` equals `c.freeFinset.card`. -/
theorem dim_eq_card_freeFinset [Fintype ι] (c : HammingSubcube ι α) :
    c.dim = c.freeFinset.card := by rw [dim_def, ← coe_freeFinset, Set.ncard_coe_finset]

/-- Every vertex subcube has dimension `0`. -/
@[simp] theorem dim_vertex (x : ι → α) : (vertex x).dim = 0 := by simp [dim_def]

/-- Over `[Fintype ι]`, the ambient cube `⊤` has dimension `Fintype.card ι`. -/
@[simp]
theorem dim_top [Fintype ι] : (⊤ : HammingSubcube ι α).dim = Fintype.card ι := by
  rw [dim_eq_card_freeFinset, freeFinset_top, Finset.card_univ]

/-- Dimension is monotone along face inclusion when `ι` is finite. -/
theorem dim_mono [Finite ι] {c₁ c₂ : HammingSubcube ι α} (h : c₁ ≤ c₂) : c₁.dim ≤ c₂.dim :=
  Set.ncard_le_ncard (freeSet_mono h) (Set.toFinite c₂.freeSet)

private def extendFree [Fintype ι] (c : HammingSubcube ι α)
    (v : c.freeFinset → α) (i : ι) : α :=
  if h : (c i).isSome then (c i).get h
  else v ⟨i, mem_freeFinset_iff.mpr (Option.not_isSome_iff_eq_none.mp h)⟩

private lemma extendFree_of_eq_none [Fintype ι] (c : HammingSubcube ι α)
    (v : c.freeFinset → α) {i : ι} (hi : c i = none) :
    extendFree c v i = v ⟨i, mem_freeFinset_iff.mpr hi⟩ :=
  dite_eq_right fun h ↦ ((Option.not_isSome_iff_eq_none.mpr hi) h).elim

private lemma extendFree_of_eq_some [Fintype ι] (c : HammingSubcube ι α)
    (v : c.freeFinset → α) {i : ι} {a : α} (hi : c i = some a) :
    extendFree c v i = a := by
  have hsome : (c i).isSome := Option.isSome_iff_exists.mpr ⟨a, hi⟩
  rw [extendFree, dite_eq_left hsome]
  exact Option.some.inj ((Option.some_get hsome).trans hi)

private noncomputable def vertsEquivFreeArrow [Fintype ι] (c : HammingSubcube ι α) :
    c.verts ≃ (c.freeFinset → α) where
  toFun x j := x.val j.val
  invFun g := ⟨extendFree c g, fun _ _ hi ↦ extendFree_of_eq_some c g hi⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    dsimp only
    cases hci : c i with
    | none => exact extendFree_of_eq_none c (fun j ↦ x.val j.val) hci
    | some a =>
      exact (extendFree_of_eq_some c (fun j ↦ x.val j.val) hci).trans
        (x.property i a hci).symm
  right_inv g := funext fun ⟨i, hi⟩ ↦ extendFree_of_eq_none c g (mem_freeFinset_iff.mp hi)

/-- Over finite `ι` and `α`, a Hamming subcube `c` has `Fintype.card α ^ c.dim` vertices. -/
@[simp]
theorem card_vertFinset [Fintype ι] [Fintype α] (c : HammingSubcube ι α) :
    c.vertFinset.card = Fintype.card α ^ c.dim := by
  classical
  rw [← Set.ncard_coe_finset, coe_vertFinset, Set.ncard_ofPred]
  change Nat.card c.verts = Fintype.card α ^ c.dim
  rw [Nat.card_congr (vertsEquivFreeArrow c), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_coe, dim_eq_card_freeFinset]

/-- Coordinatewise conflict distance between two subcube coordinate values: `1` if both are fixed
to distinct values of `α`, and `0` otherwise. -/
def coordDist [DecidableEq α] (a b : Option α) : ℕ :=
  match a, b with
  | some x, some y => if x = y then 0 else 1
  | _, _ => 0

/-- Definitional expansion of `HammingSubcube.coordDist`. -/
lemma coordDist_def [DecidableEq α] (a b : Option α) :
    coordDist a b = match a, b with
      | some x, some y => if x = y then 0 else 1
      | _, _ => 0 := by rfl

/-- `coordDist` vanishes when the left coordinate is free (`none`). -/
@[simp, grind =]
lemma coordDist_none_left [DecidableEq α] (b : Option α) :
    coordDist (none : Option α) b = 0 := by rfl

/-- `coordDist` vanishes when the right coordinate is free (`none`). -/
@[simp, grind =]
lemma coordDist_none_right [DecidableEq α] (a : Option α) :
    coordDist a (none : Option α) = 0 := by cases a <;> rfl

/-- Evaluating `coordDist` on two fixed values `some x` and `some y`. -/
@[simp, grind =]
lemma coordDist_some_some [DecidableEq α] (x y : α) :
    coordDist (some x) (some y) = if x = y then 0 else 1 := by rfl

/-- `coordDist` vanishes on identical coordinate values. -/
@[simp] lemma coordDist_self [DecidableEq α] (a : Option α) : coordDist a a = 0 := by
  cases a <;> simp

/-- `coordDist` is symmetric. -/
lemma coordDist_comm [DecidableEq α] (a b : Option α) : coordDist a b = coordDist b a := by
  cases a <;> cases b <;> simp [eq_comm]

/-- `coordDist` is at most `1`. -/
lemma coordDist_le_one [DecidableEq α] (a b : Option α) : coordDist a b ≤ 1 := by
  cases a <;> cases b <;> simp [coordDist_some_some]; split_ifs <;> omega

/-- `coordDist a b = 0` iff `a` and `b` do not fix distinct elements of `α`. -/
lemma coordDist_eq_zero_iff [DecidableEq α] {a b : Option α} :
    coordDist a b = 0 ↔ ∀ x y, a = some x → b = some y → x = y := by
  cases a <;> cases b <;> simp

/-- Hamming distance between two subcubes `c₁` and `c₂`, counting coordinates fixed to distinct
values of `α`. -/
def subcubeDist [Fintype ι] [DecidableEq α] (c₁ c₂ : HammingSubcube ι α) : ℕ :=
  ∑ i : ι, coordDist (c₁ i) (c₂ i)

/-- Definitional expansion of `HammingSubcube.subcubeDist`. -/
lemma subcubeDist_def [Fintype ι] [DecidableEq α] (c₁ c₂ : HammingSubcube ι α) :
    c₁.subcubeDist c₂ = ∑ i : ι, coordDist (c₁ i) (c₂ i) := by rfl

/-- `subcubeDist` is symmetric. -/
theorem subcubeDist_comm [Fintype ι] [DecidableEq α] (c₁ c₂ : HammingSubcube ι α) :
    c₁.subcubeDist c₂ = c₂.subcubeDist c₁ :=
  Finset.sum_congr rfl fun i _ ↦ coordDist_comm (c₁ i) (c₂ i)

/-- Every subcube has distance `0` to itself. -/
@[simp]
theorem subcubeDist_self [Fintype ι] [DecidableEq α] (c : HammingSubcube ι α) :
    c.subcubeDist c = 0 := by simp [subcubeDist_def]

/-- `subcubeDist` from `⊤` is `0`. -/
@[simp]
theorem subcubeDist_top_left [Fintype ι] [DecidableEq α] (c : HammingSubcube ι α) :
    (⊤ : HammingSubcube ι α).subcubeDist c = 0 := by simp [subcubeDist_def]

/-- `subcubeDist` to `⊤` is `0`. -/
@[simp]
theorem subcubeDist_top_right [Fintype ι] [DecidableEq α] (c : HammingSubcube ι α) :
    c.subcubeDist ⊤ = 0 := by simp [subcubeDist_def]

/-- `subcubeDist` between two vertex subcubes equals the Hamming distance between their
vertices. -/
@[simp]
theorem subcubeDist_vertex_vertex [Fintype ι] [DecidableEq α] (x y : ι → α) :
    (vertex x).subcubeDist (vertex y) = hammingDist x y := by
  rw [subcubeDist_def, hammingDist, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i <;> simp [h]

/-- `c₁.subcubeDist c₂ = 0` iff `c₁` and `c₂` are coordinatewise compatible. -/
theorem subcubeDist_eq_zero_iff [Fintype ι] [DecidableEq α] {c₁ c₂ : HammingSubcube ι α} :
    c₁.subcubeDist c₂ = 0 ↔ ∀ i a₁ a₂, c₁ i = some a₁ → c₂ i = some a₂ → a₁ = a₂ := by
  rw [subcubeDist_def, Finset.sum_eq_zero_iff]
  exact ⟨fun h i a₁ a₂ h₁ h₂ ↦ (coordDist_eq_zero_iff.mp (h i (Finset.mem_univ i))) a₁ a₂ h₁ h₂,
    fun h i _ ↦ coordDist_eq_zero_iff.mpr (h i)⟩

/-- Exact dimension--distance identity for the cubical join:
`(c₁ ⊔ c₂).dim + #{i | c₁ i = none ∧ c₂ i = none} = c₁.dim + c₂.dim + c₁.subcubeDist c₂`. -/
theorem dim_sup_add_card_commonFree [Fintype ι] [DecidableEq α] (c₁ c₂ : HammingSubcube ι α) :
    (c₁ ⊔ c₂).dim + #{i : ι | c₁ i = none ∧ c₂ i = none} =
      c₁.dim + c₂.dim + c₁.subcubeDist c₂ := by
  have hdim : ∀ c : HammingSubcube ι α, c.dim = ∑ i : ι, if c i = none then 1 else 0 := fun c ↦ by
    rw [dim_eq_card_freeFinset, freeFinset_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Option.isNone_iff_eq_none]
  have hfree : #{i : ι | c₁ i = none ∧ c₂ i = none} =
      ∑ i : ι, if c₁ i = none ∧ c₂ i = none then 1 else 0 := by rw [Finset.card_filter]
  rw [hdim (c₁ ⊔ c₂), hdim c₁, hdim c₂, hfree, subcubeDist_def]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sup_apply]
  cases hc₁ : c₁ i with
  | none => cases hc₂ : c₂ i <;> simp
  | some a₁ =>
    cases hc₂ : c₂ i with
    | none => simp
    | some a₂ => by_cases h : a₁ = a₂ <;> simp [h]

/-- Dimension--distance inequality for the cubical join:
`(c₁ ⊔ c₂).dim ≤ c₁.dim + c₂.dim + c₁.subcubeDist c₂`. -/
theorem dim_sup_le_add_add_subcubeDist [Fintype ι] [DecidableEq α]
    (c₁ c₂ : HammingSubcube ι α) :
    (c₁ ⊔ c₂).dim ≤ c₁.dim + c₂.dim + c₁.subcubeDist c₂ := by
  have h := dim_sup_add_card_commonFree c₁ c₂; omega

/-- For any vertices `x ∈ c₁.verts` and `y ∈ c₂.verts`, `c₁.subcubeDist c₂ ≤ hammingDist x y`. -/
theorem subcubeDist_le_hammingDist [Fintype ι] [DecidableEq α] {c₁ c₂ : HammingSubcube ι α}
    {x y : ι → α} (hx : x ∈ c₁.verts) (hy : y ∈ c₂.verts) :
    c₁.subcubeDist c₂ ≤ hammingDist x y := by
  rw [subcubeDist_def, hammingDist, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  cases hc₁ : c₁ i with
  | none => simp
  | some a =>
    cases hc₂ : c₂ i with
    | none => simp
    | some b => simp [hx i a hc₁, hy i b hc₂]

/-- Over a nonempty alphabet, the subcube distance between `c₁` and `c₂` is attained as the
Hamming distance between some pair of vertices `x ∈ c₁.verts` and `y ∈ c₂.verts`. -/
theorem exists_mem_verts_hammingDist_eq_subcubeDist [Fintype ι] [DecidableEq α] [Nonempty α]
    (c₁ c₂ : HammingSubcube ι α) :
    ∃ x ∈ c₁.verts, ∃ y ∈ c₂.verts, hammingDist x y = c₁.subcubeDist c₂ := by
  let a₀ := Classical.arbitrary α
  let x : ι → α := fun i ↦ match c₁ i, c₂ i with
    | some a, _ => a | none, some b => b | none, none => a₀
  let y : ι → α := fun i ↦ match c₁ i, c₂ i with
    | _, some b => b | some a, none => a | none, none => a₀
  refine ⟨x, fun i a hi ↦ ?_, y, fun i b hi ↦ ?_, ?_⟩
  · dsimp only [x]; rw [hi]
  · dsimp only [y]; cases hc₁ : c₁ i <;> simp [hi]
  · rw [hammingDist, Finset.card_filter, subcubeDist_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases hc₁ : c₁ i <;> cases hc₂ : c₂ i <;> simp [x, y, hc₁, hc₂]

/-- Over a nonempty alphabet, two subcubes have distance `0` iff their vertex sets intersect. -/
theorem subcubeDist_eq_zero_iff_verts_inter_nonempty [Fintype ι] [DecidableEq α] [Nonempty α]
    {c₁ c₂ : HammingSubcube ι α} :
    c₁.subcubeDist c₂ = 0 ↔ (c₁.verts ∩ c₂.verts).Nonempty := by
  refine ⟨fun h0 ↦ ?_, fun ⟨x, hx₁, hx₂⟩ ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_verts_hammingDist_eq_subcubeDist c₁ c₂
    rw [h0, hammingDist_eq_zero] at hxy
    exact ⟨x, hx, hxy ▸ hy⟩
  · have hle := subcubeDist_le_hammingDist hx₁ hx₂
    rw [hammingDist_self] at hle
    omega

end DimensionAndDistance

section CongrEmbeddingAndBootstrap
variable {ι ι₁ ι₂ ι₃ α α₁ α₂ α₃ : Type*}

/-- Order isomorphism between Hamming subcubes induced by coordinate and alphabet equivalences. -/
def congr (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) : HammingSubcube ι₁ α₁ ≃o HammingSubcube ι₂ α₂ where
  toFun c := ⟨fun i₂ ↦ (c (eι.symm i₂)).map eα⟩
  invFun c := ⟨fun i₁ ↦ (c (eι i₁)).map eα.symm⟩
  left_inv c := ext fun i₁ ↦ by simp [Option.map_map]
  right_inv c := ext fun i₂ ↦ by simp [Option.map_map]
  map_rel_iff' {c₁ c₂} := by
    simp only [Equiv.coe_fn_mk, le_iff, coe_mk]
    constructor
    · intro h i₁ a₁ hc₂
      have h' := h (eι i₁) (eα a₁) (by simp [hc₂])
      rw [Equiv.symm_apply_apply] at h'
      cases hc₁ : c₁ i₁ with
      | none => simp [hc₁] at h'
      | some b₁ =>
        simp only [hc₁, Option.map_some, Option.some.injEq] at h'
        rw [eα.injective h']
    · intro h i₂ a₂ hc₂
      cases hc₂' : c₂ (eι.symm i₂) with
      | none => simp [hc₂'] at hc₂
      | some b₂ =>
        simp only [hc₂', Option.map_some, Option.some.injEq] at hc₂
        rw [h (eι.symm i₂) b₂ hc₂', Option.map_some, hc₂]

/-- Coordinatewise evaluation of `HammingSubcube.congr`. -/
@[simp, grind =]
lemma congr_apply (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (c : HammingSubcube ι₁ α₁) (i₂ : ι₂) :
    congr eι eα c i₂ = (c (eι.symm i₂)).map eα := by rfl

/-- Coordinatewise evaluation of `(HammingSubcube.congr eι eα).symm`. -/
@[grind =]
lemma congr_symm_apply (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (c : HammingSubcube ι₂ α₂) (i₁ : ι₁) :
    (congr eι eα).symm c i₁ = (c (eι i₁)).map eα.symm := by rfl

/-- Inverting `HammingSubcube.congr` inverts the coordinate and alphabet equivalences. -/
@[simp]
theorem congr_symm (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) :
    (congr eι eα).symm = congr eι.symm eα.symm := by rfl

/-- `HammingSubcube.congr` on identity equivalences is the identity order isomorphism. -/
@[simp]
theorem congr_refl (ι α : Type*) :
    congr (Equiv.refl ι) (Equiv.refl α) = OrderIso.refl (HammingSubcube ι α) := by ext c i; simp

/-- Composition of `HammingSubcube.congr` composes the coordinate and alphabet equivalences. -/
theorem congr_trans (eι₁ : ι₁ ≃ ι₂) (eι₂ : ι₂ ≃ ι₃) (eα₁ : α₁ ≃ α₂) (eα₂ : α₂ ≃ α₃) :
    (congr eι₁ eα₁).trans (congr eι₂ eα₂) = congr (eι₁.trans eι₂) (eα₁.trans eα₂) := by
  ext c i₃; simp [Option.map_map]

/-- `HammingSubcube.congr` is compatible with `SimpleGraph.hammingGraphCongr` on vertex
subcubes. -/
@[simp]
theorem congr_vertex (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (x : ι₁ → α₁) :
    congr eι eα (vertex x) = vertex (hammingGraphCongr eι eα x) := by ext i₂; simp

/-- A vertex `y` belongs to `(congr eι eα c).verts` iff `(hammingGraphCongr eι eα).symm y`
belongs to `c.verts`. -/
theorem mem_verts_congr_iff (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (c : HammingSubcube ι₁ α₁)
    (y : ι₂ → α₂) :
    y ∈ (congr eι eα c).verts ↔ (hammingGraphCongr eι eα).symm y ∈ c.verts := by
  simp only [mem_verts_iff, congr_apply, hammingGraphCongr_symm_apply]
  constructor
  · intro h i₁ a₁ hc₁
    exact (eα.symm_apply_eq).mpr (h (eι i₁) (eα a₁) (by simp [hc₁]))
  · intro h i₂ a₂ hc₂
    cases hc : c (eι.symm i₂) with
    | none => simp [hc] at hc₂
    | some b =>
      simp only [hc, Option.map_some, Option.some.injEq] at hc₂
      rw [← hc₂]
      have h' := h (eι.symm i₂) b hc
      rw [eι.apply_symm_apply] at h'
      exact (eα.symm_apply_eq).mp h'

/-- `HammingSubcube.congr` maps vertex sets via `SimpleGraph.hammingGraphCongr`. -/
theorem verts_congr (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (c : HammingSubcube ι₁ α₁) :
    (congr eι eα c).verts = hammingGraphCongr eι eα '' c.verts := by
  ext y; rw [mem_verts_congr_iff]
  exact ⟨fun hy ↦ ⟨_, hy, (hammingGraphCongr eι eα).apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ((hammingGraphCongr eι eα).symm_apply_apply x).symm ▸ hx⟩

/-- `HammingSubcube.congr` maps the free coordinate set via `eι`. -/
theorem freeSet_congr (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (c : HammingSubcube ι₁ α₁) :
    (congr eι eα c).freeSet = eι '' c.freeSet := by
  ext i₂
  simp only [mem_freeSet_iff, congr_apply, Option.map_eq_none_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨eι.symm i₂, h, eι.apply_symm_apply i₂⟩,
    fun ⟨i₁, hi₁, he⟩ ↦ he ▸ (eι.symm_apply_apply i₁).symm ▸ hi₁⟩

/-- `HammingSubcube.congr` preserves combinatorial dimension. -/
@[simp]
theorem dim_congr (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (c : HammingSubcube ι₁ α₁) :
    (congr eι eα c).dim = c.dim := by
  rw [dim_def, freeSet_congr, Set.ncard_image_of_injective _ eι.injective, ← dim_def]

/-- `HammingSubcube.congr` preserves subcube distance. -/
@[simp]
theorem subcubeDist_congr [Fintype ι₁] [Fintype ι₂] [DecidableEq α₁] [DecidableEq α₂]
    (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (c₁ c₂ : HammingSubcube ι₁ α₁) :
    (congr eι eα c₁).subcubeDist (congr eι eα c₂) = c₁.subcubeDist c₂ := by
  rw [subcubeDist_def, subcubeDist_def]
  have hcoord : ∀ a b : Option α₁, coordDist (a.map eα) (b.map eα) = coordDist a b := fun a b ↦ by
    cases a <;> cases b <;> simp [eα.injective.eq_iff]
  refine Fintype.sum_equiv eι.symm _ _ fun i₂ ↦ ?_
  simpa using hcoord (c₁ (eι.symm i₂)) (c₂ (eι.symm i₂))

/-- `HammingSubcube.congr` preserves cubical joins. -/
theorem congr_sup (eι : ι₁ ≃ ι₂) (eα : α₁ ≃ α₂) (c₁ c₂ : HammingSubcube ι₁ α₁) :
    congr eι eα (c₁ ⊔ c₂) = congr eι eα c₁ ⊔ congr eι eα c₂ :=
  map_sup (congr eι eα) c₁ c₂

private lemma extendFree_injective [Fintype ι] (c : HammingSubcube ι α) :
    Function.Injective (extendFree c) := by
  intro v₁ v₂ h
  ext ⟨i, hi⟩
  have hi' := congrFun h i
  have hc : c i = none := mem_freeFinset_iff.mp hi
  rwa [extendFree_of_eq_none c v₁ hc, extendFree_of_eq_none c v₂ hc] at hi'

private lemma extendFree_adj_iff [Fintype ι] (c : HammingSubcube ι α)
    {v₁ v₂ : c.freeFinset → α} :
    (hammingGraph ι α).Adj (extendFree c v₁) (extendFree c v₂) ↔
      (hammingGraph c.freeFinset α).Adj v₁ v₂ := by
  simp only [hammingGraph_adj]
  constructor
  · rintro ⟨i, hne, heq⟩
    have hc : c i = none := by
      cases hci : c i with
      | none => rfl
      | some a =>
        exfalso; apply hne; rw [extendFree_of_eq_some c v₁ hci, extendFree_of_eq_some c v₂ hci]
    refine ⟨⟨i, mem_freeFinset_iff.mpr hc⟩, ?_, fun ⟨j, hj⟩ hji ↦ ?_⟩
    · rwa [extendFree_of_eq_none c v₁ hc, extendFree_of_eq_none c v₂ hc] at hne
    · have hne_ji : j ≠ i := fun h ↦ hji (Subtype.ext h)
      have heq_j := heq j hne_ji
      have hcj : c j = none := mem_freeFinset_iff.mp hj
      rwa [extendFree_of_eq_none c v₁ hcj, extendFree_of_eq_none c v₂ hcj] at heq_j
  · rintro ⟨⟨i, hi⟩, hne, heq⟩
    have hc : c i = none := mem_freeFinset_iff.mp hi
    refine ⟨i, ?_, fun j hji ↦ ?_⟩
    · rwa [extendFree_of_eq_none c v₁ hc, extendFree_of_eq_none c v₂ hc]
    · cases hcj : c j with
      | none =>
        have hj : j ∈ c.freeFinset := mem_freeFinset_iff.mpr hcj
        have hsub : (⟨j, hj⟩ : c.freeFinset) ≠ ⟨i, hi⟩ := fun h ↦ hji (congrArg Subtype.val h)
        rw [extendFree_of_eq_none c v₁ hcj, extendFree_of_eq_none c v₂ hcj]
        exact heq ⟨j, hj⟩ hsub
      | some a => rw [extendFree_of_eq_some c v₁ hcj, extendFree_of_eq_some c v₂ hcj]

/-- Induced subgraph embedding from `hammingGraph c.freeFinset α` into `hammingGraph ι α` sending
each word on `c.freeFinset` to its unique extension in `c.verts`. -/
def vertEmbedding [Fintype ι] (c : HammingSubcube ι α) :
    hammingGraph c.freeFinset α ↪g hammingGraph ι α where
  toFun := extendFree c
  inj' := extendFree_injective c
  map_rel_iff' := extendFree_adj_iff c

/-- On free coordinates `c i = none`, `c.vertEmbedding v` evaluates to `v`. -/
theorem vertEmbedding_apply_of_eq_none [Fintype ι] (c : HammingSubcube ι α)
    (v : c.freeFinset → α) {i : ι} (hi : c i = none) :
    c.vertEmbedding v i = v ⟨i, mem_freeFinset_iff.mpr hi⟩ := by
  change extendFree c v i = v ⟨i, mem_freeFinset_iff.mpr hi⟩
  exact extendFree_of_eq_none c v hi

/-- On fixed coordinates `c i = some a`, `c.vertEmbedding v` evaluates to `a`. -/
theorem vertEmbedding_apply_of_eq_some [Fintype ι] (c : HammingSubcube ι α)
    (v : c.freeFinset → α) {i : ι} {a : α} (hi : c i = some a) :
    c.vertEmbedding v i = a := by
  change extendFree c v i = a
  exact extendFree_of_eq_some c v hi

/-- At a free coordinate `j : c.freeFinset`, `c.vertEmbedding v j.1` equals `v j`. -/
@[simp, grind =]
theorem vertEmbedding_apply_free [Fintype ι] (c : HammingSubcube ι α)
    (v : c.freeFinset → α) (j : c.freeFinset) :
    c.vertEmbedding v j.val = v j :=
  vertEmbedding_apply_of_eq_none c v (mem_freeFinset_iff.mp j.property)

/-- Every image vertex `c.vertEmbedding v` lies in `c.verts`. -/
theorem vertEmbedding_mem_verts [Fintype ι] (c : HammingSubcube ι α) (v : c.freeFinset → α) :
    c.vertEmbedding v ∈ c.verts := fun _ _ hi ↦ vertEmbedding_apply_of_eq_some c v hi

/-- The range of `c.vertEmbedding` equals `c.verts`. -/
@[simp]
theorem range_vertEmbedding [Fintype ι] (c : HammingSubcube ι α) :
    Set.range c.vertEmbedding = c.verts := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨v, rfl⟩; exact vertEmbedding_mem_verts c v
  · refine ⟨fun j ↦ x j.val, funext fun i ↦ ?_⟩
    cases hci : c i with
    | none => exact vertEmbedding_apply_of_eq_none c _ hci
    | some a => exact (vertEmbedding_apply_of_eq_some c _ hci).trans (hx i a hci).symm

/-- Every vertex outside a Hamming subcube `c` has at most one neighbor in `c.vertFinset`. -/
theorem card_filter_adj_vertFinset_le_one [Fintype ι] [Fintype α] [DecidableEq α]
    {c : HammingSubcube ι α} {x : ι → α} (hx : x ∉ c.verts) :
    #{w ∈ c.vertFinset | (hammingGraph ι α).Adj x w} ≤ 1 := by
  rw [mem_verts_iff] at hx; push Not at hx
  obtain ⟨i₀, a₀, hci₀, hxi₀⟩ := hx
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  simp only [Finset.mem_filter, mem_vertFinset_iff, hammingGraph_adj] at hw₁ hw₂
  obtain ⟨hw₁c, i₁, -, heq₁⟩ := hw₁
  obtain ⟨hw₂c, i₂, -, heq₂⟩ := hw₂
  have hi₁ : i₁ = i₀ := by_contra fun h ↦ hxi₀ ((heq₁ i₀ (Ne.symm h)).trans (hw₁c i₀ a₀ hci₀))
  have hi₂ : i₂ = i₀ := by_contra fun h ↦ hxi₀ ((heq₂ i₀ (Ne.symm h)).trans (hw₂c i₀ a₀ hci₀))
  ext j
  by_cases hj : j = i₀
  · subst hj; exact (hw₁c j a₀ hci₀).trans (hw₂c j a₀ hci₀).symm
  · exact (heq₁ j (hi₁.symm ▸ hj)).symm.trans (heq₂ j (hi₂.symm ▸ hj))

/-- Every Hamming subcube vertex set `c.vertFinset` is fixed by one step of `2`-neighbor
bootstrap percolation in `hammingGraph ι α`. -/
@[simp]
theorem neighborBootstrapStep_two_vertFinset [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (c : HammingSubcube ι α) :
    (hammingGraph ι α).neighborBootstrapStep 2 c.vertFinset = c.vertFinset := by
  refine Finset.Subset.antisymm ?_ (subset_neighborBootstrapStep 2 c.vertFinset)
  intro x hx
  rcases mem_neighborBootstrapStep.mp hx with hxc | hr
  · exact hxc
  · by_contra hx_not
    have hle := card_filter_adj_vertFinset_le_one fun h ↦ hx_not (mem_vertFinset_iff.mpr h)
    omega

/-- At threshold `2`, `neighborBootstrapSet` starting at `c.vertFinset` remains `c.vertFinset`
at every time `t`. -/
@[simp]
theorem neighborBootstrapSet_two_vertFinset [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (c : HammingSubcube ι α) (t : ℕ) :
    (hammingGraph ι α).neighborBootstrapSet 2 c.vertFinset t = c.vertFinset := by
  induction t with | zero => rfl | succ t ih => simp [neighborBootstrapSet_succ, ih]

/-- For every threshold `r ≥ 2`, `c.vertFinset` is fixed by one step of `r`-neighbor bootstrap
percolation in `hammingGraph ι α`. -/
theorem neighborBootstrapStep_vertFinset_of_two_le [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {r : ℕ} (hr : 2 ≤ r) (c : HammingSubcube ι α) :
    (hammingGraph ι α).neighborBootstrapStep r c.vertFinset = c.vertFinset :=
  Finset.Subset.antisymm
    ((neighborBootstrapStep_anti_radius hr c.vertFinset).trans
      (neighborBootstrapStep_two_vertFinset c).subset)
    (subset_neighborBootstrapStep r c.vertFinset)

/-- For every threshold `r ≥ 2`, `neighborBootstrapSet` starting at `c.vertFinset` remains
`c.vertFinset` at every time `t`. -/
theorem neighborBootstrapSet_vertFinset_of_two_le [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {r : ℕ} (hr : 2 ≤ r) (c : HammingSubcube ι α) (t : ℕ) :
    (hammingGraph ι α).neighborBootstrapSet r c.vertFinset t = c.vertFinset := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [neighborBootstrapSet_succ, ih, neighborBootstrapStep_vertFinset_of_two_le hr]

/-- Over a nontrivial alphabet and for any threshold `r ≥ 2`, no proper subcube `c ≠ ⊤` is
`r`-neighbor percolating in `hammingGraph ι α`. -/
theorem not_isNeighborPercolating_vertFinset [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] [Nontrivial α] {r : ℕ} (hr : 2 ≤ r) {c : HammingSubcube ι α} (hc : c ≠ ⊤) :
    ¬ (hammingGraph ι α).IsNeighborPercolating r c.vertFinset := by
  rintro ⟨t, ht⟩
  rw [neighborBootstrapSet_vertFinset_of_two_le hr] at ht
  apply hc; apply verts_injective; rw [← coe_vertFinset, ht, Finset.coe_univ, verts_top]

end CongrEmbeddingAndBootstrap

section Witnesses

/-- **Nontrivial dimension--distance witness** on `Fin 3 → Fin 2`: two `1`-dimensional subcubes
at subcube distance `1` with no common free coordinates join to `⊤` of dimension `3`. -/
theorem dim_sup_witness_fin_three :
    let c₁ : HammingSubcube (Fin 3) (Fin 2) := ⟨![none, some 0, some 0]⟩
    let c₂ : HammingSubcube (Fin 3) (Fin 2) := ⟨![some 1, none, some 1]⟩
    c₁.dim = 1 ∧ c₂.dim = 1 ∧ c₁.subcubeDist c₂ = 1 ∧ (c₁ ⊔ c₂) = ⊤ ∧ (c₁ ⊔ c₂).dim = 3 := by
  intro c₁ c₂
  have h1 : c₁.dim = 1 := by rw [dim_eq_card_freeFinset]; decide
  have h2 : c₂.dim = 1 := by rw [dim_eq_card_freeFinset]; decide
  have hdist : c₁.subcubeDist c₂ = 1 := by decide
  have hsup : c₁ ⊔ c₂ = ⊤ := by
    refine ext fun i ↦ ?_; rw [sup_apply, top_apply]; fin_cases i <;> decide
  exact ⟨h1, h2, hdist, hsup, by simp [hsup]⟩

/-- **Negative bootstrap percolation witness** on `Fin 3 → Fin 2`: a `1`-dimensional subcube has
`2` vertices, is fixed by `neighborBootstrapStep 2`, and is not `2`-neighbor percolating in
`hammingGraph (Fin 3) (Fin 2)`. -/
theorem not_isNeighborPercolating_witness_fin_three :
    let c : HammingSubcube (Fin 3) (Fin 2) := ⟨![none, some 0, some 0]⟩
    c.vertFinset.card = 2 ∧
      (hammingGraph (Fin 3) (Fin 2)).neighborBootstrapStep 2 c.vertFinset = c.vertFinset ∧
      ¬ (hammingGraph (Fin 3) (Fin 2)).IsNeighborPercolating 2 c.vertFinset := by
  intro c
  have hcard : c.vertFinset.card = 2 := by
    rw [card_vertFinset, dim_sup_witness_fin_three.1]; simp
  have hne : c ≠ ⊤ := fun h ↦ by
    have h1 := congrArg (fun d : HammingSubcube (Fin 3) (Fin 2) ↦ d 1) h; simp [c] at h1
  exact ⟨hcard, neighborBootstrapStep_two_vertFinset c,
    not_isNeighborPercolating_vertFinset (r := 2) (by decide) hne⟩

/-- **Non-Boolean vertex count witness** on `Fin 2 → Fin 3`: a `1`-dimensional ternary subcube
contains `3` vertices and is non-percolating at threshold `2`. -/
theorem card_vertFinset_witness_fin_two_three :
    let c : HammingSubcube (Fin 2) (Fin 3) := ⟨![none, some 0]⟩
    c.dim = 1 ∧ c.vertFinset.card = 3 ∧
      ¬ (hammingGraph (Fin 2) (Fin 3)).IsNeighborPercolating 2 c.vertFinset := by
  intro c
  have hdim : c.dim = 1 := by rw [dim_eq_card_freeFinset]; decide
  have hcard : c.vertFinset.card = 3 := by rw [card_vertFinset, hdim]; simp
  have hne : c ≠ ⊤ := fun h ↦ by
    have h1 := congrArg (fun d : HammingSubcube (Fin 2) (Fin 3) ↦ d 1) h; simp [c] at h1
  exact ⟨hdim, hcard, not_isNeighborPercolating_vertFinset (r := 2) (by decide) hne⟩

/-- **Non-Boolean distance realization witness** on `Fin 2 → Fin 3`: two disjoint subcubes at
subcube distance `1` realize their distance by an adjacent pair of vertices. -/
theorem subcubeDist_witness_fin_two_three :
    let c₁ : HammingSubcube (Fin 2) (Fin 3) := ⟨![none, some 0]⟩
    let c₂ : HammingSubcube (Fin 2) (Fin 3) := ⟨![some 1, some 2]⟩
    c₁.subcubeDist c₂ = 1 ∧ ∃ x ∈ c₁.verts, ∃ y ∈ c₂.verts, hammingDist x y = 1 := by
  intro c₁ c₂
  have hdist : c₁.subcubeDist c₂ = 1 := by decide
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_verts_hammingDist_eq_subcubeDist c₁ c₂
  exact ⟨hdist, x, hx, y, hy, hxy.trans hdist⟩

end Witnesses

end HammingSubcube

end

end SimpleGraph
