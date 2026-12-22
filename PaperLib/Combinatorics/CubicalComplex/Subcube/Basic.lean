module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.WithBot

import Mathlib.Order.Bounds.Basic

/-!
# Subcubes of the Hypercube and the Metropolis–Rota Face Lattice

This module develops the combinatorial and order-theoretic foundations of subcubes of the Boolean
hypercube $\{0, 1\}^\iota$ over an arbitrary coordinate index type `ι` without finiteness or
decidability assumptions on `ι`. Following Metropolis and Rota, a nonempty subcube is represented
by a ternary coordinate assignment `ι → Option Bool`, where `none` marks a free coordinate `*` and
`some b` fixes coordinate `i` to `b : Bool`.

## Main declarations

- `Subcube`: ternary coordinate representation `ι → Option Bool` of a nonempty subcube of the
  hypercube on `ι`, equipped with `DFunLike`, `PartialOrder`, `OrderTop`, and `SemilatticeSup`.
- `Subcube.vertex`, `Subcube.ofVertexSet`, `Subcube.ofVertexFinset`: `0`-dimensional vertex
  subcubes and subcubes generated from a base vertex and a set or finset of free coordinates.
- `Subcube.verts`, `Subcube.lowerVertex`, `Subcube.upperVertex`, `Subcube.vertsOrderEmbedding`:
  underlying vertex set in `Set (ι → Bool)`, canonical corners, and order embedding into the power
  set of `ι → Bool`.
- `Subcube.Compatible`, `Subcube.inter`, `Subcube.instLatticeWithBot`: coordinate compatibility,
  nonempty subcube intersection, and the Metropolis–Rota bounded face lattice on
  `WithBot (Subcube ι)`.

## References

* Yonatan Carlos Carranza Alarcón, Sébastien Destercke, *Skeptical binary inferences in
  multi-label problems with sets of probabilities*, arXiv:2205.00662 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-- A nonempty subcube of the Boolean hypercube `{false, true} ^ ι`, represented by its coordinate
assignment `coeff : ι → Option Bool` in which `none` marks a free coordinate `*` and `some b`
fixes coordinate `i` to `b`. -/
structure Subcube (ι : Type*) where
  /-- Coordinate assignment: `none` denotes a free coordinate `*`, `some b` fixes coordinate `i`
  to `b`. -/
  coeff : ι → Option Bool

namespace Subcube

section Carrier
variable {ι : Type*}

/-- Coercion of a subcube to its coordinate assignment `ι → Option Bool`. -/
instance instDFunLike : DFunLike (Subcube ι) ι (fun _ ↦ Option Bool) where
  coe := Subcube.coeff
  coe_injective := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- Evaluating a coerced `Subcube` constructed from `f` recovers `f`. -/
@[simp, grind =] lemma coe_mk (f : ι → Option Bool) : ⇑(⟨f⟩ : Subcube ι) = f := rfl

/-- The `coeff` projection coincides with the `DFunLike` coercion. -/
lemma coeff_eq_coe (c : Subcube ι) : c.coeff = ⇑c := rfl

/-- Two subcubes are equal if they agree at every coordinate. -/
@[ext (iff := false)]
theorem ext {c₁ c₂ : Subcube ι} (h : ∀ i, c₁ i = c₂ i) : c₁ = c₂ := DFunLike.ext c₁ c₂ h

/-- Two subcubes are equal if and only if they agree at every coordinate. -/
theorem ext_iff {c₁ c₂ : Subcube ι} : c₁ = c₂ ↔ ∀ i, c₁ i = c₂ i :=
  ⟨fun h _ ↦ h ▸ rfl, ext⟩

/-- Canonical equivalence between `Subcube ι` and coordinate assignments `ι → Option Bool`. -/
def equivPiOptionBool : Subcube ι ≃ (ι → Option Bool) where
  toFun c := ⇑c
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `equivPiOptionBool` to `c` returns its coordinate function `⇑c`. -/
@[simp, grind =] lemma equivPiOptionBool_apply (c : Subcube ι) : equivPiOptionBool c = ⇑c := rfl

/-- Applying `equivPiOptionBool.symm` to `f` wraps `f` into the subcube `⟨f⟩`. -/
@[simp, grind =] lemma equivPiOptionBool_symm_apply (f : ι → Option Bool) :
    equivPiOptionBool.symm f = ⟨f⟩ := rfl

/-- Equality of subcubes over a finite index type is decidable. -/
instance instDecidableEq [Fintype ι] : DecidableEq (Subcube ι) :=
  Equiv.decidableEq equivPiOptionBool

/-- The type of subcubes over a finite index type `ι` is finite. -/
noncomputable instance instFintype [Fintype ι] : Fintype (Subcube ι) :=
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  Fintype.ofEquiv (ι → Option Bool) equivPiOptionBool.symm

/-- The `0`-dimensional subcube concentrated at a single hypercube vertex `x : ι → Bool`. -/
def vertex (x : ι → Bool) : Subcube ι := ⟨fun i ↦ some (x i)⟩

/-- Definitional expansion of `Subcube.vertex`. -/
lemma vertex_def (x : ι → Bool) : vertex x = ⟨fun i ↦ some (x i)⟩ := rfl

/-- At coordinate `i`, `vertex x` fixes the coordinate to `some (x i)`. -/
@[simp, grind =] lemma vertex_apply (x : ι → Bool) (i : ι) : vertex x i = some (x i) := rfl

/-- Sending a vertex `x : ι → Bool` to `vertex x` is injective. -/
theorem vertex_injective : Function.Injective (@vertex ι) := by
  intro x y h
  ext i
  exact Option.some_injective Bool (congrArg (fun c : Subcube ι ↦ c i) h)

/-- Two vertex subcubes `vertex x` and `vertex y` are equal if and only if `x = y`. -/
@[simp] theorem vertex_inj {x y : ι → Bool} : vertex x = vertex y ↔ x = y := vertex_injective.eq_iff

/-- Default subcube on `ι`, given by the full hypercube with all coordinates free. -/
instance instInhabited : Inhabited (Subcube ι) := ⟨⟨fun _ ↦ none⟩⟩

/-- Over any nonempty index type `ι`, `Subcube ι` has at least two distinct elements. -/
instance instNontrivial [Nonempty ι] : Nontrivial (Subcube ι) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨⟨vertex (fun _ ↦ false), vertex (fun _ ↦ true), fun h ↦ ?_⟩⟩
  have hi := congrArg (fun c : Subcube ι ↦ c i₀) h
  simp at hi

/-- The subcube with base vertex `x` and free coordinate set `S`: coordinates in `S` are free
(`none`), and coordinates outside `S` are fixed to `x i`. -/
noncomputable def ofVertexSet (x : ι → Bool) (S : Set ι) : Subcube ι := by
  classical exact ⟨fun i ↦ if i ∈ S then none else some (x i)⟩

/-- Definitional expansion of `Subcube.ofVertexSet`. -/
lemma ofVertexSet_def (x : ι → Bool) (S : Set ι) :
    ofVertexSet x S =
      ⟨fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) none (some (x i))⟩ := rfl

/-- Coordinates in `S` are free (`none`) in `ofVertexSet x S`. -/
@[simp, grind =] theorem ofVertexSet_apply_of_mem {x : ι → Bool} {S : Set ι} {i : ι} (hi : i ∈ S) :
    ofVertexSet x S i = none := by rw [ofVertexSet_def, coe_mk, ite_eq_left hi]

/-- Coordinates outside `S` are fixed to `some (x i)` in `ofVertexSet x S`. -/
@[simp, grind =]
theorem ofVertexSet_apply_of_notMem {x : ι → Bool} {S : Set ι} {i : ι} (hi : i ∉ S) :
    ofVertexSet x S i = some (x i) := by rw [ofVertexSet_def, coe_mk, ite_eq_right hi]

/-- `ofVertexSet x ∅` reduces to the `0`-dimensional vertex subcube `vertex x`. -/
@[simp] theorem ofVertexSet_empty (x : ι → Bool) : ofVertexSet x ∅ = vertex x := by ext i; simp

/-- The subcube with base vertex `x` and finite free coordinate set `σ : Finset ι`. -/
noncomputable def ofVertexFinset (x : ι → Bool) (σ : Finset ι) : Subcube ι :=
  ofVertexSet x (σ : Set ι)

/-- Definitional expansion of `Subcube.ofVertexFinset` in terms of `Subcube.ofVertexSet`. -/
lemma ofVertexFinset_def (x : ι → Bool) (σ : Finset ι) :
    ofVertexFinset x σ = ofVertexSet x (σ : Set ι) := rfl

/-- Coordinates in `σ` are free (`none`) in `ofVertexFinset x σ`. -/
@[simp, grind =]
theorem ofVertexFinset_apply_of_mem {x : ι → Bool} {σ : Finset ι} {i : ι} (hi : i ∈ σ) :
    ofVertexFinset x σ i = none := ofVertexSet_apply_of_mem (Finset.mem_coe.mpr hi)

/-- Coordinates outside `σ` are fixed to `some (x i)` in `ofVertexFinset x σ`. -/
@[simp, grind =]
theorem ofVertexFinset_apply_of_notMem {x : ι → Bool} {σ : Finset ι} {i : ι} (hi : i ∉ σ) :
    ofVertexFinset x σ i = some (x i) := ofVertexSet_apply_of_notMem (Finset.mem_coe.not.mpr hi)

/-- `ofVertexFinset x ∅` reduces to the `0`-dimensional vertex subcube `vertex x`. -/
@[simp] theorem ofVertexFinset_empty (x : ι → Bool) : ofVertexFinset x ∅ = vertex x := by
  simp [ofVertexFinset_def]

end Carrier

section OrderAndVerts
variable {ι : Type*}

/-- The set of hypercube vertices `x : ι → Bool` belonging to a subcube `c`. -/
def verts (c : Subcube ι) : Set (ι → Bool) :=
  {x | ∀ i b, c i = some b → x i = b}

/-- Definitional expansion of `Subcube.verts`. -/
lemma verts_def (c : Subcube ι) : c.verts = {x | ∀ i b, c i = some b → x i = b} := rfl

/-- Membership characterization for `Subcube.verts`. -/
@[simp, grind =] lemma mem_verts_iff {c : Subcube ι} {x : ι → Bool} :
    x ∈ c.verts ↔ ∀ i b, c i = some b → x i = b := Iff.rfl

/-- The canonical lower corner of `c`, obtained by setting every free coordinate to `false`. -/
def lowerVertex (c : Subcube ι) : ι → Bool := fun i ↦ (c i).getD false

/-- Definitional expansion of `Subcube.lowerVertex`. -/
lemma lowerVertex_def (c : Subcube ι) : c.lowerVertex = fun i ↦ (c i).getD false := rfl

/-- Coordinatewise evaluation of `Subcube.lowerVertex`. -/
@[simp, grind =]
lemma lowerVertex_apply (c : Subcube ι) (i : ι) : c.lowerVertex i = (c i).getD false := rfl

/-- The canonical upper corner of `c`, obtained by setting every free coordinate to `true`. -/
def upperVertex (c : Subcube ι) : ι → Bool := fun i ↦ (c i).getD true

/-- Definitional expansion of `Subcube.upperVertex`. -/
lemma upperVertex_def (c : Subcube ι) : c.upperVertex = fun i ↦ (c i).getD true := rfl

/-- Coordinatewise evaluation of `Subcube.upperVertex`. -/
@[simp, grind =]
lemma upperVertex_apply (c : Subcube ι) (i : ι) : c.upperVertex i = (c i).getD true := rfl

/-- The lower corner `c.lowerVertex` belongs to `c.verts`. -/
theorem lowerVertex_mem_verts (c : Subcube ι) : c.lowerVertex ∈ c.verts := by
  intro i b hi
  simp [hi]

/-- The upper corner `c.upperVertex` belongs to `c.verts`. -/
theorem upperVertex_mem_verts (c : Subcube ι) : c.upperVertex ∈ c.verts := by
  intro i b hi
  simp [hi]

/-- Every `Subcube ι` has a nonempty set of vertices. -/
theorem verts_nonempty (c : Subcube ι) : c.verts.Nonempty :=
  ⟨c.lowerVertex, c.lowerVertex_mem_verts⟩

/-- The vertex set of `vertex x` is the singleton `{x}`. -/
@[simp] theorem verts_vertex (x : ι → Bool) : (vertex x).verts = {x} := by
  ext y
  simp [funext_iff]

/-- A vertex `y` lies in `ofVertexSet x S` iff `y` agrees with `x` outside `S`. -/
theorem mem_verts_ofVertexSet_iff {x y : ι → Bool} {S : Set ι} :
    y ∈ (ofVertexSet x S).verts ↔ ∀ i ∉ S, y i = x i := by
  constructor
  · intro hy i hi
    exact hy i (x i) (ofVertexSet_apply_of_notMem hi)
  · intro hy i b hb
    by_cases hi : i ∈ S
    · rw [ofVertexSet_apply_of_mem hi] at hb
      cases hb
    · rw [ofVertexSet_apply_of_notMem hi, Option.some.injEq] at hb
      exact (hy i hi).trans hb

/-- A vertex `y` lies in `ofVertexFinset x σ` iff `y` agrees with `x` outside `σ`. -/
theorem mem_verts_ofVertexFinset_iff {x y : ι → Bool} {σ : Finset ι} :
    y ∈ (ofVertexFinset x σ).verts ↔ ∀ i ∉ σ, y i = x i := by
  simpa [ofVertexFinset_def] using (mem_verts_ofVertexSet_iff (x := x) (y := y) (S := (σ : Set ι)))

/-- Face inclusion order on `Subcube ι`: `c₁ ≤ c₂` iff every coordinate fixed in `c₂` is fixed to
the same Boolean value in `c₁`. -/
instance instPartialOrder : PartialOrder (Subcube ι) where
  le c₁ c₂ := ∀ i b, c₂ i = some b → c₁ i = some b
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ i b h₃ := h₁₂ i b (h₂₃ i b h₃)
  le_antisymm c₁ c₂ h₁₂ h₂₁ := ext fun i ↦ by
    cases hc₁ : c₁ i with
    | none =>
      cases hc₂ : c₂ i with
      | none => rfl
      | some b => exact hc₁.symm.trans (h₁₂ i b hc₂)
    | some b => exact (h₂₁ i b hc₁).symm

/-- Definitional expansion of the face inclusion order `≤` on `Subcube ι`. -/
lemma le_def {c₁ c₂ : Subcube ι} : (c₁ ≤ c₂) = (∀ i b, c₂ i = some b → c₁ i = some b) := rfl

/-- Characterization of face inclusion `c₁ ≤ c₂` in terms of fixed coordinates. -/
lemma le_iff {c₁ c₂ : Subcube ι} : c₁ ≤ c₂ ↔ ∀ i b, c₂ i = some b → c₁ i = some b := Iff.rfl

/-- Coordinatewise characterization of face inclusion: `c₁ ≤ c₂` iff at every coordinate either
`c₁ i = c₂ i` or `c₂ i = none`. -/
theorem le_iff_forall_eq_or_eq_none {c₁ c₂ : Subcube ι} :
    c₁ ≤ c₂ ↔ ∀ i, c₁ i = c₂ i ∨ c₂ i = none := by
  rw [le_iff]
  refine forall_congr' fun i ↦ ?_
  cases c₂ i with
  | none => simp
  | some b => simp

/-- The top subcube `⊤` is the ambient hypercube with all coordinates free (`none`). -/
instance instOrderTop : OrderTop (Subcube ι) where
  top := ⟨fun _ ↦ none⟩
  le_top _ _ _ h := nomatch h

/-- Definitional expansion of `⊤ : Subcube ι`. -/
lemma top_def : (⊤ : Subcube ι) = ⟨fun _ ↦ none⟩ := rfl

/-- Every coordinate of `⊤ : Subcube ι` is free (`none`). -/
@[simp, grind =] lemma top_apply (i : ι) : (⊤ : Subcube ι) i = none := rfl

/-- Freeing all coordinates `Set.univ` from any base vertex yields `⊤ : Subcube ι`. -/
@[simp] theorem ofVertexSet_univ (x : ι → Bool) : ofVertexSet x Set.univ = ⊤ := by ext i; simp

/-- The vertex set of `⊤ : Subcube ι` is `Set.univ`. -/
@[simp] theorem verts_top : (⊤ : Subcube ι).verts = Set.univ := by ext x; simp

/-- Face inclusion on `Subcube ι` coincides with inclusion of underlying vertex sets. -/
theorem le_iff_verts_subset {c₁ c₂ : Subcube ι} : c₁ ≤ c₂ ↔ c₁.verts ⊆ c₂.verts := by
  constructor
  · intro h x hx i b hc₂
    exact hx i b (h i b hc₂)
  · intro h i b hc₂
    have hlow : c₁.lowerVertex i = b := h c₁.lowerVertex_mem_verts i b hc₂
    have hupp : c₁.upperVertex i = b := h c₁.upperVertex_mem_verts i b hc₂
    cases hc₁ : c₁ i with
    | none =>
      rw [lowerVertex_apply, hc₁, Option.getD_none] at hlow
      rw [upperVertex_apply, hc₁, Option.getD_none] at hupp
      cases hlow.trans hupp.symm
    | some b' =>
      rw [lowerVertex_apply, hc₁, Option.getD_some] at hlow
      exact congrArg some hlow

/-- A subcube is uniquely determined by its set of vertices. -/
theorem verts_injective : Function.Injective (@verts ι) :=
  fun _ _ h ↦ le_antisymm (le_iff_verts_subset.mpr h.subset) (le_iff_verts_subset.mpr h.symm.subset)

/-- Order embedding of `Subcube ι` into `Set (ι → Bool)` via `Subcube.verts`. -/
def vertsOrderEmbedding : Subcube ι ↪o Set (ι → Bool) :=
  OrderEmbedding.ofMapLEIff verts fun _ _ ↦ le_iff_verts_subset.symm

/-- Applying `vertsOrderEmbedding` to `c` returns `c.verts`. -/
@[simp] lemma vertsOrderEmbedding_apply (c : Subcube ι) : vertsOrderEmbedding c = c.verts := rfl

/-- `vertex x` is a face of `c` if and only if `x ∈ c.verts`. -/
@[simp, grind =]
theorem vertex_le_iff {x : ι → Bool} {c : Subcube ι} : vertex x ≤ c ↔ x ∈ c.verts := by
  rw [le_iff_verts_subset, verts_vertex, Set.singleton_subset_iff]

/-- The only subcube face of `vertex x` is `vertex x` itself. -/
@[simp] theorem le_vertex_iff {c : Subcube ι} {x : ι → Bool} : c ≤ vertex x ↔ c = vertex x :=
  ⟨fun h ↦ ext fun i ↦ h i (x i) rfl, fun h ↦ h ▸ le_rfl⟩

/-- Minimal elements of `Subcube ι` are precisely the `0`-dimensional vertex subcubes. -/
theorem isMin_iff_exists_vertex {c : Subcube ι} : IsMin c ↔ ∃ x, c = vertex x := by
  constructor
  · intro hc
    refine ⟨c.lowerVertex, ?_⟩
    have hle : vertex c.lowerVertex ≤ c := vertex_le_iff.mpr c.lowerVertex_mem_verts
    exact le_vertex_iff.mp (hc hle)
  · rintro ⟨x, rfl⟩ d hd
    rw [le_vertex_iff.mp hd]

/-- `ofVertexSet x` is monotone with respect to inclusion of free coordinate sets. -/
theorem ofVertexSet_mono {x : ι → Bool} {S T : Set ι} (hST : S ⊆ T) :
    ofVertexSet x S ≤ ofVertexSet x T := by
  intro i b hT
  by_cases hiT : i ∈ T
  · rw [ofVertexSet_apply_of_mem hiT] at hT
    cases hT
  · have hiS : i ∉ S := fun hiS ↦ hiT (hST hiS)
    rw [ofVertexSet_apply_of_notMem hiT] at hT
    rwa [ofVertexSet_apply_of_notMem hiS]

/-- For a common base vertex `x`, `ofVertexFinset x σ ≤ ofVertexFinset x τ` iff `σ ⊆ τ`. -/
@[simp] theorem ofVertexFinset_le_ofVertexFinset_iff {x : ι → Bool} {σ τ : Finset ι} :
    ofVertexFinset x σ ≤ ofVertexFinset x τ ↔ σ ⊆ τ := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ofVertexSet_mono (Finset.coe_subset.mpr h)⟩
  by_contra hiτ
  have hσ := h i (x i) (ofVertexFinset_apply_of_notMem hiτ)
  rw [ofVertexFinset_apply_of_mem hi] at hσ
  cases hσ

end OrderAndVerts

section MetropolisRotaLattice
variable {ι : Type*}

/-- Pointwise cubical join on `Subcube ι`: `(c₁ ⊔ c₂) i` retains a fixed value when `c₁ i = c₂ i`
and frees coordinate `i` (`none`) whenever `c₁` and `c₂` disagree. -/
instance instSemilatticeSup : SemilatticeSup (Subcube ι) where
  sup c₁ c₂ := ⟨fun i ↦ if c₁ i = c₂ i then c₁ i else none⟩
  le_sup_left c₁ c₂ i b h := by
    dsimp at h
    split_ifs at h with heq
    exact h
  le_sup_right c₁ c₂ i b h := by
    dsimp at h
    split_ifs at h with heq
    exact heq.symm.trans h
  sup_le c₁ c₂ c₃ h₁₃ h₂₃ i b h₃ := by
    dsimp
    rw [h₁₃ i b h₃, h₂₃ i b h₃, ite_eq_left rfl]

/-- Definitional expansion of the join `c₁ ⊔ c₂` on `Subcube ι`. -/
lemma sup_def (c₁ c₂ : Subcube ι) :
    c₁ ⊔ c₂ = ⟨fun i ↦ if c₁ i = c₂ i then c₁ i else none⟩ := rfl

/-- Coordinatewise formula for the join `c₁ ⊔ c₂`. -/
lemma sup_apply (c₁ c₂ : Subcube ι) (i : ι) :
    (c₁ ⊔ c₂) i = if c₁ i = c₂ i then c₁ i else none := rfl

/-- When `c₁` and `c₂` agree at coordinate `i`, their join retains that coordinate value. -/
@[simp] lemma sup_apply_of_eq {c₁ c₂ : Subcube ι} {i : ι} (h : c₁ i = c₂ i) :
    (c₁ ⊔ c₂) i = c₁ i := ite_eq_left h

/-- When `c₁` and `c₂` disagree at coordinate `i`, their join frees coordinate `i` (`none`). -/
lemma sup_apply_of_ne {c₁ c₂ : Subcube ι} {i : ι} (h : c₁ i ≠ c₂ i) :
    (c₁ ⊔ c₂) i = none := ite_eq_right h

/-- Vertex set of `c₁` is contained in the vertex set of `c₁ ⊔ c₂`. -/
theorem verts_subset_verts_sup_left (c₁ c₂ : Subcube ι) : c₁.verts ⊆ (c₁ ⊔ c₂).verts :=
  le_iff_verts_subset.mp le_sup_left

/-- Vertex set of `c₂` is contained in the vertex set of `c₁ ⊔ c₂`. -/
theorem verts_subset_verts_sup_right (c₁ c₂ : Subcube ι) : c₂.verts ⊆ (c₁ ⊔ c₂).verts :=
  le_iff_verts_subset.mp le_sup_right

/-- The union of `c₁.verts` and `c₂.verts` is contained in `(c₁ ⊔ c₂).verts`. -/
theorem verts_union_subset_verts_sup (c₁ c₂ : Subcube ι) :
    c₁.verts ∪ c₂.verts ⊆ (c₁ ⊔ c₂).verts :=
  Set.union_subset (verts_subset_verts_sup_left c₁ c₂) (verts_subset_verts_sup_right c₁ c₂)

/-- Two subcubes are compatible if no coordinate is fixed to opposite Boolean values in `c₁` and
`c₂`. -/
def Compatible (c₁ c₂ : Subcube ι) : Prop := ∀ i b₁ b₂, c₁ i = some b₁ → c₂ i = some b₂ → b₁ = b₂

/-- Definitional expansion of `Subcube.Compatible`. -/
lemma compatible_def (c₁ c₂ : Subcube ι) :
    c₁.Compatible c₂ = (∀ i b₁ b₂, c₁ i = some b₁ → c₂ i = some b₂ → b₁ = b₂) := rfl

/-- Characterization of `Subcube.Compatible` in terms of fixed coordinates. -/
@[simp, grind =] lemma compatible_iff {c₁ c₂ : Subcube ι} :
    c₁.Compatible c₂ ↔ ∀ i b₁ b₂, c₁ i = some b₁ → c₂ i = some b₂ → b₁ = b₂ := Iff.rfl

/-- Compatibility of subcubes is reflexive. -/
theorem compatible_refl (c : Subcube ι) : c.Compatible c :=
  fun _ _ _ h₁ h₂ ↦ Option.some.inj (h₁.symm.trans h₂)

/-- Compatibility of subcubes is symmetric. -/
theorem compatible_symm {c₁ c₂ : Subcube ι} (h : c₁.Compatible c₂) : c₂.Compatible c₁ :=
  fun i b₁ b₂ h₂ h₁ ↦ (h i b₂ b₁ h₁ h₂).symm

/-- Symmetry equivalence for `Subcube.Compatible`. -/
theorem compatible_comm {c₁ c₂ : Subcube ι} : c₁.Compatible c₂ ↔ c₂.Compatible c₁ :=
  ⟨compatible_symm, compatible_symm⟩

/-- Every subcube is compatible with `⊤` on the right. -/
theorem compatible_top_right (c : Subcube ι) : c.Compatible ⊤ := fun _ _ _ _ h ↦ nomatch h

/-- `⊤` is compatible with every subcube on the left. -/
theorem compatible_top_left (c : Subcube ι) : (⊤ : Subcube ι).Compatible c :=
  fun _ _ _ h _ ↦ nomatch h

/-- Two subcubes having a common subface are compatible. -/
theorem compatible_of_le_of_le {d c₁ c₂ : Subcube ι} (hd₁ : d ≤ c₁) (hd₂ : d ≤ c₂) :
    c₁.Compatible c₂ := fun i b₁ b₂ h₁ h₂ ↦ Option.some.inj ((hd₁ i b₁ h₁).symm.trans (hd₂ i b₂ h₂))

/-- Negated compatibility: two subcubes are incompatible iff they fix some coordinate `i` to
distinct Boolean values. -/
theorem not_compatible_iff_exists_coord {c₁ c₂ : Subcube ι} :
    ¬ c₁.Compatible c₂ ↔ ∃ i b₁ b₂, c₁ i = some b₁ ∧ c₂ i = some b₂ ∧ b₁ ≠ b₂ := by
  rw [compatible_iff]
  push Not
  rfl

/-- Coordinatewise intersection operation `(c₁ i).or (c₂ i)`, which represents the intersection
subcube whenever `c₁` and `c₂` are compatible. -/
def inter (c₁ c₂ : Subcube ι) : Subcube ι := ⟨fun i ↦ (c₁ i).or (c₂ i)⟩

/-- Definitional expansion of `Subcube.inter`. -/
lemma inter_def (c₁ c₂ : Subcube ι) : c₁.inter c₂ = ⟨fun i ↦ (c₁ i).or (c₂ i)⟩ := rfl

/-- Coordinatewise evaluation of `Subcube.inter`. -/
@[simp, grind =]
lemma inter_apply (c₁ c₂ : Subcube ι) (i : ι) : c₁.inter c₂ i = (c₁ i).or (c₂ i) := rfl

/-- `c₁.inter c₂` is always a face of `c₁`. -/
theorem inter_le_left (c₁ c₂ : Subcube ι) : c₁.inter c₂ ≤ c₁ := by
  intro i b h₁
  simp [h₁]

/-- Intersection is commutative on compatible subcubes. -/
theorem Compatible.inter_comm {c₁ c₂ : Subcube ι} (h : c₁.Compatible c₂) :
    c₁.inter c₂ = c₂.inter c₁ := by
  ext i
  cases hc₁ : c₁ i with
  | none => simp [hc₁]
  | some b₁ =>
    cases hc₂ : c₂ i with
    | none => simp [hc₁, hc₂]
    | some b₂ =>
      obtain rfl : b₁ = b₂ := h i b₁ b₂ hc₁ hc₂
      simp [hc₁, hc₂]

/-- For compatible subcubes `c₁` and `c₂`, `c₁.inter c₂` is a face of `c₂`. -/
theorem Compatible.inter_le_right {c₁ c₂ : Subcube ι} (h : c₁.Compatible c₂) :
    c₁.inter c₂ ≤ c₂ := by
  rw [h.inter_comm]
  exact Subcube.inter_le_left c₂ c₁

/-- For compatible subcubes `c₁` and `c₂`, `c₁.inter c₂` is a face of `c₁`. -/
theorem Compatible.inter_le_left {c₁ c₂ : Subcube ι} (h : c₁.Compatible c₂) :
    c₁.inter c₂ ≤ c₁ := by
  rw [h.inter_comm]
  exact (compatible_symm h).inter_le_right

/-- Any common subface of `c₁` and `c₂` is a subface of `c₁.inter c₂`. -/
theorem le_inter {d c₁ c₂ : Subcube ι} (hd₁ : d ≤ c₁) (hd₂ : d ≤ c₂) : d ≤ c₁.inter c₂ := by
  intro i b h
  rw [inter_apply] at h
  cases hc₁ : c₁ i with
  | none =>
    rw [hc₁, Option.none_or] at h
    exact hd₂ i b h
  | some b₁ =>
    rw [hc₁, Option.some_or] at h
    exact hd₁ i b (hc₁.trans h)

/-- For compatible subcubes `c₁` and `c₂`, any common lower bound lies below `c₁.inter c₂`. -/
theorem Compatible.le_inter {d c₁ c₂ : Subcube ι} (h : c₁.Compatible c₂)
    (hd₁ : d ≤ c₁) (hd₂ : d ≤ c₂) : d ≤ c₁.inter c₂ := by
  rw [h.inter_comm]
  exact Subcube.le_inter hd₂ hd₁

/-- For compatible subcubes `c₁` and `c₂`, `c₁.inter c₂` is the greatest lower bound of
`{c₁, c₂}`. -/
theorem Compatible.isGLB_inter {c₁ c₂ : Subcube ι} (h : c₁.Compatible c₂) :
    IsGLB {c₁, c₂} (c₁.inter c₂) := by
  refine ⟨?_, ?_⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨Subcube.inter_le_left c₁ c₂, h.inter_le_right⟩
  · intro d hd
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hd
    exact Subcube.le_inter hd.1 hd.2

/-- When `c₁` and `c₂` are compatible, the vertex set of `c₁.inter c₂` is `c₁.verts ∩ c₂.verts`. -/
theorem Compatible.verts_inter {c₁ c₂ : Subcube ι} (h : c₁.Compatible c₂) :
    (c₁.inter c₂).verts = c₁.verts ∩ c₂.verts := by
  refine Set.Subset.antisymm
    (Set.subset_inter (le_iff_verts_subset.mp (Subcube.inter_le_left c₁ c₂))
      (le_iff_verts_subset.mp h.inter_le_right)) ?_
  rintro x ⟨hx₁, hx₂⟩ i b hinter
  rw [inter_apply] at hinter
  cases hc₁ : c₁ i with
  | none =>
    rw [hc₁, Option.none_or] at hinter
    exact hx₂ i b hinter
  | some b₁ =>
    rw [hc₁, Option.some_or] at hinter
    exact hx₁ i b (hc₁.trans hinter)

/-- Two subcubes are compatible if and only if their vertex sets have nonempty intersection. -/
theorem compatible_iff_verts_inter_nonempty {c₁ c₂ : Subcube ι} :
    c₁.Compatible c₂ ↔ (c₁.verts ∩ c₂.verts).Nonempty := by
  constructor
  · intro h
    rw [← h.verts_inter]
    exact (c₁.inter c₂).verts_nonempty
  · rintro ⟨x, hx₁, hx₂⟩ i b₁ b₂ h₁ h₂
    exact (hx₁ i b₁ h₁).symm.trans (hx₂ i b₂ h₂)

/-- Binary meet operation on `WithBot (Subcube ι)`: `⊥` is absorbing, compatible subcubes meet at
`↑(c₁.inter c₂)`, and incompatible subcubes meet at `⊥`. -/
@[instance_reducible]
noncomputable def withBotInf : WithBot (Subcube ι) → WithBot (Subcube ι) → WithBot (Subcube ι)
  | ⊥, _ => ⊥
  | _, ⊥ => ⊥
  | (c₁ : Subcube ι), (c₂ : Subcube ι) =>
    @ite _ (c₁.Compatible c₂) (Classical.propDecidable _) (↑(c₁.inter c₂)) ⊥

/-- Metropolis–Rota bounded face lattice on `WithBot (Subcube ι)`, adjoining an empty bottom face
`⊥` to `Subcube ι`. -/
noncomputable instance instLatticeWithBot : Lattice (WithBot (Subcube ι)) where
  inf := withBotInf
  inf_le_left
    | ⊥, _ => bot_le
    | (_ : Subcube ι), ⊥ => bot_le
    | (c₁ : Subcube ι), (c₂ : Subcube ι) => by
      change @ite (WithBot (Subcube ι)) (c₁.Compatible c₂) (Classical.propDecidable _)
        (↑(c₁.inter c₂)) ⊥ ≤ ↑c₁
      split_ifs with h
      · exact WithBot.coe_le_coe.mpr (inter_le_left c₁ c₂)
      · exact bot_le
  inf_le_right
    | ⊥, _ => bot_le
    | (_ : Subcube ι), ⊥ => bot_le
    | (c₁ : Subcube ι), (c₂ : Subcube ι) => by
      change @ite (WithBot (Subcube ι)) (c₁.Compatible c₂) (Classical.propDecidable _)
        (↑(c₁.inter c₂)) ⊥ ≤ ↑c₂
      split_ifs with h
      · exact WithBot.coe_le_coe.mpr h.inter_le_right
      · exact bot_le
  le_inf
    | ⊥, _, _, _, _ => bot_le
    | (d : Subcube ι), ⊥, _, hzx, _ => (WithBot.not_coe_le_bot d hzx).elim
    | (d : Subcube ι), (_ : Subcube ι), ⊥, _, hzy => (WithBot.not_coe_le_bot d hzy).elim
    | (d : Subcube ι), (c₁ : Subcube ι), (c₂ : Subcube ι), hzx, hzy => by
      have hd₁ : d ≤ c₁ := WithBot.coe_le_coe.mp hzx
      have hd₂ : d ≤ c₂ := WithBot.coe_le_coe.mp hzy
      change (↑d : WithBot (Subcube ι)) ≤ @ite (WithBot (Subcube ι)) (c₁.Compatible c₂)
        (Classical.propDecidable _) (↑(c₁.inter c₂)) ⊥
      rw [ite_eq_left (compatible_of_le_of_le hd₁ hd₂)]
      exact WithBot.coe_le_coe.mpr (le_inter hd₁ hd₂)

/-- In `WithBot (Subcube ι)`, the meet of two compatible coerced subcubes is `↑(c₁.inter c₂)`. -/
theorem coe_inf_coe_of_compatible {c₁ c₂ : Subcube ι} (h : c₁.Compatible c₂) :
    (c₁ : WithBot (Subcube ι)) ⊓ (c₂ : WithBot (Subcube ι)) = ↑(c₁.inter c₂) := by
  change @ite (WithBot (Subcube ι)) (c₁.Compatible c₂) (Classical.propDecidable _)
    (↑(c₁.inter c₂)) ⊥ = ↑(c₁.inter c₂)
  exact ite_eq_left h

/-- In `WithBot (Subcube ι)`, the meet of two incompatible coerced subcubes is `⊥`. -/
theorem coe_inf_coe_of_not_compatible {c₁ c₂ : Subcube ι} (h : ¬ c₁.Compatible c₂) :
    (c₁ : WithBot (Subcube ι)) ⊓ (c₂ : WithBot (Subcube ι)) = ⊥ := by
  change @ite (WithBot (Subcube ι)) (c₁.Compatible c₂) (Classical.propDecidable _)
    (↑(c₁.inter c₂)) ⊥ = ⊥
  exact ite_eq_right h

/-- In `WithBot (Subcube ι)`, the meet of two coerced subcubes is `⊥` if and only if they are
incompatible. -/
@[simp] theorem coe_inf_coe_eq_bot_iff {c₁ c₂ : Subcube ι} :
    (c₁ : WithBot (Subcube ι)) ⊓ (c₂ : WithBot (Subcube ι)) = ⊥ ↔ ¬ c₁.Compatible c₂ := by
  by_cases h : c₁.Compatible c₂
  · rw [coe_inf_coe_of_compatible h]
    exact ⟨fun hb ↦ (WithBot.coe_ne_bot hb).elim, fun hn ↦ (hn h).elim⟩
  · rw [coe_inf_coe_of_not_compatible h]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

end MetropolisRotaLattice

end Subcube
