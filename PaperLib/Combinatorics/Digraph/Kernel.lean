module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.MetricGirth
public import PaperLib.Combinatorics.Digraph.RootedForest

import PaperLib.Combinatorics.Digraph.OutForest

/-!
# Stable Sets, `k`-Kernels, Spanning Arborescences, and Quasi-Kernel Conjectures

Stable vertex sets (`Digraph.IsStableSet`), closed out-neighborhoods and closed out-images
(`Digraph.closedOutNeighborhood`, `Digraph.closedOutImage`), `k`-step covering and `k`-kernels
(`Digraph.StepCovers`, `Digraph.IsStepKernel`), the von Neumann–Morgenstern and Chvátal–Lovász
theorems, spanning rooted arborescences for quasi-strongly connected digraphs, and the standard Lean
axioms
conjectures and reductions of Erdős–Székely / Kostochka–Yancey, Gutin–Koh–Tay–Yeo, and Spiro.

## Main declarations

- `Digraph.IsStableSet`, `Digraph.closedOutNeighborhood`, `Digraph.closedOutImage`,
  `Digraph.StepCovers`, `Digraph.IsStepKernel`, `Digraph.Iso.isStepKernel_image_iff`
- `Digraph.IsAcyclic.existsUnique_isStepKernel_one`, `Digraph.acyclicKernel`,
  `Digraph.IsLoopless.exists_isStepKernel_two`,
  `Digraph.isQuasiStronglyConnected_iff_exists_isRootedTree_le`
- `Digraph.SmallQuasiKernelConjecture`, `Digraph.smallQuasiKernelConjecture_iff_isOriented`,
  `Digraph.WeightedLargeQuasiKernelConjecture`, `Digraph.LargeClosedQuasiKernelConjecture`,
  `Digraph.SmallQuasiKernelConjecture.weightedLargeQuasiKernelConjecture`,
  `Digraph.SpiroStrongKernelConjectureAt`, `Digraph.SpiroStrongKernelConjecture`

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *Distant digraph domination*, arXiv:2409.05039 (2024)
  (source licensed under CC BY 4.0).
-/

public section
open Finset Function Relation
namespace Digraph

/-! ### 1. Stable vertex sets -/
section StableSet
variable {V W : Type*}
/-- `X : Set V` is a stable set of `D` if no directed arc of `D` has both endpoints in `X`
(forbidding self-loops `D.Adj v v` as well as arcs between distinct vertices). -/
@[expose] def IsStableSet (D : Digraph V) (X : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, v ∈ X → ¬ D.Adj u v

lemma isStableSet_def (D : Digraph V) (X : Set V) :
    D.IsStableSet X = ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, v ∈ X → ¬ D.Adj u v := rfl

@[grind =] theorem isStableSet_iff {D : Digraph V} {X : Set V} :
    D.IsStableSet X ↔ ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, v ∈ X → ¬ D.Adj u v := .rfl

theorem IsStableSet.not_adj {D : Digraph V} {X : Set V} (h : D.IsStableSet X) {u v : V}
    (hu : u ∈ X) (hv : v ∈ X) : ¬ D.Adj u v := h hu hv

@[simp] theorem isStableSet_empty (D : Digraph V) : D.IsStableSet ∅ := fun _ hu ↦ hu.elim

@[simp] theorem isStableSet_singleton_iff {D : Digraph V} {v : V} :
    D.IsStableSet {v} ↔ ¬ D.Adj v v := by simp [isStableSet_iff]

@[simp] theorem isStableSet_bot (X : Set V) : (⊥ : Digraph V).IsStableSet X := fun _ _ _ _ h ↦ h

theorem IsLoopless.isStableSet_singleton {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    D.IsStableSet {v} := isStableSet_singleton_iff.mpr (hD v)

theorem IsStableSet.subset {D : Digraph V} {X Y : Set V} (hY : D.IsStableSet Y) (hXY : X ⊆ Y) :
    D.IsStableSet X := fun _ hu _ hv ↦ hY (hXY hu) (hXY hv)

theorem IsStableSet.anti {D₁ D₂ : Digraph V} {X : Set V} (hle : D₁ ≤ D₂) (h : D₂.IsStableSet X) :
    D₁.IsStableSet X := fun _ hu _ hv hadj ↦ h hu hv (hle hadj)

@[simp] theorem isStableSet_reverse_iff {D : Digraph V} {X : Set V} :
    D.reverse.IsStableSet X ↔ D.IsStableSet X :=
  ⟨fun h _ hu _ hv huv ↦ h hv hu huv, fun h _ hu _ hv huv ↦ h hv hu huv⟩

/-- In a loopless digraph `D`, `X` is stable iff independent in `D.toSimpleGraphInclusive`. -/
theorem IsLoopless.isStableSet_iff_isIndepSet_toSimpleGraphInclusive {D : Digraph V}
    (hD : D.IsLoopless) {X : Set V} : D.IsStableSet X ↔ D.toSimpleGraphInclusive.IsIndepSet X := by
  rw [SimpleGraph.isIndepSet_iff, isStableSet_iff]
  exact ⟨fun h u hu v hv _ ⟨_, hor⟩ ↦ hor.elim (h hu hv) (h hv hu),
    fun h u hu v hv huv ↦ h hu hv (hD.ne_of_adj huv) ⟨hD.ne_of_adj huv, .inl huv⟩⟩

/-- `Y : Set S` is stable in `D.induce S` iff `(↑) '' Y` is stable in `D`. -/
theorem isStableSet_induce_iff {D : Digraph V} {S : Set V} {Y : Set S} :
    (D.induce S).IsStableSet Y ↔ D.IsStableSet ((↑) '' Y) :=
  ⟨by rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab; exact h ha hb (induce_adj.mpr hab),
   fun h a ha b hb hab ↦ h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (induce_adj.mp hab)⟩

/-- Digraph isomorphisms preserve and reflect stable sets under set image. -/
theorem Iso.isStableSet_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {X : Set V} :
    E.IsStableSet (φ '' X) ↔ D.IsStableSet X :=
  ⟨fun h u hu v hv huv ↦ h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (φ.map_rel_iff.mpr huv),
   by rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv; exact h hu hv (φ.map_rel_iff.mp huv)⟩
end StableSet

/-! ### 2. Closed out-neighborhoods and closed out-images -/
section ClosedOutNeighborhood
variable {V W : Type*}
/-- The closed out-neighborhood `{w | w = v ∨ D.Adj v w}` of a vertex `v` in `D`. -/
@[expose] def closedOutNeighborhood (D : Digraph V) (v : V) : Set V :=
  insert v (D.outNeighborSet v)

lemma closedOutNeighborhood_def (D : Digraph V) (v : V) :
    D.closedOutNeighborhood v = insert v (D.outNeighborSet v) := rfl

@[simp, grind =] theorem mem_closedOutNeighborhood_iff {D : Digraph V} {v w : V} :
    w ∈ D.closedOutNeighborhood v ↔ w = v ∨ D.Adj v w := .rfl

theorem self_mem_closedOutNeighborhood (D : Digraph V) (v : V) :
    v ∈ D.closedOutNeighborhood v := .inl rfl

theorem mem_closedOutNeighborhood_of_adj {D : Digraph V} {v w : V} (h : D.Adj v w) :
    w ∈ D.closedOutNeighborhood v := .inr h

@[simp] theorem closedOutNeighborhood_bot (v : V) :
    (⊥ : Digraph V).closedOutNeighborhood v = {v} := by ext w; simp

@[simp] theorem closedOutNeighborhood_top (v : V) :
    (⊤ : Digraph V).closedOutNeighborhood v = Set.univ := by ext w; simp

@[simp] theorem closedOutNeighborhood_reverse (D : Digraph V) (v : V) :
    D.reverse.closedOutNeighborhood v = D.closedInNeighborhood v := rfl

@[gcongr, mono] theorem closedOutNeighborhood_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    D₁.closedOutNeighborhood v ⊆ D₂.closedOutNeighborhood v :=
  fun _ hw ↦ hw.elim .inl fun hadj ↦ .inr (h hadj)

/-- The closed out-image `X ∪ D.outImage X` ($N^+_D[X]$) of a vertex subset `X` in `D`. -/
@[expose] def closedOutImage (D : Digraph V) (X : Set V) : Set V := X ∪ D.outImage X

lemma closedOutImage_def (D : Digraph V) (X : Set V) : D.closedOutImage X = X ∪ D.outImage X := rfl

@[grind =] theorem mem_closedOutImage_iff {D : Digraph V} {X : Set V} {y : V} :
    y ∈ D.closedOutImage X ↔ y ∈ X ∨ ∃ x ∈ X, D.Adj x y := .rfl

theorem subset_closedOutImage (D : Digraph V) (X : Set V) :
    X ⊆ D.closedOutImage X := Set.subset_union_left

theorem outImage_subset_closedOutImage (D : Digraph V) (X : Set V) :
    D.outImage X ⊆ D.closedOutImage X := Set.subset_union_right

@[simp] theorem closedOutImage_empty (D : Digraph V) :
    D.closedOutImage ∅ = ∅ := by simp [closedOutImage_def]

@[simp] theorem closedOutImage_singleton (D : Digraph V) (v : V) :
    D.closedOutImage {v} = D.closedOutNeighborhood v := by
  ext w; simp [closedOutImage_def, closedOutNeighborhood_def]

/-- `D.closedOutImage X` is the indexed union of `D.closedOutNeighborhood x` over `x ∈ X`. -/
theorem closedOutImage_eq_biUnion (D : Digraph V) (X : Set V) :
    D.closedOutImage X = ⋃ x ∈ X, D.closedOutNeighborhood x := by
  ext y; simp only [mem_closedOutImage_iff, Set.mem_iUnion, mem_closedOutNeighborhood_iff,
    exists_prop]
  exact ⟨fun h ↦ h.elim (fun hy ↦ ⟨y, hy, .inl rfl⟩) (fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, .inr hxy⟩),
    fun ⟨x, hx, h⟩ ↦ h.elim (fun hy ↦ .inl (hy ▸ hx)) (fun hxy ↦ .inr ⟨x, hx, hxy⟩)⟩

/-- `Digraph.closedOutImage` distributes over binary unions. -/
theorem closedOutImage_union (D : Digraph V) (X Y : Set V) :
    D.closedOutImage (X ∪ Y) = D.closedOutImage X ∪ D.closedOutImage Y := by
  rw [closedOutImage_def, outImage_union, closedOutImage_def, closedOutImage_def,
    Set.union_union_union_comm]

theorem closedOutImage_mono_left {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (X : Set V) :
    D₁.closedOutImage X ⊆ D₂.closedOutImage X :=
  fun _ hy ↦ hy.elim .inl fun ⟨x, hx, hxy⟩ ↦ .inr ⟨x, hx, h hxy⟩

theorem closedOutImage_mono_right (D : Digraph V) {X Y : Set V} (h : X ⊆ Y) :
    D.closedOutImage X ⊆ D.closedOutImage Y :=
  fun _ hy ↦ hy.elim (fun hx ↦ .inl (h hx)) fun ⟨x, hx, hxy⟩ ↦ .inr ⟨x, h hx, hxy⟩

/-- Digraph isomorphisms intertwine `Digraph.closedOutImage` with set image. -/
theorem Iso.image_closedOutImage {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (X : Set V) :
    φ '' D.closedOutImage X = E.closedOutImage (φ '' X) := by
  rw [closedOutImage_def, Set.image_union, ← φ.outImage_image, closedOutImage_def]
end ClosedOutNeighborhood

/-! ### 3. `k`-step covering and `k`-kernels -/
section StepKernels
variable {V W : Type*}
/-- `X` `k`-step covers `Y` in `D` if every `y ∈ Y` satisfies `∃ x ∈ X, D.edist x y ≤ k`. -/
@[expose] def StepCovers (D : Digraph V) (k : ℕ) (X Y : Set V) : Prop :=
  ∀ ⦃y⦄, y ∈ Y → ∃ x ∈ X, D.edist x y ≤ (k : ℕ∞)

lemma stepCovers_def (D : Digraph V) (k : ℕ) (X Y : Set V) :
    D.StepCovers k X Y = ∀ ⦃y⦄, y ∈ Y → ∃ x ∈ X, D.edist x y ≤ (k : ℕ∞) := rfl

@[grind =] theorem stepCovers_iff {D : Digraph V} {k : ℕ} {X Y : Set V} :
    D.StepCovers k X Y ↔ ∀ ⦃y⦄, y ∈ Y → ∃ x ∈ X, D.edist x y ≤ (k : ℕ∞) := .rfl

/-- `D.StepCovers k X Y` via simple directed paths of length at most `k`. -/
theorem stepCovers_iff_exists_isPath {D : Digraph V} {k : ℕ} {X Y : Set V} : D.StepCovers k X Y ↔
    ∀ ⦃y⦄, y ∈ Y → ∃ x ∈ X, ∃ p : TauCeti.ArrowWalk D.AdjHom x y, p.IsPath ∧ p.length ≤ k := by
  simp_rw [stepCovers_iff, edist_le_iff_exists_isPath]

/-- `D.StepCovers k X Y` via directed walks of length at most `k`. -/
theorem stepCovers_iff_exists_arrowWalk {D : Digraph V} {k : ℕ} {X Y : Set V} :
    D.StepCovers k X Y ↔
      ∀ ⦃y⦄, y ∈ Y → ∃ x ∈ X, ∃ p : TauCeti.ArrowWalk D.AdjHom x y, p.length ≤ k := by
  simp_rw [stepCovers_iff, edist_le_iff_exists_arrowWalk]

@[simp] theorem stepCovers_zero_iff {D : Digraph V} {X Y : Set V} : D.StepCovers 0 X Y ↔ Y ⊆ X := by
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ⟨y, h hy, by simp⟩⟩; obtain ⟨x, hx, hle⟩ := h hy
  have h0 : D.edist x y = 0 := nonpos_iff_eq_zero.mp (by simpa using hle)
  exact (edist_eq_zero_iff.mp h0) ▸ hx

/-- `X` `1`-step covers `Y` in `D` iff `Y ⊆ D.closedOutImage X`. -/
theorem stepCovers_one_iff {D : Digraph V} {X Y : Set V} :
    D.StepCovers 1 X Y ↔ Y ⊆ D.closedOutImage X := by
  rw [stepCovers_iff_exists_arrowWalk]; refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨x, hx, p, hp⟩ := h hy; cases p with
    | nil => exact .inl hx
    | @cons u _ q e =>
      have hq : TauCeti.ArrowWalk.length q = 0 := by
        change TauCeti.ArrowWalk.length q + 1 ≤ 1 at hp; omega
      exact .inr ⟨x, hx, (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ x u q hq) ▸ e.down⟩
  · rcases h hy with hyX | ⟨x, hx, hxy⟩
    exacts [⟨y, hyX, TauCeti.ArrowWalk.nil y, Nat.zero_le 1⟩,
      ⟨x, hx, (TauCeti.ArrowWalk.nil x).cons ⟨hxy⟩, le_rfl⟩]

/-- `X` `2`-step covers `Y` in `D` iff every `y ∈ Y` is in `X`, has an in-neighbor in `X`, or is
reached from `X` in two directed arcs. -/
theorem stepCovers_two_iff {D : Digraph V} {X Y : Set V} : D.StepCovers 2 X Y ↔
    ∀ y ∈ Y, y ∈ X ∨ (∃ x ∈ X, D.Adj x y) ∨ ∃ x ∈ X, ∃ u : V, D.Adj x u ∧ D.Adj u y := by
  rw [stepCovers_iff_exists_arrowWalk]; refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨x, hx, p, hp⟩ := h hy; cases p with
    | nil => exact .inl hx
    | @cons u _ q e => cases q with
      | nil => exact .inr (.inl ⟨x, hx, e.down⟩)
      | @cons w _ r e' =>
        have hr : TauCeti.ArrowWalk.length r = 0 := by
          change TauCeti.ArrowWalk.length r + 1 + 1 ≤ 2 at hp; omega
        exact .inr (.inr ⟨x, hx, u,
          (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ x w r hr) ▸ e'.down, e.down⟩)
  · rcases h y hy with hyX | ⟨x, hx, hxy⟩ | ⟨x, hx, u, hxu, huy⟩
    exacts [⟨y, hyX, TauCeti.ArrowWalk.nil y, Nat.zero_le 2⟩,
      ⟨x, hx, (TauCeti.ArrowWalk.nil x).cons ⟨hxy⟩, Nat.one_le_ofNat⟩,
      ⟨x, hx, ((TauCeti.ArrowWalk.nil x).cons ⟨hxu⟩).cons ⟨huy⟩, le_rfl⟩]

@[simp] theorem stepCovers_empty_right (D : Digraph V) (k : ℕ) (X : Set V) :
    D.StepCovers k X ∅ := fun _ hy ↦ hy.elim

theorem stepCovers_self (D : Digraph V) (k : ℕ) (X : Set V) :
    D.StepCovers k X X := fun x hx ↦ ⟨x, hx, by simp⟩

@[simp] theorem stepCovers_empty_left_iff {D : Digraph V} {k : ℕ} {Y : Set V} :
    D.StepCovers k ∅ Y ↔ Y = ∅ :=
  ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun _ hy ↦ (h hy).choose_spec.1,
   fun h ↦ h ▸ stepCovers_empty_right D k ∅⟩

theorem StepCovers.mono_deg {D : Digraph V} {k₁ k₂ : ℕ} {X Y : Set V} (hk : k₁ ≤ k₂)
    (h : D.StepCovers k₁ X Y) : D.StepCovers k₂ X Y :=
  fun _ hy ↦ let ⟨x, hx, hle⟩ := h hy; ⟨x, hx, hle.trans (Nat.cast_le.mpr hk)⟩

theorem StepCovers.mono_left {D : Digraph V} {k : ℕ} {X₁ X₂ Y : Set V} (hX : X₁ ⊆ X₂)
    (h : D.StepCovers k X₁ Y) : D.StepCovers k X₂ Y :=
  fun _ hy ↦ let ⟨x, hx, hle⟩ := h hy; ⟨x, hX hx, hle⟩

theorem StepCovers.mono_right {D : Digraph V} {k : ℕ} {X Y₁ Y₂ : Set V} (hY : Y₂ ⊆ Y₁)
    (h : D.StepCovers k X Y₁) : D.StepCovers k X Y₂ := fun _ hy ↦ h (hY hy)

theorem StepCovers.mono_digraph {D₁ D₂ : Digraph V} {k : ℕ} {X Y : Set V} (hD : D₁ ≤ D₂)
    (h : D₁.StepCovers k X Y) : D₂.StepCovers k X Y :=
  fun y hy ↦ let ⟨x, hx, hle⟩ := h hy; ⟨x, hx, (edist_anti hD x y).trans hle⟩

theorem StepCovers.union {D : Digraph V} {k : ℕ} {X Y₁ Y₂ : Set V}
    (h₁ : D.StepCovers k X Y₁) (h₂ : D.StepCovers k X Y₂) : D.StepCovers k X (Y₁ ∪ Y₂) :=
  fun _ hy ↦ hy.elim (fun h ↦ h₁ h) (fun h ↦ h₂ h)

/-- Transitivity of step covering via the directed triangle inequality. -/
theorem StepCovers.trans {D : Digraph V} {k₁ k₂ : ℕ} {X Y Z : Set V}
    (h₁ : D.StepCovers k₁ X Y) (h₂ : D.StepCovers k₂ Y Z) : D.StepCovers (k₁ + k₂) X Z :=
  fun z hz ↦ let ⟨y, hy, hyz⟩ := h₂ hz; let ⟨x, hx, hxy⟩ := h₁ hy
    ⟨x, hx, (D.edist_triangle x y z).trans (Nat.cast_add (R := ℕ∞) k₁ k₂ ▸ add_le_add hxy hyz)⟩

/-- Lifting `StepCovers` from `D.induce S` to the ambient digraph `D`. -/
theorem StepCovers.image_val_of_induce {D : Digraph V} {S : Set V} {k : ℕ} {X Y : Set S}
    (h : (D.induce S).StepCovers k X Y) : D.StepCovers k ((↑) '' X) ((↑) '' Y) := by
  let ι : (D.induce S).Hom D := ⟨Subtype.val, fun hadj ↦ induce_adj.mp hadj⟩
  rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, hle⟩ := h hy
  exact ⟨x.val, ⟨x, hx, rfl⟩, (Hom.edist_le ι x y).trans hle⟩

/-- `K` is a `k`-kernel of `D` if `K` is stable in `D` and `k`-step covers `Set.univ` in `D`. -/
@[expose] def IsStepKernel (D : Digraph V) (k : ℕ) (K : Set V) : Prop :=
  D.IsStableSet K ∧ D.StepCovers k K Set.univ

lemma isStepKernel_def (D : Digraph V) (k : ℕ) (K : Set V) :
    D.IsStepKernel k K = (D.IsStableSet K ∧ D.StepCovers k K Set.univ) := rfl

@[grind =] theorem isStepKernel_iff {D : Digraph V} {k : ℕ} {K : Set V} :
    D.IsStepKernel k K ↔ D.IsStableSet K ∧ D.StepCovers k K Set.univ := .rfl

theorem IsStepKernel.isStableSet {D : Digraph V} {k : ℕ} {K : Set V}
    (h : D.IsStepKernel k K) : D.IsStableSet K := h.1

theorem IsStepKernel.stepCovers {D : Digraph V} {k : ℕ} {K : Set V}
    (h : D.IsStepKernel k K) : D.StepCovers k K Set.univ := h.2

theorem IsStepKernel.mono_deg {D : Digraph V} {k₁ k₂ : ℕ} {K : Set V} (hk : k₁ ≤ k₂)
    (h : D.IsStepKernel k₁ K) : D.IsStepKernel k₂ K := ⟨h.1, h.2.mono_deg hk⟩

/-- Every source of `D` belongs to every `k`-kernel of `D`. -/
theorem IsStepKernel.mem_of_isSource {D : Digraph V} {k : ℕ} {K : Set V}
    (hK : D.IsStepKernel k K) {v : V} (hv : D.IsSource v) : v ∈ K := by
  obtain ⟨x, hx, hle⟩ := hK.stepCovers (Set.mem_univ v)
  exact (hv.eq_of_reflTransGen
    (edist_ne_top_iff_reflTransGen.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle))) ▸ hx

/-- Lifting a `k`-kernel `Y` of `D.induce S` gives a stable set `k`-step covering `S` in `D`. -/
theorem IsStepKernel.image_val_of_induce {D : Digraph V} {S : Set V} {k : ℕ} {Y : Set S}
    (h : (D.induce S).IsStepKernel k Y) :
    D.IsStableSet ((↑) '' Y) ∧ D.StepCovers k ((↑) '' Y) S :=
  ⟨isStableSet_induce_iff.mp h.isStableSet,
    by simpa only [Subtype.coe_image_univ] using h.stepCovers.image_val_of_induce⟩

/-- `K` is a `0`-kernel of `D` iff `K = Set.univ` and `D = ⊥`. -/
theorem isStepKernel_zero_iff {D : Digraph V} {K : Set V} :
    D.IsStepKernel 0 K ↔ K = Set.univ ∧ D = ⊥ := by
  rw [isStepKernel_iff, stepCovers_zero_iff, Set.univ_subset_iff]
  refine ⟨fun ⟨hst, hK⟩ ↦ ⟨hK, ?_⟩, fun ⟨hK, hD⟩ ↦ ⟨hD ▸ isStableSet_bot K, hK⟩⟩
  ext u v; simp only [bot_adj, iff_false]; exact hst (hK ▸ Set.mem_univ u) (hK ▸ Set.mem_univ v)

/-- `K` is a `1`-kernel of `D` iff `K` is stable in `D` and `D.closedOutImage K = Set.univ`. -/
theorem isStepKernel_one_iff {D : Digraph V} {K : Set V} :
    D.IsStepKernel 1 K ↔ D.IsStableSet K ∧ D.closedOutImage K = Set.univ := by
  rw [isStepKernel_iff, stepCovers_one_iff, Set.univ_subset_iff]

/-- Any `1`-kernel `K` satisfies `x ∈ K ↔ ∀ u, D.Adj u x → u ∉ K`. -/
theorem IsStepKernel.mem_iff_of_one {D : Digraph V} {K : Set V} (hK : D.IsStepKernel 1 K)
    {x : V} : x ∈ K ↔ ∀ u : V, D.Adj u x → u ∉ K := by
  refine ⟨fun hx u hux hu ↦ hK.isStableSet hu hx hux, fun hall ↦ ?_⟩
  rcases (isStepKernel_one_iff.mp hK).2 ▸ Set.mem_univ x with hx | ⟨u, hu, hux⟩
  exacts [hx, (hall u hux hu).elim]

/-- Digraph isomorphisms preserve and reflect `k`-kernels under set image. -/
theorem Iso.isStepKernel_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ}
    {K : Set V} : E.IsStepKernel k (φ '' K) ↔ D.IsStepKernel k K := by
  rw [isStepKernel_iff, isStepKernel_iff, φ.isStableSet_image_iff]
  refine and_congr_right' ⟨fun h y _ ↦ ?_, fun h w _ ↦ ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := h (Set.mem_univ (φ y)); exact ⟨x, hx, φ.edist_eq x y ▸ hle⟩
  · obtain ⟨y, rfl⟩ := φ.surjective w; obtain ⟨x, hx, hle⟩ := h (Set.mem_univ y)
    exact ⟨φ x, ⟨x, hx, rfl⟩, (φ.edist_eq x y).symm ▸ hle⟩
end StepKernels
/-! ### 4. von Neumann–Morgenstern and Chvátal–Lovász theorems -/
section ClassicalKernelTheorems
universe u
variable {V : Type u}
private lemma card_compl_closedOutNeighborhood_lt [Finite V] (D : Digraph V) (v : V) :
    Nat.card ((D.closedOutNeighborhood v)ᶜ : Set V) < Nat.card V := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  refine Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hS ↦ ?_) Set.finite_univ
  exact (hS ▸ Set.mem_univ v : v ∈ (D.closedOutNeighborhood v)ᶜ)
    (D.self_mem_closedOutNeighborhood v)

/-- **von Neumann–Morgenstern kernel theorem**: every acyclic digraph on a finite vertex type `V`
admits a unique `1`-kernel. -/
theorem IsAcyclic.existsUnique_isStepKernel_one [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    ∃! K : Set V, D.IsStepKernel 1 K := by
  have : IsTrans V (TransGen D.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen D.Adj) := ⟨hD⟩
  have hwf : WellFounded (TransGen D.Adj) := Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj)
  let inKer : V → Prop := hwf.fix fun x rec ↦ ∀ u (hux : D.Adj u x), ¬ rec u (.single hux)
  have hinKer_iff : ∀ x : V, inKer x ↔ ∀ u : V, D.Adj u x → ¬ inKer u := fun x ↦
    Eq.to_iff (hwf.fix_eq (fun x rec ↦ ∀ u (hux : D.Adj u x), ¬ rec u (.single hux)) x)
  let K : Set V := {x | inKer x}; have hK : D.IsStepKernel 1 K := by
    rw [isStepKernel_one_iff]; refine ⟨fun u hu x hx hux ↦ (hinKer_iff x).mp hx u hux hu,
      Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    by_cases hx : x ∈ K; · exact .inl hx
    have hnot : ¬ ∀ u : V, D.Adj u x → ¬ inKer u := mt (hinKer_iff x).mpr hx
    push Not at hnot; obtain ⟨u, hux, hu⟩ := hnot; exact .inr ⟨u, hu, hux⟩
  refine ⟨K, hK, fun K' hK' ↦ Set.ext fun x ↦
    hwf.induction (C := fun z ↦ z ∈ K' ↔ z ∈ K) x fun y ih ↦ ?_⟩
  rw [hK'.mem_iff_of_one, hK.mem_iff_of_one]
  exact forall_congr' fun u ↦ imp_congr_right fun huy ↦ not_congr (ih u (.single huy))

/-- The canonical unique `1`-kernel of a finite acyclic digraph `D` (`∅` if `¬ D.IsAcyclic`). -/
@[expose] noncomputable def acyclicKernel [Finite V] (D : Digraph V) : Set V :=
  @dite (Set V) D.IsAcyclic (Classical.dec _)
    (fun hD ↦ hD.existsUnique_isStepKernel_one.choose) (fun _ ↦ ∅)

lemma acyclicKernel_def [Finite V] (D : Digraph V) :
    D.acyclicKernel = @dite (Set V) D.IsAcyclic (Classical.dec _)
      (fun hD ↦ hD.existsUnique_isStepKernel_one.choose) (fun _ ↦ ∅) := rfl

/-- For a finite acyclic digraph `D`, `D.acyclicKernel` is a `1`-kernel of `D`. -/
theorem IsAcyclic.isStepKernel_one_acyclicKernel [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.IsStepKernel 1 D.acyclicKernel := by
  rw [acyclicKernel_def, dite_eq_left hD]; exact hD.existsUnique_isStepKernel_one.choose_spec.1

/-- Any `1`-kernel of a finite acyclic digraph `D` equals `D.acyclicKernel`. -/
theorem IsAcyclic.eq_acyclicKernel_of_isStepKernel_one [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {K : Set V} (hK : D.IsStepKernel 1 K) : K = D.acyclicKernel := by
  rw [acyclicKernel_def, dite_eq_left hD]; exact hD.existsUnique_isStepKernel_one.choose_spec.2 K hK

/-- On a finite acyclic digraph `D`, `K` is a `1`-kernel iff `K = D.acyclicKernel`. -/
theorem IsAcyclic.isStepKernel_one_iff_eq_acyclicKernel [Finite V] {D : Digraph V}
    (hD : D.IsAcyclic) {K : Set V} : D.IsStepKernel 1 K ↔ K = D.acyclicKernel :=
  ⟨hD.eq_acyclicKernel_of_isStepKernel_one, fun h ↦ h ▸ hD.isStepKernel_one_acyclicKernel⟩

/-- Recursive membership characterization of `D.acyclicKernel` on a finite acyclic digraph. -/
theorem IsAcyclic.mem_acyclicKernel_iff [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {x : V} :
    x ∈ D.acyclicKernel ↔ ∀ u : V, D.Adj u x → u ∉ D.acyclicKernel :=
  hD.isStepKernel_one_acyclicKernel.mem_iff_of_one

/-- Every source of a finite acyclic digraph `D` belongs to `D.acyclicKernel`. -/
theorem IsAcyclic.mem_acyclicKernel_of_isSource [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    {v : V} (hv : D.IsSource v) : v ∈ D.acyclicKernel :=
  hD.isStepKernel_one_acyclicKernel.mem_of_isSource hv

/-- **Chvátal–Lovász quasi-kernel theorem**: every loopless digraph on a finite vertex type `V`
admits a `2`-kernel. -/
theorem IsLoopless.exists_isStepKernel_two [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    ∃ K : Set V, D.IsStepKernel 2 K := by
  suffices hmain : ∀ (n : ℕ) {W : Type u} [Finite W] {E : Digraph W},
      Nat.card W = n → E.IsLoopless → ∃ K : Set W, E.IsStepKernel 2 K from hmain _ rfl hD
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ E hcard hE; by_cases hne : Nonempty W
    · obtain ⟨v⟩ := hne; let S : Set W := (E.closedOutNeighborhood v)ᶜ
      obtain ⟨Y, hY⟩ := ih (Nat.card S) ((card_compl_closedOutNeighborhood_lt E v).trans_eq hcard)
        rfl (hE.induce S)
      obtain ⟨hst₀, hcov₀⟩ := hY.image_val_of_induce; let K₀ : Set W := (↑) '' Y
      by_cases hadj : ∃ u ∈ K₀, E.Adj u v
      · obtain ⟨u, hu, huv⟩ := hadj; refine ⟨K₀, hst₀, fun w _ ↦ ?_⟩
        by_cases hwS : w ∈ S; · exact hcov₀ hwS
        rcases (by simpa only [S, Set.mem_compl_iff, not_not] using hwS :
            w ∈ E.closedOutNeighborhood v) with rfl | hvw
        exacts [⟨u, hu, (edist_le_of_adj huv).trans Nat.one_le_ofNat⟩,
          ⟨u, hu, (E.edist_triangle u v w).trans
            ((add_le_add (edist_le_of_adj huv) (edist_le_of_adj hvw)).trans le_rfl)⟩]
      · push Not at hadj; refine ⟨insert v K₀, fun a ha b hb hab ↦ ?_, fun w _ ↦ ?_⟩
        · rcases ha with rfl | ha' <;> rcases hb with rfl | ⟨⟨_, hbS⟩, hy, rfl⟩
          exacts [hE _ hab, hbS (.inr hab), hadj a ha' hab, hst₀ ha' ⟨_, hy, rfl⟩ hab]
        · by_cases hwS : w ∈ S; · exact (hcov₀.mono_left (Set.subset_insert v K₀)) hwS
          rcases (by simpa only [S, Set.mem_compl_iff, not_not] using hwS :
              w ∈ E.closedOutNeighborhood v) with rfl | hvw
          exacts [⟨w, .inl rfl, by simp⟩,
            ⟨v, .inl rfl, (edist_le_of_adj hvw).trans Nat.one_le_ofNat⟩]
    · have : IsEmpty W := not_nonempty_iff.mp hne
      exact ⟨∅, isStableSet_empty E, fun w ↦ isEmptyElim w⟩
end ClassicalKernelTheorems
/-! ### 5. Spanning arborescences and quasi-strong connectivity -/
section SpanningArborescences
variable {V : Type*}
/-- A digraph `T` on a finite nonempty vertex type `V` is a rooted tree iff `T` is an oriented tree
and possesses a source `r` reaching every vertex of `V`. -/
theorem isRootedTree_iff_isOrientedTree_and_exists_forall_reflTransGen [Finite V] [Nonempty V]
    {T : Digraph V} : T.IsRootedTree ↔
      T.IsOrientedTree ∧ ∃ r : V, T.IsSource r ∧ ∀ v : V, ReflTransGen T.Adj r v := by
  refine ⟨fun hT ↦ ⟨hT.isOrientedTree, let ⟨r, hr, _⟩ := hT.existsUnique_root; ⟨r, hr⟩⟩,
    fun ⟨hOT, r, hr_src, hr_reach⟩ ↦ ?_⟩; let _ : Fintype V := Fintype.ofFinite V; classical
  have hdeg_r : T.inDegree r = 0 := isSource_iff_inDegree_eq_zero.mp hr_src
  have hdeg_pos : ∀ v ∈ Finset.univ.erase r, 1 ≤ T.inDegree v := fun v hv ↦ by
    cases hr_reach v with
    | refl => exact ((Finset.mem_erase.mp hv).1 rfl).elim
    | @tail u _ _ huv => rw [inDegree_def]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, huv⟩
  have hsum_erase : ∑ v ∈ Finset.univ.erase r, T.inDegree v = (Finset.univ.erase r).card := by
    have h1 := T.sum_inDegree_eq_arcCount; have h3 := hOT.arcCount_add_one_eq_card
    have h2 := Finset.add_sum_erase Finset.univ T.inDegree (Finset.mem_univ r)
    have h4 : (Finset.univ.erase r).card + 1 = Fintype.card V := by
      simpa using Finset.card_erase_add_one (Finset.mem_univ r)
    omega
  have hin_le : ∀ v : V, T.inDegree v ≤ 1 := fun v ↦ by
    by_cases hvr : v = r; · subst hvr; omega
    by_contra hgt
    have hlt : ∑ _w ∈ Finset.univ.erase r, 1 < ∑ w ∈ Finset.univ.erase r, T.inDegree w :=
      Finset.sum_lt_sum hdeg_pos ⟨v, Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩, by omega⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt; omega
  exact ⟨hOT, (isRootedForest_iff_inDegree_le_one.mpr ⟨hOT.isOrientedForest, hin_le⟩).2⟩

/-- **Shortest-path spanning arborescence theorem**: if `r` reaches all of `V` in `D`, then `D`
contains a spanning rooted tree `T ≤ D` with source `r`. -/
theorem exists_isRootedTree_le_of_forall_reflTransGen {D : Digraph V} {r : V}
    (hr : ∀ v : V, ReflTransGen D.Adj r v) :
    ∃ T : Digraph V, T ≤ D ∧ T.IsRootedTree ∧ T.IsSource r := by
  have : Nonempty V := ⟨r⟩; let d : V → ℕ := fun v ↦ (D.edist r v).toNat
  have hd_coe : ∀ v : V, (d v : ℕ∞) = D.edist r v := fun v ↦
    ENat.natCast_toNat (edist_ne_top_iff_reflTransGen.mpr (hr v))
  have hex_par : ∀ v : V, v ≠ r → ∃ u : V, D.Adj u v ∧ d u < d v := fun v hvr ↦ by
    obtain ⟨p, -, hp⟩ := exists_isPath_length_eq_of_edist_eq_coe (hd_coe v).symm; cases p with
    | nil => exact (hvr rfl).elim
    | @cons u _ q e =>
      have hqlen : TauCeti.ArrowWalk.length q + 1 = d v := hp
      have hdu_le := Nat.cast_le.mp ((hd_coe u).trans_le (edist_le_length q))
      exact ⟨u, e.down, by omega⟩
  let T : Digraph V := ⟨fun u v ↦ ∃ hv : v ≠ r, u = (hex_par v hv).choose⟩
  have hd_lt : ∀ {u v : V}, T.Adj u v → d u < d v := fun ⟨hv, h⟩ ↦ h ▸ (hex_par _ hv).choose_spec.2
  have hT_OF : T.IsOutForest := ⟨fun v hvv ↦ by
      have htr : ∀ {u w : V}, TransGen T.Adj u w → d u < d w := fun h ↦ by
        induction h with | single ha => exact hd_lt ha | tail _ ha ih => exact ih.trans (hd_lt ha)
      exact Nat.lt_irrefl (d v) (htr hvv), by rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl⟩
  have hT_reach : ∀ v : V, ReflTransGen T.Adj r v := by
    suffices hrec : ∀ (m : ℕ) (v : V), d v = m → ReflTransGen T.Adj r v from fun v ↦ hrec _ v rfl
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro v hdv; by_cases hvr : v = r; · exact hvr ▸ .refl
      exact (ih _ (hdv ▸ (hex_par v hvr).choose_spec.2) _ rfl).tail ⟨hvr, rfl⟩
  have hT_qsc : T.IsQuasiStronglyConnected := ⟨r, hT_reach⟩
  exact ⟨T, fun _ _ ⟨hv, h⟩ ↦ h ▸ (hex_par _ hv).choose_spec.1,
    ⟨⟨hT_OF.isOriented, ⟨⟨hT_qsc.preconnected⟩, hT_OF.isAcyclic_toSimpleGraphInclusive⟩⟩,
      hT_OF.inNeighborSet_subsingleton⟩, fun _ ⟨hrr, _⟩ ↦ hrr rfl⟩

/-- `D` on a finite nonempty type `V` is quasi-strongly connected iff it contains a spanning
`IsRootedTree`. -/
theorem isQuasiStronglyConnected_iff_exists_isRootedTree_le [Finite V] [Nonempty V]
    {D : Digraph V} : D.IsQuasiStronglyConnected ↔ ∃ T : Digraph V, T ≤ D ∧ T.IsRootedTree :=
  ⟨fun ⟨_, hr⟩ ↦ let ⟨T, hTD, hT, _⟩ := exists_isRootedTree_le_of_forall_reflTransGen hr
    ⟨T, hTD, hT⟩, fun ⟨_, hTD, hT⟩ ↦ let ⟨r, ⟨_, hreach⟩, _⟩ := hT.existsUnique_root
    ⟨r, fun v ↦ ReflTransGen.mono hTD r v (hreach v)⟩⟩

/-- Every strongly connected digraph on a finite nonempty type contains a spanning rooted tree. -/
theorem IsStronglyConnected.exists_isRootedTree_le [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : ∃ T : Digraph V, T ≤ D ∧ T.IsRootedTree :=
  isQuasiStronglyConnected_iff_exists_isRootedTree_le.mp hD.isQuasiStronglyConnected
end SpanningArborescences
/-! ### 6. Open quasi-kernel conjectures, reductions (under standard Lean axioms), and sharpness
  witnesses -/
section QuasiKernelConjectures
private noncomputable def equivFinNatCard (V : Type*) [Finite V] : V ≃ Fin (Nat.card V) :=
  let _ : Fintype V := Fintype.ofFinite V; Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

private lemma forall_not_isSource_mapEquiv {V W : Type*} {D : Digraph V} (e : V ≃ W)
    (h : ∀ v : V, ¬ D.IsSource v) : ∀ w : W, ¬ (D.mapEquiv e).IsSource w := fun w hw ↦ by
  let φ := D.isoMapEquiv e; have hw' : (D.mapEquiv e).IsSource (φ (e.symm w)) := by
    change (D.mapEquiv e).IsSource (e (e.symm w)); rwa [e.apply_symm_apply]
  exact h (e.symm w) (φ.isSource_iff.mp hw')

private lemma isStepKernel_symm_image_of_mapEquiv {V W : Type*} {D : Digraph V} (e : V ≃ W)
    {k : ℕ} {K' : Set W} (h : (D.mapEquiv e).IsStepKernel k K') :
    D.IsStepKernel k (e.symm '' K') := by
  have hcoe : ((D.isoMapEquiv e).symm : W → V) = e.symm := rfl
  rw [← hcoe]; exact (Iso.isStepKernel_image_iff (D.isoMapEquiv e).symm).mpr h

private lemma closedOutImage_symm_image_mapEquiv {V W : Type*} {D : Digraph V} (e : V ≃ W)
    (K' : Set W) :
    D.closedOutImage (e.symm '' K') = e.symm '' ((D.mapEquiv e).closedOutImage K') := by
  have hcoe : ((D.isoMapEquiv e).symm : W → V) = e.symm := rfl
  rw [← hcoe]; exact (Iso.image_closedOutImage (D.isoMapEquiv e).symm K').symm

/-- **Small Quasi-Kernel Conjecture** (Erdős–Székely 1976; Kostochka–Yancey): every loopless
digraph `D` on `Fin n` with no source admits a `2`-kernel `K` of cardinality at most `n / 2`. -/
@[expose] def SmallQuasiKernelConjecture : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → (∀ v, ¬ D.IsSource v) →
    ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2

lemma smallQuasiKernelConjecture_def : SmallQuasiKernelConjecture =
    ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → (∀ v, ¬ D.IsSource v) →
      ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2 := rfl

@[grind =] theorem smallQuasiKernelConjecture_iff : SmallQuasiKernelConjecture ↔
    ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → (∀ v, ¬ D.IsSource v) →
      ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2 := .rfl

/-- Universe-polymorphic `[Finite V]` equivalence for `SmallQuasiKernelConjecture`. -/
theorem smallQuasiKernelConjecture_iff_finite.{u} : SmallQuasiKernelConjecture ↔
    ∀ (V : Type u) [Finite V] (D : Digraph V), D.IsLoopless → (∀ v, ¬ D.IsSource v) →
      ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  refine ⟨fun h V _ D hl hn ↦ ?_, fun h n D hl hn ↦ ?_⟩
  · let e := equivFinNatCard V; obtain ⟨K', hK', hc⟩ := h _ _
      ((D.isoMapEquiv e).isLoopless_iff.mp hl) (forall_not_isSource_mapEquiv e hn)
    exact ⟨e.symm '' K', isStepKernel_symm_image_of_mapEquiv e hK',
      by rwa [Set.ncard_image_of_injective _ e.symm.injective]⟩
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm; obtain ⟨K', hK', hc⟩ := h _ _
      ((D.isoMapEquiv e).isLoopless_iff.mp hl) (forall_not_isSource_mapEquiv e hn)
    exact ⟨e.symm '' K', isStepKernel_symm_image_of_mapEquiv e hK',
      by simpa [Set.ncard_image_of_injective _ e.symm.injective] using hc⟩

/-- Universe-polymorphic `[Fintype V]` equivalence for `SmallQuasiKernelConjecture`. -/
theorem smallQuasiKernelConjecture_iff_fintype.{u} : SmallQuasiKernelConjecture ↔
    ∀ (V : Type u) [Fintype V] (D : Digraph V), D.IsLoopless → (∀ v, ¬ D.IsSource v) →
      ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  rw [smallQuasiKernelConjecture_iff_finite.{u}]
  refine ⟨fun h V _ D hl hn ↦ by simpa only [Nat.card_eq_fintype_card] using h V D hl hn,
    fun h V _ D hl hn ↦ ?_⟩
  let _ : Fintype V := Fintype.ofFinite V; simpa only [Nat.card_eq_fintype_card] using h V D hl hn

private def symmArcPairs {V : Type*} (D : Digraph V) : Set (V × V) :=
  {p : V × V | D.Adj p.1 p.2 ∧ D.Adj p.2 p.1}

private lemma deleteArc_reduction_step {V : Type} [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) (hnsrc : ∀ x, ¬ D.IsSource x) {u v w : V}
    (huv : D.Adj u v) (hvu : D.Adj v u) (hwu : w ≠ u) (hwv : D.Adj w v)
    (ih : ∀ (W : Type) [Finite W] (E : Digraph W),
      (symmArcPairs E).ncard < (symmArcPairs D).ncard → E.IsLoopless → (∀ x, ¬ E.IsSource x) →
        ∃ K : Set W, E.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card W : ℝ) / 2) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  have hne : u ≠ v := hloop.ne_of_adj huv; let D' := D.deleteArc u v
  have hlt : (symmArcPairs D').ncard < (symmArcPairs D).ncard :=
    Set.ncard_lt_ncard ⟨fun _ hp ↦ ⟨hp.1.1, hp.2.1⟩,
      fun hs ↦ (hs (show (u, v) ∈ symmArcPairs D from ⟨huv, hvu⟩)).1.2 ⟨rfl, rfl⟩⟩ (Set.toFinite _)
  have hnsrc' : ∀ x : V, ¬ D'.IsSource x := fun x hx ↦ by
    by_cases hxv : x = v; · subst hxv; exact hx w ⟨hwv, fun ⟨heq, _⟩ ↦ hwu heq⟩
    have hnot := hnsrc x; rw [isSource_iff] at hnot; push Not at hnot
    obtain ⟨z, hzx⟩ := hnot; exact hx z ⟨hzx, fun ⟨_, heq⟩ ↦ hxv heq⟩
  obtain ⟨K, hK', hcard⟩ := ih V D' hlt (hloop.anti (D.deleteArc_le u v)) hnsrc'
  refine ⟨K, ⟨fun x hx y hy hxy ↦ ?_, hK'.stepCovers.mono_digraph (D.deleteArc_le u v)⟩, hcard⟩
  by_cases hpair : x = u ∧ y = v
  · rcases hpair with ⟨rfl, rfl⟩; exact hK'.isStableSet hy hx ⟨hvu, fun ⟨heq, _⟩ ↦ hne heq.symm⟩
  · exact hK'.isStableSet hx hy ⟨hxy, hpair⟩

private def c4Gadget {V : Type*} (D : Digraph V) (u v : V) :
    Digraph ({x : V // x ≠ u ∧ x ≠ v} ⊕ Fin 4) where
  Adj | .inl x, .inl y => D.Adj x.val y.val | .inl _, .inr _ => False | .inr i, .inr j => j = i + 1
      | .inr i, .inl y => if i = 0 ∨ i = 2 then D.Adj u y.val else D.Adj v y.val

private def c4GadgetSwapIso {V : Type*} (D : Digraph V) (u v : V) :
    (c4Gadget D u v).Iso (c4Gadget D v u) where
  toFun | .inl x => .inl ⟨x.val, x.property.2, x.property.1⟩ | .inr i => .inr (i - 1)
  invFun | .inl x => .inl ⟨x.val, x.property.2, x.property.1⟩ | .inr i => .inr (i + 1)
  left_inv := by rintro (x | i) <;> simp
  right_inv := by rintro (x | i) <;> simp
  map_rel_iff' := by
    rintro (x | i) (y | j)
    · rfl
    · rfl
    · change (if i - 1 = 0 ∨ i - 1 = 2 then D.Adj v y.val else D.Adj u y.val) ↔
        (if i = 0 ∨ i = 2 then D.Adj u y.val else D.Adj v y.val)
      fin_cases i <;> first
        | rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        | rw [ite_eq_left (by decide), ite_eq_right (by decide)]
    · change j - 1 = (i - 1) + 1 ↔ j = i + 1; fin_cases i <;> fin_cases j <;> decide

private lemma c4_subset_classification {C : Set (Fin 4)}
    (hst : ∀ i ∈ C, ∀ j ∈ C, j ≠ i + 1) (hcov : ∀ j : Fin 4, j ∈ C ∨ j - 1 ∈ C ∨ j - 2 ∈ C) :
    C = {0, 2} ∨ C = {1, 3} := by
  by_cases h0 : (0 : Fin 4) ∈ C
  · have h1 : (1 : Fin 4) ∉ C := fun h ↦ hst 0 h0 1 h rfl
    have h3 : (3 : Fin 4) ∉ C := fun h ↦ hst 3 h 0 h0 rfl
    have h2 : (2 : Fin 4) ∈ C := by
      rcases hcov 3 with h | h | h; exacts [(h3 h).elim, h, (h1 h).elim]
    exact .inl (by ext i; fin_cases i <;> simp [h0, h1, h2, h3])
  · by_cases h1 : (1 : Fin 4) ∈ C
    · have h2 : (2 : Fin 4) ∉ C := fun h ↦ hst 1 h1 2 h rfl
      have h3 : (3 : Fin 4) ∈ C := by
        rcases hcov 0 with h | h | h; exacts [(h0 h).elim, h, (h2 h).elim]
      exact .inr (by ext i; fin_cases i <;> simp [h0, h1, h2, h3])
    · have h3 : (3 : Fin 4) ∈ C := by
        rcases hcov 1 with h | h | h; exacts [(h1 h).elim, (h0 h).elim, h]
      have h2 : (2 : Fin 4) ∉ C := fun h ↦ hst 2 h 3 h3 rfl
      rcases hcov 2 with h | h | h; exacts [(h2 h).elim, (h1 h).elim, (h0 h).elim]

private lemma c4Gadget_extract_of_zero_two {V : Type} [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) {u v : V} (huv : D.Adj u v) (hex_u : ∀ w : V, w ≠ v → ¬ D.Adj w u)
    {K' : Set ({x : V // x ≠ u ∧ x ≠ v} ⊕ Fin 4)} (hK' : (c4Gadget D u v).IsStepKernel 2 K')
    (hcardK' : (K'.ncard : ℝ) ≤ (Nat.card ({x : V // x ≠ u ∧ x ≠ v} ⊕ Fin 4) : ℝ) / 2)
    (hC02 : Sum.inr ⁻¹' K' = ({0, 2} : Set (Fin 4))) :
    ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
  have hne : u ≠ v := hloop.ne_of_adj huv; let U := {x : V // x ≠ u ∧ x ≠ v}
  have hcard_V' : Nat.card (U ⊕ Fin 4) = Nat.card V + 2 := by
    have hc := Set.ncard_add_ncard_compl ({u, v} : Set V); rw [Set.ncard_pair hne] at hc
    have hnc : ({u, v}ᶜ : Set V).ncard = Nat.card U := (Nat.card_coe_set_eq _).symm.trans
      (Nat.card_congr ⟨fun x ↦ ⟨x.val, not_or.mp x.property⟩, fun x ↦ ⟨x.val, not_or.mpr
          x.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩)
    rw [Nat.card_sum, Nat.card_fin]; omega
  let K₀ : Set V := Subtype.val '' (Sum.inl ⁻¹' K'); have hK'_split : K'.ncard = K₀.ncard + 2 := by
    have hunion : K' = Sum.inl '' (Sum.inl ⁻¹' K') ∪ Sum.inr '' (Sum.inr ⁻¹' K') := by
      ext z; cases z <;> simp
    have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' K')) (Sum.inr '' (Sum.inr ⁻¹' K')) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_image_of_injective _ Subtype.val_injective, hC02, Set.ncard_pair (by decide)]
  have hu_not_K₀ : u ∉ K₀ := by rintro ⟨x, -, hxu⟩; exact x.property.1 hxu
  have hcard_ins : (insert u K₀).ncard + 1 = K'.ncard := by
    rw [Set.ncard_insert_of_notMem hu_not_K₀ (Set.toFinite _), hK'_split]
  have hreal_bound : ((insert u K₀).ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := by
    rw [hcard_V', Nat.cast_add, Nat.cast_ofNat] at hcardK'
    have hcast : (K'.ncard : ℝ) = ((insert u K₀).ncard : ℝ) + 1 := by exact_mod_cast hcard_ins.symm
    linarith
  have h0_mem : (.inr 0 : U ⊕ Fin 4) ∈ K' := by change (0 : Fin 4) ∈ Sum.inr ⁻¹' K'; rw [hC02]; simp
  refine ⟨insert u K₀, ⟨fun a ha b hb hab ↦ ?_, stepCovers_two_iff.mpr fun w _ ↦ ?_⟩, hreal_bound⟩
  · rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
    exacts [hloop _ hab, hK'.isStableSet h0_mem hy (by simp [c4Gadget, hab]),
      hex_u x.val x.property.2 hab, hK'.isStableSet hx hy hab]
  · by_cases hwu : w = u; · exact .inl (.inl hwu)
    by_cases hwv : w = v; · exact hwv ▸ .inr (.inl ⟨u, .inl rfl, huv⟩)
    let y : U := ⟨w, hwu, hwv⟩
    rcases (stepCovers_two_iff.mp hK'.stepCovers) (.inl y) (Set.mem_univ _) with
      hyK | ⟨x | i, ha, hay⟩ | ⟨x | i, ha, z | j, hab, hby⟩
    exacts [.inl (.inr ⟨y, hyK, rfl⟩), .inr (.inl ⟨x.val, .inr ⟨x, ha, rfl⟩, hay⟩),
      by rcases (hC02 ▸ ha : i ∈ ({0, 2} : Set (Fin 4))) with rfl | rfl <;>
           exact .inr (.inl ⟨u, .inl rfl, by simpa [c4Gadget] using hay⟩),
      .inr (.inr ⟨x.val, .inr ⟨x, ha, rfl⟩, z.val, hab, hby⟩), hab.elim,
      by rcases (hC02 ▸ ha : i ∈ ({0, 2} : Set (Fin 4))) with rfl | rfl <;>
           exact .inr (.inr ⟨u, .inl rfl, z.val, by simpa [c4Gadget] using hab, hby⟩),
      by have hj : j = i + 1 := hab
         rcases (hC02 ▸ ha : i ∈ ({0, 2} : Set (Fin 4))) with rfl | rfl <;> subst hj <;>
           exact .inr (.inr ⟨u, .inl rfl, v, huv, by simpa [c4Gadget] using hby⟩)]

/-- **Orientation reduction for the Small Quasi-Kernel Conjecture**: `SmallQuasiKernelConjecture`
holds for all loopless sourceless digraphs iff it holds for all oriented sourceless digraphs. -/
theorem smallQuasiKernelConjecture_iff_isOriented : SmallQuasiKernelConjecture ↔
    ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsOriented → (∀ v, ¬ D.IsSource v) →
      ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / 2 := by
  refine ⟨fun h n D hor ↦ h n D hor.isLoopless, fun hor_fin ↦ ?_⟩
  have hor_gen : ∀ {W : Type} [Finite W] (E : Digraph W), E.IsOriented → (∀ w, ¬ E.IsSource w) →
      ∃ K : Set W, E.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card W : ℝ) / 2 := by
    intro W _ E horE hnsrcE; let e := equivFinNatCard W
    have hor' : (E.mapEquiv e).IsOriented :=
      fun _ _ h₁ h₂ ↦ horE (by simpa using h₁) (by simpa using h₂)
    obtain ⟨K', hK', hc⟩ := hor_fin _ (E.mapEquiv e) hor' (forall_not_isSource_mapEquiv e hnsrcE)
    exact ⟨e.symm '' K', isStepKernel_symm_image_of_mapEquiv e hK',
      by rwa [Set.ncard_image_of_injective _ e.symm.injective]⟩
  suffices hmain : ∀ (m : ℕ) (V : Type) [Finite V] (D : Digraph V),
      (symmArcPairs D).ncard = m → D.IsLoopless → (∀ v, ¬ D.IsSource v) →
        ∃ K : Set V, D.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 by
    intro n D hloop hnsrc; simpa using hmain (symmArcPairs D).ncard (Fin n) D rfl hloop hnsrc
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V _ D hm hloop hnsrc; by_cases hsym : ∃ u v : V, D.Adj u v ∧ D.Adj v u
    · obtain ⟨u, v, huv, hvu⟩ := hsym
      have ih' : ∀ (W : Type) [Finite W] (E : Digraph W),
          (symmArcPairs E).ncard < (symmArcPairs D).ncard → E.IsLoopless → (∀ x, ¬ E.IsSource x) →
            ∃ K : Set W, E.IsStepKernel 2 K ∧ (K.ncard : ℝ) ≤ (Nat.card W : ℝ) / 2 :=
        fun W _ E hlt ↦ ih (symmArcPairs E).ncard (hm ▸ hlt) W E rfl
      by_cases hex_v : ∃ w : V, w ≠ u ∧ D.Adj w v
      · obtain ⟨w, hwu, hwv⟩ := hex_v
        exact deleteArc_reduction_step hloop hnsrc huv hvu hwu hwv ih'
      by_cases hex_u : ∃ w : V, w ≠ v ∧ D.Adj w u
      · obtain ⟨w, hwv, hwu⟩ := hex_u
        exact deleteArc_reduction_step hloop hnsrc hvu huv hwv hwu ih'
      push Not at hex_v hex_u; let U := {x : V // x ≠ u ∧ x ≠ v}; let D' := c4Gadget D u v
      have hloop' : D'.IsLoopless := by
        rintro (x | i) h; · exact hloop x.val h
        change i = i + 1 at h; revert h; fin_cases i <;> decide
      have hnsrc' : ∀ z : U ⊕ Fin 4, ¬ D'.IsSource z := by
        rintro (y | i) hz
        · have hy_nsrc := hnsrc y.val; rw [isSource_iff] at hy_nsrc; push Not at hy_nsrc
          obtain ⟨w, hwy⟩ := hy_nsrc
          by_cases hwu : w = u; · subst hwu; exact hz (.inr 0) (by simp [D', c4Gadget, hwy])
          by_cases hwv : w = v; · subst hwv; exact hz (.inr 1) (by simp [D', c4Gadget, hwy])
          exact hz (.inl ⟨w, hwu, hwv⟩) hwy
        · exact hz (.inr (i - 1)) (by simp [D', c4Gadget])
      have hno_inr : ∀ {a b : U ⊕ Fin 4}, (a, b) ∈ symmArcPairs D' →
          ∃ x y : U, a = .inl x ∧ b = .inl y := by
        rintro (x | i) (y | j) ⟨hab, hba⟩; exacts [⟨x, y, rfl, rfl⟩, hab.elim, hba.elim,
          by have h1 : j = i + 1 := hab; have h2 : i = j + 1 := hba
             rw [h1] at h2; exfalso; revert h2; fin_cases i <;> decide]
      have hlt_sym : (symmArcPairs D').ncard < (symmArcPairs D).ncard := by
        let f : (U ⊕ Fin 4) × (U ⊕ Fin 4) → V × V := fun p ↦
          (match p.1 with | .inl x => x.val | .inr _ => u,
           match p.2 with | .inl y => y.val | .inr _ => u)
        have hmaps : Set.MapsTo f (symmArcPairs D') (symmArcPairs D \ {(u, v)}) := by
          rintro ⟨a, b⟩ hp; obtain ⟨x, y, rfl, rfl⟩ := hno_inr hp
          exact ⟨hp, fun heq ↦ x.property.1 (Prod.mk.inj heq).1⟩
        have hinj : Set.InjOn f (symmArcPairs D') := by
          rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
          obtain ⟨x₁, y₁, rfl, rfl⟩ := hno_inr hp₁; obtain ⟨x₂, y₂, rfl, rfl⟩ := hno_inr hp₂
          obtain ⟨hx, hy⟩ := Prod.mk.inj heq
          exact Prod.ext (congrArg Sum.inl (Subtype.ext hx)) (congrArg Sum.inl (Subtype.ext hy))
        exact (Set.ncard_le_ncard_of_injOn f hmaps hinj (Set.toFinite _)).trans_lt
          (Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr ⟨huv, hvu⟩) (Set.toFinite _))
      obtain ⟨K', hK', hcardK'⟩ := ih' (U ⊕ Fin 4) D' hlt_sym hloop' hnsrc'
      let C : Set (Fin 4) := Sum.inr ⁻¹' K'
      have hC_st : ∀ i ∈ C, ∀ j ∈ C, j ≠ i + 1 := fun _ hi _ hj heq ↦ hK'.isStableSet hi hj heq
      have hC_cov : ∀ j : Fin 4, j ∈ C ∨ j - 1 ∈ C ∨ j - 2 ∈ C := fun j ↦ by
        rcases (stepCovers_two_iff.mp hK'.stepCovers) (.inr j) (Set.mem_univ _) with
          hj | ⟨_ | i, ha, hadj⟩ | ⟨_ | i, ha, _ | k, hab, hbj⟩
        exacts [.inl hj, hadj.elim, .inr (.inl (by
            have hij : j = i + 1 := hadj; rw [hij, add_sub_cancel_right]; exact ha)),
          hbj.elim, hab.elim, hbj.elim,
          by have hjk : j = k + 1 := hbj; have hki : k = i + 1 := hab
             have hi_eq : j - 2 = i := by fin_cases i <;> subst hki <;> subst hjk <;> decide
             exact .inr (.inr (hi_eq ▸ ha))]
      rcases c4_subset_classification hC_st hC_cov with hC02 | hC13
      · exact c4Gadget_extract_of_zero_two hloop huv hex_u hK' hcardK' hC02
      · let ψ := c4GadgetSwapIso D u v; have hK'' := (Iso.isStepKernel_image_iff ψ).mpr hK'
        have hcardK'' : ((ψ '' K').ncard : ℝ) ≤
            (Nat.card ({x : V // x ≠ v ∧ x ≠ u} ⊕ Fin 4) : ℝ) / 2 := by
          rw [Set.ncard_image_of_injective _ ψ.injective, Nat.card_congr ψ.toEquiv.symm]
          exact hcardK'
        have hC02' : Sum.inr ⁻¹' (ψ '' K') = ({0, 2} : Set (Fin 4)) := by
          ext j; refine ⟨?_, fun hj ↦ ?_⟩
          · rintro ⟨_ | i, hx, hxj⟩; · exact (Sum.inl_ne_inr hxj).elim
            have hij : i - 1 = j := Sum.inr.inj hxj
            rcases (hC13 ▸ hx : i ∈ ({1, 3} : Set (Fin 4))) with rfl | rfl <;> subst hij <;> decide
          · have hj1 : j + 1 ∈ C := by rw [hC13]; rcases hj with rfl | rfl <;> decide
            exact ⟨.inr (j + 1), hj1, congrArg Sum.inr (add_sub_cancel_right j 1)⟩
        exact c4Gadget_extract_of_zero_two hloop hvu hex_v hK'' hcardK'' hC02'
    · push Not at hsym; exact hor_gen D (fun _ _ huv hvu ↦ hsym _ _ huv hvu) hnsrc

/-- **Weighted Large Quasi-Kernel Conjecture** (Gutin–Koh–Tay–Yeo): for every loopless digraph `D`
on `Fin n` and weight `f : Fin n → ℕ`, some `2`-kernel `K` captures at least half the total weight
in `D.closedOutImage K`. -/
@[expose] def WeightedLargeQuasiKernelConjecture : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)) (f : Fin n → ℕ), D.IsLoopless → ∃ K : Set (Fin n),
    D.IsStepKernel 2 K ∧ ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ)

lemma weightedLargeQuasiKernelConjecture_def : WeightedLargeQuasiKernelConjecture =
    ∀ (n : ℕ) (D : Digraph (Fin n)) (f : Fin n → ℕ), D.IsLoopless → ∃ K : Set (Fin n),
      D.IsStepKernel 2 K ∧
        ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) := rfl

@[grind =] theorem weightedLargeQuasiKernelConjecture_iff : WeightedLargeQuasiKernelConjecture ↔
    ∀ (n : ℕ) (D : Digraph (Fin n)) (f : Fin n → ℕ), D.IsLoopless → ∃ K : Set (Fin n),
      D.IsStepKernel 2 K ∧
        ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) := .rfl

private lemma transport_weighted_quasi_kernel {A B : Type*} {D : Digraph A} {f : A → ℕ}
    (e : A ≃ B) {K' : Set B} (hK' : (D.mapEquiv e).IsStepKernel 2 K')
    (hw : ((∑ᶠ w, f (e.symm w) : ℕ) : ℝ) / 2 ≤
      ((∑ᶠ w ∈ (D.mapEquiv e).closedOutImage K', f (e.symm w) : ℕ) : ℝ)) :
    D.IsStepKernel 2 (e.symm '' K') ∧ ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤
      ((∑ᶠ v ∈ D.closedOutImage (e.symm '' K'), f v : ℕ) : ℝ) := by
  have htot : (∑ᶠ w : B, f (e.symm w)) = ∑ᶠ v : A, f v := finsum_comp_equiv e.symm
  have hsub : (∑ᶠ w ∈ (D.mapEquiv e).closedOutImage K', f (e.symm w)) =
      ∑ᶠ v ∈ D.closedOutImage (e.symm '' K'), f v := by
    rw [closedOutImage_symm_image_mapEquiv e K', finsum_mem_image e.symm.injective.injOn]
  rw [htot, hsub] at hw; exact ⟨isStepKernel_symm_image_of_mapEquiv e hK', hw⟩

/-- Universe-polymorphic `[Finite V]` equivalence for `WeightedLargeQuasiKernelConjecture`. -/
theorem weightedLargeQuasiKernelConjecture_iff_finite.{u} : WeightedLargeQuasiKernelConjecture ↔
    ∀ (V : Type u) [Finite V] (D : Digraph V) (f : V → ℕ), D.IsLoopless → ∃ K : Set V,
      D.IsStepKernel 2 K ∧
        ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) := by
  refine ⟨fun h V _ D f hl ↦ ?_, fun h n D f hl ↦ ?_⟩
  · let e := equivFinNatCard V; obtain ⟨K', hK', hw⟩ := h _ _ (fun i ↦ f (e.symm i))
      ((D.isoMapEquiv e).isLoopless_iff.mp hl)
    exact ⟨e.symm '' K', transport_weighted_quasi_kernel e hK' hw⟩
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm; obtain ⟨K', hK', hw⟩ := h _ _
      (fun w ↦ f (e.symm w)) ((D.isoMapEquiv e).isLoopless_iff.mp hl)
    exact ⟨e.symm '' K', transport_weighted_quasi_kernel e hK' hw⟩

/-- **Large Closed Quasi-Kernel Conjecture**: every loopless digraph `D` on `Fin n` admits a
`2`-kernel `K` satisfying `n / 2 ≤ (D.closedOutImage K).ncard`. -/
@[expose] def LargeClosedQuasiKernelConjecture : Prop := ∀ (n : ℕ) (D : Digraph (Fin n)),
  D.IsLoopless →
    ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (n : ℝ) / 2 ≤ ((D.closedOutImage K).ncard : ℝ)

lemma largeClosedQuasiKernelConjecture_def : LargeClosedQuasiKernelConjecture =
    ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless →
      ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (n : ℝ) / 2 ≤ ((D.closedOutImage K).ncard : ℝ) := rfl

@[grind =] theorem largeClosedQuasiKernelConjecture_iff : LargeClosedQuasiKernelConjecture ↔
    ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless →
      ∃ K : Set (Fin n), D.IsStepKernel 2 K ∧ (n : ℝ) / 2 ≤ ((D.closedOutImage K).ncard : ℝ) := .rfl

private lemma ncard_closedOutImage_symm_image_mapEquiv {A B : Type*} {D : Digraph A}
    (e : A ≃ B) (K' : Set B) :
    (D.closedOutImage (e.symm '' K')).ncard = ((D.mapEquiv e).closedOutImage K').ncard := by
  rw [closedOutImage_symm_image_mapEquiv e K', Set.ncard_image_of_injective _ e.symm.injective]

/-- Universe-polymorphic `[Finite V]` equivalence for `LargeClosedQuasiKernelConjecture`. -/
theorem largeClosedQuasiKernelConjecture_iff_finite.{u} : LargeClosedQuasiKernelConjecture ↔
    ∀ (V : Type u) [Finite V] (D : Digraph V), D.IsLoopless → ∃ K : Set V,
      D.IsStepKernel 2 K ∧ (Nat.card V : ℝ) / 2 ≤ ((D.closedOutImage K).ncard : ℝ) := by
  refine ⟨fun h V _ D hl ↦ ?_, fun h n D hl ↦ ?_⟩
  · let e := equivFinNatCard V; obtain ⟨K', hK', hnc⟩ := h _ _
      ((D.isoMapEquiv e).isLoopless_iff.mp hl)
    exact ⟨e.symm '' K', isStepKernel_symm_image_of_mapEquiv e hK',
      by rwa [ncard_closedOutImage_symm_image_mapEquiv e K']⟩
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm; obtain ⟨K', hK', hnc⟩ := h _ _
      ((D.isoMapEquiv e).isLoopless_iff.mp hl)
    exact ⟨e.symm '' K', isStepKernel_symm_image_of_mapEquiv e hK',
      by simpa [ncard_closedOutImage_symm_image_mapEquiv e K'] using hnc⟩

/-- **Spiro's out-leaf blowup reduction**: `SmallQuasiKernelConjecture` implies
`WeightedLargeQuasiKernelConjecture` under standard Lean axioms. -/
theorem SmallQuasiKernelConjecture.weightedLargeQuasiKernelConjecture
    (hSmall : SmallQuasiKernelConjecture) : WeightedLargeQuasiKernelConjecture := by
  have hS := smallQuasiKernelConjecture_iff_finite.{0}.mp hSmall
  suffices hmain : ∀ (n : ℕ) (V : Type) [Finite V] (D : Digraph V) (f : V → ℕ),
      Nat.card V = n → D.IsLoopless → ∃ K : Set V, D.IsStepKernel 2 K ∧
        ((∑ᶠ v, f v : ℕ) : ℝ) / 2 ≤ ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) by
    intro n D f hloop; exact hmain n (Fin n) D f (Nat.card_fin n) hloop
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ D f hcard hloop; by_cases hsrc : ∃ s : V, D.IsSource s
    · obtain ⟨s, hs⟩ := hsrc; let S : Set V := (D.closedOutNeighborhood s)ᶜ
      obtain ⟨Y, hY, hwY⟩ := ih (Nat.card S)
        ((card_compl_closedOutNeighborhood_lt D s).trans_eq hcard) S (D.induce S) (fun x ↦ f x.val)
        rfl (hloop.induce S)
      obtain ⟨hst₀, hcov₀⟩ := hY.image_val_of_induce
      let K₀ : Set V := (↑) '' Y; let K : Set V := insert s K₀
      have hstK : D.IsStableSet K := fun a ha b hb hab ↦ by
        rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
        exacts [hloop _ hab, y.property
            (.inr hab), hs x.val hab, hst₀ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hab]
      have hcovK : D.StepCovers 2 K Set.univ := fun w _ ↦ by
        by_cases hwS : w ∈ S; · exact (hcov₀.mono_left (Set.subset_insert s K₀)) hwS
        rcases (by simpa only [S, Set.mem_compl_iff, not_not] using hwS :
            w ∈ D.closedOutNeighborhood s) with rfl | hsw
        exacts [⟨w, .inl rfl, by simp⟩, ⟨s, .inl rfl, (edist_le_of_adj hsw).trans Nat.one_le_ofNat⟩]
      have hsub_cov : D.closedOutNeighborhood s ∪ (↑) '' ((D.induce S).closedOutImage Y) ⊆
          D.closedOutImage K := by
        rintro w (hwN | ⟨x, hx | ⟨z, hz, hzx⟩, rfl⟩)
        exacts [hwN.elim (fun h ↦ .inl (.inl h)) fun hsw ↦ .inr ⟨s, .inl rfl, hsw⟩,
          .inl (.inr ⟨x, hx, rfl⟩), .inr ⟨z.val, .inr ⟨z, hz, rfl⟩, induce_adj.mp hzx⟩]
      have hdisj : Disjoint (D.closedOutNeighborhood s) ((↑) '' ((D.induce S).closedOutImage Y)) :=
        Set.disjoint_left.mpr fun _ hwN ⟨x, _, hxw⟩ ↦ x.property (hxw ▸ hwN)
      have htot_split : (∑ᶠ v : V, f v) =
          (∑ᶠ v ∈ D.closedOutNeighborhood s, f v) + ∑ᶠ x : S, f x.val := by
        rw [finsum_set_coe_eq_finsum_mem, ← finsum_mem_union disjoint_compl_right
          (Set.toFinite _) (Set.toFinite _), Set.union_compl_self, finsum_mem_univ]
      have hcov_ge : (∑ᶠ v ∈ D.closedOutNeighborhood s, f v) +
          (∑ᶠ x ∈ (D.induce S).closedOutImage Y, f x.val) ≤ ∑ᶠ v ∈ D.closedOutImage K, f v := by
        rw [← finsum_mem_image Subtype.val_injective.injOn,
          ← finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)]
        have hsdiff := finsum_mem_add_sdiff (f := f) hsub_cov (Set.toFinite _); omega
      have hwY_nat : (∑ᶠ x : S, f x.val) ≤ 2 * ∑ᶠ x ∈ (D.induce S).closedOutImage Y, f x.val := by
        exact_mod_cast (show ((∑ᶠ x : S, f x.val : ℕ) : ℝ) ≤
          2 * ((∑ᶠ x ∈ (D.induce S).closedOutImage Y, f x.val : ℕ) : ℝ) by linarith)
      have hgoal : ((∑ᶠ v : V, f v : ℕ) : ℝ) ≤ 2 * ((∑ᶠ v ∈ D.closedOutImage K, f v : ℕ) : ℝ) := by
        exact_mod_cast (show (∑ᶠ v : V, f v) ≤ 2 * ∑ᶠ v ∈ D.closedOutImage K, f v by omega)
      exact ⟨K, ⟨hstK, hcovK⟩, by linarith⟩
    · push Not at hsrc; let _ : Fintype V := Fintype.ofFinite V; classical
      let m : ℕ := n + 1; let W := V ⊕ (Σ v : V, Fin (m * f v))
      let E : Digraph W := ⟨fun a b ↦ match a, b with
        | .inl u, .inl v => D.Adj u v | .inl u, .inr ⟨v, _⟩ => u = v | .inr _, _ => False⟩
      have hE_loop : E.IsLoopless := by rintro (u | _) h; exacts [hloop u h, h]
      have hE_nsrc : ∀ w : W, ¬ E.IsSource w := by
        rintro (v | ⟨v, _⟩) hw
        · have hv := hsrc v; rw [isSource_iff] at hv; push Not at hv
          obtain ⟨u, huv⟩ := hv; exact hw (.inl u) huv
        · exact hw (.inl v) rfl
      obtain ⟨K', hK', hK'_card⟩ := hS W E hE_loop hE_nsrc; let K : Set V := Sum.inl ⁻¹' K'
      have hK_ker : D.IsStepKernel 2 K := by
        refine ⟨fun u hu v hv huv ↦ hK'.isStableSet hu hv huv, stepCovers_two_iff.mpr fun y _ ↦ ?_⟩
        rcases (stepCovers_two_iff.mp hK'.stepCovers) (.inl y) (Set.mem_univ _) with
          hy | ⟨x | _, ha, hay⟩ | ⟨x | _, ha, u | _, hab, hby⟩
        exacts [.inl hy, .inr (.inl ⟨x, ha, hay⟩), hay.elim,
          .inr (.inr ⟨x, ha, u, hab, hby⟩), hby.elim, hab.elim, hby.elim]
      let A : Set V := D.closedOutImage K; let B : Set V := Aᶜ
      have hleaves_mem : ∀ v ∈ B, ∀ i : Fin (m * f v), (.inr ⟨v, i⟩ : W) ∈ K' := fun v hvB i ↦ by
        rcases (stepCovers_two_iff.mp hK'.stepCovers) (.inr ⟨v, i⟩) (Set.mem_univ _) with
          hmem | ⟨u | _, ha, hadj⟩ | ⟨x | _, ha, u | _, hab, hbl⟩
        exacts [hmem, (hvB (.inl ((hadj : u = v) ▸ ha))).elim, hadj.elim,
          (hvB (.inr ⟨x, ha, (hbl : u = v) ▸ hab⟩)).elim, hbl.elim, hab.elim, hbl.elim]
      let WA : ℕ := ∑ᶠ v ∈ A, f v; let WB : ℕ := ∑ᶠ v ∈ B, f v
      have htot_AB : (∑ᶠ v : V, f v) = WA + WB := by
        rw [← finsum_mem_union disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
          Set.union_compl_self, finsum_mem_univ]
      have hW_card : Nat.card W = n + m * (WA + WB) := by
        rw [Nat.card_sum, hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
        simp only [Fintype.card_fin, ← Finset.mul_sum, ← finsum_eq_sum_of_fintype, htot_AB]
      let SB : Set W := Sum.inr '' {p : Σ v : V, Fin (m * f v) | p.1 ∈ B}
      have hSB_sub : SB ⊆ K' := by rintro _ ⟨⟨v, i⟩, hvB, rfl⟩; exact hleaves_mem v hvB i
      have hSB_nc : SB.ncard = m * WB := by
        rw [Set.ncard_image_of_injective _ Sum.inr_injective, ← Nat.card_coe_set_eq]
        have heq : Nat.card {p : Σ v : V, Fin (m * f v) | p.1 ∈ B} =
            Nat.card (Σ v : B, Fin (m * f v.val)) :=
          Nat.card_congr ⟨fun ⟨⟨v, i⟩, hv⟩ ↦ ⟨⟨v, hv⟩, i⟩,
            fun ⟨⟨v, hv⟩, i⟩ ↦ ⟨⟨v, i⟩, hv⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
        simp only [Fintype.card_fin, ← Finset.mul_sum, ← finsum_eq_sum_of_fintype,
          finsum_set_coe_eq_finsum_mem, WB]
      have hle_K' : m * WB ≤ K'.ncard := hSB_nc ▸ Set.ncard_le_ncard hSB_sub (Set.toFinite _)
      have h2K' : 2 * K'.ncard ≤ Nat.card W := by
        exact_mod_cast (show 2 * (K'.ncard : ℝ) ≤ (Nat.card W : ℝ) by linarith)
      have hWB_le_WA : WB ≤ WA := by
        have hineq : 2 * ((n + 1) * WB) ≤ n + (n + 1) * (WA + WB) :=
          (Nat.mul_le_mul_left 2 hle_K').trans (h2K'.trans_eq hW_card)
        by_contra hgt; have hmul := Nat.mul_le_mul_left (n + 1) (show WA + 1 ≤ WB by omega)
        have h1 := Nat.two_mul ((n + 1) * WB); have h2 := Nat.mul_add (n + 1) WA WB
        have h3 := Nat.mul_add (n + 1) WA 1; omega
      have hreal_goal : ((∑ᶠ v : V, f v : ℕ) : ℝ) ≤ 2 * (WA : ℝ) := by
        exact_mod_cast (show (∑ᶠ v : V, f v) ≤ 2 * WA by omega)
      exact ⟨K, hK_ker, by linarith⟩

/-- `WeightedLargeQuasiKernelConjecture` implies `LargeClosedQuasiKernelConjecture` (`f ≡ 1`). -/
theorem WeightedLargeQuasiKernelConjecture.largeClosedQuasiKernelConjecture
    (hW : WeightedLargeQuasiKernelConjecture) : LargeClosedQuasiKernelConjecture := by
  intro n D hloop; obtain ⟨K, hK, hw⟩ := hW n D (fun _ ↦ 1) hloop
  have htot : (∑ᶠ _ : Fin n, (1 : ℕ)) = n := by rw [finsum_eq_sum_of_fintype]; simp
  have hfin := Set.toFinite (D.closedOutImage K)
  have hsub : (∑ᶠ _ ∈ D.closedOutImage K, (1 : ℕ)) = (D.closedOutImage K).ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin]; simp
  rw [htot, hsub] at hw; exact ⟨K, hK, hw⟩

/-- `SmallQuasiKernelConjecture` implies `LargeClosedQuasiKernelConjecture` under standard Lean
  axioms. -/
theorem SmallQuasiKernelConjecture.largeClosedQuasiKernelConjecture
    (hSmall : SmallQuasiKernelConjecture) : LargeClosedQuasiKernelConjecture :=
  hSmall.weightedLargeQuasiKernelConjecture.largeClosedQuasiKernelConjecture

/-- **Spiro's Strong `k`-Kernel Conjecture at `k`** (2022): some `C : ℝ` bounds a `k`-kernel of
every loopless strongly connected digraph `D` on `Fin n` by `n / (k + 1) + C`. -/
@[expose] def SpiroStrongKernelConjectureAt (k : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.IsStronglyConnected →
    ∃ K : Set (Fin n), D.IsStepKernel k K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / ((k : ℝ) + 1) + C

lemma spiroStrongKernelConjectureAt_def (k : ℕ) : SpiroStrongKernelConjectureAt k =
    ∃ C : ℝ, ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.IsStronglyConnected →
      ∃ K : Set (Fin n), D.IsStepKernel k K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / ((k : ℝ) + 1) + C := rfl

@[grind =] theorem spiroStrongKernelConjectureAt_iff {k : ℕ} : SpiroStrongKernelConjectureAt k ↔
    ∃ C : ℝ, ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.IsStronglyConnected →
      ∃ K : Set (Fin n), D.IsStepKernel k K ∧ (K.ncard : ℝ) ≤ (n : ℝ) / ((k : ℝ) + 1) + C := .rfl

/-- Universe-polymorphic `[Finite V]` equivalence for `SpiroStrongKernelConjectureAt`. -/
theorem spiroStrongKernelConjectureAt_iff_finite.{u} {k : ℕ} : SpiroStrongKernelConjectureAt k ↔
    ∃ C : ℝ, ∀ (V : Type u) [Finite V] (D : Digraph V), D.IsLoopless → D.IsStronglyConnected →
      ∃ K : Set V, D.IsStepKernel k K ∧ (K.ncard : ℝ) ≤ (Nat.card V : ℝ) / ((k : ℝ) + 1) + C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun V _ D hl hsc ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun n D hl hsc ↦ ?_⟩⟩
  · let e := equivFinNatCard V; obtain ⟨K', hK', hnc⟩ := hC _ _
      ((D.isoMapEquiv e).isLoopless_iff.mp hl) (isStronglyConnected_mapEquiv_iff.mpr hsc)
    exact ⟨e.symm '' K', isStepKernel_symm_image_of_mapEquiv e hK',
      by rwa [Set.ncard_image_of_injective _ e.symm.injective]⟩
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm; obtain ⟨K', hK', hnc⟩ := hC _ _
      ((D.isoMapEquiv e).isLoopless_iff.mp hl) (isStronglyConnected_mapEquiv_iff.mpr hsc)
    exact ⟨e.symm '' K', isStepKernel_symm_image_of_mapEquiv e hK',
      by simpa [Set.ncard_image_of_injective _ e.symm.injective] using hnc⟩

/-- **Spiro's Strong `k`-Kernel Conjecture** (2022): `SpiroStrongKernelConjectureAt k` holds for
every `3 ≤ k`. -/
@[expose] def SpiroStrongKernelConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → SpiroStrongKernelConjectureAt k

lemma spiroStrongKernelConjecture_def :
    SpiroStrongKernelConjecture = ∀ k : ℕ, 3 ≤ k → SpiroStrongKernelConjectureAt k := rfl

@[grind =] theorem spiroStrongKernelConjecture_iff :
    SpiroStrongKernelConjecture ↔ ∀ k : ℕ, 3 ≤ k → SpiroStrongKernelConjectureAt k := .rfl
end QuasiKernelConjectures

/-! ### Concrete witnesses and hypothesis sharpness -/

section Witnesses
/-- The directed `3`-cycle `cycleFinThree` is loopless. -/
theorem isLoopless_cycleFinThree : cycleFinThree.IsLoopless := by
  intro v hv; fin_cases v <;> simp at hv

/-- **Sharpness of `IsAcyclic`**: `cycleFinThree` admits no `1`-kernel. -/
theorem not_exists_isStepKernel_one_cycleFinThree :
    ¬ ∃ K : Set (Fin 3), cycleFinThree.IsStepKernel 1 K := by
  rintro ⟨K, hK⟩
  have h01 : cycleFinThree.Adj 0 1 := by simp
  have h12 : cycleFinThree.Adj 1 2 := by simp
  have h20 : cycleFinThree.Adj 2 0 := by simp
  by_cases h0 : (0 : Fin 3) ∈ K
  · have h1 : (1 : Fin 3) ∉ K := fun h1 ↦ hK.isStableSet h0 h1 h01
    have h2 : (2 : Fin 3) ∉ K := fun h2 ↦ hK.isStableSet h2 h0 h20
    exact h2 ((hK.mem_iff_of_one (x := 2)).mpr fun u hu2 ↦ by fin_cases u <;> simp_all)
  · have h1 : (1 : Fin 3) ∈ K :=
      (hK.mem_iff_of_one (x := 1)).mpr fun u hu1 ↦ by fin_cases u <;> simp_all
    have h2 : (2 : Fin 3) ∉ K := fun h2 ↦ hK.isStableSet h1 h2 h12
    exact h0 ((hK.mem_iff_of_one (x := 0)).mpr fun u hu0 ↦ by fin_cases u <;> simp_all)

/-- `SpiroStrongKernelConjectureAt 0` is false (refuted by `cycleFinThree`). -/
theorem not_spiroStrongKernelConjectureAt_zero : ¬ SpiroStrongKernelConjectureAt 0 := by
  rintro ⟨C, hC⟩; obtain ⟨K, hK, -⟩ :=
    hC 3 cycleFinThree isLoopless_cycleFinThree isStronglyConnected_cycleFinThree
  have h01 : cycleFinThree.Adj 0 1 := by simp
  rw [(isStepKernel_zero_iff.mp hK).2] at h01; exact h01

/-- `SpiroStrongKernelConjectureAt 1` is false (refuted by `cycleFinThree`). -/
theorem not_spiroStrongKernelConjectureAt_one : ¬ SpiroStrongKernelConjectureAt 1 := by
  rintro ⟨C, hC⟩; obtain ⟨K, hK, -⟩ :=
    hC 3 cycleFinThree isLoopless_cycleFinThree isStronglyConnected_cycleFinThree
  exact not_exists_isStepKernel_one_cycleFinThree ⟨K, hK⟩

/-- On `cycleFinThree`, the singleton `{0}` is a `2`-kernel. -/
theorem isStepKernel_two_cycleFinThree_singleton_zero :
    cycleFinThree.IsStepKernel 2 ({0} : Set (Fin 3)) := by
  refine ⟨isLoopless_cycleFinThree.isStableSet_singleton 0, stepCovers_two_iff.mpr fun y _ ↦ ?_⟩
  fin_cases y; exacts [.inl rfl, .inr (.inl ⟨0, rfl, by simp⟩),
    .inr (.inr ⟨0, rfl, 1, by simp, by simp⟩)]

/-- On `cycleFinThree`, `{0}.ncard = 1` and `(cycleFinThree.closedOutImage {0}).ncard = 2`. -/
theorem ncard_closedOutImage_cycleFinThree_singleton_zero :
    ({0} : Set (Fin 3)).ncard = 1 ∧ (cycleFinThree.closedOutImage {0}).ncard = 2 := by
  refine ⟨Set.ncard_singleton 0, ?_⟩
  have heq : cycleFinThree.closedOutImage {0} = {0, 1} := by ext v; fin_cases v <;> simp
  rw [heq]; exact Set.ncard_pair (by decide)

/-- **Sharpness of the sourceless hypothesis in `SmallQuasiKernelConjecture`**: on `Fin 1`, `0` is
a source of `⊥`, and every `2`-kernel `K` of `⊥` satisfies `(1 : ℝ) / 2 < (K.ncard : ℝ)`. -/
theorem half_lt_ncard_of_isStepKernel_two_bot_fin_one :
    (⊥ : Digraph (Fin 1)).IsLoopless ∧ (⊥ : Digraph (Fin 1)).IsSource 0 ∧
      ∀ K : Set (Fin 1), (⊥ : Digraph (Fin 1)).IsStepKernel 2 K → (1 : ℝ) / 2 < (K.ncard : ℝ) := by
  refine ⟨isLoopless_bot, isSource_bot 0, fun K hK ↦ ?_⟩
  have hK_eq : K = {0} := Set.Subset.antisymm (fun x _ ↦ Subsingleton.elim x 0)
    (Set.singleton_subset_iff.mpr (hK.mem_of_isSource (isSource_bot 0)))
  rw [hK_eq, Set.ncard_singleton, Nat.cast_one]; linarith
end Witnesses
end Digraph
