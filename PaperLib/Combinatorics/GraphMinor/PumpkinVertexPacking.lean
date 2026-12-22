module

public import PaperLib.Combinatorics.GraphMinor.PumpkinTreewidth

/-!
# Vertex Pumpkin Packings, Hitting Sets, Duality, and Separation Bounds

This module develops vertex-disjoint packings and vertex-hitting sets for models of the $r$-edge
pumpkin multigraph $\theta_r$, weak packing–covering duality, induced-subgraph packing
monotonicity/additivity/insertion bounds, separation-triple cover subadditivity, and the
vertex-Erdős–Pósa gap predicate on canonical `SimpleGraph` carriers:

1. **Connected-subset separation**
   (`SimpleGraph.Connected.subset_left_or_subset_right_of_no_edges`):
   a connected induced subgraph covered by two disjoint sets with no edges between them lies
   entirely in one side.
2. **Vertex pumpkin packings (`SimpleGraph.IsVertexPumpkinPacking`,
   `SimpleGraph.pumpkinVertexPack`)**:
   pairwise vertex-disjoint $\theta_r$-models, `BddAbove`/`Nonempty`-guarded supremum invariant,
   treewidth lower bound, isomorphism invariance, and induced-subgraph monotonicity,
   superadditivity, no-edge additivity (`1 ≤ r`), and single-vertex insertion bound.
3. **Vertex hitting sets and covers (`SimpleGraph.IsPumpkinVertexHittingSet`,
   `SimpleGraph.pumpkinVertexCover`)**: guarded infimum invariant, isomorphism invariance, weak
   vertex duality `pumpkinVertexPack ≤ pumpkinVertexCover`, and separation-triple subadditivity
   (`1 ≤ r`).
4. **Vertex-Erdős–Pósa gap (`SimpleGraph.IsVertexErdosPosaGapForPumpkin`)**: universe-polymorphic
   application via `Finite.equivFin` and packing-or-covering dichotomy.

## Main declarations

* `SimpleGraph.Connected.subset_left_or_subset_right_of_no_edges`.
* `SimpleGraph.IsVertexPumpkinPacking`, `SimpleGraph.isVertexPumpkinPacking_def`,
  `SimpleGraph.isVertexPumpkinPacking_iff`, `SimpleGraph.pumpkinVertexPack`,
  `SimpleGraph.pumpkinVertexPack_def`, `SimpleGraph.le_pumpkinVertexPack_iff`,
  `SimpleGraph.one_le_pumpkinVertexPack_iff_hasPumpkinMinor`,
  `SimpleGraph.one_le_pumpkinVertexPack_of_le_treewidth`,
  `SimpleGraph.one_le_pumpkinVertexPack_of_two_mul_sub_one_le_treewidth`,
  `SimpleGraph.pumpkinVertexPack_induce_le`, `SimpleGraph.pumpkinVertexPack_induce_mono`,
  `SimpleGraph.pumpkinVertexPack_induce_add_le_union`,
  `SimpleGraph.pumpkinVertexPack_induce_union_eq_add_of_no_edges`,
  `SimpleGraph.pumpkinVertexPack_induce_insert_le`.
* `SimpleGraph.IsPumpkinVertexHittingSet`, `SimpleGraph.isPumpkinVertexHittingSet_def`,
  `SimpleGraph.isPumpkinVertexHittingSet_iff`, `SimpleGraph.isPumpkinVertexHittingSet_univ`,
  `SimpleGraph.pumpkinVertexCover`, `SimpleGraph.pumpkinVertexCover_def`,
  `SimpleGraph.pumpkinVertexPack_le_pumpkinVertexCover`,
  `SimpleGraph.pumpkinVertexCover_le_add_of_separation`.
* `SimpleGraph.IsVertexErdosPosaGapForPumpkin`,
  `SimpleGraph.isVertexErdosPosaGapForPumpkin_def`,
  `SimpleGraph.isVertexErdosPosaGapForPumpkin_iff`,
  `SimpleGraph.IsVertexErdosPosaGapForPumpkin.apply`,
  `SimpleGraph.IsVertexErdosPosaGapForPumpkin.pack_or_cover`.
* `SimpleGraph.exists_nontrivial_isVertexPumpkinPacking_and_not`,
  `SimpleGraph.exists_nontrivial_isPumpkinVertexHittingSet_and_not`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### Connected-subset separation helper -/

section SeparationHelper

variable {V : Type*}

/-- If `G.induce A` is connected, `A ⊆ U₁ ∪ U₂`, `U₁` and `U₂` are disjoint, and no edge of `G`
joins `U₁` to `U₂`, then either `A ⊆ U₁` or `A ⊆ U₂`. -/
theorem Connected.subset_left_or_subset_right_of_no_edges {G : SimpleGraph V} {A U₁ U₂ : Set V}
    (hconn : (G.induce A).Connected) (hsub : A ⊆ U₁ ∪ U₂) (hdisj : Disjoint U₁ U₂)
    (hno : ∀ x ∈ U₁, ∀ y ∈ U₂, ¬ G.Adj x y) : A ⊆ U₁ ∨ A ⊆ U₂ := by
  obtain ⟨⟨a₀, ha₀⟩⟩ := hconn.nonempty
  have hstay : ∀ {x y : A}, (G.induce A).Walk x y → (x.val ∈ U₁ ↔ y.val ∈ U₁) := by
    intro x y p
    induction p with
    | nil => exact Iff.rfl
    | @cons u v _ hadj _ ih =>
      have huv : u.val ∈ U₁ ↔ v.val ∈ U₁ := by
        constructor
        · intro hu₁
          rcases hsub v.property with hv₁ | hv₂
          · exact hv₁
          · exact (hno u.val hu₁ v.val hv₂ hadj).elim
        · intro hv₁
          rcases hsub u.property with hu₁ | hu₂
          · exact hu₁
          · exact (hno v.val hv₁ u.val hu₂ hadj.symm).elim
      exact huv.trans ih
  rcases hsub ha₀ with ha₀₁ | ha₀₂
  · left; intro x hx
    obtain ⟨p⟩ := hconn.preconnected ⟨a₀, ha₀⟩ ⟨x, hx⟩
    exact (hstay p).mp ha₀₁
  · right; intro x hx
    obtain ⟨p⟩ := hconn.preconnected ⟨a₀, ha₀⟩ ⟨x, hx⟩
    have hxnot : x ∉ U₁ := fun hx₁ ↦
      Set.disjoint_left.mp hdisj ((hstay p).mpr hx₁) ha₀₂
    exact (hsub hx).resolve_left hxnot

end SeparationHelper

/-! ### Vertex pumpkin packings and covers -/

section VertexPackingAndCover

variable {V W : Type*}

/-- `G` has a *vertex $\theta_r$-packing of size `k`* (`SimpleGraph.IsVertexPumpkinPacking G r k`)
if there exist `k` vertex $\theta_r$-models `(A i, B i)` whose supports `A i ∪ B i` are pairwise
disjoint. -/
def IsVertexPumpkinPacking (G : SimpleGraph V) (r k : ℕ) : Prop :=
  ∃ A B : Fin k → Set V, (∀ i, G.IsVertexPumpkinModel r (A i) (B i)) ∧
    Pairwise fun i j ↦ Disjoint (A i ∪ B i) (A j ∪ B j)

/-- Definitional expansion of `SimpleGraph.IsVertexPumpkinPacking`. -/
lemma isVertexPumpkinPacking_def (G : SimpleGraph V) (r k : ℕ) :
    G.IsVertexPumpkinPacking r k =
      ∃ A B : Fin k → Set V, (∀ i, G.IsVertexPumpkinModel r (A i) (B i)) ∧
        Pairwise fun i j ↦ Disjoint (A i ∪ B i) (A j ∪ B j) := rfl

@[simp, grind =]
lemma isVertexPumpkinPacking_iff {G : SimpleGraph V} {r k : ℕ} :
    G.IsVertexPumpkinPacking r k ↔
      ∃ A B : Fin k → Set V, (∀ i, G.IsVertexPumpkinModel r (A i) (B i)) ∧
        Pairwise fun i j ↦ Disjoint (A i ∪ B i) (A j ∪ B j) := Iff.rfl

theorem isVertexPumpkinPacking_zero (G : SimpleGraph V) (r : ℕ) :
    G.IsVertexPumpkinPacking r 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

theorem isVertexPumpkinPacking_one_iff {G : SimpleGraph V} {r : ℕ} :
    G.IsVertexPumpkinPacking r 1 ↔ G.HasPumpkinMinor r :=
  ⟨fun ⟨A, B, hM, _⟩ ↦ ⟨A 0, B 0, hM 0⟩,
   fun ⟨A, B, hAB⟩ ↦ ⟨fun _ ↦ A, fun _ ↦ B, fun _ ↦ hAB,
     fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩⟩

theorem IsVertexPumpkinPacking.anti_count {G : SimpleGraph V} {r k₁ k₂ : ℕ}
    (h : G.IsVertexPumpkinPacking r k₂) (hk : k₁ ≤ k₂) : G.IsVertexPumpkinPacking r k₁ := by
  obtain ⟨A, B, hM, hdisj⟩ := h
  exact ⟨fun i ↦ A (Fin.castLE hk i), fun i ↦ B (Fin.castLE hk i), fun i ↦ hM _,
    fun i j hij ↦ hdisj fun heq ↦ hij (Fin.castLE_injective hk heq)⟩

theorem IsVertexPumpkinPacking.of_le_radius {G : SimpleGraph V} {r₁ r₂ k : ℕ}
    (h : G.IsVertexPumpkinPacking r₂ k) (hr : r₁ ≤ r₂) : G.IsVertexPumpkinPacking r₁ k :=
  let ⟨A, B, hM, hdisj⟩ := h; ⟨A, B, fun i ↦ (hM i).of_le hr, hdisj⟩

theorem IsVertexPumpkinPacking.mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {r k : ℕ}
    (h : G₁.IsVertexPumpkinPacking r k) : G₂.IsVertexPumpkinPacking r k :=
  let ⟨A, B, hM, hdisj⟩ := h; ⟨A, B, fun i ↦ (hM i).mono_graph hle, hdisj⟩

theorem IsVertexPumpkinPacking.le_natCard [Finite V] {G : SimpleGraph V} {r k : ℕ}
    (h : G.IsVertexPumpkinPacking r k) : k ≤ Nat.card V := by
  obtain ⟨A, B, hM, hdisj⟩ := h
  let f : Fin k → V := fun i ↦ (hM i).nonempty_left.some
  have hinj : Set.InjOn f Set.univ := fun i _ j _ heq ↦ by
    by_contra hij
    have hi : f i ∈ A i ∪ B i := Or.inl (hM i).nonempty_left.some_mem
    have hj : f j ∈ A j ∪ B j := Or.inl (hM j).nonempty_left.some_mem
    exact Set.disjoint_left.mp (hdisj hij) hi (heq ▸ hj)
  have hle := Set.ncard_le_ncard_of_injOn f (fun _ _ ↦ Set.mem_univ _) hinj Set.finite_univ
  simpa [Set.ncard_univ] using hle

private lemma isVertexPumpkinPacking_map_iso {U₁ U₂ : Type*} {G₁ : SimpleGraph U₁}
    {G₂ : SimpleGraph U₂} (φ : G₁ ≃g G₂) {r k : ℕ}
    (h : G₁.IsVertexPumpkinPacking r k) : G₂.IsVertexPumpkinPacking r k := by
  obtain ⟨A, B, hM, hdisj⟩ := h
  refine ⟨fun i ↦ φ '' A i, fun i ↦ φ '' B i,
    fun i ↦ (φ.isVertexPumpkinModel_iff).mpr (hM i), fun i j hij ↦ ?_⟩
  dsimp only
  rw [← Set.image_union, ← Set.image_union]
  exact Set.disjoint_image_of_injective φ.injective (hdisj hij)

theorem Iso.isVertexPumpkinPacking_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r k : ℕ} : H.IsVertexPumpkinPacking r k ↔ G.IsVertexPumpkinPacking r k :=
  ⟨isVertexPumpkinPacking_map_iso e.symm, isVertexPumpkinPacking_map_iso e⟩

/-- The set `{k | G.IsVertexPumpkinPacking r k}` is bounded above by `Nat.card V`. -/
theorem bddAbove_isVertexPumpkinPacking [Finite V] (G : SimpleGraph V) (r : ℕ) :
    BddAbove {k : ℕ | G.IsVertexPumpkinPacking r k} :=
  ⟨Nat.card V, fun _ hk ↦ hk.le_natCard⟩

/-- The set `{k | G.IsVertexPumpkinPacking r k}` is nonempty (contains `0`). -/
theorem nonempty_isVertexPumpkinPacking (G : SimpleGraph V) (r : ℕ) :
    {k : ℕ | G.IsVertexPumpkinPacking r k}.Nonempty :=
  ⟨0, G.isVertexPumpkinPacking_zero r⟩

/-- Maximum number of pairwise vertex-disjoint $\theta_r$-models in a finite simple graph `G`. -/
@[nolint unusedArguments]
noncomputable def pumpkinVertexPack [Finite V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sSup {k : ℕ | G.IsVertexPumpkinPacking r k}

/-- Definitional expansion of `SimpleGraph.pumpkinVertexPack`. -/
@[nolint unusedArguments]
lemma pumpkinVertexPack_def [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.pumpkinVertexPack r = sSup {k : ℕ | G.IsVertexPumpkinPacking r k} := rfl

theorem isVertexPumpkinPacking_pumpkinVertexPack [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.IsVertexPumpkinPacking r (G.pumpkinVertexPack r) :=
  Nat.sSup_mem (G.nonempty_isVertexPumpkinPacking r) (G.bddAbove_isVertexPumpkinPacking r)

@[simp, grind =]
theorem le_pumpkinVertexPack_iff [Finite V] {G : SimpleGraph V} {r k : ℕ} :
    k ≤ G.pumpkinVertexPack r ↔ G.IsVertexPumpkinPacking r k :=
  ⟨fun hk ↦ (G.isVertexPumpkinPacking_pumpkinVertexPack r).anti_count hk,
   fun hk ↦ le_csSup (G.bddAbove_isVertexPumpkinPacking r) hk⟩

theorem pumpkinVertexPack_le_natCard [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.pumpkinVertexPack r ≤ Nat.card V :=
  (G.isVertexPumpkinPacking_pumpkinVertexPack r).le_natCard

theorem one_le_pumpkinVertexPack_iff_hasPumpkinMinor [Finite V] (G : SimpleGraph V) (r : ℕ) :
    1 ≤ G.pumpkinVertexPack r ↔ G.HasPumpkinMinor r := by
  rw [le_pumpkinVertexPack_iff, isVertexPumpkinPacking_one_iff]

theorem pumpkinVertexPack_eq_zero_iff [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.pumpkinVertexPack r = 0 ↔ ¬ G.HasPumpkinMinor r := by
  rw [← G.one_le_pumpkinVertexPack_iff_hasPumpkinMinor r]; omega

/-- Unconditional single-pumpkin vertex packing lower bound from sharp treewidth threshold. -/
theorem one_le_pumpkinVertexPack_of_le_treewidth [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) (htw : r ≤ G.treewidth) : 1 ≤ G.pumpkinVertexPack r :=
  (G.one_le_pumpkinVertexPack_iff_hasPumpkinMinor r).mpr
    (hasPumpkinMinor_of_le_treewidth G hr htw)

/-- Unconditional single-pumpkin vertex packing lower bound from Reed–Wood Lemma 3.2. -/
theorem one_le_pumpkinVertexPack_of_two_mul_sub_one_le_treewidth [Finite V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) (htw : 2 * r - 1 ≤ G.treewidth) : 1 ≤ G.pumpkinVertexPack r :=
  one_le_pumpkinVertexPack_of_le_treewidth G hr (by omega)

theorem Iso.pumpkinVertexPack_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : H.pumpkinVertexPack r = G.pumpkinVertexPack r := by
  rw [pumpkinVertexPack_def, pumpkinVertexPack_def]
  congr 1; ext k; exact e.isVertexPumpkinPacking_iff

theorem pumpkinVertexPack_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) (r : ℕ) :
    (G.induce S).pumpkinVertexPack r ≤ G.pumpkinVertexPack r := by
  rw [le_pumpkinVertexPack_iff]
  obtain ⟨A, B, hM, hdisj⟩ := (G.induce S).isVertexPumpkinPacking_pumpkinVertexPack r
  refine ⟨fun i ↦ Subtype.val '' A i, fun i ↦ Subtype.val '' B i,
    fun i ↦ (hM i).map_induce, fun i j hij ↦ ?_⟩
  dsimp only
  rw [← Set.image_union, ← Set.image_union]
  exact Set.disjoint_image_of_injective Subtype.val_injective (hdisj hij)

theorem pumpkinVertexPack_induce_mono [Finite V] (G : SimpleGraph V) {S₁ S₂ : Set V}
    (hS : S₁ ⊆ S₂) (r : ℕ) :
    (G.induce S₁).pumpkinVertexPack r ≤ (G.induce S₂).pumpkinVertexPack r := by
  rw [le_pumpkinVertexPack_iff]
  obtain ⟨A, B, hM, hdisj⟩ := (G.induce S₁).isVertexPumpkinPacking_pumpkinVertexPack r
  have hsubA : ∀ i, Subtype.val '' A i ⊆ S₂ := fun i _ ⟨x, _, hx⟩ ↦ hx ▸ hS x.property
  have hsubB : ∀ i, Subtype.val '' B i ⊆ S₂ := fun i _ ⟨x, _, hx⟩ ↦ hx ▸ hS x.property
  refine ⟨fun i ↦ Subtype.val ⁻¹' (Subtype.val '' A i),
    fun i ↦ Subtype.val ⁻¹' (Subtype.val '' B i),
    fun i ↦ ((hM i).map_induce).comap_induce (hsubA i) (hsubB i), fun i j hij ↦ ?_⟩
  dsimp only
  rw [← Set.preimage_union, ← Set.preimage_union, ← Set.image_union, ← Set.image_union]
  exact (Set.disjoint_image_of_injective Subtype.val_injective (hdisj hij)).preimage _

@[simp]
theorem pumpkinVertexPack_induce_univ [Finite V] (G : SimpleGraph V) (r : ℕ) :
    (G.induce (Set.univ : Set V)).pumpkinVertexPack r = G.pumpkinVertexPack r := by
  let e : G.induce (Set.univ : Set V) ≃g G :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, trivial⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact (e.pumpkinVertexPack_eq r).symm

@[simp]
theorem pumpkinVertexPack_induce_empty [Finite V] (G : SimpleGraph V) (r : ℕ) :
    (G.induce (∅ : Set V)).pumpkinVertexPack r = 0 := by
  have hle := (G.induce (∅ : Set V)).pumpkinVertexPack_le_natCard r
  simpa using hle

/-- Superadditivity of `pumpkinVertexPack` on disjoint vertex subsets `S₁, S₂`. -/
theorem pumpkinVertexPack_induce_add_le_union [Finite V] (G : SimpleGraph V) {S₁ S₂ : Set V}
    (hdisjS : Disjoint S₁ S₂) (r : ℕ) :
    (G.induce S₁).pumpkinVertexPack r + (G.induce S₂).pumpkinVertexPack r ≤
      (G.induce (S₁ ∪ S₂)).pumpkinVertexPack r := by
  rw [le_pumpkinVertexPack_iff]
  obtain ⟨A₁, B₁, hM₁, hD₁⟩ := (G.induce S₁).isVertexPumpkinPacking_pumpkinVertexPack r
  obtain ⟨A₂, B₂, hM₂, hD₂⟩ := (G.induce S₂).isVertexPumpkinPacking_pumpkinVertexPack r
  let k₁ := (G.induce S₁).pumpkinVertexPack r
  let k₂ := (G.induce S₂).pumpkinVertexPack r
  let A : Fin (k₁ + k₂) → Set V := Fin.append (fun i ↦ Subtype.val '' A₁ i)
    (fun i ↦ Subtype.val '' A₂ i)
  let B : Fin (k₁ + k₂) → Set V := Fin.append (fun i ↦ Subtype.val '' B₁ i)
    (fun i ↦ Subtype.val '' B₂ i)
  have hsubA : ∀ i, A i ⊆ S₁ ∪ S₂ := fun i ↦
    Fin.addCases
      (fun i₁ ↦ by
        simp only [A, Fin.append_left]; rintro _ ⟨x, _, rfl⟩; exact Or.inl x.property)
      (fun i₂ ↦ by
        simp only [A, Fin.append_right]; rintro _ ⟨x, _, rfl⟩; exact Or.inr x.property) i
  have hsubB : ∀ i, B i ⊆ S₁ ∪ S₂ := fun i ↦
    Fin.addCases
      (fun i₁ ↦ by
        simp only [B, Fin.append_left]; rintro _ ⟨x, _, rfl⟩; exact Or.inl x.property)
      (fun i₂ ↦ by
        simp only [B, Fin.append_right]; rintro _ ⟨x, _, rfl⟩; exact Or.inr x.property) i
  have hM : ∀ i, G.IsVertexPumpkinModel r (A i) (B i) := fun i ↦
    Fin.addCases (fun i₁ ↦ by simpa [A, B, Fin.append_left] using (hM₁ i₁).map_induce)
      (fun i₂ ↦ by simpa [A, B, Fin.append_right] using (hM₂ i₂).map_induce) i
  have hD : Pairwise fun i j ↦ Disjoint (A i ∪ B i) (A j ∪ B j) := by
    intro i j
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ hij ↦ ?_) (fun j₂ hij ↦ ?_) j
    · have hij' : i₁ ≠ j₁ := fun h ↦ hij (congrArg (Fin.castAdd k₂) h)
      simpa [A, B, Fin.append_left, ← Set.image_union] using
        Set.disjoint_image_of_injective Subtype.val_injective (hD₁ hij')
    · simp only [A, B, Fin.append_left, Fin.append_right, ← Set.image_union]
      exact hdisjS.mono (by rintro _ ⟨x, _, rfl⟩; exact x.property)
          (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    · simp only [A, B, Fin.append_left, Fin.append_right, ← Set.image_union]
      exact hdisjS.symm.mono
        (by rintro _ ⟨x, _, rfl⟩; exact x.property) (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    · have hij' : i₂ ≠ j₂ := fun h ↦ hij (congrArg (Fin.natAdd k₁) h)
      simpa [A, B, Fin.append_right, ← Set.image_union] using
        Set.disjoint_image_of_injective Subtype.val_injective (hD₂ hij')
  refine ⟨fun i ↦ Subtype.val ⁻¹' A i, fun i ↦ Subtype.val ⁻¹' B i,
    fun i ↦ (hM i).comap_induce (hsubA i) (hsubB i), fun i j hij ↦ ?_⟩
  dsimp only
  rw [← Set.preimage_union, ← Set.preimage_union]
  exact (hD hij).preimage _

/-- Exact additivity of `pumpkinVertexPack` on disjoint vertex subsets with no edges between them
(`1 ≤ r`; sharp since `r = 0` fails on `⊥ : SimpleGraph (Fin 2)`). -/
theorem pumpkinVertexPack_induce_union_eq_add_of_no_edges [Finite V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) {S₁ S₂ : Set V} (hdisjS : Disjoint S₁ S₂)
    (hno : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    (G.induce (S₁ ∪ S₂)).pumpkinVertexPack r =
      (G.induce S₁).pumpkinVertexPack r + (G.induce S₂).pumpkinVertexPack r := by
  classical
  apply le_antisymm _ (G.pumpkinVertexPack_induce_add_le_union hdisjS r)
  obtain ⟨A, B, hM, hD⟩ := (G.induce (S₁ ∪ S₂)).isVertexPumpkinPacking_pumpkinVertexPack r
  let k := (G.induce (S₁ ∪ S₂)).pumpkinVertexPack r
  let Ag := fun i ↦ Subtype.val '' A i
  let Bg := fun i ↦ Subtype.val '' B i
  have hsplit : ∀ i : Fin k, Ag i ∪ Bg i ⊆ S₁ ∨ Ag i ∪ Bg i ⊆ S₂ := fun i ↦
    ((hM i).map_induce.connected_union hr).subset_left_or_subset_right_of_no_edges
      (by rintro _ (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact x.property) hdisjS hno
  let I₁ : Finset (Fin k) := Finset.univ.filter fun i ↦ Ag i ∪ Bg i ⊆ S₁
  let I₂ : Finset (Fin k) := Finset.univ.filter fun i ↦ ¬ Ag i ∪ Bg i ⊆ S₁
  have hcard : k = I₁.card + I₂.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun i ↦ Ag i ∪ Bg i ⊆ S₁)
    simpa [I₁, I₂, k] using h.symm
  have mkPack : ∀ (U : Set V) (I : Finset (Fin k)),
      (∀ i ∈ I, Ag i ∪ Bg i ⊆ U) → (G.induce U).IsVertexPumpkinPacking r I.card := by
    intro U I hIU
    let e : Fin I.card ≃ I := (Finset.equivFin I).symm
    refine ⟨fun j ↦ Subtype.val ⁻¹' Ag (e j).val, fun j ↦ Subtype.val ⁻¹' Bg (e j).val,
      fun j ↦ ((hM (e j).val).map_induce).comap_induce
        (Set.subset_union_left.trans (hIU _ (e j).property))
        (Set.subset_union_right.trans (hIU _ (e j).property)), fun j₁ j₂ hj ↦ ?_⟩
    dsimp only
    have hne : (e j₁).val ≠ (e j₂).val := fun h ↦ hj (e.injective (Subtype.ext h))
    rw [← Set.preimage_union, ← Set.preimage_union]
    have hd : Disjoint (Ag (e j₁).val ∪ Bg (e j₁).val) (Ag (e j₂).val ∪ Bg (e j₂).val) := by
      simp only [Ag, Bg, ← Set.image_union]
      exact Set.disjoint_image_of_injective Subtype.val_injective (hD hne)
    exact hd.preimage _
  have h₁ : I₁.card ≤ (G.induce S₁).pumpkinVertexPack r :=
    le_pumpkinVertexPack_iff.mpr (mkPack S₁ I₁ fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  have h₂ : I₂.card ≤ (G.induce S₂).pumpkinVertexPack r :=
    le_pumpkinVertexPack_iff.mpr (mkPack S₂ I₂ fun i hi ↦
      (hsplit i).resolve_left (Finset.mem_filter.mp hi).2)
  change k ≤ _
  omega

/-- Inserting one vertex increases `pumpkinVertexPack` by at most `1`. -/
theorem pumpkinVertexPack_induce_insert_le [Finite V] (G : SimpleGraph V) (v : V) (S : Set V)
    (r : ℕ) : (G.induce (insert v S)).pumpkinVertexPack r ≤
      (G.induce S).pumpkinVertexPack r + 1 := by
  classical
  obtain ⟨A, B, hM, hD⟩ := (G.induce (insert v S)).isVertexPumpkinPacking_pumpkinVertexPack r
  let k := (G.induce (insert v S)).pumpkinVertexPack r
  let Ag := fun i ↦ Subtype.val '' A i
  let Bg := fun i ↦ Subtype.val '' B i
  let hit : Finset (Fin k) := Finset.univ.filter fun i ↦ v ∈ Ag i ∪ Bg i
  let miss : Finset (Fin k) := Finset.univ.filter fun i ↦ v ∉ Ag i ∪ Bg i
  have hhit_le : hit.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
    by_contra hij
    have hd : Disjoint (Ag i ∪ Bg i) (Ag j ∪ Bg j) := by
      simp only [Ag, Bg, ← Set.image_union]
      exact Set.disjoint_image_of_injective Subtype.val_injective (hD hij)
    exact Set.disjoint_left.mp hd (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hcard : k = hit.card + miss.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun i ↦ v ∈ Ag i ∪ Bg i)
    simpa [hit, miss, k] using h.symm
  have hmiss : miss.card ≤ (G.induce S).pumpkinVertexPack r := by
    rw [le_pumpkinVertexPack_iff]
    let e : Fin miss.card ≃ miss := (Finset.equivFin miss).symm
    have hsub : ∀ j : Fin miss.card, Ag (e j).val ∪ Bg (e j).val ⊆ S := by
      intro j x hx
      have hne : x ≠ v := fun h ↦ (Finset.mem_filter.mp (e j).property).2 (h ▸ hx)
      rcases hx with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩ <;> exact y.property.resolve_left hne
    refine ⟨fun j ↦ Subtype.val ⁻¹' Ag (e j).val, fun j ↦ Subtype.val ⁻¹' Bg (e j).val,
      fun j ↦ ((hM (e j).val).map_induce).comap_induce
        (Set.subset_union_left.trans (hsub j)) (Set.subset_union_right.trans (hsub j)),
      fun j₁ j₂ hj ↦ ?_⟩
    dsimp only
    have hne : (e j₁).val ≠ (e j₂).val := fun h ↦ hj (e.injective (Subtype.ext h))
    rw [← Set.preimage_union, ← Set.preimage_union]
    have hd : Disjoint (Ag (e j₁).val ∪ Bg (e j₁).val) (Ag (e j₂).val ∪ Bg (e j₂).val) := by
      simp only [Ag, Bg, ← Set.image_union]
      exact Set.disjoint_image_of_injective Subtype.val_injective (hD hne)
    exact hd.preimage _
  change k ≤ _
  omega

/-- A vertex subset `S : Set V` is a *$\theta_r$-vertex-hitting set* of `G` if it intersects the
support `A ∪ B` of every vertex $\theta_r$-model `(A, B)` in `G`. -/
def IsPumpkinVertexHittingSet (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop :=
  ∀ A B : Set V, G.IsVertexPumpkinModel r A B → (S ∩ (A ∪ B)).Nonempty

/-- Definitional expansion of `SimpleGraph.IsPumpkinVertexHittingSet`. -/
lemma isPumpkinVertexHittingSet_def (G : SimpleGraph V) (r : ℕ) (S : Set V) :
    G.IsPumpkinVertexHittingSet r S =
      ∀ A B : Set V, G.IsVertexPumpkinModel r A B → (S ∩ (A ∪ B)).Nonempty := rfl

@[simp, grind =]
lemma isPumpkinVertexHittingSet_iff {G : SimpleGraph V} {r : ℕ} {S : Set V} :
    G.IsPumpkinVertexHittingSet r S ↔
      ∀ A B : Set V, G.IsVertexPumpkinModel r A B → (S ∩ (A ∪ B)).Nonempty := Iff.rfl

theorem isPumpkinVertexHittingSet_univ (G : SimpleGraph V) (r : ℕ) :
    G.IsPumpkinVertexHittingSet r Set.univ :=
  fun _ _ hAB ↦ let ⟨a, ha⟩ := hAB.nonempty_left; ⟨a, trivial, Or.inl ha⟩

theorem isPumpkinVertexHittingSet_empty_iff {G : SimpleGraph V} {r : ℕ} :
    G.IsPumpkinVertexHittingSet r ∅ ↔ ¬ G.HasPumpkinMinor r :=
  ⟨fun h ⟨A, B, hAB⟩ ↦ let ⟨_, hv, _⟩ := h A B hAB; hv,
   fun hno A B hAB ↦ (hno ⟨A, B, hAB⟩).elim⟩

theorem IsPumpkinVertexHittingSet.mono {G : SimpleGraph V} {r : ℕ} {S₁ S₂ : Set V}
    (h : G.IsPumpkinVertexHittingSet r S₁) (hsub : S₁ ⊆ S₂) :
    G.IsPumpkinVertexHittingSet r S₂ :=
  fun A B hAB ↦ let ⟨v, hvS, hvAB⟩ := h A B hAB; ⟨v, hsub hvS, hvAB⟩

theorem Iso.isPumpkinVertexHittingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} {S : Set V} :
    H.IsPumpkinVertexHittingSet r (e '' S) ↔ G.IsPumpkinVertexHittingSet r S := by
  constructor
  · intro h A B hAB
    obtain ⟨_, ⟨x, hxS, rfl⟩, hxAB⟩ := h (e '' A) (e '' B) (e.isVertexPumpkinModel_iff.mpr hAB)
    rw [← Set.image_union] at hxAB
    obtain ⟨y, hyAB, hyx⟩ := hxAB
    exact ⟨x, hxS, e.injective hyx ▸ hyAB⟩
  · intro h A B hAB
    obtain ⟨x, hxS, hxAB⟩ := h (e.symm '' A) (e.symm '' B) (e.symm.isVertexPumpkinModel_iff.mpr hAB)
    rw [← Set.image_union] at hxAB
    obtain ⟨y, hyAB, hyx⟩ := hxAB
    exact ⟨e x, ⟨x, hxS, rfl⟩, by rw [← hyx, e.apply_symm_apply]; exact hyAB⟩

/-- Minimum cardinality of a $\theta_r$-vertex-hitting set of a finite simple graph `G`. -/
@[nolint unusedArguments]
noncomputable def pumpkinVertexCover [Finite V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, G.IsPumpkinVertexHittingSet r S ∧ S.ncard = k}

/-- Definitional expansion of `SimpleGraph.pumpkinVertexCover`. -/
@[nolint unusedArguments]
lemma pumpkinVertexCover_def [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.pumpkinVertexCover r =
      sInf {k : ℕ | ∃ S : Set V, G.IsPumpkinVertexHittingSet r S ∧ S.ncard = k} := rfl

theorem exists_isPumpkinVertexHittingSet_ncard_eq [Finite V] (G : SimpleGraph V) (r : ℕ) :
    ∃ S : Set V, G.IsPumpkinVertexHittingSet r S ∧ S.ncard = G.pumpkinVertexCover r :=
  Nat.sInf_mem (s := {k : ℕ | ∃ S : Set V, G.IsPumpkinVertexHittingSet r S ∧ S.ncard = k})
    ⟨(Set.univ : Set V).ncard, Set.univ, G.isPumpkinVertexHittingSet_univ r, rfl⟩

theorem IsPumpkinVertexHittingSet.pumpkinVertexCover_le [Finite V] {G : SimpleGraph V} {r : ℕ}
    {S : Set V} (hS : G.IsPumpkinVertexHittingSet r S) : G.pumpkinVertexCover r ≤ S.ncard :=
  Nat.sInf_le ⟨S, hS, rfl⟩

theorem pumpkinVertexCover_le_iff [Finite V] {G : SimpleGraph V} {r k : ℕ} :
    G.pumpkinVertexCover r ≤ k ↔
      ∃ S : Set V, G.IsPumpkinVertexHittingSet r S ∧ S.ncard ≤ k :=
  ⟨fun hle ↦ let ⟨S, hS, hc⟩ := G.exists_isPumpkinVertexHittingSet_ncard_eq r; ⟨S, hS, hc ▸ hle⟩,
   fun ⟨_, hS, hc⟩ ↦ hS.pumpkinVertexCover_le.trans hc⟩

theorem pumpkinVertexCover_le_natCard [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.pumpkinVertexCover r ≤ Nat.card V := by
  simpa using (G.isPumpkinVertexHittingSet_univ r).pumpkinVertexCover_le

theorem Iso.pumpkinVertexCover_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : H.pumpkinVertexCover r = G.pumpkinVertexCover r := by
  rw [pumpkinVertexCover_def, pumpkinVertexCover_def]
  congr 1; ext k; constructor
  · rintro ⟨T, hT, rfl⟩
    have himg : e '' (e.symm '' T) = T := by ext w; simp
    exact ⟨e.symm '' T, (e.isPumpkinVertexHittingSet_image_iff).mp (himg.symm ▸ hT),
      Set.ncard_image_of_injective T e.symm.injective⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨e '' S, (e.isPumpkinVertexHittingSet_image_iff).mpr hS,
      Set.ncard_image_of_injective S e.injective⟩

/-- **Weak vertex duality**: `G.pumpkinVertexPack r ≤ G.pumpkinVertexCover r`. -/
theorem pumpkinVertexPack_le_pumpkinVertexCover [Finite V] (G : SimpleGraph V) (r : ℕ) :
    G.pumpkinVertexPack r ≤ G.pumpkinVertexCover r := by
  obtain ⟨A, B, hM, hD⟩ := G.isVertexPumpkinPacking_pumpkinVertexPack r
  obtain ⟨S, hS, hcard⟩ := G.exists_isPumpkinVertexHittingSet_ncard_eq r
  let f : Fin (G.pumpkinVertexPack r) → V := fun i ↦ (hS (A i) (B i) (hM i)).some
  have hmaps : Set.MapsTo f Set.univ S := fun i _ ↦ (hS (A i) (B i) (hM i)).some_mem.1
  have hinj : Set.InjOn f Set.univ := fun i _ j _ heq ↦ by
    by_contra hij
    have hi : f i ∈ A i ∪ B i := (hS (A i) (B i) (hM i)).some_mem.2
    have hj : f j ∈ A j ∪ B j := (hS (A j) (B j) (hM j)).some_mem.2
    exact Set.disjoint_left.mp (hD hij) hi (heq ▸ hj)
  have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj (Set.toFinite S)
  simpa [hcard] using hle

theorem pumpkinVertexCover_eq_zero_iff_pumpkinVertexPack_eq_zero [Finite V] (G : SimpleGraph V)
    (r : ℕ) : G.pumpkinVertexCover r = 0 ↔ G.pumpkinVertexPack r = 0 := by
  refine ⟨fun hcov ↦ by have := G.pumpkinVertexPack_le_pumpkinVertexCover r; omega, fun hpack ↦ ?_⟩
  have hno : ¬ G.HasPumpkinMinor r := (G.pumpkinVertexPack_eq_zero_iff r).mp hpack
  have hemp : G.IsPumpkinVertexHittingSet r ∅ := isPumpkinVertexHittingSet_empty_iff.mpr hno
  simpa using hemp.pumpkinVertexCover_le

/-- Separation subadditivity of `pumpkinVertexCover` (`1 ≤ r`; sharp since `r = 0` fails on
`⊥ : SimpleGraph (Fin 2)`): if `V₁ ∪ S ∪ V₂ = Set.univ` with `Disjoint V₁ V₂` and no edge between
`V₁` and `V₂`, then `G.pumpkinVertexCover r ≤ (G.induce V₁).pumpkinVertexCover r +
(G.induce V₂).pumpkinVertexCover r + S.ncard`. -/
theorem pumpkinVertexCover_le_add_of_separation [Finite V] (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) {V₁ S V₂ : Set V} (hcov : V₁ ∪ S ∪ V₂ = Set.univ) (hdisj : Disjoint V₁ V₂)
    (hno : ∀ x ∈ V₁, ∀ y ∈ V₂, ¬ G.Adj x y) :
    G.pumpkinVertexCover r ≤
      (G.induce V₁).pumpkinVertexCover r + (G.induce V₂).pumpkinVertexCover r + S.ncard := by
  obtain ⟨H₁, hH₁, hc₁⟩ := (G.induce V₁).exists_isPumpkinVertexHittingSet_ncard_eq r
  obtain ⟨H₂, hH₂, hc₂⟩ := (G.induce V₂).exists_isPumpkinVertexHittingSet_ncard_eq r
  let H : Set V := (Subtype.val '' H₁) ∪ (Subtype.val '' H₂) ∪ S
  have hhit : G.IsPumpkinVertexHittingSet r H := by
    intro A B hAB
    classical
    by_cases hS : (S ∩ (A ∪ B)).Nonempty
    · obtain ⟨v, hvS, hvAB⟩ := hS; exact ⟨v, Or.inr hvS, hvAB⟩
    · have hsub : A ∪ B ⊆ V₁ ∪ V₂ := by
        intro x hx
        have hxU : x ∈ V₁ ∪ S ∪ V₂ := hcov.symm ▸ Set.mem_univ x
        rcases hxU with (hx₁ | hxS) | hx₂
        · exact Or.inl hx₁
        · exact (hS ⟨x, hxS, hx⟩).elim
        · exact Or.inr hx₂
      rcases (hAB.connected_union hr).subset_left_or_subset_right_of_no_edges hsub hdisj hno with
        h₁ | h₂
      · obtain ⟨x, hxH, hxAB⟩ := hH₁ _ _ (hAB.comap_induce (Set.subset_union_left.trans h₁)
          (Set.subset_union_right.trans h₁))
        exact ⟨x.val, Or.inl (Or.inl ⟨x, hxH, rfl⟩), hxAB⟩
      · obtain ⟨x, hxH, hxAB⟩ := hH₂ _ _ (hAB.comap_induce (Set.subset_union_left.trans h₂)
          (Set.subset_union_right.trans h₂))
        exact ⟨x.val, Or.inl (Or.inr ⟨x, hxH, rfl⟩), hxAB⟩
  calc G.pumpkinVertexCover r ≤ H.ncard := hhit.pumpkinVertexCover_le
    _ ≤ ((Subtype.val '' H₁) ∪ (Subtype.val '' H₂)).ncard + S.ncard := Set.ncard_union_le _ _
    _ ≤ (Subtype.val '' H₁).ncard + (Subtype.val '' H₂).ncard + S.ncard :=
      Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ = (G.induce V₁).pumpkinVertexCover r + (G.induce V₂).pumpkinVertexCover r + S.ncard := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_image_of_injective _ Subtype.val_injective, hc₁, hc₂]

end VertexPackingAndCover

/-! ### Vertex-Erdős–Pósa gap predicate -/

section VertexErdosPosaGap

/-- A function `f : ℕ → ℕ` is a *vertex-Erdős–Pósa gap for $\theta_r$* if every finite simple
graph `G` on `V : Type` satisfies `G.pumpkinVertexCover r ≤ f (G.pumpkinVertexPack r)`. -/
def IsVertexErdosPosaGapForPumpkin (r : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.pumpkinVertexCover r ≤ f (G.pumpkinVertexPack r)

/-- Definitional expansion of `SimpleGraph.IsVertexErdosPosaGapForPumpkin`. -/
lemma isVertexErdosPosaGapForPumpkin_def (r : ℕ) (f : ℕ → ℕ) :
    IsVertexErdosPosaGapForPumpkin r f =
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.pumpkinVertexCover r ≤ f (G.pumpkinVertexPack r) := rfl

@[simp, grind =]
lemma isVertexErdosPosaGapForPumpkin_iff {r : ℕ} {f : ℕ → ℕ} :
    IsVertexErdosPosaGapForPumpkin r f ↔
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.pumpkinVertexCover r ≤ f (G.pumpkinVertexPack r) := Iff.rfl

/-- Universe-polymorphic application of `IsVertexErdosPosaGapForPumpkin` via `Finite.equivFin`. -/
theorem IsVertexErdosPosaGapForPumpkin.apply.{u} {r : ℕ} {f : ℕ → ℕ}
    (hf : IsVertexErdosPosaGapForPumpkin r f) {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.pumpkinVertexCover r ≤ f (G.pumpkinVertexPack r) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let φ : G ≃g G.map e := Iso.map e G
  have h := hf (Fin (Nat.card V)) (G.map e)
  rwa [φ.pumpkinVertexCover_eq r, φ.pumpkinVertexPack_eq r] at h

/-- Dichotomy form of a monotone vertex-Erdős–Pósa gap function. -/
theorem IsVertexErdosPosaGapForPumpkin.pack_or_cover.{u} {r : ℕ} {f : ℕ → ℕ}
    (hf : IsVertexErdosPosaGapForPumpkin r f) (hmono : Monotone f) {V : Type u} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    k + 1 ≤ G.pumpkinVertexPack r ∨ G.pumpkinVertexCover r ≤ f k := by
  by_cases h : k + 1 ≤ G.pumpkinVertexPack r
  · exact Or.inl h
  · exact Or.inr ((hf.apply G).trans (hmono (by omega)))

end VertexErdosPosaGap

/-! ### Nontrivial separation witnesses -/

section Witnesses

/-- `[Nontrivial]` separation witness on `Fin 2` for `SimpleGraph.IsVertexPumpkinPacking`. -/
theorem exists_nontrivial_isVertexPumpkinPacking_and_not :
    (completeGraph (Fin 2)).IsVertexPumpkinPacking 1 1 ∧
      ¬ (completeGraph (Fin 2)).IsVertexPumpkinPacking 2 1 :=
  ⟨isVertexPumpkinPacking_one_iff.mpr ⟨{0}, {1}, isVertexPumpkinModel_completeGraph_fin2⟩,
   fun h ↦ not_hasPumpkinMinor_completeGraph_fin2_two (isVertexPumpkinPacking_one_iff.mp h)⟩

/-- `[Nontrivial]` separation witness on `Fin 2` for `SimpleGraph.IsPumpkinVertexHittingSet`. -/
theorem exists_nontrivial_isPumpkinVertexHittingSet_and_not :
    (completeGraph (Fin 2)).IsPumpkinVertexHittingSet 1 Set.univ ∧
      ¬ (completeGraph (Fin 2)).IsPumpkinVertexHittingSet 1 ∅ :=
  ⟨isPumpkinVertexHittingSet_univ _ 1,
   fun h ↦ (isPumpkinVertexHittingSet_empty_iff.mp h)
     ⟨{0}, {1}, isVertexPumpkinModel_completeGraph_fin2⟩⟩

end Witnesses

end SimpleGraph
