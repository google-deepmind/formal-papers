module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SetFamily.LexInitialSegment
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

/-!
# Simplicial Order and Harper's Vertex-Isoperimetric Inequality on the Boolean Cube

Boolean-cube closed neighborhoods and external vertex boundaries on finite set families, their
bridge to `SimpleGraph.indexedHypercubeGraph` and `SimpleGraph.extBoundarySet`, the simplicial
(Hales--Jewett) strict linear order `Finset.simplicialLt` and initial segments
`Finset.simplicialInitSeg`, stability of simplicial initial segments under closed neighborhoods,
and **Harper's Vertex-Isoperimetric Theorem** (Harper 1966; Frankl--Füredi 1981; Leader 1991) with
Hamming-ball and exact half-cube corollaries.

## Main declarations
* `Finset.cubeClosedNhd`, `Finset.cubeVertexBoundary`, `Finset.boolIndicatorEquiv`,
  `Finset.ncard_extBoundarySet_indexedHypercubeGraph_boolIndicatorEquiv`.
* `Finset.simplicialLt`, `Finset.instIsStrictTotalOrderSimplicialLt`, `Finset.simplicialRank`,
  `Finset.simplicialRankEquiv`, `Finset.IsSimplicialInitSeg`, `Finset.simplicialInitSeg`,
  `Finset.IsSimplicialInitSeg.cubeClosedNhd`.
* `Finset.inSlice`, `Finset.outSlice`, `Finset.fromSlices`, `Finset.sliceCompress`,
  `Finset.existsUnique_antipodal_swap_of_all_slices`,
  `Finset.cubeClosedNhd_simplicialInitSeg_subset_of_all_slices`,
  `Finset.card_cubeClosedNhd_simplicialInitSeg_le`,
  `Finset.card_cubeVertexBoundary_simplicialInitSeg_le`,
  `Finset.card_cubeClosedNhd_simplicialInitSeg_card_le`,
  `Finset.card_cubeVertexBoundary_simplicialInitSeg_card_le`.
* `Finset.simplicialInitSeg_sum_choose`, `Finset.sum_choose_le_card_cubeClosedNhd`,
  `Finset.choose_succ_le_card_cubeVertexBoundary`, `Finset.choose_half_le_card_cubeVertexBoundary`.

## References

* Aren Hasratyan, Miklós Ruszinkó, *New approaches to the Erdős Distinct Subset Sums Problem*,
  arXiv:2610.32580 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped symmDiff

namespace Finset

/-! ### 1. Boolean-Cube Closed Neighborhood, Vertex Boundary, and Hypercube Bridge -/

section SymmDiffStep
variable {α : Type*} [DecidableEq α]
/-- `#(symmDiff A B) = 1` holds iff `B = symmDiff A {x}` for some `x : α`. -/
theorem card_symmDiff_eq_one_iff {A B : Finset α} :
    #(symmDiff A B) = 1 ↔ ∃ x : α, B = symmDiff A {x} := by
  rw [card_eq_one]; exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by rw [← hx, symmDiff_symmDiff_cancel_left]⟩,
    fun ⟨x, hB⟩ ↦ ⟨x, by rw [hB, symmDiff_symmDiff_cancel_left]⟩⟩

/-- Symmetric difference with `{x}` deletes `x` when `x ∈ A`. -/
theorem symmDiff_singleton_of_mem {A : Finset α} {x : α} (hx : x ∈ A) :
    symmDiff A {x} = A.erase x := by ext y; by_cases hy : y = x <;> simp [mem_symmDiff, hy, hx]

/-- Symmetric difference with `{x}` inserts `x` when `x ∉ A`. -/
theorem symmDiff_singleton_of_notMem {A : Finset α} {x : α} (hx : x ∉ A) :
    symmDiff A {x} = insert x A := by ext y; by_cases hy : y = x <;> simp [mem_symmDiff, hy, hx]

private lemma card_symmDiff_erase_self {A : Finset α} {x : α} (hx : x ∈ A) :
    #(symmDiff (A.erase x) A) = 1 := by
  rw [symmDiff_comm, card_symmDiff_eq_one_iff]; exact ⟨x, (symmDiff_singleton_of_mem hx).symm⟩
end SymmDiffStep

section CubeBoundary
variable {α β : Type*} [DecidableEq α] [Fintype α]
/-- The closed neighborhood `N[𝒜]` of `𝒜` in the Boolean cube `Finset α`. -/
def cubeClosedNhd (𝒜 : Finset (Finset α)) : Finset (Finset α) :=
  univ.filter fun B ↦ B ∈ 𝒜 ∨ ∃ A ∈ 𝒜, #(symmDiff A B) = 1

theorem cubeClosedNhd_def (𝒜 : Finset (Finset α)) :
    cubeClosedNhd 𝒜 = univ.filter fun B ↦ B ∈ 𝒜 ∨ ∃ A ∈ 𝒜, #(symmDiff A B) = 1 := rfl

@[simp, grind =] theorem mem_cubeClosedNhd {𝒜 : Finset (Finset α)} {B : Finset α} :
    B ∈ cubeClosedNhd 𝒜 ↔ B ∈ 𝒜 ∨ ∃ A ∈ 𝒜, #(symmDiff A B) = 1 := by simp [cubeClosedNhd_def]

/-- Every family `𝒜` is contained in its Boolean-cube closed neighborhood. -/
theorem subset_cubeClosedNhd (𝒜 : Finset (Finset α)) : 𝒜 ⊆ cubeClosedNhd 𝒜 :=
  fun _ hB ↦ mem_cubeClosedNhd.mpr (Or.inl hB)

/-- Monotonicity of `Finset.cubeClosedNhd` with respect to family inclusion. -/
theorem cubeClosedNhd_mono {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) :
    cubeClosedNhd 𝒜 ⊆ cubeClosedNhd ℬ := fun _ hB ↦
  mem_cubeClosedNhd.mpr <| (mem_cubeClosedNhd.mp hB).elim (Or.inl ∘ @h _)
    fun ⟨A, hA, hd⟩ ↦ Or.inr ⟨A, h hA, hd⟩

@[simp] theorem cubeClosedNhd_empty : cubeClosedNhd (∅ : Finset (Finset α)) = ∅ := by ext B; simp

/-- `Finset.cubeClosedNhd` distributes over binary union. -/
theorem cubeClosedNhd_union (𝒜 ℬ : Finset (Finset α)) :
    cubeClosedNhd (𝒜 ∪ ℬ) = cubeClosedNhd 𝒜 ∪ cubeClosedNhd ℬ := by
  ext B; simp only [mem_cubeClosedNhd, mem_union, or_and_right, exists_or]; exact or_or_or_comm

/-- The external vertex boundary `∂_V 𝒜 = cubeClosedNhd 𝒜 \ 𝒜` in the Boolean cube. -/
def cubeVertexBoundary (𝒜 : Finset (Finset α)) : Finset (Finset α) := cubeClosedNhd 𝒜 \ 𝒜

theorem cubeVertexBoundary_def (𝒜 : Finset (Finset α)) :
    cubeVertexBoundary 𝒜 = cubeClosedNhd 𝒜 \ 𝒜 := rfl

@[simp, grind =] theorem mem_cubeVertexBoundary {𝒜 : Finset (Finset α)} {B : Finset α} :
    B ∈ cubeVertexBoundary 𝒜 ↔ (∃ A ∈ 𝒜, #(symmDiff A B) = 1) ∧ B ∉ 𝒜 := by
  rw [cubeVertexBoundary_def, mem_sdiff, mem_cubeClosedNhd]; tauto

@[simp] theorem cubeVertexBoundary_empty : cubeVertexBoundary (∅ : Finset (Finset α)) = ∅ := by
  ext B; simp

/-- `𝒜` and `cubeVertexBoundary 𝒜` are disjoint. -/
theorem disjoint_cubeVertexBoundary (𝒜 : Finset (Finset α)) : Disjoint 𝒜 (cubeVertexBoundary 𝒜) :=
  cubeVertexBoundary_def 𝒜 ▸ disjoint_sdiff_self_right

/-- Disjoint union decomposition `𝒜 ∪ cubeVertexBoundary 𝒜 = cubeClosedNhd 𝒜`. -/
theorem union_cubeVertexBoundary (𝒜 : Finset (Finset α)) :
    𝒜 ∪ cubeVertexBoundary 𝒜 = cubeClosedNhd 𝒜 :=
  cubeVertexBoundary_def 𝒜 ▸ union_sdiff_of_subset (subset_cubeClosedNhd 𝒜)

/-- Cardinality decomposition `#𝒜 + #(cubeVertexBoundary 𝒜) = #(cubeClosedNhd 𝒜)`. -/
theorem card_add_card_cubeVertexBoundary (𝒜 : Finset (Finset α)) :
    #𝒜 + #(cubeVertexBoundary 𝒜) = #(cubeClosedNhd 𝒜) := by
  rw [← card_union_of_disjoint (disjoint_cubeVertexBoundary 𝒜), union_cubeVertexBoundary]

/-- `Finset.cubeClosedNhd` commutes with ground-type equivalences via `Equiv.finsetCongr`. -/
theorem cubeClosedNhd_map_finsetCongr [DecidableEq β] [Fintype β] (e : α ≃ β)
    (𝒜 : Finset (Finset α)) : cubeClosedNhd (𝒜.map e.finsetCongr.toEmbedding) =
      (cubeClosedNhd 𝒜).map e.finsetCongr.toEmbedding := by
  ext B; obtain ⟨B₀, rfl⟩ := e.finsetCongr.surjective B
  have hsymm : ∀ A : Finset α,
      #(symmDiff (e.finsetCongr A) (e.finsetCongr B₀)) = #(symmDiff A B₀) := fun A ↦ by
    rw [show symmDiff (e.finsetCongr A) (e.finsetCongr B₀) = e.finsetCongr (symmDiff A B₀) by
      ext y; simp [mem_symmDiff]]; simp [Equiv.finsetCongr_apply]
  simp only [mem_cubeClosedNhd, mem_map, Equiv.coe_toEmbedding, e.finsetCongr.injective.eq_iff,
    exists_eq_right, exists_exists_and_eq_and, hsymm]

/-- `Finset.cubeVertexBoundary` commutes with ground-type equivalences via `Equiv.finsetCongr`. -/
theorem cubeVertexBoundary_map_finsetCongr [DecidableEq β] [Fintype β] (e : α ≃ β)
    (𝒜 : Finset (Finset α)) : cubeVertexBoundary (𝒜.map e.finsetCongr.toEmbedding) =
      (cubeVertexBoundary 𝒜).map e.finsetCongr.toEmbedding := by
  rw [cubeVertexBoundary_def, cubeVertexBoundary_def, cubeClosedNhd_map_finsetCongr, map_sdiff]

/-- Characteristic-function equivalence `Finset α ≃ (α → Bool)` (`fun s i ↦ decide (i ∈ s)`). -/
def boolIndicatorEquiv : Finset α ≃ (α → Bool) where
  toFun s i := decide (i ∈ s)
  invFun f := univ.filter fun i ↦ f i = true
  left_inv s := by ext i; simp
  right_inv f := by ext i; simp

theorem boolIndicatorEquiv_def (s : Finset α) :
    boolIndicatorEquiv s = fun i ↦ decide (i ∈ s) := rfl

@[simp, grind =] theorem boolIndicatorEquiv_apply (s : Finset α) (i : α) :
    boolIndicatorEquiv s i = decide (i ∈ s) := rfl

@[simp, grind =] theorem boolIndicatorEquiv_symm_apply (f : α → Bool) :
    boolIndicatorEquiv.symm f = univ.filter fun i ↦ f i = true := rfl

@[simp] theorem hammingDist_boolIndicatorEquiv (A B : Finset α) :
    hammingDist (boolIndicatorEquiv A) (boolIndicatorEquiv B) = #(symmDiff A B) := by
  rw [hammingDist]; congr 1; ext i
  simp only [mem_filter, mem_univ, true_and, boolIndicatorEquiv_apply, ne_eq, decide_eq_decide,
    mem_symmDiff]; tauto

/-- Adjacency in `SimpleGraph.indexedHypercubeGraph α` under `boolIndicatorEquiv` is
equivalent to `#(symmDiff A B) = 1`. -/
@[grind =] theorem indexedHypercubeGraph_adj_boolIndicatorEquiv (A B : Finset α) :
    (SimpleGraph.indexedHypercubeGraph α).Adj (boolIndicatorEquiv A) (boolIndicatorEquiv B) ↔
      #(symmDiff A B) = 1 := by
  rw [SimpleGraph.indexedHypercubeGraph_eq_hammingGraph,
    SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one, hammingDist_boolIndicatorEquiv]

/-- The exterior vertex boundary of `boolIndicatorEquiv '' 𝒜` in
`SimpleGraph.indexedHypercubeGraph α` has cardinality `#(cubeVertexBoundary 𝒜)`. -/
theorem ncard_extBoundarySet_indexedHypercubeGraph_boolIndicatorEquiv (𝒜 : Finset (Finset α)) :
    ((SimpleGraph.indexedHypercubeGraph α).extBoundarySet
      (boolIndicatorEquiv '' (𝒜 : Set (Finset α)))).ncard = #(cubeVertexBoundary 𝒜) := by
  have heq : (SimpleGraph.indexedHypercubeGraph α).extBoundarySet
      (boolIndicatorEquiv '' (𝒜 : Set (Finset α))) =
        boolIndicatorEquiv '' (cubeVertexBoundary 𝒜 : Set (Finset α)) := by
    ext f; obtain ⟨B, rfl⟩ := boolIndicatorEquiv.surjective f
    simp only [SimpleGraph.mem_extBoundarySet_iff, Set.mem_image, mem_coe,
      exists_exists_and_eq_and, boolIndicatorEquiv.injective.eq_iff, exists_eq_right,
      indexedHypercubeGraph_adj_boolIndicatorEquiv, mem_cubeVertexBoundary]
  rw [heq, Set.ncard_image_of_injective _ boolIndicatorEquiv.injective, Set.ncard_coe_finset]
end CubeBoundary

/-! ### 2. Simplicial (Hales--Jewett) Strict Linear Order and Simplicial Initial Segments -/

section SimplicialOrder
variable {α β : Type*} [LinearOrder α]
/-- The simplicial (Hales--Jewett) strict linear order: `#A < #B ∨ (#A = #B ∧ lexLt A B)`. -/
def simplicialLt (A B : Finset α) : Prop := #A < #B ∨ (#A = #B ∧ lexLt A B)

theorem simplicialLt_def (A B : Finset α) :
    simplicialLt A B = (#A < #B ∨ (#A = #B ∧ lexLt A B)) := rfl

@[grind =] theorem simplicialLt_iff {A B : Finset α} :
    simplicialLt A B ↔ #A < #B ∨ (#A = #B ∧ lexLt A B) := Iff.rfl

/-- Decidability of `Finset.simplicialLt`. -/
@[instance_reducible]
def decidableRelSimplicialLt : DecidableRel (simplicialLt : Finset α → Finset α → Prop) :=
  fun A B ↦ decidable_of_iff (#A < #B ∨ (#A = #B ∧ lexLt A B)) simplicialLt_iff.symm
attribute [instance] decidableRelSimplicialLt
/-- Irreflexivity of `Finset.simplicialLt`. -/
theorem simplicialLt_irrefl (A : Finset α) : ¬ simplicialLt A A :=
  fun h ↦ h.elim (lt_irrefl _) fun ⟨_, hlex⟩ ↦ lexLt_irrefl A hlex

/-- `Std.Irrefl` instance for `Finset.simplicialLt`. -/
instance instIrreflSimplicialLt : Std.Irrefl (simplicialLt (α := α)) := ⟨simplicialLt_irrefl⟩

/-- Transitivity of `Finset.simplicialLt`. -/
theorem simplicialLt_trans {A B C : Finset α} (hAB : simplicialLt A B) (hBC : simplicialLt B C) :
    simplicialLt A C := by
  rcases hAB with hlt₁ | ⟨heq₁, hlex₁⟩ <;> rcases hBC with hlt₂ | ⟨heq₂, hlex₂⟩
  · exact Or.inl (hlt₁.trans hlt₂)
  · exact Or.inl (heq₂ ▸ hlt₁)
  · exact Or.inl (heq₁.symm ▸ hlt₂)
  · exact Or.inr ⟨heq₁.trans heq₂, lexLt_trans hlex₁ hlex₂⟩

/-- `IsTrans` instance for `Finset.simplicialLt`. -/
instance instIsTransSimplicialLt : IsTrans (Finset α) simplicialLt :=
  ⟨fun _ _ _ ↦ simplicialLt_trans⟩

/-- Asymmetry of `Finset.simplicialLt`. -/
theorem simplicialLt_asymm {A B : Finset α} (h : simplicialLt A B) : ¬ simplicialLt B A :=
  fun hBA ↦ simplicialLt_irrefl A (simplicialLt_trans h hBA)

/-- `Std.Asymm` instance for `Finset.simplicialLt`. -/
instance instAsymmSimplicialLt : Std.Asymm (simplicialLt (α := α)) := ⟨fun _ _ ↦ simplicialLt_asymm⟩

/-- Trichotomy of `Finset.simplicialLt`. -/
theorem simplicialLt_trichotomous (A B : Finset α) :
    simplicialLt A B ∨ A = B ∨ simplicialLt B A :=
  (lt_trichotomy #A #B).elim (Or.inl ∘ Or.inl) fun h ↦ h.elim
    (fun heq ↦ (lexLt_trichotomous A B).elim (fun hAB ↦ Or.inl (Or.inr ⟨heq, hAB⟩)) fun h' ↦
      h'.elim (Or.inr ∘ Or.inl) fun hBA ↦ Or.inr (Or.inr (Or.inr ⟨heq.symm, hBA⟩)))
    (Or.inr ∘ Or.inr ∘ Or.inl)

/-- `Std.Trichotomous` instance for `Finset.simplicialLt`. -/
instance instTrichotomousSimplicialLt :
    Std.Trichotomous (simplicialLt : Finset α → Finset α → Prop) where
  trichotomous A B hAB hBA := (simplicialLt_trichotomous A B).elim (fun h ↦ (hAB h).elim)
    fun h ↦ h.elim id fun h' ↦ (hBA h').elim

/-- `IsStrictTotalOrder` instance for `Finset.simplicialLt`. -/
instance instIsStrictTotalOrderSimplicialLt : IsStrictTotalOrder (Finset α) simplicialLt where

/-- Order embeddings preserve and reflect `Finset.lexLt`. -/
theorem lexLt_map_orderEmbedding [LinearOrder β] (f : α ↪o β) {A B : Finset α} :
    lexLt (A.map f.toEmbedding) (B.map f.toEmbedding) ↔ lexLt A B := by
  have hfwd : ∀ {X Y : Finset α}, lexLt X Y → lexLt (X.map f.toEmbedding) (Y.map f.toEmbedding) :=
    fun {X Y} hXY ↦ by
      obtain ⟨a, haX, haY, hpre⟩ := lexLt_iff_exists_mem_notMem_forall_lt.mp hXY
      refine lexLt_iff_exists_mem_notMem_forall_lt.mpr
        ⟨f a, mem_map_of_mem f.toEmbedding haX, by simpa using haY, fun w hwa ↦ ?_⟩
      simp only [mem_map, RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨z, hzX, hzw⟩ ↦ ⟨z, (hpre z (f.lt_iff_lt.mp (hzw ▸ hwa))).mp hzX, hzw⟩,
        fun ⟨z, hzY, hzw⟩ ↦ ⟨z, (hpre z (f.lt_iff_lt.mp (hzw ▸ hwa))).mpr hzY, hzw⟩⟩
  refine ⟨fun h ↦ ?_, hfwd⟩; rcases lexLt_trichotomous A B with hAB | rfl | hBA
  · exact hAB
  · exact (lexLt_irrefl _ h).elim
  · exact (lexLt_asymm h (hfwd hBA)).elim

/-- Order embeddings preserve and reflect `Finset.simplicialLt`. -/
theorem simplicialLt_map_orderEmbedding [LinearOrder β] (f : α ↪o β) {A B : Finset α} :
    simplicialLt (A.map f.toEmbedding) (B.map f.toEmbedding) ↔ simplicialLt A B := by
  simp only [simplicialLt_iff, card_map, lexLt_map_orderEmbedding]

/-- Downward closure of a finite set family under `Finset.simplicialLt`. -/
def IsSimplicialInitSeg (𝒜 : Finset (Finset α)) : Prop :=
  ∀ ⦃A B⦄, B ∈ 𝒜 → simplicialLt A B → A ∈ 𝒜

theorem isSimplicialInitSeg_def (𝒜 : Finset (Finset α)) :
    IsSimplicialInitSeg 𝒜 = ∀ ⦃A B⦄, B ∈ 𝒜 → simplicialLt A B → A ∈ 𝒜 := rfl

@[grind =] theorem isSimplicialInitSeg_iff {𝒜 : Finset (Finset α)} :
    IsSimplicialInitSeg 𝒜 ↔ ∀ ⦃A B⦄, B ∈ 𝒜 → simplicialLt A B → A ∈ 𝒜 := Iff.rfl

@[simp] theorem isSimplicialInitSeg_empty : IsSimplicialInitSeg (∅ : Finset (Finset α)) :=
  fun _ _ hB ↦ (notMem_empty _ hB).elim

/-- Any two simplicial initial segments over the same linearly ordered type are comparable. -/
theorem IsSimplicialInitSeg.total {ℐ 𝒥 : Finset (Finset α)}
    (hℐ : IsSimplicialInitSeg ℐ) (h𝒥 : IsSimplicialInitSeg 𝒥) : ℐ ⊆ 𝒥 ∨ 𝒥 ⊆ ℐ := by
  simp_rw [← sdiff_eq_empty_iff_subset]; by_contra! h
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := h; rw [mem_sdiff] at hA hB
  rcases simplicialLt_trichotomous A B with hAB | rfl | hBA
  · exact hA.2 (h𝒥 hB.1 hAB)
  · exact hB.2 hA.1
  · exact hB.2 (hℐ hA.1 hBA)

/-- Two simplicial initial segments of equal cardinality are equal. -/
theorem IsSimplicialInitSeg.eq_of_card_eq {ℐ 𝒥 : Finset (Finset α)}
    (hℐ : IsSimplicialInitSeg ℐ) (h𝒥 : IsSimplicialInitSeg 𝒥) (hcard : #ℐ = #𝒥) : ℐ = 𝒥 :=
  (hℐ.total h𝒥).elim (fun h ↦ eq_of_subset_of_card_le h hcard.ge)
    fun h ↦ (eq_of_subset_of_card_le h hcard.le).symm

/-- Binary unions of simplicial initial segments are simplicial initial segments. -/
theorem IsSimplicialInitSeg.union {ℐ 𝒥 : Finset (Finset α)}
    (hℐ : IsSimplicialInitSeg ℐ) (h𝒥 : IsSimplicialInitSeg 𝒥) : IsSimplicialInitSeg (ℐ ∪ 𝒥) :=
  fun _ _ hB hlt ↦ (mem_union.mp hB).elim (fun h ↦ mem_union_left _ (hℐ h hlt))
    fun h ↦ mem_union_right _ (h𝒥 h hlt)

/-- For two simplicial initial segments `ℐ` and `𝒥`, `#(ℐ ∪ 𝒥) = max #ℐ #𝒥`. -/
theorem IsSimplicialInitSeg.card_union {ℐ 𝒥 : Finset (Finset α)}
    (hℐ : IsSimplicialInitSeg ℐ) (h𝒥 : IsSimplicialInitSeg 𝒥) : #(ℐ ∪ 𝒥) = max #ℐ #𝒥 :=
  (hℐ.total h𝒥).elim (fun h ↦ by rw [union_eq_right.mpr h, max_eq_right (card_le_card h)])
    fun h ↦ by rw [union_eq_left.mpr h, max_eq_left (card_le_card h)]
end SimplicialOrder

section SimplicialRank
variable {α : Type*} [Fintype α] [LinearOrder α]
/-- The simplicial rank of `A : Finset α`, counting subsets strictly below `A` in `simplicialLt`. -/
def simplicialRank (A : Finset α) : ℕ := #(univ.filter fun B : Finset α ↦ simplicialLt B A)

theorem simplicialRank_def (A : Finset α) :
    simplicialRank A = #(univ.filter fun B : Finset α ↦ simplicialLt B A) := rfl

/-- Every `A : Finset α` satisfies `simplicialRank A < 2 ^ Fintype.card α`. -/
theorem simplicialRank_lt_two_pow (A : Finset α) : simplicialRank A < 2 ^ Fintype.card α := by
  have hssub : (univ.filter fun B : Finset α ↦ simplicialLt B A) ⊂ univ :=
    (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨A, mem_univ A, fun h ↦ simplicialLt_irrefl A (mem_filter.mp h).2⟩
  exact (card_lt_card hssub).trans_eq (by simp)

/-- `simplicialLt A B` holds if and only if `simplicialRank A < simplicialRank B`. -/
theorem simplicialLt_iff_simplicialRank_lt {A B : Finset α} :
    simplicialLt A B ↔ simplicialRank A < simplicialRank B := by
  have hmono : ∀ {X Y : Finset α}, simplicialLt X Y → simplicialRank X < simplicialRank Y :=
    fun {X Y} hXY ↦ card_lt_card <| (ssubset_iff_of_subset
      (fun Z hZ ↦ mem_filter.mpr ⟨mem_univ Z, simplicialLt_trans (mem_filter.mp hZ).2 hXY⟩)).mpr
      ⟨X, mem_filter.mpr ⟨mem_univ X, hXY⟩, fun h ↦ simplicialLt_irrefl X (mem_filter.mp h).2⟩
  refine ⟨hmono, fun hlt ↦ ?_⟩; rcases simplicialLt_trichotomous A B with hAB | rfl | hBA
  · exact hAB
  · exact (lt_irrefl _ hlt).elim
  · exact (lt_asymm hlt (hmono hBA)).elim

/-- `Finset.simplicialRank` is injective on `Finset α`. -/
theorem simplicialRank_injective : Function.Injective (simplicialRank (α := α)) := fun A B heq ↦
  (simplicialLt_trichotomous A B).elim
    (fun hAB ↦ ((simplicialLt_iff_simplicialRank_lt.mp hAB).ne heq).elim) fun h ↦
    h.elim id fun hBA ↦ ((simplicialLt_iff_simplicialRank_lt.mp hBA).ne' heq).elim

/-- The image of `Finset.simplicialRank` over all subsets of `α` is `range (2 ^ Fintype.card α)`. -/
theorem image_simplicialRank_univ :
    (univ : Finset (Finset α)).image simplicialRank = range (2 ^ Fintype.card α) :=
  eq_of_subset_of_card_le
    (fun _ hk ↦ by
      rcases mem_image.mp hk with ⟨A, -, rfl⟩; exact mem_range.mpr (simplicialRank_lt_two_pow A))
    (by rw [card_image_of_injective _ simplicialRank_injective, card_range, card_univ,
      Fintype.card_finset])

/-- Bijection `Finset α ≃ Fin (2 ^ Fintype.card α)` induced by `Finset.simplicialRank`. -/
noncomputable def simplicialRankEquiv : Finset α ≃ Fin (2 ^ Fintype.card α) :=
  Equiv.ofBijective (fun A ↦ ⟨simplicialRank A, simplicialRank_lt_two_pow A⟩)
    ⟨fun _ _ h ↦ simplicialRank_injective (Fin.mk.inj h), fun ⟨k, hk⟩ ↦ by
      have hk_mem : k ∈ (univ : Finset (Finset α)).image simplicialRank := by
        rw [image_simplicialRank_univ]; exact mem_range.mpr hk
      rcases mem_image.mp hk_mem with ⟨A, -, rfl⟩; exact ⟨A, rfl⟩⟩

@[simp] theorem coe_simplicialRankEquiv (A : Finset α) :
    (simplicialRankEquiv A : ℕ) = simplicialRank A := rfl

@[simp] theorem simplicialRankEquiv_lt_iff {A B : Finset α} :
    simplicialRankEquiv A < simplicialRankEquiv B ↔ simplicialLt A B :=
  simplicialLt_iff_simplicialRank_lt.symm
end SimplicialRank

section SimplicialInitSegFin
/-- The canonical simplicial initial segment `𝒮(n, N)` on `Fin n`. -/
def simplicialInitSeg (n N : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun A ↦ simplicialRank A < N

theorem simplicialInitSeg_def (n N : ℕ) :
    simplicialInitSeg n N = univ.filter fun A ↦ simplicialRank A < N := rfl

@[simp, grind =] theorem mem_simplicialInitSeg {n N : ℕ} {A : Finset (Fin n)} :
    A ∈ simplicialInitSeg n N ↔ simplicialRank A < N := by simp [simplicialInitSeg_def]

@[simp] theorem simplicialInitSeg_zero (n : ℕ) : simplicialInitSeg n 0 = ∅ := by ext A; simp

/-- Exact cardinality of `simplicialInitSeg n N`: `#(simplicialInitSeg n N) = min N (2 ^ n)`. -/
@[simp] theorem card_simplicialInitSeg (n N : ℕ) : #(simplicialInitSeg n N) = min N (2 ^ n) := by
  have himg : (simplicialInitSeg n N).image simplicialRank = range (min N (2 ^ n)) := by
    ext k; simp only [mem_image, mem_simplicialInitSeg, mem_range, lt_min_iff]
    refine ⟨fun ⟨A, hAN, hAk⟩ ↦ ⟨hAk ▸ hAN, hAk ▸ by simpa using simplicialRank_lt_two_pow A⟩,
      fun ⟨hkN, hk2⟩ ↦ ?_⟩
    have hk_mem : k ∈ (univ : Finset (Finset (Fin n))).image simplicialRank := by
      rw [image_simplicialRank_univ]; simpa using hk2
    rcases mem_image.mp hk_mem with ⟨A, -, rfl⟩; exact ⟨A, hkN, rfl⟩
  rw [← card_image_of_injective _ simplicialRank_injective, himg, card_range]

/-- When `N ≤ 2 ^ n`, `#(simplicialInitSeg n N) = N`. -/
theorem card_simplicialInitSeg_of_le {n N : ℕ} (hN : N ≤ 2 ^ n) : #(simplicialInitSeg n N) = N := by
  rw [card_simplicialInitSeg, min_eq_left hN]

/-- Every `simplicialInitSeg n N` is a simplicial initial segment. -/
theorem isSimplicialInitSeg_simplicialInitSeg (n N : ℕ) :
    IsSimplicialInitSeg (simplicialInitSeg n N) := fun _ _ hB hAB ↦
  mem_simplicialInitSeg.mpr
    ((simplicialLt_iff_simplicialRank_lt.mp hAB).trans (mem_simplicialInitSeg.mp hB))

/-- `𝒜` is a simplicial initial segment on `Fin n` iff `𝒜 = simplicialInitSeg n #𝒜`. -/
theorem isSimplicialInitSeg_iff_eq_simplicialInitSeg {n : ℕ} {𝒜 : Finset (Finset (Fin n))} :
    IsSimplicialInitSeg 𝒜 ↔ 𝒜 = simplicialInitSeg n #𝒜 :=
  ⟨fun h𝒜 ↦ h𝒜.eq_of_card_eq (isSimplicialInitSeg_simplicialInitSeg n #𝒜)
    (card_simplicialInitSeg_of_le ((card_le_univ 𝒜).trans_eq (by simp))).symm,
    fun heq ↦ heq ▸ isSimplicialInitSeg_simplicialInitSeg n #𝒜⟩

/-- Monotonicity of `simplicialInitSeg n N` in `N`. -/
theorem simplicialInitSeg_mono {n M N : ℕ} (h : M ≤ N) :
    simplicialInitSeg n M ⊆ simplicialInitSeg n N := fun _ hA ↦
  mem_simplicialInitSeg.mpr ((mem_simplicialInitSeg.mp hA).trans_le h)

/-- Union of canonical simplicial initial segments on `Fin n`. -/
theorem simplicialInitSeg_union (n M N : ℕ) :
    simplicialInitSeg n M ∪ simplicialInitSeg n N = simplicialInitSeg n (max M N) := by
  ext A; simp [lt_max_iff]

/-- If `𝒜` is not a simplicial initial segment, replacing `𝒜` by `simplicialInitSeg n #𝒜` strictly
decreases `∑ A ∈ 𝒜, g A` for any `simplicialLt`-strictly monotone `g`. -/
theorem sum_simplicialInitSeg_lt_of_not_isSimplicialInitSeg {n : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (hnot : ¬ IsSimplicialInitSeg 𝒜)
    {g : Finset (Fin n) → ℕ} (hg : ∀ ⦃X Y⦄, simplicialLt X Y → g X < g Y) :
    ∑ A ∈ simplicialInitSeg n #𝒜, g A < ∑ A ∈ 𝒜, g A := by
  let ℐ := simplicialInitSeg n #𝒜
  have hcard : #ℐ = #𝒜 := card_simplicialInitSeg_of_le ((card_le_univ 𝒜).trans_eq (by simp))
  have hST : #(ℐ \ 𝒜) = #(𝒜 \ ℐ) := by
    have h1 := card_sdiff_add_card_inter ℐ 𝒜
    have h2 := card_sdiff_add_card_inter 𝒜 ℐ; rw [inter_comm] at h2; omega
  have hSne : (ℐ \ 𝒜).Nonempty := ne_empty_iff_nonempty.mp fun hSe ↦
    hnot (isSimplicialInitSeg_iff_eq_simplicialInitSeg.mpr
      (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp hSe) hcard.ge).symm)
  have hprod : ∑ p ∈ (ℐ \ 𝒜) ×ˢ (𝒜 \ ℐ), g p.1 < ∑ p ∈ (ℐ \ 𝒜) ×ˢ (𝒜 \ ℐ), g p.2 :=
    sum_lt_sum_of_nonempty (hSne.product (card_pos.mp (hST ▸ card_pos.mpr hSne))) fun p hp ↦ by
      rcases mem_product.mp hp with ⟨hpS, hpT⟩
      exact hg (simplicialLt_iff_simplicialRank_lt.mpr
        ((mem_simplicialInitSeg.mp (mem_sdiff.mp hpS).1).trans_le
          (not_lt.mp (mt mem_simplicialInitSeg.mpr (mem_sdiff.mp hpT).2))))
  have hL : ∑ p ∈ (ℐ \ 𝒜) ×ˢ (𝒜 \ ℐ), g p.1 = #(𝒜 \ ℐ) * ∑ X ∈ ℐ \ 𝒜, g X := by
    rw [sum_product, sum_comm]; dsimp only; rw [sum_const, smul_eq_mul]
  have hR : ∑ p ∈ (ℐ \ 𝒜) ×ˢ (𝒜 \ ℐ), g p.2 = #(𝒜 \ ℐ) * ∑ Y ∈ 𝒜 \ ℐ, g Y := by
    rw [sum_product]; dsimp only; rw [sum_const, smul_eq_mul, hST]
  change ∑ A ∈ ℐ, g A < ∑ A ∈ 𝒜, g A
  rw [← sdiff_union_inter ℐ 𝒜, sum_union (disjoint_sdiff_inter ℐ 𝒜)]
  conv_rhs => rw [← sdiff_union_inter 𝒜 ℐ, sum_union (disjoint_sdiff_inter 𝒜 ℐ), inter_comm 𝒜 ℐ]
  exact Nat.add_lt_add_right (lt_of_mul_lt_mul_left' (by rwa [← hL, ← hR])) _

/-- Replacing `𝒜` by `simplicialInitSeg n #𝒜` does not increase `∑ A ∈ 𝒜, g A` for any function
`g` strictly monotone with respect to `simplicialLt`. -/
theorem sum_simplicialInitSeg_le_of_strictMono {n : ℕ} (𝒜 : Finset (Finset (Fin n)))
    {g : Finset (Fin n) → ℕ} (hg : ∀ ⦃X Y⦄, simplicialLt X Y → g X < g Y) :
    ∑ A ∈ simplicialInitSeg n #𝒜, g A ≤ ∑ A ∈ 𝒜, g A := by
  by_cases h : IsSimplicialInitSeg 𝒜
  · rw [← isSimplicialInitSeg_iff_eq_simplicialInitSeg.mp h]
  · exact (sum_simplicialInitSeg_lt_of_not_isSimplicialInitSeg h hg).le
end SimplicialInitSegFin

/-! ### 3. Closed Neighborhoods Preserve Simplicial Initial Segments -/

section ClosedNhdInitSeg
/-- If `ℐ` is a simplicial initial segment on a finite linearly ordered ground type `α`, then its
Boolean-cube closed neighborhood `cubeClosedNhd ℐ` is also a simplicial initial segment. -/
theorem IsSimplicialInitSeg.cubeClosedNhd {α : Type*} [Fintype α] [LinearOrder α]
    {ℐ : Finset (Finset α)} (hℐ : IsSimplicialInitSeg ℐ) :
    IsSimplicialInitSeg (Finset.cubeClosedNhd ℐ) := by
  intro A B hB hAB; rcases mem_cubeClosedNhd.mp hB with hBℐ | ⟨C, hC, hCB⟩
  · exact subset_cubeClosedNhd ℐ (hℐ hBℐ hAB)
  · obtain ⟨x, rfl⟩ := card_symmDiff_eq_one_iff.mp hCB
    by_cases hxC : x ∈ C
    · rw [symmDiff_singleton_of_mem hxC] at hAB
      exact subset_cubeClosedNhd ℐ (hℐ (hℐ hC (Or.inl (card_erase_lt_of_mem hxC))) hAB)
    · rw [symmDiff_singleton_of_notMem hxC] at hAB
      have hcard_ins : #(insert x C) = #C + 1 := card_insert_of_notMem hxC
      rcases hAB with hlt_ins | ⟨hcard_eq, hlex⟩
      · rw [hcard_ins] at hlt_ins; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt_ins with hltC | heqC
        · exact subset_cubeClosedNhd ℐ (hℐ hC (Or.inl hltC))
        · rcases eq_empty_or_nonempty A with rfl | ⟨y, hyA⟩
          · exact subset_cubeClosedNhd ℐ (card_eq_zero.mp (by simpa using heqC.symm) ▸ hC)
          · exact mem_cubeClosedNhd.mpr (Or.inr ⟨A.erase y,
              hℐ hC (Or.inl (heqC ▸ card_erase_lt_of_mem hyA)), card_symmDiff_erase_self hyA⟩)
      · rw [hcard_ins] at hcard_eq
        obtain ⟨m, hmA, hm_ins, hpre⟩ := lexLt_iff_exists_mem_notMem_forall_lt.mp hlex
        have hmx : m ≠ x := fun h ↦ hm_ins (h ▸ mem_insert_self x C)
        have hmC : m ∉ C := fun h ↦ hm_ins (mem_insert_of_mem h)
        rcases lt_or_gt_of_ne hmx.symm with hxm | hmx_lt
        · have hxA : x ∈ A := (hpre x hxm).mpr (mem_insert_self x C)
          have hcard' : #(A.erase x) = #C := by rw [card_erase_of_mem hxA, hcard_eq]; omega
          have hlex' : lexLt (A.erase x) C :=
            lexLt_iff_exists_mem_notMem_forall_lt.mpr ⟨m, mem_erase.mpr ⟨hmx, hmA⟩, hmC,
              fun z hzm ↦ by by_cases hzx : z = x; · subst hzx; simp [hxC]
                             · simp [mem_erase, hzx, hpre z hzm]⟩
          exact mem_cubeClosedNhd.mpr
            (Or.inr ⟨A.erase x, hℐ hC (Or.inr ⟨hcard', hlex'⟩), card_symmDiff_erase_self hxA⟩)
        · by_cases hex : ∃ y ∈ A, m < y
          · obtain ⟨y, hyA, hmy⟩ := hex
            have hcard' : #(A.erase y) = #C := by rw [card_erase_of_mem hyA, hcard_eq]; omega
            have hlex' : lexLt (A.erase y) C := lexLt_iff_exists_mem_notMem_forall_lt.mpr
              ⟨m, mem_erase.mpr ⟨hmy.ne, hmA⟩, hmC, fun z hzm ↦ by
                simp [mem_erase, (hzm.trans hmy).ne, (hzm.trans hmx_lt).ne, hpre z hzm]⟩
            exact mem_cubeClosedNhd.mpr
              (Or.inr ⟨A.erase y, hℐ hC (Or.inr ⟨hcard', hlex'⟩), card_symmDiff_erase_self hyA⟩)
          · push Not at hex
            have hcard' : #(A.erase m) = #C := by rw [card_erase_of_mem hmA, hcard_eq]; omega
            have hsub : A.erase m ⊆ C := fun z hz ↦ by
              rcases mem_erase.mp hz with ⟨hzm, hzA⟩
              have hlt_zm : z < m := (hex z hzA).lt_of_ne hzm
              exact (mem_insert.mp ((hpre z hlt_zm).mp hzA)).resolve_left (hlt_zm.trans hmx_lt).ne
            exact mem_cubeClosedNhd.mpr (Or.inr ⟨A.erase m,
              (eq_of_subset_of_card_le hsub hcard'.ge) ▸ hC, card_symmDiff_erase_self hmA⟩)
end ClosedNhdInitSeg

/-! ### 4. Leader's Inductive Slice-Compression Proof of Harper's Theorem -/

section CoordinateSlices
variable {n : ℕ}
/-- The `i`-in coordinate slice `{B : Finset (Fin n) | insert i (B.map i.succAboveEmb) ∈ 𝒜}`. -/
def inSlice (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  univ.filter fun B ↦ insert i (B.map i.succAboveEmb) ∈ 𝒜

theorem inSlice_def (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1)))) :
    inSlice i 𝒜 = univ.filter fun B ↦ insert i (B.map i.succAboveEmb) ∈ 𝒜 := rfl

@[simp, grind =] theorem mem_inSlice {i : Fin (n + 1)} {𝒜 : Finset (Finset (Fin (n + 1)))}
    {B : Finset (Fin n)} :
    B ∈ inSlice i 𝒜 ↔ insert i (B.map i.succAboveEmb) ∈ 𝒜 := by simp [inSlice_def]

/-- The `i`-out coordinate slice `{B : Finset (Fin n) | B.map i.succAboveEmb ∈ 𝒜}`. -/
def outSlice (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  univ.filter fun B ↦ B.map i.succAboveEmb ∈ 𝒜

theorem outSlice_def (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1)))) :
    outSlice i 𝒜 = univ.filter fun B ↦ B.map i.succAboveEmb ∈ 𝒜 := rfl

@[simp, grind =] theorem mem_outSlice {i : Fin (n + 1)} {𝒜 : Finset (Finset (Fin (n + 1)))}
    {B : Finset (Fin n)} : B ∈ outSlice i 𝒜 ↔ B.map i.succAboveEmb ∈ 𝒜 := by simp [outSlice_def]

/-- Reconstructs a set family on `Fin (n + 1)` from its `i`-in slice `ℬ₁` and `i`-out slice `ℬ₂`. -/
def fromSlices (i : Fin (n + 1)) (ℬ₁ ℬ₂ : Finset (Finset (Fin n))) :
    Finset (Finset (Fin (n + 1))) :=
  (ℬ₁.image fun B ↦ insert i (B.map i.succAboveEmb)) ∪ (ℬ₂.image fun B ↦ B.map i.succAboveEmb)

theorem fromSlices_def (i : Fin (n + 1)) (ℬ₁ ℬ₂ : Finset (Finset (Fin n))) :
    fromSlices i ℬ₁ ℬ₂ = (ℬ₁.image fun B ↦ insert i (B.map i.succAboveEmb)) ∪
      (ℬ₂.image fun B ↦ B.map i.succAboveEmb) := rfl

private def projSlice (i : Fin (n + 1)) (A : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun j ↦ i.succAbove j ∈ A

private lemma map_succAboveEmb_projSlice (i : Fin (n + 1)) (A : Finset (Fin (n + 1))) :
    (projSlice i A).map i.succAboveEmb = A.erase i := by
  ext x; simp only [projSlice, mem_map, mem_filter, mem_univ, true_and, Fin.succAboveEmb_apply,
    mem_erase]
  exact ⟨fun ⟨j, hjA, hjx⟩ ↦ hjx ▸ ⟨Fin.succAbove_ne i j, hjA⟩,
    fun ⟨hxi, hxA⟩ ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq hxi; ⟨j, hj ▸ hxA, hj⟩⟩

private lemma notMem_map_succAboveEmb (i : Fin (n + 1)) (B : Finset (Fin n)) :
    i ∉ B.map i.succAboveEmb := by simp [Fin.succAbove_ne]

private lemma map_succAboveEmb_injective (i : Fin (n + 1)) :
    Function.Injective (fun B : Finset (Fin n) ↦ B.map i.succAboveEmb) := fun B₁ B₂ h ↦ by
  ext j; simpa [Fin.succAbove_right_inj] using Finset.ext_iff.mp h (i.succAbove j)

private lemma insert_map_succAboveEmb_injective (i : Fin (n + 1)) :
    Function.Injective (fun B : Finset (Fin n) ↦ insert i (B.map i.succAboveEmb)) :=
  fun _ _ h ↦ map_succAboveEmb_injective i <| by
    simpa only [erase_insert (notMem_map_succAboveEmb i _)] using
      congrArg (fun S : Finset (Fin (n + 1)) ↦ S.erase i) h

@[simp] theorem fromSlices_inSlice_outSlice (i : Fin (n + 1))
    (𝒜 : Finset (Finset (Fin (n + 1)))) : fromSlices i (inSlice i 𝒜) (outSlice i 𝒜) = 𝒜 := by
  ext A; simp only [fromSlices_def, mem_union, mem_image, mem_inSlice, mem_outSlice]
  refine ⟨fun h ↦ h.elim (fun ⟨_, hB, hBA⟩ ↦ hBA ▸ hB) fun ⟨_, hB, hBA⟩ ↦ hBA ▸ hB, fun hA ↦ ?_⟩
  by_cases hi : i ∈ A
  · exact Or.inl ⟨projSlice i A, by rwa [map_succAboveEmb_projSlice, insert_erase hi],
      by rw [map_succAboveEmb_projSlice, insert_erase hi]⟩
  · exact Or.inr ⟨projSlice i A, by rwa [map_succAboveEmb_projSlice, erase_eq_of_notMem hi],
      by rw [map_succAboveEmb_projSlice, erase_eq_of_notMem hi]⟩

@[simp] theorem inSlice_fromSlices (i : Fin (n + 1)) (ℬ₁ ℬ₂ : Finset (Finset (Fin n))) :
    inSlice i (fromSlices i ℬ₁ ℬ₂) = ℬ₁ := by
  ext B; simp only [mem_inSlice, fromSlices_def, mem_union, mem_image,
    (insert_map_succAboveEmb_injective i).eq_iff, exists_eq_right]
  refine ⟨?_, Or.inl⟩; rintro (hB | ⟨C, -, hC⟩)
  · exact hB
  · exact (notMem_map_succAboveEmb i C (hC ▸ mem_insert_self i _)).elim

@[simp] theorem outSlice_fromSlices (i : Fin (n + 1)) (ℬ₁ ℬ₂ : Finset (Finset (Fin n))) :
    outSlice i (fromSlices i ℬ₁ ℬ₂) = ℬ₂ := by
  ext B; simp only [mem_outSlice, fromSlices_def, mem_union, mem_image,
    (map_succAboveEmb_injective i).eq_iff, exists_eq_right]
  refine ⟨?_, Or.inr⟩; rintro (⟨_, -, hC⟩ | hB)
  · exact (notMem_map_succAboveEmb i B (hC ▸ mem_insert_self i _)).elim
  · exact hB

@[simp] theorem card_fromSlices (i : Fin (n + 1)) (ℬ₁ ℬ₂ : Finset (Finset (Fin n))) :
    #(fromSlices i ℬ₁ ℬ₂) = #ℬ₁ + #ℬ₂ := by
  rw [fromSlices_def, card_union_of_disjoint,
    card_image_of_injective _ (insert_map_succAboveEmb_injective i),
    card_image_of_injective _ (map_succAboveEmb_injective i)]
  refine disjoint_left.mpr fun _ h1 h2 ↦ ?_
  rcases mem_image.mp h1 with ⟨_, -, rfl⟩; rcases mem_image.mp h2 with ⟨B₂, -, h2'⟩
  exact notMem_map_succAboveEmb i B₂ (h2' ▸ mem_insert_self i _)

/-- Slice cardinality partition `#(inSlice i 𝒜) + #(outSlice i 𝒜) = #𝒜`. -/
theorem card_inSlice_add_card_outSlice (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1)))) :
    #(inSlice i 𝒜) + #(outSlice i 𝒜) = #𝒜 := by
  rw [← card_fromSlices i, fromSlices_inSlice_outSlice]

@[simp] theorem simplicialLt_map_succAboveEmb (i : Fin (n + 1)) {B C : Finset (Fin n)} :
    simplicialLt (B.map i.succAboveEmb) (C.map i.succAboveEmb) ↔ simplicialLt B C :=
  simplicialLt_map_orderEmbedding i.succAboveOrderEmb

@[simp] theorem simplicialLt_insert_map_succAboveEmb (i : Fin (n + 1)) {B C : Finset (Fin n)} :
    simplicialLt (insert i (B.map i.succAboveEmb)) (insert i (C.map i.succAboveEmb)) ↔
      simplicialLt B C := by
  have hlex : lexLt (insert i (B.map i.succAboveEmb)) (insert i (C.map i.succAboveEmb)) ↔
      lexLt (B.map i.succAboveEmb) (C.map i.succAboveEmb) := by
    rw [lexLt_iff_exists_mem_notMem_forall_lt, lexLt_iff_exists_mem_notMem_forall_lt]; constructor
    · rintro ⟨a, haB, haC, hpre⟩; have hai : a ≠ i := fun h ↦ haC (by simp [h])
      refine ⟨a, (mem_insert.mp haB).resolve_left hai, fun h ↦ haC (mem_insert_of_mem h),
        fun z hza ↦ by by_cases hzi : z = i; · subst hzi; simp
                       · simpa [mem_insert, hzi] using hpre z hza⟩
    · rintro ⟨a, haB, haC, hpre⟩; have hai : a ≠ i := fun h ↦ notMem_map_succAboveEmb i B (h ▸ haB)
      refine ⟨a, mem_insert_of_mem haB, fun h ↦ haC ((mem_insert.mp h).resolve_left hai),
        fun z hza ↦ by by_cases hzi : z = i; · subst hzi; simp
                       · simpa [mem_insert, hzi] using hpre z hza⟩
  rw [simplicialLt_iff, card_insert_of_notMem (notMem_map_succAboveEmb i B),
    card_insert_of_notMem (notMem_map_succAboveEmb i C), Nat.add_lt_add_iff_right,
    Nat.add_right_cancel_iff, hlex, ← simplicialLt_iff, simplicialLt_map_succAboveEmb]

private lemma symmDiff_insert_left_of_notMem {α : Type*} [DecidableEq α] {i : α} {A B : Finset α}
    (hiA : i ∉ A) (hiB : i ∉ B) : symmDiff (insert i A) (insert i B) = symmDiff A B := by
  ext x; by_cases hxi : x = i; · subst hxi; simp [mem_symmDiff, hiA, hiB]
  · simp [mem_symmDiff, hxi]

private lemma symmDiff_map_succAboveEmb (i : Fin (n + 1)) (B C : Finset (Fin n)) :
    symmDiff (B.map i.succAboveEmb) (C.map i.succAboveEmb) =
      (symmDiff B C).map i.succAboveEmb := by
  ext x; simp only [mem_symmDiff, mem_map, Fin.succAboveEmb_apply]
  refine ⟨?_, fun ⟨j, hBC, hx⟩ ↦ hx ▸ by simpa [Fin.succAbove_right_inj] using hBC⟩
  rintro (⟨⟨j, hjB, rfl⟩, hC⟩ | ⟨⟨j, hjC, rfl⟩, hB⟩)
  · exact ⟨j, Or.inl ⟨hjB, fun h ↦ hC ⟨j, h, rfl⟩⟩, rfl⟩
  · exact ⟨j, Or.inr ⟨hjC, fun h ↦ hB ⟨j, h, rfl⟩⟩, rfl⟩

/-- Slice identity `inSlice i (cubeClosedNhd 𝒜) = cubeClosedNhd (inSlice i 𝒜) ∪ outSlice i 𝒜`. -/
theorem inSlice_cubeClosedNhd (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1)))) :
    inSlice i (cubeClosedNhd 𝒜) = cubeClosedNhd (inSlice i 𝒜) ∪ outSlice i 𝒜 := by
  ext B; simp only [mem_inSlice, mem_cubeClosedNhd, mem_union, mem_outSlice]; constructor
  · rintro (hB | ⟨A, hA, hd⟩)
    · exact Or.inl (Or.inl hB)
    · rw [symmDiff_comm] at hd; obtain ⟨x, rfl⟩ := card_symmDiff_eq_one_iff.mp hd
      by_cases hxi : x = i
      · rw [hxi, symmDiff_singleton_of_mem (mem_insert_self i _),
          erase_insert (notMem_map_succAboveEmb i B)] at hA; exact Or.inr hA
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
        have heq : symmDiff (insert i (B.map i.succAboveEmb)) {i.succAbove j} =
            insert i ((symmDiff B {j}).map i.succAboveEmb) := by
          rw [show ({i.succAbove j} : Finset (Fin (n + 1))) = ({j} : Finset (Fin n)).map
              i.succAboveEmb by ext y; simp, ← symmDiff_map_succAboveEmb]; ext y
          by_cases hyi : y = i; · rw [hyi]; simp [mem_symmDiff]
          · simp [mem_symmDiff, hyi]
        rw [heq] at hA; exact Or.inl (Or.inr ⟨symmDiff B {j}, hA,
          by rw [symmDiff_comm, card_symmDiff_eq_one_iff]; exact ⟨j, rfl⟩⟩)
  · rintro ((hB | ⟨C, hC, hd⟩) | hB_out)
    · exact Or.inl hB
    · refine Or.inr ⟨insert i (C.map i.succAboveEmb), hC, ?_⟩
      rwa [symmDiff_insert_left_of_notMem (notMem_map_succAboveEmb i C)
        (notMem_map_succAboveEmb i B), symmDiff_map_succAboveEmb, card_map]
    · exact Or.inr ⟨B.map i.succAboveEmb, hB_out, card_symmDiff_eq_one_iff.mpr
        ⟨i, (symmDiff_singleton_of_notMem (notMem_map_succAboveEmb i B)).symm⟩⟩

/-- Slice identity `outSlice i (cubeClosedNhd 𝒜) = cubeClosedNhd (outSlice i 𝒜) ∪ inSlice i 𝒜`. -/
theorem outSlice_cubeClosedNhd (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1)))) :
    outSlice i (cubeClosedNhd 𝒜) = cubeClosedNhd (outSlice i 𝒜) ∪ inSlice i 𝒜 := by
  ext B; simp only [mem_outSlice, mem_cubeClosedNhd, mem_union, mem_inSlice]; constructor
  · rintro (hB | ⟨A, hA, hd⟩)
    · exact Or.inl (Or.inl hB)
    · rw [symmDiff_comm] at hd; obtain ⟨x, rfl⟩ := card_symmDiff_eq_one_iff.mp hd
      by_cases hxi : x = i
      · rw [hxi, symmDiff_singleton_of_notMem (notMem_map_succAboveEmb i B)] at hA; exact Or.inr hA
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxi
        rw [show ({i.succAbove j} : Finset (Fin (n + 1))) = ({j} : Finset (Fin n)).map
            i.succAboveEmb by ext y; simp, symmDiff_map_succAboveEmb] at hA
        exact Or.inl (Or.inr ⟨symmDiff B {j}, hA,
          by rw [symmDiff_comm, card_symmDiff_eq_one_iff]; exact ⟨j, rfl⟩⟩)
  · rintro ((hB | ⟨C, hC, hd⟩) | hB_in)
    · exact Or.inl hB
    · refine Or.inr ⟨C.map i.succAboveEmb, hC, ?_⟩; rwa [symmDiff_map_succAboveEmb, card_map]
    · refine Or.inr ⟨insert i (B.map i.succAboveEmb), hB_in, card_symmDiff_eq_one_iff.mpr ⟨i, ?_⟩⟩
      rw [symmDiff_singleton_of_mem (mem_insert_self i _),
        erase_insert (notMem_map_succAboveEmb i B)]

/-- Compresses the `i`-in and `i`-out coordinate slices of `𝒜` on `Fin (n + 1)` to canonical
simplicial initial segments on `Fin n`. -/
def sliceCompress (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1)))) :
    Finset (Finset (Fin (n + 1))) :=
  fromSlices i (simplicialInitSeg n #(inSlice i 𝒜)) (simplicialInitSeg n #(outSlice i 𝒜))

theorem sliceCompress_def (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1)))) :
    sliceCompress i 𝒜 = fromSlices i (simplicialInitSeg n #(inSlice i 𝒜))
      (simplicialInitSeg n #(outSlice i 𝒜)) := rfl

/-- Slice compression preserves family cardinality: `#(sliceCompress i 𝒜) = #𝒜`. -/
@[simp] theorem card_sliceCompress (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1)))) :
    #(sliceCompress i 𝒜) = #𝒜 := by
  have hcard : ∀ 𝒮 : Finset (Finset (Fin n)), #(simplicialInitSeg n #𝒮) = #𝒮 :=
    fun 𝒮 ↦ card_simplicialInitSeg_of_le ((card_le_univ 𝒮).trans_eq (by simp))
  rw [sliceCompress_def, card_fromSlices, hcard, hcard, card_inSlice_add_card_outSlice]

/-- Under the dimension-`n` closed-neighborhood inequality, `sliceCompress i 𝒜` does not increase
`#(cubeClosedNhd 𝒜)`. -/
theorem card_cubeClosedNhd_sliceCompress_le (i : Fin (n + 1)) (𝒜 : Finset (Finset (Fin (n + 1))))
    (ih : ∀ ℬ : Finset (Finset (Fin n)),
      #(cubeClosedNhd (simplicialInitSeg n #ℬ)) ≤ #(cubeClosedNhd ℬ)) :
    #(cubeClosedNhd (sliceCompress i 𝒜)) ≤ #(cubeClosedNhd 𝒜) := by
  have hcard : ∀ 𝒮 : Finset (Finset (Fin n)), #(simplicialInitSeg n #𝒮) = #𝒮 :=
    fun 𝒮 ↦ card_simplicialInitSeg_of_le ((card_le_univ 𝒮).trans_eq (by simp))
  have hbound : ∀ 𝒮₁ 𝒮₂ : Finset (Finset (Fin n)),
      #(cubeClosedNhd (simplicialInitSeg n #𝒮₁) ∪ simplicialInitSeg n #𝒮₂) ≤
        #(cubeClosedNhd 𝒮₁ ∪ 𝒮₂) := fun 𝒮₁ 𝒮₂ ↦ by
    rw [((isSimplicialInitSeg_simplicialInitSeg n _).cubeClosedNhd).card_union
      (isSimplicialInitSeg_simplicialInitSeg n _)]
    exact max_le ((ih 𝒮₁).trans (card_le_card subset_union_left))
      (by rw [hcard]; exact card_le_card subset_union_right)
  rw [sliceCompress_def, ← card_inSlice_add_card_outSlice i (cubeClosedNhd _),
    ← card_inSlice_add_card_outSlice i (cubeClosedNhd 𝒜), inSlice_cubeClosedNhd,
    outSlice_cubeClosedNhd, inSlice_fromSlices, outSlice_fromSlices, inSlice_cubeClosedNhd,
    outSlice_cubeClosedNhd]
  exact Nat.add_le_add (hbound _ _) (hbound _ _)

/-- Slice compression strictly decreases `∑ A ∈ 𝒜, simplicialRank A` whenever either coordinate
slice in direction `i` is not a simplicial initial segment. -/
theorem sum_simplicialRank_sliceCompress_lt {i : Fin (n + 1)} {𝒜 : Finset (Finset (Fin (n + 1)))}
    (hi : ¬ IsSimplicialInitSeg (inSlice i 𝒜) ∨ ¬ IsSimplicialInitSeg (outSlice i 𝒜)) :
    ∑ A ∈ sliceCompress i 𝒜, simplicialRank A < ∑ A ∈ 𝒜, simplicialRank A := by
  have hsum_decomp : ∀ 𝒞 : Finset (Finset (Fin (n + 1))), ∑ A ∈ 𝒞, simplicialRank A =
      (∑ B ∈ inSlice i 𝒞, simplicialRank (insert i (B.map i.succAboveEmb))) +
        ∑ B ∈ outSlice i 𝒞, simplicialRank (B.map i.succAboveEmb) := fun 𝒞 ↦ by
    conv_lhs => rw [← fromSlices_inSlice_outSlice i 𝒞, fromSlices_def]
    have hdisj : Disjoint ((inSlice i 𝒞).image fun B ↦ insert i (B.map i.succAboveEmb))
        ((outSlice i 𝒞).image fun B ↦ B.map i.succAboveEmb) :=
      disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases mem_image.mp h1 with ⟨_, -, rfl⟩; rcases mem_image.mp h2 with ⟨B₂, -, h2'⟩
        exact notMem_map_succAboveEmb i B₂ (h2' ▸ mem_insert_self i _)
    rw [sum_union hdisj, sum_image (insert_map_succAboveEmb_injective i).injOn,
      sum_image (map_succAboveEmb_injective i).injOn]
  have hm₁ {X Y : Finset (Fin n)} (h : simplicialLt X Y) :=
    simplicialLt_iff_simplicialRank_lt.mp ((simplicialLt_insert_map_succAboveEmb i).mpr h)
  have hm₂ {X Y : Finset (Fin n)} (h : simplicialLt X Y) :=
    simplicialLt_iff_simplicialRank_lt.mp ((simplicialLt_map_succAboveEmb i).mpr h)
  rw [sliceCompress_def, hsum_decomp, hsum_decomp 𝒜, inSlice_fromSlices, outSlice_fromSlices]
  exact hi.elim
    (fun h1 ↦ add_lt_add_of_lt_of_le
      (sum_simplicialInitSeg_lt_of_not_isSimplicialInitSeg h1 @hm₁)
      (sum_simplicialInitSeg_le_of_strictMono (outSlice i 𝒜) @hm₂))
    fun h2 ↦ add_lt_add_of_le_of_lt
      (sum_simplicialInitSeg_le_of_strictMono (inSlice i 𝒜) @hm₁)
      (sum_simplicialInitSeg_lt_of_not_isSimplicialInitSeg h2 @hm₂)

/-- If all `i`-in and `i`-out coordinate slices of `𝒜` are simplicial initial segments, then any
inversion `X ∉ 𝒜`, `Y ∈ 𝒜`, `simplicialLt X Y` forces `Y = Xᶜ`. -/
theorem eq_compl_of_all_slices {n : ℕ} {𝒜 : Finset (Finset (Fin (n + 1)))}
    (hin : ∀ i : Fin (n + 1), IsSimplicialInitSeg (inSlice i 𝒜))
    (hout : ∀ i : Fin (n + 1), IsSimplicialInitSeg (outSlice i 𝒜))
    {X Y : Finset (Fin (n + 1))} (hX : X ∉ 𝒜) (hY : Y ∈ 𝒜) (hXY : simplicialLt X Y) : Y = Xᶜ := by
  ext i; rw [mem_compl]; constructor
  · intro hiY hiX
    have hX' : insert i ((projSlice i X).map i.succAboveEmb) = X := by
      rw [map_succAboveEmb_projSlice, insert_erase hiX]
    have hY' : insert i ((projSlice i Y).map i.succAboveEmb) = Y := by
      rw [map_succAboveEmb_projSlice, insert_erase hiY]
    exact hX (hX' ▸ mem_inSlice.mp (hin i (mem_inSlice.mpr (hY'.symm ▸ hY))
      (by rwa [← hX', ← hY', simplicialLt_insert_map_succAboveEmb] at hXY)))
  · intro hiX; by_contra hiY
    have hX' : (projSlice i X).map i.succAboveEmb = X := by
      rw [map_succAboveEmb_projSlice, erase_eq_of_notMem hiX]
    have hY' : (projSlice i Y).map i.succAboveEmb = Y := by
      rw [map_succAboveEmb_projSlice, erase_eq_of_notMem hiY]
    exact hX (hX' ▸ mem_outSlice.mp (hout i (mem_outSlice.mpr (hY'.symm ▸ hY))
      (by rwa [← hX', ← hY', simplicialLt_map_succAboveEmb] at hXY)))

/-- If `𝒜` is not a simplicial initial segment while all its coordinate slices are, then `𝒜`
differs from `simplicialInitSeg (n + 1) #𝒜` by a unique adjacent antipodal swap `(X₀, X₀ᶜ)`. -/
theorem existsUnique_antipodal_swap_of_all_slices {n : ℕ} {𝒜 : Finset (Finset (Fin (n + 1)))}
    (hin : ∀ i : Fin (n + 1), IsSimplicialInitSeg (inSlice i 𝒜))
    (hout : ∀ i : Fin (n + 1), IsSimplicialInitSeg (outSlice i 𝒜))
    (hnot : ¬ IsSimplicialInitSeg 𝒜) :
    ∃! X₀ : Finset (Fin (n + 1)), X₀ ∉ 𝒜 ∧ X₀ᶜ ∈ 𝒜 ∧ simplicialLt X₀ X₀ᶜ ∧
      (∀ Z, ¬ (simplicialLt X₀ Z ∧ simplicialLt Z X₀ᶜ)) ∧
      𝒜 = insert X₀ᶜ (univ.filter fun Z ↦ simplicialLt Z X₀) ∧
      simplicialInitSeg (n + 1) #𝒜 = insert X₀ (univ.filter fun Z ↦ simplicialLt Z X₀) := by
  have hinv := @eq_compl_of_all_slices n 𝒜 hin hout
  have hex : ∃ X₀ Y₀ : Finset (Fin (n + 1)), Y₀ ∈ 𝒜 ∧ simplicialLt X₀ Y₀ ∧ X₀ ∉ 𝒜 := by
    by_contra! h; exact hnot h
  obtain ⟨X₀, Y₀, hY₀, hXY₀, hX₀⟩ := hex; obtain rfl : Y₀ = X₀ᶜ := hinv hX₀ hY₀ hXY₀
  have hno_between : ∀ Z, ¬ (simplicialLt X₀ Z ∧ simplicialLt Z X₀ᶜ) := fun Z ⟨h1, h2⟩ ↦ by
    by_cases hZ : Z ∈ 𝒜; · exact simplicialLt_irrefl Z ((hinv hX₀ hZ h1) ▸ h2)
    · exact simplicialLt_irrefl X₀
        ((by rw [← compl_compl Z, ← hinv hZ hY₀ h2, compl_compl] : Z = X₀) ▸ h1)
  set 𝒮 : Finset (Finset (Fin (n + 1))) := univ.filter fun Z ↦ simplicialLt Z X₀
  have h𝒮_sub : 𝒮 ⊆ 𝒜 := fun Z hZ ↦ by
    have hlt := (mem_filter.mp hZ).2; by_contra hZA
    exact simplicialLt_irrefl X₀ ((by
      rw [← compl_compl Z, ← hinv hZA hY₀ (simplicialLt_trans hlt hXY₀), compl_compl] :
        Z = X₀) ▸ hlt)
  have h𝒜_eq : 𝒜 = insert X₀ᶜ 𝒮 := by
    ext Z; simp only [mem_insert, mem_filter, mem_univ, true_and, 𝒮]
    refine ⟨fun hZ ↦ ?_,
      fun h ↦ h.elim (fun hZc ↦ hZc ▸ hY₀) fun hlt ↦ h𝒮_sub (mem_filter.mpr ⟨mem_univ Z, hlt⟩)⟩
    rcases simplicialLt_trichotomous Z X₀ with hlt | rfl | hgt
    · exact Or.inr hlt
    · exact (hX₀ hZ).elim
    · exact Or.inl (hinv hX₀ hZ hgt)
  have hℐ_eq : simplicialInitSeg (n + 1) #𝒜 = insert X₀ 𝒮 := by
    have hX₀_not : X₀ ∉ 𝒮 := fun h ↦ simplicialLt_irrefl X₀ (mem_filter.mp h).2
    have hX₀c_not : X₀ᶜ ∉ 𝒮 := fun h ↦ simplicialLt_asymm hXY₀ (mem_filter.mp h).2
    have hinit : IsSimplicialInitSeg (insert X₀ 𝒮) := fun A B hB hAB ↦
      (mem_insert.mp hB).elim (fun hBX ↦ mem_insert_of_mem (mem_filter.mpr ⟨mem_univ A, hBX ▸ hAB⟩))
        fun hB𝒮 ↦ mem_insert_of_mem
          (mem_filter.mpr ⟨mem_univ A, simplicialLt_trans hAB (mem_filter.mp hB𝒮).2⟩)
    rw [show #𝒜 = #(insert X₀ 𝒮) by
      rw [h𝒜_eq, card_insert_of_notMem hX₀_not, card_insert_of_notMem hX₀c_not],
      ← isSimplicialInitSeg_iff_eq_simplicialInitSeg.mp hinit]
  refine ⟨X₀, ⟨hX₀, hY₀, hXY₀, hno_between, h𝒜_eq, hℐ_eq⟩, fun X₁ ⟨hX₁, hX₁c, hX₁lt, _, _, _⟩ ↦ ?_⟩
  rcases simplicialLt_trichotomous X₁ X₀ with hlt | rfl | hgt
  · exact (hX₁ (h𝒮_sub (mem_filter.mpr ⟨mem_univ X₁, hlt⟩))).elim
  · rfl
  · exact compl_involutive.injective (hinv hX₀ hX₁c (simplicialLt_trans hgt hX₁lt))

private lemma cubeClosedNhd_singleton_subset_of_witness {m : ℕ}
    {X₀ : Finset (Fin m)} {𝒜 : Finset (Finset (Fin m))} {y : Fin m} (hy : y ∈ X₀)
    (herase : ∀ x ∈ X₀, X₀.erase x ∈ 𝒜) (hins : ∀ x ∉ X₀, (insert x X₀).erase y ∈ 𝒜) :
    cubeClosedNhd {X₀} ⊆ cubeClosedNhd 𝒜 := fun B hB ↦ by
  rcases mem_cubeClosedNhd.mp hB with hBX₀ | ⟨C, hCX₀, hd⟩
  · rw [mem_singleton.mp hBX₀]
    exact mem_cubeClosedNhd.mpr (Or.inr ⟨X₀.erase y, herase y hy, card_symmDiff_erase_self hy⟩)
  · rw [mem_singleton.mp hCX₀] at hd; obtain ⟨x, rfl⟩ := card_symmDiff_eq_one_iff.mp hd
    by_cases hxX₀ : x ∈ X₀
    · rw [symmDiff_singleton_of_mem hxX₀]; exact subset_cubeClosedNhd 𝒜 (herase x hxX₀)
    · rw [symmDiff_singleton_of_notMem hxX₀]
      exact mem_cubeClosedNhd.mpr (Or.inr ⟨(insert x X₀).erase y, hins x hxX₀,
        card_symmDiff_erase_self (mem_insert_of_mem hy)⟩)

/-- If `𝒜` is not a simplicial initial segment while all its coordinate slices are, then
`cubeClosedNhd (simplicialInitSeg (n + 1) #𝒜) ⊆ cubeClosedNhd 𝒜`. -/
theorem cubeClosedNhd_simplicialInitSeg_subset_of_all_slices {n : ℕ}
    {𝒜 : Finset (Finset (Fin (n + 1)))}
    (hin : ∀ i : Fin (n + 1), IsSimplicialInitSeg (inSlice i 𝒜))
    (hout : ∀ i : Fin (n + 1), IsSimplicialInitSeg (outSlice i 𝒜))
    (hnot : ¬ IsSimplicialInitSeg 𝒜) :
    cubeClosedNhd (simplicialInitSeg (n + 1) #𝒜) ⊆ cubeClosedNhd 𝒜 := by
  obtain ⟨X₀, ⟨-, hY₀, hXY₀, hno_between, h𝒜_eq, hℐ_eq⟩, -⟩ :=
    existsUnique_antipodal_swap_of_all_slices hin hout hnot
  set 𝒮 : Finset (Finset (Fin (n + 1))) := univ.filter fun Z ↦ simplicialLt Z X₀
  have h𝒮_sub : 𝒮 ⊆ 𝒜 := h𝒜_eq ▸ subset_insert X₀ᶜ 𝒮
  let k := #X₀
  have hsum_card : k + #X₀ᶜ = n + 1 := by
    have hc := card_add_card_compl X₀; rwa [Fintype.card_fin] at hc
  have hk_le : k ≤ #X₀ᶜ := hXY₀.elim Nat.le_of_lt fun ⟨heq, _⟩ ↦ heq.le
  have hkc_le : #X₀ᶜ ≤ k + 1 := by
    by_contra! hgt; obtain ⟨Z, -, hZcard⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin (n + 1)))) (n := k + 1)
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact hno_between Z ⟨Or.inl (by omega), Or.inl (by omega)⟩
  rw [hℐ_eq, ← singleton_union, cubeClosedNhd_union]
  rcases Nat.eq_or_lt_of_le hk_le with hkc_eq | hkc_gt
  · have hlex_X₀ : lexLt X₀ X₀ᶜ := ((simplicialLt_iff.mp hXY₀).resolve_left (by omega)).2
    have h0_mem : (0 : Fin (n + 1)) ∈ X₀ := by
      obtain ⟨m, hmX, -, hpre⟩ := lexLt_iff_exists_mem_notMem_forall_lt.mp hlex_X₀
      by_cases hm0 : m = 0; · exact hm0 ▸ hmX
      · have hiff := hpre 0 (Fin.pos_iff_ne_zero.mpr hm0); rw [mem_compl] at hiff; tauto
    rcases lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : n = 1 := by have : 1 ≤ k := card_pos.mpr ⟨0, h0_mem⟩; omega
      have hk1 : #X₀ = 1 := by omega
      have hemp : (∅ : Finset (Fin 2)) ∈ 𝒜 :=
        h𝒮_sub (mem_filter.mpr ⟨mem_univ _, Or.inl (by simp [hk1])⟩)
      refine fun W _ ↦ mem_cubeClosedNhd.mpr ?_
      rcases le_or_gt #W 1 with hW1 | hW2
      · rcases eq_or_ne #W 0 with hW0 | hW1'
        · exact Or.inl ((card_eq_zero.mp hW0) ▸ hemp)
        · obtain ⟨w, rfl⟩ := card_eq_one.mp (by omega : #W = 1)
          exact Or.inr ⟨∅, hemp, by rw [bot_eq_empty.symm, bot_symmDiff, card_singleton]⟩
      · have hWuniv : W = univ := eq_univ_of_card W
          (by have := card_le_univ W; rw [Fintype.card_fin] at this ⊢; omega)
        have hsd : symmDiff X₀ᶜ (univ : Finset (Fin 2)) = X₀ := by
          ext z; simp [mem_symmDiff]
        exact Or.inr ⟨X₀ᶜ, hY₀, by rw [hWuniv, hsd, hk1]⟩
    · have h𝒮_mem : ∀ Z : Finset (Fin (n + 1)),
          (#Z < k ∨ (#Z = k ∧ (0 : Fin (n + 1)) ∈ Z ∧ Z ≠ X₀)) → Z ∈ 𝒮 := fun Z hZ ↦ by
        refine mem_filter.mpr ⟨mem_univ Z, hZ.elim Or.inl fun ⟨hZk, h0Z, hZne⟩ ↦ ?_⟩
        have hlex_Zc : lexLt Z X₀ᶜ := lexLt_iff_exists_mem_notMem_forall_lt.mpr
          ⟨0, h0Z, by simp [h0_mem], fun b hb ↦ (Fin.not_lt_zero b hb).elim⟩
        rcases simplicialLt_trichotomous Z X₀ with hlt | rfl | hgt
        · exact hlt
        · exact (hZne rfl).elim
        · exact (hno_between Z ⟨hgt, Or.inr ⟨hZk.trans hkc_eq, hlex_Zc⟩⟩).elim
      obtain ⟨y, hy_er⟩ := card_pos.mp (by rw [card_erase_of_mem h0_mem]; omega : 0 < #(X₀.erase 0))
      obtain ⟨hy0, hyX₀⟩ := mem_erase.mp hy_er
      refine union_subset (cubeClosedNhd_singleton_subset_of_witness hyX₀
        (fun x hx ↦ h𝒮_sub (h𝒮_mem _ (Or.inl (card_erase_lt_of_mem hx))))
        fun x hxX₀ ↦ h𝒮_sub (h𝒮_mem _ (Or.inr ⟨?_,
          mem_erase.mpr ⟨hy0.symm, mem_insert_of_mem h0_mem⟩,
          fun heq ↦ hxX₀ (heq ▸ mem_erase.mpr ⟨fun h ↦ hxX₀ (h ▸ hyX₀), mem_insert_self x X₀⟩)⟩)))
        (cubeClosedNhd_mono h𝒮_sub)
      rw [card_erase_of_mem (mem_insert_of_mem hyX₀), card_insert_of_notMem hxX₀]; omega
  · rcases eq_or_ne k 0 with hk0 | hk0
    · obtain rfl : n = 0 := by omega
      have hX₀_emp : X₀ = ∅ := card_eq_zero.mp hk0
      have huniv_in : (univ : Finset (Fin 1)) ∈ 𝒜 := by simpa [hX₀_emp] using hY₀
      refine fun B _ ↦ mem_cubeClosedNhd.mpr ?_
      rcases eq_or_ne B univ with rfl | hBne
      · exact Or.inl huniv_in
      · have hBemp : B = ∅ := by
          ext z; rw [Fin.eq_zero z]; simp only [notMem_empty, iff_false]
          intro hz; exact hBne (by ext w; rw [Fin.eq_zero w]; exact iff_of_true hz (mem_univ 0))
        exact Or.inr ⟨univ, huniv_in, by
          rw [hBemp, ← bot_eq_empty, symmDiff_bot, card_univ, Fintype.card_fin]⟩
    · have h𝒮_mem : ∀ Z : Finset (Fin (n + 1)), (#Z ≤ k ∧ Z ≠ X₀) → Z ∈ 𝒮 := fun Z ⟨hZk, hZne⟩ ↦ by
        refine mem_filter.mpr ⟨mem_univ Z, (lt_or_eq_of_le hZk).elim Or.inl fun _ ↦ ?_⟩
        rcases simplicialLt_trichotomous Z X₀ with hlt | rfl | hgt
        · exact hlt
        · exact (hZne rfl).elim
        · exact (hno_between Z ⟨hgt, Or.inl (by omega)⟩).elim
      obtain ⟨y, hyX₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hk0)
      refine union_subset (cubeClosedNhd_singleton_subset_of_witness hyX₀
        (fun x hx ↦ let hlt := card_erase_lt_of_mem hx;
          h𝒮_sub (h𝒮_mem _ ⟨hlt.le, fun h ↦ hlt.ne (congrArg card h)⟩))
        fun x hxX₀ ↦ h𝒮_sub (h𝒮_mem _ ⟨?_,
          fun heq ↦ hxX₀ (heq ▸ mem_erase.mpr ⟨fun h ↦ hxX₀ (h ▸ hyX₀), mem_insert_self x X₀⟩)⟩))
        (cubeClosedNhd_mono h𝒮_sub)
      rw [card_erase_of_mem (mem_insert_of_mem hyX₀), card_insert_of_notMem hxX₀]; omega
end CoordinateSlices

section HarperTheorem
/-- **Harper's Vertex-Isoperimetric Theorem** (closed-neighborhood form on `Fin n`): replacing `𝒜`
by `simplicialInitSeg n #𝒜` does not increase `#(cubeClosedNhd 𝒜)`. -/
theorem card_cubeClosedNhd_simplicialInitSeg_le {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    #(cubeClosedNhd (simplicialInitSeg n #𝒜)) ≤ #(cubeClosedNhd 𝒜) := by
  induction n with
  | zero => revert 𝒜; decide
  | succ n ih =>
    suffices ∀ R : ℕ, ∀ ℬ : Finset (Finset (Fin (n + 1))), ∑ A ∈ ℬ, simplicialRank A = R →
        #(cubeClosedNhd (simplicialInitSeg (n + 1) #ℬ)) ≤ #(cubeClosedNhd ℬ) from this _ 𝒜 rfl
    intro R; induction R using Nat.strong_induction_on with
    | ind R ihR =>
      intro ℬ hR; by_cases hinit : IsSimplicialInitSeg ℬ
      · rw [← isSimplicialInitSeg_iff_eq_simplicialInitSeg.mp hinit]
      · by_cases hslice : ∃ i : Fin (n + 1),
            ¬ IsSimplicialInitSeg (inSlice i ℬ) ∨ ¬ IsSimplicialInitSeg (outSlice i ℬ)
        · obtain ⟨i, hi⟩ := hslice
          rw [← card_sliceCompress i ℬ]
          exact (ihR _ (hR ▸ sum_simplicialRank_sliceCompress_lt hi) (sliceCompress i ℬ) rfl).trans
            (card_cubeClosedNhd_sliceCompress_le i ℬ ih)
        · push Not at hslice; exact card_le_card
            (cubeClosedNhd_simplicialInitSeg_subset_of_all_slices
              (fun i ↦ (hslice i).1) (fun i ↦ (hslice i).2) hinit)

/-- **Harper's Vertex-Isoperimetric Theorem** (vertex-boundary form on `Fin n`). -/
theorem card_cubeVertexBoundary_simplicialInitSeg_le {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    #(cubeVertexBoundary (simplicialInitSeg n #𝒜)) ≤ #(cubeVertexBoundary 𝒜) := by
  have h0 : #(simplicialInitSeg n #𝒜) = #𝒜 :=
    card_simplicialInitSeg_of_le ((card_le_univ 𝒜).trans_eq (by simp))
  have h1 := card_add_card_cubeVertexBoundary (simplicialInitSeg n #𝒜)
  have h2 := card_add_card_cubeVertexBoundary 𝒜; have := card_cubeClosedNhd_simplicialInitSeg_le 𝒜
  omega

/-- **Harper's Vertex-Isoperimetric Theorem** (closed-neighborhood form on `[Fintype α]`). -/
theorem card_cubeClosedNhd_simplicialInitSeg_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) :
    #(cubeClosedNhd (simplicialInitSeg (Fintype.card α) #𝒜)) ≤ #(cubeClosedNhd 𝒜) := by
  simpa [cubeClosedNhd_map_finsetCongr] using card_cubeClosedNhd_simplicialInitSeg_le
    (𝒜.map (Fintype.equivFin α).finsetCongr.toEmbedding)

/-- **Harper's Vertex-Isoperimetric Theorem** (vertex-boundary form on `[Fintype α]`). -/
theorem card_cubeVertexBoundary_simplicialInitSeg_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (𝒜 : Finset (Finset α)) :
    #(cubeVertexBoundary (simplicialInitSeg (Fintype.card α) #𝒜)) ≤ #(cubeVertexBoundary 𝒜) := by
  simpa [cubeVertexBoundary_map_finsetCongr] using card_cubeVertexBoundary_simplicialInitSeg_le
    (𝒜.map (Fintype.equivFin α).finsetCongr.toEmbedding)
end HarperTheorem

/-! ### 5. Hamming-Ball & Half-Cube Corollaries and Benchmark Witnesses -/

section Corollaries
private lemma card_filter_card_le_fin (n r : ℕ) :
    #(univ.filter fun A : Finset (Fin n) ↦ #A ≤ r) = ∑ j ∈ range (r + 1), n.choose j := by
  have heq : (univ.filter fun A : Finset (Fin n) ↦ #A ≤ r) =
      (range (r + 1)).biUnion fun j ↦ (univ : Finset (Fin n)).powersetCard j := by
    ext A; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, Nat.lt_succ_iff,
      mem_powersetCard_univ]
    exact ⟨fun h ↦ ⟨#A, h, rfl⟩, fun ⟨j, hj, hAj⟩ ↦ hAj ▸ hj⟩
  rw [heq, card_biUnion]
  · refine sum_congr rfl fun j _ ↦ ?_; rw [card_powersetCard, card_univ, Fintype.card_fin]
  · intro i _ j _ hij; exact disjoint_left.mpr fun _ hAi hAj ↦
      hij ((mem_powersetCard_univ.mp hAi).symm.trans (mem_powersetCard_univ.mp hAj))

/-- `simplicialInitSeg n (∑_{j ≤ r} C(n, j))` is the Hamming ball of radius `r` on `Fin n`. -/
theorem simplicialInitSeg_sum_choose (n r : ℕ) :
    simplicialInitSeg n (∑ j ∈ range (r + 1), n.choose j) =
      univ.filter fun A : Finset (Fin n) ↦ #A ≤ r := by
  have hinit : IsSimplicialInitSeg (univ.filter fun A : Finset (Fin n) ↦ #A ≤ r) :=
    fun A B hB hAB ↦ mem_filter.mpr ⟨mem_univ A,
      (hAB.elim Nat.le_of_lt fun ⟨heq, _⟩ ↦ heq.le).trans (mem_filter.mp hB).2⟩
  rw [← card_filter_card_le_fin n r, ← isSimplicialInitSeg_iff_eq_simplicialInitSeg.mp hinit]

/-- Closed neighborhood of the radius-`r` Hamming ball on `Fin n` is the radius-`(r + 1)` ball. -/
theorem cubeClosedNhd_filter_card_le (n r : ℕ) :
    cubeClosedNhd (univ.filter fun A : Finset (Fin n) ↦ #A ≤ r) =
      univ.filter fun B : Finset (Fin n) ↦ #B ≤ r + 1 := by
  ext B; simp only [mem_cubeClosedNhd, mem_filter, mem_univ, true_and]; constructor
  · rintro (hBr | ⟨A, hAr, hd⟩)
    · exact Nat.le_succ_of_le hBr
    · obtain ⟨x, rfl⟩ := card_symmDiff_eq_one_iff.mp hd
      by_cases hxA : x ∈ A
      · rw [symmDiff_singleton_of_mem hxA]; exact card_erase_le.trans (Nat.le_succ_of_le hAr)
      · rw [symmDiff_singleton_of_notMem hxA, card_insert_of_notMem hxA]; exact Nat.succ_le_succ hAr
  · intro hBr1; rcases le_or_gt #B r with hBr | hgt
    · exact Or.inl hBr
    · obtain ⟨x, hxB⟩ := card_pos.mp (by omega : 0 < #B)
      refine Or.inr ⟨B.erase x, ?_, card_symmDiff_erase_self hxB⟩; rw [card_erase_of_mem hxB]; omega

/-- Vertex-boundary cardinality of the Hamming ball `simplicialInitSeg n (∑_{j ≤ r} C(n, j))`. -/
theorem card_cubeVertexBoundary_simplicialInitSeg_sum_choose (n r : ℕ) :
    #(cubeVertexBoundary (simplicialInitSeg n (∑ j ∈ range (r + 1), n.choose j))) =
      n.choose (r + 1) := by
  rw [simplicialInitSeg_sum_choose]
  have h1 := card_add_card_cubeVertexBoundary (univ.filter fun A : Finset (Fin n) ↦ #A ≤ r)
  rw [cubeClosedNhd_filter_card_le, card_filter_card_le_fin, card_filter_card_le_fin,
    show r + 1 + 1 = (r + 1) + 1 from rfl, sum_range_succ _ (r + 1)] at h1; omega

/-- **Hamming-Ball Closed-Neighborhood Bound**: if `∑_{j ≤ r} C(|α|, j) ≤ #𝒜`, then
`∑_{j ≤ r + 1} C(|α|, j) ≤ #(cubeClosedNhd 𝒜)`. -/
theorem sum_choose_le_card_cubeClosedNhd {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : ∑ j ∈ range (r + 1), (Fintype.card α).choose j ≤ #𝒜) :
    ∑ j ∈ range (r + 2), (Fintype.card α).choose j ≤ #(cubeClosedNhd 𝒜) := by
  rw [← card_filter_card_le_fin (Fintype.card α) (r + 1), ← cubeClosedNhd_filter_card_le,
    ← simplicialInitSeg_sum_choose]
  exact (card_le_card (cubeClosedNhd_mono (simplicialInitSeg_mono h𝒜))).trans
    (card_cubeClosedNhd_simplicialInitSeg_card_le 𝒜)

/-- **Hamming-Ball Vertex-Boundary Bound**: if `#𝒜 = ∑_{j ≤ r} C(|α|, j)`, then
`(|α|).choose (r + 1) ≤ #(cubeVertexBoundary 𝒜)`. -/
theorem choose_succ_le_card_cubeVertexBoundary {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    {𝒜 : Finset (Finset α)} (h𝒜 : #𝒜 = ∑ j ∈ range (r + 1), (Fintype.card α).choose j) :
    (Fintype.card α).choose (r + 1) ≤ #(cubeVertexBoundary 𝒜) := by
  simpa [h𝒜, card_cubeVertexBoundary_simplicialInitSeg_sum_choose] using
    card_cubeVertexBoundary_simplicialInitSeg_card_le 𝒜

private lemma card_odd_hammingBall (d : ℕ) :
    #(univ.filter fun A : Finset (Fin (2 * d + 1)) ↦ #A ≤ d) = 2 ^ (2 * d) := by
  set ℬ : Finset (Finset (Fin (2 * d + 1))) := univ.filter fun A ↦ #A ≤ d
  have hnot : (univ.filter fun A : Finset (Fin (2 * d + 1)) ↦ ¬ #A ≤ d) = ℬ.image compl := by
    ext A; simp only [ℬ, mem_filter, mem_univ, true_and, mem_image]
    refine ⟨fun h ↦ ⟨Aᶜ, ?_, compl_compl A⟩, fun ⟨B, hB, hBA⟩ ↦ ?_⟩
    · have hc := card_add_card_compl A; rw [Fintype.card_fin] at hc; omega
    · subst hBA; have hc := card_add_card_compl B; rw [Fintype.card_fin] at hc; omega
  have hp := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin (2 * d + 1)))))
    (fun A : Finset (Fin (2 * d + 1)) ↦ #A ≤ d)
  change #ℬ + #(univ.filter fun A : Finset (Fin (2 * d + 1)) ↦ ¬ #A ≤ d) = _ at hp
  rw [hnot, card_image_of_injective _ compl_involutive.injective, card_univ, Fintype.card_finset,
    Fintype.card_fin, pow_succ'] at hp; omega

private lemma card_cubeVertexBoundary_even_half_succ (d : ℕ) :
    #(cubeVertexBoundary (simplicialInitSeg (2 * d + 2) (2 ^ (2 * d + 1)))) =
      (2 * d + 2).choose (d + 1) := by
  set ℋ : Finset (Finset (Fin ((2 * d + 1) + 1))) :=
    univ.filter fun A ↦ #A < d + 1 ∨ (#A = d + 1 ∧ (0 : Fin ((2 * d + 1) + 1)) ∈ A)
  set ℬ : Finset (Finset (Fin (2 * d + 1))) := univ.filter fun B ↦ #B ≤ d
  have hℋ_init : IsSimplicialInitSeg ℋ := fun A B hB hAB ↦ by
    rw [mem_filter] at hB ⊢; refine ⟨mem_univ A, ?_⟩
    rcases lt_or_ge #A (d + 1) with hlt | hge; · exact Or.inl hlt
    · rcases hB.2 with hBk | ⟨hBk, h0B⟩
      · rcases hAB with hAB' | ⟨hAB', _⟩ <;> omega
      · rcases hAB with hAB' | ⟨hAB_eq, hlex⟩; · omega
        · obtain ⟨a, -, haB, hpre⟩ := lexLt_iff_exists_mem_notMem_forall_lt.mp hlex
          exact Or.inr ⟨hAB_eq.trans hBk,
            (hpre 0 (Fin.pos_iff_ne_zero.mpr fun h ↦ haB (h ▸ h0B))).mpr h0B⟩
  have hin : inSlice 0 ℋ = ℬ := by
    ext B; simp only [mem_inSlice, ℋ, ℬ, mem_filter, mem_univ, true_and, mem_insert_self,
      and_true, card_insert_of_notMem (notMem_map_succAboveEmb 0 B), card_map]; omega
  have hout : outSlice 0 ℋ = ℬ := by
    ext B; simp only [mem_outSlice, ℋ, ℬ, mem_filter, mem_univ, true_and,
      notMem_map_succAboveEmb 0 B, and_false, or_false, card_map]; omega
  have hℋ_card : #ℋ = 2 ^ (2 * d + 1) := by
    have hs := card_inSlice_add_card_outSlice 0 ℋ
    rw [hin, hout, card_odd_hammingBall] at hs; rw [pow_succ']; omega
  have hℐ_eq : simplicialInitSeg ((2 * d + 1) + 1) (2 ^ (2 * d + 1)) = ℋ :=
    (hℋ_card ▸ isSimplicialInitSeg_iff_eq_simplicialInitSeg.mp hℋ_init).symm
  have hnhd_ℬ : #(cubeClosedNhd ℬ) = #ℬ + (2 * d + 1).choose (d + 1) := by
    rw [cubeClosedNhd_filter_card_le, card_filter_card_le_fin, sum_range_succ,
      ← card_filter_card_le_fin]
  have hnhd_ℋ : #(cubeClosedNhd ℋ) = #ℋ + 2 * (2 * d + 1).choose (d + 1) := by
    have hs := card_inSlice_add_card_outSlice 0 (cubeClosedNhd ℋ)
    have hs0 := card_inSlice_add_card_outSlice 0 ℋ
    rw [inSlice_cubeClosedNhd, outSlice_cubeClosedNhd, hin, hout,
      union_eq_left.mpr (subset_cubeClosedNhd ℬ), hnhd_ℬ] at hs; rw [hin, hout] at hs0; omega
  have hbdry := card_add_card_cubeVertexBoundary ℋ
  have hpas : (2 * d + 2).choose (d + 1) =
      (2 * d + 1).choose d + (2 * d + 1).choose (d + 1) := Nat.choose_succ_succ (2 * d + 1) d
  have hsym := Nat.choose_symm (hk := (by omega : d ≤ 2 * d + 1))
  rw [show 2 * d + 1 - d = d + 1 by omega] at hsym
  change #(cubeVertexBoundary (simplicialInitSeg ((2 * d + 1) + 1) (2 ^ (2 * d + 1)))) =
    (2 * d + 2).choose (d + 1); rw [hℐ_eq]; omega

/-- Exact half-cube vertex-boundary evaluation on `Fin n` (`1 ≤ n`). -/
theorem card_cubeVertexBoundary_simplicialInitSeg_half {n : ℕ} (hn : 1 ≤ n) :
    #(cubeVertexBoundary (simplicialInitSeg n (2 ^ (n - 1)))) = n.choose (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa [Nat.mul_succ, show (2 * d + 2) / 2 = d + 1 by omega] using
      card_cubeVertexBoundary_even_half_succ d
  · rw [show 2 * k + 1 - 1 = 2 * k by omega, ← card_odd_hammingBall k, card_filter_card_le_fin,
      card_cubeVertexBoundary_simplicialInitSeg_sum_choose, show (2 * k + 1) / 2 = k by omega]
    simpa [show 2 * k + 1 - k = k + 1 by omega] using
      Nat.choose_symm (hk := (by omega : k ≤ 2 * k + 1))

/-- **Exact Half-Cube Vertex-Isoperimetric Theorem**: if `1 ≤ |α|` and `#𝒜 = 2 ^ (|α| - 1)`, then
`(|α|).choose (|α| / 2) ≤ #(cubeVertexBoundary 𝒜)`. -/
theorem choose_half_le_card_cubeVertexBoundary {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 ≤ Fintype.card α) {𝒜 : Finset (Finset α)} (h𝒜 : #𝒜 = 2 ^ (Fintype.card α - 1)) :
    (Fintype.card α).choose (Fintype.card α / 2) ≤ #(cubeVertexBoundary 𝒜) := by
  simpa [h𝒜, card_cubeVertexBoundary_simplicialInitSeg_half hα] using
    card_cubeVertexBoundary_simplicialInitSeg_card_le 𝒜
end Corollaries

section Witnesses
/-- Attainment by `simplicialInitSeg 3 4` (`∂ = 3`) vs `2`-subcube (`∂ = 4`) on `Fin 3`. -/
theorem exists_harper_attainment_and_subcube_strict_fin_three :
    let ℐ : Finset (Finset (Fin 3)) := simplicialInitSeg 3 4
    let 𝒞 : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {0, 1}}
    Nontrivial (Fin 3) ∧ ℐ = {∅, {0}, {1}, {2}} ∧ #ℐ = 4 ∧
      cubeVertexBoundary ℐ = {{0, 1}, {0, 2}, {1, 2}} ∧ #(cubeVertexBoundary ℐ) = 3 ∧
      #𝒞 = 4 ∧ ¬ IsSimplicialInitSeg 𝒞 ∧
      cubeVertexBoundary 𝒞 = {{2}, {0, 2}, {1, 2}, {0, 1, 2}} ∧ #(cubeVertexBoundary 𝒞) = 4 ∧
      #(cubeVertexBoundary ℐ) < #(cubeVertexBoundary 𝒞) := by
  refine ⟨inferInstance, by decide, by decide, by decide, by decide, by decide, ?_, by decide,
    by decide, by decide⟩
  intro h; have hm : ({0, 1} : Finset (Fin 3)) ∈ ({∅, {0}, {1}, {0, 1}} : Finset _) := by decide
  have h2 := h hm (by decide : simplicialLt ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)))
  revert h2; decide

/-- Attainment by `simplicialInitSeg 4 8` (`∂ = 6`) vs `3`-subcube (`∂ = 8`) on `Fin 4`. -/
theorem exists_harper_attainment_and_subcube_strict_fin_four :
    let ℐ : Finset (Finset (Fin 4)) := simplicialInitSeg 4 8
    let 𝒞 : Finset (Finset (Fin 4)) := univ.filter fun A : Finset (Fin 4) ↦ (3 : Fin 4) ∉ A
    Nontrivial (Fin 4) ∧ ℐ = {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}} ∧
      #ℐ = 8 ∧ #(cubeVertexBoundary ℐ) = 6 ∧ #𝒞 = 8 ∧ ¬ IsSimplicialInitSeg 𝒞 ∧
      cubeVertexBoundary 𝒞 = (univ.filter fun A : Finset (Fin 4) ↦ (3 : Fin 4) ∈ A) ∧
      #(cubeVertexBoundary 𝒞) = 8 ∧ #(cubeVertexBoundary ℐ) < #(cubeVertexBoundary 𝒞) := by
  refine ⟨inferInstance, by decide, by decide, by decide, by decide, ?_, by decide, by decide,
    by decide⟩
  intro h; have hm : ({0, 1, 2} : Finset _) ∈ (univ.filter fun A : Finset (Fin 4) ↦ 3 ∉ A) := by
    decide
  have h3 := h hm (by decide : simplicialLt ({3} : Finset (Fin 4)) ({0, 1, 2} : Finset (Fin 4)))
  revert h3; decide
end Witnesses
end Finset
