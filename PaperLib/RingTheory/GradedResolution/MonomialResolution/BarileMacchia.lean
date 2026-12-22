module

public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Lyubeznik

/-!
# Bridges, the Barile–Macchia Algorithm, and Subcomplex Matchings

For a multivariate polynomial ring `MvPolynomial V k` in finitely many variables `[Finite V]` over
a nontrivial commutative ring `[CommRing k] [Nontrivial k]`, an ideal
`I : Ideal (MvPolynomial V k)`, and a linear order `ord : LinearOrder (minimalMonomialGenFinset I)`
on `𝒢(I)`, this module develops bridges, Barile–Macchia matchings on arbitrary and downward-closed
cell families, top-down maximal-cardinality possible edges, and subcomplex trimming:

1. **Bridges and smallest bridges**: `MvPolynomial.IsCellBridge`, `MvPolynomial.cellBridges`,
   `MvPolynomial.three_le_card_of_cellBridges_nonempty`, `MvPolynomial.smallestBridge`, and
   `MvPolynomial.smallestBridge?`.
2. **Subcomplex Barile–Macchia algorithm and fiber decomposition**:
   `MvPolynomial.IsDownwardClosedCells`, `MvPolynomial.bmCandidateEdges`,
   `MvPolynomial.bmStep2Edges`, `MvPolynomial.bmLayerMatching`,
   `MvPolynomial.barileMacchiaMatchingOn`, `MvPolynomial.barileMacchiaMatching`,
   `MvPolynomial.barileMacchiaMatchingFinset`, out-degree and in-degree bounds, layer
   disjointness, `MvPolynomial.isHomogeneousTaylorMatching_barileMacchiaMatchingOn`, chain-lemma
   collapse on downward-closed families, and `cellLcm`-fiber decomposition.
3. **Top-down possible edges and bridge-friendliness**:
   `MvPolynomial.bmTopDownPossibleEdgesOn`, `MvPolynomial.bmTopDownPossibleEdges`,
   `MvPolynomial.bmTopDownPossibleEdgesFinset`, `MvPolynomial.bmStep3Filter`,
   `MvPolynomial.IsBridgeFriendlyOrder`, `MvPolynomial.IsBridgeFriendly`, equivalence with
   `barileMacchiaMatching I ord = bmTopDownPossibleEdges I ord` (`I ≠ ⊤`), and automatic
   bridge-friendliness for `(minimalMonomialGenFinset I).card ≤ 3` (`I ≠ ⊤`).
4. **Acyclicity, subcomplex trimming, fiber gluing, and bridge-freeness**:
   rank-sum descent `MvPolynomial.lyubeznikRankSum_lt_of_bm_zigzag`,
   `MvPolynomial.isHomogeneousAcyclicMatching_barileMacchiaMatchingOn`,
   `MvPolynomial.isHomogeneousAcyclicMatching_union_of_downwardClosed`,
   `MvPolynomial.trimmedLyubeznikSubmatching`, `MvPolynomial.trimmedLyubeznikMatching`,
   `MvPolynomial.isHomogeneousAcyclicMatching_iUnion_cellLcm_fiber`, and
   `MvPolynomial.cellBridges_eq_empty_of_isCriticalCell_of_isBridgeFriendlyOrder`.
5. **Concrete `Fin 3` over `ℚ` witness**: `MvPolynomial.bmWitnessIdeal` verifying
   `IsBridgeFriendly`, `#barileMacchiaMatchingFinset = 1`, and Morse ranks `1, 3, 2, 0`.

## Main declarations

- `MvPolynomial.IsCellBridge`, `MvPolynomial.cellBridges`,
  `MvPolynomial.three_le_card_of_cellBridges_nonempty`, `MvPolynomial.smallestBridge`,
  `MvPolynomial.smallestBridge?`
- `MvPolynomial.IsDownwardClosedCells`, `MvPolynomial.bmCandidateEdges`,
  `MvPolynomial.bmStep2Edges`, `MvPolynomial.bmLayerMatching`,
  `MvPolynomial.barileMacchiaMatchingOn`, `MvPolynomial.barileMacchiaMatching`,
  `MvPolynomial.barileMacchiaMatchingFinset`
- `MvPolynomial.bmTopDownPossibleEdgesOn`, `MvPolynomial.bmTopDownPossibleEdges`,
  `MvPolynomial.bmTopDownPossibleEdgesFinset`, `MvPolynomial.bmStep3Filter`,
  `MvPolynomial.IsBridgeFriendlyOrder`, `MvPolynomial.IsBridgeFriendly`
- `MvPolynomial.isHomogeneousAcyclicMatching_barileMacchiaMatchingOn`,
  `MvPolynomial.isHomogeneousAcyclicMatching_union_of_downwardClosed`,
  `MvPolynomial.trimmedLyubeznikSubmatching`, `MvPolynomial.trimmedLyubeznikMatching`,
  `MvPolynomial.isHomogeneousAcyclicMatching_trimmedLyubeznikMatching`,
  `MvPolynomial.isHomogeneousAcyclicMatching_iUnion_cellLcm_fiber`,
  `MvPolynomial.cellBridges_eq_empty_of_isCriticalCell_of_isBridgeFriendlyOrder`
- `MvPolynomial.bmWitnessIdeal`, `MvPolynomial.bmWitnessIdeal_properties`

## References

* Trung Chau, Selvi Kara, Augustine O'Keefe, *The MorseResolutions package for Macaulay2*,
  arXiv:2307.03633 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

private lemma erase_congr_decidable {α : Type*} (d₁ d₂ : DecidableEq α) (s : Finset α) (a : α) :
    @Finset.erase α d₁ s a = @Finset.erase α d₂ s a := by
  ext z; simp only [Finset.mem_erase]

/-! ### 1. Bridges and Smallest Bridges -/

section Bridges
variable {V k : Type*} [CommRing k] [Nontrivial k] [Finite V] {I : Ideal (MvPolynomial V k)}

/-- A minimal generator `m ∈ 𝒢(I)` is a bridge of a Taylor cell `σ` if `m ∈ σ` and erasing `m`
preserves `cellLcm σ`. -/
def IsCellBridge (I : Ideal (MvPolynomial V k)) (σ : TaylorCell I)
    (m : minimalMonomialGenFinset I) : Prop :=
  m ∈ σ ∧ let _ := Classical.decEq (minimalMonomialGenFinset I); cellLcm (σ.erase m) = cellLcm σ
/-- Definitional unfolding of `MvPolynomial.IsCellBridge`. -/
lemma isCellBridge_def (I : Ideal (MvPolynomial V k)) (σ : TaylorCell I)
    (m : minimalMonomialGenFinset I) :
    IsCellBridge I σ m = (m ∈ σ ∧
      let _ := Classical.decEq (minimalMonomialGenFinset I); cellLcm (σ.erase m) = cellLcm σ) :=
  rfl
@[simp, grind =] theorem isCellBridge_iff {I : Ideal (MvPolynomial V k)} {σ : TaylorCell I}
    {m : minimalMonomialGenFinset I} :
    IsCellBridge I σ m ↔ m ∈ σ ∧
      (let _ := Classical.decEq (minimalMonomialGenFinset I); cellLcm (σ.erase m) = cellLcm σ) :=
  .rfl
/-- Bridge characterization with an arbitrary `[DecidableEq]` instance. -/
theorem isCellBridge_iff_erase [inst : DecidableEq (minimalMonomialGenFinset I)]
    {σ : TaylorCell I} {m : minimalMonomialGenFinset I} :
    IsCellBridge I σ m ↔ m ∈ σ ∧ cellLcm (σ.erase m) = cellLcm σ := by
  rw [isCellBridge_iff, erase_congr_decidable inst (Classical.decEq _)]
/-- Divisibility characterization of cell bridges: `m ∈ σ` is a bridge iff `m` divides
`cellLcm (σ.erase m)`. -/
theorem isCellBridge_iff_dvd [DecidableEq (minimalMonomialGenFinset I)]
    {σ : TaylorCell I} {m : minimalMonomialGenFinset I} :
    IsCellBridge I σ m ↔ m ∈ σ ∧ (m : MvPolynomial V k) ∣ cellLcm (σ.erase m) := by
  rw [isCellBridge_iff_erase]
  refine and_congr_right fun hm ↦ ⟨fun heq ↦ heq ▸ coe_dvd_cellLcm_of_mem hm, fun hdvd ↦ ?_⟩
  rw [cellLcm_eq_cellLcm_iff]
  refine le_antisymm (cellLcmExp_mono (Finset.erase_subset m σ)) ?_
  rw [← cellLcm_dvd_cellLcm_iff, ← forall_mem_dvd_iff_cellLcm_dvd]
  intro u hu
  by_cases hum : u = m
  · exact hum ▸ hdvd
  · exact coe_dvd_cellLcm_of_mem (Finset.mem_erase.mpr ⟨hum, hu⟩)
/-- Removing a bridge `m` from `σ` preserves `cellLcm σ`. -/
theorem cellLcm_erase_of_isCellBridge [DecidableEq (minimalMonomialGenFinset I)]
    {σ : TaylorCell I} {m : minimalMonomialGenFinset I} (h : IsCellBridge I σ m) :
    cellLcm (σ.erase m) = cellLcm σ :=
  (isCellBridge_iff_erase.mp h).2

/-- Finite set of all bridges of a Taylor cell `σ`. -/
noncomputable def cellBridges (I : Ideal (MvPolynomial V k)) (σ : TaylorCell I) :
    Finset (minimalMonomialGenFinset I) :=
  let _ := Classical.decPred (IsCellBridge I σ); σ.filter (IsCellBridge I σ)
/-- Definitional unfolding of `MvPolynomial.cellBridges`. -/
lemma cellBridges_def (I : Ideal (MvPolynomial V k)) (σ : TaylorCell I) :
    cellBridges I σ =
      (let _ := Classical.decPred (IsCellBridge I σ); σ.filter (IsCellBridge I σ)) := rfl
@[simp, grind =] theorem mem_cellBridges_iff {I : Ideal (MvPolynomial V k)} {σ : TaylorCell I}
    {m : minimalMonomialGenFinset I} :
    m ∈ cellBridges I σ ↔ IsCellBridge I σ m := by
  let _ := Classical.decPred (IsCellBridge I σ)
  change m ∈ σ.filter (IsCellBridge I σ) ↔ IsCellBridge I σ m
  rw [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isCellBridge_iff.mp h).1, h⟩⟩
/-- Every bridge of `σ` belongs to `σ`. -/
theorem cellBridges_subset (I : Ideal (MvPolynomial V k)) (σ : TaylorCell I) :
    cellBridges I σ ⊆ σ := fun _ hm ↦
  (isCellBridge_iff.mp (mem_cellBridges_iff.mp hm)).1
@[simp] theorem cellBridges_empty (I : Ideal (MvPolynomial V k)) :
    cellBridges I (∅ : TaylorCell I) = ∅ :=
  Finset.subset_empty.mp (cellBridges_subset I ∅)
/-- For a proper ideal `I ≠ ⊤`, no singleton cell `{m}` possesses a bridge. -/
theorem cellBridges_singleton_of_ne_top (hItop : I ≠ ⊤) (m : minimalMonomialGenFinset I) :
    cellBridges I ({m} : TaylorCell I) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
  obtain ⟨hu_mem, hu_lcm⟩ := isCellBridge_iff_erase.mp (mem_cellBridges_iff.mp hu)
  rw [Finset.mem_singleton] at hu_mem; subst hu_mem
  rw [Finset.erase_singleton, cellLcm_empty, cellLcm_singleton] at hu_lcm
  exact coe_ne_one_of_ne_top hItop u hu_lcm.symm
/-- Distinct minimal generators form a `2`-cell `{m₁, m₂}` with no bridges. -/
theorem cellBridges_pair [DecidableEq (minimalMonomialGenFinset I)]
    {m₁ m₂ : minimalMonomialGenFinset I} (hne : m₁ ≠ m₂) :
    cellBridges I ({m₁, m₂} : TaylorCell I) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
  obtain ⟨hu_mem, hdvd⟩ := isCellBridge_iff_dvd.mp (mem_cellBridges_iff.mp hu)
  rw [Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with rfl | rfl
  · have her : ({u, m₂} : TaylorCell I).erase u = {m₂} := by
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hzu, hz⟩ ↦ hz.resolve_left hzu, fun h ↦ ⟨h ▸ hne.symm, Or.inr h⟩⟩
    rw [her, cellLcm_singleton, coe_dvd_coe_iff] at hdvd; exact hne hdvd
  · have her : ({m₁, u} : TaylorCell I).erase u = {m₁} := by
      ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hzu, hz⟩ ↦ hz.resolve_right hzu, fun h ↦ ⟨h ▸ hne, Or.inl h⟩⟩
    rw [her, cellLcm_singleton, coe_dvd_coe_iff] at hdvd; exact hne hdvd.symm
/-- For a proper ideal `I ≠ ⊤`, any Taylor cell with a bridge has cardinality at least `3`. -/
theorem three_le_card_of_cellBridges_nonempty (hItop : I ≠ ⊤) {σ : TaylorCell I}
    (h : (cellBridges I σ).Nonempty) : 3 ≤ σ.card := by
  classical
  by_contra hlt
  have hle : σ.card ≤ 2 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  rcases Nat.le_iff_lt_or_eq.mp hle with hlt2 | h2
  · rcases Nat.lt_succ_iff.mp hlt2 |> Nat.le_iff_lt_or_eq.mp with hlt1 | h1
    · rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt1), cellBridges_empty] at h
      exact Finset.not_nonempty_empty h
    · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp h1
      rw [cellBridges_singleton_of_ne_top hItop m] at h; exact Finset.not_nonempty_empty h
  · obtain ⟨m₁, m₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
    rw [cellBridges_pair hne] at h; exact Finset.not_nonempty_empty h

/-- Smallest bridge `sb_>(σ)` of a cell `σ` with `(cellBridges I σ).Nonempty`. -/
noncomputable def smallestBridge (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : (cellBridges I σ).Nonempty) : minimalMonomialGenFinset I :=
  @Finset.min' _ ord (cellBridges I σ) h
/-- Definitional unfolding of `MvPolynomial.smallestBridge`. -/
lemma smallestBridge_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : (cellBridges I σ).Nonempty) :
    smallestBridge ord σ h = @Finset.min' _ ord (cellBridges I σ) h := rfl
/-- `smallestBridge ord σ h` belongs to `cellBridges I σ`. -/
theorem smallestBridge_mem_cellBridges (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : (cellBridges I σ).Nonempty) :
    smallestBridge ord σ h ∈ cellBridges I σ := @Finset.min'_mem _ ord (cellBridges I σ) h
/-- `smallestBridge ord σ h` is a bridge of `σ`. -/
theorem isCellBridge_smallestBridge (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : (cellBridges I σ).Nonempty) :
    IsCellBridge I σ (smallestBridge ord σ h) :=
  mem_cellBridges_iff.mp (smallestBridge_mem_cellBridges ord h)
/-- `smallestBridge ord σ h` belongs to `σ`. -/
theorem smallestBridge_mem (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : (cellBridges I σ).Nonempty) :
    smallestBridge ord σ h ∈ σ := cellBridges_subset I σ (smallestBridge_mem_cellBridges ord h)
/-- Erasing `smallestBridge ord σ h` preserves `cellLcm σ`. -/
theorem cellLcm_erase_smallestBridge (ord : LinearOrder (minimalMonomialGenFinset I))
    [DecidableEq (minimalMonomialGenFinset I)] {σ : TaylorCell I}
    (h : (cellBridges I σ).Nonempty) :
    cellLcm (σ.erase (smallestBridge ord σ h)) = cellLcm σ :=
  cellLcm_erase_of_isCellBridge (isCellBridge_smallestBridge ord h)
/-- `smallestBridge ord σ h` is `≤` every bridge of `σ` under `ord`. -/
theorem smallestBridge_le_of_mem_cellBridges (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : (cellBridges I σ).Nonempty) {m : minimalMonomialGenFinset I}
    (hm : m ∈ cellBridges I σ) :
    @LE.le _ ord.toLE (smallestBridge ord σ h) m := by
  let _ := ord; exact Finset.min'_le (cellBridges I σ) m hm
/-- Characterization of `smallestBridge ord σ h = m` by membership and `ord`-minimality. -/
theorem smallestBridge_eq_iff (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : (cellBridges I σ).Nonempty) {m : minimalMonomialGenFinset I} :
    smallestBridge ord σ h = m ↔
      m ∈ cellBridges I σ ∧ ∀ u ∈ cellBridges I σ, @LE.le _ ord.toLE m u := by
  let _ := ord; exact Finset.min'_eq_iff (cellBridges I σ) h m

/-- `Option`-valued smallest bridge of a Taylor cell `σ` under `ord`. -/
noncomputable def smallestBridge? (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) : Option (minimalMonomialGenFinset I) :=
  let _ := Classical.propDecidable (cellBridges I σ).Nonempty
  if h : (cellBridges I σ).Nonempty then some (smallestBridge ord σ h) else none
/-- Definitional unfolding of `MvPolynomial.smallestBridge?`. -/
lemma smallestBridge?_def (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    smallestBridge? ord σ =
      (let _ := Classical.propDecidable (cellBridges I σ).Nonempty
       if h : (cellBridges I σ).Nonempty then some (smallestBridge ord σ h) else none) := rfl
@[simp, grind =] theorem smallestBridge?_eq_none_iff
    (ord : LinearOrder (minimalMonomialGenFinset I)) {σ : TaylorCell I} :
    smallestBridge? ord σ = none ↔ cellBridges I σ = ∅ := by
  rw [smallestBridge?_def]; split_ifs with h
  · simp [Finset.ne_empty_iff_nonempty.mpr h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
@[simp, grind =] theorem smallestBridge?_eq_some_iff
    (ord : LinearOrder (minimalMonomialGenFinset I)) {σ : TaylorCell I}
    {m : minimalMonomialGenFinset I} :
    smallestBridge? ord σ = some m ↔
      m ∈ cellBridges I σ ∧ ∀ u ∈ cellBridges I σ, @LE.le _ ord.toLE m u := by
  rw [smallestBridge?_def]; split_ifs with h
  · rw [Option.some_inj, smallestBridge_eq_iff ord h]
  · exact ⟨by simp, fun ⟨hm, _⟩ ↦ False.elim (h ⟨m, hm⟩)⟩
/-- When `(cellBridges I σ).Nonempty`, `smallestBridge? ord σ = some (smallestBridge ord σ h)`. -/
theorem smallestBridge?_eq_some_of_nonempty (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : (cellBridges I σ).Nonempty) :
    smallestBridge? ord σ = some (smallestBridge ord σ h) :=
  (smallestBridge?_eq_some_iff ord).mpr
    ⟨smallestBridge_mem_cellBridges ord h, fun _ hu ↦ smallestBridge_le_of_mem_cellBridges ord h hu⟩

end Bridges

/-! ### 2. Downward Closure, Subcomplex Barile–Macchia Algorithm, and Fiber Decomposition -/

section DownwardClosed
variable {V k : Type*} [CommRing k] [Finite V] {I : Ideal (MvPolynomial V k)}

/-- A family `C : Set (TaylorCell I)` is downward closed if it is closed under subsets. -/
def IsDownwardClosedCells (C : Set (TaylorCell I)) : Prop :=
  ∀ ⦃σ τ : TaylorCell I⦄, σ ∈ C → τ ⊆ σ → τ ∈ C
/-- Definitional unfolding of `MvPolynomial.IsDownwardClosedCells`. -/
lemma isDownwardClosedCells_def (C : Set (TaylorCell I)) :
    IsDownwardClosedCells C = ∀ ⦃σ τ : TaylorCell I⦄, σ ∈ C → τ ⊆ σ → τ ∈ C := rfl
@[grind =] theorem isDownwardClosedCells_iff {C : Set (TaylorCell I)} :
    IsDownwardClosedCells C ↔ ∀ ⦃σ τ : TaylorCell I⦄, σ ∈ C → τ ⊆ σ → τ ∈ C := .rfl
/-- The full simplex `Set.univ` of Taylor cells is downward closed. -/
theorem isDownwardClosedCells_univ (I : Ideal (MvPolynomial V k)) :
    IsDownwardClosedCells (Set.univ : Set (TaylorCell I)) := fun _ _ _ _ ↦ trivial

private lemma taylorCell_card_le (σ : TaylorCell I) :
    σ.card ≤ (minimalMonomialGenFinset I).card := by
  simpa only [Fintype.card_coe] using Finset.card_le_univ σ

end DownwardClosed

section SubcomplexAlgorithm
variable {V k : Type*} [CommRing k] [Nontrivial k] [Finite V] {I : Ideal (MvPolynomial V k)}

/-- Step (1) possible edges `Ω₁(C, >)` on `C`: pairs `(σ, σ.erase (sb_>(σ)))` in `C`. -/
def bmCandidateEdges (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) : Set (TaylorCell I × TaylorCell I) :=
  {e | e.1 ∈ C ∧ e.2 ∈ C ∧ ∃ h : (cellBridges I e.1).Nonempty,
    let _ := ord.toDecidableEq; e.2 = e.1.erase (smallestBridge ord e.1 h)}
/-- Definitional unfolding of `MvPolynomial.bmCandidateEdges`. -/
lemma bmCandidateEdges_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) :
    bmCandidateEdges ord C = {e | e.1 ∈ C ∧ e.2 ∈ C ∧ ∃ h : (cellBridges I e.1).Nonempty,
      let _ := ord.toDecidableEq; e.2 = e.1.erase (smallestBridge ord e.1 h)} := rfl
@[grind =] theorem mem_bmCandidateEdges_iff (ord : LinearOrder (minimalMonomialGenFinset I))
    {C : Set (TaylorCell I)} {e : TaylorCell I × TaylorCell I} :
    e ∈ bmCandidateEdges ord C ↔ e.1 ∈ C ∧ e.2 ∈ C ∧ ∃ h : (cellBridges I e.1).Nonempty,
      let _ := ord.toDecidableEq; e.2 = e.1.erase (smallestBridge ord e.1 h) := .rfl
/-- Pair membership characterization for `bmCandidateEdges ord C`. -/
theorem mem_bmCandidateEdges_pair_iff (ord : LinearOrder (minimalMonomialGenFinset I))
    {C : Set (TaylorCell I)} {σ τ : TaylorCell I} :
    (σ, τ) ∈ bmCandidateEdges ord C ↔ σ ∈ C ∧ τ ∈ C ∧ ∃ h : (cellBridges I σ).Nonempty,
      let _ := ord.toDecidableEq; τ = σ.erase (smallestBridge ord σ h) := .rfl
/-- Pair membership characterization for `bmCandidateEdges ord C` with arbitrary `[DecidableEq]`. -/
theorem mem_bmCandidateEdges_pair_iff_erase (ord : LinearOrder (minimalMonomialGenFinset I))
    [inst : DecidableEq (minimalMonomialGenFinset I)] {C : Set (TaylorCell I)}
    {σ τ : TaylorCell I} :
    (σ, τ) ∈ bmCandidateEdges ord C ↔
      σ ∈ C ∧ τ ∈ C ∧ ∃ h : (cellBridges I σ).Nonempty, τ = σ.erase (smallestBridge ord σ h) := by
  simp only [mem_bmCandidateEdges_pair_iff, erase_congr_decidable inst ord.toDecidableEq]
/-- Monotonicity of `bmCandidateEdges` in `C`. -/
theorem bmCandidateEdges_mono (ord : LinearOrder (minimalMonomialGenFinset I))
    {C₁ C₂ : Set (TaylorCell I)} (hC : C₁ ⊆ C₂) :
    bmCandidateEdges ord C₁ ⊆ bmCandidateEdges ord C₂ := fun _ ⟨h1, h2, h⟩ ↦ ⟨hC h1, hC h2, h⟩
/-- Every edge in `bmCandidateEdges ord C` is a directed arc of `taylorDigraph I`. -/
theorem bmCandidateEdges_adj (ord : LinearOrder (minimalMonomialGenFinset I))
    {C : Set (TaylorCell I)} {e : TaylorCell I × TaylorCell I}
    (he : e ∈ bmCandidateEdges ord C) : (taylorDigraph I).Adj e.1 e.2 := by
  let _ := ord.toDecidableEq
  obtain ⟨_, _, hσ, heq⟩ := (mem_bmCandidateEdges_iff ord).mp he; rw [heq, taylorDigraph_adj]
  exact ⟨Finset.erase_subset _ e.1, Finset.card_erase_add_one (smallestBridge_mem ord hσ)⟩
/-- Every edge in `bmCandidateEdges ord C` preserves `cellLcm`. -/
theorem bmCandidateEdges_cellLcm (ord : LinearOrder (minimalMonomialGenFinset I))
    {C : Set (TaylorCell I)} {e : TaylorCell I × TaylorCell I}
    (he : e ∈ bmCandidateEdges ord C) : cellLcm e.1 = cellLcm e.2 := by
  let _ := ord.toDecidableEq
  obtain ⟨_, _, hσ, heq⟩ := (mem_bmCandidateEdges_iff ord).mp he
  rw [heq, cellLcm_erase_smallestBridge ord hσ]
/-- Out-degree at most `1` for `bmCandidateEdges ord C`. -/
theorem bmCandidateEdges_snd_eq (ord : LinearOrder (minimalMonomialGenFinset I))
    {C : Set (TaylorCell I)} {σ τ₁ τ₂ : TaylorCell I}
    (h₁ : (σ, τ₁) ∈ bmCandidateEdges ord C) (h₂ : (σ, τ₂) ∈ bmCandidateEdges ord C) :
    τ₁ = τ₂ := by
  let _ := ord.toDecidableEq
  obtain ⟨_, _, _, heq₁⟩ := (mem_bmCandidateEdges_pair_iff ord).mp h₁
  obtain ⟨_, _, _, heq₂⟩ := (mem_bmCandidateEdges_pair_iff ord).mp h₂; rw [heq₁, heq₂]

/-- Step (2) filtered edges `Ω₂(C, >)` minimizing `smallestBridge ord σ` per target `τ`. -/
def bmStep2Edges (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) : Set (TaylorCell I × TaylorCell I) :=
  {e | e ∈ bmCandidateEdges ord C ∧
    ∀ ⦃σ' : TaylorCell I⦄, (σ', e.2) ∈ bmCandidateEdges ord C →
      ∀ (h : (cellBridges I e.1).Nonempty) (h' : (cellBridges I σ').Nonempty),
        @LE.le _ ord.toLE (smallestBridge ord e.1 h) (smallestBridge ord σ' h')}
/-- Definitional unfolding of `MvPolynomial.bmStep2Edges`. -/
lemma bmStep2Edges_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) :
    bmStep2Edges ord C = {e | e ∈ bmCandidateEdges ord C ∧
      ∀ ⦃σ' : TaylorCell I⦄, (σ', e.2) ∈ bmCandidateEdges ord C →
        ∀ (h : (cellBridges I e.1).Nonempty) (h' : (cellBridges I σ').Nonempty),
          @LE.le _ ord.toLE (smallestBridge ord e.1 h) (smallestBridge ord σ' h')} := rfl
@[grind =] theorem mem_bmStep2Edges_iff (ord : LinearOrder (minimalMonomialGenFinset I))
    {C : Set (TaylorCell I)} {e : TaylorCell I × TaylorCell I} :
    e ∈ bmStep2Edges ord C ↔ e ∈ bmCandidateEdges ord C ∧
      ∀ ⦃σ' : TaylorCell I⦄, (σ', e.2) ∈ bmCandidateEdges ord C →
        ∀ (h : (cellBridges I e.1).Nonempty) (h' : (cellBridges I σ').Nonempty),
          @LE.le _ ord.toLE (smallestBridge ord e.1 h) (smallestBridge ord σ' h') := .rfl
/-- Inclusion `bmStep2Edges ord C ⊆ bmCandidateEdges ord C`. -/
theorem bmStep2Edges_subset_bmCandidateEdges (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) : bmStep2Edges ord C ⊆ bmCandidateEdges ord C := fun _ h ↦ h.1
/-- Out-degree at most `1` for `bmStep2Edges ord C`. -/
theorem bmStep2Edges_snd_eq (ord : LinearOrder (minimalMonomialGenFinset I))
    {C : Set (TaylorCell I)} {σ τ₁ τ₂ : TaylorCell I}
    (h₁ : (σ, τ₁) ∈ bmStep2Edges ord C) (h₂ : (σ, τ₂) ∈ bmStep2Edges ord C) : τ₁ = τ₂ :=
  bmCandidateEdges_snd_eq ord h₁.1 h₂.1
/-- In-degree at most `1` for `bmStep2Edges ord C`. -/
theorem bmStep2Edges_fst_eq (ord : LinearOrder (minimalMonomialGenFinset I))
    {C : Set (TaylorCell I)} {σ₁ σ₂ τ : TaylorCell I}
    (h₁ : (σ₁, τ) ∈ bmStep2Edges ord C) (h₂ : (σ₂, τ) ∈ bmStep2Edges ord C) : σ₁ = σ₂ := by
  let _ := ord
  obtain ⟨_, _, hb₁, heq₁⟩ := (mem_bmCandidateEdges_pair_iff ord).mp h₁.1
  obtain ⟨_, _, hb₂, heq₂⟩ := (mem_bmCandidateEdges_pair_iff ord).mp h₂.1
  have hsb : smallestBridge ord σ₁ hb₁ = smallestBridge ord σ₂ hb₂ :=
    le_antisymm (h₁.2 h₂.1 hb₁ hb₂) (h₂.2 h₁.1 hb₂ hb₁)
  have h₁_ins : insert (smallestBridge ord σ₁ hb₁) τ = σ₁ :=
    heq₁ ▸ Finset.insert_erase (smallestBridge_mem ord hb₁)
  have h₂_ins : insert (smallestBridge ord σ₂ hb₂) τ = σ₂ :=
    heq₂ ▸ Finset.insert_erase (smallestBridge_mem ord hb₂)
  rw [← h₁_ins, ← h₂_ins, hsb]

private lemma exists_mem_bmStep2Edges_of_mem_bmCandidateEdges
    (ord : LinearOrder (minimalMonomialGenFinset I)) {C : Set (TaylorCell I)}
    {σ₀ τ : TaylorCell I} (h₀ : (σ₀, τ) ∈ bmCandidateEdges ord C) :
    ∃ σ : TaylorCell I, (σ, τ) ∈ bmStep2Edges ord C := by
  let _ := ord
  let S : Finset (TaylorCell I) :=
    @Finset.filter (TaylorCell I) (fun ξ ↦ (ξ, τ) ∈ bmCandidateEdges ord C)
      (Classical.decPred _) Finset.univ
  have hS : S.Nonempty := ⟨σ₀, (@Finset.mem_filter _ _ (Classical.decPred _) _).mpr
    ⟨Finset.mem_univ σ₀, h₀⟩⟩
  obtain ⟨_, _, hb₀, -⟩ := (mem_bmCandidateEdges_pair_iff ord).mp h₀
  obtain ⟨σ, hσ_mem, hσ_min⟩ :=
    S.exists_min_image (fun ξ ↦ (smallestBridge? ord ξ).getD (smallestBridge ord σ₀ hb₀)) hS
  refine ⟨σ, ((@Finset.mem_filter _ _ (Classical.decPred _) _).mp hσ_mem).2,
    fun σ' hσ'_cand h h' ↦ ?_⟩
  have hle := hσ_min σ'
    ((@Finset.mem_filter _ _ (Classical.decPred _) _).mpr ⟨Finset.mem_univ σ', hσ'_cand⟩)
  rwa [smallestBridge?_eq_some_of_nonempty ord h, smallestBridge?_eq_some_of_nonempty ord h'] at hle

/-- Layer-`r` recursive Step (3) matching `A_r(C, >)` of the Barile–Macchia algorithm. -/
def bmLayerMatching (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) : ℕ → Set (TaylorCell I × TaylorCell I)
  | 0 => ∅
  | r + 1 =>
    {e | e ∈ bmStep2Edges ord C ∧ e.1.card = r + 1 ∧ ¬ ∃ ρ, (e.2, ρ) ∈ bmLayerMatching ord C r}
@[simp, grind =] theorem bmLayerMatching_zero (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) : bmLayerMatching ord C 0 = ∅ := rfl
/-- Recursive layer formula for `bmLayerMatching ord C (r + 1)`. -/
theorem bmLayerMatching_succ (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) (r : ℕ) :
    bmLayerMatching ord C (r + 1) =
      {e | e ∈ bmStep2Edges ord C ∧ e.1.card = r + 1 ∧
        ¬ ∃ ρ, (e.2, ρ) ∈ bmLayerMatching ord C r} := rfl
/-- Every layer `bmLayerMatching ord C r` is contained in `bmStep2Edges ord C`. -/
theorem bmLayerMatching_subset_bmStep2Edges (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) (r : ℕ) : bmLayerMatching ord C r ⊆ bmStep2Edges ord C := by
  cases r with | zero => exact Set.empty_subset _ | succ r => exact fun _ h ↦ h.1
/-- Every edge `(σ, τ)` in layer `r` satisfies `σ.card = r`. -/
theorem bmLayerMatching_card_eq (ord : LinearOrder (minimalMonomialGenFinset I))
    {C : Set (TaylorCell I)} {r : ℕ} {e : TaylorCell I × TaylorCell I}
    (he : e ∈ bmLayerMatching ord C r) : e.1.card = r := by
  cases r with | zero => exact False.elim he | succ r => exact he.2.1
/-- Distinct cardinality layers of `bmLayerMatching ord C` are disjoint. -/
theorem bmLayerMatching_disjoint (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint (bmLayerMatching ord C r₁) (bmLayerMatching ord C r₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((bmLayerMatching_card_eq ord h₁).symm.trans (bmLayerMatching_card_eq ord h₂))

/-- Barile–Macchia matching `A(C, >) = ⋃ r, bmLayerMatching ord C r` on a cell family `C`. -/
def barileMacchiaMatchingOn (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) : Set (TaylorCell I × TaylorCell I) :=
  ⋃ r : ℕ, bmLayerMatching ord C r
/-- Definitional unfolding of `MvPolynomial.barileMacchiaMatchingOn`. -/
lemma barileMacchiaMatchingOn_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) :
    barileMacchiaMatchingOn ord C = ⋃ r : ℕ, bmLayerMatching ord C r := rfl
@[grind =] theorem mem_barileMacchiaMatchingOn_iff_exists
    (ord : LinearOrder (minimalMonomialGenFinset I)) {C : Set (TaylorCell I)}
    {e : TaylorCell I × TaylorCell I} :
    e ∈ barileMacchiaMatchingOn ord C ↔ ∃ r : ℕ, e ∈ bmLayerMatching ord C r := Set.mem_iUnion
/-- Every edge of `barileMacchiaMatchingOn ord C` lies in `bmStep2Edges ord C`. -/
theorem barileMacchiaMatchingOn_subset_bmStep2Edges
    (ord : LinearOrder (minimalMonomialGenFinset I)) (C : Set (TaylorCell I)) :
    barileMacchiaMatchingOn ord C ⊆ bmStep2Edges ord C :=
  Set.iUnion_subset (bmLayerMatching_subset_bmStep2Edges ord C)
/-- Both endpoints of every edge in `barileMacchiaMatchingOn ord C` lie in `C`. -/
theorem mem_cells_of_mem_barileMacchiaMatchingOn
    (ord : LinearOrder (minimalMonomialGenFinset I)) {C : Set (TaylorCell I)}
    {e : TaylorCell I × TaylorCell I} (he : e ∈ barileMacchiaMatchingOn ord C) :
    e.1 ∈ C ∧ e.2 ∈ C :=
  let h := bmStep2Edges_subset_bmCandidateEdges ord C
    (barileMacchiaMatchingOn_subset_bmStep2Edges ord C he)
  ⟨h.1, h.2.1⟩

/-- Every `barileMacchiaMatchingOn ord C` is a Taylor matching on `taylorDigraph I`. -/
theorem isTaylorMatching_barileMacchiaMatchingOn
    (ord : LinearOrder (minimalMonomialGenFinset I)) (C : Set (TaylorCell I)) :
    IsTaylorMatching I (barileMacchiaMatchingOn ord C) := by
  rw [isTaylorMatching_iff]
  refine ⟨fun e he ↦ bmCandidateEdges_adj ord
    (bmStep2Edges_subset_bmCandidateEdges ord C
      (barileMacchiaMatchingOn_subset_bmStep2Edges ord C he)), ?_⟩
  rintro ⟨σ₁, τ₁⟩ h₁ ⟨σ₂, τ₂⟩ h₂ hne
  obtain ⟨r₁, hr₁⟩ := (mem_barileMacchiaMatchingOn_iff_exists ord).mp h₁
  obtain ⟨r₂, hr₂⟩ := (mem_barileMacchiaMatchingOn_iff_exists ord).mp h₂
  have hs₁ := bmLayerMatching_subset_bmStep2Edges ord C r₁ hr₁
  have hs₂ := bmLayerMatching_subset_bmStep2Edges ord C r₂ hr₂
  have hc₁ : τ₁.card + 1 = σ₁.card := (bmCandidateEdges_adj ord hs₁.1).2
  have hc₂ : τ₂.card + 1 = σ₂.card := (bmCandidateEdges_adj ord hs₂.1).2
  have h1_card : r₁ = σ₁.card := (bmLayerMatching_card_eq ord hr₁).symm
  have h2_card : r₂ = σ₂.card := (bmLayerMatching_card_eq ord hr₂).symm
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · subst heq; exact hne (Prod.ext rfl (bmStep2Edges_snd_eq ord hs₁ hs₂))
  · have hce := congrArg Finset.card heq; dsimp only at hce
    have hr₂_eq : r₂ = r₁ + 1 := by omega
    rw [hr₂_eq] at hr₂; exact hr₂.2.2 ⟨τ₁, heq ▸ hr₁⟩
  · have hce := congrArg Finset.card heq; dsimp only at hce
    have hr₁_eq : r₁ = r₂ + 1 := by omega
    rw [hr₁_eq] at hr₁; exact hr₁.2.2 ⟨τ₂, heq ▸ hr₂⟩
  · subst heq; exact hne (Prod.ext (bmStep2Edges_fst_eq ord hs₁ hs₂) rfl)

/-- Every `barileMacchiaMatchingOn ord C` is a homogeneous Taylor matching on `taylorDigraph I`. -/
theorem isHomogeneousTaylorMatching_barileMacchiaMatchingOn
    (ord : LinearOrder (minimalMonomialGenFinset I)) (C : Set (TaylorCell I)) :
    IsHomogeneousTaylorMatching I (barileMacchiaMatchingOn ord C) :=
  ⟨isTaylorMatching_barileMacchiaMatchingOn ord C, fun _ he ↦
    bmCandidateEdges_cellLcm ord (bmStep2Edges_subset_bmCandidateEdges ord C
      (barileMacchiaMatchingOn_subset_bmStep2Edges ord C he))⟩

/-- Full Barile–Macchia matching `barileMacchiaMatchingOn ord Set.univ` on all Taylor cells. -/
def barileMacchiaMatching (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) : Set (TaylorCell I × TaylorCell I) :=
  barileMacchiaMatchingOn ord Set.univ
/-- Definitional unfolding of `MvPolynomial.barileMacchiaMatching`. -/
lemma barileMacchiaMatching_def (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    barileMacchiaMatching I ord = barileMacchiaMatchingOn ord Set.univ := rfl

/-- Finite set `barileMacchiaMatchingFinset I ord` of pairs in `barileMacchiaMatching I ord`. -/
noncomputable def barileMacchiaMatchingFinset (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) : Finset (TaylorCell I × TaylorCell I) :=
  @Finset.filter (TaylorCell I × TaylorCell I) (· ∈ barileMacchiaMatching I ord)
    (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `MvPolynomial.barileMacchiaMatchingFinset`. -/
lemma barileMacchiaMatchingFinset_def (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    barileMacchiaMatchingFinset I ord =
      @Finset.filter (TaylorCell I × TaylorCell I) (· ∈ barileMacchiaMatching I ord)
        (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_barileMacchiaMatchingFinset_iff {I : Ideal (MvPolynomial V k)}
    {ord : LinearOrder (minimalMonomialGenFinset I)} {e : TaylorCell I × TaylorCell I} :
    e ∈ barileMacchiaMatchingFinset I ord ↔ e ∈ barileMacchiaMatching I ord := by
  classical
  rw [barileMacchiaMatchingFinset_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ e)
@[simp, grind =] theorem coe_barileMacchiaMatchingFinset (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    (↑(barileMacchiaMatchingFinset I ord) : Set (TaylorCell I × TaylorCell I)) =
      barileMacchiaMatching I ord := by
  ext e; exact mem_barileMacchiaMatchingFinset_iff

/-- **Chain Lemma on downward-closed cell families.** If `C` is downward closed and
`(σ, τ), (τ, ρ) ∈ bmCandidateEdges ord C`, then `σ' := σ.erase (smallestBridge ord τ hτ)` satisfies
`(σ', ρ) ∈ bmCandidateEdges ord C` and `smallestBridge ord σ' hσ' = smallestBridge ord σ hσ <
smallestBridge ord τ hτ`. -/
theorem bmCandidateEdges_chain_of_isDownwardClosedCells
    (ord : LinearOrder (minimalMonomialGenFinset I)) [DecidableEq (minimalMonomialGenFinset I)]
    {C : Set (TaylorCell I)} (hC : IsDownwardClosedCells C) {σ τ ρ : TaylorCell I}
    (h₁ : (σ, τ) ∈ bmCandidateEdges ord C) (h₂ : (τ, ρ) ∈ bmCandidateEdges ord C) :
    ∃ (hσ : (cellBridges I σ).Nonempty) (hτ : (cellBridges I τ).Nonempty)
      (hσ' : (cellBridges I (σ.erase (smallestBridge ord τ hτ))).Nonempty),
      (σ.erase (smallestBridge ord τ hτ), ρ) ∈ bmCandidateEdges ord C ∧
        smallestBridge ord (σ.erase (smallestBridge ord τ hτ)) hσ' = smallestBridge ord σ hσ ∧
        @LT.lt _ ord.toLT (smallestBridge ord σ hσ) (smallestBridge ord τ hτ) := by
  let _ := ord
  obtain ⟨hσ_C, -, hσ, hτ_eq⟩ := (mem_bmCandidateEdges_pair_iff_erase ord).mp h₁
  obtain ⟨-, hρ_C, hτ, hρ_eq⟩ := (mem_bmCandidateEdges_pair_iff_erase ord).mp h₂
  let b₁ := smallestBridge ord σ hσ; let b₂ := smallestBridge ord τ hτ; let σ' := σ.erase b₂
  change τ = σ.erase b₁ at hτ_eq; change ρ = τ.erase b₂ at hρ_eq
  have hb₁_mem : b₁ ∈ σ := smallestBridge_mem ord hσ
  have hb₂_in_er : b₂ ∈ σ.erase b₁ := hτ_eq ▸ smallestBridge_mem ord hτ
  have hb₂_ne_b₁ : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂_in_er).1
  have hb₂_mem_σ : b₂ ∈ σ := (Finset.mem_erase.mp hb₂_in_er).2
  have hσ'_C : σ' ∈ C := hC hσ_C (Finset.erase_subset b₂ σ)
  have hσ'_er : σ'.erase b₁ = ρ := by
    rw [hρ_eq, hτ_eq]; ext z; simp only [σ', Finset.mem_erase]; tauto
  have hlcm_ρσ : cellLcm ρ = cellLcm σ := by
    rw [hρ_eq, cellLcm_erase_smallestBridge ord hτ, hτ_eq, cellLcm_erase_smallestBridge ord hσ]
  have hlcm_eq : cellLcm σ' = cellLcm σ := by
    rw [cellLcm_eq_cellLcm_iff]
    exact le_antisymm (cellLcmExp_mono (Finset.erase_subset b₂ σ))
      ((cellLcm_eq_cellLcm_iff.mp hlcm_ρσ) ▸ cellLcmExp_mono (hσ'_er ▸ Finset.erase_subset b₁ σ'))
  have hb₂_br_σ : b₂ ∈ cellBridges I σ :=
    mem_cellBridges_iff.mpr (isCellBridge_iff_erase.mpr ⟨hb₂_mem_σ, hlcm_eq⟩)
  have hlt : b₁ < b₂ :=
    lt_of_le_of_ne (smallestBridge_le_of_mem_cellBridges ord hσ hb₂_br_σ) hb₂_ne_b₁.symm
  have hb₁_br_σ' : b₁ ∈ cellBridges I σ' :=
    mem_cellBridges_iff.mpr (isCellBridge_iff_erase.mpr
      ⟨Finset.mem_erase.mpr ⟨hb₂_ne_b₁.symm, hb₁_mem⟩, by rw [hσ'_er, hlcm_eq, hlcm_ρσ]⟩)
  have hσ' : (cellBridges I σ').Nonempty := ⟨b₁, hb₁_br_σ'⟩
  have hsb_σ' : smallestBridge ord σ' hσ' = b₁ := by
    refine le_antisymm (smallestBridge_le_of_mem_cellBridges ord hσ' hb₁_br_σ')
      (smallestBridge_le_of_mem_cellBridges ord hσ ?_)
    obtain ⟨hx_σ', hx_lcm⟩ :=
      isCellBridge_iff_erase.mp (mem_cellBridges_iff.mp (smallestBridge_mem_cellBridges ord hσ'))
    rw [mem_cellBridges_iff, isCellBridge_iff_erase]
    refine ⟨Finset.mem_of_mem_erase hx_σ', ?_⟩
    rw [cellLcm_eq_cellLcm_iff]
    refine le_antisymm (cellLcmExp_mono (Finset.erase_subset _ σ)) ?_
    have hlcm_er : cellLcmExp (σ'.erase (smallestBridge ord σ' hσ')) = cellLcmExp σ := by
      rw [← cellLcm_eq_cellLcm_iff, hx_lcm, hlcm_eq]
    exact hlcm_er ▸ cellLcmExp_mono (Finset.erase_subset_erase _ (Finset.erase_subset b₂ σ))
  exact ⟨hσ, hτ, hσ', (mem_bmCandidateEdges_pair_iff_erase ord).mpr
    ⟨hσ'_C, hρ_C, hσ', by rw [hsb_σ', hσ'_er]⟩, hsb_σ', hlt⟩

/-- On a downward-closed cell family `C`, no top endpoint of `bmStep2Edges ord C` is a bottom
endpoint of `bmCandidateEdges ord C`. -/
theorem not_mem_bmCandidateEdges_of_mem_bmStep2Edges
    (ord : LinearOrder (minimalMonomialGenFinset I)) {C : Set (TaylorCell I)}
    (hC : IsDownwardClosedCells C) {τ ρ : TaylorCell I}
    (h₂ : (τ, ρ) ∈ bmStep2Edges ord C) (σ : TaylorCell I) :
    (σ, τ) ∉ bmCandidateEdges ord C := by
  let _ := ord; intro h₁
  obtain ⟨hσ, hτ, hσ', hcand', hsb, hlt⟩ :=
    bmCandidateEdges_chain_of_isDownwardClosedCells ord hC h₁ h₂.1
  have hle := h₂.2 hcand' hτ hσ'; rw [hsb] at hle; exact not_lt_of_ge hle hlt

/-- On a downward-closed cell family `C`, top endpoints of `bmStep2Edges ord C` are disjoint from
bottom endpoints of `bmCandidateEdges ord C`. -/
theorem disjoint_top_bmStep2Edges_bot_bmCandidateEdges
    (ord : LinearOrder (minimalMonomialGenFinset I)) {C : Set (TaylorCell I)}
    (hC : IsDownwardClosedCells C) :
    {τ : TaylorCell I | ∃ ρ, (τ, ρ) ∈ bmStep2Edges ord C} ∩
      {τ : TaylorCell I | ∃ σ, (σ, τ) ∈ bmCandidateEdges ord C} = ∅ := by
  ext τ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_and, not_exists]
  rintro ⟨ρ, h₂⟩ σ h₁; exact not_mem_bmCandidateEdges_of_mem_bmStep2Edges ord hC h₂ σ h₁

/-- **Downward-closed collapse of Step (3).** When `C` is downward closed,
`barileMacchiaMatchingOn ord C = bmStep2Edges ord C`. -/
theorem barileMacchiaMatchingOn_eq_bmStep2Edges_of_isDownwardClosedCells
    (ord : LinearOrder (minimalMonomialGenFinset I)) {C : Set (TaylorCell I)}
    (hC : IsDownwardClosedCells C) : barileMacchiaMatchingOn ord C = bmStep2Edges ord C := by
  refine Set.Subset.antisymm (barileMacchiaMatchingOn_subset_bmStep2Edges ord C) ?_
  rintro ⟨σ, τ⟩ hmem; have hadj := bmCandidateEdges_adj ord hmem.1
  refine (mem_barileMacchiaMatchingOn_iff_exists ord).mpr ⟨τ.card + 1, hmem, hadj.2.symm, ?_⟩
  rintro ⟨ρ, hρ⟩
  exact not_mem_bmCandidateEdges_of_mem_bmStep2Edges ord hC
    (bmLayerMatching_subset_bmStep2Edges ord C τ.card hρ) σ hmem.1

/-- On all Taylor cells `Set.univ`, `barileMacchiaMatching I ord = bmStep2Edges ord Set.univ`. -/
theorem barileMacchiaMatching_eq_bmStep2Edges (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    barileMacchiaMatching I ord = bmStep2Edges ord Set.univ :=
  barileMacchiaMatchingOn_eq_bmStep2Edges_of_isDownwardClosedCells ord
    (isDownwardClosedCells_univ I)

/-- `cellLcm`-fiber decomposition of `bmCandidateEdges ord C`. -/
theorem bmCandidateEdges_eq_iUnion_cellLcm_fiber
    (ord : LinearOrder (minimalMonomialGenFinset I)) (C : Set (TaylorCell I)) :
    bmCandidateEdges ord C =
      ⋃ p : MvPolynomial V k, bmCandidateEdges ord (C ∩ {σ | cellLcm σ = p}) := by
  ext e; rw [Set.mem_iUnion]
  refine ⟨fun he ↦ ⟨cellLcm e.1, ?_⟩,
    fun ⟨_, hp⟩ ↦ bmCandidateEdges_mono ord Set.inter_subset_left hp⟩
  obtain ⟨h1, h2, h⟩ := (mem_bmCandidateEdges_iff ord).mp he
  exact (mem_bmCandidateEdges_iff ord).mpr
    ⟨⟨h1, rfl⟩, ⟨h2, (bmCandidateEdges_cellLcm ord he).symm⟩, h⟩

/-- `cellLcm`-fiber decomposition of `bmStep2Edges ord C`. -/
theorem bmStep2Edges_eq_iUnion_cellLcm_fiber
    (ord : LinearOrder (minimalMonomialGenFinset I)) (C : Set (TaylorCell I)) :
    bmStep2Edges ord C =
      ⋃ p : MvPolynomial V k, bmStep2Edges ord (C ∩ {σ | cellLcm σ = p}) := by
  ext e; rw [Set.mem_iUnion]; constructor
  · intro ⟨hec, hmin⟩
    refine ⟨cellLcm e.1, ?_, fun σ' hσ' h h' ↦
      hmin (bmCandidateEdges_mono ord Set.inter_subset_left hσ') h h'⟩
    obtain ⟨h1, h2, h⟩ := (mem_bmCandidateEdges_iff ord).mp hec
    exact (mem_bmCandidateEdges_iff ord).mpr
      ⟨⟨h1, rfl⟩, ⟨h2, (bmCandidateEdges_cellLcm ord hec).symm⟩, h⟩
  · rintro ⟨p, hep, hmin⟩
    refine ⟨bmCandidateEdges_mono ord Set.inter_subset_left hep, fun σ' hσ' h h' ↦ ?_⟩
    obtain ⟨hσ'_C, -, h''⟩ := (mem_bmCandidateEdges_iff ord).mp hσ'
    have hσ'_p : cellLcm σ' = p := (bmCandidateEdges_cellLcm ord hσ').trans hep.2.1.2
    exact hmin ((mem_bmCandidateEdges_iff ord).mpr
      ⟨⟨hσ'_C, hσ'_p⟩, ⟨hep.2.1.1, hep.2.1.2⟩, h''⟩) h h'

/-- `cellLcm`-fiber decomposition of `bmLayerMatching ord C r`. -/
theorem bmLayerMatching_eq_iUnion_cellLcm_fiber
    (ord : LinearOrder (minimalMonomialGenFinset I)) (C : Set (TaylorCell I)) (r : ℕ) :
    bmLayerMatching ord C r =
      ⋃ p : MvPolynomial V k, bmLayerMatching ord (C ∩ {σ | cellLcm σ = p}) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    ext e; rw [Set.mem_iUnion, bmLayerMatching_succ]; constructor
    · rintro ⟨hs2, hcard, hnot⟩
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (bmStep2Edges_eq_iUnion_cellLcm_fiber ord C ▸ hs2)
      refine ⟨p, hp, hcard, fun ⟨ρ, hρ⟩ ↦ hnot ⟨ρ, ?_⟩⟩; rw [ih]; exact Set.mem_iUnion.mpr ⟨p, hρ⟩
    · rintro ⟨p, ⟨hs2_p, hcard, hnot⟩⟩
      have hs2 : e ∈ bmStep2Edges ord C := by
        rw [bmStep2Edges_eq_iUnion_cellLcm_fiber]; exact Set.mem_iUnion.mpr ⟨p, hs2_p⟩
      refine ⟨hs2, hcard, fun ⟨ρ, hρ⟩ ↦ hnot ⟨ρ, ?_⟩⟩
      rw [ih] at hρ; obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hρ
      have hq_eq : q = cellLcm e.2 := (bmLayerMatching_subset_bmStep2Edges ord _ r hq).1.1.2.symm
      exact (hq_eq.trans hs2_p.1.2.1.2) ▸ hq

/-- `cellLcm`-fiber decomposition of `barileMacchiaMatchingOn ord C`. -/
theorem barileMacchiaMatchingOn_eq_iUnion_cellLcm_fiber
    (ord : LinearOrder (minimalMonomialGenFinset I)) (C : Set (TaylorCell I)) :
    barileMacchiaMatchingOn ord C =
      ⋃ p : MvPolynomial V k, barileMacchiaMatchingOn ord (C ∩ {σ | cellLcm σ = p}) := by
  ext e; simp only [barileMacchiaMatchingOn_def, Set.mem_iUnion]; constructor
  · rintro ⟨r, hr⟩; rw [bmLayerMatching_eq_iUnion_cellLcm_fiber] at hr
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hr; exact ⟨p, r, hp⟩
  · rintro ⟨p, r, hr⟩; refine ⟨r, ?_⟩
    rw [bmLayerMatching_eq_iUnion_cellLcm_fiber]; exact Set.mem_iUnion.mpr ⟨p, hr⟩

end SubcomplexAlgorithm

/-! ### 3. Top-Down Maximal-Cardinality Possible Edges and Bridge-Friendliness -/

section TopDownAndBridgeFriendliness
variable {V k : Type*} [CommRing k] [Nontrivial k] [Finite V] {I : Ideal (MvPolynomial V k)}

/-- Single cardinality-layer transition for the top-down maximal-cardinality possible-edge loop. -/
noncomputable def bmTopDownLayerStep (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) (r : ℕ)
    (state : Set (TaylorCell I) × Set (TaylorCell I × TaylorCell I)) :
    Set (TaylorCell I) × Set (TaylorCell I × TaylorCell I) :=
  let _ := ord.toDecidableEq
  let E : Set (TaylorCell I × TaylorCell I) :=
    {e | e.1 ∈ state.1 ∧ e.1.card = r ∧ 3 ≤ r ∧ e.2 ∈ C ∧
      ∃ h : (cellBridges I e.1).Nonempty, e.2 = e.1.erase (smallestBridge ord e.1 h)}
  ({ξ ∈ state.1 | ξ.card ≠ r ∧ ¬ ∃ σ, (σ, ξ) ∈ E}, state.2 ∪ E)

/-- Iterated top-down maximal-cardinality loop state after `k` steps downward from
`(minimalMonomialGenFinset I).card`. -/
noncomputable def bmTopDownRun (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) : ℕ → Set (TaylorCell I) × Set (TaylorCell I × TaylorCell I)
  | 0 => ({σ ∈ C | 3 ≤ σ.card}, ∅)
  | k + 1 => bmTopDownLayerStep ord C ((minimalMonomialGenFinset I).card - k) (bmTopDownRun ord C k)

/-- Top-down maximal-cardinality possible edges `bmTopDownPossibleEdgesOn ord C` produced by
stepping `r` down from `(minimalMonomialGenFinset I).card` to `3`. -/
noncomputable def bmTopDownPossibleEdgesOn (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) : Set (TaylorCell I × TaylorCell I) :=
  (bmTopDownRun ord C ((minimalMonomialGenFinset I).card + 1)).2
/-- Definitional unfolding of `MvPolynomial.bmTopDownPossibleEdgesOn`. -/
lemma bmTopDownPossibleEdgesOn_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) :
    bmTopDownPossibleEdgesOn ord C =
      (bmTopDownRun ord C ((minimalMonomialGenFinset I).card + 1)).2 := rfl

private lemma bmTopDownRun_pool_subset (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) (k : ℕ) :
    (bmTopDownRun ord C k).1 ⊆ {σ ∈ C | 3 ≤ σ.card} := by
  induction k with | zero => exact Set.Subset.rfl | succ k ih => exact fun _ h ↦ ih h.1

private lemma bmTopDownRun_edges_mono (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (bmTopDownRun ord C k₁).2 ⊆ (bmTopDownRun ord C k₂).2 := by
  induction hk with | refl => exact .rfl | step _ ih => exact ih.trans Set.subset_union_left

private lemma bmTopDownRun_edges_subset (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) (k : ℕ) :
    (bmTopDownRun ord C k).2 ⊆ {e ∈ bmCandidateEdges ord C | 3 ≤ e.1.card} := by
  induction k with
  | zero => exact Set.empty_subset _
  | succ k ih =>
    rintro e (he | he)
    · exact ih he
    · exact ⟨(mem_bmCandidateEdges_iff ord).mpr ⟨(bmTopDownRun_pool_subset ord C k he.1).1,
        he.2.2.2.1, he.2.2.2.2⟩, he.2.1 ▸ he.2.2.1⟩

private lemma bmTopDownRun_edges_card_ge (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) (k : ℕ) {e : TaylorCell I × TaylorCell I}
    (he : e ∈ (bmTopDownRun ord C k).2) :
    (minimalMonomialGenFinset I).card + 1 - k ≤ e.1.card := by
  induction k with
  | zero => exact False.elim he
  | succ k ih =>
    rcases he with he | he
    · have := ih he; omega
    · have h3 := he.2.2.1; have hc := he.2.1; omega

private lemma bmTopDownRun_edges_stable (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) {k m : ℕ} (hkm : k ≤ m) {e : TaylorCell I × TaylorCell I}
    (hcard : (minimalMonomialGenFinset I).card + 1 - k ≤ e.1.card)
    (he : e ∈ (bmTopDownRun ord C m).2) : e ∈ (bmTopDownRun ord C k).2 := by
  induction m, hkm using Nat.le_induction with
  | base => exact he
  | succ m hle ih =>
    rcases he with he | he
    · exact ih he
    · exfalso; have hc := he.2.1; have h3 := he.2.2.1; omega

private lemma bmTopDownRun_mem_pool_iff (ord : LinearOrder (minimalMonomialGenFinset I))
    (C : Set (TaylorCell I)) (k : ℕ) {ξ : TaylorCell I}
    (hle : ξ.card ≤ (minimalMonomialGenFinset I).card - k) :
    ξ ∈ (bmTopDownRun ord C k).1 ↔
      ξ ∈ C ∧ 3 ≤ ξ.card ∧ ¬ ∃ σ, (σ, ξ) ∈ (bmTopDownRun ord C k).2 := by
  induction k with
  | zero => change ξ ∈ {σ ∈ C | 3 ≤ σ.card} ↔ ξ ∈ C ∧ 3 ≤ ξ.card ∧ ¬ ∃ σ, (σ, ξ) ∈ ∅; simp
  | succ k ih =>
    by_cases hkn : (minimalMonomialGenFinset I).card ≤ k
    · have h0 : ξ.card = 0 := by omega
      constructor
      · intro hξ; have := (bmTopDownRun_pool_subset ord C (k + 1) hξ).2; omega
      · rintro ⟨-, h3, -⟩; omega
    · have hne : ξ.card ≠ (minimalMonomialGenFinset I).card - k := by omega
      change (ξ ∈ (bmTopDownRun ord C k).1 ∧ ξ.card ≠ (minimalMonomialGenFinset I).card - k ∧
          ¬ ∃ σ, (σ, ξ) ∈ _) ↔
        ξ ∈ C ∧ 3 ≤ ξ.card ∧ ¬ ∃ σ, (σ, ξ) ∈ (bmTopDownRun ord C k).2 ∪ _
      rw [ih (by omega)]
      simp only [hne, ne_eq, not_false_eq_true, true_and, Set.mem_union, exists_or, not_or]; tauto

/-- Membership characterization of `bmTopDownPossibleEdgesOn ord C`. -/
theorem mem_bmTopDownPossibleEdgesOn_iff
    (ord : LinearOrder (minimalMonomialGenFinset I)) (C : Set (TaylorCell I))
    {e : TaylorCell I × TaylorCell I} :
    e ∈ bmTopDownPossibleEdgesOn ord C ↔
      3 ≤ e.1.card ∧ e ∈ bmCandidateEdges ord C ∧
        ¬ ∃ σ', (σ', e.1) ∈ bmTopDownPossibleEdgesOn ord C := by
  rw [bmTopDownPossibleEdgesOn_def]
  let n := (minimalMonomialGenFinset I).card
  have hle_n : e.1.card ≤ n := taylorCell_card_le e.1
  let k := n - e.1.card
  have hk_sub : n - k = e.1.card := by omega
  have hk_le : k + 1 ≤ n + 1 := by omega
  constructor
  · intro he
    have hsub := bmTopDownRun_edges_subset ord C (n + 1) he
    have he_k1 : e ∈ (bmTopDownRun ord C (k + 1)).2 :=
      bmTopDownRun_edges_stable ord C hk_le (by omega) he
    have hnot_k : e ∉ (bmTopDownRun ord C k).2 := fun hek ↦ by
      have := bmTopDownRun_edges_card_ge ord C k hek; omega
    rcases he_k1 with hek | heL
    · exact False.elim (hnot_k hek)
    · have hnot_top : ¬ ∃ σ', (σ', e.1) ∈ (bmTopDownRun ord C k).2 :=
        ((bmTopDownRun_mem_pool_iff ord C k hk_sub.ge).mp heL.1).2.2
      refine ⟨hsub.2, hsub.1, fun ⟨σ', hσ'⟩ ↦ hnot_top ⟨σ', ?_⟩⟩
      have hadj := bmCandidateEdges_adj ord (bmTopDownRun_edges_subset ord C (n + 1) hσ').1
      dsimp only at hadj
      have hc : σ'.card = e.1.card + 1 := hadj.2.symm
      have hge_σ' : n + 1 - k ≤ (σ', e.1).1.card := by dsimp only; omega
      exact bmTopDownRun_edges_stable ord C (Nat.le_succ_of_le (Nat.sub_le n _)) hge_σ' hσ'
  · rintro ⟨h3, hec, hnot⟩
    have hnot_k : ¬ ∃ σ', (σ', e.1) ∈ (bmTopDownRun ord C k).2 := fun ⟨σ', hσ'⟩ ↦
      hnot ⟨σ', bmTopDownRun_edges_mono ord C (Nat.le_succ_of_le (Nat.sub_le n _)) hσ'⟩
    have he_pool : e.1 ∈ (bmTopDownRun ord C k).1 :=
      (bmTopDownRun_mem_pool_iff ord C k hk_sub.ge).mpr ⟨hec.1, h3, hnot_k⟩
    exact bmTopDownRun_edges_mono ord C hk_le
      (Or.inr ⟨he_pool, hk_sub.symm, hk_sub ▸ h3, hec.2.1, hec.2.2⟩)

/-- Top-down possible edges `bmTopDownPossibleEdges I ord := bmTopDownPossibleEdgesOn ord Set.univ`.
-/
noncomputable def bmTopDownPossibleEdges (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) : Set (TaylorCell I × TaylorCell I) :=
  bmTopDownPossibleEdgesOn ord Set.univ
/-- Definitional unfolding of `MvPolynomial.bmTopDownPossibleEdges`. -/
lemma bmTopDownPossibleEdges_def (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    bmTopDownPossibleEdges I ord = bmTopDownPossibleEdgesOn ord Set.univ := rfl

/-- Finite set `bmTopDownPossibleEdgesFinset I ord` of edges in `bmTopDownPossibleEdges I ord`. -/
noncomputable def bmTopDownPossibleEdgesFinset (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) : Finset (TaylorCell I × TaylorCell I) :=
  @Finset.filter (TaylorCell I × TaylorCell I) (· ∈ bmTopDownPossibleEdges I ord)
    (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `MvPolynomial.bmTopDownPossibleEdgesFinset`. -/
lemma bmTopDownPossibleEdgesFinset_def (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    bmTopDownPossibleEdgesFinset I ord =
      @Finset.filter (TaylorCell I × TaylorCell I) (· ∈ bmTopDownPossibleEdges I ord)
        (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_bmTopDownPossibleEdgesFinset_iff {I : Ideal (MvPolynomial V k)}
    {ord : LinearOrder (minimalMonomialGenFinset I)} {e : TaylorCell I × TaylorCell I} :
    e ∈ bmTopDownPossibleEdgesFinset I ord ↔ e ∈ bmTopDownPossibleEdges I ord := by
  classical
  rw [bmTopDownPossibleEdgesFinset_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ e)
@[simp, grind =] theorem coe_bmTopDownPossibleEdgesFinset (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    (↑(bmTopDownPossibleEdgesFinset I ord) : Set (TaylorCell I × TaylorCell I)) =
      bmTopDownPossibleEdges I ord := by
  ext e; exact mem_bmTopDownPossibleEdgesFinset_iff

/-- Step (3) target-collision filter `bmStep3Filter ord E` keeping edges `(σ, τ) ∈ E` whose
`smallestBridge` is `ord`-minimal among all `(σ', τ) ∈ E`. -/
def bmStep3Filter (ord : LinearOrder (minimalMonomialGenFinset I))
    (E : Set (TaylorCell I × TaylorCell I)) : Set (TaylorCell I × TaylorCell I) :=
  {e | e ∈ E ∧ ∃ h : (cellBridges I e.1).Nonempty,
    ∀ ⦃σ' : TaylorCell I⦄ (h' : (cellBridges I σ').Nonempty),
      (σ', e.2) ∈ E → @LE.le _ ord.toLE (smallestBridge ord e.1 h) (smallestBridge ord σ' h')}
/-- Definitional unfolding of `MvPolynomial.bmStep3Filter`. -/
lemma bmStep3Filter_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (E : Set (TaylorCell I × TaylorCell I)) :
    bmStep3Filter ord E = {e | e ∈ E ∧ ∃ h : (cellBridges I e.1).Nonempty,
      ∀ ⦃σ' : TaylorCell I⦄ (h' : (cellBridges I σ').Nonempty),
        (σ', e.2) ∈ E → @LE.le _ ord.toLE (smallestBridge ord e.1 h) (smallestBridge ord σ' h')} :=
  rfl
@[grind =] theorem mem_bmStep3Filter_iff (ord : LinearOrder (minimalMonomialGenFinset I))
    {E : Set (TaylorCell I × TaylorCell I)} {e : TaylorCell I × TaylorCell I} :
    e ∈ bmStep3Filter ord E ↔ e ∈ E ∧ ∃ h : (cellBridges I e.1).Nonempty,
      ∀ ⦃σ' : TaylorCell I⦄ (h' : (cellBridges I σ').Nonempty),
        (σ', e.2) ∈ E → @LE.le _ ord.toLE (smallestBridge ord e.1 h) (smallestBridge ord σ' h') :=
  .rfl

/-- `bmTopDownPossibleEdgesOn ord C` lies inside `{e ∈ bmCandidateEdges ord C | 3 ≤ e.1.card}`.
-/
theorem bmTopDownPossibleEdgesOn_subset_bmCandidateEdges_card_ge_three
    (ord : LinearOrder (minimalMonomialGenFinset I)) (C : Set (TaylorCell I)) :
    bmTopDownPossibleEdgesOn ord C ⊆ {e ∈ bmCandidateEdges ord C | 3 ≤ e.1.card} := fun _ he ↦
  let h := (mem_bmTopDownPossibleEdgesOn_iff ord C).mp he; ⟨h.2.1, h.1⟩

/-- When `C` is downward closed, every edge of `bmStep2Edges ord C` with top cardinality `≥ 3`
belongs to `bmTopDownPossibleEdgesOn ord C`. -/
theorem bmStep2Edges_card_ge_three_subset_bmTopDownPossibleEdgesOn
    (ord : LinearOrder (minimalMonomialGenFinset I)) {C : Set (TaylorCell I)}
    (hC : IsDownwardClosedCells C) :
    {e ∈ bmStep2Edges ord C | 3 ≤ e.1.card} ⊆ bmTopDownPossibleEdgesOn ord C := by
  rintro ⟨σ, τ⟩ ⟨hs2, h3⟩; rw [mem_bmTopDownPossibleEdgesOn_iff]
  refine ⟨h3, hs2.1, fun ⟨σ', hσ'⟩ ↦ ?_⟩
  exact not_mem_bmCandidateEdges_of_mem_bmStep2Edges ord hC hs2 σ'
    ((mem_bmTopDownPossibleEdgesOn_iff ord C).mp hσ').2.1

/-- Filtering `bmTopDownPossibleEdgesOn ord C` by `bmStep3Filter` recovers
`{e ∈ bmStep2Edges ord C | 3 ≤ e.1.card}` whenever `C` is downward closed. -/
theorem bmStep3Filter_bmTopDownPossibleEdgesOn
    (ord : LinearOrder (minimalMonomialGenFinset I)) {C : Set (TaylorCell I)}
    (hC : IsDownwardClosedCells C) :
    bmStep3Filter ord (bmTopDownPossibleEdgesOn ord C) =
      {e ∈ bmStep2Edges ord C | 3 ≤ e.1.card} := by
  ext ⟨σ, τ⟩; rw [mem_bmStep3Filter_iff]; constructor
  · rintro ⟨hP, hσ, hmin⟩
    have hP' := (mem_bmTopDownPossibleEdgesOn_iff ord C).mp hP; dsimp only at hP'
    refine ⟨⟨hP'.2.1, fun σ' hσ'_cand h h' ↦ ?_⟩, hP'.1⟩
    obtain ⟨σ_min, hmin2⟩ := exists_mem_bmStep2Edges_of_mem_bmCandidateEdges ord hσ'_cand
    have hc₁ : τ.card + 1 = σ.card := (bmCandidateEdges_adj ord hP'.2.1).2
    have hc₂ : τ.card + 1 = σ_min.card := (bmCandidateEdges_adj ord hmin2.1).2
    have hmin_P : (σ_min, τ) ∈ bmTopDownPossibleEdgesOn ord C :=
      bmStep2Edges_card_ge_three_subset_bmTopDownPossibleEdgesOn ord hC
        ⟨hmin2, by dsimp only; omega⟩
    obtain ⟨_, _, hσ_min, -⟩ := (mem_bmCandidateEdges_pair_iff ord).mp hmin2.1
    exact (hmin hσ_min hmin_P).trans (hmin2.2 hσ'_cand hσ_min h')
  · rintro ⟨hs2, h3⟩
    have hP := bmStep2Edges_card_ge_three_subset_bmTopDownPossibleEdgesOn ord hC ⟨hs2, h3⟩
    obtain ⟨_, _, hσ, -⟩ := (mem_bmCandidateEdges_pair_iff ord).mp hs2.1
    exact ⟨hP, hσ, fun _ h' hσ'_P ↦
      hs2.2 ((mem_bmTopDownPossibleEdgesOn_iff ord C).mp hσ'_P).2.1 hσ h'⟩

/-- When `I ≠ ⊤`, `bmStep3Filter ord (bmTopDownPossibleEdges I ord) = barileMacchiaMatching I ord`.
-/
theorem bmStep3Filter_bmTopDownPossibleEdges (hItop : I ≠ ⊤)
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    bmStep3Filter ord (bmTopDownPossibleEdges I ord) = barileMacchiaMatching I ord := by
  rw [bmTopDownPossibleEdges_def, bmStep3Filter_bmTopDownPossibleEdgesOn ord
    (isDownwardClosedCells_univ I), barileMacchiaMatching_eq_bmStep2Edges]
  ext e; refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  obtain ⟨_, _, hb, -⟩ := (mem_bmCandidateEdges_iff ord).mp h.1
  exact three_le_card_of_cellBridges_nonempty hItop hb

/-- A linear order `ord` on `𝒢(I)` is bridge-friendly for `I` if whenever
`(σ, τ), (σ', τ) ∈ bmCandidateEdges ord Set.univ` satisfy `smallestBridge ord σ' h' <
smallestBridge ord σ h`, there exists `(σ̃, σ) ∈ bmCandidateEdges ord Set.univ`. -/
def IsBridgeFriendlyOrder (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) : Prop :=
  ∀ ⦃σ σ' τ : TaylorCell I⦄
    (h : (cellBridges I σ).Nonempty) (h' : (cellBridges I σ').Nonempty),
    (σ, τ) ∈ bmCandidateEdges ord Set.univ → (σ', τ) ∈ bmCandidateEdges ord Set.univ →
      @LT.lt _ ord.toLT (smallestBridge ord σ' h') (smallestBridge ord σ h) →
        ∃ σtilde : TaylorCell I, (σtilde, σ) ∈ bmCandidateEdges ord Set.univ
/-- Definitional unfolding of `MvPolynomial.IsBridgeFriendlyOrder`. -/
lemma isBridgeFriendlyOrder_def (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    IsBridgeFriendlyOrder I ord = (∀ ⦃σ σ' τ : TaylorCell I⦄
      (h : (cellBridges I σ).Nonempty) (h' : (cellBridges I σ').Nonempty),
      (σ, τ) ∈ bmCandidateEdges ord Set.univ → (σ', τ) ∈ bmCandidateEdges ord Set.univ →
        @LT.lt _ ord.toLT (smallestBridge ord σ' h') (smallestBridge ord σ h) →
          ∃ σtilde : TaylorCell I, (σtilde, σ) ∈ bmCandidateEdges ord Set.univ) := rfl
@[grind =] theorem isBridgeFriendlyOrder_iff {I : Ideal (MvPolynomial V k)}
    {ord : LinearOrder (minimalMonomialGenFinset I)} :
    IsBridgeFriendlyOrder I ord ↔ ∀ ⦃σ σ' τ : TaylorCell I⦄
      (h : (cellBridges I σ).Nonempty) (h' : (cellBridges I σ').Nonempty),
      (σ, τ) ∈ bmCandidateEdges ord Set.univ → (σ', τ) ∈ bmCandidateEdges ord Set.univ →
        @LT.lt _ ord.toLT (smallestBridge ord σ' h') (smallestBridge ord σ h) →
          ∃ σtilde : TaylorCell I, (σtilde, σ) ∈ bmCandidateEdges ord Set.univ := .rfl

/-- An ideal `I` is bridge-friendly if `IsBridgeFriendlyOrder I ord` holds for some linear order
`ord` on `minimalMonomialGenFinset I`. -/
def IsBridgeFriendly (I : Ideal (MvPolynomial V k)) : Prop :=
  ∃ ord : LinearOrder (minimalMonomialGenFinset I), IsBridgeFriendlyOrder I ord
/-- Definitional unfolding of `MvPolynomial.IsBridgeFriendly`. -/
lemma isBridgeFriendly_def (I : Ideal (MvPolynomial V k)) :
    IsBridgeFriendly I =
      ∃ ord : LinearOrder (minimalMonomialGenFinset I), IsBridgeFriendlyOrder I ord := rfl
@[grind =] theorem isBridgeFriendly_iff {I : Ideal (MvPolynomial V k)} :
    IsBridgeFriendly I ↔
      ∃ ord : LinearOrder (minimalMonomialGenFinset I), IsBridgeFriendlyOrder I ord := .rfl

private lemma bmTopDownPossibleEdges_subset_barileMacchiaMatching_of_isBridgeFriendlyOrder
    (ord : LinearOrder (minimalMonomialGenFinset I)) (hBF : IsBridgeFriendlyOrder I ord) :
    bmTopDownPossibleEdges I ord ⊆ barileMacchiaMatching I ord := by
  let _ := ord
  rw [barileMacchiaMatching_eq_bmStep2Edges, bmTopDownPossibleEdges_def]
  rintro ⟨σ, τ⟩ hP
  obtain ⟨h3, hcand, hnot⟩ := (mem_bmTopDownPossibleEdgesOn_iff ord Set.univ).mp hP
  dsimp only at h3 hnot; refine ⟨hcand, fun σ' hσ' h h' ↦ ?_⟩; by_contra hlt
  obtain ⟨σtilde, htilde⟩ := hBF h h' hcand hσ' (lt_of_not_ge hlt)
  obtain ⟨σmin, hmin2⟩ := exists_mem_bmStep2Edges_of_mem_bmCandidateEdges ord htilde
  have hc : σ.card + 1 = σmin.card := (bmCandidateEdges_adj ord hmin2.1).2
  exact hnot ⟨σmin, bmStep2Edges_card_ge_three_subset_bmTopDownPossibleEdgesOn ord
    (isDownwardClosedCells_univ I) ⟨hmin2, by dsimp only; omega⟩⟩

/-- **Bridge-friendliness equivalence.** For a proper ideal `I ≠ ⊤`, `IsBridgeFriendlyOrder I ord`
holds if and only if `barileMacchiaMatching I ord = bmTopDownPossibleEdges I ord`. -/
theorem isBridgeFriendlyOrder_iff_barileMacchiaMatching_eq_bmTopDownPossibleEdges
    (hItop : I ≠ ⊤) (ord : LinearOrder (minimalMonomialGenFinset I)) :
    IsBridgeFriendlyOrder I ord ↔ barileMacchiaMatching I ord = bmTopDownPossibleEdges I ord := by
  let _ := ord; constructor
  · intro hBF
    refine Set.Subset.antisymm ?_
      (bmTopDownPossibleEdges_subset_barileMacchiaMatching_of_isBridgeFriendlyOrder ord hBF)
    rw [barileMacchiaMatching_eq_bmStep2Edges, bmTopDownPossibleEdges_def]; intro e he
    obtain ⟨_, _, hb, -⟩ := (mem_bmCandidateEdges_iff ord).mp he.1
    exact bmStep2Edges_card_ge_three_subset_bmTopDownPossibleEdgesOn ord
      (isDownwardClosedCells_univ I) ⟨he, three_le_card_of_cellBridges_nonempty hItop hb⟩
  · intro hEq σ σ' τ h h' hcand hσ'_cand hlt
    have hnot_s2 : (σ, τ) ∉ bmStep2Edges ord Set.univ := fun hs2 ↦
      not_lt_of_ge (hs2.2 hσ'_cand h h') hlt
    rw [← barileMacchiaMatching_eq_bmStep2Edges, hEq, bmTopDownPossibleEdges_def,
      mem_bmTopDownPossibleEdgesOn_iff] at hnot_s2
    push Not at hnot_s2
    obtain ⟨σtilde, htilde⟩ := hnot_s2 (three_le_card_of_cellBridges_nonempty hItop h) hcand
    exact ⟨σtilde, ((mem_bmTopDownPossibleEdgesOn_iff ord Set.univ).mp htilde).2.1⟩

/-- Any proper monomial ideal `I ≠ ⊤` with at most `3` minimal monomial generators is
bridge-friendly under every linear order on `minimalMonomialGenFinset I`. -/
theorem isBridgeFriendlyOrder_of_card_le_three (hItop : I ≠ ⊤)
    (hcard : (minimalMonomialGenFinset I).card ≤ 3)
    (ord : LinearOrder (minimalMonomialGenFinset I)) : IsBridgeFriendlyOrder I ord := by
  let _ := ord; intro σ σ' τ h h' _ _ hlt
  have hle_σ := taylorCell_card_le σ; have hle_σ' := taylorCell_card_le σ'
  have hcσ : σ.card = 3 := le_antisymm (hle_σ.trans hcard)
    (three_le_card_of_cellBridges_nonempty hItop h)
  have hcσ' : σ'.card = 3 := le_antisymm (hle_σ'.trans hcard)
    (three_le_card_of_cellBridges_nonempty hItop h')
  have hsub : σ' ⊆ σ := fun z _ ↦ by
    have heq : σ = Finset.univ := Finset.eq_univ_of_card σ (by rw [Fintype.card_coe]; omega)
    exact heq ▸ Finset.mem_univ z
  have hσ'_eq : σ' = σ := Finset.eq_of_subset_of_card_le hsub (by rw [hcσ, hcσ'])
  subst hσ'_eq; exact False.elim (lt_irrefl _ hlt)

end TopDownAndBridgeFriendliness

/-! ### 4. Chau–Kara Theorem 2.11, Subcomplex Trimming, Fiber Gluing, and Bridge-Freeness -/

section UnionBasics
variable {V k : Type*} [CommRing k] [Finite V] {I : Ideal (MvPolynomial V k)}

@[simp, grind =] theorem isCriticalCell_union_iff
    {A₁ A₂ : Set (TaylorCell I × TaylorCell I)} {σ : TaylorCell I} :
    IsCriticalCell (A₁ ∪ A₂) σ ↔ IsCriticalCell A₁ σ ∧ IsCriticalCell A₂ σ := by
  simp only [isCriticalCell_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩,
    fun ⟨h₁, h₂⟩ e he ↦ he.elim (h₁ e) (h₂ e)⟩

private lemma arrowWalk_lift_critical_of_union {A₁ A₂ : Set (TaylorCell I × TaylorCell I)}
    (hC₁ : IsDownwardClosedCells {σ | IsCriticalCell A₁ σ})
    (hsub : ∀ e ∈ A₂, IsCriticalCell A₁ e.1 ∧ IsCriticalCell A₁ e.2)
    {u v : TaylorCell I} (hu : IsCriticalCell A₁ u)
    (P : TauCeti.ArrowWalk (morseDigraph I (A₁ ∪ A₂)).AdjHom u v) :
    IsCriticalCell A₁ v ∧ Nonempty (TauCeti.ArrowWalk (morseDigraph I A₂).AdjHom u v) ∧
      (0 < @Quiver.Path.length _ ⟨(morseDigraph I (A₁ ∪ A₂)).AdjHom⟩ _ _ P →
        ∃ Q : TauCeti.ArrowWalk (morseDigraph I A₂).AdjHom u v,
          0 < @Quiver.Path.length _ ⟨(morseDigraph I A₂).AdjHom⟩ _ _ Q) := by
  induction P with
  | nil => exact ⟨hu, ⟨TauCeti.ArrowWalk.nil u⟩, fun hpos ↦ False.elim (Nat.lt_irrefl 0 hpos)⟩
  | @cons w z q e ih =>
    obtain ⟨hw_crit, ⟨q₂⟩, _⟩ := ih
    have hstep : IsCriticalCell A₁ z ∧ (morseDigraph I A₂).Adj w z := by
      rcases (morseDigraph_adj I (A₁ ∪ A₂) w z).mp e.down with ⟨hadj, hnot⟩ | hmem
      · exact ⟨hC₁ hw_crit hadj.1, (morseDigraph_adj I A₂ w z).mpr
          (Or.inl ⟨hadj, fun h ↦ hnot (Or.inr h)⟩)⟩
      · rcases hmem with h₁ | h₂
        · exact False.elim ((hw_crit (z, w) h₁).2 rfl)
        · exact ⟨(hsub (z, w) h₂).1, (morseDigraph_adj I A₂ w z).mpr (Or.inr h₂)⟩
    exact ⟨hstep.1, ⟨q₂.cons ⟨hstep.2⟩⟩, fun _ ↦ ⟨q₂.cons ⟨hstep.2⟩, Nat.succ_pos _⟩⟩

private lemma arrowWalk_lift_noncritical_of_union {A₁ A₂ : Set (TaylorCell I × TaylorCell I)}
    (hsub : ∀ e ∈ A₂, IsCriticalCell A₁ e.1 ∧ IsCriticalCell A₁ e.2)
    {u v : TaylorCell I} (P : TauCeti.ArrowWalk (morseDigraph I (A₁ ∪ A₂)).AdjHom u v)
    (hnc : ∀ w ∈ P.vertices, ¬ IsCriticalCell A₁ w) :
    ∃ Q : TauCeti.ArrowWalk (morseDigraph I A₁).AdjHom u v,
      @Quiver.Path.length _ ⟨(morseDigraph I A₁).AdjHom⟩ _ _ Q =
        @Quiver.Path.length _ ⟨(morseDigraph I (A₁ ∪ A₂)).AdjHom⟩ _ _ P := by
  let _ : Quiver (TaylorCell I) := ⟨(morseDigraph I (A₁ ∪ A₂)).AdjHom⟩
  induction P with
  | nil => exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
  | @cons w z q e ih =>
    have hq_nc : ∀ x ∈ q.vertices, ¬ IsCriticalCell A₁ x := fun x hx ↦
      hnc x (by rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
                exact List.mem_append_left _ hx)
    obtain ⟨q₁, hlen⟩ := ih hq_nc
    have hw_nc : ¬ IsCriticalCell A₁ w := hnc w (by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_left _ (Quiver.Path.end_mem_vertices q))
    have hadj₁ : (morseDigraph I A₁).Adj w z := by
      rcases (morseDigraph_adj I (A₁ ∪ A₂) w z).mp e.down with ⟨hadj, hnot⟩ | hmem
      · exact (morseDigraph_adj I A₁ w z).mpr (Or.inl ⟨hadj, fun h ↦ hnot (Or.inl h)⟩)
      · rcases hmem with h₁ | h₂
        · exact (morseDigraph_adj I A₁ w z).mpr (Or.inr h₁)
        · exact False.elim (hw_nc (hsub (z, w) h₂).2)
    exact ⟨q₁.cons ⟨hadj₁⟩, congrArg (· + 1) hlen⟩

end UnionBasics

section AcyclicityAndTrimming
variable {V k : Type*} [CommRing k] [Nontrivial k] [Finite V] {I : Ideal (MvPolynomial V k)}

/-- `lyubeznikRankSum ord` strictly decreases along every homogeneous bottom-to-bottom zig-zag of
`barileMacchiaMatchingOn ord C`. -/
theorem lyubeznikRankSum_lt_of_bm_zigzag (ord : LinearOrder (minimalMonomialGenFinset I))
    {C : Set (TaylorCell I)} {τ η₁ η₂ : TaylorCell I}
    (h₁ : (τ, η₁) ∈ barileMacchiaMatchingOn ord C) (hadj : (taylorDigraph I).Adj τ η₂)
    (hne : η₂ ≠ η₁) (hlcm : cellLcm τ = cellLcm η₂) :
    lyubeznikRankSum ord η₂ < lyubeznikRankSum ord η₁ := by
  let _ := ord
  have hcand := (barileMacchiaMatchingOn_subset_bmStep2Edges ord C h₁).1
  obtain ⟨_, _, hτ, hη₁_eq⟩ := (mem_bmCandidateEdges_pair_iff_erase ord).mp hcand
  let b := smallestBridge ord τ hτ
  change η₁ = τ.erase b at hη₁_eq
  have hb_τ : b ∈ τ := smallestBridge_mem ord hτ
  rw [taylorDigraph_adj] at hadj
  have hsd : (τ \ η₂).card = 1 := by rw [Finset.card_sdiff_of_subset hadj.1]; omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsd
  have hc_sdiff : c ∈ τ \ η₂ := hc_eq ▸ Finset.mem_singleton_self c
  have hc_τ : c ∈ τ := (Finset.mem_sdiff.mp hc_sdiff).1
  have hτ_ins_c : insert c η₂ = τ := by
    rw [← Finset.union_sdiff_of_subset hadj.1, hc_eq, Finset.union_comm, Finset.singleton_union]
  have hη₂_eq : η₂ = τ.erase c := by
    rw [← hτ_ins_c, Finset.erase_insert (Finset.mem_sdiff.mp hc_sdiff).2]
  have hbc_ne : b ≠ c := fun heq ↦ hne (by rw [hη₂_eq, hη₁_eq, heq])
  have hc_br : c ∈ cellBridges I τ :=
    mem_cellBridges_iff.mpr (isCellBridge_iff_erase.mpr ⟨hc_τ, hη₂_eq ▸ hlcm.symm⟩)
  have hbc : b < c := lt_of_le_of_ne (smallestBridge_le_of_mem_cellBridges ord hτ hc_br) hbc_ne
  have hc_η₁ : c ∈ η₁ := hη₁_eq ▸ Finset.mem_erase.mpr ⟨hbc_ne.symm, hc_τ⟩
  have hb_not_er : b ∉ η₁.erase c := fun hb_er ↦
    (hη₁_eq ▸ Finset.notMem_erase b τ) (Finset.mem_of_mem_erase hb_er)
  have hη₁_decomp : η₁ = insert c (η₁.erase c) := (Finset.insert_erase hc_η₁).symm
  have hη₂_decomp : η₂ = insert b (η₁.erase c) := by
    ext z; rw [hη₂_eq, hη₁_eq, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase,
      Finset.mem_erase]
    exact ⟨fun ⟨hzc, hzτ⟩ ↦ by
        by_cases hzb : z = b
        exacts [Or.inl hzb, Or.inr ⟨hzc, hzb, hzτ⟩],
      fun h ↦ h.elim (fun hzb ↦ ⟨hzb ▸ hbc_ne, hzb ▸ hb_τ⟩) (fun ⟨hzc, _, hzτ⟩ ↦ ⟨hzc, hzτ⟩)⟩
  have hrk_lt : (Finset.univ.filter fun y ↦ y < b).card <
      (Finset.univ.filter fun y ↦ y < c).card :=
    Finset.card_lt_card <| Finset.ssubset_iff_of_subset
      (fun y hy ↦ by rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hbc⟩) |>.mpr
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbc⟩,
        fun hbb ↦ lt_irrefl b (Finset.mem_filter.mp hbb).2⟩
  rw [lyubeznikRankSum_def, lyubeznikRankSum_def]
  conv_lhs => rw [hη₂_decomp, Finset.sum_insert hb_not_er]
  conv_rhs => rw [hη₁_decomp, Finset.sum_insert (Finset.notMem_erase c η₁)]
  exact Nat.add_lt_add_right hrk_lt _

/-- **Chau–Kara Theorem on arbitrary subcomplexes.** For every cell family `C : Set (TaylorCell I)`
and order `ord`, `barileMacchiaMatchingOn ord C` is a homogeneous acyclic Taylor matching. -/
theorem isHomogeneousAcyclicMatching_barileMacchiaMatchingOn
    (ord : LinearOrder (minimalMonomialGenFinset I)) (C : Set (TaylorCell I)) :
    IsHomogeneousAcyclicMatching I (barileMacchiaMatchingOn ord C) :=
  isHomogeneousAcyclicMatching_of_zigzag_lt
    (isHomogeneousTaylorMatching_barileMacchiaMatchingOn ord C) (lyubeznikRankSum ord)
    (fun _ _ _ h₁ hadj hne hlcm _ ↦ lyubeznikRankSum_lt_of_bm_zigzag ord h₁ hadj hne hlcm)

/-- For every ideal `I` and linear order `ord`, `barileMacchiaMatching I ord` is a homogeneous
acyclic Taylor matching. -/
theorem isHomogeneousAcyclicMatching_barileMacchiaMatching (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    IsHomogeneousAcyclicMatching I (barileMacchiaMatching I ord) :=
  isHomogeneousAcyclicMatching_barileMacchiaMatchingOn ord Set.univ

/-- **Union lemma for downward-closed critical subcomplexes.** If `A₁` and `A₂` are homogeneous
acyclic matchings, `{σ | IsCriticalCell A₁ σ}` is downward closed, and `A₂` is supported in
`{σ | IsCriticalCell A₁ σ}`, then `A₁ ∪ A₂` is a homogeneous acyclic matching. -/
theorem isHomogeneousAcyclicMatching_union_of_downwardClosed
    {A₁ A₂ : Set (TaylorCell I × TaylorCell I)} (hA₁ : IsHomogeneousAcyclicMatching I A₁)
    (hC₁ : IsDownwardClosedCells {σ | IsCriticalCell A₁ σ})
    (hA₂ : IsHomogeneousAcyclicMatching I A₂)
    (hsub : ∀ e ∈ A₂, IsCriticalCell A₁ e.1 ∧ IsCriticalCell A₁ e.2) :
    IsHomogeneousAcyclicMatching I (A₁ ∪ A₂) := by
  refine ⟨⟨fun e he ↦ he.elim (hA₁.1.adj_of_mem) (hA₂.1.adj_of_mem), ?_⟩, ?_,
    fun e he ↦ he.elim (hA₁.2.2 e) (hA₂.2.2 e)⟩
  · rintro e₁ (h₁ | h₁) e₂ (h₂ | h₂) hne
    · exact hA₁.1.2 e₁ h₁ e₂ h₂ hne
    · have hc := hsub e₂ h₂
      exact ⟨fun h ↦ (hc.1 e₁ h₁).1 h.symm, fun h ↦ (hc.2 e₁ h₁).1 h.symm,
        fun h ↦ (hc.1 e₁ h₁).2 h.symm, fun h ↦ (hc.2 e₁ h₁).2 h.symm⟩
    · have hc := hsub e₁ h₁
      exact ⟨fun h ↦ (hc.1 e₂ h₂).1 h, fun h ↦ (hc.1 e₂ h₂).2 h,
        fun h ↦ (hc.2 e₂ h₂).1 h, fun h ↦ (hc.2 e₂ h₂).2 h⟩
    · exact hA₂.1.2 e₁ h₁ e₂ h₂ hne
  · rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]; intro u P; by_contra hlen
    have hpos : 0 < @Quiver.Path.length _ ⟨(morseDigraph I (A₁ ∪ A₂)).AdjHom⟩ _ _ P :=
      Nat.pos_of_ne_zero hlen
    by_cases hex : ∃ w ∈ P.vertices, IsCriticalCell A₁ w
    · obtain ⟨w, hw_mem, hw_crit⟩ := hex
      obtain ⟨P₁, P₂, hP_eq⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices _ ⟨(morseDigraph I (A₁ ∪ A₂)).AdjHom⟩ _ _ P
          _ hw_mem
      let R : TauCeti.ArrowWalk (morseDigraph I (A₁ ∪ A₂)).AdjHom w w :=
        @Quiver.Path.comp _ ⟨(morseDigraph I (A₁ ∪ A₂)).AdjHom⟩ _ _ _ P₂ P₁
      have hlen_c := @Quiver.Path.length_comp _ ⟨(morseDigraph I (A₁ ∪ A₂)).AdjHom⟩ _ _ P₁ _ P₂
      have hlen_r := @Quiver.Path.length_comp _ ⟨(morseDigraph I (A₁ ∪ A₂)).AdjHom⟩ _ _ P₂ _ P₁
      have hR_pos : 0 < @Quiver.Path.length _ ⟨(morseDigraph I (A₁ ∪ A₂)).AdjHom⟩ _ _ R := by
        rw [hP_eq, hlen_c] at hpos; exact hlen_r ▸ (by omega)
      obtain ⟨-, -, hQ⟩ := arrowWalk_lift_critical_of_union hC₁ hsub hw_crit R
      obtain ⟨Q, hQ_pos⟩ := hQ hR_pos
      exact absurd ((Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hA₂.2.1) w Q)
        hQ_pos.ne'
    · push Not at hex
      obtain ⟨Q, hQ_len⟩ := arrowWalk_lift_noncritical_of_union hsub P hex
      exact absurd
        (hQ_len.symm.trans ((Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hA₁.2.1) u Q))
        hlen

/-- Barile–Macchia submatching on the simplicial critical complex of `lyubeznikMatching I ord₁`.
-/
def trimmedLyubeznikSubmatching (I : Ideal (MvPolynomial V k))
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset I)) : Set (TaylorCell I × TaylorCell I) :=
  barileMacchiaMatchingOn ord₂ {σ | IsCriticalCell (lyubeznikMatching I ord₁) σ}
/-- Definitional unfolding of `MvPolynomial.trimmedLyubeznikSubmatching`. -/
lemma trimmedLyubeznikSubmatching_def (I : Ideal (MvPolynomial V k))
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset I)) :
    trimmedLyubeznikSubmatching I ord₁ ord₂ =
      barileMacchiaMatchingOn ord₂ {σ | IsCriticalCell (lyubeznikMatching I ord₁) σ} := rfl

/-- Chau–Kara's trimmed Lyubeznik matching
`lyubeznikMatching I ord₁ ∪ trimmedLyubeznikSubmatching I ord₁ ord₂`. -/
def trimmedLyubeznikMatching (I : Ideal (MvPolynomial V k))
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset I)) : Set (TaylorCell I × TaylorCell I) :=
  lyubeznikMatching I ord₁ ∪ trimmedLyubeznikSubmatching I ord₁ ord₂
/-- Definitional unfolding of `MvPolynomial.trimmedLyubeznikMatching`. -/
lemma trimmedLyubeznikMatching_def (I : Ideal (MvPolynomial V k))
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset I)) :
    trimmedLyubeznikMatching I ord₁ ord₂ =
      lyubeznikMatching I ord₁ ∪ trimmedLyubeznikSubmatching I ord₁ ord₂ := rfl

/-- `trimmedLyubeznikMatching I ord₁ ord₂` is a homogeneous acyclic Taylor matching. -/
theorem isHomogeneousAcyclicMatching_trimmedLyubeznikMatching (I : Ideal (MvPolynomial V k))
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset I)) :
    IsHomogeneousAcyclicMatching I (trimmedLyubeznikMatching I ord₁ ord₂) :=
  isHomogeneousAcyclicMatching_union_of_downwardClosed
    (isHomogeneousAcyclicMatching_lyubeznikMatching ord₁)
    (fun _ _ hσ hτσ ↦ isCriticalCell_lyubeznikMatching_mono hσ hτσ)
    (isHomogeneousAcyclicMatching_barileMacchiaMatchingOn ord₂ _)
    (fun _ he ↦ mem_cells_of_mem_barileMacchiaMatchingOn ord₂ he)

/-- Criticality characterization for `trimmedLyubeznikMatching I ord₁ ord₂`. -/
theorem isCriticalCell_trimmedLyubeznikMatching_iff (I : Ideal (MvPolynomial V k))
    (ord₁ ord₂ : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    IsCriticalCell (trimmedLyubeznikMatching I ord₁ ord₂) σ ↔
      IsCriticalCell (lyubeznikMatching I ord₁) σ ∧
        IsCriticalCell (trimmedLyubeznikSubmatching I ord₁ ord₂) σ := by
  rw [trimmedLyubeznikMatching_def, isCriticalCell_union_iff]

private lemma arrowWalk_lift_cellLcm_fiber
    {F : MvPolynomial V k → Set (TaylorCell I × TaylorCell I)}
    (hcell : ∀ p, ∀ e ∈ F p, cellLcm e.1 = p ∧ cellLcm e.2 = p)
    {p : MvPolynomial V k} {u v : TaylorCell I}
    (P : TauCeti.ArrowWalk (morseDigraph I (⋃ q, F q)).AdjHom u v)
    (hp : ∀ w ∈ P.vertices, cellLcm w = p) :
    ∃ Q : TauCeti.ArrowWalk (morseDigraph I (F p)).AdjHom u v,
      @Quiver.Path.length _ ⟨(morseDigraph I (F p)).AdjHom⟩ _ _ Q =
        @Quiver.Path.length _ ⟨(morseDigraph I (⋃ q, F q)).AdjHom⟩ _ _ P := by
  let _ : Quiver (TaylorCell I) := ⟨(morseDigraph I (⋃ q, F q)).AdjHom⟩
  induction P with
  | nil => exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
  | @cons w z q e ih =>
    have hq_p : ∀ x ∈ q.vertices, cellLcm x = p := fun x hx ↦
      hp x (by rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
               exact List.mem_append_left _ hx)
    obtain ⟨q_p, hlen⟩ := ih hq_p
    have hz_p : cellLcm z = p := hp z (by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
      exact List.mem_append_right _ (List.mem_singleton_self z))
    have hadj_p : (morseDigraph I (F p)).Adj w z := by
      rcases (morseDigraph_adj I (⋃ q', F q') w z).mp e.down with ⟨hadj, hnot⟩ | hmem
      · exact (morseDigraph_adj I (F p) w z).mpr
          (Or.inl ⟨hadj, fun h ↦ hnot (Set.mem_iUnion.mpr ⟨p, h⟩)⟩)
      · obtain ⟨q', hq'⟩ := Set.mem_iUnion.mp hmem
        exact (morseDigraph_adj I (F p) w z).mpr
          (Or.inr (((hcell q' (z, w) hq').1.symm.trans hz_p) ▸ hq'))
    exact ⟨q_p.cons ⟨hadj_p⟩, congrArg (· + 1) hlen⟩

/-- **General `cellLcm`-fiber gluing.** If `F p` is a homogeneous acyclic matching supported on
cells with `cellLcm = p` for each `p`, then `⋃ p, F p` is a homogeneous acyclic matching. -/
theorem isHomogeneousAcyclicMatching_iUnion_cellLcm_fiber
    (F : MvPolynomial V k → Set (TaylorCell I × TaylorCell I))
    (hF : ∀ p, IsHomogeneousAcyclicMatching I (F p))
    (hcell : ∀ p, ∀ e ∈ F p, cellLcm e.1 = p ∧ cellLcm e.2 = p) :
    IsHomogeneousAcyclicMatching I (⋃ p, F p) := by
  have hHom : IsHomogeneousTaylorMatching I (⋃ p, F p) := by
    refine ⟨⟨fun e he ↦ ?_, ?_⟩, fun e he ↦ ?_⟩
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp he; exact (hF p).1.adj_of_mem hp
    · intro e₁ h₁ e₂ h₂ hne
      obtain ⟨p₁, hp₁⟩ := Set.mem_iUnion.mp h₁; obtain ⟨p₂, hp₂⟩ := Set.mem_iUnion.mp h₂
      by_cases hp : p₁ = p₂
      · subst hp; exact (hF p₁).1.2 e₁ hp₁ e₂ hp₂ hne
      · have hc₁ := hcell p₁ e₁ hp₁; have hc₂ := hcell p₂ e₂ hp₂
        exact ⟨fun h ↦ hp (hc₁.1.symm.trans (h ▸ hc₂.1)),
          fun h ↦ hp (hc₁.1.symm.trans (h ▸ hc₂.2)),
          fun h ↦ hp (hc₁.2.symm.trans (h ▸ hc₂.1)),
          fun h ↦ hp (hc₁.2.symm.trans (h ▸ hc₂.2))⟩
    · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp he; exact (hF p).2.2 e hp
  refine ⟨hHom.1, ?_, hHom.2⟩
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]; intro u P
  obtain ⟨Q, hQ_len⟩ := arrowWalk_lift_cellLcm_fiber hcell P
    (fun w hw ↦ cellLcm_eq_of_mem_vertices_closed hHom P hw)
  exact hQ_len.symm.trans
    ((Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp (hF (cellLcm u)).2.1) u Q)

/-- **Absence of bridges on critical cells when bridge-friendly.** If `IsBridgeFriendlyOrder I ord`,
every `barileMacchiaMatching I ord`-critical cell `σ` of cardinality at least `3` has no bridges. -/
theorem cellBridges_eq_empty_of_isCriticalCell_of_isBridgeFriendlyOrder
    {ord : LinearOrder (minimalMonomialGenFinset I)} (hBF : IsBridgeFriendlyOrder I ord)
    {σ : TaylorCell I} (hcrit : IsCriticalCell (barileMacchiaMatching I ord) σ)
    (hcard : 3 ≤ σ.card) : cellBridges I σ = ∅ := by
  let _ := ord.toDecidableEq; rw [Finset.eq_empty_iff_forall_notMem]; intro m hm
  have hne : (cellBridges I σ).Nonempty := ⟨m, hm⟩
  let τ := σ.erase (smallestBridge ord σ hne)
  have hcand : (σ, τ) ∈ bmCandidateEdges ord Set.univ :=
    (mem_bmCandidateEdges_pair_iff_erase ord).mpr ⟨trivial, trivial, hne, rfl⟩
  have hnot_P : (σ, τ) ∉ bmTopDownPossibleEdges I ord := fun hP ↦
    (hcrit (σ, τ)
      (bmTopDownPossibleEdges_subset_barileMacchiaMatching_of_isBridgeFriendlyOrder ord hBF hP)).1
      rfl
  rw [bmTopDownPossibleEdges_def, mem_bmTopDownPossibleEdgesOn_iff] at hnot_P; push Not at hnot_P
  obtain ⟨σ', hσ'⟩ := hnot_P hcard hcand
  exact (hcrit (σ', σ)
    (bmTopDownPossibleEdges_subset_barileMacchiaMatching_of_isBridgeFriendlyOrder ord hBF hσ')).2
    rfl

end AcyclicityAndTrimming

/-! ### 5. Concrete `Fin 3` over `ℚ` Benchmark Witness -/

section BenchmarkWitness

private noncomputable def bmWitnessExp : Fin 3 → (Fin 3 →₀ ℕ)
  | 0 => Finsupp.single 0 1 + Finsupp.single 1 1
  | 1 => Finsupp.single 1 1 + Finsupp.single 2 1
  | 2 => Finsupp.single 0 1 + Finsupp.single 2 1

/-- Benchmark squarefree quadratic monomial ideal
`I = Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2}` in `MvPolynomial (Fin 3) ℚ`. -/
noncomputable def bmWitnessIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2}
/-- Definitional unfolding of `MvPolynomial.bmWitnessIdeal`. -/
lemma bmWitnessIdeal_def :
    bmWitnessIdeal =
      (Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2} : Ideal (MvPolynomial (Fin 3) ℚ)) := rfl

private lemma bmWitnessIdeal_eq_range :
    bmWitnessIdeal =
      Ideal.span (Set.range fun i : Fin 3 ↦ monomial (bmWitnessExp i) (1 : ℚ)) := by
  have hrng : (Set.range fun i : Fin 3 ↦ monomial (bmWitnessExp i) (1 : ℚ)) =
      {X 0 * X 1, X 1 * X 2, X 0 * X 2} := by
    ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by
        subst hi; fin_cases i
        exacts [Or.inl (by simp [bmWitnessExp, X, monomial_mul_monomial]),
          Or.inr (Or.inl (by simp [bmWitnessExp, X, monomial_mul_monomial])),
          Or.inr (Or.inr (by simp [bmWitnessExp, X, monomial_mul_monomial]))],
      fun hp ↦ by
        rcases hp with rfl | rfl | rfl
        exacts [⟨0, by simp [bmWitnessExp, X, monomial_mul_monomial]⟩,
          ⟨1, by simp [bmWitnessExp, X, monomial_mul_monomial]⟩,
          ⟨2, by simp [bmWitnessExp, X, monomial_mul_monomial]⟩]⟩
  rw [bmWitnessIdeal_def, hrng]

private lemma bmWitnessExp_inj : Function.Injective bmWitnessExp := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl |
    (have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hij
     have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hij; simp [bmWitnessExp] at h0 h1)

private lemma bmWitnessExp_anti :
    Pairwise fun i j : Fin 3 ↦ ¬ bmWitnessExp i ≤ bmWitnessExp j := by
  intro i j hij hle; fin_cases i <;> fin_cases j <;> first | exact hij rfl |
    (have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; simp [bmWitnessExp] at h0 h1 h2)

/-- Properness of `bmWitnessIdeal = Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2}`. -/
theorem bmWitnessIdeal_ne_top : bmWitnessIdeal ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ bmWitnessIdeal := htop ▸ Submodule.mem_top
  rw [bmWitnessIdeal_eq_range, ← Set.image_univ, ← Set.image_image
    (g := fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) (f := bmWitnessExp),
    mem_ideal_span_monomial_image] at h1
  have hmem0 : (0 : Fin 3 →₀ ℕ) ∈ (1 : MvPolynomial (Fin 3) ℚ).support := by
    classical
    rw [one_def, support_monomial, ite_eq_right one_ne_zero]
    exact Finset.mem_singleton_self 0
  obtain ⟨_, ⟨i, _, rfl⟩, hle⟩ := h1 0 hmem0
  fin_cases i <;> (have h0 := hle 0; have h1' := hle 1; simp [bmWitnessExp] at h0 h1')

/-- Concrete benchmark verification on `MvPolynomial (Fin 3) ℚ` for
`bmWitnessIdeal = Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2}`: `bmWitnessIdeal` is
bridge-friendly, `barileMacchiaMatchingFinset` has cardinality `1`, and the resulting Morse ranks
are `1, 3, 2, 0`. -/
theorem bmWitnessIdeal_properties :
    IsBridgeFriendly bmWitnessIdeal ∧
      ∃ ord : LinearOrder (minimalMonomialGenFinset bmWitnessIdeal),
        (barileMacchiaMatchingFinset bmWitnessIdeal ord).card = 1 ∧
          morseRank bmWitnessIdeal (barileMacchiaMatching bmWitnessIdeal ord) 0 = 1 ∧
          morseRank bmWitnessIdeal (barileMacchiaMatching bmWitnessIdeal ord) 1 = 3 ∧
          morseRank bmWitnessIdeal (barileMacchiaMatching bmWitnessIdeal ord) 2 = 2 ∧
          morseRank bmWitnessIdeal (barileMacchiaMatching bmWitnessIdeal ord) 3 = 0 := by
  let e := minimalMonomialGenEquivOfAntichain
    bmWitnessExp_inj bmWitnessExp_anti bmWitnessIdeal_eq_range
  let ord := linearOrderOfEquiv e; let _ := ord
  have hcard : (minimalMonomialGenFinset bmWitnessIdeal).card = 3 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e.symm
  have hBF : IsBridgeFriendlyOrder bmWitnessIdeal ord :=
    isBridgeFriendlyOrder_of_card_le_three bmWitnessIdeal_ne_top hcard.le ord
  let g₀ := e 0; let g₁ := e 1; let g₂ := e 2
  have h01 : g₀ < g₁ := by
    change @LT.lt _ (linearOrderOfEquiv e).toLT (e 0) (e 1)
    rw [linearOrderOfEquiv_apply_lt_iff]; decide
  have h12 : g₁ < g₂ := by
    change @LT.lt _ (linearOrderOfEquiv e).toLT (e 1) (e 2)
    rw [linearOrderOfEquiv_apply_lt_iff]; decide
  have h02 : g₀ < g₂ := lt_trans h01 h12
  have hexh : ∀ m : minimalMonomialGenFinset bmWitnessIdeal, m = g₀ ∨ m = g₁ ∨ m = g₂ := fun m ↦ by
    obtain ⟨i, rfl⟩ := e.surjective m; fin_cases i <;> simp [g₀, g₁, g₂]
  have hg₀_min : ∀ m : minimalMonomialGenFinset bmWitnessIdeal, g₀ ≤ m := fun m ↦ by
    rcases hexh m with rfl | rfl | rfl; exacts [le_rfl, le_of_lt h01, le_of_lt h02]
  let σ_bot : TaylorCell bmWitnessIdeal := {g₁, g₂}
  let σ_top : TaylorCell bmWitnessIdeal := {g₀, g₁, g₂}
  have hg₀_not : g₀ ∉ σ_bot := by
    simp only [σ_bot, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt h01, ne_of_lt h02⟩
  have hbot_card : σ_bot.card = 2 := Finset.card_pair (ne_of_lt h12)
  have htop_card : σ_top.card = 3 := by
    rw [show σ_top = insert g₀ σ_bot by ext z; simp [σ_top, σ_bot],
      Finset.card_insert_of_notMem hg₀_not, hbot_card]
  have her_top : σ_top.erase g₀ = σ_bot := by
    rw [show σ_top = insert g₀ σ_bot by ext z; simp [σ_top, σ_bot], Finset.erase_insert hg₀_not]
  have hg₀_br : g₀ ∈ cellBridges bmWitnessIdeal σ_top := by
    rw [mem_cellBridges_iff, isCellBridge_iff_dvd, her_top]
    refine ⟨Finset.mem_insert_self g₀ _, ?_⟩
    rw [coe_dvd_cellLcm_iff, show σ_bot = insert g₁ {g₂} from rfl, cellLcmExp_insert,
      cellLcmExp_singleton, genExp_minimalMonomialGenEquivOfAntichain,
      genExp_minimalMonomialGenEquivOfAntichain, genExp_minimalMonomialGenEquivOfAntichain]
    intro v; fin_cases v <;> simp [bmWitnessExp]
  have hsb_top : smallestBridge ord σ_top ⟨g₀, hg₀_br⟩ = g₀ :=
    (smallestBridge_eq_iff ord ⟨g₀, hg₀_br⟩).mpr ⟨hg₀_br, fun u _ ↦ hg₀_min u⟩
  have hedge : (σ_top, σ_bot) ∈ barileMacchiaMatching bmWitnessIdeal ord := by
    rw [barileMacchiaMatching_eq_bmStep2Edges]
    refine ⟨(mem_bmCandidateEdges_pair_iff_erase ord).mpr ⟨trivial, trivial, ⟨g₀, hg₀_br⟩, ?_⟩,
      fun _ _ _ _ ↦ hsb_top ▸ hg₀_min _⟩
    rw [hsb_top, her_top]
  have hmatch_eq : barileMacchiaMatchingFinset bmWitnessIdeal ord = {(σ_top, σ_bot)} := by
    ext ⟨σ, τ⟩; rw [mem_barileMacchiaMatchingFinset_iff, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun hmem ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hedge⟩
    have hcand := (barileMacchiaMatchingOn_subset_bmStep2Edges ord Set.univ hmem).1
    obtain ⟨_, _, hb, -⟩ := (mem_bmCandidateEdges_pair_iff ord).mp hcand
    have hc3 := three_le_card_of_cellBridges_nonempty bmWitnessIdeal_ne_top hb
    have hle_σ := taylorCell_card_le σ
    have hσ_univ : σ = Finset.univ := Finset.eq_univ_of_card σ (by rw [Fintype.card_coe]; omega)
    have htop_univ : σ_top = Finset.univ :=
      Finset.eq_univ_of_card σ_top (by rw [Fintype.card_coe]; omega)
    have hσ_eq : σ = σ_top := hσ_univ.trans htop_univ.symm
    exact ⟨hσ_eq, bmCandidateEdges_snd_eq ord (hσ_eq ▸ hcand)
      (barileMacchiaMatchingOn_subset_bmStep2Edges ord Set.univ hedge).1⟩
  have hcrit_iff : ∀ σ : TaylorCell bmWitnessIdeal,
      IsCriticalCell (barileMacchiaMatching bmWitnessIdeal ord) σ ↔ σ ≠ σ_top ∧ σ ≠ σ_bot := by
    intro σ; rw [isCriticalCell_iff]
    refine ⟨fun h ↦ ⟨(h _ hedge).1, (h _ hedge).2⟩, fun ⟨hnt, hnb⟩ f hf ↦ ?_⟩
    have hf' : f ∈ barileMacchiaMatchingFinset bmWitnessIdeal ord :=
      mem_barileMacchiaMatchingFinset_iff.mpr hf
    rw [hmatch_eq, Finset.mem_singleton] at hf'; rw [hf']; exact ⟨hnt, hnb⟩
  have hHom := (isHomogeneousAcyclicMatching_barileMacchiaMatching
    bmWitnessIdeal ord).isHomogeneousTaylorMatching
  have hcrit2 : criticalCellsOfCard bmWitnessIdeal (barileMacchiaMatching bmWitnessIdeal ord) 2 =
      (Finset.univ.powersetCard 2).erase σ_bot := by
    ext σ; rw [mem_criticalCellsOfCard_iff, hcrit_iff, Finset.mem_erase, Finset.mem_powersetCard]
    refine ⟨fun ⟨hc2, _, hnb⟩ ↦ ⟨hnb, Finset.subset_univ σ, hc2⟩,
      fun ⟨hnb, _, hc2⟩ ↦ ⟨hc2, fun heq ↦ by have hc := heq ▸ hc2; omega, hnb⟩⟩
  have hrk2 : morseRank bmWitnessIdeal (barileMacchiaMatching bmWitnessIdeal ord) 2 = 2 := by
    have her := Finset.card_erase_add_one
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ σ_bot, hbot_card⟩)
    have hc32 : Nat.choose 3 2 = 3 := by decide
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, hcard, hc32] at her
    rw [morseRank_def, hcrit2]; omega
  have hcrit3 : criticalCellsOfCard bmWitnessIdeal (barileMacchiaMatching bmWitnessIdeal ord) 3 =
      ∅ := by
    ext σ; rw [mem_criticalCellsOfCard_iff, hcrit_iff]
    simp only [Finset.notMem_empty, iff_false, not_and]; intro hc3 hne_top _
    refine hne_top (Finset.eq_of_subset_of_card_le (fun z _ ↦ ?_) (by rw [hc3, htop_card]))
    rcases hexh z with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact ⟨⟨ord, hBF⟩, ord, by rw [hmatch_eq, Finset.card_singleton],
    morseRank_zero_of_ne_top bmWitnessIdeal_ne_top hHom,
    by rw [morseRank_one_of_ne_top bmWitnessIdeal_ne_top hHom, hcard],
    hrk2, by rw [morseRank_def, hcrit3, Finset.card_empty]⟩

end BenchmarkWitness

end MvPolynomial
