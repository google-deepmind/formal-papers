module

public import PaperLib.RingTheory.GradedResolution.MonomialResolution.Basic

/-!
# Lyubeznik Matchings, Acyclicity, and Simplicial Critical Complexes

For a multivariate polynomial ring `MvPolynomial V k` in finitely many variables `[Finite V]` over
a nontrivial commutative ring `[CommRing k] [Nontrivial k]`, an ideal
`I : Ideal (MvPolynomial V k)`, and a linear order `ord : LinearOrder (minimalMonomialGenFinset I)`
on the minimal monic monomial generators `𝒢(I)`, this module constructs the Batzies–Welker discrete
Morse matching underlying Lyubeznik's subcomplex resolution and proves its acyclicity and Mermin's
simpliciality theorem:

1. **Descending enumeration and order-filter prefixes**: `MvPolynomial.lyubeznikDescList` and
   `MvPolynomial.lyubeznikPrefix` (`MvPolynomial.lyubeznikPrefix_eq_filter_ge`).
2. **Lyubeznik threshold `v_L(σ)`, minimal divisor `m_L(σ)`, `lcm`-slices, and matching**:
   `MvPolynomial.lyubeznikIndexSet`, `MvPolynomial.lyubeznikV`, `MvPolynomial.lyubeznikVNat`,
   `MvPolynomial.lyubeznikMinGen`, `MvPolynomial.lyubeznikSlice`, `MvPolynomial.lyubeznikMatching`,
   and `MvPolynomial.lyubeznikMatchingFinset`.
3. **Matched-pair invariance, zig-zag strict descent, and homogeneous acyclicity**:
   invariance of `cellLcm`, `lyubeznikPrefix`, `lyubeznikV`, and `lyubeznikMinGen` across matched
   pairs, endpoint characterizations, strict rank-sum and descending lexicographic descent along
   matched zig-zags, and `MvPolynomial.isHomogeneousAcyclicMatching_lyubeznikMatching` (with slice
   acyclicity `MvPolynomial.isHomogeneousAcyclicMatching_lyubeznikSlice`).
4. **Threshold criticality and Mermin's simpliciality theorem**:
   `MvPolynomial.isCriticalCell_lyubeznikMatching_iff`,
   `MvPolynomial.isCriticalCell_lyubeznikMatching_iff_forall_subset`, downward closure
   `MvPolynomial.isCriticalCell_lyubeznikMatching_mono`, criticality of `∅` and singletons, and a
   concrete `Fin 3` over `ℚ` witness on `I = (X 0 * X 1, X 1 * X 2, X 0 * X 2)`.

## Main declarations

- `MvPolynomial.lyubeznikDescList`, `MvPolynomial.lyubeznikPrefix`,
  `MvPolynomial.lyubeznikPrefix_eq_filter_ge`, `MvPolynomial.lyubeznikDescList_zigzag_le_and_lt`
- `MvPolynomial.lyubeznikIndexSet`, `MvPolynomial.lyubeznikV`, `MvPolynomial.lyubeznikVNat`,
  `MvPolynomial.lyubeznikMinGen`
- `MvPolynomial.lyubeznikSlice`, `MvPolynomial.lyubeznikMatching`,
  `MvPolynomial.lyubeznikMatchingFinset`
- `MvPolynomial.isHomogeneousTaylorMatching_lyubeznikMatching`,
  `MvPolynomial.lyubeznikMinGen_lt_of_zigzag`,
  `MvPolynomial.isHomogeneousAcyclicMatching_lyubeznikMatching`,
  `MvPolynomial.isHomogeneousAcyclicMatching_lyubeznikSlice`
- `MvPolynomial.isCriticalCell_lyubeznikMatching_iff`,
  `MvPolynomial.isCriticalCell_lyubeznikMatching_iff_forall_subset`,
  `MvPolynomial.isCriticalCell_lyubeznikMatching_mono`,
  `MvPolynomial.lyubeznikWitnessIdeal_properties`

## References

* Trung Chau, Selvi Kara, Augustine O'Keefe, *The MorseResolutions package for Macaulay2*,
  arXiv:2307.03633 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Descending Cell Enumeration, Prefix Cells, and Rank Potential -/

section DescListAndPrefix
variable {V k : Type*} [CommRing k] [Finite V] {I : Ideal (MvPolynomial V k)}

/-- Strictly descending enumeration `m₁ > m₂ > ⋯ > m_q` of a Taylor cell `σ : TaylorCell I` with
respect to `ord : LinearOrder (minimalMonomialGenFinset I)`. -/
def lyubeznikDescList (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) : List (minimalMonomialGenFinset I) :=
  let _ := ord; σ.sort (· ≥ ·)
/-- Definitional unfolding of `MvPolynomial.lyubeznikDescList`. -/
lemma lyubeznikDescList_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) :
    lyubeznikDescList ord σ = (let _ := ord; σ.sort (· ≥ ·)) := rfl
@[simp, grind =] theorem lyubeznikDescList_empty
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    lyubeznikDescList ord (∅ : TaylorCell I) = [] := by
  let _ := ord; exact Finset.sort_empty (· ≥ ·)
@[simp, grind =] theorem lyubeznikDescList_singleton
    (ord : LinearOrder (minimalMonomialGenFinset I)) (m : minimalMonomialGenFinset I) :
    lyubeznikDescList ord ({m} : TaylorCell I) = [m] := by
  let _ := ord; exact Finset.sort_singleton (· ≥ ·) m
@[simp, grind =] theorem lyubeznikDescList_length
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    (lyubeznikDescList ord σ).length = σ.card := by
  let _ := ord; exact Finset.length_sort (· ≥ ·)
@[simp] theorem lyubeznikDescList_nodup
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    (lyubeznikDescList ord σ).Nodup := by
  let _ := ord; exact Finset.sort_nodup σ (· ≥ ·)
@[simp, grind =] theorem mem_lyubeznikDescList_iff
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I)
    {x : minimalMonomialGenFinset I} :
    x ∈ lyubeznikDescList ord σ ↔ x ∈ σ := by
  let _ := ord; exact Finset.mem_sort (· ≥ ·)
/-- The descending enumeration `lyubeznikDescList ord σ` is pairwise strictly descending with
respect to `ord`. -/
theorem pairwise_lyubeznikDescList (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) :
    List.Pairwise (fun a b ↦ @LT.lt _ ord.toLT b a) (lyubeznikDescList ord σ) := by
  let _ := ord; exact (Finset.sortedGT_sort σ).pairwise
/-- Every indexed entry of `lyubeznikDescList ord σ` belongs to `σ`. -/
theorem getElem_lyubeznikDescList_mem (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {i : ℕ} (hi : i < (lyubeznikDescList ord σ).length) :
    (lyubeznikDescList ord σ)[i] ∈ σ :=
  (mem_lyubeznikDescList_iff ord σ).mp (List.getElem_mem hi)
/-- Earlier entries of `lyubeznikDescList ord σ` strictly dominate later entries under `ord`. -/
theorem getElem_lt_getElem_lyubeznikDescList (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {i j : ℕ}
    (hi : i < (lyubeznikDescList ord σ).length)
    (hj : j < (lyubeznikDescList ord σ).length) (hij : i < j) :
    @LT.lt _ ord.toLT ((lyubeznikDescList ord σ)[j]'hj) ((lyubeznikDescList ord σ)[i]'hi) := by
  let _ := ord; exact (Finset.sortedGT_sort σ).getElem_gt_getElem_of_lt hij
/-- Earlier entries of `lyubeznikDescList ord σ` weakly dominate later entries under `ord`. -/
theorem getElem_le_getElem_lyubeznikDescList (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {i j : ℕ}
    (hi : i < (lyubeznikDescList ord σ).length)
    (hj : j < (lyubeznikDescList ord σ).length) (hij : i ≤ j) :
    @LE.le _ ord.toLE ((lyubeznikDescList ord σ)[j]'hj) ((lyubeznikDescList ord σ)[i]'hi) := by
  let _ := ord; exact (Finset.sortedGT_sort σ).sortedGE.getElem_ge_getElem_of_le hij

/-- Prefix Taylor cell `{m₁, …, m_r}` consisting of the first `r` elements of
`lyubeznikDescList ord σ` (i.e. the `min r σ.card` largest elements of `σ` under `ord`). -/
def lyubeznikPrefix (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (r : ℕ) : TaylorCell I :=
  let _ := ord.toDecidableEq; ((lyubeznikDescList ord σ).take r).toFinset
/-- Definitional unfolding of `MvPolynomial.lyubeznikPrefix`. -/
lemma lyubeznikPrefix_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (r : ℕ) :
    lyubeznikPrefix ord σ r =
      (let _ := ord.toDecidableEq; ((lyubeznikDescList ord σ).take r).toFinset) := rfl
@[simp, grind =] theorem mem_lyubeznikPrefix_iff
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) {r : ℕ}
    {x : minimalMonomialGenFinset I} :
    x ∈ lyubeznikPrefix ord σ r ↔ x ∈ (lyubeznikDescList ord σ).take r := by
  let _ := ord.toDecidableEq; exact List.mem_toFinset
@[simp, grind =] theorem lyubeznikPrefix_zero
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    lyubeznikPrefix ord σ 0 = ∅ := by
  let _ := ord.toDecidableEq; simp [lyubeznikPrefix_def]
/-- When `σ.card ≤ r`, `lyubeznikPrefix ord σ r` equals the entire cell `σ`. -/
theorem lyubeznikPrefix_of_card_le (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {r : ℕ} (hr : σ.card ≤ r) :
    lyubeznikPrefix ord σ r = σ := by
  let _ := ord
  rw [lyubeznikPrefix_def, List.take_of_length_le (by rw [lyubeznikDescList_length]; exact hr),
    lyubeznikDescList_def, Finset.sort_toFinset]
@[simp, grind =] theorem lyubeznikPrefix_card
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    lyubeznikPrefix ord σ σ.card = σ :=
  lyubeznikPrefix_of_card_le ord σ le_rfl
/-- Every prefix cell `lyubeznikPrefix ord σ r` is a subset of `σ`. -/
theorem lyubeznikPrefix_subset (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (r : ℕ) :
    lyubeznikPrefix ord σ r ⊆ σ := fun _ hx ↦
  (mem_lyubeznikDescList_iff ord σ).mp
    (List.mem_of_mem_take ((mem_lyubeznikPrefix_iff ord σ).mp hx))
/-- Prefix cells `lyubeznikPrefix ord σ r` grow monotonically with `r`. -/
theorem lyubeznikPrefix_mono (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    lyubeznikPrefix ord σ r₁ ⊆ lyubeznikPrefix ord σ r₂ := fun _ hx ↦
  (mem_lyubeznikPrefix_iff ord σ).mpr
    ((List.take_sublist_take_left hr).subset ((mem_lyubeznikPrefix_iff ord σ).mp hx))
/-- For `r ≤ σ.card`, `lyubeznikPrefix ord σ r` has cardinality `r`. -/
theorem card_lyubeznikPrefix_of_le (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {r : ℕ} (hr : r ≤ σ.card) :
    (lyubeznikPrefix ord σ r).card = r := by
  let _ := ord.toDecidableEq
  rw [lyubeznikPrefix_def, List.toFinset_card_of_nodup ((lyubeznikDescList_nodup ord σ).take),
    List.length_take, lyubeznikDescList_length, Nat.min_eq_left hr]

/-- **Order-filter characterization of `lyubeznikPrefix`.** For `1 ≤ r ≤ σ.card` and
`x = (lyubeznikDescList ord σ)[r - 1]`, the `r`-prefix `lyubeznikPrefix ord σ r` equals the upper
order-filter `{y ∈ σ | x ≤ y}` under `ord`. -/
theorem lyubeznikPrefix_eq_filter_ge (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ σ.card) :
    lyubeznikPrefix ord σ r =
      @Finset.filter _
        (fun y ↦ @LE.le _ ord.toLE
          ((lyubeznikDescList ord σ)[r - 1]'(by rw [lyubeznikDescList_length]; omega)) y)
        (ord.toDecidableLE _) σ := by
  let _ := ord
  have hlen : r - 1 < (lyubeznikDescList ord σ).length := by
    rw [lyubeznikDescList_length]; omega
  ext y
  rw [mem_lyubeznikPrefix_iff, List.mem_take_iff_getElem, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hi_r, hi_len⟩ := Nat.lt_min.mp hi
    exact ⟨getElem_lyubeznikDescList_mem ord σ hi_len,
      getElem_le_getElem_lyubeznikDescList ord σ hi_len hlen (by omega)⟩
  · rintro ⟨hy, hxy⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((mem_lyubeznikDescList_iff ord σ).mpr hy)
    refine ⟨i, Nat.lt_min.mpr ⟨?_, hi⟩, rfl⟩
    by_contra hnot
    exact not_lt_of_ge hxy (getElem_lt_getElem_lyubeznikDescList ord σ hlen hi (by omega))

private lemma filter_ge_info (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {z : minimalMonomialGenFinset I} (hz : z ∈ σ) :
    let r := (@Finset.filter _ (fun y ↦ @LE.le _ ord.toLE z y) (ord.toDecidableLE z) σ).card
    1 ≤ r ∧ r ≤ σ.card ∧
      ∃ hr : r - 1 < (lyubeznikDescList ord σ).length,
        (lyubeznikDescList ord σ)[r - 1]'hr = z ∧
          lyubeznikPrefix ord σ r =
            @Finset.filter _ (fun y ↦ @LE.le _ ord.toLE z y) (ord.toDecidableLE z) σ := by
  let _ := ord
  obtain ⟨i, hi, hzi⟩ := List.mem_iff_getElem.mp ((mem_lyubeznikDescList_iff ord σ).mpr hz)
  have hi_card : i < σ.card := by rwa [← lyubeznikDescList_length ord σ]
  have hpref : lyubeznikPrefix ord σ (i + 1) = σ.filter (fun y ↦ z ≤ y) := by
    simpa only [Nat.add_sub_cancel, hzi] using
      lyubeznikPrefix_eq_filter_ge ord σ (Nat.le_add_left 1 i) (by omega)
  have hcard : (σ.filter (fun y ↦ z ≤ y)).card = i + 1 := by
    rw [← hpref, card_lyubeznikPrefix_of_le ord σ (by omega)]
  refine ⟨by omega, by omega, by rw [lyubeznikDescList_length]; omega, ?_, ?_⟩
  · simpa only [hcard, Nat.add_sub_cancel] using hzi
  · simpa only [hcard] using hpref

/-- **Entrywise descending lexicographic descent along bottom-to-bottom zig-zags.** Replacing
`w ∈ σ` with `u < w` (`u ∉ σ`) produces a cell `σ' = insert u (σ.erase w)` of equal cardinality
whose descending enumeration is entrywise `≤` that of `σ` under `ord`, with strict inequality at
the index of `w`. -/
theorem lyubeznikDescList_zigzag_le_and_lt (ord : LinearOrder (minimalMonomialGenFinset I))
    [DecidableEq (minimalMonomialGenFinset I)]
    {σ : TaylorCell I} {u w : minimalMonomialGenFinset I}
    (hu_not : u ∉ σ) (hw_mem : w ∈ σ) (huw : @LT.lt _ ord.toLT u w) :
    let σ' := insert u (σ.erase w)
    σ'.card = σ.card ∧
      (∀ (j : ℕ) (hj : j < (lyubeznikDescList ord σ).length)
        (hj' : j < (lyubeznikDescList ord σ').length),
        @LE.le _ ord.toLE ((lyubeznikDescList ord σ')[j]'hj')
          ((lyubeznikDescList ord σ)[j]'hj)) ∧
      ∃ (r : ℕ) (hr : r < (lyubeznikDescList ord σ).length)
        (hr' : r < (lyubeznikDescList ord σ').length),
        (lyubeznikDescList ord σ)[r]'hr = w ∧
          @LT.lt _ ord.toLT ((lyubeznikDescList ord σ')[r]'hr')
            ((lyubeznikDescList ord σ)[r]'hr) := by
  let _ := ord
  let σ' : TaylorCell I := insert u (σ.erase w)
  have hu_not_er : u ∉ σ.erase w := fun hu_er ↦ hu_not (Finset.mem_of_mem_erase hu_er)
  have hcard : σ'.card = σ.card :=
    (Finset.card_insert_of_notMem hu_not_er).trans (Finset.card_erase_add_one hw_mem)
  have hdom : ∀ (j : ℕ) (hj : j < (lyubeznikDescList ord σ).length)
      (hj' : j < (lyubeznikDescList ord σ').length),
      (lyubeznikDescList ord σ')[j]'hj' ≤ (lyubeznikDescList ord σ)[j]'hj := by
    intro j hj hj'
    let a := (lyubeznikDescList ord σ)[j]'hj
    let b := (lyubeznikDescList ord σ')[j]'hj'
    by_contra hnot
    have hab : a < b := lt_of_not_ge hnot
    have hj_card : j + 1 ≤ σ.card := by rw [← lyubeznikDescList_length ord σ]; omega
    have hj'_card : j + 1 ≤ σ'.card := hcard ▸ hj_card
    have hcard_a : (σ.filter (fun y ↦ a ≤ y)).card = j + 1 := by
      have hp : lyubeznikPrefix ord σ (j + 1) = σ.filter (fun y ↦ a ≤ y) := by
        simpa only [Nat.add_sub_cancel] using
          lyubeznikPrefix_eq_filter_ge ord σ (Nat.le_add_left 1 j) hj_card
      rw [← hp, card_lyubeznikPrefix_of_le ord σ hj_card]
    have hcard_b : (σ'.filter (fun y ↦ b ≤ y)).card = j + 1 := by
      have hp : lyubeznikPrefix ord σ' (j + 1) = σ'.filter (fun y ↦ b ≤ y) := by
        simpa only [Nat.add_sub_cancel] using
          lyubeznikPrefix_eq_filter_ge ord σ' (Nat.le_add_left 1 j) hj'_card
      rw [← hp, card_lyubeznikPrefix_of_le ord σ' hj'_card]
    have ha_mem : a ∈ σ.filter (fun y ↦ a ≤ y) :=
      Finset.mem_filter.mpr ⟨getElem_lyubeznikDescList_mem ord σ hj, le_rfl⟩
    have her_a : ((σ.filter (fun y ↦ a ≤ y)).erase a).card + 1 = j + 1 :=
      (Finset.card_erase_add_one ha_mem).trans hcard_a
    by_cases hub : u < b
    · have hsub : σ'.filter (fun y ↦ b ≤ y) ⊆ (σ.filter (fun y ↦ a ≤ y)).erase a := fun y hy ↦ by
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hy
        rcases hy.1 with rfl | ⟨_, hy_σ⟩
        · exact False.elim (not_lt_of_ge hy.2 hub)
        · exact Finset.mem_erase.mpr ⟨ne_of_gt (lt_of_lt_of_le hab hy.2),
            Finset.mem_filter.mpr ⟨hy_σ, le_of_lt (lt_of_lt_of_le hab hy.2)⟩⟩
      have hle := Finset.card_le_card hsub; rw [hcard_b] at hle; omega
    · have haw : a < w := lt_of_lt_of_le hab (le_trans (le_of_not_gt hub) (le_of_lt huw))
      have hw_er_a : w ∈ (σ.filter (fun y ↦ a ≤ y)).erase a :=
        Finset.mem_erase.mpr ⟨(ne_of_lt haw).symm, Finset.mem_filter.mpr ⟨hw_mem, le_of_lt haw⟩⟩
      have hsub : σ'.filter (fun y ↦ b ≤ y) ⊆
          insert u (((σ.filter (fun y ↦ a ≤ y)).erase a).erase w) := fun y hy ↦ by
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hy
        rcases hy.1 with rfl | ⟨hyw, hy_σ⟩
        · exact Finset.mem_insert_self y _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyw, Finset.mem_erase.mpr
            ⟨ne_of_gt (lt_of_lt_of_le hab hy.2),
              Finset.mem_filter.mpr ⟨hy_σ, le_of_lt (lt_of_lt_of_le hab hy.2)⟩⟩⟩)
      have hle1 := Finset.card_le_card hsub
      have hle2 := Finset.card_insert_le u (((σ.filter (fun y ↦ a ≤ y)).erase a).erase w)
      have her_w := Finset.card_erase_add_one hw_er_a
      rw [hcard_b] at hle1; omega
  refine ⟨hcard, hdom, ?_⟩
  obtain ⟨r, hr, hwr⟩ := List.mem_iff_getElem.mp ((mem_lyubeznikDescList_iff ord σ).mpr hw_mem)
  have hr' : r < (lyubeznikDescList ord σ').length := by
    rw [lyubeznikDescList_length, hcard, ← lyubeznikDescList_length ord σ]; exact hr
  refine ⟨r, hr, hr', hwr, lt_of_le_of_ne (hdom r hr hr') fun heq ↦ ?_⟩
  have hw_in_σ' : w ∈ σ' := hwr ▸ heq ▸ getElem_lyubeznikDescList_mem ord σ' hr'
  rcases Finset.mem_insert.mp hw_in_σ' with hwu | hw_er
  exacts [(ne_of_lt huw) hwu.symm, (Finset.mem_erase.mp hw_er).1 rfl]

/-- Rank-sum potential `Φ(η) = ∑ m ∈ η, #{y ∈ 𝒢(I) | y < m}` strictly decreasing along every
bottom-to-bottom zig-zag of `lyubeznikMatching I ord`. -/
noncomputable def lyubeznikRankSum (ord : LinearOrder (minimalMonomialGenFinset I))
    (η : TaylorCell I) : ℕ :=
  ∑ m ∈ η, (@Finset.filter _ (fun y ↦ @LT.lt _ ord.toLT y m)
    (fun y ↦ ord.toDecidableLT y m) Finset.univ).card
/-- Definitional unfolding of `MvPolynomial.lyubeznikRankSum`. -/
lemma lyubeznikRankSum_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (η : TaylorCell I) :
    lyubeznikRankSum ord η =
      ∑ m ∈ η, (@Finset.filter _ (fun y ↦ @LT.lt _ ord.toLT y m)
        (fun y ↦ ord.toDecidableLT y m) Finset.univ).card := rfl

end DescListAndPrefix

/-! ### 2. Lyubeznik Threshold, Minimal Divisor, Slices, and Matching -/

section ThresholdAndMatching
variable {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]

section CellOperations
variable {I : Ideal (MvPolynomial V k)}

/-- Set of prefix indices `r ∈ [1, σ.card]` for which some generator strictly smaller than the
`r`-th entry of `lyubeznikDescList ord σ` under `ord` divides `cellLcm (lyubeznikPrefix ord σ r)`.
-/
noncomputable def lyubeznikIndexSet (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) : Finset ℕ :=
  @Finset.filter ℕ
    (fun r ↦ ∃ (hr : r - 1 < (lyubeznikDescList ord σ).length) (m : minimalMonomialGenFinset I),
      @LT.lt _ ord.toLT m ((lyubeznikDescList ord σ)[r - 1]'hr) ∧
        (m : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ r))
    (Classical.decPred _) (Finset.Icc 1 σ.card)
/-- Definitional unfolding of `MvPolynomial.lyubeznikIndexSet`. -/
lemma lyubeznikIndexSet_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) :
    lyubeznikIndexSet ord σ =
      @Finset.filter ℕ
        (fun r ↦ ∃ (hr : r - 1 < (lyubeznikDescList ord σ).length)
          (m : minimalMonomialGenFinset I),
            @LT.lt _ ord.toLT m ((lyubeznikDescList ord σ)[r - 1]'hr) ∧
              (m : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ r))
        (Classical.decPred _) (Finset.Icc 1 σ.card) := rfl

@[simp, grind =] theorem mem_lyubeznikIndexSet_iff
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) {r : ℕ} :
    r ∈ lyubeznikIndexSet ord σ ↔
      (1 ≤ r ∧ r ≤ σ.card) ∧
        ∃ (hr : r - 1 < (lyubeznikDescList ord σ).length) (m : minimalMonomialGenFinset I),
          @LT.lt _ ord.toLT m ((lyubeznikDescList ord σ)[r - 1]'hr) ∧
            (m : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ r) := by
  rw [lyubeznikIndexSet_def, @Finset.mem_filter ℕ _ (Classical.decPred _), Finset.mem_Icc]

/-- Order-filter reformulation of membership in `lyubeznikIndexSet ord σ`, completely free of list
indexing. -/
theorem mem_lyubeznikIndexSet_iff_exists_mem (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {r : ℕ} :
    r ∈ lyubeznikIndexSet ord σ ↔
      ∃ z ∈ σ,
        (@Finset.filter _ (fun y ↦ @LE.le _ ord.toLE z y) (ord.toDecidableLE z) σ).card = r ∧
          ∃ m : minimalMonomialGenFinset I,
            @LT.lt _ ord.toLT m z ∧
              (m : MvPolynomial V k) ∣
                cellLcm (@Finset.filter _ (fun y ↦ @LE.le _ ord.toLE z y)
                  (ord.toDecidableLE z) σ) := by
  let _ := ord
  rw [mem_lyubeznikIndexSet_iff]
  constructor
  · rintro ⟨⟨hr1, hr2⟩, hr_len, m, hm_lt, hm_dvd⟩
    let z := (lyubeznikDescList ord σ)[r - 1]'hr_len
    have hpref : lyubeznikPrefix ord σ r = σ.filter (fun y ↦ z ≤ y) :=
      lyubeznikPrefix_eq_filter_ge ord σ hr1 hr2
    refine ⟨z, getElem_lyubeznikDescList_mem ord σ hr_len, ?_, m, hm_lt, hpref ▸ hm_dvd⟩
    rw [← hpref, card_lyubeznikPrefix_of_le ord σ hr2]
  · rintro ⟨z, hz, rfl, m, hm_lt, hm_dvd⟩
    obtain ⟨hr1, hr2, hr_len, hget, hpref⟩ := filter_ge_info ord σ hz
    exact ⟨⟨hr1, hr2⟩, hr_len, m, hget.symm ▸ hm_lt, hpref.symm ▸ hm_dvd⟩

@[simp, grind =] theorem lyubeznikIndexSet_empty
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    lyubeznikIndexSet ord (∅ : TaylorCell I) = ∅ := by ext r; simp
@[simp, grind =] theorem lyubeznikIndexSet_singleton
    (ord : LinearOrder (minimalMonomialGenFinset I)) (m : minimalMonomialGenFinset I) :
    lyubeznikIndexSet ord ({m} : TaylorCell I) = ∅ := by
  let _ := ord
  ext r; rw [mem_lyubeznikIndexSet_iff_exists_mem]
  simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
  rintro z hz - m' hm'_lt hm'_dvd
  rw [Finset.mem_singleton] at hz; subst hz
  have hsub : ({z} : TaylorCell I).filter (fun y ↦ z ≤ y) ⊆ {z} := Finset.filter_subset _ _
  have hdvd : (m' : MvPolynomial V k) ∣ (z : MvPolynomial V k) := by
    rw [← cellLcm_singleton z]
    exact hm'_dvd.trans (cellLcm_dvd_cellLcm_iff.mpr (cellLcmExp_mono hsub))
  exact ne_of_lt hm'_lt (coe_dvd_coe_iff.mp hdvd)

/-- Lyubeznik threshold `v_L(σ) ∈ WithBot ℕ` of a Taylor cell `σ`, defined as the supremum of
`lyubeznikIndexSet ord σ` in `WithBot ℕ` (`⊥` when empty). -/
noncomputable def lyubeznikV (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) : WithBot ℕ :=
  (lyubeznikIndexSet ord σ).sup fun r : ℕ ↦ (r : WithBot ℕ)
/-- Definitional unfolding of `MvPolynomial.lyubeznikV`. -/
lemma lyubeznikV_def (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    lyubeznikV ord σ = (lyubeznikIndexSet ord σ).sup fun r : ℕ ↦ (r : WithBot ℕ) := rfl
@[simp, grind =] theorem lyubeznikV_eq_bot_iff
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    lyubeznikV ord σ = ⊥ ↔ lyubeznikIndexSet ord σ = ∅ := by
  rw [lyubeznikV_def, Finset.sup_eq_bot_iff, Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h r hr ↦ WithBot.coe_ne_bot (h r hr), fun h r hr ↦ False.elim (h r hr)⟩
/-- `lyubeznikV ord σ ≠ ⊥` holds if and only if `lyubeznikIndexSet ord σ` is nonempty. -/
theorem lyubeznikV_ne_bot_iff (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) :
    lyubeznikV ord σ ≠ ⊥ ↔ (lyubeznikIndexSet ord σ).Nonempty := by
  rw [Ne, lyubeznikV_eq_bot_iff, ← Finset.ne_empty_iff_nonempty]

/-- **Order-filter characterization of `lyubeznikV ord σ = ⊥`.** The Lyubeznik threshold vanishes
(`= ⊥`) if and only if for every `x ∈ σ`, no generator strictly smaller than `x` under `ord`
divides `cellLcm {y ∈ σ | x ≤ y}`. -/
theorem lyubeznikV_eq_bot_iff_forall (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) :
    lyubeznikV ord σ = ⊥ ↔
      ∀ x ∈ σ, ∀ m : minimalMonomialGenFinset I,
        @LT.lt _ ord.toLT m x →
          ¬ ((m : MvPolynomial V k) ∣
            cellLcm (@Finset.filter _ (fun y ↦ @LE.le _ ord.toLE x y)
              (ord.toDecidableLE x) σ)) := by
  rw [lyubeznikV_eq_bot_iff, Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun hall x hx m hm hdvd ↦
      hall _ ((mem_lyubeznikIndexSet_iff_exists_mem ord σ).mpr ⟨x, hx, rfl, m, hm, hdvd⟩),
    fun hall _ hr ↦
      let ⟨x, hx, _, m, hm, hdvd⟩ := (mem_lyubeznikIndexSet_iff_exists_mem ord σ).mp hr
      hall x hx m hm hdvd⟩
/-- The empty Taylor cell has `lyubeznikV ord ∅ = ⊥`. -/
theorem lyubeznikV_empty (ord : LinearOrder (minimalMonomialGenFinset I)) :
    lyubeznikV ord (∅ : TaylorCell I) = ⊥ :=
  (lyubeznikV_eq_bot_iff ord ∅).mpr (lyubeznikIndexSet_empty ord)
/-- Every singleton Taylor cell `{m}` has `lyubeznikV ord {m} = ⊥`. -/
theorem lyubeznikV_singleton (ord : LinearOrder (minimalMonomialGenFinset I))
    (m : minimalMonomialGenFinset I) :
    lyubeznikV ord ({m} : TaylorCell I) = ⊥ :=
  (lyubeznikV_eq_bot_iff ord {m}).mpr (lyubeznikIndexSet_singleton ord m)

/-- Natural-number value `(lyubeznikIndexSet ord σ).sup id` of the Lyubeznik threshold (`0` when
`lyubeznikV ord σ = ⊥`, and the maximum element of `lyubeznikIndexSet ord σ` otherwise). -/
noncomputable def lyubeznikVNat (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) : ℕ :=
  (lyubeznikIndexSet ord σ).sup id
/-- Definitional unfolding of `MvPolynomial.lyubeznikVNat`. -/
lemma lyubeznikVNat_def (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    lyubeznikVNat ord σ = (lyubeznikIndexSet ord σ).sup id := rfl
/-- Every index in `lyubeznikIndexSet ord σ` is bounded above by `lyubeznikVNat ord σ`. -/
theorem le_lyubeznikVNat_of_mem (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} {r : ℕ} (hr : r ∈ lyubeznikIndexSet ord σ) :
    r ≤ lyubeznikVNat ord σ := Finset.le_sup (f := id) hr
/-- When `lyubeznikV ord σ ≠ ⊥`, `lyubeznikVNat ord σ` belongs to `lyubeznikIndexSet ord σ`. -/
theorem lyubeznikVNat_mem_lyubeznikIndexSet (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) :
    lyubeznikVNat ord σ ∈ lyubeznikIndexSet ord σ := by
  have hne : (lyubeznikIndexSet ord σ).Nonempty := (lyubeznikV_ne_bot_iff ord σ).mp h
  have heq : lyubeznikVNat ord σ = (lyubeznikIndexSet ord σ).max' hne :=
    le_antisymm (Finset.sup_le fun r hr ↦ (lyubeznikIndexSet ord σ).le_max' r hr)
      (Finset.le_sup (f := id) ((lyubeznikIndexSet ord σ).max'_mem hne))
  exact heq ▸ (lyubeznikIndexSet ord σ).max'_mem hne
/-- When `lyubeznikV ord σ ≠ ⊥`, `lyubeznikV ord σ` equals `(lyubeznikVNat ord σ : WithBot ℕ)`. -/
theorem lyubeznikV_eq_coe_lyubeznikVNat (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) :
    lyubeznikV ord σ = (lyubeznikVNat ord σ : WithBot ℕ) :=
  le_antisymm
    (Finset.sup_le fun _ hr ↦ WithBot.coe_le_coe.mpr (le_lyubeznikVNat_of_mem ord hr))
    (Finset.le_sup (f := fun r : ℕ ↦ (r : WithBot ℕ))
      (lyubeznikVNat_mem_lyubeznikIndexSet ord σ h))

/-- Maximum-element characterization of `lyubeznikV ord σ = (v : WithBot ℕ)`. -/
theorem lyubeznikV_eq_coe_iff (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) {v : ℕ} :
    lyubeznikV ord σ = (v : WithBot ℕ) ↔
      v ∈ lyubeznikIndexSet ord σ ∧ ∀ r ∈ lyubeznikIndexSet ord σ, r ≤ v := by
  constructor
  · intro hv
    have hne : lyubeznikV ord σ ≠ ⊥ := hv ▸ WithBot.coe_ne_bot
    have hveq : lyubeznikVNat ord σ = v :=
      WithBot.coe_inj.mp ((lyubeznikV_eq_coe_lyubeznikVNat ord σ hne).symm.trans hv)
    exact ⟨hveq ▸ lyubeznikVNat_mem_lyubeznikIndexSet ord σ hne,
      fun r hr ↦ hveq ▸ le_lyubeznikVNat_of_mem ord hr⟩
  · rintro ⟨hv, hle⟩
    exact le_antisymm
      (Finset.sup_le fun r hr ↦ WithBot.coe_le_coe.mpr (hle r hr))
      (Finset.le_sup (f := fun r : ℕ ↦ (r : WithBot ℕ)) hv)
/-- Extract `lyubeznikVNat ord σ = v` from `lyubeznikV ord σ = (v : WithBot ℕ)`. -/
theorem lyubeznikVNat_eq_of_lyubeznikV_eq_coe (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} {v : ℕ} (hv : lyubeznikV ord σ = (v : WithBot ℕ)) :
    lyubeznikVNat ord σ = v :=
  WithBot.coe_inj.mp
    ((lyubeznikV_eq_coe_lyubeznikVNat ord σ (hv ▸ WithBot.coe_ne_bot)).symm.trans hv)
/-- When `lyubeznikV ord σ ≠ ⊥`, `1 ≤ lyubeznikVNat ord σ`. -/
theorem one_le_lyubeznikVNat (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) :
    1 ≤ lyubeznikVNat ord σ :=
  ((mem_lyubeznikIndexSet_iff ord σ).mp (lyubeznikVNat_mem_lyubeznikIndexSet ord σ h)).1.1
/-- When `lyubeznikV ord σ ≠ ⊥`, `lyubeznikVNat ord σ ≤ σ.card`. -/
theorem lyubeznikVNat_le_card (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) :
    lyubeznikVNat ord σ ≤ σ.card :=
  ((mem_lyubeznikIndexSet_iff ord σ).mp (lyubeznikVNat_mem_lyubeznikIndexSet ord σ h)).1.2

/-- Minimal Lyubeznik divisor `m_L(σ) ∈ 𝒢(I)` for a cell `σ` with `lyubeznikV ord σ ≠ ⊥`, defined
as the `ord`-minimum generator dividing `cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ))`. -/
noncomputable def lyubeznikMinGen (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) : minimalMonomialGenFinset I :=
  @Finset.min' (minimalMonomialGenFinset I) ord
    (@Finset.filter (minimalMonomialGenFinset I)
      (fun m ↦ (m : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ)))
      (Classical.decPred _) Finset.univ)
    (by
      classical
      obtain ⟨-, _, m, -, hm⟩ :=
        (mem_lyubeznikIndexSet_iff ord σ).mp (lyubeznikVNat_mem_lyubeznikIndexSet ord σ h)
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩)
/-- Definitional unfolding of `MvPolynomial.lyubeznikMinGen`. -/
lemma lyubeznikMinGen_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) :
    lyubeznikMinGen ord σ h =
      @Finset.min' (minimalMonomialGenFinset I) ord
        (@Finset.filter (minimalMonomialGenFinset I)
          (fun m ↦ (m : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ)))
          (Classical.decPred _) Finset.univ)
        (by
          classical
          obtain ⟨-, _, m, -, hm⟩ :=
            (mem_lyubeznikIndexSet_iff ord σ).mp (lyubeznikVNat_mem_lyubeznikIndexSet ord σ h)
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩) := rfl

/-- `lyubeznikMinGen ord σ h` divides the threshold prefix LCM
`cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ))`. -/
theorem lyubeznikMinGen_dvd_prefix (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) :
    (lyubeznikMinGen ord σ h : MvPolynomial V k) ∣
      cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ)) := by
  classical
  let s := @Finset.filter (minimalMonomialGenFinset I)
    (fun m ↦ (m : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ)))
    (Classical.decPred _) Finset.univ
  have hs : s.Nonempty := by
    obtain ⟨-, _, m, -, hm⟩ :=
      (mem_lyubeznikIndexSet_iff ord σ).mp (lyubeznikVNat_mem_lyubeznikIndexSet ord σ h)
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
  change (@Finset.min' (minimalMonomialGenFinset I) ord s hs : MvPolynomial V k) ∣ _
  exact (Finset.mem_filter.mp (@Finset.min'_mem (minimalMonomialGenFinset I) ord s hs)).2
/-- `lyubeznikMinGen ord σ h` divides `cellLcm σ`. -/
theorem lyubeznikMinGen_dvd_cellLcm (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) :
    (lyubeznikMinGen ord σ h : MvPolynomial V k) ∣ cellLcm σ :=
  (lyubeznikMinGen_dvd_prefix ord σ h).trans
    (cellLcm_dvd_cellLcm_iff.mpr
      (cellLcmExp_mono (lyubeznikPrefix_subset ord σ (lyubeznikVNat ord σ))))
/-- `lyubeznikMinGen ord σ h` is minimal under `ord` among all minimal generators dividing
`cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ))`. -/
theorem lyubeznikMinGen_le_of_dvd_prefix (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) {m : minimalMonomialGenFinset I}
    (hm : (m : MvPolynomial V k) ∣ cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ))) :
    @LE.le _ ord.toLE (lyubeznikMinGen ord σ h) m := by
  classical
  rw [lyubeznikMinGen_def]
  exact @Finset.min'_le (minimalMonomialGenFinset I) ord _ m
    (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
/-- `lyubeznikMinGen ord σ h` is strictly smaller under `ord` than the threshold element
`(lyubeznikDescList ord σ)[lyubeznikVNat ord σ - 1]`. -/
theorem lyubeznikMinGen_lt_getElem (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) :
    @LT.lt _ ord.toLT (lyubeznikMinGen ord σ h)
      ((lyubeznikDescList ord σ)[lyubeznikVNat ord σ - 1]'(by
        rw [lyubeznikDescList_length]
        have h1 := one_le_lyubeznikVNat ord σ h
        have h2 := lyubeznikVNat_le_card ord σ h
        omega)) := by
  let _ := ord
  obtain ⟨-, _, m, hm_lt, hm_dvd⟩ :=
    (mem_lyubeznikIndexSet_iff ord σ).mp (lyubeznikVNat_mem_lyubeznikIndexSet ord σ h)
  exact lt_of_le_of_lt (lyubeznikMinGen_le_of_dvd_prefix ord σ h hm_dvd) hm_lt
/-- `lyubeznikMinGen ord σ h` never belongs to `lyubeznikPrefix ord σ (lyubeznikVNat ord σ)`. -/
theorem lyubeznikMinGen_notMem_prefix (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥) :
    lyubeznikMinGen ord σ h ∉ lyubeznikPrefix ord σ (lyubeznikVNat ord σ) := by
  let _ := ord
  rw [lyubeznikPrefix_eq_filter_ge ord σ (one_le_lyubeznikVNat ord σ h)
    (lyubeznikVNat_le_card ord σ h), Finset.mem_filter]
  exact fun ⟨_, hle⟩ ↦ not_lt_of_ge hle (lyubeznikMinGen_lt_getElem ord σ h)

end CellOperations

/-- Slice `A_p` of the Lyubeznik matching at `cellLcm σ = p`, consisting of all pairs
`(insert (lyubeznikMinGen ord σ h) σ, σ.erase (lyubeznikMinGen ord σ h))` for cells `σ` with
`lyubeznikV ord σ ≠ ⊥` and `cellLcm σ = p`. -/
def lyubeznikSlice (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (p : MvPolynomial V k) :
    Set (TaylorCell I × TaylorCell I) :=
  {e | ∃ (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥),
    cellLcm σ = p ∧
      (let _ := ord.toDecidableEq
       e = (insert (lyubeznikMinGen ord σ h) σ, σ.erase (lyubeznikMinGen ord σ h)))}
/-- Definitional unfolding of `MvPolynomial.lyubeznikSlice`. -/
lemma lyubeznikSlice_def (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (p : MvPolynomial V k) :
    lyubeznikSlice I ord p =
      {e | ∃ (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥),
        cellLcm σ = p ∧
          (let _ := ord.toDecidableEq
           e = (insert (lyubeznikMinGen ord σ h) σ, σ.erase (lyubeznikMinGen ord σ h)))} := rfl
@[simp, grind =] theorem mem_lyubeznikSlice_iff {I : Ideal (MvPolynomial V k)}
    {ord : LinearOrder (minimalMonomialGenFinset I)} {p : MvPolynomial V k}
    {e : TaylorCell I × TaylorCell I} :
    e ∈ lyubeznikSlice I ord p ↔
      ∃ (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥),
        cellLcm σ = p ∧
          (let _ := ord.toDecidableEq
           e = (insert (lyubeznikMinGen ord σ h) σ, σ.erase (lyubeznikMinGen ord σ h))) := .rfl

/-- Full Lyubeznik matching `A = ⋃ p, lyubeznikSlice I ord p` on `taylorDigraph I` determined by
`ord : LinearOrder (minimalMonomialGenFinset I)`. -/
def lyubeznikMatching (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    Set (TaylorCell I × TaylorCell I) :=
  ⋃ p : MvPolynomial V k, lyubeznikSlice I ord p
/-- Definitional unfolding of `MvPolynomial.lyubeznikMatching`. -/
lemma lyubeznikMatching_def (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    lyubeznikMatching I ord = ⋃ p : MvPolynomial V k, lyubeznikSlice I ord p := rfl
/-- Membership characterization for `lyubeznikMatching I ord`. -/
@[grind =] theorem mem_lyubeznikMatching_iff {I : Ideal (MvPolynomial V k)}
    {ord : LinearOrder (minimalMonomialGenFinset I)} {e : TaylorCell I × TaylorCell I} :
    e ∈ lyubeznikMatching I ord ↔
      ∃ (σ : TaylorCell I) (h : lyubeznikV ord σ ≠ ⊥),
        let _ := ord.toDecidableEq
        e = (insert (lyubeznikMinGen ord σ h) σ, σ.erase (lyubeznikMinGen ord σ h)) := by
  rw [lyubeznikMatching_def, Set.mem_iUnion]
  exact ⟨fun ⟨_, σ, h, _, he⟩ ↦ ⟨σ, h, he⟩, fun ⟨σ, h, he⟩ ↦ ⟨cellLcm σ, σ, h, rfl, he⟩⟩
/-- Every `lcm`-slice `lyubeznikSlice I ord p` is contained in `lyubeznikMatching I ord`. -/
theorem lyubeznikSlice_subset_lyubeznikMatching (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) (p : MvPolynomial V k) :
    lyubeznikSlice I ord p ⊆ lyubeznikMatching I ord :=
  Set.subset_iUnion (lyubeznikSlice I ord) p

/-- Finite set `lyubeznikMatchingFinset I ord` of matched pairs in `lyubeznikMatching I ord`. -/
noncomputable def lyubeznikMatchingFinset (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    Finset (TaylorCell I × TaylorCell I) :=
  @Finset.filter (TaylorCell I × TaylorCell I) (· ∈ lyubeznikMatching I ord)
    (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `MvPolynomial.lyubeznikMatchingFinset`. -/
lemma lyubeznikMatchingFinset_def (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    lyubeznikMatchingFinset I ord =
      @Finset.filter (TaylorCell I × TaylorCell I) (· ∈ lyubeznikMatching I ord)
        (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_lyubeznikMatchingFinset_iff {I : Ideal (MvPolynomial V k)}
    {ord : LinearOrder (minimalMonomialGenFinset I)} {e : TaylorCell I × TaylorCell I} :
    e ∈ lyubeznikMatchingFinset I ord ↔ e ∈ lyubeznikMatching I ord := by
  classical
  rw [lyubeznikMatchingFinset_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ e)
@[simp, grind =] theorem coe_lyubeznikMatchingFinset (I : Ideal (MvPolynomial V k))
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    (↑(lyubeznikMatchingFinset I ord) : Set (TaylorCell I × TaylorCell I)) =
      lyubeznikMatching I ord := by
  ext e; exact mem_lyubeznikMatchingFinset_iff

end ThresholdAndMatching

/-! ### 3. Matched-Pair Invariance, Zig-Zag Descent, and Acyclicity -/

section InvarianceAndAcyclicity
variable {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
variable {I : Ideal (MvPolynomial V k)}

private noncomputable abbrev lyubeznikPivot (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥) : minimalMonomialGenFinset I :=
  (lyubeznikDescList ord σ)[lyubeznikVNat ord σ - 1]'(by
    rw [lyubeznikDescList_length]
    have h1 := one_le_lyubeznikVNat ord σ h; have h2 := lyubeznikVNat_le_card ord σ h; omega)

private lemma v_lt_card_filter_of_lt_getElem (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥) {z : minimalMonomialGenFinset I}
    (hz : z ∈ σ) (hlt : @LT.lt _ ord.toLT z (lyubeznikPivot ord h)) :
    lyubeznikVNat ord σ <
      (@Finset.filter _ (fun w ↦ @LE.le _ ord.toLE z w) (ord.toDecidableLE z) σ).card := by
  let _ := ord
  have hv1 := one_le_lyubeznikVNat ord σ h; have hv2 := lyubeznikVNat_le_card ord σ h
  have hpref : lyubeznikPrefix ord σ (lyubeznikVNat ord σ) =
      σ.filter (fun w ↦ lyubeznikPivot ord h ≤ w) := lyubeznikPrefix_eq_filter_ge ord σ hv1 hv2
  have hv_card : (σ.filter (fun w ↦ lyubeznikPivot ord h ≤ w)).card = lyubeznikVNat ord σ := by
    rw [← hpref, card_lyubeznikPrefix_of_le ord σ hv2]
  have hssub : σ.filter (fun w ↦ lyubeznikPivot ord h ≤ w) ⊂ σ.filter (fun w ↦ z ≤ w) :=
    Finset.ssubset_iff_of_subset (fun w hw ↦ by
      rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans (le_of_lt hlt) hw.2⟩) |>.mpr
      ⟨z, Finset.mem_filter.mpr ⟨hz, le_rfl⟩,
        fun hzxv ↦ not_lt_of_ge (Finset.mem_filter.mp hzxv).2 hlt⟩
  exact hv_card ▸ Finset.card_lt_card hssub

/-- **Gap property below the threshold element.** If `lyubeznikV ord σ ≠ ⊥` and `y ∈ σ` is strictly
smaller under `ord` than `(lyubeznikDescList ord σ)[lyubeznikVNat ord σ - 1]`, then
`y ≤ lyubeznikMinGen ord σ h` under `ord`. -/
theorem le_lyubeznikMinGen_of_lt_getElem (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥) {y : minimalMonomialGenFinset I}
    (hy : y ∈ σ)
    (hlt : @LT.lt _ ord.toLT y
      ((lyubeznikDescList ord σ)[lyubeznikVNat ord σ - 1]'(by
        rw [lyubeznikDescList_length]
        have h1 := one_le_lyubeznikVNat ord σ h
        have h2 := lyubeznikVNat_le_card ord σ h
        omega))) :
    @LE.le _ ord.toLE y (lyubeznikMinGen ord σ h) := by
  let _ := ord
  by_contra hnot
  have hpref := lyubeznikPrefix_eq_filter_ge ord σ (one_le_lyubeznikVNat ord σ h)
    (lyubeznikVNat_le_card ord σ h)
  have hdvd : (lyubeznikMinGen ord σ h : MvPolynomial V k) ∣
      cellLcm (σ.filter (fun w ↦ y ≤ w)) := by
    have hdvd₀ := lyubeznikMinGen_dvd_prefix ord σ h; rw [hpref] at hdvd₀
    exact hdvd₀.trans (cellLcm_dvd_cellLcm_iff.mpr (cellLcmExp_mono fun w hw ↦ by
      rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans (le_of_lt hlt) hw.2⟩))
  have hle := le_lyubeznikVNat_of_mem ord ((mem_lyubeznikIndexSet_iff_exists_mem ord σ).mpr
    ⟨y, hy, rfl, lyubeznikMinGen ord σ h, lt_of_not_ge hnot, hdvd⟩)
  exact not_lt_of_ge hle (v_lt_card_filter_of_lt_getElem ord h hy hlt)

private lemma invariant_of_filter_ge_eq (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ ξ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥) (hxv_ξ : lyubeznikPivot ord h ∈ ξ)
    (hfilt : @Finset.filter _ (fun w ↦ @LE.le _ ord.toLE (lyubeznikPivot ord h) w)
        (ord.toDecidableLE _) ξ =
      @Finset.filter _ (fun w ↦ @LE.le _ ord.toLE (lyubeznikPivot ord h) w)
        (ord.toDecidableLE _) σ)
    (hbelow : ∀ z ∈ ξ, @LT.lt _ ord.toLT z (lyubeznikPivot ord h) →
      ∀ m : minimalMonomialGenFinset I, @LT.lt _ ord.toLT m z →
        ¬ ((m : MvPolynomial V k) ∣
          cellLcm (@Finset.filter _ (fun w ↦ @LE.le _ ord.toLE z w) (ord.toDecidableLE z) ξ))) :
    lyubeznikPrefix ord ξ (lyubeznikVNat ord σ) = lyubeznikPrefix ord σ (lyubeznikVNat ord σ) ∧
      lyubeznikV ord ξ = lyubeznikV ord σ := by
  let _ := ord
  have hv1 := one_le_lyubeznikVNat ord σ h; have hv2 := lyubeznikVNat_le_card ord σ h
  have hpref_σ : lyubeznikPrefix ord σ (lyubeznikVNat ord σ) =
      σ.filter (fun w ↦ lyubeznikPivot ord h ≤ w) := lyubeznikPrefix_eq_filter_ge ord σ hv1 hv2
  have hv_card : (ξ.filter (fun w ↦ lyubeznikPivot ord h ≤ w)).card = lyubeznikVNat ord σ := by
    rw [hfilt, ← hpref_σ, card_lyubeznikPrefix_of_le ord σ hv2]
  obtain ⟨_, _, _, _, hpref_ξ⟩ := filter_ge_info ord ξ hxv_ξ
  rw [hv_card] at hpref_ξ
  refine ⟨by rw [hpref_ξ, hfilt, hpref_σ], ?_⟩
  rw [lyubeznikV_eq_coe_lyubeznikVNat ord σ h, lyubeznikV_eq_coe_iff]
  refine ⟨(mem_lyubeznikIndexSet_iff_exists_mem ord ξ).mpr
    ⟨lyubeznikPivot ord h, hxv_ξ, hv_card, lyubeznikMinGen ord σ h,
      lyubeznikMinGen_lt_getElem ord σ h,
      by rw [hfilt, ← hpref_σ]; exact lyubeznikMinGen_dvd_prefix ord σ h⟩, ?_⟩
  intro r hr
  obtain ⟨z, hz_ξ, rfl, m, hm_lt, hm_dvd⟩ := (mem_lyubeznikIndexSet_iff_exists_mem ord ξ).mp hr
  by_cases hxz : lyubeznikPivot ord h ≤ z
  · rw [← hv_card]
    exact Finset.card_le_card fun w hw ↦ by
      rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans hxz hw.2⟩
  · exact False.elim (hbelow z hz_ξ (lt_of_not_ge hxz) m hm_lt hm_dvd)

private lemma erase_lt_getElem_aux (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥) {x : minimalMonomialGenFinset I}
    (hx : @LT.lt _ ord.toLT x (lyubeznikPivot ord h)) :
    let _ := ord.toDecidableEq
    lyubeznikPrefix ord (σ.erase x) (lyubeznikVNat ord σ) =
      lyubeznikPrefix ord σ (lyubeznikVNat ord σ) ∧
      lyubeznikV ord (σ.erase x) = lyubeznikV ord σ := by
  let _ := ord
  have hv_len : lyubeznikVNat ord σ - 1 < (lyubeznikDescList ord σ).length := by
    rw [lyubeznikDescList_length]
    have h1 := one_le_lyubeznikVNat ord σ h; have h2 := lyubeznikVNat_le_card ord σ h; omega
  refine invariant_of_filter_ge_eq ord h
    (Finset.mem_erase.mpr ⟨(ne_of_lt hx).symm, getElem_lyubeznikDescList_mem ord σ hv_len⟩)
    (by
      ext w; rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨⟨_, hw⟩, hle⟩ ↦ ⟨hw, hle⟩,
        fun ⟨hw, hle⟩ ↦ ⟨⟨fun hwx ↦ not_lt_of_ge hle (hwx ▸ hx), hw⟩, hle⟩⟩)
    fun z hz_er hz_lt m hm_lt hm_dvd ↦ ?_
  have hz_σ : z ∈ σ := Finset.mem_of_mem_erase hz_er
  have hm_dvd_σ : (m : MvPolynomial V k) ∣ cellLcm (σ.filter (fun w ↦ z ≤ w)) :=
    hm_dvd.trans (cellLcm_dvd_cellLcm_iff.mpr
      (cellLcmExp_mono (Finset.filter_subset_filter _ (Finset.erase_subset x σ))))
  have hs_le := le_lyubeznikVNat_of_mem ord
    ((mem_lyubeznikIndexSet_iff_exists_mem ord σ).mpr ⟨z, hz_σ, rfl, m, hm_lt, hm_dvd_σ⟩)
  exact not_lt_of_ge hs_le (v_lt_card_filter_of_lt_getElem ord h hz_σ hz_lt)

private lemma insert_lyubeznikMinGen_aux (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥) :
    let _ := ord.toDecidableEq
    lyubeznikPrefix ord (insert (lyubeznikMinGen ord σ h) σ) (lyubeznikVNat ord σ) =
      lyubeznikPrefix ord σ (lyubeznikVNat ord σ) ∧
      lyubeznikV ord (insert (lyubeznikMinGen ord σ h) σ) = lyubeznikV ord σ := by
  let _ := ord
  let u := lyubeznikMinGen ord σ h
  have hv1 := one_le_lyubeznikVNat ord σ h; have hv2 := lyubeznikVNat_le_card ord σ h
  have hv_len : lyubeznikVNat ord σ - 1 < (lyubeznikDescList ord σ).length := by
    rw [lyubeznikDescList_length]; omega
  let xv := lyubeznikPivot ord h
  have hu_lt : u < xv := lyubeznikMinGen_lt_getElem ord σ h
  have hpref_σ : lyubeznikPrefix ord σ (lyubeznikVNat ord σ) = σ.filter (fun w ↦ xv ≤ w) :=
    lyubeznikPrefix_eq_filter_ge ord σ hv1 hv2
  refine invariant_of_filter_ge_eq ord h
    (Finset.mem_insert_of_mem (getElem_lyubeznikDescList_mem ord σ hv_len))
    (by
      ext w; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
      exact ⟨fun ⟨hw, hle⟩ ↦ ⟨hw.resolve_left (fun hwu ↦ not_lt_of_ge hle (hwu ▸ hu_lt)), hle⟩,
        fun ⟨hw, hle⟩ ↦ ⟨Or.inr hw, hle⟩⟩)
    fun z hz_ins hz_lt m hm_lt hm_dvd ↦ ?_
  have hz_le_u : z ≤ u := by
    rcases Finset.mem_insert.mp hz_ins with hzu | hz_σ
    exacts [hzu.le, le_lyubeznikMinGen_of_lt_getElem ord h hz_σ hz_lt]
  rcases eq_or_lt_of_le hz_le_u with hzu | hz_lt_u
  · subst z
    have hsub_u : (insert u σ).filter (fun w ↦ u ≤ w) ⊆
        insert u (σ.filter (fun w ↦ xv ≤ w)) := fun w hw ↦ by
      rw [Finset.mem_filter, Finset.mem_insert] at hw
      rw [Finset.mem_insert, Finset.mem_filter]
      rcases hw.1 with hwu | hw_σ
      · exact Or.inl hwu
      · by_cases hwxv : xv ≤ w
        · exact Or.inr ⟨hw_σ, hwxv⟩
        · exact Or.inl (le_antisymm
            (le_lyubeznikMinGen_of_lt_getElem ord h hw_σ (lt_of_not_ge hwxv)) hw.2)
    have hlcm_ins : cellLcmExp (insert u (σ.filter (fun w ↦ xv ≤ w))) ≤
        cellLcmExp (lyubeznikPrefix ord σ (lyubeznikVNat ord σ)) := by
      rw [cellLcmExp_insert, ← hpref_σ]
      exact sup_le (coe_dvd_cellLcm_iff.mp (lyubeznikMinGen_dvd_prefix ord σ h)) le_rfl
    have hm_dvd_pref : (m : MvPolynomial V k) ∣
        cellLcm (lyubeznikPrefix ord σ (lyubeznikVNat ord σ)) :=
      hm_dvd.trans (cellLcm_dvd_cellLcm_iff.mpr ((cellLcmExp_mono hsub_u).trans hlcm_ins))
    exact not_lt_of_ge (lyubeznikMinGen_le_of_dvd_prefix ord σ h hm_dvd_pref) hm_lt
  · have hz_σ : z ∈ σ := (Finset.mem_insert.mp hz_ins).resolve_left (ne_of_lt hz_lt_u)
    have hsub_z : (insert u σ).filter (fun w ↦ z ≤ w) ⊆ insert u (σ.filter (fun w ↦ z ≤ w)) :=
      fun w hw ↦ by
        rw [Finset.mem_filter, Finset.mem_insert] at hw
        rw [Finset.mem_insert, Finset.mem_filter]
        exact hw.1.imp id fun hw_σ ↦ ⟨hw_σ, hw.2⟩
    have hu_exp : genExp u ≤ cellLcmExp (σ.filter (fun w ↦ z ≤ w)) :=
      (coe_dvd_cellLcm_iff.mp (lyubeznikMinGen_dvd_prefix ord σ h)).trans
        (hpref_σ ▸ cellLcmExp_mono fun w hw ↦ by
          rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, le_trans (le_of_lt hz_lt) hw.2⟩)
    have hlcm_z : cellLcmExp ((insert u σ).filter (fun w ↦ z ≤ w)) ≤
        cellLcmExp (σ.filter (fun w ↦ z ≤ w)) :=
      (cellLcmExp_mono hsub_z).trans (by rw [cellLcmExp_insert]; exact sup_le hu_exp le_rfl)
    have hm_dvd_z : (m : MvPolynomial V k) ∣ cellLcm (σ.filter (fun w ↦ z ≤ w)) :=
      hm_dvd.trans (cellLcm_dvd_cellLcm_iff.mpr hlcm_z)
    have hs_le := le_lyubeznikVNat_of_mem ord
      ((mem_lyubeznikIndexSet_iff_exists_mem ord σ).mpr ⟨z, hz_σ, rfl, m, hm_lt, hm_dvd_z⟩)
    exact not_lt_of_ge hs_le (v_lt_card_filter_of_lt_getElem ord h hz_σ hz_lt)

private lemma lyubeznikMinGen_eq_of_prefix_eq (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ ξ : TaylorCell I} (hσ : lyubeznikV ord σ ≠ ⊥) (hξ : lyubeznikV ord ξ ≠ ⊥)
    (hv : lyubeznikV ord ξ = lyubeznikV ord σ)
    (hpref : lyubeznikPrefix ord ξ (lyubeznikVNat ord σ) =
      lyubeznikPrefix ord σ (lyubeznikVNat ord σ)) :
    lyubeznikMinGen ord ξ hξ = lyubeznikMinGen ord σ hσ := by
  let _ := ord
  have hv_nat : lyubeznikVNat ord ξ = lyubeznikVNat ord σ :=
    lyubeznikVNat_eq_of_lyubeznikV_eq_coe ord
      (hv.trans (lyubeznikV_eq_coe_lyubeznikVNat ord σ hσ))
  have hpref' : lyubeznikPrefix ord ξ (lyubeznikVNat ord ξ) =
      lyubeznikPrefix ord σ (lyubeznikVNat ord σ) := hv_nat ▸ hpref
  exact le_antisymm
    (lyubeznikMinGen_le_of_dvd_prefix ord ξ hξ (hpref' ▸ lyubeznikMinGen_dvd_prefix ord σ hσ))
    (lyubeznikMinGen_le_of_dvd_prefix ord σ hσ (hpref' ▸ lyubeznikMinGen_dvd_prefix ord ξ hξ))

private lemma insert_congr_decidable {α : Type*} (d₁ d₂ : DecidableEq α) (a : α) (s : Finset α) :
    @insert α (Finset α) (@Finset.instInsert α d₁) a s =
      @insert α (Finset α) (@Finset.instInsert α d₂) a s := by
  ext z; simp only [Finset.mem_insert]
private lemma erase_congr_decidable {α : Type*} (d₁ d₂ : DecidableEq α) (s : Finset α) (a : α) :
    @Finset.erase α d₁ s a = @Finset.erase α d₂ s a := by
  ext z; simp only [Finset.mem_erase]

/-- Adjoining `lyubeznikMinGen ord σ h` preserves the threshold prefix `lyubeznikPrefix`. -/
theorem lyubeznikPrefix_insert_lyubeznikMinGen (ord : LinearOrder (minimalMonomialGenFinset I))
    [inst : DecidableEq (minimalMonomialGenFinset I)] {σ : TaylorCell I}
    (h : lyubeznikV ord σ ≠ ⊥) :
    lyubeznikPrefix ord (insert (lyubeznikMinGen ord σ h) σ) (lyubeznikVNat ord σ) =
      lyubeznikPrefix ord σ (lyubeznikVNat ord σ) := by
  rw [insert_congr_decidable inst ord.toDecidableEq]; exact (insert_lyubeznikMinGen_aux ord h).1
/-- Erasing `lyubeznikMinGen ord σ h` preserves the threshold prefix `lyubeznikPrefix`. -/
theorem lyubeznikPrefix_erase_lyubeznikMinGen (ord : LinearOrder (minimalMonomialGenFinset I))
    [inst : DecidableEq (minimalMonomialGenFinset I)] {σ : TaylorCell I}
    (h : lyubeznikV ord σ ≠ ⊥) :
    lyubeznikPrefix ord (σ.erase (lyubeznikMinGen ord σ h)) (lyubeznikVNat ord σ) =
      lyubeznikPrefix ord σ (lyubeznikVNat ord σ) := by
  rw [erase_congr_decidable inst ord.toDecidableEq]
  exact (erase_lt_getElem_aux ord h (lyubeznikMinGen_lt_getElem ord σ h)).1
/-- Adjoining `lyubeznikMinGen ord σ h` preserves the Lyubeznik threshold `lyubeznikV`. -/
theorem lyubeznikV_insert_lyubeznikMinGen (ord : LinearOrder (minimalMonomialGenFinset I))
    [inst : DecidableEq (minimalMonomialGenFinset I)] {σ : TaylorCell I}
    (h : lyubeznikV ord σ ≠ ⊥) :
    lyubeznikV ord (insert (lyubeznikMinGen ord σ h) σ) = lyubeznikV ord σ := by
  rw [insert_congr_decidable inst ord.toDecidableEq]; exact (insert_lyubeznikMinGen_aux ord h).2
/-- Erasing `lyubeznikMinGen ord σ h` preserves the Lyubeznik threshold `lyubeznikV`. -/
theorem lyubeznikV_erase_lyubeznikMinGen (ord : LinearOrder (minimalMonomialGenFinset I))
    [inst : DecidableEq (minimalMonomialGenFinset I)] {σ : TaylorCell I}
    (h : lyubeznikV ord σ ≠ ⊥) :
    lyubeznikV ord (σ.erase (lyubeznikMinGen ord σ h)) = lyubeznikV ord σ := by
  rw [erase_congr_decidable inst ord.toDecidableEq]
  exact (erase_lt_getElem_aux ord h (lyubeznikMinGen_lt_getElem ord σ h)).2
/-- Adjoining `lyubeznikMinGen ord σ h` preserves the minimal Lyubeznik divisor `lyubeznikMinGen`.
-/
theorem lyubeznikMinGen_insert_lyubeznikMinGen (ord : LinearOrder (minimalMonomialGenFinset I))
    [DecidableEq (minimalMonomialGenFinset I)] {σ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥)
    (h_ins : lyubeznikV ord (insert (lyubeznikMinGen ord σ h) σ) ≠ ⊥ := by
      rwa [lyubeznikV_insert_lyubeznikMinGen ord h]) :
    lyubeznikMinGen ord (insert (lyubeznikMinGen ord σ h) σ) h_ins = lyubeznikMinGen ord σ h :=
  lyubeznikMinGen_eq_of_prefix_eq ord h h_ins
    (lyubeznikV_insert_lyubeznikMinGen ord h) (lyubeznikPrefix_insert_lyubeznikMinGen ord h)
/-- Erasing `lyubeznikMinGen ord σ h` preserves the minimal Lyubeznik divisor `lyubeznikMinGen`. -/
theorem lyubeznikMinGen_erase_lyubeznikMinGen (ord : LinearOrder (minimalMonomialGenFinset I))
    [DecidableEq (minimalMonomialGenFinset I)] {σ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥)
    (h_er : lyubeznikV ord (σ.erase (lyubeznikMinGen ord σ h)) ≠ ⊥ := by
      rwa [lyubeznikV_erase_lyubeznikMinGen ord h]) :
    lyubeznikMinGen ord (σ.erase (lyubeznikMinGen ord σ h)) h_er = lyubeznikMinGen ord σ h :=
  lyubeznikMinGen_eq_of_prefix_eq ord h h_er
    (lyubeznikV_erase_lyubeznikMinGen ord h) (lyubeznikPrefix_erase_lyubeznikMinGen ord h)

/-- Adjoining `lyubeznikMinGen ord σ h` preserves `cellLcm`. -/
theorem cellLcm_insert_lyubeznikMinGen (ord : LinearOrder (minimalMonomialGenFinset I))
    [DecidableEq (minimalMonomialGenFinset I)] {σ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥) :
    cellLcm (insert (lyubeznikMinGen ord σ h) σ) = cellLcm σ :=
  cellLcm_eq_cellLcm_iff.mpr <| by
    rw [cellLcmExp_insert, sup_eq_right]
    exact coe_dvd_cellLcm_iff.mp (lyubeznikMinGen_dvd_cellLcm ord σ h)
/-- Erasing `lyubeznikMinGen ord σ h` preserves `cellLcm`. -/
theorem cellLcm_erase_lyubeznikMinGen (ord : LinearOrder (minimalMonomialGenFinset I))
    [DecidableEq (minimalMonomialGenFinset I)] {σ : TaylorCell I} (h : lyubeznikV ord σ ≠ ⊥) :
    cellLcm (σ.erase (lyubeznikMinGen ord σ h)) = cellLcm σ :=
  cellLcm_eq_cellLcm_iff.mpr <| le_antisymm (cellLcmExp_mono (Finset.erase_subset _ σ)) <| by
    rw [← cellLcm_dvd_cellLcm_iff, ← forall_mem_dvd_iff_cellLcm_dvd]
    intro m hm
    by_cases hmu : m = lyubeznikMinGen ord σ h
    · subst hmu
      have hdvd := lyubeznikMinGen_dvd_prefix ord σ h
      rw [← lyubeznikPrefix_erase_lyubeznikMinGen ord h] at hdvd
      exact hdvd.trans (cellLcm_dvd_cellLcm_iff.mpr
        (cellLcmExp_mono (lyubeznikPrefix_subset ord _ _)))
    · exact coe_dvd_cellLcm_of_mem (Finset.mem_erase.mpr ⟨hmu, hm⟩)

/-- **Bottom-cell characterization of `lyubeznikMatching`.** A pair `(τ, η)` lies in
`lyubeznikMatching I ord` if and only if `lyubeznikV ord η ≠ ⊥`, `lyubeznikMinGen ord η h ∉ η`,
and `τ = insert (lyubeznikMinGen ord η h) η`. -/
theorem mem_lyubeznikMatching_iff_bot (ord : LinearOrder (minimalMonomialGenFinset I))
    {τ η : TaylorCell I} :
    (τ, η) ∈ lyubeznikMatching I ord ↔
      ∃ (h : lyubeznikV ord η ≠ ⊥),
        lyubeznikMinGen ord η h ∉ η ∧
          (let _ := ord.toDecidableEq; τ = insert (lyubeznikMinGen ord η h) η) := by
  let _ := ord.toDecidableEq
  rw [mem_lyubeznikMatching_iff]
  constructor
  · rintro ⟨σ, hσ, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hη : lyubeznikV ord (σ.erase (lyubeznikMinGen ord σ hσ)) ≠ ⊥ := by
      rwa [lyubeznikV_erase_lyubeznikMinGen ord hσ]
    have hm_eq := lyubeznikMinGen_erase_lyubeznikMinGen ord hσ hη
    refine ⟨hη, by rw [hm_eq]; exact Finset.notMem_erase _ σ, ?_⟩
    dsimp only; rw [hm_eq]
    by_cases hm : lyubeznikMinGen ord σ hσ ∈ σ
    · rw [Finset.insert_erase hm, Finset.insert_eq_of_mem hm]
    · rw [Finset.erase_eq_of_notMem hm]
  · rintro ⟨hη, hnot, rfl⟩
    exact ⟨η, hη, Prod.ext rfl (Finset.erase_eq_of_notMem hnot).symm⟩

/-- **Top-cell characterization of `lyubeznikMatching`.** A pair `(τ, η)` lies in
`lyubeznikMatching I ord` if and only if `lyubeznikV ord τ ≠ ⊥`, `lyubeznikMinGen ord τ h ∈ τ`,
and `η = τ.erase (lyubeznikMinGen ord τ h)`. -/
theorem mem_lyubeznikMatching_iff_top (ord : LinearOrder (minimalMonomialGenFinset I))
    {τ η : TaylorCell I} :
    (τ, η) ∈ lyubeznikMatching I ord ↔
      ∃ (h : lyubeznikV ord τ ≠ ⊥),
        lyubeznikMinGen ord τ h ∈ τ ∧
          (let _ := ord.toDecidableEq; η = τ.erase (lyubeznikMinGen ord τ h)) := by
  let _ := ord.toDecidableEq
  rw [mem_lyubeznikMatching_iff]
  constructor
  · rintro ⟨σ, hσ, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hτ : lyubeznikV ord (insert (lyubeznikMinGen ord σ hσ) σ) ≠ ⊥ := by
      rwa [lyubeznikV_insert_lyubeznikMinGen ord hσ]
    have hm_eq := lyubeznikMinGen_insert_lyubeznikMinGen ord hσ hτ
    refine ⟨hτ, by rw [hm_eq]; exact Finset.mem_insert_self _ σ, ?_⟩
    dsimp only; rw [hm_eq]
    by_cases hm : lyubeznikMinGen ord σ hσ ∈ σ
    · rw [Finset.insert_eq_of_mem hm]
    · rw [Finset.erase_insert hm, Finset.erase_eq_of_notMem hm]
  · rintro ⟨hτ, hmem, rfl⟩
    exact ⟨τ, hτ, Prod.ext (Finset.insert_eq_of_mem hmem).symm rfl⟩

/-- `lyubeznikMatching I ord` is a Taylor matching on `taylorDigraph I`. -/
theorem isTaylorMatching_lyubeznikMatching (ord : LinearOrder (minimalMonomialGenFinset I)) :
    IsTaylorMatching I (lyubeznikMatching I ord) := by
  let _ := ord.toDecidableEq
  rw [isTaylorMatching_iff]
  refine ⟨fun ⟨τ, η⟩ hmem ↦ ?_, fun ⟨τ₁, η₁⟩ h₁ ⟨τ₂, η₂⟩ h₂ hne ↦ ?_⟩
  · obtain ⟨_, hnot, rfl⟩ := (mem_lyubeznikMatching_iff_bot ord).mp hmem
    exact taylorDigraph_adj_insert_of_notMem hnot
  · obtain ⟨_, hmem₁, hη₁_eq⟩ := (mem_lyubeznikMatching_iff_top ord).mp h₁
    obtain ⟨_, hmem₂, hη₂_eq⟩ := (mem_lyubeznikMatching_iff_top ord).mp h₂
    obtain ⟨_, hnot₁, hτ₁_eq⟩ := (mem_lyubeznikMatching_iff_bot ord).mp h₁
    obtain ⟨_, hnot₂, hτ₂_eq⟩ := (mem_lyubeznikMatching_iff_bot ord).mp h₂
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
    · subst heq; exact hne (Prod.ext rfl (hη₁_eq.trans hη₂_eq.symm))
    · subst heq; exact hnot₂ hmem₁
    · subst heq; exact hnot₁ hmem₂
    · subst heq; exact hne (Prod.ext (hτ₁_eq.trans hτ₂_eq.symm) rfl)

/-- `lyubeznikMatching I ord` is a homogeneous Taylor matching on `taylorDigraph I`. -/
theorem isHomogeneousTaylorMatching_lyubeznikMatching
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    IsHomogeneousTaylorMatching I (lyubeznikMatching I ord) := by
  let _ := ord.toDecidableEq
  rw [isHomogeneousTaylorMatching_iff]
  refine ⟨isTaylorMatching_lyubeznikMatching ord, fun ⟨τ, η⟩ hmem ↦ ?_⟩
  obtain ⟨hη, _, rfl⟩ := (mem_lyubeznikMatching_iff_bot ord).mp hmem
  exact cellLcm_insert_lyubeznikMinGen ord hη

/-- Every `lcm`-slice `lyubeznikSlice I ord p` is a homogeneous Taylor matching on
`taylorDigraph I`. -/
theorem isHomogeneousTaylorMatching_lyubeznikSlice
    (ord : LinearOrder (minimalMonomialGenFinset I)) (p : MvPolynomial V k) :
    IsHomogeneousTaylorMatching I (lyubeznikSlice I ord p) := by
  have hfull := isHomogeneousTaylorMatching_lyubeznikMatching (I := I) ord
  have hsub := lyubeznikSlice_subset_lyubeznikMatching I ord p
  rw [isHomogeneousTaylorMatching_iff, isTaylorMatching_iff] at hfull ⊢
  exact ⟨⟨fun e he ↦ hfull.1.1 e (hsub he),
    fun e₁ he₁ e₂ he₂ hne ↦ hfull.1.2 e₁ (hsub he₁) e₂ (hsub he₂) hne⟩,
    fun e he ↦ hfull.2 e (hsub he)⟩

/-- **Zig-zag generator comparison.** If `(τ, η₁) ∈ lyubeznikMatching I ord`, `η₂ = τ.erase x` for
`x ∈ τ` with `η₂ ≠ η₁`, and `η₂` is a bottom cell of `lyubeznikMatching I ord`, then
`lyubeznikMinGen ord τ h < x` under `ord`. -/
theorem lyubeznikMinGen_lt_of_zigzag (ord : LinearOrder (minimalMonomialGenFinset I))
    [inst : DecidableEq (minimalMonomialGenFinset I)]
    {τ η₁ : TaylorCell I} {x : minimalMonomialGenFinset I}
    (h₁ : (τ, η₁) ∈ lyubeznikMatching I ord) (hx_mem : x ∈ τ)
    (hne : τ.erase x ≠ η₁) (hup₂ : ∃ τ', (τ', τ.erase x) ∈ lyubeznikMatching I ord)
    (hτ : lyubeznikV ord τ ≠ ⊥ := ((mem_lyubeznikMatching_iff_top ord).mp h₁).1) :
    @LT.lt _ ord.toLT (lyubeznikMinGen ord τ hτ) x := by
  let _ := ord
  obtain ⟨_, hm_in_τ, hη₁_eq⟩ := (mem_lyubeznikMatching_iff_top ord).mp h₁
  have hη₁_er : η₁ = τ.erase (lyubeznikMinGen ord τ hτ) := by
    rw [erase_congr_decidable inst ord.toDecidableEq]; exact hη₁_eq
  have hx_ne : x ≠ lyubeznikMinGen ord τ hτ := fun hxeq ↦ by subst hxeq; exact hne hη₁_er.symm
  obtain ⟨_, h₂⟩ := hup₂
  obtain ⟨hη₂, hm₂_not, _⟩ := (mem_lyubeznikMatching_iff_bot ord).mp h₂
  by_contra hnot_lt
  have hx_lt_xv : x < (lyubeznikDescList ord τ)[lyubeznikVNat ord τ - 1]'(by
      rw [lyubeznikDescList_length]
      have h1 := one_le_lyubeznikVNat ord τ hτ; have h2 := lyubeznikVNat_le_card ord τ hτ
      omega) :=
    lt_trans (lt_of_le_of_ne (le_of_not_gt hnot_lt) hx_ne) (lyubeznikMinGen_lt_getElem ord τ hτ)
  obtain ⟨hpref_eq, hv_eq⟩ := erase_lt_getElem_aux ord hτ hx_lt_xv
  have hpref_inst : lyubeznikPrefix ord (τ.erase x) (lyubeznikVNat ord τ) =
      lyubeznikPrefix ord τ (lyubeznikVNat ord τ) := by
    rwa [erase_congr_decidable inst ord.toDecidableEq]
  have hv_inst : lyubeznikV ord (τ.erase x) = lyubeznikV ord τ := by
    rwa [erase_congr_decidable inst ord.toDecidableEq]
  have hm_eq : lyubeznikMinGen ord (τ.erase x) hη₂ = lyubeznikMinGen ord τ hτ :=
    lyubeznikMinGen_eq_of_prefix_eq ord hτ hη₂ hv_inst hpref_inst
  exact hm₂_not (hm_eq ▸ Finset.mem_erase.mpr ⟨hx_ne.symm, hm_in_τ⟩)

/-- `lyubeznikRankSum ord` strictly decreases across every matched zig-zag `(τ, η₁) ∈ A` and
`τ → η₂` (`η₂ ≠ η₁`, `η₂ ∈ bot(A)`) of `lyubeznikMatching I ord`. -/
theorem lyubeznikRankSum_lt_of_zigzag (ord : LinearOrder (minimalMonomialGenFinset I))
    {τ η₁ η₂ : TaylorCell I} (h₁ : (τ, η₁) ∈ lyubeznikMatching I ord)
    (hadj : (taylorDigraph I).Adj τ η₂) (hne : η₂ ≠ η₁)
    (hup₂ : ∃ τ', (τ', η₂) ∈ lyubeznikMatching I ord) :
    lyubeznikRankSum ord η₂ < lyubeznikRankSum ord η₁ := by
  let _ := ord
  rw [taylorDigraph_adj] at hadj
  have hsd : (τ \ η₂).card = 1 := by rw [Finset.card_sdiff_of_subset hadj.1]; omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsd
  have hx_sdiff : x ∈ τ \ η₂ := hx_eq ▸ Finset.mem_singleton_self x
  have hx_τ : x ∈ τ := (Finset.mem_sdiff.mp hx_sdiff).1
  have hx_not_η₂ : x ∉ η₂ := (Finset.mem_sdiff.mp hx_sdiff).2
  have hτ_ins_x : insert x η₂ = τ := by
    rw [← Finset.union_sdiff_of_subset hadj.1, hx_eq, Finset.union_comm, Finset.singleton_union]
  have hη₂_er : η₂ = τ.erase x := by rw [← hτ_ins_x, Finset.erase_insert hx_not_η₂]
  obtain ⟨hτ, hm_τ, hη₁_er⟩ := (mem_lyubeznikMatching_iff_top ord).mp h₁
  let u := lyubeznikMinGen ord τ hτ
  have hux : u < x :=
    lyubeznikMinGen_lt_of_zigzag ord h₁ hx_τ (hη₂_er ▸ hne) (hη₂_er ▸ hup₂) hτ
  have hux_ne : u ≠ x := ne_of_lt hux
  have hx_η₁ : x ∈ η₁ := hη₁_er ▸ Finset.mem_erase.mpr ⟨hux_ne.symm, hx_τ⟩
  have hu_not_er : u ∉ η₁.erase x := fun hu_er ↦
    (hη₁_er ▸ Finset.notMem_erase u τ) (Finset.mem_of_mem_erase hu_er)
  have hη₁_decomp : η₁ = insert x (η₁.erase x) := (Finset.insert_erase hx_η₁).symm
  have hη₂_decomp : η₂ = insert u (η₁.erase x) := by
    ext z
    rw [hη₂_er, hη₁_er, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun ⟨hzx, hzτ⟩ ↦ by
        by_cases hzu : z = u
        exacts [Or.inl hzu, Or.inr ⟨hzx, hzu, hzτ⟩],
      fun h ↦ h.elim (fun hzu ↦ ⟨hzu ▸ hux_ne, hzu ▸ hm_τ⟩) (fun ⟨hzx, _, hzτ⟩ ↦ ⟨hzx, hzτ⟩)⟩
  have hrk_lt : (Finset.univ.filter fun y ↦ y < u).card <
      (Finset.univ.filter fun y ↦ y < x).card :=
    Finset.card_lt_card <| Finset.ssubset_iff_of_subset
      (fun y hy ↦ by rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hux⟩) |>.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hux⟩,
        fun huu ↦ lt_irrefl u (Finset.mem_filter.mp huu).2⟩
  rw [lyubeznikRankSum_def, lyubeznikRankSum_def]
  conv_lhs => rw [hη₂_decomp, Finset.sum_insert hu_not_er]
  conv_rhs => rw [hη₁_decomp, Finset.sum_insert (Finset.notMem_erase x η₁)]
  exact Nat.add_lt_add_right hrk_lt _

/-- **Homogeneous acyclicity of the Lyubeznik matching.** For every monomial-generator ordering
`ord`, `lyubeznikMatching I ord` is a homogeneous acyclic Taylor matching. -/
theorem isHomogeneousAcyclicMatching_lyubeznikMatching
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    IsHomogeneousAcyclicMatching I (lyubeznikMatching I ord) :=
  isHomogeneousAcyclicMatching_of_zigzag_lt
    (isHomogeneousTaylorMatching_lyubeznikMatching ord)
    (lyubeznikRankSum ord)
    (fun _ _ _ h₁ hadj hne _ hup₂ ↦ lyubeznikRankSum_lt_of_zigzag ord h₁ hadj hne hup₂)

/-- Every `lcm`-slice `lyubeznikSlice I ord p` is a homogeneous acyclic Taylor matching. -/
theorem isHomogeneousAcyclicMatching_lyubeznikSlice
    (ord : LinearOrder (minimalMonomialGenFinset I)) (p : MvPolynomial V k) :
    IsHomogeneousAcyclicMatching I (lyubeznikSlice I ord p) :=
  isHomogeneousAcyclicMatching_of_zigzag_lt
    (isHomogeneousTaylorMatching_lyubeznikSlice ord p)
    (lyubeznikRankSum ord)
    (fun _ _ _ h₁ hadj hne _ ⟨τ', h₂⟩ ↦
      lyubeznikRankSum_lt_of_zigzag ord
        (lyubeznikSlice_subset_lyubeznikMatching I ord p h₁) hadj hne
        ⟨τ', lyubeznikSlice_subset_lyubeznikMatching I ord p h₂⟩)

end InvarianceAndAcyclicity

/-! ### 4. Criticality Characterization and Mermin's Simpliciality Theorem -/

section Simpliciality
variable {V k : Type*} [CommRing k] [Nontrivial k] [Finite V]
variable {I : Ideal (MvPolynomial V k)}

/-- **Threshold characterization of Lyubeznik criticality.** A Taylor cell `σ` is critical for
`lyubeznikMatching I ord` if and only if `lyubeznikV ord σ = ⊥`. -/
@[simp, grind =] theorem isCriticalCell_lyubeznikMatching_iff
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    IsCriticalCell (lyubeznikMatching I ord) σ ↔ lyubeznikV ord σ = ⊥ := by
  let _ := ord.toDecidableEq
  rw [isCriticalCell_iff]
  constructor
  · intro hcrit
    by_contra hne
    by_cases hm : lyubeznikMinGen ord σ hne ∈ σ
    · exact (hcrit _ ((mem_lyubeznikMatching_iff_top ord).mpr ⟨hne, hm, rfl⟩)).1 rfl
    · exact (hcrit _ ((mem_lyubeznikMatching_iff_bot ord).mpr ⟨hne, hm, rfl⟩)).2 rfl
  · intro hbot ⟨τ, η⟩ hmem
    refine ⟨fun hστ ↦ ?_, fun hση ↦ ?_⟩
    · subst hστ; exact ((mem_lyubeznikMatching_iff_top ord).mp hmem).1 hbot
    · subst hση; exact ((mem_lyubeznikMatching_iff_bot ord).mp hmem).1 hbot

/-- Upper order-filter characterization of criticality for `lyubeznikMatching I ord`. -/
theorem isCriticalCell_lyubeznikMatching_iff_forall_filter
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    IsCriticalCell (lyubeznikMatching I ord) σ ↔
      ∀ x ∈ σ, ∀ m : minimalMonomialGenFinset I,
        @LT.lt _ ord.toLT m x →
          ¬ ((m : MvPolynomial V k) ∣
            cellLcm (@Finset.filter _ (fun y ↦ @LE.le _ ord.toLE x y)
              (ord.toDecidableLE x) σ)) :=
  (isCriticalCell_lyubeznikMatching_iff ord σ).trans (lyubeznikV_eq_bot_iff_forall ord σ)

/-- **Subset minimal-generator characterization of Lyubeznik criticality.** A cell `σ` is critical
for `lyubeznikMatching I ord` if and only if for every nonempty subset `τ ⊆ σ` and every minimal
generator `m` dividing `cellLcm τ`, the `ord`-minimum element of `τ` is `≤ m`. -/
theorem isCriticalCell_lyubeznikMatching_iff_forall_subset
    (ord : LinearOrder (minimalMonomialGenFinset I)) (σ : TaylorCell I) :
    IsCriticalCell (lyubeznikMatching I ord) σ ↔
      ∀ ⦃τ : TaylorCell I⦄, τ ⊆ σ → ∀ (hτ : τ.Nonempty) (m : minimalMonomialGenFinset I),
        (m : MvPolynomial V k) ∣ cellLcm τ →
          @LE.le _ ord.toLE (@Finset.min' _ ord τ hτ) m := by
  let _ := ord
  rw [isCriticalCell_lyubeznikMatching_iff_forall_filter]
  constructor
  · intro hall τ hτσ hτ m hm_dvd
    let x := τ.min' hτ
    have hsub : τ ⊆ σ.filter (fun y ↦ x ≤ y) := fun y hy ↦
      Finset.mem_filter.mpr ⟨hτσ hy, τ.min'_le y hy⟩
    by_contra hnot
    exact hall x (hτσ (τ.min'_mem hτ)) m (lt_of_not_ge hnot)
      (hm_dvd.trans (cellLcm_dvd_cellLcm_iff.mpr (cellLcmExp_mono hsub)))
  · intro hall x hx m hm_lt hm_dvd
    let τ := σ.filter (fun y ↦ x ≤ y)
    have hx_τ : x ∈ τ := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
    have hτ_ne : τ.Nonempty := ⟨x, hx_τ⟩
    have hmin_eq : τ.min' hτ_ne = x :=
      le_antisymm (τ.min'_le x hx_τ) (Finset.mem_filter.mp (τ.min'_mem hτ_ne)).2
    exact not_lt_of_ge (hmin_eq ▸ hall (Finset.filter_subset _ σ) hτ_ne m hm_dvd) hm_lt

/-- **Mermin's simpliciality theorem.** The critical cells of `lyubeznikMatching I ord` are
downward closed under subset inclusion, forming an abstract simplicial complex on
`minimalMonomialGenFinset I`. -/
theorem isCriticalCell_lyubeznikMatching_mono
    {ord : LinearOrder (minimalMonomialGenFinset I)} {σ τ : TaylorCell I}
    (hσ : IsCriticalCell (lyubeznikMatching I ord) σ) (hτσ : τ ⊆ σ) :
    IsCriticalCell (lyubeznikMatching I ord) τ := by
  rw [isCriticalCell_lyubeznikMatching_iff_forall_filter] at hσ ⊢
  intro x hx m hm_lt hm_dvd
  have hsub : @Finset.filter _ (fun y ↦ @LE.le _ ord.toLE x y) (ord.toDecidableLE x) τ ⊆
      @Finset.filter _ (fun y ↦ @LE.le _ ord.toLE x y) (ord.toDecidableLE x) σ :=
    Finset.filter_subset_filter _ hτσ
  exact hσ x (hτσ hx) m hm_lt
    (hm_dvd.trans (cellLcm_dvd_cellLcm_iff.mpr (cellLcmExp_mono hsub)))

/-- The empty Taylor cell `∅` is critical for `lyubeznikMatching I ord`. -/
theorem isCriticalCell_lyubeznikMatching_empty
    (ord : LinearOrder (minimalMonomialGenFinset I)) :
    IsCriticalCell (lyubeznikMatching I ord) ∅ :=
  (isCriticalCell_lyubeznikMatching_iff ord ∅).mpr (lyubeznikV_empty ord)
/-- Every singleton Taylor cell `{m}` is critical for `lyubeznikMatching I ord`. -/
theorem isCriticalCell_lyubeznikMatching_singleton
    (ord : LinearOrder (minimalMonomialGenFinset I)) (m : minimalMonomialGenFinset I) :
    IsCriticalCell (lyubeznikMatching I ord) {m} :=
  (isCriticalCell_lyubeznikMatching_iff ord {m}).mpr (lyubeznikV_singleton ord m)

end Simpliciality

/-! ### 5. Concrete `Fin 3` over `ℚ` Benchmark Witness -/

section BenchmarkWitness

private noncomputable def lyubeznikWitnessExp : Fin 3 → (Fin 3 →₀ ℕ)
  | 0 => Finsupp.single 0 1 + Finsupp.single 1 1
  | 1 => Finsupp.single 1 1 + Finsupp.single 2 1
  | 2 => Finsupp.single 0 1 + Finsupp.single 2 1

/-- Benchmark squarefree quadratic monomial ideal
`I = (X 0 * X 1, X 1 * X 2, X 0 * X 2)` in `MvPolynomial (Fin 3) ℚ`. -/
noncomputable def lyubeznikWitnessIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2}

private lemma lyubeznikWitnessIdeal_eq_range :
    lyubeznikWitnessIdeal =
      Ideal.span (Set.range fun i : Fin 3 ↦ monomial (lyubeznikWitnessExp i) (1 : ℚ)) := by
  have hrng : (Set.range fun i : Fin 3 ↦ monomial (lyubeznikWitnessExp i) (1 : ℚ)) =
      {X 0 * X 1, X 1 * X 2, X 0 * X 2} := by
    ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by
        subst hi; fin_cases i
        exacts [Or.inl (by simp [lyubeznikWitnessExp, X, monomial_mul_monomial]),
          Or.inr (Or.inl (by simp [lyubeznikWitnessExp, X, monomial_mul_monomial])),
          Or.inr (Or.inr (by simp [lyubeznikWitnessExp, X, monomial_mul_monomial]))],
      fun hp ↦ by
        rcases hp with rfl | rfl | rfl
        exacts [⟨0, by simp [lyubeznikWitnessExp, X, monomial_mul_monomial]⟩,
          ⟨1, by simp [lyubeznikWitnessExp, X, monomial_mul_monomial]⟩,
          ⟨2, by simp [lyubeznikWitnessExp, X, monomial_mul_monomial]⟩]⟩
  rw [lyubeznikWitnessIdeal, hrng]

private lemma lyubeznikWitnessExp_inj : Function.Injective lyubeznikWitnessExp := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl |
    (have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) hij
     have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) hij; simp [lyubeznikWitnessExp] at h0 h1)

private lemma lyubeznikWitnessExp_anti :
    Pairwise fun i j : Fin 3 ↦ ¬ lyubeznikWitnessExp i ≤ lyubeznikWitnessExp j := by
  intro i j hij hle; fin_cases i <;> fin_cases j <;> first | exact hij rfl |
    (have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; simp [lyubeznikWitnessExp] at h0 h1 h2)

/-- Properness of `lyubeznikWitnessIdeal = (X 0 * X 1, X 1 * X 2, X 0 * X 2)`. -/
theorem lyubeznikWitnessIdeal_ne_top : lyubeznikWitnessIdeal ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial (Fin 3) ℚ) ∈ lyubeznikWitnessIdeal := htop ▸ Submodule.mem_top
  rw [lyubeznikWitnessIdeal_eq_range, ← Set.image_univ, ← Set.image_image
    (g := fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) (f := lyubeznikWitnessExp),
    mem_ideal_span_monomial_image] at h1
  have hmem0 : (0 : Fin 3 →₀ ℕ) ∈ (1 : MvPolynomial (Fin 3) ℚ).support := by
    classical
    rw [one_def, support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self 0
  obtain ⟨_, ⟨i, _, rfl⟩, hle⟩ := h1 0 hmem0
  fin_cases i <;> (have h0 := hle 0; have h1' := hle 1; simp [lyubeznikWitnessExp] at h0 h1')

private noncomputable def lyubeznikWitnessEquiv :
    Fin 3 ≃ minimalMonomialGenFinset lyubeznikWitnessIdeal :=
  minimalMonomialGenEquivOfAntichain
    lyubeznikWitnessExp_inj lyubeznikWitnessExp_anti lyubeznikWitnessIdeal_eq_range

private lemma genExp_lyubeznikWitnessEquiv (i : Fin 3) :
    genExp (lyubeznikWitnessEquiv i) = lyubeznikWitnessExp i :=
  genExp_minimalMonomialGenEquivOfAntichain
    lyubeznikWitnessExp_inj lyubeznikWitnessExp_anti lyubeznikWitnessIdeal_eq_range i

private lemma lyubeznikWitness_match_and_crit :
    let ord := linearOrderOfEquiv lyubeznikWitnessEquiv
    let _ := ord
    let g₀ := lyubeznikWitnessEquiv 0
    let g₁ := lyubeznikWitnessEquiv 1
    let g₂ := lyubeznikWitnessEquiv 2
    let σ_bot : TaylorCell lyubeznikWitnessIdeal := {g₁, g₂}
    let σ_top : TaylorCell lyubeznikWitnessIdeal := {g₀, g₁, g₂}
    g₀ < g₁ ∧ g₁ < g₂ ∧ σ_top.card = 3 ∧ σ_bot.card = 2 ∧ g₀ ∉ σ_bot ∧
      lyubeznikMatchingFinset lyubeznikWitnessIdeal ord = {(σ_top, σ_bot)} ∧
      (∀ σ : TaylorCell lyubeznikWitnessIdeal,
        IsCriticalCell (lyubeznikMatching lyubeznikWitnessIdeal ord) σ ↔
          σ ≠ σ_top ∧ σ ≠ σ_bot) := by
  let e := lyubeznikWitnessEquiv; let ord := linearOrderOfEquiv e; let _ := ord
  let g₀ := e 0; let g₁ := e 1; let g₂ := e 2
  have h01 : g₀ < g₁ := by
    change @LT.lt _ (linearOrderOfEquiv e).toLT (e 0) (e 1)
    rw [linearOrderOfEquiv_apply_lt_iff]; decide
  have h12 : g₁ < g₂ := by
    change @LT.lt _ (linearOrderOfEquiv e).toLT (e 1) (e 2)
    rw [linearOrderOfEquiv_apply_lt_iff]; decide
  have h02 : g₀ < g₂ := lt_trans h01 h12
  have hexh : ∀ m : minimalMonomialGenFinset lyubeznikWitnessIdeal,
      m = g₀ ∨ m = g₁ ∨ m = g₂ := fun m ↦ by
    obtain ⟨i, rfl⟩ := e.surjective m; fin_cases i <;> simp [g₀, g₁, g₂]
  have hg₀_min : ∀ m : minimalMonomialGenFinset lyubeznikWitnessIdeal, g₀ ≤ m := fun m ↦ by
    rcases hexh m with rfl | rfl | rfl; exacts [le_rfl, le_of_lt h01, le_of_lt h02]
  let σ_bot : TaylorCell lyubeznikWitnessIdeal := {g₁, g₂}
  let σ_top : TaylorCell lyubeznikWitnessIdeal := {g₀, g₁, g₂}
  have hg₀_not_bot : g₀ ∉ σ_bot := by
    simp only [σ_bot, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt h01, ne_of_lt h02⟩
  have hbot_card : σ_bot.card = 2 := Finset.card_pair (ne_of_lt h12)
  have htop_card : σ_top.card = 3 := by
    rw [show σ_top = insert g₀ σ_bot by ext z; simp [σ_top, σ_bot],
      Finset.card_insert_of_notMem hg₀_not_bot, hbot_card]
  have hdvd_bot : (g₀ : MvPolynomial (Fin 3) ℚ) ∣ cellLcm σ_bot := by
    rw [coe_dvd_cellLcm_iff, show σ_bot = insert g₁ {g₂} from rfl, cellLcmExp_insert,
      cellLcmExp_singleton, genExp_lyubeznikWitnessEquiv, genExp_lyubeznikWitnessEquiv,
      genExp_lyubeznikWitnessEquiv]
    intro v; fin_cases v <;> simp [lyubeznikWitnessExp]
  have hfilt_bot_g₁ : σ_bot.filter (fun y ↦ g₁ ≤ y) = σ_bot := by
    ext y; rw [Finset.mem_filter]; refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ?_⟩⟩
    rcases Finset.mem_insert.mp hy with rfl | hy₂
    exacts [le_rfl, (Finset.mem_singleton.mp hy₂) ▸ le_of_lt h12]
  have hbot_v_ne : lyubeznikV ord σ_bot ≠ ⊥ := by
    rw [Ne, lyubeznikV_eq_bot_iff_forall]; push Not
    exact ⟨g₁, Finset.mem_insert_self g₁ {g₂}, g₀, h01, hfilt_bot_g₁.symm ▸ hdvd_bot⟩
  have hbot_min : lyubeznikMinGen ord σ_bot hbot_v_ne = g₀ := le_antisymm
    (by
      have h2 : 2 ∈ lyubeznikIndexSet ord σ_bot :=
        (mem_lyubeznikIndexSet_iff_exists_mem ord σ_bot).mpr
          ⟨g₁, Finset.mem_insert_self g₁ {g₂}, by rw [hfilt_bot_g₁, hbot_card],
            g₀, h01, hfilt_bot_g₁.symm ▸ hdvd_bot⟩
      have hv_eq := le_antisymm (hbot_card ▸ lyubeznikVNat_le_card ord σ_bot hbot_v_ne)
        (le_lyubeznikVNat_of_mem ord h2)
      refine lyubeznikMinGen_le_of_dvd_prefix ord σ_bot hbot_v_ne ?_
      rw [hv_eq, ← hbot_card, lyubeznikPrefix_card]; exact hdvd_bot) (hg₀_min _)
  have hedge_mem : (σ_top, σ_bot) ∈ lyubeznikMatching lyubeznikWitnessIdeal ord :=
    (mem_lyubeznikMatching_iff_bot ord).mpr
      ⟨hbot_v_ne, hbot_min ▸ hg₀_not_bot, by dsimp only; rw [hbot_min]; ext z; simp [σ_top, σ_bot]⟩
  have hcrit_iff : ∀ σ : TaylorCell lyubeznikWitnessIdeal,
      IsCriticalCell (lyubeznikMatching lyubeznikWitnessIdeal ord) σ ↔
        σ ≠ σ_top ∧ σ ≠ σ_bot := by
    intro σ; refine ⟨fun hc ↦ ⟨(hc _ hedge_mem).1, (hc _ hedge_mem).2⟩, fun ⟨hnt, hnb⟩ ↦ ?_⟩
    rw [isCriticalCell_lyubeznikMatching_iff_forall_filter]; intro x hx m hm_lt hm_dvd
    rcases hexh x with rfl | rfl | rfl
    · exact not_lt_of_ge (hg₀_min m) hm_lt
    · have hm_eq : m = g₀ := by
        rcases hexh m with rfl | rfl | rfl
        exacts [rfl, False.elim (lt_irrefl g₁ hm_lt), False.elim (not_lt_of_gt h12 hm_lt)]
      subst hm_eq
      by_cases hg₂_in : g₂ ∈ σ
      · by_cases hg₀_in : g₀ ∈ σ
        · refine hnt (Finset.ext fun z ↦ ⟨fun _ ↦ by rcases hexh z with rfl | rfl | rfl <;>
            simp [σ_top], fun hz ↦ ?_⟩)
          simp only [σ_top, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl; exacts [hg₀_in, hx, hg₂_in]
        · refine hnb (Finset.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩)
          · rcases hexh z with rfl | rfl | rfl
            exacts [False.elim (hg₀_in hz), by simp [σ_bot], by simp [σ_bot]]
          · simp only [σ_bot, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl; exacts [hx, hg₂_in]
      · have hsub : σ.filter (fun y ↦ g₁ ≤ y) ⊆ {g₁} := fun z hz ↦ by
          obtain ⟨hz_σ, hle⟩ := Finset.mem_filter.mp hz
          rcases hexh z with rfl | rfl | rfl
          exacts [False.elim (not_lt_of_ge hle h01), Finset.mem_singleton_self g₁,
            False.elim (hg₂_in hz_σ)]
        have hdvd₁ : (g₀ : MvPolynomial (Fin 3) ℚ) ∣ (g₁ : MvPolynomial (Fin 3) ℚ) := by
          rw [← cellLcm_singleton g₁]
          exact hm_dvd.trans (cellLcm_dvd_cellLcm_iff.mpr (cellLcmExp_mono hsub))
        exact ne_of_lt h01 (coe_dvd_coe_iff.mp hdvd₁)
    · have hsub : σ.filter (fun y ↦ g₂ ≤ y) ⊆ {g₂} := fun z hz ↦ by
        obtain ⟨_, hle⟩ := Finset.mem_filter.mp hz
        rcases hexh z with rfl | rfl | rfl
        exacts [False.elim (not_lt_of_ge hle h02), False.elim (not_lt_of_ge hle h12),
          Finset.mem_singleton_self g₂]
      have hdvd₂ : (m : MvPolynomial (Fin 3) ℚ) ∣ (g₂ : MvPolynomial (Fin 3) ℚ) := by
        rw [← cellLcm_singleton g₂]
        exact hm_dvd.trans (cellLcm_dvd_cellLcm_iff.mpr (cellLcmExp_mono hsub))
      exact ne_of_lt hm_lt (coe_dvd_coe_iff.mp hdvd₂)
  have hmatch_eq : lyubeznikMatchingFinset lyubeznikWitnessIdeal ord = {(σ_top, σ_bot)} := by
    have hM := isTaylorMatching_lyubeznikMatching (I := lyubeznikWitnessIdeal) ord
    ext ⟨τ, η⟩; rw [mem_lyubeznikMatchingFinset_iff, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun hmem ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hedge_mem⟩
    have hnc : ¬ IsCriticalCell (lyubeznikMatching lyubeznikWitnessIdeal ord) τ :=
      fun hc ↦ (hc (τ, η) hmem).1 rfl
    rw [hcrit_iff, not_and_or, not_not, not_not] at hnc
    rcases hnc with rfl | rfl
    exacts [⟨rfl, hM.snd_eq_of_mem hmem hedge_mem⟩,
      False.elim (hM.not_mem_of_mem_right hedge_mem η hmem)]
  exact ⟨h01, h12, htop_card, hbot_card, hg₀_not_bot, hmatch_eq, hcrit_iff⟩

/-- Explicit benchmark verification on `MvPolynomial (Fin 3) ℚ` for
`I = (X 0 * X 1, X 1 * X 2, X 0 * X 2)`: `#𝒢(I) = 3`, and under the natural generator order
`X 0 * X 1 < X 1 * X 2 < X 0 * X 2`, `lyubeznikMatchingFinset` has cardinality `1` (matching the
full `3`-cell with `{X 1 * X 2, X 0 * X 2}`) with minimal Morse ranks `1, 3, 2, 0`. -/
theorem lyubeznikWitnessIdeal_properties :
    (minimalMonomialGenFinset lyubeznikWitnessIdeal).card = 3 ∧
      ∃ (ord : LinearOrder (minimalMonomialGenFinset lyubeznikWitnessIdeal))
        (σ_top σ_bot : TaylorCell lyubeznikWitnessIdeal),
        σ_top.card = 3 ∧ σ_bot.card = 2 ∧
          lyubeznikMatchingFinset lyubeznikWitnessIdeal ord = {(σ_top, σ_bot)} ∧
          (lyubeznikMatchingFinset lyubeznikWitnessIdeal ord).card = 1 ∧
          morseRank lyubeznikWitnessIdeal
            (lyubeznikMatching lyubeznikWitnessIdeal ord) 0 = 1 ∧
          morseRank lyubeznikWitnessIdeal
            (lyubeznikMatching lyubeznikWitnessIdeal ord) 1 = 3 ∧
          morseRank lyubeznikWitnessIdeal
            (lyubeznikMatching lyubeznikWitnessIdeal ord) 2 = 2 ∧
          morseRank lyubeznikWitnessIdeal
            (lyubeznikMatching lyubeznikWitnessIdeal ord) 3 = 0 := by
  let e := lyubeznikWitnessEquiv; let ord := linearOrderOfEquiv e; let _ := ord
  let g₀ := e 0; let g₁ := e 1; let g₂ := e 2
  have hcard : (minimalMonomialGenFinset lyubeznikWitnessIdeal).card = 3 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e.symm
  have hexh : ∀ m : minimalMonomialGenFinset lyubeznikWitnessIdeal,
      m = g₀ ∨ m = g₁ ∨ m = g₂ := fun m ↦ by
    obtain ⟨i, rfl⟩ := e.surjective m; fin_cases i <;> simp [g₀, g₁, g₂]
  obtain ⟨_, _, htop_card, hbot_card, _, hmatch_eq, hcrit_iff⟩ := lyubeznikWitness_match_and_crit
  let σ_bot : TaylorCell lyubeznikWitnessIdeal := {g₁, g₂}
  let σ_top : TaylorCell lyubeznikWitnessIdeal := {g₀, g₁, g₂}
  have hHom := isHomogeneousTaylorMatching_lyubeznikMatching (I := lyubeznikWitnessIdeal) ord
  have hcrit2 : criticalCellsOfCard lyubeznikWitnessIdeal
      (lyubeznikMatching lyubeznikWitnessIdeal ord) 2 =
        (Finset.univ.powersetCard 2).erase σ_bot := by
    ext σ; rw [mem_criticalCellsOfCard_iff, hcrit_iff, Finset.mem_erase, Finset.mem_powersetCard]
    refine ⟨fun ⟨hc2, _, hnb⟩ ↦ ⟨hnb, Finset.subset_univ σ, hc2⟩,
      fun ⟨hnb, _, hc2⟩ ↦ ⟨hc2, fun heq ↦ by have hc := heq ▸ hc2; omega, hnb⟩⟩
  have hbot_mem_pw : σ_bot ∈ (Finset.univ : Finset _).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hbot_card⟩
  have hrk2 : morseRank lyubeznikWitnessIdeal
      (lyubeznikMatching lyubeznikWitnessIdeal ord) 2 = 2 := by
    have her := Finset.card_erase_add_one hbot_mem_pw
    have hc32 : Nat.choose 3 2 = 3 := by decide
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, hcard, hc32] at her
    rw [morseRank_def, hcrit2]; omega
  have hcrit3 : criticalCellsOfCard lyubeznikWitnessIdeal
      (lyubeznikMatching lyubeznikWitnessIdeal ord) 3 = ∅ := by
    ext σ; rw [mem_criticalCellsOfCard_iff, hcrit_iff]
    simp only [Finset.notMem_empty, iff_false, not_and]; intro hc3 hne_top _
    refine hne_top (Finset.eq_of_subset_of_card_le (fun z _ ↦ ?_) (by rw [hc3, htop_card]))
    rcases hexh z with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact ⟨hcard, ord, σ_top, σ_bot, htop_card, hbot_card, hmatch_eq,
    by rw [hmatch_eq, Finset.card_singleton],
    morseRank_zero_of_ne_top lyubeznikWitnessIdeal_ne_top hHom,
    by rw [morseRank_one_of_ne_top lyubeznikWitnessIdeal_ne_top hHom, hcard], hrk2,
    by rw [morseRank_def, hcrit3, Finset.card_empty]⟩

end BenchmarkWitness

end MvPolynomial
