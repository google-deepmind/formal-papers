module

public import PaperLib.Combinatorics.Young.FrobeniusSymbol

/-!
# Konan's Generalized Mex--Frobenius Bijection

This module formalizes Konan's explicit size- and length-preserving bijection
$\mathsf{K}_r : \mathcal{M}_r \xrightarrow{\sim} \mathcal{F}_r$ between Young diagrams (and
integer partitions) whose shifted minimal excludant above $r$ has odd shift
$\mathrm{mex}_r(\gamma) - r$ and those avoiding $r$ in the top row of their Frobenius symbol.

## Main declarations

- `YoungDiagram.prependRows`, `YoungDiagram.konanStepK1`, `YoungDiagram.konanStepK2`,
  `YoungDiagram.konanFwdStep`, `YoungDiagram.konanStepU1`, `YoungDiagram.konanStepU2`,
  `YoungDiagram.konanBwdStep`:
  row-tail truncation, Konan's elementary forward moves (K1 and K2), and their explicit two-sided
  inverses (U1 and U2) on Konan states `(t, μ) : ℕ × YoungDiagram`.
- `YoungDiagram.konanFwdOrbit`, `YoungDiagram.konanBwdOrbit`, `YoungDiagram.konanMap`,
  `YoungDiagram.konanInv`, `YoungDiagram.konanEquiv`:
  Konan's forward orbit limit, backward orbit limit, forward map, inverse map, and bundled
  equivalence
  `{γ : YoungDiagram // γ.IsOddMexFrom r} ≃ {ν : YoungDiagram // ν.AvoidsFrobeniusTop r}`,
  together with `avoidsFrobeniusTop_konanMap`, `isOddMexFrom_konanInv`, `konanInv_konanMap`,
  `konanMap_konanInv`, `card_konanMap`, `colLen_zero_konanMap`, `card_konanInv`, and
  `colLen_zero_konanInv`.
- `Nat.Partition.konanEquiv`, `Nat.Partition.parts_card_konanEquiv`:
  the graded partition specialization preserving both size `n` and part count `parts.card`.
- `YoungDiagram.konanMap_eq_self_of_rowMult_eq_zero`,
  `YoungDiagram.konanInv_eq_self_of_rowMult_eq_zero`,
  `YoungDiagram.konanMap_eq_self_of_mexFrom_eq`,
  `YoungDiagram.konanInv_eq_self_of_mexFrom_eq`,
  `YoungDiagram.konanMap_two_four_four`,
  `YoungDiagram.konanMap_two_six_five_four_three`,
  `YoungDiagram.konanMap_two_witnesses`:
  fixed-point criteria and concrete orbit and positive/negative witnesses at `r = 2`.

## References

* Xiangyu Ding, Lisa Hui Sun, *A combinatorial proof for the positivity of the normalized Jacobi
  triple product tails*, arXiv:2606.27507 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset

namespace YoungDiagram

/-! ### Row-Tail Truncation and Prefix-Shift Surgery -/

private theorem rowLen_ofRowLensFin_val {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) {i : ℕ}
    (hi : i < n) : (ofRowLensFin f hf).rowLen i = f ⟨i, hi⟩ := rowLen_ofRowLensFin f hf ⟨i, hi⟩

private theorem pos_rowMult_rowLen_zero {μ : YoungDiagram} (hμ : 0 < μ.colLen 0) :
    0 < μ.rowMult (μ.rowLen 0) :=
  (rowMult_def μ (μ.rowLen 0)).symm ▸ Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hμ, rfl⟩⟩

private theorem rowLen_zero_of_pos_rowMult {μ : YoungDiagram} {k : ℕ} (hk : 0 < μ.rowMult k) :
    k ≤ μ.rowLen 0 := by by_contra! hlt; have := rowMult_eq_zero_of_rowLen_zero_lt hlt; omega

private theorem rowLen_zero_ne_of_rowMult_eq_zero {μ : YoungDiagram} {k : ℕ} (hk : 0 < k)
    (h0 : μ.rowMult k = 0) : μ.rowLen 0 ≠ k := fun heq ↦ by
  have hm := pos_rowMult_rowLen_zero (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (heq ▸ hk)))
  rw [heq, h0] at hm; exact lt_irrefl 0 hm

private theorem rowLen_zero_joinParts_one (p : ℕ) (β : YoungDiagram) :
    (joinParts (shiftedStaircase p 1) β).rowLen 0 = max (p + 1) (β.rowLen 0) := by
  set γ := joinParts (shiftedStaircase p 1) β
  have hp_le : p + 1 ≤ γ.rowLen 0 := rowLen_zero_of_pos_rowMult (by
    rw [rowMult_joinParts, rowMult_shiftedStaircase]; split_ifs <;> omega)
  have hβ_le : β.rowLen 0 ≤ γ.rowLen 0 := by
    rcases Nat.eq_zero_or_pos (β.colLen 0) with h0 | hpos
    · rw [rowLen_eq_zero_iff.mpr h0.le]; exact Nat.zero_le _
    · exact rowLen_zero_of_pos_rowMult (by
        rw [rowMult_joinParts]; have := pos_rowMult_rowLen_zero hpos; omega)
  refine le_antisymm ?_ (max_le hp_le hβ_le); by_contra! hlt
  have hm := pos_rowMult_rowLen_zero
    (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (lt_of_le_of_lt (by omega) hlt)))
  rw [rowMult_joinParts, rowMult_shiftedStaircase, ite_eq_right (by omega), zero_add,
    rowMult_eq_zero_of_rowLen_zero_lt (by omega)] at hm; exact lt_irrefl 0 hm

private theorem rowLen_zero_sdiffParts_le (α β : YoungDiagram) :
    (sdiffParts α β).rowLen 0 ≤ α.rowLen 0 := by
  by_contra! hlt
  have hm := pos_rowMult_rowLen_zero
    (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (lt_of_le_of_lt (Nat.zero_le _) hlt)))
  rw [rowMult_sdiffParts, rowMult_eq_zero_of_rowLen_zero_lt hlt, Nat.zero_sub] at hm
  exact lt_irrefl 0 hm

private theorem joinParts_one_sdiffParts (p : ℕ) {α : YoungDiagram} (hm : 0 < α.rowMult (p + 1)) :
    joinParts (shiftedStaircase p 1) (sdiffParts α (shiftedStaircase p 1)) = α :=
  joinParts_sdiffParts fun k ↦ by
    rw [rowMult_shiftedStaircase]; split_ifs with hk <;> [rw [show k = p + 1 by omega]; skip]
    · exact hm
    · exact Nat.zero_le _

/-- Antitonicity of prepending `m` decreasing rows `g` above a Young diagram `β`. -/
theorem prependRows_anti {m : ℕ} (g : ℕ → ℕ) (hg : ∀ i j, i ≤ j → j < m → g j ≤ g i)
    (β : YoungDiagram) (hle : ∀ i < m, β.rowLen 0 ≤ g i) :
    Antitone (fun k : Fin (m + β.colLen 0) ↦
      if (k : ℕ) < m then g k else β.rowLen ((k : ℕ) - m)) := by
  intro i j hij; dsimp only
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> simp only [hi, hj, ↓reduceIte]
  · exact hg i j hij hj
  · exact (β.rowLen_anti 0 _ (Nat.zero_le _)).trans (hle i hi)
  · exact absurd (Nat.lt_of_le_of_lt hij hj) hi
  · exact β.rowLen_anti _ _ (Nat.sub_le_sub_right hij m)

/-- Prepends `m` decreasing rows `g 0 ≥ ... ≥ g (m - 1)` above a Young diagram `β`. -/
def prependRows (m : ℕ) (g : ℕ → ℕ) (hg : ∀ i j, i ≤ j → j < m → g j ≤ g i)
    (β : YoungDiagram) (hle : ∀ i < m, β.rowLen 0 ≤ g i) : YoungDiagram :=
  ofRowLensFin _ (prependRows_anti g hg β hle)

section PrependRows
variable {m : ℕ} {g : ℕ → ℕ} {hg : ∀ i j, i ≤ j → j < m → g j ≤ g i}
  {β : YoungDiagram} {hle : ∀ i < m, β.rowLen 0 ≤ g i}

private theorem rowLen_prependRows_lt {i : ℕ} (hi : i < m) :
    (prependRows m g hg β hle).rowLen i = g i := by
  rw [prependRows, rowLen_ofRowLensFin_val _ _ (by omega)]; simp [hi]

private theorem rowLen_prependRows_ge {i : ℕ} (hi : m ≤ i) :
    (prependRows m g hg β hle).rowLen i = β.rowLen (i - m) := by
  by_cases hi' : i < m + β.colLen 0
  · rw [prependRows, rowLen_ofRowLensFin_val _ _ hi']; simp [Nat.not_lt.mpr hi]
  · rw [prependRows, rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi'),
      rowLen_eq_zero_iff.mpr (by omega)]

private theorem colLen_zero_prependRows (hpos : ∀ i < m, 0 < g i) :
    (prependRows m g hg β hle).colLen 0 = m + β.colLen 0 := by
  refine le_antisymm (colLen_zero_ofRowLensFin_le _ _) ?_
  rcases Nat.eq_zero_or_pos (m + β.colLen 0) with _ | _
  · omega
  · have hlast : 0 < (prependRows m g hg β hle).rowLen (m + β.colLen 0 - 1) := by
      by_cases hm : m + β.colLen 0 - 1 < m
      · rw [rowLen_prependRows_lt hm]; exact hpos _ hm
      · rw [rowLen_prependRows_ge (Nat.not_lt.mp hm)]
        exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlast); omega

private theorem card_prependRows :
    (prependRows m g hg β hle).card = (∑ i ∈ Finset.range m, g i) + β.card := by
  rw [prependRows, card_ofRowLensFin,
    Fin.sum_univ_eq_sum_range (fun k ↦ if k < m then g k else β.rowLen (k - m)),
    Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
  · rw [card_eq_sum_range_rowLen β le_rfl]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Nat.not_lt.mpr (Nat.le_add_right m i)]

private theorem dropRows_prependRows : (prependRows m g hg β hle).dropRows m = β :=
  rowLen_injective (funext fun i ↦ by
    rw [rowLen_dropRows, rowLen_prependRows_ge (Nat.le_add_right m i), Nat.add_sub_cancel_left])

private theorem rowMult_prependRows_of_ne (hpos : ∀ i < m, 0 < g i) {k : ℕ}
    (hk : ∀ i < m, g i ≠ k) : (prependRows m g hg β hle).rowMult k = β.rowMult k := by
  rw [rowMult_def, colLen_zero_prependRows hpos, rowMult_def]
  have hge : ∀ i, (prependRows m g hg β hle).rowLen i = k → m ≤ i := fun i hi ↦ by
    by_contra! hlt; rw [rowLen_prependRows_lt hlt] at hi; exact hk i hlt hi
  refine Finset.card_bij (fun i _ ↦ i - m) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ _ ↦ ?_)
    (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have him := hge i hi.2; rw [rowLen_prependRows_ge him] at hi; exact ⟨by omega, hi.2⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    have := hge i₁ hi₁.2; have := hge i₂ hi₂.2; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨m + j, ⟨by omega, by rw [rowLen_prependRows_ge (Nat.le_add_right m j),
      Nat.add_sub_cancel_left]; exact hj.2⟩, Nat.add_sub_cancel_left m j⟩
end PrependRows

private theorem card_split_dropRows {d : ℕ} {μ : YoungDiagram} (hd : d ≤ μ.colLen 0) :
    μ.card = (∑ i ∈ Finset.range d, μ.rowLen i) + (μ.dropRows d).card := by
  rw [card_eq_sum_range_rowLen μ le_rfl, show μ.colLen 0 = d + (μ.colLen 0 - d) by omega,
    Finset.sum_range_add]
  congr 1; rw [card_eq_sum_range_rowLen (μ.dropRows d) (by rw [colLen_dropRows])]
  exact Finset.sum_congr rfl fun i _ ↦ (rowLen_dropRows μ d i).symm

private theorem rowMult_dropRows_eq {μ : YoungDiagram} {d k : ℕ} (hk : ∀ i < d, k < μ.rowLen i) :
    (μ.dropRows d).rowMult k = μ.rowMult k := by
  by_cases hd : d ≤ μ.colLen 0
  · rw [rowMult_def, rowMult_def, colLen_dropRows]
    refine Finset.card_bij (fun i _ ↦ d + i) (fun i hi ↦ ?_) (fun _ _ _ _ _ ↦ by omega)
      (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨by omega, by simpa [rowLen_dropRows] using hi.2⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hjd : d ≤ j := by by_contra! hlt; have := hk j hlt; omega
      exact ⟨j - d, ⟨by omega, by rw [rowLen_dropRows, Nat.add_sub_cancel' hjd]; exact hj.2⟩,
        by omega⟩
  · rw [rowMult_def, colLen_dropRows, show μ.colLen 0 - d = 0 by omega, rowMult_def]
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi; have := hk i (by omega)
    omega

private theorem frobeniusCritIdx_le_colLen_zero (μ : YoungDiagram) (s : ℕ) :
    μ.frobeniusCritIdx s ≤ μ.colLen 0 := by
  rcases Nat.eq_zero_or_pos (μ.frobeniusCritIdx s) with _ | hpos
  · omega
  · have := lt_colLen_zero_of_mem (lt_frobeniusCritIdx_iff.mp (Nat.sub_lt hpos Nat.one_pos)); omega

private theorem rowLen_zero_ne_of_notMem_frobeniusTop {ν : YoungDiagram} {r : ℕ}
    (hν : r ∉ ν.frobeniusTop) : ν.rowLen 0 ≠ r + 1 := fun heq ↦ hν <| by
  rw [mem_frobeniusTop_iff_frobeniusCritIdx]
  have hpos : 0 < ν.frobeniusCritIdx r := lt_frobeniusCritIdx_iff_le_rowLen.mpr (by omega)
  have hnot : ¬ 1 < ν.frobeniusCritIdx r := fun hlt ↦ by
    have := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt; have := ν.rowLen_anti 0 1 (by omega); omega
  exact ⟨hpos, by rw [show ν.frobeniusCritIdx r = 1 by omega, heq]; omega⟩

private theorem frobeniusCritIdx_eq_of_bounds {μ : YoungDiagram} {s d : ℕ}
    (hlo : ∀ i < d, i + 1 + s ≤ μ.rowLen i) (hhi : μ.rowLen d ≤ d + s) :
    μ.frobeniusCritIdx s = d := by
  refine le_antisymm ?_ ?_ <;> by_contra! hlt
  · have := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt
    have := μ.rowLen_anti d (μ.frobeniusCritIdx s - 1) (by omega); omega
  · exact absurd (lt_frobeniusCritIdx_iff_le_rowLen.mpr (hlo _ hlt)) (lt_irrefl _)

/-- Antitonicity of the decremented prefix in `YoungDiagram.decPre`. -/
theorem decPre_hg {m x : ℕ} {μ : YoungDiagram} (hge : ∀ i < m, x + 1 ≤ μ.rowLen i) :
    ∀ i j, i ≤ j →
      (if j < m then μ.rowLen j - 1 else x) ≤ (if i < m then μ.rowLen i - 1 else x) := by
  intro i j hij
  by_cases hi : i < m <;> by_cases hjm : j < m <;> simp only [hi, hjm, ↓reduceIte]
  · exact Nat.sub_le_sub_right (μ.rowLen_anti i j hij) 1
  · have := hge i hi; omega
  · omega
  · exact le_rfl

/-- Tail lower bound for the decremented prefix in `YoungDiagram.decPre`. -/
theorem decPre_hle {m x : ℕ} {μ β : YoungDiagram} (hge : ∀ i < m, x + 1 ≤ μ.rowLen i)
    (hβ : β.rowLen 0 ≤ x) (i : ℕ) :
    β.rowLen 0 ≤ if i < m then μ.rowLen i - 1 else x := by
  split_ifs with hi <;> [have := hge i hi; skip] <;> omega

/-- Replaces the first `m` rows of `μ` by `μ.rowLen 0 + 1, ..., μ.rowLen (m - 1) + 1` above `β`. -/
def incPre (m : ℕ) (μ β : YoungDiagram) (hle : ∀ i < m, β.rowLen 0 ≤ μ.rowLen i + 1) :
    YoungDiagram :=
  prependRows m (fun i ↦ μ.rowLen i + 1)
    (fun i j hij _ ↦ Nat.add_le_add_right (μ.rowLen_anti i j hij) 1) β hle

/-- Replaces the first `m` rows of `μ` by `μ.rowLen 0 - 1, ..., μ.rowLen (m - 1) - 1`, followed by
a row of length `x`, above `β`. -/
def decPre (m x : ℕ) (μ β : YoungDiagram) (hge : ∀ i < m, x + 1 ≤ μ.rowLen i)
    (hβ : β.rowLen 0 ≤ x) : YoungDiagram :=
  prependRows (m + 1) (fun i ↦ if i < m then μ.rowLen i - 1 else x)
    (fun i j hij _ ↦ decPre_hg hge i j hij) β (fun i _ ↦ decPre_hle hge hβ i)

private theorem incPre_props {m : ℕ} {μ β : YoungDiagram}
    (hle : ∀ i < m, β.rowLen 0 ≤ μ.rowLen i + 1) (hm : m ≤ μ.colLen 0) :
    let ν := incPre m μ β hle
    (∀ i < m, ν.rowLen i = μ.rowLen i + 1) ∧ (∀ i, m ≤ i → ν.rowLen i = β.rowLen (i - m)) ∧
      ν.colLen 0 = m + β.colLen 0 ∧
      ν.card + (μ.dropRows m).card = μ.card + m + β.card ∧ ν.dropRows m = β := by
  refine ⟨fun _ hi ↦ rowLen_prependRows_lt hi, fun _ hi ↦ rowLen_prependRows_ge hi,
    colLen_zero_prependRows fun _ _ ↦ Nat.succ_pos _, ?_, dropRows_prependRows⟩
  rw [incPre, card_prependRows, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one, card_split_dropRows hm]; omega

private theorem decPre_props {m x : ℕ} {μ β : YoungDiagram}
    (hge : ∀ i < m, x + 1 ≤ μ.rowLen i) (hβ : β.rowLen 0 ≤ x) (hx : 0 < x)
    (hm : m ≤ μ.colLen 0) :
    let ν := decPre m x μ β hge hβ
    (∀ i < m, ν.rowLen i = μ.rowLen i - 1) ∧ ν.rowLen m = x ∧
      (∀ i, m + 1 ≤ i → ν.rowLen i = β.rowLen (i - (m + 1))) ∧
      ν.colLen 0 = m + 1 + β.colLen 0 ∧
      ν.card + m + (μ.dropRows m).card = μ.card + x + β.card ∧ ν.dropRows (m + 1) = β := by
  refine ⟨fun i hi ↦ by rw [decPre, rowLen_prependRows_lt (by omega)]; simp [hi],
    by rw [decPre, rowLen_prependRows_lt (Nat.lt_succ_self m)]; simp,
    fun _ hi ↦ rowLen_prependRows_ge hi,
    colLen_zero_prependRows fun i _ ↦ by split_ifs with hi <;> [have := hge i hi; skip] <;> omega,
    ?_, dropRows_prependRows⟩
  rw [decPre, card_prependRows, Finset.sum_range_succ, ite_eq_right (lt_irrefl m)]
  have hsum1 : ∑ i ∈ Finset.range m, (if i < m then μ.rowLen i - 1 else x) =
      ∑ i ∈ Finset.range m, (μ.rowLen i - 1) :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi)
  have hsum2 : (∑ i ∈ Finset.range m, (μ.rowLen i - 1)) + m =
      ∑ i ∈ Finset.range m, μ.rowLen i := by
    have h1 : ∀ i ∈ Finset.range m, (μ.rowLen i - 1) + 1 = μ.rowLen i := fun i hi ↦ by
      have := hge i (Finset.mem_range.mp hi); omega
    rw [← Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  rw [hsum1, card_split_dropRows hm]; omega

private theorem rowMult_decPre_of_lt {m x k : ℕ} {μ β : YoungDiagram}
    (hge : ∀ i < m, x + 1 ≤ μ.rowLen i) (hβ : β.rowLen 0 ≤ x) (hk : k < x) :
    (decPre m x μ β hge hβ).rowMult k = β.rowMult k :=
  rowMult_prependRows_of_ne (fun i _ ↦ by split_ifs with hi <;> [have := hge i hi; skip] <;> omega)
    fun i _ ↦ by split_ifs with hi <;> [have := hge i hi; skip] <;> omega

/-! ### Konan's Four Elementary Moves (K1, K2, U1, U2) -/

private theorem two_le_crit_of_mem {s : ℕ} {μ : YoungDiagram} (hs : s ∈ μ.frobeniusTop)
    (hinv : μ.rowLen 0 ≠ s + 1) : 2 ≤ μ.frobeniusCritIdx s := by
  obtain ⟨_, hrow⟩ := mem_frobeniusTop_iff_frobeniusCritIdx.mp hs
  by_contra! hlt; rw [show μ.frobeniusCritIdx s = 1 by omega, Nat.sub_self] at hrow
  exact hinv (by omega)

private theorem crit_ge_of_notMem {s : ℕ} {μ : YoungDiagram} (hnot : s ∉ μ.frobeniusTop)
    {i : ℕ} (hi : i < μ.frobeniusCritIdx s) : μ.frobeniusCritIdx s + s + 1 ≤ μ.rowLen i := by
  set d := μ.frobeniusCritIdx s
  have := lt_frobeniusCritIdx_iff_le_rowLen.mp (by omega : d - 1 < d)
  have hne : μ.rowLen (d - 1) ≠ d + s := fun heq ↦
    hnot (mem_frobeniusTop_iff_frobeniusCritIdx.mpr ⟨by omega, heq⟩)
  have := μ.rowLen_anti i (d - 1) (by omega); omega

private theorem rowLen_crit_le (μ : YoungDiagram) (s : ℕ) :
    μ.rowLen (μ.frobeniusCritIdx s) ≤ μ.frobeniusCritIdx s + s := by
  by_contra! hlt
  exact lt_irrefl (μ.frobeniusCritIdx s) (lt_frobeniusCritIdx_iff_le_rowLen.mpr (by omega))

/-- Antitonicity bound for `YoungDiagram.konanStepK1`. -/
theorem konanStepK1_hle {s : ℕ} {μ : YoungDiagram} (hs : s ∈ μ.frobeniusTop)
    (hinv : μ.rowLen 0 ≠ s + 1) (i : ℕ) (hi : i < μ.frobeniusCritIdx s - 1) :
    (joinParts (shiftedStaircase s 1) (μ.dropRows (μ.frobeniusCritIdx s))).rowLen 0 ≤
      μ.rowLen i + 1 := by
  have hd2 := two_le_crit_of_mem hs hinv
  have hrow_d1 := (mem_frobeniusTop_iff_frobeniusCritIdx.mp hs).2
  have hle_crit := rowLen_crit_le μ s
  rw [rowLen_zero_joinParts_one, rowLen_dropRows, add_zero]
  have := μ.rowLen_anti i (μ.frobeniusCritIdx s - 1) (by omega); omega

/-- **Konan move K1** at parameter `s`: deletes the critical part `d + s`
(`d = μ.frobeniusCritIdx s ≥ 2`), increments the first `d - 1` parts by `1`, and inserts `s + 1`
when `s ∈ μ.frobeniusTop` and `μ.rowLen 0 ≠ s + 1` (identity otherwise). -/
def konanStepK1 (s : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if h : s ∈ μ.frobeniusTop ∧ μ.rowLen 0 ≠ s + 1 then
    incPre (μ.frobeniusCritIdx s - 1) μ
      (joinParts (shiftedStaircase s 1) (μ.dropRows (μ.frobeniusCritIdx s)))
      (konanStepK1_hle h.1 h.2)
  else μ

/-- Definitional unfolding of `YoungDiagram.konanStepK1`. -/
theorem konanStepK1_def (s : ℕ) (μ : YoungDiagram) : konanStepK1 s μ =
    if h : s ∈ μ.frobeniusTop ∧ μ.rowLen 0 ≠ s + 1 then
      incPre (μ.frobeniusCritIdx s - 1) μ
        (joinParts (shiftedStaircase s 1) (μ.dropRows (μ.frobeniusCritIdx s)))
        (konanStepK1_hle h.1 h.2)
    else μ := rfl

/-- Specification of `YoungDiagram.konanStepK1` via row lengths on its active domain. -/
theorem rowLen_konanStepK1 {s : ℕ} {μ : YoungDiagram} (hs : s ∈ μ.frobeniusTop)
    (hinv : μ.rowLen 0 ≠ s + 1) (i : ℕ) : (konanStepK1 s μ).rowLen i =
      if i < μ.frobeniusCritIdx s - 1 then μ.rowLen i + 1
      else (joinParts (shiftedStaircase s 1) (μ.dropRows (μ.frobeniusCritIdx s))).rowLen
        (i - (μ.frobeniusCritIdx s - 1)) := by
  rw [konanStepK1, dite_eq_left ⟨hs, hinv⟩, incPre]
  split_ifs with hi <;> [exact rowLen_prependRows_lt hi; exact rowLen_prependRows_ge (by omega)]

/-- Antitonicity bound for `YoungDiagram.konanStepK2`. -/
theorem konanStepK2_hβ {s : ℕ} {μ : YoungDiagram} (hs2 : 2 ≤ s) :
    (joinParts (shiftedStaircase (s - 2) 1) (μ.dropRows (μ.frobeniusCritIdx s))).rowLen 0 ≤
      μ.frobeniusCritIdx s + s := by
  rw [rowLen_zero_joinParts_one, rowLen_dropRows, add_zero]
  exact max_le (by omega) (rowLen_crit_le μ s)

/-- Strict lower bound on the top rows in `YoungDiagram.konanStepK2`. -/
theorem konanStepK2_hge {s : ℕ} {μ : YoungDiagram} (hnot : s ∉ μ.frobeniusTop)
    (i : ℕ) (hi : i < μ.frobeniusCritIdx s) : μ.frobeniusCritIdx s + s + 1 ≤ μ.rowLen i :=
  crit_ge_of_notMem hnot hi

/-- **Konan move K2** at parameter `s`: decrements the first `d = μ.frobeniusCritIdx s` parts by
`1` and inserts `d + s` and `s - 1` when `s ∉ μ.frobeniusTop` and `2 ≤ s` (identity otherwise). -/
def konanStepK2 (s : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if h : s ∉ μ.frobeniusTop ∧ 2 ≤ s then
    decPre (μ.frobeniusCritIdx s) (μ.frobeniusCritIdx s + s) μ
      (joinParts (shiftedStaircase (s - 2) 1) (μ.dropRows (μ.frobeniusCritIdx s)))
      (konanStepK2_hge h.1) (konanStepK2_hβ h.2)
  else μ

/-- Definitional unfolding of `YoungDiagram.konanStepK2`. -/
theorem konanStepK2_def (s : ℕ) (μ : YoungDiagram) : konanStepK2 s μ =
    if h : s ∉ μ.frobeniusTop ∧ 2 ≤ s then
      decPre (μ.frobeniusCritIdx s) (μ.frobeniusCritIdx s + s) μ
        (joinParts (shiftedStaircase (s - 2) 1) (μ.dropRows (μ.frobeniusCritIdx s)))
        (konanStepK2_hge h.1) (konanStepK2_hβ h.2)
    else μ := rfl

/-- Specification of `YoungDiagram.konanStepK2` via row lengths on its active domain. -/
theorem rowLen_konanStepK2 {s : ℕ} {μ : YoungDiagram} (hnot : s ∉ μ.frobeniusTop)
    (hs2 : 2 ≤ s) (i : ℕ) : (konanStepK2 s μ).rowLen i =
      if i < μ.frobeniusCritIdx s then μ.rowLen i - 1
      else if i = μ.frobeniusCritIdx s then μ.frobeniusCritIdx s + s
      else (joinParts (shiftedStaircase (s - 2) 1) (μ.dropRows (μ.frobeniusCritIdx s))).rowLen
        (i - (μ.frobeniusCritIdx s + 1)) := by
  rw [konanStepK2, dite_eq_left ⟨hnot, hs2⟩, decPre]
  rcases lt_trichotomy i (μ.frobeniusCritIdx s) with hi | rfl | hi
  · rw [rowLen_prependRows_lt (by omega)]; simp [hi]
  · rw [rowLen_prependRows_lt (Nat.lt_succ_self _)]; simp
  · rw [rowLen_prependRows_ge (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Single forward Konan step on `(t, μ) : ℕ × YoungDiagram` at parameter `r`. -/
def konanFwdStep (r : ℕ) (state : ℕ × YoungDiagram) : ℕ × YoungDiagram :=
  if r + 2 * state.1 ∈ state.2.frobeniusTop then (state.1, konanStepK1 (r + 2 * state.1) state.2)
  else if 1 ≤ state.1 then (state.1 - 1, konanStepK2 (r + 2 * state.1) state.2)
  else state

/-- Definitional unfolding of `YoungDiagram.konanFwdStep`. -/
theorem konanFwdStep_def (r : ℕ) (state : ℕ × YoungDiagram) : konanFwdStep r state =
    if r + 2 * state.1 ∈ state.2.frobeniusTop then (state.1, konanStepK1 (r + 2 * state.1) state.2)
    else if 1 ≤ state.1 then (state.1 - 1, konanStepK2 (r + 2 * state.1) state.2)
    else state := rfl

/-- Antitonicity bound for `YoungDiagram.konanStepU1`. -/
theorem konanStepU1_hβ (s : ℕ) (μ : YoungDiagram) :
    (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1)).rowLen 0 ≤
      μ.frobeniusCritIdx (s + 1) + s + 1 := by
  have h1 := rowLen_zero_sdiffParts_le (μ.dropRows (μ.frobeniusCritIdx (s + 1)))
    (shiftedStaircase s 1)
  rw [rowLen_dropRows, add_zero] at h1; have := rowLen_crit_le μ (s + 1); omega

/-- Strict lower bound on the top rows in `YoungDiagram.konanStepU1`. -/
theorem konanStepU1_hge {s : ℕ} {μ : YoungDiagram} (hnot : s + 1 ∉ μ.frobeniusTop)
    (i : ℕ) (hi : i < μ.frobeniusCritIdx (s + 1)) :
    (μ.frobeniusCritIdx (s + 1) + s + 1) + 1 ≤ μ.rowLen i := by
  have := crit_ge_of_notMem hnot hi; omega

/-- **Konan inverse move U1** at parameter `s` (inverse to `konanStepK1 s`): removes one part
`s + 1`, decrements the first `e = μ.frobeniusCritIdx (s + 1)` parts by `1`, and inserts
`e + s + 1` when `0 < μ.rowMult (s + 1)`, `s + 1 ∉ μ.frobeniusTop`, and `μ.rowLen 0 ≠ s + 1`. -/
def konanStepU1 (s : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if h : 0 < μ.rowMult (s + 1) ∧ s + 1 ∉ μ.frobeniusTop ∧ μ.rowLen 0 ≠ s + 1 then
    decPre (μ.frobeniusCritIdx (s + 1)) (μ.frobeniusCritIdx (s + 1) + s + 1) μ
      (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1))
      (konanStepU1_hge h.2.1) (konanStepU1_hβ s μ)
  else μ

/-- Definitional unfolding of `YoungDiagram.konanStepU1`. -/
theorem konanStepU1_def (s : ℕ) (μ : YoungDiagram) : konanStepU1 s μ =
    if h : 0 < μ.rowMult (s + 1) ∧ s + 1 ∉ μ.frobeniusTop ∧ μ.rowLen 0 ≠ s + 1 then
      decPre (μ.frobeniusCritIdx (s + 1)) (μ.frobeniusCritIdx (s + 1) + s + 1) μ
        (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1))
        (konanStepU1_hge h.2.1) (konanStepU1_hβ s μ)
    else μ := rfl

/-- Specification of `YoungDiagram.konanStepU1` via row lengths on its active domain. -/
theorem rowLen_konanStepU1 {s : ℕ} {μ : YoungDiagram} (hm : 0 < μ.rowMult (s + 1))
    (hnot : s + 1 ∉ μ.frobeniusTop) (hinv : μ.rowLen 0 ≠ s + 1) (i : ℕ) :
    (konanStepU1 s μ).rowLen i =
      if i < μ.frobeniusCritIdx (s + 1) then μ.rowLen i - 1
      else if i = μ.frobeniusCritIdx (s + 1) then μ.frobeniusCritIdx (s + 1) + s + 1
      else (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1)).rowLen
        (i - (μ.frobeniusCritIdx (s + 1) + 1)) := by
  rw [konanStepU1, dite_eq_left ⟨hm, hnot, hinv⟩, decPre]
  rcases lt_trichotomy i (μ.frobeniusCritIdx (s + 1)) with hi | rfl | hi
  · rw [rowLen_prependRows_lt (by omega)]; simp [hi]
  · rw [rowLen_prependRows_lt (Nat.lt_succ_self _)]; simp
  · rw [rowLen_prependRows_ge (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Antitonicity bound for `YoungDiagram.konanStepU2`. -/
theorem konanStepU2_hle {s : ℕ} {μ : YoungDiagram} (hmem : s + 1 ∈ μ.frobeniusTop)
    (i : ℕ) (hi : i < μ.frobeniusCritIdx (s + 1) - 1) :
    (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1)).rowLen 0 ≤
      μ.rowLen i + 1 := by
  have hrow_e1 := (mem_frobeniusTop_iff_frobeniusCritIdx.mp hmem).2
  have hsdiff : (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1)))
      (shiftedStaircase s 1)).rowLen 0 ≤ μ.rowLen (μ.frobeniusCritIdx (s + 1)) := by
    simpa [rowLen_dropRows] using
      rowLen_zero_sdiffParts_le (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1)
  have := μ.rowLen_anti (μ.frobeniusCritIdx (s + 1) - 1) (μ.frobeniusCritIdx (s + 1)) (by omega)
  have := μ.rowLen_anti i (μ.frobeniusCritIdx (s + 1) - 1) (by omega); omega

/-- **Konan inverse move U2** at parameter `s` (inverse to `konanStepK2 (s + 2)`): removes the
critical part `e + s + 1` (`e = μ.frobeniusCritIdx (s + 1) ≥ 1`) and one part `s + 1`, and
increments the first `e - 1` parts by `1` when `0 < μ.rowMult (s + 1)` and `s + 1 ∈ μ.frobeniusTop`.
-/
def konanStepU2 (s : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if h : 0 < μ.rowMult (s + 1) ∧ s + 1 ∈ μ.frobeniusTop then
    incPre (μ.frobeniusCritIdx (s + 1) - 1) μ
      (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1))
      (konanStepU2_hle h.2)
  else μ

/-- Definitional unfolding of `YoungDiagram.konanStepU2`. -/
theorem konanStepU2_def (s : ℕ) (μ : YoungDiagram) : konanStepU2 s μ =
    if h : 0 < μ.rowMult (s + 1) ∧ s + 1 ∈ μ.frobeniusTop then
      incPre (μ.frobeniusCritIdx (s + 1) - 1) μ
        (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1))
        (konanStepU2_hle h.2)
    else μ := rfl

/-- Specification of `YoungDiagram.konanStepU2` via row lengths on its active domain. -/
theorem rowLen_konanStepU2 {s : ℕ} {μ : YoungDiagram} (hm : 0 < μ.rowMult (s + 1))
    (hmem : s + 1 ∈ μ.frobeniusTop) (i : ℕ) : (konanStepU2 s μ).rowLen i =
      if i < μ.frobeniusCritIdx (s + 1) - 1 then μ.rowLen i + 1
      else (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1)).rowLen
        (i - (μ.frobeniusCritIdx (s + 1) - 1)) := by
  rw [konanStepU2, dite_eq_left ⟨hm, hmem⟩, incPre]
  split_ifs with hi <;> [exact rowLen_prependRows_lt hi; exact rowLen_prependRows_ge (by omega)]

/-- Single backward Konan step on `(t, μ) : ℕ × YoungDiagram` at parameter `r`. -/
def konanBwdStep (r : ℕ) (state : ℕ × YoungDiagram) : ℕ × YoungDiagram :=
  if 0 < state.2.rowMult (r + 2 * state.1 + 1) then
    if r + 2 * state.1 + 1 ∈ state.2.frobeniusTop then
      (state.1 + 1, konanStepU2 (r + 2 * state.1) state.2)
    else (state.1, konanStepU1 (r + 2 * state.1) state.2)
  else state

/-- Definitional unfolding of `YoungDiagram.konanBwdStep`. -/
theorem konanBwdStep_def (r : ℕ) (state : ℕ × YoungDiagram) : konanBwdStep r state =
    if 0 < state.2.rowMult (r + 2 * state.1 + 1) then
      if r + 2 * state.1 + 1 ∈ state.2.frobeniusTop then
        (state.1 + 1, konanStepU2 (r + 2 * state.1) state.2)
      else (state.1, konanStepU1 (r + 2 * state.1) state.2)
    else state := rfl

/-! ### Step Properties, Invariants, and Two-Sided Step Inverses -/

private theorem incStep_crit {m s : ℕ} {μ μ' β : YoungDiagram}
    (hlo : ∀ i < m, i + s + 1 ≤ μ.rowLen i) (hge : ∀ i < m, m + s + 1 ≤ μ.rowLen i)
    (hβ : β.rowLen 0 ≤ m + (s + 1))
    (hrow_lt : ∀ i < m, μ'.rowLen i = μ.rowLen i + 1) (hrow_m : μ'.rowLen m = β.rowLen 0) :
    μ'.frobeniusCritIdx (s + 1) = m ∧ s + 1 ∉ μ'.frobeniusTop := by
  have hcrit : μ'.frobeniusCritIdx (s + 1) = m := frobeniusCritIdx_eq_of_bounds
    (fun i hi ↦ by rw [hrow_lt i hi]; have := hlo i hi; omega) (by rw [hrow_m]; omega)
  refine ⟨hcrit, ?_⟩
  rw [mem_frobeniusTop_iff_frobeniusCritIdx, hcrit]; rintro ⟨hm_pos, hrow⟩
  rw [hrow_lt (m - 1) (by omega)] at hrow; have := hge (m - 1) (by omega); omega

private theorem decStep_crit {m s : ℕ} {μ μ' β : YoungDiagram} (hs : 1 ≤ s)
    (hlo : ∀ i < m, i + 1 + s ≤ μ.rowLen i) (hβ : β.rowLen 0 ≤ m + s)
    (hrow_lt : ∀ i < m, μ'.rowLen i = μ.rowLen i - 1)
    (hrow_m : μ'.rowLen m = m + s) (hrow_m1 : μ'.rowLen (m + 1) = β.rowLen 0) :
    μ'.frobeniusCritIdx (s - 1) = m + 1 ∧ s - 1 ∈ μ'.frobeniusTop := by
  have hcrit : μ'.frobeniusCritIdx (s - 1) = m + 1 :=
    frobeniusCritIdx_eq_of_bounds (fun i hi ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [hrow_lt i hilt]; have := hlo i hilt; omega
      · rw [hrow_m]; omega) (by rw [hrow_m1]; omega)
  exact ⟨hcrit, mem_frobeniusTop_iff_frobeniusCritIdx.mpr
    ⟨by omega, by rw [hcrit, Nat.add_sub_cancel, hrow_m]; omega⟩⟩

private theorem sdiff_drop_props {μ : YoungDiagram} {e p : ℕ}
    (hm : 0 < (μ.dropRows e).rowMult (p + 1)) :
    let β := sdiffParts (μ.dropRows e) (shiftedStaircase p 1)
    joinParts (shiftedStaircase p 1) β = μ.dropRows e ∧ 1 + β.colLen 0 = μ.colLen 0 - e ∧
      (p + 1) + β.card = (μ.dropRows e).card := by
  have hj := joinParts_one_sdiffParts p hm
  refine ⟨hj, ?_, ?_⟩
  · have hc := congrArg (fun d : YoungDiagram ↦ d.colLen 0) hj
    rwa [colLen_zero_joinParts, colLen_zero_shiftedStaircase, colLen_dropRows] at hc
  · have hc := congrArg YoungDiagram.card hj
    rw [card_joinParts, card_shiftedStaircase] at hc; norm_num [Nat.choose] at hc; exact hc

private theorem card_dropRows_pred {d : ℕ} {μ : YoungDiagram} (hd : 0 < d) (hcol : d ≤ μ.colLen 0) :
    (μ.dropRows (d - 1)).card = μ.rowLen (d - 1) + (μ.dropRows d).card := by
  have h1 := card_split_dropRows (μ := μ) (d := d - 1) (by omega)
  have h2 := card_split_dropRows hcol
  have hsum : ∑ i ∈ Finset.range d, μ.rowLen i =
      (∑ i ∈ Finset.range (d - 1), μ.rowLen i) + μ.rowLen (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ]
  omega

private theorem konanStepK1_props {s : ℕ} {μ : YoungDiagram} (hs : s ∈ μ.frobeniusTop)
    (hinv : μ.rowLen 0 ≠ s + 1) :
    let μ' := konanStepK1 s μ
    μ'.rowLen 0 ≠ s + 1 ∧ μ'.card = μ.card ∧ μ'.colLen 0 = μ.colLen 0 ∧
      μ'.frobeniusCritIdx (s + 1) = μ.frobeniusCritIdx s - 1 ∧ s + 1 ∉ μ'.frobeniusTop ∧
      μ'.rowMult (s + 1) = μ.rowMult (s + 1) + 1 ∧
      μ'.dropRows (μ.frobeniusCritIdx s - 1) =
        joinParts (shiftedStaircase s 1) (μ.dropRows (μ.frobeniusCritIdx s)) := by
  have hd2 := two_le_crit_of_mem hs hinv
  have hrow_d1 := (mem_frobeniusTop_iff_frobeniusCritIdx.mp hs).2
  have hd_col := frobeniusCritIdx_le_colLen_zero μ s
  have hβ_row0 : (joinParts (shiftedStaircase s 1)
      (μ.dropRows (μ.frobeniusCritIdx s))).rowLen 0 ≤ (μ.frobeniusCritIdx s - 1) + (s + 1) := by
    rw [rowLen_zero_joinParts_one, rowLen_dropRows, add_zero,
      show (μ.frobeniusCritIdx s - 1) + (s + 1) = μ.frobeniusCritIdx s + s by omega]
    exact max_le (by omega) (rowLen_crit_le μ s)
  have hK1 : konanStepK1 s μ = incPre (μ.frobeniusCritIdx s - 1) μ
      (joinParts (shiftedStaircase s 1) (μ.dropRows (μ.frobeniusCritIdx s)))
      (konanStepK1_hle hs hinv) := dite_eq_left ⟨hs, hinv⟩
  have ⟨hrow_lt, hrow_ge, hcol', hcard', hdrop'⟩ :=
    incPre_props (konanStepK1_hle hs hinv) (by omega)
  rw [← hK1] at hrow_lt hrow_ge hcol' hcard' hdrop'
  have ⟨hcrit', hnot'⟩ := incStep_crit (m := μ.frobeniusCritIdx s - 1) (s := s)
    (fun i hi ↦ by
      have := lt_frobeniusCritIdx_iff_le_rowLen.mp (by omega : i < μ.frobeniusCritIdx s); omega)
    (fun i hi ↦ by have := μ.rowLen_anti i (μ.frobeniusCritIdx s - 1) (by omega); omega)
    hβ_row0 hrow_lt (by simpa using hrow_ge (μ.frobeniusCritIdx s - 1) le_rfl)
  refine ⟨?_, ?_, ?_, hcrit', hnot', ?_, hdrop'⟩
  · rw [hrow_lt 0 (by omega)]; have := μ.rowLen_anti 0 (μ.frobeniusCritIdx s - 1) (Nat.zero_le _)
    omega
  · have := card_dropRows_pred (by omega : 0 < μ.frobeniusCritIdx s) hd_col
    rw [card_joinParts, card_shiftedStaircase] at hcard'; norm_num [Nat.choose] at hcard'; omega
  · rw [colLen_zero_joinParts, colLen_zero_shiftedStaircase, colLen_dropRows] at hcol'; omega
  · rw [hK1, incPre, rowMult_prependRows_of_ne (fun _ _ ↦ Nat.succ_pos _) fun i hi ↦ by
        have := μ.rowLen_anti i (μ.frobeniusCritIdx s - 1) (by omega); omega,
      rowMult_joinParts, rowMult_shiftedStaircase, ite_eq_left (by omega),
      rowMult_dropRows_eq fun i hi ↦ by
        have := μ.rowLen_anti i (μ.frobeniusCritIdx s - 1) (by omega); omega, add_comm]

private theorem konanStepK2_props {s : ℕ} {μ : YoungDiagram} (hnot : s ∉ μ.frobeniusTop)
    (hs2 : 2 ≤ s) :
    let μ' := konanStepK2 s μ
    μ'.rowLen 0 ≠ (s - 2) + 1 ∧ μ'.card = μ.card + (2 * s - 1) ∧
      μ'.colLen 0 = μ.colLen 0 + 2 ∧ μ'.frobeniusCritIdx (s - 1) = μ.frobeniusCritIdx s + 1 ∧
      s - 1 ∈ μ'.frobeniusTop ∧ 0 < μ'.rowMult (s - 1) ∧
      μ'.dropRows (μ.frobeniusCritIdx s + 1) =
        joinParts (shiftedStaircase (s - 2) 1) (μ.dropRows (μ.frobeniusCritIdx s)) := by
  have hd_col := frobeniusCritIdx_le_colLen_zero μ s
  have hK2 : konanStepK2 s μ = decPre (μ.frobeniusCritIdx s) (μ.frobeniusCritIdx s + s) μ
      (joinParts (shiftedStaircase (s - 2) 1) (μ.dropRows (μ.frobeniusCritIdx s)))
      (konanStepK2_hge hnot) (konanStepK2_hβ hs2) := dite_eq_left ⟨hnot, hs2⟩
  have ⟨hrow_lt, hrow_d, hrow_ge, hcol', hcard', hdrop'⟩ :=
    decPre_props (konanStepK2_hge hnot) (konanStepK2_hβ hs2) (by omega) hd_col
  rw [← hK2] at hrow_lt hrow_d hrow_ge hcol' hcard' hdrop'
  have ⟨hcrit', hmem'⟩ := decStep_crit (by omega)
    (fun i hi ↦ lt_frobeniusCritIdx_iff_le_rowLen.mp hi) (konanStepK2_hβ hs2) hrow_lt hrow_d
    (by simpa using hrow_ge (μ.frobeniusCritIdx s + 1) le_rfl)
  refine ⟨by have := (konanStepK2 s μ).rowLen_anti 0 (μ.frobeniusCritIdx s) (Nat.zero_le _); omega,
    ?_, ?_, hcrit', hmem', ?_, hdrop'⟩
  · rw [card_joinParts, card_shiftedStaircase] at hcard'; norm_num [Nat.choose] at hcard'; omega
  · rw [colLen_zero_joinParts, colLen_zero_shiftedStaircase, colLen_dropRows] at hcol'; omega
  · rw [hK2, rowMult_decPre_of_lt _ _ (by omega), rowMult_joinParts, rowMult_shiftedStaircase,
      ite_eq_left (by omega)]; omega

private theorem konanStepU1_props {s : ℕ} {μ : YoungDiagram} (hm : 0 < μ.rowMult (s + 1))
    (hnot : s + 1 ∉ μ.frobeniusTop) (hinv : μ.rowLen 0 ≠ s + 1) :
    let μ₀ := konanStepU1 s μ
    μ₀.rowLen 0 ≠ s + 1 ∧ μ₀.card = μ.card ∧ μ₀.colLen 0 = μ.colLen 0 ∧
      μ₀.frobeniusCritIdx s = μ.frobeniusCritIdx (s + 1) + 1 ∧ s ∈ μ₀.frobeniusTop ∧
      μ₀.rowMult (s + 1) = μ.rowMult (s + 1) - 1 ∧
      joinParts (shiftedStaircase s 1) (μ₀.dropRows (μ.frobeniusCritIdx (s + 1) + 1)) =
        μ.dropRows (μ.frobeniusCritIdx (s + 1)) := by
  have he1 : 1 ≤ μ.frobeniusCritIdx (s + 1) :=
    lt_frobeniusCritIdx_iff_le_rowLen.mpr (by have := rowLen_zero_of_pos_rowMult hm; omega)
  have he_col := frobeniusCritIdx_le_colLen_zero μ (s + 1)
  have ⟨hj_drop, hβ_col, hβ_card⟩ := sdiff_drop_props (μ := μ) (e := μ.frobeniusCritIdx (s + 1))
    (p := s) (by rw [rowMult_dropRows_eq fun i hi ↦ by have := crit_ge_of_notMem hnot hi; omega]
                 exact hm)
  have hU1 : konanStepU1 s μ = decPre (μ.frobeniusCritIdx (s + 1))
      (μ.frobeniusCritIdx (s + 1) + s + 1) μ
      (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1))
      (konanStepU1_hge hnot) (konanStepU1_hβ s μ) := dite_eq_left ⟨hm, hnot, hinv⟩
  have ⟨hrow_lt, hrow_e, hrow_ge, hcol', hcard', hdrop'⟩ :=
    decPre_props (konanStepU1_hge hnot) (konanStepU1_hβ s μ) (by omega) he_col
  rw [← hU1] at hrow_lt hrow_e hrow_ge hcol' hcard' hdrop'
  have ⟨hcrit', hmem'⟩ := decStep_crit (m := μ.frobeniusCritIdx (s + 1)) (s := s + 1) (by omega)
    (fun i hi ↦ lt_frobeniusCritIdx_iff_le_rowLen.mp hi) (by have := konanStepU1_hβ s μ; omega)
    hrow_lt (by omega) (by simpa using hrow_ge (μ.frobeniusCritIdx (s + 1) + 1) le_rfl)
  rw [Nat.add_sub_cancel] at hcrit' hmem'
  refine ⟨?_, by omega, by omega, hcrit', hmem', ?_, by rw [hdrop']; exact hj_drop⟩
  · have := (konanStepU1 s μ).rowLen_anti 0 (μ.frobeniusCritIdx (s + 1)) (Nat.zero_le _); omega
  · rw [hU1, rowMult_decPre_of_lt _ _ (by omega), rowMult_sdiffParts, rowMult_shiftedStaircase,
      ite_eq_left (by omega), rowMult_dropRows_eq fun i hi ↦ by
        have := crit_ge_of_notMem hnot hi; omega]

private theorem konanStepU2_props {s : ℕ} {μ : YoungDiagram} (hm : 0 < μ.rowMult (s + 1))
    (hmem : s + 1 ∈ μ.frobeniusTop) :
    let μ₀ := konanStepU2 s μ
    μ₀.rowLen 0 ≠ s + 3 ∧ μ₀.card + (2 * s + 3) = μ.card ∧ μ₀.colLen 0 + 2 = μ.colLen 0 ∧
      μ₀.frobeniusCritIdx (s + 2) = μ.frobeniusCritIdx (s + 1) - 1 ∧ s + 2 ∉ μ₀.frobeniusTop ∧
      joinParts (shiftedStaircase s 1) (μ₀.dropRows (μ.frobeniusCritIdx (s + 1) - 1)) =
        μ.dropRows (μ.frobeniusCritIdx (s + 1)) := by
  obtain ⟨he1, hrow_e1⟩ := mem_frobeniusTop_iff_frobeniusCritIdx.mp hmem
  have he_col := frobeniusCritIdx_le_colLen_zero μ (s + 1)
  have ⟨hj_drop, hβ_col, hβ_card⟩ := sdiff_drop_props (μ := μ) (e := μ.frobeniusCritIdx (s + 1))
    (p := s) (by rw [rowMult_dropRows_eq fun i hi ↦ by
      have := μ.rowLen_anti i (μ.frobeniusCritIdx (s + 1) - 1) (by omega); omega]; exact hm)
  have hU2 : konanStepU2 s μ = incPre (μ.frobeniusCritIdx (s + 1) - 1) μ
      (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1))) (shiftedStaircase s 1))
      (konanStepU2_hle hmem) := dite_eq_left ⟨hm, hmem⟩
  have ⟨hrow_lt, hrow_ge, hcol', hcard', hdrop'⟩ := incPre_props (konanStepU2_hle hmem) (by omega)
  rw [← hU2] at hrow_lt hrow_ge hcol' hcard' hdrop'
  have hβ_row0 : (sdiffParts (μ.dropRows (μ.frobeniusCritIdx (s + 1)))
      (shiftedStaircase s 1)).rowLen 0 ≤ (μ.frobeniusCritIdx (s + 1) - 1) + (s + 2) := by
    have := konanStepU1_hβ s μ; omega
  have ⟨hcrit', hnot'⟩ := incStep_crit (m := μ.frobeniusCritIdx (s + 1) - 1) (s := s + 1)
    (fun i hi ↦ by
      have := lt_frobeniusCritIdx_iff_le_rowLen.mp (by omega : i < μ.frobeniusCritIdx (s + 1))
      omega)
    (fun i hi ↦ by have := μ.rowLen_anti i (μ.frobeniusCritIdx (s + 1) - 1) (by omega); omega)
    hβ_row0 hrow_lt (by simpa using hrow_ge (μ.frobeniusCritIdx (s + 1) - 1) le_rfl)
  refine ⟨?_, by have := card_dropRows_pred he1 he_col; omega, by omega, hcrit', hnot',
    by rw [hdrop']; exact hj_drop⟩
  rcases Nat.eq_or_lt_of_le he1 with _ | _
  · rw [show (0 : ℕ) = μ.frobeniusCritIdx (s + 1) - 1 by omega,
      hrow_ge (μ.frobeniusCritIdx (s + 1) - 1) le_rfl, Nat.sub_self]; omega
  · rw [hrow_lt 0 (by omega)]
    have := μ.rowLen_anti 0 (μ.frobeniusCritIdx (s + 1) - 1) (Nat.zero_le _); omega

private theorem konanStepU1_K1 {s : ℕ} {μ : YoungDiagram} (hs : s ∈ μ.frobeniusTop)
    (hinv : μ.rowLen 0 ≠ s + 1) : konanStepU1 s (konanStepK1 s μ) = μ := by
  have hd2 := two_le_crit_of_mem hs hinv
  have hrow_d1 := (mem_frobeniusTop_iff_frobeniusCritIdx.mp hs).2
  have ⟨hinv', _, _, hcrit', hnot', hmult', hdrop'⟩ := konanStepK1_props hs hinv
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_konanStepU1 (by omega) hnot' hinv', hcrit']
  rcases lt_trichotomy i (μ.frobeniusCritIdx s - 1) with hi | rfl | hi
  · rw [ite_eq_left hi, rowLen_konanStepK1 hs hinv, ite_eq_left hi]; omega
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, hrow_d1]; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), hdrop', sdiffParts_joinParts,
      rowLen_dropRows]; congr 1; omega

private theorem konanStepK1_U1 {s : ℕ} {μ : YoungDiagram} (hm : 0 < μ.rowMult (s + 1))
    (hnot : s + 1 ∉ μ.frobeniusTop) (hinv : μ.rowLen 0 ≠ s + 1) :
    konanStepK1 s (konanStepU1 s μ) = μ := by
  have ⟨hinv', _, _, hcrit', hmem', _, hj_drop⟩ := konanStepU1_props hm hnot hinv
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_konanStepK1 hmem' hinv', hcrit', Nat.add_sub_cancel]
  rcases lt_or_ge i (μ.frobeniusCritIdx (s + 1)) with hi | hi
  · rw [ite_eq_left hi, rowLen_konanStepU1 hm hnot hinv, ite_eq_left hi]
    have := crit_ge_of_notMem hnot hi; omega
  · rw [ite_eq_right (by omega), hj_drop, rowLen_dropRows]; congr 1; omega

private theorem konanStepU2_K2 {s : ℕ} {μ : YoungDiagram} (hnot : s ∉ μ.frobeniusTop)
    (hs2 : 2 ≤ s) : konanStepU2 (s - 2) (konanStepK2 s μ) = μ := by
  have ⟨_, _, _, hcrit', hmem', hmult', hdrop'⟩ := konanStepK2_props hnot hs2
  have hs1 : s - 2 + 1 = s - 1 := by omega
  rw [← hs1] at hcrit' hmem' hmult'
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_konanStepU2 hmult' hmem', hcrit', Nat.add_sub_cancel]
  rcases lt_or_ge i (μ.frobeniusCritIdx s) with hi | hi
  · rw [ite_eq_left hi, rowLen_konanStepK2 hnot hs2, ite_eq_left hi]
    have := crit_ge_of_notMem hnot hi; omega
  · rw [ite_eq_right (by omega), hdrop', sdiffParts_joinParts, rowLen_dropRows]; congr 1; omega

private theorem konanStepK2_U2 {s : ℕ} {μ : YoungDiagram} (hm : 0 < μ.rowMult (s + 1))
    (hmem : s + 1 ∈ μ.frobeniusTop) : konanStepK2 (s + 2) (konanStepU2 s μ) = μ := by
  obtain ⟨he1, hrow_e1⟩ := mem_frobeniusTop_iff_frobeniusCritIdx.mp hmem
  have ⟨_, _, _, hcrit', hnot', hj_drop⟩ := konanStepU2_props hm hmem
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_konanStepK2 hnot' (by omega), hcrit', show s + 2 - 2 = s by omega]
  rcases lt_trichotomy i (μ.frobeniusCritIdx (s + 1) - 1) with hi | rfl | hi
  · rw [ite_eq_left hi, rowLen_konanStepU2 hm hmem, ite_eq_left hi]; omega
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, hrow_e1]; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), hj_drop, rowLen_dropRows]; congr 1; omega

/-! ### State Invariants, Bounded-Fuel Orbits, and Konan's Bijection -/

private def konanStateSize (r : ℕ) (state : ℕ × YoungDiagram) : ℕ :=
  (shiftedStaircase r (2 * state.1)).card + state.2.card

private def konanStateLen (state : ℕ × YoungDiagram) : ℕ := 2 * state.1 + state.2.colLen 0

/-- Forward Konan termination measure on `(t, μ)`. -/
def konanFwdFuelCount (r : ℕ) (state : ℕ × YoungDiagram) : ℕ :=
  state.1 * ((shiftedStaircase r (2 * state.1)).card + state.2.card + 2) +
    (state.2.card + 1 - state.2.rowMult (r + 2 * state.1 + 1))

/-- Backward Konan termination measure on `(t, μ)`. -/
def konanBwdFuelCount (r : ℕ) (state : ℕ × YoungDiagram) : ℕ :=
  ((shiftedStaircase r (2 * state.1)).card + state.2.card - state.1) *
      ((shiftedStaircase r (2 * state.1)).card + state.2.card + 1) +
    state.2.rowMult (r + 2 * state.1 + 1)

private theorem card_shiftedStaircase_sub_two {r t : ℕ} (ht : 1 ≤ t) :
    (shiftedStaircase r (2 * t)).card =
      (shiftedStaircase r (2 * (t - 1))).card + (2 * (r + 2 * t) - 1) := by
  rw [show 2 * t = 2 * (t - 1) + 2 by omega, shiftedStaircase_add, card_joinParts,
    card_shiftedStaircase (r + 2 * (t - 1)) 2]; norm_num [Nat.choose]; omega

private theorem le_card_shiftedStaircase (r t : ℕ) :
    2 * t ≤ (shiftedStaircase r (2 * t)).card := by
  rw [card_shiftedStaircase]
  have h : 2 * t ≤ (2 * t + 1).choose 2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 2 by omega, Nat.choose_succ_succ (2 * t + 1 + 1) 1,
        Nat.choose_one_right, Nat.choose_succ_succ (2 * t + 1) 1, Nat.choose_one_right]; omega
  omega

private theorem rowMult_le_card (μ : YoungDiagram) (k : ℕ) : μ.rowMult k ≤ μ.card := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp
  · calc μ.rowMult k ≤ μ.colLen 0 := by
          rw [rowMult_def]; exact (Finset.card_filter_le _ _).trans (by simp)
      _ ≤ μ.card := by
          rw [card_eq_sum_range_rowLen μ le_rfl]
          simpa using Finset.sum_le_sum (s := Finset.range (μ.colLen 0)) (f := fun _ ↦ 1)
            fun i hi ↦ Nat.succ_le_of_lt (mem_iff_lt_rowLen.mp
              (mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)))

private theorem mul_succ_lt_of_add {a b c d : ℕ} (hab : a < b) (hc : c < d) :
    a * d + c < b * d := by
  have := Nat.mul_le_mul_right d hab; rw [Nat.succ_mul] at this; omega

private theorem konanFwdStep_props {r : ℕ} {state : ℕ × YoungDiagram}
    (hinv : state.2.rowLen 0 ≠ r + 2 * state.1 + 1)
    (hactive : ¬ (state.1 = 0 ∧ r ∉ state.2.frobeniusTop)) :
    let state' := konanFwdStep r state
    state'.2.rowLen 0 ≠ r + 2 * state'.1 + 1 ∧ konanStateSize r state' = konanStateSize r state ∧
      konanStateLen state' = konanStateLen state ∧ 0 < state'.2.rowMult (r + 2 * state'.1 + 1) ∧
      konanBwdStep r state' = state ∧ konanFwdFuelCount r state' < konanFwdFuelCount r state := by
  obtain ⟨t, μ⟩ := state; dsimp only at hinv hactive
  by_cases hs : r + 2 * t ∈ μ.frobeniusTop
  · have ⟨hinv', hcard', hcol', _, hnot', hmult', _⟩ := konanStepK1_props hs hinv
    have hm' : 0 < (konanStepK1 (r + 2 * t) μ).rowMult (r + 2 * t + 1) := by omega
    rw [show konanFwdStep r (t, μ) = (t, konanStepK1 (r + 2 * t) μ) by
      rw [konanFwdStep_def, ite_eq_left hs]]
    refine ⟨hinv', by simp [konanStateSize, hcard'], by simp [konanStateLen, hcol'], hm',
      by rw [konanBwdStep_def, ite_eq_left hm', ite_eq_right hnot', konanStepU1_K1 hs hinv], ?_⟩
    simp only [konanFwdFuelCount, hcard', hmult']
    have := rowMult_le_card μ (r + 2 * t + 1); omega
  · have ht : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · exact absurd ⟨rfl, by simpa using hs⟩ hactive
      · exact hpos
    have hs2 : 2 ≤ r + 2 * t := by omega
    have ⟨hinv', hcard', hcol', _, hmem', hmult', _⟩ := konanStepK2_props hs hs2
    have hm_eq : r + 2 * (t - 1) + 1 = r + 2 * t - 1 := by omega
    have hsize : konanStateSize r (t - 1, konanStepK2 (r + 2 * t) μ) = konanStateSize r (t, μ) := by
      simp only [konanStateSize, hcard', card_shiftedStaircase_sub_two ht]; omega
    rw [show konanFwdStep r (t, μ) = (t - 1, konanStepK2 (r + 2 * t) μ) by
      rw [konanFwdStep_def, ite_eq_right hs, ite_eq_left ht]]
    refine ⟨fun heq ↦ hinv' (by dsimp only at heq; omega), hsize,
      by simp only [konanStateLen, hcol']; omega, by rwa [hm_eq], ?_, ?_⟩
    · rw [konanBwdStep_def, hm_eq, ite_eq_left hmult', ite_eq_left hmem']
      have hu2 := konanStepU2_K2 hs hs2
      rw [show r + 2 * t - 2 = r + 2 * (t - 1) by omega] at hu2
      rw [hu2, show t - 1 + 1 = t by omega]
    · simp only [konanFwdFuelCount]
      have hS : (shiftedStaircase r (2 * (t - 1))).card + (konanStepK2 (r + 2 * t) μ).card =
          (shiftedStaircase r (2 * t)).card + μ.card := hsize
      rw [hS]; have : (konanStepK2 (r + 2 * t) μ).card ≤ (shiftedStaircase r (2 * t)).card +
          μ.card := by rw [← hS]; exact Nat.le_add_left _ _
      exact lt_of_lt_of_le (mul_succ_lt_of_add (by omega) (by omega)) (Nat.le_add_right _ _)

private theorem konanBwdStep_props {r : ℕ} {state : ℕ × YoungDiagram}
    (hinv : state.2.rowLen 0 ≠ r + 2 * state.1 + 1)
    (hactive : 0 < state.2.rowMult (r + 2 * state.1 + 1)) :
    let state₀ := konanBwdStep r state
    state₀.2.rowLen 0 ≠ r + 2 * state₀.1 + 1 ∧ konanStateSize r state₀ = konanStateSize r state ∧
      konanStateLen state₀ = konanStateLen state ∧ ¬ (state₀.1 = 0 ∧ r ∉ state₀.2.frobeniusTop) ∧
      konanFwdStep r state₀ = state ∧ konanBwdFuelCount r state₀ < konanBwdFuelCount r state := by
  obtain ⟨t, μ⟩ := state; dsimp only at hinv hactive
  by_cases hmem : r + 2 * t + 1 ∈ μ.frobeniusTop
  · have ⟨hinv₀, hcard₀, hcol₀, _, hnot₀, _⟩ := konanStepU2_props hactive hmem
    have hsize : konanStateSize r (t + 1, konanStepU2 (r + 2 * t) μ) = konanStateSize r (t, μ) := by
      simp only [konanStateSize, card_shiftedStaircase_sub_two (t := t + 1) (by omega),
        show t + 1 - 1 = t by omega, show 2 * (r + 2 * (t + 1)) - 1 = 2 * (r + 2 * t) + 3 by omega]
      omega
    rw [show konanBwdStep r (t, μ) = (t + 1, konanStepU2 (r + 2 * t) μ) by
      rw [konanBwdStep_def, ite_eq_left hactive, ite_eq_left hmem]]
    refine ⟨by rwa [show r + 2 * (t + 1) + 1 = r + 2 * t + 3 by omega], hsize,
      by simp only [konanStateLen]; omega, by omega, ?_, ?_⟩
    · rw [konanFwdStep_def, show r + 2 * (t + 1) = r + 2 * t + 2 by omega,
        ite_eq_right hnot₀, ite_eq_left (by omega : 1 ≤ t + 1), konanStepK2_U2 hactive hmem]; simp
    · simp only [konanBwdFuelCount]
      have hS : (shiftedStaircase r (2 * (t + 1))).card + (konanStepU2 (r + 2 * t) μ).card =
          (shiftedStaircase r (2 * t)).card + μ.card := hsize
      rw [hS]
      have ht1_le : t + 1 ≤ (shiftedStaircase r (2 * t)).card + μ.card := by
        have := le_card_shiftedStaircase r (t + 1)
        have : (shiftedStaircase r (2 * (t + 1))).card ≤
            (shiftedStaircase r (2 * t)).card + μ.card := by rw [← hS]; exact Nat.le_add_right _ _
        omega
      have hm_le : (konanStepU2 (r + 2 * t) μ).rowMult (r + 2 * (t + 1) + 1) ≤
          (shiftedStaircase r (2 * t)).card + μ.card :=
        (rowMult_le_card _ _).trans (by rw [← hS]; exact Nat.le_add_left _ _)
      exact lt_of_lt_of_le (mul_succ_lt_of_add (by omega) (by omega)) (Nat.le_add_right _ _)
  · have ⟨hinv₀, hcard₀, hcol₀, _, hmem₀, hmult₀, _⟩ := konanStepU1_props hactive hmem hinv
    rw [show konanBwdStep r (t, μ) = (t, konanStepU1 (r + 2 * t) μ) by
      rw [konanBwdStep_def, ite_eq_left hactive, ite_eq_right hmem]]
    refine ⟨hinv₀, by simp [konanStateSize, hcard₀], by simp [konanStateLen, hcol₀],
      by rintro ⟨rfl, hnotr⟩; exact hnotr (by simpa using hmem₀),
      by rw [konanFwdStep_def, ite_eq_left hmem₀, konanStepK1_U1 hactive hmem hinv], ?_⟩
    simp only [konanBwdFuelCount, hcard₀, hmult₀]; omega

/-- On any active Konan state `(t, μ)` with `μ.rowLen 0 ≠ r + 2 * t + 1`, `konanBwdStep r` is
left inverse to `konanFwdStep r`. -/
theorem konanBwdStep_fwdStep {r : ℕ} {state : ℕ × YoungDiagram}
    (hinv : state.2.rowLen 0 ≠ r + 2 * state.1 + 1)
    (hactive : ¬ (state.1 = 0 ∧ r ∉ state.2.frobeniusTop)) :
    konanBwdStep r (konanFwdStep r state) = state := (konanFwdStep_props hinv hactive).2.2.2.2.1

/-- On any non-initial Konan state `(t, μ)` with `μ.rowLen 0 ≠ r + 2 * t + 1`, `konanFwdStep r` is
left inverse to `konanBwdStep r`. -/
theorem konanFwdStep_bwdStep {r : ℕ} {state : ℕ × YoungDiagram}
    (hinv : state.2.rowLen 0 ≠ r + 2 * state.1 + 1)
    (hactive : 0 < state.2.rowMult (r + 2 * state.1 + 1)) :
    konanFwdStep r (konanBwdStep r state) = state := (konanBwdStep_props hinv hactive).2.2.2.2.1

/-- Bounded-fuel iteration of a step function while `active` holds. -/
def iterFuel {α : Type*} (active : α → Bool) (step : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => if active x then iterFuel active step k (step x) else x

private theorem iterFuel_eq {α : Type*} {active : α → Bool} {step : α → α} {meas : α → ℕ}
    (hdec : ∀ x, active x = true → meas (step x) < meas x) :
    ∀ {k₁ k₂ : ℕ} {x : α}, meas x ≤ k₁ → meas x ≤ k₂ →
      iterFuel active step k₁ x = iterFuel active step k₂ x
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, x, _, _ | _ + 1, 0, x, _, _ => by
    rw [iterFuel, iterFuel]; cases ha : active x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    have := hdec x ha; omega
  | k₁ + 1, k₂ + 1, x, _, _ => by
    rw [iterFuel, iterFuel]; cases ha : active x <;> simp only [Bool.false_eq_true, ↓reduceIte]
    have := hdec x ha; exact iterFuel_eq hdec (by omega) (by omega)

private theorem iterFuel_step {α : Type*} {active : α → Bool} {step : α → α} {meas : α → ℕ}
    (hdec : ∀ x, active x = true → meas (step x) < meas x) (x : α) :
    iterFuel active step (meas x) x =
      if active x then iterFuel active step (meas (step x)) (step x) else x := by
  rw [iterFuel_eq hdec le_rfl (Nat.le_succ _), iterFuel]
  cases ha : active x <;> simp only [Bool.false_eq_true, ↓reduceIte]
  exact iterFuel_eq hdec (by have := hdec x ha; omega) le_rfl

/-- Boolean activity test for `YoungDiagram.konanFwdOrbit`. -/
def konanFwdActive (r : ℕ) (state : ℕ × YoungDiagram) : Bool :=
  decide (state.2.rowLen 0 ≠ r + 2 * state.1 + 1 ∧ ¬ (state.1 = 0 ∧ r ∉ state.2.frobeniusTop))

/-- Boolean activity test for `YoungDiagram.konanBwdOrbit`. -/
def konanBwdActive (r : ℕ) (state : ℕ × YoungDiagram) : Bool :=
  decide (state.2.rowLen 0 ≠ r + 2 * state.1 + 1 ∧ 0 < state.2.rowMult (r + 2 * state.1 + 1))

/-- Terminal Young diagram reached by iterating `konanFwdStep r` from `state` inside `S_r`. -/
def konanFwdOrbit (r : ℕ) (state : ℕ × YoungDiagram) : YoungDiagram :=
  (iterFuel (konanFwdActive r) (konanFwdStep r) (konanFwdFuelCount r state) state).2

/-- Initial Konan state reached by iterating `konanBwdStep r` from `state` inside `S_r`. -/
def konanBwdOrbit (r : ℕ) (state : ℕ × YoungDiagram) : ℕ × YoungDiagram :=
  iterFuel (konanBwdActive r) (konanBwdStep r) (konanBwdFuelCount r state) state

/-- One-step recurrence for `YoungDiagram.konanFwdOrbit`. -/
theorem konanFwdOrbit_step (r : ℕ) (state : ℕ × YoungDiagram) :
    konanFwdOrbit r state =
      if state.2.rowLen 0 ≠ r + 2 * state.1 + 1 ∧ ¬ (state.1 = 0 ∧ r ∉ state.2.frobeniusTop) then
        konanFwdOrbit r (konanFwdStep r state)
      else state.2 := by
  rw [konanFwdOrbit, iterFuel_step fun s ha ↦ by
    obtain ⟨h1, h2⟩ := of_decide_eq_true ha; exact (konanFwdStep_props h1 h2).2.2.2.2.2]
  by_cases h : state.2.rowLen 0 ≠ r + 2 * state.1 + 1 ∧ ¬ (state.1 = 0 ∧ r ∉ state.2.frobeniusTop)
  · rw [ite_eq_left h, konanFwdActive, ite_eq_left (decide_eq_true h)]; rfl
  · rw [ite_eq_right h, konanFwdActive, ite_eq_right (by rw [decide_eq_false h]; decide)]

/-- One-step recurrence for `YoungDiagram.konanBwdOrbit`. -/
theorem konanBwdOrbit_step (r : ℕ) (state : ℕ × YoungDiagram) :
    konanBwdOrbit r state =
      if state.2.rowLen 0 ≠ r + 2 * state.1 + 1 ∧ 0 < state.2.rowMult (r + 2 * state.1 + 1) then
        konanBwdOrbit r (konanBwdStep r state)
      else state := by
  rw [konanBwdOrbit, iterFuel_step fun s ha ↦ by
    obtain ⟨h1, h2⟩ := of_decide_eq_true ha; exact (konanBwdStep_props h1 h2).2.2.2.2.2]
  by_cases h : state.2.rowLen 0 ≠ r + 2 * state.1 + 1 ∧ 0 < state.2.rowMult (r + 2 * state.1 + 1)
  · rw [ite_eq_left h, konanBwdActive, ite_eq_left (decide_eq_true h)]; rfl
  · rw [ite_eq_right h, konanBwdActive, ite_eq_right (by rw [decide_eq_false h]; decide)]

private theorem konanFwdOrbit_props (r : ℕ) (state : ℕ × YoungDiagram)
    (hinv : state.2.rowLen 0 ≠ r + 2 * state.1 + 1) :
    (konanFwdOrbit r state).AvoidsFrobeniusTop r ∧
      (konanFwdOrbit r state).card = konanStateSize r state ∧
      (konanFwdOrbit r state).colLen 0 = konanStateLen state ∧
      konanBwdOrbit r (0, konanFwdOrbit r state) = konanBwdOrbit r state := by
  generalize hn : konanFwdFuelCount r state = n
  induction n using Nat.strong_induction_on generalizing state with
  | ind n ih =>
    subst hn; rw [konanFwdOrbit_step]; split_ifs with h
    · have hp := konanFwdStep_props h.1 h.2
      have hrec := ih _ hp.2.2.2.2.2 (konanFwdStep r state) hp.1 rfl
      rw [hp.2.1, hp.2.2.1] at hrec
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, by
        rw [hrec.2.2.2, konanBwdOrbit_step, ite_eq_left ⟨hp.1, hp.2.2.2.1⟩, hp.2.2.2.2.1]⟩
    · have ht : state.1 = 0 ∧ r ∉ state.2.frobeniusTop := by tauto
      exact ⟨ht.2, by simp [konanStateSize, ht.1], by simp [konanStateLen, ht.1],
        by rw [show (0, state.2) = state from Prod.ext ht.1.symm rfl]⟩

private theorem konanBwdOrbit_props (r : ℕ) (state : ℕ × YoungDiagram)
    (hinv : state.2.rowLen 0 ≠ r + 2 * state.1 + 1) :
    (konanBwdOrbit r state).2.rowLen 0 ≠ r + 2 * (konanBwdOrbit r state).1 + 1 ∧
      (konanBwdOrbit r state).2.rowMult (r + 2 * (konanBwdOrbit r state).1 + 1) = 0 ∧
      konanStateSize r (konanBwdOrbit r state) = konanStateSize r state ∧
      konanStateLen (konanBwdOrbit r state) = konanStateLen state ∧
      konanFwdOrbit r (konanBwdOrbit r state) = konanFwdOrbit r state := by
  generalize hn : konanBwdFuelCount r state = n
  induction n using Nat.strong_induction_on generalizing state with
  | ind n ih =>
    subst hn; rw [konanBwdOrbit_step]; split_ifs with h
    · have hp := konanBwdStep_props h.1 h.2
      have hrec := ih _ hp.2.2.2.2.2 (konanBwdStep r state) hp.1 rfl
      rw [hp.2.1, hp.2.2.1] at hrec
      exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by
        rw [hrec.2.2.2.2, konanFwdOrbit_step, ite_eq_left ⟨hp.1, hp.2.2.2.1⟩, hp.2.2.2.2.1]⟩
    · exact ⟨hinv, by have := Nat.eq_zero_or_pos (state.2.rowMult (r + 2 * state.1 + 1)); tauto,
        rfl, rfl, rfl⟩

/-- **Konan's forward bijection** `K_r : M_r → F_r` on Young diagrams (acting as the identity
outside `M_r`). -/
noncomputable def konanMap (r : ℕ) (γ : YoungDiagram) : YoungDiagram := by
  classical exact if γ.IsOddMexFrom r then
    konanFwdOrbit r ((γ.mexFrom r - r - 1) / 2,
      sdiffParts γ (shiftedStaircase r (2 * ((γ.mexFrom r - r - 1) / 2))))
  else γ

/-- Definitional unfolding of `YoungDiagram.konanMap`. -/
theorem konanMap_def (r : ℕ) (γ : YoungDiagram) : konanMap r γ = by
    classical exact if γ.IsOddMexFrom r then
      konanFwdOrbit r ((γ.mexFrom r - r - 1) / 2,
        sdiffParts γ (shiftedStaircase r (2 * ((γ.mexFrom r - r - 1) / 2))))
    else γ := rfl

/-- Explicit evaluation of `YoungDiagram.konanMap` on `M_r`. -/
theorem konanMap_eq_of_isOddMexFrom {r : ℕ} {γ : YoungDiagram} (hγ : γ.IsOddMexFrom r) :
    konanMap r γ = konanFwdOrbit r ((γ.mexFrom r - r - 1) / 2,
      sdiffParts γ (shiftedStaircase r (2 * ((γ.mexFrom r - r - 1) / 2)))) := by
  classical rw [konanMap, ite_eq_left hγ]

/-- Outside `M_r`, `konanMap r` acts as the identity. -/
theorem konanMap_of_not_isOddMexFrom {r : ℕ} {γ : YoungDiagram} (hγ : ¬ γ.IsOddMexFrom r) :
    konanMap r γ = γ := by classical rw [konanMap, ite_eq_right hγ]

/-- **Konan's inverse bijection** `K_r⁻¹ : F_r → M_r` on Young diagrams (acting as the identity
outside `F_r`). -/
def konanInv (r : ℕ) (ν : YoungDiagram) : YoungDiagram := by
  classical exact if ν.AvoidsFrobeniusTop r then
    joinParts (shiftedStaircase r (2 * (konanBwdOrbit r (0, ν)).1)) (konanBwdOrbit r (0, ν)).2
  else ν

/-- Definitional unfolding of `YoungDiagram.konanInv`. -/
theorem konanInv_def (r : ℕ) (ν : YoungDiagram) : konanInv r ν = by
    classical exact if ν.AvoidsFrobeniusTop r then
      let st := konanBwdOrbit r (0, ν)
      joinParts (shiftedStaircase r (2 * st.1)) st.2
    else ν := rfl

private theorem konanInv_eq_of_avoids {r : ℕ} {ν : YoungDiagram} (hν : ν.AvoidsFrobeniusTop r) :
    konanInv r ν = joinParts (shiftedStaircase r (2 * (konanBwdOrbit r (0, ν)).1))
      (konanBwdOrbit r (0, ν)).2 := by classical rw [konanInv, ite_eq_left hν]

/-- Outside `F_r`, `konanInv r` acts as the identity. -/
theorem konanInv_of_not_avoidsFrobeniusTop {r : ℕ} {ν : YoungDiagram}
    (hν : ¬ ν.AvoidsFrobeniusTop r) : konanInv r ν = ν := by
  classical rw [konanInv, ite_eq_right hν]

private theorem oddMexFrom_decomp {r : ℕ} {γ : YoungDiagram} (hγ : γ.IsOddMexFrom r) :
    let t := (γ.mexFrom r - r - 1) / 2
    let μ := sdiffParts γ (shiftedStaircase r (2 * t))
    γ.mexFrom r = r + 2 * t + 1 ∧ joinParts (shiftedStaircase r (2 * t)) μ = γ ∧
      μ.rowMult (r + 2 * t + 1) = 0 ∧ μ.rowLen 0 ≠ r + 2 * t + 1 := by
  obtain ⟨t₀, ht₀⟩ := isOddMexFrom_iff.mp hγ
  have ht_eq : (γ.mexFrom r - r - 1) / 2 = t₀ := by rw [ht₀]; omega
  obtain ⟨μ', hγ_eq, hμ'0⟩ := mexFrom_eq_add_two_mul_add_one_iff.mp ht₀
  have hμ_eq : sdiffParts γ (shiftedStaircase r (2 * t₀)) = μ' := by
    rw [hγ_eq, sdiffParts_joinParts]
  dsimp only; rw [ht_eq, hμ_eq]
  exact ⟨ht₀, hγ_eq.symm, hμ'0, rowLen_zero_ne_of_rowMult_eq_zero (by omega) hμ'0⟩

private theorem rowLen_zero_ne_of_avoids {r : ℕ} {ν : YoungDiagram} (hν : ν.AvoidsFrobeniusTop r) :
    ν.rowLen 0 ≠ r + 2 * 0 + 1 := by
  simpa using rowLen_zero_ne_of_notMem_frobeniusTop (avoidsFrobeniusTop_iff.mp hν)

/-- `konanMap r γ` lands in `F_r` whenever `γ ∈ M_r`. -/
theorem avoidsFrobeniusTop_konanMap {r : ℕ} {γ : YoungDiagram} (hγ : γ.IsOddMexFrom r) :
    (konanMap r γ).AvoidsFrobeniusTop r := by
  rw [konanMap_eq_of_isOddMexFrom hγ]
  exact (konanFwdOrbit_props r (_, _) (oddMexFrom_decomp hγ).2.2.2).1

/-- `konanInv r ν` lands in `M_r` whenever `ν ∈ F_r`. -/
theorem isOddMexFrom_konanInv {r : ℕ} {ν : YoungDiagram} (hν : ν.AvoidsFrobeniusTop r) :
    (konanInv r ν).IsOddMexFrom r := by
  rw [konanInv_eq_of_avoids hν, isOddMexFrom_iff]
  exact ⟨(konanBwdOrbit r (0, ν)).1, mexFrom_eq_add_two_mul_add_one_iff.mpr
    ⟨_, rfl, (konanBwdOrbit_props r (0, ν) (rowLen_zero_ne_of_avoids hν)).2.1⟩⟩

/-- `konanInv r` is left inverse to `konanMap r` on `M_r`. -/
theorem konanInv_konanMap {r : ℕ} {γ : YoungDiagram} (hγ : γ.IsOddMexFrom r) :
    konanInv r (konanMap r γ) = γ := by
  rw [konanInv_eq_of_avoids (avoidsFrobeniusTop_konanMap hγ), konanMap_eq_of_isOddMexFrom hγ]
  obtain ⟨_, hjoin, hm0, hinv⟩ := oddMexFrom_decomp hγ
  have hp := konanFwdOrbit_props r ((γ.mexFrom r - r - 1) / 2,
    sdiffParts γ (shiftedStaircase r (2 * ((γ.mexFrom r - r - 1) / 2)))) hinv
  rw [hp.2.2.2, konanBwdOrbit_step, ite_eq_right (fun hc ↦ by dsimp at hc; omega)]; exact hjoin

/-- `konanMap r` is left inverse to `konanInv r` on `F_r`. -/
theorem konanMap_konanInv {r : ℕ} {ν : YoungDiagram} (hν : ν.AvoidsFrobeniusTop r) :
    konanMap r (konanInv r ν) = ν := by
  rw [konanMap_eq_of_isOddMexFrom (isOddMexFrom_konanInv hν), konanInv_eq_of_avoids hν]
  set state := konanBwdOrbit r (0, ν)
  have hp := konanBwdOrbit_props r (0, ν) (rowLen_zero_ne_of_avoids hν)
  have hmex : (joinParts (shiftedStaircase r (2 * state.1)) state.2).mexFrom r =
      r + 2 * state.1 + 1 := mexFrom_eq_add_two_mul_add_one_iff.mpr ⟨_, rfl, hp.2.1⟩
  have ht_eq : ((joinParts (shiftedStaircase r (2 * state.1)) state.2).mexFrom r - r - 1) / 2 =
      state.1 := by rw [hmex]; omega
  rw [ht_eq, sdiffParts_joinParts, hp.2.2.2.2, konanFwdOrbit_step,
    ite_eq_right fun hc ↦ absurd ⟨rfl, avoidsFrobeniusTop_iff.mp hν⟩ hc.2]

/-- `konanMap r` preserves diagram size `card`. -/
theorem card_konanMap (r : ℕ) (γ : YoungDiagram) : (konanMap r γ).card = γ.card := by
  by_cases hγ : γ.IsOddMexFrom r
  · rw [konanMap_eq_of_isOddMexFrom hγ]
    obtain ⟨_, hjoin, _, hinv⟩ := oddMexFrom_decomp hγ
    have hp := konanFwdOrbit_props r ((γ.mexFrom r - r - 1) / 2,
      sdiffParts γ (shiftedStaircase r (2 * ((γ.mexFrom r - r - 1) / 2)))) hinv
    rw [hp.2.1, konanStateSize]; dsimp only; rw [← card_joinParts, hjoin]
  · rw [konanMap_of_not_isOddMexFrom hγ]

/-- `konanMap r` preserves length `colLen 0`. -/
theorem colLen_zero_konanMap (r : ℕ) (γ : YoungDiagram) :
    (konanMap r γ).colLen 0 = γ.colLen 0 := by
  by_cases hγ : γ.IsOddMexFrom r
  · rw [konanMap_eq_of_isOddMexFrom hγ]
    obtain ⟨_, hjoin, _, hinv⟩ := oddMexFrom_decomp hγ
    have hp := konanFwdOrbit_props r ((γ.mexFrom r - r - 1) / 2,
      sdiffParts γ (shiftedStaircase r (2 * ((γ.mexFrom r - r - 1) / 2)))) hinv
    rw [hp.2.2.1, konanStateLen]; dsimp only
    have hlen := congrArg (fun d : YoungDiagram ↦ d.colLen 0) hjoin
    rw [colLen_zero_joinParts, colLen_zero_shiftedStaircase] at hlen; exact hlen
  · rw [konanMap_of_not_isOddMexFrom hγ]

/-- `konanInv r` preserves diagram size `card`. -/
theorem card_konanInv (r : ℕ) (ν : YoungDiagram) : (konanInv r ν).card = ν.card := by
  by_cases hν : ν.AvoidsFrobeniusTop r
  · rw [konanInv_eq_of_avoids hν, card_joinParts, ← konanStateSize,
      (konanBwdOrbit_props r (0, ν) (rowLen_zero_ne_of_avoids hν)).2.2.1]; simp [konanStateSize]
  · rw [konanInv_of_not_avoidsFrobeniusTop hν]

/-- `konanInv r` preserves length `colLen 0`. -/
theorem colLen_zero_konanInv (r : ℕ) (ν : YoungDiagram) :
    (konanInv r ν).colLen 0 = ν.colLen 0 := by
  by_cases hν : ν.AvoidsFrobeniusTop r
  · rw [konanInv_eq_of_avoids hν, colLen_zero_joinParts, colLen_zero_shiftedStaircase,
      ← konanStateLen, (konanBwdOrbit_props r (0, ν) (rowLen_zero_ne_of_avoids hν)).2.2.2.1]
    simp [konanStateLen]
  · rw [konanInv_of_not_avoidsFrobeniusTop hν]

/-- **Konan's generalized mex--Frobenius bijection** `M_r ≃ F_r` on Young diagrams. -/
noncomputable def konanEquiv (r : ℕ) :
    {γ : YoungDiagram // γ.IsOddMexFrom r} ≃ {ν : YoungDiagram // ν.AvoidsFrobeniusTop r} where
  toFun γ := ⟨konanMap r γ.val, avoidsFrobeniusTop_konanMap γ.property⟩
  invFun ν := ⟨konanInv r ν.val, isOddMexFrom_konanInv ν.property⟩
  left_inv γ := Subtype.ext (konanInv_konanMap γ.property)
  right_inv ν := Subtype.ext (konanMap_konanInv ν.property)

@[simp]
theorem konanEquiv_apply (r : ℕ) (γ : {γ : YoungDiagram // γ.IsOddMexFrom r}) :
    (konanEquiv r γ : YoungDiagram) = konanMap r γ.val := rfl

@[simp]
theorem konanEquiv_symm_apply (r : ℕ) (ν : {ν : YoungDiagram // ν.AvoidsFrobeniusTop r}) :
    ((konanEquiv r).symm ν : YoungDiagram) = konanInv r ν.val := rfl

/-! ### Fixed-Point Criteria and Concrete Orbit Witnesses -/

private theorem sdiffParts_bot_right (γ : YoungDiagram) : sdiffParts γ ⊥ = γ := by
  have := sdiffParts_joinParts γ ⊥; rwa [bot_joinParts] at this

private theorem sdiffParts_self_eq_bot (γ : YoungDiagram) : sdiffParts γ γ = ⊥ := by
  have := sdiffParts_joinParts ⊥ γ; rwa [joinParts_bot] at this

/-- If `γ.rowMult (r + 1) = 0` (so `γ.mexFrom r = r + 1`) and `r ∉ γ.frobeniusTop`, then
`konanMap r γ = γ`. -/
theorem konanMap_eq_self_of_rowMult_eq_zero {r : ℕ} {γ : YoungDiagram}
    (h0 : γ.rowMult (r + 1) = 0) (hnot : r ∉ γ.frobeniusTop) : konanMap r γ = γ := by
  have hmex : γ.mexFrom r = r + 1 := mexFrom_eq_iff.mpr ⟨by omega, h0, fun _ _ _ ↦ by omega⟩
  have hγ : γ.IsOddMexFrom r := isOddMexFrom_iff.mpr ⟨0, by simpa using hmex⟩
  rw [konanMap_eq_of_isOddMexFrom hγ, hmex, show (r + 1 - r - 1) / 2 = 0 by omega, Nat.mul_zero,
    shiftedStaircase_zero, sdiffParts_bot_right, konanFwdOrbit_step]
  simp [hnot]

/-- If `γ.rowMult (r + 1) = 0` and `r ∉ γ.frobeniusTop`, then `konanInv r γ = γ`. -/
theorem konanInv_eq_self_of_rowMult_eq_zero {r : ℕ} {γ : YoungDiagram}
    (h0 : γ.rowMult (r + 1) = 0) (hnot : r ∉ γ.frobeniusTop) : konanInv r γ = γ := by
  have hγ : γ.IsOddMexFrom r := isOddMexFrom_iff.mpr
    ⟨0, by simpa using mexFrom_eq_iff.mpr ⟨by omega, h0, fun _ _ _ ↦ by omega⟩⟩
  simpa [konanMap_eq_self_of_rowMult_eq_zero h0 hnot] using konanInv_konanMap hγ

/-- If `γ.mexFrom r = r + 1` and `r ∉ γ.frobeniusTop`, then `konanMap r γ = γ`. -/
theorem konanMap_eq_self_of_mexFrom_eq {r : ℕ} {γ : YoungDiagram}
    (hmex : γ.mexFrom r = r + 1) (hnot : r ∉ γ.frobeniusTop) : konanMap r γ = γ :=
  konanMap_eq_self_of_rowMult_eq_zero (hmex ▸ rowMult_mexFrom r γ) hnot

/-- If `γ.mexFrom r = r + 1` and `r ∉ γ.frobeniusTop`, then `konanInv r γ = γ`. -/
theorem konanInv_eq_self_of_mexFrom_eq {r : ℕ} {γ : YoungDiagram}
    (hmex : γ.mexFrom r = r + 1) (hnot : r ∉ γ.frobeniusTop) : konanInv r γ = γ :=
  konanInv_eq_self_of_rowMult_eq_zero (hmex ▸ rowMult_mexFrom r γ) hnot

private theorem joinParts_staircase_one_pair (a b : ℕ) (hab : a ≤ b) :
    (joinParts (shiftedStaircase a 1) (shiftedStaircase b 1)).rowLen 0 = b + 1 ∧
      (joinParts (shiftedStaircase a 1) (shiftedStaircase b 1)).rowLen 1 = a + 1 ∧
      ∀ k, 2 ≤ k → (joinParts (shiftedStaircase a 1) (shiftedStaircase b 1)).rowLen k = 0 := by
  set γ := joinParts (shiftedStaircase a 1) (shiftedStaircase b 1)
  have h0 : γ.rowLen 0 = b + 1 := by
    rw [rowLen_zero_joinParts_one, rowLen_shiftedStaircase, ite_eq_left (by omega)]
    exact max_eq_right (by omega)
  have hc : γ.colLen 0 = 2 := by
    rw [colLen_zero_joinParts, colLen_zero_shiftedStaircase, colLen_zero_shiftedStaircase]
  have h1 : γ.rowLen 1 = a + 1 := by
    have hcard : γ.card = (a + 1) + (b + 1) := by
      rw [card_joinParts, card_shiftedStaircase, card_shiftedStaircase]; norm_num [Nat.choose]
    rw [card_eq_sum_range_rowLen γ le_rfl, hc, Finset.sum_range_succ, Finset.sum_range_one, h0]
      at hcard; omega
  exact ⟨h0, h1, fun k _ ↦ rowLen_eq_zero_iff.mpr (by omega)⟩

private theorem eval_vec2 {a b : ℕ} {μ : YoungDiagram} {hf : Antitone ![a, b]}
    (hμ : μ = ofRowLensFin ![a, b] hf) :
    μ.rowLen 0 = a ∧ μ.rowLen 1 = b ∧ ∀ k, 2 ≤ k → μ.rowLen k = 0 := by
  subst hμ; exact ⟨rowLen_ofRowLensFin _ hf 0, rowLen_ofRowLensFin _ hf 1,
    fun _ hk ↦ rowLen_ofRowLensFin_eq_zero_of_le _ hf hk⟩

private theorem eval_vec4 {a b c d : ℕ} {μ : YoungDiagram} {hf : Antitone ![a, b, c, d]}
    (hμ : μ = ofRowLensFin ![a, b, c, d] hf) :
    μ.rowLen 0 = a ∧ μ.rowLen 1 = b ∧ μ.rowLen 2 = c ∧ μ.rowLen 3 = d ∧
      ∀ k, 4 ≤ k → μ.rowLen k = 0 := by
  subst hμ
  exact ⟨rowLen_ofRowLensFin _ hf 0, rowLen_ofRowLensFin _ hf 1, rowLen_ofRowLensFin _ hf 2,
    rowLen_ofRowLensFin _ hf 3, fun _ hk ↦ rowLen_ofRowLensFin_eq_zero_of_le _ hf hk⟩

private theorem dropRows_eq_staircase_one {μ : YoungDiagram} {d p : ℕ} (h0 : μ.rowLen d = p + 1)
    (hge : ∀ k, d + 1 ≤ k → μ.rowLen k = 0) : μ.dropRows d = shiftedStaircase p 1 :=
  rowLen_injective (funext fun j ↦ by
    rw [rowLen_dropRows, rowLen_shiftedStaircase]; rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [add_zero, h0, ite_eq_left (by omega)]
    · rw [hge _ (by omega), ite_eq_right (by omega)])

/-- Witness for Konan's one-step K1 move at `r = 2`: `konanMap 2 (4, 4) = (5, 3)`.
Also witnesses `¬ γ.AvoidsFrobeniusTop 2` (since `2 ∈ γ.frobeniusTop`). -/
theorem konanMap_two_four_four :
    let γ := ofRowLensFin ![4, 4] (Fin.antitone_iff_succ_le.mpr (by decide))
    let ν := ofRowLensFin ![5, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    γ.mexFrom 2 = 3 ∧ γ.IsOddMexFrom 2 ∧ 2 ∈ γ.frobeniusTop ∧ γ.frobeniusCritIdx 2 = 2 ∧
      konanStepK1 2 γ = ν ∧ konanMap 2 γ = ν ∧ ν.AvoidsFrobeniusTop 2 := by
  set γ := ofRowLensFin ![4, 4] (Fin.antitone_iff_succ_le.mpr (by decide)) with hγ_def
  set ν := ofRowLensFin ![5, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) with hν_def
  obtain ⟨hγ0, hγ1, hγ2⟩ := eval_vec2 hγ_def; obtain ⟨hν0, hν1, hν2⟩ := eval_vec2 hν_def
  have hm3 : γ.rowMult 3 = 0 := by
    rw [rowMult_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
    have := hi.1.trans_le (colLen_zero_ofRowLensFin_le _ _)
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega
  have hmex : γ.mexFrom 2 = 3 := mexFrom_eq_iff.mpr ⟨by omega, hm3, fun _ _ _ ↦ by omega⟩
  have hodd : γ.IsOddMexFrom 2 := isOddMexFrom_iff.mpr ⟨0, by simpa using hmex⟩
  have hcrit : γ.frobeniusCritIdx 2 = 2 := frobeniusCritIdx_eq_of_bounds
    (fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega)
    (by have := hγ2 2 le_rfl; omega)
  have hmem : 2 ∈ γ.frobeniusTop :=
    mem_frobeniusTop_iff_frobeniusCritIdx.mpr ⟨by omega, by rw [hcrit, hγ1]⟩
  have hinv : γ.rowLen 0 ≠ 3 := by omega
  have hstep : konanStepK1 2 γ = ν := rowLen_injective (funext fun i ↦ by
    have hdrop0 : γ.dropRows 2 = ⊥ :=
      rowLen_injective (funext fun j ↦ by rw [rowLen_dropRows, hγ2 _ (by omega), rowLen_bot])
    rw [rowLen_konanStepK1 hmem hinv, hcrit, hdrop0, joinParts_bot]
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · simp [hγ0, hν0]
    · simp [rowLen_shiftedStaircase, hν1]
    · rw [ite_eq_right (by omega), rowLen_shiftedStaircase, ite_eq_right (by omega), hν2 i hi2])
  have hν : ν.AvoidsFrobeniusTop 2 := by
    rw [avoidsFrobeniusTop_iff, mem_frobeniusTop_iff_frobeniusCritIdx,
      frobeniusCritIdx_eq_of_bounds (d := 1) (fun i hi ↦ by rw [Nat.lt_one_iff.mp hi, hν0]; omega)
        (by omega)]
    rintro ⟨_, h⟩; simp [hν0] at h
  have hmap : konanMap 2 γ = ν := by
    rw [konanMap_eq_of_isOddMexFrom hodd, hmex, show (3 - 2 - 1) / 2 = 0 by omega, Nat.mul_zero,
      shiftedStaircase_zero, sdiffParts_bot_right, konanFwdOrbit_step,
      ite_eq_left ⟨by simpa using hinv, by simp [hmem]⟩, konanFwdStep_def]
    dsimp only
    rw [ite_eq_left (by simpa using hmem), Nat.mul_zero, Nat.add_zero, hstep, konanFwdOrbit_step,
      ite_eq_right fun hc ↦ absurd ⟨rfl, avoidsFrobeniusTop_iff.mp hν⟩ hc.2]
  exact ⟨hmex, hodd, hmem, hcrit, hstep, hmap, hν⟩

/-- Witness for Konan's three-step orbit `(6, 5, 4, 3)` at `r = 2` (`K2 ↦ K2 ↦ K1`), yielding
`konanMap 2 (6, 5, 4, 3) = (6, 6, 3, 3)`. -/
theorem konanMap_two_six_five_four_three :
    let γ := ofRowLensFin ![6, 5, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ₁ := ofRowLensFin ![6, 5] (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ₂ := ofRowLensFin ![5, 5, 5, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    let ν := ofRowLensFin ![6, 6, 3, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
    γ.mexFrom 2 = 7 ∧ γ.IsOddMexFrom 2 ∧
      konanFwdStep 2 (2, ⊥) = (1, μ₁) ∧ konanFwdStep 2 (1, μ₁) = (0, μ₂) ∧
      konanFwdStep 2 (0, μ₂) = (0, ν) ∧ konanMap 2 γ = ν ∧ ν.AvoidsFrobeniusTop 2 := by
  set γ := ofRowLensFin ![6, 5, 4, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) with hγ_def
  set μ₁ := ofRowLensFin ![6, 5] (Fin.antitone_iff_succ_le.mpr (by decide)) with hμ₁_def
  set μ₂ := ofRowLensFin ![5, 5, 5, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) with hμ₂_def
  set ν := ofRowLensFin ![6, 6, 3, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) with hν_def
  obtain ⟨hγ0, hγ1, hγ2, hγ3, hγ4⟩ := eval_vec4 hγ_def
  obtain ⟨hμ₁0, hμ₁1, hμ₁2⟩ := eval_vec2 hμ₁_def
  obtain ⟨hμ₂0, hμ₂1, hμ₂2, hμ₂3, hμ₂4⟩ := eval_vec4 hμ₂_def
  obtain ⟨hν0, hν1, hν2, hν3, hν4⟩ := eval_vec4 hν_def
  have hγ_eq : γ = shiftedStaircase 2 4 := rowLen_injective (funext fun i ↦ by
    rw [rowLen_shiftedStaircase]; split_ifs with hi
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> omega
    · exact hγ4 i (Nat.not_lt.mp hi))
  have hmex : γ.mexFrom 2 = 7 := by rw [hγ_eq, mexFrom_shiftedStaircase]
  have hodd : γ.IsOddMexFrom 2 := isOddMexFrom_iff.mpr ⟨2, by simpa using hmex⟩
  have hstep1 : konanFwdStep 2 (2, ⊥) = (1, μ₁) := by
    have hnot : 6 ∉ (⊥ : YoungDiagram).frobeniusTop := by simp
    rw [konanFwdStep_def]; dsimp only
    simp only [Nat.reduceMul, Nat.reduceAdd, hnot, ↓reduceIte, Nat.reduceLeDiff]
    congr 1; refine rowLen_injective (funext fun i ↦ ?_)
    have hdrop0 : (⊥ : YoungDiagram).dropRows 0 = ⊥ :=
      rowLen_injective (funext fun j ↦ by simp [rowLen_dropRows])
    rw [rowLen_konanStepK2 hnot (by omega), frobeniusCritIdx_bot, hdrop0, joinParts_bot]
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · simp [hμ₁0]
    · simp [rowLen_shiftedStaircase, hμ₁1]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), rowLen_shiftedStaircase,
        ite_eq_right (by omega), hμ₁2 i hi2]
  have hcrit1 : μ₁.frobeniusCritIdx 4 = 1 := frobeniusCritIdx_eq_of_bounds
    (fun i hi ↦ by rw [Nat.lt_one_iff.mp hi, hμ₁0]; omega) (by omega)
  have hnot1 : 4 ∉ μ₁.frobeniusTop := by
    rw [mem_frobeniusTop_iff_frobeniusCritIdx, hcrit1]; rintro ⟨_, h⟩; simp [hμ₁0] at h
  have hstep2 : konanFwdStep 2 (1, μ₁) = (0, μ₂) := by
    rw [konanFwdStep_def]; dsimp only
    simp only [mul_one, Nat.reduceAdd, hnot1, ↓reduceIte, le_rfl, tsub_self]
    congr 1; refine rowLen_injective (funext fun i ↦ ?_)
    have hj := joinParts_staircase_one_pair 2 4 (by omega)
    rw [rowLen_konanStepK2 hnot1 (by omega), hcrit1, dropRows_eq_staircase_one hμ₁1 hμ₁2]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | hi4
    · simp [hμ₁0, hμ₂0]
    · simp [hμ₂1]
    · simp [hj.1, hμ₂2]
    · simp [hj.2.1, hμ₂3]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hj.2.2 _ (by omega), hμ₂4 i hi4]
  have hcrit2 : μ₂.frobeniusCritIdx 2 = 3 := frobeniusCritIdx_eq_of_bounds
    (fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> omega)
    (by omega)
  have hmem2 : 2 ∈ μ₂.frobeniusTop :=
    mem_frobeniusTop_iff_frobeniusCritIdx.mpr ⟨by omega, by rw [hcrit2, hμ₂2]⟩
  have hinv2 : μ₂.rowLen 0 ≠ 3 := by omega
  have hstep3 : konanFwdStep 2 (0, μ₂) = (0, ν) := by
    rw [konanFwdStep_def]; dsimp only; simp only [mul_zero, add_zero, hmem2, ↓reduceIte]
    congr 1; refine rowLen_injective (funext fun i ↦ ?_)
    have hj := joinParts_staircase_one_pair 2 2 le_rfl
    rw [rowLen_konanStepK1 hmem2 hinv2, hcrit2, dropRows_eq_staircase_one hμ₂3 hμ₂4]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | hi4
    · simp [hμ₂0, hν0]
    · simp [hμ₂1, hν1]
    · simp [hj.1, hν2]
    · simp [hj.2.1, hν3]
    · rw [ite_eq_right (by omega), hj.2.2 _ (by omega), hν4 i hi4]
  have hν : ν.AvoidsFrobeniusTop 2 := by
    rw [avoidsFrobeniusTop_iff, mem_frobeniusTop_iff_frobeniusCritIdx,
      frobeniusCritIdx_eq_of_bounds (d := 2)
        (fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega) (by omega)]
    rintro ⟨_, h⟩; simp [hν1] at h
  have hmap : konanMap 2 γ = ν := by
    rw [konanMap_eq_of_isOddMexFrom hodd, hmex, show (7 - 2 - 1) / 2 = 2 by omega, hγ_eq,
      sdiffParts_self_eq_bot, konanFwdOrbit_step, ite_eq_left ⟨by simp, by simp⟩, hstep1,
      konanFwdOrbit_step, ite_eq_left ⟨by dsimp; omega, by simp⟩, hstep2,
      konanFwdOrbit_step, ite_eq_left ⟨by simpa using hinv2, by simp [hmem2]⟩, hstep3,
      konanFwdOrbit_step, ite_eq_right fun hc ↦ absurd ⟨rfl, avoidsFrobeniusTop_iff.mp hν⟩ hc.2]
  exact ⟨hmex, hodd, hstep1, hstep2, hstep3, hmap, hν⟩

/-- Negative and fixed-point witnesses at `r = 2`: `(3)` fails `IsOddMexFrom 2` (and `konanMap 2`
acts as the identity on it), while `⊥` is a fixed point in both `M_2` and `F_2`. -/
theorem konanMap_two_witnesses :
    let γ := shiftedStaircase 2 1
    ¬ γ.IsOddMexFrom 2 ∧ konanMap 2 γ = γ ∧
      (⊥ : YoungDiagram).IsOddMexFrom 2 ∧ (⊥ : YoungDiagram).AvoidsFrobeniusTop 2 ∧
      konanMap 2 ⊥ = ⊥ ∧ konanInv 2 ⊥ = ⊥ := by
  have hneg : ¬ (shiftedStaircase 2 1).IsOddMexFrom 2 := by
    rw [isOddMexFrom_iff, mexFrom_shiftedStaircase]; rintro ⟨t, ht⟩; omega
  exact ⟨hneg, konanMap_of_not_isOddMexFrom hneg,
    isOddMexFrom_iff.mpr ⟨0, by simp [mexFrom_bot]⟩, by simp [avoidsFrobeniusTop_iff],
    konanMap_eq_self_of_rowMult_eq_zero (by simp) (by simp),
    konanInv_eq_self_of_rowMult_eq_zero (by simp) (by simp)⟩

end YoungDiagram

namespace Nat.Partition

/-- **Konan's bijection on integer partitions of `n`**:
`{p : n.Partition // (YoungDiagram.ofPartition p).IsOddMexFrom r} ≃
{q : n.Partition // (YoungDiagram.ofPartition q).AvoidsFrobeniusTop r}`. -/
noncomputable def konanEquiv (r n : ℕ) :
    {p : n.Partition // (YoungDiagram.ofPartition p).IsOddMexFrom r} ≃
      {q : n.Partition // (YoungDiagram.ofPartition q).AvoidsFrobeniusTop r} where
  toFun p :=
    ⟨(YoungDiagram.konanMap r (YoungDiagram.ofPartition p.val)).toPartition
        (by rw [YoungDiagram.card_konanMap, YoungDiagram.card_ofPartition]),
      by simpa [YoungDiagram.ofPartition_toPartition] using
        YoungDiagram.avoidsFrobeniusTop_konanMap p.property⟩
  invFun q :=
    ⟨(YoungDiagram.konanInv r (YoungDiagram.ofPartition q.val)).toPartition
        (by rw [YoungDiagram.card_konanInv, YoungDiagram.card_ofPartition]),
      by simpa [YoungDiagram.ofPartition_toPartition] using
        YoungDiagram.isOddMexFrom_konanInv q.property⟩
  left_inv p := Subtype.ext (YoungDiagram.ofPartition_injective (by
    simp [YoungDiagram.ofPartition_toPartition, YoungDiagram.konanInv_konanMap p.property]))
  right_inv q := Subtype.ext (YoungDiagram.ofPartition_injective (by
    simp [YoungDiagram.ofPartition_toPartition, YoungDiagram.konanMap_konanInv q.property]))

@[simp]
theorem ofPartition_konanEquiv_apply (r n : ℕ)
    (p : {p : n.Partition // (YoungDiagram.ofPartition p).IsOddMexFrom r}) :
    YoungDiagram.ofPartition (konanEquiv r n p).val =
      YoungDiagram.konanMap r (YoungDiagram.ofPartition p.val) := by simp [konanEquiv]

@[simp]
theorem ofPartition_konanEquiv_symm_apply (r n : ℕ)
    (q : {q : n.Partition // (YoungDiagram.ofPartition q).AvoidsFrobeniusTop r}) :
    YoungDiagram.ofPartition ((konanEquiv r n).symm q).val =
      YoungDiagram.konanInv r (YoungDiagram.ofPartition q.val) := by simp [konanEquiv]

/-- `Nat.Partition.konanEquiv` preserves the number of parts `parts.card`. -/
theorem parts_card_konanEquiv (r n : ℕ)
    (p : {p : n.Partition // (YoungDiagram.ofPartition p).IsOddMexFrom r}) :
    (konanEquiv r n p).val.parts.card = p.val.parts.card := by
  rw [← YoungDiagram.colLen_zero_ofPartition, ← YoungDiagram.colLen_zero_ofPartition,
    ofPartition_konanEquiv_apply, YoungDiagram.colLen_zero_konanMap]

end Nat.Partition
