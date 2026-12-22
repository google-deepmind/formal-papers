module

public import PaperLib.Topology.MetricSpace.LowerBoxDimension

/-!
# Dyadic Box-Counting Dimension on `[0, 1]`

This module develops dyadic intervals on $[0, 1] \subseteq \mathbb{R}$, dyadic covering counts
(`Metric.dyadicInterFinset` and `Metric.dyadicClosedInterFinset`), finite union stability of
`Metric.upperBoxDim`, endpoint excision on $[0, 1)$, and the dyadic logarithmic `limsup`/`liminf`
characterizations of `Metric.upperBoxDim` and `Metric.lowerBoxDim`, together with two-sided
exponential dyadic cardinality bounds when $\dim_{\mathrm{H}}(A) = \overline{\dim}_{\mathrm{B}}(A)$.

## Main declarations

- `Metric.dyadicIntervalHalfOpen`, `Metric.dyadicIntervalClosed`: half-open and closed dyadic
  intervals of level $j \in \mathbb{N}$ and index $k \in \mathbb{N}$.
- `Metric.dyadicInterFinset`, `Metric.dyadicClosedInterFinset`: finite index sets of level-$j$
  dyadic intervals in $[0, 1]$ intersecting $A \subseteq \mathbb{R}$, with `_def`, `_iff`,
  disjointness, nesting, covering, monotonicity in $j$, and half-open versus closed cardinality
  comparisons.
- `Metric.HasBoxScaling.union`, `Metric.upperBoxDim_union`,
  `Metric.upperBoxDim_inter_Ico_zero_one`, `Metric.dimH_inter_Ico_zero_one`: finite union stability
  of upper box-counting dimension and endpoint excision for subsets of $[0, 1]$.
- `Metric.coveringNumber_le_dyadicClosedInterFinset_card`,
  `Metric.coveringNumber_le_dyadicInterFinset_card`,
  `Metric.dyadicClosedInterFinset_card_add_two_div_three_le_packingNumber`: covering--packing
  sandwich at dyadic scales $2^{-j}$.
- `Metric.upperBoxDim_eq_limsup_dyadicClosedInterFinset`,
  `Metric.upperBoxDim_eq_limsup_dyadicInterFinset`,
  `Metric.lowerBoxDim_eq_liminf_dyadicClosedInterFinset`,
  `Metric.lowerBoxDim_eq_liminf_dyadicInterFinset`: dyadic logarithmic `limsup` and `liminf`
  identities on $[0, 1]$.
- `Metric.exists_dyadicInterFinset_card_bounds`,
  `Metric.exists_dyadicClosedInterFinset_card_bounds`: two-sided exponential growth bounds
  $2^{j(H - \varepsilon)} \le N_j(A) \le 2^{j(H + \varepsilon)}$ when $A \subseteq [0, 1]$
  satisfies $\dim_{\mathrm{H}}(A) = \overline{\dim}_{\mathrm{B}}(A) = H > 0$.
- `Metric.exists_dyadicInterFinset_card_bounds_Icc_zero_one_witness`,
  `Metric.not_exists_dyadicInterFinset_lower_bound_singleton_zero`,
  `Metric.upperBoxDim_Icc_one_two_ne_limsup_dyadicInterFinset`: positive and negative witnesses on
  $[0, 1]$, $\{0\}$, and $[1, 2]$.

## References

* Céline Esser, Béatrice Vedel, *Constructing self-similar subsets within the fractal support of
  Lacunary Wavelet Series for their multifractal analysis*, arXiv:2501.17712 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Dyadic Intervals and Dyadic Intersection Finsets -/

section DyadicIntervals

/-- The $k$-th half-open dyadic interval of level $j \in \mathbb{N}$:
$[k \cdot 2^{-j}, (k + 1) \cdot 2^{-j}) \subseteq \mathbb{R}$. -/
noncomputable def dyadicIntervalHalfOpen (j k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) * (2 : ℝ)⁻¹ ^ j) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j)

/-- The $k$-th closed dyadic interval of level $j \in \mathbb{N}$:
$[k \cdot 2^{-j}, (k + 1) \cdot 2^{-j}] \subseteq \mathbb{R}$. -/
noncomputable def dyadicIntervalClosed (j k : ℕ) : Set ℝ :=
  Set.Icc ((k : ℝ) * (2 : ℝ)⁻¹ ^ j) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j)

/-- Definitional unfolding of `Metric.dyadicIntervalHalfOpen`. -/
theorem dyadicIntervalHalfOpen_def (j k : ℕ) :
    dyadicIntervalHalfOpen j k =
      Set.Ico ((k : ℝ) * (2 : ℝ)⁻¹ ^ j) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j) :=
  rfl

/-- Membership characterization for `Metric.dyadicIntervalHalfOpen`. -/
@[simp, grind =]
theorem mem_dyadicIntervalHalfOpen_iff {j k : ℕ} {x : ℝ} :
    x ∈ dyadicIntervalHalfOpen j k ↔
      (k : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ x ∧ x < ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j :=
  Iff.rfl

/-- Definitional unfolding of `Metric.dyadicIntervalClosed`. -/
theorem dyadicIntervalClosed_def (j k : ℕ) :
    dyadicIntervalClosed j k =
      Set.Icc ((k : ℝ) * (2 : ℝ)⁻¹ ^ j) (((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j) :=
  rfl

/-- Membership characterization for `Metric.dyadicIntervalClosed`. -/
@[simp, grind =]
theorem mem_dyadicIntervalClosed_iff {j k : ℕ} {x : ℝ} :
    x ∈ dyadicIntervalClosed j k ↔
      (k : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ x ∧ x ≤ ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j :=
  Iff.rfl

/-- Every half-open dyadic interval is contained in the corresponding closed dyadic interval. -/
theorem dyadicIntervalHalfOpen_subset_dyadicIntervalClosed (j k : ℕ) :
    dyadicIntervalHalfOpen j k ⊆ dyadicIntervalClosed j k :=
  Ico_subset_Icc_self

private lemma inv_two_pow_pos (j : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity

private lemma pow_sub_mul_inv_pow {j j' : ℕ} (hj : j ≤ j') :
    (2 : ℝ) ^ (j' - j) * (2 : ℝ)⁻¹ ^ j' = (2 : ℝ)⁻¹ ^ j := by
  calc
    (2 : ℝ) ^ (j' - j) * (2 : ℝ)⁻¹ ^ j'
      = (2 : ℝ) ^ (j' - j) * ((2 : ℝ)⁻¹ ^ (j' - j) * (2 : ℝ)⁻¹ ^ j) := by
          rw [← pow_add, Nat.sub_add_cancel hj]
    _ = ((2 : ℝ) * (2 : ℝ)⁻¹) ^ (j' - j) * (2 : ℝ)⁻¹ ^ j := by
          rw [← mul_assoc, ← mul_pow]
    _ = (2 : ℝ)⁻¹ ^ j := by simp

/-- Every half-open dyadic interval is nonempty. -/
theorem dyadicIntervalHalfOpen_nonempty (j k : ℕ) :
    (dyadicIntervalHalfOpen j k).Nonempty := by
  refine ⟨(k : ℝ) * (2 : ℝ)⁻¹ ^ j, le_rfl, ?_⟩
  have hpos := inv_two_pow_pos j
  nlinarith

/-- Every closed dyadic interval is nonempty. -/
theorem dyadicIntervalClosed_nonempty (j k : ℕ) :
    (dyadicIntervalClosed j k).Nonempty :=
  (dyadicIntervalHalfOpen_nonempty j k).mono
    (dyadicIntervalHalfOpen_subset_dyadicIntervalClosed j k)

/-- For $k < 2^j$, `dyadicIntervalHalfOpen j k` lies in $[0, 1)$. -/
theorem dyadicIntervalHalfOpen_subset_Ico_zero_one {j k : ℕ} (hk : k < 2 ^ j) :
    dyadicIntervalHalfOpen j k ⊆ Set.Ico 0 1 := by
  intro x hx
  rw [mem_dyadicIntervalHalfOpen_iff] at hx
  have hpos := inv_two_pow_pos j
  have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.succ_le_of_lt hk
  refine ⟨le_trans (mul_nonneg k.cast_nonneg hpos.le) hx.1, hx.2.trans_le ?_⟩
  calc
    ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j :=
      mul_le_mul_of_nonneg_right hk1 hpos.le
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- For $k < 2^j$, `dyadicIntervalClosed j k` lies in $[0, 1]$. -/
theorem dyadicIntervalClosed_subset_Icc_zero_one {j k : ℕ} (hk : k < 2 ^ j) :
    dyadicIntervalClosed j k ⊆ Set.Icc 0 1 := by
  intro x hx
  rw [mem_dyadicIntervalClosed_iff] at hx
  have hpos := inv_two_pow_pos j
  have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.succ_le_of_lt hk
  refine ⟨le_trans (mul_nonneg k.cast_nonneg hpos.le) hx.1, hx.2.trans ?_⟩
  calc
    ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ j :=
      mul_le_mul_of_nonneg_right hk1 hpos.le
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

/-- Two points in the same level-$j$ closed dyadic interval lie at distance at most $2^{-j}$. -/
theorem dist_le_of_mem_dyadicIntervalClosed {j k : ℕ} {x y : ℝ}
    (hx : x ∈ dyadicIntervalClosed j k) (hy : y ∈ dyadicIntervalClosed j k) :
    dist x y ≤ (2 : ℝ)⁻¹ ^ j := by
  rw [mem_dyadicIntervalClosed_iff] at hx hy
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- Distinct half-open dyadic intervals of the same level are disjoint. -/
theorem disjoint_dyadicIntervalHalfOpen_of_ne {j k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    Disjoint (dyadicIntervalHalfOpen j k₁) (dyadicIntervalHalfOpen j k₂) := by
  have hpos := inv_two_pow_pos j
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this h.symm (lt_of_le_of_ne (not_lt.mp hlt) h.symm)).symm
  have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [mem_dyadicIntervalHalfOpen_iff] at hx₁ hx₂
  have hmid : ((k₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j ≤ (k₂ : ℝ) * (2 : ℝ)⁻¹ ^ j :=
    mul_le_mul_of_nonneg_right hk hpos.le
  linarith

/-- The level-$j$ half-open dyadic intervals are pairwise disjoint. -/
theorem pairwiseDisjoint_dyadicIntervalHalfOpen (j : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (dyadicIntervalHalfOpen j) :=
  fun _ _ _ _ h ↦ disjoint_dyadicIntervalHalfOpen_of_ne h

private lemma dyadic_rescale_bounds {j j' k k' : ℕ} (hj : j ≤ j') (hk : k' / 2 ^ (j' - j) = k) :
    (k : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ (k' : ℝ) * (2 : ℝ)⁻¹ ^ j' ∧
      ((k' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j' ≤ ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j := by
  have hpos := inv_two_pow_pos j'
  have hd_pos : 0 < 2 ^ (j' - j) := pow_pos (by norm_num) _
  have hnat_le : k * 2 ^ (j' - j) ≤ k' := by
    rw [← hk, mul_comm]; exact Nat.mul_div_le k' (2 ^ (j' - j))
  have hnat_lt : k' + 1 ≤ (k + 1) * 2 ^ (j' - j) := Nat.succ_le_of_lt <| by
    rw [← hk, add_mul, one_mul, mul_comm (k' / 2 ^ (j' - j)), mul_comm (2 ^ (j' - j))]
    exact Nat.lt_div_mul_add hd_pos
  have h1 : (k : ℝ) * (2 : ℝ) ^ (j' - j) ≤ (k' : ℝ) := by exact_mod_cast hnat_le
  have h2 : (k' : ℝ) + 1 ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (j' - j) := by exact_mod_cast hnat_lt
  have hlo : (k : ℝ) * ((2 : ℝ) ^ (j' - j) * (2 : ℝ)⁻¹ ^ j') ≤ (k' : ℝ) * (2 : ℝ)⁻¹ ^ j' := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hpos.le
  have hhi : ((k' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j' ≤
      ((k : ℝ) + 1) * ((2 : ℝ) ^ (j' - j) * (2 : ℝ)⁻¹ ^ j') := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hpos.le
  rw [pow_sub_mul_inv_pow hj] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Dyadic nesting for half-open intervals: if $j \le j'$ and $k' / 2^{j' - j} = k$, then
`dyadicIntervalHalfOpen j' k' ⊆ dyadicIntervalHalfOpen j k`. -/
theorem dyadicIntervalHalfOpen_subset_of_le {j j' k k' : ℕ} (hj : j ≤ j')
    (hk : k' / 2 ^ (j' - j) = k) :
    dyadicIntervalHalfOpen j' k' ⊆ dyadicIntervalHalfOpen j k := by
  intro x hx
  rw [mem_dyadicIntervalHalfOpen_iff] at hx ⊢
  obtain ⟨hlo, hhi⟩ := dyadic_rescale_bounds hj hk
  exact ⟨hlo.trans hx.1, hx.2.trans_le hhi⟩

/-- Dyadic nesting for closed intervals: if $j \le j'$ and $k' / 2^{j' - j} = k$, then
`dyadicIntervalClosed j' k' ⊆ dyadicIntervalClosed j k`. -/
theorem dyadicIntervalClosed_subset_of_le {j j' k k' : ℕ} (hj : j ≤ j')
    (hk : k' / 2 ^ (j' - j) = k) :
    dyadicIntervalClosed j' k' ⊆ dyadicIntervalClosed j k := by
  intro x hx
  rw [mem_dyadicIntervalClosed_iff] at hx ⊢
  obtain ⟨hlo, hhi⟩ := dyadic_rescale_bounds hj hk
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

/-- Subset-or-disjoint dichotomy for half-open dyadic intervals when $j \le j'$. -/
theorem dyadicIntervalHalfOpen_subset_or_disjoint {j j' k k' : ℕ} (hj : j ≤ j') :
    dyadicIntervalHalfOpen j' k' ⊆ dyadicIntervalHalfOpen j k ∨
      Disjoint (dyadicIntervalHalfOpen j' k') (dyadicIntervalHalfOpen j k) := by
  by_cases hk : k' / 2 ^ (j' - j) = k
  · exact Or.inl (dyadicIntervalHalfOpen_subset_of_le hj hk)
  · refine Or.inr (Set.disjoint_left.mpr fun x hx' hx ↦ ?_)
    exact Set.disjoint_left.mp (disjoint_dyadicIntervalHalfOpen_of_ne hk)
      (dyadicIntervalHalfOpen_subset_of_le hj rfl hx') hx

private lemma exists_mem_dyadicIntervalHalfOpen_of_mem_Ico {j : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ k < 2 ^ j, x ∈ dyadicIntervalHalfOpen j k := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hinv := inv_two_pow_pos j
  let k : ℕ := ⌊x * (2 : ℝ) ^ j⌋₊
  have hk_lt : k < 2 ^ j := by
    rw [← Nat.cast_lt (α := ℝ)]
    have hfl : (k : ℝ) ≤ x * (2 : ℝ) ^ j := Nat.floor_le (mul_nonneg hx.1 hpos.le)
    have hlt : x * (2 : ℝ) ^ j < (2 : ℝ) ^ j := by simpa using mul_lt_mul_of_pos_right hx.2 hpos
    exact_mod_cast hfl.trans_lt hlt
  refine ⟨k, hk_lt, ?_⟩
  rw [mem_dyadicIntervalHalfOpen_iff]
  have hfl_le : (k : ℝ) ≤ x * (2 : ℝ) ^ j := Nat.floor_le (mul_nonneg hx.1 hpos.le)
  have hlt_fl : x * (2 : ℝ) ^ j < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul_inv : ∀ y : ℝ, (y * (2 : ℝ) ^ j) * (2 : ℝ)⁻¹ ^ j = y := fun y ↦ by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  exact ⟨by simpa [hmul_inv] using mul_le_mul_of_nonneg_right hfl_le hinv.le,
    by simpa [hmul_inv] using mul_lt_mul_of_pos_right hlt_fl hinv⟩

private lemma exists_mem_dyadicIntervalClosed_of_mem_Icc {j : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < 2 ^ j, x ∈ dyadicIntervalClosed j k := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · refine ⟨2 ^ j - 1, Nat.sub_lt (pow_pos (by norm_num) j) Nat.zero_lt_one, ?_⟩
    rw [mem_dyadicIntervalClosed_iff]
    have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    have hk_eq : ((2 ^ j - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sub_add_cancel h2j_pos
    have hright : (((2 ^ j - 1 : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j = 1 := by
      rw [hk_eq, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    have hle : ((2 ^ j - 1 : ℕ) : ℝ) ≤ ((2 ^ j - 1 : ℕ) : ℝ) + 1 :=
      le_add_of_nonneg_right zero_le_one
    exact ⟨(mul_le_mul_of_nonneg_right hle (inv_two_pow_pos j).le).trans_eq hright, hright.ge⟩
  · obtain ⟨k, hk, hmem⟩ := exists_mem_dyadicIntervalHalfOpen_of_mem_Ico ⟨hx.1, hx1⟩
    exact ⟨k, hk, dyadicIntervalHalfOpen_subset_dyadicIntervalClosed j k hmem⟩

/-- The half-open unit interval $[0, 1)$ is the union of the $2^j$ level-$j$ half-open dyadic
intervals. -/
theorem Ico_zero_one_eq_iUnion_dyadicIntervalHalfOpen (j : ℕ) :
    Set.Ico (0 : ℝ) 1 = ⋃ k ∈ Finset.range (2 ^ j), dyadicIntervalHalfOpen j k := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun k hk ↦
    dyadicIntervalHalfOpen_subset_Ico_zero_one (Finset.mem_range.mp hk))
  intro x hx
  obtain ⟨k, hk, hmem⟩ := exists_mem_dyadicIntervalHalfOpen_of_mem_Ico hx
  exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hmem⟩

/-- The closed unit interval $[0, 1]$ is the union of the $2^j$ level-$j$ closed dyadic
intervals. -/
theorem Icc_zero_one_eq_iUnion_dyadicIntervalClosed (j : ℕ) :
    Set.Icc (0 : ℝ) 1 = ⋃ k ∈ Finset.range (2 ^ j), dyadicIntervalClosed j k := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun k hk ↦
    dyadicIntervalClosed_subset_Icc_zero_one (Finset.mem_range.mp hk))
  intro x hx
  obtain ⟨k, hk, hmem⟩ := exists_mem_dyadicIntervalClosed_of_mem_Icc hx
  exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hmem⟩

/-- The finite set of level-$j$ indices $k < 2^j$ whose half-open dyadic interval
`dyadicIntervalHalfOpen j k` meets $A \subseteq \mathbb{R}$. -/
noncomputable def dyadicInterFinset (A : Set ℝ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 ^ j)).filter fun k ↦ (dyadicIntervalHalfOpen j k ∩ A).Nonempty

/-- The finite set of level-$j$ indices $k < 2^j$ whose closed dyadic interval
`dyadicIntervalClosed j k` meets $A \subseteq \mathbb{R}$. -/
noncomputable def dyadicClosedInterFinset (A : Set ℝ) (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2 ^ j)).filter fun k ↦ (dyadicIntervalClosed j k ∩ A).Nonempty

/-- Definitional unfolding of `Metric.dyadicInterFinset`. -/
theorem dyadicInterFinset_def (A : Set ℝ) (j : ℕ) :
    dyadicInterFinset A j = by
      classical
      exact (Finset.range (2 ^ j)).filter fun k ↦ (dyadicIntervalHalfOpen j k ∩ A).Nonempty :=
  rfl

/-- Membership characterization for `Metric.dyadicInterFinset`. -/
@[simp, grind =]
theorem mem_dyadicInterFinset_iff {A : Set ℝ} {j k : ℕ} :
    k ∈ dyadicInterFinset A j ↔ k < 2 ^ j ∧ (dyadicIntervalHalfOpen j k ∩ A).Nonempty := by
  classical
  simp [dyadicInterFinset]

/-- Definitional unfolding of `Metric.dyadicClosedInterFinset`. -/
theorem dyadicClosedInterFinset_def (A : Set ℝ) (j : ℕ) :
    dyadicClosedInterFinset A j = by
      classical
      exact (Finset.range (2 ^ j)).filter fun k ↦ (dyadicIntervalClosed j k ∩ A).Nonempty :=
  rfl

/-- Membership characterization for `Metric.dyadicClosedInterFinset`. -/
@[simp, grind =]
theorem mem_dyadicClosedInterFinset_iff {A : Set ℝ} {j k : ℕ} :
    k ∈ dyadicClosedInterFinset A j ↔ k < 2 ^ j ∧ (dyadicIntervalClosed j k ∩ A).Nonempty := by
  classical
  simp [dyadicClosedInterFinset]

/-- The empty set meets no half-open dyadic interval. -/
@[simp]
theorem dyadicInterFinset_empty (j : ℕ) : dyadicInterFinset (∅ : Set ℝ) j = ∅ := by
  ext k; simp

/-- The empty set meets no closed dyadic interval. -/
@[simp]
theorem dyadicClosedInterFinset_empty (j : ℕ) : dyadicClosedInterFinset (∅ : Set ℝ) j = ∅ := by
  ext k; simp

/-- Monotonicity of `Metric.dyadicInterFinset` under set inclusion. -/
@[gcongr]
theorem dyadicInterFinset_mono {A B : Set ℝ} (hAB : A ⊆ B) (j : ℕ) :
    dyadicInterFinset A j ⊆ dyadicInterFinset B j := fun _ hk ↦ by
  rw [mem_dyadicInterFinset_iff] at hk ⊢
  exact ⟨hk.1, hk.2.mono (inter_subset_inter_right _ hAB)⟩

/-- Monotonicity of `Metric.dyadicClosedInterFinset` under set inclusion. -/
@[gcongr]
theorem dyadicClosedInterFinset_mono {A B : Set ℝ} (hAB : A ⊆ B) (j : ℕ) :
    dyadicClosedInterFinset A j ⊆ dyadicClosedInterFinset B j := fun _ hk ↦ by
  rw [mem_dyadicClosedInterFinset_iff] at hk ⊢
  exact ⟨hk.1, hk.2.mono (inter_subset_inter_right _ hAB)⟩

/-- `dyadicInterFinset` depends only on $A \cap [0, 1)$. -/
@[simp]
theorem dyadicInterFinset_inter_Ico_zero_one (A : Set ℝ) (j : ℕ) :
    dyadicInterFinset (A ∩ Set.Ico 0 1) j = dyadicInterFinset A j := by
  ext k
  simp only [mem_dyadicInterFinset_iff, and_congr_right_iff]
  intro hk
  have heq : dyadicIntervalHalfOpen j k ∩ (A ∩ Set.Ico 0 1) = dyadicIntervalHalfOpen j k ∩ A := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩,
      fun h ↦ ⟨h.1, h.2, dyadicIntervalHalfOpen_subset_Ico_zero_one hk h.1⟩⟩
  rw [heq]

/-- `dyadicClosedInterFinset` depends only on $A \cap [0, 1]$. -/
@[simp]
theorem dyadicClosedInterFinset_inter_Icc_zero_one (A : Set ℝ) (j : ℕ) :
    dyadicClosedInterFinset (A ∩ Set.Icc 0 1) j = dyadicClosedInterFinset A j := by
  ext k
  simp only [mem_dyadicClosedInterFinset_iff, and_congr_right_iff]
  intro hk
  have heq : dyadicIntervalClosed j k ∩ (A ∩ Set.Icc 0 1) = dyadicIntervalClosed j k ∩ A := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩,
      fun h ↦ ⟨h.1, h.2, dyadicIntervalClosed_subset_Icc_zero_one hk h.1⟩⟩
  rw [heq]

/-- Every half-open dyadic interval meeting $A$ also meets $A$ as a closed dyadic interval. -/
theorem dyadicInterFinset_subset_dyadicClosedInterFinset (A : Set ℝ) (j : ℕ) :
    dyadicInterFinset A j ⊆ dyadicClosedInterFinset A j := fun _ hk ↦ by
  rw [mem_dyadicInterFinset_iff] at hk
  rw [mem_dyadicClosedInterFinset_iff]
  exact ⟨hk.1, hk.2.mono (inter_subset_inter_left A
    (dyadicIntervalHalfOpen_subset_dyadicIntervalClosed j _))⟩

/-- Covering of $A \cap [0, 1)$ by the half-open dyadic intervals indexed by
`dyadicInterFinset A j`. -/
theorem inter_Ico_zero_one_subset_iUnion_dyadicInterFinset (A : Set ℝ) (j : ℕ) :
    A ∩ Set.Ico 0 1 ⊆ ⋃ k ∈ dyadicInterFinset A j, dyadicIntervalHalfOpen j k := by
  rintro x ⟨hxA, hxIco⟩
  obtain ⟨k, hk, hmem⟩ := exists_mem_dyadicIntervalHalfOpen_of_mem_Ico hxIco
  exact mem_iUnion₂.mpr ⟨k, mem_dyadicInterFinset_iff.mpr ⟨hk, ⟨x, hmem, hxA⟩⟩, hmem⟩

/-- Covering of $A \cap [0, 1]$ by the closed dyadic intervals indexed by
`dyadicClosedInterFinset A j`. -/
theorem inter_Icc_zero_one_subset_iUnion_dyadicClosedInterFinset (A : Set ℝ) (j : ℕ) :
    A ∩ Set.Icc 0 1 ⊆ ⋃ k ∈ dyadicClosedInterFinset A j, dyadicIntervalClosed j k := by
  rintro x ⟨hxA, hxIcc⟩
  obtain ⟨k, hk, hmem⟩ := exists_mem_dyadicIntervalClosed_of_mem_Icc hxIcc
  exact mem_iUnion₂.mpr ⟨k, mem_dyadicClosedInterFinset_iff.mpr ⟨hk, ⟨x, hmem, hxA⟩⟩, hmem⟩

private lemma div_pow_lt_of_lt_pow {j j' k' : ℕ} (hj : j ≤ j') (hk' : k' < 2 ^ j') :
    k' / 2 ^ (j' - j) < 2 ^ j := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) _), ← pow_add, Nat.add_sub_cancel' hj]
  exact hk'

/-- For $j \le j'$, the level-$j$ half-open dyadic intersection count is at most the level-$j'$
count. -/
theorem dyadicInterFinset_card_mono {A : Set ℝ} {j j' : ℕ} (hj : j ≤ j') :
    (dyadicInterFinset A j).card ≤ (dyadicInterFinset A j').card := by
  have himg : (dyadicInterFinset A j').image (· / 2 ^ (j' - j)) = dyadicInterFinset A j := by
    ext k
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k', hk', rfl⟩
      rw [mem_dyadicInterFinset_iff] at hk' ⊢
      exact ⟨div_pow_lt_of_lt_pow hj hk'.1,
        hk'.2.mono (inter_subset_inter_left A (dyadicIntervalHalfOpen_subset_of_le hj rfl))⟩
    · intro hk
      rw [mem_dyadicInterFinset_iff] at hk
      obtain ⟨x, hxI, hxA⟩ := hk.2
      obtain ⟨k', hk', hxI'⟩ :=
        exists_mem_dyadicIntervalHalfOpen_of_mem_Ico (j := j')
          (dyadicIntervalHalfOpen_subset_Ico_zero_one hk.1 hxI)
      refine ⟨k', mem_dyadicInterFinset_iff.mpr ⟨hk', ⟨x, hxI', hxA⟩⟩, ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_dyadicIntervalHalfOpen_of_ne hne)
        (dyadicIntervalHalfOpen_subset_of_le hj rfl hxI') hxI
  rw [← himg]
  exact Finset.card_image_le

/-- For $j \le j'$, the level-$j$ closed dyadic intersection count is at most the level-$j'$
count. -/
theorem dyadicClosedInterFinset_card_mono {A : Set ℝ} {j j' : ℕ} (hj : j ≤ j') :
    (dyadicClosedInterFinset A j).card ≤ (dyadicClosedInterFinset A j').card := by
  have himg : (dyadicClosedInterFinset A j').image (· / 2 ^ (j' - j)) =
      dyadicClosedInterFinset A j := by
    ext k
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k', hk', rfl⟩
      rw [mem_dyadicClosedInterFinset_iff] at hk' ⊢
      exact ⟨div_pow_lt_of_lt_pow hj hk'.1,
        hk'.2.mono (inter_subset_inter_left A (dyadicIntervalClosed_subset_of_le hj rfl))⟩
    · intro hk
      rw [mem_dyadicClosedInterFinset_iff] at hk
      obtain ⟨x, hxI, hxA⟩ := hk.2
      rw [mem_dyadicIntervalClosed_iff] at hxI
      rcases eq_or_lt_of_le hxI.2 with hxr | hxlt
      · let d : ℕ := 2 ^ (j' - j)
        have hd_pos : 0 < d := pow_pos (by norm_num) _
        let k' : ℕ := (k + 1) * d - 1
        have hk'_div : k' / d = k := by
          have h1 : k * d + (d - 1) = k' := by dsimp [k']; rw [add_mul, one_mul]; omega
          rw [← h1, mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), add_zero]
        have hk'_lt : k' < 2 ^ j' := by
          have hm : (k + 1) * d ≤ 2 ^ j * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hk.1)
          have hpow : 2 ^ j * d = 2 ^ j' := by dsimp [d]; rw [← pow_add, Nat.add_sub_cancel' hj]
          exact lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos k) hd_pos) Nat.zero_lt_one)
            (hm.trans_eq hpow)
        have hhi_eq : ((k' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j' = ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j := by
          have hk'1 : (k' : ℝ) + 1 = ((k : ℝ) + 1) * (2 : ℝ) ^ (j' - j) := by
            exact_mod_cast Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) hd_pos)
          rw [hk'1, mul_assoc, pow_sub_mul_inv_pow hj]
        have hlen : (k' : ℝ) * (2 : ℝ)⁻¹ ^ j' ≤ ((k' : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j' :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (inv_two_pow_pos j').le
        exact ⟨k', mem_dyadicClosedInterFinset_iff.mpr
          ⟨hk'_lt, ⟨x, ⟨hxr ▸ hhi_eq ▸ hlen, hxr ▸ hhi_eq.ge⟩, hxA⟩⟩, hk'_div⟩
      · obtain ⟨k', hk', hxI'⟩ := exists_mem_dyadicIntervalHalfOpen_of_mem_Ico (j := j')
          (dyadicIntervalHalfOpen_subset_Ico_zero_one hk.1 ⟨hxI.1, hxlt⟩)
        have hk'_div : k' / 2 ^ (j' - j) = k := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_dyadicIntervalHalfOpen_of_ne hne)
            (dyadicIntervalHalfOpen_subset_of_le hj rfl hxI') ⟨hxI.1, hxlt⟩
        exact ⟨k', mem_dyadicClosedInterFinset_iff.mpr
          ⟨hk', ⟨x, dyadicIntervalHalfOpen_subset_dyadicIntervalClosed j' k' hxI', hxA⟩⟩,
          hk'_div⟩
  rw [← himg]
  exact Finset.card_image_le

/-- The half-open dyadic count is at most the closed dyadic count at every level $j$. -/
theorem dyadicInterFinset_card_le_dyadicClosedInterFinset_card (A : Set ℝ) (j : ℕ) :
    (dyadicInterFinset A j).card ≤ (dyadicClosedInterFinset A j).card :=
  Finset.card_le_card (dyadicInterFinset_subset_dyadicClosedInterFinset A j)

private lemma dyadicClosedInterFinset_subset_union_shift {A : Set ℝ} {j : ℕ} :
    dyadicClosedInterFinset A j ⊆
      insert (2 ^ j - 1)
        (dyadicInterFinset A j ∪ (dyadicInterFinset A j).image (· - 1)) := by
  intro k hk
  rw [mem_dyadicClosedInterFinset_iff] at hk
  obtain ⟨x, hxI, hxA⟩ := hk.2
  rw [mem_dyadicIntervalClosed_iff] at hxI
  rcases eq_or_lt_of_le hxI.2 with hxr | hxlt
  · by_cases hk1 : k + 1 < 2 ^ j
    · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      rw [Finset.mem_image]
      refine ⟨k + 1, mem_dyadicInterFinset_iff.mpr ⟨hk1, ⟨x, ?_, hxA⟩⟩, by omega⟩
      rw [mem_dyadicIntervalHalfOpen_iff]
      have hlt : ((k : ℝ) + 1) < ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      refine ⟨by push_cast; exact hxr.ge, ?_⟩
      rw [hxr]
      exact mul_lt_mul_of_pos_right hlt (inv_two_pow_pos j)
    · exact Finset.mem_insert.mpr (Or.inl (by omega))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (mem_dyadicInterFinset_iff.mpr ⟨hk.1, ⟨x, ⟨hxI.1, hxlt⟩, hxA⟩⟩))

/-- When $1 \notin A$, the closed dyadic count is at most twice the half-open dyadic count. -/
theorem dyadicClosedInterFinset_card_le_of_notMem_one {A : Set ℝ} (h1 : (1 : ℝ) ∉ A) (j : ℕ) :
    (dyadicClosedInterFinset A j).card ≤ 2 * (dyadicInterFinset A j).card := by
  have hsub : dyadicClosedInterFinset A j ⊆
      dyadicInterFinset A j ∪ (dyadicInterFinset A j).image (· - 1) := by
    intro k hk
    rcases Finset.mem_insert.mp (dyadicClosedInterFinset_subset_union_shift hk) with rfl | hrest
    · rw [mem_dyadicClosedInterFinset_iff] at hk
      obtain ⟨x, hxI, hxA⟩ := hk.2
      rw [mem_dyadicIntervalClosed_iff] at hxI
      have hright : (((2 ^ j - 1 : ℕ) : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j = 1 := by
        have : ((2 ^ j - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sub_add_cancel (Nat.one_le_pow j 2 (by norm_num))
        rw [this, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      rcases eq_or_lt_of_le (hxI.2.trans_eq hright) with rfl | hxlt
      · exact absurd hxA h1
      · exact Finset.mem_union_left _ (mem_dyadicInterFinset_iff.mpr
          ⟨hk.1, ⟨x, ⟨hxI.1, hxlt.trans_eq hright.symm⟩, hxA⟩⟩)
    · exact hrest
  calc
    (dyadicClosedInterFinset A j).card
      ≤ (dyadicInterFinset A j ∪ (dyadicInterFinset A j).image (· - 1)).card :=
        Finset.card_le_card hsub
    _ ≤ (dyadicInterFinset A j).card + ((dyadicInterFinset A j).image (· - 1)).card :=
        Finset.card_union_le _ _
    _ ≤ (dyadicInterFinset A j).card + (dyadicInterFinset A j).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (dyadicInterFinset A j).card := (two_mul _).symm

/-- Unconditionally, the closed dyadic count is at most twice the half-open dyadic count plus
$1$. -/
theorem dyadicClosedInterFinset_card_le (A : Set ℝ) (j : ℕ) :
    (dyadicClosedInterFinset A j).card ≤ 2 * (dyadicInterFinset A j).card + 1 := by
  calc
    (dyadicClosedInterFinset A j).card
      ≤ (insert (2 ^ j - 1)
          (dyadicInterFinset A j ∪ (dyadicInterFinset A j).image (· - 1))).card :=
        Finset.card_le_card dyadicClosedInterFinset_subset_union_shift
    _ ≤ (dyadicInterFinset A j ∪ (dyadicInterFinset A j).image (· - 1)).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ ((dyadicInterFinset A j).card + ((dyadicInterFinset A j).image (· - 1)).card) + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ ≤ ((dyadicInterFinset A j).card + (dyadicInterFinset A j).card) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_left Finset.card_image_le _) 1
    _ = 2 * (dyadicInterFinset A j).card + 1 := by rw [two_mul]

end DyadicIntervals

/-! ### Finite Union Stability and Endpoint Excision on `[0, 1]` -/

section UnionAndExcision

private lemma coveringNumber_union_le {X : Type*} [PseudoMetricSpace X]
    (ε : ℝ≥0) (A B : Set X) :
    coveringNumber ε (A ∪ B) ≤ coveringNumber ε A + coveringNumber ε B := by
  by_cases hA : coveringNumber ε A = ⊤
  · simp [hA]
  by_cases hB : coveringNumber ε B = ⊤
  · simp [hB]
  have hcov_AB : IsCover ε (A ∪ B) (minimalCover ε A ∪ minimalCover ε B) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    rintro x (hxA | hxB)
    · rcases mem_iUnion₂.mp
          ((isCover_iff_subset_iUnion_closedBall.mp (isCover_minimalCover hA)) hxA)
          with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, Or.inl hy, hxy⟩
    · rcases mem_iUnion₂.mp
          ((isCover_iff_subset_iUnion_closedBall.mp (isCover_minimalCover hB)) hxB)
          with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, Or.inr hy, hxy⟩
  calc
    coveringNumber ε (A ∪ B)
      ≤ (minimalCover ε A ∪ minimalCover ε B).encard :=
        hcov_AB.coveringNumber_le_encard
          (union_subset_union minimalCover_subset minimalCover_subset)
    _ ≤ (minimalCover ε A).encard + (minimalCover ε B).encard := encard_union_le _ _
    _ = coveringNumber ε A + coveringNumber ε B := by
        rw [encard_minimalCover hA, encard_minimalCover hB]

/-- Finite union transfer of box scaling: if $A$ satisfies $(C_1, s_1)$-box scaling and $B$
satisfies $(C_2, s_2)$-box scaling, then $A \cup B$ satisfies $(C_1 + C_2, \max(s_1, s_2))$-box
scaling. -/
theorem HasBoxScaling.union {X : Type*} [PseudoMetricSpace X] {C₁ C₂ s₁ s₂ : ℝ≥0}
    {A B : Set X} (hA : HasBoxScaling C₁ s₁ A) (hB : HasBoxScaling C₂ s₂ B) :
    HasBoxScaling (C₁ + C₂) (max s₁ s₂) (A ∪ B) := by
  rw [hasBoxScaling_iff] at hA hB ⊢
  refine ⟨hA.1.union hB.1, fun ε hε0 hε1 ↦ ?_⟩
  have hone_le : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hrpow₁ : ε⁻¹ ^ (s₁ : ℝ) ≤ ε⁻¹ ^ ((max s₁ s₂ : ℝ≥0) : ℝ) :=
    NNReal.rpow_le_rpow_of_exponent_le hone_le (by exact_mod_cast le_max_left s₁ s₂)
  have hrpow₂ : ε⁻¹ ^ (s₂ : ℝ) ≤ ε⁻¹ ^ ((max s₁ s₂ : ℝ≥0) : ℝ) :=
    NNReal.rpow_le_rpow_of_exponent_le hone_le (by exact_mod_cast le_max_right s₁ s₂)
  have hcov : (coveringNumber ε (A ∪ B) : ℝ≥0∞) ≤
      (coveringNumber ε A : ℝ≥0∞) + (coveringNumber ε B : ℝ≥0∞) := by
    simpa only [ENat.toENNReal_add] using ENat.toENNReal_mono (coveringNumber_union_le ε A B)
  have hsum :
      (coveringNumber ε A : ℝ≥0∞) + (coveringNumber ε B : ℝ≥0∞) ≤
        ↑(C₁ * ε⁻¹ ^ ((max s₁ s₂ : ℝ≥0) : ℝ)) + ↑(C₂ * ε⁻¹ ^ ((max s₁ s₂ : ℝ≥0) : ℝ)) :=
    add_le_add
      ((hA.2 hε0 hε1).trans
        (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hrpow₁ zero_le)))
      ((hB.2 hε0 hε1).trans
        (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hrpow₂ zero_le)))
  refine hcov.trans (hsum.trans_eq ?_)
  rw [← ENNReal.coe_add, add_mul]

/-- Finite union stability of upper box-counting dimension:
$\overline{\dim}_{\mathrm{B}}(A \cup B) =
\max(\overline{\dim}_{\mathrm{B}}(A), \overline{\dim}_{\mathrm{B}}(B))$. -/
@[simp]
theorem upperBoxDim_union {X : Type*} [PseudoMetricSpace X] (A B : Set X) :
    upperBoxDim (A ∪ B) = max (upperBoxDim A) (upperBoxDim B) := by
  refine le_antisymm ?_ (max_le (upperBoxDim_mono subset_union_left)
    (upperBoxDim_mono subset_union_right))
  refine le_of_forall_gt fun t ht ↦ ?_
  obtain ⟨s₁, hs₁, C₁, hC₁⟩ :=
    exists_hasBoxScaling_of_upperBoxDim_lt ((le_max_left _ _).trans_lt ht)
  obtain ⟨s₂, hs₂, C₂, hC₂⟩ :=
    exists_hasBoxScaling_of_upperBoxDim_lt ((le_max_right _ _).trans_lt ht)
  refine (upperBoxDim_le_of_hasBoxScaling (hC₁.union hC₂)).trans_lt ?_
  rw [ENNReal.coe_max]
  exact max_lt hs₁ hs₂

/-- Excising the right endpoint $\{1\}$ from $A \subseteq [0, 1]$ preserves upper box-counting
dimension: $\overline{\dim}_{\mathrm{B}}(A \cap [0, 1)) = \overline{\dim}_{\mathrm{B}}(A)$. -/
theorem upperBoxDim_inter_Ico_zero_one {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) :
    upperBoxDim (A ∩ Set.Ico 0 1) = upperBoxDim A := by
  refine le_antisymm (upperBoxDim_mono inter_subset_left) ?_
  have hsub : A ⊆ (A ∩ Set.Ico 0 1) ∪ ({1} : Set ℝ) := fun x hx ↦ by
    rcases eq_or_lt_of_le (hA hx).2 with rfl | hx1
    · exact Or.inr rfl
    · exact Or.inl ⟨hx, (hA hx).1, hx1⟩
  refine (upperBoxDim_mono hsub).trans_eq ?_
  rw [upperBoxDim_union, upperBoxDim_singleton, max_eq_left zero_le]

/-- Excising the right endpoint $\{1\}$ from $A \subseteq [0, 1]$ preserves Hausdorff dimension:
$\dim_{\mathrm{H}}(A \cap [0, 1)) = \dim_{\mathrm{H}}(A)$. -/
theorem dimH_inter_Ico_zero_one {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) :
    dimH (A ∩ Set.Ico 0 1) = dimH A := by
  refine le_antisymm (dimH_mono inter_subset_left) ?_
  have hsub : A ⊆ (A ∩ Set.Ico 0 1) ∪ ({1} : Set ℝ) := fun x hx ↦ by
    rcases eq_or_lt_of_le (hA hx).2 with rfl | hx1
    · exact Or.inr rfl
    · exact Or.inl ⟨hx, (hA hx).1, hx1⟩
  refine (dimH_mono hsub).trans_eq ?_
  rw [dimH_union, dimH_singleton, max_eq_left zero_le]

private lemma lowerBoxDim_inter_Ico_zero_one {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) :
    lowerBoxDim (A ∩ Set.Ico 0 1) = lowerBoxDim A := by
  set A' : Set ℝ := A ∩ Set.Ico 0 1
  refine le_antisymm (lowerBoxDim_mono inter_subset_left) ?_
  by_cases h1A : (1 : ℝ) ∈ A
  · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ lowerBoxDim_le_of_hasLowerBoxScaling (C := C + 1)
      ⟨(isBounded_Icc (0 : ℝ) 1).subset hA, fun δ hδ ↦ ?_⟩
    obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 (lt_min hδ zero_lt_one)
    have hε1 : ε ≤ 1 := hεδ.trans (min_le_right _ _)
    have hcov_union : (coveringNumber ε A : ℝ≥0∞) ≤ (coveringNumber ε A' : ℝ≥0∞) + 1 := by
      by_cases hA'top : coveringNumber ε A' = ⊤
      · rw [hA'top]; simp
      have hcov_sub : IsCover ε A (minimalCover ε A' ∪ ({1} : Set ℝ)) := by
        rw [isCover_iff_subset_iUnion_closedBall]
        intro x hx
        rcases eq_or_lt_of_le (hA hx).2 with rfl | hx1
        · exact mem_iUnion₂.mpr ⟨1, Or.inr rfl, mem_closedBall_self ε.coe_nonneg⟩
        · rcases mem_iUnion₂.mp ((isCover_iff_subset_iUnion_closedBall.mp
              (isCover_minimalCover hA'top)) ⟨hx, (hA hx).1, hx1⟩) with ⟨y, hy, hxy⟩
          exact mem_iUnion₂.mpr ⟨y, Or.inl hy, hxy⟩
      have hm_sub : minimalCover ε A' ∪ ({1} : Set ℝ) ⊆ A :=
        union_subset (minimalCover_subset.trans inter_subset_left) (singleton_subset_iff.mpr h1A)
      have hnat : coveringNumber ε A ≤ coveringNumber ε A' + 1 := calc
        coveringNumber ε A ≤ (minimalCover ε A' ∪ ({1} : Set ℝ)).encard :=
          hcov_sub.coveringNumber_le_encard hm_sub
        _ ≤ (minimalCover ε A').encard + ({1} : Set ℝ).encard := encard_union_le _ _
        _ = coveringNumber ε A' + 1 := by rw [encard_minimalCover hA'top, encard_singleton]
      simpa only [ENat.toENNReal_add, ENat.toENNReal_one] using ENat.toENNReal_mono hnat
    have hone_le : (1 : ℝ≥0) ≤ ε⁻¹ ^ (s : ℝ) := by
      simpa only [NNReal.one_rpow] using
        NNReal.rpow_le_rpow ((one_le_inv₀ hε0).mpr hε1) s.coe_nonneg
    refine ⟨ε, hε0, hεδ.trans (min_le_left _ _), hcov_union.trans ?_⟩
    calc
      (coveringNumber ε A' : ℝ≥0∞) + 1
        ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) + ↑(1 * ε⁻¹ ^ (s : ℝ)) :=
          add_le_add hcov (ENNReal.coe_le_coe.mpr (by simpa using hone_le))
      _ = ↑((C + 1) * ε⁻¹ ^ (s : ℝ)) := by rw [← ENNReal.coe_add, add_mul]
  · have heq : A' = A := Subset.antisymm inter_subset_left fun x hx ↦
      ⟨hx, (hA hx).1, lt_of_le_of_ne (hA hx).2 (fun hx1 ↦ h1A (hx1 ▸ hx))⟩
    rw [heq]

end UnionAndExcision

/-! ### Dyadic Covering--Packing Sandwich and Logarithmic Dimension Formulas -/

section DyadicAsymptotics

private lemma packingNumber_anti {X : Type*} [PseudoEMetricSpace X] {ε δ : ℝ≥0} {A : Set X}
    (h : ε ≤ δ) : packingNumber δ A ≤ packingNumber ε A :=
  iSup₂_le fun _ hSA ↦ iSup_le fun hS ↦
    IsSeparated.encard_le_packingNumber hSA fun _ hx _ hy hne ↦
      (ENNReal.coe_le_coe.mpr h).trans_lt (hS hx hy hne)

/-- Internal covering-number upper bound at scale $2^{-j}$ for $A \subseteq [0, 1]$:
$N_{2^{-j}}(A) \le |\mathcal{D}_j^{\mathrm{cl}}(A)|$. -/
theorem coveringNumber_le_dyadicClosedInterFinset_card {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1)
    (j : ℕ) :
    coveringNumber ((2 : ℝ≥0)⁻¹ ^ j) A ≤ (dyadicClosedInterFinset A j).card := by
  classical
  let x : ℕ → ℝ := fun k ↦
    if hk : k ∈ dyadicClosedInterFinset A j then (mem_dyadicClosedInterFinset_iff.mp hk).2.some
    else 0
  let D : Set ℝ := x '' (dyadicClosedInterFinset A j : Set ℕ)
  have hD_sub : D ⊆ A := by
    rintro _ ⟨k, hk, rfl⟩
    rw [Finset.mem_coe] at hk
    dsimp only [x]; split_ifs
    exact (mem_dyadicClosedInterFinset_iff.mp hk).2.some_mem.2
  have hD_cov : IsCover ((2 : ℝ≥0)⁻¹ ^ j) A D := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro a ha
    rcases mem_iUnion₂.mp (inter_Icc_zero_one_subset_iUnion_dyadicClosedInterFinset A j ⟨ha, hA ha⟩)
      with ⟨k, hk, hak⟩
    refine mem_iUnion₂.mpr ⟨x k, mem_image_of_mem x hk, ?_⟩
    rw [mem_closedBall]
    have hxk_in : x k ∈ dyadicIntervalClosed j k := by
      dsimp only [x]; split_ifs
      exact (mem_dyadicClosedInterFinset_iff.mp hk).2.some_mem.1
    simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using
      dist_le_of_mem_dyadicIntervalClosed hak hxk_in
  refine (hD_cov.coveringNumber_le_encard hD_sub).trans ?_
  exact (encard_image_le x _).trans_eq (Set.encard_coe_eq_coe_finsetCard _)

/-- Internal covering-number upper bound at scale $2^{-j}$ for $A \subseteq [0, 1)$:
$N_{2^{-j}}(A) \le |\mathcal{D}_j(A)|$. -/
theorem coveringNumber_le_dyadicInterFinset_card {A : Set ℝ} (hA : A ⊆ Set.Ico 0 1) (j : ℕ) :
    coveringNumber ((2 : ℝ≥0)⁻¹ ^ j) A ≤ (dyadicInterFinset A j).card := by
  classical
  let x : ℕ → ℝ := fun k ↦
    if hk : k ∈ dyadicInterFinset A j then (mem_dyadicInterFinset_iff.mp hk).2.some else 0
  let D : Set ℝ := x '' (dyadicInterFinset A j : Set ℕ)
  have hD_sub : D ⊆ A := by
    rintro _ ⟨k, hk, rfl⟩
    rw [Finset.mem_coe] at hk
    dsimp only [x]; split_ifs
    exact (mem_dyadicInterFinset_iff.mp hk).2.some_mem.2
  have hD_cov : IsCover ((2 : ℝ≥0)⁻¹ ^ j) A D := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro a ha
    rcases mem_iUnion₂.mp (inter_Ico_zero_one_subset_iUnion_dyadicInterFinset A j ⟨ha, hA ha⟩)
      with ⟨k, hk, hak⟩
    refine mem_iUnion₂.mpr ⟨x k, mem_image_of_mem x hk, ?_⟩
    rw [mem_closedBall]
    have hxk_in : x k ∈ dyadicIntervalHalfOpen j k := by
      dsimp only [x]; split_ifs
      exact (mem_dyadicInterFinset_iff.mp hk).2.some_mem.1
    simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat] using
      dist_le_of_mem_dyadicIntervalClosed
        (dyadicIntervalHalfOpen_subset_dyadicIntervalClosed j k hak)
        (dyadicIntervalHalfOpen_subset_dyadicIntervalClosed j k hxk_in)
  refine (hD_cov.coveringNumber_le_encard hD_sub).trans ?_
  exact (encard_image_le x _).trans_eq (Set.encard_coe_eq_coe_finsetCard _)

/-- Packing-number lower bound at scale $2^{-j}$ for $A \subseteq [0, 1]$:
$\lceil |\mathcal{D}_j^{\mathrm{cl}}(A)| / 3 \rceil \le P_{2^{-j}}(A)$. -/
theorem dyadicClosedInterFinset_card_add_two_div_three_le_packingNumber
    (A : Set ℝ) (j : ℕ) :
    ((((dyadicClosedInterFinset A j).card + 2) / 3 : ℕ) : ℕ∞) ≤
      packingNumber ((2 : ℝ≥0)⁻¹ ^ j) A := by
  classical
  set F := dyadicClosedInterFinset A j
  let F₀ := F.filter (· % 3 = 0)
  let F₁ := F.filter (· % 3 = 1)
  let F₂ := F.filter (· % 3 = 2)
  have hcover : F ⊆ F₀ ∪ F₁ ∪ F₂ := fun k hk ↦ by
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, h⟩)
  have hsum : F.card ≤ F₀.card + F₁.card + F₂.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hex_r : ∃ r : ℕ, (F.card + 2) / 3 ≤ (F.filter (· % 3 = r)).card := by
    by_contra! hlt
    have h0 : F₀.card + 1 ≤ (F.card + 2) / 3 := hlt 0
    have h1 : F₁.card + 1 ≤ (F.card + 2) / 3 := hlt 1
    have h2 : F₂.card + 1 ≤ (F.card + 2) / 3 := hlt 2
    omega
  obtain ⟨r, hr⟩ := hex_r
  let Fr := F.filter (· % 3 = r)
  let x : ℕ → ℝ := fun k ↦
    if hk : k ∈ F then (mem_dyadicClosedInterFinset_iff.mp hk).2.some else 0
  have hgap : ∀ k₁ ∈ Fr, ∀ k₂ ∈ Fr, k₁ < k₂ →
      (2 : ℝ)⁻¹ ^ j < dist (x k₁) (x k₂) := by
    intro k₁ hk₁ k₂ hk₂ hlt
    have hk₁F : k₁ ∈ F := (Finset.mem_filter.mp hk₁).1
    have hk₂F : k₂ ∈ F := (Finset.mem_filter.mp hk₂).1
    have hm₁ : k₁ % 3 = r := (Finset.mem_filter.mp hk₁).2
    have hm₂ : k₂ % 3 = r := (Finset.mem_filter.mp hk₂).2
    have h3 : (k₁ : ℝ) + 3 ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : k₁ + 3 ≤ k₂)
    have hx₁ : x k₁ ∈ dyadicIntervalClosed j k₁ := by
      simp only [x, hk₁F, ↓reduceDIte]
      exact (mem_dyadicClosedInterFinset_iff.mp hk₁F).2.some_mem.1
    have hx₂ : x k₂ ∈ dyadicIntervalClosed j k₂ := by
      simp only [x, hk₂F, ↓reduceDIte]
      exact (mem_dyadicClosedInterFinset_iff.mp hk₂F).2.some_mem.1
    rw [mem_dyadicIntervalClosed_iff] at hx₁ hx₂
    have hpos := inv_two_pow_pos j
    have h23 : ((k₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j + 2 * (2 : ℝ)⁻¹ ^ j ≤ (k₂ : ℝ) * (2 : ℝ)⁻¹ ^ j := by
      calc
        ((k₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j + 2 * (2 : ℝ)⁻¹ ^ j
          = ((k₁ : ℝ) + 3) * (2 : ℝ)⁻¹ ^ j := by ring
        _ ≤ (k₂ : ℝ) * (2 : ℝ)⁻¹ ^ j := mul_le_mul_of_nonneg_right h3 hpos.le
    have hlt_dist : (2 : ℝ)⁻¹ ^ j < x k₂ - x k₁ := by linarith
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (lt_trans hpos hlt_dist)]
    exact hlt_dist
  have hx_inj : Set.InjOn x (Fr : Set ℕ) := fun k₁ hk₁ k₂ hk₂ hxy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hgap k₁ hk₁ k₂ hk₂ hlt; rw [hxy, dist_self] at this; linarith [inv_two_pow_pos j]
    · have := hgap k₂ hk₂ k₁ hk₁ hgt; rw [hxy, dist_self] at this; linarith [inv_two_pow_pos j]
  let S : Set ℝ := x '' (Fr : Set ℕ)
  have hSA : S ⊆ A := by
    rintro _ ⟨k, hk, rfl⟩
    have hkF : k ∈ F := (Finset.mem_filter.mp hk).1
    simp only [x, hkF, ↓reduceDIte]
    exact (mem_dyadicClosedInterFinset_iff.mp hkF).2.some_mem.2
  have hS_sep : IsSeparated ((2 : ℝ≥0)⁻¹ ^ j) S := by
    rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ hne
    have hdist_gt : (2 : ℝ)⁻¹ ^ j < dist (x k₁) (x k₂) := by
      rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg x h)) with hlt | hgt
      · exact hgap k₁ hk₁ k₂ hk₂ hlt
      · rw [dist_comm]; exact hgap k₂ hk₂ k₁ hk₁ hgt
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, NNReal.coe_ofNat,
      ← ENNReal.ofReal_pow (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (inv_two_pow_pos j) hdist_gt)).mpr hdist_gt
  calc
    (((F.card + 2) / 3 : ℕ) : ℕ∞) ≤ (Fr.card : ℕ∞) := Nat.cast_le.mpr hr
    _ = (Fr : Set ℕ).encard := (Set.encard_coe_eq_coe_finsetCard Fr).symm
    _ = S.encard := hx_inj.encard_image.symm
    _ ≤ packingNumber ((2 : ℝ≥0)⁻¹ ^ j) A := hS_sep.encard_le_packingNumber hSA

private noncomputable def dyadicScaleLevel (ρ : ℝ) : ℕ :=
  ⌊-Real.log ρ / Real.log 2⌋₊

private lemma dyadicScaleLevel_antitone {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    dyadicScaleLevel ρ₂ ≤ dyadicScaleLevel ρ₁ :=
  Nat.floor_mono (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log h1 h12))
    (Real.log_pos one_lt_two).le)

private lemma dyadicScaleLevel_pow_inv_two (n : ℕ) :
    dyadicScaleLevel ((2 : ℝ)⁻¹ ^ n) = n := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
  dsimp [dyadicScaleLevel]
  rw [Real.log_pow, Real.log_inv]
  simp only [mul_neg, neg_neg, mul_div_cancel_right₀ _ hlog2, Nat.floor_natCast]

private lemma inv_two_pow_bracket_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    (2 : ℝ)⁻¹ ^ (dyadicScaleLevel ρ + 1) < ρ ∧ ρ ≤ (2 : ℝ)⁻¹ ^ dyadicScaleLevel ρ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hneg_log : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ.1 hρ.2)
  have hfl : (dyadicScaleLevel ρ : ℝ) ≤ -Real.log ρ / Real.log 2 :=
    Nat.floor_le (div_nonneg hneg_log.le hlog2.le)
  have hlt_fl : -Real.log ρ / Real.log 2 < (dyadicScaleLevel ρ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  constructor
  · have hlog_lt : Real.log ((2 : ℝ)⁻¹ ^ (dyadicScaleLevel ρ + 1)) < Real.log ρ := by
      rw [Real.log_pow, Real.log_inv]; push_cast; linarith [(div_lt_iff₀ hlog2).mp hlt_fl]
    exact (Real.log_lt_log_iff (inv_two_pow_pos _) hρ.1).mp hlog_lt
  · have hlog_le : Real.log ρ ≤ Real.log ((2 : ℝ)⁻¹ ^ dyadicScaleLevel ρ) := by
      rw [Real.log_pow, Real.log_inv]; linarith [(le_div_iff₀ hlog2).mp hfl]
    exact (Real.log_le_log_iff hρ.1 (inv_two_pow_pos _)).mp hlog_le

private lemma log_natCast_le_add_of_le_mul_add {u v K M : ℕ} (h : u ≤ K * v + M) :
    Real.log (u : ℝ) ≤ Real.log ((K + M + 1 : ℕ) : ℝ) + Real.log (v : ℝ) := by
  have hC_pos : (0 : ℝ) < (K + M + 1 : ℕ) := by positivity
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp only [Nat.cast_zero, Real.log_zero]
    have h1 : 0 ≤ Real.log ((K + M + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K + M + 1))
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp only [Nat.cast_zero, Real.log_zero, add_zero]
      exact h1
    · exact add_nonneg h1 (Real.log_nonneg (by exact_mod_cast hv))
  · rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp only [mul_zero, zero_add] at h
      simp only [Nat.cast_zero, Real.log_zero, add_zero]
      exact Real.log_le_log (Nat.cast_pos.mpr hu) (by exact_mod_cast (by omega : u ≤ K + M + 1))
    · have hle : u ≤ (K + M + 1) * v := by nlinarith
      calc
        Real.log (u : ℝ) ≤ Real.log (((K + M + 1 : ℕ) : ℝ) * (v : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.mpr hu) (by exact_mod_cast hle)
        _ = Real.log ((K + M + 1 : ℕ) : ℝ) + Real.log (v : ℝ) :=
          Real.log_mul hC_pos.ne' (Nat.cast_pos.mpr hv).ne'

private lemma ofReal_dyadic_ratio_le_of_le_mul_add {u v K M j : ℕ} (hj : 1 ≤ j)
    (h : u ≤ K * v + M) {s₁ s₂ : ℝ≥0} (hs₁₂ : (s₁ : ℝ≥0∞) < s₂)
    (h_err : ENNReal.ofReal (Real.log ((K + M + 1 : ℕ) : ℝ) / ((j : ℝ) * Real.log 2)) <
      (s₂ : ℝ≥0∞) - s₁)
    (h_v : ENNReal.ofReal (Real.log (v : ℝ) / ((j : ℝ) * Real.log 2)) < s₁) :
    ENNReal.ofReal (Real.log (u : ℝ) / ((j : ℝ) * Real.log 2)) ≤ s₂ := by
  have hj_pos : (0 : ℝ) < (j : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hj) (Real.log_pos one_lt_two)
  have hlog := div_le_div_of_nonneg_right (log_natCast_le_add_of_le_mul_add h) hj_pos.le
  rw [add_div] at hlog
  calc
    ENNReal.ofReal (Real.log (u : ℝ) / ((j : ℝ) * Real.log 2))
      ≤ ENNReal.ofReal (Real.log ((K + M + 1 : ℕ) : ℝ) / ((j : ℝ) * Real.log 2) +
          Real.log (v : ℝ) / ((j : ℝ) * Real.log 2)) := ENNReal.ofReal_le_ofReal hlog
    _ ≤ ENNReal.ofReal (Real.log ((K + M + 1 : ℕ) : ℝ) / ((j : ℝ) * Real.log 2)) +
          ENNReal.ofReal (Real.log (v : ℝ) / ((j : ℝ) * Real.log 2)) := ENNReal.ofReal_add_le
    _ ≤ ((s₂ : ℝ≥0∞) - s₁) + s₁ := add_le_add h_err.le h_v.le
    _ = (s₂ : ℝ≥0∞) := tsub_add_cancel_of_le hs₁₂.le

private lemma tendsto_ofReal_const_div_mul_log_two (C : ℝ) :
    Tendsto (fun j : ℕ ↦ ENNReal.ofReal (C / ((j : ℝ) * Real.log 2))) atTop (𝓝 0) := by
  have hreal : Tendsto (fun j : ℕ ↦ C / ((j : ℝ) * Real.log 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_mul_const (Real.log_pos one_lt_two) tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hreal

private lemma limsup_dyadic_le_of_le_mul_add {u v : ℕ → ℕ} {K M : ℕ}
    (h : ∀ j : ℕ, u j ≤ K * v j + M) :
    limsup (fun j : ℕ ↦ ENNReal.ofReal (Real.log (u j : ℝ) / ((j : ℝ) * Real.log 2))) atTop ≤
      limsup (fun j : ℕ ↦ ENNReal.ofReal (Real.log (v j : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  by_cases hb_top : b = ⊤
  · rw [hb_top]; exact le_top
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨s₁, hs₁_gt, hs₁_lt⟩
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hs₁_lt with ⟨s₂, hs₁₂, hs₂_lt⟩
  have hδ_pos : (0 : ℝ≥0∞) < (s₂ : ℝ≥0∞) - s₁ := tsub_pos_iff_lt.mpr hs₁₂
  have hev_g := eventually_lt_of_limsup_lt hs₁_gt (by isBoundedDefault)
  have hev_err := (tendsto_ofReal_const_div_mul_log_two (Real.log ((K + M + 1 : ℕ) : ℝ))).eventually
    (gt_mem_nhds hδ_pos)
  have hev : ∀ᶠ j : ℕ in atTop,
      ENNReal.ofReal (Real.log (u j : ℝ) / ((j : ℝ) * Real.log 2)) ≤ (s₂ : ℝ≥0∞) := by
    filter_upwards [hev_g, hev_err, eventually_ge_atTop 1] with j hj_g hj_err hj1
    exact ofReal_dyadic_ratio_le_of_le_mul_add hj1 (h j) hs₁₂ hj_err hj_g
  exact (limsup_le_of_le (by isBoundedDefault) hev).trans hs₂_lt.le

private lemma liminf_dyadic_le_of_le_mul_add {u v : ℕ → ℕ} {K M : ℕ}
    (h : ∀ j : ℕ, u j ≤ K * v j + M) :
    liminf (fun j : ℕ ↦ ENNReal.ofReal (Real.log (u j : ℝ) / ((j : ℝ) * Real.log 2))) atTop ≤
      liminf (fun j : ℕ ↦ ENNReal.ofReal (Real.log (v j : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  by_cases hb_top : b = ⊤
  · rw [hb_top]; exact le_top
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨s₁, hs₁_gt, hs₁_lt⟩
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hs₁_lt with ⟨s₂, hs₁₂, hs₂_lt⟩
  have hδ_pos : (0 : ℝ≥0∞) < (s₂ : ℝ≥0∞) - s₁ := tsub_pos_iff_lt.mpr hs₁₂
  have hfreq_g := frequently_lt_of_liminf_lt (by isBoundedDefault) hs₁_gt
  have hev_err := (tendsto_ofReal_const_div_mul_log_two (Real.log ((K + M + 1 : ℕ) : ℝ))).eventually
    (gt_mem_nhds hδ_pos)
  have hfreq : ∃ᶠ j : ℕ in atTop,
      ENNReal.ofReal (Real.log (u j : ℝ) / ((j : ℝ) * Real.log 2)) ≤ (s₂ : ℝ≥0∞) :=
    (hfreq_g.and_eventually (hev_err.and (eventually_ge_atTop 1))).mono fun j ⟨hj_g, hj_err, hj1⟩ ↦
      ofReal_dyadic_ratio_le_of_le_mul_add hj1 (h j) hs₁₂ hj_err hj_g
  exact (liminf_le_of_frequently_le' hfreq).trans hs₂_lt.le

private lemma covering_and_packing_sandwich_for_dyadicScaleLevel {A : Set ℝ}
    (hA : A ⊆ Set.Icc 0 1) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    coveringNumber (Real.toNNReal (2 * ρ)) A ≤
        (dyadicClosedInterFinset A (dyadicScaleLevel ρ)).card ∧
      ((((dyadicClosedInterFinset A (dyadicScaleLevel ρ)).card + 2) / 3 : ℕ) : ℕ∞) ≤
        packingNumber (Real.toNNReal (1 * ρ)) A := by
  obtain ⟨hlo, hhi⟩ := inv_two_pow_bracket_of_mem_Ioo hρ
  set j := dyadicScaleLevel ρ
  have hj_le_2ρ : (2 : ℝ≥0)⁻¹ ^ j ≤ Real.toNNReal (2 * ρ) := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hρ.1]), NNReal.coe_pow,
      NNReal.coe_inv, NNReal.coe_ofNat]
    have h2 : (2 : ℝ)⁻¹ ^ j = 2 * (2 : ℝ)⁻¹ ^ (j + 1) := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    linarith
  have h1ρ_le_j : Real.toNNReal (1 * ρ) ≤ (2 : ℝ≥0)⁻¹ ^ j := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hρ.1]), NNReal.coe_pow,
      NNReal.coe_inv, NNReal.coe_ofNat, one_mul]
    exact hhi
  refine ⟨(coveringNumber_anti hj_le_2ρ).trans
      (coveringNumber_le_dyadicClosedInterFinset_card hA j),
    (dyadicClosedInterFinset_card_add_two_div_three_le_packingNumber A j).trans
      (packingNumber_anti h1ρ_le_j)⟩

private lemma dyadicClosed_scale_antitone (A : Set ℝ) :
    (∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 →
      (dyadicClosedInterFinset A (dyadicScaleLevel ρ₂)).card ≤
        (dyadicClosedInterFinset A (dyadicScaleLevel ρ₁)).card) ∧
      (∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 →
        ((dyadicClosedInterFinset A (dyadicScaleLevel ρ₂)).card + 2) / 3 ≤
          ((dyadicClosedInterFinset A (dyadicScaleLevel ρ₁)).card + 2) / 3) :=
  ⟨fun _ _ h1 h12 _ ↦ dyadicClosedInterFinset_card_mono (dyadicScaleLevel_antitone h1 h12),
    fun _ _ h1 h12 _ ↦ Nat.div_le_div_right (Nat.add_le_add_right
      (dyadicClosedInterFinset_card_mono (dyadicScaleLevel_antitone h1 h12)) 2)⟩

/-- Upper box-counting dimension on $[0, 1]$ equals the logarithmic `limsup` of closed dyadic
intersection counts:
$\overline{\dim}_{\mathrm{B}}(A) =
\limsup_{j \to \infty} \frac{\log |\mathcal{D}_j^{\mathrm{cl}}(A)|}{j \log 2}$ in
$[0, \infty]$. -/
theorem upperBoxDim_eq_limsup_dyadicClosedInterFinset {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) :
    upperBoxDim A =
      limsup (fun j : ℕ ↦
        ENNReal.ofReal
          (Real.log ((dyadicClosedInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop := by
  have hAbdd : Bornology.IsBounded A := (isBounded_Icc (0 : ℝ) 1).subset hA
  obtain ⟨hN_up_anti, hN_lo_anti⟩ := dyadicClosed_scale_antitone A
  have hle : upperBoxDim A ≤
      limsup (fun j : ℕ ↦
        ENNReal.ofReal
          (Real.log ((dyadicClosedInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop := by
    have hcont := upperBoxDim_le_limsup_log_div_neg_log hAbdd (c := 2) (r₀ := 1)
      two_pos zero_lt_one (fun ρ hρ ↦ (covering_and_packing_sandwich_for_dyadicScaleLevel hA hρ).1)
    have hdisc := limsup_log_div_neg_log_eq_limsup_pow (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num) hN_up_anti
    simp only [dyadicScaleLevel_pow_inv_two, Real.log_inv, neg_neg] at hdisc
    exact hcont.trans_eq hdisc
  have hge :
      limsup (fun j : ℕ ↦
        ENNReal.ofReal
          (Real.log ((dyadicClosedInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop ≤ upperBoxDim A := by
    have hcont := limsup_log_div_neg_log_le_upperBoxDim (A := A) (c := 1) (r₀ := 1)
      one_pos zero_lt_one (fun ρ hρ ↦ (covering_and_packing_sandwich_for_dyadicScaleLevel hA hρ).2)
    have hdisc := limsup_log_div_neg_log_eq_limsup_pow (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num) hN_lo_anti
    simp only [dyadicScaleLevel_pow_inv_two, Real.log_inv, neg_neg] at hdisc
    have hcmp := limsup_dyadic_le_of_le_mul_add (u := fun j ↦ (dyadicClosedInterFinset A j).card)
      (v := fun j ↦ ((dyadicClosedInterFinset A j).card + 2) / 3) (K := 3) (M := 0)
      (fun j ↦ by omega)
    exact hcmp.trans (hdisc ▸ hcont)
  exact le_antisymm hle hge

/-- Upper box-counting dimension on $[0, 1]$ equals the logarithmic `limsup` of half-open dyadic
intersection counts:
$\overline{\dim}_{\mathrm{B}}(A) =
\limsup_{j \to \infty} \frac{\log |\mathcal{D}_j(A)|}{j \log 2}$ in $[0, \infty]$. -/
theorem upperBoxDim_eq_limsup_dyadicInterFinset {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) :
    upperBoxDim A =
      limsup (fun j : ℕ ↦
        ENNReal.ofReal (Real.log ((dyadicInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop := by
  let A' : Set ℝ := A ∩ Set.Ico 0 1
  have hA' : A' ⊆ Set.Icc 0 1 := inter_subset_left.trans hA
  have h1 : (1 : ℝ) ∉ A' := fun h ↦ (lt_self_iff_false 1).mp h.2.2
  rw [← upperBoxDim_inter_Ico_zero_one hA, upperBoxDim_eq_limsup_dyadicClosedInterFinset hA']
  refine le_antisymm ?_ ?_
  · refine limsup_dyadic_le_of_le_mul_add (K := 2) (M := 0) fun j ↦ ?_
    rw [← dyadicInterFinset_inter_Ico_zero_one A j, add_zero]
    exact dyadicClosedInterFinset_card_le_of_notMem_one h1 j
  · refine limsup_dyadic_le_of_le_mul_add (K := 1) (M := 0) fun j ↦ ?_
    rw [one_mul, add_zero, ← dyadicInterFinset_inter_Ico_zero_one A j]
    exact dyadicInterFinset_card_le_dyadicClosedInterFinset_card A' j

/-- Lower box-counting dimension on $[0, 1]$ equals the logarithmic `liminf` of closed dyadic
intersection counts:
$\underline{\dim}_{\mathrm{B}}(A) =
\liminf_{j \to \infty} \frac{\log |\mathcal{D}_j^{\mathrm{cl}}(A)|}{j \log 2}$ in
$[0, \infty]$. -/
theorem lowerBoxDim_eq_liminf_dyadicClosedInterFinset {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) :
    lowerBoxDim A =
      liminf (fun j : ℕ ↦
        ENNReal.ofReal
          (Real.log ((dyadicClosedInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop := by
  have hAbdd : Bornology.IsBounded A := (isBounded_Icc (0 : ℝ) 1).subset hA
  obtain ⟨hN_up_anti, hN_lo_anti⟩ := dyadicClosed_scale_antitone A
  have hle : lowerBoxDim A ≤
      liminf (fun j : ℕ ↦
        ENNReal.ofReal
          (Real.log ((dyadicClosedInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop := by
    have hcont := lowerBoxDim_le_liminf_log_div_neg_log hAbdd (c := 2) (r₀ := 1)
      two_pos zero_lt_one (fun ρ hρ ↦ (covering_and_packing_sandwich_for_dyadicScaleLevel hA hρ).1)
    have hdisc := liminf_log_div_neg_log_eq_liminf_pow (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num) hN_up_anti
    simp only [dyadicScaleLevel_pow_inv_two, Real.log_inv, neg_neg] at hdisc
    exact hcont.trans_eq hdisc
  have hge :
      liminf (fun j : ℕ ↦
        ENNReal.ofReal
          (Real.log ((dyadicClosedInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop ≤ lowerBoxDim A := by
    have hcont := liminf_log_div_neg_log_le_lowerBoxDim (A := A) (c := 1) (r₀ := 1)
      one_pos zero_lt_one (fun ρ hρ ↦ (covering_and_packing_sandwich_for_dyadicScaleLevel hA hρ).2)
    have hdisc := liminf_log_div_neg_log_eq_liminf_pow (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num) hN_lo_anti
    simp only [dyadicScaleLevel_pow_inv_two, Real.log_inv, neg_neg] at hdisc
    have hcmp := liminf_dyadic_le_of_le_mul_add (u := fun j ↦ (dyadicClosedInterFinset A j).card)
      (v := fun j ↦ ((dyadicClosedInterFinset A j).card + 2) / 3) (K := 3) (M := 0)
      (fun j ↦ by omega)
    exact hcmp.trans (hdisc ▸ hcont)
  exact le_antisymm hle hge

/-- Lower box-counting dimension on $[0, 1]$ equals the logarithmic `liminf` of half-open dyadic
intersection counts:
$\underline{\dim}_{\mathrm{B}}(A) =
\liminf_{j \to \infty} \frac{\log |\mathcal{D}_j(A)|}{j \log 2}$ in $[0, \infty]$. -/
theorem lowerBoxDim_eq_liminf_dyadicInterFinset {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) :
    lowerBoxDim A =
      liminf (fun j : ℕ ↦
        ENNReal.ofReal (Real.log ((dyadicInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop := by
  let A' : Set ℝ := A ∩ Set.Ico 0 1
  have hA' : A' ⊆ Set.Icc 0 1 := inter_subset_left.trans hA
  have h1 : (1 : ℝ) ∉ A' := fun h ↦ (lt_self_iff_false 1).mp h.2.2
  rw [← lowerBoxDim_inter_Ico_zero_one hA, lowerBoxDim_eq_liminf_dyadicClosedInterFinset hA']
  refine le_antisymm ?_ ?_
  · refine liminf_dyadic_le_of_le_mul_add (K := 2) (M := 0) fun j ↦ ?_
    rw [← dyadicInterFinset_inter_Ico_zero_one A j, add_zero]
    exact dyadicClosedInterFinset_card_le_of_notMem_one h1 j
  · refine liminf_dyadic_le_of_le_mul_add (K := 1) (M := 0) fun j ↦ ?_
    rw [one_mul, add_zero, ← dyadicInterFinset_inter_Ico_zero_one A j]
    exact dyadicInterFinset_card_le_dyadicClosedInterFinset_card A' j

private lemma card_bounds_of_liminf_and_limsup {N : ℕ → ℕ} {H ε : ℝ}
    (hH_pos : 0 < H) (hε : 0 < ε) (hN_pos : ∀ j : ℕ, 1 ≤ N j)
    (hinf : ENNReal.ofReal H ≤
      liminf (fun j : ℕ ↦ ENNReal.ofReal (Real.log (N j : ℝ) / ((j : ℝ) * Real.log 2))) atTop)
    (hsup :
      limsup (fun j : ℕ ↦ ENNReal.ofReal (Real.log (N j : ℝ) / ((j : ℝ) * Real.log 2))) atTop ≤
        ENNReal.ofReal H) :
    ∃ J : ℕ, ∀ j ≥ J,
      (2 : ℝ) ^ ((j : ℝ) * (H - ε)) ≤ (N j : ℝ) ∧
        (N j : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * (H + ε)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsup_lt :
      limsup (fun j : ℕ ↦ ENNReal.ofReal (Real.log (N j : ℝ) / ((j : ℝ) * Real.log 2))) atTop <
        ENNReal.ofReal (H + ε) :=
    hsup.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (add_pos hH_pos hε)).mpr
      (lt_add_of_pos_right H hε))
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hsup_lt (by isBoundedDefault))
  have hhi_of : ∀ j : ℕ, 1 ≤ j → J₂ ≤ j → (N j : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * (H + ε)) := by
    intro j hj1 hj₂
    have hj_pos : (0 : ℝ) < (j : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hj1) hlog2
    have hlt_enn := hJ₂ j hj₂
    have hdiv_lt : Real.log (N j : ℝ) / ((j : ℝ) * Real.log 2) < H + ε := by
      by_contra! hge
      exact hlt_enn.not_ge (ENNReal.ofReal_le_ofReal hge)
    have hlog_lt : Real.log (N j : ℝ) < Real.log ((2 : ℝ) ^ ((j : ℝ) * (H + ε))) := by
      rw [Real.log_rpow zero_lt_two]
      have := (div_lt_iff₀ hj_pos).mp hdiv_lt
      linarith
    exact ((Real.log_lt_log_iff (by exact_mod_cast hN_pos j)
      (Real.rpow_pos_of_pos zero_lt_two _)).mp hlog_lt).le
  by_cases hHε : H - ε ≤ 0
  · refine ⟨max J₂ 1, fun j hj ↦ ⟨?_, hhi_of j ((le_max_right J₂ 1).trans hj)
      ((le_max_left J₂ 1).trans hj)⟩⟩
    exact (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (mul_nonpos_of_nonneg_of_nonpos j.cast_nonneg hHε)).trans (by exact_mod_cast hN_pos j)
  · push Not at hHε
    have hinf_gt : ENNReal.ofReal (H - ε) <
        liminf (fun j : ℕ ↦
          ENNReal.ofReal (Real.log (N j : ℝ) / ((j : ℝ) * Real.log 2))) atTop :=
      ((ENNReal.ofReal_lt_ofReal_iff hH_pos).mpr (sub_lt_self H hε)).trans_le hinf
    obtain ⟨J₁, hJ₁⟩ :=
      eventually_atTop.mp (eventually_lt_of_lt_liminf hinf_gt (by isBoundedDefault))
    refine ⟨max (max J₁ J₂) 1, fun j hj ↦ ⟨?_, hhi_of j ((le_max_right _ 1).trans hj)
      ((le_max_right J₁ J₂).trans ((le_max_left _ 1).trans hj))⟩⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) * Real.log 2 :=
      mul_pos (Nat.cast_pos.mpr ((le_max_right _ 1).trans hj)) hlog2
    have hlt_enn := hJ₁ j ((le_max_left J₁ J₂).trans ((le_max_left _ 1).trans hj))
    have hdiv_lt : H - ε < Real.log (N j : ℝ) / ((j : ℝ) * Real.log 2) := by
      by_contra! hle
      exact hlt_enn.not_ge (ENNReal.ofReal_le_ofReal hle)
    have hlog_lt : Real.log ((2 : ℝ) ^ ((j : ℝ) * (H - ε))) < Real.log (N j : ℝ) := by
      rw [Real.log_rpow zero_lt_two]
      have := (lt_div_iff₀ hj_pos).mp hdiv_lt
      linarith
    exact ((Real.log_lt_log_iff (Real.rpow_pos_of_pos zero_lt_two _)
      (by exact_mod_cast hN_pos j)).mp hlog_lt).le

/-- Two-sided exponential growth bounds for half-open dyadic intersection counts: if
$A \subseteq [0, 1]$ satisfies $\dim_{\mathrm{H}}(A) = \overline{\dim}_{\mathrm{B}}(A) = H > 0$,
then for every $\varepsilon > 0$ there exists $J \in \mathbb{N}$ such that
$2^{j(H - \varepsilon)} \le |\mathcal{D}_j(A)| \le 2^{j(H + \varepsilon)}$ for all $j \ge J$. -/
theorem exists_dyadicInterFinset_card_bounds {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) {H : ℝ}
    (hH_pos : 0 < H) (hdimH : dimH A = ENNReal.ofReal H)
    (hub : upperBoxDim A = ENNReal.ofReal H) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J,
      (2 : ℝ) ^ ((j : ℝ) * (H - ε)) ≤ ((dyadicInterFinset A j).card : ℝ) ∧
        ((dyadicInterFinset A j).card : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * (H + ε)) := by
  have hA'_ne : (A ∩ Set.Ico 0 1).Nonempty := by
    by_contra! hemp
    have h0 : dimH (A ∩ Set.Ico 0 1) = 0 := by rw [hemp, dimH_empty]
    rw [dimH_inter_Ico_zero_one hA, hdimH] at h0
    exact (ENNReal.ofReal_pos.mpr hH_pos).ne' h0
  have hN_pos : ∀ j : ℕ, 1 ≤ (dyadicInterFinset A j).card := fun j ↦ by
    obtain ⟨x, hxA, hxIco⟩ := hA'_ne
    obtain ⟨k, hk, hmem⟩ := exists_mem_dyadicIntervalHalfOpen_of_mem_Ico (j := j) hxIco
    exact Finset.card_pos.mpr ⟨k, mem_dyadicInterFinset_iff.mpr ⟨hk, ⟨x, hmem, hxA⟩⟩⟩
  have hinf : ENNReal.ofReal H ≤
      liminf (fun j : ℕ ↦
        ENNReal.ofReal (Real.log ((dyadicInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop := by
    rw [← lowerBoxDim_eq_liminf_dyadicInterFinset hA, ← hdimH]
    exact dimH_le_lowerBoxDim A
  have hsup :
      limsup (fun j : ℕ ↦
        ENNReal.ofReal (Real.log ((dyadicInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop ≤ ENNReal.ofReal H := by
    rw [← upperBoxDim_eq_limsup_dyadicInterFinset hA, hub]
  exact card_bounds_of_liminf_and_limsup hH_pos hε hN_pos hinf hsup

/-- Two-sided exponential growth bounds for closed dyadic intersection counts: if
$A \subseteq [0, 1]$ satisfies $\dim_{\mathrm{H}}(A) = \overline{\dim}_{\mathrm{B}}(A) = H > 0$,
then for every $\varepsilon > 0$ there exists $J \in \mathbb{N}$ such that
$2^{j(H - \varepsilon)} \le |\mathcal{D}_j^{\mathrm{cl}}(A)| \le 2^{j(H + \varepsilon)}$ for
all $j \ge J$. -/
theorem exists_dyadicClosedInterFinset_card_bounds {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) {H : ℝ}
    (hH_pos : 0 < H) (hdimH : dimH A = ENNReal.ofReal H)
    (hub : upperBoxDim A = ENNReal.ofReal H) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J,
      (2 : ℝ) ^ ((j : ℝ) * (H - ε)) ≤ ((dyadicClosedInterFinset A j).card : ℝ) ∧
        ((dyadicClosedInterFinset A j).card : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * (H + ε)) := by
  have hA_ne : A.Nonempty := by
    by_contra! hemp
    have h0 : dimH A = 0 := by rw [hemp, dimH_empty]
    rw [hdimH] at h0
    exact (ENNReal.ofReal_pos.mpr hH_pos).ne' h0
  have hN_pos : ∀ j : ℕ, 1 ≤ (dyadicClosedInterFinset A j).card := fun j ↦ by
    obtain ⟨x, hxA⟩ := hA_ne
    obtain ⟨k, hk, hmem⟩ := exists_mem_dyadicIntervalClosed_of_mem_Icc (j := j) (hA hxA)
    exact Finset.card_pos.mpr ⟨k, mem_dyadicClosedInterFinset_iff.mpr ⟨hk, ⟨x, hmem, hxA⟩⟩⟩
  have hinf : ENNReal.ofReal H ≤
      liminf (fun j : ℕ ↦
        ENNReal.ofReal
          (Real.log ((dyadicClosedInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop := by
    rw [← lowerBoxDim_eq_liminf_dyadicClosedInterFinset hA, ← hdimH]
    exact dimH_le_lowerBoxDim A
  have hsup :
      limsup (fun j : ℕ ↦
        ENNReal.ofReal
          (Real.log ((dyadicClosedInterFinset A j).card : ℝ) / ((j : ℝ) * Real.log 2)))
        atTop ≤ ENNReal.ofReal H := by
    rw [← upperBoxDim_eq_limsup_dyadicClosedInterFinset hA, hub]
  exact card_bounds_of_liminf_and_limsup hH_pos hε hN_pos hinf hsup

end DyadicAsymptotics

/-! ### Positive and Negative Witnesses on `[0, 1]`, `{0}`, and `[1, 2]` -/

section Witnesses

/-- Every level-$j$ half-open dyadic interval in $[0, 1)$ intersects $[0, 1]$. -/
@[simp]
theorem dyadicInterFinset_Icc_zero_one (j : ℕ) :
    dyadicInterFinset (Set.Icc (0 : ℝ) 1) j = Finset.range (2 ^ j) := by
  ext k
  rw [mem_dyadicInterFinset_iff, Finset.mem_range]
  refine ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, ?_⟩⟩
  obtain ⟨x, hx⟩ := dyadicIntervalHalfOpen_nonempty j k
  exact ⟨x, hx, dyadicIntervalClosed_subset_Icc_zero_one hk
    (dyadicIntervalHalfOpen_subset_dyadicIntervalClosed j k hx)⟩

/-- Every level-$j$ closed dyadic interval in $[0, 1]$ intersects $[0, 1]$. -/
@[simp]
theorem dyadicClosedInterFinset_Icc_zero_one (j : ℕ) :
    dyadicClosedInterFinset (Set.Icc (0 : ℝ) 1) j = Finset.range (2 ^ j) := by
  ext k
  rw [mem_dyadicClosedInterFinset_iff, Finset.mem_range]
  refine ⟨fun h ↦ h.1, fun hk ↦ ⟨hk, ?_⟩⟩
  obtain ⟨x, hx⟩ := dyadicIntervalClosed_nonempty j k
  exact ⟨x, hx, dyadicIntervalClosed_subset_Icc_zero_one hk hx⟩

/-- Exact half-open dyadic count on $[0, 1]$: $|\mathcal{D}_j([0, 1])| = 2^j$. -/
theorem card_dyadicInterFinset_Icc_zero_one (j : ℕ) :
    (dyadicInterFinset (Set.Icc (0 : ℝ) 1) j).card = 2 ^ j := by
  rw [dyadicInterFinset_Icc_zero_one, Finset.card_range]

/-- Exact closed dyadic count on $[0, 1]$: $|\mathcal{D}_j^{\mathrm{cl}}([0, 1])| = 2^j$. -/
theorem card_dyadicClosedInterFinset_Icc_zero_one (j : ℕ) :
    (dyadicClosedInterFinset (Set.Icc (0 : ℝ) 1) j).card = 2 ^ j := by
  rw [dyadicClosedInterFinset_Icc_zero_one, Finset.card_range]

/-- Only the $0$-th half-open dyadic interval meets $\{0\}$. -/
@[simp]
theorem dyadicInterFinset_singleton_zero (j : ℕ) :
    dyadicInterFinset ({0} : Set ℝ) j = {0} := by
  ext k
  rw [mem_dyadicInterFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, x, hxI, rfl⟩
    rw [mem_dyadicIntervalHalfOpen_iff] at hxI
    by_contra hk0
    have hmul : (0 : ℝ) < (k : ℝ) * (2 : ℝ)⁻¹ ^ j :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (inv_two_pow_pos j)
    linarith
  · rintro rfl
    refine ⟨pow_pos (by norm_num) j, 0, ?_, rfl⟩
    rw [mem_dyadicIntervalHalfOpen_iff]
    exact ⟨by simp, mul_pos (by norm_num) (inv_two_pow_pos j)⟩

/-- Only the $0$-th closed dyadic interval meets $\{0\}$. -/
@[simp]
theorem dyadicClosedInterFinset_singleton_zero (j : ℕ) :
    dyadicClosedInterFinset ({0} : Set ℝ) j = {0} := by
  ext k
  rw [mem_dyadicClosedInterFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, x, hxI, rfl⟩
    rw [mem_dyadicIntervalClosed_iff] at hxI
    by_contra hk0
    have hmul : (0 : ℝ) < (k : ℝ) * (2 : ℝ)⁻¹ ^ j :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (inv_two_pow_pos j)
    linarith
  · rintro rfl
    refine ⟨pow_pos (by norm_num) j, 0, ?_, rfl⟩
    rw [mem_dyadicIntervalClosed_iff]
    exact ⟨by simp, mul_nonneg (by norm_num) (inv_two_pow_pos j).le⟩

/-- Exact half-open dyadic count on $\{0\}$: $|\mathcal{D}_j(\{0\})| = 1$. -/
theorem card_dyadicInterFinset_singleton_zero (j : ℕ) :
    (dyadicInterFinset ({0} : Set ℝ) j).card = 1 := by
  rw [dyadicInterFinset_singleton_zero, Finset.card_singleton]

/-- Exact closed dyadic count on $\{0\}$: $|\mathcal{D}_j^{\mathrm{cl}}(\{0\})| = 1$. -/
theorem card_dyadicClosedInterFinset_singleton_zero (j : ℕ) :
    (dyadicClosedInterFinset ({0} : Set ℝ) j).card = 1 := by
  rw [dyadicClosedInterFinset_singleton_zero, Finset.card_singleton]

/-- Positive active witness on $[0, 1]$: $\dim_{\mathrm{H}}([0, 1]) =
\overline{\dim}_{\mathrm{B}}([0, 1]) = 1$ and `Metric.exists_dyadicInterFinset_card_bounds` holds
actively for $H = 1$ with count $2^j$. -/
theorem exists_dyadicInterFinset_card_bounds_Icc_zero_one_witness :
    dimH (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal 1 ∧
      upperBoxDim (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal 1 ∧
      ∀ ε > (0 : ℝ), ∃ J : ℕ, ∀ j ≥ J,
        (2 : ℝ) ^ ((j : ℝ) * (1 - ε)) ≤ ((dyadicInterFinset (Set.Icc (0 : ℝ) 1) j).card : ℝ) ∧
          ((dyadicInterFinset (Set.Icc (0 : ℝ) 1) j).card : ℝ) ≤
            (2 : ℝ) ^ ((j : ℝ) * (1 + ε)) := by
  have hdimH : dimH (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal 1 := by
    rw [← segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1), Real.dimH_segment zero_ne_one,
      ENNReal.ofReal_one]
  have hub : upperBoxDim (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal 1 := by
    rw [upperBoxDim_Icc_zero_one, ENNReal.ofReal_one]
  exact ⟨hdimH, hub, fun ε hε ↦
    exists_dyadicInterFinset_card_bounds Subset.rfl one_pos hdimH hub hε⟩

/-- Negative witness on $\{0\}$: $\dim_{\mathrm{H}}(\{0\}) =
\overline{\dim}_{\mathrm{B}}(\{0\}) = 0$, and no positive exponent $c > 0$ can lower-bound
$|\mathcal{D}_j(\{0\})| = 1$ by $2^{jc}$ eventually in $j$. -/
theorem not_exists_dyadicInterFinset_lower_bound_singleton_zero {c : ℝ} (hc : 0 < c) :
    dimH ({0} : Set ℝ) = 0 ∧ upperBoxDim ({0} : Set ℝ) = 0 ∧
      ¬ ∃ J : ℕ, ∀ j ≥ J,
        (2 : ℝ) ^ ((j : ℝ) * c) ≤ ((dyadicInterFinset ({0} : Set ℝ) j).card : ℝ) := by
  refine ⟨dimH_singleton 0, upperBoxDim_singleton 0, ?_⟩
  rintro ⟨J, hJ⟩
  let j : ℕ := max J 1
  have hpos : 0 < (j : ℝ) * c :=
    mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right J 1))) hc
  have hle := hJ j (le_max_left J 1)
  rw [card_dyadicInterFinset_singleton_zero, Nat.cast_one] at hle
  have hgt_one : (1 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * c) := Real.one_lt_rpow one_lt_two hpos
  linarith

/-- No half-open dyadic interval in $[0, 1)$ meets $[1, 2]$. -/
@[simp]
theorem dyadicInterFinset_Icc_one_two (j : ℕ) :
    dyadicInterFinset (Set.Icc (1 : ℝ) 2) j = ∅ := by
  ext k
  simp only [mem_dyadicInterFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro hk ⟨x, hxI, hx12⟩
  have hxlt : x < 1 := (dyadicIntervalHalfOpen_subset_Ico_zero_one hk hxI).2
  linarith [hx12.1]

/-- Sharpness witness for the hypothesis $A \subseteq [0, 1]$: $[1, 2]$ has
$\overline{\dim}_{\mathrm{B}}([1, 2]) = 1$ whereas its half-open dyadic logarithmic `limsup` is
$0$. -/
theorem upperBoxDim_Icc_one_two_ne_limsup_dyadicInterFinset :
    upperBoxDim (Set.Icc (1 : ℝ) 2) = 1 ∧
      limsup (fun j : ℕ ↦
        ENNReal.ofReal
          (Real.log ((dyadicInterFinset (Set.Icc (1 : ℝ) 2) j).card : ℝ) /
            ((j : ℝ) * Real.log 2))) atTop = 0 := by
  have himg : (fun x : ℝ ↦ x + 1) '' Set.Icc (0 : ℝ) 1 = Set.Icc (1 : ℝ) 2 := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      fun hy ↦ ⟨y - 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩⟩
  have hiso : Isometry (fun x : ℝ ↦ x + 1) :=
    Isometry.of_dist_eq fun x y ↦ by simp [Real.dist_eq]
  have hub : upperBoxDim (Set.Icc (1 : ℝ) 2) = 1 := by
    rw [← himg, hiso.biLipschitzOnWith.upperBoxDim_image, upperBoxDim_Icc_zero_one]
  have hlim :
      limsup (fun j : ℕ ↦
        ENNReal.ofReal
          (Real.log ((dyadicInterFinset (Set.Icc (1 : ℝ) 2) j).card : ℝ) /
            ((j : ℝ) * Real.log 2))) atTop = 0 := by
    simp [dyadicInterFinset_Icc_one_two]
  exact ⟨hub, hlim⟩

end Witnesses

end Metric

end
