module

public import PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray

/-!
# Minimal-Support Existence and Extremal Realizations for Doubly Stochastic Arrays

This module establishes the constructive existence half of the minimal-support theory for
rectangular doubly stochastic arrays, complementing the lower bound
`Matrix.card_add_card_sub_gcd_le_ncard_entrySupport` and extremal characterizations in
`PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray`:

1. **Constructive northwest-corner transport (`Matrix.nwTransport`)**:
   given nonnegative integer marginals `r : Fin m → ℕ` and `c : Fin n → ℕ`, entry `(i, j)` is
   defined in closed form as the overlap length of the prefix intervals
   `[∑ a < i, r a, ∑ a ≤ i, r a]` and `[∑ b < j, c b, ∑ b ≤ j, c b]`. When the total masses match,
   `Matrix.nwTransport r c` realizes row sums `r` and column sums `c`, has acyclic bipartite
   support graph, has at most `m + n - 1` nonzero entries, and for uniform marginals on
   `Fin p × Fin q` achieves exact support size `p + q - Nat.gcd p q` with entries divisible by
   `Nat.gcd p q`.
2. **Minimal-support realizations (`Matrix.minSupportCoprimeDSA`, `Matrix.minSupportDSA`)**:
   explicit `Fin p × Fin q` and general `α × β` doubly stochastic arrays over ordered semirings
   `R` realizing the sharp lower bound `|α| + |β| - Nat.gcd |α| |β|`, proving extremality over
   `ℝ`, `ℕ`-valued existence, and exact `IsLeast`/`sInf` attainment of minimal support cardinality.
3. **Concrete witnesses**:
   explicit coprime minimal-support realization on `Fin 3 × Fin 5` (support size `7`), explicit
   non-coprime minimal-support realization on `Fin 4 × Fin 6` (support size `8`) with
   impossibility below `8`, an extremal `Fin 4 × Fin 6` array of support size `9 > 8` separating
   extremality from minimum cardinality, and a non-extremal all-ones witness on `Fin 3 × Fin 5`.

## Main declarations

- `Matrix.nwTransport`, `Matrix.nwTransport_def`, `Matrix.nwTransport_apply`,
  `Matrix.nwTransport_transpose`, `Matrix.sum_row_nwTransport_eq`, `Matrix.sum_row_nwTransport`,
  `Matrix.sum_col_nwTransport`, `Matrix.mem_entrySupport_nwTransport_iff`,
  `Matrix.injOn_add_entrySupport_nwTransport`, `Matrix.ncard_entrySupport_nwTransport_le`,
  `Matrix.isAcyclic_supportGraph_nwTransport`, `Matrix.gcd_dvd_nwTransport_const`,
  `Matrix.ncard_entrySupport_nwTransport_const`
- `Matrix.minSupportCoprimeDSA`, `Matrix.minSupportCoprimeDSA_def`,
  `Matrix.minSupportCoprimeDSA_apply`, `Matrix.sum_col_minSupportCoprimeDSA`,
  `Matrix.sum_row_minSupportCoprimeDSA`, `Matrix.minSupportCoprimeDSA_mem_doublyStochasticArray`,
  `Matrix.ncard_entrySupport_minSupportCoprimeDSA_eq`,
  `Matrix.ncard_entrySupport_minSupportCoprimeDSA`,
  `Matrix.minSupportCoprimeDSA_mem_extremePoints`
- `Matrix.mem_extremePoints_doublyStochasticArray_of_ncard_entrySupport_eq`,
  `Matrix.minSupportDSA`, `Matrix.minSupportDSA_def`, `Matrix.minSupportDSA_apply`,
  `Matrix.sum_col_minSupportDSA`, `Matrix.sum_row_minSupportDSA`,
  `Matrix.minSupportDSA_mem_doublyStochasticArray`, `Matrix.gcd_dvd_minSupportDSA_nat`,
  `Matrix.ncard_entrySupport_minSupportDSA`, `Matrix.minSupportDSA_mem_extremePoints`,
  `Matrix.exists_mem_doublyStochasticArray_ncard_entrySupport_eq`,
  `Matrix.exists_nat_mem_doublyStochasticArray_ncard_entrySupport_eq`,
  `Matrix.isLeast_ncard_entrySupport_doublyStochasticArray`,
  `Matrix.sInf_ncard_entrySupport_doublyStochasticArray_eq`
- `Matrix.fin35Minimal_witness`, `Matrix.fin46Minimal_witness`,
  `Matrix.fin46ExtremalNine`, `Matrix.fin46ExtremalNine_witness`,
  `Matrix.fin35AllOnes`, `Matrix.fin35AllOnes_not_mem_extremePoints`

## References

* Mark Mordechai Etkind, Nir Lev, *Functions tiling simultaneously with two arithmetic
  progressions*, arXiv:2211.16058 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Constructive northwest-corner transport -/

section NWTransport

/-- The constructive northwest-corner transport matrix associated to row marginals
`r : Fin m → ℕ` and column marginals `c : Fin n → ℕ`: entry `(i, j)` is the overlap length of
the prefix intervals `[∑ a ∈ Finset.Iio i, r a, (∑ a ∈ Finset.Iio i, r a) + r i]` and
`[∑ b ∈ Finset.Iio j, c b, (∑ b ∈ Finset.Iio j, c b) + c j]`. -/
def nwTransport {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j ↦
    min ((∑ a ∈ Finset.Iio i, r a) + r i) ((∑ b ∈ Finset.Iio j, c b) + c j) -
      max (∑ a ∈ Finset.Iio i, r a) (∑ b ∈ Finset.Iio j, c b)

lemma nwTransport_def {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    nwTransport r c =
      Matrix.of fun i j ↦
        min ((∑ a ∈ Finset.Iio i, r a) + r i) ((∑ b ∈ Finset.Iio j, c b) + c j) -
          max (∑ a ∈ Finset.Iio i, r a) (∑ b ∈ Finset.Iio j, c b) := rfl

@[simp, grind =]
theorem nwTransport_apply {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (i : Fin m) (j : Fin n) :
    nwTransport r c i j =
      min ((∑ a ∈ Finset.Iio i, r a) + r i) ((∑ b ∈ Finset.Iio j, c b) + c j) -
        max (∑ a ∈ Finset.Iio i, r a) (∑ b ∈ Finset.Iio j, c b) := rfl

/-- Transposing `Matrix.nwTransport r c` swaps the marginal vectors `r` and `c`. -/
theorem nwTransport_transpose {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (nwTransport r c)ᵀ = nwTransport c r := by
  ext j i
  simp [nwTransport_apply, min_comm, max_comm]

private def natPrefixSum {k : ℕ} (f : Fin k → ℕ) (t : ℕ) : ℕ :=
  ∑ x : Fin k, if x.val < t then f x else 0

private lemma natPrefixSum_zero {k : ℕ} (f : Fin k → ℕ) : natPrefixSum f 0 = 0 := by
  simp [natPrefixSum]

private lemma natPrefixSum_eq_sum {k : ℕ} (f : Fin k → ℕ) :
    natPrefixSum f k = ∑ x : Fin k, f x := by
  simp [natPrefixSum, Fin.is_lt]

private lemma natPrefixSum_val {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    natPrefixSum f i.val = ∑ x ∈ Finset.Iio i, f x := by
  rw [natPrefixSum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [Finset.mem_filter, Finset.mem_Iio, Fin.val_fin_lt]

private lemma natPrefixSum_succ {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    natPrefixSum f (i.val + 1) = natPrefixSum f i.val + f i := by
  rw [natPrefixSum, natPrefixSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : (if i.val < i.val + 1 then f i else 0) = f i := by simp
  rw [h1, add_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h0 : (if i.val < i.val then f i else 0) = 0 := by simp
  rw [h0, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hne : x.val ≠ i.val := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hx)
  have hiff : x.val < i.val + 1 ↔ x.val < i.val := by omega
  simp [hiff]

private lemma natPrefixSum_monotone {k : ℕ} (f : Fin k → ℕ) : Monotone (natPrefixSum f) := by
  intro t₁ t₂ ht
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

private lemma natPrefixSum_le_sum {k : ℕ} (f : Fin k → ℕ) {t : ℕ} (ht : t ≤ k) :
    natPrefixSum f t ≤ ∑ x : Fin k, f x := by
  simpa [natPrefixSum_eq_sum] using natPrefixSum_monotone f ht

private lemma sum_range_nat_sub (g : ℕ → ℕ) (hg : Monotone g) (n : ℕ) :
    ∑ t ∈ Finset.range n, (g (t + 1) - g t) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h0k : g 0 ≤ g k := hg (Nat.zero_le k)
    have hkk : g k ≤ g (k + 1) := hg (Nat.le_succ k)
    omega

private lemma overlap_sub_eq_clamp_sub {a b u v : ℕ} (hab : a ≤ b) (huv : u ≤ v) :
    min b v - max a u = min b (max a v) - min b (max a u) := by
  omega

/-- Exact row-sum formula for `Matrix.nwTransport r c` in terms of clamped prefix sums. -/
theorem sum_row_nwTransport_eq {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (i : Fin m) :
    ∑ j, nwTransport r c i j =
      min ((∑ a ∈ Finset.Iio i, r a) + r i) (∑ j, c j) -
        min (∑ a ∈ Finset.Iio i, r a) (∑ j, c j) := by
  let a := natPrefixSum r i.val
  let b := natPrefixSum r i.val + r i
  have ha : a = ∑ x ∈ Finset.Iio i, r x := natPrefixSum_val r i
  have hab : a ≤ b := Nat.le_add_right _ _
  let g : ℕ → ℕ := fun t ↦ min b (max a (natPrefixSum c t))
  have hg : Monotone g := by
    intro t₁ t₂ ht
    have hc := natPrefixSum_monotone c ht
    dsimp only [g]
    omega
  have hterm : ∀ j : Fin n, nwTransport r c i j = g (j.val + 1) - g j.val := fun j ↦ by
    rw [nwTransport_apply, ← ha, ← natPrefixSum_val c j, ← natPrefixSum_succ c j]
    exact overlap_sub_eq_clamp_sub hab (natPrefixSum_monotone c (Nat.le_succ j.val))
  calc
    ∑ j : Fin n, nwTransport r c i j
        = ∑ j : Fin n, (g (j.val + 1) - g j.val) := Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ∑ t ∈ Finset.range n, (g (t + 1) - g t) :=
          Fin.sum_univ_eq_sum_range (fun t ↦ g (t + 1) - g t) n
    _ = g n - g 0 := sum_range_nat_sub g hg n
    _ = min ((∑ a ∈ Finset.Iio i, r a) + r i) (∑ j, c j) -
          min (∑ a ∈ Finset.Iio i, r a) (∑ j, c j) := by
          dsimp only [g]
          have hb : b = (∑ x ∈ Finset.Iio i, r x) + r i := congrArg (· + r i) ha
          rw [natPrefixSum_zero, natPrefixSum_eq_sum]
          rw [show min b (max a (∑ j, c j)) - min b (max a 0) = min b (∑ j, c j) - min a (∑ j, c j)
            by omega, ha, hb]

/-- When the total row marginal does not exceed the total column marginal, each row sum of
`Matrix.nwTransport r c` equals `r i`. -/
theorem sum_row_nwTransport {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hsum : ∑ i, r i ≤ ∑ j, c j) (i : Fin m) :
    ∑ j, nwTransport r c i j = r i := by
  rw [sum_row_nwTransport_eq]
  have h1 : (∑ a ∈ Finset.Iio i, r a) + r i ≤ ∑ x, r x := by
    rw [← natPrefixSum_val r i, ← natPrefixSum_succ r i]
    exact natPrefixSum_le_sum r i.is_lt
  omega

/-- When the total column marginal does not exceed the total row marginal, each column sum of
`Matrix.nwTransport r c` equals `c j`. -/
theorem sum_col_nwTransport {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hsum : ∑ j, c j ≤ ∑ i, r i) (j : Fin n) :
    ∑ i, nwTransport r c i j = c j := by
  have h := sum_row_nwTransport c r hsum j
  rw [← nwTransport_transpose] at h
  simpa only [transpose_apply] using h

/-- Entry `(i, j)` lies in the entry support of `Matrix.nwTransport r c` if and only if both
marginals `r i` and `c j` are positive and the corresponding prefix intervals overlap strictly. -/
theorem mem_entrySupport_nwTransport_iff {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (i : Fin m) (j : Fin n) :
    (i, j) ∈ (nwTransport r c).entrySupport ↔
      0 < r i ∧ 0 < c j ∧
        ∑ a ∈ Finset.Iio i, r a < (∑ b ∈ Finset.Iio j, c b) + c j ∧
        ∑ b ∈ Finset.Iio j, c b < (∑ a ∈ Finset.Iio i, r a) + r i := by
  rw [mem_entrySupport]
  dsimp only
  rw [nwTransport_apply]
  omega

private lemma prefix_succ_le_prefix_of_lt {k : ℕ} (f : Fin k → ℕ) {i₁ i₂ : Fin k}
    (hlt : i₁ < i₂) :
    (∑ a ∈ Finset.Iio i₁, f a) + f i₁ ≤ ∑ a ∈ Finset.Iio i₂, f a := by
  rw [← natPrefixSum_val f i₁, ← natPrefixSum_succ f i₁, ← natPrefixSum_val f i₂]
  exact natPrefixSum_monotone f hlt

/-- The anti-diagonal coordinate sum `(i, j) ↦ i.val + j.val` is injective on the entry support
of `Matrix.nwTransport r c`. -/
theorem injOn_add_entrySupport_nwTransport {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (nwTransport r c).entrySupport.InjOn fun p : Fin m × Fin n ↦ p.1.val + p.2.val := by
  intro p₁ hp₁ p₂ hp₂ heq
  rcases p₁ with ⟨i₁, j₁⟩
  rcases p₂ with ⟨i₂, j₂⟩
  dsimp only at heq
  rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
  · have hi' : i₁.val < i₂.val := Fin.lt_def.mp hi
    have hj : j₂ < j₁ := Fin.lt_def.mpr (by omega)
    have h1 := (mem_entrySupport_nwTransport_iff r c i₁ j₁).mp hp₁
    have h2 := (mem_entrySupport_nwTransport_iff r c i₂ j₂).mp hp₂
    have hri := prefix_succ_le_prefix_of_lt r hi
    have hcj := prefix_succ_le_prefix_of_lt c hj
    omega
  · have hj : j₁ = j₂ := Fin.ext (by omega)
    exact congrArg (i₁, ·) hj
  · have hi' : i₂.val < i₁.val := Fin.lt_def.mp hi
    have hj : j₁ < j₂ := Fin.lt_def.mpr (by omega)
    have h1 := (mem_entrySupport_nwTransport_iff r c i₁ j₁).mp hp₁
    have h2 := (mem_entrySupport_nwTransport_iff r c i₂ j₂).mp hp₂
    have hri := prefix_succ_le_prefix_of_lt r hi
    have hcj := prefix_succ_le_prefix_of_lt c hj
    omega

/-- For any marginals `r : Fin m → ℕ` and `c : Fin n → ℕ`, `Matrix.nwTransport r c` has at most
`m + n - 1` nonzero entries. -/
theorem ncard_entrySupport_nwTransport_le {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (nwTransport r c).entrySupport.ncard ≤ m + n - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Set.eq_empty_of_isEmpty (nwTransport r c).entrySupport, Set.ncard_empty]
    exact Nat.zero_le _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Set.eq_empty_of_isEmpty (nwTransport r c).entrySupport, Set.ncard_empty]
    exact Nat.zero_le _
  have hsub : (fun p : Fin m × Fin n ↦ p.1.val + p.2.val) '' (nwTransport r c).entrySupport ⊆
      ↑(Finset.range (m + n - 1)) := by
    rintro _ ⟨⟨i, j⟩, _, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    have hi : i.val < m := i.is_lt
    have hj : j.val < n := j.is_lt
    omega
  calc
    (nwTransport r c).entrySupport.ncard
        = ((fun p : Fin m × Fin n ↦ p.1.val + p.2.val) ''
            (nwTransport r c).entrySupport).ncard :=
          (injOn_add_entrySupport_nwTransport r c).ncard_image.symm
    _ ≤ (↑(Finset.range (m + n - 1)) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = m + n - 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

private lemma not_mem_entrySupport_nwTransport_crossing {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂)
    (h12 : (i₁, j₂) ∈ (nwTransport r c).entrySupport)
    (h21 : (i₂, j₁) ∈ (nwTransport r c).entrySupport) : False := by
  have hp12 := (mem_entrySupport_nwTransport_iff r c i₁ j₂).mp h12
  have hp21 := (mem_entrySupport_nwTransport_iff r c i₂ j₁).mp h21
  have hri := prefix_succ_le_prefix_of_lt r hi
  have hcj := prefix_succ_le_prefix_of_lt c hj
  omega

/-- The bipartite support graph of `Matrix.nwTransport r c` is always acyclic. -/
theorem isAcyclic_supportGraph_nwTransport {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    (nwTransport r c).supportGraph.IsAcyclic := by
  rw [supportGraph_eq_bipartiteOfRel, SimpleGraph.isAcyclic_bipartiteOfRel_iff_no_cycle]
  rintro ⟨s, hs, rows, cols, hrows, hcols, hr⟩
  have hne_s : NeZero s := ⟨by omega⟩
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.univ.exists_min_image (fun k ↦ (rows k).val) hne
  let kPrev : Fin s := k₀ - 1
  let kNext : Fin s := k₀ + 1
  have hprev_ne : kPrev ≠ k₀ := fun h ↦ by
    have h1 : (1 : Fin s) = 0 := sub_eq_self.mp h
    have hv : (1 : ℕ) % s = 0 := by simpa using congrArg Fin.val h1
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hnext_ne : kNext ≠ k₀ := fun h ↦ by
    have h1 : (1 : Fin s) = 0 := add_eq_left.mp h
    have hv : (1 : ℕ) % s = 0 := by simpa using congrArg Fin.val h1
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hrows_prev : rows k₀ < rows kPrev :=
    lt_of_le_of_ne (Fin.le_def.mpr (hk₀ kPrev (Finset.mem_univ _)))
      (fun h ↦ hprev_ne (hrows h.symm))
  have hrows_next : rows k₀ < rows kNext :=
    lt_of_le_of_ne (Fin.le_def.mpr (hk₀ kNext (Finset.mem_univ _)))
      (fun h ↦ hnext_ne (hrows h.symm))
  have hcols_ne : cols kPrev ≠ cols k₀ := fun h ↦ hprev_ne (hcols h)
  have hone : (⟨1, by omega⟩ : Fin s) = 1 := by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < s)]
  rcases lt_or_gt_of_ne hcols_ne with hcol | hcol
  · refine not_mem_entrySupport_nwTransport_crossing r c hrows_prev hcol ?_ ?_
    · rw [mem_entrySupport]; exact (hr k₀).1
    · rw [mem_entrySupport]; exact (hr kPrev).1
  · refine not_mem_entrySupport_nwTransport_crossing r c hrows_next hcol ?_ ?_
    · rw [mem_entrySupport]
      have h2 := (hr kPrev).2
      rwa [hone, sub_add_cancel] at h2
    · rw [mem_entrySupport]
      have h2 := (hr k₀).2
      rwa [hone] at h2

private lemma sum_Iio_const {k : ℕ} (c : ℕ) (i : Fin k) :
    ∑ _a ∈ Finset.Iio i, c = i.val * c := by
  simp [Finset.sum_const, Fin.card_Iio]

/-- Every entry of `Matrix.nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p)` is divisible by
`Nat.gcd p q`. -/
theorem gcd_dvd_nwTransport_const (p q : ℕ) (i : Fin p) (j : Fin q) :
    Nat.gcd p q ∣ nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p) i j := by
  rw [nwTransport_apply, sum_Iio_const, sum_Iio_const]
  have hdp : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  have hdq : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
  have hmin : Nat.gcd p q ∣ min (i.val * q + q) (j.val * p + p) := by
    rcases le_total (i.val * q + q) (j.val * p + p) with h | h
    · rw [min_eq_left h]; exact dvd_add (dvd_mul_of_dvd_right hdq _) hdq
    · rw [min_eq_right h]; exact dvd_add (dvd_mul_of_dvd_right hdp _) hdp
  have hmax : Nat.gcd p q ∣ max (i.val * q) (j.val * p) := by
    rcases le_total (i.val * q) (j.val * p) with h | h
    · rw [max_eq_right h]; exact dvd_mul_of_dvd_right hdp _
    · rw [max_eq_left h]; exact dvd_mul_of_dvd_right hdq _
  exact Nat.dvd_sub hmin hmax

/-- For all `p, q : ℕ`, `Matrix.nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p)` achieves
the exact minimal support size `p + q - Nat.gcd p q`. -/
theorem ncard_entrySupport_nwTransport_const (p q : ℕ) :
    (nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p)).entrySupport.ncard =
      p + q - Nat.gcd p q := by
  let r : Fin p → ℕ := fun _ ↦ q
  let c : Fin q → ℕ := fun _ ↦ p
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [Set.eq_empty_of_isEmpty (nwTransport r c).entrySupport, Set.ncard_empty]
    simp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [Set.eq_empty_of_isEmpty (nwTransport r c).entrySupport, Set.ncard_empty]
    simp
  have hsum_eq : ∑ i : Fin p, r i = ∑ j : Fin q, c j := by
    simp [r, c, mul_comm]
  have hcol : ∀ j, ∑ i, nwTransport r c i j = Fintype.card (Fin p) := fun j ↦ by
    simpa [c] using sum_col_nwTransport r c hsum_eq.ge j
  have hrow : ∀ i, ∑ j, nwTransport r c i j = Fintype.card (Fin q) := fun i ↦ by
    simpa [r] using sum_row_nwTransport r c hsum_eq.le i
  have hlb : p + q - Nat.gcd p q ≤ (nwTransport r c).entrySupport.ncard := by
    simpa using card_add_card_sub_gcd_le_ncard_entrySupport hcol hrow
  set d := Nat.gcd p q
  set p' := p / d
  set q' := q / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have hp_eq : d * p' = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hq_eq : d * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hp'_pos : 0 < p' := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)) hd_pos
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)) hd_pos
  let S : Finset ℕ := Finset.range (p + q - 1)
  let G : Finset ℕ := (Finset.range (d - 1)).image (fun k ↦ (k + 1) * (p' + q') - 1)
  have hGS : G ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk ⊢
    have hmul : (k + 1) * (p' + q') ≤ (d - 1) * (p' + q') :=
      Nat.mul_le_mul_right _ (by omega)
    have hdpq : d * (p' + q') = p + q := by rw [mul_add, hp_eq, hq_eq]
    have hsub : (d - 1) * (p' + q') + (p' + q') = p + q := by
      calc
        (d - 1) * (p' + q') + (p' + q') = ((d - 1) + 1) * (p' + q') := by ring
        _ = d * (p' + q') := by rw [Nat.sub_add_cancel hd_pos]
        _ = p + q := hdpq
    have h1 : 1 ≤ (k + 1) * (p' + q') := Nat.mul_pos (Nat.succ_pos _) (by omega)
    omega
  have hGcard : G.card = d - 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro k₁ _ k₂ _ hk
      dsimp only at hk
      have h1 : 1 ≤ (k₁ + 1) * (p' + q') := Nat.mul_pos (Nat.succ_pos _) (by omega)
      have h2 : 1 ≤ (k₂ + 1) * (p' + q') := Nat.mul_pos (Nat.succ_pos _) (by omega)
      have hmul : (k₁ + 1) * (p' + q') = (k₂ + 1) * (p' + q') := by omega
      exact Nat.succ.inj (Nat.mul_right_cancel (by omega : 0 < p' + q') hmul)
  have hSG_card : (S \ G).card = p + q - d := by
    rw [Finset.card_sdiff_of_subset hGS, Finset.card_range, hGcard]
    have hd_le_p : d ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
    omega
  have himg_sub :
      (fun u : Fin p × Fin q ↦ u.1.val + u.2.val) '' (nwTransport r c).entrySupport ⊆
        ↑(S \ G) := by
    rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    have hij' := (mem_entrySupport_nwTransport_iff r c i j).mp hij
    simp only [r, c, sum_Iio_const] at hij'
    dsimp only
    rw [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_coe, Finset.mem_range]
    refine ⟨by have := i.is_lt; have := j.is_lt; omega, ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
    rw [mul_add] at hk
    have h1 : 1 ≤ (k + 1) * p' + (k + 1) * q' := by
      have : 1 ≤ (k + 1) * p' := Nat.mul_pos (Nat.succ_pos _) hp'_pos
      omega
    have hmul : (k + 1) * p' * q = (k + 1) * q' * p := by
      calc
        (k + 1) * p' * q = (k + 1) * p' * (d * q') := by rw [hq_eq]
        _ = (k + 1) * q' * (d * p') := by ring
        _ = (k + 1) * q' * p := by rw [hp_eq]
    rcases lt_or_ge i.val ((k + 1) * p') with hi_lt | hi_ge
    · have hi1 : i.val * q + q ≤ (k + 1) * p' * q := by
        simpa [add_mul] using Nat.mul_le_mul_right q (by omega : i.val + 1 ≤ (k + 1) * p')
      have hj1 : (k + 1) * q' * p ≤ j.val * p := Nat.mul_le_mul_right p (by omega)
      omega
    · have hj1 : j.val * p + p ≤ (k + 1) * q' * p := by
        simpa [add_mul] using Nat.mul_le_mul_right p (by omega : j.val + 1 ≤ (k + 1) * q')
      have hi1 : (k + 1) * p' * q ≤ i.val * q := Nat.mul_le_mul_right q hi_ge
      omega
  have hub : (nwTransport r c).entrySupport.ncard ≤ p + q - d := by
    calc
      (nwTransport r c).entrySupport.ncard
          = ((fun u : Fin p × Fin q ↦ u.1.val + u.2.val) ''
              (nwTransport r c).entrySupport).ncard :=
            (injOn_add_entrySupport_nwTransport r c).ncard_image.symm
      _ ≤ (↑(S \ G) : Set ℕ).ncard := Set.ncard_le_ncard himg_sub (Set.toFinite _)
      _ = p + q - d := by rw [Set.ncard_coe_finset, hSG_card]
  exact le_antisymm hub hlb

end NWTransport

/-! ### Minimal-support coprime and general doubly stochastic arrays -/

section MinSupport

/-- The canonical `Fin p × Fin q` minimal-support doubly stochastic array over a semiring `R`,
obtained by casting `Matrix.nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p)` to `R`. -/
def minSupportCoprimeDSA (R : Type*) [Semiring R] (p q : ℕ) : Matrix (Fin p) (Fin q) R :=
  Matrix.of fun i j ↦ (nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p) i j : R)

lemma minSupportCoprimeDSA_def (R : Type*) [Semiring R] (p q : ℕ) :
    minSupportCoprimeDSA R p q =
      Matrix.of fun i j ↦ (nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p) i j : R) := rfl

@[simp, grind =]
theorem minSupportCoprimeDSA_apply (R : Type*) [Semiring R] (p q : ℕ) (i : Fin p) (j : Fin q) :
    minSupportCoprimeDSA R p q i j =
      (nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p) i j : R) := rfl

/-- Each column sum of `Matrix.minSupportCoprimeDSA R p q` equals `p`. -/
theorem sum_col_minSupportCoprimeDSA (R : Type*) [Semiring R] (p q : ℕ) (j : Fin q) :
    ∑ i, minSupportCoprimeDSA R p q i j = p := by
  have hsum : ∑ _j : Fin q, p ≤ ∑ _i : Fin p, q := by simp [mul_comm]
  have h := sum_col_nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p) hsum j
  simpa [minSupportCoprimeDSA_apply, ← Nat.cast_sum] using congrArg (Nat.cast : ℕ → R) h

/-- Each row sum of `Matrix.minSupportCoprimeDSA R p q` equals `q`. -/
theorem sum_row_minSupportCoprimeDSA (R : Type*) [Semiring R] (p q : ℕ) (i : Fin p) :
    ∑ j, minSupportCoprimeDSA R p q i j = q := by
  have hsum : ∑ _i : Fin p, q ≤ ∑ _j : Fin q, p := by simp [mul_comm]
  have h := sum_row_nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p) hsum i
  simpa [minSupportCoprimeDSA_apply, ← Nat.cast_sum] using congrArg (Nat.cast : ℕ → R) h

/-- `Matrix.minSupportCoprimeDSA R p q` belongs to `Matrix.doublyStochasticArray R (Fin p) (Fin q)`
over any ordered semiring `R`. -/
theorem minSupportCoprimeDSA_mem_doublyStochasticArray (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (p q : ℕ) :
    minSupportCoprimeDSA R p q ∈ doublyStochasticArray R (Fin p) (Fin q) := by
  rw [mem_doublyStochasticArray_iff]
  refine ⟨fun i j ↦ Nat.cast_nonneg _, fun j ↦ ?_, fun i ↦ ?_⟩
  · simpa using sum_col_minSupportCoprimeDSA R p q j
  · simpa using sum_row_minSupportCoprimeDSA R p q i

private lemma entrySupport_minSupportCoprimeDSA_eq (R : Type*) [Semiring R] [CharZero R]
    (p q : ℕ) :
    (minSupportCoprimeDSA R p q).entrySupport =
      (nwTransport (fun _ : Fin p ↦ q) (fun _ : Fin q ↦ p)).entrySupport := by
  ext ⟨i, j⟩
  simp [mem_entrySupport]

/-- Over any characteristic-zero semiring `R`, `Matrix.minSupportCoprimeDSA R p q` has exact
entry support cardinality `p + q - Nat.gcd p q`. -/
theorem ncard_entrySupport_minSupportCoprimeDSA_eq (R : Type*) [Semiring R] [CharZero R]
    (p q : ℕ) :
    (minSupportCoprimeDSA R p q).entrySupport.ncard = p + q - Nat.gcd p q := by
  rw [entrySupport_minSupportCoprimeDSA_eq, ncard_entrySupport_nwTransport_const]

/-- When `p` and `q` are coprime, `Matrix.minSupportCoprimeDSA R p q` has exact entry support
cardinality `p + q - 1` over any characteristic-zero semiring `R`. -/
theorem ncard_entrySupport_minSupportCoprimeDSA (R : Type*) [Semiring R] [CharZero R]
    {p q : ℕ} (hcop : Nat.Coprime p q) :
    (minSupportCoprimeDSA R p q).entrySupport.ncard = p + q - 1 := by
  rw [ncard_entrySupport_minSupportCoprimeDSA_eq, hcop.gcd_eq_one]

/-- Any real doubly stochastic array achieving the minimal support size
`Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β)` is an extreme
point of `Matrix.doublyStochasticArray ℝ α β`. -/
theorem mem_extremePoints_doublyStochasticArray_of_ncard_entrySupport_eq
    {α β : Type*} [Fintype α] [Fintype β] {A : Matrix α β ℝ}
    (hA : A ∈ doublyStochasticArray ℝ α β)
    (hcard : A.entrySupport.ncard =
      Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β)) :
    A ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ := by
  rw [mem_extremePoints_doublyStochasticArray_iff_minimal_support]
  refine ⟨hA, ?_⟩
  rintro ⟨B, hB, hssub⟩
  have hlb := card_add_card_sub_gcd_le_ncard_entrySupport
    (sum_col_of_mem_doublyStochasticArray hB) (sum_row_of_mem_doublyStochasticArray hB)
  have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
  omega

/-- Over `ℝ`, `Matrix.minSupportCoprimeDSA ℝ p q` is an extreme point of
`Matrix.doublyStochasticArray ℝ (Fin p) (Fin q)`. -/
theorem minSupportCoprimeDSA_mem_extremePoints (p q : ℕ) :
    minSupportCoprimeDSA ℝ p q ∈ (doublyStochasticArray ℝ (Fin p) (Fin q)).extremePoints ℝ :=
  mem_extremePoints_doublyStochasticArray_of_ncard_entrySupport_eq
    (minSupportCoprimeDSA_mem_doublyStochasticArray ℝ p q)
    (by simpa using ncard_entrySupport_minSupportCoprimeDSA_eq ℝ p q)

/-- Canonical minimal-support `α × β` doubly stochastic array over a semiring `R`, obtained by
transporting `Matrix.minSupportCoprimeDSA R (Fintype.card α) (Fintype.card β)` along
`Fintype.equivFin α` and `Fintype.equivFin β`. -/
noncomputable def minSupportDSA (R α β : Type*) [Fintype α] [Fintype β] [Semiring R] :
    Matrix α β R :=
  (minSupportCoprimeDSA R (Fintype.card α) (Fintype.card β)).submatrix
    (Fintype.equivFin α) (Fintype.equivFin β)

lemma minSupportDSA_def (R α β : Type*) [Fintype α] [Fintype β] [Semiring R] :
    minSupportDSA R α β =
      (minSupportCoprimeDSA R (Fintype.card α) (Fintype.card β)).submatrix
        (Fintype.equivFin α) (Fintype.equivFin β) := rfl

@[simp, grind =]
theorem minSupportDSA_apply (R α β : Type*) [Fintype α] [Fintype β] [Semiring R]
    (i : α) (j : β) :
    minSupportDSA R α β i j =
      minSupportCoprimeDSA R (Fintype.card α) (Fintype.card β)
        (Fintype.equivFin α i) (Fintype.equivFin β j) := rfl

/-- Each column sum of `Matrix.minSupportDSA R α β` equals `Fintype.card α`. -/
theorem sum_col_minSupportDSA (R α β : Type*) [Fintype α] [Fintype β] [Semiring R] (j : β) :
    ∑ i, minSupportDSA R α β i j = Fintype.card α := by
  rw [minSupportDSA_def]
  simp only [submatrix_apply]
  rw [Equiv.sum_comp (Fintype.equivFin α)
    (fun i' ↦ minSupportCoprimeDSA R (Fintype.card α) (Fintype.card β) i' (Fintype.equivFin β j))]
  exact sum_col_minSupportCoprimeDSA R (Fintype.card α) (Fintype.card β) (Fintype.equivFin β j)

/-- Each row sum of `Matrix.minSupportDSA R α β` equals `Fintype.card β`. -/
theorem sum_row_minSupportDSA (R α β : Type*) [Fintype α] [Fintype β] [Semiring R] (i : α) :
    ∑ j, minSupportDSA R α β i j = Fintype.card β := by
  rw [minSupportDSA_def]
  simp only [submatrix_apply]
  rw [Equiv.sum_comp (Fintype.equivFin β)
    (fun j' ↦ minSupportCoprimeDSA R (Fintype.card α) (Fintype.card β) (Fintype.equivFin α i) j')]
  exact sum_row_minSupportCoprimeDSA R (Fintype.card α) (Fintype.card β) (Fintype.equivFin α i)

/-- `Matrix.minSupportDSA R α β` belongs to `Matrix.doublyStochasticArray R α β` over any ordered
semiring `R`. -/
theorem minSupportDSA_mem_doublyStochasticArray (R α β : Type*) [Fintype α] [Fintype β]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    minSupportDSA R α β ∈ doublyStochasticArray R α β := by
  rw [mem_doublyStochasticArray_iff]
  exact ⟨fun i j ↦ by simp [Nat.cast_nonneg], sum_col_minSupportDSA R α β,
    sum_row_minSupportDSA R α β⟩

/-- Every entry of `Matrix.minSupportDSA ℕ α β` is a multiple of
`Nat.gcd (Fintype.card α) (Fintype.card β)`. -/
theorem gcd_dvd_minSupportDSA_nat (α β : Type*) [Fintype α] [Fintype β] (i : α) (j : β) :
    Nat.gcd (Fintype.card α) (Fintype.card β) ∣ minSupportDSA ℕ α β i j := by
  simpa using gcd_dvd_nwTransport_const (Fintype.card α) (Fintype.card β)
    (Fintype.equivFin α i) (Fintype.equivFin β j)

/-- Over any characteristic-zero semiring `R`, `Matrix.minSupportDSA R α β` achieves the exact
minimal entry support cardinality
`Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β)`. -/
theorem ncard_entrySupport_minSupportDSA (R α β : Type*) [Fintype α] [Fintype β]
    [Semiring R] [CharZero R] :
    (minSupportDSA R α β).entrySupport.ncard =
      Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β) := by
  rw [minSupportDSA_def, ncard_entrySupport_submatrix_equiv,
    ncard_entrySupport_minSupportCoprimeDSA_eq]

/-- Over `ℝ`, `Matrix.minSupportDSA ℝ α β` is an extreme point of
`Matrix.doublyStochasticArray ℝ α β`. -/
theorem minSupportDSA_mem_extremePoints (α β : Type*) [Fintype α] [Fintype β] :
    minSupportDSA ℝ α β ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ :=
  mem_extremePoints_doublyStochasticArray_of_ncard_entrySupport_eq
    (minSupportDSA_mem_doublyStochasticArray ℝ α β)
    (ncard_entrySupport_minSupportDSA ℝ α β)

/-- **Existence of minimal-support doubly stochastic arrays**: for any finite types `α, β` and any
characteristic-zero ordered semiring `R`, there exists `A ∈ Matrix.doublyStochasticArray R α β`
with support cardinality
`Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β)`. -/
theorem exists_mem_doublyStochasticArray_ncard_entrySupport_eq
    (R α β : Type*) [Fintype α] [Fintype β]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] [CharZero R] :
    ∃ A ∈ doublyStochasticArray R α β,
      A.entrySupport.ncard =
        Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β) :=
  ⟨minSupportDSA R α β, minSupportDSA_mem_doublyStochasticArray R α β,
    ncard_entrySupport_minSupportDSA R α β⟩

/-- **Integer/natural existence of minimal-support doubly stochastic arrays**: for any finite types
`α, β`, there exists `A ∈ Matrix.doublyStochasticArray ℕ α β` with support cardinality
`Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β)`. -/
theorem exists_nat_mem_doublyStochasticArray_ncard_entrySupport_eq
    (α β : Type*) [Fintype α] [Fintype β] :
    ∃ A ∈ doublyStochasticArray ℕ α β,
      A.entrySupport.ncard =
        Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β) :=
  exists_mem_doublyStochasticArray_ncard_entrySupport_eq ℕ α β

/-- The exact least value of `A.entrySupport.ncard` over `A ∈ Matrix.doublyStochasticArray R α β`
is `Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β)`. -/
theorem isLeast_ncard_entrySupport_doublyStochasticArray
    (R α β : Type*) [Fintype α] [Fintype β]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] [CharZero R] :
    IsLeast {n : ℕ | ∃ A ∈ doublyStochasticArray R α β, A.entrySupport.ncard = n}
      (Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β)) := by
  refine ⟨exists_mem_doublyStochasticArray_ncard_entrySupport_eq R α β, ?_⟩
  rintro n ⟨A, hA, rfl⟩
  exact card_add_card_sub_gcd_le_ncard_entrySupport
    (sum_col_of_mem_doublyStochasticArray hA) (sum_row_of_mem_doublyStochasticArray hA)

/-- Exact `sInf` attainment for the minimal entry support cardinality of
`Matrix.doublyStochasticArray R α β`. -/
theorem sInf_ncard_entrySupport_doublyStochasticArray_eq
    (R α β : Type*) [Fintype α] [Fintype β]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] [CharZero R] :
    sInf {n : ℕ | ∃ A ∈ doublyStochasticArray R α β, A.entrySupport.ncard = n} =
      Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β) :=
  (isLeast_ncard_entrySupport_doublyStochasticArray R α β).csInf_eq

end MinSupport

/-! ### Concrete minimal-support and separation witnesses -/

section Witnesses

/-- Concrete coprime minimal-support witness on `Fin 3 × Fin 5`: `Matrix.minSupportCoprimeDSA`
is doubly stochastic over `ℕ` and extremal over `ℝ`, attaining the sharp support size
`3 + 5 - 1 = 7`. -/
theorem fin35Minimal_witness :
    minSupportCoprimeDSA ℕ 3 5 ∈ doublyStochasticArray ℕ (Fin 3) (Fin 5) ∧
      (minSupportCoprimeDSA ℕ 3 5).entrySupport.ncard = 7 ∧
      minSupportCoprimeDSA ℝ 3 5 ∈ (doublyStochasticArray ℝ (Fin 3) (Fin 5)).extremePoints ℝ ∧
      (minSupportCoprimeDSA ℝ 3 5).entrySupport.ncard = 7 := by
  have hcop : Nat.Coprime 3 5 := by decide
  refine ⟨minSupportCoprimeDSA_mem_doublyStochasticArray ℕ 3 5, ?_,
    minSupportCoprimeDSA_mem_extremePoints 3 5, ?_⟩ <;>
    simpa using ncard_entrySupport_minSupportCoprimeDSA _ hcop

/-- Concrete non-coprime minimal-support and impossibility witness on `Fin 4 × Fin 6` (`gcd = 2`):
`Matrix.minSupportCoprimeDSA` attains the sharp support size `4 + 6 - 2 = 8` as a `ℕ`-valued
doubly stochastic array and as an extreme point over `ℝ`, and no doubly stochastic array in
`Matrix.doublyStochasticArray ℝ (Fin 4) (Fin 6)` has fewer than `8` nonzero entries. -/
theorem fin46Minimal_witness :
    minSupportCoprimeDSA ℕ 4 6 ∈ doublyStochasticArray ℕ (Fin 4) (Fin 6) ∧
      (minSupportCoprimeDSA ℕ 4 6).entrySupport.ncard = 8 ∧
      minSupportCoprimeDSA ℝ 4 6 ∈ (doublyStochasticArray ℝ (Fin 4) (Fin 6)).extremePoints ℝ ∧
      (minSupportCoprimeDSA ℝ 4 6).entrySupport.ncard = 8 ∧
      ∀ B ∈ doublyStochasticArray ℝ (Fin 4) (Fin 6), 8 ≤ B.entrySupport.ncard := by
  have h8 : 4 + 6 - Nat.gcd 4 6 = 8 := by decide
  refine ⟨minSupportCoprimeDSA_mem_doublyStochasticArray ℕ 4 6, ?_,
    minSupportCoprimeDSA_mem_extremePoints 4 6, ?_, fun B hB ↦ ?_⟩
  · simpa [h8] using ncard_entrySupport_minSupportCoprimeDSA_eq ℕ 4 6
  · simpa [h8] using ncard_entrySupport_minSupportCoprimeDSA_eq ℝ 4 6
  · have hlb := card_add_card_sub_gcd_le_ncard_entrySupport
      (sum_col_of_mem_doublyStochasticArray hB) (sum_row_of_mem_doublyStochasticArray hB)
    simpa [h8] using hlb

/-- Explicit `4 × 6` doubly stochastic array whose support is a spanning tree on `4 + 6 = 10`
vertices (`9` nonzero entries), separating extremality from minimum-cardinality support (`8`). -/
def fin46ExtremalNine : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 4 | 0, 3 => 2
    | 1, 1 => 4 | 1, 4 => 2
    | 2, 2 => 4 | 2, 5 => 2
    | 3, 3 => 2 | 3, 4 => 2 | 3, 5 => 2
    | _, _ => 0

private lemma fin46ExtremalNine_col_lt_three {j : Fin 6} (hj : j.val < 3) {i : Fin 4}
    (h : fin46ExtremalNine i j ≠ 0) : i.val = j.val := by
  fin_cases i <;> fin_cases j <;> dsimp only at * <;>
    (try omega) <;> norm_num [fin46ExtremalNine] at h

private lemma fin46ExtremalNine_row_ne_three {i : Fin 4} (hi : i ≠ 3) {j : Fin 6} (hj : 3 ≤ j.val)
    (h : fin46ExtremalNine i j ≠ 0) : j.val = i.val + 3 := by
  fin_cases i <;> fin_cases j <;> dsimp only at * <;>
    (try exact absurd rfl hi) <;> (try omega) <;>
    norm_num [fin46ExtremalNine] at h

/-- `Matrix.fin46ExtremalNine` is an extreme point of
`Matrix.doublyStochasticArray ℝ (Fin 4) (Fin 6)` with support cardinality `9 > 8`. -/
theorem fin46ExtremalNine_witness :
    fin46ExtremalNine ∈ (doublyStochasticArray ℝ (Fin 4) (Fin 6)).extremePoints ℝ ∧
      fin46ExtremalNine.entrySupport.ncard = 9 := by
  have hmem : fin46ExtremalNine ∈ doublyStochasticArray ℝ (Fin 4) (Fin 6) := by
    rw [mem_doublyStochasticArray_iff]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [fin46ExtremalNine]
    · fin_cases j <;> simp [Fin.sum_univ_four, fin46ExtremalNine] <;> norm_num
    · fin_cases i <;> simp [Fin.sum_univ_six, fin46ExtremalNine] <;> norm_num
  have hS : fin46ExtremalNine.entrySupport =
      ({(0, 0), (0, 3), (1, 1), (1, 4), (2, 2), (2, 5), (3, 3), (3, 4), (3, 5)} :
        Set (Fin 4 × Fin 6)) := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [mem_entrySupport, fin46ExtremalNine]
  have hcard : fin46ExtremalNine.entrySupport.ncard = 9 := by
    rw [hS]
    simp [Set.ncard_insert_of_notMem]
  have hacyc : fin46ExtremalNine.supportGraph.IsAcyclic := by
    rw [supportGraph_eq_bipartiteOfRel, SimpleGraph.isAcyclic_bipartiteOfRel_iff_no_cycle]
    rintro ⟨s, hs, rows, cols, hrows, hcols, hr⟩
    have hne_s : NeZero s := ⟨by omega⟩
    have hone : (⟨1, by omega⟩ : Fin s) = 1 := by ext; simp [Nat.mod_eq_of_lt (by omega : 1 < s)]
    have hcol_ge : ∀ k : Fin s, 3 ≤ (cols k).val := by
      intro k
      by_contra hlt
      have h1' := fin46ExtremalNine_col_lt_three (by omega : (cols k).val < 3) (hr k).1
      have h2' := fin46ExtremalNine_col_lt_three (by omega : (cols k).val < 3)
        (by simpa [hone] using (hr k).2)
      have hk : rows k = rows (k + 1) := Fin.ext (h1'.trans h2'.symm)
      have h1 : (1 : Fin s) = 0 := add_eq_left.mp (hrows hk).symm
      have hv : (1 : ℕ) % s = 0 := by simpa using congrArg Fin.val h1
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hrow_eq3 : ∀ k : Fin s, rows k = 3 := by
      intro k
      by_contra hne3
      have h1 : (cols k).val = (rows k).val + 3 :=
        fin46ExtremalNine_row_ne_three hne3 (hcol_ge k) (hr k).1
      have hk2 : fin46ExtremalNine (rows k) (cols (k - 1)) ≠ 0 := by
        simpa [hone, sub_add_cancel] using (hr (k - 1)).2
      have h2 : (cols (k - 1)).val = (rows k).val + 3 :=
        fin46ExtremalNine_row_ne_three hne3 (hcol_ge (k - 1)) hk2
      have hceq : cols k = cols (k - 1) := Fin.ext (h1.trans h2.symm)
      have h1eq : (1 : Fin s) = 0 := sub_eq_self.mp (hcols hceq).symm
      have hv : (1 : ℕ) % s = 0 := by simpa using congrArg Fin.val h1eq
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have h01 : (0 : Fin s) = 1 := hrows ((hrow_eq3 0).trans (hrow_eq3 1).symm)
    have hv : 0 = (1 : ℕ) % s := by simpa using congrArg Fin.val h01
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  refine ⟨(mem_extremePoints_doublyStochasticArray_iff_isAcyclic).mpr ⟨hmem, hacyc⟩, hcard⟩

/-- All-ones `3 × 5` matrix, serving as a negative extremality witness in
`Matrix.doublyStochasticArray ℝ (Fin 3) (Fin 5)`. -/
def fin35AllOnes : Matrix (Fin 3) (Fin 5) ℝ := Matrix.of fun _ _ ↦ 1

/-- Negative extremality witness on `Fin 3 × Fin 5`: `Matrix.fin35AllOnes` lies in
`Matrix.doublyStochasticArray ℝ (Fin 3) (Fin 5)` with `15 ≠ 7` nonzero entries and is neither
acyclic nor an extreme point. -/
theorem fin35AllOnes_not_mem_extremePoints :
    fin35AllOnes ∈ doublyStochasticArray ℝ (Fin 3) (Fin 5) ∧
      fin35AllOnes.entrySupport.ncard = 15 ∧
      ¬ fin35AllOnes.supportGraph.IsAcyclic ∧
      fin35AllOnes ∉ (doublyStochasticArray ℝ (Fin 3) (Fin 5)).extremePoints ℝ := by
  have hmem : fin35AllOnes ∈ doublyStochasticArray ℝ (Fin 3) (Fin 5) := by
    rw [mem_doublyStochasticArray_iff]
    refine ⟨fun _ _ ↦ by norm_num [fin35AllOnes], fun j ↦ ?_, fun i ↦ ?_⟩ <;>
      simp [fin35AllOnes]
  have hcard : fin35AllOnes.entrySupport.ncard = 15 := by
    have huniv : fin35AllOnes.entrySupport = Set.univ := by
      ext ⟨i, j⟩
      simp [mem_entrySupport, fin35AllOnes]
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  have hnot_acyc : ¬ fin35AllOnes.supportGraph.IsAcyclic := by
    rw [supportGraph_eq_bipartiteOfRel, SimpleGraph.isAcyclic_bipartiteOfRel_iff_no_cycle]
    push Not
    refine ⟨2, le_rfl, fun k ↦ ⟨k.val, by omega⟩, fun k ↦ ⟨k.val, by omega⟩, ?_, ?_, fun k ↦ ?_⟩
    · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · fin_cases k <;> simp [fin35AllOnes]
  refine ⟨hmem, hcard, hnot_acyc, fun hextr ↦ ?_⟩
  exact hnot_acyc (mem_extremePoints_doublyStochasticArray_iff_isAcyclic.mp hextr).2

end Witnesses

end Matrix
