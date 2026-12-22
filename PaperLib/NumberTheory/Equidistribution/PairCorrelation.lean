module

public import PaperLib.NumberTheory.Equidistribution.Basic

/-!
# Pair Correlation Modulo One and the Metric Poissonian Property

This module develops the foundational combinatorial and measure-theoretic API for pair correlation
modulo one and the metric Poissonian property of real sequences `a : ℕ → ℝ`:

- Ordered off-diagonal pair-correlation index sets `Real.pairCorrelationPairs` on
  `{1, …, N} × {1, …, N}` with nearest-integer spacing threshold `Real.distInt (a n - a m) ≤ s / N`,
  together with membership characterizations, swap invariance, degenerate cases, negation,
  translation, integer-perturbation, and fractional-part invariance, and window-threshold subset
  and cardinality monotonicity (`Real.card_pairCorrelationPairs_mono`).
- Normalized pair-correlation statistics `Real.pairCorrelationCount` (`N⁻¹ · card`), nonnegativity,
  scale monotonicity (`Real.pairCorrelationCount_mono`), unnormalized window-threshold monotonicity
  (`Real.mul_pairCorrelationCount_mono`), and invariance under negation, translation, integer
  shifts, and dilation reflection (`Real.pairCorrelationCount_dilate_neg`).
- Poissonian pair correlation (`Real.HasPoissonianPairCorrelation`), invariance equivalences, and
  the countable positive rational scale reduction (`Real.hasPoissonianPairCorrelation_iff_rat_pos`).
- The metric Poissonian property (`Real.IsMetricPoissonian`) with respect to Lebesgue measure on
  `ℝ`, negation invariance, and reduction to Lebesgue a.e. convergence on all compact positive
  intervals `[a₀, b₀] ⊂ (0, ∞)` (`Real.isMetricPoissonian_of_ae_Icc`).

## Main declarations

- `Real.pairCorrelationPairs`, `Real.card_pairCorrelationPairs_mono`: ordered pair-correlation
  index set and threshold cardinality monotonicity.
- `Real.pairCorrelationCount`, `Real.pairCorrelationCount_mono`,
  `Real.mul_pairCorrelationCount_mono`, `Real.pairCorrelationCount_dilate_neg`: normalized
  pair-correlation statistic, monotonicity, and dilation symmetry.
- `Real.HasPoissonianPairCorrelation`, `Real.hasPoissonianPairCorrelation_iff_rat_pos`: Poissonian
  pair correlation and equivalence with convergence at positive rational scales `q ∈ ℚ_{> 0}`.
- `Real.IsMetricPoissonian`, `Real.isMetricPoissonian_of_ae_Icc`: metric Poissonian property on `ℝ`
  and compact positive-interval exhaustion criterion.

## References

* Bo Tan, Zhen Zhang, Qing-Long Zhou, *Metric Poissonian Pair Correlation Property Part 1: The
  Case \(n+\log n\)*, arXiv:2610.22836 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-! ### Ordered pair-correlation index sets -/

/-- Ordered off-diagonal index pairs `(m, n) ∈ {1, …, N} × {1, …, N}` (`m ≠ n`) satisfying the
nearest-integer spacing bound `‖a n - a m‖_{ℝ/ℤ} ≤ s / N`. -/
noncomputable def pairCorrelationPairs (a : ℕ → ℝ) (N : ℕ) (s : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
    p.1 ≠ p.2 ∧ distInt (a p.2 - a p.1) ≤ s / (N : ℝ))

/-- Definitional equality for `Real.pairCorrelationPairs`. -/
theorem pairCorrelationPairs_def (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    pairCorrelationPairs a N s =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
        p.1 ≠ p.2 ∧ distInt (a p.2 - a p.1) ≤ s / (N : ℝ)) :=
  rfl

/-- Membership characterization for `Real.pairCorrelationPairs`. -/
@[simp, grind =]
theorem mem_pairCorrelationPairs {a : ℕ → ℝ} {N : ℕ} {s : ℝ} {p : ℕ × ℕ} :
    p ∈ pairCorrelationPairs a N s ↔
      1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ p.1 ≠ p.2 ∧
        distInt (a p.2 - a p.1) ≤ s / (N : ℝ) := by
  simp only [pairCorrelationPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- Reversed-difference membership characterization for `Real.pairCorrelationPairs`, using
`‖a p.1 - a p.2‖ = ‖a p.2 - a p.1‖`. -/
theorem mem_pairCorrelationPairs_iff_sub_rev {a : ℕ → ℝ} {N : ℕ} {s : ℝ} {p : ℕ × ℕ} :
    p ∈ pairCorrelationPairs a N s ↔
      1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ p.1 ≠ p.2 ∧
        distInt (a p.1 - a p.2) ≤ s / (N : ℝ) := by
  rw [mem_pairCorrelationPairs, distInt_sub_comm]

/-- Membership in `Real.pairCorrelationPairs` is invariant under `Prod.swap`. -/
theorem swap_mem_pairCorrelationPairs {a : ℕ → ℝ} {N : ℕ} {s : ℝ} {p : ℕ × ℕ} :
    p.swap ∈ pairCorrelationPairs a N s ↔ p ∈ pairCorrelationPairs a N s := by
  rw [mem_pairCorrelationPairs, mem_pairCorrelationPairs_iff_sub_rev]
  simp only [Prod.fst_swap, Prod.snd_swap, ne_comm]
  tauto

/-- Membership of `(n, m)` and `(m, n)` in `Real.pairCorrelationPairs` are equivalent. -/
theorem mk_swap_mem_pairCorrelationPairs {a : ℕ → ℝ} {N : ℕ} {s : ℝ} {m n : ℕ} :
    (n, m) ∈ pairCorrelationPairs a N s ↔ (m, n) ∈ pairCorrelationPairs a N s :=
  swap_mem_pairCorrelationPairs (p := (m, n))

/-- Mapping `Prod.swap` preserves `Real.pairCorrelationPairs`. -/
@[simp]
theorem map_swap_pairCorrelationPairs (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    (pairCorrelationPairs a N s).map ⟨Prod.swap, Prod.swap_injective⟩ =
      pairCorrelationPairs a N s := by
  ext ⟨m, n⟩
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun h ↦ ⟨(n, m), mk_swap_mem_pairCorrelationPairs.mpr h, rfl⟩⟩
  rintro ⟨⟨u, v⟩, huv, hswap⟩
  cases hswap
  exact mk_swap_mem_pairCorrelationPairs.mp huv

/-- Imaging under `Prod.swap` preserves `Real.pairCorrelationPairs`. -/
@[simp]
theorem image_swap_pairCorrelationPairs (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    (pairCorrelationPairs a N s).image Prod.swap = pairCorrelationPairs a N s := by
  ext ⟨m, n⟩
  simp only [Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨(n, m), mk_swap_mem_pairCorrelationPairs.mpr h, rfl⟩⟩
  rintro ⟨⟨u, v⟩, huv, hswap⟩
  cases hswap
  exact mk_swap_mem_pairCorrelationPairs.mp huv

/-- At window length `N = 0`, `Real.pairCorrelationPairs` is empty. -/
@[simp, grind =]
theorem pairCorrelationPairs_zero_left (a : ℕ → ℝ) (s : ℝ) :
    pairCorrelationPairs a 0 s = ∅ := by
  ext ⟨m, n⟩
  simp only [mem_pairCorrelationPairs, Finset.notMem_empty, iff_false]
  omega

/-- At window length `N = 1`, `Real.pairCorrelationPairs` is empty since no off-diagonal pair
exists in `{1} × {1}`. -/
@[simp, grind =]
theorem pairCorrelationPairs_one_left (a : ℕ → ℝ) (s : ℝ) :
    pairCorrelationPairs a 1 s = ∅ := by
  ext ⟨m, n⟩
  simp only [mem_pairCorrelationPairs, Finset.notMem_empty, iff_false]
  omega

/-- For strictly negative scale `s < 0`, `Real.pairCorrelationPairs` is empty for every `N`. -/
theorem pairCorrelationPairs_eq_empty_of_neg (a : ℕ → ℝ) (N : ℕ) {s : ℝ} (hs : s < 0) :
    pairCorrelationPairs a N s = ∅ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact pairCorrelationPairs_zero_left a s
  · ext p
    simp only [mem_pairCorrelationPairs, Finset.notMem_empty, iff_false]
    rintro ⟨-, -, -, -, -, hdist⟩
    have hneg : s / (N : ℝ) < 0 := div_neg_of_neg_of_pos hs (Nat.cast_pos.mpr hN)
    linarith [distInt_nonneg (a p.2 - a p.1)]

/-- Negating a sequence preserves `Real.pairCorrelationPairs`. -/
@[simp]
theorem pairCorrelationPairs_neg (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    pairCorrelationPairs (fun n ↦ -a n) N s = pairCorrelationPairs a N s := by
  ext p
  simp only [mem_pairCorrelationPairs, show -a p.2 - -a p.1 = -(a p.2 - a p.1) by ring,
    distInt_neg]

/-- Translating a sequence by a constant `c : ℝ` preserves `Real.pairCorrelationPairs`. -/
@[simp]
theorem pairCorrelationPairs_add_const (a : ℕ → ℝ) (c : ℝ) (N : ℕ) (s : ℝ) :
    pairCorrelationPairs (fun n ↦ a n + c) N s = pairCorrelationPairs a N s := by
  ext p
  simp only [mem_pairCorrelationPairs, add_sub_add_right_eq_sub]

/-- Perturbing a sequence by an integer sequence `z : ℕ → ℤ` preserves
`Real.pairCorrelationPairs`. -/
theorem pairCorrelationPairs_add_int (a : ℕ → ℝ) (z : ℕ → ℤ) (N : ℕ) (s : ℝ) :
    pairCorrelationPairs (fun n ↦ a n + z n) N s = pairCorrelationPairs a N s := by
  ext p
  simp only [mem_pairCorrelationPairs,
    show a p.2 + (z p.2 : ℝ) - (a p.1 + (z p.1 : ℝ)) =
      (a p.2 - a p.1) + ((z p.2 - z p.1 : ℤ) : ℝ) by push_cast; ring,
    distInt_add_intCast]

/-- Negating a real dilation multiplier preserves `Real.pairCorrelationPairs`. -/
theorem pairCorrelationPairs_dilate_neg (a : ℕ → ℝ) (α : ℝ) (N : ℕ) (s : ℝ) :
    pairCorrelationPairs (fun n ↦ (-α) * a n) N s =
      pairCorrelationPairs (fun n ↦ α * a n) N s := by
  simpa only [neg_mul] using pairCorrelationPairs_neg (fun n ↦ α * a n) N s

/-- Replacing each term by its fractional part preserves `Real.pairCorrelationPairs`. -/
@[simp]
theorem pairCorrelationPairs_fract (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    pairCorrelationPairs (fun n ↦ Int.fract (a n)) N s = pairCorrelationPairs a N s := by
  have heq : (fun n ↦ Int.fract (a n)) = fun n ↦ a n + ((-⌊a n⌋ : ℤ) : ℝ) := by
    funext n
    simp [Int.fract, sub_eq_add_neg]
  rw [heq, pairCorrelationPairs_add_int]

/-- Monotonicity of `Real.pairCorrelationPairs` in the scale parameter `s`. -/
theorem pairCorrelationPairs_mono (a : ℕ → ℝ) (N : ℕ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    pairCorrelationPairs a N s₁ ⊆ pairCorrelationPairs a N s₂ := by
  intro p hp
  rw [mem_pairCorrelationPairs] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.trans ?_⟩
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg N)

private lemma pairCorrelationPairs_subset_aux (a : ℕ → ℝ) {N₁ N₂ : ℕ} {s₁ s₂ : ℝ}
    (hN : N₁ ≤ N₂) (hs : s₁ / (N₁ : ℝ) ≤ s₂ / (N₂ : ℝ)) :
    pairCorrelationPairs a N₁ s₁ ⊆ pairCorrelationPairs a N₂ s₂ := by
  intro p hp
  rw [mem_pairCorrelationPairs] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans hN, hp.2.2.1, hp.2.2.2.1.trans hN, hp.2.2.2.2.1,
    hp.2.2.2.2.2.trans hs⟩

/-- Cross-multiplied window-threshold inclusion for `Real.pairCorrelationPairs`: if
`1 ≤ N₁ ≤ N₂` and `s₁ * N₂ ≤ s₂ * N₁`, then
`pairCorrelationPairs a N₁ s₁ ⊆ pairCorrelationPairs a N₂ s₂`. -/
theorem pairCorrelationPairs_subset_of_mul_le (a : ℕ → ℝ) {N₁ N₂ : ℕ} {s₁ s₂ : ℝ}
    (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) (hs : s₁ * (N₂ : ℝ) ≤ s₂ * (N₁ : ℝ)) :
    pairCorrelationPairs a N₁ s₁ ⊆ pairCorrelationPairs a N₂ s₂ := by
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr (hN₁.trans hN)
  exact pairCorrelationPairs_subset_aux a hN ((div_le_div_iff₀ hN₁_pos hN₂_pos).mpr hs)

/-- Window-threshold cardinality monotonicity for `Real.pairCorrelationPairs`: if `1 ≤ N₁`,
`N₁ ≤ N₂`, and `s₁ / N₁ ≤ s₂ / N₂`, then
`(pairCorrelationPairs a N₁ s₁).card ≤ (pairCorrelationPairs a N₂ s₂).card`. -/
theorem card_pairCorrelationPairs_mono (a : ℕ → ℝ) {N₁ N₂ : ℕ} {s₁ s₂ : ℝ}
    (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) (hs : s₁ / (N₁ : ℝ) ≤ s₂ / (N₂ : ℝ)) :
    (pairCorrelationPairs a N₁ s₁).card ≤ (pairCorrelationPairs a N₂ s₂).card := by
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr (hN₁.trans hN)
  exact Finset.card_le_card
    (pairCorrelationPairs_subset_of_mul_le a hN₁ hN ((div_le_div_iff₀ hN₁_pos hN₂_pos).mp hs))

/-- The number of ordered pair-correlation pairs in `{1, …, N}²` is at most `N * (N - 1)`. -/
theorem card_pairCorrelationPairs_le (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    (pairCorrelationPairs a N s).card ≤ N * (N - 1) := by
  have hsub : pairCorrelationPairs a N s ⊆ (Finset.Icc 1 N).offDiag := by
    intro p hp
    rw [mem_pairCorrelationPairs] at hp
    rw [Finset.mem_offDiag, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩, hp.2.2.2.2.1⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.offDiag_card, Nat.card_Icc, Nat.add_sub_cancel, Nat.mul_sub_left_distrib, Nat.mul_one]

/-! ### Normalized pair-correlation statistic -/

/-- Normalized pair-correlation statistic `R_N(s; a) = N⁻¹ · card (pairCorrelationPairs a N s)`. -/
noncomputable def pairCorrelationCount (a : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ((pairCorrelationPairs a N s).card : ℝ) / (N : ℝ)

/-- Definitional equality for `Real.pairCorrelationCount`. -/
theorem pairCorrelationCount_def (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    pairCorrelationCount a N s = ((pairCorrelationPairs a N s).card : ℝ) / (N : ℝ) :=
  rfl

/-- At window length `N = 0`, `Real.pairCorrelationCount` vanishes. -/
@[simp, grind =]
theorem pairCorrelationCount_zero_left (a : ℕ → ℝ) (s : ℝ) :
    pairCorrelationCount a 0 s = 0 := by
  simp [pairCorrelationCount_def]

/-- At window length `N = 1`, `Real.pairCorrelationCount` vanishes. -/
@[simp, grind =]
theorem pairCorrelationCount_one_left (a : ℕ → ℝ) (s : ℝ) :
    pairCorrelationCount a 1 s = 0 := by
  simp [pairCorrelationCount_def]

/-- For strictly negative scale `s < 0`, `Real.pairCorrelationCount` vanishes. -/
theorem pairCorrelationCount_eq_zero_of_neg (a : ℕ → ℝ) (N : ℕ) {s : ℝ} (hs : s < 0) :
    pairCorrelationCount a N s = 0 := by
  rw [pairCorrelationCount_def, pairCorrelationPairs_eq_empty_of_neg a N hs, Finset.card_empty,
    Nat.cast_zero, zero_div]

/-- The normalized pair-correlation statistic is nonnegative. -/
theorem pairCorrelationCount_nonneg (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    0 ≤ pairCorrelationCount a N s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For `1 ≤ N`, `(N : ℝ) * pairCorrelationCount a N s` recovers the unnormalized pair count. -/
theorem mul_pairCorrelationCount (a : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    (N : ℝ) * pairCorrelationCount a N s = ((pairCorrelationPairs a N s).card : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pairCorrelationCount_def, mul_div_cancel₀ _ hN0]

/-- Monotonicity of `Real.pairCorrelationCount` in the scale parameter `s`. -/
theorem pairCorrelationCount_mono (a : ℕ → ℝ) (N : ℕ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    pairCorrelationCount a N s₁ ≤ pairCorrelationCount a N s₂ := by
  rw [pairCorrelationCount_def, pairCorrelationCount_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (pairCorrelationPairs_mono a N hs)))
    (Nat.cast_nonneg N)

/-- `s ↦ pairCorrelationCount a N s` is monotone on `ℝ`. -/
theorem monotone_pairCorrelationCount (a : ℕ → ℝ) (N : ℕ) :
    Monotone (pairCorrelationCount a N) :=
  fun _ _ hs ↦ pairCorrelationCount_mono a N hs

/-- Unnormalized window-threshold monotonicity: if `1 ≤ N₁`, `N₁ ≤ N₂`, and `s₁ / N₁ ≤ s₂ / N₂`,
then `(N₁ : ℝ) * pairCorrelationCount a N₁ s₁ ≤ (N₂ : ℝ) * pairCorrelationCount a N₂ s₂`. -/
theorem mul_pairCorrelationCount_mono (a : ℕ → ℝ) {N₁ N₂ : ℕ} {s₁ s₂ : ℝ}
    (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) (hs : s₁ / (N₁ : ℝ) ≤ s₂ / (N₂ : ℝ)) :
    (N₁ : ℝ) * pairCorrelationCount a N₁ s₁ ≤ (N₂ : ℝ) * pairCorrelationCount a N₂ s₂ := by
  rw [mul_pairCorrelationCount a hN₁, mul_pairCorrelationCount a (hN₁.trans hN)]
  exact Nat.cast_le.mpr (card_pairCorrelationPairs_mono a hN₁ hN hs)

/-- Negating a sequence preserves `Real.pairCorrelationCount`. -/
@[simp]
theorem pairCorrelationCount_neg (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    pairCorrelationCount (fun n ↦ -a n) N s = pairCorrelationCount a N s := by
  simp [pairCorrelationCount_def]

/-- Translating a sequence by a constant `c : ℝ` preserves `Real.pairCorrelationCount`. -/
@[simp]
theorem pairCorrelationCount_add_const (a : ℕ → ℝ) (c : ℝ) (N : ℕ) (s : ℝ) :
    pairCorrelationCount (fun n ↦ a n + c) N s = pairCorrelationCount a N s := by
  simp [pairCorrelationCount_def]

/-- Perturbing a sequence by an integer sequence `z : ℕ → ℤ` preserves
`Real.pairCorrelationCount`. -/
theorem pairCorrelationCount_add_int (a : ℕ → ℝ) (z : ℕ → ℤ) (N : ℕ) (s : ℝ) :
    pairCorrelationCount (fun n ↦ a n + z n) N s = pairCorrelationCount a N s := by
  rw [pairCorrelationCount_def, pairCorrelationPairs_add_int, pairCorrelationCount_def]

/-- Dilation reflection symmetry `R_N(s; (-α) a) = R_N(s; α a)`. -/
theorem pairCorrelationCount_dilate_neg (a : ℕ → ℝ) (α : ℝ) (N : ℕ) (s : ℝ) :
    pairCorrelationCount (fun n ↦ (-α) * a n) N s =
      pairCorrelationCount (fun n ↦ α * a n) N s := by
  rw [pairCorrelationCount_def, pairCorrelationPairs_dilate_neg, pairCorrelationCount_def]

/-- Replacing each term by its fractional part preserves `Real.pairCorrelationCount`. -/
@[simp]
theorem pairCorrelationCount_fract (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    pairCorrelationCount (fun n ↦ Int.fract (a n)) N s = pairCorrelationCount a N s := by
  simp [pairCorrelationCount_def]

/-! ### Poissonian pair correlation and positive rational scale reduction -/

/-- A sequence `a : ℕ → ℝ` has Poissonian pair correlation if `pairCorrelationCount a N s → 2 * s`
as `N → ∞` for every nonnegative scale `s ≥ 0`. -/
def HasPoissonianPairCorrelation (a : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    Filter.Tendsto (fun N : ℕ ↦ pairCorrelationCount a N s) Filter.atTop (nhds (2 * s))

/-- Definitional equality for `Real.HasPoissonianPairCorrelation`. -/
theorem hasPoissonianPairCorrelation_def (a : ℕ → ℝ) :
    HasPoissonianPairCorrelation a =
      (∀ s : ℝ, 0 ≤ s →
        Filter.Tendsto (fun N : ℕ ↦ pairCorrelationCount a N s) Filter.atTop (nhds (2 * s))) :=
  rfl

/-- Unfolding equivalence for `Real.HasPoissonianPairCorrelation`. -/
@[simp, grind =]
theorem hasPoissonianPairCorrelation_iff (a : ℕ → ℝ) :
    HasPoissonianPairCorrelation a ↔
      ∀ s : ℝ, 0 ≤ s →
        Filter.Tendsto (fun N : ℕ ↦ pairCorrelationCount a N s) Filter.atTop (nhds (2 * s)) :=
  Iff.rfl

/-- Negating a sequence preserves Poissonian pair correlation. -/
theorem HasPoissonianPairCorrelation.neg {a : ℕ → ℝ} (ha : HasPoissonianPairCorrelation a) :
    HasPoissonianPairCorrelation (fun n ↦ -a n) := by
  intro s hs
  simpa only [pairCorrelationCount_neg] using ha s hs

/-- Poissonian pair correlation is invariant under pointwise negation. -/
theorem hasPoissonianPairCorrelation_neg_iff (a : ℕ → ℝ) :
    HasPoissonianPairCorrelation (fun n ↦ -a n) ↔ HasPoissonianPairCorrelation a :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Translating a sequence by `c : ℝ` preserves Poissonian pair correlation. -/
theorem HasPoissonianPairCorrelation.add_const {a : ℕ → ℝ} (ha : HasPoissonianPairCorrelation a)
    (c : ℝ) : HasPoissonianPairCorrelation (fun n ↦ a n + c) := by
  intro s hs
  simpa only [pairCorrelationCount_add_const] using ha s hs

/-- Poissonian pair correlation is invariant under adding a constant `c : ℝ`. -/
theorem hasPoissonianPairCorrelation_add_const_iff (a : ℕ → ℝ) (c : ℝ) :
    HasPoissonianPairCorrelation (fun n ↦ a n + c) ↔ HasPoissonianPairCorrelation a :=
  ⟨fun h ↦ by simpa only [add_neg_cancel_right] using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Perturbing a sequence by `z : ℕ → ℤ` preserves Poissonian pair correlation. -/
theorem HasPoissonianPairCorrelation.add_int {a : ℕ → ℝ} (ha : HasPoissonianPairCorrelation a)
    (z : ℕ → ℤ) : HasPoissonianPairCorrelation (fun n ↦ a n + z n) := by
  intro s hs
  simpa only [pairCorrelationCount_add_int] using ha s hs

/-- Poissonian pair correlation is invariant under integer-sequence perturbations `z : ℕ → ℤ`. -/
theorem hasPoissonianPairCorrelation_add_int_iff (a : ℕ → ℝ) (z : ℕ → ℤ) :
    HasPoissonianPairCorrelation (fun n ↦ a n + z n) ↔ HasPoissonianPairCorrelation a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_int z⟩
  simpa only [Int.cast_neg, add_neg_cancel_right] using h.add_int (fun n ↦ -z n)

/-- Dilation reflection equivalence for `Real.HasPoissonianPairCorrelation`. -/
theorem hasPoissonianPairCorrelation_dilate_neg_iff (a : ℕ → ℝ) (α : ℝ) :
    HasPoissonianPairCorrelation (fun n ↦ (-α) * a n) ↔
      HasPoissonianPairCorrelation (fun n ↦ α * a n) := by
  simp_rw [neg_mul]
  exact hasPoissonianPairCorrelation_neg_iff (fun n ↦ α * a n)

/-- Replacing each term by its fractional part preserves Poissonian pair correlation. -/
theorem hasPoissonianPairCorrelation_fract_iff (a : ℕ → ℝ) :
    HasPoissonianPairCorrelation (fun n ↦ Int.fract (a n)) ↔ HasPoissonianPairCorrelation a := by
  simp only [hasPoissonianPairCorrelation_iff, pairCorrelationCount_fract]

/-- Countable positive rational scale characterization: `a` has Poissonian pair correlation if and
only if `pairCorrelationCount a N q → 2 * q` for every strictly positive rational `q > 0`. -/
theorem hasPoissonianPairCorrelation_iff_rat_pos (a : ℕ → ℝ) :
    HasPoissonianPairCorrelation a ↔
      ∀ q : ℚ, 0 < q →
        Filter.Tendsto (fun N : ℕ ↦ pairCorrelationCount a N (q : ℝ))
          Filter.atTop (nhds (2 * (q : ℝ))) := by
  refine ⟨fun ha q hq ↦ ha (q : ℝ) (Rat.cast_nonneg.mpr hq.le), fun hrat s hs ↦ ?_⟩
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge b 0 with hb0 | hb0
    · exact Filter.Eventually.of_forall fun N ↦ hb0.trans_le (pairCorrelationCount_nonneg a N s)
    · obtain ⟨q, hbq, hqs⟩ := exists_rat_btwn (show b / 2 < s by linarith)
      have hq_pos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt (by positivity) hbq)
      have hlim := (tendsto_order.mp (hrat q hq_pos)).1 b (by linarith)
      exact hlim.mono fun N hN ↦ hN.trans_le (pairCorrelationCount_mono a N hqs.le)
  · obtain ⟨q, hsq, hqb⟩ := exists_rat_btwn (show s < b / 2 by linarith)
    have hq_pos : 0 < q := Rat.cast_pos.mp (lt_of_le_of_lt hs hsq)
    have hlim := (tendsto_order.mp (hrat q hq_pos)).2 b (by linarith)
    exact hlim.mono fun N hN ↦ (pairCorrelationCount_mono a N hsq.le).trans_lt hN

/-! ### Metric Poissonian property and compact positive-interval exhaustion -/

/-- A sequence `a : ℕ → ℝ` is metric Poissonian if the dilated sequence `n ↦ α * a n` has
Poissonian pair correlation for Lebesgue almost every `α : ℝ`. -/
def IsMetricPoissonian (a : ℕ → ℝ) : Prop :=
  ∀ᵐ α : ℝ ∂MeasureTheory.volume, HasPoissonianPairCorrelation (fun n ↦ α * a n)

/-- Definitional equality for `Real.IsMetricPoissonian`. -/
theorem isMetricPoissonian_def (a : ℕ → ℝ) :
    IsMetricPoissonian a =
      (∀ᵐ α : ℝ ∂MeasureTheory.volume, HasPoissonianPairCorrelation (fun n ↦ α * a n)) :=
  rfl

/-- Unfolding equivalence for `Real.IsMetricPoissonian`. -/
@[simp, grind =]
theorem isMetricPoissonian_iff (a : ℕ → ℝ) :
    IsMetricPoissonian a ↔
      ∀ᵐ α : ℝ ∂MeasureTheory.volume, HasPoissonianPairCorrelation (fun n ↦ α * a n) :=
  Iff.rfl

/-- Pointwise negation preserves the metric Poissonian property. -/
theorem IsMetricPoissonian.neg {a : ℕ → ℝ} (ha : IsMetricPoissonian a) :
    IsMetricPoissonian (fun n ↦ -a n) := by
  refine ha.mono fun α hα ↦ ?_
  simpa only [mul_neg] using hα.neg

/-- The metric Poissonian property is invariant under pointwise negation. -/
theorem isMetricPoissonian_neg_iff (a : ℕ → ℝ) :
    IsMetricPoissonian (fun n ↦ -a n) ↔ IsMetricPoissonian a :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Translating a sequence by a constant `c : ℝ` preserves the metric Poissonian property. -/
theorem IsMetricPoissonian.add_const {a : ℕ → ℝ} (ha : IsMetricPoissonian a) (c : ℝ) :
    IsMetricPoissonian (fun n ↦ a n + c) := by
  refine ha.mono fun α hα ↦ ?_
  simpa only [mul_add] using hα.add_const (α * c)

/-- The metric Poissonian property is invariant under adding a constant `c : ℝ`. -/
theorem isMetricPoissonian_add_const_iff (a : ℕ → ℝ) (c : ℝ) :
    IsMetricPoissonian (fun n ↦ a n + c) ↔ IsMetricPoissonian a :=
  ⟨fun h ↦ by simpa only [add_neg_cancel_right] using h.add_const (-c), fun h ↦ h.add_const c⟩

/-- Reduction of the metric Poissonian property on `ℝ` to Lebesgue almost-everywhere convergence on
every compact interval `[a₀, b₀] ⊂ (0, ∞)`. -/
theorem isMetricPoissonian_of_ae_Icc {a : ℕ → ℝ}
    (h : ∀ a₀ b₀ : ℝ, 0 < a₀ → a₀ < b₀ →
      ∀ᵐ α : ℝ ∂(MeasureTheory.volume.restrict (Set.Icc a₀ b₀)),
        HasPoissonianPairCorrelation (fun n ↦ α * a n)) :
    IsMetricPoissonian a := by
  have hcov : ∀ᵐ α : ℝ ∂MeasureTheory.volume,
      ∀ k : ℕ, α ∈ Set.Icc (1 / ((k : ℝ) + 2)) ((k : ℝ) + 2) →
        HasPoissonianPairCorrelation (fun n ↦ α * a n) := by
    rw [MeasureTheory.ae_all_iff]
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hk_lt : 1 / ((k : ℝ) + 2) < (k : ℝ) + 2 := by
      have h2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (div_lt_one (by positivity)).mpr h2 |>.trans h2
    exact MeasureTheory.ae_imp_of_ae_restrict (h _ _ hk_pos hk_lt)
  have hpos : ∀ᵐ α : ℝ ∂MeasureTheory.volume,
      0 < α → HasPoissonianPairCorrelation (fun n ↦ α * a n) := by
    refine hcov.mono fun α hα hα_pos ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (max α (1 / α))
    have hk_α : α ≤ (k : ℝ) + 2 := by
      linarith [le_max_left α (1 / α), hk.le]
    have hk_inv : 1 / ((k : ℝ) + 2) ≤ α := by
      have h1 : 1 / α < (k : ℝ) + 2 := by linarith [le_max_right α (1 / α), hk.le]
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hα_pos).mp h1
      linarith
    exact hα k ⟨hk_inv, hk_α⟩
  have hneg_raw : ∀ᵐ α : ℝ ∂MeasureTheory.volume,
      0 < -α → HasPoissonianPairCorrelation (fun n ↦ (-α) * a n) :=
    (MeasureTheory.Measure.measurePreserving_neg
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).quasiMeasurePreserving.ae hpos
  have h0 : ∀ᵐ α : ℝ ∂MeasureTheory.volume, α ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    have heq : {α : ℝ | ¬ α ≠ 0} = {(0 : ℝ)} := by ext α; simp
    rw [heq]
    exact volume_singleton
  filter_upwards [hpos, hneg_raw, h0] with α hα_pos hα_neg hα0
  rcases lt_or_gt_of_ne hα0 with hlt | hgt
  · exact (hasPoissonianPairCorrelation_dilate_neg_iff a α).mp (hα_neg (neg_pos.mpr hlt))
  · exact hα_pos hgt


end Real
