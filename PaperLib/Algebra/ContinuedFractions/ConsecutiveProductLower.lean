module

public import PaperLib.Algebra.ContinuedFractions.ConsecutiveProductCantor

/-!
# Cofinal Cantor-Frostman Lower Bound for Consecutive Partial-Quotient Products

This module proves the cofinal Hausdorff dimension lower bound for continued-fraction limsup sets
of consecutive partial-quotient products (Huang--Wu--Xu, 2020, Theorem 1.7 lower bound): for
every `m ≥ 1`, `B > 1`, and cofinal subset `S ⊆ ℕ`,
$$s(m, \mathbb{N}_{\ge 1}, B) \le
  \dim_H \Bigl\{ x \in [0, 1) \;\Big|\;
    \exists^{\infty} n \in S,\; B^n \le \prod_{i=1}^{m} a_{n+i}(x) \Bigr\},$$
and consequently `ENNReal.ofReal (hwxCritDim m (Ici 1) B) ≤ dimH (consecutiveProdConstSet m B)`
for all `m ≥ 1` and `B ≥ 1`.

Using the cofinal Cantor--Frostman lower bound
`PaperLib.GenContFract.le_dimH_cofinal_consecutiveProdSet_of_lt_hwxCritDim` from
`ConsecutiveProductCantor`, we construct a rapidly growing schedule `(n_k)` inside any cofinal set
`S ⊆ ℕ` for any target exponent `t < s(m, ℕ_{≥ 1}, B)` and let `t ↑ s(m, ℕ_{≥ 1}, B)`.

## Axioms

All declarations rely strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Mumtaz Hussain, Bixuan Li, Nikita Shulga, *Metrical properties of the product of partial
  quotients with geometric mean in continued fractions*, arXiv:2309.00353 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

/-! ### Main Lower-Bound Theorems -/

section MainTheorems

/-- **Cofinal Hausdorff dimension lower bound for consecutive partial-quotient products**
(Huang--Wu--Xu, 2020): for `1 ≤ m`, `1 < B`, and any cofinal `S ⊆ ℕ`,
`hwxCritDim m (Ici 1) B ≤ dimH {x ∈ [0, 1) | ∃ᶠ n, n ∈ S ∧ B^n ≤ ∏_{i=1}^m a_{n+i}(x)}`. -/
theorem le_dimH_consecutiveProdSet_cofinal {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 1 < B)
    {S : Set ℕ} (hS : ∃ᶠ n in atTop, n ∈ S) :
    ENNReal.ofReal (hwxCritDim m (Ici 1) B) ≤
      dimH {x ∈ Ico (0 : ℝ) 1 |
        ∃ᶠ n in atTop, n ∈ S ∧ B ^ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)} := by
  set E := {x ∈ Ico (0 : ℝ) 1 |
    ∃ᶠ n in atTop, n ∈ S ∧ B ^ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)}
  have hcrit_gt := one_half_lt_hwxCritDim hm hB.le; have hcrit_lt := hwxCritDim_lt_one hm hB
  have hbound : ∀ t_dim ∈ Ioo (1 / 2 : ℝ) (hwxCritDim m (Ici 1) B),
      ENNReal.ofReal t_dim ≤ dimH E := fun t_dim ⟨ht_lo, ht_hi⟩ ↦ by
    obtain ⟨M, hM2, hM_lo, hM_hi⟩ := ((eventually_ge_atTop 2).and
      ((tendsto_hwxCritDim_Icc hm hB.le).eventually (Ioo_mem_nhds ht_hi hcrit_lt))).exists
    let s : ℝ := (t_dim + hwxCritDim m (Icc 1 M) B) / 2
    have hs : s = (t_dim + hwxCritDim m (Icc 1 M) B) / 2 := rfl
    let ε : ℝ := s - t_dim; have hε : ε = s - t_dim := rfl
    simpa only [E, ε, sub_sub_cancel] using
      PaperLib.GenContFract.le_dimH_cofinal_consecutiveProdSet_of_lt_hwxCritDim hm hM2 hB
        (s := s) (ε := ε) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hS
  refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).mono_left
    (nhdsWithin_le_nhds (s := Iio (hwxCritDim m (Ici 1) B)))) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hcrit_gt)] with t h1 h2
  exact hbound t ⟨h2, h1⟩

/-- **Lower bound for `consecutiveProdConstSet m B`**: for `1 ≤ m` and `1 ≤ B`,
`ENNReal.ofReal (hwxCritDim m (Ici 1) B) ≤ dimH (consecutiveProdConstSet m B)`. -/
theorem le_dimH_consecutiveProdConstSet {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    ENNReal.ofReal (hwxCritDim m (Ici 1) B) ≤ dimH (consecutiveProdConstSet m B) := by
  have huniv : ∀ B' : ℝ, 1 < B' →
      ENNReal.ofReal (hwxCritDim m (Ici 1) B') ≤
        dimH (consecutiveProdConstSet m B') := fun B' hB' ↦ by
    have h1 := le_dimH_consecutiveProdSet_cofinal hm hB' (S := Set.univ)
      (Frequently.of_forall fun _ ↦ trivial)
    rwa [show {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, n ∈ (Set.univ : Set ℕ) ∧
        B' ^ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)} =
        consecutiveProdConstSet m B' by ext x; simp [mem_consecutiveProdConstSet_iff]] at h1
  rcases eq_or_lt_of_le hB with rfl | hB1
  · rw [hwxCritDim_one hm]
    refine le_of_tendsto
      ((ENNReal.continuous_ofReal.tendsto 1).comp (tendsto_hwxCritDim_nhdsGT_one hm))
      (eventually_nhdsWithin_of_forall fun B' hB' ↦
        (huniv B' hB').trans (dimH_mono (consecutiveProdConstSet_anti zero_le_one hB'.le)))
  · exact huniv B hB1

end MainTheorems

/-! ### Concrete Witnesses -/

section Witnesses

/-- Concrete lower-bound witness at `m = 2, B = 1` and `m = 2, B = 2`. -/
theorem consecutiveProdConstSet_lower_witness :
    1 ≤ dimH (consecutiveProdConstSet 2 1) ∧
      ENNReal.ofReal (hwxCritDim 2 (Ici 1) 2) ≤ dimH (consecutiveProdConstSet 2 2) := by
  refine ⟨?_, le_dimH_consecutiveProdConstSet (by omega) (by norm_num)⟩
  simpa [hwxCritDim_one (by omega : 1 ≤ 2)] using
    le_dimH_consecutiveProdConstSet (m := 2) (by omega) (B := 1) le_rfl

/-- Concrete cofinal witness along even indices at `m = 2, B = 2`. -/
theorem consecutiveProdSet_cofinal_even_witness :
    ENNReal.ofReal (hwxCritDim 2 (Ici 1) 2) ≤
      dimH {x ∈ Ico (0 : ℝ) 1 |
        ∃ᶠ n in atTop, Even n ∧
          (2 : ℝ) ^ n ≤ ∏ i ∈ Finset.Icc 1 2, (cfDigit x (n + i) : ℝ)} := by
  refine le_dimH_consecutiveProdSet_cofinal (by omega) (by norm_num) (S := {n : ℕ | Even n}) ?_
  rw [frequently_atTop]; intro N; exact ⟨2 * N, by omega, ⟨N, by ring⟩⟩

end Witnesses

end GenContFract
