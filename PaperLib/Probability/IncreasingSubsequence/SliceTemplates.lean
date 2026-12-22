module

public import PaperLib.Probability.IncreasingSubsequence.Basic
public import PaperLib.Probability.IncreasingSubsequence.PoissonLIS
public import PaperLib.Probability.IncreasingSubsequence.Variational

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Quantized Slice-Chain Templates for Planar LIS Upper Bounds

Combinatorial and piecewise-linear variational discretization for planar point configurations in
$[0, 1)^2$:

1. **Quantized slice-chain templates** (`ProbabilityTheory.SliceChainTemplate`,
   `ProbabilityTheory.sliceChainTemplateBox`, `ProbabilityTheory.sliceChainBoxDensityBound`,
   `ProbabilityTheory.IsSliceChainTemplate`): finite family of $M \times M$ grid boxes indexed by
   $K$ anti-diagonal slices $x + y \in [2s/K, 2(s+1)/K)$ satisfying slice diameter and inter-slice
   monotonicity bounds.
2. **Upper variational slice-chain reduction** (`ProbabilityTheory.exists_slice_chain_upper_bound`):
   slicing any strict planar chain in $[0, 1)^2$ along $K$ anti-diagonals and rounding endpoints to
   an $M \times M$ grid produces a valid template whose box density upper-bound variational sum
   is at most $K_\rho + \eta / 2$ (via piecewise-linear interpolation and
   `monotonePathVariationalScore_le`), yielding a finite template pigeonhole implication whenever
   $\mathrm{LIS}_{\mathrm{fin}}(S) \ge \sqrt{R}(K_\rho + \eta)$.

## Main declarations

- `ProbabilityTheory.SliceChainTemplate`, `ProbabilityTheory.sliceChainTemplateBox`,
  `ProbabilityTheory.sliceChainTemplateBox_def`, `ProbabilityTheory.mem_sliceChainTemplateBox`,
  `ProbabilityTheory.sliceChainBoxDensityBound`, `ProbabilityTheory.sliceChainBoxDensityBound_def`,
  `ProbabilityTheory.IsSliceChainTemplate`, `ProbabilityTheory.isSliceChainTemplate_def`,
  `ProbabilityTheory.exists_slice_chain_upper_bound`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Quantized box template assigning each anti-diagonal slice `s : Fin K` either `none` or a box
`(ax, bx, ay, by)` on the `M × M` grid. -/
abbrev SliceChainTemplate (K M : ℕ) :=
  Fin K → Option (Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1))

/-- Half-open planar rectangle represented by a quantized template box at grid resolution `M`. -/
noncomputable def sliceChainTemplateBox (M : ℕ)
    (b : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1)) : Set (ℝ × ℝ) :=
  Ico ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M) ×ˢ
    Ico ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M)

lemma sliceChainTemplateBox_def (M : ℕ)
    (b : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1)) :
    sliceChainTemplateBox M b =
      Ico ((b.1.val : ℝ) / M) ((b.2.1.val : ℝ) / M) ×ˢ
        Ico ((b.2.2.1.val : ℝ) / M) ((b.2.2.2.val : ℝ) / M) := by
  rw [sliceChainTemplateBox.eq_def]

@[simp]
theorem mem_sliceChainTemplateBox (M : ℕ)
    (b : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1)) (p : ℝ × ℝ) :
    p ∈ sliceChainTemplateBox M b ↔
      ((b.1.val : ℝ) / M ≤ p.1 ∧ p.1 < (b.2.1.val : ℝ) / M) ∧
        ((b.2.2.1.val : ℝ) / M ≤ p.2 ∧ p.2 < (b.2.2.2.val : ℝ) / M) := by
  rw [sliceChainTemplateBox_def, mem_prod, mem_Ico, mem_Ico]

/-- Lipschitz density upper bound on `sliceChainTemplateBox M b` relative to its bottom-left corner
with Lipschitz constant `L_ρ`. -/
noncomputable def sliceChainBoxDensityBound (ρ : ℝ × ℝ → ℝ) (L_ρ : ℝ≥0) (M : ℕ)
    (b : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1)) : ℝ :=
  ρ ((b.1.val : ℝ) / M, (b.2.2.1.val : ℝ) / M) +
    (L_ρ : ℝ) * (((b.2.1.val - b.1.val : ℕ) : ℝ) / M + ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)

lemma sliceChainBoxDensityBound_def (ρ : ℝ × ℝ → ℝ) (L_ρ : ℝ≥0) (M : ℕ)
    (b : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1)) :
    sliceChainBoxDensityBound ρ L_ρ M b =
      ρ ((b.1.val : ℝ) / M, (b.2.2.1.val : ℝ) / M) +
        (L_ρ : ℝ) * (((b.2.1.val - b.1.val : ℕ) : ℝ) / M +
            ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M) := by
  rw [sliceChainBoxDensityBound.eq_def]

/-- Validity predicate for a quantized slice-chain template `T : SliceChainTemplate K M`:
nonempty active set, non-degenerate bounded-diameter boxes inside `[0, 1]^2`, and monotone
inter-slice ordering up to a single `1/M` rounding overlap. -/
def IsSliceChainTemplate (K M : ℕ) (T : SliceChainTemplate K M) : Prop :=
  (∃ s : Fin K, (T s).isSome) ∧
  (∀ s b, T s = some b →
    b.1.val < b.2.1.val ∧ b.2.2.1.val < b.2.2.2.val ∧ b.2.1.val ≤ M ∧ b.2.2.2.val ≤ M ∧
    ((b.2.1.val - b.1.val : ℕ) : ℝ) / M + ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M ≤
      2 / (K : ℝ) + 4 / (M : ℝ)) ∧
  (∀ s₁ s₂ b₁ b₂, s₁ < s₂ → T s₁ = some b₁ → T s₂ = some b₂ →
    b₁.2.1.val ≤ b₂.1.val + 1 ∧ b₁.2.2.2.val ≤ b₂.2.2.1.val + 1)

lemma isSliceChainTemplate_def (K M : ℕ) (T : SliceChainTemplate K M) :
    IsSliceChainTemplate K M T ↔
      (∃ s : Fin K, (T s).isSome) ∧
      (∀ s b, T s = some b →
        b.1.val < b.2.1.val ∧ b.2.2.1.val < b.2.2.2.val ∧ b.2.1.val ≤ M ∧ b.2.2.2.val ≤ M ∧
        ((b.2.1.val - b.1.val : ℕ) : ℝ) / M + ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M ≤
          2 / (K : ℝ) + 4 / (M : ℝ)) ∧
      (∀ s₁ s₂ b₁ b₂, s₁ < s₂ → T s₁ = some b₁ → T s₂ = some b₂ →
        b₁.2.1.val ≤ b₂.1.val + 1 ∧ b₁.2.2.2.val ≤ b₂.2.2.1.val + 1) := by
  rw [IsSliceChainTemplate.eq_def]

private noncomputable def unitRamp (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma monotone_unitRamp : Monotone unitRamp :=
  fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl h)

private lemma unitRamp_of_le_zero {t : ℝ} (ht : t ≤ 0) : unitRamp t = 0 := by
  dsimp [unitRamp]; rw [min_eq_right (ht.trans zero_le_one), max_eq_left ht]

private lemma unitRamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : unitRamp t = 1 := by
  dsimp [unitRamp]; rw [min_eq_left ht, max_eq_right zero_le_one]

private lemma unitRamp_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : unitRamp t = t := by
  dsimp [unitRamp]; rw [min_eq_right ht1, max_eq_right ht0]

private noncomputable def pwLinearPath1D (n : ℕ) (pts : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (pts (k + 1) - pts k) * unitRamp ((n : ℝ) * t - k)

private lemma monotone_pwLinearPath1D {n : ℕ} {pts : ℕ → ℝ}
    (hpts : ∀ k < n, pts k ≤ pts (k + 1)) : Monotone (pwLinearPath1D n pts) := by
  intro t₁ t₂ ht
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hdiff : 0 ≤ pts (k + 1) - pts k := sub_nonneg.mpr (hpts k (Finset.mem_range.mp hk))
  exact mul_le_mul_of_nonneg_left
    (monotone_unitRamp (sub_le_sub_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)) _))
    hdiff

private lemma pwLinearPath1D_at_grid {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (pts : ℕ → ℝ)
    (hpts0 : pts 0 = 0) :
    pwLinearPath1D n pts ((j : ℝ) / n) = pts j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcalc : ∀ k : ℕ, (n : ℝ) * ((j : ℝ) / n) - k = (j : ℝ) - k := fun k ↦ by
    field_simp [hn_pos.ne']
  rw [pwLinearPath1D]
  have hsplit : ∑ k ∈ Finset.range n,
        (pts (k + 1) - pts k) * unitRamp ((n : ℝ) * ((j : ℝ) / n) - k) =
      ∑ k ∈ Finset.range j, (pts (k + 1) - pts k) := by
    calc ∑ k ∈ Finset.range n, (pts (k + 1) - pts k) * unitRamp ((n : ℝ) * ((j : ℝ) / n) - k)
        = ∑ k ∈ Finset.range n, if k < j then pts (k + 1) - pts k else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcalc k]
          split_ifs with hkj
          · have h1 : (1 : ℝ) ≤ (j : ℝ) - k := by
              have : (k + 1 : ℝ) ≤ j := by exact_mod_cast hkj
              linarith
            rw [unitRamp_of_one_le h1, mul_one]
          · have h0 : (j : ℝ) - k ≤ 0 := by
              have : (j : ℝ) ≤ k := Nat.cast_le.mpr (not_lt.mp hkj)
              linarith
            rw [unitRamp_of_le_zero h0, mul_zero]
      _ = ∑ k ∈ (Finset.range n).filter (· < j), (pts (k + 1) - pts k) := by
          rw [← Finset.sum_filter]
      _ = ∑ k ∈ Finset.range j, (pts (k + 1) - pts k) := by
          congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hsplit, Finset.sum_range_sub pts j, hpts0, sub_zero]

private lemma deriv_pwLinearPath1D_on_cell {n j : ℕ} (hn : 1 ≤ n) (hj : j < n) (pts : ℕ → ℝ)
    {t : ℝ} (ht : t ∈ Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n)) :
    deriv (pwLinearPath1D n pts) t = (n : ℝ) * (pts (j + 1) - pts j) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let U : Set ℝ := Ioo ((j : ℝ) / n) (((j : ℝ) + 1) / n)
  let g : ℝ → ℝ := fun s ↦ (pts j - pts 0) + (pts (j + 1) - pts j) * ((n : ℝ) * s - j)
  have heq : EqOn (pwLinearPath1D n pts) g U := fun s hs ↦ by
    have hs_gt : (j : ℝ) < (n : ℝ) * s := by
      have := (div_lt_iff₀ hn_pos).mp hs.1; linarith
    have hs_lt : (n : ℝ) * s < (j : ℝ) + 1 := by
      have := (lt_div_iff₀ hn_pos).mp hs.2; linarith
    have hsplit : pwLinearPath1D n pts s =
        (∑ k ∈ Finset.range j, (pts (k + 1) - pts k)) +
        (pts (j + 1) - pts j) * ((n : ℝ) * s - j) := by
      rw [pwLinearPath1D, ← Finset.sum_filter_add_sum_filter_not (Finset.range n)
        (· ∈ Finset.range j)]
      have hsub : Finset.range j ⊆ Finset.range n := Finset.range_mono hj.le
      have hj_mem : j ∈ (Finset.range n).filter (· ∉ Finset.range j) := by
        simp [hj]
      have hlhs : ∑ k ∈ Finset.range n with k ∈ Finset.range j,
          (pts (k + 1) - pts k) * unitRamp ((n : ℝ) * s - k) =
          ∑ k ∈ Finset.range j, (pts (k + 1) - pts k) := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : (k + 1 : ℝ) ≤ j := by exact_mod_cast Finset.mem_range.mp hk
        rw [unitRamp_of_one_le (by linarith), mul_one]
      have hrhs : ∑ k ∈ Finset.range n with k ∉ Finset.range j,
          (pts (k + 1) - pts k) * unitRamp ((n : ℝ) * s - k) =
          (pts (j + 1) - pts j) * ((n : ℝ) * s - j) := by
        rw [← Finset.add_sum_erase _ _ hj_mem]
        have hj_eq : (pts (j + 1) - pts j) * unitRamp ((n : ℝ) * s - j) =
            (pts (j + 1) - pts j) * ((n : ℝ) * s - j) := by
          rw [unitRamp_eq_self (by linarith) (by linarith)]
        have hrest : ∑ k ∈ ((Finset.range n).filter (· ∉ Finset.range j)).erase j,
            (pts (k + 1) - pts k) * unitRamp ((n : ℝ) * s - k) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkj' := Finset.mem_erase.mp hk
          have hmem := Finset.mem_filter.mp hkj'.2
          simp only [Finset.mem_range, not_lt] at hmem
          have hk_ge : j + 1 ≤ k := by omega
          have hk_real : (j : ℝ) + 1 ≤ k := by exact_mod_cast hk_ge
          rw [unitRamp_of_le_zero (by linarith), mul_zero]
        rw [hj_eq, hrest, add_zero]
      rw [hlhs, hrhs]
    rw [hsplit, Finset.sum_range_sub pts j]
  have hhas : HasDerivAt g ((n : ℝ) * (pts (j + 1) - pts j)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s - j) n t := by
      simpa using (((hasDerivAt_id t).const_mul (n : ℝ)).sub_const (j : ℝ))
    simpa [g, mul_comm] using (h1.const_mul (pts (j + 1) - pts j)).const_add (pts j - pts 0)
  rw [heq.deriv isOpen_Ioo ht]
  exact hhas.deriv

private noncomputable def sliceNodeSeq (K M L : ℕ) (a b : Fin L → ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if 2 * L + 1 ≤ k then 1
  else if k % 2 = 1 then
    if h : k / 2 < L then ((a ⟨k / 2, h⟩ : ℝ) + (k / 2 : ℕ)) / ((M : ℝ) + K) else 1
  else
    if h : k / 2 - 1 < L then ((b ⟨k / 2 - 1, h⟩ : ℝ) + (k / 2 - 1 : ℕ)) / ((M : ℝ) + K) else 1

private lemma sliceNodeSeq_zero (K M L : ℕ) (a b : Fin L → ℕ) :
    sliceNodeSeq K M L a b 0 = 0 := by simp [sliceNodeSeq]

private lemma sliceNodeSeq_top (K M L : ℕ) (a b : Fin L → ℕ) :
    sliceNodeSeq K M L a b (2 * L + 1) = 1 := by simp [sliceNodeSeq]

private lemma sliceNodeSeq_odd {K M L : ℕ} (a b : Fin L → ℕ) (r : Fin L) :
    sliceNodeSeq K M L a b (2 * r.val + 1) = ((a r : ℝ) + r.val) / ((M : ℝ) + K) := by
  have h2 : ¬ 2 * L + 1 ≤ 2 * r.val + 1 := by omega
  have h3 : (2 * r.val + 1) % 2 = 1 := by omega
  have h4 : (2 * r.val + 1) / 2 = r.val := by omega
  simp [sliceNodeSeq, h2, h3, h4, r.isLt]

private lemma sliceNodeSeq_even {K M L : ℕ} (a b : Fin L → ℕ) (r : Fin L) :
    sliceNodeSeq K M L a b (2 * r.val + 2) = ((b r : ℝ) + r.val) / ((M : ℝ) + K) := by
  have h2 : ¬ 2 * L + 1 ≤ 2 * r.val + 2 := by omega
  simp [sliceNodeSeq, h2, r.isLt]

private lemma sliceNodeSeq_monotone {K M L : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hLK : L ≤ K)
    {a b : Fin L → ℕ}
    (hab : ∀ r : Fin L, a r < b r ∧ b r ≤ M)
    (hstep : ∀ r₁ r₂ : Fin L, r₁ < r₂ → b r₁ ≤ a r₂ + 1) :
    ∀ k < 2 * L + 1, sliceNodeSeq K M L a b k ≤ sliceNodeSeq K M L a b (k + 1) := by
  have hMK : (0 : ℝ) < (M : ℝ) + K := by positivity
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rcases eq_or_lt_of_le (Nat.zero_le L) with hL0 | hL0
    · subst hL0; simp [sliceNodeSeq]
    · rw [Nat.zero_add, sliceNodeSeq_zero,
        show (1 : ℕ) = 2 * (⟨0, hL0⟩ : Fin L).val + 1 from rfl, sliceNodeSeq_odd]
      positivity
  · by_cases hk2 : k = 2 * L
    · subst hk2
      have hL1 : 1 ≤ L := by omega
      let r : Fin L := ⟨L - 1, by omega⟩
      have h2L : 2 * L = 2 * r.val + 2 := by dsimp [r]; omega
      rw [h2L, sliceNodeSeq_even, show 2 * r.val + 2 + 1 =
          2 * L + 1 from by omega, sliceNodeSeq_top]
      refine (div_le_one hMK).mpr ?_
      have hbr : b r ≤ M := (hab r).2
      have hrK : r.val + 1 ≤ K := by dsimp [r]; omega
      have : b r + r.val ≤ M + K := by omega
      exact_mod_cast this
    · have hk_lt : k < 2 * L := by omega
      rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
      · have hq : 1 ≤ k / 2 ∧ k / 2 < L := ⟨by omega, by omega⟩
        let r₁ : Fin L := ⟨k / 2 - 1, by omega⟩
        let r₂ : Fin L := ⟨k / 2, hq.2⟩
        have hk_eq : k = 2 * r₁.val + 2 := by dsimp [r₁]; omega
        have hk1_eq : k + 1 = 2 * r₂.val + 1 := by dsimp [r₂]; omega
        rw [hk1_eq, hk_eq, sliceNodeSeq_even, sliceNodeSeq_odd]
        refine div_le_div_of_nonneg_right ?_ hMK.le
        have hlt : r₁ < r₂ := show r₁.val < r₂.val by dsimp [r₁, r₂]; omega
        have hs := hstep r₁ r₂ hlt
        have hr_eq : r₂.val = r₁.val + 1 := by dsimp [r₁, r₂]; omega
        exact_mod_cast (by omega : b r₁ + r₁.val ≤ a r₂ + r₂.val)
      · let r : Fin L := ⟨k / 2, by omega⟩
        have hk_eq : k = 2 * r.val + 1 := by dsimp [r]; omega
        have hk1_eq : k + 1 = 2 * r.val + 2 := by dsimp [r]; omega
        rw [hk1_eq, hk_eq, sliceNodeSeq_odd, sliceNodeSeq_even]
        refine div_le_div_of_nonneg_right ?_ hMK.le
        exact_mod_cast (by have := (hab r).1; omega : a r + r.val ≤ b r + r.val)

private lemma template_sum_le_upper {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ)
    {L_ρ : ℝ≥0} (hLip : LipschitzOnWith L_ρ ρ closedUnitSquare)
    {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) {c_min θ : ℝ} (hc_min : 0 < c_min)
    (hρ_low : ∀ p ∈ closedUnitSquare, c_min ≤ ρ p) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hδ_bound : (L_ρ : ℝ) * (4 / (K : ℝ) + ((K : ℝ) + 8) / M) ≤ c_min * (1 - θ))
    (hMK_sq : θ ≤ ((M : ℝ) / ((M : ℝ) + K)) ^ 2)
    (T : SliceChainTemplate K M) (hT : IsSliceChainTemplate K M T) :
    (∑ s : Fin K, match T s with
      | none => 0
      | some b =>
          2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
            (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
            (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M))) ≤
      variationalSquareLISConst ρ / θ := by
  classical
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMK : (0 : ℝ) < (M : ℝ) + K := by positivity
  let S_act : Finset (Fin K) := Finset.univ.filter (fun s ↦ (T s).isSome)
  obtain ⟨s₀, hs₀⟩ := hT.1
  have hS_ne : S_act.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
  let L : ℕ := S_act.card
  have hL1 : 1 ≤ L := Finset.card_pos.mpr hS_ne
  have hLK : L ≤ K := (S_act.card_le_univ).trans (by simp)
  let e : Fin L ↪o Fin K := S_act.orderEmbOfFin rfl
  have he_mem : ∀ r : Fin L, (T (e r)).isSome := fun r ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S_act rfl r)).2
  let b : Fin L → Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1) :=
    fun r ↦ Option.get (T (e r)) (he_mem r)
  have hb_eq : ∀ r : Fin L, T (e r) = some (b r) := fun r ↦ (Option.some_get (he_mem r)).symm
  let ax : Fin L → ℕ := fun r ↦ (b r).1.val
  let bx : Fin L → ℕ := fun r ↦ (b r).2.1.val
  let ay : Fin L → ℕ := fun r ↦ (b r).2.2.1.val
  let by_ : Fin L → ℕ := fun r ↦ (b r).2.2.2.val
  have hx_bd : ∀ r : Fin L, ax r < bx r ∧ bx r ≤ M := fun r ↦ by
    have h := hT.2.1 (e r) (b r) (hb_eq r); exact ⟨h.1, h.2.2.1⟩
  have hy_bd : ∀ r : Fin L, ay r < by_ r ∧ by_ r ≤ M := fun r ↦ by
    have h := hT.2.1 (e r) (b r) (hb_eq r); exact ⟨h.2.1, h.2.2.2.1⟩
  have hx_step : ∀ r₁ r₂ : Fin L, r₁ < r₂ → bx r₁ ≤ ax r₂ + 1 := fun r₁ r₂ hlt ↦
    (hT.2.2 (e r₁) (e r₂) (b r₁) (b r₂) (e.strictMono hlt) (hb_eq r₁) (hb_eq r₂)).1
  have hy_step : ∀ r₁ r₂ : Fin L, r₁ < r₂ → by_ r₁ ≤ ay r₂ + 1 := fun r₁ r₂ hlt ↦
    (hT.2.2 (e r₁) (e r₂) (b r₁) (b r₂) (e.strictMono hlt) (hb_eq r₁) (hb_eq r₂)).2
  let n : ℕ := 2 * L + 1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let xNodes : ℕ → ℝ := sliceNodeSeq K M L ax bx
  let yNodes : ℕ → ℝ := sliceNodeSeq K M L ay by_
  let γ₁ : ℝ → ℝ := pwLinearPath1D n xNodes
  let γ₂ : ℝ → ℝ := pwLinearPath1D n yNodes
  let γ : ℝ → ℝ × ℝ := fun t ↦ (γ₁ t, γ₂ t)
  have hx_mono := sliceNodeSeq_monotone hK hM hLK hx_bd hx_step
  have hy_mono := sliceNodeSeq_monotone hK hM hLK hy_bd hy_step
  have hγ₁_mono : Monotone γ₁ := monotone_pwLinearPath1D hx_mono
  have hγ₂_mono : Monotone γ₂ := monotone_pwLinearPath1D hy_mono
  have hγ₁_0 : γ₁ 0 = 0 := by
    simpa [γ₁, xNodes, sliceNodeSeq_zero] using
      pwLinearPath1D_at_grid hn1 (Nat.zero_le n) xNodes (sliceNodeSeq_zero K M L ax bx)
  have hγ₂_0 : γ₂ 0 = 0 := by
    simpa [γ₂, yNodes, sliceNodeSeq_zero] using
      pwLinearPath1D_at_grid hn1 (Nat.zero_le n) yNodes (sliceNodeSeq_zero K M L ay by_)
  have hγ₁_1 : γ₁ 1 = 1 := by
    have hgrid := pwLinearPath1D_at_grid hn1 le_rfl xNodes (sliceNodeSeq_zero K M L ax bx)
    rw [div_self hn_pos.ne'] at hgrid
    simpa [γ₁, xNodes, n, sliceNodeSeq_top] using hgrid
  have hγ₂_1 : γ₂ 1 = 1 := by
    have hgrid := pwLinearPath1D_at_grid hn1 le_rfl yNodes (sliceNodeSeq_zero K M L ay by_)
    rw [div_self hn_pos.ne'] at hgrid
    simpa [γ₂, yNodes, n, sliceNodeSeq_top] using hgrid
  have hγ_mono : IsMonotoneSquarePath γ := (isMonotoneSquarePath_iff γ).mpr
    ⟨Prod.ext hγ₁_0 hγ₂_0, Prod.ext hγ₁_1 hγ₂_1, hγ₁_mono.monotoneOn _, hγ₂_mono.monotoneOn _⟩
  have hscore_le := hρ.monotonePathVariationalScore_le hγ_mono
  let F : ℝ → ℝ := fun t ↦
    Real.sqrt (ρ (γ t) * deriv (fun s ↦ (γ s).1) t * deriv (fun s ↦ (γ s).2) t)
  have hint_F_all : IntervalIntegrable F volume 0 1 := by
    have hpc : Measurable (closedUnitSquare.piecewise ρ (fun _ ↦ 0)) :=
      hρ.continuousOn.measurable_piecewise continuous_zero.continuousOn
        measurableSet_closedUnitSquare
    obtain ⟨M_ρ, _, hMρ_abs⟩ := hρ.exists_abs_le
    have hM_le : ∀ p ∈ closedUnitSquare, ρ p ≤ M_ρ :=
      fun p hp ↦ (le_abs_self _).trans (hMρ_abs p hp)
    have hm_d1 : IntervalIntegrable (deriv γ₁) volume 0 1 :=
      (by simpa [uIcc_of_le zero_le_one] using hγ_mono.2.2.1 :
        MonotoneOn γ₁ (uIcc 0 1)).intervalIntegrable_deriv
    have hm_d2 : IntervalIntegrable (deriv γ₂) volume 0 1 :=
      (by simpa [uIcc_of_le zero_le_one] using hγ_mono.2.2.2 :
        MonotoneOn γ₂ (uIcc 0 1)).intervalIntegrable_deriv
    have hmeas_F : AEStronglyMeasurable F (volume.restrict (Ioc 0 1)) := by
      have hcomp : Measurable (fun t : ℝ ↦
          closedUnitSquare.piecewise ρ (fun _ ↦ 0) (γ (projIcc (0 : ℝ) 1 zero_le_one t))) :=
        hpc.comp ((hγ₁_mono.measurable.prodMk hγ₂_mono.measurable).comp
          (measurable_subtypeVal.comp continuous_projIcc.measurable))
      have hae_prod : AEMeasurable (fun t ↦
          closedUnitSquare.piecewise ρ (fun _ ↦ 0) (γ (projIcc (0 : ℝ) 1 zero_le_one t)) *
            deriv γ₁ t * deriv γ₂ t) (volume.restrict (Ioc 0 1)) :=
        (hcomp.aemeasurable.mul
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le
            zero_le_one).mp hm_d1).aestronglyMeasurable.aemeasurable).mul
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le
            zero_le_one).mp hm_d2).aestronglyMeasurable.aemeasurable
      refine (Real.continuous_sqrt.measurable.comp_aemeasurable
        hae_prod).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      have hmem : γ t ∈ closedUnitSquare := hγ_mono.mem_closedUnitSquare ht_icc
      dsimp only [F, Function.comp_apply]
      rw [projIcc_of_mem zero_le_one ht_icc, Set.piecewise_eq_of_mem _ _ _ hmem]
    have hM0 : 0 ≤ M_ρ := (hρ.nonneg_on (by simp)).trans (hM_le (0, 0) (by simp))
    have hbound : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)),
        ‖F t‖ ≤ Real.sqrt M_ρ / 2 * (deriv γ₁ t + deriv γ₂ t) := by
      rw [← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hp1 : 0 ≤ deriv γ₁ t := by
        rw [← derivWithin_of_mem_nhds hnhds]; exact hγ_mono.2.2.1.derivWithin_nonneg
      have hp2 : 0 ≤ deriv γ₂ t := by
        rw [← derivWithin_of_mem_nhds hnhds]; exact hγ_mono.2.2.2.derivWithin_nonneg
      have hamgm : 2 * Real.sqrt (deriv γ₁ t * deriv γ₂ t) ≤ deriv γ₁ t + deriv γ₂ t := by
        refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hp1 hp2)]
        nlinarith [sq_nonneg (deriv γ₁ t - deriv γ₂ t)]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc F t ≤ Real.sqrt (M_ρ * (deriv γ₁ t * deriv γ₂ t)) := Real.sqrt_le_sqrt (by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (hM_le _ (hγ_mono.mem_closedUnitSquare (Ioo_subset_Icc_self ht)))
              (mul_nonneg hp1 hp2))
        _ = Real.sqrt M_ρ * Real.sqrt (deriv γ₁ t * deriv γ₂ t) := Real.sqrt_mul hM0 _
        _ ≤ Real.sqrt M_ρ / 2 * (deriv γ₁ t + deriv γ₂ t) := by
            linarith [mul_le_mul_of_nonneg_left hamgm (Real.sqrt_nonneg M_ρ)]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hdom := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one).mp ((hm_d1.add hm_d2).const_mul (Real.sqrt M_ρ / 2)))
    exact hdom.mono' hmeas_F hbound
  have hr_bound : ∀ r : Fin L,
      θ * (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M (b r) *
        (((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M))) ≤
      2 * ∫ t in (((2 * r.val + 1 : ℕ) : ℝ) / n)..(((2 * r.val + 2 : ℕ) : ℝ) / n), F t := by
    intro r
    let j : ℕ := 2 * r.val + 1
    have hj_lt : j < n := by dsimp [j, n]; omega
    let a_j : ℝ := (j : ℝ) / n
    let b_j : ℝ := ((j : ℝ) + 1) / n
    have ha_j_mem : a_j ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr hj_lt.le)⟩
    have hb_j_mem : b_j ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hn_pos.le,
       (div_le_one hn_pos).mpr (by exact_mod_cast hj_lt)⟩
    have hsub_icc : Icc a_j b_j ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha_j_mem.1 hb_j_mem.2
    have hle_ab : a_j ≤ b_j := div_le_div_of_nonneg_right (by linarith) hn_pos.le
    let pr : ℝ × ℝ := ((ax r : ℝ) / M, (ay r : ℝ) / M)
    have hpr_sq : pr ∈ closedUnitSquare := mem_closedUnitSquare.mpr
      ⟨⟨div_nonneg (Nat.cast_nonneg _) hMpos.le,
          (div_le_one hMpos).mpr (by exact_mod_cast (hx_bd r).1.le.trans (hx_bd r).2)⟩,
       ⟨div_nonneg (Nat.cast_nonneg _) hMpos.le,
          (div_le_one hMpos).mpr (by exact_mod_cast (hy_bd r).1.le.trans (hy_bd r).2)⟩⟩
    have hB_ge : c_min ≤ sliceChainBoxDensityBound ρ L_ρ M (b r) := by
      rw [sliceChainBoxDensityBound_def]
      have h1 := hρ_low pr hpr_sq
      have h2 : 0 ≤ (L_ρ : ℝ) * (((bx r - ax r : ℕ) : ℝ) / M + ((by_ r - ay r : ℕ) : ℝ) / M) := by
        positivity
      exact h1.trans (by linarith)
    have hdiam : ((bx r - ax r : ℕ) : ℝ) / M + ((by_ r - ay r : ℕ) : ℝ) / M ≤
        2 / (K : ℝ) + 4 / (M : ℝ) := (hT.2.1 (e r) (b r) (hb_eq r)).2.2.2.2
    let δ_ρ : ℝ := (L_ρ : ℝ) * (4 / (K : ℝ) + ((K : ℝ) + 8) / M)
    have hpt_density : ∀ t ∈ Ioo a_j b_j,
        θ * sliceChainBoxDensityBound ρ L_ρ M (b r) ≤ ρ (γ t) := fun t ht ↦ by
      have ht_icc : t ∈ Icc a_j b_j := Ioo_subset_Icc_self ht
      have hγ₁_lo : xNodes j ≤ γ₁ t := by
        have hgrid := pwLinearPath1D_at_grid hn1 hj_lt.le xNodes (sliceNodeSeq_zero K M L ax bx)
        exact hgrid ▸ hγ₁_mono ht_icc.1
      have hγ₁_hi : γ₁ t ≤ xNodes (j + 1) := by
        have hgrid : γ₁ b_j = xNodes (j + 1) := by
          simpa [γ₁, b_j, Nat.cast_add, Nat.cast_one] using
            pwLinearPath1D_at_grid hn1 hj_lt xNodes (sliceNodeSeq_zero K M L ax bx)
        exact (hγ₁_mono ht_icc.2).trans_eq hgrid
      have hγ₂_lo : yNodes j ≤ γ₂ t := by
        have hgrid := pwLinearPath1D_at_grid hn1 hj_lt.le yNodes (sliceNodeSeq_zero K M L ay by_)
        exact hgrid ▸ hγ₂_mono ht_icc.1
      have hγ₂_hi : γ₂ t ≤ yNodes (j + 1) := by
        have hgrid : γ₂ b_j = yNodes (j + 1) := by
          simpa [γ₂, b_j, Nat.cast_add, Nat.cast_one] using
            pwLinearPath1D_at_grid hn1 hj_lt yNodes (sliceNodeSeq_zero K M L ay by_)
        exact (hγ₂_mono ht_icc.2).trans_eq hgrid
      dsimp [j, xNodes] at hγ₁_lo hγ₁_hi
      dsimp [j, yNodes] at hγ₂_lo hγ₂_hi
      rw [sliceNodeSeq_odd ax bx r] at hγ₁_lo
      rw [show 2 * r.val + 1 + 1 = 2 * r.val + 2 by omega, sliceNodeSeq_even ax bx r] at hγ₁_hi
      rw [sliceNodeSeq_odd ay by_ r] at hγ₂_lo
      rw [show 2 * r.val + 1 + 1 = 2 * r.val + 2 by omega, sliceNodeSeq_even ay by_ r] at hγ₂_hi
      have hdiff_close : ∀ {val : ℝ} {a0 b0 : ℕ}, a0 < b0 → b0 ≤ M →
          ((a0 : ℝ) + r.val) / ((M : ℝ) + K) ≤ val →
          val ≤ ((b0 : ℝ) + r.val) / ((M : ℝ) + K) →
          |val - (a0 : ℝ) / M| ≤ ((b0 - a0 : ℕ) : ℝ) / M + (K : ℝ) / M := by
        intro val a0 b0 hab0 hb0 hlo hhi
        have hr_lt : r.val < K := r.isLt.trans_le hLK
        have ha0M : (a0 : ℝ) ≤ M := by exact_mod_cast hab0.le.trans hb0
        have hrK : (r.val : ℝ) ≤ K := by exact_mod_cast hr_lt.le
        have hshift_hi : ((a0 : ℝ) + r.val) / ((M : ℝ) + K) - (a0 : ℝ) / M ≤ (K : ℝ) / M := by
          rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hMK hMpos]
          nlinarith only [hrK, ha0M, hMpos, hKpos]
        have hshift_lo : -((K : ℝ) / M) ≤ ((a0 : ℝ) + r.val) / ((M : ℝ) + K) - (a0 : ℝ) / M := by
          rw [le_sub_iff_add_le, neg_add_eq_sub, ← sub_div, div_le_div_iff₀ hMpos hMK]
          nlinarith only [ha0M, hKpos, hMpos, sq_nonneg (K : ℝ),
            mul_nonneg (Nat.cast_nonneg r.val) hMpos.le]
        have hwidth : ((b0 : ℝ) + r.val) / ((M : ℝ) + K) - ((a0 : ℝ) + r.val) / ((M : ℝ) + K) ≤
            ((b0 - a0 : ℕ) : ℝ) / M := by
          have hb_sub : ((b0 - a0 : ℕ) : ℝ) = (b0 : ℝ) - a0 := by
            exact_mod_cast (Nat.cast_sub hab0.le : ((b0 - a0 : ℕ) : ℝ) = b0 - a0)
          rw [hb_sub, div_sub_div_same, add_sub_add_right_eq_sub]
          exact div_le_div_of_nonneg_left (sub_nonneg.mpr (Nat.cast_le.mpr hab0.le)) hMpos
            (by linarith only [hKpos])
        have hbw_nn : 0 ≤ ((b0 - a0 : ℕ) : ℝ) / M := by positivity
        rw [abs_le]
        constructor <;> linarith only [hlo, hhi, hshift_lo, hshift_hi, hwidth, hbw_nn]
      have hd1 := hdiff_close (hx_bd r).1 (hx_bd r).2 hγ₁_lo hγ₁_hi
      have hd2 := hdiff_close (hy_bd r).1 (hy_bd r).2 hγ₂_lo hγ₂_hi
      have hdist_le : dist (γ t) pr ≤ 2 / (K : ℝ) + 4 / (M : ℝ) + (K : ℝ) / M := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        refine max_le ?_ ?_
        · have : ((bx r - ax r : ℕ) : ℝ) / M ≤ 2 / (K : ℝ) + 4 / (M : ℝ) := by
            have : (0 : ℝ) ≤ ((by_ r - ay r : ℕ) : ℝ) / M := by positivity
            linarith
          exact hd1.trans (by linarith)
        · have : ((by_ r - ay r : ℕ) : ℝ) / M ≤ 2 / (K : ℝ) + 4 / (M : ℝ) := by
            have : (0 : ℝ) ≤ ((bx r - ax r : ℕ) : ℝ) / M := by positivity
            linarith
          exact hd2.trans (by linarith)
      have hlip := hLip.dist_le_mul (γ t) (hγ_mono.mem_closedUnitSquare (hsub_icc ht_icc)) pr hpr_sq
      rw [Real.dist_eq] at hlip
      have hρ_diff : ρ pr - ρ (γ t) ≤ (L_ρ : ℝ) * (2 / (K : ℝ) + 4 / (M : ℝ) + (K : ℝ) / M) :=
        (abs_sub_le_iff.mp hlip).2.trans (mul_le_mul_of_nonneg_left hdist_le L_ρ.coe_nonneg)
      have hsum_alg : (L_ρ : ℝ) * (2 / (K : ℝ) + 4 / (M : ℝ) + (K : ℝ) / M) +
          (L_ρ : ℝ) * (2 / (K : ℝ) + 4 / (M : ℝ)) = δ_ρ := by
        dsimp [δ_ρ]; ring
      have hB_le : sliceChainBoxDensityBound ρ L_ρ M (b r) ≤ ρ (γ t) + δ_ρ := by
        rw [sliceChainBoxDensityBound_def]
        have hL_diam : (L_ρ : ℝ) * (((bx r - ax r : ℕ) : ℝ) / M + ((by_ r - ay r : ℕ) : ℝ) / M) ≤
            (L_ρ : ℝ) * (2 / (K : ℝ) + 4 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiam L_ρ.coe_nonneg
        linarith
      have hθ_rel : θ * sliceChainBoxDensityBound ρ L_ρ M (b r) ≤
          sliceChainBoxDensityBound ρ L_ρ M (b r) - δ_ρ := by
        have hdiv : δ_ρ ≤ c_min * (1 - θ) := hδ_bound
        have hmul : δ_ρ ≤ sliceChainBoxDensityBound ρ L_ρ M (b r) * (1 - θ) :=
          hdiv.trans (mul_le_mul_of_nonneg_right hB_ge (by linarith))
        linarith
      linarith
    have hderiv_eq : ∀ t ∈ Ioo a_j b_j,
        deriv (fun s ↦ (γ s).1) t = (n : ℝ) * ((M : ℝ) / ((M : ℝ) + K)) *
          (((bx r - ax r : ℕ) : ℝ) / M) ∧
        deriv (fun s ↦ (γ s).2) t = (n : ℝ) * ((M : ℝ) / ((M : ℝ) + K)) *
          (((by_ r - ay r : ℕ) : ℝ) / M) := fun t ht ↦ by
      have hx_sub : ((bx r - ax r : ℕ) : ℝ) = (bx r : ℝ) - ax r :=
        Nat.cast_sub (hx_bd r).1.le
      have hy_sub : ((by_ r - ay r : ℕ) : ℝ) = (by_ r : ℝ) - ay r :=
        Nat.cast_sub (hy_bd r).1.le
      refine ⟨?_, ?_⟩
      · rw [show (fun s ↦ (γ s).1) = γ₁ from rfl,
          deriv_pwLinearPath1D_on_cell hn1 hj_lt xNodes ht]
        dsimp [j, xNodes]
        rw [sliceNodeSeq_odd ax bx r,
          show 2 * r.val + 1 + 1 = 2 * r.val + 2 by omega,
          sliceNodeSeq_even ax bx r, hx_sub]
        field_simp [hMpos.ne', hMK.ne']
        ring
      · rw [show (fun s ↦ (γ s).2) = γ₂ from rfl,
          deriv_pwLinearPath1D_on_cell hn1 hj_lt yNodes ht]
        dsimp [j, yNodes]
        rw [sliceNodeSeq_odd ay by_ r,
          show 2 * r.val + 1 + 1 = 2 * r.val + 2 by omega,
          sliceNodeSeq_even ay by_ r, hy_sub]
        field_simp [hMpos.ne', hMK.ne']
        ring
    let C_r : ℝ := (n : ℝ) * (θ * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M (b r) *
      (((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M)))
    have hpt_F : ∀ t ∈ Ioo a_j b_j, C_r ≤ F t := fun t ht ↦ by
      have ⟨hd1, hd2⟩ := hderiv_eq t ht
      have hρt := hpt_density t ht
      have hdx_nn : 0 ≤ ((bx r - ax r : ℕ) : ℝ) / M := by positivity
      have hdy_nn : 0 ≤ ((by_ r - ay r : ℕ) : ℝ) / M := by positivity
      have hprod_le : (n : ℝ) ^ 2 * θ ^ 2 * (sliceChainBoxDensityBound ρ L_ρ M (b r) *
          (((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M)) ≤
          ρ (γ t) * deriv (fun s ↦ (γ s).1) t * deriv (fun s ↦ (γ s).2) t := by
        rw [hd1, hd2]
        have heq_rhs : ρ (γ t) * ((n : ℝ) * ((M : ℝ) / ((M : ℝ) + K)) *
              (((bx r - ax r : ℕ) : ℝ) / M)) *
            ((n : ℝ) * ((M : ℝ) / ((M : ℝ) + K)) * (((by_ r - ay r : ℕ) : ℝ) / M)) =
            (n : ℝ) ^ 2 * (((M : ℝ) / ((M : ℝ) + K)) ^ 2 *
              (ρ (γ t) * ((((bx r - ax r : ℕ) : ℝ) / M) *
                (((by_ r - ay r : ℕ) : ℝ) / M)))) := by
          ring
        have heq_lhs : (n : ℝ) ^ 2 * θ ^ 2 * (sliceChainBoxDensityBound ρ L_ρ M (b r) *
            (((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M)) =
            (n : ℝ) ^ 2 * (θ * ((θ * sliceChainBoxDensityBound ρ L_ρ M (b r)) *
              ((((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M)))) := by
          ring
        rw [heq_rhs, heq_lhs]
        have hstep1 : θ * sliceChainBoxDensityBound ρ L_ρ M (b r) *
            ((((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M)) ≤
            ρ (γ t) * ((((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M)) :=
          mul_le_mul_of_nonneg_right hρt (mul_nonneg hdx_nn hdy_nn)
        have hρ_nn : 0 ≤ ρ (γ t) := (mul_nonneg hθ0.le (hc_min.le.trans hB_ge)).trans hρt
        have hstep2 : θ * (ρ (γ t) * ((((bx r - ax r : ℕ) : ℝ) / M) *
            (((by_ r - ay r : ℕ) : ℝ) / M))) ≤
            ((M : ℝ) / ((M : ℝ) + K)) ^ 2 * (ρ (γ t) * ((((bx r - ax r : ℕ) : ℝ) / M) *
              (((by_ r - ay r : ℕ) : ℝ) / M))) :=
          mul_le_mul_of_nonneg_right hMK_sq (mul_nonneg hρ_nn (mul_nonneg hdx_nn hdy_nn))
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hstep1 hθ0.le).trans hstep2) (sq_nonneg (n : ℝ))
      have hsq := Real.sqrt_le_sqrt hprod_le
      have hsqrt_lhs : Real.sqrt ((n : ℝ) ^ 2 * θ ^ 2 * (sliceChainBoxDensityBound ρ L_ρ M (b r) *
          (((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M))) = C_r := by
        rw [mul_assoc ((n : ℝ) ^ 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hθ0.le]
      exact hsqrt_lhs ▸ hsq
    have hint_F_j : IntervalIntegrable F volume a_j b_j :=
      hint_F_all.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hle_ab]; exact hsub_icc)
    have hint_eq : ∫ t in a_j..b_j, C_r =
        (n : ℝ)⁻¹ * C_r := by
      have hw : b_j - a_j = (n : ℝ)⁻¹ := by
        dsimp [a_j, b_j]; field_simp [hn_pos.ne']; ring
      rw [intervalIntegral.integral_const, hw, smul_eq_mul]
    have hmono_int : (n : ℝ)⁻¹ * C_r ≤ ∫ t in a_j..b_j, F t := by
      rw [← hint_eq, intervalIntegral.integral_of_le hle_ab, intervalIntegral.integral_of_le hle_ab]
      have ha_ae : ∀ᵐ t ∂(volume.restrict (Ioc a_j b_j)), C_r ≤ F t := by
        rw [← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall hpt_F
      exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_ab).mp
        intervalIntegrable_const) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_ab).mp
        hint_F_j) ha_ae
    have hcr_eq : 2 * ((n : ℝ)⁻¹ * C_r) =
        θ * (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M (b r) *
          (((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M))) := by
      dsimp [C_r]; field_simp [hn_pos.ne']
    have hsub_eq : ((((2 * r.val + 1 : ℕ) : ℝ) / n) = a_j) ∧
        ((((2 * r.val + 2 : ℕ) : ℝ) / n) = b_j) := by
      dsimp [a_j, b_j, j]; constructor <;> push_cast <;> ring
    rw [hsub_eq.1, hsub_eq.2, ← hcr_eq]
    linarith
  have hsum_act : (∑ s : Fin K, match T s with
      | none => 0
      | some b =>
          2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
            (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
            (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M))) =
      ∑ r : Fin L, 2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M (b r) *
        (((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M)) := by
    have hs1 : (∑ s : Fin K, match T s with
        | none => 0
        | some b =>
            2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
              (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
              (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M))) =
        ∑ s ∈ S_act, match T s with
          | none => 0
          | some b =>
              2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
                (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
                (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
      simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
      rw [hs]
    rw [hs1, ← Finset.sum_coe_sort S_act]
    refine Fintype.sum_equiv (Finset.orderIsoOfFin S_act rfl).symm.toEquiv _ _ fun x ↦ ?_
    let r := (Finset.orderIsoOfFin S_act rfl).symm x
    have heq_s : (x : Fin K) = e r :=
      congrArg Subtype.val ((Finset.orderIsoOfFin S_act rfl).apply_symm_apply x).symm
    rw [heq_s, hb_eq r]
    rfl
  have hodd_sum : ∑ r : Fin L, ∫ t in (((2 * r.val + 1 : ℕ) : ℝ) / n)..(((2 * r.val +
      2 : ℕ) : ℝ) / n),
      F t ≤ ∫ t in (0 : ℝ)..1, F t := by
    let oddIdx : Fin L → ℕ := fun r ↦ 2 * r.val + 1
    have hinj : Function.Injective oddIdx := fun r₁ r₂ h ↦
      Fin.ext (by dsimp [oddIdx] at h; omega)
    have hsub : Finset.univ.image oddIdx ⊆ Finset.range n := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
      exact Finset.mem_range.mpr (by dsimp [oddIdx, n]; omega)
    have hsum_all : ∑ k ∈ Finset.range n, ∫ t in ((k : ℝ) / n)..(((k + 1 : ℕ) : ℝ) / n), F t =
        ∫ t in (0 : ℝ)..1, F t := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ) / n)
        (n := n) (f := F) (μ := volume) fun k hk ↦ by
          have hle_k : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
          have hsub_k : Icc ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) ⊆ Icc 0 1 :=
            Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
              ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hk))
          exact hint_F_all.mono_set (by
            rw [uIcc_of_le zero_le_one, uIcc_of_le hle_k]; exact hsub_k)
      simpa [zero_div, div_self hn_pos.ne'] using h
    have himg : ∑ r : Fin L, ∫ t in (((2 * r.val + 1 : ℕ) : ℝ) / n)..(((2 * r.val +
        2 : ℕ) : ℝ) / n),
        F t = ∑ k ∈ Finset.univ.image oddIdx,
          ∫ t in ((k : ℝ) / n)..(((k + 1 : ℕ) : ℝ) / n), F t := by
      rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ hinj h)]
    rw [himg, ← hsum_all]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ ?_
    exact intervalIntegral.integral_nonneg (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_succ k) hn_pos.le) fun _ _ ↦ Real.sqrt_nonneg _
  have hθ_sum : θ * (∑ s : Fin K, match T s with
      | none => 0
      | some b =>
          2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
            (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
            (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M))) ≤ variationalSquareLISConst ρ := by
    rw [hsum_act, Finset.mul_sum]
    calc ∑ r : Fin L, θ * (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M (b r) *
            (((bx r - ax r : ℕ) : ℝ) / M) * (((by_ r - ay r : ℕ) : ℝ) / M)))
        ≤ ∑ r : Fin L,
            2 * ∫ t in (((2 * r.val + 1 : ℕ) : ℝ) / n)..(((2 * r.val + 2 : ℕ) : ℝ) / n), F t :=
          Finset.sum_le_sum fun r _ ↦ hr_bound r
      _ = 2 * ∑ r : Fin L,
            ∫ t in (((2 * r.val + 1 : ℕ) : ℝ) / n)..(((2 * r.val + 2 : ℕ) : ℝ) / n), F t :=
          (Finset.mul_sum ..).symm
      _ ≤ 2 * ∫ t in (0 : ℝ)..1, F t := mul_le_mul_of_nonneg_left hodd_sum zero_le_two
      _ = monotonePathVariationalScore ρ γ := (monotonePathVariationalScore_def ρ γ).symm
      _ ≤ variationalSquareLISConst ρ := hscore_le
  exact (le_div_iff₀ hθ0).mpr (mul_comm θ _ ▸ hθ_sum)

private noncomputable def sliceIndex {K : ℕ} (hK : 1 ≤ K) (p : ℝ × ℝ) : Fin K :=
  ⟨min ⌊(K : ℝ) / 2 * (p.1 + p.2)⌋₊ (K - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK zero_lt_one)⟩

private lemma sliceIndex_val_eq {K : ℕ} (hK : 1 ≤ K) {p : ℝ × ℝ}
    (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) :
    (sliceIndex hK p).val = ⌊(K : ℝ) / 2 * (p.1 + p.2)⌋₊ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  simp only [mem_prod, mem_Ico] at hp
  have hlt : (K : ℝ) / 2 * (p.1 + p.2) < K := by nlinarith
  have hnn : 0 ≤ (K : ℝ) / 2 * (p.1 + p.2) :=
    mul_nonneg (div_nonneg hKpos.le zero_le_two) (add_nonneg hp.1.1 hp.2.1)
  have hfl : ⌊(K : ℝ) / 2 * (p.1 + p.2)⌋₊ < K := (Nat.floor_lt hnn).mpr hlt
  simp [sliceIndex, min_eq_left (Nat.le_sub_one_of_lt hfl)]

/-- Quantized slice-chain reduction for `IsCb1PosSquareDensity ρ`: given $\eta > 0$, there exist
grid parameters $K, M \ge 1$ and a Lipschitz constant $L_\rho$ (independent of $R$ and $S$) such
that every valid `IsSliceChainTemplate K M T` has total box density-upper-bound variational sum
at most $K_\rho + \eta / 2$, every box density bound dominates $\rho$ on the box, and whenever
$\mathrm{LIS}_{\mathrm{fin}}(S) \ge \sqrt{R}(K_\rho + \eta)$ for $S \subset [0, 1)^2$, some
valid template box $(T, s, b)$ captures at least $\sqrt{R}(2\sqrt{B_b \Delta x \Delta y} +
\eta / (2K))$ points of $S$. -/
theorem exists_slice_chain_upper_bound {ρ : ℝ × ℝ → ℝ} (hρ : IsCb1PosSquareDensity ρ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (K M : ℕ) (L_ρ : ℝ≥0), 1 ≤ K ∧ 1 ≤ M ∧
      LipschitzOnWith L_ρ ρ closedUnitSquare ∧
      (∀ T : SliceChainTemplate K M, IsSliceChainTemplate K M T →
        (∑ s : Fin K, match T s with
          | none => 0
          | some b =>
              2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
                (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
                (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M))) ≤
          variationalSquareLISConst ρ + η / 2) ∧
      (∀ b : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1),
        b.1.val < b.2.1.val → b.2.2.1.val < b.2.2.2.val → b.2.1.val ≤ M → b.2.2.2.val ≤ M →
        0 < sliceChainBoxDensityBound ρ L_ρ M b ∧
        ∀ p ∈ sliceChainTemplateBox M b, ρ p ≤ sliceChainBoxDensityBound ρ L_ρ M b) ∧
      (∀ {R : ℝ} {S : Finset (ℝ × ℝ)}, 0 ≤ R →
        (∀ p ∈ S, p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) →
        Real.sqrt R * (variationalSquareLISConst ρ + η) ≤ (finsetPointLIS S : ℝ) →
        ∃ (T : SliceChainTemplate K M) (s : Fin K)
          (b : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1)),
          IsSliceChainTemplate K M T ∧ T s = some b ∧
          Real.sqrt R *
            (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
              (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
              (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)) + η / (2 * K)) ≤
            (finsetPointLIS
              (by classical exact S.filter (· ∈ sliceChainTemplateBox M b)) : ℝ)) := by
  classical
  obtain ⟨c_min, hc_min, hρ_low⟩ := hρ.2.1
  obtain ⟨L_ρ, hLip⟩ := hρ.exists_lipschitzOnWith
  have hKρ_pos : 0 < variationalSquareLISConst ρ := hρ.variationalSquareLISConst_pos
  let θ : ℝ := variationalSquareLISConst ρ / (variationalSquareLISConst ρ + η / 2)
  have hθ_pos : 0 < θ := div_pos hKρ_pos (by positivity)
  have hθ_lt1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hη])
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  let K : ℕ := ⌈8 * (L_ρ : ℝ) / (c_min * (1 - θ))⌉₊ + 1
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  let M : ℕ := max ⌈2 * (L_ρ : ℝ) * ((K : ℝ) + 8) / (c_min * (1 - θ))⌉₊
    ⌈2 * (K : ℝ) / (1 - θ)⌉₊ + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have h_4K : (L_ρ : ℝ) * (4 / (K : ℝ)) ≤ c_min * (1 - θ) / 2 := by
    have hK_ge : 8 * (L_ρ : ℝ) / (c_min * (1 - θ)) ≤ K :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ (mul_pos hc_min h1θ_pos)] at hK_ge
    rw [mul_div_assoc', div_le_div_iff₀ hKpos zero_lt_two]
    linarith only [hK_ge]
  have h_KM : (L_ρ : ℝ) * (((K : ℝ) + 8) / M) ≤ c_min * (1 - θ) / 2 := by
    have hM_ge : 2 * (L_ρ : ℝ) * ((K : ℝ) + 8) / (c_min * (1 - θ)) ≤ M :=
      (Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_left _ _)).trans
        (Nat.cast_le.mpr (Nat.le_succ _)))
    rw [div_le_iff₀ (mul_pos hc_min h1θ_pos)] at hM_ge
    rw [mul_div_assoc', div_le_div_iff₀ hMpos zero_lt_two]
    linarith only [hM_ge]
  have hδ_bound : (L_ρ : ℝ) * (4 / (K : ℝ) + ((K : ℝ) + 8) / M) ≤ c_min * (1 - θ) := by
    calc (L_ρ : ℝ) * (4 / (K : ℝ) + ((K : ℝ) + 8) / M)
        = (L_ρ : ℝ) * (4 / (K : ℝ)) + (L_ρ : ℝ) * (((K : ℝ) + 8) / M) := mul_add ..
      _ ≤ c_min * (1 - θ) / 2 + c_min * (1 - θ) / 2 := add_le_add h_4K h_KM
      _ = c_min * (1 - θ) := add_halves _
  have hMK_sq : θ ≤ ((M : ℝ) / ((M : ℝ) + K)) ^ 2 := by
    have hM_ge : 2 * (K : ℝ) / (1 - θ) ≤ M :=
      (Nat.le_ceil _).trans ((Nat.cast_le.mpr (le_max_right _ _)).trans
        (Nat.cast_le.mpr (Nat.le_succ _)))
    rw [div_le_iff₀ h1θ_pos] at hM_ge
    have h1 : θ ≤ 1 - 2 * (K : ℝ) / M := by
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hMpos]
      linarith only [hM_ge]
    have h2 : 1 - 2 * (K : ℝ) / M ≤ ((M : ℝ) / ((M : ℝ) + K)) ^ 2 := by
      have hMK_pos : 0 < (M : ℝ) + K := by positivity
      rw [one_sub_div hMpos.ne', div_pow, div_le_div_iff₀ hMpos (sq_pos_of_pos hMK_pos)]
      have hdiff : (M : ℝ) * (M : ℝ) ^ 2 - ((M : ℝ) - 2 * K) * ((M : ℝ) + K) ^ 2 =
          3 * (K : ℝ) ^ 2 * M + 2 * (K : ℝ) ^ 3 := by ring
      have hnn : 0 ≤ 3 * (K : ℝ) ^ 2 * M + 2 * (K : ℝ) ^ 3 := by positivity
      linarith only [hdiff, hnn]
    exact h1.trans h2
  have hKρ_div : variationalSquareLISConst ρ / θ = variationalSquareLISConst ρ + η / 2 := by
    dsimp [θ]
    field_simp [hKρ_pos.ne']
  refine ⟨K, M, L_ρ, hK1, hM1, hLip, ?_, ?_, ?_⟩
  · intro T hT
    exact hKρ_div ▸ template_sum_le_upper hρ hLip hK1 hM1 hc_min hρ_low hθ_pos hθ_lt1
      hδ_bound hMK_sq T hT
  · intro b hax hbx hbxM hbyM
    have hpr_sq : ((b.1.val : ℝ) / M, (b.2.2.1.val : ℝ) / M) ∈ closedUnitSquare :=
      mem_closedUnitSquare.mpr
        ⟨⟨div_nonneg (Nat.cast_nonneg _) hMpos.le,
            (div_le_one hMpos).mpr (by exact_mod_cast hax.le.trans hbxM)⟩,
         ⟨div_nonneg (Nat.cast_nonneg _) hMpos.le,
            (div_le_one hMpos).mpr (by exact_mod_cast hbx.le.trans hbyM)⟩⟩
    refine ⟨lt_of_lt_of_le hc_min ((hρ_low _ hpr_sq).trans (by
      rw [sliceChainBoxDensityBound_def]
      have hnn : 0 ≤ (L_ρ : ℝ) *
          (((b.2.1.val - b.1.val : ℕ) : ℝ) / M + ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M) := by
        positivity
      linarith only [hnn])),
      fun p hp ↦ ?_⟩
    rw [sliceChainTemplateBox_def, mem_prod, mem_Ico, mem_Ico] at hp
    have hp_sq : p ∈ closedUnitSquare := mem_closedUnitSquare.mpr
      ⟨⟨(div_nonneg (Nat.cast_nonneg _) hMpos.le).trans hp.1.1,
          hp.1.2.le.trans ((div_le_one hMpos).mpr (Nat.cast_le.mpr hbxM))⟩,
       ⟨(div_nonneg (Nat.cast_nonneg _) hMpos.le).trans hp.2.1,
          hp.2.2.le.trans ((div_le_one hMpos).mpr (Nat.cast_le.mpr hbyM))⟩⟩
    have hdist : dist p ((b.1.val : ℝ) / M, (b.2.2.1.val : ℝ) / M) ≤
        ((b.2.1.val - b.1.val : ℕ) : ℝ) / M + ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M := by
      have hx_sub : ((b.2.1.val - b.1.val : ℕ) : ℝ) = (b.2.1.val : ℝ) - b.1.val :=
          Nat.cast_sub hax.le
      have hy_sub : ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) = (b.2.2.2.val : ℝ) - b.2.2.1.val :=
        Nat.cast_sub hbx.le
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.1.1),
        abs_of_nonneg (sub_nonneg.mpr hp.2.1), hx_sub, hy_sub, sub_div, sub_div]
      refine max_le ?_ ?_ <;> linarith only [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have hlip := hLip.dist_le_mul p hp_sq ((b.1.val : ℝ) / M, (b.2.2.1.val : ℝ) / M) hpr_sq
    rw [Real.dist_eq] at hlip
    rw [sliceChainBoxDensityBound_def]
    have h1 := (abs_sub_le_iff.mp hlip).1
    have h2 := mul_le_mul_of_nonneg_left hdist L_ρ.coe_nonneg
    linarith only [h1, h2]
  · intro R S hR hS_box hLIS
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · let b₀ : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1) :=
        (⟨0, Nat.succ_pos M⟩, ⟨1, Nat.succ_lt_succ hM1⟩,
         ⟨0, Nat.succ_pos M⟩, ⟨1, Nat.succ_lt_succ hM1⟩)
      let T₀ : SliceChainTemplate K M := fun s ↦ if s.val = 0 then some b₀ else none
      have hT₀ : IsSliceChainTemplate K M T₀ := by
        refine ⟨⟨⟨0, hK1⟩, by simp [T₀]⟩, fun s b hb ↦ ?_, fun s₁ s₂ b₁ b₂ hs12 hb1 hb2 ↦ ?_⟩
        · dsimp [T₀] at hb
          split_ifs at hb with hs
          obtain rfl := Option.some.inj hb
          refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, hM1, hM1, ?_⟩
          simp only [b₀, Nat.sub_zero, Nat.cast_one]
          have h2K : (0 : ℝ) ≤ 2 / (K : ℝ) := by positivity
          have h4M : (1 : ℝ) / M + 1 / M ≤ 4 / (M : ℝ) := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right (by norm_num) hMpos.le
          linarith only [h2K, h4M]
        · dsimp [T₀] at hb1 hb2
          split_ifs at hb1 with hs1
          split_ifs at hb2 with hs2
          exact absurd (Fin.ext (hs1.trans hs2.symm)) hs12.ne
      refine ⟨T₀, ⟨0, hK1⟩, b₀, hT₀, by simp [T₀], ?_⟩
      simp only [Real.sqrt_zero, zero_mul, Nat.cast_nonneg]
    · have hC_pos : 0 < finsetPointLIS S := by
        have hpos : (0 : ℝ) < Real.sqrt R * (variationalSquareLISConst ρ + η) :=
          mul_pos (Real.sqrt_pos.mpr hR_pos) (by positivity)
        exact_mod_cast hpos.trans_le hLIS
      obtain ⟨C, hCS, hCc, hCcard⟩ := exists_isPlanarChain_card_eq S
      rw [isPlanarChain_iff] at hCc
      have hC_ne : C.Nonempty := Finset.card_pos.mp (hCcard ▸ hC_pos)
      let C_s : Fin K → Finset (ℝ × ℝ) := fun s ↦ C.filter (fun p ↦ sliceIndex hK1 p = s)
      have hC_part : C.card = ∑ s : Fin K, (C_s s).card := by
        have huniv : C = Finset.univ.biUnion C_s := by
          ext p; simp [C_s]
        conv_lhs => rw [huniv]
        rw [Finset.card_biUnion]
        intro s₁ _ s₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦
          hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      let quantBox : Finset (ℝ × ℝ) →
          Option (Fin (M + 1) × Fin (M + 1) × Fin (M + 1) × Fin (M + 1)) := fun A ↦
        if hA : A.Nonempty then
          if hsub : A ⊆ S then
            let xlo := A.inf' hA Prod.fst
            let xhi := A.sup' hA Prod.fst
            let ylo := A.inf' hA Prod.snd
            let yhi := A.sup' hA Prod.snd
            have hxmin_mem : xlo ∈ Ico (0 : ℝ) 1 := by
              obtain ⟨p, hp, hp_eq⟩ := A.exists_mem_eq_inf' hA Prod.fst
              simpa [xlo, hp_eq] using (mem_prod.mp (hS_box p (hsub hp))).1
            have hxmax_mem : xhi ∈ Ico (0 : ℝ) 1 := by
              obtain ⟨p, hp, hp_eq⟩ := A.exists_mem_eq_sup' hA Prod.fst
              simpa [xhi, hp_eq] using (mem_prod.mp (hS_box p (hsub hp))).1
            have hymin_mem : ylo ∈ Ico (0 : ℝ) 1 := by
              obtain ⟨p, hp, hp_eq⟩ := A.exists_mem_eq_inf' hA Prod.snd
              simpa [ylo, hp_eq] using (mem_prod.mp (hS_box p (hsub hp))).2
            have hymax_mem : yhi ∈ Ico (0 : ℝ) 1 := by
              obtain ⟨p, hp, hp_eq⟩ := A.exists_mem_eq_sup' hA Prod.snd
              simpa [yhi, hp_eq] using (mem_prod.mp (hS_box p (hsub hp))).2
            have ax_lt : ⌊(M : ℝ) * xlo⌋₊ < M + 1 := Nat.lt_succ_of_lt
              ((Nat.floor_lt (mul_nonneg hMpos.le hxmin_mem.1)).mpr
                ((mul_lt_mul_of_pos_left hxmin_mem.2 hMpos).trans_eq (mul_one _)))
            have bx_lt : ⌊(M : ℝ) * xhi⌋₊ + 1 < M + 1 := Nat.succ_lt_succ
              ((Nat.floor_lt (mul_nonneg hMpos.le hxmax_mem.1)).mpr
                ((mul_lt_mul_of_pos_left hxmax_mem.2 hMpos).trans_eq (mul_one _)))
            have ay_lt : ⌊(M : ℝ) * ylo⌋₊ < M + 1 := Nat.lt_succ_of_lt
              ((Nat.floor_lt (mul_nonneg hMpos.le hymin_mem.1)).mpr
                ((mul_lt_mul_of_pos_left hymin_mem.2 hMpos).trans_eq (mul_one _)))
            have by_lt : ⌊(M : ℝ) * yhi⌋₊ + 1 < M + 1 := Nat.succ_lt_succ
              ((Nat.floor_lt (mul_nonneg hMpos.le hymax_mem.1)).mpr
                ((mul_lt_mul_of_pos_left hymax_mem.2 hMpos).trans_eq (mul_one _)))
            some (⟨⌊(M : ℝ) * xlo⌋₊, ax_lt⟩, ⟨⌊(M : ℝ) * xhi⌋₊ + 1, bx_lt⟩,
                  ⟨⌊(M : ℝ) * ylo⌋₊, ay_lt⟩, ⟨⌊(M : ℝ) * yhi⌋₊ + 1, by_lt⟩)
          else none
        else none
      let T : SliceChainTemplate K M := fun s ↦ quantBox (C_s s)
      have hCs_sub : ∀ s : Fin K, C_s s ⊆ S := fun s ↦
        (Finset.filter_subset _ _).trans hCS
      have hT_some : ∀ s : Fin K, ∀ hne : (C_s s).Nonempty,
          ∃ b, T s = some b ∧ (∀ p ∈ C_s s, p ∈ sliceChainTemplateBox M b) ∧
            b.1.val = ⌊(M : ℝ) * ((C_s s).inf' hne Prod.fst)⌋₊ ∧
            b.2.1.val = ⌊(M : ℝ) * ((C_s s).sup' hne Prod.fst)⌋₊ + 1 ∧
            b.2.2.1.val = ⌊(M : ℝ) * ((C_s s).inf' hne Prod.snd)⌋₊ ∧
            b.2.2.2.val = ⌊(M : ℝ) * ((C_s s).sup' hne Prod.snd)⌋₊ + 1 := by
        intro s hne
        dsimp [T, quantBox]
        simp only [hne, hCs_sub s, ↓reduceDIte]
        refine ⟨_, rfl, fun p hp ↦ ?_, rfl, rfl, rfl, rfl⟩
        simp only [sliceChainTemplateBox_def, mem_prod, mem_Ico]
        have hp_box := hS_box p (hCs_sub s hp)
        rw [mem_prod, mem_Ico, mem_Ico] at hp_box
        have hx_lo : (C_s s).inf' hne Prod.fst ≤ p.1 := Finset.inf'_le Prod.fst hp
        have hx_hi : p.1 ≤ (C_s s).sup' hne Prod.fst := Finset.le_sup' Prod.fst hp
        have hy_lo : (C_s s).inf' hne Prod.snd ≤ p.2 := Finset.inf'_le Prod.snd hp
        have hy_hi : p.2 ≤ (C_s s).sup' hne Prod.snd := Finset.le_sup' Prod.snd hp
        have hxmin_nn : 0 ≤ (C_s s).inf' hne Prod.fst := by
          obtain ⟨q, hq, hq_eq⟩ := (C_s s).exists_mem_eq_inf' hne Prod.fst
          simpa [hq_eq] using (mem_prod.mp (hS_box q (hCs_sub s hq))).1.1
        have hymin_nn : 0 ≤ (C_s s).inf' hne Prod.snd := by
          obtain ⟨q, hq, hq_eq⟩ := (C_s s).exists_mem_eq_inf' hne Prod.snd
          simpa [hq_eq] using (mem_prod.mp (hS_box q (hCs_sub s hq))).2.1
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [div_le_iff₀ hMpos]
          exact (Nat.floor_le (mul_nonneg hMpos.le hxmin_nn)).trans
            ((mul_le_mul_of_nonneg_left hx_lo hMpos.le).trans_eq (mul_comm _ _))
        · rw [lt_div_iff₀ hMpos]
          have hlt : (M : ℝ) * p.1 < (⌊(M : ℝ) * (C_s s).sup' hne Prod.fst⌋₊ : ℝ) + 1 :=
            (mul_le_mul_of_nonneg_left hx_hi hMpos.le).trans_lt (Nat.lt_floor_add_one _)
          simpa [mul_comm p.1 (M : ℝ)] using hlt
        · rw [div_le_iff₀ hMpos]
          exact (Nat.floor_le (mul_nonneg hMpos.le hymin_nn)).trans
            ((mul_le_mul_of_nonneg_left hy_lo hMpos.le).trans_eq (mul_comm _ _))
        · rw [lt_div_iff₀ hMpos]
          have hlt : (M : ℝ) * p.2 < (⌊(M : ℝ) * (C_s s).sup' hne Prod.snd⌋₊ : ℝ) + 1 :=
            (mul_le_mul_of_nonneg_left hy_hi hMpos.le).trans_lt (Nat.lt_floor_add_one _)
          simpa [mul_comm p.2 (M : ℝ)] using hlt
      have hT : IsSliceChainTemplate K M T := by
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨p₀, hp₀⟩ := hC_ne
          refine ⟨sliceIndex hK1 p₀, ?_⟩
          have hne : (C_s (sliceIndex hK1 p₀)).Nonempty :=
            ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
          obtain ⟨b, hb, _⟩ := hT_some (sliceIndex hK1 p₀) hne
          rw [hb]; rfl
        · intro s b hb
          have hne : (C_s s).Nonempty := by
            by_contra h
            dsimp [T, quantBox] at hb
            simp only [h, ↓reduceDIte] at hb
            cases hb
          obtain ⟨b', hb', _, hax, hbx, hay, hby⟩ := hT_some s hne
          rw [hb] at hb'
          obtain rfl := Option.some.inj hb'
          obtain ⟨pxmin, hpxmin_mem, hpxmin_eq⟩ := (C_s s).exists_mem_eq_inf' hne Prod.fst
          obtain ⟨pxmax, hpxmax_mem, hpxmax_eq⟩ := (C_s s).exists_mem_eq_sup' hne Prod.fst
          obtain ⟨pymin, hpymin_mem, hpymin_eq⟩ := (C_s s).exists_mem_eq_inf' hne Prod.snd
          obtain ⟨pymax, hpymax_mem, hpymax_eq⟩ := (C_s s).exists_mem_eq_sup' hne Prod.snd
          have hpxmin_box := hS_box pxmin (hCs_sub s hpxmin_mem)
          have hpxmax_box := hS_box pxmax (hCs_sub s hpxmax_mem)
          have hpymin_box := hS_box pymin (hCs_sub s hpymin_mem)
          have hpymax_box := hS_box pymax (hCs_sub s hpymax_mem)
          simp only [mem_prod, mem_Ico] at hpxmin_box hpxmax_box hpymin_box hpymax_box
          have hax_lt : b.1.val < b.2.1.val := by
            rw [hax, hbx]
            exact Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left
              ((Finset.inf'_le Prod.fst hpxmax_mem).trans (Finset.le_sup' Prod.fst hpxmax_mem))
              hMpos.le))
          have hay_lt : b.2.2.1.val < b.2.2.2.val := by
            rw [hay, hby]
            exact Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left
              ((Finset.inf'_le Prod.snd hpymax_mem).trans (Finset.le_sup' Prod.snd hpymax_mem))
              hMpos.le))
          have hbx_M : b.2.1.val ≤ M := by
            rw [hbx, hpxmax_eq]
            exact (Nat.floor_lt (mul_nonneg hMpos.le hpxmax_box.1.1)).mpr
              ((mul_lt_mul_of_pos_left hpxmax_box.1.2 hMpos).trans_eq (mul_one _))
          have hby_M : b.2.2.2.val ≤ M := by
            rw [hby, hpymax_eq]
            exact (Nat.floor_lt (mul_nonneg hMpos.le hpymax_box.2.1)).mpr
              ((mul_lt_mul_of_pos_left hpymax_box.2.2 hMpos).trans_eq (mul_one _))
          have hs_p : ∀ p ∈ C_s s, 2 * (s.val : ℝ) / K ≤ p.1 + p.2 ∧
              p.1 + p.2 < 2 * ((s.val : ℝ) + 1) / K := fun p hp ↦ by
            have hp_box := hS_box p (hCs_sub s hp)
            have hsl := (Finset.mem_filter.mp hp).2
            have hsl_val := hsl ▸ sliceIndex_val_eq hK1 hp_box
            have hnn : 0 ≤ (K : ℝ) / 2 * (p.1 + p.2) := by
              simp only [mem_prod, mem_Ico] at hp_box
              exact mul_nonneg (div_nonneg hKpos.le zero_le_two)
                (add_nonneg hp_box.1.1 hp_box.2.1)
            have h1 : (s.val : ℝ) ≤ (K : ℝ) / 2 * (p.1 + p.2) := hsl_val ▸ Nat.floor_le hnn
            have h2 : (K : ℝ) / 2 * (p.1 + p.2) < (s.val : ℝ) + 1 :=
                hsl_val ▸ Nat.lt_floor_add_one _
            constructor
            · rw [div_le_iff₀ hKpos]; linarith only [h1]
            · rw [lt_div_iff₀ hKpos]; linarith only [h2]
          have hchain_order : ∀ p q : ℝ × ℝ, p ∈ C_s s → q ∈ C_s s → p.1 ≤ q.1 → p.2 ≤ q.2 :=
            fun p q hp hq hpq ↦ by
              rcases eq_or_ne p q with rfl | hne_pq
              · exact le_rfl
              · rcases hCc p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hne_pq with
                  ⟨_, h2⟩ | ⟨h1, _⟩
                · exact h2.le
                · exact absurd h1 (not_lt.mpr hpq)
          have h_xy_spread : (pxmax.1 - pxmin.1) + (pymax.2 - pymin.2) < 2 / (K : ℝ) := by
            have hx_pair : pymax.1 ≤ pxmax.1 := by
              rw [← hpxmax_eq]; exact Finset.le_sup' Prod.fst hpymax_mem
            have hy_le : pymax.2 ≤ pxmax.2 :=
              hchain_order pymax pxmax hpymax_mem hpxmax_mem hx_pair
            have hmin_x : pxmin.1 ≤ pymin.1 := by
              rw [← hpxmin_eq]; exact Finset.inf'_le Prod.fst hpymin_mem
            have hmin_y : pxmin.2 ≤ pymin.2 :=
              hchain_order pxmin pymin hpxmin_mem hpymin_mem hmin_x
            have hsum_lo := (hs_p pxmin hpxmin_mem).1
            have hsum_hi := (hs_p pxmax hpxmax_mem).2
            have heq_two : 2 * ((s.val : ℝ) + 1) / K - 2 * (s.val : ℝ) / K = 2 / (K : ℝ) := by ring
            linarith only [hy_le, hmin_y, hsum_lo, hsum_hi, heq_two]
          have hbox_dx : ((b.2.1.val - b.1.val : ℕ) : ℝ) / M < (pxmax.1 - pxmin.1) +
              2 / (M : ℝ) := by
            have hsub : ((b.2.1.val - b.1.val : ℕ) : ℝ) = (b.2.1.val : ℝ) - b.1.val :=
              Nat.cast_sub hax_lt.le
            rw [hsub, hax, hbx, div_lt_iff₀ hMpos]
            push_cast [hpxmin_eq, hpxmax_eq]
            have hup : (⌊(M : ℝ) * pxmax.1⌋₊ : ℝ) + 1 ≤ (M : ℝ) * pxmax.1 + 1 := by
              have hfl := Nat.floor_le (mul_nonneg hMpos.le hpxmax_box.1.1)
              linarith only [hfl]
            have hlo : (M : ℝ) * pxmin.1 - 1 < (⌊(M : ℝ) * pxmin.1⌋₊ : ℝ) := by
              have hlt := Nat.lt_floor_add_one ((M : ℝ) * pxmin.1)
              linarith only [hlt]
            have heq_rhs : (pxmax.1 - pxmin.1 + 2 / (M : ℝ)) * (M : ℝ) =
                (M : ℝ) * pxmax.1 + 1 - ((M : ℝ) * pxmin.1 - 1) := by
              field_simp [hMpos.ne']; ring
            rw [heq_rhs]
            linarith only [hup, hlo]
          have hbox_dy : ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M <
              (pymax.2 - pymin.2) + 2 / (M : ℝ) := by
            have hsub : ((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) = (b.2.2.2.val : ℝ) - b.2.2.1.val :=
              Nat.cast_sub hay_lt.le
            rw [hsub, hay, hby, div_lt_iff₀ hMpos]
            push_cast [hpymin_eq, hpymax_eq]
            have hup : (⌊(M : ℝ) * pymax.2⌋₊ : ℝ) + 1 ≤ (M : ℝ) * pymax.2 + 1 := by
              have hfl := Nat.floor_le (mul_nonneg hMpos.le hpymax_box.2.1)
              linarith only [hfl]
            have hlo : (M : ℝ) * pymin.2 - 1 < (⌊(M : ℝ) * pymin.2⌋₊ : ℝ) := by
              have hlt := Nat.lt_floor_add_one ((M : ℝ) * pymin.2)
              linarith only [hlt]
            have heq_rhs : (pymax.2 - pymin.2 + 2 / (M : ℝ)) * (M : ℝ) =
                (M : ℝ) * pymax.2 + 1 - ((M : ℝ) * pymin.2 - 1) := by
              field_simp [hMpos.ne']; ring
            rw [heq_rhs]
            linarith only [hup, hlo]
          have hfour : (2 : ℝ) / M + 2 / M = 4 / M := by ring
          refine ⟨hax_lt, hay_lt, hbx_M, hby_M, ?_⟩
          linarith only [h_xy_spread, hbox_dx, hbox_dy, hfour]
        · intro s₁ s₂ b₁ b₂ hs12 hb1 hb2
          have hne₁ : (C_s s₁).Nonempty := by
            by_contra h
            dsimp [T, quantBox] at hb1
            simp only [h, ↓reduceDIte] at hb1
            cases hb1
          have hne₂ : (C_s s₂).Nonempty := by
            by_contra h
            dsimp [T, quantBox] at hb2
            simp only [h, ↓reduceDIte] at hb2
            cases hb2
          obtain ⟨b₁', hb₁', _, _, hbx1, _, hby1⟩ := hT_some s₁ hne₁
          obtain ⟨b₂', hb₂', _, hax2, _, hay2, _⟩ := hT_some s₂ hne₂
          rw [hb1] at hb₁'; obtain rfl := Option.some.inj hb₁'
          rw [hb2] at hb₂'; obtain rfl := Option.some.inj hb₂'
          obtain ⟨pxmax, hpxmax_mem, hpxmax_eq⟩ := (C_s s₁).exists_mem_eq_sup' hne₁ Prod.fst
          obtain ⟨pymax, hpymax_mem, hpymax_eq⟩ := (C_s s₁).exists_mem_eq_sup' hne₁ Prod.snd
          obtain ⟨pxmin, hpxmin_mem, hpxmin_eq⟩ := (C_s s₂).exists_mem_eq_inf' hne₂ Prod.fst
          obtain ⟨pymin, hpymin_mem, hpymin_eq⟩ := (C_s s₂).exists_mem_eq_inf' hne₂ Prod.snd
          have hslice_lt : ∀ p ∈ C_s s₁, ∀ q ∈ C_s s₂, p.1 < q.1 ∧ p.2 < q.2 := by
            intro p hp q hq
            have hp_box := hS_box p (hCs_sub s₁ hp)
            have hq_box := hS_box q (hCs_sub s₂ hq)
            have hsl₁ := (Finset.mem_filter.mp hp).2 ▸ sliceIndex_val_eq hK1 hp_box
            have hsl₂ := (Finset.mem_filter.mp hq).2 ▸ sliceIndex_val_eq hK1 hq_box
            have hnn_q : 0 ≤ (K : ℝ) / 2 * (q.1 + q.2) := by
              simp only [mem_prod, mem_Ico] at hq_box
              exact mul_nonneg (div_nonneg hKpos.le zero_le_two)
                (add_nonneg hq_box.1.1 hq_box.2.1)
            have hp_up : (K : ℝ) / 2 * (p.1 + p.2) < (s₁.val : ℝ) + 1 :=
              hsl₁ ▸ Nat.lt_floor_add_one _
            have hq_lo : (s₂.val : ℝ) ≤ (K : ℝ) / 2 * (q.1 + q.2) := hsl₂ ▸ Nat.floor_le hnn_q
            have hs12_r : (s₁.val : ℝ) + 1 ≤ s₂.val := by exact_mod_cast hs12
            have h2K_pos : 0 < (K : ℝ) / 2 := by positivity
            have hsum_lt : p.1 + p.2 < q.1 + q.2 :=
              lt_of_mul_lt_mul_left (by linarith only [hp_up, hq_lo, hs12_r]) h2K_pos.le
            have hpq_ne : p ≠ q := fun h ↦ by subst h; linarith only [hsum_lt]
            rcases hCc p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq_ne with
              h | h
            · exact h
            · linarith only [hsum_lt, h.1, h.2]
          have hx_ord : (C_s s₁).sup' hne₁ Prod.fst < (C_s s₂).inf' hne₂ Prod.fst := by
            rw [hpxmax_eq, hpxmin_eq]
            exact (hslice_lt pxmax hpxmax_mem pxmin hpxmin_mem).1
          have hy_ord : (C_s s₁).sup' hne₁ Prod.snd < (C_s s₂).inf' hne₂ Prod.snd := by
            rw [hpymax_eq, hpymin_eq]
            exact (hslice_lt pymax hpymax_mem pymin hpymin_mem).2
          rw [hbx1, hax2, hby1, hay2]
          exact ⟨Nat.add_le_add_right
              (Nat.floor_mono (mul_le_mul_of_nonneg_left hx_ord.le hMpos.le)) 1,
            Nat.add_le_add_right
              (Nat.floor_mono (mul_le_mul_of_nonneg_left hy_ord.le hMpos.le)) 1⟩
      let S_act : Finset (Fin K) := Finset.univ.filter (fun s ↦ (T s).isSome)
      have hS_ne : S_act.Nonempty := by
        obtain ⟨s, hs⟩ := hT.1
        exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
      let lhsTerm : Fin K → ℝ := fun s ↦ match T s with
        | none => 0
        | some b => (finsetPointLIS (S.filter (· ∈ sliceChainTemplateBox M b)) : ℝ)
      let rhsTerm : Fin K → ℝ := fun s ↦ match T s with
        | none => 0
        | some b => Real.sqrt R *
            (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
              (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
              (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)) + η / (2 * K))
      have hsum_lhs : Real.sqrt R * (variationalSquareLISConst ρ + η) ≤
          ∑ s ∈ S_act, lhsTerm s := by
        have hpart_le : (C.card : ℝ) ≤ ∑ s ∈ S_act, lhsTerm s := by
          rw [hC_part]
          push_cast
          have hsub_act : ∑ s : Fin K, ((C_s s).card : ℝ) = ∑ s ∈ S_act, ((C_s s).card : ℝ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
            simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
              Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
            have hemp : ¬ (C_s s).Nonempty := fun hne ↦ by
              obtain ⟨b, hb, _⟩ := hT_some s hne
              rw [hb] at hs; cases hs
            rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
          rw [hsub_act]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hne : (C_s s).Nonempty := by
            by_contra h
            have hs' := (Finset.mem_filter.mp hs).2
            dsimp [T, quantBox] at hs'
            simp only [h, ↓reduceDIte] at hs'
            simp at hs'
          obtain ⟨b, hb, hbox, _⟩ := hT_some s hne
          have hle_c : (C_s s).card ≤
              finsetPointLIS (S.filter (· ∈ sliceChainTemplateBox M b)) :=
            card_le_finsetPointLIS
              (Finset.subset_iff.mpr fun p hp ↦
                Finset.mem_filter.mpr ⟨hCs_sub s hp, hbox p hp⟩)
              ((isPlanarChain_iff _).mpr fun p hp q hq hpq ↦
                hCc p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq)
          dsimp [lhsTerm]
          rw [hb]
          exact Nat.cast_le.mpr hle_c
        exact hLIS.trans (by exact_mod_cast (hCcard ▸ hpart_le))
      have hsum_rhs : ∑ s ∈ S_act, rhsTerm s ≤
          Real.sqrt R * (variationalSquareLISConst ρ + η) := by
        have hsplit : ∑ s ∈ S_act, rhsTerm s =
            Real.sqrt R * (∑ s : Fin K, match T s with
              | none => 0
              | some b =>
                  2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
                    (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
                    (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M))) +
            (S_act.card : ℝ) * (Real.sqrt R * (η / (2 * K))) := by
          have h1 : ∑ s ∈ S_act, rhsTerm s =
              (∑ s ∈ S_act, match T s with
                | none => 0
                | some b => Real.sqrt R * (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
                    (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
                    (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)))) +
              (∑ _s ∈ S_act, Real.sqrt R * (η / (2 * K))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hs_some := (Finset.mem_filter.mp hs).2
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs_some
            simp only [rhsTerm, hb, mul_add]
          have h2 : ∑ s ∈ S_act, (match T s with
                | none => 0
                | some b => Real.sqrt R * (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
                    (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
                    (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)))) =
              Real.sqrt R * ∑ s : Fin K, (match T s with
                | none => 0
                | some b => 2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
                    (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
                    (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M))) := by
            have hf : (∑ s ∈ S_act, (match T s with
                | none => 0
                | some b => Real.sqrt R * (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
                    (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
                    (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M))))) =
                ∑ s : Fin K, (match T s with
                | none => 0
                | some b => Real.sqrt R * (2 * Real.sqrt (sliceChainBoxDensityBound ρ L_ρ M b *
                    (((b.2.1.val - b.1.val : ℕ) : ℝ) / M) *
                    (((b.2.2.2.val - b.2.2.1.val : ℕ) : ℝ) / M)))) := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_
              simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
                Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
              rw [hs]
            rw [hf, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            cases hTs : T s <;> simp
          rw [h1, h2, Finset.sum_const, nsmul_eq_mul]
        have hup := hKρ_div ▸ template_sum_le_upper hρ hLip hK1 hM1 hc_min hρ_low hθ_pos
          hθ_lt1 hδ_bound hMK_sq T hT
        have hS_le_K : (S_act.card : ℝ) ≤ K := by
          exact_mod_cast (S_act.card_le_univ).trans (by simp)
        have hterm2 : (S_act.card : ℝ) * (Real.sqrt R * (η / (2 * K))) ≤
            Real.sqrt R * (η / 2) := by
          calc (S_act.card : ℝ) * (Real.sqrt R * (η / (2 * K)))
              ≤ (K : ℝ) * (Real.sqrt R * (η / (2 * K))) :=
                mul_le_mul_of_nonneg_right hS_le_K (by positivity)
            _ = Real.sqrt R * (η / 2) := by field_simp [hKpos.ne']
        have hterm1 := mul_le_mul_of_nonneg_left hup (Real.sqrt_nonneg R)
        have heq_goal : Real.sqrt R * (variationalSquareLISConst ρ + η / 2) +
            Real.sqrt R * (η / 2) = Real.sqrt R * (variationalSquareLISConst ρ + η) := by ring
        linarith only [hsplit, hterm1, hterm2, heq_goal]
      have hex_ge : ∃ s ∈ S_act, rhsTerm s ≤ lhsTerm s := by
        by_contra! hlt_all
        have hlt_sum := Finset.sum_lt_sum_of_nonempty hS_ne hlt_all
        linarith only [hsum_lhs, hsum_rhs, hlt_sum]
      obtain ⟨s, hs, hle⟩ := hex_ge
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hs).2
      refine ⟨T, s, b, hT, hb, ?_⟩
      simpa [lhsTerm, rhsTerm, hb] using hle

end ProbabilityTheory
