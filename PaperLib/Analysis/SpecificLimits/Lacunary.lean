module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Lacunary and Hyper-Lacunary Positive Real Sequences

A strictly positive real sequence `a : ℕ → ℝ` is *lacunary* (`Real.IsLacunarySeq a`) if its
consecutive ratios `a (m + 1) / a m` are uniformly bounded below by some `q > 1`, and
*hyper-lacunary* (`Real.IsHyperLacunarySeq a`) if `a (m + 1) / a m → +∞` as `m → ∞`.

Lacunary growth forces geometric prefix-sum bounds
`∑ m ∈ Finset.Icc 1 n, a m ≤ (q / (q - 1)) * a n` (and similarly on `Finset.range (n + 1)`),
while hyper-lacunary growth strengthens this to asymptotic last-term dominance:
`(∑ m ∈ Finset.Ico 1 n, a m) / a n → 0` and `(∑ m ∈ Finset.Icc 1 n, a m) / a n → 1`,
together with the $\ell^2$ analogues `(∑ m ∈ Finset.Icc 1 n, a m ^ 2) / a n ^ 2 → 1` and
`√(∑ m ∈ Finset.Icc 1 n, a m ^ 2) / a n → 1`. Consequently, weighted second moments satisfy
`k * n ^ 2 * ∑ m ∈ Finset.Icc 1 n, a m ^ 2 ≤ ∑ m ∈ Finset.Icc 1 n, m ^ 2 * a m ^ 2`
eventually for every `k < 1` and globally for some `k > 0`, and the final term `a n` eventually
attains the prefix maximum on `Finset.Icc 1 n`. Concrete examples (`q ^ m`, `2 ^ (2 ^ m)`, and
the constant sequence `1`) illustrate the strict inclusion of hyper-lacunary inside lacunary
sequences and the sharpness of the limit `1` versus the geometric limit `2` for `2 ^ m`.

## Main declarations

* `Real.IsLacunarySeq`, `Real.isLacunarySeq_def`, `Real.isLacunarySeq_iff`,
  `Real.isLacunarySeq_iff_div`, `Real.IsLacunarySeq.pos`, `Real.IsLacunarySeq.strictMono`,
  `Real.IsLacunarySeq.shift`, `Real.IsLacunarySeq.const_mul`, `Real.IsLacunarySeq.pow`,
  `Real.IsLacunarySeq.tendsto_atTop`: lacunary positive real sequences and their closure and
  divergence API.
* `Real.IsHyperLacunarySeq`, `Real.isHyperLacunarySeq_def`, `Real.isHyperLacunarySeq_iff`,
  `Real.IsHyperLacunarySeq.pos`, `Real.IsHyperLacunarySeq.shift`,
  `Real.IsHyperLacunarySeq.const_mul`, `Real.IsHyperLacunarySeq.pow`,
  `Real.IsHyperLacunarySeq.eventually_mul_le`,
  `Real.IsHyperLacunarySeq.exists_shift_isLacunarySeq`, `Real.IsHyperLacunarySeq.tendsto_atTop`,
  `Real.IsHyperLacunarySeq.isLacunarySeq_of_lt_succ`: hyper-lacunary positive real sequences and
  their bridge to lacunary sequences.
* `Real.sum_range_succ_le_div_mul_of_mul_le`, `Real.sum_Icc_le_div_mul_of_mul_le`,
  `Real.IsHyperLacunarySeq.tendsto_sum_Ico_div`, `Real.IsHyperLacunarySeq.tendsto_sum_Icc_div`,
  `Real.IsHyperLacunarySeq.tendsto_sum_Icc_sq_div`,
  `Real.IsHyperLacunarySeq.tendsto_sqrt_sum_Icc_sq_div`: geometric prefix-sum bounds and
  hyper-lacunary $\ell^1$ and $\ell^2$ last-term dominance.
* `Real.sum_Icc_sq_nat_eq`, `Real.one_third_mul_sq_mul_le_sum_Icc_sq`,
  `Real.IsHyperLacunarySeq.eventually_mul_sq_sum_Icc_sq_le`,
  `Real.IsHyperLacunarySeq.exists_pos_mul_sq_sum_Icc_sq_le`,
  `Real.IsHyperLacunarySeq.eventually_le_last`, `Real.IsHyperLacunarySeq.eventually_sup'_Icc_eq`:
  classical square-sum identity, hyper-lacunary second-moment lower bounds, and eventual prefix
  maximality.
* `Real.isLacunarySeq_pow`, `Real.not_isHyperLacunarySeq_pow`, `Real.tendsto_sum_Icc_two_pow_div`,
  `Real.isHyperLacunarySeq_two_pow_two_pow`, `Real.isLacunarySeq_two_pow_two_pow`,
  `Real.half_mul_sq_sum_Icc_sq_le_two_pow_two_pow`, `Real.not_isLacunarySeq_const_one`:
  concrete examples, strict separation, and sharpness.

## References

* Christoph Aistleitner, Lorenz Frühwirth, Joscha Prochno, *Diophantine conditions in the law of
  the iterated logarithm for lacunary systems*, arXiv:2310.20257 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace Real

/-! ### Lacunary and hyper-lacunary positive sequences -/

section LacunaryDefs

/-- A sequence `a : ℕ → ℝ` is lacunary if every term is strictly positive and there exists
`q > 1` such that `q * a m ≤ a (m + 1)` for all `m : ℕ`. -/
@[expose] def IsLacunarySeq (a : ℕ → ℝ) : Prop :=
  (∀ m, 0 < a m) ∧ ∃ q, 1 < q ∧ ∀ m, q * a m ≤ a (m + 1)

/-- Unfolding characterization of `Real.IsLacunarySeq`. -/
theorem isLacunarySeq_def (a : ℕ → ℝ) :
    IsLacunarySeq a ↔ (∀ m, 0 < a m) ∧ ∃ q, 1 < q ∧ ∀ m, q * a m ≤ a (m + 1) :=
  Iff.rfl

/-- Characterization of `Real.IsLacunarySeq`. -/
theorem isLacunarySeq_iff {a : ℕ → ℝ} :
    IsLacunarySeq a ↔ (∀ m, 0 < a m) ∧ ∃ q, 1 < q ∧ ∀ m, q * a m ≤ a (m + 1) :=
  Iff.rfl

/-- Ratio characterization of `Real.IsLacunarySeq`: a strictly positive sequence is lacunary if
and only if its consecutive ratios `a (m + 1) / a m` admit a uniform lower bound `q > 1`. -/
theorem isLacunarySeq_iff_div {a : ℕ → ℝ} :
    IsLacunarySeq a ↔ (∀ m, 0 < a m) ∧ ∃ q, 1 < q ∧ ∀ m, q ≤ a (m + 1) / a m := by
  rw [isLacunarySeq_iff]
  refine and_congr_right fun hpos ↦ exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
  exact forall_congr' fun m ↦ (le_div_iff₀ (hpos m)).symm

/-- Every term of a lacunary sequence is strictly positive. -/
theorem IsLacunarySeq.pos {a : ℕ → ℝ} (ha : IsLacunarySeq a) (m : ℕ) : 0 < a m :=
  ha.1 m

/-- Every lacunary sequence is strictly increasing. -/
theorem IsLacunarySeq.strictMono {a : ℕ → ℝ} (ha : IsLacunarySeq a) : StrictMono a := by
  rcases ha with ⟨hpos, q, hq, hle⟩
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  calc
    a m = 1 * a m := (one_mul _).symm
    _ < q * a m := mul_lt_mul_of_pos_right hq (hpos m)
    _ ≤ a (m + 1) := hle m

/-- Shifting a lacunary sequence by any offset `k : ℕ` yields a lacunary sequence. -/
theorem IsLacunarySeq.shift {a : ℕ → ℝ} (ha : IsLacunarySeq a) (k : ℕ) :
    IsLacunarySeq (fun m ↦ a (m + k)) := by
  rcases ha with ⟨hpos, q, hq, hle⟩
  refine ⟨fun m ↦ hpos (m + k), q, hq, fun m ↦ ?_⟩
  simpa only [Nat.add_right_comm] using hle (m + k)

/-- Scaling a lacunary sequence by a strictly positive constant preserves lacunarity. -/
theorem IsLacunarySeq.const_mul {a : ℕ → ℝ} (ha : IsLacunarySeq a) {c : ℝ} (hc : 0 < c) :
    IsLacunarySeq (fun m ↦ c * a m) := by
  rcases ha with ⟨hpos, q, hq, hle⟩
  refine ⟨fun m ↦ mul_pos hc (hpos m), q, hq, fun m ↦ ?_⟩
  calc
    q * (c * a m) = c * (q * a m) := mul_left_comm q c (a m)
    _ ≤ c * a (m + 1) := mul_le_mul_of_nonneg_left (hle m) hc.le

/-- Raising a lacunary sequence to any positive natural power `k ≥ 1` preserves lacunarity. -/
theorem IsLacunarySeq.pow {a : ℕ → ℝ} (ha : IsLacunarySeq a) {k : ℕ} (hk : 1 ≤ k) :
    IsLacunarySeq (fun m ↦ a m ^ k) := by
  rcases ha with ⟨hpos, q, hq, hle⟩
  refine ⟨fun m ↦ pow_pos (hpos m) k, q ^ k, one_lt_pow₀ hq (by omega), fun m ↦ ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_pos (by linarith) (hpos m)).le (hle m) k

/-- Every lacunary sequence diverges to `+∞`. -/
theorem IsLacunarySeq.tendsto_atTop {a : ℕ → ℝ} (ha : IsLacunarySeq a) :
    Tendsto a atTop atTop := by
  rcases ha with ⟨hpos, q, hq, hle⟩
  have hgeom (m : ℕ) : a 0 * q ^ m ≤ a m := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        a 0 * q ^ (m + 1) = q * (a 0 * q ^ m) := by rw [pow_succ]; ring
        _ ≤ q * a m := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ a (m + 1) := hle m
  have hbase : Tendsto (fun m : ℕ ↦ a 0 * q ^ m) atTop atTop :=
    Tendsto.const_mul_atTop (hpos 0) (tendsto_pow_atTop_atTop_of_one_lt hq)
  exact tendsto_atTop_mono hgeom hbase

/-- A sequence `a : ℕ → ℝ` is hyper-lacunary if every term is strictly positive and its
consecutive ratios `a (m + 1) / a m` diverge to `+∞`. -/
@[expose] def IsHyperLacunarySeq (a : ℕ → ℝ) : Prop :=
  (∀ m, 0 < a m) ∧ Tendsto (fun m ↦ a (m + 1) / a m) atTop atTop

/-- Unfolding characterization of `Real.IsHyperLacunarySeq`. -/
theorem isHyperLacunarySeq_def (a : ℕ → ℝ) :
    IsHyperLacunarySeq a ↔ (∀ m, 0 < a m) ∧ Tendsto (fun m ↦ a (m + 1) / a m) atTop atTop :=
  Iff.rfl

/-- Characterization of `Real.IsHyperLacunarySeq`. -/
theorem isHyperLacunarySeq_iff {a : ℕ → ℝ} :
    IsHyperLacunarySeq a ↔ (∀ m, 0 < a m) ∧ Tendsto (fun m ↦ a (m + 1) / a m) atTop atTop :=
  Iff.rfl

/-- Every term of a hyper-lacunary sequence is strictly positive. -/
theorem IsHyperLacunarySeq.pos {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a) (m : ℕ) : 0 < a m :=
  ha.1 m

/-- Shifting a hyper-lacunary sequence by any offset `k : ℕ` yields a hyper-lacunary sequence. -/
theorem IsHyperLacunarySeq.shift {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a) (k : ℕ) :
    IsHyperLacunarySeq (fun m ↦ a (m + k)) := by
  refine ⟨fun m ↦ ha.1 (m + k), ?_⟩
  have hcomp : Tendsto (fun m ↦ a (m + k + 1) / a (m + k)) atTop atTop :=
    ha.2.comp (tendsto_add_atTop_nat k)
  simpa only [Nat.add_right_comm] using hcomp

/-- Scaling a hyper-lacunary sequence by a strictly positive constant preserves
hyper-lacunarity. -/
theorem IsHyperLacunarySeq.const_mul {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a) {c : ℝ}
    (hc : 0 < c) : IsHyperLacunarySeq (fun m ↦ c * a m) := by
  refine ⟨fun m ↦ mul_pos hc (ha.1 m), ?_⟩
  simpa only [mul_div_mul_left _ _ hc.ne'] using ha.2

/-- Raising a hyper-lacunary sequence to any positive natural power `k ≥ 1` preserves
hyper-lacunarity. -/
theorem IsHyperLacunarySeq.pow {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a) {k : ℕ}
    (hk : 1 ≤ k) : IsHyperLacunarySeq (fun m ↦ a m ^ k) := by
  refine ⟨fun m ↦ pow_pos (ha.1 m) k, ?_⟩
  have hpow : Tendsto (fun m ↦ (a (m + 1) / a m) ^ k) atTop atTop :=
    (tendsto_pow_atTop (by omega : k ≠ 0)).comp ha.2
  simpa only [div_pow] using hpow

/-- For any real threshold `q`, a hyper-lacunary sequence eventually satisfies
`q * a m ≤ a (m + 1)`. -/
theorem IsHyperLacunarySeq.eventually_mul_le {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a)
    (q : ℝ) : ∀ᶠ m in atTop, q * a m ≤ a (m + 1) := by
  filter_upwards [ha.2.eventually_ge_atTop q] with m hm
  exact (le_div_iff₀ (ha.1 m)).mp hm

/-- Every hyper-lacunary sequence admits a shifted tail that is lacunary. -/
theorem IsHyperLacunarySeq.exists_shift_isLacunarySeq {a : ℕ → ℝ}
    (ha : IsHyperLacunarySeq a) : ∃ N, IsLacunarySeq (fun m ↦ a (m + N)) := by
  rcases eventually_atTop.mp (ha.eventually_mul_le 2) with ⟨N, hN⟩
  refine ⟨N, fun m ↦ ha.1 (m + N), 2, one_lt_two, fun m ↦ ?_⟩
  simpa only [Nat.add_right_comm] using hN (m + N) (Nat.le_add_left N m)

/-- Every hyper-lacunary sequence diverges to `+∞`. -/
theorem IsHyperLacunarySeq.tendsto_atTop {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a) :
    Tendsto a atTop atTop := by
  rcases ha.exists_shift_isLacunarySeq with ⟨N, hN⟩
  exact (tendsto_add_atTop_iff_nat N).mp hN.tendsto_atTop

/-- A strictly increasing hyper-lacunary sequence is globally lacunary. -/
theorem IsHyperLacunarySeq.isLacunarySeq_of_lt_succ {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a)
    (hinc : ∀ m, a m < a (m + 1)) : IsLacunarySeq a := by
  classical
  rcases eventually_atTop.mp (ha.eventually_mul_le 2) with ⟨N, hN⟩
  let S : Finset ℝ := insert 2 ((range N).image fun m ↦ a (m + 1) / a m)
  have hS : S.Nonempty := insert_nonempty _ _
  let q : ℝ := S.inf' hS id
  have hq_gt : 1 < q := by
    rw [lt_inf'_iff]
    intro x hx
    rcases mem_insert.mp hx with rfl | hx_img
    · exact one_lt_two
    · rcases mem_image.mp hx_img with ⟨m, _, rfl⟩
      exact (one_lt_div (ha.1 m)).mpr (hinc m)
  refine ⟨ha.1, q, hq_gt, fun m ↦ ?_⟩
  by_cases hm : m < N
  · have hmem : a (m + 1) / a m ∈ S :=
      mem_insert_of_mem (mem_image.mpr ⟨m, mem_range.mpr hm, rfl⟩)
    have hq_le : q ≤ a (m + 1) / a m := inf'_le id hmem
    exact (le_div_iff₀ (ha.1 m)).mp hq_le
  · have hq_le : q ≤ 2 := inf'_le id (mem_insert_self 2 _)
    calc
      q * a m ≤ 2 * a m := mul_le_mul_of_nonneg_right hq_le (ha.1 m).le
      _ ≤ a (m + 1) := hN m (Nat.le_of_not_lt hm)

end LacunaryDefs

/-! ### Geometric prefix-sum bounds and hyper-lacunary dominance -/

section LacunaryDominance

/-- Geometric prefix-sum bound on `Finset.range (n + 1)`: if `a : ℕ → ℝ` is nonnegative and
satisfies `q * a m ≤ a (m + 1)` for some `q > 1` and all `m`, then
`∑ m ∈ Finset.range (n + 1), a m ≤ (q / (q - 1)) * a n` for every `n : ℕ`. -/
theorem sum_range_succ_le_div_mul_of_mul_le {a : ℕ → ℝ} {q : ℝ}
    (ha : ∀ m, 0 ≤ a m) (hq : 1 < q) (hstep : ∀ m, q * a m ≤ a (m + 1)) (n : ℕ) :
    ∑ m ∈ range (n + 1), a m ≤ (q / (q - 1)) * a n := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq0 : 0 < q := by linarith
  induction n with
  | zero =>
    rw [sum_range_one]
    have h1 : 1 ≤ q / (q - 1) := (one_le_div hq1).mpr (by linarith)
    calc
      a 0 = 1 * a 0 := (one_mul _).symm
      _ ≤ (q / (q - 1)) * a 0 := mul_le_mul_of_nonneg_right h1 (ha 0)
  | succ n ih =>
    rw [sum_range_succ]
    have han : a n ≤ a (n + 1) / q := (le_div_iff₀ hq0).mpr (by linarith [hstep n])
    calc
      (∑ m ∈ range (n + 1), a m) + a (n + 1)
        ≤ (q / (q - 1)) * a n + a (n + 1) := by gcongr
      _ ≤ (q / (q - 1)) * (a (n + 1) / q) + a (n + 1) := by
          gcongr
      _ = (q / (q - 1)) * a (n + 1) := by
          field_simp [hq1.ne', hq0.ne']
          ring

/-- Geometric prefix-sum bound on `Finset.Icc 1 n`: if `a : ℕ → ℝ` is nonnegative and
satisfies `q * a m ≤ a (m + 1)` for some `q > 1` and all `m`, then
`∑ m ∈ Finset.Icc 1 n, a m ≤ (q / (q - 1)) * a n` for every `n : ℕ`. -/
theorem sum_Icc_le_div_mul_of_mul_le {a : ℕ → ℝ} {q : ℝ}
    (ha : ∀ m, 0 ≤ a m) (hq : 1 < q) (hstep : ∀ m, q * a m ≤ a (m + 1)) (n : ℕ) :
    ∑ m ∈ Icc 1 n, a m ≤ (q / (q - 1)) * a n := by
  have hsub : Icc 1 n ⊆ range (n + 1) := by
    intro m hm
    rw [mem_range]
    exact Nat.lt_succ_of_le (mem_Icc.mp hm).2
  exact (sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ ha m).trans
    (sum_range_succ_le_div_mul_of_mul_le ha hq hstep n)

/-- For a hyper-lacunary sequence `a`, the strictly preceding prefix sum
`∑ m ∈ Finset.Ico 1 n, a m` is negligible compared to `a n`. -/
theorem IsHyperLacunarySeq.tendsto_sum_Ico_div {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a) :
    Tendsto (fun n ↦ (∑ m ∈ Ico 1 n, a m) / a n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let q : ℝ := 2 + 2 / ε
  have hq : 1 < q := by
    dsimp only [q]
    have : 0 < 2 / ε := by positivity
    linarith
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq_inv : 1 / (q - 1) < ε / 2 := by
    rw [div_lt_div_iff₀ hq1 (by norm_num : (0 : ℝ) < 2)]
    have hmul : 2 / ε * ε = 2 := div_mul_cancel₀ 2 hε.ne'
    dsimp only [q]
    nlinarith
  rcases eventually_atTop.mp (ha.eventually_mul_le q) with ⟨N₀, hN₀⟩
  let N : ℕ := max N₀ 1
  have hN_ge : ∀ m ≥ N, q * a m ≤ a (m + 1) :=
    fun m hm ↦ hN₀ m (le_trans (le_max_left N₀ 1) hm)
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  let C : ℝ := ∑ m ∈ Ico 1 N, a m
  have hC_tendsto : Tendsto (fun n ↦ C / a n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ha.tendsto_atTop
  rcases eventually_atTop.mp (hC_tendsto.eventually (Iio_mem_nhds (half_pos hε))) with
    ⟨N₁, hN₁⟩
  refine ⟨max (N + 1) N₁, fun n hn ↦ ?_⟩
  have hn_gt : N + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
  have hsum_nonneg : 0 ≤ (∑ m ∈ Ico 1 n, a m) / a n :=
    div_nonneg (sum_nonneg fun m _ ↦ (ha.pos m).le) (ha.pos n).le
  have hsplit : ∑ m ∈ Ico 1 n, a m = C + ∑ m ∈ Ico N n, a m :=
    (sum_Ico_consecutive a hN1 (by omega : N ≤ n)).symm
  have htail : ∑ m ∈ Ico N n, a m ≤ (1 / (q - 1)) * a n := by
    let d : ℕ := n - 1 - N
    have hd_sub : n - N = d + 1 := by omega
    have hd_add : N + d = n - 1 := by omega
    have hn_eq : n - 1 + 1 = n := by omega
    have hreindex : ∑ m ∈ Ico N n, a m = ∑ k ∈ range (d + 1), a (N + k) := by
      rw [sum_Ico_eq_sum_range, hd_sub]
    rw [hreindex]
    have hgeom : ∑ k ∈ range (d + 1), a (N + k) ≤ (q / (q - 1)) * a (N + d) :=
      sum_range_succ_le_div_mul_of_mul_le (fun k ↦ (ha.pos (N + k)).le) hq
        (fun k ↦ by simpa only [Nat.add_assoc] using hN_ge (N + k) (Nat.le_add_right N k)) d
    have hlast : q * a (N + d) ≤ a n := by
      rw [hd_add]
      simpa only [hn_eq] using hN_ge (n - 1) (by omega)
    have hq0 : 0 < q := by linarith
    have hlast_div : a (N + d) ≤ a n / q := (le_div_iff₀ hq0).mpr (by linarith)
    calc
      ∑ k ∈ range (d + 1), a (N + k)
        ≤ (q / (q - 1)) * a (N + d) := hgeom
      _ ≤ (q / (q - 1)) * (a n / q) := by gcongr
      _ = (1 / (q - 1)) * a n := by field_simp [hq1.ne', hq0.ne']
  have hbound : (∑ m ∈ Ico 1 n, a m) / a n ≤ C / a n + 1 / (q - 1) := by
    rw [hsplit, add_div]
    have htail_div : (∑ m ∈ Ico N n, a m) / a n ≤ 1 / (q - 1) :=
      (div_le_iff₀ (ha.pos n)).mpr htail
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nonneg]
  linarith [hN₁ n hn1]

/-- For a hyper-lacunary sequence `a`, the inclusive prefix sum `∑ m ∈ Finset.Icc 1 n, a m` is
asymptotically equivalent to its last term `a n`. -/
theorem IsHyperLacunarySeq.tendsto_sum_Icc_div {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a) :
    Tendsto (fun n ↦ (∑ m ∈ Icc 1 n, a m) / a n) atTop (𝓝 1) := by
  have hadd : Tendsto (fun n ↦ (∑ m ∈ Ico 1 n, a m) / a n + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using ha.tendsto_sum_Ico_div.add tendsto_const_nhds
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hIcc : ∑ m ∈ Icc 1 n, a m = (∑ m ∈ Ico 1 n, a m) + a n := by
    rw [← insert_right_Ico hn, sum_insert right_notMem_Ico, add_comm]
  rw [hIcc, add_div, div_self (ha.pos n).ne']

/-- For a hyper-lacunary sequence `a`, the squared prefix sum `∑ m ∈ Finset.Icc 1 n, a m ^ 2` is
asymptotically equivalent to `a n ^ 2`. -/
theorem IsHyperLacunarySeq.tendsto_sum_Icc_sq_div {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a) :
    Tendsto (fun n ↦ (∑ m ∈ Icc 1 n, a m ^ 2) / a n ^ 2) atTop (𝓝 1) :=
  (ha.pow (by norm_num : 1 ≤ 2)).tendsto_sum_Icc_div

/-- For a hyper-lacunary sequence `a`, the Euclidean prefix norm
`√(∑ m ∈ Finset.Icc 1 n, a m ^ 2)` is asymptotically equivalent to `a n`. -/
theorem IsHyperLacunarySeq.tendsto_sqrt_sum_Icc_sq_div {a : ℕ → ℝ}
    (ha : IsHyperLacunarySeq a) :
    Tendsto (fun n ↦ √(∑ m ∈ Icc 1 n, a m ^ 2) / a n) atTop (𝓝 1) := by
  have hsqrt : Tendsto (fun n ↦ √((∑ m ∈ Icc 1 n, a m ^ 2) / a n ^ 2)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto).comp ha.tendsto_sum_Icc_sq_div
  refine hsqrt.congr fun n ↦ ?_
  rw [Real.sqrt_div (sum_nonneg fun m _ ↦ sq_nonneg (a m)), Real.sqrt_sq (ha.pos n).le]

end LacunaryDominance

/-! ### Second-moment bounds and eventual prefix maximality -/

section LacunaryMoments

/-- Closed-form identity for the sum of the first `n` squares:
`∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6`. -/
theorem sum_Icc_sq_nat_eq (n : ℕ) :
    ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n), ih]
    push_cast
    ring

/-- Elementary lower bound `(1 / 3) * n ^ 2 * n ≤ ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 2` for all
`n : ℕ`. -/
theorem one_third_mul_sq_mul_le_sum_Icc_sq (n : ℕ) :
    (1 / 3 : ℝ) * (n : ℝ) ^ 2 * (n : ℝ) ≤ ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 := by
  rw [sum_Icc_sq_nat_eq]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- For any hyper-lacunary sequence `a` and any constant `k < 1`, the weighted second moment
`∑ m ∈ Finset.Icc 1 n, m ^ 2 * a m ^ 2` eventually dominates
`k * n ^ 2 * ∑ m ∈ Finset.Icc 1 n, a m ^ 2`. -/
theorem IsHyperLacunarySeq.eventually_mul_sq_sum_Icc_sq_le {a : ℕ → ℝ}
    (ha : IsHyperLacunarySeq a) {k : ℝ} (hk : k < 1) :
    ∀ᶠ (n : ℕ) in atTop,
      k * (n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, a m ^ 2) ≤
        ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * a m ^ 2 := by
  rcases le_or_gt k 0 with hk0 | hk0
  · refine Eventually.of_forall fun n ↦ ?_
    have hlhs : k * (n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, a m ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hk0 (sq_nonneg _))
        (sum_nonneg fun m _ ↦ sq_nonneg _)
    have hrhs : 0 ≤ ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * a m ^ 2 :=
      sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact hlhs.trans hrhs
  · have hlt : 1 < 1 / k := (one_lt_div hk0).mpr hk
    filter_upwards [ha.tendsto_sum_Icc_sq_div.eventually (Iic_mem_nhds hlt),
      eventually_ge_atTop 1] with n hratio hn
    have hsq_pos : 0 < a n ^ 2 := sq_pos_of_pos (ha.pos n)
    have hmul_sum : k * (∑ m ∈ Icc 1 n, a m ^ 2) ≤ a n ^ 2 := by
      have h1 : ∑ m ∈ Icc 1 n, a m ^ 2 ≤ (1 / k) * a n ^ 2 :=
        (div_le_iff₀ hsq_pos).mp hratio
      have h2 := mul_le_mul_of_nonneg_left h1 hk0.le
      rwa [← mul_assoc, mul_one_div_cancel hk0.ne', one_mul] at h2
    have hlast : (n : ℝ) ^ 2 * a n ^ 2 ≤ ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * a m ^ 2 :=
      single_le_sum (fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mem_Icc.mpr ⟨hn, le_rfl⟩)
    calc
      k * (n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, a m ^ 2)
        = (n : ℝ) ^ 2 * (k * (∑ m ∈ Icc 1 n, a m ^ 2)) := by ring
      _ ≤ (n : ℝ) ^ 2 * a n ^ 2 := mul_le_mul_of_nonneg_left hmul_sum (sq_nonneg _)
      _ ≤ ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * a m ^ 2 := hlast

/-- Every hyper-lacunary sequence `a` admits a uniform constant `k > 0` such that
`k * n ^ 2 * ∑ m ∈ Finset.Icc 1 n, a m ^ 2 ≤ ∑ m ∈ Finset.Icc 1 n, m ^ 2 * a m ^ 2`
for all `n : ℕ`. -/
theorem IsHyperLacunarySeq.exists_pos_mul_sq_sum_Icc_sq_le {a : ℕ → ℝ}
    (ha : IsHyperLacunarySeq a) :
    ∃ k > 0, ∀ n : ℕ,
      k * (n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, a m ^ 2) ≤
        ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * a m ^ 2 := by
  rcases eventually_atTop.mp (ha.eventually_mul_sq_sum_Icc_sq_le (k := 1 / 2) (by norm_num)) with
    ⟨N, hN⟩
  let k : ℝ := min (1 / 2 : ℝ) (1 / ((N + 1 : ℕ) : ℝ) ^ 2)
  refine ⟨k, lt_min (by norm_num) (by positivity), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have hkle : k ≤ 1 / 2 := min_le_left _ _
    have hnonneg : 0 ≤ (n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, a m ^ 2) :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun m _ ↦ sq_nonneg _)
    calc
      k * (n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, a m ^ 2)
        = k * ((n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, a m ^ 2)) := mul_assoc _ _ _
      _ ≤ (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, a m ^ 2)) :=
          mul_le_mul_of_nonneg_right hkle hnonneg
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, a m ^ 2) := (mul_assoc _ _ _).symm
      _ ≤ ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * a m ^ 2 := hN n hn
  · have hn_le : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ N + 1)
    have hsq_le : (n : ℝ) ^ 2 ≤ ((N + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hkn : k * (n : ℝ) ^ 2 ≤ 1 := by
      calc
        k * (n : ℝ) ^ 2 ≤ (1 / ((N + 1 : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ ≤ (1 / ((N + 1 : ℕ) : ℝ) ^ 2) * ((N + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 1 := one_div_mul_cancel hN1_pos.ne'
    have hsum_le : ∑ m ∈ Icc 1 n, a m ^ 2 ≤ ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * a m ^ 2 := by
      refine sum_le_sum fun m hm ↦ ?_
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
      have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      calc
        a m ^ 2 = 1 * a m ^ 2 := (one_mul _).symm
        _ ≤ (m : ℝ) ^ 2 * a m ^ 2 := mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)
    calc
      k * (n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, a m ^ 2)
        ≤ 1 * (∑ m ∈ Icc 1 n, a m ^ 2) :=
          mul_le_mul_of_nonneg_right hkn (sum_nonneg fun m _ ↦ sq_nonneg _)
      _ = ∑ m ∈ Icc 1 n, a m ^ 2 := one_mul _
      _ ≤ ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * a m ^ 2 := hsum_le

/-- For a hyper-lacunary sequence `a`, eventually every term `a m` with `1 ≤ m ≤ n` is bounded
above by the final term `a n`. -/
theorem IsHyperLacunarySeq.eventually_le_last {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a) :
    ∀ᶠ n in atTop, ∀ m ∈ Icc 1 n, a m ≤ a n := by
  rcases eventually_atTop.mp (ha.eventually_mul_le 2) with ⟨N, hN⟩
  have hmono : ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → a m ≤ a n := by
    intro m n hm hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k hmk ih =>
      have hk : N ≤ k := hm.trans hmk
      have hstep : a k ≤ a (k + 1) := by linarith [hN k hk, ha.pos k]
      exact ih.trans hstep
  let M : ℝ := ∑ j ∈ Icc 1 N, a j
  filter_upwards [ha.tendsto_atTop.eventually_ge_atTop M, eventually_ge_atTop N] with n hnM hnN
  intro m hm
  rcases le_or_gt m N with hmN | hNm
  · have hmem : m ∈ Icc 1 N := mem_Icc.mpr ⟨(mem_Icc.mp hm).1, hmN⟩
    exact (single_le_sum (fun j _ ↦ (ha.pos j).le) hmem).trans hnM
  · exact hmono hNm.le (mem_Icc.mp hm).2

/-- For a hyper-lacunary sequence `a`, the maximum of `a` over `Finset.Icc 1 n` eventually equals
its final term `a n`. -/
theorem IsHyperLacunarySeq.eventually_sup'_Icc_eq {a : ℕ → ℝ} (ha : IsHyperLacunarySeq a) :
    ∀ᶠ n in atTop, ∀ hn : 1 ≤ n, (Icc 1 n).sup' (nonempty_Icc.mpr hn) a = a n := by
  filter_upwards [ha.eventually_le_last] with n hlast hn
  exact le_antisymm (sup'_le _ _ hlast) (le_sup' a (mem_Icc.mpr ⟨hn, le_rfl⟩))

end LacunaryMoments

/-! ### Examples and sharpness -/

section LacunaryWitnesses

/-- Any geometric sequence `m ↦ q ^ m` with `1 < q` is lacunary. -/
theorem isLacunarySeq_pow {q : ℝ} (hq : 1 < q) : IsLacunarySeq (fun m ↦ q ^ m) :=
  ⟨fun m ↦ pow_pos (by linarith) m, q, hq, fun m ↦ by dsimp only; rw [pow_succ']⟩

/-- No geometric sequence `m ↦ q ^ m` with `1 < q` is hyper-lacunary, demonstrating that
hyper-lacunary sequences form a strict subclass of lacunary sequences. -/
theorem not_isHyperLacunarySeq_pow {q : ℝ} (hq : 1 < q) :
    ¬ IsHyperLacunarySeq (fun m ↦ q ^ m) := by
  rintro ⟨_, ht⟩
  rcases eventually_atTop.mp (ht.eventually_ge_atTop (q + 1)) with ⟨m, hm⟩
  have h1 : q + 1 ≤ q ^ (m + 1) / q ^ m := hm m le_rfl
  have hq0 : q ≠ 0 := by linarith
  rw [pow_succ', mul_div_cancel_right₀ q (pow_ne_zero m hq0)] at h1
  linarith

/-- Sharpness witness for geometric prefix dominance: for the lacunary (non-hyper-lacunary)
sequence `m ↦ 2 ^ m`, the ratio `(∑ m ∈ Finset.Icc 1 n, 2 ^ m) / 2 ^ n` converges to `2`
rather than `1`. -/
theorem tendsto_sum_Icc_two_pow_div :
    Tendsto (fun n ↦ (∑ m ∈ Icc 1 n, (2 : ℝ) ^ m) / (2 : ℝ) ^ n) atTop (𝓝 2) := by
  have hsum (n : ℕ) : ∑ m ∈ Icc 1 n, (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ n - 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos n), ih, pow_succ]
      ring
  have hdiv : Tendsto (fun n : ℕ ↦ 2 - 2 / (2 : ℝ) ^ n) atTop (𝓝 2) := by
    have h0 : Tendsto (fun n : ℕ ↦ 2 / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine hdiv.congr fun n ↦ ?_
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [hsum n, sub_div, mul_div_cancel_right₀ 2 hpow]

/-- The doubly exponential sequence `m ↦ 2 ^ (2 ^ m)` is hyper-lacunary. -/
theorem isHyperLacunarySeq_two_pow_two_pow :
    IsHyperLacunarySeq (fun m ↦ (2 : ℝ) ^ (2 ^ m)) := by
  refine ⟨fun m ↦ by positivity, ?_⟩
  have hratio (m : ℕ) :
      (2 : ℝ) ^ (2 ^ (m + 1)) / (2 : ℝ) ^ (2 ^ m) = (2 : ℝ) ^ (2 ^ m) := by
    have hexp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    rw [hexp, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)]
  simp_rw [hratio]
  have hle (m : ℕ) : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 ^ m) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.lt_two_pow_self.le)
  exact tendsto_atTop_mono hle (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- The doubly exponential sequence `m ↦ 2 ^ (2 ^ m)` is lacunary. -/
theorem isLacunarySeq_two_pow_two_pow :
    IsLacunarySeq (fun m ↦ (2 : ℝ) ^ (2 ^ m)) := by
  refine ⟨fun m ↦ by positivity, 2, one_lt_two, fun m ↦ ?_⟩
  dsimp only
  have hexp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ m) := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.one_le_two_pow (n := m))
  rw [hexp, pow_add]
  exact mul_le_mul_of_nonneg_right h2le (by positivity)

/-- Explicit uniform second-moment lower bound with constant `1 / 2` for the doubly exponential
sequence `m ↦ 2 ^ (2 ^ m)`, valid for every `n : ℕ`. -/
theorem half_mul_sq_sum_Icc_sq_le_two_pow_two_pow (n : ℕ) :
    (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, ((2 : ℝ) ^ (2 ^ m)) ^ 2) ≤
      ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * ((2 : ℝ) ^ (2 ^ m)) ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have hstep (m : ℕ) :
        2 * ((2 : ℝ) ^ (2 ^ m)) ^ 2 ≤ ((2 : ℝ) ^ (2 ^ (m + 1))) ^ 2 := by
      have hexp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ m) := by
        simpa only [pow_one] using
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.one_le_two_pow (n := m))
      have hsq : (2 : ℝ) ≤ ((2 : ℝ) ^ (2 ^ m)) ^ 2 := by nlinarith
      rw [hexp, pow_add, mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hsum :
        ∑ m ∈ Icc 1 n, ((2 : ℝ) ^ (2 ^ m)) ^ 2 ≤ 2 * ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
      have h := sum_Icc_le_div_mul_of_mul_le (a := fun m ↦ ((2 : ℝ) ^ (2 ^ m)) ^ 2)
        (fun m ↦ sq_nonneg _) one_lt_two hstep n
      norm_num at h
      exact h
    have hlast :
        (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 ^ n)) ^ 2 ≤
          ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * ((2 : ℝ) ^ (2 ^ m)) ^ 2 :=
      single_le_sum (f := fun m : ℕ ↦ (m : ℝ) ^ 2 * ((2 : ℝ) ^ (2 ^ m)) ^ 2)
        (fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mem_Icc.mpr ⟨hn, le_rfl⟩)
    calc
      (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (∑ m ∈ Icc 1 n, ((2 : ℝ) ^ (2 ^ m)) ^ 2)
        ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2 * (2 * ((2 : ℝ) ^ (2 ^ n)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by ring
      _ ≤ ∑ m ∈ Icc 1 n, (m : ℝ) ^ 2 * ((2 : ℝ) ^ (2 ^ m)) ^ 2 := hlast

/-- The constant positive sequence `m ↦ 1` is not lacunary. -/
theorem not_isLacunarySeq_const_one : ¬ IsLacunarySeq (fun _ ↦ (1 : ℝ)) := by
  rintro ⟨_, q, hq, hle⟩
  linarith [hle 0]

end LacunaryWitnesses

end Real
