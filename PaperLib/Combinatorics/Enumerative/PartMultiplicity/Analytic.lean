module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Enumerative.PartMultiplicity.Basic

import PaperLib.Combinatorics.Overpartition.Analytic
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Analytic Convergence, Strict-Chain Series, and Three-Color Reciprocity for Part Multiplicities

Unit-disc analytic evaluation, leading-monomial factorizations, strict-chain series identities, and
three-colored partition Jacobi cube reciprocity for MacMahon's part-multiplicity generating
functions on $\lVert q \rVert < 1$ over complete normed fields $\mathbb{k}$, specialized to
$\mathbb{R}$ and $\mathbb{C}$.

## Main declarations

- `PaperLib.Nat.Partition.partMultSeriesEval`, `PaperLib.Nat.Partition.oddPartMultSeriesEval`,
  `PaperLib.Nat.Partition.shiftedPartMultSeriesEval`,
  `PaperLib.Nat.Partition.shiftedOddPartMultSeriesEval`: unit-disc analytic MacMahon generating
  functions $A_k(q)$, $C_k(q)$ and their leading-monomial shifts, with `ℕ+` positive-index and
  $k = 1$ divisor-sum (`ArithmeticFunction.sigma 1`) bridges.
- `PaperLib.Nat.Partition.summable_norm_partMultSum_mul_pow`,
  `PaperLib.Nat.Partition.partMultSeriesEval_eq_pow_tri_mul_shifted`,
  `PaperLib.Nat.Partition.oddPartMultSeriesEval_eq_pow_sq_mul_shifted`,
  `PaperLib.Nat.Partition.isBigO_partMultSeriesEval_pow_tri`,
  `PaperLib.Nat.Partition.differentiableOn_partMultSeriesEval`,
  `PaperLib.Nat.Partition.partMultSeriesEval_real_pos`,
  `PaperLib.Nat.Partition.not_summable_complex_partMultSum_of_one_le_norm`: absolute convergence on
  $\lVert q \rVert < 1$, small-$q$ $O(q^{k(k+1)/2})$ and $O(q^{k^2})$ asymptotics, holomorphy on
  the complex unit disc, strict positivity on $(0, 1) \subset \mathbb{R}$, and boundary divergence.
- `PaperLib.Nat.Partition.hasSum_strictChain_partMultSeriesEval`,
  `PaperLib.Nat.Partition.tsum_strictChain_prod_eq_partMultSeriesEval`,
  `PaperLib.Nat.Partition.tsum_strictChain_div_eq_partMultSeriesEval`,
  `PaperLib.Nat.Partition.hasSum_strictChain_oddPartMultSeriesEval`,
  `PaperLib.Nat.Partition.tsum_strictChain_prod_eq_oddPartMultSeriesEval`,
  `PaperLib.Nat.Partition.tsum_strictChain_div_eq_oddPartMultSeriesEval`: analytic strict-chain
  rational series representations of $A_k(q)$ and $C_k(q)$ on $\lVert q \rVert < 1$.
- `PaperLib.Nat.Partition.card_threeColoredPartition_eq_sum_antidiagonalTuple`,
  `PaperLib.Nat.Partition.tsum_card_threeColoredPartition_eq_inv_qPochhammerInf_cube`,
  `PaperLib.Nat.Partition.tsum_card_threeColoredPartition_eq_inv_tsum_jacobiCube`,
  `PaperLib.Nat.Partition.tsum_real_card_threeColoredPartition_pos`: three-fold convolution formula
  for $p_3(n)$, analytic $q$-Pochhammer cube product $((q; q)_\infty^3)^{-1}$, Jacobi cube
  reciprocity, real/complex specializations, and concrete witnesses at $q = 1 / 2$.

## References

* Ken Ono, Ajit Singh, *Remarks on MacMahon's q-series*, arXiv:2402.08783 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter
open Nat (Partition)
open Nat.Partition
open scoped BigOperators Topology

namespace PaperLib.Nat.Partition

/-! ### Section 1: Unit-Disc Analytic MacMahon Functions -/

section Defs

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Analytic part-multiplicity generating function
$A_k(q) := \sum_{n = 0}^\infty \mathfrak{m}(k; n)\, q^n$ over a normed field `𝕜`. -/
noncomputable def partMultSeriesEval (k : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (partMultSum k n : 𝕜) * q ^ n

/-- Definitional unfolding of `PaperLib.Nat.Partition.partMultSeriesEval`. -/
theorem partMultSeriesEval_def (k : ℕ) (q : 𝕜) :
    partMultSeriesEval k q = ∑' n : ℕ, (partMultSum k n : 𝕜) * q ^ n := by rfl

/-- Analytic odd-parts multiplicity generating function
$C_k(q) := \sum_{n = 0}^\infty \mathfrak{m}_{\mathrm{odd}}(k; n)\, q^n$ over a normed field `𝕜`. -/
noncomputable def oddPartMultSeriesEval (k : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, (oddPartMultSum k n : 𝕜) * q ^ n

/-- Definitional unfolding of `PaperLib.Nat.Partition.oddPartMultSeriesEval`. -/
theorem oddPartMultSeriesEval_def (k : ℕ) (q : 𝕜) :
    oddPartMultSeriesEval k q = ∑' n : ℕ, (oddPartMultSum k n : 𝕜) * q ^ n := by rfl

/-- Shifted analytic part-multiplicity series
$\sum_{r = 0}^\infty \mathfrak{m}(k;\, r + k(k + 1) / 2)\, q^r$ obtained after factoring out the
leading triangular monomial $q^{k(k + 1) / 2}$. -/
noncomputable def shiftedPartMultSeriesEval (k : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' r : ℕ, (partMultSum k (r + k * (k + 1) / 2) : 𝕜) * q ^ r

/-- Definitional unfolding of `PaperLib.Nat.Partition.shiftedPartMultSeriesEval`. -/
theorem shiftedPartMultSeriesEval_def (k : ℕ) (q : 𝕜) :
    shiftedPartMultSeriesEval k q =
      ∑' r : ℕ, (partMultSum k (r + k * (k + 1) / 2) : 𝕜) * q ^ r := by rfl

/-- Shifted analytic odd-parts multiplicity series
$\sum_{r = 0}^\infty \mathfrak{m}_{\mathrm{odd}}(k;\, r + k^2)\, q^r$ obtained after factoring out
the leading square monomial $q^{k^2}$. -/
noncomputable def shiftedOddPartMultSeriesEval (k : ℕ) (q : 𝕜) : 𝕜 :=
  ∑' r : ℕ, (oddPartMultSum k (r + k ^ 2) : 𝕜) * q ^ r

/-- Definitional unfolding of `PaperLib.Nat.Partition.shiftedOddPartMultSeriesEval`. -/
theorem shiftedOddPartMultSeriesEval_def (k : ℕ) (q : 𝕜) :
    shiftedOddPartMultSeriesEval k q =
      ∑' r : ℕ, (oddPartMultSum k (r + k ^ 2) : 𝕜) * q ^ r := by rfl

@[simp, grind =] theorem partMultSeriesEval_zero (q : 𝕜) : partMultSeriesEval 0 q = 1 := by
  rw [partMultSeriesEval_def, tsum_eq_single 0]
  · simp
  · rintro (_ | n) hn; exacts [absurd rfl hn, by simp]

@[simp, grind =]
theorem partMultSeriesEval_succ_zero (k : ℕ) : partMultSeriesEval (k + 1) (0 : 𝕜) = 0 := by
  rw [partMultSeriesEval_def, tsum_eq_single 0]
  · simp
  · intro n hn; rw [zero_pow hn, mul_zero]

@[simp, grind =] theorem oddPartMultSeriesEval_zero (q : 𝕜) : oddPartMultSeriesEval 0 q = 1 := by
  rw [oddPartMultSeriesEval_def, tsum_eq_single 0]
  · simp
  · rintro (_ | n) hn; exacts [absurd rfl hn, by simp]

@[simp, grind =]
theorem oddPartMultSeriesEval_succ_zero (k : ℕ) : oddPartMultSeriesEval (k + 1) (0 : 𝕜) = 0 := by
  rw [oddPartMultSeriesEval_def, tsum_eq_single 0]
  · simp
  · intro n hn; rw [zero_pow hn, mul_zero]

@[simp, grind =]
theorem shiftedPartMultSeriesEval_zero (q : 𝕜) : shiftedPartMultSeriesEval 0 q = 1 := by
  simpa [shiftedPartMultSeriesEval_def, partMultSeriesEval_def] using partMultSeriesEval_zero q

@[simp, grind =]
theorem shiftedOddPartMultSeriesEval_zero (q : 𝕜) : shiftedOddPartMultSeriesEval 0 q = 1 := by
  simpa [shiftedOddPartMultSeriesEval_def, oddPartMultSeriesEval_def] using
    oddPartMultSeriesEval_zero q

@[simp, grind =]
theorem shiftedPartMultSeriesEval_zero_right (k : ℕ) :
    shiftedPartMultSeriesEval k (0 : 𝕜) = 1 := by
  rw [shiftedPartMultSeriesEval_def, tsum_eq_single 0]
  · simp
  · intro r hr; rw [zero_pow hr, mul_zero]

@[simp, grind =]
theorem shiftedOddPartMultSeriesEval_zero_right (k : ℕ) :
    shiftedOddPartMultSeriesEval k (0 : 𝕜) = 1 := by
  rw [shiftedOddPartMultSeriesEval_def, tsum_eq_single 0]
  · simp
  · intro r hr; rw [zero_pow hr, mul_zero]

/-- For `1 ≤ k`, `partMultSum k 0 = 0`, so `partMultSeriesEval k q` sums over positive integers
`n : ℕ+`. -/
theorem partMultSeriesEval_eq_tsum_pnat {k : ℕ} (hk : 1 ≤ k) (q : 𝕜) :
    partMultSeriesEval k q = ∑' n : ℕ+, (partMultSum k n : 𝕜) * q ^ (n : ℕ) := by
  rw [partMultSeriesEval_def]; symm
  refine PNat.coe_injective.tsum_eq (f := fun n : ℕ ↦ (partMultSum k n : 𝕜) * q ^ n) fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by
    rintro rfl; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hn (by simp)
  exact ⟨⟨n, Nat.pos_of_ne_zero hn0⟩, rfl⟩

/-- For `1 ≤ k`, `oddPartMultSum k 0 = 0`, so `oddPartMultSeriesEval k q` sums over positive
integers `n : ℕ+`. -/
theorem oddPartMultSeriesEval_eq_tsum_pnat {k : ℕ} (hk : 1 ≤ k) (q : 𝕜) :
    oddPartMultSeriesEval k q = ∑' n : ℕ+, (oddPartMultSum k n : 𝕜) * q ^ (n : ℕ) := by
  rw [oddPartMultSeriesEval_def]; symm
  refine PNat.coe_injective.tsum_eq (f := fun n : ℕ ↦ (oddPartMultSum k n : 𝕜) * q ^ n)
    fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by
    rintro rfl; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hn (by simp)
  exact ⟨⟨n, Nat.pos_of_ne_zero hn0⟩, rfl⟩

/-- At `k = 1`, `partMultSeriesEval 1 q` coincides with the divisor-sum series
$\sum_{n = 0}^\infty \sigma_1(n)\, q^n$. -/
theorem partMultSeriesEval_one_eq_tsum_sigma (q : 𝕜) :
    partMultSeriesEval 1 q = ∑' n : ℕ, (ArithmeticFunction.sigma 1 n : 𝕜) * q ^ n := by
  rw [partMultSeriesEval_def]; exact tsum_congr fun n ↦ by rw [partMultSum_one]

/-- At `k = 1`, `partMultSeriesEval 1 q` equals the positive-index divisor-sum series
$\sum_{n \in \mathbb{N}_+} \sigma_1(n)\, q^n$. -/
theorem partMultSeriesEval_one (q : 𝕜) :
    partMultSeriesEval 1 q = ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : 𝕜) * q ^ (n : ℕ) := by
  rw [partMultSeriesEval_eq_tsum_pnat le_rfl q]; exact tsum_congr fun n ↦ by rw [partMultSum_one]

end Defs

/-! ### Section 2: Convergence, Leading-Monomial Factorization, Positivity, and Divergence -/

private lemma norm_natCast_le {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (m : 𝕜) 1).trans (by rw [norm_one]; linarith)

private lemma summable_add_pow_mul_geometric (d S : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n + S + 1 : ℕ) : ℝ) ^ d * r ^ n := by
  rw [← summable_nat_add_iff 1]
  have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ d * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg hr0])
  have hbase : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ d * r ^ (m + 1) :=
    ((summable_nat_add_iff 1).mpr h0).congr fun _ ↦ rfl
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hr0 _)) (fun m ↦ ?_)
    (hbase.mul_left (((S + 2 : ℕ) : ℝ) ^ d))
  have hle_nat : m + 1 + S + 1 ≤ (S + 2) * (m + 1) := by nlinarith
  have hle_pow : ((m + 1 + S + 1 : ℕ) : ℝ) ^ d ≤
      ((S + 2 : ℕ) : ℝ) ^ d * ((m + 1 : ℕ) : ℝ) ^ d := by
    rw [← mul_pow, ← Nat.cast_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle_nat) d
  calc ((m + 1 + S + 1 : ℕ) : ℝ) ^ d * r ^ (m + 1)
      ≤ (((S + 2 : ℕ) : ℝ) ^ d * ((m + 1 : ℕ) : ℝ) ^ d) * r ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hle_pow (pow_nonneg hr0 _)
    _ = ((S + 2 : ℕ) : ℝ) ^ d * (((m + 1 : ℕ) : ℝ) ^ d * r ^ (m + 1)) := by ring

private lemma summable_norm_natCast_mul_pow_of_le {𝕜 : Type*} [NormedField 𝕜] {c : ℕ → ℕ}
    (d S : ℕ) (hc : ∀ n, c n ≤ (n + S + 1) ^ d) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(c n : 𝕜) * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_add_pow_mul_geometric d S (norm_nonneg q) hq)
  rw [norm_mul, norm_pow]
  have hle : (c n : ℝ) ≤ ((n + S + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hc n
  exact mul_le_mul_of_nonneg_right ((norm_natCast_le _).trans hle) (pow_nonneg (norm_nonneg q) _)

private lemma norm_tsum_natCast_mul_pow_le {𝕜 : Type*} [NormedField 𝕜] {c : ℕ → ℕ}
    (hq_dom : ∀ {w : 𝕜}, ‖w‖ < 1 → Summable fun m : ℕ ↦ ‖(c m : 𝕜) * w ^ m‖)
    (hr_dom : ∀ {t : ℝ}, ‖t‖ < 1 → Summable fun m : ℕ ↦ ‖(c m : ℝ) * t ^ m‖)
    {q : 𝕜} {r : ℝ} (hr : r < 1) (hq : q ∈ Metric.closedBall (0 : 𝕜) r) :
    ‖∑' m : ℕ, (c m : 𝕜) * q ^ m‖ ≤ ∑' m : ℕ, (c m : ℝ) * r ^ m := by
  have hqr : ‖q‖ ≤ r := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hq
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hqr
  have hq1 : ‖q‖ < 1 := hqr.trans_lt hr
  have hr_sum : Summable fun m : ℕ ↦ (c m : ℝ) * r ^ m :=
    (hr_dom (by rwa [Real.norm_of_nonneg hr0])).congr fun m ↦
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 m))
  refine (norm_tsum_le_tsum_norm (hq_dom hq1)).trans
    (Summable.tsum_le_tsum (fun m ↦ ?_) (hq_dom hq1) hr_sum)
  rw [norm_mul, norm_pow]
  exact mul_le_mul (norm_natCast_le _) (pow_le_pow_left₀ (norm_nonneg q) hqr m)
    (pow_nonneg (norm_nonneg q) m) (Nat.cast_nonneg _)

section ConvergenceNormed

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Absolute summability of $\sum_{n = 0}^\infty \mathfrak{m}(k; n)\, q^n$ on $\lVert q \rVert < 1$
over any normed field `𝕜`. -/
theorem summable_norm_partMultSum_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(partMultSum k n : 𝕜) * q ^ n‖ :=
  summable_norm_natCast_mul_pow_of_le (3 * k) 0
    (fun n ↦ by simpa using partMultSum_le_pow k n) hq

/-- Absolute summability of $\sum_{n = 0}^\infty \mathfrak{m}_{\mathrm{odd}}(k; n)\, q^n$ on
$\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_oddPartMultSum_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(oddPartMultSum k n : 𝕜) * q ^ n‖ :=
  summable_norm_natCast_mul_pow_of_le (3 * k) 0
    (fun n ↦ by simpa using oddPartMultSum_le_pow k n) hq

/-- Absolute summability of $\sum_{r = 0}^\infty \mathfrak{m}(k;\, r + k(k + 1) / 2)\, q^r$ on
$\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_shiftedPartMultSum_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ ‖(partMultSum k (r + k * (k + 1) / 2) : 𝕜) * q ^ r‖ :=
  summable_norm_natCast_mul_pow_of_le (3 * k) (k * (k + 1) / 2)
    (fun r ↦ partMultSum_le_pow k (r + k * (k + 1) / 2)) hq

/-- Absolute summability of $\sum_{r = 0}^\infty \mathfrak{m}_{\mathrm{odd}}(k;\, r + k^2)\, q^r$
on $\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_shiftedOddPartMultSum_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ ‖(oddPartMultSum k (r + k ^ 2) : 𝕜) * q ^ r‖ :=
  summable_norm_natCast_mul_pow_of_le (3 * k) (k ^ 2)
    (fun r ↦ oddPartMultSum_le_pow k (r + k ^ 2)) hq

/-- Uniform norm majorant for `shiftedPartMultSeriesEval k q` on `Metric.closedBall (0 : 𝕜) r` for
`r < 1`. -/
theorem norm_shiftedPartMultSeriesEval_le (k : ℕ) {q : 𝕜} {r : ℝ} (hr : r < 1)
    (hq : q ∈ Metric.closedBall (0 : 𝕜) r) :
    ‖shiftedPartMultSeriesEval k q‖ ≤
      ∑' m : ℕ, (partMultSum k (m + k * (k + 1) / 2) : ℝ) * r ^ m :=
  norm_tsum_natCast_mul_pow_le (summable_norm_shiftedPartMultSum_mul_pow k)
    (summable_norm_shiftedPartMultSum_mul_pow k) hr hq

/-- Uniform norm majorant for `shiftedOddPartMultSeriesEval k q` on `Metric.closedBall (0 : 𝕜) r`
for `r < 1`. -/
theorem norm_shiftedOddPartMultSeriesEval_le (k : ℕ) {q : 𝕜} {r : ℝ} (hr : r < 1)
    (hq : q ∈ Metric.closedBall (0 : 𝕜) r) :
    ‖shiftedOddPartMultSeriesEval k q‖ ≤
      ∑' m : ℕ, (oddPartMultSum k (m + k ^ 2) : ℝ) * r ^ m :=
  norm_tsum_natCast_mul_pow_le (summable_norm_shiftedOddPartMultSum_mul_pow k)
    (summable_norm_shiftedOddPartMultSum_mul_pow k) hr hq

section Complete

variable [CompleteSpace 𝕜]

/-- Summability of $\sum_{n = 0}^\infty \mathfrak{m}(k; n)\, q^n$ on $\lVert q \rVert < 1$ in a
complete normed field `𝕜`. -/
theorem summable_partMultSum_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (partMultSum k n : 𝕜) * q ^ n :=
  (summable_norm_partMultSum_mul_pow k hq).of_norm

/-- Summability of $\sum_{n = 0}^\infty \mathfrak{m}_{\mathrm{odd}}(k; n)\, q^n$ on
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem summable_oddPartMultSum_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (oddPartMultSum k n : 𝕜) * q ^ n :=
  (summable_norm_oddPartMultSum_mul_pow k hq).of_norm

/-- Summability of $\sum_{r = 0}^\infty \mathfrak{m}(k;\, r + k(k + 1) / 2)\, q^r$ on
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem summable_shiftedPartMultSum_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ (partMultSum k (r + k * (k + 1) / 2) : 𝕜) * q ^ r :=
  (summable_norm_shiftedPartMultSum_mul_pow k hq).of_norm

/-- Summability of $\sum_{r = 0}^\infty \mathfrak{m}_{\mathrm{odd}}(k;\, r + k^2)\, q^r$ on
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem summable_shiftedOddPartMultSum_mul_pow (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun r : ℕ ↦ (oddPartMultSum k (r + k ^ 2) : 𝕜) * q ^ r :=
  (summable_norm_shiftedOddPartMultSum_mul_pow k hq).of_norm

/-- Leading-monomial factorization
$A_k(q) = q^{k(k + 1) / 2} \sum_{r = 0}^\infty \mathfrak{m}(k;\, r + k(k + 1) / 2)\, q^r$ on
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem partMultSeriesEval_eq_pow_tri_mul_shifted (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    partMultSeriesEval k q = q ^ (k * (k + 1) / 2) * shiftedPartMultSeriesEval k q := by
  let T := k * (k + 1) / 2
  have hsplit := (summable_partMultSum_mul_pow k hq).sum_add_tsum_nat_add T
  have hzero : ∑ n ∈ Finset.range T, (partMultSum k n : 𝕜) * q ^ n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [partMultSum_eq_zero_of_lt_tri (Finset.mem_range.mp hn), Nat.cast_zero, zero_mul]
  rw [partMultSeriesEval_def, ← hsplit, hzero, zero_add, shiftedPartMultSeriesEval_def,
    ← tsum_mul_left]
  exact tsum_congr fun r ↦ by rw [pow_add]; ring

/-- Punctured-disc `zpow` form $q^{-k(k + 1) / 2} A_k(q) = \text{`shiftedPartMultSeriesEval` } k\ q$
for `q ≠ 0` and `‖q‖ < 1` in a complete normed field `𝕜`. -/
theorem zpow_neg_tri_mul_partMultSeriesEval (k : ℕ) {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q ^ (-((k * (k + 1) / 2 : ℕ) : ℤ)) * partMultSeriesEval k q =
      shiftedPartMultSeriesEval k q := by
  rw [partMultSeriesEval_eq_pow_tri_mul_shifted k hq, zpow_neg, zpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero _ hq0)]

/-- Leading-monomial factorization
$C_k(q) = q^{k^2} \sum_{r = 0}^\infty \mathfrak{m}_{\mathrm{odd}}(k;\, r + k^2)\, q^r$ on
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem oddPartMultSeriesEval_eq_pow_sq_mul_shifted (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    oddPartMultSeriesEval k q = q ^ (k ^ 2) * shiftedOddPartMultSeriesEval k q := by
  have hsplit := (summable_oddPartMultSum_mul_pow k hq).sum_add_tsum_nat_add (k ^ 2)
  have hzero : ∑ n ∈ Finset.range (k ^ 2), (oddPartMultSum k n : 𝕜) * q ^ n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [oddPartMultSum_eq_zero_of_lt_sq (Finset.mem_range.mp hn), Nat.cast_zero, zero_mul]
  rw [oddPartMultSeriesEval_def, ← hsplit, hzero, zero_add, shiftedOddPartMultSeriesEval_def,
    ← tsum_mul_left]
  exact tsum_congr fun r ↦ by rw [pow_add]; ring

/-- Punctured-disc `zpow` form $q^{-k^2} C_k(q) = \text{`shiftedOddPartMultSeriesEval` } k\ q$ for
`q ≠ 0` and `‖q‖ < 1` in a complete normed field `𝕜`. -/
theorem zpow_neg_sq_mul_oddPartMultSeriesEval (k : ℕ) {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    q ^ (-((k ^ 2 : ℕ) : ℤ)) * oddPartMultSeriesEval k q =
      shiftedOddPartMultSeriesEval k q := by
  rw [oddPartMultSeriesEval_eq_pow_sq_mul_shifted k hq, zpow_neg, zpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero _ hq0)]

/-- Small-$q$ asymptotic bound $A_k(q) = O(q^{k(k + 1) / 2})$ as $q \to 0$ in a complete normed
field `𝕜`. -/
theorem isBigO_partMultSeriesEval_pow_tri (k : ℕ) :
    partMultSeriesEval k =O[𝓝 (0 : 𝕜)] fun q ↦ q ^ (k * (k + 1) / 2) := by
  rw [isBigO_iff]
  refine ⟨∑' m : ℕ, (partMultSum k (m + k * (k + 1) / 2) : ℝ) * (1 / 2 : ℝ) ^ m, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  have hqr : ‖q‖ ≤ 1 / 2 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hq
  rw [partMultSeriesEval_eq_pow_tri_mul_shifted k (hqr.trans_lt (by norm_num)), norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_shiftedPartMultSeriesEval_le k (by norm_num) hq) (norm_nonneg _)

/-- Small-$q$ asymptotic bound $C_k(q) = O(q^{k^2})$ as $q \to 0$ in a complete normed field `𝕜`. -/
theorem isBigO_oddPartMultSeriesEval_pow_sq (k : ℕ) :
    oddPartMultSeriesEval k =O[𝓝 (0 : 𝕜)] fun q ↦ q ^ (k ^ 2) := by
  rw [isBigO_iff]
  refine ⟨∑' m : ℕ, (oddPartMultSum k (m + k ^ 2) : ℝ) * (1 / 2 : ℝ) ^ m, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  have hqr : ‖q‖ ≤ 1 / 2 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hq
  rw [oddPartMultSeriesEval_eq_pow_sq_mul_shifted k (hqr.trans_lt (by norm_num)), norm_mul,
    mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_shiftedOddPartMultSeriesEval_le k (by norm_num) hq) (norm_nonneg _)

end Complete

end ConvergenceNormed

section ComplexHolomorphy

private lemma differentiableOn_unitDisc_tsum_natCast {c : ℕ → ℕ}
    (hc : ∀ {r : ℝ}, 0 ≤ r → r < 1 → Summable fun n : ℕ ↦ (c n : ℝ) * r ^ n) :
    DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * q ^ n) {q : ℂ | ‖q‖ < 1} := by
  intro z hz
  rw [Set.mem_ofPred_eq] at hz
  let r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r]; linarith
  have hd : DifferentiableOn ℂ (fun q : ℂ ↦ ∑' n : ℕ, (c n : ℂ) * q ^ n)
      (Metric.ball (0 : ℂ) r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (hc hr0 hr1)
      (fun n ↦ (differentiableOn_id.pow n).const_mul (c n : ℂ)) Metric.isOpen_ball
      fun n w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le n) (Nat.cast_nonneg _)
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hzr)).differentiableWithinAt

/-- Complex differentiability (holomorphy) of `partMultSeriesEval k` on the open unit disc
`{q : ℂ | ‖q‖ < 1}`. -/
theorem differentiableOn_partMultSeriesEval (k : ℕ) :
    DifferentiableOn ℂ (partMultSeriesEval k) {q : ℂ | ‖q‖ < 1} :=
  differentiableOn_unitDisc_tsum_natCast fun hr0 hr1 ↦
    summable_partMultSum_mul_pow (𝕜 := ℝ) k (by rwa [Real.norm_of_nonneg hr0])

/-- Complex differentiability (holomorphy) of `oddPartMultSeriesEval k` on the open unit disc
`{q : ℂ | ‖q‖ < 1}`. -/
theorem differentiableOn_oddPartMultSeriesEval (k : ℕ) :
    DifferentiableOn ℂ (oddPartMultSeriesEval k) {q : ℂ | ‖q‖ < 1} :=
  differentiableOn_unitDisc_tsum_natCast fun hr0 hr1 ↦
    summable_oddPartMultSum_mul_pow (𝕜 := ℝ) k (by rwa [Real.norm_of_nonneg hr0])

end ComplexHolomorphy

section PositivityAndDivergence

/-- Leading-monomial real lower bound $q^{k(k + 1) / 2} \le A_k(q)$ for $q \in [0, 1)$. -/
theorem pow_tri_le_partMultSeriesEval_real (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q ^ (k * (k + 1) / 2) ≤ partMultSeriesEval k q := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  rw [partMultSeriesEval_def]
  have hle := (summable_partMultSum_mul_pow k hqn).le_tsum (k * (k + 1) / 2)
    fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n)
  rwa [partMultSum_tri, Nat.cast_one, one_mul] at hle

/-- Nonnegativity $A_k(q) \ge 0$ for real $q \in [0, 1)$. -/
theorem partMultSeriesEval_real_nonneg (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ partMultSeriesEval k q :=
  (pow_nonneg hq0 _).trans (pow_tri_le_partMultSeriesEval_real k hq0 hq1)

/-- Strict real positivity $A_k(q) > 0$ for $q \in (0, 1)$. -/
theorem partMultSeriesEval_real_pos (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < partMultSeriesEval k q :=
  (pow_pos hq0 _).trans_le (pow_tri_le_partMultSeriesEval_real k hq0.le hq1)

/-- Leading-monomial real lower bound $q^{k^2} \le C_k(q)$ for $q \in [0, 1)$. -/
theorem pow_sq_le_oddPartMultSeriesEval_real (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q ^ (k ^ 2) ≤ oddPartMultSeriesEval k q := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  rw [oddPartMultSeriesEval_def]
  have hle := (summable_oddPartMultSum_mul_pow k hqn).le_tsum (k ^ 2)
    fun n _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 n)
  rwa [oddPartMultSum_sq, Nat.cast_one, one_mul] at hle

/-- Nonnegativity $C_k(q) \ge 0$ for real $q \in [0, 1)$. -/
theorem oddPartMultSeriesEval_real_nonneg (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ oddPartMultSeriesEval k q :=
  (pow_nonneg hq0 _).trans (pow_sq_le_oddPartMultSeriesEval_real k hq0 hq1)

/-- Strict real positivity $C_k(q) > 0$ for $q \in (0, 1)$. -/
theorem oddPartMultSeriesEval_real_pos (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < oddPartMultSeriesEval k q :=
  (pow_pos hq0 _).trans_le (pow_sq_le_oddPartMultSeriesEval_real k hq0.le hq1)

private lemma not_summable_of_subseq_one_le {𝕜 : Type*} [NormedField 𝕜]
    (hcast : ∀ m : ℕ, 1 ≤ m → (1 : ℝ) ≤ ‖(m : 𝕜)‖) {c : ℕ → ℕ} {idx : ℕ → ℕ}
    (hidx : Tendsto idx atTop atTop) (hc : ∀ r : ℕ, 1 ≤ c (idx r))
    {q : 𝕜} (hq : 1 ≤ ‖q‖) :
    ¬ Summable fun n : ℕ ↦ (c n : 𝕜) * q ^ n := by
  intro hsum
  have htend := (hsum.tendsto_atTop_zero.norm).comp hidx
  rw [norm_zero] at htend
  obtain ⟨r, hr⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 1 one_pos)
  have hlt := hr r le_rfl
  dsimp only [Function.comp_apply] at hlt
  rw [norm_mul, norm_pow] at hlt
  have hge : (1 : ℝ) ≤ ‖(c (idx r) : 𝕜)‖ * ‖q‖ ^ idx r :=
    one_le_mul_of_one_le_of_one_le (hcast _ (hc r)) (one_le_pow₀ hq)
  linarith

/-- Boundary divergence over `ℝ`: for `1 ≤ k` and `1 ≤ |q|`, the series
$\sum_{n = 0}^\infty \mathfrak{m}(k; n)\, q^n$ is not summable. -/
theorem not_summable_real_partMultSum_of_one_le_abs {k : ℕ} (hk : 1 ≤ k) {q : ℝ}
    (hq : 1 ≤ |q|) :
    ¬ Summable fun n : ℕ ↦ (partMultSum k n : ℝ) * q ^ n :=
  not_summable_of_subseq_one_le (fun m hm ↦ by rw [Real.norm_natCast]; exact_mod_cast hm)
    (tendsto_add_atTop_nat (k * (k + 1) / 2))
    (fun r ↦ one_le_partMultSum_of_tri_le hk (Nat.le_add_left _ r))
    (by rwa [Real.norm_eq_abs])

/-- Boundary divergence over `ℝ` for odd parts: for `1 ≤ k` and `1 ≤ |q|`, the series
$\sum_{n = 0}^\infty \mathfrak{m}_{\mathrm{odd}}(k; n)\, q^n$ is not summable. -/
theorem not_summable_real_oddPartMultSum_of_one_le_abs {k : ℕ} (hk : 1 ≤ k) {q : ℝ}
    (hq : 1 ≤ |q|) :
    ¬ Summable fun n : ℕ ↦ (oddPartMultSum k n : ℝ) * q ^ n :=
  not_summable_of_subseq_one_le (fun m hm ↦ by rw [Real.norm_natCast]; exact_mod_cast hm)
    (tendsto_atTop_mono (fun r : ℕ ↦ show r ≤ k ^ 2 + 2 * r by omega) tendsto_id)
    (fun r ↦ one_le_oddPartMultSum_sq_add_two_mul k r hk)
    (by rwa [Real.norm_eq_abs])

/-- Boundary divergence over `ℂ`: for `1 ≤ k` and `1 ≤ ‖q‖`, the series
$\sum_{n = 0}^\infty \mathfrak{m}(k; n)\, q^n$ is not summable. -/
theorem not_summable_complex_partMultSum_of_one_le_norm {k : ℕ} (hk : 1 ≤ k) {q : ℂ}
    (hq : 1 ≤ ‖q‖) :
    ¬ Summable fun n : ℕ ↦ (partMultSum k n : ℂ) * q ^ n :=
  not_summable_of_subseq_one_le (fun m hm ↦ by rw [Complex.norm_natCast]; exact_mod_cast hm)
    (tendsto_add_atTop_nat (k * (k + 1) / 2))
    (fun r ↦ one_le_partMultSum_of_tri_le hk (Nat.le_add_left _ r)) hq

/-- Boundary divergence over `ℂ` for odd parts: for `1 ≤ k` and `1 ≤ ‖q‖`, the series
$\sum_{n = 0}^\infty \mathfrak{m}_{\mathrm{odd}}(k; n)\, q^n$ is not summable. -/
theorem not_summable_complex_oddPartMultSum_of_one_le_norm {k : ℕ} (hk : 1 ≤ k) {q : ℂ}
    (hq : 1 ≤ ‖q‖) :
    ¬ Summable fun n : ℕ ↦ (oddPartMultSum k n : ℂ) * q ^ n :=
  not_summable_of_subseq_one_le (fun m hm ↦ by rw [Complex.norm_natCast]; exact_mod_cast hm)
    (tendsto_atTop_mono (fun r : ℕ ↦ show r ≤ k ^ 2 + 2 * r by omega) tendsto_id)
    (fun r ↦ one_le_oddPartMultSum_sq_add_two_mul k r hk) hq

end PositivityAndDivergence

/-! ### Section 3: Analytic Strict-Chain Identities on the Open Unit Disc -/

section StrictChain

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma one_sub_norm_pow_le_norm_one_sub_pow (q : 𝕜) (s : ℕ) :
    1 - ‖q‖ ^ s ≤ ‖1 - q ^ s‖ := by
  have h := norm_sub_norm_le (1 : 𝕜) (q ^ s); rw [norm_one, norm_pow] at h; linarith

/-- For `‖q‖ < 1` and `1 ≤ s`, `1 - q ^ s ≠ 0` in any normed field `𝕜`. -/
theorem one_sub_pow_ne_zero_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {s : ℕ} (hs : 1 ≤ s) :
    1 - q ^ s ≠ 0 := by
  intro h0
  have hpos : 0 < 1 - ‖q‖ ^ s := sub_pos.mpr (pow_lt_one₀ (norm_nonneg q) hq (by omega))
  have hle := one_sub_norm_pow_le_norm_one_sub_pow q s
  rw [h0, norm_zero] at hle; linarith

/-- Single-factor geometric-derivative identity: for `‖q‖ < 1` and `1 ≤ s`,
$\sum_{m = 0}^\infty (m + 1)\, q^{(m + 1) s} = q^s / (1 - q^s)^2$. -/
theorem hasSum_succ_mul_pow_mul {q : 𝕜} (hq : ‖q‖ < 1) {s : ℕ} (hs : 1 ≤ s) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : 𝕜) * q ^ ((m + 1) * s)) (q ^ s / (1 - q ^ s) ^ 2) := by
  have hqs : ‖q ^ s‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hbase := hasSum_coe_mul_geometric_of_norm_lt_one hqs
  have hshift := (hasSum_nat_add_iff' 1).mpr hbase
  rw [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hshift
  exact hshift.congr_fun fun m ↦ by rw [Nat.cast_add, Nat.cast_one, ← pow_mul, mul_comm s (m + 1)]

/-- Absolute summability of the single-factor series $\sum_{m = 0}^\infty (m + 1)\, q^{(m + 1) s}$
for `‖q‖ < 1` and `1 ≤ s`. -/
theorem summable_norm_succ_mul_pow_mul {q : 𝕜} (hq : ‖q‖ < 1) {s : ℕ} (hs : 1 ≤ s) :
    Summable fun m : ℕ ↦ ‖((m + 1 : ℕ) : 𝕜) * q ^ ((m + 1) * s)‖ := by
  have hdom := (hasSum_succ_mul_pow_mul (𝕜 := ℝ)
    (by rwa [Real.norm_of_nonneg (norm_nonneg q)] : ‖‖q‖‖ < 1) hs).summable
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_natCast_le _) (pow_nonneg (norm_nonneg q) _)

/-- Norm majorant bound $\sum_{m = 0}^\infty \lVert (m + 1)\, q^{(m + 1) s} \rVert \le
\lVert q \rVert^s / (1 - \lVert q \rVert^s)^2$ for `‖q‖ < 1` and `1 ≤ s`. -/
theorem tsum_norm_succ_mul_pow_mul_le {q : 𝕜} (hq : ‖q‖ < 1) {s : ℕ} (hs : 1 ≤ s) :
    (∑' m : ℕ, ‖((m + 1 : ℕ) : 𝕜) * q ^ ((m + 1) * s)‖) ≤ ‖q‖ ^ s / (1 - ‖q‖ ^ s) ^ 2 := by
  have hdom := hasSum_succ_mul_pow_mul (𝕜 := ℝ)
    (by rwa [Real.norm_of_nonneg (norm_nonneg q)] : ‖‖q‖‖ < 1) hs
  rw [← hdom.tsum_eq]
  refine Summable.tsum_le_tsum (fun m ↦ ?_) (summable_norm_succ_mul_pow_mul hq hs) hdom.summable
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_natCast_le _) (pow_nonneg (norm_nonneg q) _)

private lemma hasSum_pi_fin_prod {k : ℕ} {f : Fin k → ℕ → 𝕜} {a : Fin k → 𝕜}
    (hf : ∀ i, HasSum (f i) (a i)) (hfn : ∀ i, Summable fun m : ℕ ↦ ‖f i m‖) :
    (Summable fun m : Fin k → ℕ ↦ ‖∏ i : Fin k, f i (m i)‖) ∧
      HasSum (fun m : Fin k → ℕ ↦ ∏ i : Fin k, f i (m i)) (∏ i : Fin k, a i) := by
  induction k with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    have hsum := hasSum_fintype (fun m : Fin 0 → ℕ ↦ ∏ i : Fin 0, f i (m i))
    rwa [Fintype.sum_unique] at hsum
  | succ k ih =>
    obtain ⟨ih_norm, ih_sum⟩ := ih (fun i ↦ hf i.succ) (fun i ↦ hfn i.succ)
    let e : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    let g : (Fin k → ℕ) → 𝕜 := fun m ↦ ∏ i : Fin k, f i.succ (m i)
    have hp_norm : Summable fun p : ℕ × (Fin k → ℕ) ↦ ‖f 0 p.1 * g p.2‖ :=
      Summable.mul_norm (f := f 0) (g := g) (hfn 0) ih_norm
    have hp_sum : HasSum (fun p : ℕ × (Fin k → ℕ) ↦ f 0 p.1 * g p.2)
        (a 0 * ∏ i : Fin k, a i.succ) :=
      (hf 0).mul ih_sum (summable_mul_of_summable_norm' (f := f 0) (g := g)
        (hfn 0) (hf 0).summable ih_norm ih_sum.summable)
    have hrew : ∀ m : Fin (k + 1) → ℕ,
        (∏ i : Fin (k + 1), f i (m i)) = f 0 (e.symm m).1 * g (e.symm m).2 :=
      fun m ↦ Fin.prod_univ_succ fun i ↦ f i (m i)
    refine ⟨(e.symm.summable_iff.mpr hp_norm).congr fun m ↦ congrArg norm (hrew m).symm, ?_⟩
    rw [Fin.prod_univ_succ]
    exact (e.symm.hasSum_iff.mpr hp_sum).congr_fun fun m ↦ hrew m

private def strictChainProdEquiv (k : ℕ) :
    ({s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} × (Fin k → ℕ)) ≃
      {sm : (Fin k → ℕ) × (Fin k → ℕ) //
        StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} where
  toFun p := ⟨(p.1.val, fun i ↦ p.2 i + 1), p.1.property.1, p.1.property.2, fun _ ↦ Nat.succ_pos _⟩
  invFun u := ⟨⟨u.val.1, u.property.1, u.property.2.1⟩, fun i ↦ u.val.2 i - 1⟩
  left_inv _ := Prod.ext (Subtype.ext rfl) (funext fun _ ↦ rfl)
  right_inv u := Subtype.ext <| Prod.ext rfl <| funext fun i ↦ Nat.sub_add_cancel (u.property.2.2 i)

private lemma hasSum_fin_prod_geom_deriv {k : ℕ} {q : 𝕜} (hq : ‖q‖ < 1) {d : Fin k → ℕ}
    (hd : ∀ i, 1 ≤ d i) :
    HasSum (fun m : Fin k → ℕ ↦ ((∏ i, (m i + 1) : ℕ) : 𝕜) * q ^ (∑ i, (m i + 1) * d i))
      (∏ i, q ^ d i / (1 - q ^ d i) ^ 2) := by
  refine ((hasSum_pi_fin_prod
    (f := fun i m ↦ ((m + 1 : ℕ) : 𝕜) * q ^ ((m + 1) * d i))
    (a := fun i ↦ q ^ d i / (1 - q ^ d i) ^ 2)
    (fun i ↦ hasSum_succ_mul_pow_mul hq (hd i))
    (fun i ↦ summable_norm_succ_mul_pow_mul hq (hd i))).2).congr_fun fun m ↦ ?_
  rw [Finset.prod_mul_distrib, Nat.cast_prod, Finset.prod_pow_eq_pow_sum]

private lemma hasSum_weightFiber_of_bound (k n M : ℕ) (wfn : ℕ → ℕ)
    (hwfn : ∀ x, 1 ≤ x → x ≤ wfn x) (hM : n ≤ M) (q : 𝕜) :
    let valid := (strictChains k n ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 M).filter
      fun sm : (Fin k → ℕ) × (Fin k → ℕ) ↦ ∑ i, sm.2 i * wfn (sm.1 i) = n
    HasSum
      (fun u : {sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
          StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} //
          ∑ i, sm.val.2 i * wfn (sm.val.1 i) = n} ↦
        ((∏ i, u.val.val.2 i : ℕ) : 𝕜) * q ^ (∑ i, u.val.val.2 i * wfn (u.val.val.1 i)))
      (((∑ sm ∈ valid, ∏ i, sm.2 i : ℕ) : 𝕜) * q ^ n) := by
  intro valid
  let eqv : {sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
      StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} //
      ∑ i, sm.val.2 i * wfn (sm.val.1 i) = n} ≃ {sm // sm ∈ valid} :=
    { toFun := fun u ↦ ⟨u.val.val, by
        simp only [valid, Finset.mem_filter, Finset.mem_product, mem_strictChains,
          Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨⟨⟨u.val.property.1, fun i ↦ ⟨u.val.property.2.1 i, ?_⟩⟩, fun i ↦
            ⟨u.val.property.2.2 i, ?_⟩⟩, u.property⟩
        · have hle := u.property ▸ Finset.single_le_sum
            (f := fun j : Fin k ↦ u.val.val.2 j * wfn (u.val.val.1 j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          exact (hwfn _ (u.val.property.2.1 i)).trans ((Nat.le_mul_of_pos_left _
              (u.val.property.2.2 i)).trans hle)
        · have hle := u.property ▸ Finset.single_le_sum
            (f := fun j : Fin k ↦ u.val.val.2 j * wfn (u.val.val.1 j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have hpos : 0 < wfn (u.val.val.1 i) :=
              (u.val.property.2.1 i).trans (hwfn _ (u.val.property.2.1 i))
          exact ((Nat.le_mul_of_pos_right _ hpos).trans hle).trans hM⟩
      invFun := fun v ↦
        let hv := Finset.mem_filter.mp v.property
        let hp := Finset.mem_product.mp hv.1
        let hs := mem_strictChains.mp hp.1
        let hm := Fintype.mem_piFinset.mp hp.2
        ⟨⟨v.val, hs.1, fun i ↦ (hs.2 i).1, fun i ↦ (Finset.mem_Icc.mp (hm i)).1⟩, hv.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← eqv.symm.hasSum_iff]
  have hval : (∑ v : {sm // sm ∈ valid},
      ((∏ i, v.val.2 i : ℕ) : 𝕜) * q ^ (∑ i, v.val.2 i * wfn (v.val.1 i))) =
      ((∑ sm ∈ valid, ∏ i, sm.2 i : ℕ) : 𝕜) * q ^ n := by
    calc (∑ v : {sm // sm ∈ valid},
          ((∏ i, v.val.2 i : ℕ) : 𝕜) * q ^ (∑ i, v.val.2 i * wfn (v.val.1 i)))
        = ∑ v : {sm // sm ∈ valid}, ((∏ i, v.val.2 i : ℕ) : 𝕜) * q ^ n :=
          Finset.sum_congr rfl fun v _ ↦ by rw [(Finset.mem_filter.mp v.property).2]
      _ = ((∑ sm ∈ valid, ∏ i, sm.2 i : ℕ) : 𝕜) * q ^ n := by
          rw [Finset.sum_coe_sort valid (fun sm ↦ ((∏ i, sm.2 i : ℕ) : 𝕜) * q ^ n),
            ← Finset.sum_mul, Nat.cast_sum]
  rw [← hval]; exact hasSum_fintype _

private lemma hasSum_weightFiber_partMult (k n : ℕ) (q : 𝕜) :
    HasSum
      (fun u : {sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
          StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} //
          ∑ i, sm.val.2 i * sm.val.1 i = n} ↦
        ((∏ i, u.val.val.2 i : ℕ) : 𝕜) * q ^ (∑ i, u.val.val.2 i * u.val.val.1 i))
      ((partMultSum k n : 𝕜) * q ^ n) := by
  have h := hasSum_weightFiber_of_bound k n n id (fun _ _ ↦ le_rfl) le_rfl q
  have hsum : (∑ sm ∈ (strictChains k n ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 n).filter
      (fun sm : (Fin k → ℕ) × (Fin k → ℕ) ↦ ∑ i, sm.2 i * sm.1 i = n), ∏ i, sm.2 i) =
      partMultSum k n := by
    rw [partMultSum_eq_sum_strictChains (le_rfl : n ≤ n), Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter ..).symm
  simpa only [id_eq, hsum] using h

private lemma hasSum_weightFiber_oddPartMult (k n : ℕ) (q : 𝕜) :
    HasSum
      (fun u : {sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
          StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} //
          ∑ i, sm.val.2 i * (2 * sm.val.1 i - 1) = n} ↦
        ((∏ i, u.val.val.2 i : ℕ) : 𝕜) * q ^ (∑ i, u.val.val.2 i * (2 * u.val.val.1 i - 1)))
      ((oddPartMultSum k n : 𝕜) * q ^ n) := by
  have h := hasSum_weightFiber_of_bound k n (2 * n) (fun x ↦ 2 * x - 1)
    (fun _ hx ↦ by omega) (by omega) q
  have hsum :
      (∑ sm ∈ (strictChains k n ×ˢ Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 (2 * n)).filter
        (fun sm : (Fin k → ℕ) × (Fin k → ℕ) ↦ ∑ i, sm.2 i * (2 * sm.1 i - 1) = n), ∏ i, sm.2 i) =
      oddPartMultSum k n := by
    rw [oddPartMultSum_eq_sum_strictChains (N := n) (by omega), Finset.sum_filter,
      Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter ..).symm
  simpa only [hsum] using h

private lemma summable_real_strictChainTuple_of_fiber {k : ℕ} {wfn : ℕ → ℕ} {c : ℕ → ℕ}
    (hfib : ∀ n (r : ℝ), HasSum
      (fun u : {sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
          StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} //
          ∑ i, sm.val.2 i * wfn (sm.val.1 i) = n} ↦
        ((∏ i, u.val.val.2 i : ℕ) : ℝ) * r ^ (∑ i, u.val.val.2 i * wfn (u.val.val.1 i)))
      ((c n : ℝ) * r ^ n))
    {r : ℝ} (hr0 : 0 ≤ r) (hc : Summable fun n : ℕ ↦ (c n : ℝ) * r ^ n) :
    Summable fun sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
        StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} ↦
      ((∏ i, sm.val.2 i : ℕ) : ℝ) * r ^ (∑ i, sm.val.2 i * wfn (sm.val.1 i)) := by
  rw [← (Equiv.sigmaFiberEquiv (fun sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
      StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} ↦
      ∑ i, sm.val.2 i * wfn (sm.val.1 i))).summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)).mpr
    ⟨fun n ↦ (hfib n r).summable, hc.congr fun n ↦ (hfib n r).tsum_eq.symm⟩

/-- Absolute summability of the flattened `(chain, multiplicity)` series
$\sum_{s, m} (\prod_i m_i)\, q^{\sum_i m_i s_i}$ on $\lVert q \rVert < 1$ over any normed field
`𝕜`. -/
theorem summable_norm_strictChainTuple_partMult (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
        StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} ↦
      ‖((∏ i, sm.val.2 i : ℕ) : 𝕜) * q ^ (∑ i, sm.val.2 i * sm.val.1 i)‖ := by
  have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  refine (summable_real_strictChainTuple_of_fiber (wfn := id) (hasSum_weightFiber_partMult k)
    (norm_nonneg q) (summable_partMultSum_mul_pow (𝕜 := ℝ) k hqn)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun sm ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_natCast_le _) (pow_nonneg (norm_nonneg q) _)

/-- Absolute summability of the flattened odd-parts `(chain, multiplicity)` series
$\sum_{s, m} (\prod_i m_i)\, q^{\sum_i m_i (2 s_i - 1)}$ on $\lVert q \rVert < 1$ over any normed
field `𝕜`. -/
theorem summable_norm_strictChainTuple_oddPartMult (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
        StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} ↦
      ‖((∏ i, sm.val.2 i : ℕ) : 𝕜) * q ^ (∑ i, sm.val.2 i * (2 * sm.val.1 i - 1))‖ := by
  have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  refine (summable_real_strictChainTuple_of_fiber (wfn := fun x ↦ 2 * x - 1)
    (hasSum_weightFiber_oddPartMult k) (norm_nonneg q)
    (summable_oddPartMultSum_mul_pow (𝕜 := ℝ) k hqn)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun sm ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_natCast_le _) (pow_nonneg (norm_nonneg q) _)

private lemma summable_norm_strictChain_of_tuple {k : ℕ} {wfn : ℕ → ℕ}
    (hwfn : ∀ x, 1 ≤ x → 1 ≤ wfn x) {q : 𝕜} (hq : ‖q‖ < 1)
    (htuple : Summable fun sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
        StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i} ↦
      ((∏ i, sm.val.2 i : ℕ) : ℝ) * ‖q‖ ^ (∑ i, sm.val.2 i * wfn (sm.val.1 i))) :
    Summable fun s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} ↦
      ‖∏ i, q ^ wfn (s.val i) / (1 - q ^ wfn (s.val i)) ^ 2‖ := by
  have hprod : Summable fun p : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} × (Fin k → ℕ) ↦
      ((∏ i, (p.2 i + 1) : ℕ) : ℝ) * ‖q‖ ^ (∑ i, (p.2 i + 1) * wfn (p.1.val i)) :=
    (strictChainProdEquiv k).summable_iff.mpr htuple
  have hdom : Summable fun s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} ↦
      ∑' m : Fin k → ℕ, ((∏ i, (m i + 1) : ℕ) : ℝ) * ‖q‖ ^ (∑ i, (m i + 1) * wfn (s.val i)) :=
    ((summable_prod_of_nonneg fun _ ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) _)).mp hprod).2
  have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  have hd : ∀ i : Fin k, 1 ≤ wfn (s.val i) := fun i ↦ hwfn _ (s.property.2 i)
  rw [(hasSum_fin_prod_geom_deriv (𝕜 := ℝ) hqn hd).tsum_eq, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [norm_div, norm_pow, norm_pow]
  have hpos : 0 < 1 - ‖q‖ ^ wfn (s.val i) :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg q) hq (by have := hd i; omega))
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _) (pow_pos hpos 2)
    (pow_le_pow_left₀ hpos.le (one_sub_norm_pow_le_norm_one_sub_pow q (wfn (s.val i))) 2)

/-- Absolute summability of the strict-chain rational series
$\sum_{0 < s_1 < \dots < s_k} \prod_{i = 1}^k \frac{q^{s_i}}{(1 - q^{s_i})^2}$ on
$\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_strictChain_partMult (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} ↦
      ‖∏ i, q ^ s.val i / (1 - q ^ s.val i) ^ 2‖ := by
  have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  exact summable_norm_strictChain_of_tuple (wfn := id) (fun _ hx ↦ hx) hq
    (summable_real_strictChainTuple_of_fiber (wfn := id) (hasSum_weightFiber_partMult k)
      (norm_nonneg q) (summable_partMultSum_mul_pow (𝕜 := ℝ) k hqn))

/-- Absolute summability of the odd-parts strict-chain rational series
$\sum_{0 < s_1 < \dots < s_k} \prod_{i = 1}^k \frac{q^{2 s_i - 1}}{(1 - q^{2 s_i - 1})^2}$ on
$\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_strictChain_oddPartMult (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} ↦
      ‖∏ i, q ^ (2 * s.val i - 1) / (1 - q ^ (2 * s.val i - 1)) ^ 2‖ := by
  have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  exact summable_norm_strictChain_of_tuple (wfn := fun x ↦ 2 * x - 1) (fun _ hx ↦ by omega) hq
    (summable_real_strictChainTuple_of_fiber (wfn := fun x ↦ 2 * x - 1)
      (hasSum_weightFiber_oddPartMult k) (norm_nonneg q)
      (summable_oddPartMultSum_mul_pow (𝕜 := ℝ) k hqn))

section Complete

variable [CompleteSpace 𝕜]

/-- Flattened strict-chain and multiplicity-tuple expansion of `partMultSeriesEval k q` on
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem tsum_strictChain_mul_pow_eq_partMultSeriesEval (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
        StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i},
      ((∏ i, sm.val.2 i : ℕ) : 𝕜) * q ^ (∑ i, sm.val.2 i * sm.val.1 i)) =
      partMultSeriesEval k q := by
  have hsum := (summable_norm_strictChainTuple_partMult k hq).of_norm
  have hfib := hsum.hasSum.tsum_fiberwise fun sm ↦ ∑ i, sm.val.2 i * sm.val.1 i
  rw [← hfib.tsum_eq, partMultSeriesEval_def]
  exact tsum_congr fun n ↦ (hasSum_weightFiber_partMult k n q).tsum_eq

/-- `HasSum` form of the analytic strict-chain rational identity for `partMultSeriesEval k q` on
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem hasSum_strictChain_partMultSeriesEval (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} ↦
      ∏ i, q ^ s.val i / (1 - q ^ s.val i) ^ 2)
      (partMultSeriesEval k q) := by
  have htuple := (summable_norm_strictChainTuple_partMult k hq).of_norm
  have hprod : Summable fun p : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} × (Fin k → ℕ) ↦
      ((∏ i, (p.2 i + 1) : ℕ) : 𝕜) * q ^ (∑ i, (p.2 i + 1) * p.1.val i) :=
    (strictChainProdEquiv k).summable_iff.mpr htuple
  have hf : ∀ s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i},
      HasSum (fun m : Fin k → ℕ ↦ ((∏ i, (m i + 1) : ℕ) : 𝕜) * q ^ (∑ i, (m i + 1) * s.val i))
        (∏ i, q ^ s.val i / (1 - q ^ s.val i) ^ 2) :=
    fun s ↦ hasSum_fin_prod_geom_deriv hq s.property.2
  rw [← tsum_strictChain_mul_pow_eq_partMultSeriesEval k hq, ← (strictChainProdEquiv k).tsum_eq]
  exact hprod.hasSum.prod_fiberwise hf

/-- **Analytic strict-chain identity (product form)**: for $\lVert q \rVert < 1$ in a complete
normed field `𝕜`,
$\sum_{0 < s_1 < \dots < s_k} \prod_{i = 1}^k \frac{q^{s_i}}{(1 - q^{s_i})^2} = A_k(q)$. -/
theorem tsum_strictChain_prod_eq_partMultSeriesEval (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i},
      ∏ i, q ^ s.val i / (1 - q ^ s.val i) ^ 2) = partMultSeriesEval k q :=
  (hasSum_strictChain_partMultSeriesEval k hq).tsum_eq

/-- **Analytic strict-chain identity (single-fraction form)**: for $\lVert q \rVert < 1$ in a
complete normed field `𝕜`,
$\sum_{0 < s_1 < \dots < s_k} \frac{q^{\sum_i s_i}}{\prod_i (1 - q^{s_i})^2} = A_k(q)$. -/
theorem tsum_strictChain_div_eq_partMultSeriesEval (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i},
      q ^ (∑ i, s.val i) / ∏ i, (1 - q ^ s.val i) ^ 2) = partMultSeriesEval k q := by
  rw [← tsum_strictChain_prod_eq_partMultSeriesEval k hq]
  exact tsum_congr fun s ↦ by rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

/-- Flattened strict-chain and multiplicity-tuple expansion of `oddPartMultSeriesEval k q` on
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem tsum_strictChain_mul_pow_eq_oddPartMultSeriesEval (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' sm : {sm : (Fin k → ℕ) × (Fin k → ℕ) //
        StrictMono sm.1 ∧ (∀ i, 1 ≤ sm.1 i) ∧ ∀ i, 1 ≤ sm.2 i},
      ((∏ i, sm.val.2 i : ℕ) : 𝕜) * q ^ (∑ i, sm.val.2 i * (2 * sm.val.1 i - 1))) =
      oddPartMultSeriesEval k q := by
  have hsum := (summable_norm_strictChainTuple_oddPartMult k hq).of_norm
  have hfib := hsum.hasSum.tsum_fiberwise fun sm ↦ ∑ i, sm.val.2 i * (2 * sm.val.1 i - 1)
  rw [← hfib.tsum_eq, oddPartMultSeriesEval_def]
  exact tsum_congr fun n ↦ (hasSum_weightFiber_oddPartMult k n q).tsum_eq

/-- `HasSum` form of the analytic odd-parts strict-chain rational identity for
`oddPartMultSeriesEval k q` on $\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem hasSum_strictChain_oddPartMultSeriesEval (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} ↦
      ∏ i, q ^ (2 * s.val i - 1) / (1 - q ^ (2 * s.val i - 1)) ^ 2)
      (oddPartMultSeriesEval k q) := by
  have htuple := (summable_norm_strictChainTuple_oddPartMult k hq).of_norm
  have hprod : Summable fun p : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i} × (Fin k → ℕ) ↦
      ((∏ i, (p.2 i + 1) : ℕ) : 𝕜) * q ^ (∑ i, (p.2 i + 1) * (2 * p.1.val i - 1)) :=
    (strictChainProdEquiv k).summable_iff.mpr htuple
  have hf : ∀ s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i},
      HasSum
        (fun m : Fin k → ℕ ↦
          ((∏ i, (m i + 1) : ℕ) : 𝕜) * q ^ (∑ i, (m i + 1) * (2 * s.val i - 1)))
        (∏ i, q ^ (2 * s.val i - 1) / (1 - q ^ (2 * s.val i - 1)) ^ 2) :=
    fun s ↦ hasSum_fin_prod_geom_deriv hq fun i ↦ by have := s.property.2 i; omega
  rw [← tsum_strictChain_mul_pow_eq_oddPartMultSeriesEval k hq,
    ← (strictChainProdEquiv k).tsum_eq]
  exact hprod.hasSum.prod_fiberwise hf

/-- **Analytic odd-parts strict-chain identity (product form)**: for $\lVert q \rVert < 1$ in a
complete normed field `𝕜`,
$\sum_{0 < s_1 < \dots < s_k} \prod_{i = 1}^k \frac{q^{2 s_i - 1}}{(1 - q^{2 s_i - 1})^2} =
C_k(q)$. -/
theorem tsum_strictChain_prod_eq_oddPartMultSeriesEval (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i},
      ∏ i, q ^ (2 * s.val i - 1) / (1 - q ^ (2 * s.val i - 1)) ^ 2) =
      oddPartMultSeriesEval k q :=
  (hasSum_strictChain_oddPartMultSeriesEval k hq).tsum_eq

/-- **Analytic odd-parts strict-chain identity (single-fraction form)**: for $\lVert q \rVert < 1$
in a complete normed field `𝕜`,
$\sum_{0 < s_1 < \dots < s_k} \frac{q^{(\sum_i 2 s_i) - k}}{\prod_i (1 - q^{2 s_i - 1})^2} =
C_k(q)$. -/
theorem tsum_strictChain_div_eq_oddPartMultSeriesEval (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' s : {s : Fin k → ℕ // StrictMono s ∧ ∀ i, 1 ≤ s i},
      q ^ ((∑ i, 2 * s.val i) - k) / ∏ i, (1 - q ^ (2 * s.val i - 1)) ^ 2) =
      oddPartMultSeriesEval k q := by
  rw [← tsum_strictChain_prod_eq_oddPartMultSeriesEval k hq]
  refine tsum_congr fun s ↦ ?_
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hexp : (∑ i : Fin k, (2 * s.val i - 1)) + k = ∑ i : Fin k, 2 * s.val i := by
    calc (∑ i : Fin k, (2 * s.val i - 1)) + k
        = (∑ i : Fin k, (2 * s.val i - 1)) + ∑ _i : Fin k, 1 := by simp
      _ = ∑ i : Fin k, (2 * s.val i - 1 + 1) := Finset.sum_add_distrib.symm
      _ = ∑ i : Fin k, 2 * s.val i := Finset.sum_congr rfl fun i _ ↦ by
        have := s.property.2 i; omega
  rw [show (∑ i : Fin k, 2 * s.val i) - k = ∑ i : Fin k, (2 * s.val i - 1) by omega]

end Complete

end StrictChain

/-! ### Section 4: Three-Colored Partition Product and Jacobi Cube Reciprocity -/

/-- Three-fold Cauchy convolution characterization of the `3`-colored partition count:
$p_3(n) = \sum_{a + b + c = n} p(a)\, p(b)\, p(c)$. -/
theorem card_threeColoredPartition_eq_sum_antidiagonalTuple (n : ℕ) :
    Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) =
      ∑ abc ∈ Finset.Nat.antidiagonalTuple 3 n,
        Fintype.card (abc 0).Partition * Fintype.card (abc 1).Partition *
          Fintype.card (abc 2).Partition := by
  have h3 : (fun _ : ℕ ↦ (3 : ℕ)) = fun _ ↦ 1 + (1 + 1) := rfl
  rw [Combinatorics.card_coloredPartition, h3, Combinatorics.weightedPartitionCount_add]
  simp_rw [Combinatorics.weightedPartitionCount_add, Combinatorics.weightedPartitionCount_const_one,
    Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_sigma' (Finset.antidiagonal n) (fun ij ↦ Finset.antidiagonal ij.2)]
  refine Finset.sum_nbij'
    (fun p : (Σ _ : ℕ × ℕ, ℕ × ℕ) ↦ fun i : Fin 3 ↦
      if i.val = 0 then p.1.1 else if i.val = 1 then p.2.1 else p.2.2)
    (fun abc : Fin 3 → ℕ ↦ ⟨(abc 0, abc 1 + abc 2), (abc 1, abc 2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, d⟩, ⟨b, c⟩⟩ hp
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hp
    dsimp only at hp
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
    change a + b + c = n; omega
  · intro abc habc
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at habc
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
    change (abc 0 + (abc 1 + abc 2) = n) ∧ (abc 1 + abc 2 = abc 1 + abc 2)
    exact ⟨by omega, rfl⟩
  · rintro ⟨⟨a, d⟩, ⟨b, c⟩⟩ hp
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hp
    dsimp only at hp
    change ⟨(a, b + c), (b, c)⟩ = (⟨(a, d), (b, c)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ)
    rw [hp.2]
  · intro abc _; ext i; fin_cases i <;> rfl
  · intro _ _; rfl

section ThreeColorNormed

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Non-vanishing $(q; q)_\infty \ne 0$ for $\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem qPochhammerInf_self_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq

/-- Non-vanishing $(q; q)_\infty^3 \ne 0$ for $\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem qPochhammerInf_self_cube_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q ^ 3 ≠ 0 :=
  pow_ne_zero 3 (qPochhammerInf_self_ne_zero hq)

/-- Absolute summability of $\sum_{n = 0}^\infty p_3(n)\, q^n$ on $\lVert q \rVert < 1$ over any
normed field `𝕜`. -/
theorem summable_norm_card_threeColoredPartition_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖(Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n‖ := by
  simpa only [Combinatorics.card_coloredPartition] using
    Combinatorics.summable_norm_weightedPartitionCount_mul_pow
      (Combinatorics.hasPolyWeightGrowth_const 3) hq

/-- Absolute summability of Jacobi's cube series
$\sum_{m = 0}^\infty (-1)^m (2m + 1)\, q^{m(m + 1) / 2}$ on $\lVert q \rVert < 1$ over any normed
field `𝕜`. -/
theorem summable_norm_jacobiCube_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ‖(-1 : 𝕜) ^ m * (2 * m + 1 : 𝕜) * q ^ (m * (m + 1) / 2)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_add_pow_mul_geometric 1 0 (norm_nonneg q) hq).mul_left 2)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, add_zero,
    pow_one]
  have hcast : (2 * m + 1 : 𝕜) = ((2 * m + 1 : ℕ) : 𝕜) := by push_cast; rfl
  have hn1 : ‖(2 * m + 1 : 𝕜)‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
    rw [hcast]; exact (norm_natCast_le _).trans (by push_cast; linarith)
  have htri : m ≤ m * (m + 1) / 2 := by
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
    rcases m with _ | m' <;> nlinarith
  have hpow : ‖q‖ ^ (m * (m + 1) / 2) ≤ ‖q‖ ^ m :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le htri
  calc ‖(2 * m + 1 : 𝕜)‖ * ‖q‖ ^ (m * (m + 1) / 2)
      ≤ (2 * ((m + 1 : ℕ) : ℝ)) * ‖q‖ ^ m :=
        mul_le_mul hn1 hpow (pow_nonneg (norm_nonneg q) _) (by positivity)
    _ = 2 * (((m + 1 : ℕ) : ℝ) * ‖q‖ ^ m) := by ring

section Complete

variable [CompleteSpace 𝕜]

/-- Summability of $\sum_{n = 0}^\infty p_3(n)\, q^n$ on $\lVert q \rVert < 1$ in a complete normed
field `𝕜`. -/
theorem summable_card_threeColoredPartition_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n :=
  (summable_norm_card_threeColoredPartition_mul_pow hq).of_norm

/-- Summability of Jacobi's cube series $\sum_{m = 0}^\infty (-1)^m (2m + 1)\, q^{m(m + 1) / 2}$ on
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem summable_jacobiCube_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ (-1 : 𝕜) ^ m * (2 * m + 1 : 𝕜) * q ^ (m * (m + 1) / 2) :=
  (summable_norm_jacobiCube_mul_pow hq).of_norm

/-- Non-vanishing of Jacobi's cube series on $\lVert q \rVert < 1$ in a complete normed field `𝕜`:
$\sum_{m = 0}^\infty (-1)^m (2m + 1)\, q^{m(m + 1) / 2} \ne 0$. -/
theorem tsum_jacobiCube_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, (-1 : 𝕜) ^ m * (2 * m + 1 : 𝕜) * q ^ (m * (m + 1) / 2)) ≠ 0 := by
  rw [QSeries.tsum_neg_one_pow_mul_odd_pow_tri_eq_qPochhammerInf_cube hq]
  exact qPochhammerInf_self_cube_ne_zero hq

/-- Unconditional `HasProd` Euler product $\prod_{j = 0}^\infty ((1 - q^{j + 1})^3)^{-1} =
\sum_{n = 0}^\infty p_3(n)\, q^n$ on $\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem hasProd_threeColoredPartition_inv_one_sub_cube {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ ((1 - q ^ (j + 1)) ^ 3)⁻¹)
      (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n) := by
  simpa only [Combinatorics.card_coloredPartition] using
    Combinatorics.hasProd_weightedPartitionCount (Combinatorics.hasPolyWeightGrowth_const 3) hq

/-- Analytic Euler product $\sum_{n = 0}^\infty p_3(n)\, q^n =
\prod_{j = 0}^\infty ((1 - q^{j + 1})^3)^{-1}$ on $\lVert q \rVert < 1$ in a complete normed
field `𝕜`. -/
theorem tsum_card_threeColoredPartition_eq_tprod {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n) =
      ∏' j : ℕ, ((1 - q ^ (j + 1)) ^ 3)⁻¹ :=
  (hasProd_threeColoredPartition_inv_one_sub_cube hq).tprod_eq.symm

/-- **Analytic three-colored partition $q$-Pochhammer identity (inverse form)**: for
$\lVert q \rVert < 1$ in a complete normed field `𝕜`,
$\sum_{n = 0}^\infty p_3(n)\, q^n = ((q; q)_\infty^3)^{-1}$. -/
theorem tsum_card_threeColoredPartition_eq_inv_qPochhammerInf_cube {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf q q ^ 3)⁻¹ := by
  have hp0 := HasProd.zero_mul (f := fun j : ℕ ↦ 1 - q ^ j * q)
    (TauCeti.multipliable_one_sub_pow_mul hq q).hasProd
  rw [pow_zero, one_mul] at hp0
  have hp : HasProd (fun j : ℕ ↦ 1 - q ^ (j + 1)) (TauCeti.qPochhammerInf q q) := by
    rw [TauCeti.qPochhammerInf_def]; exact hp0.congr_fun fun j ↦ by rw [pow_succ]
  have hcube := ((hp.mul hp).mul hp).congr_fun fun j ↦ show (1 - q ^ (j + 1)) ^ 3 =
    ((1 - q ^ (j + 1)) * (1 - q ^ (j + 1))) * (1 - q ^ (j + 1)) by ring
  rw [show (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q q) *
    TauCeti.qPochhammerInf q q = TauCeti.qPochhammerInf q q ^ 3 by ring] at hcube
  rw [tsum_card_threeColoredPartition_eq_tprod hq,
    (hcube.inv₀ (qPochhammerInf_self_cube_ne_zero hq)).tprod_eq]

/-- **Analytic three-colored partition $q$-Pochhammer identity (quotient form)**: for
$\lVert q \rVert < 1$ in a complete normed field `𝕜`,
$\sum_{n = 0}^\infty p_3(n)\, q^n = 1 / (q; q)_\infty^3$. -/
theorem tsum_card_threeColoredPartition_eq_one_div_qPochhammerInf_cube {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n) =
      1 / TauCeti.qPochhammerInf q q ^ 3 := by
  rw [tsum_card_threeColoredPartition_eq_inv_qPochhammerInf_cube hq, one_div]

/-- **Jacobi cube reciprocity (product form)**: for $\lVert q \rVert < 1$ in a complete normed field
`𝕜`, $(\sum_{n = 0}^\infty p_3(n)\, q^n)
(\sum_{m = 0}^\infty (-1)^m (2m + 1)\, q^{m(m + 1) / 2}) = 1$. -/
theorem tsum_card_threeColoredPartition_mul_tsum_jacobiCube_eq_one {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n) *
        (∑' m : ℕ, (-1 : 𝕜) ^ m * (2 * m + 1 : 𝕜) * q ^ (m * (m + 1) / 2)) = 1 := by
  rw [tsum_card_threeColoredPartition_eq_inv_qPochhammerInf_cube hq,
    QSeries.tsum_neg_one_pow_mul_odd_pow_tri_eq_qPochhammerInf_cube hq,
    inv_mul_cancel₀ (qPochhammerInf_self_cube_ne_zero hq)]

/-- **Jacobi cube reciprocity (inverse form)**: for $\lVert q \rVert < 1$ in a complete normed field
`𝕜`, $\sum_{n = 0}^\infty p_3(n)\, q^n =
(\sum_{m = 0}^\infty (-1)^m (2m + 1)\, q^{m(m + 1) / 2})^{-1}$. -/
theorem tsum_card_threeColoredPartition_eq_inv_tsum_jacobiCube {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : 𝕜) * q ^ n) =
      (∑' m : ℕ, (-1 : 𝕜) ^ m * (2 * m + 1 : 𝕜) * q ^ (m * (m + 1) / 2))⁻¹ :=
  eq_inv_of_mul_eq_one_left (tsum_card_threeColoredPartition_mul_tsum_jacobiCube_eq_one hq)

end Complete

end ThreeColorNormed

/-! ### Real and Complex Specializations and Concrete Witnesses -/

section RealComplexThreeColor

/-- Real absolute summability of $\sum_{n = 0}^\infty |p_3(n)\, q^n|$ on $|q| < 1$. -/
theorem summable_norm_real_card_threeColoredPartition_mul_pow {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℕ ↦
      ‖(Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℝ) * q ^ n‖ :=
  summable_norm_card_threeColoredPartition_mul_pow (by rwa [Real.norm_eq_abs])

/-- Real summability of $\sum_{n = 0}^\infty p_3(n)\, q^n$ on $|q| < 1$. -/
theorem summable_real_card_threeColoredPartition_mul_pow {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℕ ↦
      (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℝ) * q ^ n :=
  summable_card_threeColoredPartition_mul_pow (by rwa [Real.norm_eq_abs])

/-- Real $q$-Pochhammer cube inverse identity $\sum_{n = 0}^\infty p_3(n)\, q^n =
((q; q)_\infty^3)^{-1}$ on $|q| < 1$. -/
theorem tsum_real_card_threeColoredPartition_eq_inv_qPochhammerInf_cube {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℝ) * q ^ n) =
      (TauCeti.qPochhammerInf q q ^ 3)⁻¹ :=
  tsum_card_threeColoredPartition_eq_inv_qPochhammerInf_cube (by rwa [Real.norm_eq_abs])

/-- Real $q$-Pochhammer cube quotient identity $\sum_{n = 0}^\infty p_3(n)\, q^n =
1 / (q; q)_\infty^3$ on $|q| < 1$. -/
theorem tsum_real_card_threeColoredPartition_eq_one_div_qPochhammerInf_cube {q : ℝ}
    (hq : |q| < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℝ) * q ^ n) =
      1 / TauCeti.qPochhammerInf q q ^ 3 :=
  tsum_card_threeColoredPartition_eq_one_div_qPochhammerInf_cube (by rwa [Real.norm_eq_abs])

/-- Real Jacobi cube reciprocity $\sum_{n = 0}^\infty p_3(n)\, q^n =
(\sum_{m = 0}^\infty (-1)^m (2m + 1)\, q^{m(m + 1) / 2})^{-1}$ on $|q| < 1$. -/
theorem tsum_real_card_threeColoredPartition_eq_inv_tsum_jacobiCube {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℝ) * q ^ n) =
      (∑' m : ℕ, (-1 : ℝ) ^ m * (2 * m + 1 : ℝ) * q ^ (m * (m + 1) / 2))⁻¹ :=
  tsum_card_threeColoredPartition_eq_inv_tsum_jacobiCube (by rwa [Real.norm_eq_abs])

/-- Strict positivity $\sum_{n = 0}^\infty p_3(n)\, q^n > 0$ on the entire open interval
$(-1, 1) \subset \mathbb{R}$ (including negative $q$). -/
theorem tsum_real_card_threeColoredPartition_pos {q : ℝ} (hq : |q| < 1) :
    0 < ∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℝ) * q ^ n := by
  rw [tsum_real_card_threeColoredPartition_eq_inv_qPochhammerInf_cube hq]
  exact inv_pos.mpr (pow_pos (qPochhammerInf_real_self_pos hq) 3)

/-- Real divergence outside $(-1, 1)$: if $1 \le |q|$, then $\sum_{n = 0}^\infty p_3(n)\, q^n$ is
not summable. -/
theorem not_summable_real_card_threeColoredPartition_of_one_le_abs {q : ℝ} (hq : 1 ≤ |q|) :
    ¬ Summable fun n : ℕ ↦
      (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℝ) * q ^ n := by
  simpa only [Combinatorics.card_coloredPartition] using
    Combinatorics.not_summable_real_weightedPartitionCount_of_one_le_abs
      (α := fun _ ↦ 3) (m := 1) le_rfl (by decide) hq

/-- Complex absolute summability of $\sum_{n = 0}^\infty \lVert p_3(n)\, q^n \rVert$ on
$\lVert q \rVert < 1$. -/
theorem summable_norm_complex_card_threeColoredPartition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖(Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℂ) * q ^ n‖ :=
  summable_norm_card_threeColoredPartition_mul_pow hq

/-- Complex summability of $\sum_{n = 0}^\infty p_3(n)\, q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_complex_card_threeColoredPartition_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℂ) * q ^ n :=
  summable_card_threeColoredPartition_mul_pow hq

/-- Complex $q$-Pochhammer cube inverse identity $\sum_{n = 0}^\infty p_3(n)\, q^n =
((q; q)_\infty^3)^{-1}$ on $\lVert q \rVert < 1$. -/
theorem tsum_complex_card_threeColoredPartition_eq_inv_qPochhammerInf_cube {q : ℂ}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℂ) * q ^ n) =
      (TauCeti.qPochhammerInf q q ^ 3)⁻¹ :=
  tsum_card_threeColoredPartition_eq_inv_qPochhammerInf_cube hq

/-- Complex $q$-Pochhammer cube quotient identity $\sum_{n = 0}^\infty p_3(n)\, q^n =
1 / (q; q)_\infty^3$ on $\lVert q \rVert < 1$. -/
theorem tsum_complex_card_threeColoredPartition_eq_one_div_qPochhammerInf_cube {q : ℂ}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℂ) * q ^ n) =
      1 / TauCeti.qPochhammerInf q q ^ 3 :=
  tsum_card_threeColoredPartition_eq_one_div_qPochhammerInf_cube hq

/-- Complex Jacobi cube reciprocity $\sum_{n = 0}^\infty p_3(n)\, q^n =
(\sum_{m = 0}^\infty (-1)^m (2m + 1)\, q^{m(m + 1) / 2})^{-1}$ on $\lVert q \rVert < 1$. -/
theorem tsum_complex_card_threeColoredPartition_eq_inv_tsum_jacobiCube {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℂ) * q ^ n) =
      (∑' m : ℕ, (-1 : ℂ) ^ m * (2 * m + 1 : ℂ) * q ^ (m * (m + 1) / 2))⁻¹ :=
  tsum_card_threeColoredPartition_eq_inv_tsum_jacobiCube hq

/-- Complex divergence outside the open unit disc: if $1 \le \lVert q \rVert$, then
$\sum_{n = 0}^\infty p_3(n)\, q^n$ is not summable. -/
theorem not_summable_complex_card_threeColoredPartition_of_one_le_norm {q : ℂ} (hq : 1 ≤ ‖q‖) :
    ¬ Summable fun n : ℕ ↦
      (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℂ) * q ^ n := by
  simpa only [Combinatorics.card_coloredPartition] using
    Combinatorics.not_summable_complex_weightedPartitionCount_of_one_le_norm
      (α := fun _ ↦ 3) (m := 1) le_rfl (by decide) hq

end RealComplexThreeColor

section Witnesses

/-- Concrete unit-disc witness at `k = 1`, `q = 1 / 2 : ℝ`:
$1 < A_1(1 / 2) = \sum_{n = 1}^\infty \sigma_1(n)\, (1 / 2)^n$ (already the partial sum up to
$n = 3$ equals $7 / 4 > 1$). -/
theorem one_lt_partMultSeriesEval_one_half :
    (1 : ℝ) < partMultSeriesEval 1 (1 / 2 : ℝ) := by
  have hsum : Summable fun n : ℕ ↦ (partMultSum 1 n : ℝ) * (1 / 2 : ℝ) ^ n :=
    summable_partMultSum_mul_pow 1 (by norm_num)
  have hle := hsum.sum_le_tsum (Finset.range 4) fun _ _ ↦ by positivity
  rw [← partMultSeriesEval_def] at hle
  have hval : ∑ n ∈ Finset.range 4, (partMultSum 1 n : ℝ) * (1 / 2 : ℝ) ^ n = 7 / 4 := by
    have h0 : partMultSum 1 0 = 0 := by simp
    have h1 : partMultSum 1 1 = 1 := partMultSum_tri 1
    have h2 : partMultSum 1 2 = 3 := by rw [← partMultSumCompute_eq]; decide
    have h3 : partMultSum 1 3 = 4 := by rw [← partMultSumCompute_eq]; decide
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h0, h1, h2, h3]
    norm_num
  linarith

/-- Concrete unit-disc positivity witness at `k = 2`, `q = 1 / 2 : ℝ`:
$0 < A_2(1 / 2)$. -/
theorem partMultSeriesEval_two_half_pos :
    (0 : ℝ) < partMultSeriesEval 2 (1 / 2 : ℝ) :=
  partMultSeriesEval_real_pos 2 (by norm_num) (by norm_num)

/-- Concrete unit-disc witness for `3`-colored partitions at `q = 1 / 2 : ℝ`:
$1 < \sum_{n = 0}^\infty p_3(n)\, (1 / 2)^n$ (the first two terms sum to $5 / 2$). -/
theorem one_lt_tsum_real_card_threeColoredPartition_half :
    (1 : ℝ) <
      ∑' n : ℕ, (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℝ) *
        (1 / 2 : ℝ) ^ n := by
  have hsum : Summable fun n : ℕ ↦
      (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℝ) * (1 / 2 : ℝ) ^ n :=
    summable_real_card_threeColoredPartition_mul_pow (by norm_num)
  have hle := hsum.sum_le_tsum (Finset.range 2) fun _ _ ↦ by positivity
  have hval : ∑ n ∈ Finset.range 2,
      (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) n) : ℝ) * (1 / 2 : ℝ) ^ n =
        5 / 2 := by
    have h0 : Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) 0) = 1 := by
      rw [Combinatorics.card_coloredPartition, Combinatorics.weightedPartitionCount_zero]
    have h1 : Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 3) 1) = 3 := by
      rw [Combinatorics.card_coloredPartition, Combinatorics.weightedPartitionCount_one]
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    norm_num
  linarith

/-- Sharpness witness for the `1 ≤ k` hypothesis in boundary divergence: at `k = 0` and `q = 2 : ℝ`
(`|q| ≥ 1`), $\sum_{n = 0}^\infty \mathfrak{m}(0; n)\, 2^n$ IS summable because only `n = 0` is
nonzero. -/
theorem summable_real_partMultSum_zero_two :
    Summable fun n : ℕ ↦ (partMultSum 0 n : ℝ) * (2 : ℝ) ^ n := by
  refine (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun n ↦ ?_
  rcases n with _ | n <;> simp

end Witnesses

end PaperLib.Nat.Partition
