module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries

import PaperLib.Analysis.QCalculus.Summation
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Analytic Convergence, $q$-Pochhammer Products, and Square-Theta Reciprocity for Overpartitions

Unit-disc analytic convergence, infinite-product and $q$-Pochhammer evaluations, and alternating
square-theta reciprocity for the overpartition generating function $\sum_{n = 0}^\infty
\overline{p}(n) q^n$ on $\lVert q \rVert < 1$ over any complete normed field $\mathbb{k}$,
specialized to $\mathbb{R}$ ($|q| < 1$) and $\mathbb{C}$ ($\lVert q \rVert < 1$).

## Main declarations

- **Parity-weight bridge & small values (`Nat.Partition`)**:
  `overpartitionWeight`, `overpartitionWeight_def`, `overpartitionWeight_apply`,
  `overpartitionWeight_zero`, `overpartitionWeight_one`, `overpartitionWeight_two_mul`,
  `overpartitionWeight_two_mul_add_one`, `overpartitionWeight_le_two`,
  `one_le_overpartitionWeight`, `hasPolyWeightGrowth_overpartitionWeight`,
  `overpartitionCount_eq_weightedPartitionCount`, `overpartitionSeries_eq_weightedPartitionSeries`,
  `overpartitionCount_four`, `overpartitionCount_five`.
- **Alternating square-theta identity (`QSeries`)**:
  `summable_norm_neg_one_zpow_mul_pow_natAbs_sq`, `summable_neg_one_zpow_mul_pow_natAbs_sq`,
  `summable_norm_neg_one_pow_mul_pow_succ_sq`, `summable_neg_one_pow_mul_pow_succ_sq`,
  `tsum_neg_one_zpow_mul_pow_natAbs_sq_eq_qPochhammerInf`,
  `one_add_two_mul_tsum_neg_one_pow_mul_pow_succ_sq_eq_qPochhammerInf`,
  `qPochhammerInf_even_mul_odd_sq_ne_zero`, `tsum_neg_one_zpow_mul_pow_natAbs_sq_ne_zero`.
- **Unit-disc convergence, products & theta reciprocity (`Nat.Partition`)**:
  `summable_norm_overpartitionCount_mul_pow`, `summable_overpartitionCount_mul_pow`,
  `hasProd_overpartition_inv_one_sub_mul_one_add`, `tsum_overpartitionCount_eq_tprod`,
  `hasSum_overpartitionCount_qPochhammerInf_div`, `tsum_overpartitionCount_eq_qPochhammerInf_div`,
  `tsum_overpartitionCount_eq_inv_qPochhammerInf_even_mul_odd_sq`,
  `tsum_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq`,
  `tsum_overpartitionCount_mul_tsum_neg_one_zpow_sq_eq_one`,
  `tsum_overpartitionCount_eq_inv_tsum_neg_one_zpow_sq`,
  `qPochhammerInf_real_self_pos`, `qPochhammerInf_real_neg_self_pos`,
  `tsum_real_overpartitionCount_*`, `tsum_complex_overpartitionCount_*`,
  `tsum_real_overpartitionCount_pos`, `not_summable_real_overpartitionCount_of_one_le_abs`,
  `not_summable_complex_overpartitionCount_of_one_le_norm`,
  `summable_real_overpartitionCount_half`, `one_lt_tsum_real_overpartitionCount_half`.

## References

* Ken Ono, Ajit Singh, *Remarks on MacMahon's q-series*, arXiv:2402.08783 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology

/-! ### Parity-Weight Sequence, Weighted Partition Bridge, and Small Values -/

namespace Nat.Partition

/-- The **overpartition parity-weight sequence** $\alpha(m) := 2$ if $m$ is odd and $1$ if $m$ is
even, encoding the multiplicity of factors $(1 - X^m)^{-1}$ in the Euler product
$\overline{P}(X) = P_o(X) P(X)$. -/
def overpartitionWeight : ℕ → ℕ := fun m ↦ if Odd m then 2 else 1

/-- Definitional unfolding of `Nat.Partition.overpartitionWeight`. -/
theorem overpartitionWeight_def : overpartitionWeight = fun m ↦ if Odd m then 2 else 1 := rfl

/-- Pointwise evaluation of `Nat.Partition.overpartitionWeight`. -/
theorem overpartitionWeight_apply (m : ℕ) : overpartitionWeight m = if Odd m then 2 else 1 := rfl

/-- Evaluation of `overpartitionWeight` at `0`. -/
@[simp, grind =]
theorem overpartitionWeight_zero : overpartitionWeight 0 = 1 := by
  simp [overpartitionWeight_apply]

/-- Evaluation of `overpartitionWeight` at `1`. -/
@[simp, grind =]
theorem overpartitionWeight_one : overpartitionWeight 1 = 2 := by
  simp [overpartitionWeight_apply]

/-- Evaluation of `overpartitionWeight` on even arguments `2 * m`. -/
@[simp, grind =]
theorem overpartitionWeight_two_mul (m : ℕ) : overpartitionWeight (2 * m) = 1 := by
  have hnot : ¬ Odd (2 * m) := Nat.not_odd_iff_even.mpr ⟨m, by ring⟩
  simp [overpartitionWeight_apply, hnot]

/-- Evaluation of `overpartitionWeight` on odd arguments `2 * m + 1`. -/
@[simp, grind =]
theorem overpartitionWeight_two_mul_add_one (m : ℕ) : overpartitionWeight (2 * m + 1) = 2 := by
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  simp [overpartitionWeight_apply, hodd]

/-- Every value of `overpartitionWeight` is bounded above by `2`. -/
theorem overpartitionWeight_le_two (m : ℕ) : overpartitionWeight m ≤ 2 := by
  rw [overpartitionWeight_apply]; split_ifs <;> decide

/-- Every value of `overpartitionWeight` is at least `1`. -/
theorem one_le_overpartitionWeight (m : ℕ) : 1 ≤ overpartitionWeight m := by
  rw [overpartitionWeight_apply]; split_ifs <;> decide

/-- The parity-weight sequence `overpartitionWeight` has polynomial weight growth
(`≤ 2 * m ^ 0`). -/
theorem hasPolyWeightGrowth_overpartitionWeight :
    Combinatorics.HasPolyWeightGrowth overpartitionWeight :=
  ⟨2, 0, fun m _ ↦ by simpa using overpartitionWeight_le_two m⟩

private lemma overpartitionSeries_int_eq_weightedPartitionSeries :
    overpartitionSeries ℤ = PowerSeries.weightedPartitionSeries ℤ overpartitionWeight := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hsplit : overpartitionWeight = fun m ↦ (if Odd m then 1 else 0) + 1 := by
    ext m; rw [overpartitionWeight_apply]; split_ifs <;> rfl
  have hodds : PowerSeries.weightedPartitionSeries ℤ (fun m ↦ if Odd m then 1 else 0) =
      oddsSeries ℤ := by
    have hp1 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ)
      (fun m ↦ if Odd m then 1 else 0)
    have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
    have hp2 : HasProd
        (fun n : ℕ ↦ (((PowerSeries.oneSubXPowUnit ℤ (2 * n + 1) (by omega))⁻¹ ^
          (if Odd (2 * n + 1) then 1 else 0) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧))
        (PowerSeries.weightedPartitionSeries ℤ (fun m ↦ if Odd m then 1 else 0)) := by
      refine (hinj.hasProd_iff ?_).mpr hp1
      intro k hk
      have hnot : ¬ Odd (k + 1) := by
        rintro ⟨n, hn⟩
        exact hk ⟨n, by dsimp; omega⟩
      simp [hnot]
    have hp3 : HasProd (fun n : ℕ ↦ Ring.inverse (1 - PowerSeries.X ^ (2 * n + 1) : ℤ⟦X⟧))
        (PowerSeries.weightedPartitionSeries ℤ (fun m ↦ if Odd m then 1 else 0)) := by
      refine hp2.congr_fun fun n ↦ ?_
      have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
      rw [ite_eq_left hodd, pow_one, ← Ring.inverse_unit
        (PowerSeries.oneSubXPowUnit ℤ (2 * n + 1) (by omega)),
        PowerSeries.val_oneSubXPowUnit]
    exact hp3.unique (hasProd_oddsSeries ℤ)
  rw [hsplit, PowerSeries.weightedPartitionSeries_add, hodds,
    PowerSeries.weightedPartitionSeries_const_one, oddsSeries_eq_distinctsSeries,
    overpartitionSeries_eq_distinctsSeries_mul_partitionSeries]

/-- **Parity-weighted partition identification**: for every $n \in \mathbb{N}$, the overpartition
count $\overline{p}(n)$ equals the weighted partition count $p_\alpha(n)$ at
$\alpha = \text{`overpartitionWeight`}$. -/
theorem overpartitionCount_eq_weightedPartitionCount (n : ℕ) :
    overpartitionCount n = Combinatorics.weightedPartitionCount overpartitionWeight n :=
  Nat.cast_injective (R := ℤ) <| by
    simpa only [coeff_overpartitionSeries, PowerSeries.coeff_weightedPartitionSeries] using
      congrArg (PowerSeries.coeff n) overpartitionSeries_int_eq_weightedPartitionSeries

/-- Over every semiring `R`, `overpartitionSeries R` coincides with
`PowerSeries.weightedPartitionSeries R overpartitionWeight`. -/
theorem overpartitionSeries_eq_weightedPartitionSeries (R : Type*) [Semiring R] :
    overpartitionSeries R = PowerSeries.weightedPartitionSeries R overpartitionWeight := by
  ext n
  rw [coeff_overpartitionSeries, PowerSeries.coeff_weightedPartitionSeries,
    overpartitionCount_eq_weightedPartitionCount]

/-- Exact evaluation $\overline{p}(4) = 14$. -/
@[simp, grind =]
theorem overpartitionCount_four : overpartitionCount 4 = 14 := by
  rw [overpartitionCount_eq_weightedPartitionCount, ← Combinatorics.weightedPartitionCompute_eq]
  decide

/-- Exact evaluation $\overline{p}(5) = 24$. -/
@[simp, grind =]
theorem overpartitionCount_five : overpartitionCount 5 = 24 := by
  rw [overpartitionCount_eq_weightedPartitionCount, ← Combinatorics.weightedPartitionCompute_eq]
  decide

end Nat.Partition

/-! ### Alternating Square-Theta Identity on the Open Unit Disc -/

namespace QSeries

section AlternatingSquareTheta

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma neg_pow_natAbs_sq (q : 𝕜) (g : ℤ) :
    (-q) ^ g.natAbs ^ 2 = (-1 : 𝕜) ^ g * q ^ g.natAbs ^ 2 := by
  rw [neg_eq_neg_one_mul q, mul_pow]
  congr 1
  have hsq : (-1 : 𝕜) ^ g.natAbs ^ 2 = (-1 : 𝕜) ^ g.natAbs := by
    rcases Nat.even_or_odd (g.natAbs) with he | ho
    · rw [(he.pow_of_ne_zero two_ne_zero).neg_one_pow, he.neg_one_pow]
    · rw [(ho.pow).neg_one_pow, ho.neg_one_pow]
  rw [hsq]
  cases g with
  | ofNat n => simp
  | negSucc n =>
    have hna : (Int.negSucc n).natAbs = n + 1 := rfl
    rw [hna, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg, inv_one]

private lemma neg_pow_succ_sq (q : 𝕜) (n : ℕ) :
    (-q) ^ ((n + 1) ^ 2) = (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2) := by
  have h := neg_pow_natAbs_sq q ((n + 1 : ℕ) : ℤ)
  rwa [Int.natAbs_natCast, zpow_natCast] at h

/-- Absolute summability of the bilateral alternating square-theta series
$\sum_{g \in \mathbb{Z}} (-1)^g q^{|g|^2}$ for $\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_neg_one_zpow_mul_pow_natAbs_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun g : ℤ ↦ ‖(-1 : 𝕜) ^ g * q ^ g.natAbs ^ 2‖ := by
  have hnat : Summable fun n : ℕ ↦ ‖q‖ ^ n ^ 2 := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg (norm_nonneg q) _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hz : Summable fun g : ℤ ↦ ‖q‖ ^ g.natAbs ^ 2 := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa [Int.natAbs_natCast] using hnat, by simpa [Int.natAbs_neg] using hnat⟩
  refine hz.congr fun g ↦ ?_
  rw [← neg_pow_natAbs_sq, norm_pow, norm_neg, sq]

/-- Absolute summability of the one-sided alternating square-theta series
$\sum_{n = 0}^\infty (-1)^{n + 1} q^{(n + 1)^2}$ for $\lVert q \rVert < 1$ over any normed field
`𝕜`. -/
theorem summable_norm_neg_one_pow_mul_pow_succ_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [← neg_pow_succ_sq, norm_pow, norm_neg]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)

/-- Non-vanishing of the alternating square-theta $q$-Pochhammer product
$(q^2; q^2)_\infty (q; q^2)_\infty^2 \ne 0$ for $\lVert q \rVert < 1$ over any normed field `𝕜`. -/
theorem qPochhammerInf_even_mul_odd_sq_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2 ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  exact mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
    (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq))

variable [CompleteSpace 𝕜]

/-- Summability of $\sum_{g \in \mathbb{Z}} (-1)^g q^{|g|^2}$ for $\lVert q \rVert < 1$ in a
complete normed field `𝕜`. -/
theorem summable_neg_one_zpow_mul_pow_natAbs_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun g : ℤ ↦ (-1 : 𝕜) ^ g * q ^ g.natAbs ^ 2 :=
  (summable_norm_neg_one_zpow_mul_pow_natAbs_sq hq).of_norm

/-- Summability of $\sum_{n = 0}^\infty (-1)^{n + 1} q^{(n + 1)^2}$ for $\lVert q \rVert < 1$ in a
complete normed field `𝕜`. -/
theorem summable_neg_one_pow_mul_pow_succ_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2) :=
  (summable_norm_neg_one_pow_mul_pow_succ_sq hq).of_norm

/-- **Gauss--Jacobi alternating square-theta identity (bilateral form)**: for $\lVert q \rVert < 1$
in a complete normed field `𝕜`,
$\sum_{g \in \mathbb{Z}} (-1)^g q^{|g|^2} = (q^2; q^2)_\infty (q; q^2)_\infty^2$. -/
theorem tsum_neg_one_zpow_mul_pow_natAbs_sq_eq_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' g : ℤ, (-1 : 𝕜) ^ g * q ^ g.natAbs ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by
  have hnq : ‖-q‖ < 1 := by rwa [norm_neg]
  have hid := QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hnq
  simp only [neg_neg, neg_sq] at hid
  rw [mul_comm] at hid
  rw [← hid]
  exact tsum_congr fun g ↦ (neg_pow_natAbs_sq q g).symm

/-- **Gauss--Jacobi alternating square-theta identity (one-sided form)**: for $\lVert q \rVert < 1$
in a complete normed field `𝕜`,
$1 + 2 \sum_{n = 0}^\infty (-1)^{n + 1} q^{(n + 1)^2} = (q^2; q^2)_\infty (q; q^2)_\infty^2$. -/
theorem one_add_two_mul_tsum_neg_one_pow_mul_pow_succ_sq_eq_qPochhammerInf {q : 𝕜}
    (hq : ‖q‖ < 1) :
    1 + 2 * (∑' n : ℕ, (-1 : 𝕜) ^ (n + 1) * q ^ ((n + 1) ^ 2)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by
  have hnq : ‖-q‖ < 1 := by rwa [norm_neg]
  have hid := QSeries.one_add_two_mul_tsum_pow_succ_sq_eq_qPochhammerInf hnq
  simp only [neg_neg, neg_sq] at hid
  rw [mul_comm (TauCeti.qPochhammerInf q (q ^ 2) ^ 2) _] at hid
  rw [← hid]
  congr 2
  exact tsum_congr fun n ↦ (neg_pow_succ_sq q n).symm

/-- Non-vanishing of the bilateral alternating square-theta series on $\lVert q \rVert < 1$:
$\sum_{g \in \mathbb{Z}} (-1)^g q^{|g|^2} \ne 0$. -/
theorem tsum_neg_one_zpow_mul_pow_natAbs_sq_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' g : ℤ, (-1 : 𝕜) ^ g * q ^ g.natAbs ^ 2) ≠ 0 := by
  rw [tsum_neg_one_zpow_mul_pow_natAbs_sq_eq_qPochhammerInf hq]
  exact qPochhammerInf_even_mul_odd_sq_ne_zero hq

end AlternatingSquareTheta

end QSeries

/-! ### Analytic Unit-Disc Convergence, Infinite Products, and Theta Reciprocity -/

namespace Nat.Partition

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Absolute summability of $\sum_{n = 0}^\infty \overline{p}(n) q^n$ for $\lVert q \rVert < 1$ over
any normed field `𝕜`. -/
theorem summable_norm_overpartitionCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(overpartitionCount n : 𝕜) * q ^ n‖ := by
  simpa only [overpartitionCount_eq_weightedPartitionCount] using
    Combinatorics.summable_norm_weightedPartitionCount_mul_pow
      hasPolyWeightGrowth_overpartitionWeight hq

section Complete

variable [CompleteSpace 𝕜]

/-- Summability of $\sum_{n = 0}^\infty \overline{p}(n) q^n$ for $\lVert q \rVert < 1$ in any
complete normed field `𝕜`. -/
theorem summable_overpartitionCount_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (overpartitionCount n : 𝕜) * q ^ n :=
  (summable_norm_overpartitionCount_mul_pow hq).of_norm

private lemma hasProd_one_sub_pow_qPochhammerInf (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - a * q ^ k) (TauCeti.qPochhammerInf a q) := by
  have hp := (TauCeti.multipliable_one_sub_pow_mul hq a).hasProd
  have hp0 := HasProd.zero_mul (f := fun k : ℕ ↦ 1 - q ^ k * a) hp
  rw [pow_zero, one_mul] at hp0
  rw [TauCeti.qPochhammerInf_def]
  exact hp0.congr_fun fun k ↦ by rw [mul_comm a]

private lemma hasProd_qPochhammerInf_self {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 - q ^ (k + 1)) (TauCeti.qPochhammerInf q q) :=
  (hasProd_one_sub_pow_qPochhammerInf q hq).congr_fun fun k ↦ by
    rw [pow_succ, mul_comm]

private lemma hasProd_qPochhammerInf_neg_self {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ 1 + q ^ (k + 1)) (TauCeti.qPochhammerInf (-q) q) :=
  (hasProd_one_sub_pow_qPochhammerInf (-q) hq).congr_fun fun k ↦ by
    rw [neg_mul, sub_neg_eq_add, pow_succ, mul_comm]

private lemma tprod_overpartitionWeight_eq_inv_even_mul_odd_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ overpartitionWeight (k + 1))⁻¹) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)⁻¹ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hp_odd : HasProd (fun m : ℕ ↦ ((1 - q ^ (2 * m + 1)) ^ 2)⁻¹)
      ((TauCeti.qPochhammerInf q (q ^ 2) ^ 2)⁻¹) := by
    have h1 := hasProd_one_sub_pow_qPochhammerInf q hq2
    have h2 : HasProd (fun m : ℕ ↦ 1 - q ^ (2 * m + 1)) (TauCeti.qPochhammerInf q (q ^ 2)) :=
      h1.congr_fun fun m ↦ by rw [← pow_mul, pow_succ, mul_comm (q ^ (2 * m)) q]
    have hsq := (h2.mul h2).congr_fun fun m ↦ show (1 - q ^ (2 * m + 1)) ^ 2 =
      (1 - q ^ (2 * m + 1)) * (1 - q ^ (2 * m + 1)) by ring
    rw [← sq (TauCeti.qPochhammerInf q (q ^ 2))] at hsq
    exact hsq.inv₀ (pow_ne_zero 2 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq))
  have hp_even : HasProd (fun m : ℕ ↦ (1 - q ^ (2 * m + 2))⁻¹)
      ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹) := by
    have h1 := hasProd_qPochhammerInf_self hq2
    have h2 : HasProd (fun m : ℕ ↦ 1 - q ^ (2 * m + 2))
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) :=
      h1.congr_fun fun m ↦ by rw [← pow_mul, show 2 * (m + 1) = 2 * m + 2 by omega]
    exact h2.inv₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2)
  have hp_split : HasProd (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ overpartitionWeight (k + 1))⁻¹)
      ((TauCeti.qPochhammerInf q (q ^ 2) ^ 2)⁻¹ *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹) := by
    refine HasProd.even_mul_odd ?_ ?_
    · exact hp_odd.congr_fun fun m ↦ by
        rw [overpartitionWeight_two_mul_add_one]
    · exact hp_even.congr_fun fun m ↦ by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, overpartitionWeight_two_mul, pow_one,
          show 2 * (m + 1) = 2 * m + 2 by omega]
  rw [hp_split.tprod_eq, mul_comm, mul_inv]

/-- **Analytic $q$-Pochhammer evaluation (`tprod`/`tsum` form)**: for $\lVert q \rVert < 1$ in a
complete normed field `𝕜`,
$\sum_{n = 0}^\infty \overline{p}(n) q^n = (q^2; q^2)_\infty^{-1} (q; q^2)_\infty^{-2}$. -/
theorem tsum_overpartitionCount_eq_inv_qPochhammerInf_even_mul_odd_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)⁻¹ := by
  simp_rw [overpartitionCount_eq_weightedPartitionCount]
  rw [Combinatorics.tsum_weightedPartitionCount_eq_tprod hasPolyWeightGrowth_overpartitionWeight hq,
    tprod_overpartitionWeight_eq_inv_even_mul_odd_sq hq]

/-- Quotient form $\sum_{n = 0}^\infty \overline{p}(n) q^n =
1 / ((q^2; q^2)_\infty (q; q^2)_\infty^2)$ for $\lVert q \rVert < 1$ in a complete normed field
`𝕜`. -/
theorem tsum_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := by
  rw [tsum_overpartitionCount_eq_inv_qPochhammerInf_even_mul_odd_sq hq, one_div]

/-- **Analytic $q$-Pochhammer quotient identity**: for $\lVert q \rVert < 1$ in a complete normed
field `𝕜`, $\sum_{n = 0}^\infty \overline{p}(n) q^n = (-q; q)_\infty / (q; q)_\infty$. -/
theorem tsum_overpartitionCount_eq_qPochhammerInf_div {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q := by
  rw [tsum_overpartitionCount_eq_inv_qPochhammerInf_even_mul_odd_sq hq,
    QCalculus.qPochhammerInf_neg_eq_inv_odd hq, ← QSeries.qPochhammerInf_odd_mul_even hq]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have ho : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have he : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  field_simp

/-- `HasSum` form of $\sum_{n = 0}^\infty \overline{p}(n) q^n = (-q; q)_\infty / (q; q)_\infty$ for
$\lVert q \rVert < 1$ in a complete normed field `𝕜`. -/
theorem hasSum_overpartitionCount_qPochhammerInf_div {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (overpartitionCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q) := by
  rw [← tsum_overpartitionCount_eq_qPochhammerInf_div hq]
  exact (summable_overpartitionCount_mul_pow hq).hasSum

/-- Unconditional `HasProd` infinite-product identity
$\prod_{k = 0}^\infty \frac{1 + q^{k + 1}}{1 - q^{k + 1}} =
\sum_{n = 0}^\infty \overline{p}(n) q^n$ for $\lVert q \rVert < 1$ in a complete normed field
`𝕜`. -/
theorem hasProd_overpartition_inv_one_sub_mul_one_add {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ (1 + q ^ (k + 1)) / (1 - q ^ (k + 1)))
      (∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n) := by
  rw [tsum_overpartitionCount_eq_qPochhammerInf_div hq, div_eq_mul_inv]
  have hinv := (hasProd_qPochhammerInf_self hq).inv₀
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  exact ((hasProd_qPochhammerInf_neg_self hq).mul hinv).congr_fun fun k ↦
    div_eq_mul_inv _ _

/-- **Analytic Corteel--Lovejoy infinite product**: for $\lVert q \rVert < 1$ in a complete normed
field `𝕜`, $\sum_{n = 0}^\infty \overline{p}(n) q^n =
\prod_{k = 0}^\infty \frac{1 + q^{k + 1}}{1 - q^{k + 1}}$. -/
theorem tsum_overpartitionCount_eq_tprod {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) / (1 - q ^ (k + 1)) :=
  (hasProd_overpartition_inv_one_sub_mul_one_add hq).tprod_eq.symm

/-- **Alternating square-theta reciprocity (product form)**: for $\lVert q \rVert < 1$ in a complete
normed field `𝕜`,
$(\sum_{n = 0}^\infty \overline{p}(n) q^n) (\sum_{g \in \mathbb{Z}} (-1)^g q^{|g|^2}) = 1$. -/
theorem tsum_overpartitionCount_mul_tsum_neg_one_zpow_sq_eq_one {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n) *
        (∑' g : ℤ, (-1 : 𝕜) ^ g * q ^ g.natAbs ^ 2) = 1 := by
  rw [tsum_overpartitionCount_eq_inv_qPochhammerInf_even_mul_odd_sq hq,
    QSeries.tsum_neg_one_zpow_mul_pow_natAbs_sq_eq_qPochhammerInf hq,
    inv_mul_cancel₀ (QSeries.qPochhammerInf_even_mul_odd_sq_ne_zero hq)]

/-- **Alternating square-theta reciprocity (inverse form)**: for $\lVert q \rVert < 1$ in a complete
normed field `𝕜`,
$\sum_{n = 0}^\infty \overline{p}(n) q^n = (\sum_{g \in \mathbb{Z}} (-1)^g q^{|g|^2})^{-1}$. -/
theorem tsum_overpartitionCount_eq_inv_tsum_neg_one_zpow_sq {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : 𝕜) * q ^ n) =
      (∑' g : ℤ, (-1 : 𝕜) ^ g * q ^ g.natAbs ^ 2)⁻¹ :=
  eq_inv_of_mul_eq_one_left (tsum_overpartitionCount_mul_tsum_neg_one_zpow_sq_eq_one hq)

end Complete

end NormedField

/-! ### Real Specializations, Positivity on `(-1, 1)`, and Divergence for `|q| ≥ 1` -/

section RealAnalytic

/-- Strict positivity $(q; q)_\infty > 0$ for every real $q$ with $|q| < 1$. -/
theorem qPochhammerInf_real_self_pos {q : ℝ} (hq : |q| < 1) :
    0 < TauCeti.qPochhammerInf q q := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqn hqn
  have hnn : 0 ≤ TauCeti.qPochhammerInf q q := by
    refine ge_of_tendsto (hasProd_qPochhammerInf_self hqn).tendsto_prod_nat
      (Filter.Eventually.of_forall fun N ↦ Finset.prod_nonneg fun k _ ↦ ?_)
    have hlt : q ^ (k + 1) < 1 := calc
      q ^ (k + 1) ≤ |q ^ (k + 1)| := le_abs_self _
      _ = |q| ^ (k + 1) := abs_pow q (k + 1)
      _ < 1 := pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero k)
    exact (sub_pos.mpr hlt).le
  exact lt_of_le_of_ne hnn hne.symm

/-- Strict positivity $(-q; q)_\infty > 0$ for every real $q$ with $|q| < 1$. -/
theorem qPochhammerInf_real_neg_self_pos {q : ℝ} (hq : |q| < 1) :
    0 < TauCeti.qPochhammerInf (-q) q := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hnqn : ‖-q‖ < 1 := by rwa [norm_neg]
  have hne : TauCeti.qPochhammerInf (-q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqn hnqn
  have hnn : 0 ≤ TauCeti.qPochhammerInf (-q) q := by
    refine ge_of_tendsto (hasProd_qPochhammerInf_neg_self hqn).tendsto_prod_nat
      (Filter.Eventually.of_forall fun N ↦ Finset.prod_nonneg fun k _ ↦ ?_)
    have hpos : 0 < 1 + q ^ (k + 1) := by
      have habs : |q ^ (k + 1)| < 1 := by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero k)
      linarith [(abs_lt.mp habs).1]
    exact hpos.le
  exact lt_of_le_of_ne hnn hne.symm

/-- Real absolute summability of $\sum_{n = 0}^\infty |\overline{p}(n) q^n|$ on $|q| < 1$. -/
theorem summable_norm_real_overpartitionCount_mul_pow {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℕ ↦ ‖(overpartitionCount n : ℝ) * q ^ n‖ :=
  summable_norm_overpartitionCount_mul_pow (by rwa [Real.norm_eq_abs])

/-- Real summability of $\sum_{n = 0}^\infty \overline{p}(n) q^n$ on $|q| < 1$. -/
theorem summable_real_overpartitionCount_mul_pow {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℕ ↦ (overpartitionCount n : ℝ) * q ^ n :=
  summable_overpartitionCount_mul_pow (by rwa [Real.norm_eq_abs])

/-- Real analytic infinite product $\sum_{n = 0}^\infty \overline{p}(n) q^n =
\prod_{k = 0}^\infty \frac{1 + q^{k + 1}}{1 - q^{k + 1}}$ on $|q| < 1$. -/
theorem tsum_real_overpartitionCount_eq_tprod {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℝ) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) / (1 - q ^ (k + 1)) :=
  tsum_overpartitionCount_eq_tprod (by rwa [Real.norm_eq_abs])

/-- Real analytic $q$-Pochhammer quotient $\sum_{n = 0}^\infty \overline{p}(n) q^n =
(-q; q)_\infty / (q; q)_\infty$ on $|q| < 1$. -/
theorem tsum_real_overpartitionCount_eq_qPochhammerInf_div {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℝ) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q :=
  tsum_overpartitionCount_eq_qPochhammerInf_div (by rwa [Real.norm_eq_abs])

/-- Real analytic $q$-Pochhammer inverse identity $\sum_{n = 0}^\infty \overline{p}(n) q^n =
((q^2; q^2)_\infty (q; q^2)_\infty^2)^{-1}$ on $|q| < 1$. -/
theorem tsum_real_overpartitionCount_eq_inv_qPochhammerInf_even_mul_odd_sq {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℝ) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)⁻¹ :=
  tsum_overpartitionCount_eq_inv_qPochhammerInf_even_mul_odd_sq (by rwa [Real.norm_eq_abs])

/-- Real analytic $q$-Pochhammer quotient $\sum_{n = 0}^\infty \overline{p}(n) q^n =
1 / ((q^2; q^2)_\infty (q; q^2)_\infty^2)$ on $|q| < 1$. -/
theorem tsum_real_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq {q : ℝ}
    (hq : |q| < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℝ) * q ^ n) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) :=
  tsum_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq (by rwa [Real.norm_eq_abs])

/-- Real alternating square-theta reciprocity $(\sum_{n = 0}^\infty \overline{p}(n) q^n)
(\sum_{g \in \mathbb{Z}} (-1)^g q^{|g|^2}) = 1$ on $|q| < 1$. -/
theorem tsum_real_overpartitionCount_mul_tsum_neg_one_zpow_sq_eq_one {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℝ) * q ^ n) *
        (∑' g : ℤ, (-1 : ℝ) ^ g * q ^ g.natAbs ^ 2) = 1 :=
  tsum_overpartitionCount_mul_tsum_neg_one_zpow_sq_eq_one (by rwa [Real.norm_eq_abs])

/-- Real alternating square-theta inverse identity $\sum_{n = 0}^\infty \overline{p}(n) q^n =
(\sum_{g \in \mathbb{Z}} (-1)^g q^{|g|^2})^{-1}$ on $|q| < 1$. -/
theorem tsum_real_overpartitionCount_eq_inv_tsum_neg_one_zpow_sq {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℝ) * q ^ n) =
      (∑' g : ℤ, (-1 : ℝ) ^ g * q ^ g.natAbs ^ 2)⁻¹ :=
  tsum_overpartitionCount_eq_inv_tsum_neg_one_zpow_sq (by rwa [Real.norm_eq_abs])

/-- Strict positivity $\sum_{n = 0}^\infty \overline{p}(n) q^n > 0$ on the entire open interval
$(-1, 1) \subset \mathbb{R}$ (including negative $q$). -/
theorem tsum_real_overpartitionCount_pos {q : ℝ} (hq : |q| < 1) :
    0 < ∑' n : ℕ, (overpartitionCount n : ℝ) * q ^ n := by
  rw [tsum_real_overpartitionCount_eq_qPochhammerInf_div hq]
  exact _root_.div_pos (qPochhammerInf_real_neg_self_pos hq) (qPochhammerInf_real_self_pos hq)

/-- Real divergence outside the open unit interval: if $|q| \ge 1$, then
$\sum_{n = 0}^\infty \overline{p}(n) q^n$ is not summable. -/
theorem not_summable_real_overpartitionCount_of_one_le_abs {q : ℝ} (hq : 1 ≤ |q|) :
    ¬ Summable fun n : ℕ ↦ (overpartitionCount n : ℝ) * q ^ n := by
  simpa only [overpartitionCount_eq_weightedPartitionCount] using
    Combinatorics.not_summable_real_weightedPartitionCount_of_one_le_abs
      (α := overpartitionWeight) (m := 1) le_rfl (one_le_overpartitionWeight 1) hq

end RealAnalytic

/-! ### Complex Specializations and Divergence for `‖q‖ ≥ 1` -/

section ComplexAnalytic

/-- Complex absolute summability of $\sum_{n = 0}^\infty \lVert \overline{p}(n) q^n \rVert$ on
$\lVert q \rVert < 1$. -/
theorem summable_norm_complex_overpartitionCount_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(overpartitionCount n : ℂ) * q ^ n‖ :=
  summable_norm_overpartitionCount_mul_pow hq

/-- Complex summability of $\sum_{n = 0}^\infty \overline{p}(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_complex_overpartitionCount_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (overpartitionCount n : ℂ) * q ^ n :=
  summable_overpartitionCount_mul_pow hq

/-- Complex analytic infinite product $\sum_{n = 0}^\infty \overline{p}(n) q^n =
\prod_{k = 0}^\infty \frac{1 + q^{k + 1}}{1 - q^{k + 1}}$ on $\lVert q \rVert < 1$. -/
theorem tsum_complex_overpartitionCount_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℂ) * q ^ n) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) / (1 - q ^ (k + 1)) :=
  tsum_overpartitionCount_eq_tprod hq

/-- Complex analytic $q$-Pochhammer quotient $\sum_{n = 0}^\infty \overline{p}(n) q^n =
(-q; q)_\infty / (q; q)_\infty$ on $\lVert q \rVert < 1$. -/
theorem tsum_complex_overpartitionCount_eq_qPochhammerInf_div {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q :=
  tsum_overpartitionCount_eq_qPochhammerInf_div hq

/-- Complex analytic $q$-Pochhammer inverse identity $\sum_{n = 0}^\infty \overline{p}(n) q^n =
((q^2; q^2)_\infty (q; q^2)_\infty^2)^{-1}$ on $\lVert q \rVert < 1$. -/
theorem tsum_complex_overpartitionCount_eq_inv_qPochhammerInf_even_mul_odd_sq {q : ℂ}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℂ) * q ^ n) =
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2)⁻¹ :=
  tsum_overpartitionCount_eq_inv_qPochhammerInf_even_mul_odd_sq hq

/-- Complex analytic $q$-Pochhammer quotient $\sum_{n = 0}^\infty \overline{p}(n) q^n =
1 / ((q^2; q^2)_\infty (q; q^2)_\infty^2)$ on $\lVert q \rVert < 1$. -/
theorem tsum_complex_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq {q : ℂ}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℂ) * q ^ n) =
      1 / (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf q (q ^ 2) ^ 2) :=
  tsum_overpartitionCount_eq_one_div_qPochhammerInf_even_mul_odd_sq hq

/-- Complex alternating square-theta reciprocity $(\sum_{n = 0}^\infty \overline{p}(n) q^n)
(\sum_{g \in \mathbb{Z}} (-1)^g q^{|g|^2}) = 1$ on $\lVert q \rVert < 1$. -/
theorem tsum_complex_overpartitionCount_mul_tsum_neg_one_zpow_sq_eq_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℂ) * q ^ n) *
        (∑' g : ℤ, (-1 : ℂ) ^ g * q ^ g.natAbs ^ 2) = 1 :=
  tsum_overpartitionCount_mul_tsum_neg_one_zpow_sq_eq_one hq

/-- Complex alternating square-theta inverse identity $\sum_{n = 0}^\infty \overline{p}(n) q^n =
(\sum_{g \in \mathbb{Z}} (-1)^g q^{|g|^2})^{-1}$ on $\lVert q \rVert < 1$. -/
theorem tsum_complex_overpartitionCount_eq_inv_tsum_neg_one_zpow_sq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (overpartitionCount n : ℂ) * q ^ n) =
      (∑' g : ℤ, (-1 : ℂ) ^ g * q ^ g.natAbs ^ 2)⁻¹ :=
  tsum_overpartitionCount_eq_inv_tsum_neg_one_zpow_sq hq

/-- Complex divergence outside the open unit disc: if $\lVert q \rVert \ge 1$, then
$\sum_{n = 0}^\infty \overline{p}(n) q^n$ is not summable. -/
theorem not_summable_complex_overpartitionCount_of_one_le_norm {q : ℂ} (hq : 1 ≤ ‖q‖) :
    ¬ Summable fun n : ℕ ↦ (overpartitionCount n : ℂ) * q ^ n := by
  simpa only [overpartitionCount_eq_weightedPartitionCount] using
    Combinatorics.not_summable_complex_weightedPartitionCount_of_one_le_norm
      (α := overpartitionWeight) (m := 1) le_rfl (one_le_overpartitionWeight 1) hq

end ComplexAnalytic

/-! ### Non-Vacuity Witnesses at `q = 1 / 2` -/

section Witnesses

/-- Nontrivial unit-disc convergence witness: at `q = 1 / 2 : ℝ`, the overpartition generating
series $\sum_{n = 0}^\infty \overline{p}(n) (1 / 2)^n$ is summable. -/
theorem summable_real_overpartitionCount_half :
    Summable fun n : ℕ ↦ (overpartitionCount n : ℝ) * (1 / 2 : ℝ) ^ n :=
  summable_real_overpartitionCount_mul_pow (by norm_num)

/-- Concrete nontrivial lower-bound witness at `q = 1 / 2 : ℝ`:
$1 < \sum_{n = 0}^\infty \overline{p}(n) (1 / 2)^n$ (the first two terms already sum to $2$). -/
theorem one_lt_tsum_real_overpartitionCount_half :
    (1 : ℝ) < ∑' n : ℕ, (overpartitionCount n : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hle := summable_real_overpartitionCount_half.sum_le_tsum (Finset.range 2)
    fun _ _ ↦ by positivity
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  simp only [overpartitionCount_zero, overpartitionCount_one, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, mul_one] at hle
  linarith

end Witnesses

end Nat.Partition
