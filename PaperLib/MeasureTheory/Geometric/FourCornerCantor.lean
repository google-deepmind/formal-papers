module

public import PaperLib.Analysis.SequenceSpace.AchievementSet.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Analysis.SequenceSpace.AchievementSet.Trichotomy
import PaperLib.MeasureTheory.Geometric.CantorGap
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Rational Projections of the Four-Corner Cantor Set

This module formalizes the foundational objects, Hausdorff dimension, quaternary projection
representation, and positive-interior half of the Kenyon–Mattila dichotomy for rational slant
projections of the planar four-corner Cantor set $C = C_{1/4} \times C_{1/4} \subseteq [0, 1]^2$,
where $C_{1/4}$ is the symmetric one-quarter Cantor set of contraction ratio $1/4$ and Hausdorff
dimension $1/2$. The complementary odd-digit overlap, dimension-drop, and zero-measure theorems
live in `PaperLib.MeasureTheory.Geometric.FourCornerOverlap`.

For a positive natural number $n$, write $n^* \in \{1, 2, 3\}$
(`PaperLib.Nat.lastNonzeroQuatDigit n`) for its last nonzero quaternary digit
($0^* \coloneqq 0$). Writing $\pi_\tau(u, v) \coloneqq \tau u + v$
(`PaperLib.Real.slantProj`) and $P_\tau(u, v) \coloneqq (\tau u + v) / \sqrt{1 + \tau^2}$
(`PaperLib.Real.orthoProj`), we establish:

1. **Quaternary valuation parity & Cantor basics**: $n^*$ is odd iff $\nu_2(n)$ is even, and even
   ($n^* = 2$) iff $\nu_2(n)$ is odd; $C_{1/4}$ and $C$ are compact, $\dim_{\mathrm{H}}(C_{1/4}) =
   1/2$, and $\frac{1}{2} \le \dim_{\mathrm{H}}(\pi_\tau(C))$ for all $\tau \in \mathbb{R}$.
2. **Quaternary projection API**: the quaternary series map `PaperLib.Real.quatProjMap`, compact
   sumset $K_{p,q}$ (`PaperLib.Real.quatProjSet`), alternating achievement-set series
   `PaperLib.Real.quatProjSeq` (`PaperLib.Real.quatProjSet_eq_achievementSet`), scaling relation
   $\pi_{p/q}(C) = \frac{3}{q} K_{p,q}$
   (`PaperLib.Real.slantProj_fourCornerCantorSet_eq_image_quatProjSet`), and finite base-$4$ digit
   sums `PaperLib.Real.quatWordSum` (`PaperLib.Real.quatWordSum_lt`).
3. **Even quaternary digit under coprimality (intervals & regularity)**: whenever $p, q > 0$ are
   coprime and at least one of $p^*, q^*$ is even, $\pi_{p/q}(C)$ contains a nondegenerate closed
   interval (`PaperLib.Real.exists_Icc_subset_slantProj_fourCornerCantorSet`) and satisfies
   $\pi_{p/q}(C) = \overline{\mathrm{int}(\pi_{p/q}(C))}$
   (`PaperLib.Real.slantProj_fourCornerCantorSet_eq_closure_interior`), with explicit example
   $\pi_{1/2}(C) = [0, 3/2]$ (`PaperLib.Real.slantProj_half_fourCornerCantorSet_eq_Icc`).

## Main declarations

- `PaperLib.Nat.lastNonzeroQuatDigit`,
  `PaperLib.Nat.odd_lastNonzeroQuatDigit_iff_even_multiplicity`,
  `PaperLib.Nat.even_lastNonzeroQuatDigit_iff_odd_multiplicity`
- `PaperLib.Real.quarterCantorSet`, `PaperLib.Real.zero_mem_quarterCantorSet`,
  `PaperLib.Real.isCompact_quarterCantorSet`, `PaperLib.Real.dimH_quarterCantorSet`
- `PaperLib.Real.fourCornerCantorSet`, `PaperLib.Real.isCompact_fourCornerCantorSet`
- `PaperLib.Real.slantProj`, `PaperLib.Real.orthoProj`,
  `PaperLib.Real.slantProj_eq_sqrt_mul_orthoProj`,
  `PaperLib.Real.quarterCantorSet_subset_slantProj`,
  `PaperLib.Real.half_le_dimH_slantProj_fourCornerCantorSet`
- `PaperLib.Real.quatProjMap`, `PaperLib.Real.quatProjMap_def`, `PaperLib.Real.quatProjSet`,
  `PaperLib.Real.quatProjSet_def`, `PaperLib.Real.mem_quatProjSet_iff`,
  `PaperLib.Real.quatProjSeq`, `PaperLib.Real.quatProjSeq_def`,
  `PaperLib.Real.summable_quatProjSeq`, `PaperLib.Real.quatProjSet_eq_achievementSet`,
  `PaperLib.Real.slantProj_fourCornerCantorSet_eq_image_quatProjSet`,
  `PaperLib.Real.quatWordSum`, `PaperLib.Real.quatWordSum_def`, `PaperLib.Real.quatWordSum_lt`
- `PaperLib.Real.exists_Icc_subset_slantProj_fourCornerCantorSet`,
  `PaperLib.Real.slantProj_fourCornerCantorSet_eq_closure_interior`,
  `PaperLib.Real.slantProj_half_fourCornerCantorSet_eq_Icc`

## References

* Natalia Jurga, Dmytro Karvatskyi, *From Dimension Drop to Aperiodic Order*, arXiv:2609.24623
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Nat

/-- The last nonzero quaternary (base-4) digit of `n : ℕ`: `0` for `n = 0`, and otherwise
`m % 4 ∈ {1, 2, 3}` where `n = 4 ^ k * m` with `¬ 4 ∣ m`. -/
def lastNonzeroQuatDigit (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n % 4 = 0 then lastNonzeroQuatDigit (n / 4) else n % 4
termination_by n
decreasing_by omega

/-- Unfolding identity for `PaperLib.Nat.lastNonzeroQuatDigit`. -/
theorem lastNonzeroQuatDigit_def (n : ℕ) :
    lastNonzeroQuatDigit n =
      if n = 0 then 0 else if n % 4 = 0 then lastNonzeroQuatDigit (n / 4) else n % 4 := by
  conv_lhs => rw [lastNonzeroQuatDigit]

/-- The last nonzero quaternary digit of `0` is `0`. -/
@[simp, grind =]
theorem lastNonzeroQuatDigit_zero : lastNonzeroQuatDigit 0 = 0 := by
  rw [lastNonzeroQuatDigit_def]; simp

/-- When `4` does not divide `n`, `lastNonzeroQuatDigit n` equals `n % 4`. -/
theorem lastNonzeroQuatDigit_eq_mod_four {n : ℕ} (hn : n % 4 ≠ 0) :
    lastNonzeroQuatDigit n = n % 4 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  rw [lastNonzeroQuatDigit_def, ite_eq_right hn0, ite_eq_right hn]

/-- When `n ≠ 0` is divisible by `4`, `lastNonzeroQuatDigit n = lastNonzeroQuatDigit (n / 4)`. -/
theorem lastNonzeroQuatDigit_of_mod_four_eq_zero {n : ℕ} (hn₀ : n ≠ 0) (hn₄ : n % 4 = 0) :
    lastNonzeroQuatDigit n = lastNonzeroQuatDigit (n / 4) := by
  rw [lastNonzeroQuatDigit_def, ite_eq_right hn₀, ite_eq_left hn₄]

/-- Multiplying by `4` on the left preserves `lastNonzeroQuatDigit`. -/
@[simp]
theorem lastNonzeroQuatDigit_four_mul (n : ℕ) :
    lastNonzeroQuatDigit (4 * n) = lastNonzeroQuatDigit n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [lastNonzeroQuatDigit_of_mod_four_eq_zero (by omega) (by omega),
      Nat.mul_div_right n (by omega)]

/-- Multiplying by `4` on the right preserves `lastNonzeroQuatDigit`. -/
@[simp]
theorem lastNonzeroQuatDigit_mul_four (n : ℕ) :
    lastNonzeroQuatDigit (n * 4) = lastNonzeroQuatDigit n := by
  rw [Nat.mul_comm, lastNonzeroQuatDigit_four_mul]

/-- Multiplying by `4 ^ k` preserves `lastNonzeroQuatDigit`. -/
@[simp]
theorem lastNonzeroQuatDigit_pow_four_mul (k n : ℕ) :
    lastNonzeroQuatDigit (4 ^ k * n) = lastNonzeroQuatDigit n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, lastNonzeroQuatDigit_four_mul, ih]

/-- For every odd `m`, `lastNonzeroQuatDigit (2 * m) = 2`. -/
theorem lastNonzeroQuatDigit_two_mul_of_odd {m : ℕ} (hm : Odd m) :
    lastNonzeroQuatDigit (2 * m) = 2 := by
  have hmod : m % 2 = 1 := Nat.odd_iff.mp hm
  rw [lastNonzeroQuatDigit_eq_mod_four (by omega)]; omega

/-- Every positive natural number has last nonzero quaternary digit `1`, `2`, or `3`. -/
theorem lastNonzeroQuatDigit_eq_one_two_or_three {n : ℕ} (hn : 0 < n) :
    lastNonzeroQuatDigit n = 1 ∨ lastNonzeroQuatDigit n = 2 ∨ lastNonzeroQuatDigit n = 3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h4 : n % 4 = 0
    · rw [lastNonzeroQuatDigit_of_mod_four_eq_zero hn.ne' h4]
      exact ih (n / 4) (by omega) (by omega)
    · rw [lastNonzeroQuatDigit_eq_mod_four h4]; omega

/-- For `n > 0`, `lastNonzeroQuatDigit n` is odd if and only if `padicValNat 2 n` is even. -/
theorem odd_lastNonzeroQuatDigit_iff_even_multiplicity {n : ℕ} (hn : 0 < n) :
    Odd (lastNonzeroQuatDigit n) ↔ Even (padicValNat 2 n) := by
  rw [Nat.padicValNat_def]
  set v : ℕ := multiplicity 2 n; set r : ℕ := n.divMaxPow 2
  have hmul : 2 ^ v * r = n := Nat.pow_multiplicity_mul_divMaxPow 2 n
  have hr_nd : ¬ 2 ∣ r := Nat.not_dvd_divMaxPow (p := 2) (by norm_num) hn.ne'
  have hr_odd : Odd r := Nat.odd_iff.mpr (by omega)
  rcases Nat.even_or_odd v with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hdigit : lastNonzeroQuatDigit n = r % 4 := by
      have hn_eq : n = 4 ^ k * r := by rw [← hmul, hk, ← two_mul, pow_mul]; norm_num
      rw [hn_eq, lastNonzeroQuatDigit_pow_four_mul]
      exact lastNonzeroQuatDigit_eq_mod_four (by omega)
    refine ⟨fun _ ↦ ⟨k, hk⟩, fun _ ↦ ?_⟩; rw [hdigit, Nat.odd_iff]; omega
  · have hdigit : lastNonzeroQuatDigit n = 2 := by
      have hn_eq : n = 4 ^ k * (2 * r) := by
        rw [← hmul, hk, pow_succ, pow_mul]; norm_num [mul_assoc]
      rw [hn_eq, lastNonzeroQuatDigit_pow_four_mul, lastNonzeroQuatDigit_two_mul_of_odd hr_odd]
    exact iff_of_false (by rw [hdigit]; decide) (fun ⟨m, hm⟩ ↦ by omega)

/-- For `n > 0`, `lastNonzeroQuatDigit n` is even if and only if `padicValNat 2 n` is odd. -/
theorem even_lastNonzeroQuatDigit_iff_odd_multiplicity {n : ℕ} (hn : 0 < n) :
    Even (lastNonzeroQuatDigit n) ↔ Odd (padicValNat 2 n) := by
  rw [← Nat.not_odd_iff_even, odd_lastNonzeroQuatDigit_iff_even_multiplicity hn,
    Nat.not_even_iff_odd]

end PaperLib.Nat

namespace PaperLib.Real

/-! ### Section 1: The one-quarter Cantor set, four-corner Cantor set, and projections -/

private lemma summable_bit_div_pow_four {c : ℝ} (hc : 0 ≤ c) (ε : ℕ → Bool) :
    Summable fun n : ℕ ↦ if ε n then c / 4 ^ (n + 1) else 0 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (c / 4))
  have h4 : c / 4 ^ (n + 1) = (c / 4) * (1 / 4 : ℝ) ^ n := by
    rw [pow_succ', one_div, inv_pow]; ring
  split_ifs <;> [exact h4.le; positivity]

private lemma tsum_div_pow_four_shift (c : ℝ) (n : ℕ) :
    ∑' k : ℕ, c / 4 ^ (n + k + 1) = (c / 3) * (1 / 4 : ℝ) ^ n := by
  have heq : (fun k : ℕ ↦ c / 4 ^ (n + k + 1)) =
      fun k : ℕ ↦ (c / 4 ^ (n + 1)) * (1 / 4 : ℝ) ^ k := by
    ext k; rw [show n + k + 1 = (n + 1) + k by omega, pow_add, one_div, inv_pow]; ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    pow_succ', one_div, inv_pow]; ring

/-- The symmetric one-quarter Cantor set $C_{1/4} \subseteq [0, 1]$ of contraction ratio $1/4$. -/
noncomputable def quarterCantorSet : Set ℝ :=
  Set.range fun ε : ℕ → Bool ↦ ∑' n : ℕ, if ε n then (3 : ℝ) / 4 ^ (n + 1) else 0

/-- Unfolding identity for `PaperLib.Real.quarterCantorSet`. -/
theorem quarterCantorSet_def :
    quarterCantorSet =
      Set.range fun ε : ℕ → Bool ↦ ∑' n : ℕ, if ε n then (3 : ℝ) / 4 ^ (n + 1) else 0 := by
  rfl

/-- Membership characterization for `PaperLib.Real.quarterCantorSet`. -/
@[grind =]
theorem mem_quarterCantorSet_iff {x : ℝ} :
    x ∈ quarterCantorSet ↔
      ∃ ε : ℕ → Bool, (∑' n : ℕ, if ε n then (3 : ℝ) / 4 ^ (n + 1) else 0) = x := Iff.rfl

private lemma quarterCantorSet_eq_achievementSet :
    quarterCantorSet = achievementSet (fun n : ℕ ↦ (3 : ℝ) / 4 ^ (n + 1)) := by
  ext x; simp only [mem_quarterCantorSet_iff, mem_achievementSet_iff, achievementMap_def]

/-- Zero belongs to `PaperLib.Real.quarterCantorSet`. -/
theorem zero_mem_quarterCantorSet : (0 : ℝ) ∈ quarterCantorSet := by
  rw [quarterCantorSet_eq_achievementSet]; exact zero_mem_achievementSet _

/-- `PaperLib.Real.quarterCantorSet` is compact. -/
theorem isCompact_quarterCantorSet : IsCompact quarterCantorSet := by
  rw [quarterCantorSet_eq_achievementSet]
  exact isCompact_achievementSet
    (by simpa using summable_bit_div_pow_four (by norm_num) (fun _ ↦ true))

private noncomputable def quarterPrefixSum (k : ℕ) (ω : ℕ → Fin 2) : ℝ :=
  ∑ j ∈ Finset.range k, if ω j = 1 then (3 : ℝ) / 4 ^ (j + 1) else 0

private lemma quarterCantorSet_dimH_lower : (1 / 2 : ℝ≥0∞) ≤ dimH quarterCantorSet := by
  let a (k : ℕ) (ω : ℕ → Fin 2) : ℝ := quarterPrefixSum k ω
  let b (k : ℕ) (ω : ℕ → Fin 2) : ℝ := quarterPrefixSum k ω + (1 / 4 : ℝ) ^ k
  let ε (k : ℕ) : ℝ := 2 * (1 / 4 : ℝ) ^ (k + 1)
  have ha_mono (k : ℕ) (ω : ℕ → Fin 2) : a k ω ≤ a (k + 1) ω := by
    dsimp [a, quarterPrefixSum]; rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  have hb_anti (k : ℕ) (ω : ℕ → Fin 2) : b (k + 1) ω ≤ b k ω := by
    dsimp [b, quarterPrefixSum]; rw [Finset.sum_range_succ]
    have hpow : (3 : ℝ) / 4 ^ (k + 1) + (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) ^ k := by
      rw [pow_succ', pow_succ' (1 / 4 : ℝ), one_div, inv_pow]; ring
    have hle : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
    split_ifs <;> linarith
  have ha_dep (k : ℕ) (ω ω' : ℕ → Fin 2) (h : ∀ j < k, ω j = ω' j) : a k ω = a k ω' :=
    Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]
  have hb_dep (k : ℕ) (ω ω' : ℕ → Fin 2) (h : ∀ j < k, ω j = ω' j) : b k ω = b k ω' := by
    dsimp [b]; change a k ω + (1 / 4 : ℝ) ^ k = a k ω' + (1 / 4 : ℝ) ^ k; rw [ha_dep k ω ω' h]
  have hsep_ord (k : ℕ) (ω ω' : ℕ → Fin 2) (hEq : a k ω = a k ω') (hω : ω k = 0)
      (hω' : ω' k = 1) {x y : ℝ} (hx : x ∈ Set.Icc (a (k + 1) ω) (b (k + 1) ω))
      (hy : y ∈ Set.Icc (a (k + 1) ω') (b (k + 1) ω')) : ε k ≤ y - x := by
    have hpow_eq : (1 / 4 : ℝ) ^ (k + 1) = (3 : ℝ) / 4 ^ (k + 1) - 2 * (1 / 4 : ℝ) ^ (k + 1) := by
      rw [one_div, inv_pow]; ring
    have hx2 : x ≤ a k ω + (1 / 4 : ℝ) ^ (k + 1) := by
      have hx' := hx.2; dsimp [b, a, quarterPrefixSum] at hx' ⊢
      rwa [Finset.sum_range_succ, ite_eq_right (by rw [hω]; decide), add_zero] at hx'
    have hy1 : a k ω + (3 : ℝ) / 4 ^ (k + 1) ≤ y := by
      have hy' := hy.1; dsimp [a, quarterPrefixSum] at hy' hEq ⊢
      rwa [Finset.sum_range_succ, ite_eq_left hω', ← hEq] at hy'
    dsimp [ε]; linarith
  have hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
      ∀ x ∈ Set.Icc (a (k + 1) ω) (b (k + 1) ω),
      ∀ y ∈ Set.Icc (a (k + 1) ω') (b (k + 1) ω'), ε k ≤ |x - y| := by
    intro k ω ω' hpre hne x hx y hy
    have hEq := ha_dep k ω ω' hpre
    have h01 (z : Fin 2) : z = 0 ∨ z = 1 := by fin_cases z <;> simp
    rcases h01 (ω k) with hω | hω <;> rcases h01 (ω' k) with hω' | hω'
    · exact absurd (hω.trans hω'.symm) hne
    · have h := hsep_ord k ω ω' hEq hω hω' hx hy
      rw [abs_sub_comm, abs_of_nonneg (by dsimp [ε] at h; linarith [(by positivity : 0 < ε k)])]
      exact h
    · have h := hsep_ord k ω' ω hEq.symm hω' hω hy hx
      rwa [abs_of_nonneg (by dsimp [ε] at h; linarith [(by positivity : 0 < ε k)])]
    · exact absurd (hω.trans hω'.symm) hne
  have hmem : ∀ ω x, (∀ k, x ∈ Set.Icc (a k ω) (b k ω)) → x ∈ quarterCantorSet := by
    intro ω x hx; let δ : ℕ → Bool := fun j ↦ decide (ω j = 1)
    have hpart : Tendsto (fun k : ℕ ↦ a k ω) atTop
        (𝓝 (∑' j, if δ j then (3 : ℝ) / 4 ^ (j + 1) else 0)) := by
      have hEq : (fun k : ℕ ↦ a k ω) =
          fun k : ℕ ↦ ∑ j ∈ Finset.range k, if δ j then (3 : ℝ) / 4 ^ (j + 1) else 0 := by
        ext k; simp [a, quarterPrefixSum, δ]
      rw [hEq]
      exact (summable_bit_div_pow_four (c := (3 : ℝ)) (by norm_num) δ).hasSum.tendsto_sum_nat
    have ha_tend : Tendsto (fun k : ℕ ↦ a k ω) atTop (𝓝 x) := by
      refine Metric.tendsto_atTop.mpr fun r hr ↦ ?_
      obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).eventually (Iio_mem_nhds hr)).exists
      refine ⟨N, fun k hk ↦ ?_⟩
      have h14 : (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx k).1)]
      dsimp [a, b] at hx ⊢; linarith [(hx k).2]
    exact ⟨δ, (tendsto_nhds_unique ha_tend hpart).symm⟩
  have hs : ∀ᶠ k in atTop,
      (1 : ℝ) ≤ (∏ _j ∈ Finset.range k, (2 : ℝ)) * ((2 : ℝ) * ε k) ^ (1 / 2 : ℝ) :=
    Eventually.of_forall fun k ↦ by
      have hgap : (2 : ℝ) * ε k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
        dsimp [ε]; rw [pow_succ', show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul,
          mul_comm 2 k, pow_mul]; ring
      have hrpow : (((1 / 2 : ℝ) ^ k) ^ 2) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ k) 2, ← Real.rpow_mul (by positivity)]; norm_num
      rw [Finset.prod_const, Finset.card_range, hgap, hrpow, ← mul_pow]; norm_num
  have hdim := MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps (fun _ ↦ le_rfl)
    (fun _ _ ↦ le_add_of_nonneg_right (by positivity)) ha_mono hb_anti ha_dep hb_dep
    (fun k ↦ by dsimp [ε]; positivity) (fun k ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)) (by norm_num))
    hsep hmem hs
  rwa [show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) by
    rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num] at hdim

private lemma quarterCantorSet_dimH_upper : dimH quarterCantorSet ≤ (1 / 2 : ℝ≥0∞) := by
  let s (n : ℕ) (w : Fin n → Fin 2) : ℝ :=
    ∑ j : Fin n, if w j = 1 then (3 : ℝ) / 4 ^ (j.val + 1) else 0
  let t (n : ℕ) (w : Fin n → Fin 2) : Set ℝ := Set.Icc (s n w) (s n w + (1 / 4 : ℝ) ^ n)
  let r (n : ℕ) : ℝ≥0∞ := (1 / 4 : ℝ≥0∞) ^ n
  have hediam (n : ℕ) (w : Fin n → Fin 2) : Metric.ediam (t n w) = r n := by
    dsimp [t, r]; rw [Real.ediam_Icc, add_sub_cancel_left, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hcov : ∀ n, quarterCantorSet ⊆ ⋃ w : Fin n → Fin 2, t n w := by
    intro n x hx; rw [mem_quarterCantorSet_iff] at hx; obtain ⟨ε, rfl⟩ := hx
    let w : Fin n → Fin 2 := fun j ↦ if ε j.val then 1 else 0
    refine Set.mem_iUnion.mpr ⟨w, ?_⟩
    have hsum := summable_bit_div_pow_four (c := (3 : ℝ)) (by norm_num) ε
    have hsplit : (∑' k : ℕ, if ε k then (3 : ℝ) / 4 ^ (k + 1) else 0) =
        s n w + ∑' m : ℕ, if ε (n + m) then (3 : ℝ) / 4 ^ (n + m + 1) else 0 := by
      rw [← hsum.sum_add_tsum_nat_add n, ← Fin.sum_univ_eq_sum_range]; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [w]; by_cases hε : ε j.val = true <;> simp [hε]
      · exact tsum_congr fun m ↦ by simp only [Nat.add_comm]
    rw [hsplit]
    have htail_nn : 0 ≤ ∑' m : ℕ, if ε (n + m) then (3 : ℝ) / 4 ^ (n + m + 1) else 0 :=
      tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    have htail_ite : Summable fun m : ℕ ↦ if ε (n + m) then (3 : ℝ) / 4 ^ (n + m + 1) else 0 :=
      (summable_bit_div_pow_four (c := (3 : ℝ) / 4 ^ n) (by positivity)
        (fun m ↦ ε (n + m))).congr fun m ↦ by
        split_ifs <;> simp [div_div, show n + m + 1 = n + (m + 1) by omega, pow_add]
    have htail_sum : Summable fun m : ℕ ↦ (3 : ℝ) / 4 ^ (n + m + 1) :=
      (summable_bit_div_pow_four (c := (3 : ℝ) / 4 ^ n) (by positivity) (fun _ ↦ true)).congr
        fun m ↦ by simp [div_div, show n + m + 1 = n + (m + 1) by omega, pow_add]
    have htail_ub : (∑' m : ℕ, if ε (n + m) then (3 : ℝ) / 4 ^ (n + m + 1) else 0) ≤
        (1 / 4 : ℝ) ^ n :=
      (htail_ite.tsum_le_tsum (fun m ↦ by split_ifs <;> [exact le_rfl; positivity])
        htail_sum).trans_eq ((tsum_div_pow_four_shift 3 n).trans (by ring))
    exact ⟨le_add_of_nonneg_right htail_nn, add_le_add_right htail_ub _⟩
  have hsum (n : ℕ) : (∑' w : Fin n → Fin 2, Metric.ediam (t n w) ^ (1 / 2 : ℝ)) ≤ 1 := by
    rw [tsum_fintype]
    have h14 : r n = ((2 : ℝ≥0∞)⁻¹ ^ n) ^ (2 : ℝ) := by
      dsimp [r]
      rw [show (1 / 4 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ ^ 2 by
        rw [sq, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num]
      rw [← pow_mul, mul_comm 2 n, pow_mul, ← ENNReal.rpow_two]
    have hrpow : (r n) ^ (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [h14, ← ENNReal.rpow_mul]; norm_num
    simp_rw [hediam, hrpow, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hdim := Dynamics.dimH_le_of_forall_ediam_le_tsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) t (M := 1) ENNReal.one_ne_top
    (fun n w ↦ (hediam n w).le) hcov hsum
  rwa [show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) by
    rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num] at hdim

/-- The Hausdorff dimension of `PaperLib.Real.quarterCantorSet` equals `1 / 2`. -/
theorem dimH_quarterCantorSet : dimH quarterCantorSet = (1 / 2 : ℝ≥0∞) :=
  le_antisymm quarterCantorSet_dimH_upper quarterCantorSet_dimH_lower

/-- The planar four-corner Cantor set $C = C_{1/4} \times C_{1/4} \subseteq [0, 1]^2$. -/
noncomputable def fourCornerCantorSet : Set (ℝ × ℝ) := quarterCantorSet ×ˢ quarterCantorSet

/-- Unfolding identity for `PaperLib.Real.fourCornerCantorSet`. -/
theorem fourCornerCantorSet_def :
    fourCornerCantorSet = quarterCantorSet ×ˢ quarterCantorSet := by
  rfl

/-- Membership characterization for `PaperLib.Real.fourCornerCantorSet`. -/
@[simp, grind =]
theorem mem_fourCornerCantorSet_iff {p : ℝ × ℝ} :
    p ∈ fourCornerCantorSet ↔ p.1 ∈ quarterCantorSet ∧ p.2 ∈ quarterCantorSet := Iff.rfl

/-- `PaperLib.Real.fourCornerCantorSet` is compact. -/
theorem isCompact_fourCornerCantorSet : IsCompact fourCornerCantorSet :=
  isCompact_quarterCantorSet.prod isCompact_quarterCantorSet

/-- The slant projection $\pi_\tau(u, v) = \tau u + v$ on $\mathbb{R}^2$. -/
noncomputable def slantProj (τ : ℝ) (p : ℝ × ℝ) : ℝ := τ * p.1 + p.2

/-- Unfolding identity for `PaperLib.Real.slantProj`. -/
theorem slantProj_def : slantProj = fun (τ : ℝ) (p : ℝ × ℝ) ↦ τ * p.1 + p.2 := by
  rfl

/-- Evaluation formula for `PaperLib.Real.slantProj`. -/
@[simp, grind =]
theorem slantProj_apply (τ : ℝ) (p : ℝ × ℝ) : slantProj τ p = τ * p.1 + p.2 := by
  rfl

/-- `PaperLib.Real.slantProj τ` is continuous on `ℝ × ℝ` for every `τ : ℝ`. -/
theorem continuous_slantProj (τ : ℝ) : Continuous (slantProj τ) := by
  change Continuous fun p : ℝ × ℝ ↦ τ * p.1 + p.2; fun_prop

/-- The orthogonal scalar projection $P_\tau(u, v) = (\tau u + v) / \sqrt{1 + \tau^2}$. -/
noncomputable def orthoProj (τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (τ * p.1 + p.2) / Real.sqrt (1 + τ ^ 2)

/-- Unfolding identity for `PaperLib.Real.orthoProj`. -/
theorem orthoProj_def :
    orthoProj = fun (τ : ℝ) (p : ℝ × ℝ) ↦ (τ * p.1 + p.2) / Real.sqrt (1 + τ ^ 2) := by
  rfl

/-- Evaluation formula for `PaperLib.Real.orthoProj`. -/
@[simp, grind =]
theorem orthoProj_apply (τ : ℝ) (p : ℝ × ℝ) :
    orthoProj τ p = (τ * p.1 + p.2) / Real.sqrt (1 + τ ^ 2) := by
  rfl

/-- `PaperLib.Real.slantProj` equals $\sqrt{1 + \tau^2}$ times `PaperLib.Real.orthoProj`. -/
theorem slantProj_eq_sqrt_mul_orthoProj (τ : ℝ) (p : ℝ × ℝ) :
    slantProj τ p = Real.sqrt (1 + τ ^ 2) * orthoProj τ p := by
  simp only [slantProj_apply, orthoProj_apply]
  have hpos : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']

/-- Every slant projection of `PaperLib.Real.fourCornerCantorSet` contains
`PaperLib.Real.quarterCantorSet`. -/
theorem quarterCantorSet_subset_slantProj (τ : ℝ) :
    quarterCantorSet ⊆ slantProj τ '' fourCornerCantorSet := fun v hv ↦
  ⟨(0, v), ⟨zero_mem_quarterCantorSet, hv⟩, by simp⟩

/-- Every slant projection of `PaperLib.Real.fourCornerCantorSet` has Hausdorff dimension at
least `1 / 2`. -/
theorem half_le_dimH_slantProj_fourCornerCantorSet (τ : ℝ) :
    (1 / 2 : ℝ≥0∞) ≤ dimH (slantProj τ '' fourCornerCantorSet) :=
  dimH_quarterCantorSet.symm.trans_le (dimH_mono (quarterCantorSet_subset_slantProj τ))

/-! ### Section 2: Quaternary projection representation and finite digit sums -/

private def quatFst (d : Fin 4) : Bool := d = 1 ∨ d = 3

private def quatSnd (d : Fin 4) : Bool := d = 2 ∨ d = 3

private def quatEncode (a b : Bool) : Fin 4 :=
  if b then (if a then 3 else 2) else (if a then 1 else 0)

private lemma quatEncode_quatFst_quatSnd (d : Fin 4) :
    quatEncode (quatFst d) (quatSnd d) = d := by fin_cases d <;> decide

private lemma quatFst_quatEncode (a b : Bool) : quatFst (quatEncode a b) = a := by
  cases a <;> cases b <;> decide

private lemma quatSnd_quatEncode (a b : Bool) : quatSnd (quatEncode a b) = b := by
  cases a <;> cases b <;> decide

/-- The base-4 digit sum $\sum_{j=0}^{k-1} D_{p,q}(u_j)\, 4^j$ for a word `u : Fin k → Fin 4`
with $D_{p,q} = (0, p, q, p + q)$. -/
def quatWordSum (p q k : ℕ) (u : Fin k → Fin 4) : ℕ :=
  ∑ j : Fin k, ![0, p, q, p + q] (u j) * 4 ^ (j : ℕ)

/-- Unfolding identity for `PaperLib.Real.quatWordSum`. -/
theorem quatWordSum_def (p q k : ℕ) (u : Fin k → Fin 4) :
    quatWordSum p q k u = ∑ j : Fin k, ![0, p, q, p + q] (u j) * 4 ^ (j : ℕ) := by
  rfl

/-- Strict upper bound `quatWordSum p q k u < (p + q) * 4 ^ k` when `0 < p + q`. -/
theorem quatWordSum_lt (p q k : ℕ) (hpq : 0 < p + q) (u : Fin k → Fin 4) :
    quatWordSum p q k u < (p + q) * 4 ^ k := by
  have hsum_lt : (∑ j : Fin k, 4 ^ (j : ℕ)) < 4 ^ k := by
    rw [Fin.sum_univ_eq_sum_range]
    have h3 : 3 * ∑ j ∈ Finset.range k, 4 ^ j + 1 = 4 ^ k := by
      clear u
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, pow_succ']; linarith [ih]
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    omega
  have hle1 : quatWordSum p q k u ≤ (p + q) * ∑ j : Fin k, 4 ^ (j : ℕ) := by
    rw [quatWordSum_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _
      ((fun d : Fin 4 ↦ by fin_cases d <;> simp : ∀ d : Fin 4, ![0, p, q, p + q] d ≤ p + q)
        (u j))
  exact hle1.trans_lt (Nat.mul_lt_mul_of_pos_left hsum_lt hpq)

/-- The quaternary projection series map sending `w : ℕ → Fin 4` to
$\sum_{n=0}^{\infty} D_{p,q}(w_n)\, 4^{-(n+1)}$. -/
noncomputable def quatProjMap (p q : ℕ) (w : ℕ → Fin 4) : ℝ :=
  ∑' n : ℕ, ((![0, p, q, p + q] (w n) : ℕ) : ℝ) / 4 ^ (n + 1)

/-- Unfolding identity for `PaperLib.Real.quatProjMap`. -/
theorem quatProjMap_def (p q : ℕ) (w : ℕ → Fin 4) :
    quatProjMap p q w =
      ∑' n : ℕ, ((![0, p, q, p + q] (w n) : ℕ) : ℝ) / 4 ^ (n + 1) := by
  rfl

/-- The compact quaternary sumset
$K_{p,q} = \{ \sum_{n=0}^{\infty} d_n 4^{-(n+1)} : d_n \in \{0, p, q, p + q\} \}$. -/
noncomputable def quatProjSet (p q : ℕ) : Set ℝ := Set.range (quatProjMap p q)

/-- Unfolding identity for `PaperLib.Real.quatProjSet`. -/
theorem quatProjSet_def (p q : ℕ) : quatProjSet p q = Set.range (quatProjMap p q) := by
  rfl

/-- Membership characterization for `PaperLib.Real.quatProjSet`. -/
@[grind =]
theorem mem_quatProjSet_iff {p q : ℕ} {x : ℝ} :
    x ∈ quatProjSet p q ↔ ∃ w : ℕ → Fin 4, quatProjMap p q w = x := Iff.rfl

private lemma summable_quatProjMap (p q : ℕ) (w : ℕ → Fin 4) :
    Summable fun n : ℕ ↦ ((![0, p, q, p + q] (w n) : ℕ) : ℝ) / 4 ^ (n + 1) := by
  have hmaj := summable_bit_div_pow_four (c := ((p + q : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (fun _ ↦ true)
  simp only [ite_true] at hmaj
  have hle (n : ℕ) : ![0, p, q, p + q] (w n) ≤ p + q :=
    (fun d : Fin 4 ↦ by fin_cases d <;> simp : ∀ d : Fin 4, ![0, p, q, p + q] d ≤ p + q) (w n)
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ div_le_div_of_nonneg_right (by exact_mod_cast hle n) (by positivity)) hmaj

private lemma quatProjMap_eq_add (a b : ℕ) (w : ℕ → Fin 4) :
    quatProjMap a b w =
      (∑' n : ℕ, if quatFst (w n) then (a : ℝ) / 4 ^ (n + 1) else 0) +
        (∑' n : ℕ, if quatSnd (w n) then (b : ℝ) / 4 ^ (n + 1) else 0) := by
  dsimp [quatProjMap]
  rw [← (summable_bit_div_pow_four (Nat.cast_nonneg a) (fun n ↦ quatFst (w n))).tsum_add
    (summable_bit_div_pow_four (Nat.cast_nonneg b) (fun n ↦ quatSnd (w n)))]
  congr 1 with n
  have h4 (d : Fin 4) : ((![0, a, b, a + b] d : ℕ) : ℝ) / 4 ^ (n + 1) =
      (if quatFst d then (a : ℝ) / 4 ^ (n + 1) else 0) +
        (if quatSnd d then (b : ℝ) / 4 ^ (n + 1) else 0) := by
    fin_cases d <;> simp [quatFst, quatSnd]; ring
  exact h4 (w n)

/-- For $q > 0$, $\pi_{p/q}(C) = \frac{3}{q} K_{p,q}$ where $K_{p,q} = \mathrm{quatProjSet}(p, q)$.
-/
theorem slantProj_fourCornerCantorSet_eq_image_quatProjSet {p q : ℕ} (hq : 0 < q) :
    slantProj ((p : ℝ) / q) '' fourCornerCantorSet =
      (fun z : ℝ ↦ (3 / (q : ℝ)) * z) '' quatProjSet p q := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hmap (ε₁ ε₂ : ℕ → Bool) :
      ((q : ℝ) / 3) * slantProj ((p : ℝ) / q)
        (∑' n : ℕ, (if ε₁ n then (3 : ℝ) / 4 ^ (n + 1) else 0),
         ∑' n : ℕ, (if ε₂ n then (3 : ℝ) / 4 ^ (n + 1) else 0)) =
        quatProjMap p q (fun n ↦ quatEncode (ε₁ n) (ε₂ n)) := by
    rw [quatProjMap_eq_add, slantProj_apply, mul_add, ← mul_assoc,
      show (q : ℝ) / 3 * ((p : ℝ) / q) = (p : ℝ) / 3 by field_simp [hq0],
      ← tsum_mul_left, ← tsum_mul_left]
    simp_rw [quatFst_quatEncode, quatSnd_quatEncode]
    congr 1; · congr 1 with n; cases ε₁ n <;> simp; ring
    · congr 1 with n; cases ε₂ n <;> simp; ring
  ext y
  simp only [Set.mem_image, mem_fourCornerCantorSet_iff, mem_quarterCantorSet_iff, quatProjSet,
    Set.mem_range]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, ⟨⟨ε₁, rfl⟩, ⟨ε₂, rfl⟩⟩, rfl⟩
    exact ⟨quatProjMap p q (fun n ↦ quatEncode (ε₁ n) (ε₂ n)), ⟨_, rfl⟩,
      by rw [← hmap ε₁ ε₂]; field_simp [hq0]⟩
  · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
    refine ⟨(∑' n : ℕ, (if quatFst (w n) then (3 : ℝ) / 4 ^ (n + 1) else 0),
        ∑' n : ℕ, (if quatSnd (w n) then (3 : ℝ) / 4 ^ (n + 1) else 0)),
      ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
    have hm := hmap (fun n ↦ quatFst (w n)) (fun n ↦ quatSnd (w n))
    simp_rw [quatEncode_quatFst_quatSnd] at hm
    rw [← congrArg (fun t ↦ (3 / (q : ℝ)) * t) hm]; field_simp [hq0]

/-- The alternating quaternary series $(p/4, q/4, p/4^2, q/4^2, \dots)$ whose achievement set
is `PaperLib.Real.quatProjSet p q`. -/
noncomputable def quatProjSeq (p q : ℕ) (n : ℕ) : ℝ :=
  if Even n then (p : ℝ) / 4 ^ (n / 2 + 1) else (q : ℝ) / 4 ^ (n / 2 + 1)

/-- Unfolding identity for `PaperLib.Real.quatProjSeq`. -/
theorem quatProjSeq_def (p q n : ℕ) :
    quatProjSeq p q n =
      if Even n then (p : ℝ) / 4 ^ (n / 2 + 1) else (q : ℝ) / 4 ^ (n / 2 + 1) := by
  rfl

/-- `PaperLib.Real.quatProjSeq p q` is summable for every `p, q : ℕ`. -/
theorem summable_quatProjSeq (p q : ℕ) : Summable (quatProjSeq p q) := by
  have he : Summable fun k : ℕ ↦ quatProjSeq p q (2 * k) := by
    have heq : (fun k : ℕ ↦ quatProjSeq p q (2 * k)) =
        fun k : ℕ ↦ ((p : ℝ) / 4) * (1 / 4 : ℝ) ^ k := by
      ext k; dsimp [quatProjSeq]
      rw [ite_eq_left (even_two_mul k), Nat.mul_div_right k (by norm_num),
        pow_succ', one_div, inv_pow]; ring
    rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have ho : Summable fun k : ℕ ↦ quatProjSeq p q (2 * k + 1) := by
    have heq : (fun k : ℕ ↦ quatProjSeq p q (2 * k + 1)) =
        fun k : ℕ ↦ ((q : ℝ) / 4) * (1 / 4 : ℝ) ^ k := by
      ext k; dsimp [quatProjSeq]
      rw [ite_eq_right (Nat.not_even_two_mul_add_one k), show (2 * k + 1) / 2 = k by omega,
        pow_succ', one_div, inv_pow]; ring
    rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.even_add_odd he ho

/-- `PaperLib.Real.quatProjSet p q` equals the achievement set of
`PaperLib.Real.quatProjSeq p q`. -/
theorem quatProjSet_eq_achievementSet (p q : ℕ) :
    quatProjSet p q = achievementSet (quatProjSeq p q) := by
  have hsplit_ach (ε : ℕ → Bool) :
      achievementMap (quatProjSeq p q) ε =
        (∑' k : ℕ, if ε (2 * k) then (p : ℝ) / 4 ^ (k + 1) else 0) +
          (∑' k : ℕ, if ε (2 * k + 1) then (q : ℝ) / 4 ^ (k + 1) else 0) := by
    rw [achievementMap_def]
    have he : (fun k : ℕ ↦ if ε (2 * k) then quatProjSeq p q (2 * k) else 0) =
        fun k : ℕ ↦ if ε (2 * k) then (p : ℝ) / 4 ^ (k + 1) else 0 := by
      ext k; dsimp [quatProjSeq]
      rw [ite_eq_left (even_two_mul k), Nat.mul_div_right k (by norm_num)]
    have ho : (fun k : ℕ ↦ if ε (2 * k + 1) then quatProjSeq p q (2 * k + 1) else 0) =
        fun k : ℕ ↦ if ε (2 * k + 1) then (q : ℝ) / 4 ^ (k + 1) else 0 := by
      ext k; dsimp [quatProjSeq]
      rw [ite_eq_right (Nat.not_even_two_mul_add_one k), show (2 * k + 1) / 2 = k by omega]
    have hes : Summable fun k : ℕ ↦ if ε (2 * k) then quatProjSeq p q (2 * k) else 0 := by
      rw [he]; exact summable_bit_div_pow_four (Nat.cast_nonneg _) _
    have hos : Summable fun k : ℕ ↦ if ε (2 * k + 1) then quatProjSeq p q (2 * k + 1) else 0 := by
      rw [ho]; exact summable_bit_div_pow_four (Nat.cast_nonneg _) _
    rw [← tsum_even_add_odd hes hos, he, ho]
  ext x; simp only [quatProjSet, mem_achievementSet_iff, Set.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    let ε : ℕ → Bool := fun n ↦ if Even n then quatFst (w (n / 2)) else quatSnd (w (n / 2))
    refine ⟨ε, ?_⟩; rw [hsplit_ach ε, quatProjMap_eq_add]
    congr 2 <;> ext k <;> simp [ε, show (2 * k + 1) / 2 = k by omega]
  · rintro ⟨ε, rfl⟩
    refine ⟨fun k ↦ quatEncode (ε (2 * k)) (ε (2 * k + 1)), ?_⟩
    rw [quatProjMap_eq_add, hsplit_ach]; simp_rw [quatFst_quatEncode, quatSnd_quatEncode]

/-! ### Section 3: Nondegenerate intervals and regularity for coprime even quaternary digits -/

private noncomputable def quatBlockSum (p q k : ℕ) (w : Fin k → Fin 4) : ℝ :=
  ∑ j : Fin k, ((![0, p, q, p + q] (w j) : ℕ) : ℝ) / 4 ^ (j.val + 1)

private lemma quatBlockSum_eq_quatWordSum_div (p q k : ℕ) (w : Fin k → Fin 4) :
    quatBlockSum p q k (w ∘ Fin.rev) = (quatWordSum p q k w : ℝ) / 4 ^ k := by
  dsimp [quatBlockSum]; rw [quatWordSum_def]; push_cast; conv_rhs => rw [Finset.sum_div]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_).symm
  have hsub : (j : ℕ) + ((Fin.revPerm j).val + 1) = k := by
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  have hpow : (4 : ℝ) ^ k = (4 : ℝ) ^ (j : ℕ) * 4 ^ ((Fin.revPerm j).val + 1) := by
    rw [← pow_add, hsub]
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [Fin.revPerm_apply] at hpow; rw [hpow]; field_simp

private lemma quatProjSet_comm (p q : ℕ) : quatProjSet p q = quatProjSet q p := by
  have hswap (a b : ℕ) (w : ℕ → Fin 4) :
      quatProjMap a b w =
        quatProjMap b a (fun n ↦ quatEncode (quatSnd (w n)) (quatFst (w n))) := by
    dsimp [quatProjMap]; congr 1 with n
    have h4 : ∀ d : Fin 4,
        ![0, a, b, a + b] d = ![0, b, a, b + a] (quatEncode (quatSnd d) (quatFst d)) := by
      intro d; fin_cases d <;> simp [quatFst, quatSnd, quatEncode, add_comm]
    rw [h4 (w n)]
  ext x
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨_, (hswap p q w).symm.trans hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨_, (hswap q p w).symm.trans hw⟩⟩

private lemma quatProjSet_subset_pow_four_mul (ℓ p₀ q : ℕ) :
    quatProjSet p₀ q ⊆ quatProjSet (4 ^ ℓ * p₀) q := by
  rintro x ⟨w, rfl⟩
  let δ : ℕ → Bool := fun n ↦ if n < ℓ then false else quatFst (w (n - ℓ))
  refine ⟨fun n ↦ quatEncode (δ n) (quatSnd (w n)), ?_⟩
  rw [quatProjMap_eq_add, quatProjMap_eq_add]; simp_rw [quatFst_quatEncode, quatSnd_quatEncode]
  congr 1
  have hsum := summable_bit_div_pow_four (c := ((4 ^ ℓ * p₀ : ℕ) : ℝ)) (Nat.cast_nonneg _) δ
  rw [← hsum.sum_add_tsum_nat_add ℓ,
    Finset.sum_eq_zero fun i hi ↦ by simp [δ, Finset.mem_range.mp hi], zero_add]
  congr 1 with m
  have hnot : ¬ m + ℓ < ℓ := by omega
  simp only [δ, ite_eq_right hnot, show m + ℓ - ℓ = m by omega]
  by_cases hw : quatFst (w m) = true
  · rw [ite_eq_left hw, ite_eq_left hw, show m + ℓ + 1 = ℓ + (m + 1) by omega, pow_add]
    push_cast; field_simp
  · rw [ite_eq_right hw, ite_eq_right hw]

private lemma exists_quatWordSum_modEq {p₀ q : ℕ} (hp₀ : p₀ % 4 = 2) (hq : Odd q) :
    ∀ (k r : ℕ), ∃ u : Fin k → Fin 4, quatWordSum p₀ q k u % 4 ^ k = r % 4 ^ k := by
  intro k; induction k with
  | zero => intro r; exact ⟨Fin.elim0, by simp [quatWordSum, Nat.mod_one]⟩
  | succ k ih =>
    intro r
    have hq_mod : q % 4 = 1 ∨ q % 4 = 3 := by have := Nat.odd_iff.mp hq; omega
    have hex_d : ∃ d : Fin 4, ![0, p₀, q, p₀ + q] d % 4 = r % 4 := by
      rcases hq_mod with hq1 | hq3
      · by_cases hr0 : r % 4 = 0; · exact ⟨0, by simp [hr0]⟩
        by_cases hr1 : r % 4 = 1; · exact ⟨2, by simp [hr1, hq1]⟩
        by_cases hr2 : r % 4 = 2; · exact ⟨1, by simp [hr2, hp₀]⟩
        · exact ⟨3, by simp; omega⟩
      · by_cases hr0 : r % 4 = 0; · exact ⟨0, by simp [hr0]⟩
        by_cases hr1 : r % 4 = 1; · exact ⟨3, by simp; omega⟩
        by_cases hr2 : r % 4 = 2; · exact ⟨1, by simp [hr2, hp₀]⟩
        · exact ⟨2, by simp; omega⟩
    obtain ⟨d, hd⟩ := hex_d; set a := ![0, p₀, q, p₀ + q] d
    let M := (a / 4 ^ (k + 1) + 1) * 4 ^ (k + 1)
    have hMa : a ≤ M := by
      have := Nat.lt_mul_div_succ a (by positivity : 0 < 4 ^ (k + 1)); dsimp [M]; nlinarith
    have hdvd : 4 ∣ r + M - a := by
      have hM4 : 4 ∣ M := by
        refine ⟨(a / 4 ^ (k + 1) + 1) * 4 ^ k, ?_⟩
        dsimp [M]
        rw [Nat.mul_comm 4, Nat.mul_assoc, ← pow_succ]
      omega
    obtain ⟨q', hq'⟩ := hdvd; obtain ⟨u', hu'⟩ := ih q'
    let u : Fin (k + 1) → Fin 4 := Fin.cons d u'
    refine ⟨u, ?_⟩
    have hsum_u : quatWordSum p₀ q (k + 1) u = a + 4 * quatWordSum p₀ q k u' := by
      dsimp [quatWordSum, u]; rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ,
        pow_succ', Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hmod_step : quatWordSum p₀ q (k + 1) u ≡ a + 4 * q' [MOD 4 ^ (k + 1)] := by
      rw [hsum_u, pow_succ']
      have hmul4 : 4 * quatWordSum p₀ q k u' ≡ 4 * q' [MOD 4 * 4 ^ k] := by
        rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]; exact congrArg (4 * ·) hu'
      exact Nat.ModEq.add_left a hmul4
    have hmod_r : a + 4 * q' ≡ r [MOD 4 ^ (k + 1)] := by
      rw [show a + 4 * q' = r + M by omega]; dsimp [M]; rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    exact hmod_step.trans hmod_r

private lemma nonempty_interior_quatProjSet_base {p₀ q : ℕ}
    (hp₀_pos : 0 < p₀) (hq_pos : 0 < q) (hp₀ : p₀ % 4 = 2) (hq : Odd q) :
    (interior (quatProjSet p₀ q)).Nonempty := by
  have hpq_pos : 0 < p₀ + q := by omega
  have hclosed : IsClosed (quatProjSet p₀ q) := by
    rw [quatProjSet_eq_achievementSet]; exact isClosed_achievementSet (summable_quatProjSeq p₀ q)
  have hcover : Set.Ico (0 : ℝ) 1 ⊆
      ⋃ m ∈ Finset.range (p₀ + q), (fun x ↦ x - (m : ℝ)) '' quatProjSet p₀ q := by
    intro t ht; let n : ℕ → ℕ := fun k ↦ Nat.floor (4 ^ k * t)
    have hn_lt (k : ℕ) : n k < 4 ^ k := by
      rw [Nat.floor_lt (mul_nonneg (by positivity) ht.1)]; push_cast
      calc (4 : ℝ) ^ k * t < (4 : ℝ) ^ k * 1 := mul_lt_mul_of_pos_left ht.2 (by positivity)
        _ = (4 : ℝ) ^ k := mul_one _
    have hex_u (k : ℕ) : ∃ u : Fin k → Fin 4, quatWordSum p₀ q k u % 4 ^ k = n k := by
      obtain ⟨u, hu⟩ := exists_quatWordSum_modEq hp₀ hq k (n k)
      exact ⟨u, hu.trans (Nat.mod_eq_of_lt (hn_lt k))⟩
    choose u hu using hex_u
    let m : ℕ → ℕ := fun k ↦ quatWordSum p₀ q k (u k) / 4 ^ k
    have hm_lt (k : ℕ) : m k < p₀ + q :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact quatWordSum_lt p₀ q k hpq_pos (u k))
    have hm_freq : ∃ m₀ ∈ Finset.range (p₀ + q), ∀ K : ℕ, ∃ k ≥ K, m k = m₀ := by
      by_contra h
      have h2 (m₀ : ℕ) : ∃ K : ℕ, m₀ ∈ Finset.range (p₀ + q) → ∀ k ≥ K, m k ≠ m₀ := by
        by_cases hm₀ : m₀ ∈ Finset.range (p₀ + q)
        · push Not at h; obtain ⟨K, hK⟩ := h m₀ hm₀; exact ⟨K, fun _ ↦ hK⟩
        · exact ⟨0, fun hmem ↦ absurd hmem hm₀⟩
      choose K hK using h2; let M : ℕ := (Finset.range (p₀ + q)).sup K
      have hmM : m M ∈ Finset.range (p₀ + q) := Finset.mem_range.mpr (hm_lt M)
      exact hK (m M) hmM M (Finset.le_sup hmM) rfl
    obtain ⟨m₀, hm₀, hm₀_freq⟩ := hm_freq
    refine Set.mem_iUnion₂.mpr ⟨m₀, hm₀, t + (m₀ : ℝ), ?_, by ring⟩
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).eventually (Iio_mem_nhds hε)).exists
    obtain ⟨k, hkK, hmk⟩ := hm₀_freq K
    let w : ℕ → Fin 4 := fun i ↦ if h : i < k then (u k ∘ Fin.rev) ⟨i, h⟩ else 0
    have hz_mem : (quatWordSum p₀ q k (u k) : ℝ) / 4 ^ k ∈ quatProjSet p₀ q := by
      refine ⟨w, ?_⟩; rw [← quatBlockSum_eq_quatWordSum_div]
      have hs := summable_quatProjMap p₀ q w; dsimp [quatProjMap, quatBlockSum]
      rw [← hs.sum_add_tsum_nat_add k, ← Fin.sum_univ_eq_sum_range]
      have htail0 : (∑' i : ℕ, ((![0, p₀, q, p₀ + q] (w (i + k)) : ℕ) : ℝ) /
          4 ^ (i + k + 1)) = 0 := by
        have heq : (fun i : ℕ ↦ ((![0, p₀, q, p₀ + q] (w (i + k)) : ℕ) : ℝ) /
            4 ^ (i + k + 1)) = fun _ ↦ 0 := by ext i; simp [w, show ¬ i + k < k by omega]
        rw [heq, tsum_zero]
      rw [htail0, add_zero]; exact Finset.sum_congr rfl fun j _ ↦ by simp [w, j.isLt]
    refine ⟨(quatWordSum p₀ q k (u k) : ℝ) / 4 ^ k, hz_mem, ?_⟩
    have hsplit : (quatWordSum p₀ q k (u k) : ℝ) = 4 ^ k * (m₀ : ℝ) + (n k : ℝ) := by
      have hnat : quatWordSum p₀ q k (u k) = 4 ^ k * m k + n k := by
        rw [← hu k]; exact (Nat.div_add_mod _ _).symm
      rw [hmk] at hnat; exact_mod_cast hnat
    have hfl := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 ^ k) ht.1)
    have hlt1 := Nat.lt_floor_add_one (4 ^ k * t); have h4k_pos : (0 : ℝ) < 4 ^ k := by positivity
    have hdist : |(t + (m₀ : ℝ)) - (quatWordSum p₀ q k (u k) : ℝ) / 4 ^ k| < (1 / 4 : ℝ) ^ k := by
      rw [hsplit, show (t + (m₀ : ℝ)) - (4 ^ k * (m₀ : ℝ) + (n k : ℝ)) / 4 ^ k =
          t - (n k : ℝ) / 4 ^ k by field_simp [h4k_pos.ne']; ring]
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h4k_pos).mpr (by linarith))),
        sub_lt_iff_lt_add, one_div, inv_pow,
        show (4 ^ k : ℝ)⁻¹ + (n k : ℝ) / 4 ^ k = ((n k : ℝ) + 1) / 4 ^ k by ring,
        lt_div_iff₀ h4k_pos]
      change t * 4 ^ k < (n k : ℝ) + 1; linarith
    rw [Real.dist_eq]
    exact hdist.trans_le ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hkK).trans hK.le)
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have htr_cl (m : ℕ) (_ : m ∈ Finset.range (p₀ + q)) :
      IsClosed ((fun x ↦ x - (m : ℝ)) '' quatProjSet p₀ q) :=
    (Homeomorph.addRight (-(m : ℝ))).isClosedMap _ hclosed
  have htr_int (m : ℕ) (_ : m ∈ Finset.range (p₀ + q)) :
      interior ((fun x ↦ x - (m : ℝ)) '' quatProjSet p₀ q) = ∅ := by
    change interior (⇑(Homeomorph.addRight (-(m : ℝ))) '' quatProjSet p₀ q) = ∅
    rw [← Homeomorph.image_interior, hemp, Set.image_empty]
  have hunion_emp := interior_biUnion_finset_eq_empty_of_isClosed (Finset.range (p₀ + q))
    htr_cl htr_int
  have hmem_int : (1 / 2 : ℝ) ∈ interior (⋃ m ∈ Finset.range (p₀ + q),
      (fun x ↦ x - (m : ℝ)) '' quatProjSet p₀ q) :=
    interior_mono (Set.Ioo_subset_Ico_self.trans hcover) (by rw [isOpen_Ioo.interior_eq]; norm_num)
  rw [hunion_emp] at hmem_int; exact hmem_int

private lemma nonempty_interior_quatProjSet_of_even_left {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (heven : Even (Nat.lastNonzeroQuatDigit p)) : (interior (quatProjSet p q)).Nonempty := by
  have hp_even : Even p := by
    by_contra hp_odd; have hp_mod : p % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hp_odd)
    have hodd_d : Odd (Nat.lastNonzeroQuatDigit p) := by
      rw [Nat.lastNonzeroQuatDigit_eq_mod_four (by omega), Nat.odd_iff]; omega
    exact (Nat.not_odd_iff_even.mpr heven) hodd_d
  have hq_odd : Odd q := by
    by_contra hq_even
    have h2 : 2 ∣ Nat.gcd p q := Nat.dvd_gcd (even_iff_two_dvd.mp hp_even)
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hq_even))
    rw [hcop.gcd_eq_one] at h2; omega
  have hv := (Nat.even_lastNonzeroQuatDigit_iff_odd_multiplicity hp).mp heven
  rw [Nat.padicValNat_def] at hv; obtain ⟨ℓ, hℓ⟩ := hv; set r := p.divMaxPow 2
  have hr_nd : ¬ 2 ∣ r := Nat.not_dvd_divMaxPow (p := 2) (by norm_num) hp.ne'
  have hr_odd : Odd r := Nat.odd_iff.mpr (by omega)
  have hp_eq : p = 4 ^ ℓ * (2 * r) := by
    have hmul := Nat.pow_multiplicity_mul_divMaxPow 2 p
    rw [hℓ, pow_succ, pow_mul] at hmul; norm_num [mul_assoc] at hmul; exact hmul.symm
  have hint0 := @nonempty_interior_quatProjSet_base (2 * r) q (by have := hr_odd.pos; omega) hq
    (by have := Nat.odd_iff.mp hr_odd; omega) hq_odd
  rw [hp_eq]; exact hint0.mono (interior_mono (quatProjSet_subset_pow_four_mul ℓ (2 * r) q))

private lemma nonempty_interior_quatProjSet {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (heven : Even (Nat.lastNonzeroQuatDigit p) ∨ Even (Nat.lastNonzeroQuatDigit q)) :
    (interior (quatProjSet p q)).Nonempty := by
  rcases heven with hp_e | hq_e
  · exact nonempty_interior_quatProjSet_of_even_left hp hq hcop hp_e
  · rw [quatProjSet_comm]; exact nonempty_interior_quatProjSet_of_even_left hq hp hcop.symm hq_e

/-- **Regularity for coprime even quaternary digits**: whenever $p, q > 0$ are coprime and at
least one of $p^*, q^*$ is even, $\pi_{p/q}(C) = \overline{\mathrm{int}(\pi_{p/q}(C))}$. -/
theorem slantProj_fourCornerCantorSet_eq_closure_interior
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (heven : Even (Nat.lastNonzeroQuatDigit p) ∨ Even (Nat.lastNonzeroQuatDigit q)) :
    slantProj ((p : ℝ) / q) '' fourCornerCantorSet =
      closure (interior (slantProj ((p : ℝ) / q) '' fourCornerCantorSet)) := by
  have hint := nonempty_interior_quatProjSet hp hq hcop heven
  have hreg : closure (interior (quatProjSet p q)) = quatProjSet p q := by
    rw [quatProjSet_eq_achievementSet] at hint ⊢
    exact closure_interior_achievementSet (summable_quatProjSeq p q) hint
  let e := Homeomorph.mulLeft₀ (3 / (q : ℝ)) (by positivity)
  rw [slantProj_fourCornerCantorSet_eq_image_quatProjSet hq]
  change ⇑e '' quatProjSet p q = closure (interior (⇑e '' quatProjSet p q))
  rw [← e.image_interior, ← e.image_closure, hreg]

/-- **Nondegenerate interval for coprime even quaternary digits**: whenever $p, q > 0$ are coprime
and at least one of $p^*, q^*$ is even, $\pi_{p/q}(C)$ contains a nondegenerate closed interval
$[a, b]$ with $a < b$. -/
theorem exists_Icc_subset_slantProj_fourCornerCantorSet
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (heven : Even (Nat.lastNonzeroQuatDigit p) ∨ Even (Nat.lastNonzeroQuatDigit q)) :
    ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ slantProj ((p : ℝ) / q) '' fourCornerCantorSet := by
  let e := Homeomorph.mulLeft₀ (3 / (q : ℝ)) (by positivity)
  have hint : (interior (slantProj ((p : ℝ) / q) '' fourCornerCantorSet)).Nonempty := by
    rw [slantProj_fourCornerCantorSet_eq_image_quatProjSet hq]
    change (interior (⇑e '' quatProjSet p q)).Nonempty
    rw [← e.image_interior]; exact (nonempty_interior_quatProjSet hp hq hcop heven).image e
  obtain ⟨x, hx⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨x - r / 2, x + r / 2, by linarith, fun z hz ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- **Interval projection for $\tau = 1/2$**: $\pi_{1/2}(C) = [0, 3/2]$. -/
theorem slantProj_half_fourCornerCantorSet_eq_Icc :
    slantProj ((1 : ℝ) / 2) '' fourCornerCantorSet = Set.Icc 0 (3 / 2) := by
  have hseq : quatProjSeq 2 1 = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
    ext n; rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← two_mul] at hk; subst hk; dsimp [quatProjSeq]
      rw [ite_eq_left (even_two_mul k), Nat.mul_div_right k (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, one_div, inv_pow,
        show (2 : ℝ) / 2 ^ (2 * (k + 1)) = (2 ^ (2 * k + 1) : ℝ)⁻¹ by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']; field_simp]
    · subst hk; dsimp [quatProjSeq]
      rw [ite_eq_right (Nat.not_even_two_mul_add_one k), show (2 * k + 1) / 2 = k by omega,
        show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, one_div, inv_pow, Nat.cast_one, one_div,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
  have hq : quatProjSet 1 2 = Set.Icc 0 1 := by
    rw [quatProjSet_comm 1 2, quatProjSet_eq_achievementSet, hseq, achievementSet_half_pow]
  rw [show ((1 : ℝ) / 2) = ((1 : ℕ) : ℝ) / (2 : ℕ) by norm_num,
    slantProj_fourCornerCantorSet_eq_image_quatProjSet (by norm_num : 0 < 2), hq]
  ext y; simp only [Set.mem_image, Set.mem_Icc, Nat.cast_ofNat]
  exact ⟨fun ⟨z, ⟨hz0, hz1⟩, hzy⟩ ↦ by subst hzy; exact ⟨by positivity, by linarith⟩,
    fun ⟨hy0, _hy3⟩ ↦ ⟨(2 / 3 : ℝ) * y, ⟨by positivity, by linarith⟩, by ring⟩⟩

end PaperLib.Real
