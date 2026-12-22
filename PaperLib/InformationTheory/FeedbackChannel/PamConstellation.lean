module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Algebra.BigOperators.Fin

/-!
# Unit-Power PAM Constellations, Nearest-Neighbor Detection, and AWGN Symbol Error Probability

This module develops unit-power $M$-ary and $2^K$-ary pulse-amplitude modulation (PAM)
constellations on $\mathbb{R}$, their minimum-distance (maximum-likelihood) threshold detector, and
their exact average symbol error probability over an additive white Gaussian noise (AWGN) channel
in terms of `ProbabilityTheory.gaussianQ`.

## Main declarations

- `InformationTheory.pamSpacing`, `InformationTheory.pamSpacing_def`,
  `InformationTheory.pamSpacing_pos`, `InformationTheory.sq_pamSpacing`,
  `InformationTheory.pamSpacing_two`: half-spacing $d_M = \sqrt{3 / (M^2 - 1)}$ for
  unit-average-power $M$-ary PAM.
- `InformationTheory.pamPoint`, `InformationTheory.pamPoint_def`,
  `InformationTheory.pamPoint_succ_sub`, `InformationTheory.strictMono_pamPoint`,
  `InformationTheory.pamPoint_rev`, `InformationTheory.pamPoint_two_zero`,
  `InformationTheory.pamPoint_two_one`: centered constellation points
  $x_m = (2m + 1 - M)\,d_M$ for $m \in \mathrm{Fin}\,M$.
- `InformationTheory.pamScale`, `InformationTheory.pamScale_def`,
  `InformationTheory.pamScale_one`, `InformationTheory.pamBinaryPoint`,
  `InformationTheory.pamBinaryPoint_def`: $K$-bit binary PAM specialization ($M = 2^K$).
- `InformationTheory.sum_odd_centered_sq`, `InformationTheory.avg_pamPoint_sq_eq_one`,
  `InformationTheory.avg_pamBinaryPoint_sq_eq_one`: unit average symbol energy
  $\frac{1}{M} \sum_{m=0}^{M-1} x_m^2 = 1$ for all $M \ge 2$ and $K \ge 1$.
- `InformationTheory.pamThreshold`, `InformationTheory.pamThreshold_def`,
  `InformationTheory.pamNearestIndex`, `InformationTheory.pamNearestIndex_eq_zero_iff`,
  `InformationTheory.pamNearestIndex_eq_last_iff`,
  `InformationTheory.pamNearestIndex_eq_interior_iff`,
  `InformationTheory.measurableSet_pamNearestIndex_ne`,
  `InformationTheory.measurable_pamNearestIndex`,
  `InformationTheory.sq_sub_pamPoint_le_of_pamNearestIndex`: midpoint decision thresholds,
  threshold-counting detector, exact interval characterizations of all $M$ decision regions, Borel
  measurability, and nearest-neighbor squared-distance optimality.
- `InformationTheory.pamSymbolErrProb_eq_gaussianQ`,
  `InformationTheory.pamBinarySymbolErrProb_eq_gaussianQ`: exact AWGN average symbol error
  probability $P_e(M, v) = 2(1 - 1/M)\,Q(d_M / \sqrt{v})$ and its $2^K$-ary specialization.

## References

* Sravan Kumar Ankireddy, Krishna Narayanan, Hyeji Kim, *LightCode: Light Analytical and Neural
  Codes for Channels with Feedback*, arXiv:2403.10751 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace InformationTheory

/-! ### Unit-power M-ary and 2^K-ary PAM constellations -/

/-- Half-spacing $d_M = \sqrt{3 / (M^2 - 1)}$ of a unit-average-power $M$-ary PAM
constellation. -/
noncomputable def pamSpacing (M : ℕ) : ℝ :=
  √(3 / ((M : ℝ) ^ 2 - 1))

/-- Definitional unfolding of `InformationTheory.pamSpacing`. -/
theorem pamSpacing_def (M : ℕ) :
    pamSpacing M = √(3 / ((M : ℝ) ^ 2 - 1)) := rfl

/-- For every constellation size `2 ≤ M`, `pamSpacing M` is strictly positive. -/
theorem pamSpacing_pos {M : ℕ} (hM : 2 ≤ M) : 0 < pamSpacing M := by
  rw [pamSpacing_def]
  have hM_real : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hden : (0 : ℝ) < (M : ℝ) ^ 2 - 1 := by nlinarith
  exact Real.sqrt_pos.mpr (div_pos (by norm_num) hden)

/-- Squared half-spacing identity `pamSpacing M ^ 2 = 3 / ((M : ℝ) ^ 2 - 1)` for `2 ≤ M`. -/
theorem sq_pamSpacing {M : ℕ} (hM : 2 ≤ M) :
    pamSpacing M ^ 2 = 3 / ((M : ℝ) ^ 2 - 1) := by
  rw [pamSpacing_def]
  have hM_real : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hden : (0 : ℝ) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  exact Real.sq_sqrt (div_nonneg (by norm_num) hden)

/-- For binary PAM (`M = 2`), the half-spacing equals `1`. -/
@[simp, grind =]
theorem pamSpacing_two : pamSpacing 2 = 1 := by
  rw [pamSpacing_def]
  norm_num

/-- The `m`-th constellation point `((2 * m + 1) - M) * pamSpacing M` of a unit-average-power
$M$-ary PAM constellation. -/
noncomputable def pamPoint (M : ℕ) (m : Fin M) : ℝ :=
  ((2 * (m : ℝ) + 1) - (M : ℝ)) * pamSpacing M

/-- Definitional unfolding of `InformationTheory.pamPoint`. -/
theorem pamPoint_def (M : ℕ) (m : Fin M) :
    pamPoint M m = ((2 * (m : ℝ) + 1) - (M : ℝ)) * pamSpacing M := rfl

/-- Consecutive $M$-ary PAM constellation points are separated by `2 * pamSpacing M`. -/
theorem pamPoint_succ_sub {M : ℕ} (m : Fin M) (hm : m.val + 1 < M) :
    pamPoint M ⟨m.val + 1, hm⟩ - pamPoint M m = 2 * pamSpacing M := by
  rw [pamPoint_def, pamPoint_def]
  push_cast
  ring

/-- For `2 ≤ M`, the constellation map `pamPoint M : Fin M → ℝ` is strictly increasing. -/
theorem strictMono_pamPoint {M : ℕ} (hM : 2 ≤ M) :
    StrictMono (pamPoint M) := by
  have hd : 0 < pamSpacing M := pamSpacing_pos hM
  intro a b hab
  rw [pamPoint_def, pamPoint_def]
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  nlinarith

/-- Reflection symmetry of $M$-ary PAM constellation points around the origin:
`pamPoint M (Fin.rev m) = -pamPoint M m`. -/
@[simp, grind =]
theorem pamPoint_rev {M : ℕ} (m : Fin M) :
    pamPoint M (Fin.rev m) = -pamPoint M m := by
  rw [pamPoint_def, pamPoint_def]
  have hrev : (Fin.rev m : ℕ) + (m : ℕ) + 1 = M := by
    rw [Fin.val_rev]
    omega
  have hrevR : ((Fin.rev m : ℕ) : ℝ) + (m : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hrev
  linear_combination (2 * pamSpacing M) * hrevR

/-- The first point of binary PAM (`M = 2`) is `-1`. -/
@[simp]
theorem pamPoint_two_zero : pamPoint 2 0 = -1 := by
  rw [pamPoint_def, pamSpacing_two]
  norm_num

/-- The second point of binary PAM (`M = 2`) is `1`. -/
@[simp]
theorem pamPoint_two_one : pamPoint 2 1 = 1 := by
  rw [pamPoint_def, pamSpacing_two]
  norm_num

/-- Half-spacing `pamSpacing (2 ^ K)` for a $K$-bit ($2^K$-ary) PAM constellation. -/
noncomputable def pamScale (K : ℕ) : ℝ :=
  pamSpacing (2 ^ K)

/-- Definitional unfolding of `InformationTheory.pamScale`. -/
theorem pamScale_def (K : ℕ) :
    pamScale K = pamSpacing (2 ^ K) := rfl

/-- For `K = 1` (BPSK / 2-PAM), `pamScale 1 = 1`. -/
@[simp, grind =]
theorem pamScale_one : pamScale 1 = 1 := by
  rw [pamScale_def, pow_one, pamSpacing_two]

/-- The `m`-th constellation point of a unit-average-power $2^K$-ary PAM constellation. -/
noncomputable def pamBinaryPoint (K : ℕ) (m : Fin (2 ^ K)) : ℝ :=
  pamPoint (2 ^ K) m

/-- Definitional unfolding of `InformationTheory.pamBinaryPoint`. -/
theorem pamBinaryPoint_def (K : ℕ) (m : Fin (2 ^ K)) :
    pamBinaryPoint K m = pamPoint (2 ^ K) m := rfl

private lemma sum_odd_centered (M : ℕ) :
    ∑ m : Fin M, ((2 * (m : ℝ) + 1) - (M : ℝ)) = 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : (∑ m : Fin M, ((2 * ((m.castSucc : Fin (M + 1)) : ℝ) + 1) -
        ((M + 1 : ℕ) : ℝ))) =
        ∑ m : Fin M, (((2 * (m : ℝ) + 1) - (M : ℝ)) - 1) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Fin.val_castSucc]
      push_cast
      ring
    rw [hcast, Finset.sum_sub_distrib, ih, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one, Fin.val_last]
    push_cast
    ring

/-- Sum of squared centered odd integers $\sum_{m=0}^{M-1} (2m + 1 - M)^2 = M(M^2 - 1)/3$. -/
theorem sum_odd_centered_sq (M : ℕ) :
    ∑ m : Fin M, ((2 * (m : ℝ) + 1) - (M : ℝ)) ^ 2 = (M : ℝ) * ((M : ℝ) ^ 2 - 1) / 3 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : (∑ m : Fin M, ((2 * ((m.castSucc : Fin (M + 1)) : ℝ) + 1) -
        ((M + 1 : ℕ) : ℝ)) ^ 2) =
        ∑ m : Fin M, (((2 * (m : ℝ) + 1) - (M : ℝ)) ^ 2 -
          2 * ((2 * (m : ℝ) + 1) - (M : ℝ)) + 1) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Fin.val_castSucc]
      push_cast
      ring
    rw [hcast, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ih, sum_odd_centered M, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Fin.val_last]
    push_cast
    ring

/-- Unit average symbol power of the $M$-ary PAM constellation for all `2 ≤ M`:
`(∑ m : Fin M, pamPoint M m ^ 2) / M = 1`. -/
theorem avg_pamPoint_sq_eq_one {M : ℕ} (hM : 2 ≤ M) :
    (∑ m : Fin M, pamPoint M m ^ 2) / M = 1 := by
  have hM_real : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_ne : (M : ℝ) ≠ 0 := by linarith
  have hden_ne : (M : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  simp_rw [pamPoint_def, mul_pow, ← Finset.sum_mul, sum_odd_centered_sq M, sq_pamSpacing hM]
  field_simp

/-- Unit average symbol power of the $2^K$-ary PAM constellation for all `1 ≤ K`:
`(∑ m : Fin (2 ^ K), pamBinaryPoint K m ^ 2) / 2 ^ K = 1`. -/
theorem avg_pamBinaryPoint_sq_eq_one {K : ℕ} (hK : 1 ≤ K) :
    (∑ m : Fin (2 ^ K), pamBinaryPoint K m ^ 2) / 2 ^ K = 1 := by
  have hM : 2 ≤ 2 ^ K := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have h := avg_pamPoint_sq_eq_one hM
  simpa [pamBinaryPoint_def] using h

/-! ### Nearest-neighbor PAM detector and AWGN symbol error probability -/

/-- The `k`-th midpoint decision threshold `(2 * (k + 1) - M) * pamSpacing M` separating
constellation points `k` and `k + 1`. -/
noncomputable def pamThreshold (M : ℕ) (k : ℕ) : ℝ :=
  (2 * ((k : ℝ) + 1) - (M : ℝ)) * pamSpacing M

/-- Definitional unfolding of `InformationTheory.pamThreshold`. -/
theorem pamThreshold_def (M : ℕ) (k : ℕ) :
    pamThreshold M k = (2 * ((k : ℝ) + 1) - (M : ℝ)) * pamSpacing M := rfl

private lemma pamPoint_add_pamSpacing (M : ℕ) (m : Fin M) :
    pamPoint M m + pamSpacing M = pamThreshold M m.val := by
  rw [pamPoint_def, pamThreshold_def]
  ring

private lemma pamPoint_sub_pamSpacing {M : ℕ} (m : Fin M) (hm : 0 < m.val) :
    pamPoint M m - pamSpacing M = pamThreshold M (m.val - 1) := by
  have hmR : ((m.val - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (by omega : m.val - 1 + 1 = m.val)
  rw [pamPoint_def, pamThreshold_def, hmR]
  ring

private lemma pamThreshold_mono {M : ℕ} (hM : 2 ≤ M) :
    Monotone (pamThreshold M) := by
  intro a b hab
  rw [pamThreshold_def, pamThreshold_def]
  have hd : 0 ≤ pamSpacing M := (pamSpacing_pos hM).le
  have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  nlinarith

/-- Nearest-neighbor (maximum-likelihood) PAM detector mapping a real channel output `y` to
the index in `Fin M` obtained by counting how many decision thresholds `pamThreshold M k` lie
strictly below `y`. -/
noncomputable def pamNearestIndex (M : ℕ) (hM : 0 < M) (y : ℝ) : Fin M :=
  let _ := Classical.propDecidable
  ⟨(Finset.univ.filter (fun k : Fin (M - 1) ↦ pamThreshold M k < y)).card,
    Nat.lt_of_le_of_lt (Finset.card_le_univ _)
      (by rw [Fintype.card_fin]; exact Nat.sub_lt hM zero_lt_one)⟩

private lemma card_filter_fin_lt (N i : ℕ) (hi : i ≤ N) :
    (Finset.univ.filter (fun k : Fin N ↦ k.val < i)).card = i := by
  have heq : Finset.univ.map (Fin.castLEEmb hi) =
      Finset.univ.filter (fun k : Fin N ↦ k.val < i) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, Fin.castLEEmb_apply, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact j.isLt
    · intro hk
      exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
  rw [← heq, Finset.card_map, Finset.card_fin]

private lemma lt_pamNearestIndex_iff {M : ℕ} (hM : 2 ≤ M) (y : ℝ)
    {i : ℕ} (hi : i < M - 1) :
    i < (pamNearestIndex M (by omega) y).val ↔ pamThreshold M i < y := by
  classical
  change i < (Finset.univ.filter (fun k : Fin (M - 1) ↦ pamThreshold M k < y)).card ↔
    pamThreshold M i < y
  constructor
  · intro hicard
    by_contra hy
    have hle : y ≤ pamThreshold M i := not_lt.mp hy
    have hsub : Finset.univ.filter (fun k : Fin (M - 1) ↦ pamThreshold M k < y) ⊆
        Finset.univ.filter (fun k : Fin (M - 1) ↦ k.val < i) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ k, ?_⟩
      by_contra hik
      exact (pamThreshold_mono hM (not_lt.mp hik)).not_gt (hk.2.trans_le hle)
    have hcard := (Finset.card_le_card hsub).trans (card_filter_fin_lt (M - 1) i hi.le).le
    omega
  · intro hy
    have hsub : Finset.univ.filter (fun k : Fin (M - 1) ↦ k.val < i + 1) ⊆
        Finset.univ.filter (fun k : Fin (M - 1) ↦ pamThreshold M k < y) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ k, ?_⟩
      exact (pamThreshold_mono hM (Nat.lt_succ_iff.mp hk.2)).trans_lt hy
    have hcard := (card_filter_fin_lt (M - 1) (i + 1) hi).symm.le.trans (Finset.card_le_card hsub)
    omega

/-- Leftmost decision region characterization for `2 ≤ M`:
`pamNearestIndex M (by omega) y = ⟨0, by omega⟩` if and only if
`y ≤ pamPoint M ⟨0, by omega⟩ + pamSpacing M`. -/
theorem pamNearestIndex_eq_zero_iff {M : ℕ} (hM : 2 ≤ M) (y : ℝ) :
    pamNearestIndex M (by omega) y = ⟨0, by omega⟩ ↔
      y ≤ pamPoint M ⟨0, by omega⟩ + pamSpacing M := by
  have hlt := (lt_pamNearestIndex_iff hM y (by omega : 0 < M - 1)).not
  simp only [not_lt] at hlt
  have hadd : pamPoint M ⟨0, by omega⟩ + pamSpacing M = pamThreshold M 0 :=
    pamPoint_add_pamSpacing M ⟨0, by omega⟩
  rw [Fin.ext_iff, hadd]
  exact (by omega : (pamNearestIndex M (by omega) y).val = 0 ↔
    (pamNearestIndex M (by omega) y).val ≤ 0).trans hlt

/-- Rightmost decision region characterization for `2 ≤ M`:
`pamNearestIndex M (by omega) y = ⟨M - 1, _⟩` if and only if
`pamPoint M ⟨M - 1, _⟩ - pamSpacing M < y`. -/
theorem pamNearestIndex_eq_last_iff {M : ℕ} (hM : 2 ≤ M) (y : ℝ) :
    pamNearestIndex M (by omega) y = ⟨M - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ↔
      pamPoint M ⟨M - 1, Nat.sub_lt (by omega) zero_lt_one⟩ - pamSpacing M < y := by
  have hlast : M - 1 < M := Nat.sub_lt (by omega) zero_lt_one
  have hm_pos : 0 < (⟨M - 1, hlast⟩ : Fin M).val := by dsimp only; omega
  have hsub := pamPoint_sub_pamSpacing ⟨M - 1, hlast⟩ hm_pos
  have hpred : (⟨M - 1, hlast⟩ : Fin M).val - 1 = M - 2 := by dsimp only; omega
  rw [hpred] at hsub
  have hbound : (pamNearestIndex M (by omega) y).val < M := (pamNearestIndex M (by omega) y).isLt
  rw [Fin.ext_iff, hsub]
  exact (by omega : (pamNearestIndex M (by omega) y).val = M - 1 ↔
    M - 2 < (pamNearestIndex M (by omega) y).val).trans
    (lt_pamNearestIndex_iff hM y (by omega : M - 2 < M - 1))

/-- Interior decision region characterization for `2 ≤ M` and `0 < m.1`, `m.1 + 1 < M`:
`pamNearestIndex M _ y = m` if and only if
`pamPoint M m - pamSpacing M < y ∧ y ≤ pamPoint M m + pamSpacing M`. -/
theorem pamNearestIndex_eq_interior_iff {M : ℕ} (hM : 2 ≤ M) (m : Fin M)
    (hm0 : 0 < m.val) (hmM : m.val + 1 < M) (y : ℝ) :
    pamNearestIndex M (Nat.lt_of_lt_of_le two_pos hM) y = m ↔
      pamPoint M m - pamSpacing M < y ∧ y ≤ pamPoint M m + pamSpacing M := by
  have hlt1 := lt_pamNearestIndex_iff hM y (by omega : m.val - 1 < M - 1)
  have hlt2 := (lt_pamNearestIndex_iff hM y (by omega : m.val < M - 1)).not
  simp only [not_lt] at hlt2
  rw [Fin.ext_iff, pamPoint_sub_pamSpacing m hm0, pamPoint_add_pamSpacing M m]
  exact (by omega : (pamNearestIndex M (Nat.lt_of_lt_of_le two_pos hM) y).val = m.val ↔
    m.val - 1 < (pamNearestIndex M (Nat.lt_of_lt_of_le two_pos hM) y).val ∧
      (pamNearestIndex M (Nat.lt_of_lt_of_le two_pos hM) y).val ≤ m.val).trans
    (and_congr hlt1 hlt2)

/-- Borel measurability of the nearest-neighbor $M$-ary PAM error event
`{y : ℝ | pamNearestIndex M hM y ≠ m}`. -/
theorem measurableSet_pamNearestIndex_ne {M : ℕ} (hM : 0 < M) (m : Fin M) :
    MeasurableSet {y : ℝ | pamNearestIndex M hM y ≠ m} := by
  by_cases hM2 : 2 ≤ M
  · by_cases hm0 : m.val = 0
    · have hm_eq : m = ⟨0, hM⟩ := Fin.ext hm0
      have hset : {y : ℝ | pamNearestIndex M hM y ≠ m} =
          Set.Ioi (pamPoint M ⟨0, hM⟩ + pamSpacing M) := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi, ne_eq]
        rw [hm_eq]
        exact (pamNearestIndex_eq_zero_iff hM2 y).not.trans not_le
      rw [hset]
      exact measurableSet_Ioi
    · by_cases hm_last : m.val = M - 1
      · have hm_eq : m = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := Fin.ext hm_last
        have hset : {y : ℝ | pamNearestIndex M hM y ≠ m} =
            Set.Iic (pamPoint M ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ - pamSpacing M) := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_Iic, ne_eq]
          rw [hm_eq]
          exact (pamNearestIndex_eq_last_iff hM2 y).not.trans not_lt
        rw [hset]
        exact measurableSet_Iic
      · have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hm0
        have hm_succ : m.val + 1 < M := by omega
        have hset : {y : ℝ | pamNearestIndex M hM y ≠ m} =
            Set.Iic (pamPoint M m - pamSpacing M) ∪
              Set.Ioi (pamPoint M m + pamSpacing M) := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, ne_eq]
          rw [pamNearestIndex_eq_interior_iff hM2 m hm_pos hm_succ y,
            not_and_or, not_lt, not_le]
        rw [hset]
        exact measurableSet_Iic.union measurableSet_Ioi
  · have hM1 : M = 1 := by omega
    subst hM1
    have hempty : {y : ℝ | pamNearestIndex 1 hM y ≠ m} = ∅ := by
      ext y
      simp [Subsingleton.elim (pamNearestIndex 1 hM y) m]
    rw [hempty]
    exact MeasurableSet.empty

/-- Borel measurability of the nearest-neighbor $M$-ary PAM detector `pamNearestIndex M hM`. -/
@[fun_prop]
theorem measurable_pamNearestIndex {M : ℕ} (hM : 0 < M) :
    Measurable (pamNearestIndex M hM) := by
  refine measurable_to_countable fun x ↦ ?_
  set m : Fin M := pamNearestIndex M hM x
  have heq : pamNearestIndex M hM ⁻¹' ({m} : Set (Fin M)) =
      {y : ℝ | pamNearestIndex M hM y ≠ m}ᶜ := by
    ext y
    simp
  rw [heq]
  exact (measurableSet_pamNearestIndex_ne hM m).compl

/-- Nearest-neighbor optimality of `pamNearestIndex`: for every `y : ℝ` and `m' : Fin M`,
`(y - pamPoint M (pamNearestIndex M hM y)) ^ 2 ≤ (y - pamPoint M m') ^ 2`. -/
theorem sq_sub_pamPoint_le_of_pamNearestIndex {M : ℕ} (hM : 0 < M) (y : ℝ) (m' : Fin M) :
    (y - pamPoint M (pamNearestIndex M hM y)) ^ 2 ≤ (y - pamPoint M m') ^ 2 := by
  by_cases hM1 : M = 1
  · subst hM1
    have heq : pamNearestIndex 1 hM y = m' := Subsingleton.elim _ _
    rw [heq]
  · have hM2 : 2 ≤ M := by omega
    have hd : 0 < pamSpacing M := pamSpacing_pos hM2
    set m : Fin M := pamNearestIndex M hM y
    have hdiff : (y - pamPoint M m') ^ 2 - (y - pamPoint M m) ^ 2 =
        (pamPoint M m - pamPoint M m') * (2 * y - pamPoint M m - pamPoint M m') := by ring
    rcases lt_trichotomy m'.val m.val with hlt | heq | hgt
    · have hm0 : 0 < m.val := by omega
      have hlt_idx := (lt_pamNearestIndex_iff hM2 y (by omega : m.val - 1 < M - 1)).mp
        (by omega : m.val - 1 < m.val)
      rw [← pamPoint_sub_pamSpacing m hm0] at hlt_idx
      have hsep : pamPoint M m' ≤ pamPoint M m - 2 * pamSpacing M := by
        rw [pamPoint_def, pamPoint_def]
        have hcast : (m' : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        nlinarith
      have hpt : pamPoint M m' < pamPoint M m := strictMono_pamPoint hM2 hlt
      nlinarith
    · have hm_eq : m' = m := Fin.ext heq
      rw [hm_eq]
    · have hlt_idx := (lt_pamNearestIndex_iff hM2 y (by omega : m.val < M - 1)).not.mp
        (by omega : ¬ (m.val < m.val))
      have hy_le : y ≤ pamPoint M m + pamSpacing M := by
        rw [pamPoint_add_pamSpacing M m]
        exact not_lt.mp hlt_idx
      have hsep : pamPoint M m + 2 * pamSpacing M ≤ pamPoint M m' := by
        rw [pamPoint_def, pamPoint_def]
        have hcast : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast hgt
        nlinarith
      have hpt : pamPoint M m < pamPoint M m' := strictMono_pamPoint hM2 hgt
      nlinarith

private lemma gaussianReal_real_Ioi_add {v : ℝ≥0} (hv : 0 < v) (μ d : ℝ) :
    (gaussianReal μ v).real (Set.Ioi (μ + d)) = gaussianQ (d / √(v : ℝ)) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv.ne' (μ + d),
    ProbabilityTheory.gaussianQ_eq_cdf_neg]
  congr 1
  ring

private lemma gaussianReal_real_Iic_sub {v : ℝ≥0} (hv : 0 < v) (μ d : ℝ) :
    (gaussianReal μ v).real (Set.Iic (μ - d)) = gaussianQ (d / √(v : ℝ)) := by
  rw [← ProbabilityTheory.cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv.ne' (μ - d),
    ProbabilityTheory.gaussianQ_eq_cdf_neg]
  congr 1
  ring

private lemma pamSymbolErrProb_point {M : ℕ} (hM : 2 ≤ M) {v : ℝ≥0} (hv : 0 < v) (m : Fin M) :
    (gaussianReal (pamPoint M m) v).real {y | pamNearestIndex M (by omega) y ≠ m} =
      (if m.val = 0 then 0 else gaussianQ (pamSpacing M / √(v : ℝ))) +
        (if m.val = M - 1 then 0 else gaussianQ (pamSpacing M / √(v : ℝ))) := by
  set d : ℝ := pamSpacing M
  set q : ℝ := gaussianQ (d / √(v : ℝ))
  by_cases hm0 : m.val = 0
  · have hm_ne : m.val ≠ M - 1 := by omega
    have hm_eq : m = ⟨0, by omega⟩ := Fin.ext hm0
    have hset : {y | pamNearestIndex M (by omega) y ≠ m} = Set.Ioi (pamPoint M m + d) := by
      ext y
      change pamNearestIndex M (by omega) y ≠ m ↔ pamPoint M m + d < y
      rw [hm_eq, ne_eq, pamNearestIndex_eq_zero_iff hM y, not_le]
    split_ifs
    rw [zero_add, hset, gaussianReal_real_Ioi_add hv]
  · by_cases hm_last : m.val = M - 1
    · have hlast : M - 1 < M := Nat.sub_lt (by omega) zero_lt_one
      have hm_eq : m = ⟨M - 1, hlast⟩ := Fin.ext hm_last
      have hset : {y | pamNearestIndex M (by omega) y ≠ m} = Set.Iic (pamPoint M m - d) := by
        ext y
        change pamNearestIndex M (by omega) y ≠ m ↔ y ≤ pamPoint M m - d
        rw [hm_eq, ne_eq, pamNearestIndex_eq_last_iff hM y, not_lt]
      split_ifs
      rw [add_zero, hset, gaussianReal_real_Iic_sub hv]
    · have hm_pos : 0 < m.val := by omega
      have hm_succ : m.val + 1 < M := by omega
      have hset : {y | pamNearestIndex M (by omega) y ≠ m} =
          Set.Iic (pamPoint M m - d) ∪ Set.Ioi (pamPoint M m + d) := by
        ext y
        change pamNearestIndex M (by omega) y ≠ m ↔
          y ≤ pamPoint M m - d ∨ pamPoint M m + d < y
        rw [ne_eq, pamNearestIndex_eq_interior_iff hM m hm_pos hm_succ y,
          not_and_or, not_lt, not_le]
      have hdisj : Disjoint (Set.Iic (pamPoint M m - d)) (Set.Ioi (pamPoint M m + d)) :=
        Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
          linarith [Set.mem_Iic.mp hy1, Set.mem_Ioi.mp hy2, pamSpacing_pos hM]
      split_ifs
      rw [hset, MeasureTheory.measureReal_union hdisj measurableSet_Ioi,
        gaussianReal_real_Iic_sub hv, gaussianReal_real_Ioi_add hv]

/-- Exact AWGN average symbol error probability for unit-average-power $M$-ary PAM (`2 ≤ M`)
with noise variance `0 < v`:
`(∑ m : Fin M, (gaussianReal (pamPoint M m) v).real {y | pamNearestIndex M _ y ≠ m}) / M =`
`2 * (1 - 1 / (M : ℝ)) * gaussianQ (pamSpacing M / √(v : ℝ))`. -/
theorem pamSymbolErrProb_eq_gaussianQ {M : ℕ} (hM : 2 ≤ M) {v : ℝ≥0} (hv : 0 < v) :
    (∑ m : Fin M, (gaussianReal (pamPoint M m) v).real {y | pamNearestIndex M (by omega) y ≠ m}) /
      M = 2 * (1 - 1 / (M : ℝ)) * gaussianQ (pamSpacing M / √(v : ℝ)) := by
  set q : ℝ := gaussianQ (pamSpacing M / √(v : ℝ))
  have hM_real : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM_ne : (M : ℝ) ≠ 0 := by linarith
  have hpt : ∀ m : Fin M,
      (gaussianReal (pamPoint M m) v).real {y | pamNearestIndex M (by omega) y ≠ m} =
        (q - if m = ⟨0, by omega⟩ then q else 0) +
          (q - if m = ⟨M - 1, Nat.sub_lt (by omega) zero_lt_one⟩ then q else 0) := fun m ↦ by
    rw [pamSymbolErrProb_point hM hv m]
    simp only [Fin.ext_iff]
    split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

/-- Exact AWGN average symbol error probability for unit-average-power $2^K$-ary PAM (`1 ≤ K`)
with noise variance `0 < v`:
`(∑ m : Fin (2 ^ K), (gaussianReal (pamBinaryPoint K m) v).real`
`  {y | pamNearestIndex (2 ^ K) _ y ≠ m}) / 2 ^ K =`
`2 * (1 - (2 : ℝ)⁻¹ ^ K) * gaussianQ (pamScale K / √(v : ℝ))`. -/
theorem pamBinarySymbolErrProb_eq_gaussianQ {K : ℕ} (hK : 1 ≤ K) {v : ℝ≥0} (hv : 0 < v) :
    (∑ m : Fin (2 ^ K),
        (gaussianReal (pamBinaryPoint K m) v).real
          {y | pamNearestIndex (2 ^ K) (by positivity) y ≠ m}) / 2 ^ K =
      2 * (1 - (2 : ℝ)⁻¹ ^ K) * gaussianQ (pamScale K / √(v : ℝ)) := by
  have hM : 2 ≤ 2 ^ K := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have h := pamSymbolErrProb_eq_gaussianQ hM hv
  simp_rw [pamBinaryPoint_def, pamScale_def]
  push_cast at h ⊢
  rw [one_div] at h
  rwa [inv_pow]

end InformationTheory
