module

public import PaperLib.Analysis.Holder.PreciselyHolder

import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Topology.MetricSpace.Holder

/-!
# Katzourakis' Sawtooth Series and Precisely Hölder Continuous Functions

Construction and regularity analysis of Katzourakis' sawtooth function
$\varphi(x) = \mathrm{dist}(x, 2\mathbb{Z})$ and the associated lacunary series
$$
\Phi_{\alpha, b}(x) = \sum_{k=0}^{\infty} b^{-k\alpha} \varphi(b^k x),
$$
providing explicit bounded, even, $2$-periodic functions on $\mathbb{R}$ that are globally
precisely $C^{0,\alpha}$ for every $\alpha \in (0, 1)$.

All declarations in this module are proved using only standard Lean axioms.

## Main declarations

- **Sawtooth function**: `Real.evenIntSet`, `Real.evenIntSet_def`, `Real.mem_evenIntSet_iff`,
  `Real.katzourakisSawtooth`, `Real.katzourakisSawtooth_def`, `Real.katzourakisSawtooth_nonneg`,
  `Real.katzourakisSawtooth_le_one`, `Real.katzourakisSawtooth_neg`,
  `Real.katzourakisSawtooth_periodic`, `Real.katzourakisSawtooth_add_two_mul_int`,
  `Real.lipschitzWith_katzourakisSawtooth`, `Real.abs_sub_katzourakisSawtooth_le`,
  `Real.continuous_katzourakisSawtooth`, `Real.katzourakisSawtooth_two_mul_int`,
  `Real.katzourakisSawtooth_two_mul_int_add_one`, `Real.abs_katzourakisSawtooth_int_succ_sub`,
  `Real.abs_katzourakisSawtooth_nat_succ_sub`.
- **Katzourakis sawtooth series**: `Real.katzourakisSeries`, `Real.katzourakisSeries_def`,
  `Real.summable_katzourakisSeries`, `Real.continuous_katzourakisSeries`,
  `Real.katzourakisSeries_neg`, `Real.katzourakisSeries_periodic`,
  `Real.katzourakisSeries_nonneg`, `Real.abs_katzourakisSeries_le`,
  `Real.katzourakisSeries_comp_sawtooth`.
- **Oscillation and Hölder regularity**: `Real.abs_sub_le_two_mul_of_mem_Icc`,
  `Real.katzourakisSeries_holder`, `Real.holderWith_katzourakisSeries`,
  `Real.exists_katzourakisSeries_holder`.
- **Dyadic lower bounds and non-improvability**: `Real.katzourakisSeries_dyadic_sub_ge`,
  `Real.limsup_katzourakisSeries_eq_top`.
- **Global precise Hölder regularity**: `Real.isPreciselyHolder_katzourakisSeries`,
  `Real.exists_isPreciselyHolder_even_periodic_bounded`.

## References

* Maria Girardi, Ralph Howard, *Continuous nowhere differentiable multivariate functions*,
  arXiv:2510.13061 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Real

section Sawtooth

/-- The set `2ℤ ⊆ ℝ` of even integers embedded in `ℝ`. -/
@[expose] def evenIntSet : Set ℝ := Set.range (fun k : ℤ ↦ (2 * k : ℝ))

/-- Definitional unfolding of `Real.evenIntSet`. -/
theorem evenIntSet_def : evenIntSet = Set.range (fun k : ℤ ↦ (2 * k : ℝ)) := rfl

/-- Membership characterization for `Real.evenIntSet`. -/
@[simp, grind =]
theorem mem_evenIntSet_iff {x : ℝ} : x ∈ evenIntSet ↔ ∃ k : ℤ, (2 * k : ℝ) = x := Iff.rfl

private lemma evenIntSet_nonempty : evenIntSet.Nonempty := ⟨0, ⟨0, by simp⟩⟩

/-- The sawtooth function `φ(x) = dist(x, 2ℤ)` on `ℝ`. -/
@[expose] noncomputable def katzourakisSawtooth (x : ℝ) : ℝ := Metric.infDist x evenIntSet

/-- Definitional unfolding of `Real.katzourakisSawtooth`. -/
theorem katzourakisSawtooth_def (x : ℝ) :
    katzourakisSawtooth x = Metric.infDist x evenIntSet := rfl

/-- The sawtooth function `Real.katzourakisSawtooth` is everywhere nonnegative. -/
theorem katzourakisSawtooth_nonneg (x : ℝ) : 0 ≤ katzourakisSawtooth x :=
  Metric.infDist_nonneg

private lemma two_mul_abs_half_sub (x y : ℝ) : 2 * |x / 2 - y| = |x - 2 * y| := by
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
  ring_nf

private lemma katzourakisSawtooth_eq_abs_sub_round (x : ℝ) :
    katzourakisSawtooth x = |x - 2 * (round (x / 2) : ℝ)| := by
  let m : ℤ := round (x / 2)
  have hm_le : |x - 2 * (m : ℝ)| ≤ 1 := by
    have hround : |x / 2 - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (x / 2)
    linarith [two_mul_abs_half_sub x (m : ℝ)]
  have hm_mem : (2 * (m : ℝ)) ∈ evenIntSet := ⟨m, by ring⟩
  refine le_antisymm ?_ ?_
  · rw [katzourakisSawtooth_def]
    simpa only [Real.dist_eq] using Metric.infDist_le_dist_of_mem hm_mem
  · rw [katzourakisSawtooth_def, Metric.le_infDist evenIntSet_nonempty]
    rintro y ⟨n, rfl⟩
    rw [Real.dist_eq]
    rcases eq_or_ne n m with rfl | hne
    · exact le_rfl
    · have hsep : (2 : ℝ) ≤ |2 * (m : ℝ) - (2 * n : ℝ)| := by
        have h1 : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne.symm)
        have heq : |2 * (m : ℝ) - (2 * n : ℝ)| = 2 * |(m : ℝ) - (n : ℝ)| := by
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
          ring_nf
        linarith
      have htri : |2 * (m : ℝ) - (2 * n : ℝ)| ≤ |x - 2 * (m : ℝ)| + |x - (2 * n : ℝ)| := by
        calc |2 * (m : ℝ) - (2 * n : ℝ)|
            = |(2 * (m : ℝ) - x) + (x - (2 * n : ℝ))| := by ring_nf
          _ ≤ |2 * (m : ℝ) - x| + |x - (2 * n : ℝ)| := abs_add_le _ _
          _ = |x - 2 * (m : ℝ)| + |x - (2 * n : ℝ)| := by rw [abs_sub_comm]
      linarith

/-- The sawtooth function `Real.katzourakisSawtooth` is bounded above by `1`. -/
theorem katzourakisSawtooth_le_one (x : ℝ) : katzourakisSawtooth x ≤ 1 := by
  rw [katzourakisSawtooth_eq_abs_sub_round]
  linarith [abs_sub_round (x / 2), two_mul_abs_half_sub x (round (x / 2) : ℝ)]

/-- The sawtooth function `Real.katzourakisSawtooth` is even: `φ(-x) = φ(x)`. -/
@[simp, grind =]
theorem katzourakisSawtooth_neg (x : ℝ) : katzourakisSawtooth (-x) = katzourakisSawtooth x := by
  have himg : (fun y : ℝ ↦ -y) '' evenIntSet = evenIntSet := by
    ext y
    simp only [mem_image, mem_evenIntSet_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨-k, by push_cast; ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(2 * (-k) : ℝ), ⟨-k, by push_cast; ring⟩, by ring⟩
  simpa only [katzourakisSawtooth_def, himg] using
    Metric.infDist_image (isometry_neg (G := ℝ)) (x := x) (t := evenIntSet)

/-- The sawtooth function `Real.katzourakisSawtooth` is `2`-periodic. -/
theorem katzourakisSawtooth_periodic : Function.Periodic katzourakisSawtooth 2 := by
  intro x
  have himg : (fun y : ℝ ↦ y + 2) '' evenIntSet = evenIntSet := by
    ext y
    simp only [mem_image, mem_evenIntSet_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k + 1, by push_cast; ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(2 * (k - 1) : ℝ), ⟨k - 1, by push_cast; ring⟩, by ring⟩
  simpa only [katzourakisSawtooth_def, himg] using
    Metric.infDist_image (isometry_add_right (2 : ℝ)) (x := x) (t := evenIntSet)

/-- Adding an integer multiple of `2` leaves `Real.katzourakisSawtooth` unchanged. -/
@[simp, grind =]
theorem katzourakisSawtooth_add_two_mul_int (x : ℝ) (k : ℤ) :
    katzourakisSawtooth (x + 2 * (k : ℝ)) = katzourakisSawtooth x := by
  simpa only [mul_comm (2 : ℝ) (k : ℝ)] using katzourakisSawtooth_periodic.int_mul k x

/-- `Real.katzourakisSawtooth` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_katzourakisSawtooth : LipschitzWith 1 katzourakisSawtooth :=
  Metric.lipschitz_infDist_pt evenIntSet

/-- `|φ(x) - φ(y)| ≤ |x - y|` for all `x, y : ℝ`. -/
theorem abs_sub_katzourakisSawtooth_le (x y : ℝ) :
    |katzourakisSawtooth x - katzourakisSawtooth y| ≤ |x - y| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    lipschitzWith_katzourakisSawtooth.dist_le_mul x y

/-- `Real.katzourakisSawtooth` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_katzourakisSawtooth : Continuous katzourakisSawtooth :=
  Metric.continuous_infDist_pt evenIntSet

/-- `Real.katzourakisSawtooth` vanishes at even integers. -/
@[simp, grind =]
theorem katzourakisSawtooth_two_mul_int (k : ℤ) : katzourakisSawtooth (2 * (k : ℝ)) = 0 :=
  Metric.infDist_zero_of_mem ⟨k, by push_cast; ring⟩

/-- `Real.katzourakisSawtooth` takes the value `1` at odd integers. -/
@[simp, grind =]
theorem katzourakisSawtooth_two_mul_int_add_one (k : ℤ) :
    katzourakisSawtooth (2 * (k : ℝ) + 1) = 1 := by
  refine le_antisymm (katzourakisSawtooth_le_one _) ?_
  rw [katzourakisSawtooth_def, Metric.le_infDist evenIntSet_nonempty]
  rintro y ⟨m, rfl⟩
  rw [Real.dist_eq]
  have h1 : (1 : ℝ) ≤ |2 * ((k : ℝ) - (m : ℝ)) + 1| := by
    exact_mod_cast Int.one_le_abs (by omega : 2 * (k - m) + 1 ≠ 0)
  simpa only [show 2 * (k : ℝ) + 1 - (2 * m : ℝ) = 2 * ((k : ℝ) - (m : ℝ)) + 1 by
    ring] using h1

/-- Successive integers have sawtooth values differing by `±1`: `|φ(j + 1) - φ(j)| = 1`. -/
theorem abs_katzourakisSawtooth_int_succ_sub (j : ℤ) :
    |katzourakisSawtooth ((j : ℝ) + 1) - katzourakisSawtooth (j : ℝ)| = 1 := by
  rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : ((k + k : ℤ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [h2k, katzourakisSawtooth_two_mul_int, katzourakisSawtooth_two_mul_int_add_one]
    norm_num
  · have h2k1 : ((2 * k + 1 : ℤ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    have h2k2 : 2 * (k : ℝ) + 1 + 1 = 2 * ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [h2k1, h2k2, katzourakisSawtooth_two_mul_int, katzourakisSawtooth_two_mul_int_add_one]
    norm_num

/-- Successive natural numbers have sawtooth values differing by `±1`: `|φ(j + 1) - φ(j)| = 1`. -/
theorem abs_katzourakisSawtooth_nat_succ_sub (j : ℕ) :
    |katzourakisSawtooth ((j : ℝ) + 1) - katzourakisSawtooth (j : ℝ)| = 1 := by
  simpa only [Int.cast_natCast] using abs_katzourakisSawtooth_int_succ_sub (j : ℤ)

end Sawtooth

section Series

/-- The Katzourakis sawtooth series `Φ(x) = ∑_{k=0}^∞ b^{-kα} φ(b^k x)`. -/
@[expose] noncomputable def katzourakisSeries (α : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x)

/-- Definitional unfolding of `Real.katzourakisSeries`. -/
theorem katzourakisSeries_def (α : ℝ) (b : ℕ) (x : ℝ) :
    katzourakisSeries α b x =
      ∑' k : ℕ, (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x) := rfl

private lemma rpow_neg_natCast_mul_eq {α : ℝ} {b : ℕ} (k : ℕ) :
    (b : ℝ) ^ (-(k : ℝ) * α) = ((b : ℝ) ^ (-α)) ^ k := by
  rw [← Real.rpow_natCast ((b : ℝ) ^ (-α)) k, ← Real.rpow_mul (Nat.cast_nonneg b)]
  congr 1
  ring

private lemma summable_rpow_neg_mul {α : ℝ} {b : ℕ} (hα : 0 < α) (hb : 2 ≤ b) :
    Summable (fun k : ℕ ↦ (b : ℝ) ^ (-(k : ℝ) * α)) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  simpa only [rpow_neg_natCast_mul_eq] using summable_geometric_of_lt_one
    (Real.rpow_nonneg (Nat.cast_nonneg b) _)
    (Real.rpow_lt_one_of_one_lt_of_neg hb1 (neg_lt_zero.2 hα))

private lemma tsum_rpow_neg_mul {α : ℝ} {b : ℕ} (hα : 0 < α) (hb : 2 ≤ b) :
    ∑' k : ℕ, (b : ℝ) ^ (-(k : ℝ) * α) = (1 - (b : ℝ) ^ (-α))⁻¹ := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  simpa only [rpow_neg_natCast_mul_eq] using tsum_geometric_of_lt_one
    (Real.rpow_nonneg (Nat.cast_nonneg b) _)
    (Real.rpow_lt_one_of_one_lt_of_neg hb1 (neg_lt_zero.2 hα))

private lemma katzourakisTerm_nonneg (α : ℝ) (b : ℕ) (k : ℕ) (x : ℝ) :
    0 ≤ (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x) :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg b) _) (katzourakisSawtooth_nonneg _)

private lemma katzourakisTerm_le_rpow (α : ℝ) (b : ℕ) (k : ℕ) (x : ℝ) :
    (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x) ≤
      (b : ℝ) ^ (-(k : ℝ) * α) :=
  mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg b) _) (katzourakisSawtooth_le_one _)

/-- The defining series of `Real.katzourakisSeries` is summable whenever `0 < α` and `2 ≤ b`. -/
theorem summable_katzourakisSeries {α : ℝ} {b : ℕ} (hα : 0 < α) (hb : 2 ≤ b) (x : ℝ) :
    Summable (fun k : ℕ ↦ (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x)) :=
  (summable_rpow_neg_mul hα hb).of_nonneg_of_le
    (fun k ↦ katzourakisTerm_nonneg α b k x) (fun k ↦ katzourakisTerm_le_rpow α b k x)

/-- `Real.katzourakisSeries α b` is continuous on `ℝ` whenever `0 < α` and `2 ≤ b`. -/
@[continuity, fun_prop]
theorem continuous_katzourakisSeries {α : ℝ} {b : ℕ} (hα : 0 < α) (hb : 2 ≤ b) :
    Continuous (katzourakisSeries α b) := by
  rw [show katzourakisSeries α b = fun x ↦
      ∑' k : ℕ, (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x) from
    funext (katzourakisSeries_def α b)]
  refine continuous_tsum (fun _ ↦ continuous_const.mul
      (continuous_katzourakisSawtooth.comp (continuous_const.mul continuous_id)))
    (summable_rpow_neg_mul hα hb) (fun k x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (katzourakisTerm_nonneg α b k x)]
  exact katzourakisTerm_le_rpow α b k x

/-- `Real.katzourakisSeries α b` is even: `Φ(-x) = Φ(x)`. -/
@[simp, grind =]
theorem katzourakisSeries_neg (α : ℝ) (b : ℕ) (x : ℝ) :
    katzourakisSeries α b (-x) = katzourakisSeries α b x := by
  simp only [katzourakisSeries_def, mul_neg, katzourakisSawtooth_neg]

/-- `Real.katzourakisSeries α b` is `2`-periodic. -/
theorem katzourakisSeries_periodic (α : ℝ) (b : ℕ) :
    Function.Periodic (katzourakisSeries α b) 2 := by
  intro x
  simp only [katzourakisSeries_def]
  congr 1
  ext k
  have heq : (b : ℝ) ^ k * (x + 2) = (b : ℝ) ^ k * x + 2 * (((b ^ k : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [heq, katzourakisSawtooth_add_two_mul_int]

private lemma katzourakisSeries_add_two_mul_int (α : ℝ) (b : ℕ) (x : ℝ) (n : ℤ) :
    katzourakisSeries α b (x + 2 * (n : ℝ)) = katzourakisSeries α b x := by
  simpa only [mul_comm (2 : ℝ) (n : ℝ)] using (katzourakisSeries_periodic α b).int_mul n x

/-- `Real.katzourakisSeries α b` is everywhere nonnegative. -/
theorem katzourakisSeries_nonneg (α : ℝ) (b : ℕ) (x : ℝ) : 0 ≤ katzourakisSeries α b x := by
  rw [katzourakisSeries_def]
  exact tsum_nonneg fun k ↦ katzourakisTerm_nonneg α b k x

/-- Explicit uniform upper bound `|Φ(x)| ≤ (1 - b^{-α})⁻¹` when `0 < α` and `2 ≤ b`. -/
theorem abs_katzourakisSeries_le {α : ℝ} {b : ℕ} (hα : 0 < α) (hb : 2 ≤ b) (x : ℝ) :
    |katzourakisSeries α b x| ≤ (1 - (b : ℝ) ^ (-α))⁻¹ := by
  rw [abs_of_nonneg (katzourakisSeries_nonneg α b x), katzourakisSeries_def,
    ← tsum_rpow_neg_mul hα hb]
  exact (summable_katzourakisSeries hα hb x).tsum_le_tsum
    (fun k ↦ katzourakisTerm_le_rpow α b k x) (summable_rpow_neg_mul hα hb)

/-- Sawtooth folding identity: `Φ(φ(x)) = Φ(x)` for all `α`, `b`, and `x`. -/
@[simp, grind =]
theorem katzourakisSeries_comp_sawtooth (α : ℝ) (b : ℕ) (x : ℝ) :
    katzourakisSeries α b (katzourakisSawtooth x) = katzourakisSeries α b x := by
  simp only [katzourakisSeries_def]
  congr 1
  ext k
  congr 1
  let m : ℤ := round (x / 2)
  rw [katzourakisSawtooth_eq_abs_sub_round x]
  rcases le_total (2 * (m : ℝ)) x with hle | hlt
  · rw [abs_of_nonneg (sub_nonneg.2 hle)]
    have heq : (b : ℝ) ^ k * (x - 2 * (m : ℝ)) =
        (b : ℝ) ^ k * x + 2 * ((-((b ^ k : ℕ) : ℤ) * m : ℤ) : ℝ) := by
      push_cast
      ring
    rw [heq, katzourakisSawtooth_add_two_mul_int]
  · rw [abs_of_nonpos (sub_nonpos.2 hlt)]
    have heq : (b : ℝ) ^ k * -(x - 2 * (m : ℝ)) =
        -((b : ℝ) ^ k * x) + 2 * ((((b ^ k : ℕ) : ℤ) * m : ℤ) : ℝ) := by
      push_cast
      ring
    rw [heq, katzourakisSawtooth_add_two_mul_int, katzourakisSawtooth_neg]

end Series

section HolderAndOscillation

/-- Oscillation bound across an interval: if `|f x - f y| ≤ C * |x - y| ^ β` for all `y : ℝ`
with `0 ≤ β`, and `x₀ ≤ x ≤ x₁`, then `|f x₁ - f x₀| ≤ 2 * C * |x₁ - x₀| ^ β`. -/
theorem abs_sub_le_two_mul_of_mem_Icc {f : ℝ → ℝ} {x x₀ x₁ C β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ y : ℝ, |f x - f y| ≤ C * |x - y| ^ β) (hx₀ : x₀ ≤ x) (hx₁ : x ≤ x₁) :
    |f x₁ - f x₀| ≤ 2 * C * |x₁ - x₀| ^ β := by
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg (f x - f (x + 1))).trans (h (x + 1))
    simpa only [sub_add_cancel_left, abs_neg, abs_one, Real.one_rpow, mul_one] using h1
  have h1 : |x₁ - x| ≤ |x₁ - x₀| := by
    rw [abs_of_nonneg (sub_nonneg.2 hx₁), abs_of_nonneg (sub_nonneg.2 (hx₀.trans hx₁))]
    linarith
  have h2 : |x - x₀| ≤ |x₁ - x₀| := by
    rw [abs_of_nonneg (sub_nonneg.2 hx₀), abs_of_nonneg (sub_nonneg.2 (hx₀.trans hx₁))]
    linarith
  have hp1 : |x₁ - x| ^ β ≤ |x₁ - x₀| ^ β := Real.rpow_le_rpow (abs_nonneg _) h1 hβ
  have hp2 : |x - x₀| ^ β ≤ |x₁ - x₀| ^ β := Real.rpow_le_rpow (abs_nonneg _) h2 hβ
  calc |f x₁ - f x₀|
      = |(f x₁ - f x) + (f x - f x₀)| := by ring_nf
    _ ≤ |f x₁ - f x| + |f x - f x₀| := abs_add_le _ _
    _ = |f x - f x₁| + |f x - f x₀| := by rw [abs_sub_comm]
    _ ≤ C * |x - x₁| ^ β + C * |x - x₀| ^ β := add_le_add (h x₁) (h x₀)
    _ = C * |x₁ - x| ^ β + C * |x - x₀| ^ β := by rw [abs_sub_comm x x₁]
    _ ≤ C * |x₁ - x₀| ^ β + C * |x₁ - x₀| ^ β := by gcongr
    _ = 2 * C * |x₁ - x₀| ^ β := by ring

private lemma katzourakisHolderConst_pos {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 2 ≤ b) :
    0 < (b : ℝ) ^ (1 - α) / (1 - (b : ℝ) ^ (-(1 - α))) +
      (b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α)) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  have hr1_pos : 0 < 1 - (b : ℝ) ^ (-(1 - α)) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hb1 (neg_lt_zero.2 h1a))
  have hr2_pos : 0 < 1 - (b : ℝ) ^ (-α) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hb1 (neg_lt_zero.2 hα0))
  positivity

private lemma katzourakisSeries_holder_head {α : ℝ} {b : ℕ} (hα1 : α < 1) (hb : 2 ≤ b)
    {x y : ℝ} (hne : x ≠ y) {m : ℕ} (hbm_ge : |x - y| ≤ (b : ℝ) ^ (-(m : ℝ) + 1)) :
    ∑ k ∈ Finset.range (m + 1),
      |(b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x) -
        (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * y)| ≤
      ((b : ℝ) ^ (1 - α) / (1 - (b : ℝ) ^ (-(1 - α)))) * |x - y| ^ α := by
  have hb_pos : 0 < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  set d : ℝ := |x - y|
  have hd_pos : 0 < d := abs_pos.2 (sub_ne_zero.2 hne)
  let r : ℝ := (b : ℝ) ^ (-(1 - α))
  have hr0 : 0 ≤ r := Real.rpow_nonneg hb_pos.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (neg_lt_zero.2 h1a)
  let term : ℕ → ℝ := fun k ↦
    (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x) -
      (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * y)
  have hterm_le : ∀ k ∈ Finset.range (m + 1),
      |term k| ≤ (b : ℝ) ^ ((m : ℝ) * (1 - α)) * d * r ^ (m - k) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    dsimp [term]
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hb_pos.le _)]
    have hsub : |katzourakisSawtooth ((b : ℝ) ^ k * x) - katzourakisSawtooth ((b : ℝ) ^ k * y)| ≤
        (b : ℝ) ^ k * d :=
      (abs_sub_katzourakisSawtooth_le _ _).trans_eq
        (by rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hb_pos.le k)])
    have hexp : (b : ℝ) ^ (-(k : ℝ) * α) * (b : ℝ) ^ k =
        (b : ℝ) ^ ((m : ℝ) * (1 - α)) * r ^ (m - k) := by
      dsimp [r]
      rw [← Real.rpow_natCast (b : ℝ) k, ← Real.rpow_add hb_pos,
        ← Real.rpow_natCast ((b : ℝ) ^ (-(1 - α))) (m - k), ← Real.rpow_mul hb_pos.le,
        ← Real.rpow_add hb_pos]
      congr 1; rw [Nat.cast_sub hkm]; ring
    calc (b : ℝ) ^ (-(k : ℝ) * α) *
          |katzourakisSawtooth ((b : ℝ) ^ k * x) - katzourakisSawtooth ((b : ℝ) ^ k * y)|
        ≤ (b : ℝ) ^ (-(k : ℝ) * α) * ((b : ℝ) ^ k * d) :=
          mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hb_pos.le _)
      _ = ((b : ℝ) ^ (-(k : ℝ) * α) * (b : ℝ) ^ k) * d := by ring
      _ = (b : ℝ) ^ ((m : ℝ) * (1 - α)) * d * r ^ (m - k) := by rw [hexp]; ring
  have hreflect : ∑ k ∈ Finset.range (m + 1), r ^ (m - k) ≤ (1 - r)⁻¹ := by
    have h1 : ∑ k ∈ Finset.range (m + 1), r ^ (m - k) = ∑ j ∈ Finset.range (m + 1), r ^ j := by
      simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (fun j ↦ r ^ j) (m + 1)
    rw [h1, ← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range (m + 1))
      (fun j _ ↦ pow_nonneg hr0 j)
  have hd_pow : (b : ℝ) ^ ((m : ℝ) * (1 - α)) * d ^ (1 - α) ≤ (b : ℝ) ^ (1 - α) := by
    have h1 : d ^ (1 - α) ≤ (b : ℝ) ^ ((-(m : ℝ) + 1) * (1 - α)) := by
      rw [Real.rpow_mul hb_pos.le]
      exact Real.rpow_le_rpow hd_pos.le hbm_ge h1a.le
    calc (b : ℝ) ^ ((m : ℝ) * (1 - α)) * d ^ (1 - α)
        ≤ (b : ℝ) ^ ((m : ℝ) * (1 - α)) * (b : ℝ) ^ ((-(m : ℝ) + 1) * (1 - α)) := by gcongr
      _ = (b : ℝ) ^ (1 - α) := by rw [← Real.rpow_add hb_pos]; congr 1; ring
  have hd_split : d = d ^ (1 - α) * d ^ α := by rw [← Real.rpow_add hd_pos]; simp
  change ∑ k ∈ Finset.range (m + 1), |term k| ≤ _
  calc ∑ k ∈ Finset.range (m + 1), |term k|
      ≤ ∑ k ∈ Finset.range (m + 1), (b : ℝ) ^ ((m : ℝ) * (1 - α)) * d * r ^ (m - k) :=
        Finset.sum_le_sum hterm_le
    _ = (b : ℝ) ^ ((m : ℝ) * (1 - α)) * d * ∑ k ∈ Finset.range (m + 1), r ^ (m - k) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (b : ℝ) ^ ((m : ℝ) * (1 - α)) * d * (1 - r)⁻¹ := by gcongr
    _ = ((b : ℝ) ^ ((m : ℝ) * (1 - α)) * d ^ (1 - α)) * (1 - r)⁻¹ * d ^ α := by
        conv_lhs => rw [hd_split]
        ring
    _ ≤ (b : ℝ) ^ (1 - α) * (1 - r)⁻¹ * d ^ α := by gcongr
    _ = ((b : ℝ) ^ (1 - α) / (1 - (b : ℝ) ^ (-(1 - α)))) * d ^ α := by
        simp only [r, div_eq_mul_inv]

private lemma katzourakisSeries_holder_tail {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hb : 2 ≤ b)
    (x y : ℝ) (m : ℕ) (hbm_lt : (b : ℝ) ^ (-(m : ℝ)) < |x - y|) :
    ∑' k : ℕ,
      |(b : ℝ) ^ (-((k + (m + 1) : ℕ) : ℝ) * α) *
          katzourakisSawtooth ((b : ℝ) ^ (k + (m + 1)) * x) -
        (b : ℝ) ^ (-((k + (m + 1) : ℕ) : ℝ) * α) *
          katzourakisSawtooth ((b : ℝ) ^ (k + (m + 1)) * y)| ≤
      ((b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * |x - y| ^ α := by
  have hb_pos : 0 < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  let s : ℝ := (b : ℝ) ^ (-α)
  have hs0 : 0 ≤ s := Real.rpow_nonneg hb_pos.le _
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (neg_lt_zero.2 hα0)
  let term : ℕ → ℝ := fun k ↦
    (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x) -
      (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * y)
  have hsum_tail : Summable (fun k : ℕ ↦ |term (k + (m + 1))|) :=
    (summable_nat_add_iff (m + 1)).2
      ((summable_katzourakisSeries hα0 hb x).sub (summable_katzourakisSeries hα0 hb y)).abs
  have hterm_le : ∀ k : ℕ, |term (k + (m + 1))| ≤ (b : ℝ) ^ (-(m : ℝ) * α) * s * s ^ k := by
    intro k
    have hphi_sub : |katzourakisSawtooth ((b : ℝ) ^ (k + (m + 1)) * x) -
        katzourakisSawtooth ((b : ℝ) ^ (k + (m + 1)) * y)| ≤ 1 := by
      rw [abs_le]
      constructor <;>
        linarith [katzourakisSawtooth_nonneg ((b : ℝ) ^ (k + (m + 1)) * x),
          katzourakisSawtooth_le_one ((b : ℝ) ^ (k + (m + 1)) * x),
          katzourakisSawtooth_nonneg ((b : ℝ) ^ (k + (m + 1)) * y),
          katzourakisSawtooth_le_one ((b : ℝ) ^ (k + (m + 1)) * y)]
    have heq : (b : ℝ) ^ (-((k + (m + 1) : ℕ) : ℝ) * α) =
        (b : ℝ) ^ (-(m : ℝ) * α) * s * s ^ k := by
      dsimp [s]
      rw [← Real.rpow_natCast ((b : ℝ) ^ (-α)) k, ← Real.rpow_mul hb_pos.le,
        ← Real.rpow_add hb_pos, ← Real.rpow_add hb_pos]
      congr 1
      push_cast
      ring
    dsimp [term]
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hb_pos.le _)]
    calc (b : ℝ) ^ (-((k + (m + 1) : ℕ) : ℝ) * α) *
          |katzourakisSawtooth ((b : ℝ) ^ (k + (m + 1)) * x) -
            katzourakisSawtooth ((b : ℝ) ^ (k + (m + 1)) * y)|
        ≤ (b : ℝ) ^ (-((k + (m + 1) : ℕ) : ℝ) * α) * 1 := by gcongr
      _ = (b : ℝ) ^ (-(m : ℝ) * α) * s * s ^ k := by rw [mul_one, heq]
  have hbm_alpha : (b : ℝ) ^ (-(m : ℝ) * α) ≤ |x - y| ^ α := by
    rw [Real.rpow_mul hb_pos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hb_pos.le _) hbm_lt.le hα0.le
  change ∑' k : ℕ, |term (k + (m + 1))| ≤ _
  calc ∑' k : ℕ, |term (k + (m + 1))|
      ≤ ∑' k : ℕ, (b : ℝ) ^ (-(m : ℝ) * α) * s * s ^ k :=
        hsum_tail.tsum_le_tsum hterm_le ((summable_geometric_of_lt_one hs0 hs1).mul_left _)
    _ = (b : ℝ) ^ (-(m : ℝ) * α) * s * (1 - s)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hs0 hs1]
    _ ≤ |x - y| ^ α * s * (1 - s)⁻¹ := by gcongr
    _ = ((b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * |x - y| ^ α := by
        simp only [s, div_eq_mul_inv]
        ring

private lemma katzourakisSeries_holder_on_unit {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 2 ≤ b) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |katzourakisSeries α b x - katzourakisSeries α b y| ≤
      ((b : ℝ) ^ (1 - α) / (1 - (b : ℝ) ^ (-(1 - α))) +
        (b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * |x - y| ^ α := by
  have hb_pos : 0 < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  rcases eq_or_ne x y with rfl | hne
  · simp [Real.zero_rpow hα0.ne']
  set d : ℝ := |x - y|
  have hd_pos : 0 < d := abs_pos.2 (sub_ne_zero.2 hne)
  have hd_le_one : d ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hex : ∃ k : ℕ, ((b : ℝ) ^ k)⁻¹ < d := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt d⁻¹ hb1
    exact ⟨k, (inv_lt_comm₀ hd_pos (pow_pos hb_pos k)).1 hk⟩
  obtain ⟨m, hm_lt, hm_ge⟩ : ∃ m : ℕ, ((b : ℝ) ^ m)⁻¹ < d ∧ d ≤ ((b : ℝ) ^ (m - 1))⁻¹ := by
    classical
    have hfind_lt : ((b : ℝ) ^ Nat.find hex)⁻¹ < d := Nat.find_spec hex
    have hfind_ne : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, pow_zero, inv_one] at hfind_lt
      linarith
    refine ⟨Nat.find hex, hfind_lt, ?_⟩
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) hlt
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero, inv_one] at hm_lt
    linarith
  have hbm_lt : (b : ℝ) ^ (-(m : ℝ)) < d := by
    simpa only [Real.rpow_neg hb_pos.le, Real.rpow_natCast] using hm_lt
  have hbm_ge : d ≤ (b : ℝ) ^ (-(m : ℝ) + 1) := by
    have heq : ((b : ℝ) ^ (m - 1))⁻¹ = (b : ℝ) ^ (-(m : ℝ) + 1) := by
      rw [← Real.rpow_natCast (b : ℝ) (m - 1), ← Real.rpow_neg hb_pos.le]
      congr 1
      rw [Nat.cast_sub hm_pos, Nat.cast_one]
      ring
    exact heq ▸ hm_ge
  let term : ℕ → ℝ := fun k ↦
    (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x) -
      (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * y)
  have hsum_x := summable_katzourakisSeries hα0 hb x
  have hsum_y := summable_katzourakisSeries hα0 hb y
  have hsum_abs : Summable (fun k : ℕ ↦ |term k|) := (hsum_x.sub hsum_y).abs
  have hsum_norm : Summable (fun k : ℕ ↦ ‖term k‖) := by
    simpa only [Real.norm_eq_abs] using hsum_abs
  have hnorm_tsum : |∑' k : ℕ, term k| ≤ ∑' k : ℕ, |term k| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
  have hhead := katzourakisSeries_holder_head hα1 hb hne hbm_ge
  have htail := katzourakisSeries_holder_tail hα0 hb x y m hbm_lt
  calc |katzourakisSeries α b x - katzourakisSeries α b y|
      = |∑' k : ℕ, term k| := by
          rw [katzourakisSeries_def, katzourakisSeries_def, ← hsum_x.tsum_sub hsum_y]
    _ ≤ ∑' k : ℕ, |term k| := hnorm_tsum
    _ = (∑ k ∈ Finset.range (m + 1), |term k|) + ∑' k : ℕ, |term (k + (m + 1))| :=
          (hsum_abs.sum_add_tsum_nat_add (m + 1)).symm
    _ ≤ ((b : ℝ) ^ (1 - α) / (1 - (b : ℝ) ^ (-(1 - α)))) * d ^ α +
          ((b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * d ^ α := by
          dsimp only [term, d]
          exact add_le_add hhead htail
    _ = ((b : ℝ) ^ (1 - α) / (1 - (b : ℝ) ^ (-(1 - α))) +
          (b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * d ^ α := by ring

/-- Global `α`-Hölder continuity of `Real.katzourakisSeries α b` with explicit constant
`C_α = b^{1-α} / (1 - b^{-(1-α)}) + b^{-α} / (1 - b^{-α})` for `0 < α < 1` and `2 ≤ b`. -/
theorem katzourakisSeries_holder {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 2 ≤ b)
    (x y : ℝ) :
    |katzourakisSeries α b x - katzourakisSeries α b y| ≤
      ((b : ℝ) ^ (1 - α) / (1 - (b : ℝ) ^ (-(1 - α))) +
        (b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))) * |x - y| ^ α := by
  have hC_nonneg := (katzourakisHolderConst_pos hα0 hα1 hb).le
  have hunit := katzourakisSeries_holder_on_unit hα0 hα1 hb
    ⟨katzourakisSawtooth_nonneg x, katzourakisSawtooth_le_one x⟩
    ⟨katzourakisSawtooth_nonneg y, katzourakisSawtooth_le_one y⟩
  rw [katzourakisSeries_comp_sawtooth, katzourakisSeries_comp_sawtooth] at hunit
  exact hunit.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_katzourakisSawtooth_le x y) hα0.le) hC_nonneg)

/-- Bundled `HolderWith` form of `Real.katzourakisSeries_holder`. -/
theorem holderWith_katzourakisSeries {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hb : 2 ≤ b) :
    HolderWith
      (((b : ℝ) ^ (1 - α) / (1 - (b : ℝ) ^ (-(1 - α))) +
        (b : ℝ) ^ (-α) / (1 - (b : ℝ) ^ (-α))).toNNReal)
      α.toNNReal (katzourakisSeries α b) := by
  rw [← holderOnWith_univ]
  refine HolderOnWith.of_dist_le fun x _ y _ ↦ ?_
  have hC_nonneg := (katzourakisHolderConst_pos hα0 hα1 hb).le
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hC_nonneg, Real.coe_toNNReal _ hα0.le]
  exact katzourakisSeries_holder hα0 hα1 hb x y

/-- Existence of a positive `α`-Hölder constant for `Real.katzourakisSeries α b` when
`0 < α < 1` and `2 ≤ b`. -/
theorem exists_katzourakisSeries_holder {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 2 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, |katzourakisSeries α b x - katzourakisSeries α b y| ≤
      C * |x - y| ^ α :=
  ⟨_, katzourakisHolderConst_pos hα0 hα1 hb, katzourakisSeries_holder hα0 hα1 hb⟩

private lemma katzourakisSeries_dyadic_head_le {α : ℝ} {b : ℕ} (hα1 : α < 1) (hb : 2 ≤ b)
    (m j : ℕ) :
    |∑ k ∈ Finset.range m,
      ((b : ℝ) ^ (-(k : ℝ) * α) *
          katzourakisSawtooth ((b : ℝ) ^ k * ((b : ℝ) ^ (-(m : ℤ)) * ((j : ℝ) + 1))) -
        (b : ℝ) ^ (-(k : ℝ) * α) *
          katzourakisSawtooth ((b : ℝ) ^ k * ((b : ℝ) ^ (-(m : ℤ)) * (j : ℝ))))| ≤
      (1 / ((b : ℝ) ^ (1 - α) - 1)) * (b : ℝ) ^ (-α * (m : ℝ)) := by
  have hb_pos : 0 < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have h1a : 0 < 1 - α := sub_pos.2 hα1
  have hq_ne : (b : ℝ) ^ (1 - α) ≠ 1 := (Real.one_lt_rpow hb1 h1a).ne'
  have hq1_pos : 0 < (b : ℝ) ^ (1 - α) - 1 := sub_pos.2 (Real.one_lt_rpow hb1 h1a)
  let x₁ : ℝ := (b : ℝ) ^ (-(m : ℤ)) * ((j : ℝ) + 1)
  let x₀ : ℝ := (b : ℝ) ^ (-(m : ℤ)) * (j : ℝ)
  have hterm_le : ∀ k ∈ Finset.range m,
      |(b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x₁) -
        (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x₀)| ≤
        (b : ℝ) ^ (-(m : ℝ)) * ((b : ℝ) ^ (1 - α)) ^ k := by
    intro k _
    have hx_diff : |(b : ℝ) ^ k * x₁ - (b : ℝ) ^ k * x₀| = (b : ℝ) ^ ((k : ℝ) - (m : ℝ)) := by
      have hdiff : (b : ℝ) ^ k * x₁ - (b : ℝ) ^ k * x₀ = (b : ℝ) ^ k * (b : ℝ) ^ (-(m : ℤ)) := by
        dsimp [x₁, x₀]
        ring
      rw [hdiff, abs_of_nonneg (mul_nonneg (pow_nonneg hb_pos.le k) (zpow_nonneg hb_pos.le _)),
        ← Real.rpow_natCast (b : ℝ) k, ← Real.rpow_intCast (b : ℝ) (-(m : ℤ)),
        ← Real.rpow_add hb_pos]
      congr 1
      push_cast
      ring
    have hhexp : (b : ℝ) ^ (-(k : ℝ) * α) * (b : ℝ) ^ ((k : ℝ) - (m : ℝ)) =
        (b : ℝ) ^ (-(m : ℝ)) * ((b : ℝ) ^ (1 - α)) ^ k := by
      rw [← Real.rpow_natCast ((b : ℝ) ^ (1 - α)) k, ← Real.rpow_mul hb_pos.le,
        ← Real.rpow_add hb_pos, ← Real.rpow_add hb_pos]
      congr 1
      ring
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hb_pos.le _)]
    calc (b : ℝ) ^ (-(k : ℝ) * α) *
          |katzourakisSawtooth ((b : ℝ) ^ k * x₁) - katzourakisSawtooth ((b : ℝ) ^ k * x₀)|
        ≤ (b : ℝ) ^ (-(k : ℝ) * α) * |(b : ℝ) ^ k * x₁ - (b : ℝ) ^ k * x₀| :=
          mul_le_mul_of_nonneg_left (abs_sub_katzourakisSawtooth_le _ _)
            (Real.rpow_nonneg hb_pos.le _)
      _ = (b : ℝ) ^ (-(m : ℝ)) * ((b : ℝ) ^ (1 - α)) ^ k := by rw [hx_diff, hhexp]
  have hgeom : ∑ k ∈ Finset.range m, (b : ℝ) ^ (-(m : ℝ)) * ((b : ℝ) ^ (1 - α)) ^ k =
      (b : ℝ) ^ (-α * (m : ℝ)) * (1 - (b : ℝ) ^ (-(m : ℝ) * (1 - α))) /
        ((b : ℝ) ^ (1 - α) - 1) := by
    rw [← Finset.mul_sum, geom_sum_eq hq_ne m,
      ← Real.rpow_natCast ((b : ℝ) ^ (1 - α)) m, ← Real.rpow_mul hb_pos.le]
    have hsplit : (b : ℝ) ^ (-(m : ℝ)) * ((b : ℝ) ^ ((1 - α) * (m : ℝ)) - 1) =
        (b : ℝ) ^ (-α * (m : ℝ)) * (1 - (b : ℝ) ^ (-(m : ℝ) * (1 - α))) := by
      have ha : (b : ℝ) ^ (-(m : ℝ)) * (b : ℝ) ^ ((1 - α) * (m : ℝ)) =
          (b : ℝ) ^ (-α * (m : ℝ)) := by rw [← Real.rpow_add hb_pos]; congr 1; ring
      have hb' : (b : ℝ) ^ (-(m : ℝ)) =
          (b : ℝ) ^ (-α * (m : ℝ)) * (b : ℝ) ^ (-(m : ℝ) * (1 - α)) := by
        rw [← Real.rpow_add hb_pos]; congr 1; ring
      rw [mul_sub, mul_one, ha, mul_sub, mul_one, ← hb']
    rw [mul_div_assoc', hsplit]
  have hnum_le : 1 - (b : ℝ) ^ (-(m : ℝ) * (1 - α)) ≤ 1 := by
    linarith [Real.rpow_pos_of_pos hb_pos (-(m : ℝ) * (1 - α))]
  calc |∑ k ∈ Finset.range m,
        ((b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x₁) -
          (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x₀))|
      ≤ ∑ k ∈ Finset.range m, (b : ℝ) ^ (-(m : ℝ)) * ((b : ℝ) ^ (1 - α)) ^ k :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
    _ = (b : ℝ) ^ (-α * (m : ℝ)) * (1 - (b : ℝ) ^ (-(m : ℝ) * (1 - α))) /
          ((b : ℝ) ^ (1 - α) - 1) := hgeom
    _ ≤ (b : ℝ) ^ (-α * (m : ℝ)) * 1 / ((b : ℝ) ^ (1 - α) - 1) := by gcongr
    _ = (1 / ((b : ℝ) ^ (1 - α) - 1)) * (b : ℝ) ^ (-α * (m : ℝ)) := by ring

/-- Dyadic-step lower bound on `Real.katzourakisSeries`: for `0 < α < 1`, even positive `b`,
and `m j : ℕ`, `|Φ(b^{-m}(j+1)) - Φ(b^{-m}j)| ≥ (1 - 1 / (b^{1-α} - 1)) * b^{-α m}`. -/
theorem katzourakisSeries_dyadic_sub_ge {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : Even b) (hbpos : 0 < b) (m j : ℕ) :
    (1 - 1 / ((b : ℝ) ^ (1 - α) - 1)) * (b : ℝ) ^ (-α * (m : ℝ)) ≤
      |katzourakisSeries α b ((b : ℝ) ^ (-(m : ℤ)) * ((j : ℝ) + 1)) -
        katzourakisSeries α b ((b : ℝ) ^ (-(m : ℤ)) * (j : ℝ))| := by
  have hb2 : 2 ≤ b := by obtain ⟨t, rfl⟩ := hb; omega
  have hb_pos : 0 < (b : ℝ) := Nat.cast_pos.2 hbpos
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  let x₁ : ℝ := (b : ℝ) ^ (-(m : ℤ)) * ((j : ℝ) + 1)
  let x₀ : ℝ := (b : ℝ) ^ (-(m : ℤ)) * (j : ℝ)
  let u : ℕ → ℝ := fun k ↦
    (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x₁) -
      (b : ℝ) ^ (-(k : ℝ) * α) * katzourakisSawtooth ((b : ℝ) ^ k * x₀)
  have hsum₁ := summable_katzourakisSeries hα0 hb2 x₁
  have hsum₀ := summable_katzourakisSeries hα0 hb2 x₀
  have htail_zero : ∀ k : ℕ, k ∉ Finset.range (m + 1) → u k = 0 := by
    intro k hk
    have hmk : m < k := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk
    obtain ⟨t, ht⟩ := hb.pow_of_ne_zero (by omega : k - m ≠ 0)
    have hpow_mul : (b : ℝ) ^ k * (b : ℝ) ^ (-(m : ℤ)) = (b : ℝ) ^ (k - m) := by
      rw [← zpow_natCast (b : ℝ) k, ← zpow_add₀ hb_ne,
        show (k : ℤ) + -(m : ℤ) = ((k - m : ℕ) : ℤ) by omega, zpow_natCast]
    have harg : (b : ℝ) ^ k * x₁ = (b : ℝ) ^ k * x₀ + 2 * (t : ℝ) := by
      dsimp [x₁, x₀]
      calc (b : ℝ) ^ k * ((b : ℝ) ^ (-(m : ℤ)) * ((j : ℝ) + 1))
          = ((b : ℝ) ^ k * (b : ℝ) ^ (-(m : ℤ))) * ((j : ℝ) + 1) := by ring
        _ = (b : ℝ) ^ (k - m) * (j : ℝ) + ((b ^ (k - m) : ℕ) : ℝ) := by
            rw [hpow_mul]; push_cast; ring
        _ = ((b : ℝ) ^ k * (b : ℝ) ^ (-(m : ℤ))) * (j : ℝ) + 2 * ((t : ℤ) : ℝ) := by
            rw [hpow_mul, ht]; push_cast; ring
        _ = (b : ℝ) ^ k * x₀ + 2 * ((t : ℤ) : ℝ) := by dsimp [x₀]; ring
    dsimp [u]
    rw [harg, show 2 * (t : ℝ) = 2 * ((t : ℤ) : ℝ) by norm_cast,
      katzourakisSawtooth_add_two_mul_int, sub_self]
  have hum_abs : |u m| = (b : ℝ) ^ (-α * (m : ℝ)) := by
    have hpow_cancel : (b : ℝ) ^ m * (b : ℝ) ^ (-(m : ℤ)) = 1 := by
      rw [← zpow_natCast (b : ℝ) m, ← zpow_add₀ hb_ne, add_neg_cancel, zpow_zero]
    have h1 : (b : ℝ) ^ m * x₁ = (j : ℝ) + 1 := by
      dsimp [x₁]; rw [← mul_assoc, hpow_cancel, one_mul]
    have h0 : (b : ℝ) ^ m * x₀ = (j : ℝ) := by
      dsimp [x₀]; rw [← mul_assoc, hpow_cancel, one_mul]
    dsimp [u]
    rw [h1, h0, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hb_pos.le _),
      abs_katzourakisSawtooth_nat_succ_sub, mul_one, mul_comm (-(m : ℝ)) α, neg_mul]
    ring_nf
  have hrev : |u m| - |∑ k ∈ Finset.range m, u k| ≤
      |katzourakisSeries α b x₁ - katzourakisSeries α b x₀| := by
    rw [katzourakisSeries_def, katzourakisSeries_def, ← hsum₁.tsum_sub hsum₀,
      tsum_eq_sum htail_zero, Finset.sum_range_succ, add_comm]
    have htri : |u m| ≤ |u m + ∑ k ∈ Finset.range m, u k| + |∑ k ∈ Finset.range m, u k| := by
      calc |u m| = |(u m + ∑ k ∈ Finset.range m, u k) - ∑ k ∈ Finset.range m, u k| := by ring_nf
        _ ≤ |u m + ∑ k ∈ Finset.range m, u k| + |∑ k ∈ Finset.range m, u k| := abs_sub _ _
    linarith
  linarith [katzourakisSeries_dyadic_head_le hα1 hb2 m j]

/-- Non-improvability of the Hölder exponent `α` for `Real.katzourakisSeries α b`:
for `0 < α < 1`, even positive `b`, `2 < b^{1-α}`, `α < β`, and every `x : ℝ`,
the `β`-difference quotient has `limsup` equal to `⊤` along `𝓝[≠] x`. -/
theorem limsup_katzourakisSeries_eq_top {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : Even b) (hbpos : 0 < b) (hbpow : 2 < (b : ℝ) ^ (1 - α)) {β : ℝ} (hβ : α < β)
    (x : ℝ) :
    Filter.limsup
      (fun y ↦ ENNReal.ofReal (|katzourakisSeries α b x - katzourakisSeries α b y| /
        |x - y| ^ β))
      (𝓝[≠] x) = ⊤ := by
  by_contra hne
  obtain ⟨C₀, hC₀⟩ := limsup_ofReal_lt_top_iff.1 (lt_top_iff_ne_top.2 hne)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC₀
  obtain ⟨δ, hδ, hlocal⟩ := hC₀
  have hb2 : 2 ≤ b := by obtain ⟨t, rfl⟩ := hb; omega
  have hb_pos : 0 < (b : ℝ) := Nat.cast_pos.2 hbpos
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hβ_pos : 0 < β := hα0.trans hβ
  let B : ℝ := (1 - (b : ℝ) ^ (-α))⁻¹
  let C : ℝ := max (max C₀ (2 * B / δ ^ β)) 1
  have hglobal : ∀ y : ℝ, |katzourakisSeries α b x - katzourakisSeries α b y| ≤
      C * |x - y| ^ β := by
    intro y
    rcases eq_or_ne y x with rfl | hyx
    · simp [Real.zero_rpow hβ_pos.ne']
    · rcases lt_or_ge (dist y x) δ with hdist | hdist
      · have hpow_pos : 0 < |x - y| ^ β :=
          Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hyx.symm)) β
        exact ((div_le_iff₀ hpow_pos).1 (hlocal hdist hyx)).trans
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hpow_pos.le)
      · have hpow_ge : δ ^ β ≤ |x - y| ^ β :=
          Real.rpow_le_rpow hδ.le (by simpa only [Real.dist_eq, abs_sub_comm] using hdist) hβ_pos.le
        have hB_nonneg : 0 ≤ B :=
          (abs_nonneg (katzourakisSeries α b x)).trans (abs_katzourakisSeries_le hα0 hb2 x)
        calc |katzourakisSeries α b x - katzourakisSeries α b y|
            ≤ |katzourakisSeries α b x| + |katzourakisSeries α b y| := abs_sub _ _
          _ ≤ B + B :=
              add_le_add (abs_katzourakisSeries_le hα0 hb2 x) (abs_katzourakisSeries_le hα0 hb2 y)
          _ = (2 * B / δ ^ β) * δ ^ β := by
              rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ β).ne']; ring
          _ ≤ C * |x - y| ^ β :=
              mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) hpow_ge
                (Real.rpow_nonneg hδ.le β) (by positivity)
  let k : ℤ := ⌈-x / 2⌉
  let x' : ℝ := x + 2 * (k : ℝ)
  have hx'_nonneg : 0 ≤ x' := by dsimp [x']; linarith [Int.le_ceil (-x / 2)]
  have hglobal' : ∀ y : ℝ, |katzourakisSeries α b x' - katzourakisSeries α b y| ≤
      C * |x' - y| ^ β := by
    intro y
    have hy_per : katzourakisSeries α b y = katzourakisSeries α b (y - 2 * (k : ℝ)) := by
      simpa [sub_eq_add_neg] using (katzourakisSeries_add_two_mul_int α b y (-k)).symm
    rw [katzourakisSeries_add_two_mul_int α b x k, hy_per]
    simpa only [show x - (y - 2 * (k : ℝ)) = x' - y by dsimp [x']; ring] using
      hglobal (y - 2 * (k : ℝ))
  have hM_pos : 0 < 1 - 1 / ((b : ℝ) ^ (1 - α) - 1) := by
    have hdiv : 1 / ((b : ℝ) ^ (1 - α) - 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((2 * C) / (1 - 1 / ((b : ℝ) ^ (1 - α) - 1)))
    (Real.one_lt_rpow hb1 (sub_pos.2 hβ))
  let j : ℕ := ⌊(b : ℝ) ^ m * x'⌋₊
  let x₀ : ℝ := (b : ℝ) ^ (-(m : ℤ)) * (j : ℝ)
  let x₁ : ℝ := (b : ℝ) ^ (-(m : ℤ)) * ((j : ℝ) + 1)
  have hbm_pos : 0 < (b : ℝ) ^ m := pow_pos hb_pos m
  have hx₀_le : x₀ ≤ x' := by
    dsimp [x₀]; rw [zpow_neg, zpow_natCast]
    exact (inv_mul_le_iff₀ hbm_pos).2 (Nat.floor_le (mul_nonneg hbm_pos.le hx'_nonneg))
  have hx₁_ge : x' ≤ x₁ := by
    dsimp [x₁]; rw [zpow_neg, zpow_natCast]
    exact (le_inv_mul_iff₀ hbm_pos).2 (Nat.lt_floor_add_one _).le
  have hupper : |katzourakisSeries α b x₁ - katzourakisSeries α b x₀| ≤
      2 * C * (b : ℝ) ^ (-β * (m : ℝ)) := by
    have hdiff : |x₁ - x₀| = (b : ℝ) ^ (-(m : ℝ)) := by
      dsimp [x₁, x₀]
      rw [← mul_sub, add_sub_cancel_left, mul_one, abs_of_nonneg (zpow_nonneg hb_pos.le _),
        Real.rpow_neg hb_pos.le, Real.rpow_natCast, zpow_neg, zpow_natCast]
    have hpow : ((b : ℝ) ^ (-(m : ℝ))) ^ β = (b : ℝ) ^ (-β * (m : ℝ)) := by
      rw [← Real.rpow_mul hb_pos.le]; ring_nf
    simpa only [hdiff, hpow] using abs_sub_le_two_mul_of_mem_Icc hβ_pos.le hglobal' hx₀_le hx₁_ge
  have hcomb : (1 - 1 / ((b : ℝ) ^ (1 - α) - 1)) * (b : ℝ) ^ (-α * (m : ℝ)) ≤
      2 * C * (b : ℝ) ^ (-β * (m : ℝ)) :=
    (katzourakisSeries_dyadic_sub_ge hα0 hα1 hb hbpos m j).trans hupper
  have hmul : (1 - 1 / ((b : ℝ) ^ (1 - α) - 1)) * ((b : ℝ) ^ (β - α)) ^ m ≤ 2 * C := by
    have h1 : (b : ℝ) ^ (-α * (m : ℝ)) * (b : ℝ) ^ (β * (m : ℝ)) = ((b : ℝ) ^ (β - α)) ^ m := by
      rw [← Real.rpow_natCast ((b : ℝ) ^ (β - α)) m, ← Real.rpow_mul hb_pos.le,
        ← Real.rpow_add hb_pos]
      congr 1; ring
    have h2 : (b : ℝ) ^ (-β * (m : ℝ)) * (b : ℝ) ^ (β * (m : ℝ)) = 1 := by
      rw [← Real.rpow_add hb_pos, neg_mul, neg_add_cancel, Real.rpow_zero]
    have hcomb' := mul_le_mul_of_nonneg_right hcomb (Real.rpow_pos_of_pos hb_pos (β * (m : ℝ))).le
    rw [mul_assoc, mul_assoc, h1, h2, mul_one] at hcomb'
    exact hcomb'
  linarith [(div_lt_iff₀' hM_pos).1 hm]

end HolderAndOscillation

section MainTheorems

/-- `Real.katzourakisSeries α b` is globally precisely `C^{0,\alpha}` whenever `0 < α < 1`,
`b` is an even positive integer, and `2 < b^{1 - α}`. -/
theorem isPreciselyHolder_katzourakisSeries {α : ℝ} {b : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hb : Even b) (hbpos : 0 < b) (hbpow : 2 < (b : ℝ) ^ (1 - α)) :
    IsPreciselyHolder α (katzourakisSeries α b) := by
  have hb2 : 2 ≤ b := by obtain ⟨t, rfl⟩ := hb; omega
  rw [isPreciselyHolder_iff]
  refine ⟨hα0, exists_katzourakisSeries_holder hα0 hα1 hb2, fun y β hβ ↦ ?_⟩
  simpa only [abs_sub_comm] using
    limsup_katzourakisSeries_eq_top hα0 hα1 hb hbpos hbpow hβ y

/-- For every `α ∈ (0, 1)`, there exists a globally precisely `C^{0,\alpha}` function `f : ℝ → ℝ`
that is even, `2`-periodic, and bounded. -/
theorem exists_isPreciselyHolder_even_periodic_bounded {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ f : ℝ → ℝ, IsPreciselyHolder α f ∧ (∀ x, f (-x) = f x) ∧
      Function.Periodic f 2 ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ (1 - α)⁻¹)
  let b : ℕ := 2 * (n + 1)
  have hb_even : Even b := even_two_mul (n + 1)
  have hb_pos : 0 < b := Nat.mul_pos two_pos (Nat.succ_pos n)
  have hb2 : 2 ≤ b := by omega
  have hb_pow : 2 < (b : ℝ) ^ (1 - α) := by
    have h1a : 0 < 1 - α := sub_pos.2 hα1
    have hlt : (2 : ℝ) ^ (1 - α)⁻¹ < (b : ℝ) :=
      hn.trans (by exact_mod_cast (by omega : n < 2 * (n + 1)))
    calc (2 : ℝ) = (2 : ℝ) ^ ((1 - α)⁻¹ * (1 - α)) := by
          rw [inv_mul_cancel₀ h1a.ne', Real.rpow_one]
      _ = ((2 : ℝ) ^ (1 - α)⁻¹) ^ (1 - α) :=
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (1 - α)⁻¹ (1 - α)
      _ < (b : ℝ) ^ (1 - α) := Real.rpow_lt_rpow (by positivity) hlt h1a
  refine ⟨katzourakisSeries α b,
    isPreciselyHolder_katzourakisSeries hα0 hα1 hb_even hb_pos hb_pow,
    fun x ↦ katzourakisSeries_neg α b x,
    katzourakisSeries_periodic α b,
    (1 - (b : ℝ) ^ (-α))⁻¹,
    fun x ↦ abs_katzourakisSeries_le hα0 hb2 x⟩

end MainTheorems

end Real
