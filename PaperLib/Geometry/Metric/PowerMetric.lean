module

public import PaperLib.Geometry.Metric.Hadamard
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.FrechetMean.CATZero

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Midpoint Nonpositive Curvature, Power Metric Inequalities, and Hadamard Fréchet Means

This module develops power-transformed metric inequalities and quadratic Fréchet barycenters on
$\mathrm{CAT}(0)$ and Hadamard spaces over `Mathlib`, `TauCeti`, and
`PaperLib.Geometry.Metric.Hadamard`:

- **Bruhat–Tits midpoint characterization**: `Metric.IsMidpointNPCSpace` holds on every
  $\mathrm{CAT}(0)$ pseudometric space (`Metric.isMidpointNPCSpace_of_isCATZeroSpace`) and, on
  complete metric spaces, constructs minimizing geodesics
  (`Metric.isGeodesicSpace_of_isMidpointNPCSpace`) and is equivalent to `TauCeti.IsCATZeroSpace`
  (`Metric.isCATZeroSpace_of_isMidpointNPCSpace`, `Metric.isMidpointNPCSpace_iff_isCATZeroSpace`).
- **Power quadruple and geodesic inequalities**: rearranged Reshetnyak quadruple inequality
  (`Metric.dist_sq_quadruple_le`), snowflaked triangle inequality (`Metric.dist_rpow_triangle`),
  Schötz's power quadruple inequality for $\alpha \in [1, 2]$ (`Metric.dist_rpow_quadruple_le`),
  and the $\delta$-interpolated geodesic power comparison inequality
  (`Metric.dist_rpow_geodesic_le`).
- **Quadratic Fréchet barycenters and Sturm's variance inequality**: basepoint transfer of second
  moments (`Metric.integrable_dist_sq_of_integrable`), Bochner characterization of
  `TauCeti.IsFrechetBarycenter 2` (`Metric.isFrechetBarycenter_two_iff_integral_le`), existence
  and uniqueness of Hadamard Fréchet means (`Metric.existsUnique_catZeroFrechetMean`,
  `Metric.catZeroFrechetMean`, `Metric.existsUnique_isFrechetBarycenter_two`), and Sturm's
  variance inequality (`Metric.dist_sq_le_integral_sub_of_forall_integral_le`,
  `Metric.dist_sq_catZeroFrechetMean_le_integral_sub`).
- **Witnesses**: failure of `Metric.IsMidpointNPCSpace` on `Fin 2 → ℝ`
  (`Metric.not_isMidpointNPCSpace_pi_fin_two`), equality at $\alpha = 2$ on
  `EuclideanSpace ℝ (Fin 2)` (`Metric.euclidean_fin2_dist_sq_quadruple_eq_witness`), and failure
  of the power quadruple inequality at $\alpha = 3$ on $\mathbb{R}$
  (`Metric.not_dist_rpow_quadruple_le_three_real`).

## Main declarations

- `Metric.IsMidpointNPCSpace`, `Metric.isMidpointNPCSpace_of_isCATZeroSpace`,
  `Metric.isGeodesicSpace_of_isMidpointNPCSpace`, `Metric.isCATZeroSpace_of_isMidpointNPCSpace`,
  `Metric.isMidpointNPCSpace_iff_isCATZeroSpace`.
- `Metric.dist_sq_quadruple_le`, `Metric.dist_rpow_triangle`,
  `Metric.dist_rpow_quadruple_le`, `Metric.dist_rpow_geodesic_le`.
- `Metric.integrable_dist_sq_of_integrable`, `Metric.isFrechetBarycenter_two_iff_integral_le`,
  `Metric.existsUnique_catZeroFrechetMean`, `Metric.catZeroFrechetMean`,
  `Metric.existsUnique_isFrechetBarycenter_two`,
  `Metric.dist_sq_catZeroFrechetMean_le_integral_sub`.
- `Metric.not_isMidpointNPCSpace_pi_fin_two`,
  `Metric.euclidean_fin2_dist_sq_quadruple_eq_witness`,
  `Metric.not_dist_rpow_quadruple_le_three_real`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Metric

/-! ### Bruhat–Tits midpoint nonpositive curvature characterization -/

section MidpointNPC

/-- A pseudometric space $(X, d)$ satisfies the Bruhat–Tits midpoint nonpositive curvature
condition if every pair $x_0, x_1 \in X$ admits $y \in X$ satisfying
$d(z, y)^2 \le \frac{1}{2} d(z, x_0)^2 + \frac{1}{2} d(z, x_1)^2 - \frac{1}{4} d(x_0, x_1)^2$
for all $z \in X$. -/
def IsMidpointNPCSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x₀ x₁ : X, ∃ y : X, ∀ z : X,
    dist z y ^ 2 ≤
      (1 / 2 : ℝ) * dist z x₀ ^ 2 + (1 / 2 : ℝ) * dist z x₁ ^ 2 -
        (1 / 4 : ℝ) * dist x₀ x₁ ^ 2

/-- Definitional equality for `Metric.IsMidpointNPCSpace`. -/
theorem isMidpointNPCSpace_def (X : Type*) [PseudoMetricSpace X] :
    IsMidpointNPCSpace X =
      (∀ x₀ x₁ : X, ∃ y : X, ∀ z : X,
        dist z y ^ 2 ≤
          (1 / 2 : ℝ) * dist z x₀ ^ 2 + (1 / 2 : ℝ) * dist z x₁ ^ 2 -
            (1 / 4 : ℝ) * dist x₀ x₁ ^ 2) :=
  (rfl)

/-- Pointwise characterization of `Metric.IsMidpointNPCSpace`. -/
@[simp, grind =]
theorem isMidpointNPCSpace_iff {X : Type*} [PseudoMetricSpace X] :
    IsMidpointNPCSpace X ↔
      ∀ x₀ x₁ : X, ∃ y : X, ∀ z : X,
        dist z y ^ 2 ≤
          (1 / 2 : ℝ) * dist z x₀ ^ 2 + (1 / 2 : ℝ) * dist z x₁ ^ 2 -
            (1 / 4 : ℝ) * dist x₀ x₁ ^ 2 :=
  Iff.rfl

/-- Every $\mathrm{CAT}(0)$ pseudometric space satisfies `Metric.IsMidpointNPCSpace`. -/
theorem isMidpointNPCSpace_of_isCATZeroSpace {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsCATZeroSpace X] : IsMidpointNPCSpace X := fun x₀ x₁ ↦ by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ x₁
  exact ⟨γ (1 / 2), fun z ↦ by linarith [hγ.dist_sq_le z (t := 1 / 2) ⟨by norm_num, by norm_num⟩]⟩

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra! hlt
  linarith [mul_self_lt_mul_self hb hlt, sq a, sq b]

private lemma tendsto_div_two_pow (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_const_nhds (x := c)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))

private lemma dist_eq_half_of_midpoint_ineq {X : Type*} [PseudoMetricSpace X] {a b m : X}
    (hm : ∀ z : X, dist z m ^ 2 ≤
      (1 / 2 : ℝ) * dist z a ^ 2 + (1 / 2 : ℝ) * dist z b ^ 2 - (1 / 4 : ℝ) * dist a b ^ 2) :
    dist a m = dist a b / 2 ∧ dist m b = dist a b / 2 := by
  have ha := hm a
  have hb := hm b
  rw [dist_self] at ha
  rw [dist_self, dist_comm b m, dist_comm b a] at hb
  have hq : (dist a b / 2) ^ 2 = (1 / 4 : ℝ) * dist a b ^ 2 := by ring
  have ham : dist a m ≤ dist a b / 2 := le_of_sq_le_sq_nonneg (by positivity) (by linarith)
  have hmb : dist m b ≤ dist a b / 2 := le_of_sq_le_sq_nonneg (by positivity) (by linarith)
  have htri := dist_triangle a m b
  exact ⟨by linarith, by linarith⟩

private def dyadGrid {X : Type*} (mid : X → X → X) (x₀ x₁ : X) : ℕ → ℕ → X
  | 0, k => if k = 0 then x₀ else x₁
  | n + 1, k =>
      if k % 2 = 0 then dyadGrid mid x₀ x₁ n (k / 2)
      else mid (dyadGrid mid x₀ x₁ n (k / 2)) (dyadGrid mid x₀ x₁ n (k / 2 + 1))

private lemma dyadGrid_zero_left {X : Type*} (mid : X → X → X) (x₀ x₁ : X) :
    ∀ n : ℕ, dyadGrid mid x₀ x₁ n 0 = x₀
  | 0 => rfl
  | n + 1 => by simp [dyadGrid, dyadGrid_zero_left mid x₀ x₁ n]

private lemma dyadGrid_two_pow {X : Type*} (mid : X → X → X) (x₀ x₁ : X) :
    ∀ n : ℕ, dyadGrid mid x₀ x₁ n (2 ^ n) = x₁
  | 0 => rfl
  | n + 1 => by
      have hm : 2 ^ (n + 1) % 2 = 0 := by rw [pow_succ]; exact Nat.mul_mod_left _ 2
      have hd : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; exact Nat.mul_div_left _ zero_lt_two
      simp [dyadGrid, hm, hd, dyadGrid_two_pow mid x₀ x₁ n]

private lemma dyadGrid_refine {X : Type*} (mid : X → X → X) (x₀ x₁ : X) (n : ℕ) :
    ∀ m k : ℕ, dyadGrid mid x₀ x₁ (n + m) (k * 2 ^ m) = dyadGrid mid x₀ x₁ n k
  | 0, _ => by simp
  | m + 1, k => by
      have hm : (k * 2 ^ (m + 1)) % 2 = 0 := by
        rw [pow_succ, ← mul_assoc]; exact Nat.mul_mod_left _ 2
      have hd : (k * 2 ^ (m + 1)) / 2 = k * 2 ^ m := by
        rw [pow_succ, ← mul_assoc]; exact Nat.mul_div_left _ zero_lt_two
      simp only [Nat.add_succ, dyadGrid, hm, ↓reduceIte, hd]
      exact dyadGrid_refine mid x₀ x₁ n m k

private lemma dist_dyadGrid_succ_le {X : Type*} [PseudoMetricSpace X] {mid : X → X → X}
    (hmid : ∀ a b : X, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2)
    (x₀ x₁ : X) :
    ∀ n k : ℕ, dist (dyadGrid mid x₀ x₁ n k) (dyadGrid mid x₀ x₁ n (k + 1)) ≤
      dist x₀ x₁ / (2 : ℝ) ^ n
  | 0, 0 => by simp [dyadGrid]
  | 0, _ + 1 => by simp [dyadGrid, dist_nonneg]
  | n + 1, k => by
      have ih := dist_dyadGrid_succ_le hmid x₀ x₁ n (k / 2)
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · have hk1 : (k + 1) % 2 = 1 := by omega
        have hd : (k + 1) / 2 = k / 2 := by omega
        simp only [dyadGrid, hk, hk1, hd, ↓reduceIte, one_ne_zero, (hmid _ _).1, pow_succ,
          ← div_div]
        exact div_le_div_of_nonneg_right ih zero_le_two
      · have hk1 : (k + 1) % 2 = 0 := by omega
        have hd : (k + 1) / 2 = k / 2 + 1 := by omega
        simp only [dyadGrid, hk, hk1, hd, ↓reduceIte, one_ne_zero, (hmid _ _).2, pow_succ,
          ← div_div]
        exact div_le_div_of_nonneg_right ih zero_le_two

private lemma dist_dyadGrid_add_le {X : Type*} [PseudoMetricSpace X] {mid : X → X → X}
    (hmid : ∀ a b : X, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2)
    (x₀ x₁ : X) (n j : ℕ) :
    ∀ d : ℕ, dist (dyadGrid mid x₀ x₁ n j) (dyadGrid mid x₀ x₁ n (j + d)) ≤
      (d : ℝ) * (dist x₀ x₁ / (2 : ℝ) ^ n)
  | 0 => by simp
  | d + 1 => by
      rw [← Nat.add_assoc]
      have htri := dist_triangle (dyadGrid mid x₀ x₁ n j) (dyadGrid mid x₀ x₁ n (j + d))
        (dyadGrid mid x₀ x₁ n (j + d + 1))
      have ih := dist_dyadGrid_add_le hmid x₀ x₁ n j d
      have hstep := dist_dyadGrid_succ_le hmid x₀ x₁ n (j + d)
      push_cast
      linarith

private lemma dist_dyadGrid_le {X : Type*} [PseudoMetricSpace X] {mid : X → X → X}
    (hmid : ∀ a b : X, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2)
    (x₀ x₁ : X) (n j k : ℕ) :
    dist (dyadGrid mid x₀ x₁ n j) (dyadGrid mid x₀ x₁ n k) ≤
      |(j : ℝ) - (k : ℝ)| * (dist x₀ x₁ / (2 : ℝ) ^ n) := by
  rcases le_total j k with hjk | hkj
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have habs : |(j : ℝ) - ((j + d : ℕ) : ℝ)| = (d : ℝ) := by
      push_cast; rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
    simpa only [habs] using dist_dyadGrid_add_le hmid x₀ x₁ n j d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    rw [dist_comm]
    have habs : |((k + d : ℕ) : ℝ) - (k : ℝ)| = (d : ℝ) := by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    simpa only [habs] using dist_dyadGrid_add_le hmid x₀ x₁ n k d

private lemma cauchySeq_dyadGrid_floor {X : Type*} [PseudoMetricSpace X] {mid : X → X → X}
    (hmid : ∀ a b : X, dist a (mid a b) = dist a b / 2 ∧ dist (mid a b) b = dist a b / 2)
    (x₀ x₁ : X) {t : ℝ} (ht : 0 ≤ t) :
    CauchySeq (fun n : ℕ ↦ dyadGrid mid x₀ x₁ n ⌊t * (2 : ℝ) ^ n⌋₊) := by
  have hstep (n m : ℕ) :
      dist (dyadGrid mid x₀ x₁ n ⌊t * (2 : ℝ) ^ n⌋₊)
        (dyadGrid mid x₀ x₁ (n + m) ⌊t * (2 : ℝ) ^ (n + m)⌋₊) ≤ dist x₀ x₁ / (2 : ℝ) ^ n := by
    rw [← dyadGrid_refine mid x₀ x₁ n m ⌊t * (2 : ℝ) ^ n⌋₊]
    have hd := dist_dyadGrid_le hmid x₀ x₁ (n + m) (⌊t * (2 : ℝ) ^ n⌋₊ * 2 ^ m)
      ⌊t * (2 : ℝ) ^ (n + m)⌋₊
    have hf1 := Nat.floor_le (mul_nonneg ht (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n))
    have hf2 := Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)
    have hf3 := Nat.floor_le (mul_nonneg ht (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + m)))
    have hf4 := Nat.lt_floor_add_one (t * (2 : ℝ) ^ (n + m))
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hmul1 : (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) * (2 : ℝ) ^ m ≤ t * (2 : ℝ) ^ (n + m) :=
      (mul_le_mul_of_nonneg_right hf1 hpow_pos.le).trans_eq (by rw [pow_add]; ring)
    have hmul2 : t * (2 : ℝ) ^ (n + m) < ((⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) + 1) * (2 : ℝ) ^ m := by
      rw [pow_add, ← mul_assoc]; exact mul_lt_mul_of_pos_right hf2 hpow_pos
    have habs : |((⌊t * (2 : ℝ) ^ n⌋₊ * 2 ^ m : ℕ) : ℝ) - (⌊t * (2 : ℝ) ^ (n + m)⌋₊ : ℝ)| ≤
        (2 : ℝ) ^ m := by
      push_cast; rw [abs_le]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      exact ⟨by linarith, by linarith⟩
    calc dist (dyadGrid mid x₀ x₁ (n + m) (⌊t * (2 : ℝ) ^ n⌋₊ * 2 ^ m))
          (dyadGrid mid x₀ x₁ (n + m) ⌊t * (2 : ℝ) ^ (n + m)⌋₊)
        ≤ (2 : ℝ) ^ m * (dist x₀ x₁ / (2 : ℝ) ^ (n + m)) :=
          hd.trans (mul_le_mul_of_nonneg_right habs (by positivity))
      _ = dist x₀ x₁ / (2 : ℝ) ^ n := by
          rw [pow_add, ← div_div, mul_div_left_comm, div_self hpow_pos.ne', mul_one]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tendsto_div_two_pow (dist x₀ x₁)))
    (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  have hbound (n : ℕ) (hn : N ≤ n) :
      dist (dyadGrid mid x₀ x₁ N ⌊t * (2 : ℝ) ^ N⌋₊)
        (dyadGrid mid x₀ x₁ n ⌊t * (2 : ℝ) ^ n⌋₊) < ε / 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h2 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact (hstep N m).trans_lt h2
  linarith [dist_triangle_left (dyadGrid mid x₀ x₁ j ⌊t * (2 : ℝ) ^ j⌋₊)
    (dyadGrid mid x₀ x₁ k ⌊t * (2 : ℝ) ^ k⌋₊) (dyadGrid mid x₀ x₁ N ⌊t * (2 : ℝ) ^ N⌋₊),
    hbound j hj, hbound k hk]

/-- Every complete metric space satisfying `Metric.IsMidpointNPCSpace` is a geodesic space. -/
theorem isGeodesicSpace_of_isMidpointNPCSpace {X : Type*} [MetricSpace X] [CompleteSpace X]
    (h : IsMidpointNPCSpace X) : TauCeti.IsGeodesicSpace X where
  exists_isGeodesicSegment x₀ x₁ := by
    choose mid hmid_ineq using h
    have hmid (a b : X) := dist_eq_half_of_midpoint_ineq (hmid_ineq a b)
    let seq (t : ℝ) (n : ℕ) : X := dyadGrid mid x₀ x₁ n ⌊max t 0 * (2 : ℝ) ^ n⌋₊
    have hcauchy (t : ℝ) : CauchySeq (seq t) :=
      cauchySeq_dyadGrid_floor hmid x₀ x₁ (le_max_right t 0)
    let γ (t : ℝ) : X := (cauchySeq_tendsto_of_complete (hcauchy t)).choose
    have hγ_lim (t : ℝ) : Tendsto (seq t) atTop (𝓝 (γ t)) :=
      (cauchySeq_tendsto_of_complete (hcauchy t)).choose_spec
    refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ fun s hs t ht hst ↦ ?_⟩
    · have hseq0 : seq 0 = fun _ ↦ x₀ := funext fun _ ↦ by simp [seq, dyadGrid_zero_left]
      exact tendsto_nhds_unique (hγ_lim 0) (hseq0 ▸ tendsto_const_nhds)
    · have hseq1 : seq 1 = fun _ ↦ x₁ := funext fun n ↦ by
        have hfl : ⌊(2 : ℝ) ^ n⌋₊ = 2 ^ n := by exact_mod_cast Nat.floor_natCast (2 ^ n)
        simp [seq, hfl, dyadGrid_two_pow]
      exact tendsto_nhds_unique (hγ_lim 1) (hseq1 ▸ tendsto_const_nhds)
    · have hrhs_lim : Tendsto (fun n : ℕ ↦ (t - s) * dist x₀ x₁ + dist x₀ x₁ / (2 : ℝ) ^ n)
          atTop (𝓝 ((t - s) * dist x₀ x₁)) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (t - s) * dist x₀ x₁)).add (tendsto_div_two_pow (dist x₀ x₁))
      refine le_of_tendsto_of_tendsto ((hγ_lim s).dist (hγ_lim t)) hrhs_lim
        (Eventually.of_forall fun n ↦ ?_)
      dsimp only [seq]
      rw [max_eq_left hs.1, max_eq_left ht.1]
      have hd := dist_dyadGrid_le hmid x₀ x₁ n ⌊s * (2 : ℝ) ^ n⌋₊ ⌊t * (2 : ℝ) ^ n⌋₊
      have hfl_le : (⌊s * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) := by
        exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity))
      have habs : |(⌊s * (2 : ℝ) ^ n⌋₊ : ℝ) - (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ)| ≤
          (t - s) * (2 : ℝ) ^ n + 1 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hfl_le)]
        have ht1 := Nat.floor_le (mul_nonneg ht.1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n))
        linarith [Nat.lt_floor_add_one (s * (2 : ℝ) ^ n)]
      have hpow_ne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
      calc dist (dyadGrid mid x₀ x₁ n ⌊s * (2 : ℝ) ^ n⌋₊)
            (dyadGrid mid x₀ x₁ n ⌊t * (2 : ℝ) ^ n⌋₊)
          ≤ ((t - s) * (2 : ℝ) ^ n + 1) * (dist x₀ x₁ / (2 : ℝ) ^ n) :=
            hd.trans (mul_le_mul_of_nonneg_right habs (by positivity))
        _ = (t - s) * dist x₀ x₁ + dist x₀ x₁ / (2 : ℝ) ^ n := by
            rw [add_mul, one_mul, mul_assoc, mul_div_cancel₀ _ hpow_ne]

/-- Bruhat–Tits midpoint theorem: every complete metric space satisfying
`Metric.IsMidpointNPCSpace` is a $\mathrm{CAT}(0)$ space. -/
theorem isCATZeroSpace_of_isMidpointNPCSpace {X : Type*} [MetricSpace X] [CompleteSpace X]
    (h : IsMidpointNPCSpace X) : TauCeti.IsCATZeroSpace X := by
  refine { toIsGeodesicSpace := isGeodesicSpace_of_isMidpointNPCSpace h
           dist_sq_le_of_dist_eq_half := ?_ }
  intro x y m hx hy z
  obtain ⟨y', hy'⟩ := h x y
  have hm := hy' m
  rw [dist_comm m x, hx, hy] at hm
  have hmy'0 : dist m y' ≤ 0 := le_of_sq_le_sq_nonneg le_rfl (by linarith)
  obtain rfl : m = y' := dist_eq_zero.1 (le_antisymm hmy'0 dist_nonneg)
  linarith [hy' z]

/-- On a complete metric space, `Metric.IsMidpointNPCSpace` is equivalent to
`TauCeti.IsCATZeroSpace`. -/
theorem isMidpointNPCSpace_iff_isCATZeroSpace {X : Type*} [MetricSpace X] [CompleteSpace X] :
    IsMidpointNPCSpace X ↔ TauCeti.IsCATZeroSpace X :=
  ⟨isCATZeroSpace_of_isMidpointNPCSpace, fun _ ↦ isMidpointNPCSpace_of_isCATZeroSpace⟩

end MidpointNPC

/-! ### Squared and power-transformed quadruple inequalities -/

section QuadrupleInequalities

/-- Rearranged Reshetnyak quadruple inequality in a $\mathrm{CAT}(0)$ pseudometric space:
$d(y, p)^2 - d(z, p)^2 - d(y, q)^2 + d(z, q)^2 \le 2\, d(y, z)\, d(p, q)$. -/
theorem dist_sq_quadruple_le {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X]
    (y z p q : X) :
    dist y p ^ 2 - dist z p ^ 2 - dist y q ^ 2 + dist z q ^ 2 ≤
      2 * dist y z * dist p q := by
  have h := TauCeti.IsCATZeroSpace.dist_sq_add_dist_sq_le y z p q
  rw [dist_comm q y] at h
  linarith

/-- Snowflaked triangle inequality: for $s \in (0, 1]$ on any pseudometric space,
$d(x, z)^s \le d(x, y)^s + d(y, z)^s$. -/
theorem dist_rpow_triangle {X : Type*} [PseudoMetricSpace X] {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (x y z : X) : dist x z ^ s ≤ dist x y ^ s + dist y z ^ s :=
  (Real.rpow_le_rpow dist_nonneg (dist_triangle x y z) hs0.le).trans
    (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hs0.le hs1)

private lemma one_sided_lipschitz_le {g : ℝ → ℝ} {M : ℝ} (hcont : ContinuousOn g (Icc 0 1))
    (hstep : ∀ t ∈ Ico (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      t + h ≤ 1 → g (t + h) - g t ≤ (M + ε) * h) :
    g 1 - g 0 ≤ M := by
  by_contra! hgt
  set ε := (g 1 - g 0 - M) / 2
  have hε : 0 < ε := by positivity
  set S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | g t - g 0 ≤ (M + ε) * t}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hSbdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  set tStar := sSup S
  have htIcc : tStar ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hSbdd h0S, csSup_le hSne fun _ ht ↦ ht.1.2⟩
  have hseq_ex (n : ℕ) : ∃ s ∈ S, tStar - 1 / (n + 1 : ℝ) < s :=
    exists_lt_of_lt_csSup hSne (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
  choose u huS hu_gt using hseq_ex
  have hu_lim : Tendsto u atTop (𝓝 tStar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (hu_gt n).le) fun n ↦ le_csSup hSbdd (huS n)
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := tStar)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_nhdsW : Tendsto u atTop (𝓝[Icc 0 1] tStar) :=
    tendsto_nhdsWithin_iff.2 ⟨hu_lim, Eventually.of_forall fun n ↦ (huS n).1⟩
  have htStar_le : g tStar - g 0 ≤ (M + ε) * tStar :=
    le_of_tendsto_of_tendsto
      (((hcont tStar htIcc).tendsto.comp hu_nhdsW).sub tendsto_const_nhds)
      (tendsto_const_nhds.mul hu_lim) (Eventually.of_forall fun n ↦ (huS n).2)
  have htStar_lt : tStar < 1 :=
    htIcc.2.lt_of_ne (fun heq ↦ by rw [heq] at htStar_le; dsimp only [ε] at htStar_le; linarith)
  obtain ⟨δ, hδ, hδ_step⟩ := hstep tStar ⟨htIcc.1, htStar_lt⟩ ε hε
  set h := min (δ / 2) ((1 - tStar) / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ) (by linarith)
  have hth_le : tStar + h ≤ 1 := by linarith [min_le_right (δ / 2) ((1 - tStar) / 2)]
  have hstep_h := hδ_step h ⟨hh_pos, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩ hth_le
  have hmem : tStar + h ∈ S := ⟨⟨by linarith [htIcc.1], hth_le⟩, by linarith⟩
  linarith [le_csSup hSbdd hmem]

private lemma rpow_sub_rpow_le_mul {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 1 ≤ α) :
    x ^ α - y ^ α ≤ α * x ^ (α - 1) * (x - y) := by
  have hα_pos : 0 < α := by linarith
  have hw2 : 0 ≤ 1 - 1 / α := sub_nonneg.2 ((div_le_one hα_pos).2 hα)
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ 1 / α) hw2
    (Real.rpow_nonneg hy.le α) (Real.rpow_nonneg hx.le α) (add_sub_cancel _ _)
  have hp1 : (y ^ α) ^ (1 / α) = y := by
    rw [← Real.rpow_mul hy.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one]
  have hp2 : (x ^ α) ^ (1 - 1 / α) = x ^ (α - 1) := by
    rw [← Real.rpow_mul hx.le]; congr 1
    rw [mul_sub, mul_one, mul_one_div_cancel hα_pos.ne']
  rw [hp1, hp2] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm hα_pos.le
  have hrhs : α * (1 / α * y ^ α + (1 - 1 / α) * x ^ α) = y ^ α + (α - 1) * x ^ α := by
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hα_pos.ne', one_mul, ← mul_assoc]
    rw [show α * (1 - 1 / α) = α - 1 by rw [mul_sub, mul_one, mul_one_div_cancel hα_pos.ne']]
  have hx_split : α * x ^ (α - 1) * x = α * x ^ α := by
    rw [mul_assoc, ← Real.rpow_add_one hx.ne', sub_add_cancel]
  linarith

private lemma rpow_triangle_core_le {α u a b : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) (hu : 0 < u)
    (hb : 0 < b) (hba : b ≤ a) (hub : u ≤ a + b) (hab_u : a - b ≤ u) :
    a ^ (α - 2) * (u - b) + b ^ (α - 1) ≤ (2 : ℝ) ^ (2 - α) * u ^ (α - 1) := by
  have ha : 0 < a := hb.trans_le hba
  rcases le_or_gt b u with hbu | hub_lt
  · rcases hbu.eq_or_lt with rfl | hbu_lt
    · rw [sub_self, mul_zero, zero_add]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hb.le _)
        (Real.one_le_rpow (by norm_num) (by linarith))
    · have hub_pos : 0 < u - b := sub_pos.2 hbu_lt
      have hterm1 : a ^ (α - 2) * (u - b) ≤ (u - b) ^ (α - 1) := by
        calc a ^ (α - 2) * (u - b)
            ≤ (u - b) ^ (α - 2) * (u - b) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos hub_pos (by linarith) (by linarith)) hub_pos.le
          _ = (u - b) ^ (α - 1) := by rw [← Real.rpow_add_one hub_pos.ne']; congr 1; ring
      set s := α - 1
      have hs0 : 0 ≤ 1 - s := by dsimp [s]; linarith
      have hs1 : 0 ≤ s := by dsimp [s]; linarith
      have ham1 := Real.geom_mean_le_arith_mean2_weighted hs0 hs1
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (div_nonneg hub_pos.le hu.le) (sub_add_cancel 1 s)
      have ham2 := Real.geom_mean_le_arith_mean2_weighted hs0 hs1
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (div_nonneg hb.le hu.le) (sub_add_cancel 1 s)
      have hadd : (1 / 2 : ℝ) ^ (1 - s) * (((u - b) / u) ^ s + (b / u) ^ s) ≤ 1 := by
        calc (1 / 2 : ℝ) ^ (1 - s) * (((u - b) / u) ^ s + (b / u) ^ s)
            ≤ ((1 - s) * (1 / 2) + s * ((u - b) / u)) +
                ((1 - s) * (1 / 2) + s * (b / u)) := by rw [mul_add]; exact add_le_add ham1 ham2
          _ = 1 := by
              have hdiv_sum : (u - b) / u + b / u = 1 := by
                rw [← add_div, sub_add_cancel, div_self hu.ne']
              linear_combination s * hdiv_sum
      rw [Real.div_rpow hub_pos.le hu.le, Real.div_rpow hb.le hu.le, ← add_div,
        one_div, Real.inv_rpow zero_le_two, inv_mul_eq_div, div_div, mul_comm (u ^ s),
        div_le_one (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hu _))]
        at hadd
      rw [show 1 - s = 2 - α by dsimp [s]; ring] at hadd
      linarith
  · have hbu_pos : 0 < b + u := by linarith
    have hterm1 : a ^ (α - 2) * (u - b) ≤ (b + u) ^ (α - 2) * (u - b) :=
      mul_le_mul_of_nonpos_right
        (Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith)) (by linarith)
    have ham := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 2 - α)
      (by linarith : 0 ≤ α - 1) (div_nonneg hbu_pos.le hb.le) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one] at ham
    have hb_id : b ^ (α - 1) = (b + u) ^ (α - 2) * b * ((b + u) / b) ^ (2 - α) := by
      rw [Real.div_rpow hbu_pos.le hb.le, mul_comm ((b + u) ^ (α - 2)) b, mul_assoc,
        ← mul_div_assoc, ← Real.rpow_add hbu_pos, show α - 2 + (2 - α) = 0 by ring,
        Real.rpow_zero, one_div, ← Real.rpow_neg hb.le, mul_comm,
        ← Real.rpow_add_one hb.ne']
      congr 1; ring
    have hb_le : b ^ (α - 1) ≤ (b + u) ^ (α - 2) * (b + (2 - α) * u) := by
      rw [hb_id]
      calc (b + u) ^ (α - 2) * b * ((b + u) / b) ^ (2 - α)
          ≤ (b + u) ^ (α - 2) * b * ((2 - α) * ((b + u) / b) + (α - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (b + u) ^ (α - 2) * (b + (2 - α) * u) := by
            have hb_cancel : b * ((b + u) / b) = b + u := mul_div_cancel₀ _ hb.ne'
            linear_combination (b + u) ^ (α - 2) * (2 - α) * hb_cancel
    have hsum_le : a ^ (α - 2) * (u - b) + b ^ (α - 1) ≤ (b + u) ^ (α - 2) * ((3 - α) * u) :=
      (add_le_add hterm1 hb_le).trans_eq (by ring)
    have hrpow_2u : (b + u) ^ (α - 2) ≤ (2 * u) ^ (α - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hprod_2u : (b + u) ^ (α - 2) * ((3 - α) * u) ≤
        (3 - α) * (2 : ℝ) ^ (α - 2) * u ^ (α - 1) := by
      calc (b + u) ^ (α - 2) * ((3 - α) * u)
          ≤ (2 * u) ^ (α - 2) * ((3 - α) * u) :=
            mul_le_mul_of_nonneg_right hrpow_2u (mul_nonneg (by linarith) hu.le)
        _ = (3 - α) * (2 : ℝ) ^ (α - 2) * (u ^ (α - 2) * u) := by
            rw [Real.mul_rpow zero_le_two hu.le]; ring
        _ = (3 - α) * (2 : ℝ) ^ (α - 2) * u ^ (α - 1) := by
            rw [← Real.rpow_add_one hu.ne']; congr 2; ring
    set r := 2 - α
    have hlog4 : 1 < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
    have h4r : 1 + r ≤ (4 : ℝ) ^ r := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [le_mul_of_one_le_left (by dsimp [r]; linarith : 0 ≤ r) hlog4.le,
        Real.add_one_le_exp (Real.log 4 * r)]
    have h2_const : (3 - α) * (2 : ℝ) ^ (α - 2) ≤ (2 : ℝ) ^ (2 - α) := by
      rw [show 3 - α = 1 + r by dsimp [r]; ring, show α - 2 = -r by dsimp [r]; ring,
        Real.rpow_neg zero_le_two, ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two r), ← Real.mul_rpow zero_le_two zero_le_two,
        show (2 : ℝ) * 2 = 4 by norm_num]
      exact h4r
    exact hsum_le.trans <| hprod_2u.trans <|
      mul_le_mul_of_nonneg_right h2_const (Real.rpow_nonneg hu.le _)

private lemma rpow_linear_lp_le {α u a b s₁ s₂ δ : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hu : 0 < u) (ha : 0 < a) (hb : 0 < b) (hub : u ≤ a + b) (hab_abs : |a - b| ≤ u)
    (hs₁ : s₁ ≤ 1) (hs₂ : s₂ ≤ 1) (hδ : 0 ≤ δ) (hlin : a * s₁ + b * s₂ ≤ u + δ) :
    a ^ (α - 1) * s₁ + b ^ (α - 1) * s₂ ≤
      (2 : ℝ) ^ (2 - α) * u ^ (α - 1) + (a ^ (α - 2) + b ^ (α - 2)) * δ := by
  have haux {a' b' s₁' s₂' : ℝ} (ha' : 0 < a') (hb' : 0 < b') (hba' : b' ≤ a')
      (hub' : u ≤ a' + b') (hab' : a' - b' ≤ u) (hs₂' : s₂' ≤ 1)
      (hlin' : a' * s₁' + b' * s₂' ≤ u + δ) :
      a' ^ (α - 1) * s₁' + b' ^ (α - 1) * s₂' ≤
        (2 : ℝ) ^ (2 - α) * u ^ (α - 1) + a' ^ (α - 2) * δ := by
    have h1_eq : a' ^ (α - 2) * a' = a' ^ (α - 1) := by
      rw [← Real.rpow_add_one ha'.ne']; congr 1; ring
    have h2_eq : b' * b' ^ (α - 2) = b' ^ (α - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hb'.ne']; congr 1; ring
    have hid : a' ^ (α - 1) * s₁' + b' ^ (α - 1) * s₂' =
        a' ^ (α - 2) * (a' * s₁' + b' * s₂') + b' * (b' ^ (α - 2) - a' ^ (α - 2)) * s₂' := by
      linear_combination s₁' * h1_eq.symm + s₂' * h2_eq.symm
    have hdiff_nn : 0 ≤ b' * (b' ^ (α - 2) - a' ^ (α - 2)) :=
      mul_nonneg hb'.le (sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hb' hba' (by linarith)))
    have h1 := mul_le_mul_of_nonneg_left hlin' (Real.rpow_nonneg ha'.le (α - 2))
    have h2 := mul_le_of_le_one_right hdiff_nn hs₂'
    have h3 : a' ^ (α - 2) * (u + δ) + b' * (b' ^ (α - 2) - a' ^ (α - 2)) =
        (a' ^ (α - 2) * (u - b') + b' ^ (α - 1)) + a' ^ (α - 2) * δ := by
      linear_combination h2_eq
    linarith [rpow_triangle_core_le hα1 hα2 hu hb' hba' hub' hab']
  rcases le_total b a with hba | hab
  · linarith [haux ha hb hba hub (le_of_abs_le hab_abs) hs₂ hlin,
      mul_nonneg (Real.rpow_nonneg hb.le (α - 2)) hδ]
  · rw [abs_sub_comm] at hab_abs
    linarith [haux (s₁' := s₂) (s₂' := s₁) hb ha hab (by linarith) (le_of_abs_le hab_abs) hs₁
        (by linarith), mul_nonneg (Real.rpow_nonneg ha.le (α - 2)) hδ]

/-- Schötz's power-transformed quadruple inequality: in a $\mathrm{CAT}(0)$ pseudometric space,
for every $\alpha \in [1, 2]$ and $y, z, p, q \in X$,
$d(y, p)^\alpha - d(z, p)^\alpha - d(y, q)^\alpha + d(z, q)^\alpha
  \le \alpha\, 2^{2 - \alpha}\, d(y, z)^{\alpha - 1}\, d(p, q)$. -/
theorem dist_rpow_quadruple_le {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X]
    {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (y z p q : X) :
    dist y p ^ α - dist z p ^ α - dist y q ^ α + dist z q ^ α ≤
      α * (2 : ℝ) ^ (2 - α) * dist y z ^ (α - 1) * dist p q := by
  rcases hα1.eq_or_lt with rfl | hα1_lt
  · norm_num
    have h1 := le_of_abs_le (abs_dist_sub_le p q y)
    have h2 := le_of_abs_le (abs_dist_sub_le q p z)
    rw [dist_comm p y, dist_comm q y] at h1
    rw [dist_comm q z, dist_comm p z, dist_comm q p] at h2
    linarith
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with hpq0 | hv_pos
  · have hyp : dist y p = dist y q := by
      have := abs_dist_sub_le p q y; rw [dist_comm p y, dist_comm q y, ← hpq0, abs_le] at this
      linarith
    have hzp : dist z p = dist z q := by
      have := abs_dist_sub_le p q z; rw [dist_comm p z, dist_comm q z, ← hpq0, abs_le] at this
      linarith
    rw [hyp, hzp, ← hpq0]; linarith
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment q p
  set u := dist y z
  set v := dist p q
  have hα_pos : 0 < α := by linarith
  have hreg (η : ℝ) (hη : 0 < η) :
      (dist y p + η) ^ α - (dist z p + η) ^ α - (dist y q + η) ^ α + (dist z q + η) ^ α ≤
        α * (2 : ℝ) ^ (2 - α) * (u + 2 * η) ^ (α - 1) * v := by
    set uη := u + 2 * η
    have huη : 0 < uη := by dsimp [uη]; linarith [dist_nonneg (x := y) (y := z)]
    set M := α * (2 : ℝ) ^ (2 - α) * uη ^ (α - 1) * v
    let g (t : ℝ) : ℝ := (dist y (γ t) + η) ^ α - (dist z (γ t) + η) ^ α
    have hg_diff : g 1 - g 0 =
        (dist y p + η) ^ α - (dist z p + η) ^ α - (dist y q + η) ^ α + (dist z q + η) ^ α := by
      simp only [g, hγ.source, hγ.target]; ring
    rw [← hg_diff]
    have hcont : ContinuousOn g (Icc 0 1) :=
      ((((continuous_const.dist continuous_id).add continuous_const).comp_continuousOn
        hγ.continuousOn).rpow_const fun _ _ ↦ Or.inr hα_pos.le).sub
      ((((continuous_const.dist continuous_id).add continuous_const).comp_continuousOn
        hγ.continuousOn).rpow_const fun _ _ ↦ Or.inr hα_pos.le)
    refine one_sided_lipschitz_le hcont fun t ht ε hε ↦ ?_
    set a := dist y (γ t) + η
    set b := dist z (γ t) + η
    have ha_pos : 0 < a := by dsimp [a]; linarith [dist_nonneg (x := y) (y := γ t)]
    have hb_pos : 0 < b := by dsimp [b]; linarith [dist_nonneg (x := z) (y := γ t)]
    set C_err := a ^ (α - 2) + b ^ (α - 2)
    have hC_pos : 0 < C_err :=
      add_pos (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos hb_pos _)
    obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.continuousAt_iff.1
      (Real.continuousAt_rpow_const a (α - 1) (Or.inl ha_pos.ne'))
      (ε / (2 * α * v)) (by positivity)
    set δ := min (δ₁ / v) (ε / (α * v ^ 2 * C_err))
    refine ⟨δ, lt_min (by positivity) (by positivity), fun h hh hth ↦ ?_⟩
    set ah := dist y (γ (t + h)) + η
    set bh := dist z (γ (t + h)) + η
    have hah_pos : 0 < ah := by dsimp [ah]; linarith [dist_nonneg (x := y) (y := γ (t + h))]
    have hbh_pos : 0 < bh := by dsimp [bh]; linarith [dist_nonneg (x := z) (y := γ (t + h))]
    have hd_step : dist (γ t) (γ (t + h)) = h * v := by
      rw [hγ.dist_eq t ⟨ht.1, ht.2.le⟩ (t + h) ⟨by linarith [ht.1, hh.1], hth⟩, dist_comm q p,
        show t - (t + h) = -h by ring, abs_neg, abs_of_pos hh.1]
    have hah_abs : |ah - a| ≤ h * v := by
      dsimp [ah, a]
      rw [add_sub_add_right_eq_sub, dist_comm y (γ (t + h)), dist_comm y (γ t), ← hd_step,
        dist_comm (γ t) (γ (t + h))]
      exact abs_dist_sub_le (γ (t + h)) (γ t) y
    have hbh_abs : |b - bh| ≤ h * v := by
      dsimp [bh, b]
      rw [add_sub_add_right_eq_sub, dist_comm z (γ t), dist_comm z (γ (t + h)), ← hd_step]
      exact abs_dist_sub_le (γ t) (γ (t + h)) z
    have hrpow1 := rpow_sub_rpow_le_mul hah_pos ha_pos hα1_lt.le
    have hrpow2 := rpow_sub_rpow_le_mul hb_pos hbh_pos hα1_lt.le
    have hhv_pos : 0 < h * v := mul_pos hh.1 hv_pos
    set s₁ := (ah - a) / (h * v)
    set s₂ := (b - bh) / (h * v)
    have hquad := dist_sq_quadruple_le y z (γ (t + h)) (γ t)
    rw [dist_comm (γ (t + h)) (γ t), hd_step] at hquad
    have hquad_η : (ah ^ 2 - a ^ 2) + (b ^ 2 - bh ^ 2) ≤ 2 * uη * (h * v) := by
      have hid : (ah ^ 2 - a ^ 2) + (b ^ 2 - bh ^ 2) =
          (dist y (γ (t + h)) ^ 2 - dist z (γ (t + h)) ^ 2 -
            dist y (γ t) ^ 2 + dist z (γ t) ^ 2) + 2 * η * ((ah - a) + (b - bh)) := by
        dsimp [ah, a, bh, b]; ring
      have hη_bd : 2 * η * ((ah - a) + (b - bh)) ≤ 4 * η * (h * v) :=
        (mul_le_mul_of_nonneg_left
          (add_le_add (le_of_abs_le hah_abs) (le_of_abs_le hbh_abs)) (by positivity)).trans_eq
          (by ring)
      dsimp [uη]; linarith
    have hsq1 : 2 * a * (ah - a) ≤ ah ^ 2 - a ^ 2 := by
      have : ah ^ 2 - a ^ 2 - 2 * a * (ah - a) = (ah - a) ^ 2 := by ring
      linarith [sq_nonneg (ah - a)]
    have hsq2 : 2 * b * (b - bh) - (h * v) ^ 2 ≤ b ^ 2 - bh ^ 2 := by
      have hid : b ^ 2 - bh ^ 2 - (2 * b * (b - bh) - (h * v) ^ 2) =
          (h * v) ^ 2 - (b - bh) ^ 2 := by ring
      have hbh_sq : (b - bh) ^ 2 ≤ (h * v) ^ 2 := by
        rw [← sq_abs (b - bh), sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) hbh_abs
      linarith
    have hlin : a * s₁ + b * s₂ ≤ uη + h * v / 2 := by
      have hs1_eq : (h * v) * s₁ = ah - a := mul_div_cancel₀ _ hhv_pos.ne'
      have hs2_eq : (h * v) * s₂ = b - bh := mul_div_cancel₀ _ hhv_pos.ne'
      have hlhs : 2 * (h * v) * (a * s₁ + b * s₂) = 2 * a * (ah - a) + 2 * b * (b - bh) := by
        linear_combination 2 * a * hs1_eq + 2 * b * hs2_eq
      exact le_of_mul_le_mul_left (a := 2 * (h * v)) (by linarith) (by positivity)
    have hub_tri : uη ≤ a + b := by
      have := dist_triangle y (γ t) z; rw [dist_comm (γ t) z] at this
      dsimp [uη, u, a, b]; linarith
    have hab_tri : |a - b| ≤ uη := by
      dsimp [a, b, uη, u]; rw [add_sub_add_right_eq_sub]
      exact (abs_dist_sub_le y z (γ t)).trans (by linarith)
    have hlp := rpow_linear_lp_le hα1_lt hα2 huη ha_pos hb_pos hub_tri hab_tri
      ((div_le_one hhv_pos).2 (le_of_abs_le hah_abs))
      ((div_le_one hhv_pos).2 (le_of_abs_le hbh_abs)) (by positivity) hlin
    have hah_close : |ah ^ (α - 1) - a ^ (α - 1)| < ε / (2 * α * v) :=
      hδ₁_lt (by
        rw [Real.dist_eq]
        exact hah_abs.trans_lt ((lt_div_iff₀ hv_pos).1 (hh.2.trans_le (min_le_left _ _))))
    have herr1 : α * (ah ^ (α - 1) - a ^ (α - 1)) * (ah - a) ≤ (ε / 2) * h := by
      calc α * (ah ^ (α - 1) - a ^ (α - 1)) * (ah - a)
          ≤ α * |ah ^ (α - 1) - a ^ (α - 1)| * |ah - a| := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _)) hα_pos.le
        _ ≤ α * (ε / (2 * α * v)) * (h * v) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hah_close.le hα_pos.le) hah_abs (abs_nonneg _)
              (by positivity)
        _ = (ε / 2) * h := by field_simp
    have herr2 : (α * v * (C_err * (h * v / 2))) * h ≤ (ε / 2) * h := by
      refine mul_le_mul_of_nonneg_right ?_ hh.1.le
      have := (lt_div_iff₀ (by positivity : 0 < α * v ^ 2 * C_err)).1
        (hh.2.trans_le (min_le_right _ _))
      linarith
    have hs1_eq : ah - a = s₁ * (h * v) := (div_mul_cancel₀ _ hhv_pos.ne').symm
    have hs2_eq : b - bh = s₂ * (h * v) := (div_mul_cancel₀ _ hhv_pos.ne').symm
    have hg_split : g (t + h) - g t ≤
        α * (a ^ (α - 1) * s₁ + b ^ (α - 1) * s₂) * (h * v) + (ε / 2) * h := by
      dsimp only [g]
      have hsplit : α * ah ^ (α - 1) * (ah - a) + α * b ^ (α - 1) * (b - bh) =
          α * (a ^ (α - 1) * s₁ + b ^ (α - 1) * s₂) * (h * v) +
            α * (ah ^ (α - 1) - a ^ (α - 1)) * (ah - a) := by
        linear_combination α * a ^ (α - 1) * hs1_eq + α * b ^ (α - 1) * hs2_eq
      linarith
    have hlp_mul :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlp hα_pos.le) hhv_pos.le
    calc g (t + h) - g t
        ≤ α * ((2 : ℝ) ^ (2 - α) * uη ^ (α - 1) + C_err * (h * v / 2)) * (h * v) +
            (ε / 2) * h := by linarith
      _ = M * h + (α * v * (C_err * (h * v / 2))) * h + (ε / 2) * h := by dsimp [M]; ring
      _ ≤ (M + ε) * h := by linarith
  let ηseq (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hrpow_lim (d : ℝ) {r : ℝ} (hr : 0 < r) (c : ℝ) :
      Tendsto (fun n ↦ (d + c * ηseq n) ^ r) atTop (𝓝 (d ^ r)) := by
    refine (Real.continuousAt_rpow_const d r (Or.inr hr.le)).tendsto.comp ?_
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := d)).add
        ((tendsto_const_nhds (x := c)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
  have hlhs_lim : Tendsto (fun n ↦
      (dist y p + ηseq n) ^ α - (dist z p + ηseq n) ^ α -
        (dist y q + ηseq n) ^ α + (dist z q + ηseq n) ^ α) atTop
      (𝓝 (dist y p ^ α - dist z p ^ α - dist y q ^ α + dist z q ^ α)) := by
    simpa only [one_mul] using
      (((hrpow_lim (dist y p) hα_pos 1).sub (hrpow_lim (dist z p) hα_pos 1)).sub
        (hrpow_lim (dist y q) hα_pos 1)).add (hrpow_lim (dist z q) hα_pos 1)
  have hrhs_lim : Tendsto (fun n ↦ α * (2 : ℝ) ^ (2 - α) * (u + 2 * ηseq n) ^ (α - 1) * v) atTop
      (𝓝 (α * (2 : ℝ) ^ (2 - α) * u ^ (α - 1) * v)) :=
    (tendsto_const_nhds.mul (hrpow_lim u (sub_pos.2 hα1_lt) 2)).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Eventually.of_forall fun n ↦ hreg (ηseq n) (by dsimp [ηseq]; positivity))

end QuadrupleInequalities

/-! ### Power-transformed comparison inequality along geodesics -/

section PowerGeodesic

private lemma rpow_mul_add_rpow_mul_le {u₁ u₂ v₁ v₂ s : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    u₁ ^ (1 - s) * v₁ ^ s + u₂ ^ (1 - s) * v₂ ^ s ≤ (u₁ + u₂) ^ (1 - s) * (v₁ + v₂) ^ s := by
  rcases hs0.eq_or_lt with rfl | hs_pos
  · simp
  rcases hs1.eq_or_lt with rfl | hs_lt
  · simp
  have h1s_pos : 0 < 1 - s := sub_pos.2 hs_lt
  rcases (add_nonneg hu₁ hu₂).eq_or_lt with hu0 | hu_pos
  · simp [show u₁ = 0 by linarith, show u₂ = 0 by linarith, Real.zero_rpow h1s_pos.ne']
  rcases (add_nonneg hv₁ hv₂).eq_or_lt with hv0 | hv_pos
  · simp [show v₁ = 0 by linarith, show v₂ = 0 by linarith, Real.zero_rpow hs_pos.ne']
  have ham1 := Real.geom_mean_le_arith_mean2_weighted h1s_pos.le hs_pos.le
    (div_nonneg hu₁ hu_pos.le) (div_nonneg hv₁ hv_pos.le) (sub_add_cancel 1 s)
  have ham2 := Real.geom_mean_le_arith_mean2_weighted h1s_pos.le hs_pos.le
    (div_nonneg hu₂ hu_pos.le) (div_nonneg hv₂ hv_pos.le) (sub_add_cancel 1 s)
  rw [Real.div_rpow hu₁ hu_pos.le, Real.div_rpow hv₁ hv_pos.le, div_mul_div_comm] at ham1
  rw [Real.div_rpow hu₂ hu_pos.le, Real.div_rpow hv₂ hv_pos.le, div_mul_div_comm] at ham2
  have hsum : (u₁ ^ (1 - s) * v₁ ^ s + u₂ ^ (1 - s) * v₂ ^ s) /
      ((u₁ + u₂) ^ (1 - s) * (v₁ + v₂) ^ s) ≤ 1 := by
    rw [add_div]
    refine (add_le_add ham1 ham2).trans_eq ?_
    have hU : u₁ / (u₁ + u₂) + u₂ / (u₁ + u₂) = 1 := by rw [← add_div, div_self hu_pos.ne']
    have hV : v₁ / (v₁ + v₂) + v₂ / (v₁ + v₂) = 1 := by rw [← add_div, div_self hv_pos.ne']
    linear_combination (1 - s) * hU + s * hV
  exact (div_le_one (mul_pos (Real.rpow_pos_of_pos hu_pos _)
    (Real.rpow_pos_of_pos hv_pos _))).1 hsum

/-- Power-transformed $\mathrm{CAT}(0)$ comparison inequality along a constant-speed minimizing
geodesic segment: for $\alpha \in [1, 2]$, $\delta \ge 0$, $t \in [0, 1]$, and $z \in X$,
$d(\gamma(t), z)^\alpha \le (1 + \delta)^{1 - \alpha / 2}
  ((1 - t)^{\alpha / 2} d(x_0, z)^\alpha + t^{\alpha / 2} d(x_1, z)^\alpha)
  - \delta^{1 - \alpha / 2} (t (1 - t) d(x_0, x_1)^2)^{\alpha / 2}$. -/
theorem dist_rpow_geodesic_le {X : Type*} [PseudoMetricSpace X] [TauCeti.IsCATZeroSpace X]
    {γ : ℝ → X} {x₀ x₁ : X} (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) {α δ t : ℝ}
    (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hδ : 0 ≤ δ) (ht : t ∈ Icc (0 : ℝ) 1) (z : X) :
    dist (γ t) z ^ α ≤
      (1 + δ) ^ (1 - α / 2) *
          ((1 - t) ^ (α / 2) * dist x₀ z ^ α + t ^ (α / 2) * dist x₁ z ^ α) -
        δ ^ (1 - α / 2) * (t * (1 - t) * dist x₀ x₁ ^ 2) ^ (α / 2) := by
  have hs0 : 0 < α / 2 := by linarith
  have hs1 : α / 2 ≤ 1 := by linarith
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hv₂ : 0 ≤ t * (1 - t) * dist x₀ x₁ ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 h1t) (sq_nonneg _)
  have hcn := hγ.dist_sq_le z ht
  rw [dist_comm z (γ t), dist_comm z x₀, dist_comm z x₁] at hcn
  have hholder := rpow_mul_add_rpow_mul_le zero_le_one hδ (sq_nonneg (dist (γ t) z)) hv₂
    hs0.le hs1
  have hrpow_sq (d : ℝ) (hd : 0 ≤ d) : (d ^ 2) ^ (α / 2) = d ^ α := by
    rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd]; congr 1; ring
  rw [Real.one_rpow, one_mul, hrpow_sq _ dist_nonneg] at hholder
  have hv_rpow : (dist (γ t) z ^ 2 + t * (1 - t) * dist x₀ x₁ ^ 2) ^ (α / 2) ≤
      (1 - t) ^ (α / 2) * dist x₀ z ^ α + t ^ (α / 2) * dist x₁ z ^ α := by
    calc (dist (γ t) z ^ 2 + t * (1 - t) * dist x₀ x₁ ^ 2) ^ (α / 2)
        ≤ ((1 - t) * dist x₀ z ^ 2 + t * dist x₁ z ^ 2) ^ (α / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) hs0.le
      _ ≤ ((1 - t) * dist x₀ z ^ 2) ^ (α / 2) + (t * dist x₁ z ^ 2) ^ (α / 2) :=
          Real.rpow_add_le_add_rpow (mul_nonneg h1t (sq_nonneg _)) (mul_nonneg ht.1 (sq_nonneg _))
            hs0.le hs1
      _ = (1 - t) ^ (α / 2) * dist x₀ z ^ α + t ^ (α / 2) * dist x₁ z ^ α := by
          rw [Real.mul_rpow h1t (sq_nonneg _), Real.mul_rpow ht.1 (sq_nonneg _),
            hrpow_sq _ dist_nonneg, hrpow_sq _ dist_nonneg]
  linarith [hholder.trans (mul_le_mul_of_nonneg_left hv_rpow (by positivity))]

end PowerGeodesic

/-! ### Quadratic Fréchet barycenters and Sturm's variance inequality on Hadamard spaces -/

section FrechetMeanGeneral

/-- If $y \mapsto d(x_0, y)^2$ is integrable under a finite Borel measure $P$ on a pseudometric
space, then $y \mapsto d(x, y)^2$ is integrable under $P$ for every $x \in X$. -/
theorem integrable_dist_sq_of_integrable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {x₀ : X}
    (h₀ : Integrable (fun y ↦ dist x₀ y ^ 2) P) (x : X) :
    Integrable (fun y ↦ dist x y ^ 2) P := by
  have hmeas : AEStronglyMeasurable (fun y ↦ dist x y ^ 2) P :=
    ((continuous_const.dist continuous_id).pow 2).measurable.aestronglyMeasurable
  refine ((integrable_const (2 * dist x x₀ ^ 2)).add (h₀.const_mul 2)).mono' hmeas
    (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have hsq1 : dist x y ^ 2 ≤ (dist x x₀ + dist x₀ y) ^ 2 := by
    rw [sq, sq]; exact mul_self_le_mul_self dist_nonneg (dist_triangle x x₀ y)
  have hsq2 : 2 * dist x x₀ ^ 2 + 2 * dist x₀ y ^ 2 - (dist x x₀ + dist x₀ y) ^ 2 =
      (dist x x₀ - dist x₀ y) ^ 2 := by ring
  linarith [sq_nonneg (dist x x₀ - dist x₀ y)]

private lemma integrable_dist_of_integrable_sq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {x : X}
    (hx : Integrable (fun y ↦ dist x y ^ 2) P) :
    Integrable (fun y ↦ dist x y) P := by
  have hmeas : AEStronglyMeasurable (fun y ↦ dist x y) P :=
    (continuous_const.dist continuous_id).measurable.aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hx).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg dist_nonneg]
  have hid : 1 + dist x y ^ 2 - 2 * dist x y = (dist x y - 1) ^ 2 := by ring
  linarith [sq_nonneg (dist x y - 1), dist_nonneg (x := x) (y := y)]

private lemma integral_linear_comb_dist_sq_ge {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    (hint : ∀ z : X, Integrable (fun y ↦ dist z y ^ 2) P) (q a b : X) (c₁ c₂ c₃ : ℝ)
    (hpt : ∀ y : X, dist q y ^ 2 ≤ c₁ * dist a y ^ 2 + c₂ * dist b y ^ 2 - c₃) :
    ∫ y, dist q y ^ 2 ∂P ≤
      c₁ * ∫ y, dist a y ^ 2 ∂P + c₂ * ∫ y, dist b y ^ 2 ∂P - c₃ := by
  have h1 : Integrable (fun y ↦ c₁ * dist a y ^ 2) P := (hint a).const_mul c₁
  have h2 : Integrable (fun y ↦ c₂ * dist b y ^ 2) P := (hint b).const_mul c₂
  have h12 : Integrable (fun y ↦ c₁ * dist a y ^ 2 + c₂ * dist b y ^ 2) P := h1.add h2
  have h3 : Integrable (fun _ : X ↦ c₃) P := integrable_const c₃
  have hle := integral_mono (hint q) (h12.sub h3) hpt
  have hrw : ∫ y, (c₁ * dist a y ^ 2 + c₂ * dist b y ^ 2 - c₃) ∂P =
      c₁ * ∫ y, dist a y ^ 2 ∂P + c₂ * ∫ y, dist b y ^ 2 ∂P - c₃ := by
    calc ∫ y, (c₁ * dist a y ^ 2 + c₂ * dist b y ^ 2 - c₃) ∂P
        = ∫ y, (c₁ * dist a y ^ 2 + c₂ * dist b y ^ 2) ∂P - ∫ _, c₃ ∂P := integral_sub h12 h3
      _ = (∫ y, c₁ * dist a y ^ 2 ∂P + ∫ y, c₂ * dist b y ^ 2 ∂P) - c₃ := by
          rw [integral_add h1 h2, integral_const, probReal_univ, one_smul]
      _ = c₁ * ∫ y, dist a y ^ 2 ∂P + c₂ * ∫ y, dist b y ^ 2 ∂P - c₃ := by
          rw [integral_const_mul, integral_const_mul]
  exact hle.trans_eq hrw

private lemma frechetPower_two_eq_ofReal_integral {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {P : Measure X} {x : X}
    (hx : Integrable (fun y ↦ dist x y ^ 2) P) :
    TauCeti.frechetPower 2 P x = ENNReal.ofReal (∫ y, dist x y ^ 2 ∂P) := by
  rw [TauCeti.frechetPower_def, ENNReal.toReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal hx (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun y ↦ by
    rw [edist_dist, ENNReal.rpow_ofNat, ENNReal.ofReal_pow dist_nonneg]

/-- Under finite second moment for a finite Borel measure $P$, a point $x_* \in X$ is a quadratic
Fréchet barycenter (`TauCeti.IsFrechetBarycenter 2 P x_*`) if and only if $x_*$ globally minimizes
the Bochner integral $x \mapsto \int d(x, y)^2\, dP(y)$. -/
theorem isFrechetBarycenter_two_iff_integral_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    (hP : ∃ x₀ : X, Integrable (fun y ↦ dist x₀ y ^ 2) P) (xStar : X) :
    TauCeti.IsFrechetBarycenter 2 P xStar ↔
      ∀ x : X, ∫ y, dist xStar y ^ 2 ∂P ≤ ∫ y, dist x y ^ 2 ∂P := by
  obtain ⟨x₀, hx₀⟩ := hP
  have hint (x : X) := integrable_dist_sq_of_integrable hx₀ x
  have hm (z : X) : AEMeasurable (fun y ↦ edist z y) P :=
    (continuous_const.edist continuous_id).measurable.aemeasurable
  rw [TauCeti.isFrechetBarycenter_iff_forall_frechetPower_le two_ne_zero ENNReal.ofNat_ne_top hm]
  have hfp (x : X) := frechetPower_two_eq_ofReal_integral (hint x)
  have hrad_ne_top : TauCeti.frechetRadius 2 P xStar ≠ ⊤ := fun htop ↦ by
    have hpow := TauCeti.frechetRadius_rpow_eq_frechetPower
      (p := 2) two_ne_zero ENNReal.ofNat_ne_top (hm xStar)
    rw [htop, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos zero_lt_two, hfp xStar] at hpow
    exact ENNReal.ofReal_ne_top hpow.symm
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨hrad_ne_top, fun x ↦ ?_⟩⟩
  · have hle := h.2 x; rw [hfp xStar, hfp x] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).1 hle
  · rw [hfp xStar, hfp x]; exact ENNReal.ofReal_le_ofReal (h x)

private lemma le_of_forall_Ioo_one_sub_mul_le {b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) * b ≤ c) : b ≤ c := by
  by_contra! hlt
  rcases hb.eq_or_lt with rfl | hb_pos
  · linarith [h (1 / 2) ⟨by norm_num, by norm_num⟩]
  set δ := b - c
  have hδ : 0 < δ := sub_pos.2 hlt
  set t := min (1 / 2) (δ / (2 * b))
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  have htb : t * b ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hb).trans_eq (by field_simp)
  linarith [h t ht]

/-- Sturm's variance inequality for any global minimizer $x_*$ of the second-moment functional of a
square-integrable Borel probability measure $P$ on a $\mathrm{CAT}(0)$ pseudometric space:
$d(x, x_*)^2 \le \int (d(x, y)^2 - d(x_*, y)^2)\, dP(y)$ for all $x \in X$. -/
theorem dist_sq_le_integral_sub_of_forall_integral_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TauCeti.IsCATZeroSpace X]
    {P : Measure X} [IsProbabilityMeasure P]
    (hP : ∃ x₀ : X, Integrable (fun y ↦ dist x₀ y ^ 2) P) {xStar : X}
    (hmin : ∀ z : X, ∫ y, dist xStar y ^ 2 ∂P ≤ ∫ y, dist z y ^ 2 ∂P) (x : X) :
    dist x xStar ^ 2 ≤ ∫ y, (dist x y ^ 2 - dist xStar y ^ 2) ∂P := by
  obtain ⟨x₀, hx₀⟩ := hP
  have hint (z : X) := integrable_dist_sq_of_integrable hx₀ z
  rw [integral_sub (hint x) (hint xStar), dist_comm x xStar]
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment xStar x
  refine le_of_forall_Ioo_one_sub_mul_le (sq_nonneg _) fun t ht ↦ ?_
  have hint_le := integral_linear_comb_dist_sq_ge hint (γ t) xStar x (1 - t) t
    (t * (1 - t) * dist xStar x ^ 2) fun y ↦ by
      have h := hγ.dist_sq_le y ⟨ht.1.le, ht.2.le⟩
      rw [dist_comm y (γ t), dist_comm y xStar, dist_comm y x] at h
      exact h
  have ht_mul : t * ((1 - t) * dist xStar x ^ 2) ≤
      t * (∫ y, dist x y ^ 2 ∂P - ∫ y, dist xStar y ^ 2 ∂P) := by linarith [hmin (γ t)]
  exact le_of_mul_le_mul_left ht_mul ht.1

private lemma continuous_integral_dist_sq {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {P : Measure X} [IsFiniteMeasure P] {x₀ : X}
    (hx₀ : Integrable (fun y ↦ dist x₀ y ^ 2) P) :
    Continuous (fun x : X ↦ ∫ y, dist x y ^ 2 ∂P) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  have hint_sq (x : X) := integrable_dist_sq_of_integrable hx₀ x
  have hint_d := integrable_dist_of_integrable_sq (hint_sq z)
  set I₁ := ∫ y, dist z y ∂P
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ dist_nonneg
  set C := P.real univ + 2 * I₁ + 1
  have hC : 0 < C := by dsimp [C]; linarith [measureReal_nonneg (μ := P) (s := univ)]
  set δ := min 1 (ε / C)
  refine ⟨δ, lt_min zero_lt_one (div_pos hε hC), fun x hxz ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hint_sq x) (hint_sq z)]
  have hpt (y : X) : ‖dist x y ^ 2 - dist z y ^ 2‖ ≤ dist x z ^ 2 + 2 * dist x z * dist z y := by
    rw [Real.norm_eq_abs]
    have habs : |dist x y - dist z y| ≤ dist x z := abs_dist_sub_le x z y
    have hsum : dist x y + dist z y ≤ dist x z + 2 * dist z y := by
      linarith [dist_triangle x z y]
    calc |dist x y ^ 2 - dist z y ^ 2|
        = |dist x y - dist z y| * (dist x y + dist z y) := by
          rw [show dist x y ^ 2 - dist z y ^ 2 = (dist x y - dist z y) * (dist x y + dist z y)
            by ring, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      _ ≤ dist x z * (dist x z + 2 * dist z y) :=
          mul_le_mul habs hsum (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
      _ = dist x z ^ 2 + 2 * dist x z * dist z y := by ring
  have hrhs1 : Integrable (fun _ : X ↦ dist x z ^ 2) P := integrable_const _
  have hrhs2 : Integrable (fun y ↦ 2 * dist x z * dist z y) P := hint_d.const_mul (2 * dist x z)
  have hle1 : |∫ y, (dist x y ^ 2 - dist z y ^ 2) ∂P| ≤
      ∫ y, ‖dist x y ^ 2 - dist z y ^ 2‖ ∂P := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun y ↦ dist x y ^ 2 - dist z y ^ 2)
  have hle2 : ∫ y, ‖dist x y ^ 2 - dist z y ^ 2‖ ∂P ≤
      P.real univ * dist x z ^ 2 + 2 * dist x z * I₁ :=
    (integral_mono (((hint_sq x).sub (hint_sq z)).norm) (hrhs1.add hrhs2) hpt).trans_eq <| by
      simp only [Pi.add_apply]
      rw [integral_add hrhs1 hrhs2, integral_const, smul_eq_mul, integral_const_mul]
  have hd_sq : dist x z ^ 2 ≤ dist x z := by
    simpa only [sq, mul_one] using
      mul_le_mul_of_nonneg_left (hxz.le.trans (min_le_left _ _)) dist_nonneg
  have hmul_C : dist x z * C < ε := (lt_div_iff₀ hC).1 (hxz.trans_le (min_le_right _ _))
  calc |∫ y, (dist x y ^ 2 - dist z y ^ 2) ∂P|
      ≤ P.real univ * dist x z ^ 2 + 2 * dist x z * I₁ := hle1.trans hle2
    _ ≤ P.real univ * dist x z + 2 * dist x z * I₁ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hd_sq measureReal_nonneg) _
    _ ≤ dist x z * C := by dsimp [C]; linarith [dist_nonneg (x := x) (y := z)]
    _ < ε := hmul_C

end FrechetMeanGeneral

section HadamardFrechetMean

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [TauCeti.IsCATZeroSpace X]

/-- Every Borel probability measure $P$ with finite second moment on a complete $\mathrm{CAT}(0)$
metric space admits a unique quadratic Fréchet mean minimizing $x \mapsto \int d(x, y)^2\, dP(y)$.
-/
theorem existsUnique_catZeroFrechetMean (P : Measure X) [IsProbabilityMeasure P]
    (hP : ∃ x₀ : X, Integrable (fun y ↦ dist x₀ y ^ 2) P) :
    ∃! xStar : X, ∀ x : X, ∫ y, dist xStar y ^ 2 ∂P ≤ ∫ y, dist x y ^ 2 ∂P := by
  obtain ⟨x₀, hx₀⟩ := hP
  have hint (x : X) := integrable_dist_sq_of_integrable hx₀ x
  let F (x : X) : ℝ := ∫ y, dist x y ^ 2 ∂P
  have hrng_ne : (range F).Nonempty := ⟨F x₀, x₀, rfl⟩
  have hrng_bdd : BddBelow (range F) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  set I := sInf (range F)
  have hI_le (x : X) : I ≤ F x := csInf_le hrng_bdd ⟨x, rfl⟩
  have hex_seq (n : ℕ) : ∃ x : X, F x < I + 1 / (n + 1 : ℝ) := by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (csInf_lt_iff hrng_bdd hrng_ne).1
      (lt_add_of_pos_right I (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
    exact ⟨x, hx⟩
  choose u hu using hex_seq
  have hdist_sq (j k : ℕ) : dist (u j) (u k) ^ 2 ≤ 2 * (F (u j) - I) + 2 * (F (u k) - I) := by
    let γ := TauCeti.catZeroGeodesic (u j) (u k)
    have hγ := TauCeti.isGeodesicSegment_catZeroGeodesic (u j) (u k)
    have hint_le := integral_linear_comb_dist_sq_ge hint (γ (1 / 2)) (u j) (u k) (1 / 2) (1 / 2)
      ((1 / 4 : ℝ) * dist (u j) (u k) ^ 2) fun y ↦ by
        have h := hγ.dist_sq_le y (t := 1 / 2) ⟨by norm_num, by norm_num⟩
        rw [dist_comm y (γ (1 / 2)), dist_comm y (u j), dist_comm y (u k)] at h
        linarith
    have hIm := hI_le (γ (1 / 2))
    dsimp only [F] at hIm ⊢
    linarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    have hbound (n : ℕ) (hn : N ≤ n) : F (u n) - I < ε ^ 2 / 4 := by
      have hN1 : (0 : ℝ) < N + 1 := by positivity
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have h1 : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le hN1 (by exact_mod_cast Nat.add_le_add_right hn 1)
      have h2 : 1 / (N + 1 : ℝ) < ε ^ 2 / 4 := by
        rw [div_lt_iff₀ hε2] at hN; rw [div_lt_div_iff₀ hN1 (by norm_num)]; linarith
      linarith [hu n]
    have hd_sq : dist (u j) (u k) ^ 2 < ε ^ 2 := by
      linarith [hdist_sq j k, hbound j hj, hbound k hk]
    by_contra! hge
    linarith [show ε ^ 2 ≤ dist (u j) (u k) ^ 2 by
      rw [sq, sq]; exact mul_self_le_mul_self hε.le hge]
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hF_lim1 : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F xStar)) :=
    (continuous_integral_dist_sq hx₀).continuousAt.tendsto.comp hxStar_lim
  have hF_lim2 : Tendsto (fun n ↦ F (u n)) atTop (𝓝 I) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ hI_le (u n)) fun n ↦ (hu n).le
    simpa only [add_zero] using
      (tendsto_const_nhds (x := I)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hmin : ∀ x : X, F xStar ≤ F x :=
    fun x ↦ (tendsto_nhds_unique hF_lim1 hF_lim2) ▸ hI_le x
  refine ⟨xStar, hmin, fun x' hx' ↦ ?_⟩
  have hvar := dist_sq_le_integral_sub_of_forall_integral_le ⟨x₀, hx₀⟩ hmin x'
  rw [integral_sub (hint x') (hint xStar)] at hvar
  have hd0 : dist x' xStar ≤ 0 :=
    le_of_sq_le_sq_nonneg le_rfl (by dsimp [F] at hx'; linarith [hx' xStar])
  exact dist_eq_zero.1 (le_antisymm hd0 dist_nonneg)

/-- The unique quadratic Fréchet mean $\bar{x}_P \in X$ of a square-integrable Borel probability
measure $P$ on a complete $\mathrm{CAT}(0)$ metric space. -/
noncomputable def catZeroFrechetMean (P : Measure X) [IsProbabilityMeasure P]
    (hP : ∃ x₀ : X, Integrable (fun y ↦ dist x₀ y ^ 2) P) : X :=
  (existsUnique_catZeroFrechetMean P hP).choose

/-- Definitional equality for `Metric.catZeroFrechetMean`. -/
theorem catZeroFrechetMean_def (P : Measure X) [IsProbabilityMeasure P]
    (hP : ∃ x₀ : X, Integrable (fun y ↦ dist x₀ y ^ 2) P) :
    catZeroFrechetMean P hP = (existsUnique_catZeroFrechetMean P hP).choose :=
  (rfl)

/-- `Metric.catZeroFrechetMean P hP` globally minimizes $x \mapsto \int d(x, y)^2\, dP(y)$. -/
theorem catZeroFrechetMean_spec (P : Measure X) [IsProbabilityMeasure P]
    (hP : ∃ x₀ : X, Integrable (fun y ↦ dist x₀ y ^ 2) P) (x : X) :
    ∫ y, dist (catZeroFrechetMean P hP) y ^ 2 ∂P ≤ ∫ y, dist x y ^ 2 ∂P :=
  (existsUnique_catZeroFrechetMean P hP).choose_spec.1 x

/-- Uniqueness characterization of `Metric.catZeroFrechetMean`: any global minimizer of
$x \mapsto \int d(x, y)^2\, dP(y)$ equals `Metric.catZeroFrechetMean P hP`. -/
theorem eq_catZeroFrechetMean_of_integral_le (P : Measure X) [IsProbabilityMeasure P]
    (hP : ∃ x₀ : X, Integrable (fun y ↦ dist x₀ y ^ 2) P) {xStar : X}
    (hmin : ∀ x : X, ∫ y, dist xStar y ^ 2 ∂P ≤ ∫ y, dist x y ^ 2 ∂P) :
    xStar = catZeroFrechetMean P hP :=
  (existsUnique_catZeroFrechetMean P hP).choose_spec.2 xStar hmin

/-- `Metric.catZeroFrechetMean P hP` is a quadratic Fréchet barycenter in the sense of
`TauCeti.IsFrechetBarycenter 2 P`. -/
theorem isFrechetBarycenter_two_catZeroFrechetMean (P : Measure X) [IsProbabilityMeasure P]
    (hP : ∃ x₀ : X, Integrable (fun y ↦ dist x₀ y ^ 2) P) :
    TauCeti.IsFrechetBarycenter 2 P (catZeroFrechetMean P hP) :=
  (isFrechetBarycenter_two_iff_integral_le hP _).2 (catZeroFrechetMean_spec P hP)

/-- Every square-integrable Borel probability measure $P$ on a complete $\mathrm{CAT}(0)$ metric
space admits a unique quadratic Fréchet barycenter `TauCeti.IsFrechetBarycenter 2 P`. -/
theorem existsUnique_isFrechetBarycenter_two (P : Measure X) [IsProbabilityMeasure P]
    (hP : ∃ x₀ : X, Integrable (fun y ↦ dist x₀ y ^ 2) P) :
    ∃! xStar : X, TauCeti.IsFrechetBarycenter 2 P xStar := by
  simp_rw [isFrechetBarycenter_two_iff_integral_le hP]
  exact existsUnique_catZeroFrechetMean P hP

/-- Sturm's variance inequality for `Metric.catZeroFrechetMean`: for every $x \in X$,
$d(x, \bar{x}_P)^2 \le \int (d(x, y)^2 - d(\bar{x}_P, y)^2)\, dP(y)$. -/
theorem dist_sq_catZeroFrechetMean_le_integral_sub (P : Measure X) [IsProbabilityMeasure P]
    (hP : ∃ x₀ : X, Integrable (fun y ↦ dist x₀ y ^ 2) P) (x : X) :
    dist x (catZeroFrechetMean P hP) ^ 2 ≤
      ∫ y, (dist x y ^ 2 - dist (catZeroFrechetMean P hP) y ^ 2) ∂P :=
  dist_sq_le_integral_sub_of_forall_integral_le hP (catZeroFrechetMean_spec P hP) x

end HadamardFrechetMean

/-! ### Non-vacuity, equality, and exponent sharpness witnesses -/

section Witnesses

/-- Non-tautology witness: the two-dimensional supremum-normed plane `Fin 2 → ℝ` does not satisfy
`Metric.IsMidpointNPCSpace`. -/
theorem not_isMidpointNPCSpace_pi_fin_two : ¬ IsMidpointNPCSpace (Fin 2 → ℝ) := by
  intro h
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1
  let x₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  let z₀ : Fin 2 → ℝ := fun _ ↦ 0
  let z₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
  obtain ⟨y, hy⟩ := h x₀ x₁
  have hd_x₀x₁ : dist x₀ x₁ = 2 := by
    refine le_antisymm ((dist_pi_le_iff zero_le_two).2 fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [x₀, x₁, Real.dist_eq]
    · have h1 := dist_le_pi_dist x₀ x₁ 1
      norm_num [x₀, x₁, Real.dist_eq] at h1
      exact h1
  have hd_le1 (z w : Fin 2 → ℝ) (h0 : dist (z 0) (w 0) ≤ 1) (h1 : dist (z 1) (w 1) ≤ 1) :
      dist z w ^ 2 ≤ 1 := by
    have hd : dist z w ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun i ↦ by
      fin_cases i
      · exact h0
      · exact h1
    simpa only [one_pow] using (sq_le_sq₀ dist_nonneg zero_le_one).2 hd
  have hy0 := hy z₀
  have hy1 := hy z₁
  rw [hd_x₀x₁] at hy0 hy1
  have hz₀_sq : dist z₀ y ^ 2 ≤ 0 := by
    linarith [hd_le1 z₀ x₀ (by norm_num [z₀, x₀, Real.dist_eq])
      (by norm_num [z₀, x₀, Real.dist_eq]),
      hd_le1 z₀ x₁ (by norm_num [z₀, x₁, Real.dist_eq]) (by norm_num [z₀, x₁, Real.dist_eq])]
  have hz₁_sq : dist z₁ y ^ 2 ≤ 0 := by
    linarith [hd_le1 z₁ x₀ (by norm_num [z₁, x₀, Real.dist_eq])
      (by norm_num [z₁, x₀, Real.dist_eq]),
      hd_le1 z₁ x₁ (by norm_num [z₁, x₁, Real.dist_eq]) (by norm_num [z₁, x₁, Real.dist_eq])]
  have hz₀y : z₀ = y := dist_eq_zero.1
    (le_antisymm (le_of_sq_le_sq_nonneg le_rfl (by linarith)) dist_nonneg)
  have hz₁y : z₁ = y := dist_eq_zero.1
    (le_antisymm (le_of_sq_le_sq_nonneg le_rfl (by linarith)) dist_nonneg)
  have h0 := congrFun (hz₀y.trans hz₁y.symm) 0
  norm_num [z₀, z₁] at h0

/-- Non-degenerate equality witness on `EuclideanSpace ℝ (Fin 2)`: collinear points achieve exact
equality in `Metric.dist_rpow_quadruple_le` at $\alpha = 2$. -/
theorem euclidean_fin2_dist_sq_quadruple_eq_witness :
    ∃ y z p q : EuclideanSpace ℝ (Fin 2),
      y ≠ z ∧ p ≠ q ∧
        dist y p ^ (2 : ℝ) - dist z p ^ (2 : ℝ) - dist y q ^ (2 : ℝ) + dist z q ^ (2 : ℝ) =
          (2 : ℝ) * (2 : ℝ) ^ (2 - (2 : ℝ)) * dist y z ^ ((2 : ℝ) - 1) * dist p q := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hsub1 : (2 : ℝ) • e - e = e := by rw [two_smul, add_sub_cancel_right]
  have hsub2 : e - (2 : ℝ) • e = -e := by rw [two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
  refine ⟨(2 : ℝ) • e, e, 0, (2 : ℝ) • e, ?_, ?_, ?_⟩
  · intro h
    have hnorm : ‖(2 : ℝ) • e - e‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [hsub1, he_norm] at hnorm
    norm_num at hnorm
  · intro h
    have hnorm : ‖(2 : ℝ) • e‖ = 0 := by rw [← h, norm_zero]
    rw [norm_smul, he_norm] at hnorm
    norm_num at hnorm
  · have hd1 : dist ((2 : ℝ) • e) 0 = 2 := by rw [dist_zero_right, norm_smul, he_norm]; norm_num
    have hd2 : dist e 0 = 1 := by rw [dist_zero_right, he_norm]
    have hd3 : dist ((2 : ℝ) • e) ((2 : ℝ) • e) = 0 := dist_self _
    have hd4 : dist e ((2 : ℝ) • e) = 1 := by rw [dist_eq_norm, hsub2, norm_neg, he_norm]
    have hd5 : dist ((2 : ℝ) • e) e = 1 := by rw [dist_comm, hd4]
    have hd6 : dist 0 ((2 : ℝ) • e) = 2 := by rw [dist_comm, hd1]
    rw [hd1, hd2, hd3, hd4, hd5, hd6]
    norm_num

/-- Sharpness witness on $\mathbb{R}$: the power quadruple inequality fails for exponent
$\alpha = 3 > 2$ at $(y, z, p, q) = (2, 1, 0, 2)$. -/
theorem not_dist_rpow_quadruple_le_three_real :
    ¬ (∀ y z p q : ℝ,
      dist y p ^ (3 : ℝ) - dist z p ^ (3 : ℝ) - dist y q ^ (3 : ℝ) + dist z q ^ (3 : ℝ) ≤
        (3 : ℝ) * (2 : ℝ) ^ (2 - (3 : ℝ)) * dist y z ^ ((3 : ℝ) - 1) * dist p q) := by
  intro h
  have hspec := h 2 1 0 2
  have hr3 (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := Real.rpow_ofNat x 3
  have hr2 (x : ℝ) : x ^ ((3 : ℝ) - 1) = x ^ (2 : ℕ) := by
    rw [show (3 : ℝ) - 1 = (2 : ℝ) by norm_num]; exact Real.rpow_ofNat x 2
  have hr_inv : (2 : ℝ) ^ (2 - (3 : ℝ)) = 1 / 2 := by
    rw [show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one, one_div]
  rw [hr3, hr3, hr3, hr3, hr2, hr_inv] at hspec
  norm_num [Real.dist_eq] at hspec

end Witnesses

end Metric

end
