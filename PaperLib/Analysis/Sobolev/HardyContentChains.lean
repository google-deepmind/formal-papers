module

public import PaperLib.Analysis.Sobolev.VisualBoundary
public import PaperLib.MeasureTheory.Geometric.BallHausdorffContent

import PaperLib.Analysis.Sobolev.WeightedHardyMaximal
import PaperLib.Analysis.Sobolev.WeightedHardyShift
import TauCeti.MeasureTheory.Integral.Average

/-!
# Chain Constructions for Weighted Hardy Hausdorff-Content Criteria

Under standard Lean axioms, this module constructs the cigar-curve and straight-line dyadic ball
chains that prove the Koskela–Lehrbäck visual-boundary criterion and Lehrbäck's boundary-density
criterion for weighted $(p, \beta)$-Hardy inequalities on proper open subsets of $\mathbb{R}^n$:

1. For $\beta < p - n + s$ with $s \le n$ and a lower bound on the $s$-dimensional open-ball
   Hausdorff content of the localized cigar visual boundary
   $v_x(c)\text{--}\partial\Omega \cap B(x, C_0\,\mathrm{dist}(x, \partial\Omega))$, chaining
   balls along the cigar curves yields a pointwise Hardy–Littlewood maximal bound and hence
   `AdmitsWeightedHardy Ω p β`.
2. For $\beta \le 0$ and $s \le n$, a straight-line dyadic chain to points of
   $\partial\Omega \cap B(x, 2\,\mathrm{dist}(x, \partial\Omega))$ establishes the weighted
   $(p, \beta)$-Hardy inequality under Lehrbäck's boundary-density hypothesis.
3. For general $\beta < p - n + s$ with $s \le n - 1$, combining the $\beta \le 0$ case at
   $(p - \beta, 0)$ with the weight-shifting reduction `admitsWeightedHardy_of_unweighted` proves
   Lehrbäck's full boundary-density criterion.

## Main results

* `PaperLib.MeasureTheory.koskelaLehrback_weightedHardy_of_visualBoundary`: Koskela–Lehrbäck's
  localized visual-boundary Hausdorff-content criterion for `AdmitsWeightedHardy Ω p β`.
* `PaperLib.MeasureTheory.lehrback_weightedHardy_of_hausdorffContent_of_nonpos`: Lehrbäck's
  boundary-density criterion for $\beta \le 0$ and $s \le n$.
* `PaperLib.MeasureTheory.lehrback_weightedHardy_of_hausdorffContent`: Lehrbäck's full
  boundary-density criterion for $\beta < p - n + s$ and $s \le n - 1$.

## References

* P. Koskela and J. Lehrbäck, "Weighted pointwise Hardy inequalities", *J. Lond. Math. Soc. (2)*
  **79**(3) (2009), 757–779, Theorem 1.4.
* J. Lehrbäck, "Weighted Hardy inequalities beyond Lipschitz domains", *Proc. Amer. Math. Soc.*
  **142**(5) (2014), 1705–1715, Theorem 1.2.
* H. Abbas, A. Azzouz, *Rectifiability of the straight visible boundary and the limits of
  segment-based Hardy criteria*, arXiv:2609.22407 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Algebraic, Pigeonhole, and Analytic Helpers -/

private lemma exists_maximal_exponent_pair {n : ℕ} {p s β : ℝ}
    (hp : 1 < p) (hs₁ : s ≤ (n : ℝ)) (hβ : β < p - (n : ℝ) + s) :
    ∃ q ε : ℝ, 1 ≤ q ∧ q < p ∧ 0 < ε ∧
      q * (1 - β / p - ε) = (n : ℝ) - s := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hns_nn : 0 ≤ (n : ℝ) - s := sub_nonneg.mpr hs₁
  have hpβ_gt : (n : ℝ) - s < p - β := by linarith
  have hpβ_pos : 0 < p - β := hns_nn.trans_lt hpβ_gt
  set θ : ℝ := β / p
  have h1θ_eq : 1 - θ = (p - β) / p := by dsimp [θ]; field_simp
  have h1θ_pos : 0 < 1 - θ := by rw [h1θ_eq]; exact div_pos hpβ_pos hp_pos
  have hdiv_lt : ((n : ℝ) - s) / (1 - θ) < p := by
    rw [div_lt_iff₀ h1θ_pos]
    calc
      (n : ℝ) - s < p - β := hpβ_gt
      _ = p * (1 - θ) := by rw [h1θ_eq]; field_simp
  set m : ℝ := max (1 : ℝ) (((n : ℝ) - s) / (1 - θ))
  have hm_lt : m < p := max_lt hp hdiv_lt
  set q : ℝ := (m + p) / 2
  have hm_lt_q : m < q := by dsimp [q]; linarith
  have h1_le_q : 1 ≤ q := (le_max_left _ _).trans hm_lt_q.le
  have hq_pos : 0 < q := zero_lt_one.trans_le h1_le_q
  have hdiv_lt_q : ((n : ℝ) - s) / (1 - θ) < q := (le_max_right _ _).trans_lt hm_lt_q
  have hns_lt_q : ((n : ℝ) - s) / q < 1 - θ := by
    rw [div_lt_iff₀ hq_pos]
    calc
      (n : ℝ) - s = (((n : ℝ) - s) / (1 - θ)) * (1 - θ) := by
          rw [div_mul_cancel₀ _ h1θ_pos.ne']
      _ < q * (1 - θ) := mul_lt_mul_of_pos_right hdiv_lt_q h1θ_pos
      _ = (1 - θ) * q := mul_comm _ _
  set ε : ℝ := 1 - θ - ((n : ℝ) - s) / q
  refine ⟨q, ε, h1_le_q, by dsimp [q]; linarith, sub_pos.mpr hns_lt_q, ?_⟩
  dsimp [ε, θ]; field_simp; ring

private lemma exists_le_of_sum_mul_le {N : ℕ} (hN : 0 < N)
    {M₀ : ℝ≥0∞} (hM₀_top : M₀ ≠ ⊤)
    {a b : ℕ → ℝ≥0∞} {w : ℕ → ℝ} {S : ℝ} (hS : 0 < S)
    (hw : ∀ m < N, 0 < w m)
    (hsum_w : ∑ m ∈ Finset.range N, w m ≤ S)
    (hM₀ : M₀ ≤ ∑ m ∈ Finset.range N, a m * b m) :
    ∃ m < N, M₀ ≤ ENNReal.ofReal (S / w m) * a m * b m := by
  by_cases hM₀_zero : M₀ = 0
  · refine ⟨0, hN, ?_⟩
    rw [hM₀_zero]
    exact zero_le
  · by_contra hnot
    push Not at hnot
    have hterm_lt : ∀ m ∈ Finset.range N,
        a m * b m < ENNReal.ofReal (w m / S) * M₀ := by
      intro m hm
      have hmn : m < N := Finset.mem_range.mp hm
      have hwm : 0 < w m := hw m hmn
      have hc_pos : 0 < ENNReal.ofReal (w m / S) :=
        ENNReal.ofReal_pos.mpr (div_pos hwm hS)
      have hmul := ENNReal.mul_lt_mul_right hc_pos.ne' ENNReal.ofReal_ne_top (hnot m hmn)
      have hcancel : ENNReal.ofReal (w m / S) * (ENNReal.ofReal (S / w m) * a m * b m) =
          a m * b m := by
        rw [mul_assoc (ENNReal.ofReal (S / w m)) (a m) (b m),
          ← mul_assoc (ENNReal.ofReal (w m / S)),
          ← ENNReal.ofReal_mul (div_pos hwm hS).le,
          div_mul_div_cancel₀ hS.ne', div_self hwm.ne', ENNReal.ofReal_one, one_mul]
      rwa [hcancel] at hmul
    have hfin_rhs : ∀ m ∈ Finset.range N,
        ENNReal.ofReal (w m / S) * M₀ ≠ ⊤ := fun m _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM₀_top
    have hterm_real : ∀ m ∈ Finset.range N,
        (a m * b m).toReal < (ENNReal.ofReal (w m / S) * M₀).toReal := fun m hm ↦
      ENNReal.toReal_strict_mono (hfin_rhs m hm) (hterm_lt m hm)
    have hfin_lhs : ∀ m ∈ Finset.range N, a m * b m ≠ ⊤ := fun m hm ↦
      ((hterm_lt m hm).trans_le (le_top : _ ≤ ⊤)).ne
    have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr hN⟩
    have hsum_real :
        (∑ m ∈ Finset.range N, a m * b m).toReal <
          (∑ m ∈ Finset.range N, ENNReal.ofReal (w m / S) * M₀).toReal := by
      rw [ENNReal.toReal_sum hfin_lhs, ENNReal.toReal_sum hfin_rhs]
      exact Finset.sum_lt_sum_of_nonempty hne hterm_real
    have hsum_lt :
        ∑ m ∈ Finset.range N, a m * b m <
          ∑ m ∈ Finset.range N, ENNReal.ofReal (w m / S) * M₀ :=
      (ENNReal.toReal_lt_toReal (ENNReal.sum_ne_top.mpr hfin_lhs)
        (ENNReal.sum_ne_top.mpr hfin_rhs)).mp hsum_real
    have hsum_rhs_le :
        ∑ m ∈ Finset.range N, ENNReal.ofReal (w m / S) * M₀ ≤ M₀ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun m hm ↦
        (div_pos (hw m (Finset.mem_range.mp hm)) hS).le)]
      have hdiv_le : ∑ m ∈ Finset.range N, w m / S ≤ 1 := by
        rw [← Finset.sum_div, div_le_one hS]
        exact hsum_w
      calc
        ENNReal.ofReal (∑ m ∈ Finset.range N, w m / S) * M₀
          ≤ ENNReal.ofReal 1 * M₀ := mul_le_mul_left (ENNReal.ofReal_le_ofReal hdiv_le) _
        _ = M₀ := by rw [ENNReal.ofReal_one, one_mul]
    exact (hM₀.trans_lt hsum_lt).not_ge hsum_rhs_le

private lemma fderiv_enorm_le_of_infDist_bounds {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) {a b : ℝ}
    (ha : 0 < a) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω)
    (hya : a ≤ Metric.infDist y (frontier Ω)) (hyb : Metric.infDist y (frontier Ω) ≤ b) :
    ‖fderiv ℝ u y‖ₑ ≤
      ENNReal.ofReal (max (a ^ (-θ)) (b ^ (-θ))) *
        (Set.indicator Ω (fun z ↦ ‖fderiv ℝ u z‖ₑ *
          ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ θ)) y) := by
  have hd_pos : 0 < Metric.infDist y (frontier Ω) :=
    Metric.infDist_frontier_pos hΩ_open hΩ_proper hy
  set d_y := Metric.infDist y (frontier Ω)
  have hrpow_le : d_y ^ (-θ) ≤ max (a ^ (-θ)) (b ^ (-θ)) := by
    by_cases hθ : 0 ≤ θ
    · exact (Real.rpow_le_rpow_of_nonpos ha hya (neg_nonpos.mpr hθ)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow hd_pos.le hyb (neg_nonneg.mpr (le_of_not_ge hθ))).trans
        (le_max_right _ _)
  have h1_le : 1 ≤ max (a ^ (-θ)) (b ^ (-θ)) * d_y ^ θ := by
    have hmul := mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hd_pos.le θ)
    rwa [← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero] at hmul
  rw [Set.indicator_of_mem hy]
  calc
    ‖fderiv ℝ u y‖ₑ = ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal 1 := by rw [ENNReal.ofReal_one, mul_one]
    _ ≤ ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (max (a ^ (-θ)) (b ^ (-θ)) * d_y ^ θ) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal h1_le) _
    _ = ENNReal.ofReal (max (a ^ (-θ)) (b ^ (-θ))) *
          (‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (d_y ^ θ)) := by
        rw [ENNReal.ofReal_mul ((Real.rpow_nonneg ha.le (-θ)).trans (le_max_left _ _))]
        ring

private lemma fderiv_enorm_le_of_dist_frontier_le_nonpos {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_sub : tsupport u ⊆ Ω)
    {θ b : ℝ} (hθ : θ ≤ 0) (hb : 0 < b)
    {ξ y : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ frontier Ω) (hyξ : dist y ξ ≤ b) :
    ‖fderiv ℝ u y‖ₑ ≤
      ENNReal.ofReal (b ^ (-θ)) *
        (Set.indicator Ω (fun z ↦ ‖fderiv ℝ u z‖ₑ *
          ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ θ)) y) := by
  by_cases hy : y ∈ Ω
  · have hd_pos : 0 < Metric.infDist y (frontier Ω) :=
      Metric.infDist_frontier_pos hΩ_open hΩ_proper hy
    have hd_le : Metric.infDist y (frontier Ω) ≤ b :=
      (Metric.infDist_le_dist_of_mem hξ).trans hyξ
    have hrpow_le : Metric.infDist y (frontier Ω) ^ (-θ) ≤ b ^ (-θ) :=
      Real.rpow_le_rpow hd_pos.le hd_le (neg_nonneg.mpr hθ)
    have h1_le : 1 ≤ b ^ (-θ) * Metric.infDist y (frontier Ω) ^ θ := by
      have hmul := mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hd_pos.le θ)
      rwa [← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero] at hmul
    rw [Set.indicator_of_mem hy]
    calc
      ‖fderiv ℝ u y‖ₑ = ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal 1 := by
          rw [ENNReal.ofReal_one, mul_one]
      _ ≤ ‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (b ^ (-θ) * Metric.infDist y (frontier Ω) ^ θ) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal h1_le) _
      _ = ENNReal.ofReal (b ^ (-θ)) *
            (‖fderiv ℝ u y‖ₑ * ENNReal.ofReal (Metric.infDist y (frontier Ω) ^ θ)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hb.le (-θ))]
          ring
  · have hy_tsupp : y ∉ tsupport u := fun hmem ↦ hy (hu_sub hmem)
    have hev : u =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hy_tsupp] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    rw [hev.fderiv_eq]
    simp

private lemma dist_le_of_hasUnitSpeedOn {E : Type*} [PseudoMetricSpace E]
    {γ : ℝ → E} {ℓ s t : ℝ} (hunit : HasUnitSpeedOn γ (Set.Icc 0 ℓ))
    (hs : s ∈ Set.Icc 0 ℓ) (ht : t ∈ Set.Icc 0 ℓ) (hst : s ≤ t) :
    dist (γ s) (γ t) ≤ t - s := by
  have hed : edist (γ s) (γ t) ≤ eVariationOn γ (Set.Icc 0 ℓ ∩ Set.Icc s t) :=
    eVariationOn.edist_le γ ⟨hs, le_rfl, hst⟩ ⟨ht, hst, le_rfl⟩
  have hvar : eVariationOn γ (Set.Icc 0 ℓ ∩ Set.Icc s t) = ENNReal.ofReal (t - s) := by
    simpa using hunit hs ht
  rw [hvar, edist_dist] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hst)).mp hed

private lemma enorm_setAverage_ball_le_sum_sub {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : ℕ → EuclideanSpace ℝ (Fin n)} {r : ℕ → ℝ} {N : ℕ}
    (hN_zero : ⨍ y in Metric.ball (z N) (r N), u y = 0) :
    ‖⨍ y in Metric.ball (z 0) (r 0), u y‖ₑ ≤
      ∑ m ∈ Finset.range N,
        ‖(⨍ y in Metric.ball (z m) (r m), u y) -
          (⨍ y in Metric.ball (z (m + 1)) (r (m + 1)), u y)‖ₑ := by
  let A : ℕ → ℝ := fun m ↦ ⨍ y in Metric.ball (z m) (r m), u y
  have htele : ∀ k : ℕ, ‖A 0 - A k‖ₑ ≤ ∑ m ∈ Finset.range k, ‖A m - A (m + 1)‖ₑ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : A 0 - A (k + 1) = (A 0 - A k) + (A k - A (k + 1)) := by ring
      rw [hsplit, Finset.sum_range_succ]
      exact (eNorm_add_le _ _).trans (add_le_add ih le_rfl)
  simpa only [A, hN_zero, sub_zero] using htele N

private lemma geom_sum_inv_two_rpow_le {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ ε) ^ k ≤ (1 - (1 / 2 : ℝ) ^ ε)⁻¹ := by
  have hq_pos : 0 < (1 / 2 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) ε
  have hq_lt : (1 / 2 : ℝ) ^ ε < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  rw [geom_sum_eq hq_lt.ne]
  have hpow_nn : 0 ≤ ((1 / 2 : ℝ) ^ ε) ^ K := by positivity
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ ε := sub_pos.mpr hq_lt
  rw [show (((1 / 2 : ℝ) ^ ε) ^ K - 1) / ((1 / 2 : ℝ) ^ ε - 1) =
      (1 - ((1 / 2 : ℝ) ^ ε) ^ K) / (1 - (1 / 2 : ℝ) ^ ε) by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hden_pos.le) (by linarith)

private lemma sum_range_mul_div (M_step K : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (K * M_step), f (i / M_step) =
      (M_step : ℝ) * ∑ k ∈ Finset.range K, f k := by
  rcases Nat.eq_zero_or_pos M_step with rfl | hM
  · simp
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hconst : ∑ j ∈ Finset.range M_step, f ((K * M_step + j) / M_step) =
        ∑ _j ∈ Finset.range M_step, f K := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j < M_step := Finset.mem_range.mp hj
      rw [show (K * M_step + j) / M_step = K by
        rw [Nat.mul_comm K M_step, Nat.mul_add_div hM, Nat.div_eq_of_lt hjM, add_zero]]
    rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma local_ball_average_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {α q : ℝ} (θ : ℝ) (hα : 4 ≤ α) (hq : 1 ≤ q) :
    ‖u x - ⨍ y in Metric.ball x (Metric.infDist x (frontier Ω) / α), u y‖ₑ ≤
      ENNReal.ofReal ((2 ^ (2 * n + 2) *
          max ((3 / 4 : ℝ) ^ (-θ)) ((5 / 4 : ℝ) ^ (-θ)) / α) *
          Metric.infDist x (frontier Ω) ^ (1 - θ)) *
        (TauCeti.maximalFunction volume
          (fun y ↦ (Set.indicator Ω (fun z ↦ ‖fderiv ℝ u z‖ₑ *
            ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ θ)) y) ^ q) x) ^ q⁻¹ := by
  set d := Metric.infDist x (frontier Ω)
  have hd_pos : 0 < d := Metric.infDist_frontier_pos hΩ_open hΩ_proper hx
  set r₀ := d / α
  have hα_pos : 0 < α := by linarith
  have hr₀_pos : 0 < r₀ := div_pos hd_pos hα_pos
  have hr₀_le : r₀ ≤ (1 / 4 : ℝ) * d := by
    dsimp [r₀]
    rw [div_eq_mul_inv, mul_comm d _, inv_eq_one_div]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hα) hd_pos.le
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    Set.indicator Ω fun z ↦
      ‖fderiv ℝ u z‖ₑ * ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ θ)
  set K₀ : ℝ := max ((3 / 4 : ℝ) ^ (-θ)) ((5 / 4 : ℝ) ^ (-θ))
  have hK₀_nn : 0 ≤ K₀ := (Real.rpow_nonneg (by norm_num) (-θ)).trans (le_max_left _ _)
  have hgrad : ∀ y ∈ Metric.ball x r₀,
      ‖fderiv ℝ u y‖ₑ ≤ ENNReal.ofReal (K₀ * d ^ (-θ)) * g y := by
    intro y hy
    have hxy : dist x y < r₀ := by simpa only [Metric.mem_ball, dist_comm] using hy
    have hyx : dist y x < r₀ := Metric.mem_ball.mp hy
    have hy_mem : y ∈ Ω :=
      Metric.ball_subset_of_le_infDist_frontier hΩ_open hx (hr₀_le.trans (by linarith)) hy
    have hya : (3 / 4 : ℝ) * d ≤ Metric.infDist y (frontier Ω) := by
      have htri := Metric.infDist_le_infDist_add_dist (s := frontier Ω) (x := x) (y := y)
      linarith
    have hyb : Metric.infDist y (frontier Ω) ≤ (5 / 4 : ℝ) * d := by
      have htri := Metric.infDist_le_infDist_add_dist (s := frontier Ω) (x := y) (y := x)
      linarith
    have hbound := fderiv_enorm_le_of_infDist_bounds hΩ_open hΩ_proper u θ
      (by positivity : 0 < (3 / 4 : ℝ) * d) hy_mem hya hyb
    have hmax_eq : max (((3 / 4 : ℝ) * d) ^ (-θ)) (((5 / 4 : ℝ) * d) ^ (-θ)) = K₀ * d ^ (-θ) := by
      rw [Real.mul_rpow (by norm_num) hd_pos.le, Real.mul_rpow (by norm_num) hd_pos.le,
        ← max_mul_of_nonneg _ _ (Real.rpow_nonneg hd_pos.le (-θ))]
    rwa [hmax_eq] at hbound
  have hmax := enorm_sub_setAverage_ball_le_maximal hr₀_pos (hu_diff.of_le (by simp)) hq
    (mul_nonneg hK₀_nn (Real.rpow_nonneg hd_pos.le (-θ))) hgrad
  refine hmax.trans_eq ?_
  congr 2
  have hd_comb : d ^ (-θ) * d = d ^ (1 - θ) := by
    conv_lhs => rhs; rw [← Real.rpow_one d]
    rw [← Real.rpow_add hd_pos]
    congr 1
    ring
  dsimp [r₀, K₀]
  rw [← hd_comb]
  ring

private lemma exists_pow_half_mul_ball_compl_tsupport {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_sub : tsupport u ⊆ Ω)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ_fr : ξ ∈ frontier Ω)
    {c₀ : ℝ} :
    ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧
      Metric.ball ξ δ ⊆ (tsupport u)ᶜ ∧ (1 / 2 : ℝ) ^ K * c₀ < δ := by
  have hξ_not_Ω : ξ ∉ Ω := (hΩ_open.frontier_eq ▸ hξ_fr).2
  have hξ_not_tsupp : ξ ∉ tsupport u := fun hmem ↦ hξ_not_Ω (hu_sub hmem)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp (isClosed_tsupport u).isOpen_compl ξ hξ_not_tsupp
  have htend : Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) ^ K * c₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const c₀
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) δ hδ_pos
  have hK_lt : (1 / 2 : ℝ) ^ K * c₀ < δ := by
    have h := (hK K le_rfl)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  exact ⟨δ, K, hδ_pos, hδ_sub, hK_lt⟩

private lemma setAverage_eq_zero_of_ball_subset_compl_tsupport {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hsub : Metric.ball z r ⊆ (tsupport u)ᶜ) :
    ⨍ y in Metric.ball z r, u y = 0 := by
  rw [setAverage_eq, setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
    image_eq_zero_of_notMem_tsupport (hsub hy), smul_zero]

private lemma pointwise_maximal_of_chain {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    {x : EuclideanSpace ℝ (Fin n)} {d s q θ ε C_E Λ R_max R₁ R_rat K_w S_max r₀ K₁ : ℝ}
    (hd_pos : 0 < d) (hq : 1 ≤ q) (hC_E : 0 < C_E) (hΛ : 1 ≤ Λ)
    (hR₁ : 0 < R₁) (hK_w : 0 < K_w) (hR_rat : 0 < R_rat) (hS_max : 0 < S_max)
    (hK₁ : 0 < K₁) (h_exp : q * (1 - θ - ε) = (n : ℝ) - s)
    {E : Set (EuclideanSpace ℝ (Fin n))}
    (hE : ENNReal.ofReal (C_E * d ^ s) ≤ ballHausdorffContent s E)
    (hlocal : ‖u x - ⨍ y in Metric.ball x r₀, u y‖ₑ ≤
      ENNReal.ofReal (K₁ * d ^ (1 - θ)) *
        (TauCeti.maximalFunction volume
          (fun y ↦ (Set.indicator Ω (fun z ↦ ‖fderiv ℝ u z‖ₑ *
            ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ θ)) y) ^ q) x) ^ q⁻¹)
    (hchain : ∀ ξ ∈ E, ∃ (z : ℕ → EuclideanSpace ℝ (Fin n)) (r ρ : ℕ → ℝ) (N : ℕ),
      0 < N ∧ z 0 = x ∧ r 0 = r₀ ∧ (⨍ y in Metric.ball (z N) (r N), u y = 0) ∧
      (∑ m ∈ Finset.range N, (ρ m / d) ^ ε ≤ S_max) ∧
      (∀ m : ℕ, 0 < r m ∧ 0 < ρ m ∧ ρ m ≤ R_max * d ∧
        Metric.ball (z m) (r m) ⊆ Metric.ball (z m) (ρ m) ∧
        Metric.ball (z (m + 1)) (r (m + 1)) ⊆ Metric.ball (z m) (ρ m) ∧
        ρ m / r m ≤ R_rat ∧ ρ m / r (m + 1) ≤ R_rat ∧
        ξ ∈ Metric.ball (z m) (Λ * ρ m) ∧
        Metric.ball (z m) (ρ m) ⊆ Metric.ball x (R₁ * d) ∧
        ∀ y ∈ Metric.ball (z m) (ρ m),
          ‖fderiv ℝ u y‖ₑ ≤
            ENNReal.ofReal (K_w * ρ m ^ (-θ)) *
              (Set.indicator Ω (fun z ↦ ‖fderiv ℝ u z‖ₑ *
                ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ θ)) y))) :
    ‖u x‖ₑ ≤ ENNReal.ofReal ((K₁ +
        (2 * R_rat ^ n * 2 ^ (n + 1) * K_w * S_max) *
          ((5 * Λ) ^ s * R₁ ^ n / C_E) ^ q⁻¹) * d ^ (1 - θ)) *
      (TauCeti.maximalFunction volume
        (fun y ↦ (Set.indicator Ω (fun z ↦ ‖fderiv ℝ u z‖ₑ *
          ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ θ)) y) ^ q) x) ^ q⁻¹ := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    Set.indicator Ω fun z ↦
      ‖fderiv ℝ u z‖ₑ * ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ θ)
  set C_step : ℝ := 2 * R_rat ^ n * 2 ^ (n + 1) * K_w
  have hC_step_pos : 0 < C_step := by positivity
  set A : ℝ := C_step * S_max
  have hA_pos : 0 < A := mul_pos hC_step_pos hS_max
  set K₂ : ℝ := A * ((5 * Λ) ^ s * R₁ ^ n / C_E) ^ q⁻¹
  set M₀ : ℝ≥0∞ := ‖⨍ y in Metric.ball x r₀, u y‖ₑ
  have hball_fam : ∀ ξ ∈ E, ∃ (z₀ : EuclideanSpace ℝ (Fin n)) (ρ₀ : ℝ),
      0 < ρ₀ ∧ ρ₀ ≤ R_max * d ∧
      ξ ∈ Metric.ball z₀ (Λ * ρ₀) ∧
      Metric.ball z₀ ρ₀ ⊆ Metric.ball x (R₁ * d) ∧
      M₀ ≤ ENNReal.ofReal (A * d ^ ε * ρ₀ ^ (1 - θ - ε)) *
        ⨍⁻ y in Metric.ball z₀ ρ₀, g y := by
    intro ξ hξ
    obtain ⟨z, r, ρ, N, hN_pos, hz0, hr0, hBN_zero, hsum_w, hm_props⟩ := hchain ξ hξ
    have htele : M₀ ≤ ∑ m ∈ Finset.range N,
        ‖(⨍ y in Metric.ball (z m) (r m), u y) -
          (⨍ y in Metric.ball (z (m + 1)) (r (m + 1)), u y)‖ₑ := by
      dsimp [M₀]
      rw [← hz0, ← hr0]
      exact enorm_setAverage_ball_le_sum_sub hBN_zero
    have hstep_le : ∀ m : ℕ,
        ‖(⨍ y in Metric.ball (z m) (r m), u y) -
          (⨍ y in Metric.ball (z (m + 1)) (r (m + 1)), u y)‖ₑ ≤
          ENNReal.ofReal (C_step * ρ m ^ (1 - θ)) * ⨍⁻ y in Metric.ball (z m) (ρ m), g y := by
      intro m
      rcases hm_props m with
        ⟨hrm_pos, hρm_pos, _, hsub_m, hsub_m1, hrat_m, hrat_m1, _, _, hgrad_m⟩
      have hosc := enorm_setAverage_sub_setAverage_le_of_subset_ball
        hrm_pos (hm_props (m + 1)).1 hρm_pos hsub_m hsub_m1 (hu_diff.of_le (by simp))
      have hrat_bound : ((ρ m / r m) ^ n + (ρ m / r (m + 1)) ^ n) * (2 ^ (n + 1) * ρ m) ≤
          2 * R_rat ^ n * 2 ^ (n + 1) * ρ m := by
        have h1 : (ρ m / r m) ^ n ≤ R_rat ^ n :=
          pow_le_pow_left₀ (div_nonneg hρm_pos.le hrm_pos.le) hrat_m n
        have h2 : (ρ m / r (m + 1)) ^ n ≤ R_rat ^ n :=
          pow_le_pow_left₀ (div_nonneg hρm_pos.le (hm_props (m + 1)).1.le) hrat_m1 n
        have h3 : (ρ m / r m) ^ n + (ρ m / r (m + 1)) ^ n ≤ 2 * R_rat ^ n := by linarith
        calc
          ((ρ m / r m) ^ n + (ρ m / r (m + 1)) ^ n) * (2 ^ (n + 1) * ρ m)
            ≤ (2 * R_rat ^ n) * (2 ^ (n + 1) * ρ m) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = 2 * R_rat ^ n * 2 ^ (n + 1) * ρ m := by ring
      have hlavg : ⨍⁻ y in Metric.ball (z m) (ρ m), ‖fderiv ℝ u y‖ₑ ≤
          ENNReal.ofReal (K_w * ρ m ^ (-θ)) * ⨍⁻ y in Metric.ball (z m) (ρ m), g y := by
        calc
          ⨍⁻ y in Metric.ball (z m) (ρ m), ‖fderiv ℝ u y‖ₑ
            ≤ ⨍⁻ y in Metric.ball (z m) (ρ m), ENNReal.ofReal (K_w * ρ m ^ (-θ)) * g y := by
              refine laverage_mono_ae ?_
              filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
              exact hgrad_m y hy
          _ = ENNReal.ofReal (K_w * ρ m ^ (-θ)) * ⨍⁻ y in Metric.ball (z m) (ρ m), g y :=
              TauCeti.laverage_const_mul ENNReal.ofReal_ne_top g
      calc
        ‖(⨍ y in Metric.ball (z m) (r m), u y) -
            (⨍ y in Metric.ball (z (m + 1)) (r (m + 1)), u y)‖ₑ
          ≤ ENNReal.ofReal (((ρ m / r m) ^ n + (ρ m / r (m + 1)) ^ n) * (2 ^ (n + 1) * ρ m)) *
              ⨍⁻ y in Metric.ball (z m) (ρ m), ‖fderiv ℝ u y‖ₑ := hosc
        _ ≤ ENNReal.ofReal (2 * R_rat ^ n * 2 ^ (n + 1) * ρ m) *
              (ENNReal.ofReal (K_w * ρ m ^ (-θ)) * ⨍⁻ y in Metric.ball (z m) (ρ m), g y) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hrat_bound) hlavg
        _ = ENNReal.ofReal (C_step * ρ m ^ (1 - θ)) * ⨍⁻ y in Metric.ball (z m) (ρ m), g y := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have hρ_pow : ρ m * ρ m ^ (-θ) = ρ m ^ (1 - θ) := by
              conv_lhs => lhs; rw [← Real.rpow_one (ρ m)]
              rw [← Real.rpow_add hρm_pos, sub_eq_add_neg]
            dsimp [C_step]
            rw [← hρ_pow]
            ring
    have hM₀_sum : M₀ ≤ ∑ m ∈ Finset.range N,
        ENNReal.ofReal (C_step * ρ m ^ (1 - θ)) * ⨍⁻ y in Metric.ball (z m) (ρ m), g y :=
      htele.trans (Finset.sum_le_sum fun m _ ↦ hstep_le m)
    have hw_pos : ∀ m < N, 0 < (ρ m / d) ^ ε := fun m _ ↦
      Real.rpow_pos_of_pos (div_pos (hm_props m).2.1 hd_pos) ε
    obtain ⟨m, _, hm_bound⟩ :=
      exists_le_of_sum_mul_le hN_pos eNorm_ne_top hS_max hw_pos hsum_w hM₀_sum
    rcases hm_props m with ⟨_, hρm_pos, hρm_le, _, _, _, _, hξm, hsub_m_big, _⟩
    refine ⟨z m, ρ m, hρm_pos, hρm_le, hξm, hsub_m_big, hm_bound.trans_eq ?_⟩
    congr 1
    rw [← ENNReal.ofReal_mul (div_pos hS_max (Real.rpow_pos_of_pos
      (div_pos hρm_pos hd_pos) ε)).le]
    congr 1
    have hdiv_rpow : (ρ m / d) ^ ε = ρ m ^ ε / d ^ ε :=
      Real.div_rpow hρm_pos.le hd_pos.le ε
    have hrpow_sub : ρ m ^ (1 - θ) / ρ m ^ ε = ρ m ^ (1 - θ - ε) := by
      rw [← Real.rpow_sub hρm_pos]
    dsimp [A]
    rw [hdiv_rpow, ← hrpow_sub]
    field_simp
  have havg_bound : M₀ ≤ ENNReal.ofReal (K₂ * d ^ (1 - θ)) *
      (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ q⁻¹ :=
    enorm_le_of_hausdorffContent_ball_family
      hd_pos hq hC_E hΛ hR₁ hA_pos h_exp hE hball_fam
  have htri : ‖u x‖ₑ ≤ ‖u x - ⨍ y in Metric.ball x r₀, u y‖ₑ + M₀ := by
    have hsplit : u x = (u x - ⨍ y in Metric.ball x r₀, u y) + ⨍ y in Metric.ball x r₀, u y := by
      ring
    conv_lhs => rw [hsplit]
    exact eNorm_add_le _ _
  calc
    ‖u x‖ₑ ≤ ‖u x - ⨍ y in Metric.ball x r₀, u y‖ₑ + M₀ := htri
    _ ≤ ENNReal.ofReal (K₁ * d ^ (1 - θ)) *
          (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ q⁻¹ +
        ENNReal.ofReal (K₂ * d ^ (1 - θ)) *
          (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ q⁻¹ := add_le_add hlocal havg_bound
    _ = ENNReal.ofReal ((K₁ + K₂) * d ^ (1 - θ)) *
          (TauCeti.maximalFunction volume (fun y ↦ g y ^ q) x) ^ q⁻¹ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-! ### 2. Part A: Cigar Visual Boundary Chain (Koskela–Lehrbäck) -/

private noncomputable def cigarN₀ (c C₀ : ℝ) : ℕ :=
  Nat.ceil (8 * c ^ 2 * C₀) + 1

private noncomputable def cigarStep (c : ℝ) : ℕ :=
  Nat.ceil (8 * c) + 1

private noncomputable def cigarTime (c C₀ ℓ : ℝ) (m : ℕ) : ℝ :=
  if m ≤ cigarN₀ c C₀ then
    (m : ℝ) / (cigarN₀ c C₀ : ℝ) * (ℓ / 2)
  else
    (ℓ - (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2)) +
      (((m - (cigarN₀ c C₀ + 1)) % cigarStep c : ℕ) : ℝ) / (cigarStep c : ℝ) *
        ((1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c + 1) * (ℓ / 2))

private noncomputable def cigarRad (d c C₀ ℓ : ℝ) (m : ℕ) : ℝ :=
  if m ≤ cigarN₀ c C₀ then d / (8 * c)
  else (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2) / (8 * c)

private noncomputable def cigarAmbRad (d c C₀ ℓ : ℝ) (m : ℕ) : ℝ :=
  if m = cigarN₀ c C₀ then 2 * cigarRad d c C₀ ℓ (cigarN₀ c C₀ + 1)
  else 2 * cigarRad d c C₀ ℓ m

private lemma cigarN₀_pos (c C₀ : ℝ) : 0 < cigarN₀ c C₀ := Nat.succ_pos _

private lemma cigarStep_pos (c : ℝ) : 0 < cigarStep c := Nat.succ_pos _

private lemma cigarTime_of_le {c C₀ ℓ : ℝ} {m : ℕ} (hm : m ≤ cigarN₀ c C₀) :
    cigarTime c C₀ ℓ m = (m : ℝ) / (cigarN₀ c C₀ : ℝ) * (ℓ / 2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hm h

private lemma cigarTime_of_gt {c C₀ ℓ : ℝ} {m : ℕ} (hm : cigarN₀ c C₀ < m) :
    cigarTime c C₀ ℓ m =
      (ℓ - (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2)) +
        (((m - (cigarN₀ c C₀ + 1)) % cigarStep c : ℕ) : ℝ) / (cigarStep c : ℝ) *
          ((1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c + 1) * (ℓ / 2)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hm)

private lemma cigarRad_of_le {d c C₀ ℓ : ℝ} {m : ℕ} (hm : m ≤ cigarN₀ c C₀) :
    cigarRad d c C₀ ℓ m = d / (8 * c) := ite_eq_left_iff.mpr fun h ↦ absurd hm h

private lemma cigarRad_of_gt {d c C₀ ℓ : ℝ} {m : ℕ} (hm : cigarN₀ c C₀ < m) :
    cigarRad d c C₀ ℓ m =
      (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2) / (8 * c) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hm)

private lemma cigarAmbRad_at_N₀ {d c C₀ ℓ : ℝ} :
    cigarAmbRad d c C₀ ℓ (cigarN₀ c C₀) = ℓ / (8 * c) := by
  rw [cigarAmbRad, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    cigarRad_of_gt (Nat.lt_succ_self _), Nat.sub_self, Nat.zero_div, pow_zero, one_mul]; ring

private lemma cigarAmbRad_ne {d c C₀ ℓ : ℝ} {m : ℕ} (hm : m ≠ cigarN₀ c C₀) :
    cigarAmbRad d c C₀ ℓ m = 2 * cigarRad d c C₀ ℓ m := ite_eq_right_iff.mpr fun h ↦ absurd h hm

private lemma cigarTime_zero {c C₀ ℓ : ℝ} : cigarTime c C₀ ℓ 0 = 0 := by
  rw [cigarTime_of_le (Nat.zero_le _), Nat.cast_zero, zero_div, zero_mul]

private lemma cigarRad_zero {d c C₀ ℓ : ℝ} : cigarRad d c C₀ ℓ 0 = d / (8 * c) :=
  cigarRad_of_le (Nat.zero_le _)

private lemma cigarTime_N₀ {c C₀ ℓ : ℝ} : cigarTime c C₀ ℓ (cigarN₀ c C₀) = ℓ / 2 := by
  rw [cigarTime_of_le le_rfl, div_self (Nat.cast_ne_zero.mpr (cigarN₀_pos c C₀).ne'), one_mul]

private lemma cigarTime_N₀_add_one {c C₀ ℓ : ℝ} :
    cigarTime c C₀ ℓ (cigarN₀ c C₀ + 1) = ℓ / 2 := by
  rw [cigarTime_of_gt (Nat.lt_succ_self _), Nat.sub_self, Nat.zero_div, Nat.zero_mod,
    pow_zero, one_mul, Nat.cast_zero, zero_div, zero_mul, add_zero]; ring

private lemma cigarTime_mem_Icc {c C₀ ℓ : ℝ} (hℓ : 0 ≤ ℓ) (m : ℕ) :
    cigarTime c C₀ ℓ m ∈ Set.Icc 0 ℓ := by
  by_cases hm : m ≤ cigarN₀ c C₀
  · have hdiv_le : (m : ℝ) / (cigarN₀ c C₀ : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (cigarN₀_pos c C₀))).mpr (Nat.cast_le.mpr hm)
    rw [cigarTime_of_le hm]; exact ⟨by positivity, by nlinarith⟩
  · rw [cigarTime_of_gt (not_le.mp hm)]
    set k := (m - (cigarN₀ c C₀ + 1)) / cigarStep c
    set j := (m - (cigarN₀ c C₀ + 1)) % cigarStep c
    have hM_pos : 0 < cigarStep c := cigarStep_pos c
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hdiv_lt : (j : ℝ) / (cigarStep c : ℝ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr hM_pos)).mpr (Nat.cast_lt.mpr (Nat.mod_lt _ hM_pos))
    have hpow1 : (1 / 2 : ℝ) ^ (k + 1) * (ℓ / 2) ≤ (1 / 2 : ℝ) ^ k * (ℓ / 2) := by
      rw [pow_succ']; linarith [show 0 ≤ (1 / 2 : ℝ) ^ k * (ℓ / 2) by positivity]
    have h1 : 0 ≤ ℓ - (1 / 2 : ℝ) ^ k * (ℓ / 2) := by nlinarith
    have h2 : 0 ≤ (j : ℝ) / (cigarStep c : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * (ℓ / 2)) := by
      positivity
    have h3 : (j : ℝ) / (cigarStep c : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * (ℓ / 2)) ≤
        1 * ((1 / 2 : ℝ) ^ (k + 1) * (ℓ / 2)) :=
      mul_le_mul_of_nonneg_right hdiv_lt.le (by positivity)
    exact ⟨by linarith, by linarith⟩

private lemma cigarTime_step_bounds {c C₀ ℓ : ℝ} (hc : 1 ≤ c) (hC₀ : 2 ≤ C₀)
    (hℓ : 0 < ℓ) (m : ℕ) :
    cigarTime c C₀ ℓ m ≤ cigarTime c C₀ ℓ (m + 1) ∧
      cigarTime c C₀ ℓ (m + 1) - cigarTime c C₀ ℓ m ≤
        if m < cigarN₀ c C₀ then (1 / (8 * c ^ 2 * C₀)) * (ℓ / 2)
        else if m = cigarN₀ c C₀ then 0
        else (1 / (8 * c)) *
          ((1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c + 1) * (ℓ / 2)) := by
  have hN₀_ge : 8 * c ^ 2 * C₀ ≤ (cigarN₀ c C₀ : ℝ) := by
    unfold cigarN₀; exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hM_ge : 8 * c ≤ (cigarStep c : ℝ) := by
    unfold cigarStep; exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have h8c2C₀_pos : 0 < 8 * c ^ 2 * C₀ := by positivity
  have h8c_pos : 0 < 8 * c := by positivity
  by_cases hm_lt : m < cigarN₀ c C₀
  · have hdiff : cigarTime c C₀ ℓ (m + 1) - cigarTime c C₀ ℓ m =
        (1 / (cigarN₀ c C₀ : ℝ)) * (ℓ / 2) := by
      rw [cigarTime_of_le hm_lt, cigarTime_of_le hm_lt.le, Nat.cast_succ]
      ring
    refine ⟨by linarith [show (0 : ℝ) ≤ (1 / (cigarN₀ c C₀ : ℝ)) * (ℓ / 2) by positivity], ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm_lt h), hdiff]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le h8c2C₀_pos hN₀_ge) (by positivity)
  · by_cases hm_eq : m = cigarN₀ c C₀
    · subst hm_eq
      have h0 : cigarTime c C₀ ℓ (cigarN₀ c C₀ + 1) - cigarTime c C₀ ℓ (cigarN₀ c C₀) = 0 := by
        rw [cigarTime_N₀, cigarTime_N₀_add_one, sub_self]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm_lt),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h0]
      exact ⟨by linarith, le_refl 0⟩
    · have hm_gt : cigarN₀ c C₀ < m := lt_of_le_of_ne (not_lt.mp hm_lt) (Ne.symm hm_eq)
      have hm1_gt : cigarN₀ c C₀ < m + 1 := lt_trans hm_gt (Nat.lt_succ_self m)
      set q := m - (cigarN₀ c C₀ + 1)
      have hq_def : m - (cigarN₀ c C₀ + 1) = q := rfl
      have hq1 : m + 1 - (cigarN₀ c C₀ + 1) = q + 1 := by omega
      have hM_pos : 0 < cigarStep c := cigarStep_pos c
      have hM_real : (0 : ℝ) < cigarStep c := Nat.cast_pos.mpr hM_pos
      have hdiv_mod : q = cigarStep c * (q / cigarStep c) + q % cigarStep c :=
        (Nat.div_add_mod q (cigarStep c)).symm
      have hdiff : cigarTime c C₀ ℓ (m + 1) - cigarTime c C₀ ℓ m =
          (1 / (cigarStep c : ℝ)) * ((1 / 2 : ℝ) ^ (q / cigarStep c + 1) * (ℓ / 2)) := by
        rw [cigarTime_of_gt hm1_gt, cigarTime_of_gt hm_gt, hq1]
        simp_rw [hq_def]
        by_cases hj : q % cigarStep c + 1 < cigarStep c
        · have h1 : q + 1 = cigarStep c * (q / cigarStep c) + (q % cigarStep c + 1) := by omega
          have hdiv1 : (q + 1) / cigarStep c = q / cigarStep c := by
            rw [h1, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hj, add_zero]
          have hmod1 : (q + 1) % cigarStep c = q % cigarStep c + 1 := by
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
          rw [hdiv1, hmod1, Nat.cast_add, Nat.cast_one]
          ring
        · have hmod_lt : q % cigarStep c < cigarStep c := Nat.mod_lt q hM_pos
          have hj_eq : q % cigarStep c + 1 = cigarStep c := by omega
          have h1 : q + 1 = cigarStep c * (q / cigarStep c + 1) + 0 := by
            rw [mul_add, mul_one, add_zero]; omega
          have hdiv1 : (q + 1) / cigarStep c = q / cigarStep c + 1 := by
            rw [h1, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hM_pos, add_zero]
          have hmod1 : (q + 1) % cigarStep c = 0 := by
            rw [h1, Nat.mul_add_mod, Nat.zero_mod]
          rw [hdiv1, hmod1, Nat.cast_zero, zero_div, zero_mul, add_zero]
          have hj_real : ((q % cigarStep c : ℕ) : ℝ) = (cigarStep c : ℝ) - 1 := by
            have hcast : ((q % cigarStep c : ℕ) : ℝ) + 1 = (cigarStep c : ℝ) := by
              exact_mod_cast hj_eq
            linarith
          rw [hj_real, pow_succ' (1 / 2 : ℝ) (q / cigarStep c)]
          field_simp
          ring
      refine ⟨by linarith [show (0 : ℝ) ≤ (1 / (cigarStep c : ℝ)) *
        ((1 / 2 : ℝ) ^ (q / cigarStep c + 1) * (ℓ / 2)) by positivity], ?_⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm_lt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hm_eq), hdiff]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le h8c_pos hM_ge) (by positivity)

private lemma cigarTime_sub_mem_Ioo_bounds {c C₀ ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) :
    (m < cigarN₀ c C₀ → cigarTime c C₀ ℓ m ≤ ℓ / 2) ∧
    (cigarN₀ c C₀ ≤ m → cigarTime c C₀ ℓ m ∈ Set.Ioo 0 ℓ ∧
      ℓ / 2 ≤ cigarTime c C₀ ℓ m ∧
      (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c + 1) * (ℓ / 2) <
        ℓ - cigarTime c C₀ ℓ m ∧
      ℓ - cigarTime c C₀ ℓ m ≤
        (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2)) := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hN₀_pos : (0 : ℝ) < cigarN₀ c C₀ := Nat.cast_pos.mpr (cigarN₀_pos c C₀)
    rw [cigarTime_of_le hm.le]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hN₀_pos).mpr (Nat.cast_le.mpr hm.le))
  · rcases eq_or_lt_of_le hm with rfl | hm_gt
    · have h0 : (cigarN₀ c C₀ - (cigarN₀ c C₀ + 1)) / cigarStep c = 0 := by
        rw [Nat.sub_eq_zero_of_le (Nat.le_succ _), Nat.zero_div]
      rw [cigarTime_N₀, h0]
      refine ⟨⟨by linarith, by linarith⟩, le_rfl, ?_, ?_⟩
      · rw [pow_one]; linarith
      · rw [pow_zero, one_mul]; linarith
    · rw [cigarTime_of_gt hm_gt]
      set k := (m - (cigarN₀ c C₀ + 1)) / cigarStep c
      set j := (m - (cigarN₀ c C₀ + 1)) % cigarStep c
      have hM_pos : 0 < cigarStep c := cigarStep_pos c
      have hdiv_lt : (j : ℝ) / (cigarStep c : ℝ) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr hM_pos)).mpr (Nat.cast_lt.mpr (Nat.mod_lt _ hM_pos))
      have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h1 : (j : ℝ) / (cigarStep c : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * (ℓ / 2)) <
          (1 / 2 : ℝ) ^ (k + 1) * (ℓ / 2) := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hdiv_lt (by positivity)
      have h2 : (1 / 2 : ℝ) ^ k * (ℓ / 2) - (1 / 2 : ℝ) ^ (k + 1) * (ℓ / 2) =
          (1 / 2 : ℝ) ^ (k + 1) * (ℓ / 2) := by
        rw [pow_succ']; ring
      have hhalf : ℓ / 2 ≤ ℓ - (1 / 2 : ℝ) ^ k * (ℓ / 2) := by nlinarith
      have h3 : 0 ≤ (j : ℝ) / (cigarStep c : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * (ℓ / 2)) := by
        positivity
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

private lemma cigarRad_pos {d c C₀ ℓ : ℝ} (hd : 0 < d) (hc : 0 < c) (hℓ : 0 < ℓ) (m : ℕ) :
    0 < cigarRad d c C₀ ℓ m := by
  by_cases hm : m ≤ cigarN₀ c C₀
  · rw [cigarRad_of_le hm]; positivity
  · rw [cigarRad_of_gt (not_le.mp hm)]; positivity

private lemma cigarAmbRad_pos_and_le {d c C₀ ℓ : ℝ}
    (hd : 0 < d) (hc : 1 ≤ c) (hC₀ : 2 ≤ C₀) (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < c * C₀ * d)
    (m : ℕ) :
    0 < cigarAmbRad d c C₀ ℓ m ∧ cigarAmbRad d c C₀ ℓ m ≤ C₀ * d := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hpos : 0 < cigarAmbRad d c C₀ ℓ m := by
    by_cases hm_eq : m = cigarN₀ c C₀
    · rw [hm_eq, cigarAmbRad_at_N₀]; positivity
    · rw [cigarAmbRad_ne hm_eq]; exact mul_pos two_pos (cigarRad_pos hd hc_pos hℓ_pos m)
  refine ⟨hpos, ?_⟩
  by_cases hm_lt : m < cigarN₀ c C₀
  · rw [cigarAmbRad_ne hm_lt.ne, cigarRad_of_le hm_lt.le,
      show 2 * (d / (8 * c)) = d / (4 * c) by ring, div_le_iff₀ (by positivity)]
    have h1 : d ≤ C₀ * d := by nlinarith
    have h2 : C₀ * d ≤ C₀ * d * (4 * c) := by nlinarith
    exact h1.trans h2
  · by_cases hm_eq : m = cigarN₀ c C₀
    · rw [hm_eq, cigarAmbRad_at_N₀, div_le_iff₀ (by positivity)]
      nlinarith
    · have hm_gt : cigarN₀ c C₀ < m := lt_of_le_of_ne (not_lt.mp hm_lt) (Ne.symm hm_eq)
      rw [cigarAmbRad_ne hm_eq, cigarRad_of_gt hm_gt]
      have hpow : (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      rw [show 2 * ((1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) *
          (ℓ / 2) / (8 * c)) =
          (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * ℓ / (8 * c) by ring,
        div_le_iff₀ (by positivity)]
      calc
        (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * ℓ
          ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hpow hℓ_pos.le
        _ ≤ C₀ * d * (8 * c) := by nlinarith

private lemma cigar_balls_subset {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {d c C₀ ℓ : ℝ}
    (hd : 0 < d) (hc : 1 ≤ c) (hC₀ : 2 ≤ C₀) (hℓ_nn : 0 ≤ ℓ) (hd_le_ℓ : d ≤ ℓ)
    (hℓ_lt : ℓ < c * C₀ * d) (hℓ_pos : 0 < ℓ)
    (hunit : HasUnitSpeedOn γ (Set.Icc 0 ℓ)) (m : ℕ) :
    Metric.ball (γ (cigarTime c C₀ ℓ m)) (cigarRad d c C₀ ℓ m) ⊆
      Metric.ball (γ (cigarTime c C₀ ℓ m)) (cigarAmbRad d c C₀ ℓ m) ∧
    Metric.ball (γ (cigarTime c C₀ ℓ (m + 1))) (cigarRad d c C₀ ℓ (m + 1)) ⊆
      Metric.ball (γ (cigarTime c C₀ ℓ m)) (cigarAmbRad d c C₀ ℓ m) := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hsub_m : Metric.ball (γ (cigarTime c C₀ ℓ m)) (cigarRad d c C₀ ℓ m) ⊆
      Metric.ball (γ (cigarTime c C₀ ℓ m)) (cigarAmbRad d c C₀ ℓ m) :=
    Metric.ball_subset_ball <| by
      by_cases hm_eq : m = cigarN₀ c C₀
      · rw [hm_eq, cigarAmbRad_at_N₀, cigarRad_of_le le_rfl]
        exact div_le_div_of_nonneg_right hd_le_ℓ (by positivity)
      · rw [cigarAmbRad_ne hm_eq]
        have := cigarRad_pos (C₀ := C₀) hd hc_pos hℓ_pos m
        linarith
  refine ⟨hsub_m, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy ⊢
  have hstep := cigarTime_step_bounds hc hC₀ hℓ_pos m
  have hdist_step : dist (γ (cigarTime c C₀ ℓ (m + 1))) (γ (cigarTime c C₀ ℓ m)) ≤
      cigarTime c C₀ ℓ (m + 1) - cigarTime c C₀ ℓ m := by
    rw [dist_comm]
    exact dist_le_of_hasUnitSpeedOn hunit
      (cigarTime_mem_Icc hℓ_nn m) (cigarTime_mem_Icc hℓ_nn (m + 1)) hstep.1
  have htri := dist_triangle y (γ (cigarTime c C₀ ℓ (m + 1))) (γ (cigarTime c C₀ ℓ m))
  by_cases hm_lt : m < cigarN₀ c C₀
  · have hrm : cigarRad d c C₀ ℓ m = d / (8 * c) := cigarRad_of_le hm_lt.le
    have hrm1 : cigarRad d c C₀ ℓ (m + 1) = d / (8 * c) := cigarRad_of_le hm_lt
    have hρ : cigarAmbRad d c C₀ ℓ m = 2 * cigarRad d c C₀ ℓ m := cigarAmbRad_ne hm_lt.ne
    have hdt : cigarTime c C₀ ℓ (m + 1) - cigarTime c C₀ ℓ m ≤ cigarRad d c C₀ ℓ m / 2 := by
      have hs := hstep.2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm_lt h)] at hs
      refine hs.trans ?_
      rw [hrm]
      have h1 : (1 / (8 * c ^ 2 * C₀)) * (ℓ / 2) ≤ (1 / (8 * c ^ 2 * C₀)) * (c * C₀ * d / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine h1.trans_eq ?_
      field_simp
    linarith
  · by_cases hm_eq : m = cigarN₀ c C₀
    · have hz_eq : γ (cigarTime c C₀ ℓ (m + 1)) = γ (cigarTime c C₀ ℓ m) := by
        rw [hm_eq, cigarTime_N₀, cigarTime_N₀_add_one]
      have hρ : cigarAmbRad d c C₀ ℓ m = 2 * cigarRad d c C₀ ℓ (m + 1) := by
        rw [hm_eq, cigarAmbRad_at_N₀, cigarRad_of_gt (Nat.lt_succ_self _),
          Nat.sub_self, Nat.zero_div, pow_zero, one_mul]
        ring
      have := cigarRad_pos (C₀ := C₀) hd hc_pos hℓ_pos (m + 1)
      rw [hz_eq] at hy
      linarith
    · have hm_gt : cigarN₀ c C₀ < m := lt_of_le_of_ne (not_lt.mp hm_lt) (Ne.symm hm_eq)
      have hm1_gt : cigarN₀ c C₀ < m + 1 := lt_trans hm_gt (Nat.lt_succ_self m)
      have hρ : cigarAmbRad d c C₀ ℓ m = 2 * cigarRad d c C₀ ℓ m := cigarAmbRad_ne hm_eq
      have hrm : cigarRad d c C₀ ℓ m =
          (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2) / (8 * c) :=
        cigarRad_of_gt hm_gt
      have hdt : cigarTime c C₀ ℓ (m + 1) - cigarTime c C₀ ℓ m ≤ cigarRad d c C₀ ℓ m / 2 := by
        have hs := hstep.2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm_lt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm_eq)] at hs
        refine hs.trans_eq ?_
        rw [hrm, pow_succ']; ring
      have hrm1_le : cigarRad d c C₀ ℓ (m + 1) ≤ cigarRad d c C₀ ℓ m := by
        rw [cigarRad_of_gt hm1_gt, cigarRad_of_gt hm_gt]
        have hk_le : (m - (cigarN₀ c C₀ + 1)) / cigarStep c ≤
            (m + 1 - (cigarN₀ c C₀ + 1)) / cigarStep c := Nat.div_le_div_right (by omega)
        have hpow_le : (1 / 2 : ℝ) ^ ((m + 1 - (cigarN₀ c C₀ + 1)) / cigarStep c) ≤
            (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow_le (by positivity)) (by positivity)
      linarith

private lemma cigar_ratios_le {d c C₀ ℓ : ℝ}
    (hd : 0 < d) (hc : 1 ≤ c) (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < c * C₀ * d) (m : ℕ) :
    cigarAmbRad d c C₀ ℓ m / cigarRad d c C₀ ℓ m ≤ max 4 (c * C₀) ∧
    cigarAmbRad d c C₀ ℓ m / cigarRad d c C₀ ℓ (m + 1) ≤ max 4 (c * C₀) := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hrm_pos := cigarRad_pos (C₀ := C₀) hd hc_pos hℓ_pos m
  have hrm1_pos := cigarRad_pos (C₀ := C₀) hd hc_pos hℓ_pos (m + 1)
  have h4_le : 4 ≤ max 4 (c * C₀) := le_max_left _ _
  have hcC₀_le : c * C₀ ≤ max 4 (c * C₀) := le_max_right _ _
  constructor
  · by_cases hm_eq : m = cigarN₀ c C₀
    · rw [hm_eq, cigarAmbRad_at_N₀, cigarRad_of_le le_rfl]
      rw [show ℓ / (8 * c) / (d / (8 * c)) = ℓ / d by field_simp]
      exact ((div_le_iff₀ hd).mpr hℓ_lt.le).trans hcC₀_le
    · rw [cigarAmbRad_ne hm_eq, mul_div_cancel_right₀ _ hrm_pos.ne']
      linarith
  · by_cases hm_lt : m < cigarN₀ c C₀
    · rw [cigarAmbRad_ne hm_lt.ne, cigarRad_of_le hm_lt.le, ← cigarRad_of_le hm_lt,
        mul_div_cancel_right₀ _ hrm1_pos.ne']
      linarith
    · by_cases hm_eq : m = cigarN₀ c C₀
      · have hρ : cigarAmbRad d c C₀ ℓ m = 2 * cigarRad d c C₀ ℓ (m + 1) := by
          rw [hm_eq, cigarAmbRad_at_N₀, cigarRad_of_gt (Nat.lt_succ_self _),
            Nat.sub_self, Nat.zero_div, pow_zero, one_mul]
          ring
        rw [hρ, mul_div_cancel_right₀ _ hrm1_pos.ne']
        linarith
      · have hm_gt : cigarN₀ c C₀ < m := lt_of_le_of_ne (not_lt.mp hm_lt) (Ne.symm hm_eq)
        have hm1_gt : cigarN₀ c C₀ < m + 1 := lt_trans hm_gt (Nat.lt_succ_self m)
        have hrm_le : cigarRad d c C₀ ℓ m ≤ 2 * cigarRad d c C₀ ℓ (m + 1) := by
          rw [cigarRad_of_gt hm_gt, cigarRad_of_gt hm1_gt]
          set q := m - (cigarN₀ c C₀ + 1)
          rw [show m + 1 - (cigarN₀ c C₀ + 1) = q + 1 by omega]
          have hk_le : (q + 1) / cigarStep c ≤ q / cigarStep c + 1 := by
            have hM_pos : 0 < cigarStep c := cigarStep_pos c
            have hlt : q < cigarStep c * (q / cigarStep c + 1) := by
              have := Nat.div_add_mod q (cigarStep c)
              have := Nat.mod_lt q hM_pos
              rw [mul_add, mul_one]; omega
            have hdiv_le := Nat.div_le_div_right (c := cigarStep c) (Nat.succ_le_of_lt hlt)
            rwa [Nat.mul_div_right _ hM_pos] at hdiv_le
          have hpow : (1 / 2 : ℝ) ^ (q / cigarStep c + 1) ≤
              (1 / 2 : ℝ) ^ ((q + 1) / cigarStep c) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
          rw [pow_succ'] at hpow
          have h2 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (q / cigarStep c) * (ℓ / 2) / (8 * c) ≤
              (1 / 2 : ℝ) ^ ((q + 1) / cigarStep c) * (ℓ / 2) / (8 * c) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
          linarith [show (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (q / cigarStep c) * (ℓ / 2) / (8 * c)) =
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (q / cigarStep c) * (ℓ / 2) / (8 * c) by ring]
        have hdiv_le : cigarAmbRad d c C₀ ℓ m / cigarRad d c C₀ ℓ (m + 1) ≤ 4 := by
          calc
            cigarAmbRad d c C₀ ℓ m / cigarRad d c C₀ ℓ (m + 1)
              = 2 * cigarRad d c C₀ ℓ m / cigarRad d c C₀ ℓ (m + 1) := by
                  rw [cigarAmbRad_ne hm_eq]
            _ ≤ (4 * cigarRad d c C₀ ℓ (m + 1)) / cigarRad d c C₀ ℓ (m + 1) :=
                div_le_div_of_nonneg_right (by linarith) hrm1_pos.le
            _ = 4 := mul_div_cancel_right₀ _ hrm1_pos.ne'
        exact hdiv_le.trans h4_le

private lemma cigar_dist_bounds {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {x ξ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {d c C₀ ℓ : ℝ} (hd_pos : 0 < d) (hd_eq : d = Metric.infDist x (frontier Ω))
    (hc : 1 ≤ c) (hC₀ : 2 ≤ C₀) (hℓ_nn : 0 ≤ ℓ) (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < c * C₀ * d)
    (hξ_fr : ξ ∈ frontier Ω) (hunit : HasUnitSpeedOn γ (Set.Icc 0 ℓ))
    (hγ0 : γ 0 = x) (hγℓ : γ ℓ = ξ) (himg : ∀ t ∈ Set.Icc 0 ℓ, γ t ∈ insert ξ Ω)
    (hdist_curve : ∀ t ∈ Set.Ioo 0 ℓ, c⁻¹ * min t (ℓ - t) ≤ Metric.infDist (γ t) (frontier Ω))
    (m : ℕ) :
    let z := γ (cigarTime c C₀ ℓ m)
    let ρ := cigarAmbRad d c C₀ ℓ m
    let Λ := 8 * c ^ 2 * C₀ + 8 * c + 2
    Metric.ball z ρ ⊆ Ω ∧
    ξ ∈ Metric.ball z (Λ * ρ) ∧
    Metric.ball z ρ ⊆ Metric.ball x ((c * C₀ + C₀) * d) ∧
    ∀ y ∈ Metric.ball z ρ,
      ρ ≤ Metric.infDist y (frontier Ω) ∧ Metric.infDist y (frontier Ω) ≤ Λ * ρ := by
  set z := γ (cigarTime c C₀ ℓ m)
  set ρ := cigarAmbRad d c C₀ ℓ m
  set Λ := 8 * c ^ 2 * C₀ + 8 * c + 2
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hρ_bounds := cigarAmbRad_pos_and_le hd_pos hc hC₀ hℓ_pos hℓ_lt m
  have hρ_pos := hρ_bounds.1
  have hρ_le := hρ_bounds.2
  have htm_mem : cigarTime c C₀ ℓ m ∈ Set.Icc 0 ℓ := cigarTime_mem_Icc hℓ_nn m
  have hdz_lower : 2 * ρ ≤ Metric.infDist z (frontier Ω) := by
    by_cases hm_lt : m < cigarN₀ c C₀
    · have hρ_eq : ρ = d / (4 * c) := by
        dsimp [ρ]; rw [cigarAmbRad_ne hm_lt.ne, cigarRad_of_le hm_lt.le]; ring
      have h2ρ_eq : 2 * ρ = d / (2 * c) := by rw [hρ_eq]; ring
      have htm_le_half := (cigarTime_sub_mem_Ioo_bounds (C₀ := C₀) hℓ_pos m).1 hm_lt
      rw [h2ρ_eq]
      by_cases htm_le_d2 : cigarTime c C₀ ℓ m ≤ d / 2
      · have hdist_x : dist x z ≤ d / 2 := by
          have h := dist_le_of_hasUnitSpeedOn hunit ⟨le_rfl, hℓ_nn⟩ htm_mem htm_mem.1
          rw [hγ0, sub_zero] at h
          exact h.trans htm_le_d2
        have htri := Metric.infDist_le_infDist_add_dist (s := frontier Ω) (x := x) (y := z)
        rw [← hd_eq] at htri
        have hdc : d / (2 * c) ≤ d / 2 :=
          div_le_div_of_nonneg_left hd_pos.le (by norm_num) (by linarith)
        exact hdc.trans (by linarith)
      · push Not at htm_le_d2
        have hcur := hdist_curve (cigarTime c C₀ ℓ m) ⟨by linarith, by linarith⟩
        rw [min_eq_left (by linarith)] at hcur
        have h1 : d / (2 * c) ≤ c⁻¹ * cigarTime c C₀ ℓ m := by
          calc
            d / (2 * c) = c⁻¹ * (d / 2) := by ring
            _ ≤ c⁻¹ * cigarTime c C₀ ℓ m :=
                mul_le_mul_of_nonneg_left htm_le_d2.le (inv_nonneg.mpr hc_pos.le)
        exact h1.trans hcur
    · have hm_ge : cigarN₀ c C₀ ≤ m := not_lt.mp hm_lt
      have hinfo := (cigarTime_sub_mem_Ioo_bounds (C₀ := C₀) hℓ_pos m).2 hm_ge
      have hcur := hdist_curve (cigarTime c C₀ ℓ m) hinfo.1
      rw [min_eq_right (by linarith [hinfo.2.1])] at hcur
      have h2ρ_eq : 2 * ρ =
          (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c + 1) * (ℓ / 2) / c := by
        by_cases hm_eq : m = cigarN₀ c C₀
        · dsimp [ρ]; rw [hm_eq, cigarAmbRad_at_N₀,
            Nat.sub_eq_zero_of_le (Nat.le_succ _), Nat.zero_div, pow_one]; ring
        · dsimp [ρ]; rw [cigarAmbRad_ne hm_eq,
            cigarRad_of_gt (lt_of_le_of_ne hm_ge (Ne.symm hm_eq)), pow_succ']; ring
      rw [h2ρ_eq, div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_left hinfo.2.2.1.le (inv_nonneg.mpr hc_pos.le)).trans hcur
  have hz_mem_Ω : z ∈ Ω := by
    rcases himg _ htm_mem with hz_eq | hzΩ
    · exfalso
      have h0 : Metric.infDist z (frontier Ω) = 0 := by
        dsimp [z]; rw [hz_eq]; exact Metric.infDist_zero_of_mem hξ_fr
      linarith
    · exact hzΩ
  have hball_sub_Ω : Metric.ball z ρ ⊆ Ω :=
    Metric.ball_subset_of_le_infDist_frontier hΩ_open hz_mem_Ω (by linarith)
  have hdist_zξ : dist z ξ ≤ (Λ - 1) * ρ := by
    have h1 : dist z ξ ≤ ℓ - cigarTime c C₀ ℓ m := by
      have h := dist_le_of_hasUnitSpeedOn hunit htm_mem ⟨hℓ_nn, le_rfl⟩ htm_mem.2
      rwa [hγℓ] at h
    by_cases hm_lt : m < cigarN₀ c C₀
    · have hρ_eq : ρ = d / (4 * c) := by
        dsimp [ρ]; rw [cigarAmbRad_ne hm_lt.ne, cigarRad_of_le hm_lt.le]; ring
      have hle2 : ℓ ≤ 4 * c ^ 2 * C₀ * ρ := by
        rw [hρ_eq]
        calc ℓ ≤ c * C₀ * d := hℓ_lt.le
          _ = 4 * c ^ 2 * C₀ * (d / (4 * c)) := by field_simp
      have hle3 : 4 * c ^ 2 * C₀ * ρ ≤ (Λ - 1) * ρ :=
        mul_le_mul_of_nonneg_right (by dsimp [Λ]; nlinarith) hρ_pos.le
      linarith [htm_mem.1]
    · have hm_ge : cigarN₀ c C₀ ≤ m := not_lt.mp hm_lt
      have hinfo := (cigarTime_sub_mem_Ioo_bounds (C₀ := C₀) hℓ_pos m).2 hm_ge
      have h4cρ : (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2) =
          4 * c * ρ := by
        by_cases hm_eq : m = cigarN₀ c C₀
        · dsimp [ρ]; rw [hm_eq, cigarAmbRad_at_N₀,
            Nat.sub_eq_zero_of_le (Nat.le_succ _), Nat.zero_div, pow_zero, one_mul]
          field_simp; ring
        · dsimp [ρ]; rw [cigarAmbRad_ne hm_eq,
            cigarRad_of_gt (lt_of_le_of_ne hm_ge (Ne.symm hm_eq))]
          field_simp; ring
      have hle3 : 4 * c * ρ ≤ (Λ - 1) * ρ :=
        mul_le_mul_of_nonneg_right (by dsimp [Λ]; nlinarith) hρ_pos.le
      exact h1.trans (hinfo.2.2.2.trans (h4cρ.le.trans hle3))
  have hξ_mem : ξ ∈ Metric.ball z (Λ * ρ) := by rw [Metric.mem_ball, dist_comm]; linarith
  have hsub_big : Metric.ball z ρ ⊆ Metric.ball x ((c * C₀ + C₀) * d) := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    have hdz_x : dist z x ≤ ℓ := by
      have h := dist_le_of_hasUnitSpeedOn hunit ⟨le_rfl, hℓ_nn⟩ htm_mem htm_mem.1
      rw [hγ0, sub_zero, dist_comm] at h
      exact h.trans htm_mem.2
    have htri := dist_triangle y z x
    linarith
  refine ⟨hball_sub_Ω, hξ_mem, hsub_big, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy
  have hlower : ρ ≤ Metric.infDist y (frontier Ω) := by
    have htri := Metric.infDist_le_infDist_add_dist (s := frontier Ω) (x := z) (y := y)
    rw [dist_comm z y] at htri
    linarith
  have hupper : Metric.infDist y (frontier Ω) ≤ Λ * ρ := by
    have hd_ξ := Metric.infDist_le_dist_of_mem (x := y) hξ_fr
    have htri := dist_triangle y z ξ
    linarith
  exact ⟨hlower, hupper⟩

private lemma cigar_vanish_dist {n : ℕ}
    {ξ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {d c C₀ ℓ : ℝ} (hc : 1 ≤ c) (hℓ_nn : 0 ≤ ℓ) (hℓ_pos : 0 < ℓ)
    (hunit : HasUnitSpeedOn γ (Set.Icc 0 ℓ)) (hγℓ : γ ℓ = ξ)
    {m : ℕ} (hm : cigarN₀ c C₀ < m)
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.ball (γ (cigarTime c C₀ ℓ m)) (cigarRad d c C₀ ℓ m)) :
    dist y ξ < (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * ℓ := by
  have htm_mem := cigarTime_mem_Icc (c := c) (C₀ := C₀) hℓ_nn m
  have hinfo := (cigarTime_sub_mem_Ioo_bounds (C₀ := C₀) hℓ_pos m).2 hm.le
  have hdz_ξ : dist (γ (cigarTime c C₀ ℓ m)) ξ ≤
      (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2) := by
    have h := dist_le_of_hasUnitSpeedOn hunit htm_mem ⟨hℓ_nn, le_rfl⟩ htm_mem.2
    rw [hγℓ] at h
    exact h.trans hinfo.2.2.2
  have hr_le : cigarRad d c C₀ ℓ m ≤
      (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2) := by
    rw [cigarRad_of_gt hm]
    exact div_le_self (by positivity) (by linarith)
  rw [Metric.mem_ball] at hy
  have htri := dist_triangle y (γ (cigarTime c C₀ ℓ m)) ξ
  linarith [show (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2) +
      (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * (ℓ / 2) =
      (1 / 2 : ℝ) ^ ((m - (cigarN₀ c C₀ + 1)) / cigarStep c) * ℓ by ring]

private lemma koskelaLehrback_pointwise_maximal {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p s c C₀ C : ℝ} (hc : 1 ≤ c) (hC₀ : 2 ≤ C₀) (hC : 0 < C)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C * Metric.infDist x (frontier Ω) ^ s) ≤
      ballHausdorffContent s
        (Metric.visualBoundary Ω x c ∩
          Metric.ball x (C₀ * Metric.infDist x (frontier Ω))))
    {β q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε)
    (h_exp : q * (1 - β / p - ε) = (n : ℝ) - s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
        ∀ x ∈ Ω,
          ‖u x‖ₑ ≤ ENNReal.ofReal (K * Metric.infDist x (frontier Ω) ^ (1 - β / p)) *
            (TauCeti.maximalFunction volume
              (fun y ↦ (Set.indicator Ω (fun z ↦ ‖fderiv ℝ u z‖ₑ *
                ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ (β / p))) y) ^ q) x) ^ q⁻¹ := by
  set θ : ℝ := β / p
  set R_rat : ℝ := max 4 (c * C₀)
  set Λ : ℝ := 8 * c ^ 2 * C₀ + 8 * c + 2
  set R₁ : ℝ := c * C₀ + C₀
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hΛ_ge : 1 ≤ Λ := by dsimp [Λ]; nlinarith
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; nlinarith
  have hR_rat_pos : 0 < R_rat := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  set K₁ : ℝ := 2 ^ (2 * n + 2) * max ((3 / 4 : ℝ) ^ (-θ)) ((5 / 4 : ℝ) ^ (-θ)) / (8 * c)
  set K_w : ℝ := max (1 : ℝ) (Λ ^ (-θ))
  set S_max : ℝ :=
    ((cigarN₀ c C₀ + 1 : ℕ) : ℝ) * C₀ ^ ε +
      (cigarStep c : ℝ) * (C₀ / 8) ^ ε * (1 - (1 / 2 : ℝ) ^ ε)⁻¹
  have hK₁_pos : 0 < K₁ := by
    have : 0 < max ((3 / 4 : ℝ) ^ (-θ)) ((5 / 4 : ℝ) ^ (-θ)) :=
      (Real.rpow_pos_of_pos (by norm_num) (-θ)).trans_le (le_max_left _ _)
    dsimp [K₁]; positivity
  have hK_w_pos : 0 < K_w := zero_lt_one.trans_le (le_max_left _ _)
  have h12_lt : (1 / 2 : ℝ) ^ ε < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hS_max_pos : 0 < S_max := by
    have h1 : 0 < ((cigarN₀ c C₀ + 1 : ℕ) : ℝ) * C₀ ^ ε := by positivity
    have h2 : 0 ≤ (cigarStep c : ℝ) * (C₀ / 8) ^ ε * (1 - (1 / 2 : ℝ) ^ ε)⁻¹ :=
      mul_nonneg (by positivity) (inv_pos.mpr (sub_pos.mpr h12_lt)).le
    linarith
  set K := K₁ + (2 * R_rat ^ n * 2 ^ (n + 1) * K_w * S_max) * ((5 * Λ) ^ s * R₁ ^ n / C) ^ q⁻¹
  have hK_pos : 0 < K := by
    have h5Λs : 0 < (5 * Λ) ^ s := Real.rpow_pos_of_pos (by positivity) s
    exact add_pos hK₁_pos (mul_pos (by positivity)
      (Real.rpow_pos_of_pos (div_pos (mul_pos h5Λs (pow_pos hR₁_pos n)) hC) _))
  refine ⟨K, hK_pos, fun u hu_diff _ hu_sub x hx ↦ ?_⟩
  set d := Metric.infDist x (frontier Ω)
  have hd_pos : 0 < d := Metric.infDist_frontier_pos hΩ_open hΩ_proper hx
  have hlocal := local_ball_average_bound hΩ_open hΩ_proper hu_diff hx θ (by linarith : 4 ≤
    8 * c) hq
  refine pointwise_maximal_of_chain hu_diff hd_pos hq hC hΛ_ge hR₁_pos hK_w_pos
    hR_rat_pos hS_max_pos hK₁_pos h_exp (R_max := C₀) (hcov x hx) hlocal fun ξ hξ ↦ ?_
  rcases hξ with ⟨hξ_vis, hξ_ball⟩
  rcases Metric.mem_visualBoundary_iff.mp hξ_vis with
    ⟨hξ_fr, ℓ, γ, hℓ_nn, hunit, hγ0, hγℓ, himg, hlen, hdist_curve⟩
  have hdist_le_ℓ : dist x ξ ≤ ℓ := by
    have h := dist_le_of_hasUnitSpeedOn hunit ⟨le_rfl, hℓ_nn⟩ ⟨hℓ_nn, le_rfl⟩ hℓ_nn
    rwa [hγ0, hγℓ, sub_zero] at h
  have hd_le_ℓ : d ≤ ℓ := (Metric.infDist_le_dist_of_mem hξ_fr).trans hdist_le_ℓ
  have hℓ_pos : 0 < ℓ := lt_of_lt_of_le hd_pos hd_le_ℓ
  have hdist_lt : dist x ξ < C₀ * d := by rwa [Metric.mem_ball, dist_comm] at hξ_ball
  have hℓ_lt : ℓ < c * C₀ * d :=
    hlen.trans_lt ((mul_lt_mul_of_pos_left hdist_lt hc_pos).trans_eq (mul_assoc _ _ _).symm)
  set z : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ γ (cigarTime c C₀ ℓ m)
  set r : ℕ → ℝ := cigarRad d c C₀ ℓ
  set ρ : ℕ → ℝ := cigarAmbRad d c C₀ ℓ
  obtain ⟨δ, K', _, hδ_sub, hK'_lt⟩ :=
    exists_pow_half_mul_ball_compl_tsupport hΩ_open hu_sub hξ_fr (c₀ := ℓ)
  set N : ℕ := cigarN₀ c C₀ + 1 + K' * cigarStep c
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hN_gt : cigarN₀ c C₀ < N := by dsimp [N]; omega
  have hN_div : (N - (cigarN₀ c C₀ + 1)) / cigarStep c = K' := by
    dsimp [N]; rw [Nat.add_sub_cancel_left, Nat.mul_div_left K' (cigarStep_pos c)]
  have hBN_zero : ⨍ y in Metric.ball (z N) (r N), u y = 0 := by
    refine setAverage_eq_zero_of_ball_subset_compl_tsupport fun y hy ↦ hδ_sub ?_
    have hy_dist := cigar_vanish_dist hc hℓ_nn hℓ_pos hunit hγℓ hN_gt hy
    rw [hN_div] at hy_dist
    exact Metric.mem_ball.mpr (hy_dist.trans hK'_lt)
  have hsum_w : ∑ m ∈ Finset.range N, (ρ m / d) ^ ε ≤ S_max := by
    dsimp [N]
    rw [Finset.sum_range_add]
    have hfirst : ∑ m ∈ Finset.range (cigarN₀ c C₀ + 1), (ρ m / d) ^ ε ≤
        ((cigarN₀ c C₀ + 1 : ℕ) : ℝ) * C₀ ^ ε := by
      have hterm : ∀ m ∈ Finset.range (cigarN₀ c C₀ + 1), (ρ m / d) ^ ε ≤ C₀ ^ ε := fun m _ ↦ by
        have hρb := cigarAmbRad_pos_and_le hd_pos hc hC₀ hℓ_pos hℓ_lt m
        exact Real.rpow_le_rpow (div_nonneg hρb.1.le hd_pos.le)
          ((div_le_iff₀ hd_pos).mpr hρb.2) hε.le
      exact (Finset.sum_le_sum hterm).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hsecond : ∑ i ∈ Finset.range (K' * cigarStep c),
        (ρ (cigarN₀ c C₀ + 1 + i) / d) ^ ε ≤
        (cigarStep c : ℝ) * (C₀ / 8) ^ ε * (1 - (1 / 2 : ℝ) ^ ε)⁻¹ := by
      have hterm : ∀ i ∈ Finset.range (K' * cigarStep c),
          (ρ (cigarN₀ c C₀ + 1 + i) / d) ^ ε ≤
            (C₀ / 8) ^ ε * ((1 / 2 : ℝ) ^ ε) ^ (i / cigarStep c) := fun i _ ↦ by
        have hm_gt : cigarN₀ c C₀ < cigarN₀ c C₀ + 1 + i := by omega
        have hρ_eq : ρ (cigarN₀ c C₀ + 1 + i) =
            (1 / 2 : ℝ) ^ (i / cigarStep c) * (ℓ / (8 * c)) := by
          dsimp [ρ]; rw [cigarAmbRad_ne hm_gt.ne', cigarRad_of_gt hm_gt, Nat.add_sub_cancel_left]
          ring
        have hdiv_le : ρ (cigarN₀ c C₀ + 1 + i) / d ≤
            (C₀ / 8) * (1 / 2 : ℝ) ^ (i / cigarStep c) := by
          rw [hρ_eq]
          have h1 : ℓ / (8 * c) / d ≤ C₀ / 8 := by
            rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            calc ℓ * 8 ≤ (c * C₀ * d) * 8 := mul_le_mul_of_nonneg_right hℓ_lt.le (by norm_num)
              _ = C₀ * (8 * c * d) := by ring
          calc (1 / 2 : ℝ) ^ (i / cigarStep c) * (ℓ / (8 * c)) / d
              = (ℓ / (8 * c) / d) * (1 / 2 : ℝ) ^ (i / cigarStep c) := by ring
            _ ≤ (C₀ / 8) * (1 / 2 : ℝ) ^ (i / cigarStep c) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
        have hρ_pos := (cigarAmbRad_pos_and_le hd_pos hc hC₀ hℓ_pos hℓ_lt
          (cigarN₀ c C₀ + 1 + i)).1
        have hpow := Real.rpow_le_rpow (div_nonneg hρ_pos.le hd_pos.le) hdiv_le hε.le
        refine hpow.trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), mul_comm ((i / cigarStep c : ℕ) : ℝ) ε,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      calc ∑ i ∈ Finset.range (K' * cigarStep c), (ρ (cigarN₀ c C₀ + 1 + i) / d) ^ ε
          ≤ ∑ i ∈ Finset.range (K' * cigarStep c),
              (C₀ / 8) ^ ε * ((1 / 2 : ℝ) ^ ε) ^ (i / cigarStep c) := Finset.sum_le_sum hterm
        _ = (cigarStep c : ℝ) * ∑ k ∈ Finset.range K',
              (C₀ / 8) ^ ε * ((1 / 2 : ℝ) ^ ε) ^ k :=
            sum_range_mul_div (cigarStep c) K' (fun k ↦ (C₀ / 8) ^ ε * ((1 / 2 : ℝ) ^ ε) ^ k)
        _ = (cigarStep c : ℝ) * (C₀ / 8) ^ ε * ∑ k ∈ Finset.range K', ((1 / 2 : ℝ) ^ ε) ^ k := by
            rw [← Finset.mul_sum, mul_assoc]
        _ ≤ (cigarStep c : ℝ) * (C₀ / 8) ^ ε * (1 - (1 / 2 : ℝ) ^ ε)⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_sum_inv_two_rpow_le hε K') (by positivity)
    exact add_le_add hfirst hsecond
  refine ⟨z, r, ρ, N, hN_pos, by dsimp [z]; rw [cigarTime_zero, hγ0],
    by dsimp [r]; rw [cigarRad_zero], hBN_zero, hsum_w, fun m ↦ ?_⟩
  have hρb := cigarAmbRad_pos_and_le hd_pos hc hC₀ hℓ_pos hℓ_lt m
  have hsubs := cigar_balls_subset hd_pos hc hC₀ hℓ_nn hd_le_ℓ hℓ_lt hℓ_pos hunit m
  have hrats := cigar_ratios_le hd_pos hc hℓ_pos hℓ_lt m
  have hdb := cigar_dist_bounds hΩ_open hd_pos rfl hc hC₀ hℓ_nn hℓ_pos hℓ_lt
    hξ_fr hunit hγ0 hγℓ himg hdist_curve m
  refine ⟨cigarRad_pos hd_pos hc_pos hℓ_pos m, hρb.1, hρb.2, hsubs.1, hsubs.2,
    hrats.1, hrats.2, hdb.2.1, hdb.2.2.1, fun y hy ↦ ?_⟩
  rcases hdb.2.2.2 y hy with ⟨hya, hyb⟩
  have hb := fderiv_enorm_le_of_infDist_bounds hΩ_open hΩ_proper u θ hρb.1 (hdb.1 hy) hya hyb
  have hmax_eq : max (ρ m ^ (-θ)) ((Λ * ρ m) ^ (-θ)) = K_w * ρ m ^ (-θ) := by
    dsimp only [ρ]
    rw [Real.mul_rpow (by linarith) hρb.1.le]
    nth_rw 1 [← one_mul (cigarAmbRad d c C₀ ℓ m ^ (-θ))]
    rw [← max_mul_of_nonneg (1 : ℝ) (Λ ^ (-θ)) (Real.rpow_nonneg hρb.1.le (-θ))]
  rwa [hmax_eq] at hb

/-- **Koskela–Lehrbäck's Localized Visual Boundary Criterion** (P. Koskela and J. Lehrbäck,
*J. Lond. Math. Soc. (2)* 79(3), 2009, 757–779, Theorem 1.4): if $\Omega \subsetneq \mathbb{R}^n$
is a proper open set, $1 < p$, $s \le n$, $c \ge 1$, $C_0 \ge 2$, $C > 0$, and
$$\mathcal{H}^s_{\infty,\mathrm{ball}}\bigl(v_x(c)\text{--}\partial\Omega \cap
  B(x, C_0\,\mathrm{dist}(x, \partial\Omega))\bigr) \ge C \, \mathrm{dist}(x, \partial\Omega)^s
  \qquad \text{for every } x \in \Omega,$$
then $\Omega$ admits the $(p, \beta)$-Hardy inequality for every $\beta < p - n + s$. -/
theorem koskelaLehrback_weightedHardy_of_visualBoundary
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p s c C₀ C : ℝ} (hp : 1 < p) (hs₁ : s ≤ (n : ℝ))
    (hc : 1 ≤ c) (hC₀ : 2 ≤ C₀) (hC : 0 < C)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C * Metric.infDist x (frontier Ω) ^ s) ≤
      ballHausdorffContent s
        (Metric.visualBoundary Ω x c ∩
          Metric.ball x (C₀ * Metric.infDist x (frontier Ω))))
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β := by
  obtain ⟨q, ε, hq, hqp, hε, h_exp⟩ := exists_maximal_exponent_pair hp hs₁ hβ
  obtain ⟨K, hK, hpt⟩ := koskelaLehrback_pointwise_maximal
    hΩ_open hΩ_proper hc hC₀ hC hcov hq hε h_exp
  exact admitsWeightedHardy_of_pointwise_maximal hΩ_open hΩ_proper hp hq hqp hK hpt

/-! ### 3. Part B: Straight-Line Dyadic Chain (Lehrbäck, $\beta \le 0$) -/

private noncomputable def dyadicCenter {n : ℕ}
    (x ξ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  match k with
  | 0 => x
  | k + 1 => ξ + (1 / 2 : ℝ) ^ k • (x - ξ)

private noncomputable def dyadicRad (d dist_xξ : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => d / 4
  | k + 1 => (1 / 2 : ℝ) ^ k * (dist_xξ / 2)

private noncomputable def dyadicAmbRad (dist_xξ : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => dist_xξ
  | k + 1 => (1 / 2 : ℝ) ^ k * dist_xξ

private lemma dyadic_chain_ball_bounds {n : ℕ}
    {x ξ : EuclideanSpace ℝ (Fin n)} {d : ℝ}
    (hd_pos : 0 < d) (hd_le : d ≤ dist x ξ) (hdist_lt : dist x ξ < 2 * d) :
    let z := dyadicCenter x ξ
    let r := dyadicRad d (dist x ξ)
    let ρ := dyadicAmbRad (dist x ξ)
    (∀ k : ℕ, 0 < r k ∧ 0 < ρ k ∧ ρ k ≤ 2 * d ∧
      Metric.ball (z k) (r k) ⊆ Metric.ball (z k) (ρ k) ∧
      Metric.ball (z (k + 1)) (r (k + 1)) ⊆ Metric.ball (z k) (ρ k) ∧
      ρ k / r k ≤ 8 ∧ ρ k / r (k + 1) ≤ 8 ∧
      ξ ∈ Metric.ball (z k) (2 * ρ k) ∧
      Metric.ball (z k) (ρ k) ⊆ Metric.ball x (4 * d) ∧
      ∀ y ∈ Metric.ball (z k) (ρ k), dist y ξ ≤ 2 * ρ k) ∧
    (∀ k : ℕ, ∀ y ∈ Metric.ball (z (k + 1)) (r (k + 1)),
      dist y ξ < (1 / 2 : ℝ) ^ k * (3 * d)) := by
  set z := dyadicCenter x ξ
  set r := dyadicRad d (dist x ξ)
  set ρ := dyadicAmbRad (dist x ξ)
  have hdist_pos : 0 < dist x ξ := lt_of_lt_of_le hd_pos hd_le
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by cases k <;> (dsimp [r, dyadicRad]; positivity)
  refine ⟨fun k ↦ ?_, fun k y hy ↦ ?_⟩
  · have hρ_pos : 0 < ρ k := by
      cases k <;> [exact hdist_pos; (dsimp [ρ, dyadicAmbRad]; positivity)]
    have hρ_le : ρ k ≤ 2 * d := by
      cases k with
      | zero => exact hdist_lt.le
      | succ k =>
        have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        dsimp [ρ, dyadicAmbRad]; nlinarith
    have hrk_pos := hr_pos k
    have hrk1_pos := hr_pos (k + 1)
    have hsub_k : Metric.ball (z k) (r k) ⊆ Metric.ball (z k) (ρ k) :=
      Metric.ball_subset_ball <| by
        cases k with
        | zero => dsimp [r, ρ, dyadicRad, dyadicAmbRad]; linarith
        | succ k =>
          have h2r : ρ (k + 1) = 2 * r (k + 1) := by dsimp [ρ, r, dyadicAmbRad, dyadicRad]; ring
          linarith
    have hsub_k1 : Metric.ball (z (k + 1)) (r (k + 1)) ⊆ Metric.ball (z k) (ρ k) := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      cases k with
      | zero =>
        have hz1 : z 1 = z 0 := by dsimp [z, dyadicCenter]; simp
        have hr1 : r 1 = dist x ξ / 2 := by dsimp [r, dyadicRad]; simp
        have hρ0 : ρ 0 = dist x ξ := rfl
        rw [hz1, hr1] at hy; rw [hρ0]; linarith
      | succ k =>
        have hdiff : z (k + 2) - z (k + 1) = (-(1 / 2 : ℝ) ^ (k + 1)) • (x - ξ) := by
          dsimp [z, dyadicCenter]; rw [pow_succ']; module
        have hdz : dist (z (k + 2)) (z (k + 1)) = (1 / 2 : ℝ) ^ (k + 1) * dist x ξ := by
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (by positivity), ← dist_eq_norm]
        have hr1 : r (k + 2) = (1 / 2 : ℝ) ^ (k + 1) * (dist x ξ / 2) := rfl
        have hρ1 : ρ (k + 1) = (1 / 2 : ℝ) ^ k * dist x ξ := rfl
        have htri := dist_triangle y (z (k + 2)) (z (k + 1))
        rw [hr1] at hy; rw [hρ1]; rw [pow_succ'] at hy hdz; linarith
    have hrat_k : ρ k / r k ≤ 8 := by
      cases k with
      | zero => dsimp [ρ, r, dyadicAmbRad, dyadicRad]; rw [div_le_iff₀ (by positivity)]; linarith
      | succ k =>
        have h2r : ρ (k + 1) = 2 * r (k + 1) := by dsimp [ρ, r, dyadicAmbRad, dyadicRad]; ring
        rw [h2r, mul_div_cancel_right₀ _ hrk_pos.ne']; norm_num
    have hrat_k1 : ρ k / r (k + 1) ≤ 8 := by
      cases k with
      | zero =>
        have h2r : ρ 0 = 2 * r 1 := by
          dsimp [ρ, r, dyadicAmbRad, dyadicRad]; rw [pow_zero, one_mul]; ring
        rw [h2r, mul_div_cancel_right₀ _ hrk1_pos.ne']; norm_num
      | succ k =>
        have h4r : ρ (k + 1) = 4 * r (k + 2) := by
          dsimp [ρ, r, dyadicAmbRad, dyadicRad]; rw [pow_succ']; ring
        rw [h4r, mul_div_cancel_right₀ _ hrk1_pos.ne']; norm_num
    have hdist_zξ : dist (z k) ξ = ρ k := by
      cases k with
      | zero => dsimp [z, dyadicCenter, ρ, dyadicAmbRad]
      | succ k =>
        have hdiff : z (k + 1) - ξ = (1 / 2 : ℝ) ^ k • (x - ξ) := by dsimp [z, dyadicCenter]; abel
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
        rfl
    have hξ_mem : ξ ∈ Metric.ball (z k) (2 * ρ k) := by
      rw [Metric.mem_ball, dist_comm, hdist_zξ]; linarith
    have hsub_big : Metric.ball (z k) (ρ k) ⊆ Metric.ball x (4 * d) := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      have hdz_x : dist (z k) x ≤ 2 * d := by
        cases k with
        | zero => dsimp [z, dyadicCenter]; rw [dist_self]; positivity
        | succ k =>
          have hdiff : z (k + 1) - x = (1 - (1 / 2 : ℝ) ^ k) • (ξ - x) := by
            dsimp [z, dyadicCenter]; module
          have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
          have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hpow_le),
            ← dist_eq_norm, dist_comm ξ x]
          have : (1 - (1 / 2 : ℝ) ^ k) * dist x ξ ≤ 1 * dist x ξ :=
            mul_le_mul_of_nonneg_right (by linarith) hdist_pos.le
          linarith
      have htri := dist_triangle y (z k) x
      linarith
    refine ⟨hrk_pos, hρ_pos, hρ_le, hsub_k, hsub_k1, hrat_k, hrat_k1, hξ_mem, hsub_big,
      fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hy
    have htri := dist_triangle y (z k) ξ
    linarith
  · have hdiff : z (k + 1) - ξ = (1 / 2 : ℝ) ^ k • (x - ξ) := by
      dsimp [z, dyadicCenter]; abel
    have hdz_ξ : dist (z (k + 1)) ξ = (1 / 2 : ℝ) ^ k * dist x ξ := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    have hr1 : r (k + 1) = (1 / 2 : ℝ) ^ k * (dist x ξ / 2) := rfl
    rw [Metric.mem_ball, hr1] at hy
    have htri := dist_triangle y (z (k + 1)) ξ
    have hlt1 : dist y ξ < (1 / 2 : ℝ) ^ k * (3 / 2 * dist x ξ) := by linarith
    have hlt2 : (1 / 2 : ℝ) ^ k * (3 / 2 * dist x ξ) < (1 / 2 : ℝ) ^ k * (3 * d) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    exact hlt1.trans hlt2

private lemma lehrback_pointwise_maximal_of_nonpos {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p s C₀ : ℝ} (hp : 1 < p) (hC₀ : 0 < C₀)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C₀ * Metric.infDist x (frontier Ω) ^ s) ≤
      ballHausdorffContent s
        (frontier Ω ∩ Metric.ball x (2 * Metric.infDist x (frontier Ω))))
    {β q ε : ℝ} (hβ_le : β ≤ 0) (hq : 1 ≤ q) (hε : 0 < ε)
    (h_exp : q * (1 - β / p - ε) = (n : ℝ) - s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
        ∀ x ∈ Ω,
          ‖u x‖ₑ ≤ ENNReal.ofReal (K * Metric.infDist x (frontier Ω) ^ (1 - β / p)) *
            (TauCeti.maximalFunction volume
              (fun y ↦ (Set.indicator Ω (fun z ↦ ‖fderiv ℝ u z‖ₑ *
                ENNReal.ofReal (Metric.infDist z (frontier Ω) ^ (β / p))) y) ^ q) x) ^ q⁻¹ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  set θ : ℝ := β / p
  have hθ_le : θ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hβ_le hp_pos.le
  set K₁ : ℝ := 2 ^ (2 * n + 2) * max ((3 / 4 : ℝ) ^ (-θ)) ((5 / 4 : ℝ) ^ (-θ)) / 4
  set K_w : ℝ := (2 : ℝ) ^ (-θ)
  set S_max : ℝ := (2 : ℝ) ^ ε + (2 : ℝ) ^ ε * (1 - (1 / 2 : ℝ) ^ ε)⁻¹
  have hK₁_pos : 0 < K₁ := by
    have : 0 < max ((3 / 4 : ℝ) ^ (-θ)) ((5 / 4 : ℝ) ^ (-θ)) :=
      (Real.rpow_pos_of_pos (by norm_num) (-θ)).trans_le (le_max_left _ _)
    dsimp [K₁]; positivity
  have hK_w_pos : 0 < K_w := Real.rpow_pos_of_pos (by norm_num) (-θ)
  have h12_lt : (1 / 2 : ℝ) ^ ε < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hS_max_pos : 0 < S_max := by
    have h1 : 0 < (2 : ℝ) ^ ε := Real.rpow_pos_of_pos (by norm_num) ε
    have h2 : 0 ≤ (2 : ℝ) ^ ε * (1 - (1 / 2 : ℝ) ^ ε)⁻¹ :=
      mul_nonneg h1.le (inv_pos.mpr (sub_pos.mpr h12_lt)).le
    linarith
  set K := K₁ + (2 * (8 : ℝ) ^ n * 2 ^ (n + 1) * K_w * S_max) *
      ((5 * 2 : ℝ) ^ s * (4 : ℝ) ^ n / C₀) ^ q⁻¹
  have hK_pos : 0 < K := by
    have h10s : 0 < (5 * 2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    exact add_pos hK₁_pos (mul_pos (by positivity)
      (Real.rpow_pos_of_pos (div_pos (mul_pos h10s (by positivity)) hC₀) _))
  refine ⟨K, hK_pos, fun u hu_diff _ hu_sub x hx ↦ ?_⟩
  set d := Metric.infDist x (frontier Ω)
  have hd_pos : 0 < d := Metric.infDist_frontier_pos hΩ_open hΩ_proper hx
  have hlocal := local_ball_average_bound hΩ_open hΩ_proper hu_diff hx θ (le_refl 4) hq
  refine pointwise_maximal_of_chain hu_diff hd_pos hq hC₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 4) hK_w_pos (by norm_num : (0 : ℝ) < 8) hS_max_pos hK₁_pos
    h_exp (R_max := 2) (hcov x hx) hlocal fun ξ hξ ↦ ?_
  rcases hξ with ⟨hξ_fr, hξ_ball⟩
  have hd_le_dist : d ≤ dist x ξ := Metric.infDist_le_dist_of_mem hξ_fr
  have hdist_lt : dist x ξ < 2 * d := by rwa [Metric.mem_ball, dist_comm] at hξ_ball
  rcases dyadic_chain_ball_bounds hd_pos hd_le_dist hdist_lt with ⟨hk_props, hk_vanish⟩
  set z := dyadicCenter x ξ
  set r := dyadicRad d (dist x ξ)
  set ρ := dyadicAmbRad (dist x ξ)
  obtain ⟨δ, K', _, hδ_sub, hK'_lt⟩ :=
    exists_pow_half_mul_ball_compl_tsupport hΩ_open hu_sub hξ_fr (c₀ := 3 * d)
  set N : ℕ := K' + 1
  have hBN_zero : ⨍ y in Metric.ball (z N) (r N), u y = 0 := by
    refine setAverage_eq_zero_of_ball_subset_compl_tsupport fun y hy ↦ hδ_sub ?_
    exact Metric.mem_ball.mpr ((hk_vanish K' y hy).trans hK'_lt)
  have hsum_w : ∑ k ∈ Finset.range N, (ρ k / d) ^ ε ≤ S_max := by
    dsimp [N]
    rw [Nat.add_comm K' 1, Finset.sum_range_add]
    have hfirst : ∑ k ∈ Finset.range 1, (ρ k / d) ^ ε ≤ (2 : ℝ) ^ ε := by
      rw [Finset.sum_range_one]
      have hdiv : ρ 0 / d ≤ 2 := (div_le_iff₀ hd_pos).mpr hdist_lt.le
      exact Real.rpow_le_rpow (div_nonneg (hk_props 0).2.1.le hd_pos.le) hdiv hε.le
    have hsecond : ∑ k ∈ Finset.range K', (ρ (1 + k) / d) ^ ε ≤
        (2 : ℝ) ^ ε * (1 - (1 / 2 : ℝ) ^ ε)⁻¹ := by
      have hterm : ∀ k ∈ Finset.range K',
          (ρ (1 + k) / d) ^ ε ≤ (2 : ℝ) ^ ε * ((1 / 2 : ℝ) ^ ε) ^ k := fun k _ ↦ by
        have hρ1 : ρ (1 + k) = (1 / 2 : ℝ) ^ k * dist x ξ := by
          rw [Nat.add_comm 1 k]; rfl
        have hdiv : ρ (1 + k) / d ≤ 2 * (1 / 2 : ℝ) ^ k := by
          rw [hρ1]
          have hle : dist x ξ / d ≤ 2 := (div_le_iff₀ hd_pos).mpr hdist_lt.le
          calc (1 / 2 : ℝ) ^ k * dist x ξ / d = (dist x ξ / d) * (1 / 2 : ℝ) ^ k := by ring
            _ ≤ 2 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hle (by positivity)
        have hpow := Real.rpow_le_rpow (div_nonneg (hk_props _).2.1.le hd_pos.le) hdiv hε.le
        refine hpow.trans_eq ?_
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) ε, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
      calc ∑ k ∈ Finset.range K', (ρ (1 + k) / d) ^ ε
          ≤ ∑ k ∈ Finset.range K', (2 : ℝ) ^ ε * ((1 / 2 : ℝ) ^ ε) ^ k := Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ ε * ∑ k ∈ Finset.range K', ((1 / 2 : ℝ) ^ ε) ^ k := by rw [← Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ ε * (1 - (1 / 2 : ℝ) ^ ε)⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_sum_inv_two_rpow_le hε K') (by positivity)
    exact add_le_add hfirst hsecond
  refine ⟨z, r, ρ, N, Nat.succ_pos K', rfl, rfl, hBN_zero, hsum_w, fun k ↦ ?_⟩
  rcases hk_props k with
    ⟨hrk, hρk, hρk_le, hsub_k, hsub_k1, hrat_k, hrat_k1, hξk, hsub_big, hy_dist⟩
  refine ⟨hrk, hρk, hρk_le, hsub_k, hsub_k1, hrat_k, hrat_k1, hξk, hsub_big, fun y hy ↦ ?_⟩
  have hb := fderiv_enorm_le_of_dist_frontier_le_nonpos hΩ_open hΩ_proper hu_sub
    hθ_le (by positivity : 0 < 2 * ρ k) hξ_fr (hy_dist y hy)
  rwa [Real.mul_rpow (by norm_num) hρk.le] at hb

/-- **Lehrbäck's Boundary Density Criterion for Nonpositive Exponents**: if
$\Omega \subsetneq \mathbb{R}^n$ is a proper open set, $1 < p$, $s \le n$, $C_0 > 0$,
$$\mathcal{H}^s_{\infty,\mathrm{ball}}\bigl(\partial\Omega \cap
  B(x, 2\,\mathrm{dist}(x, \partial\Omega))\bigr) \ge C_0 \, \mathrm{dist}(x, \partial\Omega)^s
  \qquad \text{for every } x \in \Omega,$$
and $\beta \le 0$ satisfies $\beta < p - n + s$, then $\Omega$ admits the $(p, \beta)$-Hardy
inequality. -/
theorem lehrback_weightedHardy_of_hausdorffContent_of_nonpos
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p s C₀ : ℝ} (hp : 1 < p) (hs₁ : s ≤ (n : ℝ)) (hC₀ : 0 < C₀)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C₀ * Metric.infDist x (frontier Ω) ^ s) ≤
      ballHausdorffContent s
        (frontier Ω ∩ Metric.ball x (2 * Metric.infDist x (frontier Ω))))
    {β : ℝ} (hβ_le : β ≤ 0) (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β := by
  obtain ⟨q, ε, hq, hqp, hε, h_exp⟩ := exists_maximal_exponent_pair hp hs₁ hβ
  obtain ⟨K, hK, hpt⟩ := lehrback_pointwise_maximal_of_nonpos
    hΩ_open hΩ_proper hp hC₀ hcov hβ_le hq hε h_exp
  exact admitsWeightedHardy_of_pointwise_maximal hΩ_open hΩ_proper hp hq hqp hK hpt

/-! ### 4. Part C: Full Lehrbäck Boundary Density Criterion -/

/-- **Lehrbäck's Boundary Density Criterion** (J. Lehrbäck, *Proc. Amer. Math. Soc.* 142(5),
2014, 1705–1715, Theorem 1.2): if $\Omega \subsetneq \mathbb{R}^n$ is a proper open set,
$1 < p$, $s \le n - 1$, $C_0 > 0$, and
$$\mathcal{H}^s_{\infty,\mathrm{ball}}\bigl(\partial\Omega \cap
  B(x, 2\,\mathrm{dist}(x, \partial\Omega))\bigr) \ge C_0 \, \mathrm{dist}(x, \partial\Omega)^s
  \qquad \text{for every } x \in \Omega,$$
then $\Omega$ admits the $(p, \beta)$-Hardy inequality for every $\beta < p - n + s$. -/
theorem lehrback_weightedHardy_of_hausdorffContent
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_proper : Ω ≠ Set.univ)
    {p s C₀ : ℝ} (hp : 1 < p) (hs₁ : s ≤ (n : ℝ) - 1) (hC₀ : 0 < C₀)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C₀ * Metric.infDist x (frontier Ω) ^ s) ≤
      ballHausdorffContent s
        (frontier Ω ∩ Metric.ball x (2 * Metric.infDist x (frontier Ω))))
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β := by
  by_cases hβ0 : β ≤ 0
  · exact lehrback_weightedHardy_of_hausdorffContent_of_nonpos
      hΩ_open hΩ_proper hp (by linarith) hC₀ hcov hβ0 hβ
  · push Not at hβ0
    have hq : 1 < p - β := by linarith
    have h0 : (0 : ℝ) < (p - β) - (n : ℝ) + s := by linarith
    have h_unw : AdmitsWeightedHardy Ω (p - β) 0 :=
      lehrback_weightedHardy_of_hausdorffContent_of_nonpos
        hΩ_open hΩ_proper hq (by linarith) hC₀ hcov le_rfl h0
    exact admitsWeightedHardy_of_unweighted hΩ_open hΩ_proper hp hβ0 hq h_unw

end PaperLib.MeasureTheory
