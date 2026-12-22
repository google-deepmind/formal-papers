module

public import PaperLib.Algebra.ContinuedFractions.Comparison
public import PaperLib.Algebra.ContinuedFractions.RankinCover
public import PaperLib.MeasureTheory.Geometric.CantorGap
public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Two-Scale Continued-Fraction Sets and Hausdorff Dimension

Hausdorff dimension formula on `(0, 1)` for two-scale continued-fraction sets
`GenContFract.twoScaleCFSet` (Fan–Liao–Wang–Wu): for any sequence `s : ℕ → ℝ` with `1 ≤ s n`
for all `n ≥ 1` and `(1 / n) ∑_{k=1}^n log (s k) → ∞`,
$$\dim_{\mathrm{H}} \{x \in (0, 1) \mid \forall n \ge 1,\; s_n \le a_n(x) \le 2 s_n\}
  = \left(2 + \limsup_{n \to \infty}
    \frac{\log s_{n+1}}{\sum_{k=1}^n \log s_k}\right)^{-1}.$$

The upper bound (`GenContFract.dimH_twoScaleCFSet_le`) covers `twoScaleCFSet s` along a
`limsup`-realizing subsequence by tail cylinder unions `cylinderTailUnion` and applies
`GenContFract.rankin_tailUnion_sum` from `PaperLib.Algebra.ContinuedFractions.RankinCover`.
The lower bound (`GenContFract.dimH_twoScaleCFSet_ge`) pushes forward
`MeasureTheory.uniformBranchMeasure` on `∏ k, Fin (digitFinset s k).card` along `infEvalInt 0`
and applies the pointwise mass distribution principle
`MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul`.

## Main declarations

* `GenContFract.twoScaleCFSet`, `GenContFract.twoScaleCFSet_def`,
  `GenContFract.mem_twoScaleCFSet_iff`.
* `GenContFract.dimH_twoScaleCFSet_le`, `GenContFract.dimH_twoScaleCFSet_ge`,
  `GenContFract.dimH_twoScaleCFSet`.

## References

* Lulu Fang, Lei Shang, Min Wu, *On upper and lower fast Knintchine spectra of continued
  fractions*, arXiv:2110.00787 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

section Definitions

/-- Two-scale continued-fraction set
`{x ∈ (0, 1) | ∀ n ≥ 1, s n ≤ cfDigit x n ≤ 2 * s n}`. -/
def twoScaleCFSet (s : ℕ → ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∀ n : ℕ, 1 ≤ n → s n ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) ≤ 2 * s n}

/-- Definitional unfolding of `GenContFract.twoScaleCFSet`. -/
theorem twoScaleCFSet_def (s : ℕ → ℝ) :
    twoScaleCFSet s =
      {x ∈ Ioo (0 : ℝ) 1 |
        ∀ n : ℕ, 1 ≤ n → s n ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) ≤ 2 * s n} :=
  rfl

/-- Membership characterization of `GenContFract.twoScaleCFSet`. -/
@[simp, grind =]
theorem mem_twoScaleCFSet_iff {s : ℕ → ℝ} {x : ℝ} :
    x ∈ twoScaleCFSet s ↔
      x ∈ Ioo (0 : ℝ) 1 ∧
        ∀ n : ℕ, 1 ≤ n → s n ≤ (cfDigit x n : ℝ) ∧ (cfDigit x n : ℝ) ≤ 2 * s n :=
  Iff.rfl

end Definitions

section UpperBound

private lemma tendsto_sum_log_of_div_atTop {s : ℕ → ℝ}
    (hsinf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Real.log (s k)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hsinf.eventually_ge_atTop 1).and (eventually_ge_atTop (max 1 ⌈B⌉₊)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  have hn1 : 1 ≤ n := (le_max_left 1 ⌈B⌉₊).trans h2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hBn : B ≤ (n : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast (le_max_right 1 ⌈B⌉₊).trans h2)
  have h1' := (le_div_iff₀ hn_pos).mp h1
  linarith

private lemma tendsto_log_add_mul_div_zero {a b : ℝ} (hb : 0 < b)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ ↦ Real.log (a + b * f n) / f n) atTop (𝓝 0) := by
  have hlin : Tendsto (fun n : ℕ ↦ a + b * f n) atTop atTop :=
    tendsto_const_nhds.add_atTop (hf.const_mul_atTop hb)
  have hlog : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcomp : Tendsto (fun n : ℕ ↦ Real.log (a + b * f n) / (a + b * f n)) atTop (𝓝 0) :=
    hlog.comp hlin
  have hratio : Tendsto (fun n : ℕ ↦ (a + b * f n) / f n) atTop (𝓝 b) := by
    have heq : ∀ᶠ n : ℕ in atTop, (a + b * f n) / f n = a / f n + b := by
      filter_upwards [hf.eventually_ne_atTop 0] with n hn
      field_simp [hn]
    have hadd := ((tendsto_const_nhds (x := a)).div_atTop hf).add (tendsto_const_nhds (x := b))
    rw [zero_add] at hadd
    exact hadd.congr' (heq.mono fun _ h ↦ h.symm)
  have hmul := hcomp.mul hratio
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0, hlin.eventually_gt_atTop 0] with n hn1 hn2
  field_simp [hn1.ne', hn2.ne']

/-- Upper bound on the Hausdorff dimension of `GenContFract.twoScaleCFSet`. -/
theorem dimH_twoScaleCFSet_le {s : ℕ → ℝ} (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n)
    (hsinf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) atTop atTop) :
    dimH (twoScaleCFSet s) ≤
      (2 + limsup (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop)⁻¹ := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, Real.log (s k)
  let L : ℝ≥0∞ := limsup (fun n : ℕ ↦ ENNReal.ofReal (Real.log (s (n + 1)) / S n)) atTop
  change dimH (twoScaleCFSet s) ≤ (2 + L)⁻¹
  have hhalf : dimH (twoScaleCFSet s) ≤ 1 / 2 := by
    refine dimH_le_half_of_subset_tendsto_div fun x ⟨hx, hxs⟩ ↦ ⟨hx, ?_⟩
    refine tendsto_atTop_mono (fun n ↦ div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k hk ↦ Real.log_le_log (by linarith [hs1 k (Finset.mem_Icc.mp hk).1])
        (hxs k (Finset.mem_Icc.mp hk).1).1) (Nat.cast_nonneg n)) hsinf
  refine le_of_forall_gt_imp_ge_of_dense fun t_enn ht_enn ↦ ?_
  rcases lt_or_ge (1 / 2 : ℝ≥0∞) t_enn with ht_half | ht_half
  · exact hhalf.trans ht_half.le
  have hhalf_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have ht_ne_top : t_enn ≠ ⊤ := (ht_half.trans_lt hhalf_top.lt_top).ne
  have ht_pos : 0 < t_enn := pos_of_gt ht_enn
  let t : ℝ := t_enn.toReal
  have ht0 : 0 < t := ENNReal.toReal_pos ht_pos.ne' ht_ne_top
  have ht_le_half : t ≤ 1 / 2 := by simpa [t] using ENNReal.toReal_mono hhalf_top ht_half
  have ht_eq : t_enn = ENNReal.ofReal t := (ENNReal.ofReal_toReal ht_ne_top).symm
  rw [ht_eq] at ht_enn ⊢
  have hinv_lt : ENNReal.ofReal t⁻¹ < 2 + L := by
    have h1 := ENNReal.inv_lt_iff_inv_lt.mp ht_enn
    rwa [ENNReal.ofReal_inv_of_pos ht0]
  have hS_tend : Tendsto S atTop atTop := tendsto_sum_log_of_div_atTop hsinf
  have hex_u : ∃ u δ : ℝ, 0 ≤ u ∧ 0 < δ ∧ 1 + δ ≤ t * (2 + u) ∧
      ∃ᶠ n in atTop, u ≤ Real.log (s (n + 1)) / S n ∧ 1 ≤ S n := by
    have hS_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ S n := hS_tend.eventually_ge_atTop 1
    rcases eq_or_ne L 0 with hL0 | hL0
    · rw [hL0, add_zero, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hinv_lt
      have h2t : 1 < 2 * t := (inv_lt_iff_one_lt_mul₀ ht0).mp hinv_lt
      refine ⟨0, (2 * t - 1) / 2, le_rfl, by linarith, by linarith, ?_⟩
      exact hS_ev.frequently.mono fun n hn ↦
        ⟨div_nonneg (Real.log_nonneg (hs1 (n + 1) (by omega))) (by linarith), hn⟩
    · have hL_pos : 0 < L := pos_iff_ne_zero.mpr hL0
      let a : ℝ := max 0 (t⁻¹ - 2)
      have ha0 : 0 ≤ a := le_max_left 0 _
      have ha_lt : ENNReal.ofReal a < L := by
        have hmax_lt : ENNReal.ofReal (2 + a) < 2 + L := by
          have h2a : 2 + a = max 2 t⁻¹ := by
            rcases le_total 0 (t⁻¹ - 2) with h | h <;> simp [a, h] <;> linarith
          rw [h2a, ENNReal.ofReal_max]
          refine max_lt ?_ hinv_lt
          simpa using ENNReal.add_lt_add_left (by simp : (2 : ℝ≥0∞) ≠ ⊤) hL_pos
        rw [ENNReal.ofReal_add (by norm_num) ha0, show ENNReal.ofReal 2 = 2 by norm_num] at hmax_lt
        exact (ENNReal.add_lt_add_iff_left (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mp hmax_lt
      obtain ⟨u, hau, huL⟩ : ∃ u : ℝ, a < u ∧ ENNReal.ofReal u < L := by
        by_cases htop : L = ⊤
        · exact ⟨a + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
        · have hL_real_pos : 0 < L.toReal := ENNReal.toReal_pos hL0 htop
          have ha_lt_real : a < L.toReal := by
            have := ha_lt
            rw [← ENNReal.ofReal_toReal htop] at this
            exact (ENNReal.ofReal_lt_ofReal_iff hL_real_pos).mp this
          have hmid_lt : (a + L.toReal) / 2 < L.toReal := by linarith
          refine ⟨(a + L.toReal) / 2, by linarith, ?_⟩
          conv_rhs => rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff hL_real_pos).mpr hmid_lt
      have hu0 : 0 ≤ u := ha0.trans hau.le
      have ha_ge : t⁻¹ - 2 ≤ a := le_max_right 0 (t⁻¹ - 2)
      have hlt_inv : t⁻¹ < 2 + u := by linarith
      have htu : 1 < t * (2 + u) := by
        rw [mul_comm]
        exact (inv_lt_iff_one_lt_mul₀ ht0).mp hlt_inv
      refine ⟨u, (t * (2 + u) - 1) / 2, hu0, by linarith, by linarith, ?_⟩
      have hfreq : ∃ᶠ n in atTop,
          ENNReal.ofReal u < ENNReal.ofReal (Real.log (s (n + 1)) / S n) :=
        frequently_lt_of_lt_limsup (h := huL)
      refine (hfreq.and_eventually hS_ev).mono fun n ⟨hn1, hn2⟩ ↦ ⟨?_, hn2⟩
      have hpos : 0 < Real.log (s (n + 1)) / S n := ENNReal.ofReal_pos.mp (pos_of_gt hn1)
      exact ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hn1).le
  obtain ⟨u, δ, hu0, hδ0, htu, hfreq⟩ := hex_u
  have hlog_ratio : Tendsto
      (fun n : ℕ ↦ Real.log (Real.exp 1 + 2 * Real.exp 1 * Real.log 2 +
        2 * Real.exp 1 * (S n / n)) / (S n / n)) atTop (𝓝 0) :=
    tendsto_log_add_mul_div_zero (by positivity) hsinf
  have hgood : ∀ k : ℕ, ∃ n : ℕ, k + 1 ≤ n ∧
      u ≤ Real.log (s (n + 1)) / S n ∧ 1 ≤ S n ∧ 2 * Real.log 2 / δ ≤ S n / n ∧
      Real.log (Real.exp 1 + 2 * Real.exp 1 * Real.log 2 +
        2 * Real.exp 1 * (S n / n)) / (S n / n) ≤ δ / 2 := by
    intro k
    have hev : ∀ᶠ n : ℕ in atTop, k + 1 ≤ n ∧ 2 * Real.log 2 / δ ≤ S n / n ∧
        Real.log (Real.exp 1 + 2 * Real.exp 1 * Real.log 2 +
          2 * Real.exp 1 * (S n / n)) / (S n / n) ≤ δ / 2 :=
      (eventually_ge_atTop (k + 1)).and
        ((hsinf.eventually_ge_atTop (2 * Real.log 2 / δ)).and
          (hlog_ratio.eventually_le_const (by linarith)))
    obtain ⟨n, ⟨hn1, hn2⟩, hn3, hn4, hn5⟩ := (hfreq.and_eventually hev).exists
    exact ⟨n, hn3, hn1, hn2, hn4, hn5⟩
  choose nSeq hnSeq_ge hnSeq_u hnSeq_S hnSeq_div hnSeq_log using hgood
  let r : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (1 / (nSeq k : ℝ) ^ 2)
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hn_tend : Tendsto (fun k : ℕ ↦ (nSeq k : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun k ↦ le_trans (Nat.le_succ k) (hnSeq_ge k)) tendsto_id))
    have hdiv0 : Tendsto (fun k : ℕ ↦ ((nSeq k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hn_tend
    have hcomp : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((nSeq k : ℝ) ^ 2)⁻¹)
        atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hdiv0
    rw [ENNReal.ofReal_zero] at hcomp
    simpa only [r, one_div] using hcomp
  let I : ∀ k, Finset (Fin (nSeq k) → ℕ) := fun k ↦
    Nat.boundedProdTuples ⌊2 ^ nSeq k * Real.exp (S (nSeq k))⌋₊ (nSeq k)
  let U : ∀ k, (Fin (nSeq k) → ℕ) → Set ℝ := fun k σ ↦
    cylinderTailUnion (extendTuple σ) (nSeq k) ⌈s (nSeq k + 1)⌉₊
  refine dimH_le_of_finset_cover ht0 hr_tend I U ?_ ?_ ?_
  · intro k σ hσ
    have hσ_mem := (Nat.mem_boundedProdTuples_floor_iff (by positivity)).mp hσ
    have ha_pos : ∀ j, 1 ≤ j → j ≤ nSeq k → 1 ≤ extendTuple σ j :=
      fun j _ _ ↦ extendTuple_pos hσ_mem.1 j
    have hcut1 : 1 ≤ ⌈s (nSeq k + 1)⌉₊ :=
      Nat.one_le_ceil_iff.mpr (by linarith [hs1 (nSeq k + 1) (by omega)])
    refine (ediam_cylinderTailUnion_le ha_pos hcut1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hq_ge : (nSeq k : ℝ) ≤ cfDenSeq (extendTuple σ) (nSeq k) :=
      by exact_mod_cast le_cfDenSeq ha_pos
    have hn_pos : (0 : ℝ) < nSeq k :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) (hnSeq_ge k))
    have hs_ge : (1 : ℝ) ≤ ⌈s (nSeq k + 1)⌉₊ := Nat.one_le_cast.mpr hcut1
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · intro k x ⟨hx, hxs⟩
    have ha1 : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j := fun j hj ↦
      by exact_mod_cast (by linarith [hs1 j hj, (hxs j hj).1] : (1 : ℝ) ≤ cfDigit x j)
    have hirr : Irrational x := irrational_of_one_le_all hx ha1
    let σ : Fin (nSeq k) → ℕ := fun i ↦ cfDigit x (i.val + 1)
    have hσ_mem : σ ∈ I k := by
      rw [Nat.mem_boundedProdTuples_floor_iff (by positivity)]
      refine ⟨fun i ↦ ha1 (i.val + 1) (by omega), ?_⟩
      have hterm : ∀ i : Fin (nSeq k), (σ i : ℝ) ≤ 2 * s (i.val + 1) :=
        fun i ↦ (hxs (i.val + 1) (by omega)).2
      calc (∏ i : Fin (nSeq k), (σ i : ℝ))
          ≤ ∏ i : Fin (nSeq k), (2 * s (i.val + 1)) :=
              Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ hterm i
        _ = 2 ^ nSeq k * ∏ i : Fin (nSeq k), s (i.val + 1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = 2 ^ nSeq k * Real.exp (S (nSeq k)) := by
              congr 1
              have hexp_eq : (∏ i : Fin (nSeq k), s (i.val + 1)) =
                  ∏ j ∈ Finset.Icc 1 (nSeq k), Real.exp (Real.log (s j)) := by
                refine Finset.prod_bij (fun i _ ↦ i.val + 1)
                  (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                  (fun _ _ _ _ h ↦ Fin.ext (by omega))
                  (fun j hj ↦ have hj' := Finset.mem_Icc.mp hj
                    ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
                  (fun i _ ↦ (Real.exp_log (by linarith [hs1 (i.val + 1) (by omega)])).symm)
              rw [hexp_eq, Real.exp_sum]
    have hceil : ⌈s (nSeq k + 1)⌉₊ ≤ cfDigit x (nSeq k + 1) :=
      Nat.ceil_le.mpr (hxs (nSeq k + 1) (by omega)).1
    exact Set.mem_iUnion₂.mpr ⟨σ, hσ_mem,
      mem_cylinderTailUnion_of_irrational hx hirr (ha1 (nSeq k + 1) (by omega)) hceil⟩
  · intro k
    let m : ℕ := nSeq k
    have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 k) (hnSeq_ge k)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hSm : 1 ≤ S m := hnSeq_S k
    have hSm0 : 0 ≤ S m := by linarith
    let M₀ : ℝ := 2 ^ m * Real.exp (S m)
    have hM₀_gt1 : 1 < M₀ := by
      have h2m : (1 : ℝ) < 2 ^ m := one_lt_pow₀ (by norm_num) (by omega)
      have hexp1 : 1 ≤ Real.exp (S m) := Real.one_le_exp hSm0
      dsimp only [M₀]
      nlinarith
    have hs_m1 : 1 ≤ s (m + 1) := hs1 (m + 1) (by omega)
    have hrank := rankin_tailUnion_sum hm1 hM₀_gt1 (by positivity : 0 ≤ (s (m + 1))⁻¹)
      ht0 (by linarith : 2 * t ≤ 1) (fun _ ↦ ⌈s (m + 1)⌉₊)
      (fun _ _ _ ↦ Nat.one_le_ceil_iff.mpr (by linarith))
      (fun σ hσ _ ↦ by
        have hP_pos : 0 < ∏ i : Fin m, (σ i : ℝ) :=
          Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hσ i)
        have hceil : s (m + 1) ≤ (⌈s (m + 1)⌉₊ : ℝ) := Nat.le_ceil _
        rw [Real.rpow_neg hP_pos.le, Real.rpow_two, ← mul_inv, one_div]
        exact inv_anti₀ (by positivity) (by gcongr))
    refine hrank.trans (ENNReal.ofReal_le_one.mpr ?_)
    have hlogM₀ : Real.log M₀ = (m : ℝ) * Real.log 2 + S m := by
      dsimp only [M₀]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    have hA_eq : (s (m + 1))⁻¹ ^ t = Real.exp (-t * Real.log (s (m + 1))) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul (by linarith),
        Real.rpow_def_of_pos (by linarith)]
      congr 1
      ring
    have hM_eq : M₀ ^ (1 - 2 * t) = Real.exp ((1 - 2 * t) * ((m : ℝ) * Real.log 2 + S m)) := by
      rw [Real.rpow_def_of_pos (by linarith), hlogM₀]
      ring_nf
    have hB_pos : 0 < Real.exp 1 + 2 * Real.exp 1 * Real.log 2 + 2 * Real.exp 1 * (S m / m) :=
      by positivity
    have hB_eq : (Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m) ^ m =
        Real.exp ((m : ℝ) * Real.log (Real.exp 1 + 2 * Real.exp 1 * Real.log 2 +
          2 * Real.exp 1 * (S m / m))) := by
      have hdiv_eq : Real.exp 1 + 2 * Real.exp 1 * Real.log M₀ / m =
          Real.exp 1 + 2 * Real.exp 1 * Real.log 2 + 2 * Real.exp 1 * (S m / m) := by
        rw [hlogM₀]
        field_simp [hm_pos.ne']
        ring
      rw [hdiv_eq, ← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos, mul_comm]
    rw [hA_eq, hM_eq, hB_eq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    have h1 : -t * Real.log (s (m + 1)) + (1 - 2 * t) * S m ≤ -δ * S m := by
      have hu_mul : u * S m ≤ Real.log (s (m + 1)) := (le_div_iff₀ (by linarith)).mp (hnSeq_u k)
      have htu_mul : t * (u * S m) ≤ t * Real.log (s (m + 1)) :=
        mul_le_mul_of_nonneg_left hu_mul ht0.le
      nlinarith
    have h2 : (1 - 2 * t) * ((m : ℝ) * Real.log 2) ≤ (δ / 2) * S m := by
      have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h12t : 1 - 2 * t ≤ 1 := by linarith
      have hm_log2 : (m : ℝ) * Real.log 2 ≤ (δ / 2) * S m := by
        have hdiv_le : 2 * Real.log 2 / δ ≤ S m / m := hnSeq_div k
        have hm1 : 2 * Real.log 2 ≤ δ * (S m / m) := (div_le_iff₀' hδ0).mp hdiv_le
        have hm2 : (m : ℝ) * (2 * Real.log 2) ≤ (m : ℝ) * (δ * (S m / m)) :=
          mul_le_mul_of_nonneg_left hm1 hm_pos.le
        have hm3 : (m : ℝ) * (δ * (S m / m)) = δ * S m := by
          field_simp [hm_pos.ne']
        linarith
      calc (1 - 2 * t) * ((m : ℝ) * Real.log 2)
          ≤ 1 * ((m : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_right h12t (mul_nonneg hm_pos.le hlog2_pos)
        _ ≤ (δ / 2) * S m := by linarith
    have h3 : (m : ℝ) * Real.log (Real.exp 1 + 2 * Real.exp 1 * Real.log 2 +
        2 * Real.exp 1 * (S m / m)) ≤ (δ / 2) * S m := by
      have hSm_pos : 0 < S m / m := div_pos (by linarith) hm_pos
      have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ hSm_pos).mp (hnSeq_log k)) hm_pos.le
      have hrhs : (m : ℝ) * ((δ / 2) * (S m / m)) = (δ / 2) * S m := by
        field_simp [hm_pos.ne']
      linarith
    linarith

end UpperBound

section LowerBound

private noncomputable def digitFinset (s : ℕ → ℝ) (k : ℕ) : Finset ℕ :=
  if s (k + 1) < 2 then {2} else Finset.Icc ⌈s (k + 1)⌉₊ ⌊2 * s (k + 1)⌋₊

private lemma digitFinset_nonempty {s : ℕ → ℝ} (k : ℕ) :
    (digitFinset s k).Nonempty := by
  dsimp only [digitFinset]
  split_ifs with hlt
  · exact Finset.singleton_nonempty 2
  · have hs2 : 2 ≤ s (k + 1) := not_lt.mp hlt
    have hceil_lt : (⌈s (k + 1)⌉₊ : ℝ) < s (k + 1) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hle : (⌈s (k + 1)⌉₊ : ℝ) ≤ 2 * s (k + 1) := by linarith
    exact ⟨⌈s (k + 1)⌉₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor hle⟩⟩

private lemma half_le_card_digitFinset {s : ℕ → ℝ} (k : ℕ) :
    s (k + 1) / 2 ≤ ((digitFinset s k).card : ℝ) := by
  dsimp only [digitFinset]
  split_ifs with hlt
  · simp only [Finset.card_singleton, Nat.cast_one]
    linarith
  · have hs2 : 2 ≤ s (k + 1) := not_lt.mp hlt
    have hceil_lt : (⌈s (k + 1)⌉₊ : ℝ) < s (k + 1) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hle_nat : ⌈s (k + 1)⌉₊ ≤ ⌊2 * s (k + 1)⌋₊ := Nat.le_floor (by linarith)
    have hfloor_gt : 2 * s (k + 1) - 1 < (⌊2 * s (k + 1)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor (2 * s (k + 1))
    rw [Nat.card_Icc]
    have hcard_real : ((⌊2 * s (k + 1)⌋₊ + 1 - ⌈s (k + 1)⌉₊ : ℕ) : ℝ) =
        (⌊2 * s (k + 1)⌋₊ : ℝ) + 1 - (⌈s (k + 1)⌉₊ : ℝ) := by
      have hle1 : ⌈s (k + 1)⌉₊ ≤ ⌊2 * s (k + 1)⌋₊ + 1 := by omega
      rw [Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
    linarith

private lemma mem_digitFinset_bounds {s : ℕ → ℝ} (k : ℕ) (hs : 1 ≤ s (k + 1)) {d : ℕ}
    (hd : d ∈ digitFinset s k) :
    2 ≤ d ∧ s (k + 1) ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2 * s (k + 1) := by
  dsimp only [digitFinset] at hd
  split_ifs at hd with hlt
  · obtain rfl := Finset.mem_singleton.mp hd
    refine ⟨le_rfl, hlt.le, ?_⟩
    norm_num
    linarith
  · have hs2 : 2 ≤ s (k + 1) := not_lt.mp hlt
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
    have h2_ceil : 2 ≤ ⌈s (k + 1)⌉₊ := by exact_mod_cast hs2.trans (Nat.le_ceil _)
    have hs_le : s (k + 1) ≤ (d : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hd_le : (d : ℝ) ≤ 2 * s (k + 1) :=
      (by exact_mod_cast h2 : (d : ℝ) ≤ ⌊2 * s (k + 1)⌋₊).trans (Nat.floor_le (by linarith))
    exact ⟨h2_ceil.trans h1, hs_le, hd_le⟩

private noncomputable def digitEquiv (s : ℕ → ℝ) (k : ℕ) :
    Fin (digitFinset s k).card ≃ digitFinset s k :=
  (digitFinset s k).equivFin.symm

private noncomputable def twoScalePath (s : ℕ → ℝ)
    (ω : ∀ k : ℕ, Fin (digitFinset s k).card) (j : ℕ) : ℕ :=
  if 1 ≤ j then (digitEquiv s (j - 1) (ω (j - 1))).val else 1

@[simp]
private lemma twoScalePath_apply {s : ℕ → ℝ}
    (ω : ∀ k : ℕ, Fin (digitFinset s k).card) {j : ℕ} (hj : 1 ≤ j) :
    twoScalePath s ω j = (digitEquiv s (j - 1) (ω (j - 1))).val := by
  simp only [twoScalePath, hj, ↓reduceIte]

private lemma twoScalePath_bounds {s : ℕ → ℝ} (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n)
    (ω : ∀ k : ℕ, Fin (digitFinset s k).card) (j : ℕ) (hj : 1 ≤ j) :
    2 ≤ twoScalePath s ω j ∧
      s j ≤ (twoScalePath s ω j : ℝ) ∧ (twoScalePath s ω j : ℝ) ≤ 2 * s j := by
  rw [twoScalePath_apply ω hj]
  simpa [Nat.sub_add_cancel hj] using
    mem_digitFinset_bounds (j - 1) (by simpa [Nat.sub_add_cancel hj] using hs1 j hj)
      (digitEquiv s (j - 1) (ω (j - 1))).property

private lemma twoScalePath_two {s : ℕ → ℝ} (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n)
    (ω : ∀ k : ℕ, Fin (digitFinset s k).card) (j : ℕ) (hj : 1 ≤ j) :
    2 ≤ twoScalePath s ω j :=
  (twoScalePath_bounds hs1 ω j hj).1

private lemma twoScalePath_one {s : ℕ → ℝ} (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n)
    (ω : ∀ k : ℕ, Fin (digitFinset s k).card) (j : ℕ) (hj : 1 ≤ j) :
    1 ≤ twoScalePath s ω j :=
  le_trans (by norm_num) (twoScalePath_two hs1 ω j hj)

private lemma infEvalInt_zero_lt_half_of_two_le {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 2 ≤ a i) :
    0 < infEvalInt 0 a ∧ infEvalInt 0 a < 1 / 2 := by
  have ha1 : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ le_trans (by norm_num) (ha i hi)
  refine ⟨infEvalInt_zero_pos ha1, ?_⟩
  rw [infEvalInt_eq_add_inv 0 ha1, Int.cast_zero, zero_add]
  have ha'_pos : ∀ i, 1 ≤ i → 1 ≤ a (i + 1) := fun i hi ↦ ha1 (i + 1) (by omega)
  have hlt : (2 : ℝ) < infEvalInt (a 1 : ℤ) (fun i ↦ a (i + 1)) := by
    rw [infEvalInt_eq_add (a 1 : ℤ) ha'_pos, Int.cast_natCast]
    have ha1_ge2 : (2 : ℝ) ≤ a 1 := by exact_mod_cast ha 1 le_rfl
    linarith [infEvalInt_zero_pos ha'_pos]
  rw [one_div]
  exact inv_strictAnti₀ (by norm_num) hlt

private lemma twoScale_path_dist_ge {a b : ℕ → ℕ}
    (ha : ∀ i, 1 ≤ i → 2 ≤ a i) (hb : ∀ i, 1 ≤ i → 2 ≤ b i)
    {k : ℕ} (hk : 1 ≤ k) (hpre : ∀ i, 1 ≤ i → i < k → a i = b i) (hne : a k ≠ b k)
    (hak_le : (a k : ℝ) ≤ 2 * (b k : ℝ)) :
    1 / (32 * (cfDenSeq b k : ℝ) ^ 2) < |infEvalInt 0 a - infEvalInt 0 b| := by
  have ha1 : ∀ i, 1 ≤ i → 1 ≤ a i := fun i hi ↦ le_trans (by norm_num) (ha i hi)
  have hb1 : ∀ i, 1 ≤ i → 1 ≤ b i := fun i hi ↦ le_trans (by norm_num) (hb i hi)
  have hau :=
    infEvalInt_zero_lt_half_of_two_le (a := fun i ↦ a (i + k)) fun i hi ↦ ha (i + k) (by omega)
  have hbu :=
    infEvalInt_zero_lt_half_of_two_le (a := fun i ↦ b (i + k)) fun i hi ↦ hb (i + k) (by omega)
  have hau0 := hau.1
  have hau2 := hau.2
  have hbu0 := hbu.1
  have hbu2 := hbu.2
  have hα_eq :
      infEvalInt (a k : ℤ) (fun i ↦ a (i + k)) = (a k : ℝ) + infEvalInt 0 (fun i ↦ a (i + k)) := by
    rw [infEvalInt_eq_add (a k : ℤ) fun i hi ↦ ha1 (i + k) (by omega), Int.cast_natCast]
  have hβ_eq :
      infEvalInt (b k : ℤ) (fun i ↦ b (i + k)) = (b k : ℝ) + infEvalInt 0 (fun i ↦ b (i + k)) := by
    rw [infEvalInt_eq_add (b k : ℤ) fun i hi ↦ hb1 (i + k) (by omega), Int.cast_natCast]
  have hnum : (1 / 2 : ℝ) <
      |infEvalInt (a k : ℤ) (fun i ↦ a (i + k)) - infEvalInt (b k : ℤ) (fun i ↦ b (i + k))| := by
    rw [hα_eq, hβ_eq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnat : (a k : ℝ) + 1 ≤ b k := by exact_mod_cast (by omega : a k + 1 ≤ b k)
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · have hnat : (b k : ℝ) + 1 ≤ a k := by exact_mod_cast (by omega : b k + 1 ≤ a k)
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have ha_eq : infEvalInt 0 a = 1 / infEvalInt (a 1 : ℤ) (fun i ↦ a (i + 1)) := by
      simpa using infEvalInt_eq_add_inv 0 ha1
    have hb_eq : infEvalInt 0 b = 1 / infEvalInt (b 1 : ℤ) (fun i ↦ b (i + 1)) := by
      simpa using infEvalInt_eq_add_inv 0 hb1
    set α := infEvalInt (a 1 : ℤ) (fun i ↦ a (i + 1))
    set β := infEvalInt (b 1 : ℤ) (fun i ↦ b (i + 1))
    have ha1_pos : (0 : ℝ) < a 1 := Nat.cast_pos.mpr (ha1 1 le_rfl)
    have hb1_pos : (0 : ℝ) < b 1 := Nat.cast_pos.mpr (hb1 1 le_rfl)
    have hα_pos : 0 < α := by rw [hα_eq]; exact add_pos ha1_pos hau0
    have hβ_pos : 0 < β := by rw [hβ_eq]; exact add_pos hb1_pos hbu0
    have hqb_eq : (cfDenSeq b 1 : ℝ) = (b 1 : ℝ) := by rw [cfDenSeq_one]
    have hqb_pos : (0 : ℝ) < cfDenSeq b 1 := by rw [hqb_eq]; exact hb1_pos
    have ha1_le : (a 1 : ℝ) ≤ 2 * (b 1 : ℝ) := hak_le
    have hα_lt : α < 4 * (cfDenSeq b 1 : ℝ) := by
      have h1 : (1 : ℝ) ≤ b 1 := by exact_mod_cast hb1 1 le_rfl
      calc α = (a 1 : ℝ) + infEvalInt 0 (fun i ↦ a (i + 1)) := hα_eq
        _ < 2 * (b 1 : ℝ) + 1 / 2 := add_lt_add_of_le_of_lt hak_le hau.2
        _ ≤ 4 * (cfDenSeq b 1 : ℝ) := by rw [hqb_eq]; linarith
    have hβ_lt : β < 4 * (cfDenSeq b 1 : ℝ) := by
      have h1 : (1 : ℝ) ≤ b 1 := by exact_mod_cast hb1 1 le_rfl
      calc β = (b 1 : ℝ) + infEvalInt 0 (fun i ↦ b (i + 1)) := hβ_eq
        _ < (b 1 : ℝ) + 1 / 2 := by linarith
        _ ≤ 4 * (cfDenSeq b 1 : ℝ) := by rw [hqb_eq]; linarith
    have hden_lt : α * β < 16 * (cfDenSeq b 1 : ℝ) ^ 2 := by
      have hmul := mul_lt_mul'' hα_lt hβ_lt hα_pos.le hβ_pos.le
      linarith
    have hsub : |infEvalInt 0 a - infEvalInt 0 b| = |α - β| / (α * β) := by
      rw [ha_eq, hb_eq, div_sub_div _ _ hα_pos.ne' hβ_pos.ne', one_mul, mul_one, abs_div,
        abs_sub_comm, abs_of_pos (mul_pos hα_pos hβ_pos)]
    rw [hsub]
    calc 1 / (32 * (cfDenSeq b 1 : ℝ) ^ 2)
        = (1 / 2) / (16 * (cfDenSeq b 1 : ℝ) ^ 2) := by ring
      _ < |α - β| / (16 * (cfDenSeq b 1 : ℝ) ^ 2) :=
          div_lt_div_of_pos_right hnum (by positivity)
      _ < |α - β| / (α * β) :=
          div_lt_div_of_pos_left (by positivity) (mul_pos hα_pos hβ_pos) hden_lt
  · have hq_congr1 : cfDenSeq a (k - 1) = cfDenSeq b (k - 1) :=
      cfDenSeq_congr fun j hj1 hj2 ↦ hpre j hj1 (by omega)
    have hq_congr2 : cfDenSeq a (k - 2) = cfDenSeq b (k - 2) :=
      cfDenSeq_congr fun j hj1 hj2 ↦ hpre j hj1 (by omega)
    have habs := abs_infEvalInt_sub_of_prefix_eq 0 hk2 ha1 hb1 hpre
    simp only [Nat.add_comm k, hq_congr1, hq_congr2] at habs
    rw [habs]
    set α := infEvalInt (a k : ℤ) (fun i ↦ a (i + k))
    set β := infEvalInt (b k : ℤ) (fun i ↦ b (i + k))
    have hak_pos : (0 : ℝ) < a k := Nat.cast_pos.mpr (ha1 k hk)
    have hbk_pos : (0 : ℝ) < b k := Nat.cast_pos.mpr (hb1 k hk)
    have hα_pos' : 0 < α := by rw [hα_eq]; exact add_pos hak_pos hau0
    have hβ_pos' : 0 < β := by rw [hβ_eq]; exact add_pos hbk_pos hbu0
    have hq1_pos : (0 : ℝ) < cfDenSeq b (k - 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ hb1 j hj)
    have hq2_nonneg : (0 : ℝ) ≤ cfDenSeq b (k - 2) := Nat.cast_nonneg _
    have hqk_pos : (0 : ℝ) < cfDenSeq b k :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ hb1 j hj)
    have hq_rec : (cfDenSeq b k : ℝ) =
        (b k : ℝ) * cfDenSeq b (k - 1) + cfDenSeq b (k - 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, cfDenSeq_add_two]
      push_cast
      ring
    have hq1_le_qk : (cfDenSeq b (k - 1) : ℝ) ≤ cfDenSeq b k := by
      exact_mod_cast cfDenSeq_mono (fun j hj _ ↦ hb1 j hj) (Nat.sub_le k 1)
    have hA_lt : α * cfDenSeq b (k - 1) + cfDenSeq b (k - 2) < 4 * (cfDenSeq b k : ℝ) := by
      rw [hα_eq]
      have h1 : ((a k : ℝ) + infEvalInt 0 (fun i ↦ a (i + k))) * cfDenSeq b (k - 1) <
          (2 * (b k : ℝ) + 1) * cfDenSeq b (k - 1) :=
        mul_lt_mul_of_pos_right (by linarith) hq1_pos
      nlinarith
    have hB_lt : β * cfDenSeq b (k - 1) + cfDenSeq b (k - 2) < 4 * (cfDenSeq b k : ℝ) := by
      rw [hβ_eq]
      have h1 : ((b k : ℝ) + infEvalInt 0 (fun i ↦ b (i + k))) * cfDenSeq b (k - 1) <
          ((b k : ℝ) + 1) * cfDenSeq b (k - 1) :=
        mul_lt_mul_of_pos_right (by linarith) hq1_pos
      nlinarith
    have hA_pos : 0 < α * cfDenSeq b (k - 1) + cfDenSeq b (k - 2) :=
      add_pos_of_pos_of_nonneg (mul_pos hα_pos' hq1_pos) hq2_nonneg
    have hB_pos : 0 < β * cfDenSeq b (k - 1) + cfDenSeq b (k - 2) :=
      add_pos_of_pos_of_nonneg (mul_pos hβ_pos' hq1_pos) hq2_nonneg
    have hden_lt : (α * cfDenSeq b (k - 1) + cfDenSeq b (k - 2)) *
        (β * cfDenSeq b (k - 1) + cfDenSeq b (k - 2)) < 16 * (cfDenSeq b k : ℝ) ^ 2 := by
      have hmul := mul_lt_mul'' hA_lt hB_lt hA_pos.le hB_pos.le
      linarith
    calc 1 / (32 * (cfDenSeq b k : ℝ) ^ 2)
        = (1 / 2) / (16 * (cfDenSeq b k : ℝ) ^ 2) := by ring
      _ < |α - β| / (16 * (cfDenSeq b k : ℝ) ^ 2) :=
          div_lt_div_of_pos_right hnum (by positivity)
      _ < |α - β| / ((α * cfDenSeq b (k - 1) + cfDenSeq b (k - 2)) *
            (β * cfDenSeq b (k - 1) + cfDenSeq b (k - 2))) :=
          div_lt_div_of_pos_left (by positivity) (mul_pos hA_pos hB_pos) hden_lt

private lemma card_mul_le_of_pairwise_gap {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {δ D : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |g i - g j|)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, |g i - g j| ≤ D) :
    (s.card : ℝ) * δ ≤ D + δ := by
  classical
  induction hn : s.card generalizing s D with
  | zero =>
      simp only [Nat.cast_zero, zero_mul]
      positivity
  | succ n ih =>
      rcases n with _ | n
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hn
        have := hdiam x (Finset.mem_singleton_self x) x (Finset.mem_singleton_self x)
        rw [sub_self, abs_zero] at this
        simp [this]
      · have hs : s.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨M, hMs, hMmax⟩ := Finset.exists_max_image s g hs
        let s' := s.erase M
        have hs'_card : s'.card = n + 1 := by rw [Finset.card_erase_of_mem hMs, hn]; omega
        have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨M', hM's', hM'max⟩ := Finset.exists_max_image s' g hs'_ne
        have hM'in := Finset.mem_of_mem_erase hM's'
        obtain ⟨m, hms, hmmin⟩ := Finset.exists_min_image s g hs
        have hgap : δ ≤ g M - g M' := by
          have h := hsep M hMs M' hM'in (Finset.ne_of_mem_erase hM's').symm
          rwa [abs_of_nonneg (sub_nonneg.mpr (hMmax M' hM'in))] at h
        have hMM' : g M' - g m ≤ D - δ := by
          have h := hdiam M hMs m hms
          have hle := hMmax m hms
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
          linarith
        have hm_ne_M : m ≠ M := by
          intro h
          have hm_eq : g m = g M := congrArg g h
          have h1 : g m ≤ g M' := hmmin M' hM'in
          linarith
        have hD' : 0 ≤ g M' - g m :=
          sub_nonneg.mpr (hM'max m (Finset.mem_erase.mpr ⟨hm_ne_M, hms⟩))
        have hih' : ((n + 1 : ℕ) : ℝ) * δ ≤ (g M' - g m) + δ :=
          ih s' (D := g M' - g m) hD' (fun i hi j hj hij ↦
            hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
            (fun i hi j hj ↦ by
              have hi' := Finset.mem_of_mem_erase hi
              have hj' := Finset.mem_of_mem_erase hj
              rw [abs_le]
              exact ⟨by linarith [hmmin i hi', hM'max j hj],
                by linarith [hM'max i hi, hmmin j hj']⟩)
            hs'_card
        have hcard_eq : ((n + 1 + 1 : ℕ) : ℝ) * δ = ((n + 1 : ℕ) : ℝ) * δ + δ := by
          push_cast
          ring
        linarith

private lemma two_pow_le_cfDenSeq_of_two_le {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → 2 ≤ a j) : ∀ n : ℕ, 2 ^ n ≤ cfDenSeq a n
  | 0 => by simp
  | 1 => by simpa using ha 1 le_rfl
  | n + 2 => by
      have h1 := two_pow_le_cfDenSeq_of_two_le ha (n + 1)
      have ha2 := ha (n + 2) (by omega)
      rw [cfDenSeq_add_two]
      calc 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
        _ ≤ a (n + 2) * cfDenSeq a (n + 1) := Nat.mul_le_mul ha2 h1
        _ ≤ a (n + 2) * cfDenSeq a (n + 1) + cfDenSeq a n := Nat.le_add_right _ _

private lemma cfDenSeq_le_four_pow_prod {s : ℕ → ℝ} {a : ℕ → ℕ}
    (ha2 : ∀ j, 1 ≤ j → 2 ≤ a j) (ha_le : ∀ j, 1 ≤ j → (a j : ℝ) ≤ 2 * s j) :
    ∀ n : ℕ, (cfDenSeq a n : ℝ) ≤ 4 ^ n * ∏ k ∈ Finset.Icc 1 n, s k
  | 0 => by simp
  | 1 => by
      simp only [cfDenSeq_one, pow_one, Finset.Icc_self, Finset.prod_singleton]
      linarith [ha_le 1 le_rfl, ha2 1 le_rfl]
  | n + 2 => by
      have ih1 := cfDenSeq_le_four_pow_prod ha2 ha_le (n + 1)
      have ha1 : ∀ j, 1 ≤ j → 1 ≤ a j := fun j hj ↦ le_trans (by norm_num) (ha2 j hj)
      have hmono : (cfDenSeq a n : ℝ) ≤ cfDenSeq a (n + 1) := by
        exact_mod_cast cfDenSeq_mono (fun j hj _ ↦ ha1 j hj) (Nat.le_succ n)
      have ha_n2_le : (a (n + 2) : ℝ) ≤ 2 * s (n + 2) := ha_le (n + 2) (by omega)
      have hq1_pos : (0 : ℝ) ≤ cfDenSeq a (n + 1) := Nat.cast_nonneg _
      have hs_pos : 0 ≤ s (n + 2) := by
        have : (2 : ℝ) ≤ a (n + 2) := by exact_mod_cast ha2 (n + 2) (by omega)
        linarith
      have hprod_eq : (∏ k ∈ Finset.Icc 1 (n + 2), s k) =
          (∏ k ∈ Finset.Icc 1 (n + 1), s k) * s (n + 2) := by
        rw [show Finset.Icc 1 (n + 2) = Finset.Ico 1 ((n + 1 + 1) + 1) from rfl,
          show Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 1 + 1) from rfl,
          Finset.prod_Ico_succ_top (by omega)]
      rw [cfDenSeq_add_two]
      push_cast
      have h1 : (a (n + 2) : ℝ) * cfDenSeq a (n + 1) + cfDenSeq a n ≤
          (2 * (a (n + 2) : ℝ)) * cfDenSeq a (n + 1) := by
        have ha2_ge : (2 : ℝ) ≤ a (n + 2) := by exact_mod_cast ha2 (n + 2) (by omega)
        nlinarith
      have h2a_le : 2 * (a (n + 2) : ℝ) ≤ 4 * s (n + 2) := by linarith
      have h2 : (2 * (a (n + 2) : ℝ)) * cfDenSeq a (n + 1) ≤
          (4 * s (n + 2)) * (4 ^ (n + 1) * ∏ k ∈ Finset.Icc 1 (n + 1), s k) :=
        mul_le_mul h2a_le ih1 hq1_pos (by positivity)
      rw [hprod_eq]
      linarith [show (4 * s (n + 2)) * (4 ^ (n + 1) * ∏ k ∈ Finset.Icc 1 (n + 1), s k) =
        4 ^ (n + 2) * ((∏ k ∈ Finset.Icc 1 (n + 1), s k) * s (n + 2)) by ring]

private noncomputable def twoScaleEval (s : ℕ → ℝ)
    (ω : ∀ k : ℕ, Fin (digitFinset s k).card) : ℝ :=
  infEvalInt 0 (twoScalePath s ω)

private lemma twoScaleEval_continuous {s : ℕ → ℝ} (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n) :
    Continuous (twoScaleEval s) := by
  rw [continuous_iff_continuousAt]
  intro ω
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine eventually_nhds_iff.mpr
    ⟨{ω' | ∀ j < N + 1, ω' j = ω j}, fun ω' hω' ↦ ?_, ?_, fun j _ ↦ rfl⟩
  · rw [Real.dist_eq]
    have hpre : ∀ k, 1 ≤ k → k ≤ N + 1 → twoScalePath s ω' k = twoScalePath s ω k :=
      fun k hk1 hk2 ↦ by
        rw [twoScalePath_apply ω' hk1, twoScalePath_apply ω hk1, hω' (k - 1) (by omega)]
    have hlt := abs_infEvalInt_sub_lt_of_prefix_eq_same_digit 0 (Nat.succ_pos N)
      (twoScalePath_one hs1 ω') (twoScalePath_one hs1 ω) hpre
    have h2N : (2 : ℝ) ^ (N + 1) ≤ cfDenSeq (twoScalePath s ω') (N + 1) := by
      exact_mod_cast two_pow_le_cfDenSeq_of_two_le (twoScalePath_two hs1 ω') (N + 1)
    have hq_ge1 : (1 : ℝ) ≤ cfDenSeq (twoScalePath s ω') (N + 1) := by
      exact_mod_cast one_le_cfDenSeq fun j hj _ ↦ twoScalePath_one hs1 ω' j hj
    have hqp_nonneg : (0 : ℝ) ≤ cfDenSeq (twoScalePath s ω') N := Nat.cast_nonneg _
    have hbound : 1 / ((cfDenSeq (twoScalePath s ω') (N + 1) : ℝ) *
        ((cfDenSeq (twoScalePath s ω') (N + 1) : ℝ) + cfDenSeq (twoScalePath s ω') N)) ≤
        (1 / 2 : ℝ) ^ N := by
      have h2_le : (2 : ℝ) ^ N ≤ (cfDenSeq (twoScalePath s ω') (N + 1) : ℝ) *
          ((cfDenSeq (twoScalePath s ω') (N + 1) : ℝ) + cfDenSeq (twoScalePath s ω') N) := by
        have h1 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
        nlinarith
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) h2_le
    exact hlt.trans_le (hbound.trans hN.le)
  · have heq : ({ω' : ∀ k : ℕ, Fin (digitFinset s k).card | ∀ j < N + 1, ω' j = ω j} :
        Set (∀ k : ℕ, Fin (digitFinset s k).card)) =
        (Finset.range (N + 1) : Set ℕ).pi fun j ↦ ({ω j} : Set (Fin (digitFinset s j).card)) := by
      ext ω'
      simp
    rw [heq]
    exact isOpen_set_pi (Finset.finite_toSet _) fun j _ ↦ isOpen_discrete _

private lemma exists_gap_bracket_nat {δ : ℕ → ℝ} (hδ_tend : Tendsto δ atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 < r) (hr_lt : r < δ 0) :
    ∃ n : ℕ, δ (n + 1) ≤ r ∧ r < δ n := by
  classical
  have hex : ∃ k : ℕ, δ k ≤ r := (hδ_tend.eventually (gt_mem_nhds hr0)).exists.imp fun _ h ↦ h.le
  have hk_ne : Nat.find hex ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex
    rw [h0] at hspec
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hspec := Nat.find_spec hex
  rw [hn] at hspec
  have hmin := Nat.find_min hex (m := n) (by omega)
  exact ⟨n, hspec, not_le.mp hmin⟩

private noncomputable def hitChildren (s : ℕ → ℝ) (n : ℕ)
    (ω₀ : ∀ k : ℕ, Fin (digitFinset s k).card) (r : ℝ) :
    Finset (Fin (digitFinset s n).card) := by
  classical
  exact Finset.univ.filter fun i : Fin (digitFinset s n).card ↦
    (twoScaleEval s ⁻¹' Metric.ball (twoScaleEval s ω₀) r ∩
      prefixCylinder (n + 1) (Function.update ω₀ n i)).Nonempty

private lemma twoScale_ball_preimage_measure {s : ℕ → ℝ}
    (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n) (hm : ∀ k : ℕ, 0 < (digitFinset s k).card)
    (n : ℕ) (ω₀ : ∀ k : ℕ, Fin (digitFinset s k).card) {r : ℝ}
    (hrn : r < 1 / (32 * (cfDenSeq (twoScalePath s ω₀) n : ℝ) ^ 2)) :
    (uniformBranchMeasure (fun k ↦ (digitFinset s k).card) hm).map (twoScaleEval s)
        (Metric.ball (twoScaleEval s ω₀) r) ≤
      ((hitChildren s n ω₀ r).card : ℝ≥0∞) *
        (∏ j ∈ Finset.range (n + 1), ((digitFinset s j).card : ℝ≥0∞))⁻¹ := by
  classical
  let a₀ : ℕ → ℕ := twoScalePath s ω₀
  have hpre_ball : ∀ ω, ω ∈ twoScaleEval s ⁻¹' Metric.ball (twoScaleEval s ω₀) r →
      ∀ j < n, ω j = ω₀ j := by
    intro ω hω
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hω
    by_contra hex
    push Not at hex
    let j₀ : ℕ := Nat.find hex
    have hj₀ : j₀ < n ∧ ω j₀ ≠ ω₀ j₀ := Nat.find_spec hex
    have hpre_j : ∀ i, 1 ≤ i → i < j₀ + 1 → twoScalePath s ω i = a₀ i := fun i hi1 hi2 ↦ by
      have hi_eq : ω (i - 1) = ω₀ (i - 1) := by
        by_contra hne
        exact Nat.find_min hex (m := i - 1) (by omega) ⟨by omega, hne⟩
      dsimp only [a₀]
      rw [twoScalePath_apply ω hi1, twoScalePath_apply ω₀ hi1, hi_eq]
    have hne_j : twoScalePath s ω (j₀ + 1) ≠ a₀ (j₀ + 1) := by
      dsimp only [a₀]
      rw [twoScalePath_apply ω (by omega : 1 ≤ j₀ + 1),
        twoScalePath_apply ω₀ (by omega : 1 ≤ j₀ + 1), Nat.add_sub_cancel]
      intro heq
      exact hj₀.2 ((digitEquiv s j₀).injective (Subtype.ext heq))
    have ha_le : (twoScalePath s ω (j₀ + 1) : ℝ) ≤ 2 * (a₀ (j₀ + 1) : ℝ) := by
      have h1 := (twoScalePath_bounds hs1 ω (j₀ + 1) (by omega)).2.2
      have h2 := (twoScalePath_bounds hs1 ω₀ (j₀ + 1) (by omega)).2.1
      linarith
    have hdist_gt := twoScale_path_dist_ge (twoScalePath_two hs1 ω) (twoScalePath_two hs1 ω₀)
      (by omega : 1 ≤ j₀ + 1) hpre_j hne_j ha_le
    have hq_mono : (cfDenSeq a₀ (j₀ + 1) : ℝ) ≤ cfDenSeq a₀ n := by
      exact_mod_cast cfDenSeq_mono (fun i hi _ ↦ twoScalePath_one hs1 ω₀ i hi) (by omega)
    have hqj_pos : (0 : ℝ) < cfDenSeq a₀ (j₀ + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun i hi _ ↦ twoScalePath_one hs1 ω₀ i hi)
    have hdn_le :
        1 / (32 * (cfDenSeq a₀ n : ℝ) ^ 2) ≤ 1 / (32 * (cfDenSeq a₀ (j₀ + 1) : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    dsimp only [twoScaleEval] at hω
    dsimp only [a₀] at hdn_le
    linarith
  let ωChild : Fin (digitFinset s n).card → ∀ k : ℕ, Fin (digitFinset s k).card :=
    fun i ↦ Function.update ω₀ n i
  have hball_sub : twoScaleEval s ⁻¹' Metric.ball (twoScaleEval s ω₀) r ⊆
      ⋃ i ∈ hitChildren s n ω₀ r, prefixCylinder (n + 1) (ωChild i) := by
    intro ω hω
    have hpre_ω := hpre_ball ω hω
    have hmem_child : ω ∈ prefixCylinder (n + 1) (ωChild (ω n)) := by
      rw [mem_prefixCylinder_iff]
      intro j hj
      dsimp only [ωChild]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjn | rfl
      · rw [Function.update_of_ne hjn.ne]
        exact hpre_ω j hjn
      · rw [Function.update_self]
    have hiH : ω n ∈ hitChildren s n ω₀ r := by
      dsimp only [hitChildren]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ω, hω, hmem_child⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨ω n, hiH, hmem_child⟩
  rw [Measure.map_apply (twoScaleEval_continuous hs1).measurable measurableSet_ball]
  calc uniformBranchMeasure (fun k ↦ (digitFinset s k).card) hm
        (twoScaleEval s ⁻¹' Metric.ball (twoScaleEval s ω₀) r)
      ≤ uniformBranchMeasure (fun k ↦ (digitFinset s k).card) hm
          (⋃ i ∈ hitChildren s n ω₀ r, prefixCylinder (n + 1) (ωChild i)) :=
          measure_mono hball_sub
    _ ≤ ∑ i ∈ hitChildren s n ω₀ r,
          uniformBranchMeasure (fun k ↦ (digitFinset s k).card) hm
            (prefixCylinder (n + 1) (ωChild i)) :=
          measure_biUnion_finset_le _ _
    _ = ∑ _i ∈ hitChildren s n ω₀ r,
          (∏ j ∈ Finset.range (n + 1), ((digitFinset s j).card : ℝ≥0∞))⁻¹ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact uniformBranchMeasure_prefixCylinder hm (n + 1) (ωChild i)
    _ = ((hitChildren s n ω₀ r).card : ℝ≥0∞) *
          (∏ j ∈ Finset.range (n + 1), ((digitFinset s j).card : ℝ≥0∞))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]

private lemma twoScale_hit_children_card_le {s : ℕ → ℝ} (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n)
    (n : ℕ) (ω₀ : ∀ k : ℕ, Fin (digitFinset s k).card) {r : ℝ} (hr0 : 0 < r)
    (hdr : 1 / (32 * (cfDenSeq (twoScalePath s ω₀) (n + 1) : ℝ) ^ 2) ≤ r) :
    ((hitChildren s n ω₀ r).card : ℝ) ≤
      1536 * r * s (n + 1) ^ 2 * (cfDenSeq (twoScalePath s ω₀) n : ℝ) ^ 2 := by
  classical
  let a₀ : ℕ → ℕ := twoScalePath s ω₀
  let qn : ℝ := cfDenSeq a₀ n
  let sn1 : ℝ := s (n + 1)
  have hqn_ge1 : 1 ≤ qn := by
    dsimp only [qn]
    exact_mod_cast one_le_cfDenSeq (a := a₀) fun j hj _ ↦ twoScalePath_one hs1 ω₀ j hj
  have hsn1_ge1 : 1 ≤ sn1 := hs1 (n + 1) (by omega)
  have hqn_pos : 0 < qn := by linarith
  have hsn1_pos : 0 < sn1 := by linarith
  have hdn1_ge : 1 / (512 * sn1 ^ 2 * qn ^ 2) ≤
      1 / (32 * (cfDenSeq a₀ (n + 1) : ℝ) ^ 2) := by
    have hq_n1_pos : (0 : ℝ) < cfDenSeq a₀ (n + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ twoScalePath_one hs1 ω₀ j hj)
    have hprev_le : (cfDenPrev a₀ n : ℝ) ≤ qn := by
      dsimp only [qn]
      exact_mod_cast cfDenPrev_le_cfDenSeq fun j hj _ ↦ twoScalePath_one hs1 ω₀ j hj
    have ha_n1_le : (a₀ (n + 1) : ℝ) ≤ 2 * sn1 :=
      (twoScalePath_bounds hs1 ω₀ (n + 1) (by omega)).2.2
    have hq_n1_le : (cfDenSeq a₀ (n + 1) : ℝ) ≤ 4 * sn1 * qn := by
      rw [cfDenSeq_succ_eq_mul_add_prev]
      push_cast
      nlinarith
    have hsq : 32 * (cfDenSeq a₀ (n + 1) : ℝ) ^ 2 ≤ 512 * sn1 ^ 2 * qn ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) hsq
  have hH_mem : ∀ i ∈ hitChildren s n ω₀ r,
      (twoScaleEval s ⁻¹' Metric.ball (twoScaleEval s ω₀) r ∩
        prefixCylinder (n + 1) (Function.update ω₀ n i)).Nonempty := fun i hi ↦ by
    dsimp only [hitChildren] at hi
    exact (Finset.mem_filter.mp hi).2
  choose η hη_ball hη_cyl using hH_mem
  let η' : Fin (digitFinset s n).card → ∀ k : ℕ, Fin (digitFinset s k).card :=
    fun i ↦ if hi : i ∈ hitChildren s n ω₀ r then η i hi else ω₀
  let δpair : ℝ := 1 / (512 * sn1 ^ 2 * qn ^ 2)
  have hδpair_pos : 0 < δpair := by positivity
  have hsep : ∀ i ∈ hitChildren s n ω₀ r, ∀ j ∈ hitChildren s n ω₀ r, i ≠ j →
      δpair ≤ |twoScaleEval s (η' i) - twoScaleEval s (η' j)| := by
    intro i hi j hj hij
    simp only [η', hi, hj, ↓reduceDIte]
    have hcyl_i := mem_prefixCylinder_iff.mp (hη_cyl i hi)
    have hcyl_j := mem_prefixCylinder_iff.mp (hη_cyl j hj)
    have hpre_ij : ∀ k, 1 ≤ k → k < n + 1 →
        twoScalePath s (η i hi) k = twoScalePath s (η j hj) k := by
      intro k hk1 hk2
      have h1 : η i hi (k - 1) = ω₀ (k - 1) := by
        simpa [show k - 1 ≠ n by omega] using hcyl_i (k - 1) (by omega)
      have h2 : η j hj (k - 1) = ω₀ (k - 1) := by
        simpa [show k - 1 ≠ n by omega] using hcyl_j (k - 1) (by omega)
      rw [twoScalePath_apply (η i hi) hk1, twoScalePath_apply (η j hj) hk1, h1, h2]
    have hne_ij : twoScalePath s (η i hi) (n + 1) ≠ twoScalePath s (η j hj) (n + 1) := by
      have h1 : η i hi n = i := by simpa using hcyl_i n (Nat.lt_succ_self n)
      have h2 : η j hj n = j := by simpa using hcyl_j n (Nat.lt_succ_self n)
      rw [twoScalePath_apply (η i hi) (by omega : 1 ≤ n + 1),
        twoScalePath_apply (η j hj) (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, h1, h2]
      intro heq
      exact hij ((digitEquiv s n).injective (Subtype.ext heq))
    have ha_le : (twoScalePath s (η i hi) (n + 1) : ℝ) ≤
        2 * (twoScalePath s (η j hj) (n + 1) : ℝ) := by
      have h1 := (twoScalePath_bounds hs1 (η i hi) (n + 1) (by omega)).2.2
      have h2 := (twoScalePath_bounds hs1 (η j hj) (n + 1) (by omega)).2.1
      linarith
    have hdist_gt := twoScale_path_dist_ge (twoScalePath_two hs1 (η i hi))
      (twoScalePath_two hs1 (η j hj)) (by omega : 1 ≤ n + 1) hpre_ij hne_ij ha_le
    have hq_congr : cfDenSeq (twoScalePath s (η j hj)) n = cfDenSeq a₀ n :=
      cfDenSeq_congr fun k hk1 hk2 ↦ by
        have h2 : η j hj (k - 1) = ω₀ (k - 1) := by
          simpa [show k - 1 ≠ n by omega] using hcyl_j (k - 1) (by omega)
        dsimp only [a₀]
        rw [twoScalePath_apply (η j hj) hk1, twoScalePath_apply ω₀ hk1, h2]
    have hprev_le : (cfDenPrev (twoScalePath s (η j hj)) n : ℝ) ≤ qn := by
      have h1 : cfDenPrev (twoScalePath s (η j hj)) n ≤ cfDenSeq (twoScalePath s (η j hj)) n :=
        cfDenPrev_le_cfDenSeq fun k hk1 _ ↦ twoScalePath_one hs1 (η j hj) k hk1
      rw [hq_congr] at h1
      dsimp only [qn]
      exact_mod_cast h1
    have hdig_le : (twoScalePath s (η j hj) (n + 1) : ℝ) ≤ 2 * sn1 :=
      (twoScalePath_bounds hs1 (η j hj) (n + 1) (by omega)).2.2
    have hq_j_pos : (0 : ℝ) < cfDenSeq (twoScalePath s (η j hj)) (n + 1) :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun k hk _ ↦ twoScalePath_one hs1 (η j hj) k hk)
    have hq_le_4 : (cfDenSeq (twoScalePath s (η j hj)) (n + 1) : ℝ) ≤ 4 * sn1 * qn := by
      rw [cfDenSeq_succ_eq_mul_add_prev]
      push_cast
      rw [hq_congr]
      nlinarith
    have hsq : 32 * (cfDenSeq (twoScalePath s (η j hj)) (n + 1) : ℝ) ^ 2 ≤
        512 * sn1 ^ 2 * qn ^ 2 := by
      nlinarith
    have hδ_le : δpair ≤ 1 / (32 * (cfDenSeq (twoScalePath s (η j hj)) (n + 1) : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hsq
    exact hδ_le.trans hdist_gt.le
  have hdiam : ∀ i ∈ hitChildren s n ω₀ r, ∀ j ∈ hitChildren s n ω₀ r,
      |twoScaleEval s (η' i) - twoScaleEval s (η' j)| ≤ 2 * r := by
    intro i hi j hj
    simp only [η', hi, hj, ↓reduceDIte]
    have hi_dist : |twoScaleEval s (η i hi) - twoScaleEval s ω₀| < r := by
      simpa [Real.dist_eq] using Metric.mem_ball.mp (hη_ball i hi)
    have hj_dist : |twoScaleEval s (η j hj) - twoScaleEval s ω₀| < r := by
      simpa [Real.dist_eq] using Metric.mem_ball.mp (hη_ball j hj)
    have htri : |twoScaleEval s (η i hi) - twoScaleEval s (η j hj)| ≤
        |twoScaleEval s (η i hi) - twoScaleEval s ω₀| +
          |twoScaleEval s (η j hj) - twoScaleEval s ω₀| := by
      rw [abs_sub_comm (twoScaleEval s (η j hj)) (twoScaleEval s ω₀)]
      exact abs_sub_le _ _ _
    linarith
  have hcard_mul := card_mul_le_of_pairwise_gap (hitChildren s n ω₀ r)
    (fun i ↦ twoScaleEval s (η' i)) hδpair_pos (by positivity) hsep hdiam
  have hδpair_le_r : δpair ≤ r := hdn1_ge.trans hdr
  have hmul_eq : ((hitChildren s n ω₀ r).card : ℝ) * δpair =
      ((hitChildren s n ω₀ r).card : ℝ) / (512 * sn1 ^ 2 * qn ^ 2) := by
    simp [δpair, div_eq_mul_inv]
  rw [hmul_eq, div_le_iff₀ (by positivity)] at hcard_mul
  nlinarith

private lemma twoScale_exp_budget_le {s : ℕ → ℝ} (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n)
    {t u' δ' qn : ℝ} (ht0 : 0 < t) (h2t : 2 * t < 1) (hδ' : 0 < δ')
    (htu' : t * (2 + u') + δ' ≤ 1) {n : ℕ} (hn1 : 1 ≤ n)
    (hqn_pos : 0 < qn) (hqn_le : qn ≤ 4 ^ n * ∏ k ∈ Finset.Icc 1 n, s k)
    (hSn_log : Real.log (s (n + 1)) ≤ u' * ∑ k ∈ Finset.Icc 1 n, Real.log (s k))
    (hSn_div : Real.log 8 / δ' ≤ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) :
    (2 : ℝ) ^ (n : ℝ) * s (n + 1) ^ t * qn ^ (2 * t) / (∏ k ∈ Finset.Icc 1 n, s k) ≤ 1 := by
  let sn1 : ℝ := s (n + 1)
  let S : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.log (s k)
  have hsn1_pos : 0 < sn1 := by linarith [hs1 (n + 1) (by omega)]
  have hs_prod_pos : 0 < ∏ k ∈ Finset.Icc 1 n, s k :=
    Finset.prod_pos fun k hk ↦ by linarith [hs1 k (Finset.mem_Icc.mp hk).1]
  have hqn_2t : qn ^ (2 * t) ≤ (4 : ℝ) ^ n * (∏ k ∈ Finset.Icc 1 n, s k) ^ (2 * t) := by
    have h1 : qn ^ (2 * t) ≤ (4 ^ n * ∏ k ∈ Finset.Icc 1 n, s k) ^ (2 * t) :=
      Real.rpow_le_rpow hqn_pos.le hqn_le (by positivity)
    rw [Real.mul_rpow (by positivity) hs_prod_pos.le, ← Real.rpow_natCast 4 n,
      ← Real.rpow_mul (by norm_num)] at h1
    have h4pow : (4 : ℝ) ^ ((n : ℝ) * (2 * t)) ≤ (4 : ℝ) ^ n := by
      rw [← Real.rpow_natCast 4 n]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    exact h1.trans (mul_le_mul_of_nonneg_right h4pow (Real.rpow_nonneg hs_prod_pos.le _))
  have hs_prod_eq : (∏ k ∈ Finset.Icc 1 n, s k) = Real.exp S := by
    have hexp_eq : (∏ k ∈ Finset.Icc 1 n, s k) =
        ∏ k ∈ Finset.Icc 1 n, Real.exp (Real.log (s k)) :=
      Finset.prod_congr rfl fun k hk ↦
        (Real.exp_log (by linarith [hs1 k (Finset.mem_Icc.mp hk).1])).symm
    rw [hexp_eq, Real.exp_sum]
  have h2_eq : (2 : ℝ) ^ (n : ℝ) = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  have h4_eq : (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
    rw [← Real.rpow_natCast 4 n, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hsn1_eq : sn1 ^ t = Real.exp (t * Real.log sn1) := by
    rw [Real.rpow_def_of_pos hsn1_pos, mul_comm]
  have hs2t_eq : (∏ k ∈ Finset.Icc 1 n, s k) ^ (2 * t) = Real.exp (2 * t * S) := by
    rw [hs_prod_eq, ← Real.exp_mul, mul_comm]
  have hle_num : (2 : ℝ) ^ (n : ℝ) * sn1 ^ t * qn ^ (2 * t) ≤
      Real.exp ((n : ℝ) * Real.log 8 + t * Real.log sn1 + 2 * t * S) := by
    calc (2 : ℝ) ^ (n : ℝ) * sn1 ^ t * qn ^ (2 * t)
        ≤ (2 : ℝ) ^ (n : ℝ) * sn1 ^ t * ((4 : ℝ) ^ n * (∏ k ∈ Finset.Icc 1 n, s k) ^ (2 * t)) :=
            mul_le_mul_of_nonneg_left hqn_2t (by positivity)
      _ = Real.exp ((n : ℝ) * Real.log 2) * Real.exp (t * Real.log sn1) *
            (Real.exp ((n : ℝ) * Real.log 4) * Real.exp (2 * t * S)) := by
            rw [h2_eq, hsn1_eq, h4_eq, hs2t_eq]
      _ = Real.exp ((n : ℝ) * Real.log 8 + t * Real.log sn1 + 2 * t * S) := by
            have hlog8 : Real.log 2 + Real.log 4 = Real.log 8 := by
              rw [← Real.log_mul (by norm_num) (by norm_num)]
              norm_num
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            linear_combination (n : ℝ) * hlog8
  rw [div_le_one hs_prod_pos, hs_prod_eq]
  refine hle_num.trans (Real.exp_le_exp.mpr ?_)
  have ht_log_sn1 : t * Real.log sn1 ≤ t * (u' * S) :=
    mul_le_mul_of_nonneg_left hSn_log ht0.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog8_le : (n : ℝ) * Real.log 8 ≤ δ' * S := by
    have h1 : Real.log 8 ≤ δ' * (S / n) := (div_le_iff₀' hδ').mp hSn_div
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
    have h3 : (n : ℝ) * (δ' * (S / n)) = δ' * S := by field_simp [hn_pos.ne']
    linarith
  have hSn0 : 0 ≤ S := Finset.sum_nonneg fun k hk ↦
    Real.log_nonneg (hs1 k (Finset.mem_Icc.mp hk).1)
  nlinarith

private lemma ennreal_card_mul_inv_prod_eq (c : ℕ) (m : ℕ → ℕ) (hm : ∀ k, 0 < m k) (n : ℕ) :
    (c : ℝ≥0∞) * (∏ j ∈ Finset.range (n + 1), (m j : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal ((c : ℝ) / ((m n : ℝ) * ∏ j ∈ Finset.range n, (m j : ℝ))) := by
  have hprod_eq : (∏ j ∈ Finset.range (n + 1), (m j : ℝ)) =
      (m n : ℝ) * ∏ j ∈ Finset.range n, (m j : ℝ) := by
    rw [Finset.prod_range_succ, mul_comm]
  simp only [← ENNReal.ofReal_natCast]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Nat.cast_nonneg _),
    ← ENNReal.ofReal_inv_of_pos (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hm j)),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← div_eq_mul_inv, hprod_eq]

private lemma twoScale_ball_measure_bound {s : ℕ → ℝ}
    (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n) (hm : ∀ k : ℕ, 0 < (digitFinset s k).card)
    {t u' δ' : ℝ} (ht0 : 0 < t) (h2t : 2 * t < 1) (hδ' : 0 < δ')
    (htu' : t * (2 + u') + δ' ≤ 1)
    (ω₀ : ∀ k : ℕ, Fin (digitFinset s k).card) {n : ℕ} (hn1 : 1 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hdr1 : 1 / (32 * (cfDenSeq (twoScalePath s ω₀) (n + 1) : ℝ) ^ 2) ≤ r)
    (hdr0 : r < 1 / (32 * (cfDenSeq (twoScalePath s ω₀) n : ℝ) ^ 2))
    (hSn_log : Real.log (s (n + 1)) ≤ u' * ∑ k ∈ Finset.Icc 1 n, Real.log (s k))
    (hSn_div : Real.log 8 / δ' ≤ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) :
    (uniformBranchMeasure (fun k ↦ (digitFinset s k).card) hm).map (twoScaleEval s)
        (Metric.ball (twoScaleEval s ω₀) r) ≤
      ENNReal.ofReal (3072 * r ^ t) := by
  classical
  let a₀ : ℕ → ℕ := twoScalePath s ω₀
  let m : ℕ → ℕ := fun k ↦ (digitFinset s k).card
  let H : Finset (Fin (m n)) := hitChildren s n ω₀ r
  let qn : ℝ := cfDenSeq a₀ n
  let sn1 : ℝ := s (n + 1)
  have hν_ball_le := twoScale_ball_preimage_measure hs1 hm n ω₀ hdr0
  have hH_pack := twoScale_hit_children_card_le hs1 n ω₀ hr0 hdr1
  have hqn_ge1 : 1 ≤ qn := by
    dsimp only [qn]
    exact_mod_cast one_le_cfDenSeq (a := a₀) fun j hj _ ↦ twoScalePath_one hs1 ω₀ j hj
  have hsn1_ge1 : 1 ≤ sn1 := hs1 (n + 1) (by omega)
  have hqn_pos : 0 < qn := by linarith
  have hsn1_pos : 0 < sn1 := by linarith
  have hH_le_mn : H.card ≤ m n := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (m n))
  have hmn_ge : sn1 / 2 ≤ (m n : ℝ) := half_le_card_digitFinset n
  have hmn_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr (hm n)
  have hchild_ratio : (H.card : ℝ) / (m n : ℝ) ≤ 3072 * r ^ t * sn1 ^ t * qn ^ (2 * t) := by
    rcases le_total (r * sn1 * qn ^ 2) 1 with hle1 | hge1
    · have hr_pow : r * sn1 * qn ^ 2 ≤ r ^ t * sn1 ^ t * qn ^ (2 * t) := by
        have hbase_pos : 0 < r * sn1 * qn ^ 2 := by positivity
        have h1t : (r * sn1 * qn ^ 2) ^ (1 - t) ≤ 1 :=
          Real.rpow_le_one hbase_pos.le hle1 (by linarith)
        have hsplit : r * sn1 * qn ^ 2 = (r * sn1 * qn ^ 2) ^ (1 - t) * (r * sn1 * qn ^ 2) ^ t := by
          rw [← Real.rpow_add hbase_pos, sub_add_cancel, Real.rpow_one]
        have hrpow_t : (r * sn1 * qn ^ 2) ^ t = r ^ t * sn1 ^ t * qn ^ (2 * t) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hr0.le hsn1_pos.le, ← Real.rpow_natCast qn 2,
            ← Real.rpow_mul hqn_pos.le, Nat.cast_ofNat, mul_comm 2 t]
        nlinarith [Real.rpow_pos_of_pos hbase_pos t]
      have hdiv_mn : (H.card : ℝ) / (m n : ℝ) ≤ 3072 * (r * sn1 * qn ^ 2) := by
        calc (H.card : ℝ) / (m n : ℝ)
            ≤ (1536 * r * sn1 ^ 2 * qn ^ 2) / (sn1 / 2) :=
                div_le_div₀ (by positivity) hH_pack (by positivity) hmn_ge
          _ = 3072 * (r * sn1 * qn ^ 2) := by
                field_simp [hsn1_pos.ne']
                ring
      linarith
    · have h1_le : 1 ≤ r ^ t * sn1 ^ t * qn ^ (2 * t) := by
        have hrpow_t : (r * sn1 * qn ^ 2) ^ t = r ^ t * sn1 ^ t * qn ^ (2 * t) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hr0.le hsn1_pos.le, ← Real.rpow_natCast qn 2,
            ← Real.rpow_mul hqn_pos.le, Nat.cast_ofNat, mul_comm 2 t]
        rw [← hrpow_t]
        exact Real.one_le_rpow hge1 ht0.le
      have hdiv_le1 : (H.card : ℝ) / (m n : ℝ) ≤ 1 :=
        (div_le_one hmn_pos).mpr (by exact_mod_cast hH_le_mn)
      linarith [Real.rpow_pos_of_pos hr0 t, Real.rpow_pos_of_pos hsn1_pos t,
        Real.rpow_pos_of_pos hqn_pos (2 * t)]
  have hprod_ge : 2 ^ (-(n : ℝ)) * (∏ k ∈ Finset.Icc 1 n, s k) ≤
      ∏ j ∈ Finset.range n, (m j : ℝ) := by
    have hterm : ∀ j ∈ Finset.range n, (1 / 2 : ℝ) * s (j + 1) ≤ (m j : ℝ) := fun j _ ↦ by
      have h := half_le_card_digitFinset (s := s) j
      linarith
    have hnonneg : ∀ j ∈ Finset.range n, (0 : ℝ) ≤ (1 / 2 : ℝ) * s (j + 1) := fun j _ ↦ by
      have h := hs1 (j + 1) (by omega)
      linarith
    have hprod_le : (∏ j ∈ Finset.range n, ((1 / 2 : ℝ) * s (j + 1))) ≤
        ∏ j ∈ Finset.range n, (m j : ℝ) :=
      Finset.prod_le_prod₀ hnonneg hterm
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, one_div_pow,
      one_div] at hprod_le
    have h2eq : ((2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hseq : (∏ j ∈ Finset.range n, s (j + 1)) = ∏ k ∈ Finset.Icc 1 n, s k := by
      rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl, Finset.prod_Ico_eq_prod_range]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.add_comm]
    rw [hseq, h2eq] at hprod_le
    exact hprod_le
  have hprod_pos : 0 < ∏ j ∈ Finset.range n, (m j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hm j)
  have hqn_le : qn ≤ 4 ^ n * ∏ k ∈ Finset.Icc 1 n, s k :=
    cfDenSeq_le_four_pow_prod (twoScalePath_two hs1 ω₀)
      (fun j hj ↦ (twoScalePath_bounds hs1 ω₀ j hj).2.2) n
  have hs_prod_pos : 0 < ∏ k ∈ Finset.Icc 1 n, s k :=
    Finset.prod_pos fun k hk ↦ by linarith [hs1 k (Finset.mem_Icc.mp hk).1]
  have hratio_exp := twoScale_exp_budget_le hs1 ht0 h2t hδ' htu' hn1 hqn_pos hqn_le
    hSn_log hSn_div
  have hreal_bound : (H.card : ℝ) / ((m n : ℝ) * ∏ j ∈ Finset.range n, (m j : ℝ)) ≤
      3072 * r ^ t := by
    calc (H.card : ℝ) / ((m n : ℝ) * ∏ j ∈ Finset.range n, (m j : ℝ))
        = ((H.card : ℝ) / (m n : ℝ)) / (∏ j ∈ Finset.range n, (m j : ℝ)) := by
            rw [div_div]
      _ ≤ (3072 * r ^ t * sn1 ^ t * qn ^ (2 * t)) /
            (2 ^ (-(n : ℝ)) * (∏ k ∈ Finset.Icc 1 n, s k)) :=
            div_le_div₀ (by positivity) hchild_ratio (by positivity) hprod_ge
      _ = 3072 * r ^ t * ((2 : ℝ) ^ (n : ℝ) * sn1 ^ t * qn ^ (2 * t) /
            (∏ k ∈ Finset.Icc 1 n, s k)) := by
            rw [Real.rpow_neg (by norm_num)]
            field_simp [hs_prod_pos.ne', (by positivity : (2 : ℝ) ^ (n : ℝ) ≠ 0)]
      _ ≤ 3072 * r ^ t * 1 :=
            mul_le_mul_of_nonneg_left hratio_exp (by positivity)
      _ = 3072 * r ^ t := mul_one _
  refine hν_ball_le.trans ?_
  rw [ennreal_card_mul_inv_prod_eq H.card m hm n]
  exact ENNReal.ofReal_le_ofReal hreal_bound

private lemma ofReal_le_dimH_twoScaleCFSet_of_le {s : ℕ → ℝ}
    (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n)
    (hsinf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) atTop atTop)
    {t u' δ' : ℝ} (ht0 : 0 < t) (h2t : 2 * t < 1) (hδ' : 0 < δ')
    (htu' : t * (2 + u') + δ' ≤ 1) {N₀ : ℕ}
    (hN₀ : ∀ n : ℕ, N₀ ≤ n → Real.log (s (n + 1)) ≤ u' * ∑ k ∈ Finset.Icc 1 n, Real.log (s k)) :
    ENNReal.ofReal t ≤ dimH (twoScaleCFSet s) := by
  let m : ℕ → ℕ := fun k ↦ (digitFinset s k).card
  have hm : ∀ k : ℕ, 0 < m k := fun k ↦ (digitFinset_nonempty k).card_pos
  let μ := uniformBranchMeasure m hm
  have hrange_sub : Set.range (twoScaleEval s) ⊆ twoScaleCFSet s := by
    rintro x ⟨ω, rfl⟩
    refine ⟨⟨infEvalInt_zero_pos (twoScalePath_one hs1 ω),
      infEvalInt_zero_lt_one (twoScalePath_one hs1 ω)⟩, fun n hn ↦ ?_⟩
    dsimp only [twoScaleEval]
    rw [cfDigit_infEvalInt_zero (twoScalePath_one hs1 ω) hn]
    exact (twoScalePath_bounds hs1 ω n hn).2
  refine le_trans ?_ (dimH_mono hrange_sub)
  let ν : Measure ℝ := μ.map (twoScaleEval s)
  have hrange_meas : MeasurableSet (Set.range (twoScaleEval s)) :=
    (isCompact_range (twoScaleEval_continuous hs1)).isClosed.measurableSet
  have hν_ne : ν (Set.range (twoScaleEval s)) ≠ 0 := by
    rw [Measure.map_apply (twoScaleEval_continuous hs1).measurable hrange_meas,
      Set.preimage_range, measure_univ]
    exact one_ne_zero
  refine MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul hν_ne ?_
  rintro x ⟨ω₀, rfl⟩
  let a₀ : ℕ → ℕ := twoScalePath s ω₀
  let δ : ℕ → ℝ := fun n ↦ 1 / (32 * (cfDenSeq a₀ n : ℝ) ^ 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
    have hq : (0 : ℝ) < cfDenSeq a₀ n :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ twoScalePath_one hs1 ω₀ j hj)
    positivity
  have hδ_anti : ∀ n, δ (n + 1) ≤ δ n := fun n ↦ by
    have hq : (0 : ℝ) < cfDenSeq a₀ n :=
      Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ twoScalePath_one hs1 ω₀ j hj)
    have hmono : (cfDenSeq a₀ n : ℝ) ≤ cfDenSeq a₀ (n + 1) := by
      exact_mod_cast cfDenSeq_mono (fun j hj _ ↦ twoScalePath_one hs1 ω₀ j hj) (Nat.le_succ n)
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ 32 * (cfDenSeq a₀ n : ℝ) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
      have h2n : (2 : ℝ) ^ n ≤ cfDenSeq a₀ n := by
        exact_mod_cast two_pow_le_cfDenSeq_of_two_le (twoScalePath_two hs1 ω₀) n
      have hsq : ((2 : ℝ) ^ n) ^ 2 ≤ (cfDenSeq a₀ n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2n 2
      dsimp only [Function.comp_def]
      calc ((2 : ℝ) ^ n) ^ 2 = 1 * ((2 : ℝ) ^ n) ^ 2 := (one_mul _).symm
        _ ≤ 32 * (cfDenSeq a₀ n : ℝ) ^ 2 :=
            mul_le_mul (by norm_num) hsq (by positivity) (by positivity)
    have hdiv0 : Tendsto (fun n : ℕ ↦ (32 * (cfDenSeq a₀ n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hpow
    simpa only [δ, one_div] using hdiv0
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max 1 N₀)).and (hsinf.eventually_ge_atTop (Real.log 8 / δ')))
  refine ⟨3072, by norm_num, ?_⟩
  rw [eventually_nhdsWithin_iff]
  refine (gt_mem_nhds (hδ_pos N₁)).mono fun r hr_lt hr0 ↦ ?_
  have hr_lt0 : r < δ 0 :=
    hr_lt.trans_le (antitone_nat_of_succ_le hδ_anti (Nat.zero_le N₁))
  obtain ⟨n, hdn1, hdn⟩ := exists_gap_bracket_nat hδ_tend hr0 hr_lt0
  have hn_ge : N₁ ≤ n := by
    by_contra hlt
    have hn1 : n + 1 ≤ N₁ := by omega
    have hanti : δ N₁ ≤ δ (n + 1) := antitone_nat_of_succ_le hδ_anti hn1
    linarith
  have hN1_1 : 1 ≤ N₁ := (le_max_left 1 N₀).trans (hN₁ N₁ le_rfl).1
  have hn1 : 1 ≤ n := hN1_1.trans hn_ge
  have hnN0 : N₀ ≤ n := ((le_max_right 1 N₀).trans (hN₁ N₁ le_rfl).1).trans hn_ge
  exact twoScale_ball_measure_bound hs1 hm ht0 h2t hδ' htu' ω₀ hn1 hr0 hdn1 hdn
    (hN₀ n hnN0) (hN₁ n hn_ge).2

/-- Lower bound on the Hausdorff dimension of `GenContFract.twoScaleCFSet`. -/
theorem dimH_twoScaleCFSet_ge {s : ℕ → ℝ} (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n)
    (hsinf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) atTop atTop) :
    (2 + limsup (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop)⁻¹ ≤
      dimH (twoScaleCFSet s) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, Real.log (s k)
  let L : ℝ≥0∞ := limsup (fun n : ℕ ↦ ENNReal.ofReal (Real.log (s (n + 1)) / S n)) atTop
  change (2 + L)⁻¹ ≤ dimH (twoScaleCFSet s)
  rcases eq_or_ne L ⊤ with hL | hL
  · simp [hL]
  have hL_nonneg : 0 ≤ L.toReal := ENNReal.toReal_nonneg
  have hinv_eq : (2 + L)⁻¹ = ENNReal.ofReal (1 / (2 + L.toReal)) := by
    calc (2 + L)⁻¹
        = (ENNReal.ofReal 2 + ENNReal.ofReal L.toReal)⁻¹ := by
            rw [ENNReal.ofReal_toReal hL, ENNReal.ofReal_ofNat]
      _ = (ENNReal.ofReal (2 + L.toReal))⁻¹ := by
            rw [← ENNReal.ofReal_add (by norm_num) hL_nonneg]
      _ = ENNReal.ofReal (1 / (2 + L.toReal)) := by
            rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 + L.toReal), one_div]
  rw [hinv_eq]
  have hdim_top : dimH (twoScaleCFSet s) ≠ ⊤ :=
    ((Dynamics.dimH_le_one _).trans_lt ENNReal.one_lt_top).ne
  refine ENNReal.ofReal_le_iff_le_toReal hdim_top |>.mpr ?_
  by_contra! hlt
  let t : ℝ := max (1 / (4 + 2 * L.toReal))
    (((dimH (twoScaleCFSet s)).toReal + 1 / (2 + L.toReal)) / 2)
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have ht_lt : t < 1 / (2 + L.toReal) := by
    refine max_lt ?_ (by linarith)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2t : 2 * t < 1 := by
    have h1 : 1 / (2 + L.toReal) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have htu : t * (2 + L.toReal) < 1 := (lt_div_iff₀ (by positivity : 0 < 2 + L.toReal)).mp ht_lt
  let u' : ℝ := L.toReal + (1 - t * (2 + L.toReal)) / (2 * t)
  have hu'_gt : L.toReal < u' := by
    have : 0 < (1 - t * (2 + L.toReal)) / (2 * t) := by positivity
    linarith
  let δ' : ℝ := (1 - t * (2 + L.toReal)) / 2
  have hδ' : 0 < δ' := by positivity
  have htu' : t * (2 + u') + δ' ≤ 1 := by
    have heq : t * (2 + u') + δ' = t * (2 + L.toReal) +
        t * ((1 - t * (2 + L.toReal)) / (2 * t)) + (1 - t * (2 + L.toReal)) / 2 := by
      dsimp only [u', δ']
      ring
    have hcancel : t * ((1 - t * (2 + L.toReal)) / (2 * t)) = (1 - t * (2 + L.toReal)) / 2 := by
      field_simp [ht0.ne']
    linarith
  have hL_lt : L < ENNReal.ofReal u' := by
    rw [← ENNReal.ofReal_toReal hL]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hu'_gt
  have hS_tend : Tendsto S atTop atTop := tendsto_sum_log_of_div_atTop hsinf
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_lt_of_limsup_lt hL_lt).and (hS_tend.eventually_gt_atTop 0))
  have hle_dim := ofReal_le_dimH_twoScaleCFSet_of_le hs1 hsinf ht0 h2t hδ' htu' (N₀ := N₀)
    fun n hn ↦ by
      obtain ⟨h1, h2⟩ := hN₀ n hn
      have hu'_pos : 0 < u' := by linarith
      have hdiv_lt : Real.log (s (n + 1)) / S n < u' := by
        by_contra! hge
        have h3 : ENNReal.ofReal u' ≤ ENNReal.ofReal (Real.log (s (n + 1)) / S n) :=
          ENNReal.ofReal_le_ofReal hge
        exact h1.not_ge h3
      exact (div_le_iff₀ h2).mp hdiv_lt.le
  have ht_gt_dim : dimH (twoScaleCFSet s) < ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_toReal hdim_top]
    exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  exact (hle_dim.trans_lt ht_gt_dim).false

/-- **Fan–Liao–Wang–Wu two-scale continued-fraction Hausdorff dimension formula**:
for any sequence `s : ℕ → ℝ` with `1 ≤ s n` (`n ≥ 1`) and `(1 / n) ∑_{k=1}^n log (s k) → ∞`,
$$\dim_{\mathrm{H}} \{x \in (0, 1) \mid \forall n \ge 1,\; s_n \le a_n(x) \le 2 s_n\}
  = \left(2 + \limsup_{n \to \infty}
    \frac{\log s_{n+1}}{\sum_{k=1}^n \log s_k}\right)^{-1}.$$ -/
theorem dimH_twoScaleCFSet {s : ℕ → ℝ} (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n)
    (hsinf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) atTop atTop) :
    dimH (twoScaleCFSet s) =
      (2 + limsup (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop)⁻¹ :=
  le_antisymm (dimH_twoScaleCFSet_le hs1 hsinf) (dimH_twoScaleCFSet_ge hs1 hsinf)

end LowerBound

end GenContFract
