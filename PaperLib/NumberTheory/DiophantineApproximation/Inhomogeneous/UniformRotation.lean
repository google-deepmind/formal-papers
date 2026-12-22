module

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Dirichlet
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.NumberTheory.DiophantineApproximation.SimultaneousExponent

import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Universal Covering Bounds and Kim–Liao Subsequences for Uniform Irrational Rotations

This module establishes, under standard Lean axioms, the universal covering Hausdorff dimension
upper bound $\dim_{\mathrm{H}} \mathcal{U}_\tau^{\pm}[\alpha] \le
\frac{1/\tau + 1}{w(\alpha) + 1}$ for all irrational $\alpha$ and $\tau > 0$ (in particular
$\dim_{\mathrm{H}} \mathcal{U}_1[\alpha] \le \frac{2}{w(\alpha) + 1}$), together with the
Kim–Liao subcritical and supercritical convergent-denominator subsequences and their infinitude and
strict monotonicity.

## Main declarations

- `DiophantineApproximation.dimH_twoSidedUniformInhomApproxSet_le`,
  `DiophantineApproximation.dimH_uniformInhomApproxSet_le`,
  `DiophantineApproximation.dimH_twoSidedUniformInhomApproxSet_one_le`,
  `DiophantineApproximation.dimH_uniformInhomApproxSet_one_le`: universal covering Hausdorff
  dimension upper bounds for uniform irrational rotations.
- `DiophantineApproximation.kimLiaoSubseqSetSub`, `DiophantineApproximation.kimLiaoSubseqSetSup`,
  `DiophantineApproximation.kimLiaoSubseqSub`, `DiophantineApproximation.kimLiaoSubseqSup`,
  `DiophantineApproximation.infinite_kimLiaoSubseqSetSub`,
  `DiophantineApproximation.infinite_kimLiaoSubseqSetSup`,
  `DiophantineApproximation.strictMono_kimLiaoSubseqSub`,
  `DiophantineApproximation.strictMono_kimLiaoSubseqSup`,
  `DiophantineApproximation.kimLiaoSubseqSub_mem`,
  `DiophantineApproximation.kimLiaoSubseqSup_mem`: Kim–Liao convergent-denominator subsequence sets,
  enumerations, infinitude, and strict monotonicity.
- `DiophantineApproximation.uniformInhomApproxSet_zero_eq`,
  `DiophantineApproximation.dimH_uniformInhomApproxSet_zero`,
  `DiophantineApproximation.uniformInhomApproxSet_tau_zero`: rational sharpness and $\tau = 0$
  base cases.

## References

* Bing Li, Bo Wang, *Ramírez's problems and fibers on well approximable set of systems of affine
  forms*, arXiv:2504.02583 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace DiophantineApproximation

/-! ### Universal Covering Upper Bound for One-Dimensional Uniform Irrational Rotations -/

private lemma exists_exponent_for_uniform_cover {α τ : ℝ} (hτ : 0 < τ) {s : ℝ≥0}
    (hs : ENNReal.ofReal (1 / τ + 1) / (simultaneousExponent ![α] + 1) < (s : ℝ≥0∞)) :
    ∃ u : ℝ, 1 ≤ u ∧ (1 / τ + 1) / (u + 1) < (s : ℝ) ∧
      (simultaneousApproximationDenominators ![α] u).Infinite := by
  set w := simultaneousExponent ![α]
  have hw_ge1 : (1 : ℝ≥0∞) ≤ w := by simpa using inv_card_le_simultaneousExponent ![α]
  have hs_pos : 0 < (s : ℝ) := by exact_mod_cast (zero_le.trans_lt hs)
  have h1t : 0 < 1 / τ := div_pos zero_lt_one hτ
  rcases eq_or_lt_of_le hw_ge1 with hw1 | hw_gt1
  · refine ⟨1, le_rfl, ?_,
      by simpa using infinite_simultaneousApproximationDenominators_inv_card ![α]⟩
    rw [← hw1, show (1 + 1 : ℝ≥0∞) = ENNReal.ofReal (1 + 1) by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num)] at hs
    exact (ENNReal.ofReal_lt_coe_iff (by positivity)).mp hs
  · rcases eq_or_ne w ⊤ with hw_top | hw_fin
    · let u : ℝ := max 1 ((1 / τ + 1) / (s : ℝ))
      have hu1 : 1 ≤ u := le_max_left _ _
      have hus : (1 / τ + 1) / (u + 1) < (s : ℝ) := by
        have hlt : (1 / τ + 1) / (s : ℝ) < u + 1 := by
          linarith [le_max_right 1 ((1 / τ + 1) / (s : ℝ))]
        exact (div_lt_iff₀ (by linarith)).mpr
          (((div_lt_iff₀ hs_pos).mp hlt).trans_eq (mul_comm _ _))
      refine ⟨u, hu1, hus,
        infinite_simultaneousApproximationDenominators_of_lt_simultaneousExponent ?_⟩
      change ENNReal.ofReal u < w; rw [hw_top]; exact ENNReal.ofReal_lt_top
    · have hwR_gt1 : 1 < w.toReal := by simpa using ENNReal.toReal_strict_mono hw_fin hw_gt1
      have hs_real : (1 / τ + 1) / (w.toReal + 1) < (s : ℝ) := by
        have hrew : ENNReal.ofReal ((1 / τ + 1) / (w.toReal + 1)) =
            ENNReal.ofReal (1 / τ + 1) / (w + 1) := by
          conv_lhs =>
            rw [ENNReal.ofReal_div_of_pos (by linarith),
              ENNReal.ofReal_add (p := w.toReal) (q := 1) (by linarith) zero_le_one,
              ENNReal.ofReal_toReal hw_fin, ENNReal.ofReal_one]
        rw [← hrew] at hs
        exact (ENNReal.ofReal_lt_coe_iff (by positivity)).mp hs
      let L : ℝ := (1 / τ + 1) / (s : ℝ) - 1
      have hL_lt : L < w.toReal := by
        dsimp [L]
        have := (div_lt_iff₀ (by linarith : 0 < w.toReal + 1)).mp hs_real
        have := (div_lt_iff₀ hs_pos).mpr (by linarith : 1 / τ + 1 < (w.toReal + 1) * (s : ℝ))
        linarith
      let u : ℝ := (max 1 L + w.toReal) / 2
      have hmax_lt : max 1 L < w.toReal := max_lt hwR_gt1 hL_lt
      have hu1 : 1 ≤ u := by dsimp [u]; linarith [le_max_left 1 L]
      have hu_lt_w : u < w.toReal := by dsimp [u]; linarith
      have hus : (1 / τ + 1) / (u + 1) < (s : ℝ) := by
        have hLu : L < u := by dsimp [u]; linarith [le_max_right 1 L]
        dsimp [L] at hLu
        have hlt : (1 / τ + 1) / (s : ℝ) < u + 1 := by linarith
        exact (div_lt_iff₀ (by linarith)).mpr
          (((div_lt_iff₀ hs_pos).mp hlt).trans_eq (mul_comm _ _))
      refine ⟨u, hu1, hus,
        infinite_simultaneousApproximationDenominators_of_lt_simultaneousExponent ?_⟩
      change ENNReal.ofReal u < w
      rw [← ENNReal.ofReal_toReal hw_fin]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hu_lt_w

/-- **Universal covering upper bound on Hausdorff dimension for two-sided $1$-dimensional uniform
irrational rotations** (under standard Lean axioms): for every irrational $\alpha \in \mathbb{R}$
and every $\tau > 0$,
$\dim_{\mathrm{H}} \mathcal{U}_\tau^{\pm}[\alpha] \le \frac{1 / \tau + 1}{w(\alpha) + 1}$. -/
theorem dimH_twoSidedUniformInhomApproxSet_le {α τ : ℝ} (hα : Irrational α) (hτ : 0 < τ) :
    dimH (twoSidedUniformInhomApproxSet α τ) ≤
      ENNReal.ofReal (1 / τ + 1) / (simultaneousExponent ![α] + 1) := by
  set B : ℝ≥0∞ := ENNReal.ofReal (1 / τ + 1) / (simultaneousExponent ![α] + 1)
  rcases le_or_gt 1 B with h1B | hB1
  · exact (dimH_mono (subset_univ _)).trans (Real.dimH_univ.trans_le h1B)
  · refine dimH_le fun s hs_top ↦ ?_
    by_contra hs_gt; push Not at hs_gt
    obtain ⟨u, hu1, hus, hinf_u⟩ := exists_exponent_for_uniform_cover hτ hs_gt
    let E_at : ℕ → Set ℝ := fun M ↦
      {γ ∈ Set.Ico (0 : ℝ) 1 | ∀ Q : ℕ, M ≤ Q → ∃ q : ℤ,
        1 ≤ q.natAbs ∧ q.natAbs ≤ Q ∧ Real.distInt ((q : ℝ) * α - γ) < (Q : ℝ) ^ (-τ)}
    have hcovE : twoSidedUniformInhomApproxSet α τ ⊆ ⋃ M : ℕ, E_at M := fun γ ⟨hγ, hev⟩ ↦ by
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev; exact mem_iUnion.mpr ⟨M, hγ, hM⟩
    have hnull_M : ∀ M : ℕ, μH[(s : ℝ)] (E_at M) = 0 := fun M ↦ by
      rw [← nonpos_iff_eq_zero]
      refine hausdorffMeasure_le_of_forall_exists_closedBall_cover fun δ hδ ε hε ↦ ?_
      let β : ℝ := τ * (u + 1) / (τ + 1)
      have hβ_pos : 0 < β := by dsimp [β]; positivity
      have hsβ : 1 < (s : ℝ) * β := by
        have h1 : (τ + 1) / (τ * (u + 1)) < (s : ℝ) := by
          have heq : 1 / τ + 1 = (τ + 1) / τ := by field_simp; ring
          rwa [heq, div_div] at hus
        have hinv : 1 / β = (τ + 1) / (τ * (u + 1)) := by dsimp [β]; field_simp
        rw [← hinv] at h1
        have := (div_lt_iff₀ hβ_pos).mp h1; linarith
      let C_rad : ℝ := (2 : ℝ) ^ τ + 1
      let C_sum : ℝ := 9 * (2 * C_rad) ^ (s : ℝ)
      have htend_Q : Tendsto (fun q₀ : ℕ ↦ (q₀ : ℝ) ^ ((u + 1) / (τ + 1))) atTop atTop :=
        (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
      have htend_rad : Tendsto (fun q₀ : ℕ ↦ C_rad * (q₀ : ℝ) ^ (-β)) atTop (𝓝 0) := by
        simpa using
          ((tendsto_rpow_neg_atTop hβ_pos).comp tendsto_natCast_atTop_atTop).const_mul C_rad
      have htend_sum : Tendsto
          (fun q₀ : ℕ ↦ ENNReal.ofReal (C_sum * (q₀ : ℝ) ^ (-((s : ℝ) * β - 1)))) atTop (𝓝 0) := by
        have hneg : 0 < (s : ℝ) * β - 1 := by linarith
        simpa using ENNReal.tendsto_ofReal
          (((tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop).const_mul C_sum)
      have hev_all : ∀ᶠ q₀ : ℕ in atTop,
          ((max M 2 + 1 : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ ((u + 1) / (τ + 1)) ∧
          C_rad * (q₀ : ℝ) ^ (-β) ≤ δ ∧
          ENNReal.ofReal (C_sum * (q₀ : ℝ) ^ (-((s : ℝ) * β - 1))) ≤ ε ∧ 2 ≤ q₀ :=
        (htend_Q.eventually_ge_atTop _).and <|
          (htend_rad.eventually (ge_mem_nhds hδ)).and <|
            (htend_sum.eventually (ge_mem_nhds hε)).and (Filter.eventually_ge_atTop 2)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_all
      obtain ⟨q₀, hq₀_mem, hq₀_gt⟩ := hinf_u.exists_gt N₀
      obtain ⟨hQ_lb, hrad_δ, hsum_ε, hq₀_2⟩ := hN₀ q₀ hq₀_gt.le
      have hq₀R : (0 : ℝ) < q₀ := by exact_mod_cast (by omega : 0 < q₀)
      let d₀ : ℝ := Real.distInt ((q₀ : ℝ) * α)
      have hd₀_pos : 0 < d₀ := by
        refine (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ ?_
        obtain ⟨p, hp⟩ := Real.distInt_eq_zero_iff.mp h0
        exact hα.ne_rat (p / q₀) (by push_cast; field_simp [hq₀R.ne']; linarith)
      have hd₀_le : d₀ ≤ (q₀ : ℝ) ^ (-u) := by
        rw [mem_simultaneousApproximationDenominators] at hq₀_mem; obtain ⟨_, p, hp⟩ := hq₀_mem
        exact (Real.distInt_le_abs_sub_int _ (p 0)).trans (by simpa using hp 0)
      let R : ℝ := ((q₀ : ℝ) / d₀) ^ (1 / (τ + 1))
      have hR_ge : (q₀ : ℝ) ^ ((u + 1) / (τ + 1)) ≤ R := by
        have hquo : (q₀ : ℝ) ^ (u + 1) ≤ (q₀ : ℝ) / d₀ := by
          rw [add_comm u 1, Real.rpow_add hq₀R, Real.rpow_one, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ hq₀R.le
          rw [← inv_inv ((q₀ : ℝ) ^ u), ← Real.rpow_neg hq₀R.le]
          exact inv_anti₀ hd₀_pos hd₀_le
        calc (q₀ : ℝ) ^ ((u + 1) / (τ + 1))
            = ((q₀ : ℝ) ^ (u + 1)) ^ (1 / (τ + 1)) := by rw [← Real.rpow_mul hq₀R.le]; ring_nf
          _ ≤ R := Real.rpow_le_rpow (by positivity) hquo (by positivity)
      let Q : ℕ := ⌊R⌋₊
      have hQ_ge : max M 2 ≤ Q := Nat.le_floor <|
        (show ((max M 2 : ℕ) : ℝ) ≤ ((max M 2 + 1 : ℕ) : ℝ) by push_cast; linarith).trans
          (hQ_lb.trans hR_ge)
      have hQ_le_R : (Q : ℝ) ≤ R := Nat.floor_le (by positivity)
      have hR_div2 : R / 2 ≤ (Q : ℝ) := by
        have hR2 : (2 : ℝ) ≤ R :=
          (show (2 : ℝ) ≤ ((max M 2 + 1 : ℕ) : ℝ) by
            exact_mod_cast (by omega : 2 ≤ max M 2 + 1)).trans (hQ_lb.trans hR_ge)
        linarith [Nat.sub_one_lt_floor R]
      let rad : ℝ := C_rad * (q₀ : ℝ) ^ (-β)
      have hR_pow : R ^ (-τ) ≤ (q₀ : ℝ) ^ (-β) := by
        have h1 : R ^ (-τ) = (d₀ / (q₀ : ℝ)) ^ (τ / (τ + 1)) := by
          dsimp [R]
          rw [← Real.rpow_mul (by positivity), show 1 / (τ + 1) * (-τ) = -(τ / (τ + 1)) by ring,
            Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        have h2 : d₀ / (q₀ : ℝ) ≤ (q₀ : ℝ) ^ (-(u + 1)) := by
          calc d₀ / (q₀ : ℝ) ≤ (q₀ : ℝ) ^ (-u) * (q₀ : ℝ) ^ (-1 : ℝ) := by
                rw [div_eq_mul_inv, Real.rpow_neg_one]
                exact mul_le_mul_of_nonneg_right hd₀_le (by positivity)
            _ = (q₀ : ℝ) ^ (-(u + 1)) := by rw [← Real.rpow_add hq₀R]; ring_nf
        rw [h1]
        calc (d₀ / (q₀ : ℝ)) ^ (τ / (τ + 1))
            ≤ ((q₀ : ℝ) ^ (-(u + 1))) ^ (τ / (τ + 1)) :=
              Real.rpow_le_rpow (by positivity) h2 (by positivity)
          _ = (q₀ : ℝ) ^ (-β) := by rw [← Real.rpow_mul hq₀R.le]; dsimp [β]; ring_nf
      have herr_le : (Q : ℝ) ^ (-τ) + ((Q : ℝ) / (q₀ : ℝ)) * d₀ ≤ rad := by
        have ht1 : (Q : ℝ) ^ (-τ) ≤ (2 : ℝ) ^ τ * (q₀ : ℝ) ^ (-β) := by
          calc (Q : ℝ) ^ (-τ) ≤ (R / 2) ^ (-τ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hR_div2 (neg_nonpos.mpr hτ.le)
            _ = (2 : ℝ) ^ τ * R ^ (-τ) := by
                rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
                  Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
            _ ≤ (2 : ℝ) ^ τ * (q₀ : ℝ) ^ (-β) := mul_le_mul_of_nonneg_left hR_pow (by positivity)
        have ht2 : ((Q : ℝ) / (q₀ : ℝ)) * d₀ ≤ (q₀ : ℝ) ^ (-β) := by
          have hRd : (R / (q₀ : ℝ)) * d₀ = R ^ (-τ) := by
            have hR_pos : 0 < R := by dsimp [R]; positivity
            have hpow_t1 : R ^ (τ + 1) = (q₀ : ℝ) / d₀ := by
              dsimp [R]
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity),
                Real.rpow_one]
            rw [Real.rpow_add hR_pos, Real.rpow_one] at hpow_t1
            rw [Real.rpow_neg hR_pos.le]
            field_simp [hq₀R.ne', hd₀_pos.ne', hR_pos.ne', (Real.rpow_pos_of_pos hR_pos τ).ne']
              at hpow_t1 ⊢
            linarith
          calc ((Q : ℝ) / (q₀ : ℝ)) * d₀
              ≤ (R / (q₀ : ℝ)) * d₀ :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hQ_le_R hq₀R.le) hd₀_pos.le
            _ = R ^ (-τ) := hRd
            _ ≤ (q₀ : ℝ) ^ (-β) := hR_pow
        dsimp [rad, C_rad]; linarith
      let idxFinset : Finset (ℤ × ℤ) := Finset.Icc (-(q₀ : ℤ)) (q₀ : ℤ) ×ˢ Finset.Icc (-1 : ℤ) 1
      refine ⟨↥idxFinset, inferInstance,
        fun p ↦ Int.fract ((p.val.1 : ℝ) * α) - (p.val.2 : ℝ), fun _ ↦ rad, fun _ ↦ hrad_δ, ?_, ?_⟩
      · intro γ ⟨hγ_ico, hγ_Q⟩
        obtain ⟨q, _, hq_Q, hq_dist⟩ := hγ_Q Q ((le_max_left M 2).trans hQ_ge)
        let b_nat : ℕ := q.natAbs / q₀
        let r_nat : ℕ := q.natAbs % q₀
        let sgn : ℤ := if 0 ≤ q then 1 else -1
        let b : ℤ := sgn * (b_nat : ℤ)
        let r : ℤ := sgn * (r_nat : ℤ)
        have hq_decomp : q = b * (q₀ : ℤ) + r := by
          have hdiv := (Nat.div_add_mod q.natAbs q₀).symm
          have hsgn : q = sgn * (q.natAbs : ℤ) := by
            dsimp [sgn]; split_ifs with hnn
            · simpa using (Int.eq_natAbs_of_nonneg hnn)
            · push Not at hnn; have := Int.ofNat_natAbs_of_nonpos hnn.le; omega
          calc q = sgn * (((q₀ * b_nat + r_nat : ℕ) : ℤ)) := by rw [← hdiv]; exact hsgn
            _ = b * (q₀ : ℤ) + r := by dsimp [b, r]; ring
        have hr_mem : r ∈ Finset.Icc (-(q₀ : ℤ)) (q₀ : ℤ) := by
          have hr_lt : r_nat < q₀ := Nat.mod_lt _ (by omega)
          rw [Finset.mem_Icc]; dsimp [r, sgn]; split_ifs <;> omega
        have hb_le : (b.natAbs : ℝ) ≤ (Q : ℝ) / (q₀ : ℝ) := by
          have hbn : b.natAbs = b_nat := by dsimp [b, sgn]; split_ifs <;> simp
          rw [hbn, le_div_iff₀ hq₀R]
          exact_mod_cast (Nat.div_mul_le_self q.natAbs q₀).trans hq_Q
        have hr_dist : Real.distInt ((r : ℝ) * α - γ) ≤ rad := by
          have hsub_eq : (r : ℝ) * α - γ = ((q : ℝ) * α - γ) - (b : ℝ) * ((q₀ : ℝ) * α) := by
            rw [hq_decomp]; push_cast; ring
          have hbz : Real.distInt ((b : ℝ) * ((q₀ : ℝ) * α)) ≤ (b.natAbs : ℝ) * d₀ := by
            have := distIntVec_zsmul_le b (fun _ : Fin 1 ↦ (q₀ : ℝ) * α)
            simpa [distIntVec_def, Real.coe_toNNReal _ (Real.distInt_nonneg _), zsmul_eq_mul, d₀]
              using this
          calc Real.distInt ((r : ℝ) * α - γ)
              = Real.distInt (((q : ℝ) * α - γ) - (b : ℝ) * ((q₀ : ℝ) * α)) := by rw [hsub_eq]
            _ ≤ Real.distInt ((q : ℝ) * α - γ) +
                  Real.distInt ((b : ℝ) * ((q₀ : ℝ) * α)) := by
                simpa [sub_eq_add_neg] using
                  Real.distInt_add_le ((q : ℝ) * α - γ) (-((b : ℝ) * ((q₀ : ℝ) * α)))
            _ ≤ (Q : ℝ) ^ (-τ) + ((Q : ℝ) / (q₀ : ℝ)) * d₀ :=
                add_le_add hq_dist.le (hbz.trans (mul_le_mul_of_nonneg_right hb_le hd₀_pos.le))
            _ ≤ rad := herr_le
        let xr : ℝ := Int.fract ((r : ℝ) * α)
        have hxr_dist : Real.distInt (xr - γ) = Real.distInt ((r : ℝ) * α - γ) := by
          have heq : (r : ℝ) * α - γ = (xr - γ) + (⌊(r : ℝ) * α⌋ : ℝ) := by
            dsimp [xr]; rw [Int.fract]; ring
          rw [heq, Real.distInt_add_intCast]
        let m : ℤ := round (xr - γ)
        have hm_mem : m ∈ Finset.Icc (-1 : ℤ) 1 := by
          have h0 : 0 ≤ xr := Int.fract_nonneg _
          have h1 : xr < 1 := Int.fract_lt_one _
          have hhalf := abs_le.mp (abs_sub_round (xr - γ))
          have hm_abs : |(m : ℝ)| < 3 / 2 :=
            abs_lt.mpr ⟨by linarith [h0, hγ_ico.2], by linarith [h1, hγ_ico.1]⟩
          rw [Finset.mem_Icc]; constructor
          · by_contra hlt; push Not at hlt
            have : (m : ℝ) ≤ -2 := by exact_mod_cast (by omega : m ≤ -2)
            linarith [(abs_lt.mp hm_abs).1]
          · by_contra hgt; push Not at hgt
            have : (2 : ℝ) ≤ m := by exact_mod_cast hgt
            linarith [(abs_lt.mp hm_abs).2]
        refine mem_iUnion.mpr ⟨⟨(r, m), Finset.mem_product.mpr ⟨hr_mem, hm_mem⟩⟩, ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq,
          show |γ - (xr - (m : ℝ))| = Real.distInt (xr - γ) by
            rw [Real.distInt_def, show γ - (xr - (m : ℝ)) = -((xr - γ) - (m : ℝ)) by ring,
              abs_neg],
          hxr_dist]
        exact hr_dist
      · have hcard : (idxFinset.card : ℝ) ≤ 9 * (q₀ : ℝ) := by
          have hc1 : (Finset.Icc (-(q₀ : ℤ)) (q₀ : ℤ)).card = 2 * q₀ + 1 := by
            rw [Int.card_Icc]; omega
          have hc2 : (Finset.Icc (-1 : ℤ) 1).card = 3 := by decide
          have hnat : idxFinset.card ≤ 9 * q₀ := by
            dsimp [idxFinset]; rw [Finset.card_product, hc1, hc2]; omega
          exact_mod_cast hnat
        have hrad_pos : 0 < rad := by dsimp [rad, C_rad]; positivity
        calc (∑' _i : ↥idxFinset, ENNReal.ofReal (2 * rad) ^ (s : ℝ))
            = (idxFinset.card : ℝ≥0∞) * (ENNReal.ofReal (2 * rad) ^ (s : ℝ)) := by simp
          _ ≤ ENNReal.ofReal (C_sum * (q₀ : ℝ) ^ (-((s : ℝ) * β - 1))) := by
              rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos (by positivity),
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h2rad : (2 * rad) ^ (s : ℝ) =
                  (2 * C_rad) ^ (s : ℝ) * (q₀ : ℝ) ^ (-(s : ℝ) * β) := by
                dsimp [rad]
                rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul hq₀R.le]
                congr 2; ring
              calc (idxFinset.card : ℝ) * (2 * rad) ^ (s : ℝ)
                  ≤ (9 * (q₀ : ℝ)) *
                      ((2 * C_rad) ^ (s : ℝ) * (q₀ : ℝ) ^ (-(s : ℝ) * β)) := by
                    rw [h2rad]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
                _ = C_sum * ((q₀ : ℝ) ^ (1 : ℝ) * (q₀ : ℝ) ^ (-(s : ℝ) * β)) := by
                    dsimp [C_sum]; rw [Real.rpow_one]; ring
                _ = C_sum * (q₀ : ℝ) ^ (-((s : ℝ) * β - 1)) := by
                    rw [← Real.rpow_add hq₀R]; congr 2; ring
          _ ≤ ε := hsum_ε
          _ = 0 + ε := (zero_add ε).symm
    have hnull_E : μH[(s : ℝ)] (twoSidedUniformInhomApproxSet α τ) = 0 :=
      measure_mono_null hcovE (measure_iUnion_null hnull_M)
    rw [hnull_E] at hs_top; exact ENNReal.zero_ne_top hs_top

/-- **Universal covering upper bound on Hausdorff dimension for one-sided $1$-dimensional uniform
irrational rotations**: for every irrational $\alpha \in \mathbb{R}$ and every $\tau > 0$,
$\dim_{\mathrm{H}} \mathcal{U}_\tau[\alpha] \le \frac{1 / \tau + 1}{w(\alpha) + 1}$. -/
theorem dimH_uniformInhomApproxSet_le {α τ : ℝ} (hα : Irrational α) (hτ : 0 < τ) :
    dimH (uniformInhomApproxSet α τ) ≤
      ENNReal.ofReal (1 / τ + 1) / (simultaneousExponent ![α] + 1) :=
  (dimH_mono (uniformInhomApproxSet_subset_twoSided α τ)).trans
    (dimH_twoSidedUniformInhomApproxSet_le hα hτ)

/-- Critical $\tau = 1$ specialization:
$\dim_{\mathrm{H}} \mathcal{U}_1^{\pm}[\alpha] \le \frac{2}{w(\alpha) + 1}$ for irrational
$\alpha$. -/
theorem dimH_twoSidedUniformInhomApproxSet_one_le {α : ℝ} (hα : Irrational α) :
    dimH (twoSidedUniformInhomApproxSet α 1) ≤
      (2 : ℝ≥0∞) / (simultaneousExponent ![α] + 1) := by
  have h2 : ENNReal.ofReal (1 / (1 : ℝ) + 1) = 2 := by norm_num
  simpa only [h2] using dimH_twoSidedUniformInhomApproxSet_le hα zero_lt_one

/-- Critical $\tau = 1$ specialization:
$\dim_{\mathrm{H}} \mathcal{U}_1[\alpha] \le \frac{2}{w(\alpha) + 1}$ for irrational $\alpha$. -/
theorem dimH_uniformInhomApproxSet_one_le {α : ℝ} (hα : Irrational α) :
    dimH (uniformInhomApproxSet α 1) ≤
      (2 : ℝ≥0∞) / (simultaneousExponent ![α] + 1) := by
  have h2 : ENNReal.ofReal (1 / (1 : ℝ) + 1) = 2 := by norm_num
  simpa only [h2] using dimH_uniformInhomApproxSet_le hα zero_lt_one


/-! ### Kim–Liao Convergent-Denominator Subsequences under standard Lean axioms -/

/-- Set $\{q_j(\alpha) : j \ge 1,\ q_j(\alpha)\,\langle q_j(\alpha)\alpha \rangle^\tau < 1\}$ of
subcritical Kim–Liao convergent denominators for $1 / w(\alpha) < \tau < 1$. -/
def kimLiaoSubseqSetSub (α τ : ℝ) : Set ℕ :=
  {n : ℕ | (∃ j : ℕ, 1 ≤ j ∧ n = (α.convergent j).den) ∧
    (n : ℝ) * Real.distInt ((n : ℝ) * α) ^ τ < 1}

theorem kimLiaoSubseqSetSub_def (α τ : ℝ) :
    kimLiaoSubseqSetSub α τ =
      {n : ℕ | (∃ j : ℕ, 1 ≤ j ∧ n = (α.convergent j).den) ∧
        (n : ℝ) * Real.distInt ((n : ℝ) * α) ^ τ < 1} := by rfl

@[simp, grind =]
theorem mem_kimLiaoSubseqSetSub {α τ : ℝ} {n : ℕ} :
    n ∈ kimLiaoSubseqSetSub α τ ↔
      (∃ j : ℕ, 1 ≤ j ∧ n = (α.convergent j).den) ∧
        (n : ℝ) * Real.distInt ((n : ℝ) * α) ^ τ < 1 := by rfl

/-- Set $\{q_j(\alpha) : j \ge 1,\ q_j(\alpha)^\tau \langle q_j(\alpha)\alpha \rangle < 2\}$ of
supercritical Kim–Liao convergent denominators for $1 < \tau < w(\alpha)$. -/
def kimLiaoSubseqSetSup (α τ : ℝ) : Set ℕ :=
  {n : ℕ | (∃ j : ℕ, 1 ≤ j ∧ n = (α.convergent j).den) ∧
    (n : ℝ) ^ τ * Real.distInt ((n : ℝ) * α) < 2}

theorem kimLiaoSubseqSetSup_def (α τ : ℝ) :
    kimLiaoSubseqSetSup α τ =
      {n : ℕ | (∃ j : ℕ, 1 ≤ j ∧ n = (α.convergent j).den) ∧
        (n : ℝ) ^ τ * Real.distInt ((n : ℝ) * α) < 2} := by rfl

@[simp, grind =]
theorem mem_kimLiaoSubseqSetSup {α τ : ℝ} {n : ℕ} :
    n ∈ kimLiaoSubseqSetSup α τ ↔
      (∃ j : ℕ, 1 ≤ j ∧ n = (α.convergent j).den) ∧
        (n : ℝ) ^ τ * Real.distInt ((n : ℝ) * α) < 2 := by rfl

/-- Strictly increasing enumeration $(n_k)_{k \ge 0}$ of
`DiophantineApproximation.kimLiaoSubseqSetSub α τ`. -/
noncomputable def kimLiaoSubseqSub (α τ : ℝ) (k : ℕ) : ℕ :=
  Nat.nth (· ∈ kimLiaoSubseqSetSub α τ) k

theorem kimLiaoSubseqSub_def (α τ : ℝ) (k : ℕ) :
    kimLiaoSubseqSub α τ k = Nat.nth (· ∈ kimLiaoSubseqSetSub α τ) k := by rfl

/-- Strictly increasing enumeration $(n_k)_{k \ge 0}$ of
`DiophantineApproximation.kimLiaoSubseqSetSup α τ`. -/
noncomputable def kimLiaoSubseqSup (α τ : ℝ) (k : ℕ) : ℕ :=
  Nat.nth (· ∈ kimLiaoSubseqSetSup α τ) k

theorem kimLiaoSubseqSup_def (α τ : ℝ) (k : ℕ) :
    kimLiaoSubseqSup α τ k = Nat.nth (· ∈ kimLiaoSubseqSetSup α τ) k := by rfl

private lemma exists_gt_convergent_den_distInt_lt {α u : ℝ} (hα : Irrational α)
    (huw : ENNReal.ofReal u < simultaneousExponent ![α]) (N : ℕ) :
    ∃ j : ℕ, 1 ≤ j ∧ N < (α.convergent j).den ∧
      Real.distInt (((α.convergent j).den : ℝ) * α) < ((α.convergent j).den : ℝ) ^ (-u) := by
  set L := Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal
    (Real.log (α.convergent (j + 1)).den / Real.log (α.convergent j).den)) Filter.atTop
  have h1w : 1 + simultaneousExponent ![α] = 1 + L := by
    rw [add_comm, hα.simultaneousExponent_add_one, irrationalityExponent_eq_one_add_limsup hα]
  have h1u : 1 + ENNReal.ofReal u < 1 + L :=
    h1w ▸ (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mpr huw
  have huL : ENNReal.ofReal u < L := (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp h1u
  have hfreq : ∃ᶠ j : ℕ in Filter.atTop,
      u < Real.log (α.convergent (j + 1)).den / Real.log (α.convergent j).den :=
    (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) huL).mono fun _ hj ↦
      (ENNReal.ofReal_lt_ofReal_iff'.mp hj).1
  have hev : ∀ᶠ j : ℕ in Filter.atTop, 1 ≤ j ∧ max N 2 < (α.convergent j).den :=
    (Filter.eventually_ge_atTop 1).and
      ((Real.tendsto_den_convergent hα).eventually_gt_atTop (max N 2))
  obtain ⟨j, hlog_div, hj1, hj_gt⟩ := (hfreq.and_eventually hev).exists
  set q : ℕ := (α.convergent j).den
  set q' : ℕ := (α.convergent (j + 1)).den
  have hq_gt2 : 2 < q := (le_max_right N 2).trans_lt hj_gt
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq_gt1
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (α.convergent (j + 1)).pos
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hqu : (q : ℝ) ^ u < (q' : ℝ) := by
    rw [lt_div_iff₀ hlog_pos] at hlog_div
    rw [← Real.exp_log hq'_pos, Real.rpow_def_of_pos hq_pos, mul_comm]
    exact Real.exp_lt_exp.mpr hlog_div
  let p : ℤ := (α.convergent j).num
  have hconv : |(q : ℝ) * α - (p : ℝ)| = (q : ℝ) * |α - (α.convergent j : ℝ)| := by
    calc |(q : ℝ) * α - (p : ℝ)|
        = |(q : ℝ) * (α - (α.convergent j : ℝ))| := by
            rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hq_pos.ne']
      _ = (q : ℝ) * |α - (α.convergent j : ℝ)| := by rw [abs_mul, abs_of_pos hq_pos]
  have habs_le : |(q : ℝ) * α - (p : ℝ)| ≤ 1 / (q' : ℝ) := by
    rw [hconv]
    calc (q : ℝ) * |α - (α.convergent j : ℝ)|
        ≤ (q : ℝ) * (1 / ((q : ℝ) * (q' : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.abs_sub_convergent_le α j) hq_pos.le
      _ = 1 / (q' : ℝ) := by field_simp [hq_pos.ne']
  refine ⟨j, hj1, (le_max_left N 2).trans_lt hj_gt, ?_⟩
  calc Real.distInt ((q : ℝ) * α)
      ≤ |(q : ℝ) * α - (p : ℝ)| := Real.distInt_le_abs_sub_int _ p
    _ ≤ 1 / (q' : ℝ) := habs_le
    _ < 1 / (q : ℝ) ^ u := one_div_lt_one_div_of_lt (by positivity) hqu
    _ = (q : ℝ) ^ (-u) := by rw [one_div, Real.rpow_neg hq_pos.le]

/-- **Infinitude of the subcritical Kim–Liao convergent set** (under standard Lean axioms):
if $\alpha$ is irrational, $\tau > 0$, and $1 / \tau < w(\alpha)$, then
`DiophantineApproximation.kimLiaoSubseqSetSub α τ` is infinite. -/
theorem infinite_kimLiaoSubseqSetSub {α τ : ℝ} (hα : Irrational α) (hτ0 : 0 < τ)
    (hτw : (ENNReal.ofReal τ)⁻¹ < simultaneousExponent ![α]) :
    (kimLiaoSubseqSetSub α τ).Infinite := by
  have huw : ENNReal.ofReal τ⁻¹ < simultaneousExponent ![α] := by
    rwa [ENNReal.ofReal_inv_of_pos hτ0]
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  obtain ⟨j, hj1, hjN, hdist⟩ := exists_gt_convergent_den_distInt_lt hα huw N
  set q : ℕ := (α.convergent j).den
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (α.convergent j).pos
  refine ⟨q, ⟨⟨j, hj1, rfl⟩, ?_⟩, hjN⟩
  have hrpow : Real.distInt ((q : ℝ) * α) ^ τ < (q : ℝ)⁻¹ := by
    calc Real.distInt ((q : ℝ) * α) ^ τ
        < ((q : ℝ) ^ (-τ⁻¹)) ^ τ := Real.rpow_lt_rpow (Real.distInt_nonneg _) hdist hτ0
      _ = (q : ℝ) ^ (-1 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le, neg_mul, inv_mul_cancel₀ hτ0.ne']
      _ = (q : ℝ)⁻¹ := Real.rpow_neg_one (q : ℝ)
  calc (q : ℝ) * Real.distInt ((q : ℝ) * α) ^ τ
      < (q : ℝ) * (q : ℝ)⁻¹ := mul_lt_mul_of_pos_left hrpow hq_pos
    _ = 1 := mul_inv_cancel₀ hq_pos.ne'

/-- **Infinitude of the supercritical Kim–Liao convergent set** (under standard Lean axioms):
if $\alpha$ is irrational and $\tau < w(\alpha)$ in `ℝ≥0∞`, then
`DiophantineApproximation.kimLiaoSubseqSetSup α τ` is infinite. -/
theorem infinite_kimLiaoSubseqSetSup {α τ : ℝ} (hα : Irrational α)
    (hτw : ENNReal.ofReal τ < simultaneousExponent ![α]) :
    (kimLiaoSubseqSetSup α τ).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  obtain ⟨j, hj1, hjN, hdist⟩ := exists_gt_convergent_den_distInt_lt hα hτw N
  set q : ℕ := (α.convergent j).den
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (α.convergent j).pos
  refine ⟨q, ⟨⟨j, hj1, rfl⟩, ?_⟩, hjN⟩
  calc (q : ℝ) ^ τ * Real.distInt ((q : ℝ) * α)
      < (q : ℝ) ^ τ * (q : ℝ) ^ (-τ) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = 1 := by rw [Real.rpow_neg hq_pos.le, mul_inv_cancel₀ (by positivity)]
    _ < 2 := one_lt_two

/-- Strict monotonicity of `DiophantineApproximation.kimLiaoSubseqSub` when
$1 / \tau < w(\alpha)$. -/
theorem strictMono_kimLiaoSubseqSub {α τ : ℝ} (hα : Irrational α) (hτ0 : 0 < τ)
    (hτw : (ENNReal.ofReal τ)⁻¹ < simultaneousExponent ![α]) :
    StrictMono (kimLiaoSubseqSub α τ) :=
  Nat.nth_strictMono (infinite_kimLiaoSubseqSetSub hα hτ0 hτw)

/-- Membership of `DiophantineApproximation.kimLiaoSubseqSub α τ k` in
`DiophantineApproximation.kimLiaoSubseqSetSub α τ`. -/
theorem kimLiaoSubseqSub_mem {α τ : ℝ} (hα : Irrational α) (hτ0 : 0 < τ)
    (hτw : (ENNReal.ofReal τ)⁻¹ < simultaneousExponent ![α]) (k : ℕ) :
    kimLiaoSubseqSub α τ k ∈ kimLiaoSubseqSetSub α τ :=
  Nat.nth_mem_of_infinite (infinite_kimLiaoSubseqSetSub hα hτ0 hτw) k

/-- Strict monotonicity of `DiophantineApproximation.kimLiaoSubseqSup` when
$\tau < w(\alpha)$ in `ℝ≥0∞`. -/
theorem strictMono_kimLiaoSubseqSup {α τ : ℝ} (hα : Irrational α)
    (hτw : ENNReal.ofReal τ < simultaneousExponent ![α]) :
    StrictMono (kimLiaoSubseqSup α τ) :=
  Nat.nth_strictMono (infinite_kimLiaoSubseqSetSup hα hτw)

/-- Membership of `DiophantineApproximation.kimLiaoSubseqSup α τ k` in
`DiophantineApproximation.kimLiaoSubseqSetSup α τ`. -/
theorem kimLiaoSubseqSup_mem {α τ : ℝ} (hα : Irrational α)
    (hτw : ENNReal.ofReal τ < simultaneousExponent ![α]) (k : ℕ) :
    kimLiaoSubseqSup α τ k ∈ kimLiaoSubseqSetSup α τ :=
  Nat.nth_mem_of_infinite (infinite_kimLiaoSubseqSetSup hα hτw) k


/-! ### Rational Sharpness and $\tau = 0$ Base Case -/

/-- **Rational sharpness witness for uniform inhomogeneous rotation sets**: at the rational
parameter $\alpha = 0$ and any $\tau > 0$, $\mathcal{U}_\tau[0] = \{0\}$. -/
theorem uniformInhomApproxSet_zero_eq {τ : ℝ} (hτ : 0 < τ) :
    uniformInhomApproxSet 0 τ = {0} := by
  ext γ
  simp only [mem_uniformInhomApproxSet, mem_singleton_iff, mul_zero, zero_sub, Real.distInt_neg]
  constructor
  · rintro ⟨hγ, hev⟩
    have hd0 : Real.distInt γ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (Real.distInt_nonneg γ)
      have htend : Tendsto (fun Q : ℕ ↦ (Q : ℝ) ^ (-τ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hτ).comp tendsto_natCast_atTop_atTop
      obtain ⟨Q, ⟨_, _, _, hlt⟩, hQε⟩ := (hev.and (htend.eventually (gt_mem_nhds hε))).exists
      linarith
    obtain ⟨k, hk⟩ := Real.distInt_eq_zero_iff.mp hd0
    have h0 : (0 : ℝ) ≤ k := by linarith [hγ.1]
    have h1 : (k : ℝ) < 1 := by linarith [hγ.2]
    have hk0 : k = 0 := by
      have : (0 : ℤ) ≤ k := by exact_mod_cast h0
      have : k < 1 := by exact_mod_cast h1
      omega
    subst hk0; simpa using hk
  · rintro rfl
    refine ⟨⟨le_rfl, zero_lt_one⟩, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
    exact ⟨1, le_rfl, hQ, by rw [Real.distInt_zero]; exact Real.rpow_pos_of_pos hQpos (-τ)⟩

/-- At $\alpha = 0$ and any $\tau > 0$, $\dim_{\mathrm{H}} \mathcal{U}_\tau[0] = 0$,
demonstrating sharpness of the irrationality hypothesis in Kim–Liao's theorem. -/
theorem dimH_uniformInhomApproxSet_zero {τ : ℝ} (hτ : 0 < τ) :
    dimH (uniformInhomApproxSet 0 τ) = 0 := by
  rw [uniformInhomApproxSet_zero_eq hτ]; exact (Set.countable_singleton 0).dimH_zero

/-- **Base case at $\tau = 0$**: for every $\alpha \in \mathbb{R}$,
$\mathcal{U}_0[\alpha] = [0, 1)$, so $\dim_{\mathrm{H}} \mathcal{U}_0[\alpha] = 1$. -/
theorem uniformInhomApproxSet_tau_zero (α : ℝ) :
    uniformInhomApproxSet α 0 = Set.Ico (0 : ℝ) 1 := by
  ext γ
  simp only [mem_uniformInhomApproxSet, neg_zero, Real.rpow_zero, and_iff_left_iff_imp]
  intro _
  filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
  refine ⟨1, le_rfl, hQ, (Real.distInt_le_half _).trans_lt (by norm_num)⟩

end DiophantineApproximation
