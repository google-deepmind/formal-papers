module

public import PaperLib.NumberTheory.Discrepancy.PlanarSawtooth

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Explicit Planar $L^1$ Half-Space Discrepancy Bound ($d = 2$)

This module completes the unconditional proof under standard Lean axioms of the two-dimensional
($d = 2$) spherical $L^1$ half-space discrepancy estimate of W. W. L. Chen and G. Travaglini, "An
$L^1$ estimate for half-space discrepancy", *Acta Arithmetica* 146 (2011), no. 3, 203–214
(`doi:10.4064/aa146-3-1`), for the centered regular grid `centeredGrid 2 M` of
$N = (2M + 1)^2$ subcube centers inside `centeredCube 2` ($[-1, 1]^2$):

1. **Non-singular geometric-sum majorant on slopes (`planarGeomMajorant`,
   `integral_planarGeomMajorant_le`)**: for $L > 0$, frequency $m \in \mathbb{N}$, and slope
   $\alpha \in \mathbb{R}$, the continuous function
   $$G_L(m, \alpha) = \frac{L}{1 + L\,|m\alpha - \mathrm{round}(m\alpha)|}$$
   majorizes exponential sums $\sum_{k=a}^b e^{2\pi i m (x_0 - \alpha k)}$ over intervals of
   length at most $L$ up to a factor of $2$, and satisfies
   $\int_0^1 G_L(m, \alpha)\,d\alpha = 2 \log(1 + L / 2)$ for every $m \ge 1$.
2. **Sawtooth sum bound and octant majorization**: combining the universal double-box sandwich and
   Fourier decay weights from `PlanarSawtooth.lean` with `planarGeomMajorant` bounds
   `planarAngleDiscrepancy M t φ` across $\varphi \in (0, \pi / 4)$ by an integrable series in
   $\alpha = \tan \varphi \in (0, 1)$.
3. **Explicit uniform $L^1(\mathbb{S}^1)$ discrepancy bounds
   (`integral_abs_halfSpaceDiscrepancy_two_le_mul_one_add_log_sq`,
   `integral_abs_halfSpaceDiscrepancy_two_le`, `exists_halfSpaceDiscrepancy_two_bound`)**: for
   every $M \in \mathbb{N}$ and $t \in \mathbb{R}$,
   $$\int_{\mathbb{S}^1} |D_{2, M}(\theta, t)|\,d\sigma_2(\theta)
     \le 8\,(1 + \log(2M + 1))^2,$$
   and hence for every $M \ge 1$ and $t \in \mathbb{R}$, with $N = (2M + 1)^2$,
   $$\int_{\mathbb{S}^1} |D_{2, M}(\theta, t)|\,d\sigma_2(\theta)
     \le 8\,(\log N)^2.$$

## Main declarations

- `NumberTheory.Discrepancy.planarGeomMajorant`,
  `NumberTheory.Discrepancy.continuous_planarGeomMajorant`,
  `NumberTheory.Discrepancy.integral_planarGeomMajorant_le`
- `NumberTheory.Discrepancy.integral_abs_halfSpaceDiscrepancy_two_le_mul_one_add_log_sq`
- `NumberTheory.Discrepancy.integral_abs_halfSpaceDiscrepancy_two_le`
- `NumberTheory.Discrepancy.exists_halfSpaceDiscrepancy_two_bound`
- `NumberTheory.Discrepancy.sSup_integral_abs_halfSpaceDiscrepancy_two_le`

## References

* Jonathan Niles-Weed, Jacob Shkrob, *Nearly sharp comparison results for sliced and max-sliced
  Wasserstein distances*, arXiv:2608.13374 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Real Complex
open scoped BigOperators ENNReal InnerProductSpace Interval

namespace NumberTheory.Discrepancy

/-! ### 1. Non-Singular Geometric-Sum Majorant and Slope Integral -/

/-- Continuous non-singular majorant on slopes $\alpha \in \mathbb{R}$ for exponential sums over
at most $L$ consecutive integers:
$G_L(m, \alpha) = \frac{L}{1 + L\,|m\alpha - \mathrm{round}(m\alpha)|}$. -/
def planarGeomMajorant (L : ℝ) (m : ℕ) (α : ℝ) : ℝ :=
  L / (1 + L * |(m : ℝ) * α - (round ((m : ℝ) * α) : ℝ)|)

/-- Definitional equation for `planarGeomMajorant`. -/
theorem planarGeomMajorant_def (L : ℝ) (m : ℕ) (α : ℝ) :
    planarGeomMajorant L m α = L / (1 + L * |(m : ℝ) * α - (round ((m : ℝ) * α) : ℝ)|) := by
  rw [planarGeomMajorant]

private lemma dist_int_eq_abs_sub_round (y : ℝ) :
    |y - (round y : ℝ)| = min (Int.fract y) (1 - Int.fract y) := abs_sub_round_eq_min y

private lemma abs_sub_round_le (y : ℝ) (n : ℤ) :
    |y - (round y : ℝ)| ≤ |y - (n : ℝ)| := round_le y n

private lemma continuous_abs_sub_round : Continuous fun y : ℝ ↦ |y - (round y : ℝ)| := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by
    linarith [abs_sub_round_le y (round x), abs_sub_le y x (round x : ℝ), abs_sub_comm x y],
    by linarith [abs_sub_round_le x (round y), abs_sub_le x y (round y : ℝ)]⟩

/-- Continuity of `α ↦ planarGeomMajorant L m α` when $L \ge 0$. -/
theorem continuous_planarGeomMajorant {L : ℝ} (hL : 0 ≤ L) (m : ℕ) :
    Continuous (planarGeomMajorant L m) := by
  rw [show planarGeomMajorant L m =
    fun α ↦ L / (1 + L * |(m : ℝ) * α - (round ((m : ℝ) * α) : ℝ)|) from
    funext (planarGeomMajorant_def L m)]
  refine continuous_const.div ?_ fun α ↦
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hL (abs_nonneg _))).ne'
  exact continuous_const.add
    (continuous_const.mul (continuous_abs_sub_round.comp (continuous_const.mul continuous_id)))

/-- Nonnegativity of `planarGeomMajorant L m α` for $L \ge 0$. -/
theorem planarGeomMajorant_nonneg {L : ℝ} (hL : 0 ≤ L) (m : ℕ) (α : ℝ) :
    0 ≤ planarGeomMajorant L m α := by
  rw [planarGeomMajorant_def]
  exact div_nonneg hL (add_nonneg zero_le_one (mul_nonneg hL (abs_nonneg _)))

/-- Pointwise upper bound `planarGeomMajorant L m α ≤ L` for $L \ge 0$. -/
theorem planarGeomMajorant_le {L : ℝ} (hL : 0 ≤ L) (m : ℕ) (α : ℝ) :
    planarGeomMajorant L m α ≤ L := by
  rw [planarGeomMajorant_def]
  exact div_le_self hL (le_add_of_nonneg_right (mul_nonneg hL (abs_nonneg _)))

private lemma fourier_coe_add_aux (m : ℤ) (x y : ℝ) :
    AddCircle.fourier m (((x + y : ℝ)) : UnitAddCircle) =
      AddCircle.fourier m (x : UnitAddCircle) * AddCircle.fourier m (y : UnitAddCircle) := by
  simp only [AddCircle.fourier_coe_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma abs_sin_pi_ge_two_dist_round (y : ℝ) :
    2 * |y - (round y : ℝ)| ≤ |Real.sin (π * y)| := by
  let q : ℤ := round y
  set d : ℝ := y - (q : ℝ)
  have hd_le : |d| ≤ 1 / 2 := abs_sub_round y
  have hsin_eq : |Real.sin (π * y)| = |Real.sin (π * d)| := by
    have hy : π * y = π * d + (q : ℝ) * π := by dsimp [d]; ring
    rw [hy, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow]
    ring
  have hpi_d : |π * d| ≤ π := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc π * |d| ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left hd_le Real.pi_pos.le
      _ ≤ π := by linarith [Real.pi_pos]
  rw [hsin_eq, Real.abs_sin_eq_sin_abs_of_abs_le_pi hpi_d, abs_mul, abs_of_pos Real.pi_pos]
  have hpos : 0 ≤ π * |d| := mul_nonneg Real.pi_pos.le (abs_nonneg d)
  have hhi : π * |d| ≤ π / 2 := by
    calc π * |d| ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left hd_le Real.pi_pos.le
      _ = π / 2 := by ring
  have hj := Real.mul_le_sin hpos hhi
  have h2 : 2 / π * (π * |d|) = 2 * |d| := by field_simp [Real.pi_ne_zero]
  linarith

private lemma norm_sum_fourier_Icc_le_two_mul_planarGeomMajorant {L : ℝ} (hL : 0 < L)
    {a b : ℤ} (hcard : ((Finset.Icc a b).card : ℝ) ≤ L)
    (m : ℤ) (x0 α : ℝ) :
    ‖∑ k ∈ Finset.Icc a b, AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)‖ ≤
      2 * planarGeomMajorant L m.natAbs α := by
  have htriv : ‖∑ k ∈ Finset.Icc a b,
      AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)‖ ≤ L := by
    calc ‖∑ k ∈ Finset.Icc a b, AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)‖
        ≤ ∑ k ∈ Finset.Icc a b,
            ‖AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)‖ := norm_sum_le _ _
      _ = ((Finset.Icc a b).card : ℝ) := by
          have hn : ∀ k : ℤ,
              ‖AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)‖ = 1 :=
            fun _ ↦ Circle.norm_coe _
          simp only [hn, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ L := hcard
  have hmaj_eq : |(m : ℝ) * α - (round ((m : ℝ) * α) : ℝ)| =
      |((m.natAbs : ℝ) * α) - (round ((m.natAbs : ℝ) * α) : ℝ)| := by
    rcases Int.natAbs_eq m with hm_pos | hm_neg
    · conv_lhs => rw [hm_pos, Int.cast_natCast]
    · conv_lhs => rw [hm_neg, Int.cast_neg, Int.cast_natCast]
      set u : ℝ := (m.natAbs : ℝ) * α
      have hneg_u : -(m.natAbs : ℝ) * α = -u := by dsimp [u]; ring
      rw [hneg_u]
      refine le_antisymm ?_ ?_
      · calc |-u - (round (-u) : ℝ)|
            ≤ |-u - (-(round u) : ℤ)| := abs_sub_round_le (-u) (-(round u))
          _ = |u - (round u : ℝ)| := by
              push_cast
              rw [show -u - -(round u : ℝ) = -(u - (round u : ℝ)) by ring, abs_neg]
      · calc |u - (round u : ℝ)|
            ≤ |u - (-(round (-u)) : ℤ)| := abs_sub_round_le u (-(round (-u)))
          _ = |-u - (round (-u) : ℝ)| := by
              push_cast
              rw [show u - -(round (-u) : ℝ) = -(-u - (round (-u) : ℝ)) by ring, abs_neg]
  set δ_m : ℝ := |((m.natAbs : ℝ) * α) - (round ((m.natAbs : ℝ) * α) : ℝ)|
  rw [planarGeomMajorant_def]
  change _ ≤ 2 * (L / (1 + L * δ_m))
  by_cases hsmall : L * δ_m ≤ 1
  · calc ‖∑ k ∈ Finset.Icc a b, AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)‖
        ≤ L := htriv
      _ ≤ 2 * (L / (1 + L * δ_m)) := by
          have hden_pos : 0 < 1 + L * δ_m := by positivity
          rw [mul_div_assoc', le_div_iff₀ hden_pos]
          nlinarith
  · have hbig : 1 < L * δ_m := lt_of_not_ge hsmall
    have hδ_pos : 0 < δ_m := by nlinarith
    rcases lt_or_ge b a with hba | hab
    · rw [Finset.Icc_eq_empty_of_lt hba, Finset.sum_empty, norm_zero]
      positivity
    · set N : ℕ := (b - a).toNat + 1
      have hbij : ∑ k ∈ Finset.Icc a b,
          AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle) =
          ∑ j ∈ Finset.range N,
            AddCircle.fourier m (((x0 - α * (a : ℝ) : ℝ)) : UnitAddCircle) *
              (AddCircle.fourier m (((-α : ℝ)) : UnitAddCircle)) ^ j := by
        symm
        refine Finset.sum_bij (fun j _ ↦ a + (j : ℤ))
          (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            exact ⟨(k - a).toNat, by rw [Finset.mem_range]; omega, by omega⟩)
          fun j _ ↦ ?_
        have hexp_pow : ∀ n : ℕ, (AddCircle.fourier m (((-α : ℝ)) : UnitAddCircle)) ^ n =
            AddCircle.fourier m (((-(α * (n : ℝ)) : ℝ)) : UnitAddCircle) := by
          intro n
          induction n with
          | zero =>
            rw [pow_zero, Nat.cast_zero, mul_zero, neg_zero]
            exact (AddCircle.fourier_eval_zero m).symm
          | succ n ih =>
            rw [pow_succ, ih, ← fourier_coe_add_aux]
            congr 1; push_cast; ring_nf
        rw [hexp_pow j, ← fourier_coe_add_aux]
        congr 1; push_cast; ring_nf
      rw [hbij, ← Finset.mul_sum, norm_mul]
      have hfn1 : ‖AddCircle.fourier m (((x0 - α * (a : ℝ) : ℝ)) : UnitAddCircle)‖ = 1 :=
        Circle.norm_coe _
      rw [hfn1, one_mul]
      set r : ℂ := AddCircle.fourier m (((-α : ℝ)) : UnitAddCircle)
      have hr_norm_sub : ‖r - 1‖ ≥ 4 * δ_m := by
        have hr_eq : r = Complex.exp (I * ((-2 * π * ((m : ℝ) * α) : ℝ) : ℂ)) := by
          change AddCircle.fourier m (((-α : ℝ)) : UnitAddCircle) = _
          rw [AddCircle.fourier_coe_apply]
          congr 1; push_cast; ring
        rw [hr_eq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos two_pos]
        have harg : -2 * π * ((m : ℝ) * α) / 2 = -(π * ((m : ℝ) * α)) := by ring
        rw [harg, Real.sin_neg, abs_neg]
        have hj := abs_sin_pi_ge_two_dist_round ((m : ℝ) * α)
        rw [hmaj_eq] at hj
        change 2 * δ_m ≤ |Real.sin (π * ((m : ℝ) * α))| at hj
        linarith
      have hr_ne_one : r ≠ 1 := fun h1 ↦ by
        rw [h1, sub_self, norm_zero] at hr_norm_sub; linarith
      rw [geom_sum_eq hr_ne_one N, norm_div]
      have hnum : ‖r ^ N - 1‖ ≤ 2 := by
        calc ‖r ^ N - 1‖ ≤ ‖r ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              have hr1 : ‖r‖ = 1 := Circle.norm_coe _
              rw [norm_pow, hr1, one_pow, norm_one]
          _ = 2 := one_add_one_eq_two
      calc ‖r ^ N - 1‖ / ‖r - 1‖
          ≤ 2 / (4 * δ_m) := div_le_div₀ zero_le_two hnum (by positivity) hr_norm_sub
        _ = 1 / (2 * δ_m) := by ring
        _ ≤ L / (1 + L * δ_m) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        _ ≤ 2 * (L / (1 + L * δ_m)) := by linarith [show 0 ≤ L / (1 + L * δ_m) by positivity]

private lemma integral_planarGeomMajorant_one {L : ℝ} (hL : 0 < L) :
    ∫ u in (0 : ℝ)..1, planarGeomMajorant L 1 u = 2 * Real.log (1 + L / 2) := by
  have hcont : Continuous (planarGeomMajorant L 1) := continuous_planarGeomMajorant hL.le 1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hleft : ∫ u in (0 : ℝ)..(1 / 2), planarGeomMajorant L 1 u = Real.log (1 + L / 2) := by
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2),
        planarGeomMajorant L 1 u = L / (1 + L * u) := fun u hu ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [planarGeomMajorant_def, Nat.cast_one, one_mul, dist_int_eq_abs_sub_round]
      rcases hu.2.eq_or_lt with rfl | hlt
      · norm_num [Int.fract]
      · have hfl : Int.floor u = 0 :=
          Int.floor_eq_iff.mpr ⟨by simpa using hu.1, by norm_num; linarith⟩
        rw [show Int.fract u = u by simp [Int.fract, hfl], min_eq_left (by linarith)]
    have hant : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun u : ℝ ↦ Real.log (1 + L * u)) (L / (1 + L * u)) u := fun u hu ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have hpos : 0 < 1 + L * u := by nlinarith [hu.1]
      have hd : HasDerivAt (fun u : ℝ ↦ 1 + L * u) (0 + L * 1) u :=
        (hasDerivAt_const u 1).add ((hasDerivAt_id u).const_mul L)
      convert hd.log hpos.ne' using 1; ring
    have hcont_l : ContinuousOn (fun u : ℝ ↦ L / (1 + L * u)) (Set.uIcc (0 : ℝ) (1 / 2)) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun u hu ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hu
          exact (by nlinarith [hu.1] : 0 < 1 + L * u).ne'
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hant hcont_l.intervalIntegrable]
    simp [Real.log_one]; ring_nf
  have hright : ∫ u in (1 / 2 : ℝ)..1, planarGeomMajorant L 1 u = Real.log (1 + L / 2) := by
    have hsub := intervalIntegral.integral_comp_sub_left (planarGeomMajorant L 1) (1 : ℝ)
      (a := (1 / 2 : ℝ)) (b := 1)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, sub_self] at hsub
    have hsym : ∀ u : ℝ, planarGeomMajorant L 1 (1 - u) = planarGeomMajorant L 1 u := fun u ↦ by
      simp only [planarGeomMajorant_def, Nat.cast_one, one_mul]; congr 3
      refine le_antisymm ?_ ?_
      · calc |1 - u - (round (1 - u) : ℝ)|
            ≤ |1 - u - ((1 - round u : ℤ) : ℝ)| := abs_sub_round_le (1 - u) (1 - round u)
          _ = |u - (round u : ℝ)| := by
              push_cast
              rw [show 1 - u - (1 - (round u : ℝ)) = -(u - (round u : ℝ)) by ring, abs_neg]
      · calc |u - (round u : ℝ)|
            ≤ |u - ((1 - round (1 - u) : ℤ) : ℝ)| := abs_sub_round_le u (1 - round (1 - u))
          _ = |1 - u - (round (1 - u) : ℝ)| := by
              push_cast
              rw [show u - (1 - (round (1 - u) : ℝ)) = -(1 - u - (round (1 - u) : ℝ)) by ring,
                abs_neg]
    simp_rw [hsym] at hsub; linarith
  rw [hleft, hright]; ring

/-- Exact logarithmic slope integral bound: for $L \ge 1$ and $m \ge 1$,
$$\int_0^1 G_L(m, \alpha)\,d\alpha \le 2 \log(1 + L / 2).$$ -/
theorem integral_planarGeomMajorant_le {L : ℝ} (hL : 1 ≤ L) {m : ℕ} (hm : 1 ≤ m) :
    ∫ α in (0 : ℝ)..1, planarGeomMajorant L m α ≤ 2 * Real.log (1 + L / 2) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  have heq : ∀ α : ℝ, planarGeomMajorant L m α = planarGeomMajorant L 1 ((m : ℝ) * α) :=
    fun α ↦ by simp [planarGeomMajorant_def]
  simp_rw [heq]
  have hsub := intervalIntegral.integral_comp_mul_left (planarGeomMajorant L 1)
    (a := (0 : ℝ)) (b := 1) hm_pos.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hper : Function.Periodic (planarGeomMajorant L 1) 1 := fun y ↦ by
    simp only [planarGeomMajorant_def, Nat.cast_one, one_mul]
    congr 3
    refine le_antisymm ?_ ?_
    · calc |y + 1 - (round (y + 1) : ℝ)|
          ≤ |y + 1 - ((round y + 1 : ℤ) : ℝ)| := abs_sub_round_le (y + 1) (round y + 1)
        _ = |y - (round y : ℝ)| := by
            push_cast
            rw [show y + 1 - ((round y : ℝ) + 1) = y - (round y : ℝ) by ring]
    · calc |y - (round y : ℝ)|
          ≤ |y - ((round (y + 1) - 1 : ℤ) : ℝ)| := abs_sub_round_le y (round (y + 1) - 1)
        _ = |y + 1 - (round (y + 1) : ℝ)| := by
            push_cast
            rw [show y - ((round (y + 1) : ℝ) - 1) = y + 1 - (round (y + 1) : ℝ) by ring]
  have hmul_int := hper.intervalIntegral_add_zsmul_eq (m : ℤ) 0
    fun t₁ t₂ ↦ (continuous_planarGeomMajorant hL_pos.le 1).intervalIntegrable t₁ t₂
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at hmul_int
  have hcancel : ∫ α in (0 : ℝ)..1, planarGeomMajorant L 1 ((m : ℝ) * α) =
      ∫ u in (0 : ℝ)..1, planarGeomMajorant L 1 u := by
    calc ∫ α in (0 : ℝ)..1, planarGeomMajorant L 1 ((m : ℝ) * α)
        = (m : ℝ)⁻¹ * ∫ u in (0 : ℝ)..(m : ℝ), planarGeomMajorant L 1 u := hsub
      _ = (m : ℝ)⁻¹ * ((m : ℝ) * ∫ u in (0 : ℝ)..1, planarGeomMajorant L 1 u) := by rw [hmul_int]
      _ = ∫ u in (0 : ℝ)..1, planarGeomMajorant L 1 u := inv_mul_cancel_left₀ hm_pos.ne' _
  rw [hcancel, integral_planarGeomMajorant_one hL_pos]

/-! ### 2. Sawtooth Arithmetic-Progression Bound and Octant Integration -/

private lemma filter_active_eq_Icc (M : ℕ) {α : ℝ} (hα : 0 < α) (y0 L : ℝ) :
    (Finset.Icc (-(M : ℤ)) M).filter (fun k : ℤ ↦ 0 ≤ y0 - α * (k : ℝ) ∧ y0 - α * (k : ℝ) < L) =
      Finset.Icc (max (-(M : ℤ)) (Int.floor ((y0 - L) / α) + 1))
        (min (M : ℤ) (Int.floor (y0 / α))) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff]
  have h1 : 0 ≤ y0 - α * (k : ℝ) ↔ k ≤ Int.floor (y0 / α) := by
    rw [sub_nonneg, ← le_div_iff₀' hα, Int.le_floor]
  have h2 : y0 - α * (k : ℝ) < L ↔ Int.floor ((y0 - L) / α) + 1 ≤ k := by
    have hlt : y0 - α * (k : ℝ) < L ↔ (y0 - L) / α < (k : ℝ) := by
      rw [div_lt_iff₀' hα]; constructor <;> intro h <;> linarith
    rw [hlt, ← Int.floor_lt]
    omega
  rw [h1, h2]
  tauto

private lemma abs_tsum_fourier_Icc_le_pnat {δ : ℝ} (hδ : 0 < δ)
    (hsum_fc : Summable (AddCircle.fourierCoeff (doubleBoxCircle hδ)))
    {a b : ℤ} {x0 α : ℝ} {B : ℕ → ℝ} (hB_sum : Summable (fun n : ℕ+ ↦ B n))
    (hterm : ∀ m : ℤ, m ≠ 0 →
      ‖AddCircle.fourierCoeff (doubleBoxCircle hδ) m *
        ∑ k ∈ Finset.Icc a b, AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)‖ ≤
          B m.natAbs)
    (hz : AddCircle.fourierCoeff (doubleBoxCircle hδ) 0 = 0) :
    |∑ k ∈ Finset.Icc a b, doubleBoxSawtooth δ (x0 - α * (k : ℝ))| ≤ 2 * ∑' n : ℕ+, B n := by
  have hpt (k : ℤ) : HasSum (fun m : ℤ ↦ AddCircle.fourierCoeff (doubleBoxCircle hδ) m *
      AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle))
      ((doubleBoxSawtooth δ (x0 - α * (k : ℝ)) : ℂ)) := by
    have hp := AddCircle.hasSum_fourier_series_apply_of_summable hsum_fc
      (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)
    simpa only [smul_eq_mul, doubleBoxCircle_coe] using hp
  have hsum_Icc : HasSum (fun m : ℤ ↦ ∑ k ∈ Finset.Icc a b,
      AddCircle.fourierCoeff (doubleBoxCircle hδ) m *
        AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle))
      (∑ k ∈ Finset.Icc a b, (doubleBoxSawtooth δ (x0 - α * (k : ℝ)) : ℂ)) := by
    classical
    refine Finset.Icc a b |>.induction_on (by simp) fun k s hk ih ↦ ?_
    simpa [Finset.sum_insert hk] using (hpt k).add ih
  have hnorm_eq : |∑ k ∈ Finset.Icc a b, doubleBoxSawtooth δ (x0 - α * (k : ℝ))| =
      ‖∑ k ∈ Finset.Icc a b, (doubleBoxSawtooth δ (x0 - α * (k : ℝ)) : ℂ)‖ := by
    rw [← ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, ← hsum_Icc.tsum_eq]
  let B_int : ℤ → ℝ := fun m ↦ if m = 0 then 0 else B m.natAbs
  have hB_even : B_int.Even := fun m ↦ by dsimp [B_int]; simp [neg_eq_zero, Int.natAbs_neg]
  have hB_int_sum : Summable B_int := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun n : ℕ ↦ B_int n) := by
      rw [← summable_nat_add_iff 1]
      refine (summable_pnat_iff_summable_succ.mp hB_sum).congr fun n ↦ ?_
      dsimp [B_int]
      have heq : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [heq, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Int.natAbs_natCast]
    exact ⟨hnat, hnat.congr fun n ↦ (hB_even n).symm⟩
  have hterm_all (m : ℤ) :
      ‖∑ k ∈ Finset.Icc a b, AddCircle.fourierCoeff (doubleBoxCircle hδ) m *
        AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)‖ ≤ B_int m := by
    rw [← Finset.mul_sum]
    dsimp [B_int]
    split_ifs with hm
    · subst hm; simp [hz]
    · exact hterm m hm
  have hts : Summable fun m : ℤ ↦
      ‖∑ k ∈ Finset.Icc a b, AddCircle.fourierCoeff (doubleBoxCircle hδ) m *
        AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)‖ :=
    hB_int_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_all
  have hsplit : ∑' m : ℤ, B_int m = 2 * ∑' n : ℕ+, B n := by
    have hs := tsum_int_eq_zero_add_two_mul_tsum_pnat hB_even hB_int_sum
    have h0 : B_int 0 = 0 := by simp [B_int]
    have hp : (∑' n : ℕ+, B_int n) = ∑' n : ℕ+, B n := tsum_congr fun n ↦ by
      dsimp [B_int]
      have hne : ((n : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr n.ne_zero
      simp only [hne, ↓reduceIte]
    rw [hs, h0, zero_add, two_nsmul, two_mul, hp]
  exact (norm_tsum_le_tsum_norm hts).trans
    ((Summable.tsum_le_tsum hterm_all hts hB_int_sum).trans_eq hsplit)

private lemma abs_sum_doubleBoxSawtooth_le {L : ℝ} (hL : 1 ≤ L)
    {a b : ℤ} (hcard : ((Finset.Icc a b).card : ℝ) ≤ L) (x0 α : ℝ) :
    |∑ k ∈ Finset.Icc a b, doubleBoxSawtooth (1 / (2 * L)) (x0 - α * (k : ℝ))| ≤
      2 * ∑' n : ℕ+, fourierDecayWeight L n * planarGeomMajorant L n α := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  set δ : ℝ := 1 / (2 * L)
  have hδ : 0 < δ := by positivity
  refine abs_tsum_fourier_Icc_le_pnat hδ (summable_fourierCoeff_doubleBoxCircle hδ)
    (B := fun n ↦ fourierDecayWeight L n * planarGeomMajorant L n α)
    (((summable_fourierDecayWeight L).mul_right L).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (fourierDecayWeight_nonneg L _)
        (planarGeomMajorant_nonneg hL_pos.le _ _))
      fun n ↦ mul_le_mul_of_nonneg_left (planarGeomMajorant_le hL_pos.le n α)
        (fourierDecayWeight_nonneg L _))
    (fun m hm ↦ ?_) (fourierCoeff_doubleBoxCircle_zero hδ)
  rw [norm_mul]
  have hfc := norm_fourierCoeff_doubleBoxCircle_le hδ hm
  have hgeom := norm_sum_fourier_Icc_le_two_mul_planarGeomMajorant hL_pos hcard m x0 α
  have habs_eq : |(m : ℝ)| = (m.natAbs : ℝ) := by
    have : |(m : ℝ)| = ((|m| : ℤ) : ℝ) := by rw [Int.cast_abs]
    rw [this, Int.abs_eq_natAbs, Int.cast_natCast]
  have hsq_eq : 1 / (4 * π ^ 2 * (m : ℝ) ^ 2 * δ ^ 2) =
      L ^ 2 / (π ^ 2 * (m.natAbs : ℝ) ^ 2) := by
    dsimp [δ]
    have hm2 : (m : ℝ) ^ 2 = (m.natAbs : ℝ) ^ 2 := by rw [← sq_abs, habs_eq]
    rw [hm2]
    field_simp [hL_pos.ne', Real.pi_ne_zero]
    norm_num
  have hfc' : 2 * ‖AddCircle.fourierCoeff (doubleBoxCircle hδ) m‖ ≤
      fourierDecayWeight L m.natAbs := by
    rw [fourierDecayWeight_def]
    calc 2 * ‖AddCircle.fourierCoeff (doubleBoxCircle hδ) m‖
        ≤ 2 * ((1 / (2 * π * |(m : ℝ)|)) *
            min 1 (1 / (4 * π ^ 2 * (m : ℝ) ^ 2 * δ ^ 2))) :=
          mul_le_mul_of_nonneg_left hfc zero_le_two
      _ = (1 / (π * (m.natAbs : ℝ))) * min 1 (L ^ 2 / (π ^ 2 * (m.natAbs : ℝ) ^ 2)) := by
          rw [habs_eq, hsq_eq]
          ring
  calc ‖AddCircle.fourierCoeff (doubleBoxCircle hδ) m‖ *
          ‖∑ k ∈ Finset.Icc a b, AddCircle.fourier m (((x0 - α * (k : ℝ) : ℝ)) : UnitAddCircle)‖
      ≤ ‖AddCircle.fourierCoeff (doubleBoxCircle hδ) m‖ *
          (2 * planarGeomMajorant L m.natAbs α) :=
        mul_le_mul_of_nonneg_left hgeom (norm_nonneg _)
    _ = (2 * ‖AddCircle.fourierCoeff (doubleBoxCircle hδ) m‖) *
          planarGeomMajorant L m.natAbs α := by ring
    _ ≤ fourierDecayWeight L m.natAbs * planarGeomMajorant L m.natAbs α :=
        mul_le_mul_of_nonneg_right hfc' (planarGeomMajorant_nonneg hL_pos.le _ _)

private lemma abs_sum_planarSawtooth_Icc_le {L : ℝ} (hL : 1 ≤ L)
    {a b : ℤ} (hcard : ((Finset.Icc a b).card : ℝ) ≤ L) (x0 α : ℝ) :
    |∑ k ∈ Finset.Icc a b, planarSawtooth (x0 - α * (k : ℝ))| ≤
      1 + 2 * ∑' n : ℕ+, fourierDecayWeight L n * planarGeomMajorant L n α := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  set δ : ℝ := 1 / (2 * L)
  have hδ : 0 < δ := by positivity
  have h2δ : 2 * δ = 1 / L := by dsimp [δ]; field_simp [hL_pos.ne']
  have h2δ_mul : ((Finset.Icc a b).card : ℝ) * (2 * δ) ≤ 1 := by
    rw [h2δ, mul_one_div]
    exact (div_le_one hL_pos).mpr hcard
  have hlo : -(1 + 2 * ∑' n : ℕ+, fourierDecayWeight L n * planarGeomMajorant L n α) ≤
      ∑ k ∈ Finset.Icc a b, planarSawtooth (x0 - α * (k : ℝ)) := by
    have hsum_ge : ∑ k ∈ Finset.Icc a b,
        (doubleBoxSawtooth δ ((x0 + 2 * δ) - α * (k : ℝ)) - 2 * δ) ≤
        ∑ k ∈ Finset.Icc a b, planarSawtooth (x0 - α * (k : ℝ)) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hs := (doubleBoxSawtooth_sandwich hδ (x0 - α * (k : ℝ))).1
        simpa [show x0 - α * (k : ℝ) + 2 * δ = (x0 + 2 * δ) - α * (k : ℝ) by ring] using hs
    have hsplit : ∑ k ∈ Finset.Icc a b,
        (doubleBoxSawtooth δ ((x0 + 2 * δ) - α * (k : ℝ)) - 2 * δ) =
        (∑ k ∈ Finset.Icc a b, doubleBoxSawtooth δ ((x0 + 2 * δ) - α * (k : ℝ))) -
          ((Finset.Icc a b).card : ℝ) * (2 * δ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have habs := abs_sum_doubleBoxSawtooth_le hL hcard (x0 + 2 * δ) α
    linarith [neg_abs_le (∑ k ∈ Finset.Icc a b,
      doubleBoxSawtooth δ ((x0 + 2 * δ) - α * (k : ℝ)))]
  have hhi : ∑ k ∈ Finset.Icc a b, planarSawtooth (x0 - α * (k : ℝ)) ≤
      1 + 2 * ∑' n : ℕ+, fourierDecayWeight L n * planarGeomMajorant L n α := by
    have hsum_le : ∑ k ∈ Finset.Icc a b, planarSawtooth (x0 - α * (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc a b,
          (doubleBoxSawtooth δ ((x0 - 2 * δ) - α * (k : ℝ)) + 2 * δ) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hs := (doubleBoxSawtooth_sandwich hδ (x0 - α * (k : ℝ))).2
        simpa [show x0 - α * (k : ℝ) - 2 * δ = (x0 - 2 * δ) - α * (k : ℝ) by ring] using hs
    have hsplit : ∑ k ∈ Finset.Icc a b,
        (doubleBoxSawtooth δ ((x0 - 2 * δ) - α * (k : ℝ)) + 2 * δ) =
        (∑ k ∈ Finset.Icc a b, doubleBoxSawtooth δ ((x0 - 2 * δ) - α * (k : ℝ))) +
          ((Finset.Icc a b).card : ℝ) * (2 * δ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have habs := abs_sum_doubleBoxSawtooth_le hL hcard (x0 - 2 * δ) α
    linarith [le_abs_self (∑ k ∈ Finset.Icc a b,
      doubleBoxSawtooth δ ((x0 - 2 * δ) - α * (k : ℝ)))]
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma planarAngleDiscrepancy_le_of_mem_Ioo (M : ℕ) (t : ℝ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo 0 (π / 4)) :
    planarAngleDiscrepancy M t φ ≤
      2 + 2 * ∑' n : ℕ+, fourierDecayWeight (2 * (M : ℝ) + 1) n *
        planarGeomMajorant (2 * (M : ℝ) + 1) n (Real.tan φ) := by
  set L_nat : ℕ := 2 * M + 1
  set L : ℝ := 2 * (M : ℝ) + 1
  have hL_cast : (L_nat : ℝ) = L := by dsimp [L_nat, L]; push_cast; ring
  have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hL_nat_ge1 : 1 ≤ L_nat := by omega
  have hφ_Ioo : φ ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ_Ioo
  have htan_pos : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ_Ioo.2
  have htan_lt1 : Real.tan φ < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan hφ_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hφ.2
  set y0 : ℝ := t * L / (2 * Real.cos φ) + L / 2
  have hcnt := card_filter_centeredGrid_two_eq_sum_clampedRamp M hcos_pos t
  have hvol := scaled_volume_halfSpaceCube_two_eq_integral_clampedRamp M hcos_pos t
  have hy0_eq : t / (2 / L * Real.cos φ) + (M : ℝ) + 1 = y0 + 1 / 2 := by
    dsimp [y0, L]; field_simp [hcos_pos.ne']; ring
  have hy0_eq2 : t / (2 / L * Real.cos φ) + L / 2 = y0 := by
    dsimp [y0, L]; field_simp [hcos_pos.ne']
  rw [planarAngleDiscrepancy_def, halfSpaceDiscrepancy_def, hcnt, hvol]
  set S_int := ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
    clampedRamp L ((Int.floor (y0 - Real.tan φ * (k : ℝ) + 1 / 2) : ℤ) : ℝ)
  set S_mid := ∑ k ∈ Finset.Icc (-(M : ℤ)) M, clampedRamp L (y0 - Real.tan φ * (k : ℝ))
  set I_vol := ∫ x in (-L / 2)..(L / 2), clampedRamp L (y0 - Real.tan φ * x)
  have hS_int_eq : (∑ k ∈ Finset.Icc (-(M : ℤ)) M, clampedRamp L
      ((Int.floor (t / (2 / L * Real.cos φ) - Real.tan φ * (k : ℝ) + (M : ℝ) + 1) : ℤ) : ℝ)) =
      S_int := Finset.sum_congr rfl fun k _ ↦ by
    rw [show t / (2 / L * Real.cos φ) - Real.tan φ * (k : ℝ) + (M : ℝ) + 1 =
      (t / (2 / L * Real.cos φ) + (M : ℝ) + 1) - Real.tan φ * (k : ℝ) by ring, hy0_eq,
      show y0 + 1 / 2 - Real.tan φ * (k : ℝ) = y0 - Real.tan φ * (k : ℝ) + 1 / 2 by ring]
  have hI_vol_eq : (∫ x in (-L / 2)..(L / 2),
      clampedRamp L (t / (2 / L * Real.cos φ) + L / 2 - Real.tan φ * x)) = I_vol := by
    dsimp only [I_vol]
    simp_rw [hy0_eq2]
  change |(∑ k ∈ Finset.Icc (-(M : ℤ)) M, clampedRamp L
      ((Int.floor (t / (2 / L * Real.cos φ) - Real.tan φ * (k : ℝ) + (M : ℝ) + 1) : ℤ) : ℝ)) -
      ∫ x in (-L / 2)..(L / 2),
        clampedRamp L (t / (2 / L * Real.cos φ) + L / 2 - Real.tan φ * x)| ≤ _
  rw [hS_int_eq, hI_vol_eq]
  have hterm1 : |S_mid - I_vol| ≤ 1 :=
    abs_sum_clampedRamp_sub_integral_le_one M htan_pos htan_lt1 y0
  have hterm2 : |S_int - S_mid| ≤
      1 + 2 * ∑' n : ℕ+, fourierDecayWeight L n * planarGeomMajorant L n (Real.tan φ) := by
    dsimp only [S_int, S_mid]
    rw [← Finset.sum_sub_distrib]
    have hpt (k : ℤ) : clampedRamp L ((Int.floor (y0 - Real.tan φ * (k : ℝ) + 1 / 2) : ℤ) : ℝ) -
        clampedRamp L (y0 - Real.tan φ * (k : ℝ)) =
        if 0 ≤ y0 - Real.tan φ * (k : ℝ) ∧ y0 - Real.tan φ * (k : ℝ) < L then
          -planarSawtooth ((y0 + 1 / 2) - Real.tan φ * (k : ℝ)) else 0 := by
      have hc := clampedRamp_floor_add_half_sub_clampedRamp hL_nat_ge1 (y0 - Real.tan φ * (k : ℝ))
      rw [hL_cast] at hc
      rw [hc]
      exact if_congr Iff.rfl (congrArg (fun z : ℝ ↦ -planarSawtooth z) (by ring)) rfl
    simp_rw [hpt, ← Finset.sum_filter, filter_active_eq_Icc M htan_pos y0 L,
      Finset.sum_neg_distrib, abs_neg]
    set a : ℤ := max (-(M : ℤ)) (Int.floor ((y0 - L) / Real.tan φ) + 1)
    set b : ℤ := min (M : ℤ) (Int.floor (y0 / Real.tan φ))
    have hcard : ((Finset.Icc a b).card : ℝ) ≤ L := by
      have hsub : Finset.Icc a b ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
        Finset.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
      have hc := Finset.card_le_card hsub
      have hcard_M : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
        rw [Int.card_Icc]; omega
      rw [hcard_M] at hc
      exact (Nat.cast_le.mpr hc).trans_eq hL_cast
    exact abs_sum_planarSawtooth_Icc_le hL_ge1 hcard (y0 + 1 / 2) (Real.tan φ)
  calc |S_int - I_vol|
      = |(S_int - S_mid) + (S_mid - I_vol)| := by ring_nf
    _ ≤ |S_int - S_mid| + |S_mid - I_vol| := abs_add_le _ _
    _ ≤ (1 + 2 * ∑' n : ℕ+, fourierDecayWeight L n * planarGeomMajorant L n (Real.tan φ)) + 1 :=
        add_le_add hterm2 hterm1
    _ = 2 + 2 * ∑' n : ℕ+, fourierDecayWeight L n * planarGeomMajorant L n (Real.tan φ) := by
        ring

private lemma integrable_tsum_planarMajorant (L : ℝ) (hL_pos : 0 < L)
    (htan_cont : ContinuousOn Real.tan (Set.Icc 0 (π / 4)))
    (F : ℕ+ → ℝ → ℝ)
    (hF_def : ∀ n φ, F n φ = fourierDecayWeight L n * planarGeomMajorant L n (Real.tan φ)) :
    let μ_oct : Measure ℝ := volume.restrict (Set.Ioc 0 (π / 4))
    Integrable (fun φ ↦ ∑' n : ℕ+, F n φ) μ_oct ∧
      Summable (fun n : ℕ+ ↦ ∫ φ, ‖F n φ‖ ∂μ_oct) ∧ ∀ n : ℕ+, Integrable (F n) μ_oct := by
  intro μ_oct
  have hfin_oct : IsFiniteMeasure μ_oct := ⟨by simp [μ_oct, Real.volume_Ioc]⟩
  have hF_int (n : ℕ+) : Integrable (F n) μ_oct := by
    have hcont : ContinuousOn (F n) (Set.Icc 0 (π / 4)) := by
      have : F n = fun φ ↦ fourierDecayWeight L n * planarGeomMajorant L n (Real.tan φ) :=
        funext (hF_def n)
      rw [this]
      exact continuousOn_const.mul
        ((continuous_planarGeomMajorant hL_pos.le n).comp_continuousOn htan_cont)
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_nn (n : ℕ+) (φ : ℝ) : 0 ≤ F n φ := by
    rw [hF_def n φ]
    exact mul_nonneg (fourierDecayWeight_nonneg L _) (planarGeomMajorant_nonneg hL_pos.le _ _)
  have hF_le (n : ℕ+) (φ : ℝ) : F n φ ≤ fourierDecayWeight L n * L := by
    rw [hF_def n φ]
    exact mul_le_mul_of_nonneg_left (planarGeomMajorant_le hL_pos.le n _)
      (fourierDecayWeight_nonneg L _)
  have hsum_norm : Summable fun n : ℕ+ ↦ ∫ φ, ‖F n φ‖ ∂μ_oct := by
    refine ((summable_fourierDecayWeight L).mul_right L |>.mul_right (π / 4)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ∫ φ, ‖F n φ‖ ∂μ_oct
        ≤ ∫ _φ, (fourierDecayWeight L n * L) ∂μ_oct :=
          integral_mono (hF_int n).norm (integrable_const _) fun φ ↦ by
            rw [Real.norm_of_nonneg (hF_nn n φ)]; exact hF_le n φ
      _ = (fourierDecayWeight L n * L) * (π / 4) := by
          rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
            sub_zero, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
  let S_N : ℕ → ℝ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, F ⟨n + 1, Nat.succ_pos n⟩
  have hS_lim : ∀ᵐ φ ∂μ_oct, Filter.Tendsto (fun N ↦ S_N N φ) Filter.atTop
      (nhds (∑' n : ℕ+, F n φ)) := Filter.Eventually.of_forall fun φ ↦ by
    let G : ℕ → ℝ := fun n ↦ fourierDecayWeight L n * planarGeomMajorant L n (Real.tan φ)
    have hGF : ∀ n : ℕ+, F n φ = G n := fun n ↦ hF_def n φ
    have hpnat : Summable fun n : ℕ+ ↦ G n :=
      ((summable_fourierDecayWeight L).mul_right L).of_nonneg_of_le (fun n ↦ hGF n ▸ hF_nn n φ)
        (fun n ↦ hGF n ▸ hF_le n φ)
    have hs : Summable fun n : ℕ ↦ G (n + 1) := summable_pnat_iff_summable_succ.mp hpnat
    have ht : (∑' n : ℕ+, F n φ) = ∑' n : ℕ, G (n + 1) := by
      simp_rw [hGF]; exact tsum_pnat_eq_tsum_succ
    have hSN : (fun N : ℕ ↦ S_N N φ) = fun N : ℕ ↦ ∑ n ∈ Finset.range N, G (n + 1) := by
      ext N; dsimp [S_N]; rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun n _ ↦ hGF ⟨n + 1, Nat.succ_pos n⟩
    rw [ht, hSN]
    exact hs.hasSum.tendsto_sum_nat
  have hmeas : AEStronglyMeasurable (fun φ ↦ ∑' n : ℕ+, F n φ) μ_oct :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun N ↦ Finset.aestronglyMeasurable_sum (Finset.range N)
        fun i _ ↦ (hF_int ⟨i + 1, Nat.succ_pos i⟩).aestronglyMeasurable) hS_lim
  have htsum_int : Integrable (fun φ ↦ ∑' n : ℕ+, F n φ) μ_oct := by
    refine Integrable.of_mem_Icc (0 : ℝ) (∑' n : ℕ+, fourierDecayWeight L n * L)
      hmeas.aemeasurable
      (Filter.Eventually.of_forall fun φ ↦ ⟨tsum_nonneg (fun n ↦ hF_nn n φ), ?_⟩)
    exact Summable.tsum_le_tsum (fun n ↦ hF_le n φ)
      (((summable_fourierDecayWeight L).mul_right L).of_nonneg_of_le (fun n ↦ hF_nn n φ)
        (fun n ↦ hF_le n φ)) ((summable_fourierDecayWeight L).mul_right L)
  exact ⟨htsum_int, hsum_norm, hF_int⟩

/-! ### 3. Explicit Planar $L^1(\mathbb{S}^1)$ Half-Space Discrepancy Theorems -/

/-- **Explicit uniform planar $L^1$ half-space discrepancy bound ($d = 2$).** For every grid
parameter $M \in \mathbb{N}$ and every threshold $t \in \mathbb{R}$,
$$\int_{\mathbb{S}^1} |D_{2, M}(\theta, t)|\,d\sigma_2(\theta)
  \le 8\,\bigl(1 + \log(2M + 1)\bigr)^2.$$ -/
theorem integral_abs_halfSpaceDiscrepancy_two_le_mul_one_add_log_sq (M : ℕ) (t : ℝ) :
    ∫ θ, |halfSpaceDiscrepancy 2 M θ t|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) ≤
      8 * (1 + Real.log (2 * (M : ℝ) + 1)) ^ 2 := by
  rw [integral_abs_halfSpaceDiscrepancy_two_eq_four_div_pi_integral M t]
  set L : ℝ := 2 * (M : ℝ) + 1
  have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let F : ℕ+ → ℝ → ℝ := fun n φ ↦ fourierDecayWeight L n * planarGeomMajorant L n (Real.tan φ)
  let μ_oct : Measure ℝ := volume.restrict (Set.Ioc 0 (π / 4))
  have htan_cont : ContinuousOn Real.tan (Set.Icc 0 (π / 4)) :=
    Real.continuousOn_tan.mono fun φ hφ ↦ (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩).ne'
  obtain ⟨htsum_int, hsum_norm, hF_int⟩ :=
    integrable_tsum_planarMajorant L hL_pos htan_cont F (fun _ _ ↦ rfl)
  have hmono : ∫ φ in Set.Ioc 0 (π / 4), planarAngleDiscrepancy M t φ ≤
      ∫ φ in Set.Ioc 0 (π / 4), (2 + 2 * ∑' n : ℕ+, F n φ) := by
    have hangle_int : Integrable (planarAngleDiscrepancy M t) μ_oct :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp
        (intervalIntegrable_planarAngleDiscrepancy M t 0 (π / 4))
    refine integral_mono_ae hangle_int ((integrable_const 2).add (htsum_int.const_mul 2)) ?_
    have hae_Ioo : ∀ᵐ φ ∂μ_oct, φ ∈ Set.Ioo 0 (π / 4) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne_pt : ∀ᵐ φ : ℝ ∂volume, φ ≠ π / 4 := by
        rw [ae_iff]
        have hs : {a : ℝ | ¬a ≠ π / 4} = {π / 4} := by ext a; simp
        rw [hs]
        exact measure_singleton (π / 4)
      filter_upwards [hne_pt] with φ hne hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    filter_upwards [hae_Ioo] with φ hφ
    exact planarAngleDiscrepancy_le_of_mem_Ioo M t hφ
  have hsplit : ∫ φ in Set.Ioc 0 (π / 4), (2 + 2 * ∑' n : ℕ+, F n φ) =
      π / 2 + 2 * ∑' n : ℕ+, ∫ φ, F n φ ∂μ_oct := by
    rw [integral_add (integrable_const 2) (htsum_int.const_mul 2), integral_const,
      Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_const_mul,
      ← integral_tsum_of_summable_integral_norm hF_int hsum_norm]
    ring
  have hFn_bound (n : ℕ+) : ∫ φ, F n φ ∂μ_oct ≤
      fourierDecayWeight L n * (2 * Real.log (1 + L / 2)) := by
    dsimp only [F, μ_oct]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (fourierDecayWeight_nonneg L _)
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 4)]
    have hsec_ge1 : ∀ φ ∈ Set.uIcc 0 (π / 4),
        planarGeomMajorant L n (Real.tan φ) ≤
          planarGeomMajorant L n (Real.tan φ) * (1 / Real.cos φ ^ 2) := fun φ hφ ↦ by
      rw [Set.uIcc_of_le (by positivity)] at hφ
      have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩
      have hcos_le1 : Real.cos φ ^ 2 ≤ 1 := by
        simpa only [sq_abs] using pow_le_one₀ (abs_nonneg (Real.cos φ)) (Real.abs_cos_le_one φ)
          (n := 2)
      exact le_mul_of_one_le_right (planarGeomMajorant_nonneg hL_pos.le _ _)
        (one_le_one_div (sq_pos_of_pos hcos_pos) hcos_le1)
    have hderiv_tan : ∀ φ ∈ Set.uIcc 0 (π / 4), HasDerivAt Real.tan (1 / Real.cos φ ^ 2) φ :=
      fun φ hφ ↦ by
        rw [Set.uIcc_of_le (by positivity)] at hφ
        exact Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩).ne'
    have hcont_sec : ContinuousOn (fun φ : ℝ ↦ 1 / Real.cos φ ^ 2) (Set.uIcc 0 (π / 4)) := by
      rw [Set.uIcc_of_le (by positivity)]
      exact continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2) fun φ hφ ↦
        (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_pos, hφ.1], by linarith [Real.pi_pos, hφ.2]⟩)).ne'
    have hsub_tan := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 4)
      hderiv_tan hcont_sec (continuous_planarGeomMajorant hL_pos.le n)
    rw [Real.tan_zero, Real.tan_pi_div_four] at hsub_tan
    calc ∫ φ in (0 : ℝ)..(π / 4), planarGeomMajorant L n (Real.tan φ)
        ≤ ∫ φ in (0 : ℝ)..(π / 4),
            planarGeomMajorant L n (Real.tan φ) * (1 / Real.cos φ ^ 2) := by
          refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun φ hφ ↦
            hsec_ge1 φ (by rwa [Set.uIcc_of_le (by positivity)])
          · rw [← Set.uIcc_of_le (by positivity)] at htan_cont
            exact ((continuous_planarGeomMajorant hL_pos.le n).comp_continuousOn
              htan_cont).intervalIntegrable
          · rw [← Set.uIcc_of_le (by positivity)] at htan_cont
            exact (((continuous_planarGeomMajorant hL_pos.le n).comp_continuousOn
              htan_cont).mul hcont_sec).intervalIntegrable
      _ = ∫ α in (0 : ℝ)..1, planarGeomMajorant L n α := hsub_tan
      _ ≤ 2 * Real.log (1 + L / 2) :=
          integral_planarGeomMajorant_le hL_ge1 (by exact_mod_cast n.prop)
  have htsum_le : ∑' n : ℕ+, ∫ φ, F n φ ∂μ_oct ≤
      ((1 / π) * (1 + Real.log L) + 2 / π) * (2 * Real.log (1 + L / 2)) := by
    have h1 : ∑' n : ℕ+, ∫ φ, F n φ ∂μ_oct ≤
        ∑' n : ℕ+, fourierDecayWeight L n * (2 * Real.log (1 + L / 2)) :=
      Summable.tsum_le_tsum hFn_bound
        (hsum_norm.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦
          mul_nonneg (fourierDecayWeight_nonneg L _) (planarGeomMajorant_nonneg hL_pos.le _ _))
          fun n ↦ le_trans (le_abs_self _)
            (norm_integral_le_integral_norm (f := F n) (μ := μ_oct)))
        ((summable_fourierDecayWeight L).mul_right _)
    rw [tsum_mul_right] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (tsum_fourierDecayWeight_le hL_ge1)
      (mul_nonneg zero_le_two (Real.log_nonneg (by linarith))))
  have hlog_step : Real.log (1 + L / 2) ≤ 1 + Real.log L := by
    have hexp : 2 < Real.exp 1 := Real.exp_one_gt_d9.trans_le' (by norm_num)
    calc Real.log (1 + L / 2)
        ≤ Real.log (Real.exp 1 * L) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 1 + Real.log L := by rw [Real.log_mul (Real.exp_pos 1).ne' hL_pos.ne', Real.log_exp]
  set X : ℝ := 1 + Real.log L
  have hX_ge1 : 1 ≤ X := by dsimp [X]; linarith [Real.log_nonneg hL_ge1]
  have hpi3 : 3 < π := Real.pi_gt_three
  have htsum_X2 : ∑' n : ℕ+, ∫ φ, F n φ ∂μ_oct ≤ 2 * X ^ 2 := by
    have hdiv_pi : (1 / π) * X + 2 / π ≤ X := by
      rw [show (1 / π) * X + 2 / π = (X + 2) / π by ring, div_le_iff₀ Real.pi_pos]; nlinarith
    calc ∑' n : ℕ+, ∫ φ, F n φ ∂μ_oct
        ≤ ((1 / π) * X + 2 / π) * (2 * X) :=
          htsum_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ ≤ X * (2 * X) := mul_le_mul_of_nonneg_right hdiv_pi (by positivity)
      _ = 2 * X ^ 2 := by ring
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 4)]
  calc (4 / π) * ∫ φ in Set.Ioc 0 (π / 4), planarAngleDiscrepancy M t φ
      ≤ (4 / π) * (π / 2 + 2 * (2 * X ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [hmono.trans_eq hsplit]) (by positivity)
    _ = 2 + (16 / π) * X ^ 2 := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ 2 * X ^ 2 + 6 * X ^ 2 := by
        have h2 : (16 / π) * X ^ 2 ≤ 6 * X ^ 2 :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ Real.pi_pos).mpr (by linarith)) (sq_nonneg X)
        nlinarith
    _ = 8 * X ^ 2 := by ring

/-- **Explicit planar Chen–Travaglini $L^1$ bound ($d = 2$).** For every $M \ge 1$ and every
$t \in \mathbb{R}$, with $N = (2M + 1)^2$,
$$\int_{\mathbb{S}^1} |D_{2, M}(\theta, t)|\,d\sigma_2(\theta)
  \le 8\,\bigl(\log((2M + 1)^2)\bigr)^2.$$ -/
theorem integral_abs_halfSpaceDiscrepancy_two_le {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    ∫ θ, |halfSpaceDiscrepancy 2 M θ t|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) ≤
      8 * (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 := by
  set L : ℝ := 2 * (M : ℝ) + 1
  have hM_R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hone_le_log : 1 ≤ Real.log L := by
    have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hL3 : Real.exp 1 ≤ L := he3.trans (by dsimp [L]; linarith)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL3
  have hlog_N : Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ) = 2 * Real.log L := by
    rw [show (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ) = L ^ 2 by dsimp [L]; push_cast; ring,
      Real.log_pow, Nat.cast_two]
  calc ∫ θ, |halfSpaceDiscrepancy 2 M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
      ≤ 8 * (1 + Real.log L) ^ 2 :=
        integral_abs_halfSpaceDiscrepancy_two_le_mul_one_add_log_sq M t
    _ ≤ 8 * (2 * Real.log L) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          (by positivity)
    _ = 8 * (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 := by rw [hlog_N]

/-- **Existential planar Chen–Travaglini $L^1$ bound ($d = 2$).** Under standard Lean axioms,
there exists an absolute constant $c > 0$ (specifically $c = 8$) such that for all $M \ge 1$ and
all $t \in \mathbb{R}$,
$$\int_{\mathbb{S}^1} |D_{2, M}(\theta, t)|\,d\sigma_2(\theta)
  \le c\,\bigl(\log((2M + 1)^2)\bigr)^2.$$ -/
theorem exists_halfSpaceDiscrepancy_two_bound :
    ∃ c > (0 : ℝ), ∀ ⦃M : ℕ⦄, 1 ≤ M → ∀ t : ℝ,
      ∫ θ, |halfSpaceDiscrepancy 2 M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) ≤
        c * (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 :=
  ⟨8, by norm_num, fun _ hM t ↦ integral_abs_halfSpaceDiscrepancy_two_le hM t⟩

/-- **Uniform threshold-supremum planar $L^1$ bound ($d = 2$).** For every $M \ge 1$,
$$\sup_{t \in \mathbb{R}} \int_{\mathbb{S}^1} |D_{2, M}(\theta, t)|\,d\sigma_2(\theta)
  \le 8\,\bigl(\log((2M + 1)^2)\bigr)^2.$$ -/
theorem sSup_integral_abs_halfSpaceDiscrepancy_two_le {M : ℕ} (hM : 1 ≤ M) :
    sSup (Set.range fun t : ℝ ↦
      ∫ θ, |halfSpaceDiscrepancy 2 M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ≤
      8 * (Real.log (((2 * M + 1 : ℕ) ^ 2 : ℕ) : ℝ)) ^ 2 := by
  refine csSup_le (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸
    integral_abs_halfSpaceDiscrepancy_two_le hM t

end NumberTheory.Discrepancy
