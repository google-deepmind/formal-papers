module

public import PaperLib.Analysis.SpecialFunctions.PolylogIntegral

import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Singular Expansion and Unit-Circle Asymptotics of the Polylogarithm

This module establishes the continuity of `Complex.polylog (β : ℂ)` on the closed unit disc
`Metric.closedBall 0 1` for real weights `β > 1`, proves the DLMF 25.12.12 singular expansion
of `Complex.polylog (β : ℂ) (Complex.exp μ)` on the punctured half-disc
`{μ : ℂ | μ.re ≤ 0 ∧ μ ≠ 0 ∧ ‖μ‖ < 2 * Real.pi}` for all `β > 1` with `β ∉ ℕ` by upward
induction from `s < 0` using `d/dμ Li_s(e^μ) = Li_{s - 1}(e^μ)`, specializes the expansion to
the unit circle `w = exp (i θ)`, and derives the leading small-angle asymptotics of
`Li_β(e^{i θ}) - ζ(β)` as `θ → 0` in the regimes `1 < β < 2` and `β > 2`.

## Main declarations

* `Complex.continuousOn_polylog_closedBall`: continuity of `Complex.polylog (β : ℂ)` on
  `Metric.closedBall 0 1` for `1 < β`.
* `Complex.polylog_exp_eq_Gamma_add_tsum`: DLMF 25.12.12 singular expansion of
  `Complex.polylog (β : ℂ) (Complex.exp μ)` for `1 < β` (`∀ n : ℕ, β ≠ n`), `μ.re ≤ 0`,
  `μ ≠ 0`, and `‖μ‖ < 2 * Real.pi`.
* `Complex.polylog_exp_I_mul_eq_Gamma_add_tsum`: unit-circle specialization at
  `μ = Complex.I * (θ : ℂ)` for `θ ≠ 0` and `|θ| < 2 * Real.pi`.
* `Complex.polylog_exp_I_mul_asymptotic_lt_two`: leading small-angle asymptotic
  `(Li_β(e^{i θ}) - ζ(β)) / (-i θ)^{β - 1} → Γ(1 - β)` as `θ → 0` (`θ ≠ 0`) for `1 < β < 2`.
* `Complex.polylog_exp_I_mul_asymptotic_gt_two`: leading small-angle asymptotic
  `(Li_β(e^{i θ}) - ζ(β)) / (i θ) → ζ(β - 1)` as `θ → 0` (`θ ≠ 0`) for `2 < β` (`β ∉ ℕ`).

## References

* Zdzislaw Burda, Desmond A. Johnston, Mario Kieburg, *Yang-Lee zeros for real-space
  condensation*, arXiv:2411.02967 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set PaperLib.DirichletEta
open scoped Nat Topology

namespace Complex

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi :=
  mul_pos two_pos Real.pi_pos

private lemma tsum_even_add_odd_nat {f : ℕ → ℂ} (hf : Summable f) :
    (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = ∑' n : ℕ, f n := by
  let s : Set ℕ := Set.range (2 * ·)
  have hs_compl : (sᶜ : Set ℕ) = Set.range (2 * · + 1) := by
    ext n
    simp only [s, Set.mem_compl_iff, Set.mem_range]
    constructor
    · intro hn
      push Not at hn
      have hne := hn (n / 2)
      exact ⟨n / 2, by omega⟩
    · rintro ⟨k, rfl⟩ ⟨y, hy⟩
      omega
  let eEven : ℕ ≃ s :=
    { toFun := fun k ↦ ⟨2 * k, ⟨k, rfl⟩⟩
      invFun := fun x ↦ x.val / 2
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun x ↦ Subtype.ext (by
        rcases x.property with ⟨k, hk⟩
        dsimp at hk ⊢; omega) }
  let eOdd : ℕ ≃ (sᶜ : Set ℕ) :=
    { toFun := fun k ↦ ⟨2 * k + 1, hs_compl ▸ ⟨k, rfl⟩⟩
      invFun := fun x ↦ x.val / 2
      left_inv := fun k ↦ by dsimp; omega
      right_inv := fun x ↦ Subtype.ext (by
        have hx : x.val ∈ Set.range (2 * · + 1) := hs_compl ▸ x.property
        rcases hx with ⟨k, hk⟩
        dsimp at hk ⊢; omega) }
  have h1 : (∑' k : ℕ, f (2 * k)) = ∑' x : s, f x :=
    eEven.tsum_eq fun x : s ↦ f x
  have h2 : (∑' k : ℕ, f (2 * k + 1)) = ∑' x : (sᶜ : Set ℕ), f x :=
    eOdd.tsum_eq fun x : (sᶜ : Set ℕ) ↦ f x
  rw [h1, h2]
  exact (hf.comp_injective Subtype.val_injective).tsum_add_tsum_compl
    (hf.comp_injective Subtype.val_injective)

/-! ### Continuity on the Closed Unit Disc -/

/-- For real weight `β > 1`, `Complex.polylog (β : ℂ)` is continuous on the closed unit disc
`Metric.closedBall 0 1`. -/
theorem continuousOn_polylog_closedBall {β : ℝ} (hβ : 1 < β) :
    ContinuousOn (polylog (β : ℂ)) (Metric.closedBall 0 1) := by
  have hfun : polylog (β : ℂ) = fun w ↦ ∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℂ) ^ (β : ℂ)) :=
    funext (polylog_def (β : ℂ))
  rw [hfun]
  have hu : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ (-β) := by
    have hb : Summable fun n : ℕ ↦ (n : ℝ) ^ (-β) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using Real.summable_nat_rpow_inv.2 hβ
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hb
  refine continuousOn_tsum (fun n ↦ ?_) hu (fun n w hw ↦ ?_)
  · exact ((continuous_pow (n + 1)).div_const _).continuousOn
  · rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [norm_div, norm_pow, show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos hn, ofReal_re, div_eq_mul_inv, ← Real.rpow_neg hn.le]
    have hpow : ‖w‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
    calc
      ‖w‖ ^ (n + 1) * (n + 1 : ℝ) ^ (-β) ≤ 1 * (n + 1 : ℝ) ^ (-β) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (n + 1 : ℝ) ^ (-β) := one_mul _

/-! ### Zeta Power Series Summability and Differentiation -/

private lemma summable_norm_zeta_sub_div_factorial_mul_rpow (s : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 2 * Real.pi) :
    Summable fun k : ℕ ↦
      ‖riemannZeta ((s : ℂ) - (k : ℂ)) / (k.factorial : ℂ)‖ * r ^ k := by
  let K₀ : ℕ := Nat.ceil (max 0 (s + 1))
  let α : ℝ := (K₀ : ℝ) + 1 - s
  have hK₀ : s + 1 ≤ (K₀ : ℝ) := (le_max_right 0 (s + 1)).trans (Nat.le_ceil _)
  have hα : 1 < α := by dsimp [α]; linarith
  have hr_norm : ‖(r : ℂ)‖ < 2 * Real.pi := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr
  have hbase : Summable fun j : ℕ ↦
      ‖riemannZeta (1 - (α : ℂ) - (j : ℂ)) / (j.factorial : ℂ)‖ * r ^ j := by
    have hs := (summable_zeta_div_factorial_mul_pow hα hr_norm).norm
    refine hs.congr fun j ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  refine (summable_nat_add_iff K₀).1 ?_
  refine (hbase.mul_left (r ^ K₀)).of_nonneg_of_le (fun _ ↦ by positivity) ?_
  intro j
  have hsub : (s : ℂ) - ((j + K₀ : ℕ) : ℂ) = 1 - (α : ℂ) - (j : ℂ) := by
    dsimp [α]
    push_cast
    ring
  have hfac_le : (j.factorial : ℝ) ≤ ((K₀ + j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_left j K₀)
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  rw [hsub, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    Nat.add_comm j K₀, pow_add]
  have hdiv :
      ‖riemannZeta (1 - (α : ℂ) - (j : ℂ))‖ / ((K₀ + j).factorial : ℝ) ≤
        ‖riemannZeta (1 - (α : ℂ) - (j : ℂ))‖ / (j.factorial : ℝ) :=
    div_le_div_of_nonneg_left (norm_nonneg _) hfac_pos hfac_le
  calc
    ‖riemannZeta (1 - (α : ℂ) - (j : ℂ))‖ / ((K₀ + j).factorial : ℝ) * (r ^ K₀ * r ^ j)
        = r ^ K₀ * (‖riemannZeta (1 - (α : ℂ) - (j : ℂ))‖ / ((K₀ + j).factorial : ℝ) * r ^ j) := by
          ring
    _ ≤ r ^ K₀ * (‖riemannZeta (1 - (α : ℂ) - (j : ℂ))‖ / (j.factorial : ℝ) * r ^ j) := by
          gcongr

private noncomputable def zetaPowerSeries (s : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, riemannZeta ((s : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * z ^ k

private lemma summable_zetaPowerSeries (s : ℝ) {μ : ℂ} (hμ : ‖μ‖ < 2 * Real.pi) :
    Summable fun k : ℕ ↦ riemannZeta ((s : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k := by
  refine (summable_norm_zeta_sub_div_factorial_mul_rpow s (norm_nonneg μ) hμ).of_norm_bounded
    fun k ↦ ?_
  rw [norm_mul, norm_pow]

private lemma zetaPowerSeries_zero (s : ℝ) : zetaPowerSeries s 0 = riemannZeta (s : ℂ) := by
  dsimp [zetaPowerSeries]
  rw [(summable_zetaPowerSeries s (by simpa using two_pi_pos)).tsum_eq_zero_add]
  simp

private lemma hasDerivAt_zetaPowerSeries (s : ℝ) {μ : ℂ} (hμ : ‖μ‖ < 2 * Real.pi) :
    HasDerivAt (zetaPowerSeries s) (zetaPowerSeries (s - 1) μ) μ := by
  let r : ℝ := (‖μ‖ + 2 * Real.pi) / 2
  have hr_pos : 0 < r := half_pos (add_pos_of_nonneg_of_pos (norm_nonneg μ) two_pi_pos)
  have hr_lt : r < 2 * Real.pi := by dsimp [r]; linarith
  have hμ_mem : μ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [r]; linarith
  let g : ℕ → ℂ → ℂ := fun k z ↦
    riemannZeta ((s : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * z ^ k
  let g' : ℕ → ℂ → ℂ := fun k z ↦
    Nat.casesOn k 0 fun m ↦
      riemannZeta (((s - 1 : ℝ) : ℂ) - (m : ℂ)) / (m.factorial : ℂ) * z ^ m
  let u : ℕ → ℝ := fun k ↦
    Nat.casesOn k 0 fun m ↦
      ‖riemannZeta (((s - 1 : ℝ) : ℂ) - (m : ℂ)) / (m.factorial : ℂ)‖ * r ^ m
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using summable_norm_zeta_sub_div_factorial_mul_rpow (s - 1) hr_pos.le hr_lt
  have hg : ∀ k z, z ∈ Metric.ball (0 : ℂ) r → HasDerivAt (g k) (g' k z) z := by
    intro k z _
    cases k with
    | zero =>
      simpa [g, g'] using hasDerivAt_const z (riemannZeta (s : ℂ))
    | succ m =>
      have hd : HasDerivAt (g (m + 1))
          (riemannZeta ((s : ℂ) - ((m + 1 : ℕ) : ℂ)) / ((m + 1).factorial : ℂ) *
            ((m + 1 : ℂ) * z ^ m)) z := by
        simpa [g] using ((hasDerivAt_pow (m + 1) z).const_mul
          (riemannZeta ((s : ℂ) - ((m + 1 : ℕ) : ℂ)) / ((m + 1).factorial : ℂ)))
      refine hd.congr_deriv ?_
      dsimp [g']
      have hm1 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hfac : (((m + 1).factorial : ℕ) : ℂ) = (m + 1 : ℂ) * (m.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hsub : (s : ℂ) - ((m + 1 : ℕ) : ℂ) = ((s - 1 : ℝ) : ℂ) - (m : ℂ) := by
        push_cast; ring
      rw [hfac, hsub]
      field_simp [hm1]
  have hg' : ∀ k z, z ∈ Metric.ball (0 : ℂ) r → ‖g' k z‖ ≤ u k := by
    intro k z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    cases k with
    | zero => simp [g', u]
    | succ m =>
      dsimp [g', u]
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le m) (norm_nonneg _)
  have hg0 : Summable fun k : ℕ ↦ g k 0 := summable_zetaPowerSeries s (by simpa using two_pi_pos)
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hg hg' (Metric.mem_ball_self hr_pos) hg0 hμ_mem
  have hfun : (fun z ↦ ∑' k : ℕ, g k z) = zetaPowerSeries s := rfl
  rw [hfun] at hmain
  refine hmain.congr_deriv ?_
  have hg'μ : Summable fun k : ℕ ↦ g' k μ :=
    hu.of_norm_bounded fun k ↦ hg' k μ hμ_mem
  rw [hg'μ.tsum_eq_zero_add]
  simp [g', zetaPowerSeries]

private lemma continuousAt_zetaPowerSeries (s : ℝ) {μ : ℂ} (hμ : ‖μ‖ < 2 * Real.pi) :
    ContinuousAt (zetaPowerSeries s) μ :=
  (hasDerivAt_zetaPowerSeries s hμ).continuousAt

/-! ### Alternating Zeta Identity and Small-Parameter Limit for `0 < s < 1` -/

private noncomputable def alternatingZetaSeries (z : ℂ) : ℂ :=
  ∑' k : ℕ, (((2 * k + 1 : ℝ) : ℂ) ^ (-z) - ((2 * k + 2 : ℝ) : ℂ) ^ (-z))

private lemma summable_rpow_two_mul_add_one (σ : ℝ) (hσ : 1 < σ) :
    Summable fun k : ℕ ↦ (2 * (k : ℝ) + 1) ^ (-σ) := by
  have hb : Summable fun n : ℕ ↦ (n : ℝ) ^ (-σ) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using Real.summable_nat_rpow_inv.2 hσ
  have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-σ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hb
  refine hshift.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  linarith [k.cast_nonneg (α := ℝ)]

private lemma norm_cpow_pair_sub_le {z : ℂ} {σ : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ z.re) (k : ℕ) :
    ‖((2 * k + 1 : ℝ) : ℂ) ^ (-z) - ((2 * k + 2 : ℝ) : ℂ) ^ (-z)‖ ≤
      ‖z‖ * (2 * (k : ℝ) + 1) ^ (-σ - 1) := by
  let a : ℝ := 2 * (k : ℝ) + 1
  let b : ℝ := 2 * (k : ℝ) + 2
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hdiff : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-z))
        (-z * (t : ℂ) ^ (-z - 1)) (Set.Icc a b) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have hcp : HasDerivAt (fun w : ℂ ↦ w ^ (-z)) (-z * (t : ℂ) ^ (-z - 1)) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).cpow_const (c := -z) (Or.inl (by simpa using ht_pos)))
    exact (hcp.comp_ofReal).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc a b,
      ‖-z * (t : ℂ) ^ (-z - 1)‖ ≤ ‖z‖ * a ^ (-σ - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have ht_ge1 : (1 : ℝ) ≤ t := by
      dsimp [a] at ht
      linarith [ht.1, k.cast_nonneg (α := ℝ)]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-z - 1).re ≤ -σ - 1 := by simp; linarith
    have hrpow1 : t ^ (-z - 1).re ≤ t ^ (-σ - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 hre
    have hrpow2 : t ^ (-σ - 1) ≤ a ^ (-σ - 1) :=
      Real.rpow_le_rpow_of_nonpos ha_pos ht.1 (by linarith)
    exact mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2) (norm_nonneg z)
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound
    (Set.right_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt
  have hba : b - a = 1 := by dsimp [a, b]; ring
  rw [hba, mul_one] at hmvt
  simpa [a, b] using hmvt

private lemma log_le_rpow_div {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ε)
  rw [Real.log_rpow hx_pos] at h1
  have h2 : ε * Real.log x ≤ x ^ ε := by linarith
  exact (le_div_iff₀' hε).mpr h2

private lemma differentiableOn_alternatingZetaSeries :
    DifferentiableOn ℂ alternatingZetaSeries {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  let r : ℝ := z₀.re / 2
  have hr_pos : 0 < r := half_pos hz₀_re
  have hball : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr_pos
  let g : ℕ → ℂ → ℂ := fun k z ↦
    ((2 * k + 1 : ℝ) : ℂ) ^ (-z) - ((2 * k + 2 : ℝ) : ℂ) ^ (-z)
  let g' : ℕ → ℂ → ℂ := fun k z ↦
    -Complex.log ((2 * k + 1 : ℝ) : ℂ) * ((2 * k + 1 : ℝ) : ℂ) ^ (-z) +
      Complex.log ((2 * k + 2 : ℝ) : ℂ) * ((2 * k + 2 : ℝ) : ℂ) ^ (-z)
  let C : ℝ := 1 + ((2 : ℝ) ^ (r / 2) / (r / 2)) * (‖z₀‖ + r)
  let u : ℕ → ℝ := fun k ↦ C * (2 * (k : ℝ) + 1) ^ (-(1 + r / 2))
  have hu : Summable u :=
    (summable_rpow_two_mul_add_one (1 + r / 2) (by linarith)).mul_left C
  have hg : ∀ k z, z ∈ Metric.ball z₀ r → HasDerivAt (g k) (g' k z) z := by
    intro k z _
    have h1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have h2_pos : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
    have h1_ne : ((2 * k + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1_pos.ne'
    have h2_ne : ((2 * k + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2_pos.ne'
    have hd1 : HasDerivAt (fun w : ℂ ↦ ((2 * k + 1 : ℝ) : ℂ) ^ (-w))
        (-Complex.log ((2 * k + 1 : ℝ) : ℂ) * ((2 * k + 1 : ℝ) : ℂ) ^ (-z)) z := by
      refine (((hasDerivAt_id z).neg.const_cpow (Or.inl h1_ne))).congr_deriv ?_
      dsimp; ring
    have hd2 : HasDerivAt (fun w : ℂ ↦ ((2 * k + 2 : ℝ) : ℂ) ^ (-w))
        (-Complex.log ((2 * k + 2 : ℝ) : ℂ) * ((2 * k + 2 : ℝ) : ℂ) ^ (-z)) z := by
      refine (((hasDerivAt_id z).neg.const_cpow (Or.inl h2_ne))).congr_deriv ?_
      dsimp; ring
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp [g']; ring
  have hg' : ∀ k z, z ∈ Metric.ball z₀ r → ‖g' k z‖ ≤ u k := by
    intro k z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_re : r ≤ z.re := by
      have hre : |z.re - z₀.re| < r := (Complex.abs_re_le_norm (z - z₀)).trans_lt hz
      have hlo := (abs_lt.mp hre).1
      dsimp [r] at hlo ⊢
      linarith
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + r := by
      have htri := norm_add_le z₀ (z - z₀)
      have heq : z₀ + (z - z₀) = z := by ring
      rw [heq] at htri
      linarith
    have h1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have h2_pos : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
    have h1_ge1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
    have h2_ge1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 2 := by linarith [k.cast_nonneg (α := ℝ)]
    have h2_le : 2 * (k : ℝ) + 2 ≤ 2 * (2 * (k : ℝ) + 1) := by linarith
    have hlog_diff : ‖Complex.log ((2 * k + 2 : ℝ) : ℂ) - Complex.log ((2 * k + 1 : ℝ) : ℂ)‖ ≤
        (2 * (k : ℝ) + 1) ^ (-1 : ℝ) := by
      rw [← Complex.ofReal_log h2_pos.le, ← Complex.ofReal_log h1_pos.le, ← Complex.ofReal_sub,
        Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr (Real.log_le_log h1_pos (by linarith))),
        ← Real.log_div h2_pos.ne' h1_pos.ne', Real.rpow_neg_one]
      have hdiv_le : (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) - 1 ≤ (2 * (k : ℝ) + 1)⁻¹ := by
        rw [div_sub_one h1_pos.ne',
          show 2 * (k : ℝ) + 2 - (2 * (k : ℝ) + 1) = 1 by ring, one_div]
      exact (Real.log_le_sub_one_of_pos (div_pos h2_pos h1_pos)).trans hdiv_le
    have hlog2 : ‖Complex.log ((2 * k + 2 : ℝ) : ℂ)‖ ≤
        ((2 : ℝ) ^ (r / 2) / (r / 2)) * (2 * (k : ℝ) + 1) ^ (r / 2) := by
      rw [← Complex.ofReal_log h2_pos.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg h2_ge1)]
      have h1 := log_le_rpow_div h2_ge1 (half_pos hr_pos)
      have h2pow : (2 * (k : ℝ) + 2) ^ (r / 2) ≤
          (2 : ℝ) ^ (r / 2) * (2 * (k : ℝ) + 1) ^ (r / 2) := by
        rw [← Real.mul_rpow zero_le_two h1_pos.le]
        exact Real.rpow_le_rpow h2_pos.le h2_le (by positivity)
      calc
        Real.log (2 * (k : ℝ) + 2) ≤ (2 * (k : ℝ) + 2) ^ (r / 2) / (r / 2) := h1
        _ ≤ ((2 : ℝ) ^ (r / 2) * (2 * (k : ℝ) + 1) ^ (r / 2)) / (r / 2) := by gcongr
        _ = ((2 : ℝ) ^ (r / 2) / (r / 2)) * (2 * (k : ℝ) + 1) ^ (r / 2) := by ring
    have hpow1 : ‖((2 * k + 1 : ℝ) : ℂ) ^ (-z)‖ ≤ (2 * (k : ℝ) + 1) ^ (-r) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos h1_pos, Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le h1_ge1 (by linarith)
    have hpair := (norm_cpow_pair_sub_le hr_pos hz_re k).trans
      (mul_le_mul_of_nonneg_right hz_norm (by positivity))
    have hpair_symm :
        ‖((2 * k + 2 : ℝ) : ℂ) ^ (-z) - ((2 * k + 1 : ℝ) : ℂ) ^ (-z)‖ ≤
          (‖z₀‖ + r) * (2 * (k : ℝ) + 1) ^ (-r - 1) := by
      rwa [norm_sub_rev]
    have hsplit : g' k z =
        (Complex.log ((2 * k + 2 : ℝ) : ℂ) - Complex.log ((2 * k + 1 : ℝ) : ℂ)) *
          ((2 * k + 1 : ℝ) : ℂ) ^ (-z) +
        Complex.log ((2 * k + 2 : ℝ) : ℂ) *
          (((2 * k + 2 : ℝ) : ℂ) ^ (-z) - ((2 * k + 1 : ℝ) : ℂ) ^ (-z)) := by
      dsimp [g']; ring
    have hterm1 : (2 * (k : ℝ) + 1) ^ (-1 : ℝ) * (2 * (k : ℝ) + 1) ^ (-r) ≤
        (2 * (k : ℝ) + 1) ^ (-(1 + r / 2)) := by
      rw [← Real.rpow_add h1_pos]
      exact Real.rpow_le_rpow_of_exponent_le h1_ge1 (by linarith)
    have hterm2 : (2 * (k : ℝ) + 1) ^ (r / 2) * (2 * (k : ℝ) + 1) ^ (-r - 1) =
        (2 * (k : ℝ) + 1) ^ (-(1 + r / 2)) := by
      rw [← Real.rpow_add h1_pos]
      congr 1; ring
    rw [hsplit]
    dsimp [u, C]
    calc
      ‖(Complex.log ((2 * k + 2 : ℝ) : ℂ) - Complex.log ((2 * k + 1 : ℝ) : ℂ)) *
          ((2 * k + 1 : ℝ) : ℂ) ^ (-z) +
        Complex.log ((2 * k + 2 : ℝ) : ℂ) *
          (((2 * k + 2 : ℝ) : ℂ) ^ (-z) - ((2 * k + 1 : ℝ) : ℂ) ^ (-z))‖
          ≤ ‖Complex.log ((2 * k + 2 : ℝ) : ℂ) - Complex.log ((2 * k + 1 : ℝ) : ℂ)‖ *
              ‖((2 * k + 1 : ℝ) : ℂ) ^ (-z)‖ +
            ‖Complex.log ((2 * k + 2 : ℝ) : ℂ)‖ *
              ‖((2 * k + 2 : ℝ) : ℂ) ^ (-z) - ((2 * k + 1 : ℝ) : ℂ) ^ (-z)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (2 * (k : ℝ) + 1) ^ (-1 : ℝ) * (2 * (k : ℝ) + 1) ^ (-r) +
            (((2 : ℝ) ^ (r / 2) / (r / 2)) * (2 * (k : ℝ) + 1) ^ (r / 2)) *
              ((‖z₀‖ + r) * (2 * (k : ℝ) + 1) ^ (-r - 1)) := by
            gcongr
      _ = (2 * (k : ℝ) + 1) ^ (-1 : ℝ) * (2 * (k : ℝ) + 1) ^ (-r) +
            ((2 : ℝ) ^ (r / 2) / (r / 2)) * (‖z₀‖ + r) *
              ((2 * (k : ℝ) + 1) ^ (r / 2) * (2 * (k : ℝ) + 1) ^ (-r - 1)) := by ring
      _ ≤ 1 * (2 * (k : ℝ) + 1) ^ (-(1 + r / 2)) +
            ((2 : ℝ) ^ (r / 2) / (r / 2)) * (‖z₀‖ + r) *
              (2 * (k : ℝ) + 1) ^ (-(1 + r / 2)) := by
            rw [one_mul, hterm2]
            gcongr
      _ = (1 + ((2 : ℝ) ^ (r / 2) / (r / 2)) * (‖z₀‖ + r)) *
            (2 * (k : ℝ) + 1) ^ (-(1 + r / 2)) := by ring
  have hg0 : Summable fun k : ℕ ↦ g k z₀ := by
    refine ((summable_rpow_two_mul_add_one (z₀.re + 1) (by linarith)).mul_left ‖z₀‖).of_norm_bounded
      fun k ↦ ?_
    rw [show -(z₀.re + 1) = -z₀.re - 1 by ring]
    simpa [g] using norm_cpow_pair_sub_le hz₀_re le_rfl k
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball z₀ r).isPreconnected hg hg' hball hg0 hball
  exact hmain.differentiableAt.differentiableWithinAt

private lemma alternatingZetaSeries_eq_dirichletEta_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    alternatingZetaSeries z = dirichletEta z := by
  have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
  rw [dirichletEta_eq_of_ne_one hz1, zeta_eq_tsum_one_div_nat_add_one_cpow hz]
  let f : ℕ → ℂ := fun n ↦ 1 / ((n + 1 : ℂ) ^ z)
  have hsum : Summable f := by
    have hb : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ (-z.re) := by
      have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-z.re) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _), one_div] using Real.summable_nat_rpow_inv.2 hz
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h0
    refine hb.of_norm_bounded fun n ↦ ?_
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    dsimp [f]
    rw [norm_div, norm_one, show ((n + 1 : ℂ)) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos hn, one_div, ← Real.rpow_neg hn.le]
  have hodd : Summable fun k : ℕ ↦ f (2 * k + 1) :=
    hsum.comp_injective fun a b hab ↦ by omega
  have heven : Summable fun k : ℕ ↦ f (2 * k) :=
    hsum.comp_injective fun a b hab ↦ by omega
  change alternatingZetaSeries z = (1 - (2 : ℂ) ^ (1 - z)) * ∑' n : ℕ, f n
  have hodd_eq : (∑' k : ℕ, f (2 * k + 1)) = (2 : ℂ) ^ (-z) * ∑' n : ℕ, f n := by
    rw [← hsum.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp [f]
    have hcast : (((2 * k + 1 : ℕ) + 1 : ℂ)) = ((2 : ℝ) : ℂ) * ((k + 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, ofReal_mul_cpow zero_le_two, cpow_neg, one_div, one_div, mul_inv,
      Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  have h2pow : (2 : ℂ) ^ (1 - z) = 2 * (2 : ℂ) ^ (-z) := by
    rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]
  have halg (x y : ℂ) : (x + y) - 2 * y = x - y := by ring
  rw [sub_mul, one_mul, h2pow, mul_assoc (2 : ℂ) ((2 : ℂ) ^ (-z)) _, ← hodd_eq,
    ← tsum_even_add_odd_nat hsum, halg, ← heven.tsum_sub hodd]
  dsimp [alternatingZetaSeries]
  refine tsum_congr fun k ↦ ?_
  dsimp [f]
  have h1c : ((2 * k + 1 : ℝ) : ℂ) = ((2 * k : ℕ) + 1 : ℂ) := by push_cast; ring
  have h2c : ((2 * k + 2 : ℝ) : ℂ) = ((2 * k + 1 : ℕ) + 1 : ℂ) := by push_cast; ring
  rw [h1c, h2c, cpow_neg, cpow_neg, one_div, one_div]

private lemma one_sub_two_cpow_mul_riemannZeta_eq_alternating {s : ℝ} (hs0 : 0 < s) (hs1 : s ≠ 1) :
    (1 - (2 : ℂ) ^ (1 - (s : ℂ))) * riemannZeta (s : ℂ) = alternatingZetaSeries (s : ℂ) := by
  let Ω : Set ℂ := {z : ℂ | 0 < z.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      subst hb'; simpa using hy'
    · have h1 : 0 < a * x.re := mul_pos ha' hx'
      have h2 : 0 ≤ b * y.re := mul_nonneg hb hy'.le
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), alternatingZetaSeries z = dirichletEta z := by
    rw [frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨V, hV_open, h2V, hVU⟩ := hU
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open 2 h2V
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by norm_num)
    let z₀ : ℂ := ((2 + δ : ℝ) : ℂ)
    have hz₀_gt : 1 < z₀.re := by
      simp only [z₀, ofReal_add, ofReal_ofNat, add_re, ofReal_re, re_ofNat]
      linarith
    refine ⟨z₀, hVU ⟨hball ?_, ?_⟩, alternatingZetaSeries_eq_dirichletEta_of_one_lt_re hz₀_gt⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show z₀ - 2 = (δ : ℂ) by dsimp [z₀]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε_pos)
    · intro hEq
      have := congrArg Complex.re hEq
      simp only [z₀, ofReal_add, ofReal_ofNat, add_re, ofReal_re, re_ofNat] at this
      linarith
  have heq :=
    (differentiableOn_alternatingZetaSeries.analyticOnNhd
      hΩ_open).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_dirichletEta.mono (Set.subset_univ Ω)) hΩ_conv.isPreconnected
      (by change (0 : ℝ) < (2 : ℂ).re; simp) hfreq (by change (0 : ℝ) < (s : ℂ).re; simpa using hs0)
  have hs1_c : (s : ℂ) ≠ 1 := by exact_mod_cast hs1
  rw [← dirichletEta_eq_of_ne_one hs1_c]
  exact heq.symm

private noncomputable def alternatingExpTerm (s : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ((2 * k + 1 : ℝ) : ℂ) ^ (-(s : ℂ)) * Complex.exp (-((2 * k + 1 : ℝ) * (t : ℂ))) -
    ((2 * k + 2 : ℝ) : ℂ) ^ (-(s : ℂ)) * Complex.exp (-((2 * k + 2 : ℝ) * (t : ℂ)))

private lemma norm_alternatingExpTerm_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {t : ℝ}
    (ht : 0 ≤ t) (k : ℕ) :
    ‖alternatingExpTerm s k t‖ ≤ (s + 1) * (2 * (k : ℝ) + 1) ^ (-s - 1) := by
  have ha_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hb_pos : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have hab : 2 * (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 2 := by linarith
  have hval_nonneg : 0 ≤ (2 * (k : ℝ) + 1) ^ (-s) * Real.exp (-(2 * (k : ℝ) + 1) * t) -
      (2 * (k : ℝ) + 2) ^ (-s) * Real.exp (-(2 * (k : ℝ) + 2) * t) :=
    sub_nonneg.mpr (mul_le_mul
      (Real.rpow_le_rpow_of_nonpos ha_pos hab (by linarith))
      (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_pos _).le (by positivity))
  have hcast : alternatingExpTerm s k t =
      (((2 * (k : ℝ) + 1) ^ (-s) * Real.exp (-(2 * (k : ℝ) + 1) * t) -
        (2 * (k : ℝ) + 2) ^ (-s) * Real.exp (-(2 * (k : ℝ) + 2) * t) : ℝ) : ℂ) := by
    dsimp [alternatingExpTerm]
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow ha_pos.le, Complex.ofReal_cpow hb_pos.le,
      Complex.ofReal_exp, Complex.ofReal_exp]
    push_cast; ring_nf
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg hval_nonneg]
  have h1 : (2 * (k : ℝ) + 1) ^ (-s) - (2 * (k : ℝ) + 2) ^ (-s) ≤
      s * (2 * (k : ℝ) + 1) ^ (-s - 1) := by
    have hc := norm_cpow_pair_sub_le (z := (s : ℂ)) (σ := s) hs0 le_rfl k
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow ha_pos.le, ← Complex.ofReal_cpow hb_pos.le,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha_pos hab (by linarith))),
      Real.norm_of_nonneg hs0.le] at hc
    simpa using hc
  have h2 : Real.exp (-(2 * (k : ℝ) + 1) * t) - Real.exp (-(2 * (k : ℝ) + 2) * t) ≤
      (2 * (k : ℝ) + 1) ^ (-1 : ℝ) := by
    have hexp_t : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have hsub_exp : Real.exp (-(2 * (k : ℝ) + 1) * t) - Real.exp (-(2 * (k : ℝ) + 2) * t) =
        Real.exp (-(2 * (k : ℝ) + 1) * t) * (1 - Real.exp (-t)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have hat_le : (2 * (k : ℝ) + 1) * t ≤ Real.exp ((2 * (k : ℝ) + 1) * t) := by
      linarith [Real.add_one_le_exp ((2 * (k : ℝ) + 1) * t)]
    have hmul_le : Real.exp (-(2 * (k : ℝ) + 1) * t) * t ≤ (2 * (k : ℝ) + 1)⁻¹ := by
      rw [show -(2 * (k : ℝ) + 1) * t = -((2 * (k : ℝ) + 1) * t) by ring, Real.exp_neg,
        inv_mul_eq_div, div_le_iff₀ (Real.exp_pos ((2 * (k : ℝ) + 1) * t)),
        le_inv_mul_iff₀ ha_pos]
      linarith
    calc
      Real.exp (-(2 * (k : ℝ) + 1) * t) - Real.exp (-(2 * (k : ℝ) + 2) * t)
          = Real.exp (-(2 * (k : ℝ) + 1) * t) * (1 - Real.exp (-t)) := hsub_exp
      _ ≤ Real.exp (-(2 * (k : ℝ) + 1) * t) * t :=
          mul_le_mul_of_nonneg_left hexp_t (Real.exp_pos _).le
      _ ≤ (2 * (k : ℝ) + 1)⁻¹ := hmul_le
      _ = (2 * (k : ℝ) + 1) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
  have hsplit :
      (2 * (k : ℝ) + 1) ^ (-s) * Real.exp (-(2 * (k : ℝ) + 1) * t) -
        (2 * (k : ℝ) + 2) ^ (-s) * Real.exp (-(2 * (k : ℝ) + 2) * t) =
      Real.exp (-(2 * (k : ℝ) + 1) * t) *
        ((2 * (k : ℝ) + 1) ^ (-s) - (2 * (k : ℝ) + 2) ^ (-s)) +
      (2 * (k : ℝ) + 2) ^ (-s) *
        (Real.exp (-(2 * (k : ℝ) + 1) * t) - Real.exp (-(2 * (k : ℝ) + 2) * t)) := by ring
  have hexp_le1 : Real.exp (-(2 * (k : ℝ) + 1) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hb_le_a : (2 * (k : ℝ) + 2) ^ (-s) ≤ (2 * (k : ℝ) + 1) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos ha_pos hab (by linarith)
  have hpow_add : (2 * (k : ℝ) + 1) ^ (-s) * (2 * (k : ℝ) + 1) ^ (-1 : ℝ) =
      (2 * (k : ℝ) + 1) ^ (-s - 1) := by
    rw [← Real.rpow_add ha_pos]
    congr 1
  have hterm1 : Real.exp (-(2 * (k : ℝ) + 1) * t) *
      ((2 * (k : ℝ) + 1) ^ (-s) - (2 * (k : ℝ) + 2) ^ (-s)) ≤
      1 * (s * (2 * (k : ℝ) + 1) ^ (-s - 1)) :=
    mul_le_mul hexp_le1 h1 (sub_nonneg.mpr hb_le_a) zero_le_one
  have hterm2 : (2 * (k : ℝ) + 2) ^ (-s) *
      (Real.exp (-(2 * (k : ℝ) + 1) * t) - Real.exp (-(2 * (k : ℝ) + 2) * t)) ≤
      (2 * (k : ℝ) + 1) ^ (-s) * (2 * (k : ℝ) + 1) ^ (-1 : ℝ) :=
    mul_le_mul hb_le_a h2 (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) (by positivity)
  rw [hsplit]
  calc
    Real.exp (-(2 * (k : ℝ) + 1) * t) *
        ((2 * (k : ℝ) + 1) ^ (-s) - (2 * (k : ℝ) + 2) ^ (-s)) +
      (2 * (k : ℝ) + 2) ^ (-s) *
        (Real.exp (-(2 * (k : ℝ) + 1) * t) - Real.exp (-(2 * (k : ℝ) + 2) * t))
        ≤ 1 * (s * (2 * (k : ℝ) + 1) ^ (-s - 1)) +
            (2 * (k : ℝ) + 1) ^ (-s) * (2 * (k : ℝ) + 1) ^ (-1 : ℝ) :=
          add_le_add hterm1 hterm2
    _ = (s + 1) * (2 * (k : ℝ) + 1) ^ (-s - 1) := by rw [one_mul, hpow_add]; ring

private lemma tendsto_polylog_sub_two_cpow_mul_polylog {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Tendsto
      (fun t : ℝ ↦
        polylog (s : ℂ) (Complex.exp (-(t : ℂ))) -
          (2 : ℂ) ^ (1 - (s : ℂ)) * polylog (s : ℂ) (Complex.exp (-(2 * (t : ℂ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - (2 : ℂ) ^ (1 - (s : ℂ))) * riemannZeta (s : ℂ))) := by
  have hu : Summable fun k : ℕ ↦ (s + 1) * (2 * (k : ℝ) + 1) ^ (-(s + 1)) :=
    (summable_rpow_two_mul_add_one (s + 1) (by linarith)).mul_left (s + 1)
  have hg_cont : ∀ k : ℕ, ContinuousOn (alternatingExpTerm s k) (Set.Ici (0 : ℝ)) := fun k ↦ by
    refine Continuous.continuousOn ?_
    change Continuous fun t : ℝ ↦ alternatingExpTerm s k t
    dsimp [alternatingExpTerm]
    refine (continuous_const.mul (Complex.continuous_exp.comp ?_)).sub
      (continuous_const.mul (Complex.continuous_exp.comp ?_))
    · exact (continuous_const.mul Complex.continuous_ofReal).neg
    · exact (continuous_const.mul Complex.continuous_ofReal).neg
  have hcont : ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, alternatingExpTerm s k t) (Set.Ici (0 : ℝ)) :=
    continuousOn_tsum hg_cont hu fun k t ht ↦ by
      have hle := norm_alternatingExpTerm_le hs0 hs1 ht k
      have hexp : -(s + 1) = -s - 1 := by ring
      rwa [hexp]
  have hlim0 : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, alternatingExpTerm s k t) (𝓝[>] (0 : ℝ))
      (𝓝 ((1 - (2 : ℂ) ^ (1 - (s : ℂ))) * riemannZeta (s : ℂ))) := by
    have hwithin : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, alternatingExpTerm s k t) (𝓝[>] (0 : ℝ))
        (𝓝 (∑' k : ℕ, alternatingExpTerm s k 0)) :=
      (hcont.continuousWithinAt (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hg0_eq : (∑' k : ℕ, alternatingExpTerm s k 0) = alternatingZetaSeries (s : ℂ) :=
      tsum_congr fun k ↦ by
        dsimp [alternatingExpTerm, alternatingZetaSeries]
        simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one]
    rw [hg0_eq, ← one_sub_two_cpow_mul_riemannZeta_eq_alternating hs0 hs1.ne] at hwithin
    exact hwithin
  refine hlim0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Set.mem_Ioi] at ht
  have hnorm1 : ‖Complex.exp (-(t : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]; linarith
  have hnorm2 : ‖Complex.exp (-(2 * (t : ℂ)))‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Real.exp_lt_one_iff]; linarith
  let f1 : ℕ → ℂ := fun n ↦ (Complex.exp (-(t : ℂ))) ^ (n + 1) / ((n + 1 : ℂ) ^ (s : ℂ))
  have hsum1 : Summable f1 := summable_polylog_term (s : ℂ) hnorm1
  have hsum2 := summable_polylog_term (s : ℂ) hnorm2
  have heven : Summable fun k : ℕ ↦ f1 (2 * k) :=
    hsum1.comp_injective fun a b hab ↦ by omega
  have hodd : Summable fun k : ℕ ↦ f1 (2 * k + 1) :=
    hsum1.comp_injective fun a b hab ↦ by omega
  change (∑' k : ℕ, alternatingExpTerm s k t) =
    (∑' n : ℕ, f1 n) - (2 : ℂ) ^ (1 - (s : ℂ)) * polylog (s : ℂ) (Complex.exp (-(2 * (t : ℂ))))
  have hodd_eq :
      (∑' k : ℕ, f1 (2 * k + 1)) =
        (2 : ℂ) ^ (-(s : ℂ)) * ∑' k : ℕ,
          (Complex.exp (-(2 * (t : ℂ)))) ^ (k + 1) / ((k + 1 : ℂ) ^ (s : ℂ)) := by
    rw [← hsum2.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp [f1]
    have hcast : (((2 * k + 1 : ℕ) + 1 : ℂ)) = ((2 : ℝ) : ℂ) * ((k + 1 : ℝ) : ℂ) := by
      push_cast; ring
    have hexp_eq : (Complex.exp (-(t : ℂ))) ^ ((2 * k + 1 : ℕ) + 1) =
        (Complex.exp (-(2 * (t : ℂ)))) ^ (k + 1) := by
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      congr 1; push_cast; ring
    rw [hexp_eq, hcast, ofReal_mul_cpow zero_le_two, cpow_neg,
      Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
    ring
  have h2pow : (2 : ℂ) ^ (1 - (s : ℂ)) = 2 * (2 : ℂ) ^ (-(s : ℂ)) := by
    rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]
  have halg (x y : ℂ) : (x + y) - 2 * y = x - y := by ring
  rw [polylog_def, h2pow, mul_assoc (2 : ℂ) ((2 : ℂ) ^ (-(s : ℂ))) _,
    ← hodd_eq, ← tsum_even_add_odd_nat hsum1, halg, ← heven.tsum_sub hodd]
  refine tsum_congr fun k ↦ ?_
  dsimp [alternatingExpTerm, f1]
  have h1c : ((2 * k + 1 : ℝ) : ℂ) = ((2 * k : ℕ) + 1 : ℂ) := by push_cast; ring
  have h2c : ((2 * k + 2 : ℝ) : ℂ) = ((2 * k + 1 : ℕ) + 1 : ℂ) := by push_cast; ring
  have hexp1 : (Complex.exp (-(t : ℂ))) ^ ((2 * k : ℕ) + 1) =
      Complex.exp (-((2 * k + 1 : ℝ) * (t : ℂ))) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have hexp2 : (Complex.exp (-(t : ℂ))) ^ ((2 * k + 1 : ℕ) + 1) =
      Complex.exp (-((2 * k + 2 : ℝ) * (t : ℂ))) := by
    rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [h1c, h2c, hexp1, hexp2, cpow_neg, cpow_neg]
  congr 1
  · rw [div_eq_inv_mul]
    congr 2
    push_cast; ring
  · rw [div_eq_inv_mul]
    congr 2
    push_cast; ring

/-! ### Upward Induction on the Open Half-Disc -/

private noncomputable def singularRemainder (s : ℝ) (μ : ℂ) : ℂ :=
  polylog (s : ℂ) (Complex.exp μ) -
    (Complex.Gamma (1 - (s : ℂ)) * (-μ) ^ ((s : ℂ) - 1) + zetaPowerSeries s μ)

private lemma hasDerivAt_singularRemainder {s : ℝ} (hs1 : s ≠ 1) {μ : ℂ} (hμ_re : μ.re < 0)
    (hμ_norm : ‖μ‖ < 2 * Real.pi) :
    HasDerivAt (singularRemainder s) (singularRemainder (s - 1) μ) μ := by
  have h1 : HasDerivAt (fun z ↦ polylog (s : ℂ) (Complex.exp z))
      (polylog ((s : ℂ) - 1) (Complex.exp μ)) μ :=
    hasDerivAt_polylog_exp (s : ℂ) hμ_re
  have hcpow : HasDerivAt (fun z : ℂ ↦ (-z) ^ ((s : ℂ) - 1))
      (((s : ℂ) - 1) * (-μ) ^ (((s : ℂ) - 1) - 1) * (-1)) μ := by
    simpa using ((hasDerivAt_id μ).neg.cpow_const (Or.inl (by simp [hμ_re])))
  have h2 : HasDerivAt (fun z : ℂ ↦ Complex.Gamma (1 - (s : ℂ)) * (-z) ^ ((s : ℂ) - 1))
      (Complex.Gamma (1 - ((s - 1 : ℝ) : ℂ)) * (-μ) ^ (((s - 1 : ℝ) : ℂ) - 1)) μ := by
    refine (hcpow.const_mul (Complex.Gamma (1 - (s : ℂ)))).congr_deriv ?_
    have h1s : 1 - (s : ℂ) ≠ 0 := by
      intro h
      apply hs1
      have := congrArg Complex.re h
      simp at this
      linarith
    have hΓ : Complex.Gamma (1 - ((s - 1 : ℝ) : ℂ)) =
        (1 - (s : ℂ)) * Complex.Gamma (1 - (s : ℂ)) := by
      have heq : 1 - ((s - 1 : ℝ) : ℂ) = (1 - (s : ℂ)) + 1 := by push_cast; ring
      rw [heq, Complex.Gamma_add_one (1 - (s : ℂ)) h1s]
    rw [hΓ]
    have hexp : (((s : ℂ) - 1) - 1) = ((s - 1 : ℝ) : ℂ) - 1 := by push_cast; ring
    rw [hexp]
    ring
  have h3 := hasDerivAt_zetaPowerSeries s hμ_norm
  have htot := h1.sub (h2.add h3)
  refine htot.congr_deriv ?_
  dsimp [singularRemainder]
  have hs_eq : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hs_eq]

private lemma singularRemainder_eq_zero_of_lt_zero {s : ℝ} (hs : s < 0) {μ : ℂ}
    (hμ_re : μ.re < 0) (hμ_norm : ‖μ‖ < 2 * Real.pi) :
    singularRemainder s μ = 0 := by
  let α : ℝ := 1 - s
  have hα : 1 < α := by dsimp [α]; linarith
  have h1α : 1 - (α : ℂ) = (s : ℂ) := by dsimp [α]; push_cast; ring
  have hnα : -(α : ℂ) = (s : ℂ) - 1 := by dsimp [α]; push_cast; ring
  change polylog (s : ℂ) (Complex.exp μ) -
    (Complex.Gamma (1 - (s : ℂ)) * (-μ) ^ ((s : ℂ) - 1) +
      ∑' k : ℕ, riemannZeta ((s : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k) = 0
  rw [← hnα, ← h1α,
    polylog_one_sub_exp_eq_Gamma_add_tsum hα hμ_re hμ_norm,
    sub_sub_cancel 1 (α : ℂ), sub_self]

private lemma singularRemainder_eq_zero_of_re_lt_zero :
    ∀ (m : ℕ) {s : ℝ}, s < (m : ℝ) → (∀ n : ℕ, s ≠ n) →
      ∀ {μ : ℂ}, μ.re < 0 → ‖μ‖ < 2 * Real.pi → singularRemainder s μ = 0
  | 0, s, hs0, _, μ, hμ_re, hμ_norm => by
    simp only [Nat.cast_zero] at hs0
    exact singularRemainder_eq_zero_of_lt_zero hs0 hμ_re hμ_norm
  | m + 1, s, hsm, hs_nat, μ, hμ_re, hμ_norm => by
    by_cases hs0 : s < 0
    · exact singularRemainder_eq_zero_of_lt_zero hs0 hμ_re hμ_norm
    push Not at hs0
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm (by simpa using hs_nat 0))
    have hs1_ne : s ≠ 1 := by simpa using hs_nat 1
    have hsm1 : s - 1 < (m : ℝ) := by push_cast at hsm; linarith
    have hs1_nat : ∀ n : ℕ, s - 1 ≠ n := fun n hn ↦ by
      have : s = ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact hs_nat (n + 1) this
    let Ω : Set ℂ := {z : ℂ | z.re < 0} ∩ Metric.ball (0 : ℂ) (2 * Real.pi)
    have hΩ_open : IsOpen Ω :=
      (isOpen_lt Complex.continuous_re continuous_const).inter Metric.isOpen_ball
    have hΩ_conv : Convex ℝ Ω := by
      refine Convex.inter ?_ (convex_ball (0 : ℂ) (2 * Real.pi))
      intro x hx y hy a b ha hb hab
      change (a • x + b • y).re < 0
      have hx' : x.re < 0 := hx
      have hy' : y.re < 0 := hy
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb' : b = 1 := by linarith
        subst hb'; simpa using hy'
      · have h1 : a * x.re < 0 := mul_neg_of_pos_of_neg ha' hx'
        have h2 : b * y.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hy'.le
        linarith
    have hderiv0 : ∀ z ∈ Ω, HasDerivAt (singularRemainder s) 0 z := fun z hz ↦ by
      have hzn : ‖z‖ < 2 * Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      have hd := hasDerivAt_singularRemainder hs1_ne hz.1 hzn
      rwa [singularRemainder_eq_zero_of_re_lt_zero m hsm1 hs1_nat hz.1 hzn] at hd
    obtain ⟨C, hC⟩ := hΩ_open.exists_is_const_of_deriv_eq_zero hΩ_conv.isPreconnected
      (fun z hz ↦ (hderiv0 z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hderiv0 z hz).deriv)
    have hC0 : C = 0 := by
      have hIoo : Set.Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT Real.pi_pos
      have hconst1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), singularRemainder s (-(t : ℂ)) = C := by
        filter_upwards [hIoo] with t ht
        refine hC (x := -(t : ℂ)) ⟨?_, ?_⟩
        · simp [ht.1]
        · rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg ht.1.le]
          linarith [ht.2, Real.pi_pos]
      have harg_lim : Tendsto (fun t : ℝ ↦ -(t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Tendsto (fun t : ℝ ↦ -(t : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℂ))) :=
          (Complex.continuous_ofReal.neg).continuousAt.tendsto
        simpa using hc.mono_left nhdsWithin_le_nhds
      have hzeta_lim : Tendsto (fun t : ℝ ↦ zetaPowerSeries s (-(t : ℂ))) (𝓝[>] (0 : ℝ))
          (𝓝 (riemannZeta (s : ℂ))) := by
        rw [← zetaPowerSeries_zero s]
        exact (continuousAt_zetaPowerSeries s (by simpa using two_pi_pos)).tendsto.comp harg_lim
      rcases lt_trichotomy 1 s with hs_gt1 | rfl | hs_lt1
      · have hpoly_lim : Tendsto (fun t : ℝ ↦ polylog (s : ℂ) (Complex.exp (-(t : ℂ))))
            (𝓝[>] (0 : ℝ)) (𝓝 (riemannZeta (s : ℂ))) := by
          rw [← polylog_one_eq_riemannZeta hs_gt1]
          have hexp_lim : Tendsto (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) (𝓝[>] (0 : ℝ))
              (𝓝[Metric.closedBall 0 1] 1) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · have hc := Complex.continuous_exp.continuousAt.tendsto.comp harg_lim
              simpa only [Function.comp_def, Complex.exp_zero] using hc
            · filter_upwards [self_mem_nhdsWithin] with t ht
              rw [Set.mem_Ioi] at ht
              rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp, Complex.neg_re,
                Complex.ofReal_re]
              exact Real.exp_le_one_iff.mpr (by linarith)
          exact ((continuousOn_polylog_closedBall hs_gt1).continuousWithinAt
            (by simp)).tendsto.comp hexp_lim
        have hsing_lim : Tendsto
            (fun t : ℝ ↦ Complex.Gamma (1 - (s : ℂ)) * (-(-(t : ℂ))) ^ ((s : ℂ) - 1))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hrpow : Tendsto (fun t : ℝ ↦ t ^ (s - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc : ContinuousAt (fun t : ℝ ↦ t ^ (s - 1)) 0 :=
              (continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hs_gt1.le)).continuousAt
            have ht0 := hc.tendsto
            rw [Real.zero_rpow (by linarith)] at ht0
            exact ht0.mono_left nhdsWithin_le_nhds
          have hcpow : Tendsto (fun t : ℝ ↦ (-(-(t : ℂ))) ^ ((s : ℂ) - 1))
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hrpow
            simp only [Complex.ofReal_zero] at hc
            refine hc.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            rw [Set.mem_Ioi] at ht
            dsimp [Function.comp]
            rw [neg_neg, Complex.ofReal_cpow ht.le]
            push_cast; rfl
          simpa using hcpow.const_mul (Complex.Gamma (1 - (s : ℂ)))
        have hrem_lim : Tendsto (fun t : ℝ ↦ singularRemainder s (-(t : ℂ)))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h := hpoly_lim.sub (hsing_lim.add hzeta_lim)
          simpa [singularRemainder] using h
        exact tendsto_nhds_unique (tendsto_const_nhds.congr'
          (hconst1.mono fun _ h ↦ h.symm)) hrem_lim
      · exact False.elim (hs1_ne rfl)
      · have hconst2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), singularRemainder s (-(2 * (t : ℂ))) = C := by
          filter_upwards [hIoo] with t ht
          refine hC (x := -(2 * (t : ℂ))) ⟨?_, ?_⟩
          · simp [ht.1]
          · rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_mul, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg ht.1.le]
            linarith [ht.2]
        have harg2_lim : Tendsto (fun t : ℝ ↦ -(2 * (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Tendsto (fun t : ℝ ↦ -(2 * (t : ℂ))) (𝓝 (0 : ℝ)) (𝓝 (-(2 * (0 : ℂ)))) :=
            (continuous_const.mul Complex.continuous_ofReal).neg.continuousAt.tendsto
          simpa using hc.mono_left nhdsWithin_le_nhds
        have hzeta2_lim : Tendsto (fun t : ℝ ↦ zetaPowerSeries s (-(2 * (t : ℂ))))
            (𝓝[>] (0 : ℝ)) (𝓝 (riemannZeta (s : ℂ))) := by
          rw [← zetaPowerSeries_zero s]
          exact (continuousAt_zetaPowerSeries s (by simpa using two_pi_pos)).tendsto.comp harg2_lim
        have hpoly_diff := tendsto_polylog_sub_two_cpow_mul_polylog hs_pos hs_lt1
        have hzeta_diff : Tendsto
            (fun t : ℝ ↦
              zetaPowerSeries s (-(t : ℂ)) -
                (2 : ℂ) ^ (1 - (s : ℂ)) * zetaPowerSeries s (-(2 * (t : ℂ))))
            (𝓝[>] (0 : ℝ))
            (𝓝 ((1 - (2 : ℂ) ^ (1 - (s : ℂ))) * riemannZeta (s : ℂ))) := by
          have h := hzeta_lim.sub (hzeta2_lim.const_mul ((2 : ℂ) ^ (1 - (s : ℂ))))
          simpa [sub_mul] using h
        have hsing_cancel : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            Complex.Gamma (1 - (s : ℂ)) * (-(-(t : ℂ))) ^ ((s : ℂ) - 1) -
              (2 : ℂ) ^ (1 - (s : ℂ)) *
                (Complex.Gamma (1 - (s : ℂ)) * (-(-(2 * (t : ℂ)))) ^ ((s : ℂ) - 1)) = 0 := by
          filter_upwards [self_mem_nhdsWithin] with t _
          have h2t : 2 * (t : ℂ) = ((2 : ℝ) : ℂ) * (t : ℂ) := by norm_num
          rw [neg_neg, neg_neg, h2t,
            ofReal_mul_cpow zero_le_two, Complex.ofReal_ofNat,
            mul_left_comm ((2 : ℂ) ^ (1 - (s : ℂ))) (Complex.Gamma (1 - (s : ℂ))),
            ← mul_assoc ((2 : ℂ) ^ (1 - (s : ℂ))) ((2 : ℂ) ^ ((s : ℂ) - 1)),
            ← cpow_add _ _ two_ne_zero, sub_add_sub_cancel', sub_self, cpow_zero, one_mul,
            sub_self]
        have hcomb0 : Tendsto
            (fun t : ℝ ↦
              singularRemainder s (-(t : ℂ)) -
                (2 : ℂ) ^ (1 - (s : ℂ)) * singularRemainder s (-(2 * (t : ℂ))))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h := (hpoly_diff.sub hzeta_diff).sub
            ((tendsto_const_nhds (x := (0 : ℂ))).congr' (hsing_cancel.mono fun _ h ↦ h.symm))
          rw [sub_self, sub_zero] at h
          refine h.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          dsimp [singularRemainder]
          ring
        have hcombC : Tendsto
            (fun t : ℝ ↦
              singularRemainder s (-(t : ℂ)) -
                (2 : ℂ) ^ (1 - (s : ℂ)) * singularRemainder s (-(2 * (t : ℂ))))
            (𝓝[>] (0 : ℝ)) (𝓝 ((1 - (2 : ℂ) ^ (1 - (s : ℂ))) * C)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hconst1, hconst2] with t h1 h2
          rw [h1, h2]
          ring
        have hmul0 : (1 - (2 : ℂ) ^ (1 - (s : ℂ))) * C = 0 :=
          tendsto_nhds_unique hcombC hcomb0
        have hfac_ne : 1 - (2 : ℂ) ^ (1 - (s : ℂ)) ≠ 0 := by
          intro h
          have h2eq : (2 : ℂ) ^ (1 - (s : ℂ)) = 1 := (sub_eq_zero.mp h).symm
          have hre := congrArg Complex.re h2eq
          have h2c : (2 : ℂ) ^ (1 - (s : ℂ)) = (((2 : ℝ) ^ (1 - s) : ℝ) : ℂ) := by
            rw [Complex.ofReal_cpow zero_le_two]
            push_cast; rfl
          rw [h2c, Complex.ofReal_re, Complex.one_re] at hre
          have hgt : 1 < (2 : ℝ) ^ (1 - s) := Real.one_lt_rpow one_lt_two (sub_pos.mpr hs_lt1)
          linarith
        exact (mul_eq_zero.mp hmul0).resolve_left hfac_ne
    exact (hC (x := μ) ⟨hμ_re, by simpa [Metric.mem_ball, dist_zero_right] using hμ_norm⟩).trans hC0

/-! ### Main Singular Expansion and Unit-Circle Asymptotics -/

/-- DLMF 25.12.12 singular expansion for `Complex.polylog (β : ℂ) (Complex.exp μ)` on the
punctured half-disc `μ.re ≤ 0`, `μ ≠ 0`, `‖μ‖ < 2 * Real.pi` for all real weights `β > 1` with
`β ∉ ℕ`. -/
theorem polylog_exp_eq_Gamma_add_tsum {β : ℝ} (hβ : 1 < β) (hβ_nat : ∀ n : ℕ, β ≠ n)
    {μ : ℂ} (hμ_re : μ.re ≤ 0) (hμ_ne : μ ≠ 0) (hμ_norm : ‖μ‖ < 2 * Real.pi) :
    polylog (β : ℂ) (Complex.exp μ) =
      Complex.Gamma (1 - (β : ℂ)) * (-μ) ^ ((β : ℂ) - 1) +
        ∑' k : ℕ, riemannZeta ((β : ℂ) - (k : ℂ)) / (k.factorial : ℂ) * μ ^ k := by
  obtain ⟨m, hm⟩ := exists_nat_gt β
  have h_open : ∀ {z : ℂ}, z.re < 0 → ‖z‖ < 2 * Real.pi → singularRemainder β z = 0 :=
    singularRemainder_eq_zero_of_re_lt_zero m hm hβ_nat
  rw [← sub_eq_zero]
  change singularRemainder β μ = 0
  have hIoo : Set.Ioo (0 : ℝ) (2 * Real.pi - ‖μ‖) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (sub_pos.mpr hμ_norm)
  have hzero_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), singularRemainder β (μ - (ε : ℂ)) = 0 := by
    filter_upwards [hIoo] with ε hε
    refine h_open ?_ ?_
    · simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [hε.1]
    · calc
        ‖μ - (ε : ℂ)‖ ≤ ‖μ‖ + ‖(ε : ℂ)‖ := norm_sub_le μ (ε : ℂ)
        _ = ‖μ‖ + ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        _ < 2 * Real.pi := by linarith [hε.2]
  have harg_lim : Tendsto (fun ε : ℝ ↦ μ - (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 μ) := by
    have hc : Tendsto (fun ε : ℝ ↦ μ - (ε : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (μ - (0 : ℂ))) :=
      (continuous_const.sub Complex.continuous_ofReal).continuousAt.tendsto
    simpa using hc.mono_left nhdsWithin_le_nhds
  have hpoly_lim : Tendsto (fun ε : ℝ ↦ polylog (β : ℂ) (Complex.exp (μ - (ε : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (polylog (β : ℂ) (Complex.exp μ))) := by
    have hexp_mem : Complex.exp μ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hμ_re
    have hexp_lim : Tendsto (fun ε : ℝ ↦ Complex.exp (μ - (ε : ℂ))) (𝓝[>] (0 : ℝ))
        (𝓝[Metric.closedBall 0 1] (Complex.exp μ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Complex.continuous_exp.continuousAt.tendsto.comp harg_lim, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Set.mem_Ioi] at hε
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp, Complex.sub_re,
        Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (by linarith)
    exact ((continuousOn_polylog_closedBall hβ).continuousWithinAt hexp_mem).tendsto.comp hexp_lim
  have hsing_lim : Tendsto
      (fun ε : ℝ ↦ Complex.Gamma (1 - (β : ℂ)) * (-(μ - (ε : ℂ))) ^ ((β : ℂ) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.Gamma (1 - (β : ℂ)) * (-μ) ^ ((β : ℂ) - 1))) := by
    have hslit : -μ ∈ Complex.slitPlane := by
      rw [Complex.slitPlane_eq_union]
      by_cases hre0 : μ.re = 0
      · right
        intro him0
        apply hμ_ne
        exact Complex.ext hre0 (by simpa using him0)
      · left
        have hlt : μ.re < 0 := lt_of_le_of_ne hμ_re hre0
        simp [hlt]
    have hcp := (continuousAt_cpow_const (b := (β : ℂ) - 1) hslit).tendsto.comp harg_lim.neg
    exact hcp.const_mul (Complex.Gamma (1 - (β : ℂ)))
  have hzeta_lim : Tendsto (fun ε : ℝ ↦ zetaPowerSeries β (μ - (ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (zetaPowerSeries β μ)) :=
    (continuousAt_zetaPowerSeries β hμ_norm).tendsto.comp harg_lim
  have hrem_lim : Tendsto (fun ε : ℝ ↦ singularRemainder β (μ - (ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (singularRemainder β μ)) :=
    hpoly_lim.sub (hsing_lim.add hzeta_lim)
  exact tendsto_nhds_unique hrem_lim (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm))

/-- Specialization of the DLMF 25.12.12 singular expansion to the unit circle
`w = Complex.exp (Complex.I * θ)` for `1 < β` (`β ∉ ℕ`), `θ ≠ 0`, and `|θ| < 2 * Real.pi`. -/
theorem polylog_exp_I_mul_eq_Gamma_add_tsum {β : ℝ} (hβ : 1 < β) (hβ_nat : ∀ n : ℕ, β ≠ n)
    {θ : ℝ} (hθ_ne : θ ≠ 0) (hθ_abs : |θ| < 2 * Real.pi) :
    polylog (β : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.Gamma (1 - (β : ℂ)) * (-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1) +
        ∑' k : ℕ, riemannZeta ((β : ℂ) - (k : ℂ)) / (k.factorial : ℂ) *
          (Complex.I * (θ : ℂ)) ^ k := by
  have hμ_re : (Complex.I * (θ : ℂ)).re ≤ 0 := by simp
  have hμ_ne : Complex.I * (θ : ℂ) ≠ 0 :=
    mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hθ_ne)
  have hμ_norm : ‖Complex.I * (θ : ℂ)‖ < 2 * Real.pi := by
    simpa [norm_mul, Complex.norm_I, Complex.norm_real] using hθ_abs
  have h := polylog_exp_eq_Gamma_add_tsum hβ hβ_nat hμ_re hμ_ne hμ_norm
  have hneg : -(Complex.I * (θ : ℂ)) = -Complex.I * (θ : ℂ) := by ring
  rwa [hneg] at h

private lemma tendsto_zetaPowerSeries_sub_div (β : ℝ) :
    Tendsto (fun z : ℂ ↦ (zetaPowerSeries β z - riemannZeta (β : ℂ)) / z)
      (𝓝[≠] (0 : ℂ)) (𝓝 (riemannZeta ((β : ℂ) - 1))) := by
  have hd := hasDerivAt_zetaPowerSeries β (μ := 0) (by simpa using two_pi_pos)
  rw [zetaPowerSeries_zero (β - 1), Complex.ofReal_sub, Complex.ofReal_one] at hd
  have hslope := hd.tendsto_slope_zero
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun z _ ↦ ?_)
  simp [zetaPowerSeries_zero, zero_add, smul_eq_mul, div_eq_inv_mul]

/-- Leading small-angle asymptotic of `polylog (β : ℂ) (Complex.exp (Complex.I * θ))` as
`θ → 0` (`θ ≠ 0`) in the regime `1 < β < 2`. -/
theorem polylog_exp_I_mul_asymptotic_lt_two {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) :
    Tendsto
      (fun θ : ℝ ↦
        (polylog (β : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) - riemannZeta (β : ℂ)) /
          ((-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1)))
      (nhdsWithin 0 {0}ᶜ) (nhds (Complex.Gamma (1 - (β : ℂ)))) := by
  have hβ_nat : ∀ n : ℕ, β ≠ n := fun n hn ↦ by
    rcases n with _ | _ | n
    · simp at hn; linarith
    · simp at hn; linarith
    · push_cast at hn; linarith [n.cast_nonneg (α := ℝ)]
  have harg_lim : Tendsto (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) (nhdsWithin 0 {0}ᶜ) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) 0 :=
        (continuous_const.mul Complex.continuous_ofReal).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
  have hslope := (tendsto_zetaPowerSeries_sub_div β).comp harg_lim
  have hratio_lim : Tendsto
      (fun θ : ℝ ↦ (Complex.I * (θ : ℂ)) / ((-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1)))
      (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrpow : Tendsto (fun θ : ℝ ↦ |θ| ^ (2 - β)) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
      have hc : ContinuousAt (fun θ : ℝ ↦ |θ| ^ (2 - β)) 0 :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hβ2.le)).continuousAt
      have ht0 := hc.tendsto
      rw [abs_zero, Real.zero_rpow (by linarith)] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    refine hrpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ_abs : 0 < |θ| := abs_pos.mpr hθ
    have hden_norm : ‖(-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1)‖ = |θ| ^ (β - 1) := by
      rw [show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_real, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hden_norm,
      div_eq_mul_inv, ← Real.rpow_neg hθ_abs.le]
    conv_rhs => lhs; rw [← Real.rpow_one |θ|]
    rw [← Real.rpow_add hθ_abs]
    congr 1; ring
  have hlim : Tendsto
      (fun θ : ℝ ↦
        Complex.Gamma (1 - (β : ℂ)) +
          ((zetaPowerSeries β (Complex.I * (θ : ℂ)) - riemannZeta (β : ℂ)) /
            (Complex.I * (θ : ℂ))) *
            ((Complex.I * (θ : ℂ)) / ((-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1))))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (Complex.Gamma (1 - (β : ℂ)))) := by
    have h := tendsto_const_nhds (x := Complex.Gamma (1 - (β : ℂ))).add (hslope.mul hratio_lim)
    simpa using h
  refine hlim.congr' ?_
  have hIoo : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with θ hθ_int hθ_ne
  have hθ_abs : |θ| < 2 * Real.pi := by
    have := abs_lt.mpr hθ_int
    linarith [Real.pi_pos]
  have hθc_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ_ne
  have hden_ne : (-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hθc_ne))
  have h_exp := polylog_exp_I_mul_eq_Gamma_add_tsum hβ1 hβ_nat hθ_ne hθ_abs
  change polylog (β : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) =
    Complex.Gamma (1 - (β : ℂ)) * (-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1) +
      zetaPowerSeries β (Complex.I * (θ : ℂ)) at h_exp
  rw [h_exp]
  field_simp [hden_ne, hθc_ne, I_ne_zero]
  ring

/-- Leading small-angle asymptotic of `polylog (β : ℂ) (Complex.exp (Complex.I * θ))` as
`θ → 0` (`θ ≠ 0`) in the regime `2 < β` (`β ∉ ℕ`). -/
theorem polylog_exp_I_mul_asymptotic_gt_two {β : ℝ} (hβ : 2 < β) (hβ_nat : ∀ n : ℕ, β ≠ n) :
    Tendsto
      (fun θ : ℝ ↦
        (polylog (β : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) - riemannZeta (β : ℂ)) /
          (Complex.I * (θ : ℂ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (riemannZeta ((β : ℂ) - 1))) := by
  have hβ1 : 1 < β := by linarith
  have harg_lim : Tendsto (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) (nhdsWithin 0 {0}ᶜ) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) 0 :=
        (continuous_const.mul Complex.continuous_ofReal).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
  have hslope := (tendsto_zetaPowerSeries_sub_div β).comp harg_lim
  have hsing_lim : Tendsto
      (fun θ : ℝ ↦
        Complex.Gamma (1 - (β : ℂ)) *
          ((-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1) / (Complex.I * (θ : ℂ))))
      (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    have hratio : Tendsto
        (fun θ : ℝ ↦ ((-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1) / (Complex.I * (θ : ℂ))))
        (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrpow : Tendsto (fun θ : ℝ ↦ |θ| ^ (β - 2)) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
        have hc : ContinuousAt (fun θ : ℝ ↦ |θ| ^ (β - 2)) 0 :=
          (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr (by linarith))).continuousAt
        have ht0 := hc.tendsto
        rw [abs_zero, Real.zero_rpow (by linarith)] at ht0
        exact ht0.mono_left nhdsWithin_le_nhds
      refine hrpow.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ_abs : 0 < |θ| := abs_pos.mpr hθ
      have hnum_norm : ‖(-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1)‖ = |θ| ^ (β - 1) := by
        rw [show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_real, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
      rw [norm_div, hnum_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, div_eq_mul_inv, ← Real.rpow_neg_one |θ|, ← Real.rpow_add hθ_abs]
      congr 1; ring
    simpa using hratio.const_mul (Complex.Gamma (1 - (β : ℂ)))
  have hlim : Tendsto
      (fun θ : ℝ ↦
        Complex.Gamma (1 - (β : ℂ)) *
          ((-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1) / (Complex.I * (θ : ℂ))) +
          (zetaPowerSeries β (Complex.I * (θ : ℂ)) - riemannZeta (β : ℂ)) /
            (Complex.I * (θ : ℂ)))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (riemannZeta ((β : ℂ) - 1))) := by
    have h := hsing_lim.add hslope
    simpa using h
  refine hlim.congr' ?_
  have hIoo : Set.Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with θ hθ_int hθ_ne
  have hθ_abs : |θ| < 2 * Real.pi := by
    have := abs_lt.mpr hθ_int
    linarith [Real.pi_pos]
  have hθc_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ_ne
  have h_exp := polylog_exp_I_mul_eq_Gamma_add_tsum hβ1 hβ_nat hθ_ne hθ_abs
  change polylog (β : ℂ) (Complex.exp (Complex.I * (θ : ℂ))) =
    Complex.Gamma (1 - (β : ℂ)) * (-Complex.I * (θ : ℂ)) ^ ((β : ℂ) - 1) +
      zetaPowerSeries β (Complex.I * (θ : ℂ)) at h_exp
  rw [h_exp]
  field_simp [hθc_ne, I_ne_zero]
  ring

end Complex
