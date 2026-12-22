module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.LiouvilleEnergy

import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics.NevaiWeak
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Block Lower Bounds for Liouville-Transformed Jacobi Functions

Establishes uniform `Ω(n⁻¹)` lower bounds for the Liouville–Sonin energy
`Polynomial.jacobiLiouvilleEnergy α β n` on `[c₀ / n, π - c₀ / n]` and uniform `Ω(n⁻²)` lower
bounds for the squared `L²` integral `∫ θ in a..b, liouvilleJacobi α β n θ ^ 2` across arbitrary
`1 / n`-blocks `[a, b] ⊆ [c₀ / n, π / 2]` (`-1 < α`, `-1 < β`), proved under standard Lean axioms
via Grönwall energy propagation from the interior Nevai–arcsine bulk and smooth-bump integration
by parts.

## Main declarations

* `Polynomial.integral_liouvilleJacobi_sq_eq`:
  cosine-substitution identity relating `∫ θ in a..b, liouvilleJacobi α β n θ ^ 2` to the
  weighted `L²` integral of `jacobiPoly ℝ α β n` on `[cos b, cos a]`.
* `Polynomial.exists_const_div_le_jacobiLiouvilleEnergy`:
  uniform `Ω(n⁻¹)` lower bound on `jacobiLiouvilleEnergy α β n` across `[c₀ / n, π - c₀ / n]`
  together with `Θ(n²)` bounds on `jacobiLiouvilleQ α β n`.
* `Polynomial.exists_const_sq_le_integral_liouvilleJacobi_sq`:
  uniform `Ω(n⁻²)` lower bound for `∫ θ in a..b, liouvilleJacobi α β n θ ^ 2` on every
  `1 / n`-block `[a, b] ⊆ [c₀ / n, π / 2]`.
* `Polynomial.integral_liouvilleJacobi_sq_chebyshev_first`:
  exact evaluation of `∫ θ in 0..(π / 2), liouvilleJacobi (-1 / 2) (-1 / 2) 1 θ ^ 2 = π / 16`
  and `∫ θ in a..b, liouvilleJacobi (-1 / 2) (-1 / 2) 0 θ ^ 2 = b - a`.

## References

* Leonardo Cunha, Gauthier Gidel, Fabian Pedregosa, Damien Scieur, Courtney Paquette, *Only
  Tails Matter: Average-Case Universality and Robustness in the Convex Regime*, arXiv:2206.09901
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Polynomial

/-! ### Cosine substitution and uniform lower bound on Liouville energy -/

private lemma sin_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])

private lemma cos_half_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

private lemma sin_half_ge_div_pi {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    θ / Real.pi ≤ Real.sin (θ / 2) := by
  calc θ / Real.pi = 2 / Real.pi * (θ / 2) := by field_simp [Real.pi_ne_zero]
    _ ≤ Real.sin (θ / 2) := Real.mul_le_sin (div_nonneg h0 zero_le_two) (by linarith)

/-- Cosine-substitution identity relating the `L²` integral of the Liouville-transformed Jacobi
function `liouvilleJacobi α β n` over `[a, b] ⊆ (0, π)` to the weighted `L²` integral of
`jacobiPoly ℝ α β n` over `[cos b, cos a]`. -/
theorem integral_liouvilleJacobi_sq_eq (α β : ℝ) (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    ∫ θ in a..b, liouvilleJacobi α β n θ ^ 2 =
      (2 : ℝ) ^ (-(α + β + 1)) *
        ∫ x in (Real.cos b)..(Real.cos a),
          (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2
  have hsubst := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := g)
    (a := a) (b := b) Real.continuous_cos.continuousOn
    (fun θ _ ↦ Real.hasDerivAt_cos θ) (fun θ hθ ↦ by
      rw [min_eq_left hab, max_eq_right hab] at hθ
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi
        (ha.trans hθ.1) (hθ.2.trans hb)).le)
  have hcon : ∫ θ in a..b, liouvilleJacobi α β n θ ^ 2 =
      (2 : ℝ) ^ (-(α + β + 1)) * ∫ θ in a..b, Real.sin θ * g (Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ ↦ ?_)
    rw [uIoc_of_le hab] at hθ
    have hθI : θ ∈ Ioo 0 Real.pi := ⟨ha.trans hθ.1, hθ.2.trans_lt hb⟩
    have hs_pos := sin_half_pos_of_mem_Ioo hθI
    have hc_pos := cos_half_pos_of_mem_Ioo hθI
    have hp1 : (1 - Real.cos θ) ^ α = (2 : ℝ) ^ α * Real.sin (θ / 2) ^ (2 * α) := by
      have h := Real.cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
      rw [show 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (θ / 2)],
        Real.mul_rpow two_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hs_pos.le, mul_comm 2 α]
      congr 2; push_cast; ring
    have hp2 : (1 + Real.cos θ) ^ β = (2 : ℝ) ^ β * Real.cos (θ / 2) ^ (2 * β) := by
      have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
      rw [show 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 by linarith,
        Real.mul_rpow two_pos.le (sq_nonneg _), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hc_pos.le, mul_comm 2 β]
      congr 2; push_cast; ring
    have hpow_2 : (2 : ℝ) ^ (-(α + β + 1)) * ((2 : ℝ) ^ α * (2 : ℝ) ^ β * 2) = 1 := by
      have h2a : (2 : ℝ) ^ (α + β + 1) = (2 : ℝ) ^ α * (2 : ℝ) ^ β * 2 := by
        rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
      rw [← h2a, Real.rpow_neg two_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne']
    have hs_sq : (Real.sin (θ / 2) ^ (α + 1 / 2)) ^ 2 =
        Real.sin (θ / 2) ^ (2 * α) * Real.sin (θ / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le,
        show (α + 1 / 2) * (2 : ℕ) = 2 * α + 1 by push_cast; ring, Real.rpow_add_one hs_pos.ne']
    have hc_sq : (Real.cos (θ / 2) ^ (β + 1 / 2)) ^ 2 =
        Real.cos (θ / 2) ^ (2 * β) * Real.cos (θ / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc_pos.le,
        show (β + 1 / 2) * (2 : ℕ) = 2 * β + 1 by push_cast; ring, Real.rpow_add_one hc_pos.ne']
    rw [liouvilleJacobi_def, mul_pow, mul_pow, hs_sq, hc_sq]; dsimp [g]
    have hsin_dbl : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [two_mul] using Real.sin_two_mul (θ / 2)
    rw [hsin_dbl, hp1, hp2]
    calc _ = ((2 : ℝ) ^ (-(α + β + 1)) * ((2 : ℝ) ^ α * (2 : ℝ) ^ β * 2)) *
          (Real.sin (θ / 2) ^ (2 * α) * Real.sin (θ / 2) *
            (Real.cos (θ / 2) ^ (2 * β) * Real.cos (θ / 2)) *
            ((jacobiPoly ℝ α β n).eval (Real.cos θ)) ^ 2) := by rw [hpow_2, one_mul]
      _ = _ := by ring
  have hneg_sub : ∫ θ in a..b, Real.sin θ * g (Real.cos θ) =
      ∫ x in Real.cos b..Real.cos a, g x := by
    have h1 : ∫ θ in a..b, (-Real.sin θ) • (g ∘ Real.cos) θ =
        -(∫ θ in a..b, Real.sin θ * g (Real.cos θ)) := by
      simp only [Function.comp_def, smul_eq_mul, neg_mul]; exact intervalIntegral.integral_neg
    rw [h1, intervalIntegral.integral_symm (f := g)] at hsubst
    exact neg_inj.mp hsubst
  rw [hcon, hneg_sub]

/-- Uniform `Ω(n⁻¹)` lower bound on `jacobiLiouvilleEnergy α β n` across `[c₀ / n, π - c₀ / n]`,
paired with uniform `Θ(n²)` lower and upper bounds on the Sturm–Liouville coefficient
`jacobiLiouvilleQ α β n`, for `-1 < α` and `-1 < β`. -/
theorem exists_const_div_le_jacobiLiouvilleEnergy {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c₀ c_E : ℝ, 0 < c₀ ∧ 0 < c_E ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      c₀ / (n : ℝ) < Real.pi / 4 ∧
      (∀ θ ∈ Icc (c₀ / (n : ℝ)) (Real.pi - c₀ / (n : ℝ)),
        (n : ℝ) ^ 2 / 4 ≤ jacobiLiouvilleQ α β n θ) ∧
      (∀ θ ∈ Icc (c₀ / (n : ℝ)) (Real.pi - c₀ / (n : ℝ)),
        c_E / (n : ℝ) ≤ jacobiLiouvilleEnergy α β n θ) ∧
      (∀ θ ∈ Icc (c₀ / (n : ℝ)) (Real.pi / 2),
        jacobiLiouvilleQ α β n θ ≤
          (3 + |1 / 4 - α ^ 2| * Real.pi ^ 2 / (4 * c₀ ^ 2) + |1 / 4 - β ^ 2| / 2) *
            (n : ℝ) ^ 2) := by
  obtain ⟨c₀, M, hc₀, _, Nq, hNq, hQ_all⟩ := exists_jacobiLiouvilleQ_lower_and_gronwall_bound α β
  obtain ⟨_, c_I, _, hc_I, _, hI_ev⟩ := integral_jacobiWeight_mul_Icc_isTheta hα hβ
    (by norm_num : (-1 : ℝ) < -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨NI, hNI⟩ := eventually_atTop.mp hI_ev
  let c₁ : ℝ := 2 ^ (-(α + β + 1)) * c_I
  have hc₁ : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos two_pos _) hc_I
  let c_E : ℝ := Real.exp (-M) * (2 * c₁ / Real.pi)
  have hc_E : 0 < c_E := mul_pos (Real.exp_pos _) (by positivity)
  let N₀ : ℕ := max Nq (max NI (⌈|α + β + 1|⌉₊ + 1))
  refine ⟨c₀, c_E, hc₀, hc_E, N₀, le_trans hNq (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨hcn_lt, hQ_lo, _, hgron_int⟩ := hQ_all n (le_trans (le_max_left _ _) hn)
  have hQ_pos :
      ∀ ψ ∈ Icc (c₀ / (n : ℝ)) (Real.pi - c₀ / (n : ℝ)), 0 < jacobiLiouvilleQ α β n ψ :=
    fun ψ hψ ↦ by linarith [hQ_lo ψ hψ, sq_pos_of_pos hn_pos]
  have hsub3 : Icc (Real.pi / 3) (2 * Real.pi / 3) ⊆ Ioo 0 Real.pi :=
    fun ψ hψ ↦ ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, Real.pi_pos]⟩
  have hsub3_c : Icc (Real.pi / 3) (2 * Real.pi / 3) ⊆
      Icc (c₀ / (n : ℝ)) (Real.pi - c₀ / (n : ℝ)) :=
    fun ψ hψ ↦ ⟨by linarith [hψ.1, hcn_lt, Real.pi_pos],
      by linarith [hψ.2, hcn_lt, Real.pi_pos]⟩
  have hu_cont3 : ContinuousOn (liouvilleJacobi α β n) (Icc (Real.pi / 3) (2 * Real.pi / 3)) :=
    fun ψ hψ ↦ (hasDerivAt_liouvilleJacobi α β n (hsub3 hψ)).continuousAt.continuousWithinAt
  have hu'_cont3 : ContinuousOn (deriv (liouvilleJacobi α β n))
      (Icc (Real.pi / 3) (2 * Real.pi / 3)) := fun ψ hψ ↦
    (hasDerivAt_deriv_liouvilleJacobi α β n (hsub3 hψ)).continuousAt.continuousWithinAt
  have hQ_cont3 : ContinuousOn (jacobiLiouvilleQ α β n) (Icc (Real.pi / 3) (2 * Real.pi / 3)) :=
    fun ψ hψ ↦ (hasDerivAt_jacobiLiouvilleQ α β n (hsub3 hψ)).continuousAt.continuousWithinAt
  have hE_cont3 : ContinuousOn (jacobiLiouvilleEnergy α β n)
      (Icc (Real.pi / 3) (2 * Real.pi / 3)) :=
    (hu_cont3.pow 2).add ((hu'_cont3.pow 2).div hQ_cont3
      fun ψ hψ ↦ (hQ_pos ψ (hsub3_c hψ)).ne')
  have hpi3_le : Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hu2_le_E : ∫ ψ in (Real.pi / 3)..(2 * Real.pi / 3), liouvilleJacobi α β n ψ ^ 2 ≤
      ∫ ψ in (Real.pi / 3)..(2 * Real.pi / 3), jacobiLiouvilleEnergy α β n ψ :=
    intervalIntegral.integral_mono_on hpi3_le
      ((hu_cont3.pow 2).intervalIntegrable_of_Icc (μ := volume) hpi3_le)
      (hE_cont3.intervalIntegrable_of_Icc (μ := volume) hpi3_le)
      fun ψ hψ ↦ sq_liouvilleJacobi_le_energy (hQ_pos ψ (hsub3_c hψ)).le
  have hcos_eq : ∫ ψ in (Real.pi / 3)..(2 * Real.pi / 3), liouvilleJacobi α β n ψ ^ 2 =
      (2 : ℝ) ^ (-(α + β + 1)) * ∫ x in (-1 / 2 : ℝ)..(1 / 2),
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by
    rw [integral_liouvilleJacobi_sq_eq α β n (by positivity) hpi3_le (by linarith [Real.pi_pos]),
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hI_lo : c₁ / (n : ℝ) ≤
      ∫ ψ in (Real.pi / 3)..(2 * Real.pi / 3), jacobiLiouvilleEnergy α β n ψ := by
    have h1 := (hNI n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))).1
    have h2 : c₁ / (n : ℝ) ≤
        (2 : ℝ) ^ (-(α + β + 1)) * ∫ x in (-1 / 2 : ℝ)..(1 / 2),
          (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by
      dsimp [c₁]; rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos two_pos _).le
    linarith [hcos_eq]
  have hex : ∃ θ₀ ∈ Icc (Real.pi / 3) (2 * Real.pi / 3),
      (2 * c₁ / Real.pi) / (n : ℝ) ≤ jacobiLiouvilleEnergy α β n θ₀ := by
    by_contra hnot; push Not at hnot
    have hint_const := intervalIntegral.integral_mono_on hpi3_le
      (hE_cont3.intervalIntegrable_of_Icc (μ := volume) hpi3_le)
      (intervalIntegrable_const (μ := (volume : Measure ℝ)))
      fun ψ hψ ↦ (hnot ψ hψ).le
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hint_const
    rw [show (2 * Real.pi / 3 - Real.pi / 3) * ((2 * c₁ / Real.pi) / (n : ℝ)) =
        (2 / 3 : ℝ) * (c₁ / (n : ℝ)) by
          field_simp [Real.pi_ne_zero, hn_pos.ne']; ring] at hint_const
    linarith [div_pos hc₁ hn_pos]
  obtain ⟨θ₀, hθ₀_Icc, hθ₀_ge⟩ := hex
  have hE_lo : ∀ θ ∈ Icc (c₀ / (n : ℝ)) (Real.pi - c₀ / (n : ℝ)),
      c_E / (n : ℝ) ≤ jacobiLiouvilleEnergy α β n θ := fun θ hθ ↦ by
    have hgron := jacobiLiouvilleEnergy_gronwall (div_pos hc₀ hn_pos)
      (by linarith [div_pos hc₀ hn_pos]) hQ_pos hgron_int (hsub3_c hθ₀_Icc) hθ
    calc c_E / (n : ℝ) = Real.exp (-M) * ((2 * c₁ / Real.pi) / (n : ℝ)) := by
          dsimp [c_E]; ring
      _ ≤ Real.exp (-M) * jacobiLiouvilleEnergy α β n θ₀ := by gcongr
      _ ≤ jacobiLiouvilleEnergy α β n θ := hgron
  refine ⟨hcn_lt, hQ_lo, hE_lo, fun θ hθ ↦ ?_⟩
  have hθ0 : 0 ≤ θ := (div_pos hc₀ hn_pos).le.trans hθ.1
  have hθπ : θ ≤ Real.pi := hθ.2.trans (by linarith [Real.pi_pos])
  have hs_ge : c₀ / (Real.pi * (n : ℝ)) ≤ Real.sin (θ / 2) :=
    ((div_le_div_of_nonneg_right hθ.1 Real.pi_pos.le).trans'
      (by rw [div_div, mul_comm])).trans (sin_half_ge_div_pi hθ0 hθπ)
  have hc_ge : 1 / Real.sqrt 2 ≤ Real.cos (θ / 2) := by
    have h1 : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
      rw [one_div, eq_div_iff two_ne_zero, inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr two_pos).ne',
        Real.mul_self_sqrt zero_le_two]
    rw [h1, ← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (half_pos ((div_pos hc₀ hn_pos).trans_le hθ.1)).le
      (by linarith [Real.pi_pos]) (by linarith [hθ.2])
  have hN_sq : ((n : ℝ) + (α + β + 1) / 2) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by
    have habs_le : |α + β + 1| ≤ n := by
      have hceil : |α + β + 1| ≤ ⌈|α + β + 1|⌉₊ := Nat.le_ceil _
      have hnat : ⌈|α + β + 1|⌉₊ + 1 ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have hnr : ((⌈|α + β + 1|⌉₊ : ℝ) + 1) ≤ n := by exact_mod_cast hnat
      linarith
    have htri : |(n : ℝ) + (α + β + 1) / 2| ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      calc _ ≤ (n : ℝ) + |(α + β + 1) / 2| := by
            simpa [abs_of_nonneg hn_pos.le] using abs_add_le (n : ℝ) ((α + β + 1) / 2)
        _ = (n : ℝ) + |α + β + 1| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ ≤ _ := by linarith
    calc _ = |(n : ℝ) + (α + β + 1) / 2| ^ 2 := (sq_abs _).symm
      _ ≤ ((3 / 2 : ℝ) * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
      _ ≤ 3 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  have hterm1 : (1 / 4 - α ^ 2) / (4 * Real.sin (θ / 2) ^ 2) ≤
      (|1 / 4 - α ^ 2| * Real.pi ^ 2 / (4 * c₀ ^ 2)) * (n : ℝ) ^ 2 := by
    have hsq : c₀ ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2) ≤ Real.sin (θ / 2) ^ 2 := by
      simpa [div_pow, mul_pow] using pow_le_pow_left₀ (by positivity) hs_ge 2
    calc _ ≤ |1 / 4 - α ^ 2| / (4 * Real.sin (θ / 2) ^ 2) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |1 / 4 - α ^ 2| / (4 * (c₀ ^ 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2))) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
      _ = (|1 / 4 - α ^ 2| * Real.pi ^ 2 / (4 * c₀ ^ 2)) * (n : ℝ) ^ 2 := by
          field_simp [Real.pi_ne_zero, hc₀.ne']
  have hterm2 : (1 / 4 - β ^ 2) / (4 * Real.cos (θ / 2) ^ 2) ≤
      (|1 / 4 - β ^ 2| / 2) * (n : ℝ) ^ 2 := by
    have hsq : (1 / 2 : ℝ) ≤ Real.cos (θ / 2) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hc_ge 2
      rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at h
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc _ ≤ |1 / 4 - β ^ 2| / (4 * Real.cos (θ / 2) ^ 2) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |1 / 4 - β ^ 2| / (4 * (1 / 2 : ℝ)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
      _ = (|1 / 4 - β ^ 2| / 2) * 1 := by ring
      _ ≤ (|1 / 4 - β ^ 2| / 2) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hn_sq (by positivity)
  rw [jacobiLiouvilleQ_def]
  linarith

/-! ### Uniform `1 / n`-block lower bounds via smooth-bump integration by parts -/

private lemma half_le_sin_sq_bump {a : ℝ} {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Icc (a + 1 / (4 * (n : ℝ))) (a + 3 / (4 * (n : ℝ)))) :
    (1 / 2 : ℝ) ≤ Real.sin (Real.pi * (n : ℝ) * (θ - a)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set t := Real.pi * (n : ℝ) * (θ - a)
  have ht_lo : Real.pi / 4 ≤ t := by
    have h1 : 1 / (4 * (n : ℝ)) ≤ θ - a := by linarith [hθ.1]
    calc Real.pi / 4 = Real.pi * (n : ℝ) * (1 / (4 * (n : ℝ))) := by field_simp [hn_pos.ne']
      _ ≤ t := mul_le_mul_of_nonneg_left h1 (by positivity)
  have ht_hi : t ≤ 3 * Real.pi / 4 := by
    have h2 : θ - a ≤ 3 / (4 * (n : ℝ)) := by linarith [hθ.2]
    calc t ≤ Real.pi * (n : ℝ) * (3 / (4 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * Real.pi / 4 := by field_simp [hn_pos.ne']
  have hsin_ge : 1 / Real.sqrt 2 ≤ Real.sin t := by
    have h1 : (1 / Real.sqrt 2 : ℝ) = Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, one_div, eq_div_iff two_ne_zero,
        inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr two_pos).ne', Real.mul_self_sqrt zero_le_two]
    rw [h1]
    rcases le_total t (Real.pi / 2) with hle | hge
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle ht_lo
    · rw [← Real.sin_pi_sub t]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith) (by linarith)
  have hsq := pow_le_pow_left₀ (by positivity) hsin_ge 2
  rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hsq

/-- Uniform `Ω(n⁻²)` lower bound for `∫ θ in a..b, liouvilleJacobi α β n θ ^ 2` on every
`1 / n`-block `[a, b] ⊆ [c₀ / n, π / 2]` for `-1 < α` and `-1 < β`. -/
theorem exists_const_sq_le_integral_liouvilleJacobi_sq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ c₀ c_u : ℝ, 0 < c₀ ∧ 0 < c_u ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∀ a b : ℝ, c₀ / (n : ℝ) ≤ a → b ≤ Real.pi / 2 → b - a = 1 / (n : ℝ) →
        c_u / (n : ℝ) ^ 2 ≤ ∫ θ in a..b, liouvilleJacobi α β n θ ^ 2 := by
  obtain ⟨c₀, c_E, hc₀, hc_E, N₀, hN₀, hdata⟩ := exists_const_div_le_jacobiLiouvilleEnergy hα hβ
  let C_Q : ℝ := 3 + |1 / 4 - α ^ 2| * Real.pi ^ 2 / (4 * c₀ ^ 2) + |1 / 4 - β ^ 2| / 2
  have hC_Q : 0 < C_Q := by dsimp [C_Q]; positivity
  let K : ℝ := 1 + 4 * (C_Q + Real.pi ^ 2)
  have hK : 0 < K := by dsimp [K]; positivity
  let c_u : ℝ := (c_E / 4) / K
  refine ⟨c₀, c_u, hc₀, div_pos (by positivity) hK, N₀, hN₀, fun n hn a b ha hb hba ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans hN₀ hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  obtain ⟨hcn_lt, hQ_lo, hE_lo, hQ_hi⟩ := hdata n hn
  have hab : a ≤ b := by linarith [one_div_pos.mpr hn_pos]
  have ha0 : 0 < a := lt_of_lt_of_le (div_pos hc₀ hn_pos) ha
  have hbπ : b < Real.pi := hb.trans_lt (by linarith [Real.pi_pos])
  have hsub_oo : Icc a b ⊆ Ioo 0 Real.pi := fun θ hθ ↦ ⟨ha0.trans_le hθ.1, hθ.2.trans_lt hbπ⟩
  have hsub_c : Icc a b ⊆ Icc (c₀ / (n : ℝ)) (Real.pi - c₀ / (n : ℝ)) :=
    fun θ hθ ↦ ⟨ha.trans hθ.1, hθ.2.trans (hb.trans (by linarith [hcn_lt, Real.pi_pos]))⟩
  have hsub_half : Icc a b ⊆ Icc (c₀ / (n : ℝ)) (Real.pi / 2) :=
    fun θ hθ ↦ ⟨ha.trans hθ.1, hθ.2.trans hb⟩
  have hQ_pos : ∀ θ ∈ Icc a b, 0 < jacobiLiouvilleQ α β n θ :=
    fun θ hθ ↦ by linarith [hQ_lo θ (hsub_c hθ), sq_pos_of_pos hn_pos]
  let ψ : ℝ → ℝ := fun θ ↦ Real.sin (Real.pi * (n : ℝ) * (θ - a)) ^ 2
  let ψ' : ℝ → ℝ := fun θ ↦ Real.pi * (n : ℝ) * Real.sin (2 * Real.pi * (n : ℝ) * (θ - a))
  let ψ'' : ℝ → ℝ :=
    fun θ ↦ 2 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * (n : ℝ) * (θ - a))
  have hψ_d : ∀ θ : ℝ, HasDerivAt ψ (ψ' θ) θ := fun θ ↦ by
    have ht : HasDerivAt (fun t : ℝ ↦ Real.pi * (n : ℝ) * (t - a)) (Real.pi * (n : ℝ)) θ := by
      simpa using ((hasDerivAt_id θ).sub_const a).const_mul (Real.pi * (n : ℝ))
    have h1 := ((Real.hasDerivAt_sin (Real.pi * (n : ℝ) * (θ - a))).comp θ ht).pow 2
    simp only [Function.comp_def] at h1; refine h1.congr_deriv ?_
    have h2 : Real.sin (2 * Real.pi * (n : ℝ) * (θ - a)) =
        2 * Real.sin (Real.pi * (n : ℝ) * (θ - a)) * Real.cos (Real.pi * (n : ℝ) * (θ - a)) := by
      rw [show 2 * Real.pi * (n : ℝ) * (θ - a) = 2 * (Real.pi * (n : ℝ) * (θ - a)) by ring,
        Real.sin_two_mul]
    dsimp [ψ']; rw [h2]; ring
  have hψ'_d : ∀ θ : ℝ, HasDerivAt ψ' (ψ'' θ) θ := fun θ ↦ by
    have ht : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (n : ℝ) * (t - a))
        (2 * Real.pi * (n : ℝ)) θ := by
      simpa using ((hasDerivAt_id θ).sub_const a).const_mul (2 * Real.pi * (n : ℝ))
    have h1 := ((Real.hasDerivAt_sin (2 * Real.pi * (n : ℝ) * (θ - a))).comp θ ht).const_mul
      (Real.pi * (n : ℝ))
    simp only [Function.comp_def] at h1; exact h1.congr_deriv (by dsimp [ψ'']; ring)
  let u := liouvilleJacobi α β n
  let u' := deriv (liouvilleJacobi α β n)
  let G : ℝ → ℝ := fun θ ↦ ψ θ * u θ * u' θ - (1 / 2 : ℝ) * ψ' θ * u θ ^ 2
  have hG_a : G a = 0 := by simp [G, ψ, ψ', sub_self, Real.sin_zero]
  have hG_b : G b = 0 := by
    have h1 : Real.pi * (n : ℝ) * (b - a) = Real.pi := by rw [hba]; field_simp [hn_pos.ne']
    have h2 : 2 * Real.pi * (n : ℝ) * (b - a) = 2 * Real.pi := by
      rw [hba]; field_simp [hn_pos.ne']
    simp [G, ψ, ψ', h1, h2, Real.sin_pi, Real.sin_two_pi]
  have hu_cont : ContinuousOn u (Icc a b) := fun θ hθ ↦
    (hasDerivAt_liouvilleJacobi α β n (hsub_oo hθ)).continuousAt.continuousWithinAt
  have hu'_cont : ContinuousOn u' (Icc a b) := fun θ hθ ↦
    (hasDerivAt_deriv_liouvilleJacobi α β n (hsub_oo hθ)).continuousAt.continuousWithinAt
  have hQ_cont : ContinuousOn (jacobiLiouvilleQ α β n) (Icc a b) := fun θ hθ ↦
    (hasDerivAt_jacobiLiouvilleQ α β n (hsub_oo hθ)).continuousAt.continuousWithinAt
  have hE_cont : ContinuousOn (jacobiLiouvilleEnergy α β n) (Icc a b) :=
    (hu_cont.pow 2).add ((hu'_cont.pow 2).div hQ_cont fun θ hθ ↦ (hQ_pos θ hθ).ne')
  have h_rhs : IntervalIntegrable
      (fun θ ↦ (ψ θ * jacobiLiouvilleQ α β n θ + ψ'' θ / 2) * u θ ^ 2) volume a b :=
    ((((by fun_prop : Continuous ψ).continuousOn.mul hQ_cont).add
      ((by fun_prop : Continuous ψ'').continuousOn.div_const 2)).mul
      (hu_cont.pow 2)).intervalIntegrable_of_Icc (μ := volume) hab
  have h_lhs : IntervalIntegrable (fun θ ↦ ψ θ * u' θ ^ 2) volume a b :=
    ((by fun_prop : Continuous ψ).continuousOn.mul (hu'_cont.pow 2)).intervalIntegrable_of_Icc
      (μ := volume) hab
  have hIBP_le : ∫ θ in a..b, ψ θ * u' θ ^ 2 ≤
      ((C_Q + Real.pi ^ 2) * (n : ℝ) ^ 2) * ∫ θ in a..b, u θ ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun θ hθ ↦ by
      rw [uIcc_of_le hab] at hθ; have hθI := hsub_oo hθ
      have hu_d := (hasDerivAt_liouvilleJacobi α β n hθI).differentiableAt.hasDerivAt
      have hd := (((hψ_d θ).mul hu_d).mul (hasDerivAt_deriv_liouvilleJacobi α β n hθI)).sub
        (((hψ'_d θ).const_mul (1 / 2 : ℝ)).mul (hu_d.pow 2))
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply]; dsimp [u, u']; ring) (h_lhs.sub h_rhs)
    rw [hG_b, hG_a, sub_zero, intervalIntegral.integral_sub h_lhs h_rhs] at hftc
    rw [show ∫ θ in a..b, ψ θ * u' θ ^ 2 =
        ∫ θ in a..b, (ψ θ * jacobiLiouvilleQ α β n θ + ψ'' θ / 2) * u θ ^ 2 by linarith,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab h_rhs
      (((hu_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hab).const_mul _) fun θ hθ ↦ ?_
    have hψ_le : ψ θ ≤ 1 := by
      dsimp [ψ]; exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one _)
    have hψ''_le : ψ'' θ / 2 ≤ Real.pi ^ 2 * (n : ℝ) ^ 2 := by
      dsimp [ψ'']
      have hcos := (abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (n : ℝ) * (θ - a)))).2
      calc 2 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * (n : ℝ) * (θ - a)) / 2
          = (Real.pi ^ 2 * (n : ℝ) ^ 2) * Real.cos (2 * Real.pi * (n : ℝ) * (θ - a)) := by ring
        _ ≤ (Real.pi ^ 2 * (n : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hcos (by positivity)
        _ = Real.pi ^ 2 * (n : ℝ) ^ 2 := mul_one _
    have hQ1 := mul_le_mul hψ_le (hQ_hi θ (hsub_half hθ)) (hQ_pos θ hθ).le zero_le_one
    rw [one_mul] at hQ1
    have hQ_C : ψ θ * jacobiLiouvilleQ α β n θ ≤ C_Q * (n : ℝ) ^ 2 := hQ1
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h_int_u2 : IntervalIntegrable (fun θ ↦ ψ θ * u θ ^ 2) volume a b :=
    ((by fun_prop : Continuous ψ).continuousOn.mul (hu_cont.pow 2)).intervalIntegrable_of_Icc
      (μ := volume) hab
  have h_int_u'2 : IntervalIntegrable
      (fun θ ↦ ψ θ * u' θ ^ 2 / jacobiLiouvilleQ α β n θ) volume a b :=
    (((by fun_prop : Continuous ψ).continuousOn.mul (hu'_cont.pow 2)).div hQ_cont
      fun θ hθ ↦ (hQ_pos θ hθ).ne').intervalIntegrable_of_Icc (μ := volume) hab
  have hsplit : ∫ θ in a..b, ψ θ * jacobiLiouvilleEnergy α β n θ =
      (∫ θ in a..b, ψ θ * u θ ^ 2) +
        ∫ θ in a..b, ψ θ * u' θ ^ 2 / jacobiLiouvilleQ α β n θ := by
    rw [← intervalIntegral.integral_add h_int_u2 h_int_u'2]
    exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ _ ↦ by
      simp only [jacobiLiouvilleEnergy_def, u, u', mul_add, mul_div_assoc])
  have hterm1 : ∫ θ in a..b, ψ θ * u θ ^ 2 ≤ ∫ θ in a..b, u θ ^ 2 :=
    intervalIntegral.integral_mono_on hab h_int_u2
      ((hu_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hab) fun θ _ ↦ by
        have hψ_le : ψ θ ≤ 1 := by
          dsimp [ψ]; exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sin_le_one _)
        nlinarith [sq_nonneg (u θ)]
  have hterm2 : ∫ θ in a..b, ψ θ * u' θ ^ 2 / jacobiLiouvilleQ α β n θ ≤
      (4 / (n : ℝ) ^ 2) * ∫ θ in a..b, ψ θ * u' θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab h_int_u'2 (h_lhs.const_mul _) fun θ hθ ↦ ?_
    calc _ ≤ ψ θ * u' θ ^ 2 / ((n : ℝ) ^ 2 / 4) :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
            (hQ_lo θ (hsub_c hθ))
      _ = (4 / (n : ℝ) ^ 2) * (ψ θ * u' θ ^ 2) := by ring
  have hcancel : (4 / (n : ℝ) ^ 2) * ((C_Q + Real.pi ^ 2) * (n : ℝ) ^ 2) =
      4 * (C_Q + Real.pi ^ 2) := by field_simp [hn_pos.ne']
  have hφE_le : ∫ θ in a..b, ψ θ * jacobiLiouvilleEnergy α β n θ ≤
      K * ∫ θ in a..b, u θ ^ 2 := by
    calc _ ≤ (∫ θ in a..b, u θ ^ 2) + (4 / (n : ℝ) ^ 2) * ∫ θ in a..b, ψ θ * u' θ ^ 2 := by
          rw [hsplit]; linarith
      _ ≤ (∫ θ in a..b, u θ ^ 2) + (4 / (n : ℝ) ^ 2) *
            (((C_Q + Real.pi ^ 2) * (n : ℝ) ^ 2) * ∫ θ in a..b, u θ ^ 2) := by gcongr
      _ = K * ∫ θ in a..b, u θ ^ 2 := by rw [← mul_assoc, hcancel]; dsimp [K]; ring
  have hφ_int_ab : IntervalIntegrable ψ volume a b :=
    (by fun_prop : Continuous ψ).continuousOn.intervalIntegrable_of_Icc (μ := volume) hab
  have hφE_ge : (c_E / (n : ℝ)) * ∫ θ in a..b, ψ θ ≤
      ∫ θ in a..b, ψ θ * jacobiLiouvilleEnergy α β n θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hφ_int_ab.const_mul _)
      (((by fun_prop : Continuous ψ).continuousOn.mul hE_cont).intervalIntegrable_of_Icc
        (μ := volume) hab) fun θ hθ ↦ ?_
    rw [mul_comm (c_E / (n : ℝ))]
    exact mul_le_mul_of_nonneg_left (hE_lo θ (hsub_c hθ)) (sq_nonneg _)
  let a₁ : ℝ := a + 1 / (4 * (n : ℝ))
  let b₁ : ℝ := a + 3 / (4 * (n : ℝ))
  have haa₁ : a ≤ a₁ := by dsimp [a₁]; linarith [show (0 : ℝ) ≤ 1 / (4 * (n : ℝ)) by positivity]
  have ha₁b₁ : a₁ ≤ b₁ := by
    dsimp [a₁, b₁]
    have h13 : (1 : ℝ) / (4 * (n : ℝ)) ≤ 3 / (4 * (n : ℝ)) := by gcongr; norm_num
    linarith
  have hb₁b : b₁ ≤ b := by
    have hb_eq : b = a + 1 / (n : ℝ) := by linarith
    dsimp [b₁]; rw [hb_eq]
    have hle : 3 / (4 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
    linarith
  have hbump_sub : 1 / (4 * (n : ℝ)) ≤ ∫ θ in a₁..b₁, ψ θ := by
    have hconst := intervalIntegral.integral_mono_on ha₁b₁
      (intervalIntegrable_const (μ := (volume : Measure ℝ)))
      ((by fun_prop : Continuous ψ).continuousOn.intervalIntegrable_of_Icc (μ := volume) ha₁b₁)
      fun θ hθ ↦ half_le_sin_sq_bump hn1 hθ
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hconst
    have hlen : (b₁ - a₁) * (1 / 2 : ℝ) = 1 / (4 * (n : ℝ)) := by
      dsimp [a₁, b₁]; field_simp [hn_pos.ne']; ring
    linarith
  have hbump_tot : 1 / (4 * (n : ℝ)) ≤ ∫ θ in a..b, ψ θ :=
    hbump_sub.trans (intervalIntegral.integral_mono_interval haa₁ ha₁b₁ hb₁b
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ sq_nonneg _) hφ_int_ab)
  have hprod_lo : c_u / (n : ℝ) ^ 2 * K ≤ (c_E / (n : ℝ)) * ∫ θ in a..b, ψ θ := by
    have h1 := mul_le_mul_of_nonneg_left hbump_tot (div_nonneg hc_E.le hn_pos.le)
    have h2 : c_u / (n : ℝ) ^ 2 * K = (c_E / (n : ℝ)) * (1 / (4 * (n : ℝ))) := by
      dsimp [c_u]; field_simp [hn_pos.ne', hK.ne']
    linarith
  exact ((le_div_iff₀ hK).mpr (hprod_lo.trans (hφE_ge.trans hφE_le))).trans_eq
    (mul_div_cancel_left₀ _ hK.ne')

/-! ### Exact Chebyshev specializations -/

/-- Exact evaluations of the squared Liouville–Jacobi integral for Chebyshev parameters
`α = -1 / 2, β = -1 / 2` at degrees `n = 0` and `n = 1`. -/
theorem integral_liouvilleJacobi_sq_chebyshev_first (a b : ℝ) :
    (∫ θ in a..b, liouvilleJacobi (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) 0 θ ^ 2 = b - a) ∧
    (∫ θ in (0 : ℝ)..(Real.pi / 2),
      liouvilleJacobi (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) 1 θ ^ 2 = Real.pi / 16) := by
  refine ⟨?_, ?_⟩
  · have h0 : ∀ θ : ℝ, liouvilleJacobi (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) 0 θ ^ 2 = 1 := fun θ ↦ by
      rw [liouvilleJacobi_zero_deg, show (-(1 / 2 : ℝ) + 1 / 2) = 0 by ring,
        Real.rpow_zero, Real.rpow_zero]
      ring
    simp_rw [h0]
    simp
  · have h1 : ∀ θ : ℝ, liouvilleJacobi (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) 1 θ ^ 2 =
        (1 / 8 : ℝ) + (1 / 8 : ℝ) * Real.cos (2 * θ) := fun θ ↦ by
      rw [liouvilleJacobi_def, show (-(1 / 2 : ℝ) + 1 / 2) = 0 by ring,
        Real.rpow_zero, Real.rpow_zero, jacobiPoly_one]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      have hcos := Real.cos_two_mul θ
      linarith
    simp_rw [h1]
    have hcont : Continuous (fun θ : ℝ ↦ (1 / 8 : ℝ) + (1 / 8 : ℝ) * Real.cos (2 * θ)) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ : ℝ ↦ (1 / 8 : ℝ) * θ + (1 / 16 : ℝ) * Real.sin (2 * θ))
      (f' := fun θ : ℝ ↦ (1 / 8 : ℝ) + (1 / 8 : ℝ) * Real.cos (2 * θ))
      (fun θ _ ↦ by
        have ht : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
          simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
        have hd := ((hasDerivAt_id θ).const_mul (1 / 8 : ℝ)).add
          (((Real.hasDerivAt_sin (2 * θ)).comp θ ht).const_mul (1 / 16 : ℝ))
        simp only [Function.comp_def] at hd
        exact hd.congr_deriv (by ring))
      (hcont.intervalIntegrable 0 (Real.pi / 2))
    simp only [hftc, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, mul_zero,
      Real.sin_zero]
    ring

end Polynomial
