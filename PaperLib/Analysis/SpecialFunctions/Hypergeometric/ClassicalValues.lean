module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Transform
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Classical Hypergeometric Summations, Zucker–Joyce Transformation, and Elementary Expansions

Special-argument evaluations and quadratic expansions of `₂F₁(a, b; c; z)` over `ℂ` and `ℝ`:

1. **Gauss's second summation theorem** (`z = 1 / 2`) via the `4 * t * (1 - t)` quadratic
   transformation (`t → (1 / 2)⁻`) and complex Gauss summation at `z = 1`.
2. **Bailey's summation theorem** (`z = 1 / 2`) via Euler's transformation, Gauss's second
   summation, and Legendre duplication.
3. **Kummer's theorem** (`z = -1`) in duplication and standard Gamma-ratio forms via Pfaff's
   transformation (`r → 1⁻`, `Re(b) < 1 / 2`) and polynomial continuation (`a = -m`).
4. **Zucker–Joyce transformation** on `‖x‖ < 1` and `z ∈ [0, 1)` via ordinary-point analytic ODE
   uniqueness at `0`.
5. **Elementary and elliptic expansions plus witnesses**: `arcsin`, `TauCeti.Real.legendreK`, and
   concrete evaluation witnesses.

## Main declarations

* `Complex.ordinaryHypergeometric_gauss_second`, `Real.ordinaryHypergeometric_gauss_second`,
  `Complex.ordinaryHypergeometric_bailey`, `Real.ordinaryHypergeometric_bailey`,
  `Complex.ordinaryHypergeometric_kummer_dupl`, `Complex.ordinaryHypergeometric_kummer`,
  `Real.ordinaryHypergeometric_kummer_dupl`, `Real.ordinaryHypergeometric_kummer`,
  `Complex.ordinaryHypergeometric_zucker_joyce`, `Real.ordinaryHypergeometric_zucker_joyce`.
* `Real.ordinaryHypergeometric_half_half_three_halves_sq`,
  `Real.ordinaryHypergeometric_half_half_three_halves`,
  `Real.ordinaryHypergeometric_half_half_one_eq_legendreK`.
* `Real.ordinaryHypergeometric_gauss_second_witness`,
  `Real.ordinaryHypergeometric_bailey_witness`, `Real.ordinaryHypergeometric_kummer_witness`,
  `Real.ordinaryHypergeometric_zucker_joyce_witness`.

## References

* Cetin Hakimoglu-Brown, *On a $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper*,
  arXiv:2604.04799 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial Set
open scoped Nat Real Topology

section Helpers

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((₂F₁ a b c x : ℝ) : ℂ) = ₂F₁ (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow, ofReal_ascPochhammer_eval]

private lemma ofReal_add_natCast_ne_zero {r : ℝ} (hr : ∀ n : ℕ, r + n ≠ 0) :
    ∀ n : ℕ, (r : ℂ) + n ≠ 0 := fun n h ↦
  hr n (Complex.ofReal_inj.mp (by push_cast; exact h))

private lemma kummer_conv_ofReal {a b : ℝ}
    (hconv : b < 1 / 2 ∨ (∃ k : ℕ, a = -(k : ℝ)) ∨ (∃ k : ℕ, b = -(k : ℝ))) :
    (b : ℂ).re < 1 / 2 ∨ (∃ k : ℕ, (a : ℂ) = -(k : ℂ)) ∨
      (∃ k : ℕ, (b : ℂ) = -(k : ℂ)) := by
  rcases hconv with hb | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Or.inl (by simpa using hb)
  · exact Or.inr (Or.inl ⟨k, by push_cast; rfl⟩)
  · exact Or.inr (Or.inr ⟨k, by push_cast; rfl⟩)

private lemma inv_two_cpow (w : ℂ) : (1 / 2 : ℂ) ^ w = (2 : ℂ) ^ (-w) := by
  rw [one_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
    Complex.inv_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) w, ← Complex.cpow_neg]

private lemma half_add_nat_ne_zero (n : ℕ) : (1 / 2 : ℂ) + n ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re,
    Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {c : K} (n : ℕ)
    (hc : ∀ k : ℕ, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩; exact hc k (by linear_combination hkc)

private lemma eq_zero_of_analytic_ordinary_ode_zero {P Q R y : ℂ → ℂ}
    (hP : AnalyticAt ℂ P 0) (hQ : AnalyticAt ℂ Q 0) (hR : AnalyticAt ℂ R 0)
    (hy : AnalyticAt ℂ y 0) (hP0 : P 0 ≠ 0) (hy0 : y 0 = 0) (hy'0 : deriv y 0 = 0)
    (hode : ∀ᶠ z in 𝓝 0, P z * deriv (deriv y) z + Q z * deriv y z + R z * y z = 0) :
    ∀ᶠ z in 𝓝 0, y z = 0 := by
  by_contra hny
  obtain ⟨n, g, hg_an, hg0, hy_eq⟩ := hy.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hny
  have hn_ne : n ≠ 0 := by
    rintro rfl; exact hg0 ((by simpa using hy_eq.self_of_nhds : y 0 = g 0).symm.trans hy0)
  have hn_ne_one : n ≠ 1 := by
    rintro rfl
    have hev : y =ᶠ[𝓝 0] fun z : ℂ ↦ z * g z :=
      hy_eq.mono fun z hz ↦ by simpa only [sub_zero, pow_one, smul_eq_mul] using hz
    have hdg : HasDerivAt (fun z : ℂ ↦ z * g z) (g 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).fun_mul hg_an.differentiableAt.hasDerivAt
    exact hg0 ((hdg.deriv.symm.trans (EventuallyEq.deriv_eq hev).symm).trans hy'0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
  simp only [sub_zero, smul_eq_mul] at hy_eq
  have hg_ev : ∀ᶠ z in 𝓝 0, AnalyticAt ℂ g z := hg_an.eventually_analyticAt
  have hy_d1 : deriv y =ᶠ[𝓝 0] fun z : ℂ ↦
      ((m : ℂ) + 2) * z ^ (m + 1) * g z + z ^ (m + 2) * deriv g z := by
    filter_upwards [eventually_eventually_nhds.mpr hy_eq, hg_ev] with z hz hgz
    have hdz : HasDerivAt (fun w : ℂ ↦ w ^ (m + 2) * g w)
        (((m : ℂ) + 2) * z ^ (m + 1) * g z + z ^ (m + 2) * deriv g z) z := by
      simpa [Nat.cast_add] using (hasDerivAt_pow (m + 2) z).fun_mul hgz.differentiableAt.hasDerivAt
    rw [EventuallyEq.deriv_eq hz, hdz.deriv]
  have hy_d2 : deriv (deriv y) =ᶠ[𝓝 0] fun z : ℂ ↦
      ((m : ℂ) + 2) * (((m : ℂ) + 1) * z ^ m * g z + z ^ (m + 1) * deriv g z) +
        (((m : ℂ) + 2) * z ^ (m + 1) * deriv g z + z ^ (m + 2) * deriv (deriv g) z) := by
    filter_upwards [eventually_eventually_nhds.mpr hy_d1, hg_ev] with z hz hgz
    have h1 : HasDerivAt (fun w : ℂ ↦ w ^ (m + 1) * g w)
        (((m : ℂ) + 1) * z ^ m * g z + z ^ (m + 1) * deriv g z) z := by
      simpa [Nat.cast_add] using (hasDerivAt_pow (m + 1) z).fun_mul hgz.differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ w ^ (m + 2) * deriv g w)
        (((m : ℂ) + 2) * z ^ (m + 1) * deriv g z + z ^ (m + 2) * deriv (deriv g) z) z := by
      simpa [Nat.cast_add] using
        (hasDerivAt_pow (m + 2) z).fun_mul hgz.deriv.differentiableAt.hasDerivAt
    have hfn : (fun i : ℂ ↦ ((m : ℂ) + 2) * (i ^ (m + 1) * g i) + i ^ (m + 2) * deriv g i) =
        fun x ↦ ((m : ℂ) + 2) * x ^ (m + 1) * g x + x ^ (m + 2) * deriv g x :=
      funext fun _ ↦ by ring
    rw [EventuallyEq.deriv_eq hz, ← hfn, ((h1.const_mul ((m : ℂ) + 2)).fun_add h2).deriv]
  let F : ℂ → ℂ := fun z ↦
    P z * (((m : ℂ) + 2) * ((m : ℂ) + 1) * g z + 2 * ((m : ℂ) + 2) * z * deriv g z +
        z ^ 2 * deriv (deriv g) z) +
      Q z * (((m : ℂ) + 2) * z * g z + z ^ 2 * deriv g z) + R z * (z ^ 2 * g z)
  have hF_zero : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hode.and (hy_eq.and (hy_d1.and hy_d2))),
      self_mem_nhdsWithin] with z ⟨hodez, hyz, hy1z, hy2z⟩ hz0
    have hfac : P z * deriv (deriv y) z + Q z * deriv y z + R z * y z = z ^ m * F z := by
      rw [hyz, hy1z, hy2z]; dsimp only [F]
      rw [pow_succ, show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ]; ring
    rw [hodez] at hfac; exact (mul_eq_zero.mp hfac.symm).resolve_left (pow_ne_zero m hz0)
  have hF_cont : ContinuousAt F 0 :=
    (hP.continuousAt.mul (((continuousAt_const.mul hg_an.continuousAt).add
        ((continuousAt_const.mul continuousAt_id).mul hg_an.deriv.continuousAt)).add
        ((continuousAt_id.pow 2).mul hg_an.deriv.deriv.continuousAt))).add
      (hQ.continuousAt.mul (((continuousAt_const.mul continuousAt_id).mul
        hg_an.continuousAt).add ((continuousAt_id.pow 2).mul hg_an.deriv.continuousAt))) |>.add
      (hR.continuousAt.mul ((continuousAt_id.pow 2).mul hg_an.continuousAt))
  have hF0 : F 0 = 0 := tendsto_nhds_unique (hF_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hF_zero.mono fun _ hz ↦ hz.symm))
  simp only [F, zero_mul, zero_pow two_ne_zero, mul_zero, add_zero] at hF0
  exact hg0 (((mul_eq_zero.mp ((mul_eq_zero.mp hF0).resolve_left hP0))).resolve_left
    (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (m + 1))
      (by exact_mod_cast Nat.succ_ne_zero m)))

end Helpers

/-! ### 1. Gauss's Second Summation Theorem at `z = 1 / 2` -/

namespace Complex

/-- **Gauss's second summation theorem** over `ℂ`: for any `a, b : ℂ` with
`(a + b + 1) / 2 + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, b; (a + b + 1) / 2; 1 / 2) =`
`Γ(1 / 2) * Γ((a + b + 1) / 2) / (Γ((a + 1) / 2) * Γ((b + 1) / 2))`. -/
theorem ordinaryHypergeometric_gauss_second (a b : ℂ)
    (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0) :
    ₂F₁ a b ((a + b + 1) / 2) (1 / 2) =
      Gamma (1 / 2) * Gamma ((a + b + 1) / 2) /
        (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2)) := by
  have hquad : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2),
      ₂F₁ a b ((a + b + 1) / 2) (t : ℂ) =
        ₂F₁ (a / 2) (b / 2) ((a + b + 1) / 2) ((4 * t * (1 - t) : ℝ) : ℂ) := by
    intro t ht
    have hS_open : IsOpen {w : ℂ | ‖w‖ < 1 ∧ ‖4 * w * (1 - w)‖ < 1} :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_norm.comp
          ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)))
          continuous_const)
    have hsub : ∀ s ∈ Set.Icc (0 : ℝ) t,
        (s : ℂ) ∈ {w : ℂ | ‖w‖ < 1 ∧ ‖4 * w * (1 - w)‖ < 1} := fun s hs ↦ by
      have hs12 : s < 1 / 2 := hs.2.trans_lt ht.2
      refine ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith, ?_⟩
      rw [show 4 * (s : ℂ) * (1 - (s : ℂ)) = ((4 * s * (1 - s) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hs.1]),
        show 4 * s * (1 - s) = 1 - (1 - 2 * s) ^ 2 by ring]
      linarith [sq_pos_of_pos (by linarith : 0 < 1 - 2 * s)]
    obtain ⟨δ, hδ, hrect⟩ := exists_complexRect_subset_of_isOpen ht.1 hS_open hsub
    simpa [ofReal_mul, ofReal_sub, ofReal_one] using ordinaryHypergeometric_quad_four_mul
      (isOpen_complexRect _ _ _) (isPreconnected_complexRect _ _ _)
      (by simp only [mem_complexRect_iff, zero_re, zero_im]
          exact ⟨by linarith, by linarith [ht.1], by linarith, hδ⟩)
      hrect hc
      (by simp only [mem_complexRect_iff, ofReal_re, ofReal_im]
          exact ⟨by linarith [ht.1], by linarith, by linarith, hδ⟩)
  have hL : Tendsto (fun t : ℝ ↦ ₂F₁ a b ((a + b + 1) / 2) (t : ℂ))
      (𝓝[<] (1 / 2 : ℝ)) (𝓝 (₂F₁ a b ((a + b + 1) / 2) (1 / 2 : ℂ))) := by
    have hct := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b ((a + b + 1) / 2)
      ((1 / 2 : ℝ) : ℂ) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).continuousAt
    simpa only [Function.comp_def, ofReal_div, ofReal_one, ofReal_ofNat] using
      hct.tendsto.comp (continuous_ofReal.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[<] (1 / 2 : ℝ) ≤ 𝓝 (1 / 2)))
  have hcab : 0 < ((a + b + 1) / 2 - a / 2 - b / 2).re := by
    rw [show (a + b + 1) / 2 - a / 2 - b / 2 = (1 / 2 : ℂ) by ring]; norm_num
  have hR : Tendsto (fun t : ℝ ↦
      ∑' n : ℕ, ordinaryHypergeometricCoefficient (a / 2) (b / 2) ((a + b + 1) / 2) n *
        ((4 * t * (1 - t) : ℝ) : ℂ) ^ n) (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (∑' n : ℕ, ordinaryHypergeometricCoefficient (a / 2) (b / 2) ((a + b + 1) / 2) n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_norm_ordinaryHypergeometricCoefficient hc hcab) (fun n ↦ ?_) ?_
    · have hcont : Continuous (fun t : ℝ ↦ ((4 * t * (1 - t) : ℝ) : ℂ) ^ n) := by fun_prop
      have hpow : Tendsto (fun t : ℝ ↦ ((4 * t * (1 - t) : ℝ) : ℂ) ^ n)
          (𝓝[<] (1 / 2 : ℝ)) (𝓝 ((1 : ℂ) ^ n)) := by
        rw [← (by norm_num : ((4 * (1 / 2 : ℝ) * (1 - 1 / 2) : ℝ) : ℂ) ^ n = (1 : ℂ) ^ n)]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hpow.const_mul _
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht n
      have h0 : 0 ≤ 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
      have h1 : 4 * t * (1 - t) ≤ 1 := by
        rw [show 4 * t * (1 - t) = 1 - (1 - 2 * t) ^ 2 by ring]; linarith [sq_nonneg (1 - 2 * t)]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0 h1)
  have hRL : Tendsto (fun t : ℝ ↦ ₂F₁ a b ((a + b + 1) / 2) (t : ℂ)) (𝓝[<] (1 / 2 : ℝ))
      (𝓝 (∑' n : ℕ, ordinaryHypergeometricCoefficient (a / 2) (b / 2) ((a + b + 1) / 2) n)) := by
    refine hR.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have hnorm : ‖((4 * t * (1 - t) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [ht.1, ht.2]),
        show 4 * t * (1 - t) = 1 - (1 - 2 * t) ^ 2 by ring]
      linarith [sq_pos_of_pos (by linarith [ht.2] : 0 < 1 - 2 * t)]
    rw [(hasSum_ordinaryHypergeometric (a / 2) (b / 2) ((a + b + 1) / 2) hnorm).tsum_eq,
      ← hquad t ⟨ht.1.le, ht.2⟩]
  have hval := tendsto_nhds_unique hL hRL
  rw [tsum_ordinaryHypergeometricCoefficient hc hcab] at hval
  rw [hval, show (a + b + 1) / 2 - a / 2 - b / 2 = (1 / 2 : ℂ) by ring,
    show (a + b + 1) / 2 - a / 2 = (b + 1) / 2 by ring,
    show (a + b + 1) / 2 - b / 2 = (a + 1) / 2 by ring]; ring_nf

end Complex

namespace Real

/-- **Gauss's second summation theorem** over `ℝ`: for any `a, b : ℝ` with
`(a + b + 1) / 2 + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, b; (a + b + 1) / 2; 1 / 2) =`
`Γ(1 / 2) * Γ((a + b + 1) / 2) / (Γ((a + 1) / 2) * Γ((b + 1) / 2))`. -/
theorem ordinaryHypergeometric_gauss_second (a b : ℝ)
    (hc : ∀ n : ℕ, (a + b + 1) / 2 + n ≠ 0) :
    ₂F₁ a b ((a + b + 1) / 2) (1 / 2) =
      Real.Gamma (1 / 2) * Real.Gamma ((a + b + 1) / 2) /
        (Real.Gamma ((a + 1) / 2) * Real.Gamma ((b + 1) / 2)) := by
  have hC := Complex.ordinaryHypergeometric_gauss_second (a : ℂ) (b : ℂ)
    (fun n ↦ by simpa using ofReal_add_natCast_ne_zero hc n)
  rw [← Complex.ofReal_inj]; push_cast
  simp only [ofReal_ordinaryHypergeometric, ← Complex.Gamma_ofReal]; push_cast; exact hC

end Real

/-! ### 2. Bailey's Summation Theorem at `z = 1 / 2` -/

namespace Complex

/-- **Bailey's summation theorem** over `ℂ`: for any `a, c : ℂ` with `c + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, 1 - a; c; 1 / 2) = Γ(c / 2) * Γ((c + 1) / 2) / (Γ((c + a) / 2) * Γ((c - a + 1) / 2))`. -/
theorem ordinaryHypergeometric_bailey (a : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    ₂F₁ a (1 - a) c (1 / 2) =
      Gamma (c / 2) * Gamma ((c + 1) / 2) /
        (Gamma ((c + a) / 2) * Gamma ((c - a + 1) / 2)) := by
  rw [ordinaryHypergeometric_euler_ball a (1 - a) hc (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)]
  have hgs := ordinaryHypergeometric_gauss_second (c - a) (c - (1 - a))
    (by simpa [show c - a + (c - (1 - a)) + 1 = 2 * c by ring] using hc)
  rw [show (c - a + (c - (1 - a)) + 1) / 2 = c by ring] at hgs
  have hpow : (1 - (1 / 2 : ℂ)) ^ (c - a - (1 - a)) = (2 : ℂ) ^ (1 - c) := by
    rw [show (1 - (1 / 2 : ℂ)) = (1 / 2 : ℂ) by norm_num, inv_two_cpow]; congr 1; ring
  have hdup := Gamma_mul_Gamma_add_half (c / 2)
  rw [show c / 2 + 1 / 2 = (c + 1) / 2 by ring, show 2 * (c / 2) = c by ring,
    ← Real.Gamma_one_half_eq, ← Complex.Gamma_ofReal] at hdup
  push_cast at hdup
  rw [hgs, hpow, show (c - (1 - a) + 1) / 2 = (c + a) / 2 by ring,
    mul_div_assoc', mul_comm (Gamma ((c - a + 1) / 2))]
  congr 1; linear_combination hdup.symm

end Complex

namespace Real

/-- **Bailey's summation theorem** over `ℝ`: for any `a, c : ℝ` with `c + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, 1 - a; c; 1 / 2) = Γ(c / 2) * Γ((c + 1) / 2) / (Γ((c + a) / 2) * Γ((c - a + 1) / 2))`. -/
theorem ordinaryHypergeometric_bailey (a : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    ₂F₁ a (1 - a) c (1 / 2) =
      Real.Gamma (c / 2) * Real.Gamma ((c + 1) / 2) /
        (Real.Gamma ((c + a) / 2) * Real.Gamma ((c - a + 1) / 2)) := by
  have hC := Complex.ordinaryHypergeometric_bailey (a : ℂ) (ofReal_add_natCast_ne_zero hc)
  rw [← Complex.ofReal_inj]; push_cast
  simp only [ofReal_ordinaryHypergeometric, ← Complex.Gamma_ofReal]; push_cast; exact hC

end Real

/-! ### 3. Kummer's Theorem at `z = -1` -/

namespace Complex

private lemma kummer_dupl_of_re_lt_half {a b : ℂ} (hc : ∀ n : ℕ, (1 + a - b) + n ≠ 0)
    (hb : b.re < 1 / 2) :
    ₂F₁ a b (1 + a - b) (-1) =
      (2 : ℂ) ^ (-a) * Gamma (1 + a - b) * Gamma (1 / 2) /
        (Gamma ((1 + a) / 2) * Gamma (1 + a / 2 - b)) := by
  have hpfaff : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ₂F₁ a (1 + a - 2 * b) (1 + a - b) ((r / (1 + r) : ℝ) : ℂ) =
        (1 - ((r / (1 + r) : ℝ) : ℂ)) ^ (-a) * ₂F₁ a b (1 + a - b) (-(r : ℂ)) := by
    intro r hr
    have hr1_pos : 0 < 1 + r := by linarith [hr.1]
    have hx_lt_half : r / (1 + r) < 1 / 2 :=
      (div_lt_div_iff₀ hr1_pos (by norm_num)).mpr (by linarith [hr.2])
    have hx_norm : ‖((r / (1 + r) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.1.le hr1_pos.le)]
      linarith
    have hquot_eq : ((r / (1 + r) : ℝ) : ℂ) / (((r / (1 + r) : ℝ) : ℂ) - 1) = -(r : ℂ) := by
      have hr1C : (1 + (r : ℂ)) ≠ 0 := by exact_mod_cast hr1_pos.ne'
      push_cast; field_simp [hr1C]; ring
    have hquot_norm : ‖((r / (1 + r) : ℝ) : ℂ) / (((r / (1 + r) : ℝ) : ℂ) - 1)‖ < 1 := by
      rw [hquot_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2
    have hP := ordinaryHypergeometric_pfaff_ball a (1 + a - 2 * b) hc hx_norm hquot_norm
    rwa [show 1 + a - b - (1 + a - 2 * b) = b by ring, hquot_eq] at hP
  have hL : Tendsto (fun r : ℝ ↦ ₂F₁ a (1 + a - 2 * b) (1 + a - b) ((r / (1 + r) : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (₂F₁ a (1 + a - 2 * b) (1 + a - b) (1 / 2 : ℂ))) := by
    have hct := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (1 + a - 2 * b) (1 + a - b)
      (1 / 2 : ℂ) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).continuousAt
    have h1 : ContinuousAt (fun r : ℝ ↦ ((r / (1 + r) : ℝ) : ℂ)) 1 :=
      continuous_ofReal.continuousAt.comp
        (continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num))
    exact hct.tendsto.comp ((h1.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by norm_num))
  have hcab : 0 < ((1 + a - b) - a - b).re := by
    rw [show (1 + a - b) - a - b = 1 - 2 * b by ring, sub_re, one_re, mul_re, re_ofNat, im_ofNat,
      zero_mul, sub_zero]
    linarith
  have hpow_lim : Tendsto (fun r : ℝ ↦ (1 - ((r / (1 + r) : ℝ) : ℂ)) ^ (-a))
      (𝓝[<] (1 : ℝ)) (𝓝 ((1 / 2 : ℂ) ^ (-a))) := by
    have h1 : ContinuousAt (fun r : ℝ ↦ (1 + r)⁻¹) 1 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    have hcp : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (-a)) (𝓝 (1 / 2 : ℝ))
        (𝓝 ((1 / 2 : ℂ) ^ (-a))) := by
      simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using
        (continuousAt_ofReal_cpow_const (1 / 2 : ℝ) (-a) (Or.inr (by norm_num))).tendsto
    refine (hcp.comp ((h1.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by norm_num))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr1 : (1 + (r : ℂ)) ≠ 0 := by exact_mod_cast (by linarith [hr.1] : 1 + r ≠ 0)
    simp only [Function.comp_apply, ofReal_inv, ofReal_add, ofReal_one, ofReal_div]
    congr 1; field_simp [hr1]; ring
  have hser_lim : Tendsto (fun r : ℝ ↦
      ∑' n : ℕ, ordinaryHypergeometricCoefficient a b (1 + a - b) n * (-(r : ℂ)) ^ n)
      (𝓝[<] (1 : ℝ))
      (𝓝 (∑' n : ℕ, ordinaryHypergeometricCoefficient a b (1 + a - b) n * (-1 : ℂ) ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_norm_ordinaryHypergeometricCoefficient hc hcab) (fun n ↦ ?_) ?_
    · have hcont : Continuous (fun r : ℝ ↦ (-(r : ℂ)) ^ n) := by fun_prop
      have hpow : Tendsto (fun r : ℝ ↦ (-(r : ℂ)) ^ n) (𝓝[<] (1 : ℝ)) (𝓝 ((-1 : ℂ) ^ n)) := by
        simpa using hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
      exact hpow.const_mul _
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr n
      rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
  have hR : Tendsto (fun r : ℝ ↦ ₂F₁ a (1 + a - 2 * b) (1 + a - b) ((r / (1 + r) : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 ((1 / 2 : ℂ) ^ (-a) * ₂F₁ a b (1 + a - b) (-1))) := by
    have hmul := hpow_lim.mul hser_lim
    rw [show (∑' n : ℕ, ordinaryHypergeometricCoefficient a b (1 + a - b) n * (-1 : ℂ) ^ n) =
        ₂F₁ a b (1 + a - b) (-1) by rw [ordinaryHypergeometric_eq_tsum]; simp [smul_eq_mul]]
      at hmul
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr_norm : ‖-(r : ℂ)‖ < 1 := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]; exact hr.2
    rw [(hasSum_ordinaryHypergeometric a b (1 + a - b) hr_norm).tsum_eq, ← hpfaff r hr]
  have hgs := ordinaryHypergeometric_gauss_second a (1 + a - 2 * b)
    (by simpa [show a + (1 + a - 2 * b) + 1 = 2 * (1 + a - b) by ring] using hc)
  rw [show (a + (1 + a - 2 * b) + 1) / 2 = 1 + a - b by ring,
    show (a + 1) / 2 = (1 + a) / 2 by ring,
    show (1 + a - 2 * b + 1) / 2 = 1 + a / 2 - b by ring] at hgs
  have hpow_mul : (2 : ℂ) ^ (-a) * (1 / 2 : ℂ) ^ (-a) = 1 := by
    rw [inv_two_cpow, neg_neg, ← cpow_add _ _ two_ne_zero, neg_add_cancel, cpow_zero]
  have hscaled := congrArg ((2 : ℂ) ^ (-a) * ·) (tendsto_nhds_unique hL hR)
  rw [hgs, ← mul_assoc, hpow_mul, one_mul] at hscaled; rw [← hscaled]; ring

private lemma kummer_dupl_of_neg_nat (m : ℕ) (b : ℂ) (hc : ∀ n : ℕ, (1 - (m : ℂ) - b) + n ≠ 0) :
    ₂F₁ (-(m : ℂ)) b (1 - m - b) (-1) =
      (2 : ℂ) ^ (m : ℂ) * Gamma (1 - m - b) * Gamma (1 / 2) /
        (Gamma ((1 - (m : ℂ)) / 2) * Gamma (1 - (m : ℂ) / 2 - b)) := by
  let PL : ℂ[X] := ∑ n ∈ range (m + 1),
    C ((n ! : ℂ)⁻¹ * (ascPochhammer ℂ n).eval (-(m : ℂ)) * (-1 : ℂ) ^ n) *
      ((ascPochhammer ℂ n).comp X) *
      ((ascPochhammer ℂ (m - n)).comp (C (1 - (m : ℂ) + n) - X))
  have hPL_eval : ∀ β : ℂ, (∀ n : ℕ, (1 - (m : ℂ) - β) + n ≠ 0) →
      PL.eval β = (ascPochhammer ℂ m).eval (1 - m - β) *
        ₂F₁ (-(m : ℂ)) β (1 - m - β) (-1) := fun β hβ ↦ by
    rw [Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum, mul_sum]
    simp only [PL, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
    refine sum_congr rfl fun n hn ↦ ?_
    have hsplit : (ascPochhammer ℂ m).eval (1 - (m : ℂ) - β) =
        (ascPochhammer ℂ n).eval (1 - (m : ℂ) - β) *
          (ascPochhammer ℂ (m - n)).eval (1 - (m : ℂ) + n - β) := by
      have h := TauCeti.ascPochhammer_add_eval (1 - (m : ℂ) - β) n (m - n)
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hn))] at h
      simpa only [show 1 - (m : ℂ) - β + n = 1 - (m : ℂ) + n - β by ring] using h
    simp only [ordinaryHypergeometricCoefficient]
    rw [hsplit]; field_simp [ascPochhammer_eval_ne_zero_of_forall n hβ]
  have hpm_ne := ascPochhammer_eval_ne_zero_of_forall m hc
  let seq : ℕ → ℂ := fun k ↦ -((m + 2 + k : ℕ) : ℂ)
  have hseq_re_eq : ∀ k : ℕ, (seq k).re = -((m : ℝ) + 2 + k) := fun k ↦ by
    simp only [seq, neg_re, natCast_re]; push_cast; rfl
  have hseq_inj : Function.Injective seq := fun k₁ k₂ hk ↦ by
    have hre := congrArg Complex.re hk; rw [hseq_re_eq k₁, hseq_re_eq k₂] at hre
    exact_mod_cast (by linarith : (k₁ : ℝ) = k₂)
  have hseq_re : ∀ k : ℕ, (seq k).re < 1 / 2 := fun k ↦ by
    rw [hseq_re_eq k]; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
  have hseq_hc : ∀ k n : ℕ, (1 + (-(m : ℂ)) - seq k) + n ≠ 0 := fun k n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, sub_re, neg_re, one_re, natCast_re, zero_re] at hre
    rw [hseq_re_eq k] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · let PR : ℂ[X] := C ((2 : ℂ) ^ (2 * j : ℕ) * Gamma (1 / 2) / Gamma (1 / 2 - j)) *
      ((ascPochhammer ℂ j).comp (C (1 - (j : ℂ)) - X))
    have hPR_eval : ∀ β : ℂ, (∀ n : ℕ, (1 - ((2 * j : ℕ) : ℂ) - β) + n ≠ 0) →
        PR.eval β = (ascPochhammer ℂ (2 * j)).eval (1 - ((2 * j : ℕ) : ℂ) - β) *
          ((2 : ℂ) ^ ((2 * j : ℕ) : ℂ) * Gamma (1 / 2) * Gamma (1 - ((2 * j : ℕ) : ℂ) - β) /
            (Gamma ((1 - ((2 * j : ℕ) : ℂ)) / 2) *
              Gamma (1 - ((2 * j : ℕ) : ℂ) / 2 - β))) := fun β hβ ↦ by
      let s : ℂ := 1 - ((2 * j : ℕ) : ℂ) - β
      have hs_ne : ∀ k : ℕ, s ≠ -(k : ℂ) := fun k hk ↦ hβ k (by linear_combination hk)
      have hGs_ne := Gamma_ne_zero hs_ne
      have hGshift : Gamma (1 - (j : ℂ) - β) = (ascPochhammer ℂ j).eval s * Gamma s := by
        have h := Gamma_add_nat_div_Gamma_eq (n := j) s hs_ne
        rw [show s + j = 1 - (j : ℂ) - β by dsimp only [s]; push_cast; ring] at h
        exact (div_eq_iff hGs_ne).mp h
      have hps_split : (ascPochhammer ℂ (2 * j)).eval s =
          (ascPochhammer ℂ j).eval s * (ascPochhammer ℂ j).eval (1 - (j : ℂ) - β) := by
        have h := TauCeti.ascPochhammer_add_eval s j j
        rwa [show j + j = 2 * j by omega,
          show s + j = 1 - (j : ℂ) - β by dsimp only [s]; push_cast; ring] at h
      have hGhalf : Gamma ((1 - ((2 * j : ℕ) : ℂ)) / 2) ≠ 0 := Gamma_ne_zero fun k hk ↦ by
        push_cast at hk
        have hre := congrArg Complex.re (by linear_combination 2 * hk : (1 : ℂ) - 2 * j = -(2 * k))
        simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
          natCast_re, neg_re] at hre
        have h2int : (1 : ℤ) = 2 * ((j : ℤ) - (k : ℤ)) := by
          exact_mod_cast (by linarith : (1 : ℝ) = 2 * ((j : ℝ) - (k : ℝ)))
        omega
      simp only [PR, eval_mul, eval_C, eval_comp, eval_sub, eval_X, cpow_natCast]
      change _ = (ascPochhammer ℂ (2 * j)).eval s * _
      rw [hps_split, show (1 - ((2 * j : ℕ) : ℂ)) / 2 = 1 / 2 - (j : ℂ) by push_cast; ring,
        show 1 - ((2 * j : ℕ) : ℂ) / 2 - β = 1 - (j : ℂ) - β by push_cast; ring, hGshift]
      change _ = (ascPochhammer ℂ j).eval s * (ascPochhammer ℂ j).eval (1 - (j : ℂ) - β) *
        ((2 : ℂ) ^ (2 * j) * Gamma (1 / 2) * Gamma s /
          (Gamma (1 / 2 - j) * ((ascPochhammer ℂ j).eval s * Gamma s)))
      have hps_ne : (ascPochhammer ℂ j).eval s ≠ 0 := ascPochhammer_eval_ne_zero_of_forall j hβ
      field_simp [hGs_ne, hps_ne, hGhalf]
    have hpoly_eq : PL = PR := by
      rw [← sub_eq_zero]
      refine eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective hseq_inj).mono ?_)
      rintro _ ⟨k, rfl⟩
      rw [Set.mem_ofPred_eq, IsRoot.def, eval_sub, sub_eq_zero]
      have hβ_hc : ∀ n : ℕ, (1 - ((2 * j : ℕ) : ℂ) - seq k) + n ≠ 0 := fun n ↦ by
        simpa [sub_eq_add_neg] using hseq_hc k n
      rw [hPL_eval (seq k) hβ_hc, hPR_eval (seq k) hβ_hc]
      have hkd := kummer_dupl_of_re_lt_half (a := -((2 * j : ℕ) : ℂ)) (b := seq k)
        (by simpa [sub_eq_add_neg] using hseq_hc k) (hseq_re k)
      rw [show 1 + -((2 * j : ℕ) : ℂ) - seq k = 1 - ((2 * j : ℕ) : ℂ) - seq k by ring, neg_neg,
        show (1 + -((2 * j : ℕ) : ℂ)) / 2 = (1 - ((2 * j : ℕ) : ℂ)) / 2 by ring,
        show 1 + -((2 * j : ℕ) : ℂ) / 2 - seq k = 1 - ((2 * j : ℕ) : ℂ) / 2 - seq k by ring] at hkd
      rw [hkd]; ring
    have hev := congrArg (fun p : ℂ[X] ↦ p.eval b) hpoly_eq
    rw [hPL_eval b hc, hPR_eval b hc] at hev; exact (mul_left_cancel₀ hpm_ne hev).trans (by ring)
  · have hG0 : Gamma ((1 - ((2 * j + 1 : ℕ) : ℂ)) / 2) = 0 := by
      rw [show (1 - ((2 * j + 1 : ℕ) : ℂ)) / 2 = -(j : ℂ) by push_cast; ring,
        Gamma_neg_nat_eq_zero]
    rw [hG0, zero_mul, div_zero]
    have hPL_zero : PL = 0 := by
      refine eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective hseq_inj).mono ?_)
      rintro _ ⟨k, rfl⟩
      rw [Set.mem_ofPred_eq, IsRoot.def,
        hPL_eval (seq k) (fun n ↦ by simpa [sub_eq_add_neg] using hseq_hc k n)]
      have hkd := kummer_dupl_of_re_lt_half (a := -((2 * j + 1 : ℕ) : ℂ)) (b := seq k)
        (by simpa [sub_eq_add_neg] using hseq_hc k) (hseq_re k)
      rw [show 1 + -((2 * j + 1 : ℕ) : ℂ) - seq k = 1 - ((2 * j + 1 : ℕ) : ℂ) - seq k by ring,
        show (1 + -((2 * j + 1 : ℕ) : ℂ)) / 2 = -(j : ℂ) by push_cast; ring,
        Gamma_neg_nat_eq_zero, zero_mul, div_zero] at hkd
      rw [hkd, mul_zero]
    have hev : PL.eval b = 0 := by rw [hPL_zero, eval_zero]
    rw [hPL_eval b hc] at hev; exact (mul_eq_zero.mp hev).resolve_left hpm_ne

/-- **Kummer's theorem at `z = -1` (duplication form)** over `ℂ`: assuming
`(1 + a - b) + n ≠ 0` (`∀ n : ℕ`) and either `b.re < 1 / 2`, `a ∈ -ℕ`, or `b ∈ -ℕ`,
`₂F₁(a, b; 1 + a - b; -1) =`
`2 ^ (-a) * Γ(1 + a - b) * Γ(1 / 2) / (Γ((1 + a) / 2) * Γ(1 + a / 2 - b))`. -/
theorem ordinaryHypergeometric_kummer_dupl (a b : ℂ)
    (hc : ∀ n : ℕ, (1 + a - b) + n ≠ 0)
    (hconv : b.re < 1 / 2 ∨ (∃ k : ℕ, a = -(k : ℂ)) ∨ (∃ k : ℕ, b = -(k : ℂ))) :
    ₂F₁ a b (1 + a - b) (-1) =
      (2 : ℂ) ^ (-a) * Gamma (1 + a - b) * Gamma (1 / 2) /
        (Gamma ((1 + a) / 2) * Gamma (1 + a / 2 - b)) := by
  rcases hconv with hb | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact kummer_dupl_of_re_lt_half hc hb
  · have hkd := kummer_dupl_of_neg_nat k b (by simpa [sub_eq_add_neg, add_assoc] using hc)
    rw [show 1 + -(k : ℂ) - b = 1 - k - b by ring,
      show (1 + -(k : ℂ)) / 2 = (1 - k) / 2 by ring,
      show 1 + -(k : ℂ) / 2 - b = 1 - (k : ℂ) / 2 - b by ring, hkd, neg_neg]
  · refine kummer_dupl_of_re_lt_half hc ?_
    simp only [neg_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]

/-- **Kummer's theorem at `z = -1`** over `ℂ`: assuming `1 + a ≠ -k` (`∀ k : ℕ`),
`(1 + a - b) + n ≠ 0` (`∀ n : ℕ`), and `b.re < 1 / 2 ∨ a ∈ -ℕ ∨ b ∈ -ℕ`,
`₂F₁(a, b; 1 + a - b; -1) = Γ(1 + a - b) * Γ(1 + a / 2) / (Γ(1 + a) * Γ(1 + a / 2 - b))`. -/
theorem ordinaryHypergeometric_kummer (a b : ℂ)
    (ha : ∀ k : ℕ, 1 + a ≠ -(k : ℂ)) (hc : ∀ n : ℕ, (1 + a - b) + n ≠ 0)
    (hconv : b.re < 1 / 2 ∨ (∃ k : ℕ, a = -(k : ℂ)) ∨ (∃ k : ℕ, b = -(k : ℂ))) :
    ₂F₁ a b (1 + a - b) (-1) =
      Gamma (1 + a - b) * Gamma (1 + a / 2) /
        (Gamma (1 + a) * Gamma (1 + a / 2 - b)) := by
  rw [ordinaryHypergeometric_kummer_dupl a b hc hconv]
  have ha_half : ∀ k : ℕ, (1 + a) / 2 ≠ -(k : ℂ) := fun k hk ↦
    ha (2 * k) (by push_cast; linear_combination 2 * hk)
  have hdup := Gamma_mul_Gamma_add_half ((1 + a) / 2)
  rw [show (1 + a) / 2 + 1 / 2 = 1 + a / 2 by ring,
    show 2 * ((1 + a) / 2) = 1 + a by ring,
    show 1 - (1 + a) = -a by ring, ← Real.Gamma_one_half_eq, ← Complex.Gamma_ofReal] at hdup
  push_cast at hdup
  have hratio : (2 : ℂ) ^ (-a) * Gamma (1 / 2) / Gamma ((1 + a) / 2) =
      Gamma (1 + a / 2) / Gamma (1 + a) := by
    rw [div_eq_div_iff (Gamma_ne_zero ha_half) (Gamma_ne_zero ha)]; linear_combination -hdup
  calc (2 : ℂ) ^ (-a) * Gamma (1 + a - b) * Gamma (1 / 2) /
        (Gamma ((1 + a) / 2) * Gamma (1 + a / 2 - b))
      = ((2 : ℂ) ^ (-a) * Gamma (1 / 2) / Gamma ((1 + a) / 2)) *
          (Gamma (1 + a - b) / Gamma (1 + a / 2 - b)) := by ring
    _ = _ := by rw [hratio]; ring

end Complex

namespace Real

/-- **Kummer's theorem at `z = -1` (duplication form)** over `ℝ`. -/
theorem ordinaryHypergeometric_kummer_dupl (a b : ℝ)
    (hc : ∀ n : ℕ, (1 + a - b) + n ≠ 0)
    (hconv : b < 1 / 2 ∨ (∃ k : ℕ, a = -(k : ℝ)) ∨ (∃ k : ℕ, b = -(k : ℝ))) :
    ₂F₁ a b (1 + a - b) (-1) =
      (2 : ℝ) ^ (-a) * Real.Gamma (1 + a - b) * Real.Gamma (1 / 2) /
        (Real.Gamma ((1 + a) / 2) * Real.Gamma (1 + a / 2 - b)) := by
  have hC := Complex.ordinaryHypergeometric_kummer_dupl (a : ℂ) (b : ℂ)
    (fun n ↦ by simpa using ofReal_add_natCast_ne_zero hc n) (kummer_conv_ofReal hconv)
  rw [← Complex.ofReal_inj]; push_cast [Complex.ofReal_cpow zero_le_two]
  simp only [ofReal_ordinaryHypergeometric, ← Complex.Gamma_ofReal]; push_cast; exact hC

/-- **Kummer's theorem at `z = -1`** over `ℝ`. -/
theorem ordinaryHypergeometric_kummer (a b : ℝ)
    (ha : ∀ k : ℕ, 1 + a ≠ -(k : ℝ)) (hc : ∀ n : ℕ, (1 + a - b) + n ≠ 0)
    (hconv : b < 1 / 2 ∨ (∃ k : ℕ, a = -(k : ℝ)) ∨ (∃ k : ℕ, b = -(k : ℝ))) :
    ₂F₁ a b (1 + a - b) (-1) =
      Real.Gamma (1 + a - b) * Real.Gamma (1 + a / 2) /
        (Real.Gamma (1 + a) * Real.Gamma (1 + a / 2 - b)) := by
  have haC : ∀ k : ℕ, 1 + (a : ℂ) ≠ -(k : ℂ) := fun k hk ↦
    ha k (Complex.ofReal_inj.mp (by push_cast; exact hk))
  have hC := Complex.ordinaryHypergeometric_kummer (a : ℂ) (b : ℂ) haC
    (fun n ↦ by simpa using ofReal_add_natCast_ne_zero hc n) (kummer_conv_ofReal hconv)
  rw [← Complex.ofReal_inj]; push_cast
  simp only [ofReal_ordinaryHypergeometric, ← Complex.Gamma_ofReal]; push_cast; exact hC

end Real

/-! ### 4. Zucker–Joyce Transformation -/

namespace Complex

private lemma norm_one_add_mul_div_two_lt_one {s x : ℂ} (hs : s ^ 2 = 1) (hx : ‖x‖ < 1) :
    ‖(1 + s * x) / 2‖ < 1 := by
  have hsn : ‖s‖ = 1 := by
    have hsq : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs, norm_one]
    nlinarith [norm_nonneg s]
  calc ‖(1 + s * x) / 2‖ = ‖1 + s * x‖ / 2 := by rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    _ ≤ (‖(1 : ℂ)‖ + ‖s * x‖) / 2 := by gcongr; exact norm_add_le _ _
    _ < 1 := by rw [norm_one, norm_mul, hsn, one_mul]; linarith

private lemma zucker_joyce_branch_ode {a b s x : ℂ}
    (hc : ∀ n : ℕ, (a + b + 1 / 2) + n ≠ 0) (hs : s ^ 2 = 1) (hx : ‖x‖ < 1) :
    let g : ℂ → ℂ := fun w ↦ ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 + s * w) / 2)
    (1 - x ^ 2) * deriv (deriv g) x - (2 * a + 2 * b + 1) * x * deriv g x -
      4 * a * b * g x = 0 := by
  intro g
  let u : ℂ → ℂ := ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2)
  let phi : ℂ → ℂ := fun w ↦ (1 + s * w) / 2
  have hu_ball := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (2 * a) (2 * b) (a + b + 1 / 2)
  have hphi_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, phi w ∈ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢; exact norm_one_add_mul_div_two_lt_one hs hw
  have hphi_d : ∀ w : ℂ, HasDerivAt phi (s / 2) w := fun w ↦
    (((hasDerivAt_id w).const_mul s).const_add 1 |>.div_const 2).congr_deriv (by simp)
  have hd1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g (deriv u (phi w) * (s / 2)) w :=
    fun w hw ↦ (hu_ball (phi w) (hphi_ball w hw)).differentiableAt.hasDerivAt.comp w (hphi_d w)
  have hx_ball : x ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hev : deriv g =ᶠ[𝓝 x] fun w ↦ deriv u (phi w) * (s / 2) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx_ball) fun w hw ↦ (hd1 w hw).deriv
  have hd2 : HasDerivAt (fun w ↦ deriv u (phi w) * (s / 2))
      ((deriv (deriv u) (phi x) * (s / 2)) * (s / 2)) x :=
    ((hu_ball (phi x) (hphi_ball x hx_ball)).deriv.differentiableAt.hasDerivAt.comp x
      (hphi_d x)).mul_const (s / 2)
  have hg1 : deriv g x = deriv u (phi x) * (s / 2) := (hd1 x hx_ball).deriv
  have hg2 : deriv (deriv g) x = deriv (deriv u) (phi x) * (1 / 4) := by
    rw [hev.deriv_eq, hd2.deriv]; linear_combination (deriv (deriv u) (phi x) / 4) * hs
  have hode := ordinaryHypergeometric_ode (2 * a) (2 * b) hc (norm_one_add_mul_div_two_lt_one hs hx)
  change phi x * (1 - phi x) * deriv (deriv u) (phi x) +
      (a + b + 1 / 2 - (2 * a + 2 * b + 1) * phi x) * deriv u (phi x) -
      2 * a * (2 * b) * u (phi x) = 0 at hode
  have hphi_mul : phi x * (1 - phi x) = (1 - x ^ 2) / 4 := by
    dsimp only [phi]; linear_combination -(x ^ 2 / 4) * hs
  have hphi_lin : a + b + 1 / 2 - (2 * a + 2 * b + 1) * phi x =
      -((2 * a + 2 * b + 1) * s * x) / 2 := by dsimp only [phi]; ring
  rw [hg1, hg2]
  change (1 - x ^ 2) * (deriv (deriv u) (phi x) * (1 / 4)) -
      (2 * a + 2 * b + 1) * x * (deriv u (phi x) * (s / 2)) - 4 * a * b * u (phi x) = 0
  rw [hphi_mul, hphi_lin] at hode; linear_combination hode

private lemma zucker_joyce_lhs_ode {a b x : ℂ} (hx : ‖x‖ < 1) :
    let f : ℂ → ℂ := fun w ↦ ₂F₁ a b (1 / 2) (w ^ 2)
    (1 - x ^ 2) * deriv (deriv f) x - (2 * a + 2 * b + 1) * x * deriv f x -
      4 * a * b * f x = 0 := by
  intro f
  let v : ℂ → ℂ := ₂F₁ a b (1 / 2)
  have hv_ball := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (1 / 2)
  have hsq_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
  have hd1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (deriv v (w ^ 2) * (2 * w)) w :=
    fun w hw ↦ (hv_ball (w ^ 2) (hsq_ball w hw)).differentiableAt.hasDerivAt.comp
      (h := fun z : ℂ ↦ z ^ 2) w (by simpa using hasDerivAt_pow 2 w)
  have hx_ball : x ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hev : deriv f =ᶠ[𝓝 x] fun w ↦ deriv v (w ^ 2) * (2 * w) :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx_ball) fun w hw ↦ (hd1 w hw).deriv
  have hd2 : HasDerivAt (fun w ↦ deriv v (w ^ 2) * (2 * w))
      ((deriv (deriv v) (x ^ 2) * (2 * x)) * (2 * x) + deriv v (x ^ 2) * 2) x :=
    ((hv_ball (x ^ 2) (hsq_ball x hx_ball)).deriv.differentiableAt.hasDerivAt.comp
      (h := fun z : ℂ ↦ z ^ 2) x (by simpa using hasDerivAt_pow 2 x)).mul
        (by simpa using (hasDerivAt_id x).const_mul 2)
  have hf1 : deriv f x = deriv v (x ^ 2) * (2 * x) := (hd1 x hx_ball).deriv
  have hf2 : deriv (deriv f) x = 4 * x ^ 2 * deriv (deriv v) (x ^ 2) + 2 * deriv v (x ^ 2) := by
    rw [hev.deriv_eq, hd2.deriv]; ring
  have hode := ordinaryHypergeometric_ode a b half_add_nat_ne_zero
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero)
  change x ^ 2 * (1 - x ^ 2) * deriv (deriv v) (x ^ 2) +
      (1 / 2 - (a + b + 1) * x ^ 2) * deriv v (x ^ 2) - a * b * v (x ^ 2) = 0 at hode
  rw [hf1, hf2]
  change (1 - x ^ 2) * (4 * x ^ 2 * deriv (deriv v) (x ^ 2) + 2 * deriv v (x ^ 2)) -
      (2 * a + 2 * b + 1) * x * (deriv v (x ^ 2) * (2 * x)) - 4 * a * b * v (x ^ 2) = 0
  linear_combination 4 * hode

private lemma analyticOnNhd_hg_branch {a b s : ℂ} (hs : s ^ 2 = 1) :
    AnalyticOnNhd ℂ (fun w ↦ ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 + s * w) / 2))
      (Metric.ball 0 1) := fun w hw ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (2 * a) (2 * b) (a + b + 1 / 2)
    ((1 + s * w) / 2) (by
      rw [Metric.mem_ball, dist_zero_right]
      exact norm_one_add_mul_div_two_lt_one hs hw)).comp
    (f := fun z : ℂ ↦ (1 + s * z) / 2)
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ (1 + s * z) / 2) w)

/-- **Zucker–Joyce transformation** over `ℂ`: for any `a, b : ℂ` with
`(a + b + 1 / 2) + n ≠ 0` (`∀ n : ℕ`) and `‖x‖ < 1`,
`(2 Γ(1 / 2) Γ(a + b + 1 / 2) / (Γ(a + 1 / 2) Γ(b + 1 / 2))) * ₂F₁(a, b; 1 / 2; x ^ 2)`
`= ₂F₁(2a, 2b; a + b + 1 / 2; (1 - x) / 2) + ₂F₁(2a, 2b; a + b + 1 / 2; (1 + x) / 2)`. -/
theorem ordinaryHypergeometric_zucker_joyce (a b : ℂ)
    (hc : ∀ n : ℕ, (a + b + 1 / 2) + n ≠ 0) {x : ℂ} (hx : ‖x‖ < 1) :
    (2 * Gamma (1 / 2) * Gamma (a + b + 1 / 2) / (Gamma (a + 1 / 2) * Gamma (b + 1 / 2))) *
        ₂F₁ a b (1 / 2) (x ^ 2) =
      ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 - x) / 2) +
        ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 + x) / 2) := by
  let C : ℂ :=
    2 * Gamma (1 / 2) * Gamma (a + b + 1 / 2) / (Gamma (a + 1 / 2) * Gamma (b + 1 / 2))
  let f : ℂ → ℂ := fun w ↦ ₂F₁ a b (1 / 2) (w ^ 2)
  let g₁ : ℂ → ℂ := fun w ↦ ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 - w) / 2)
  let g₂ : ℂ → ℂ := fun w ↦ ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 + w) / 2)
  let y : ℂ → ℂ := fun w ↦ C * f w - (g₁ w + g₂ w)
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 1) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b (1 / 2) (w ^ 2)
      (by rw [Metric.mem_ball, dist_zero_right, norm_pow]
          exact pow_lt_one₀ (norm_nonneg w) hw two_ne_zero)).comp
      (f := fun z : ℂ ↦ z ^ 2) (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) w)
  have hg₁_an : AnalyticOnNhd ℂ g₁ (Metric.ball 0 1) := by
    simpa [g₁, sub_eq_add_neg] using
      analyticOnNhd_hg_branch (a := a) (b := b) (s := -1) (by norm_num)
  have hg₂_an : AnalyticOnNhd ℂ g₂ (Metric.ball 0 1) := by
    simpa [g₂] using analyticOnNhd_hg_branch (a := a) (b := b) (s := 1) (by norm_num)
  have hy_an : AnalyticOnNhd ℂ y (Metric.ball 0 1) :=
    (analyticOnNhd_const.mul hf_an).sub (hg₁_an.add hg₂_an)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hy0 : y 0 = 0 := by
    have hgs := ordinaryHypergeometric_gauss_second (2 * a) (2 * b)
      (by simpa [show (2 * a + 2 * b + 1) / 2 = a + b + 1 / 2 by ring] using hc)
    rw [show (2 * a + 2 * b + 1) / 2 = a + b + 1 / 2 by ring,
      show (2 * a + 1) / 2 = a + 1 / 2 by ring, show (2 * b + 1) / 2 = b + 1 / 2 by ring] at hgs
    simp only [y, f, g₁, g₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ordinaryHypergeometric_zero, mul_one, sub_zero, add_zero]
    rw [show C = 2 * ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) (1 / 2) by
      rw [hgs]; dsimp only [C]; ring]
    ring
  have hy'0 : deriv y 0 = 0 := by
    have heven : (fun w : ℂ ↦ y (-w)) = y := funext fun w ↦ by
      simp only [y, f, g₁, g₂, neg_sq, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    have hneg : deriv y 0 = -deriv y 0 := by
      calc deriv y 0 = deriv (fun w : ℂ ↦ y (-w)) 0 := by rw [heven]
        _ = -deriv y 0 := by rw [deriv_comp_neg y 0, neg_zero]
    linear_combination hneg / 2
  have hy_ode : ∀ᶠ w in 𝓝 (0 : ℂ),
      (1 - w ^ 2) * deriv (deriv y) w - (2 * a + 2 * b + 1) * w * deriv y w -
        4 * a * b * y w = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h0] with w hw
    have hw_norm : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hev1 : deriv y =ᶠ[𝓝 w] fun t ↦ C * deriv f t - (deriv g₁ t + deriv g₂ t) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with t ht
      exact (((hf_an t ht).differentiableAt.hasDerivAt.const_mul C).sub
        ((hg₁_an t ht).differentiableAt.hasDerivAt.add
          (hg₂_an t ht).differentiableAt.hasDerivAt)).deriv
    have hy2 : deriv (deriv y) w =
        C * deriv (deriv f) w - (deriv (deriv g₁) w + deriv (deriv g₂) w) := by
      rw [hev1.deriv_eq]
      exact (((hf_an w hw).deriv.differentiableAt.hasDerivAt.const_mul C).sub
        ((hg₁_an w hw).deriv.differentiableAt.hasDerivAt.add
          (hg₂_an w hw).deriv.differentiableAt.hasDerivAt)).deriv
    have hode_g1 := zucker_joyce_branch_ode (a := a) (b := b) (s := -1) hc (by norm_num) hw_norm
    have hode_g2 := zucker_joyce_branch_ode (a := a) (b := b) (s := 1) hc (by norm_num) hw_norm
    rw [show (fun t ↦ ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 + (-1 : ℂ) * t) / 2)) = g₁ from
      funext fun t ↦ by simp [g₁, sub_eq_add_neg]] at hode_g1
    rw [show (fun t ↦ ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 + (1 : ℂ) * t) / 2)) = g₂ from
      funext fun t ↦ by simp [g₂]] at hode_g2
    rw [hev1.self_of_nhds, hy2]; dsimp only [y]
    linear_combination C * zucker_joyce_lhs_ode (a := a) (b := b) hw_norm - hode_g1 - hode_g2
  have hy_ev0 := eq_zero_of_analytic_ordinary_ode_zero (P := fun w ↦ 1 - w ^ 2)
    (Q := fun w ↦ -(2 * a + 2 * b + 1) * w) (R := fun _ ↦ -(4 * a * b))
    (by fun_prop) (by fun_prop) (by fun_prop) (hy_an 0 h0) (by norm_num) hy0 hy'0
    (hy_ode.mono fun w hw ↦ by linear_combination hw)
  have heqOn := hy_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected h0 (hy_ev0.filter_mono nhdsWithin_le_nhds).frequently
  exact sub_eq_zero.mp (heqOn (by simpa [Metric.mem_ball, dist_zero_right] using hx))

end Complex

namespace Real

/-- **Zucker–Joyce transformation** over `ℝ`: for `a, b : ℝ` with `(a + b + 1 / 2) + n ≠ 0`
(`∀ n : ℕ`) and `0 ≤ z < 1`,
`(2 Γ(1 / 2) Γ(a + b + 1 / 2) / (Γ(a + 1 / 2) Γ(b + 1 / 2))) * ₂F₁(a, b; 1 / 2; z)`
`= ₂F₁(2a, 2b; a + b + 1 / 2; (1 - √z) / 2) + ₂F₁(2a, 2b; a + b + 1 / 2; (1 + √z) / 2)`. -/
theorem ordinaryHypergeometric_zucker_joyce (a b : ℝ)
    (hc : ∀ n : ℕ, (a + b + 1 / 2) + n ≠ 0) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (2 * Real.Gamma (1 / 2) * Real.Gamma (a + b + 1 / 2) /
        (Real.Gamma (a + 1 / 2) * Real.Gamma (b + 1 / 2))) *
        ₂F₁ a b (1 / 2) z =
      ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 - Real.sqrt z) / 2) +
        ₂F₁ (2 * a) (2 * b) (a + b + 1 / 2) ((1 + Real.sqrt z) / 2) := by
  have hx_norm : ‖(Real.sqrt z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg z), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hz0 hz1
  have hC := Complex.ordinaryHypergeometric_zucker_joyce (a : ℂ) (b : ℂ)
    (fun n ↦ by simpa using ofReal_add_natCast_ne_zero hc n) hx_norm
  rw [show (Real.sqrt z : ℂ) ^ 2 = (z : ℂ) by rw [← Complex.ofReal_pow, Real.sq_sqrt hz0]] at hC
  rw [← Complex.ofReal_inj]; push_cast
  simp only [ofReal_ordinaryHypergeometric, ← Complex.Gamma_ofReal]; push_cast; exact hC

end Real

/-! ### 5. Elementary & Elliptic Expansions and Concrete Witnesses -/

namespace Real

/-- **Hypergeometric series expansion of `arcsin`**: for every `x : ℝ` with `|x| < 1`,
`x * ₂F₁(1 / 2, 1 / 2; 3 / 2; x ^ 2) = Real.arcsin x`. -/
theorem ordinaryHypergeometric_half_half_three_halves_sq {x : ℝ} (hx : |x| < 1) :
    x * ₂F₁ (1 / 2 : ℝ) (1 / 2) (3 / 2) (x ^ 2) = Real.arcsin x := by
  let f : ℝ → ℝ := fun t ↦ t * ₂F₁ (1 / 2 : ℝ) (1 / 2) (3 / 2) (t ^ 2) - Real.arcsin t
  have hc32 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hc12 : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hderiv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f 0 t := fun t ht ↦ by
    have ht_sq_abs : |t ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg t)]; exact (sq_lt_one_iff_abs_lt_one t).mpr (abs_lt.mpr ht)
    have ht_sq_norm : ‖t ^ 2‖ < 1 := by simpa [Real.norm_eq_abs] using ht_sq_abs
    have hcomp_d : HasDerivAt (fun s : ℝ ↦ ₂F₁ (1 / 2 : ℝ) (1 / 2) (3 / 2) (s ^ 2))
        ((1 / 2 * (1 / 2) / (3 / 2) *
          ₂F₁ (1 / 2 + 1 : ℝ) (1 / 2 + 1) (3 / 2 + 1) (t ^ 2)) * (2 * t)) t :=
      (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) hc32 ht_sq_norm).comp
        (h := fun s : ℝ ↦ s ^ 2) t (by simpa using hasDerivAt_pow 2 t)
    have hmul_d : HasDerivAt (fun s : ℝ ↦ s * ₂F₁ (1 / 2 : ℝ) (1 / 2) (3 / 2) (s ^ 2))
        (₂F₁ (1 / 2 : ℝ) (1 / 2) (3 / 2) (t ^ 2) +
          t * ((1 / 2 * (1 / 2) / (3 / 2) *
            ₂F₁ (1 / 2 + 1 : ℝ) (1 / 2 + 1) (3 / 2 + 1) (t ^ 2)) * (2 * t))) t := by
      simpa using (hasDerivAt_id t).fun_mul hcomp_d
    have hsum1 := hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) ht_sq_norm
    have hsum2_raw := hasSum_ordinaryHypergeometric
      (1 / 2 + 1 : ℝ) (1 / 2 + 1) (3 / 2 + 1) ht_sq_norm
    have hsum2_shift : HasSum (fun n : ℕ ↦ if n = 0 then 0 else
        (1 / 2 * (1 / 2) / (3 / 2) *
          ordinaryHypergeometricCoefficient (1 / 2 + 1 : ℝ) (1 / 2 + 1) (3 / 2 + 1) (n - 1)) *
          (2 * (t ^ 2) ^ n))
        (t * ((1 / 2 * (1 / 2) / (3 / 2) *
          ₂F₁ (1 / 2 + 1 : ℝ) (1 / 2 + 1) (3 / 2 + 1) (t ^ 2)) * (2 * t))) := by
      rw [show t * ((1 / 2 * (1 / 2) / (3 / 2) *
          ₂F₁ (1 / 2 + 1 : ℝ) (1 / 2 + 1) (3 / 2 + 1) (t ^ 2)) * (2 * t)) =
          (2 * t ^ 2) * (1 / 2 * (1 / 2) / (3 / 2) *
            ₂F₁ (1 / 2 + 1 : ℝ) (1 / 2 + 1) (3 / 2 + 1) (t ^ 2)) by ring,
        ← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero,
        Nat.add_one_ne_zero, Nat.add_sub_cancel]
      exact ((hsum2_raw.mul_left (1 / 2 * (1 / 2) / (3 / 2))).mul_left (2 * t ^ 2)).congr_fun
        fun m ↦ by rw [pow_succ (t ^ 2) m]; ring
    have hcoeff_eq : ∀ n : ℕ,
        ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) (3 / 2) n * (t ^ 2) ^ n +
          (if n = 0 then 0 else
            (1 / 2 * (1 / 2) / (3 / 2) *
              ordinaryHypergeometricCoefficient (1 / 2 + 1 : ℝ) (1 / 2 + 1) (3 / 2 + 1) (n - 1)) *
              (2 * (t ^ 2) ^ n)) =
          ordinaryHypergeometricCoefficient (1 / 2 : ℝ) (1 / 2) (1 / 2) n * (t ^ 2) ^ n := by
      intro n
      have hpoch_rel : ∀ k : ℕ, (ascPochhammer ℝ k).eval (3 / 2 : ℝ) =
          (2 * (k : ℝ) + 1) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := fun k ↦ by
        have h1 := TauCeti.ascPochhammer_succ_eval_left k (1 / 2 : ℝ)
        rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h1
        linear_combination 2 * (h1.symm.trans (ascPochhammer_succ_eval k (1 / 2 : ℝ)))
      cases n with
      | zero => simp [ordinaryHypergeometricCoefficient]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
          Nat.cast_one]
        rw [show (ascPochhammer ℝ m).eval (3 / 2 + 1 : ℝ) =
              (2 / 3 : ℝ) * (ascPochhammer ℝ (m + 1)).eval (3 / 2 : ℝ) by
            linarith [TauCeti.ascPochhammer_succ_eval_left m (3 / 2 : ℝ)],
          show (ascPochhammer ℝ m).eval (1 / 2 + 1 : ℝ) =
              2 * (ascPochhammer ℝ (m + 1)).eval (1 / 2 : ℝ) by
            linarith [TauCeti.ascPochhammer_succ_eval_left m (1 / 2 : ℝ)],
          hpoch_rel (m + 1), ascPochhammer_succ_eval m (1 / 2 : ℝ)]
        push_cast
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : 2 * (m : ℝ) + 1 ≠ 0),
          (by positivity : 2 * ((m : ℝ) + 1) + 1 ≠ 0), Nat.cast_ne_zero.mpr m.factorial_ne_zero,
          ascPochhammer_eval_ne_zero_of_forall m hc12]
        ring
    have hderiv_val : ₂F₁ (1 / 2 : ℝ) (1 / 2) (3 / 2) (t ^ 2) +
        t * ((1 / 2 * (1 / 2) / (3 / 2) *
          ₂F₁ (1 / 2 + 1 : ℝ) (1 / 2 + 1) (3 / 2 + 1) (t ^ 2)) * (2 * t)) =
        1 / Real.sqrt (1 - t ^ 2) := by
      have hhalf_eq := ((hsum1.add hsum2_shift).congr_fun fun n ↦ (hcoeff_eq n).symm).unique
        (hasSum_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (1 / 2) ht_sq_norm)
      have h00 : ₂F₁ (1 / 2 - 1 / 2 : ℝ) (1 / 2 - 1 / 2) (1 / 2) (t ^ 2) = 1 := by
        rw [sub_self, show (0 : ℝ) = -((0 : ℕ) : ℝ) by simp,
          Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum]
        simp [ordinaryHypergeometricCoefficient]
      rw [hhalf_eq, ordinaryHypergeometric_euler_transform (1 / 2 : ℝ) (1 / 2) hc12 ht_sq_abs,
        h00, mul_one, show (1 / 2 : ℝ) - 1 / 2 - 1 / 2 = -(1 / 2) by norm_num,
        Real.rpow_neg (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2), ← Real.sqrt_eq_rpow, one_div]
    exact ((hmul_d.congr_deriv hderiv_val).sub
      (Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2]))).congr_deriv (sub_self _)
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (isPreconnected_Ioo : IsPreconnected (Set.Ioo (-1 : ℝ) 1))
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv)
  exact sub_eq_zero.mp ((hC x (abs_lt.mp hx)).trans ((hC 0 (by norm_num)).symm.trans (by simp [f])))

/-- **Hypergeometric representation of `arcsin(√z) / √z`** on `(0, 1)`:
`₂F₁(1 / 2, 1 / 2; 3 / 2; z) = Real.arcsin (Real.sqrt z) / Real.sqrt z`. -/
theorem ordinaryHypergeometric_half_half_three_halves {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ₂F₁ (1 / 2 : ℝ) (1 / 2) (3 / 2) z = Real.arcsin (Real.sqrt z) / Real.sqrt z := by
  have hsqrt_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz.1
  have hsq := ordinaryHypergeometric_half_half_three_halves_sq (x := Real.sqrt z) (by
    rw [abs_of_pos hsqrt_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hz.1.le hz.2)
  rw [Real.sq_sqrt hz.1.le] at hsq
  exact (eq_div_iff hsqrt_pos.ne').mpr (by rw [mul_comm]; exact hsq)

/-- **Hypergeometric bridge to the complete elliptic integral of the first kind** on `[0, 1)`:
`₂F₁(1 / 2, 1 / 2; 1; z) = (2 / π) * TauCeti.Real.legendreK (Real.sqrt z)`. -/
theorem ordinaryHypergeometric_half_half_one_eq_legendreK {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 z = (2 / Real.pi) * TauCeti.Real.legendreK (Real.sqrt z) := by
  have hK := TauCeti.Real.legendreK_eq_ordinaryHypergeometric
    (by rw [Real.sq_sqrt hz.1]; exact hz.2)
  rw [Real.sq_sqrt hz.1] at hK; rw [hK]; field_simp [Real.pi_ne_zero]

/-- Concrete witness for `Real.ordinaryHypergeometric_gauss_second` at `(a, b) = (1 / 2, 1 / 2)`:
`₂F₁(1 / 2, 1 / 2; 1; 1 / 2) = √π / Γ(3 / 4) ^ 2 = (2 / π) * K(1 / √2)`. -/
theorem ordinaryHypergeometric_gauss_second_witness :
    (∀ n : ℕ, ((1 / 2 : ℝ) + 1 / 2 + 1) / 2 + n ≠ 0) ∧
      ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (1 / 2) = √Real.pi / Real.Gamma (3 / 4) ^ 2 ∧
      ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (1 / 2) = (2 / Real.pi) * TauCeti.Real.legendreK (1 / √2) := by
  have hc : ∀ n : ℕ, ((1 / 2 : ℝ) + 1 / 2 + 1) / 2 + n ≠ 0 := fun n ↦ by positivity
  have hgs := ordinaryHypergeometric_gauss_second (1 / 2 : ℝ) (1 / 2) hc
  rw [show ((1 / 2 : ℝ) + 1 / 2 + 1) / 2 = 1 by norm_num,
    show ((1 / 2 : ℝ) + 1) / 2 = 3 / 4 by norm_num,
    Real.Gamma_one_half_eq, Real.Gamma_one, mul_one, ← sq] at hgs
  have hK := ordinaryHypergeometric_half_half_one_eq_legendreK (z := (1 / 2 : ℝ)) (by norm_num)
  rw [show Real.sqrt (1 / 2 : ℝ) = 1 / √2 by rw [one_div, Real.sqrt_inv, ← one_div]] at hK
  exact ⟨hc, hgs, hK⟩

/-- Concrete witness for `Real.ordinaryHypergeometric_bailey` at `(a, c) = (-1, 2)`, where both
sides independently evaluate to `1 / 2`. -/
theorem ordinaryHypergeometric_bailey_witness :
    (∀ n : ℕ, (2 : ℝ) + n ≠ 0) ∧
      ₂F₁ (-1 : ℝ) (1 - (-1 : ℝ)) 2 (1 / 2) = (1 / 2 : ℝ) ∧
      Real.Gamma ((2 : ℝ) / 2) * Real.Gamma (((2 : ℝ) + 1) / 2) /
        (Real.Gamma (((2 : ℝ) + (-1)) / 2) * Real.Gamma (((2 : ℝ) - (-1) + 1) / 2)) =
        (1 / 2 : ℝ) := by
  refine ⟨fun n ↦ by positivity, ?_, ?_⟩
  · rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by simp,
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 1]
    simp [Finset.sum_range_succ, ordinaryHypergeometricCoefficient]; norm_num
  · rw [show (2 : ℝ) / 2 = 1 by norm_num, show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
      show ((2 : ℝ) + (-1)) / 2 = 1 / 2 by norm_num, show ((2 : ℝ) - (-1) + 1) / 2 = 2 by norm_num,
      Real.Gamma_one, Real.Gamma_two, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Concrete witness for `Real.ordinaryHypergeometric_kummer` at `(a, b) = (1, -1)`, where both
sides independently evaluate to `4 / 3`. -/
theorem ordinaryHypergeometric_kummer_witness :
    (∀ k : ℕ, 1 + (1 : ℝ) ≠ -(k : ℝ)) ∧
      (∀ n : ℕ, (1 + (1 : ℝ) - (-1)) + n ≠ 0) ∧
      ((-1 : ℝ) < 1 / 2 ∨ (∃ k : ℕ, (1 : ℝ) = -(k : ℝ)) ∨ (∃ k : ℕ, (-1 : ℝ) = -(k : ℝ))) ∧
      ₂F₁ (1 : ℝ) (-1) (1 + 1 - (-1)) (-1) = (4 / 3 : ℝ) ∧
      Real.Gamma (1 + (1 : ℝ) - (-1)) * Real.Gamma (1 + (1 : ℝ) / 2) /
        (Real.Gamma (1 + (1 : ℝ)) * Real.Gamma (1 + (1 : ℝ) / 2 - (-1))) = (4 / 3 : ℝ) := by
  refine ⟨fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k], fun n ↦ by positivity,
    Or.inl (by norm_num), ?_, ?_⟩
  · rw [ordinaryHypergeometric_symm, show (-1 : ℝ) = -((1 : ℕ) : ℝ) by simp,
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 1]
    simp [Finset.sum_range_succ, ordinaryHypergeometricCoefficient]; norm_num
  · rw [show 1 + (1 : ℝ) - (-1) = 3 by norm_num, show 1 + (1 : ℝ) / 2 = 3 / 2 by norm_num,
      show 1 + (1 : ℝ) = 2 by norm_num, show (3 / 2 : ℝ) - (-1) = 3 / 2 + 1 by norm_num,
      show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial, Real.Gamma_two,
      Real.Gamma_add_one (by norm_num)]
    norm_num [Nat.factorial]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).ne']; norm_num

/-- Concrete witness for `Real.ordinaryHypergeometric_zucker_joyce` at `(a, b, z) = (-1, 1, 1 / 4)`,
where both sides independently evaluate to `-1`. -/
theorem ordinaryHypergeometric_zucker_joyce_witness :
    (∀ n : ℕ, ((-1 : ℝ) + 1 + 1 / 2) + n ≠ 0) ∧ (0 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧
      (2 * Real.Gamma (1 / 2) * Real.Gamma ((-1 : ℝ) + 1 + 1 / 2) /
          (Real.Gamma ((-1 : ℝ) + 1 / 2) * Real.Gamma ((1 : ℝ) + 1 / 2))) *
          ₂F₁ (-1 : ℝ) 1 (1 / 2) (1 / 4) = (-1 : ℝ) ∧
      ₂F₁ (2 * (-1 : ℝ)) (2 * 1) ((-1 : ℝ) + 1 + 1 / 2) ((1 - Real.sqrt (1 / 4)) / 2) +
        ₂F₁ (2 * (-1 : ℝ)) (2 * 1) ((-1 : ℝ) + 1 + 1 / 2) ((1 + Real.sqrt (1 / 4)) / 2) =
        (-1 : ℝ) := by
  refine ⟨fun n ↦ by rw [show (-1 : ℝ) + 1 + 1 / 2 = 1 / 2 by norm_num]; positivity,
    by norm_num, by norm_num, ?_, ?_⟩
  · have hlhs_hg : ₂F₁ (-1 : ℝ) 1 (1 / 2) (1 / 4) = (1 / 2 : ℝ) := by
      rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by simp,
        Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 1]
      simp [Finset.sum_range_succ, ordinaryHypergeometricCoefficient]; norm_num
    have hGneg : Real.Gamma (-1 / 2 : ℝ) = -2 * Real.Gamma (1 / 2 : ℝ) := by
      linarith [Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0),
        show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    rw [hlhs_hg, show (-1 : ℝ) + 1 + 1 / 2 = 1 / 2 by norm_num,
      show (-1 : ℝ) + 1 / 2 = -1 / 2 by norm_num, show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num,
      hGneg, Real.Gamma_add_one (by norm_num)]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
  · have hpoly : ∀ w : ℝ, ₂F₁ (2 * (-1 : ℝ)) (2 * 1) (1 / 2) w = 1 - 8 * w + 8 * w ^ 2 := fun w ↦ by
      rw [show 2 * (-1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 2]
      simp [Finset.sum_range_succ, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval]
      norm_num; ring
    rw [show (-1 : ℝ) + 1 + 1 / 2 = 1 / 2 by norm_num,
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      hpoly, hpoly]; norm_num

end Real

end
