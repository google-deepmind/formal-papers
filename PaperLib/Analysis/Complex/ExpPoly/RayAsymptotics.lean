module

public import PaperLib.Analysis.Complex.ExpPoly.Classes

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Order.Interval.Set.Infinite

/-!
# Complex Exponential Polynomials: Ray Asymptotics and Blowup Sectors

This module establishes asymptotic modulus lower bounds and logarithmic derivative bounds along
non-tie rays for complex exponential polynomials, together with open blowup sectors and
simultaneous ray selection for multiple exponential polynomials. All proofs use only standard
Lean axioms.

## Main declarations

* `Complex.exists_polynomial_eval_lower_and_logDeriv`,
  `Complex.exists_polynomial_eval_ray_asymptotic`: large-`|z|` polynomial lower bounds and
  `O(1 / r)` decay of `deriv P.eval z / P.eval z` for nonzero complex polynomials `P : ℂ[X]`.
* `Complex.exists_finite_tieSet_ray_asymptotic`: inductive non-tie ray modulus lower bound
  `Real.exp (-C * r ^ d - C) ≤ ‖h z‖` and logarithmic derivative bound
  `‖deriv h z / h z‖ ≤ C * r ^ ((d : ℤ) - 1)` outside a finite tie set `U : Finset ℂ`.
* `Complex.exists_cos_pos_in_open_interval`, `Complex.exists_mem_Ioo_cexp_notMem`: elementary
  interval trigonometry and unit-circle avoidance lemmas.
* `Complex.exists_finite_tieSet_ray_blowup_of_pos`,
  `Complex.exists_ray_blowup_and_logDeriv_of_pos`,
  `Complex.exists_open_interval_blowup_of_exactExpOrder`: exponential growth
  `Real.exp (δ * r ^ q)` and logarithmic derivative lower bound
  `δ * r ^ (q - 1) ≤ ‖deriv f z / f z‖` on an open angular sector away from a finite tie set
  when `1 ≤ exactExpOrder f`.
* `Complex.exists_ray_blowup_and_logDeriv_of_order_lt`,
  `Complex.exists_ray_blowup_avoiding_finset`,
  `Complex.exists_ray_blowup_and_pair_asymptotic`,
  `Complex.exists_ray_blowup_and_list_asymptotic`: simultaneous blowup rays for pairs of
  distinct orders `1 ≤ q_A < q_f` (including the second-order bound
  `‖deriv (deriv f) z / f z‖ ≤ C r^{2q-2}`) and blowup rays avoiding any finite collection of
  nonzero exponential polynomials.

## References

* Janne Heittokangas, Katsuya Ishizaki, Kazuya Tohge, Zhi-Tao Wen, *Dual exponential polynomials
  and a problem of Ozawa*, arXiv:2101.12473 (2021) (source licensed under CC0 1.0).
-/

public section

open Filter Function Polynomial Real Set
open scoped Topology

namespace Complex

/-! ### Private Helpers -/

private lemma norm_ofReal_mul_cexp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h2

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    simp_rw [Finset.sum_cons]
    simpa using (hf i (Finset.mem_cons.mpr (Or.inl rfl))).add
      (ih fun j hj ↦ hf j (Finset.mem_cons.mpr (Or.inr hj)))

private lemma le_foldr_max {α : Type*} (f : α → ℝ) (xs : List α) (a : ℝ) :
    a ≤ xs.foldr (fun x acc ↦ max (f x) acc) a := by
  induction xs with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right _ _)

private lemma mem_le_foldr_max {α : Type*} (f : α → ℝ) {xs : List α} (a : ℝ)
    {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldr (fun y acc ↦ max (f y) acc) a := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · exact le_max_left _ _
    · exact (ih hys).trans (le_max_right _ _)

private lemma exists_norm_bound_of_orderLE_half {f : ℂ → ℂ} {d : ℕ} (hf : TauCeti.OrderLE f d) :
    ∃ M : ℝ, 0 < M ∧ ∃ R : ℝ, 1 ≤ R ∧
      ∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ M * Real.exp (‖z‖ ^ ((d : ℝ) + 1 / 2)) := by
  have hO := hf.isBigO (by linarith : (d : ℝ) < (d : ℝ) + 1 / 2)
  obtain ⟨C, hC⟩ := hO.bound
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hC
  obtain ⟨r₀, -, hr₀⟩ := hC
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), max 1 (r₀ + 1),
    le_max_left 1 (r₀ + 1), fun z hz ↦ ?_⟩
  have hz_out : z ∈ (Metric.closedBall (0 : ℂ) r₀)ᶜ := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    linarith [le_max_right (1 : ℝ) (r₀ + 1)]
  have hbound := hr₀ hz_out
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)

private lemma re_mul_cexp_pow_eq (w : ℂ) (q : ℕ) (θ : ℝ) :
    (w * Complex.exp ((θ : ℂ) * Complex.I) ^ q).re =
      ‖w‖ * Real.cos ((q : ℝ) * θ + w.arg) := by
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w]
  rw [← exp_natCast_mul, mul_assoc, ← Complex.exp_add]
  have hexp : (w.arg : ℂ) * Complex.I + (q : ℂ) * ((θ : ℂ) * Complex.I) =
      (((q : ℝ) * θ + w.arg : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private noncomputable def activeFreqSet (q : ℕ) (h : ℂ → ℂ) : Finset ℂ := by
  classical
  exact if expMultiplier q h 0 = 0 then expFreqSet q h else insert 0 (expFreqSet q h)

private lemma mem_activeFreqSet_iff (q : ℕ) (h : ℂ → ℂ) (w : ℂ) :
    w ∈ activeFreqSet q h ↔ (w = 0 ∧ expMultiplier q h 0 ≠ 0) ∨ w ∈ expFreqSet q h := by
  classical
  dsimp only [activeFreqSet]
  split_ifs with h0
  · simp [h0]
  · rw [Finset.mem_insert]
    tauto

private lemma activeFreqSet_nonempty {d : ℕ} {h : ℂ → ℂ} (hh : IsExpPolyOfOrderLe (d + 1) h)
    (hh_ne : h ≠ 0) : (activeFreqSet (d + 1) h).Nonempty := by
  classical
  dsimp only [activeFreqSet]
  split_ifs with h0
  · rw [← Finset.ne_empty_iff_nonempty]
    intro hem
    apply hh_ne
    ext z
    have hsum := sum_expMultiplier_mul_cexp (d + 1) hh.isExpPoly z
    rw [h0, hem, Finset.sum_empty, Pi.zero_apply, add_zero] at hsum
    exact hsum.symm
  · exact Finset.insert_nonempty 0 _

private lemma sum_activeFreqSet {d : ℕ} {h : ℂ → ℂ} (hh : IsExpPolyOfOrderLe (d + 1) h)
    (z : ℂ) :
    h z = ∑ w ∈ activeFreqSet (d + 1) h,
      expMultiplier (d + 1) h w z * Complex.exp (w * z ^ (d + 1)) := by
  classical
  have hs := (sum_expMultiplier_mul_cexp (d + 1) hh.isExpPoly z).symm
  dsimp only [activeFreqSet]
  split_ifs with h0
  · simpa [h0] using hs
  · rwa [Finset.sum_insert (zero_notMem_expFreqSet (d + 1) h), zero_mul,
      Complex.exp_zero, mul_one]

private noncomputable def tiePairSet (d : ℕ) (w₁ w₂ : ℂ) : Finset ℂ :=
  (Polynomial.C (w₁ - w₂) * Polynomial.X ^ (d + 1) -
      Polynomial.C ((‖w₁ - w₂‖ : ℂ) * Complex.I)).roots.toFinset ∪
    (Polynomial.C (w₁ - w₂) * Polynomial.X ^ (d + 1) +
      Polynomial.C ((‖w₁ - w₂‖ : ℂ) * Complex.I)).roots.toFinset

private lemma mem_tiePairSet_of_re_eq {d : ℕ} {w₁ w₂ u : ℂ} (hne : w₁ ≠ w₂) (hu : ‖u‖ = 1)
    (hre : ((w₁ - w₂) * u ^ (d + 1)).re = 0) : u ∈ tiePairSet d w₁ w₂ := by
  set c : ℂ := w₁ - w₂
  have hc : c ≠ 0 := sub_ne_zero.mpr hne
  let b : ℂ := (‖c‖ : ℂ) * Complex.I
  let p₁ : ℂ[X] := Polynomial.C c * Polynomial.X ^ (d + 1) - Polynomial.C b
  let p₂ : ℂ[X] := Polynomial.C c * Polynomial.X ^ (d + 1) + Polynomial.C b
  have hp₁ : p₁ ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (d + 1)) h0
    simp only [p₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      show d + 1 ≠ 0 by omega, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hcoeff
    exact hc hcoeff
  have hp₂ : p₂ ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (d + 1)) h0
    simp only [p₂, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      show d + 1 ≠ 0 by omega, ↓reduceIte, add_zero, Polynomial.coeff_zero] at hcoeff
    exact hc hcoeff
  set ζ : ℂ := c * u ^ (d + 1)
  have hnorm_sq : ζ.im ^ 2 = ‖c‖ ^ 2 := by
    have hζ_norm : ‖ζ‖ = ‖c‖ := by
      simp [ζ, norm_pow, hu]
    have hsq : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hre, hζ_norm] at hsq
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hnorm_sq with him | him
  · apply Finset.mem_union_left
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp₁, Polynomial.IsRoot.def]
    have hζ : ζ = b := by
      apply Complex.ext
      · simp [hre, b]
      · simp [him, b]
    simp only [p₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.mpr hζ
  · apply Finset.mem_union_right
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp₂, Polynomial.IsRoot.def]
    have hζ : ζ = -b := by
      apply Complex.ext
      · simp [hre, b]
      · simp [him, b]
    simp only [p₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact add_eq_zero_iff_eq_neg.mpr hζ

/-! ### Polynomial Ray Lower Bound and Derivative Decay -/

/-- For any nonzero polynomial `P : ℂ[X]`, once `‖z‖` is sufficiently large, `P.eval z ≠ 0`,
`(‖P.leadingCoeff‖ / 2) * ‖z‖ ^ P.natDegree ≤ ‖P.eval z‖`, `Real.exp (-C) ≤ ‖P.eval z‖`, and
`‖deriv P.eval z / P.eval z‖ ≤ C / ‖z‖`. -/
theorem exists_polynomial_eval_lower_and_logDeriv {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
      P.eval z ≠ 0 ∧
      (‖P.leadingCoeff‖ / 2) * ‖z‖ ^ P.natDegree ≤ ‖P.eval z‖ ∧
      Real.exp (-C) ≤ ‖P.eval z‖ ∧
      ‖deriv P.eval z / P.eval z‖ ≤ C / ‖z‖ := by
  set n : ℕ := P.natDegree
  set a : ℂ := P.leadingCoeff
  have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
  let M₀ : ℝ := ∑ k ∈ Finset.range n, ‖P.coeff k‖
  let M₁ : ℝ := ∑ k ∈ Finset.range n, ‖P.derivative.coeff k‖
  have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C₀ : ℝ := max 1 (-Real.log (‖a‖ / 2))
  let C : ℝ := max C₀ (2 * M₁ / ‖a‖)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  let R₀ : ℝ := max 1 (2 * M₀ / ‖a‖)
  refine ⟨C, hC_pos, R₀, le_max_left _ _, fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 (2 * M₀ / ‖a‖)).trans hz
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
  have hlower : (‖a‖ / 2) * ‖z‖ ^ n ≤ ‖P.eval z‖ := by
    rcases eq_or_ne n 0 with hn0 | hn_pos
    · have hP0 : P = Polynomial.C a := by
        have ha0 : a = P.coeff 0 := by rw [← hn0]; rfl
        rw [ha0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hn0
      rw [hP0, Polynomial.eval_C, hn0, pow_zero, mul_one]
      linarith [ha_pos]
    · have hsplit : P.eval z = a * z ^ n + ∑ k ∈ Finset.range n, P.coeff k * z ^ k := by
        rw [P.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
        rfl
      have htail : ‖∑ k ∈ Finset.range n, P.coeff k * z ^ k‖ ≤ M₀ * ‖z‖ ^ (n - 1) := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [norm_mul, norm_pow]
        have hk_le : k ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hk_le) (norm_nonneg _)
      have hM₀_le : M₀ * ‖z‖ ^ (n - 1) ≤ (‖a‖ / 2) * ‖z‖ ^ n := by
        have hR : 2 * M₀ / ‖a‖ ≤ ‖z‖ := (le_max_right 1 _).trans hz
        have hM₀_z : M₀ ≤ (‖a‖ / 2) * ‖z‖ := by
          have := (div_le_iff₀ ha_pos).mp hR
          linarith
        calc M₀ * ‖z‖ ^ (n - 1)
            ≤ ((‖a‖ / 2) * ‖z‖) * ‖z‖ ^ (n - 1) :=
              mul_le_mul_of_nonneg_right hM₀_z (pow_nonneg hz_pos.le _)
          _ = (‖a‖ / 2) * (‖z‖ ^ (n - 1) * ‖z‖) := by ring
          _ = (‖a‖ / 2) * ‖z‖ ^ n := by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn_pos)]
      have hrev : ‖a * z ^ n‖ - ‖∑ k ∈ Finset.range n, P.coeff k * z ^ k‖ ≤ ‖P.eval z‖ := by
        rw [hsplit]
        have := norm_sub_norm_le (a * z ^ n) (-∑ k ∈ Finset.range n, P.coeff k * z ^ k)
        simpa [sub_neg_eq_add, norm_neg] using this
      rw [norm_mul, norm_pow] at hrev
      linarith [htail.trans hM₀_le]
  have hP_pos : 0 < ‖P.eval z‖ :=
    lt_of_lt_of_le (mul_pos (half_pos ha_pos) (pow_pos hz_pos n)) hlower
  have hP_ne : P.eval z ≠ 0 := norm_pos_iff.mp hP_pos
  have hexp_le : Real.exp (-C) ≤ ‖P.eval z‖ := by
    have ha_le : ‖a‖ / 2 ≤ ‖P.eval z‖ := by
      have hpow1 : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hz1
      calc ‖a‖ / 2 = (‖a‖ / 2) * 1 := (mul_one _).symm
        _ ≤ (‖a‖ / 2) * ‖z‖ ^ n := mul_le_mul_of_nonneg_left hpow1 (half_pos ha_pos).le
        _ ≤ ‖P.eval z‖ := hlower
    have hC0 : -C ≤ Real.log (‖a‖ / 2) := by
      have h1 : -Real.log (‖a‖ / 2) ≤ C₀ := le_max_right _ _
      have h2 : C₀ ≤ C := le_max_left _ _
      linarith
    calc Real.exp (-C) ≤ Real.exp (Real.log (‖a‖ / 2)) := Real.exp_le_exp.mpr hC0
      _ = ‖a‖ / 2 := Real.exp_log (half_pos ha_pos)
      _ ≤ ‖P.eval z‖ := ha_le
  have hlog_le : ‖deriv P.eval z / P.eval z‖ ≤ C / ‖z‖ := by
    rw [P.deriv, norm_div]
    rcases eq_or_ne n 0 with hn0 | hn_pos
    · have hP0 : P = Polynomial.C a := by
        have ha0 : a = P.coeff 0 := by rw [← hn0]; rfl
        rw [ha0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hn0
      rw [hP0, Polynomial.derivative_C, Polynomial.eval_zero, norm_zero, zero_div]
      exact div_nonneg hC_pos.le hz_pos.le
    · have hd_deg : P.derivative.natDegree < n := Polynomial.natDegree_derivative_lt hn_pos
      have hd_eval : P.derivative.eval z =
          ∑ k ∈ Finset.range n, P.derivative.coeff k * z ^ k :=
        P.derivative.eval_eq_sum_range' hd_deg z
      have hd_norm : ‖P.derivative.eval z‖ ≤ M₁ * ‖z‖ ^ (n - 1) := by
        rw [hd_eval]
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [norm_mul, norm_pow]
        have hk_le : k ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hk_le) (norm_nonneg _)
      have hden_pos : 0 < (‖a‖ / 2) * ‖z‖ ^ n :=
        mul_pos (half_pos ha_pos) (pow_pos hz_pos n)
      calc ‖P.derivative.eval z‖ / ‖P.eval z‖
          ≤ (M₁ * ‖z‖ ^ (n - 1)) / ((‖a‖ / 2) * ‖z‖ ^ n) :=
            div_le_div₀ (mul_nonneg hM₁_nn (pow_nonneg hz_pos.le _)) hd_norm hden_pos hlower
        _ = (2 * M₁ / ‖a‖) / ‖z‖ := by
            have hpow : ‖z‖ ^ n = ‖z‖ ^ (n - 1) * ‖z‖ := by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn_pos)]
            rw [hpow]
            field_simp [hz_pos.ne', (pow_pos hz_pos (n - 1)).ne', ha_ne]
        _ ≤ C / ‖z‖ :=
            div_le_div_of_nonneg_right (le_max_right C₀ _) hz_pos.le
  exact ⟨hP_ne, hlower, hexp_le, hlog_le⟩

/-- Ray specialization of `Complex.exists_polynomial_eval_lower_and_logDeriv` along any angle
`θ : ℝ`. -/
theorem exists_polynomial_eval_ray_asymptotic {P : ℂ[X]} (hP : P ≠ 0) (θ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      P.eval z ≠ 0 ∧
      (‖P.leadingCoeff‖ / 2) * r ^ P.natDegree ≤ ‖P.eval z‖ ∧
      Real.exp (-C) ≤ ‖P.eval z‖ ∧
      ‖deriv P.eval z / P.eval z‖ ≤ C / r := by
  obtain ⟨C, hC, R₀, hR₀, hbound⟩ := exists_polynomial_eval_lower_and_logDeriv hP
  refine ⟨C, hC, R₀, hR₀, fun r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := norm_ofReal_mul_cexp hr0 θ
  have hb := hbound ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (by rwa [hnorm])
  rwa [hnorm] at hb

/-! ### Inductive Non-Tie Ray Asymptotics -/

private lemma ray_succ_step_of_ih {d : ℕ} {h : ℂ → ℂ} (hh : IsExpPolyOfOrderLe (d + 1) h)
    (hh_ne : h ≠ 0)
    (ih : ∀ {g : ℂ → ℂ}, IsExpPolyOfOrderLe d g → g ≠ 0 →
      ∃ U : Finset ℂ, ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∉ U →
        ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
          let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          g z ≠ 0 ∧ Real.exp (-C * r ^ d - C) ≤ ‖g z‖ ∧
            ‖deriv g z / g z‖ ≤ C * r ^ ((d : ℤ) - 1)) :
    ∃ U : Finset ℂ, ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∉ U →
      ∃ wstar ∈ activeFreqSet (d + 1) h, ∃ Cstar : ℝ, 0 < Cstar ∧
        (∀ w ∈ activeFreqSet (d + 1) h, (w * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1)).re ≤
          (wstar * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1)).re) ∧
        ∀ η : ℝ, 0 < η → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
          let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
          let z : ℂ := (r : ℂ) * u
          h z ≠ 0 ∧
          (1 / 2) * Real.exp ((wstar * u ^ (d + 1)).re * r ^ (d + 1) - Cstar * r ^ d - Cstar) ≤
            ‖h z‖ ∧
          ‖deriv h z / h z‖ ≤ 2 * ((d + 1 : ℝ) * ‖wstar‖ + η) * r ^ d ∧
          ((d + 1 : ℝ) * ‖wstar‖ - η) * (2 / 3) * r ^ d ≤ ‖deriv h z / h z‖ := by
  classical
  let S : Finset ℂ := activeFreqSet (d + 1) h
  have hS_ne : S.Nonempty := activeFreqSet_nonempty hh hh_ne
  let H : ℂ → ℂ → ℂ := expMultiplier (d + 1) h
  have hH_ep : ∀ w : ℂ, IsExpPolyOfOrderLe d (H w) := fun w ↦ by
    simpa [H] using isExpPolyOfOrderLe_expMultiplier (by omega : 1 ≤ d + 1) hh w
  have hH_ne : ∀ w ∈ S, H w ≠ 0 := fun w hw ↦ by
    rcases (mem_activeFreqSet_iff (d + 1) h w).mp hw with ⟨rfl, h0⟩ | hw'
    · exact h0
    · exact ((mem_expFreqSet_iff (by omega : 1 ≤ d + 1)).mp hw').2
  have hU_exists : ∀ w : ℂ, ∃ U : Finset ℂ, w ∈ S →
      ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∉ U →
        ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
          let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          H w z ≠ 0 ∧ Real.exp (-C * r ^ d - C) ≤ ‖H w z‖ ∧
            ‖deriv (H w) z / H w z‖ ≤ C * r ^ ((d : ℤ) - 1) := fun w ↦ by
    by_cases hw : w ∈ S
    · obtain ⟨U, hU⟩ := ih (hH_ep w) (hH_ne w hw)
      exact ⟨U, fun _ ↦ hU⟩
    · exact ⟨∅, fun hw' ↦ absurd hw' hw⟩
  choose Uw hUw using hU_exists
  let Upairs : Finset ℂ :=
    ((S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)).biUnion fun p ↦ tiePairSet d p.1 p.2
  let U : Finset ℂ := S.biUnion Uw ∪ Upairs
  refine ⟨U, fun θ huU ↦ ?_⟩
  set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_uw : ∀ w ∈ S, u ∉ Uw w := fun w hw huw ↦
    huU (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, hw, huw⟩))
  have hnot_tie : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → ((w₁ - w₂) * u ^ (d + 1)).re ≠ 0 := by
    intro w₁ hw₁ w₂ hw₂ hne hre
    apply huU
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨(w₁, w₂),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁, hw₂⟩, hne⟩,
      mem_tiePairSet_of_re_eq hne hu_norm hre⟩
  obtain ⟨wstar, hwstar, hwstar_max⟩ :=
    Finset.exists_max_image S (fun w ↦ (w * u ^ (d + 1)).re) hS_ne
  obtain ⟨Cstar, hCstar_pos, Rstar, hRstar1, hHstar⟩ :=
    hUw wstar hwstar θ (hu_uw wstar hwstar)
  refine ⟨wstar, hwstar, Cstar, hCstar_pos, hwstar_max, fun η hη ↦ ?_⟩
  let D : ℂ → ℂ → ℂ := fun w z ↦ deriv (H w) z + (d + 1 : ℂ) * w * z ^ d * H w z
  have hD_ep : ∀ w : ℂ, IsExpPolyOfOrderLe d (D w) := fun w ↦ by
    refine (hH_ep w).deriv.add ?_
    have hpoly : IsExpPolyOfOrderLe d (fun z : ℂ ↦ (d + 1 : ℂ) * w * z ^ d) :=
      (isExpPolyOfOrderLe_polynomial_eval d
        (Polynomial.C ((d + 1 : ℂ) * w) * Polynomial.X ^ d)).congr
        fun z ↦ by simp [mul_assoc]
    exact hpoly.mul (hH_ep w)
  have hh_sum : ∀ z : ℂ, h z = ∑ w ∈ S, H w z * Complex.exp (w * z ^ (d + 1)) :=
    fun z ↦ sum_activeFreqSet hh z
  have hderiv_sum : ∀ z : ℂ,
      deriv h z = ∑ w ∈ S, D w z * Complex.exp (w * z ^ (d + 1)) := fun z ↦ by
    have hhas : HasDerivAt (fun x ↦ ∑ w ∈ S, H w x * Complex.exp (w * x ^ (d + 1)))
        (∑ w ∈ S, D w z * Complex.exp (w * z ^ (d + 1))) z := by
      refine HasDerivAt.fun_sum fun w _ ↦ ?_
      have hdH : HasDerivAt (H w) (deriv (H w) z) z :=
        (hH_ep w).differentiable.differentiableAt.hasDerivAt
      have hdexp : HasDerivAt (fun x ↦ Complex.exp (w * x ^ (d + 1)))
          (((d + 1 : ℂ) * w * z ^ d) * Complex.exp (w * z ^ (d + 1))) z := by
        have hp := (hasDerivAt_pow (d + 1) z).const_mul w
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hp
        have hmul : w * (((d : ℂ) + 1) * z ^ d) = (d + 1 : ℂ) * w * z ^ d := by ring
        rw [hmul] at hp
        simpa [mul_comm] using hp.cexp
      convert hdH.mul hdexp using 1
      dsimp only [D]
      ring
    rw [show h = fun x ↦ ∑ w ∈ S, H w x * Complex.exp (w * x ^ (d + 1)) from funext hh_sum]
    exact hhas.deriv
  let S' : Finset ℂ := S.erase wstar
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ S', ((w - wstar) * u ^ (d + 1)).re ≤ -δ := by
    by_cases hS'_ne : S'.Nonempty
    · let δ : ℝ := S'.inf' hS'_ne fun w ↦ ((wstar - w) * u ^ (d + 1)).re
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro w hw
        have hwS : w ∈ S := Finset.mem_of_mem_erase hw
        have hne : wstar ≠ w := (Finset.ne_of_mem_erase hw).symm
        have hle : (w * u ^ (d + 1)).re ≤ (wstar * u ^ (d + 1)).re := hwstar_max w hwS
        have hneq : ((wstar - w) * u ^ (d + 1)).re ≠ 0 := hnot_tie wstar hwstar w hwS hne
        rw [sub_mul, Complex.sub_re] at hneq ⊢
        exact lt_of_le_of_ne (sub_nonneg.mpr hle) hneq.symm
      refine ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
      have hmem := Finset.inf'_le (fun x ↦ ((wstar - x) * u ^ (d + 1)).re) hw
      have heq : ((w - wstar) * u ^ (d + 1)).re = -((wstar - w) * u ^ (d + 1)).re := by
        rw [sub_mul, sub_mul, Complex.sub_re, Complex.sub_re, neg_sub]
      linarith
    · exact ⟨1, zero_lt_one, fun w hw ↦ absurd ⟨w, hw⟩ hS'_ne⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hgap
  have hterm_tendsto : ∀ F : ℂ → ℂ, IsExpPolyOfOrderLe d F → ∀ w ∈ S',
      Tendsto (fun r : ℝ ↦
        ‖F ((r : ℂ) * u)‖ * Real.exp (Cstar * r ^ d + Cstar) * Real.exp (-δ * r ^ (d + 1)))
        atTop (𝓝 0) := by
    intro F hF w _
    obtain ⟨M, hM_pos, R_F, hR_F1, hF_bound⟩ := exists_norm_bound_of_orderLE_half hF.orderLE
    let g_dom : ℝ → ℝ := fun r ↦ M * Real.exp
      (r ^ (d + 1) * (Cstar / r + Cstar / r ^ (d + 1) + r ^ (-(1 / 2 : ℝ)) - δ))
    have hg_tend : Tendsto g_dom atTop (𝓝 0) := by
      have hlim_sub : Tendsto
          (fun r : ℝ ↦ Cstar / r + Cstar / r ^ (d + 1) + r ^ (-(1 / 2 : ℝ)) - δ)
          atTop (𝓝 (0 + 0 + 0 - δ)) := by
        refine (((tendsto_const_nhds.div_atTop tendsto_id).add
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega)))).add
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))).sub tendsto_const_nhds
      rw [zero_add, zero_add, zero_sub] at hlim_sub
      have hexp_bot : Tendsto
          (fun r : ℝ ↦ r ^ (d + 1) *
            (Cstar / r + Cstar / r ^ (d + 1) + r ^ (-(1 / 2 : ℝ)) - δ))
          atTop atBot :=
        (tendsto_pow_atTop (by omega : d + 1 ≠ 0)).atTop_mul_neg (by linarith : -δ < 0) hlim_sub
      simpa [g_dom] using (Real.tendsto_exp_atBot.comp hexp_bot).const_mul M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tend
      (Eventually.of_forall fun r ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        (Real.exp_pos _).le) ?_
    filter_upwards [eventually_ge_atTop R_F] with r hr
    have hr1 : 1 ≤ r := hR_F1.trans hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hz_norm : ‖(r : ℂ) * u‖ = r := norm_ofReal_mul_cexp hr_pos.le θ
    have hF_r : ‖F ((r : ℂ) * u)‖ ≤ M * Real.exp (r ^ ((d : ℝ) + 1 / 2)) := by
      have hFb := hF_bound ((r : ℂ) * u) (by rwa [hz_norm])
      rwa [hz_norm] at hFb
    have hexp_eq :
        r ^ ((d : ℝ) + 1 / 2) + (Cstar * r ^ d + Cstar) + (-δ * r ^ (d + 1)) =
          r ^ (d + 1) * (Cstar / r + Cstar / r ^ (d + 1) + r ^ (-(1 / 2 : ℝ)) - δ) := by
      have hrpow_eq : r ^ ((d : ℝ) + 1 / 2) = r ^ (d + 1) * r ^ (-(1 / 2 : ℝ)) := by
        rw [show (d : ℝ) + 1 / 2 = ((d + 1 : ℕ) : ℝ) + (-(1 / 2 : ℝ)) by push_cast; ring,
          Real.rpow_add hr_pos, Real.rpow_natCast]
      rw [hrpow_eq]
      field_simp [hr_pos.ne', (pow_pos hr_pos (d + 1)).ne']
      ring
    calc ‖F ((r : ℂ) * u)‖ * Real.exp (Cstar * r ^ d + Cstar) * Real.exp (-δ * r ^ (d + 1))
        ≤ (M * Real.exp (r ^ ((d : ℝ) + 1 / 2))) *
            Real.exp (Cstar * r ^ d + Cstar) * Real.exp (-δ * r ^ (d + 1)) := by
          gcongr
      _ = M * Real.exp
            (r ^ ((d : ℝ) + 1 / 2) + (Cstar * r ^ d + Cstar) + (-δ * r ^ (d + 1))) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
      _ = g_dom r := by rw [hexp_eq]
  let ε₁ : ℝ → ℂ := fun r ↦
    ∑ w ∈ S', (H w ((r : ℂ) * u) / H wstar ((r : ℂ) * u)) *
      Complex.exp ((w - wstar) * ((r : ℂ) * u) ^ (d + 1))
  let ε₂ : ℝ → ℂ := fun r ↦
    ∑ w ∈ S', (D w ((r : ℂ) * u) / H wstar ((r : ℂ) * u)) *
      Complex.exp ((w - wstar) * ((r : ℂ) * u) ^ (d + 1))
  have hε_bound : ∀ F : ℂ → ℂ → ℂ, (∀ w ∈ S', IsExpPolyOfOrderLe d (F w)) →
      Tendsto (fun r : ℝ ↦ ∑ w ∈ S',
        ‖F w ((r : ℂ) * u) / H wstar ((r : ℂ) * u) *
          Complex.exp ((w - wstar) * ((r : ℂ) * u) ^ (d + 1))‖) atTop (𝓝 0) := by
    intro F hF
    have hsum0 : Tendsto (fun r : ℝ ↦ ∑ w ∈ S',
        ‖F w ((r : ℂ) * u)‖ * Real.exp (Cstar * r ^ d + Cstar) * Real.exp (-δ * r ^ (d + 1)))
        atTop (𝓝 0) :=
      tendsto_finset_sum_zero S' (fun w hw ↦ hterm_tendsto (F w) (hF w hw) w hw)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
      (Eventually.of_forall fun r ↦ Finset.sum_nonneg fun w _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop Rstar] with r hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hRstar1.trans hr)
    have hstar := (hHstar r hr).2.1
    refine Finset.sum_le_sum fun w hw ↦ ?_
    rw [norm_mul, norm_div, Complex.norm_exp]
    have hinv : (‖H wstar ((r : ℂ) * u)‖)⁻¹ ≤ Real.exp (Cstar * r ^ d + Cstar) := by
      have hpos : 0 < Real.exp (-Cstar * r ^ d - Cstar) := Real.exp_pos _
      calc (‖H wstar ((r : ℂ) * u)‖)⁻¹
          ≤ (Real.exp (-Cstar * r ^ d - Cstar))⁻¹ := inv_anti₀ hpos hstar
        _ = Real.exp (Cstar * r ^ d + Cstar) := by rw [← Real.exp_neg]; ring_nf
    have hexp_w : Real.exp (((w - wstar) * ((r : ℂ) * u) ^ (d + 1)).re) ≤
        Real.exp (-δ * r ^ (d + 1)) := by
      rw [Real.exp_le_exp, mul_pow, ← Complex.ofReal_pow, mul_left_comm, Complex.re_ofReal_mul]
      have hpow_pos : 0 ≤ r ^ (d + 1) := pow_nonneg hr_pos.le _
      have := mul_le_mul_of_nonneg_left (hδ_le w hw) hpow_pos
      linarith
    calc (‖F w ((r : ℂ) * u)‖ / ‖H wstar ((r : ℂ) * u)‖) *
            Real.exp (((w - wstar) * ((r : ℂ) * u) ^ (d + 1)).re)
        = (‖F w ((r : ℂ) * u)‖ * (‖H wstar ((r : ℂ) * u)‖)⁻¹) *
            Real.exp (((w - wstar) * ((r : ℂ) * u) ^ (d + 1)).re) := by rw [div_eq_mul_inv]
      _ ≤ (‖F w ((r : ℂ) * u)‖ * Real.exp (Cstar * r ^ d + Cstar)) *
            Real.exp (-δ * r ^ (d + 1)) := by
          gcongr
  have hε₁_tend : Tendsto (fun r : ℝ ↦ ‖ε₁ r‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hε_bound H (fun w _ ↦ hH_ep w)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    exact Eventually.of_forall fun r ↦ norm_sum_le _ _
  have hε₂_tend : Tendsto (fun r : ℝ ↦ Cstar / r + ‖ε₂ r‖) atTop (𝓝 0) := by
    have hsum_tend : Tendsto (fun r : ℝ ↦ ‖ε₂ r‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hε_bound D (fun w _ ↦ hD_ep w)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      exact Eventually.of_forall fun r ↦ norm_sum_le _ _
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add hsum_tend
  have hev₁ : ∀ᶠ r in atTop, ‖ε₁ r‖ ≤ 1 / 2 :=
    (hε₁_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hev₂ : ∀ᶠ r in atTop, Cstar / r + ‖ε₂ r‖ ≤ η :=
    hε₂_tend.eventually (Iic_mem_nhds hη)
  obtain ⟨R₁, hR₁⟩ :=
    ((eventually_ge_atTop (max 1 Rstar)).and (hev₁.and hev₂)).exists_forall_of_atTop
  refine ⟨max 1 R₁, le_max_left _ _, fun r hr ↦ ?_⟩
  obtain ⟨hr_max, hε₁_r, hε₂_r⟩ := hR₁ r ((le_max_right 1 R₁).trans hr)
  have hr1 : 1 ≤ r := (le_max_left 1 Rstar).trans hr_max
  have hr_star : Rstar ≤ r := (le_max_right 1 Rstar).trans hr_max
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  obtain ⟨hHstar_ne, hHstar_low, hHstar_d⟩ := hHstar r hr_star
  set z : ℂ := (r : ℂ) * u
  set Estar : ℂ := H wstar z * Complex.exp (wstar * z ^ (d + 1))
  have hEstar_ne : Estar ≠ 0 := mul_ne_zero hHstar_ne (Complex.exp_ne_zero _)
  have hh_fact : h z = Estar * (1 + ε₁ r) := by
    rw [hh_sum z, ← Finset.add_sum_erase S _ hwstar, mul_add, mul_one]
    congr 1
    dsimp only [ε₁, S', Estar]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hexp_split : Complex.exp (w * z ^ (d + 1)) =
        Complex.exp (wstar * z ^ (d + 1)) * Complex.exp ((w - wstar) * z ^ (d + 1)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp_split]
    dsimp only [z]
    field_simp [show H wstar ((r : ℂ) * u) ≠ 0 from hHstar_ne]
  have hderiv_fact : deriv h z =
      Estar * (deriv (H wstar) z / H wstar z + (d + 1 : ℂ) * wstar * z ^ d + ε₂ r) := by
    rw [hderiv_sum z, ← Finset.add_sum_erase S _ hwstar, mul_add, mul_add]
    have hhead : Estar * (deriv (H wstar) z / H wstar z) +
        Estar * ((d + 1 : ℂ) * wstar * z ^ d) =
        D wstar z * Complex.exp (wstar * z ^ (d + 1)) := by
      dsimp only [Estar, D]
      field_simp [hHstar_ne]
    rw [hhead]
    congr 1
    dsimp only [ε₂, S', Estar]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hexp_split : Complex.exp (w * z ^ (d + 1)) =
        Complex.exp (wstar * z ^ (d + 1)) * Complex.exp ((w - wstar) * z ^ (d + 1)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp_split]
    dsimp only [z]
    field_simp [show H wstar ((r : ℂ) * u) ≠ 0 from hHstar_ne]
  have h1_low : 1 / 2 ≤ ‖1 + ε₁ r‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-ε₁ r)
    simp only [norm_one, sub_neg_eq_add, norm_neg] at h
    linarith
  have h1_high : ‖1 + ε₁ r‖ ≤ 3 / 2 := by
    calc ‖1 + ε₁ r‖ ≤ ‖(1 : ℂ)‖ + ‖ε₁ r‖ := norm_add_le _ _
      _ = 1 + ‖ε₁ r‖ := by rw [norm_one]
      _ ≤ 1 + 1 / 2 := by linarith
      _ = 3 / 2 := by norm_num
  have h1_ne : 1 + ε₁ r ≠ 0 := norm_pos_iff.mp (by linarith)
  have hh_ne_z : h z ≠ 0 := by rw [hh_fact]; exact mul_ne_zero hEstar_ne h1_ne
  have hh_low_z :
      (1 / 2) * Real.exp ((wstar * u ^ (d + 1)).re * r ^ (d + 1) - Cstar * r ^ d - Cstar) ≤
        ‖h z‖ := by
    have hEstar_low : Real.exp ((wstar * u ^ (d + 1)).re * r ^ (d + 1) - Cstar * r ^ d - Cstar) ≤
        ‖Estar‖ := by
      dsimp only [Estar]
      rw [norm_mul, Complex.norm_exp, show z ^ (d + 1) = ((r ^ (d + 1) : ℝ) : ℂ) * u ^ (d + 1)
        from by rw [mul_pow, ← Complex.ofReal_pow], mul_left_comm, Complex.re_ofReal_mul]
      calc Real.exp ((wstar * u ^ (d + 1)).re * r ^ (d + 1) - Cstar * r ^ d - Cstar)
          = Real.exp (-Cstar * r ^ d - Cstar) *
              Real.exp (r ^ (d + 1) * (wstar * u ^ (d + 1)).re) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ ‖H wstar z‖ * Real.exp (r ^ (d + 1) * (wstar * u ^ (d + 1)).re) :=
            mul_le_mul_of_nonneg_right hHstar_low (Real.exp_pos _).le
    rw [hh_fact, norm_mul, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul hEstar_low h1_low (by norm_num) (norm_nonneg _)
  have hlog_eq : deriv h z / h z =
      (deriv (H wstar) z / H wstar z + (d + 1 : ℂ) * wstar * z ^ d + ε₂ r) / (1 + ε₁ r) := by
    rw [hderiv_fact, hh_fact, mul_div_mul_left _ _ hEstar_ne]
  have hz_norm : ‖z‖ = r := norm_ofReal_mul_cexp hr_pos.le θ
  have hB_norm : ‖(d + 1 : ℂ) * wstar * z ^ d‖ = (d + 1 : ℝ) * ‖wstar‖ * r ^ d := by
    rw [norm_mul, norm_mul, norm_pow, hz_norm,
      show ((d : ℂ) + 1) = (((d + 1 : ℝ)) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hA_norm : ‖deriv (H wstar) z / H wstar z + ε₂ r‖ ≤ η * r ^ d := by
    have hpow_ge : 1 ≤ r ^ d := one_le_pow₀ hr1
    have h1 : Cstar * r ^ ((d : ℤ) - 1) = (Cstar / r) * r ^ d := by
      have hzpow : r ^ ((d : ℤ) - 1) = r⁻¹ * r ^ d := by
        rw [zpow_sub₀ hr_pos.ne', zpow_one, zpow_natCast, div_eq_inv_mul]
      rw [hzpow]
      ring
    calc ‖deriv (H wstar) z / H wstar z + ε₂ r‖
        ≤ ‖deriv (H wstar) z / H wstar z‖ + ‖ε₂ r‖ := norm_add_le _ _
      _ ≤ Cstar * r ^ ((d : ℤ) - 1) + ‖ε₂ r‖ := by linarith [hHstar_d]
      _ = (Cstar / r) * r ^ d + ‖ε₂ r‖ := by rw [h1]
      _ ≤ (Cstar / r) * r ^ d + ‖ε₂ r‖ * r ^ d := by
          gcongr; exact le_mul_of_one_le_right (norm_nonneg _) hpow_ge
      _ = (Cstar / r + ‖ε₂ r‖) * r ^ d := by ring
      _ ≤ η * r ^ d := mul_le_mul_of_nonneg_right hε₂_r (pow_nonneg hr_pos.le _)
  have hnum_eq : deriv (H wstar) z / H wstar z + (d + 1 : ℂ) * wstar * z ^ d + ε₂ r =
      (d + 1 : ℂ) * wstar * z ^ d + (deriv (H wstar) z / H wstar z + ε₂ r) := by ring
  have hlog_upper : ‖deriv h z / h z‖ ≤ 2 * ((d + 1 : ℝ) * ‖wstar‖ + η) * r ^ d := by
    rw [hlog_eq, norm_div, hnum_eq]
    have hnum_le : ‖(d + 1 : ℂ) * wstar * z ^ d + (deriv (H wstar) z / H wstar z + ε₂ r)‖ ≤
        ((d + 1 : ℝ) * ‖wstar‖ + η) * r ^ d := by
      calc ‖(d + 1 : ℂ) * wstar * z ^ d + (deriv (H wstar) z / H wstar z + ε₂ r)‖
          ≤ ‖(d + 1 : ℂ) * wstar * z ^ d‖ + ‖deriv (H wstar) z / H wstar z + ε₂ r‖ :=
            norm_add_le _ _
        _ ≤ (d + 1 : ℝ) * ‖wstar‖ * r ^ d + η * r ^ d := by linarith [hB_norm, hA_norm]
        _ = ((d + 1 : ℝ) * ‖wstar‖ + η) * r ^ d := by ring
    calc ‖(d + 1 : ℂ) * wstar * z ^ d + (deriv (H wstar) z / H wstar z + ε₂ r)‖ / ‖1 + ε₁ r‖
        ≤ (((d + 1 : ℝ) * ‖wstar‖ + η) * r ^ d) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) h1_low
      _ = 2 * ((d + 1 : ℝ) * ‖wstar‖ + η) * r ^ d := by ring
  have hlog_lower : ((d + 1 : ℝ) * ‖wstar‖ - η) * (2 / 3) * r ^ d ≤ ‖deriv h z / h z‖ := by
    rw [hlog_eq, norm_div, hnum_eq]
    have hnum_ge : ((d + 1 : ℝ) * ‖wstar‖ - η) * r ^ d ≤
        ‖(d + 1 : ℂ) * wstar * z ^ d + (deriv (H wstar) z / H wstar z + ε₂ r)‖ := by
      have hrev := norm_sub_norm_le ((d + 1 : ℂ) * wstar * z ^ d)
        (-(deriv (H wstar) z / H wstar z + ε₂ r))
      simp only [sub_neg_eq_add, norm_neg] at hrev
      linarith [hB_norm, hA_norm]
    calc ((d + 1 : ℝ) * ‖wstar‖ - η) * (2 / 3) * r ^ d
        = (((d + 1 : ℝ) * ‖wstar‖ - η) * r ^ d) / (3 / 2) := by ring
      _ ≤ ‖(d + 1 : ℂ) * wstar * z ^ d + (deriv (H wstar) z / H wstar z + ε₂ r)‖ / ‖1 + ε₁ r‖ :=
          div_le_div₀ (norm_nonneg _) hnum_ge (norm_pos_iff.mpr h1_ne) h1_high
  exact ⟨hh_ne_z, hh_low_z, hlog_upper, hlog_lower⟩

/-- **Inductive non-tie ray asymptotics**: every nonzero exponential polynomial `h` of order at
most `d : ℕ` admits a finite tie set `U : Finset ℂ` such that along any ray
`z = r * exp (θ * I)` with `exp (θ * I) ∉ U`, `h z ≠ 0`, `Real.exp (-C * r ^ d - C) ≤ ‖h z‖`,
and `‖deriv h z / h z‖ ≤ C * r ^ ((d : ℤ) - 1)` for all sufficiently large `r ≥ R₀`. -/
theorem exists_finite_tieSet_ray_asymptotic :
    ∀ {d : ℕ} {h : ℂ → ℂ}, IsExpPolyOfOrderLe d h → h ≠ 0 →
      ∃ U : Finset ℂ, ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∉ U →
        ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
          let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          h z ≠ 0 ∧ Real.exp (-C * r ^ d - C) ≤ ‖h z‖ ∧
            ‖deriv h z / h z‖ ≤ C * r ^ ((d : ℤ) - 1)
  | 0, h, hh, hh_ne => by
    obtain ⟨P, rfl⟩ := isExpPolyOfOrderLe_zero_iff_exists_polynomial.mp hh
    have hP : P ≠ 0 := fun h0 ↦ hh_ne (by ext x; simp [h0])
    refine ⟨∅, fun θ _ ↦ ?_⟩
    obtain ⟨C, hC, R₀, hR₀, hpoly⟩ := exists_polynomial_eval_ray_asymptotic hP θ
    refine ⟨C, hC, R₀, hR₀, fun r hr ↦ ?_⟩
    obtain ⟨hne, _, hexp, hlog⟩ := hpoly r hr
    refine ⟨hne, ?_, ?_⟩
    · have hle : -C * r ^ 0 - C ≤ -C := by simp; linarith
      exact (Real.exp_le_exp.mpr hle).trans hexp
    · simpa [zpow_neg_one, div_eq_mul_inv] using hlog
  | d + 1, h, hh, hh_ne => by
    obtain ⟨U, hU⟩ := ray_succ_step_of_ih hh hh_ne
      (fun {g} hg hne ↦ exists_finite_tieSet_ray_asymptotic hg hne)
    refine ⟨U, fun θ hu ↦ ?_⟩
    obtain ⟨wstar, _, Cstar, hCstar, _, hbound⟩ := hU θ hu
    obtain ⟨R₀, hR₀, hstep⟩ := hbound 1 zero_lt_one
    let C₁ : ℝ := Cstar + ‖wstar‖ + 1
    let C₂ : ℝ := 2 * ((d + 1 : ℝ) * ‖wstar‖ + 1)
    let C : ℝ := max C₁ C₂
    have hC_pos : 0 < C := by
      have : 0 < C₁ := by positivity
      exact lt_of_lt_of_le this (le_max_left _ _)
    refine ⟨C, hC_pos, R₀, hR₀, fun r hr ↦ ?_⟩
    obtain ⟨hne, hlow, hlog, -⟩ := hstep r hr
    have hr1 : 1 ≤ r := hR₀.trans hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    refine ⟨hne, ?_, ?_⟩
    · have hre_ge : -‖wstar‖ ≤ (wstar * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1)).re := by
        have h1 : ‖wstar * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1)‖ = ‖wstar‖ := by
          rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
        have h2 := neg_abs_le (wstar * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1)).re
        have h3 := Complex.abs_re_le_norm (wstar * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1))
        linarith
      have hpow_le : r ^ d ≤ r ^ (d + 1) := pow_le_pow_right₀ hr1 (Nat.le_succ d)
      have hpow_ge1 : 1 ≤ r ^ (d + 1) := one_le_pow₀ hr1
      have hC1_le : C₁ ≤ C := le_max_left _ _
      have hexp_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := exp_neg_one_lt_half.le
      calc Real.exp (-C * r ^ (d + 1) - C)
          ≤ Real.exp (-C₁ * r ^ (d + 1) - C₁) := by
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_right hC1_le (pow_nonneg hr_pos.le (d + 1))
            linarith
        _ ≤ Real.exp (-1 : ℝ) * Real.exp
              ((-‖wstar‖ * r ^ (d + 1) - Cstar * r ^ (d + 1)) - Cstar) := by
            rw [← Real.exp_add, Real.exp_le_exp]
            dsimp only [C₁]
            nlinarith [norm_nonneg wstar]
        _ ≤ (1 / 2) * Real.exp
              ((wstar * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1)).re * r ^ (d + 1) -
                Cstar * r ^ d - Cstar) := by
            refine mul_le_mul hexp_half (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
            have h1 := mul_le_mul_of_nonneg_right hre_ge (pow_nonneg hr_pos.le (d + 1))
            have h2 := mul_le_mul_of_nonneg_left hpow_le hCstar.le
            linarith
        _ ≤ ‖h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := hlow
    · have hpow_eq : r ^ (((d + 1 : ℕ) : ℤ) - 1) = r ^ d := by
        rw [show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by push_cast; ring, zpow_natCast]
      rw [hpow_eq]
      exact hlog.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (pow_nonneg hr_pos.le _))

/-! ### Open Blowup Sectors and Simultaneous Ray Selection -/

/-- Any open interval `(u, v)` of length strictly greater than `π` contains a point `t` with
`0 < Real.cos t`. -/
theorem exists_cos_pos_in_open_interval {u v : ℝ} (huv : Real.pi < v - u) :
    ∃ t ∈ Set.Ioo u v, 0 < Real.cos t := by
  let k : ℤ := ⌊(u + Real.pi / 2) / (2 * Real.pi)⌋
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hk_le : 2 * (k : ℝ) * Real.pi - Real.pi / 2 ≤ u := by
    have h := Int.floor_le ((u + Real.pi / 2) / (2 * Real.pi))
    have hmul := (le_div_iff₀ h2pi_pos).mp h
    linarith
  have hk_lt : u < 2 * (k : ℝ) * Real.pi + 3 * Real.pi / 2 := by
    have h := Int.lt_floor_add_one ((u + Real.pi / 2) / (2 * Real.pi))
    have hmul := (div_lt_iff₀ h2pi_pos).mp h
    linarith
  by_cases hu : u < 2 * (k : ℝ) * Real.pi + Real.pi / 2
  · let m : ℝ := min v (2 * (k : ℝ) * Real.pi + Real.pi / 2)
    have hm1 : m ≤ v := min_le_left _ _
    have hm2 : m ≤ 2 * (k : ℝ) * Real.pi + Real.pi / 2 := min_le_right _ _
    have hmin : u < m := lt_min (by linarith [Real.pi_pos]) hu
    let t : ℝ := (u + m) / 2
    have htu : u < t := by dsimp only [t]; linarith
    have htm : t < m := by dsimp only [t]; linarith
    refine ⟨t, ⟨htu, htm.trans_le hm1⟩, ?_⟩
    rw [← Real.cos_add_int_mul_two_pi t (-k)]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  · push Not at hu
    let a : ℝ := 2 * (k : ℝ) * Real.pi + 3 * Real.pi / 2
    have ha_gt : u < a := hk_lt
    have ha_lt_v : a < v := by dsimp only [a]; linarith
    have ha_lt_end : a < 2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 2 := by
      dsimp only [a]; linarith [Real.pi_pos]
    let m : ℝ := min v (2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 2)
    have hm1 : m ≤ v := min_le_left _ _
    have hm2 : m ≤ 2 * ((k : ℝ) + 1) * Real.pi + Real.pi / 2 := min_le_right _ _
    have hmin : a < m := lt_min ha_lt_v ha_lt_end
    let t : ℝ := (a + m) / 2
    have hta : a < t := by dsimp only [t]; linarith
    have htm : t < m := by dsimp only [t]; linarith
    refine ⟨t, ⟨ha_gt.trans hta, htm.trans_le hm1⟩, ?_⟩
    rw [← Real.cos_add_int_mul_two_pi t (-(k + 1))]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · dsimp only [a] at hta; push_cast; linarith
    · push_cast; linarith

/-- Any nonempty open interval `(a, b)` of length at most `2 * π` contains an angle `θ` whose
unit-circle image `Complex.exp ((θ : ℂ) * Complex.I)` avoids a given finite set `U : Finset ℂ`. -/
theorem exists_mem_Ioo_cexp_notMem {a b : ℝ} (hab : a < b) (hlen : b - a ≤ 2 * Real.pi)
    (U : Finset ℂ) :
    ∃ θ ∈ Set.Ioo a b, Complex.exp ((θ : ℂ) * Complex.I) ∉ U := by
  let φ : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  have hinj : Set.InjOn φ (Set.Ioo a b) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have hdiff : ((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I = ((n : ℝ) * (2 * Real.pi) : ℂ) * Complex.I := by
      push_cast
      linear_combination hn
    have hre : θ₁ - θ₂ = (n : ℝ) * (2 * Real.pi) := by
      have := congrArg (fun z : ℂ ↦ (z / Complex.I).re) hdiff
      simpa [Complex.I_ne_zero] using this
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have habs : |(n : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
      nth_rw 1 [← abs_of_pos h2pi_pos]
      rw [← abs_mul, ← hre, abs_lt]
      constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
    have hn_abs : |(n : ℝ)| < 1 := by
      simpa [div_self h2pi_pos.ne'] using (lt_div_iff₀ h2pi_pos).mpr habs
    have hn0 : n = 0 := by
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hn_abs
      exact Int.abs_lt_one_iff.mp hn_abs
    rw [hn0, Int.cast_zero, zero_mul] at hre
    linarith
  have hinf : (φ '' Set.Ioo a b).Infinite := (Set.Ioo_infinite hab).image hinj
  by_contra! hall
  exact hinf (U.finite_toSet.subset (by rintro _ ⟨θ, hθ, rfl⟩; exact hall θ hθ))

/-- **Positive-real-part ray blowup helper**: for `1 ≤ q` and a nonzero `f ∈ Exp_q`, there exists
a finite tie set `U : Finset ℂ` such that along every ray `θ` with `exp (θ * I) ∉ U` where some
`w₀ ∈ expFreqSet q f` satisfies `0 < c₀ ≤ (w₀ * exp (θ * I) ^ q).re`, one has
`Real.exp ((c₀ / 2) * r ^ q) ≤ ‖f z‖`, `(c₀ / 3) * r ^ (q - 1) ≤ ‖deriv f z / f z‖`, and
`‖deriv f z / f z‖ ≤ C * r ^ (q - 1)` for all sufficiently large `r`. -/
theorem exists_finite_tieSet_ray_blowup_of_pos {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (hf_ne : f ≠ 0) :
    ∃ U : Finset ℂ, ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∉ U →
      ∀ {c₀ : ℝ}, 0 < c₀ →
        (∃ w₀ ∈ expFreqSet q f,
          c₀ ≤ (w₀ * Complex.exp ((θ : ℂ) * Complex.I) ^ q).re) →
        ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
          let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          f z ≠ 0 ∧ Real.exp ((c₀ / 2) * r ^ q) ≤ ‖f z‖ ∧
            (c₀ / 3) * r ^ (q - 1) ≤ ‖deriv f z / f z‖ ∧
            ‖deriv f z / f z‖ ≤ C * r ^ (q - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, q = d + 1 := ⟨q - 1, by omega⟩
  obtain ⟨U, hU⟩ := ray_succ_step_of_ih hf hf_ne
    (fun {g} hg hne ↦ exists_finite_tieSet_ray_asymptotic hg hne)
  refine ⟨U, fun θ hu c₀ hc₀ ⟨w₀, hw₀, hw₀_re⟩ ↦ ?_⟩
  obtain ⟨wstar, _, Cstar, hCstar_pos, hwstar_max, hbound⟩ := hU θ hu
  have hw₀S : w₀ ∈ activeFreqSet (d + 1) f :=
    (mem_activeFreqSet_iff (d + 1) f w₀).mpr (Or.inr hw₀)
  have hre_ge : c₀ ≤ (wstar * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1)).re :=
    hw₀_re.trans (hwstar_max w₀ hw₀S)
  have hnorm_wstar : c₀ ≤ ‖wstar‖ := by
    calc c₀ ≤ (wstar * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1)).re := hre_ge
      _ ≤ ‖wstar * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1)‖ := Complex.re_le_norm _
      _ = ‖wstar‖ := by
          rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
  have hwstar_pos : 0 < ‖wstar‖ := lt_of_lt_of_le hc₀ hnorm_wstar
  let η : ℝ := (d + 1 : ℝ) * ‖wstar‖ / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨R₁, hR₁, hstep⟩ := hbound η hη_pos
  have hexp_tend : Tendsto
      (fun r : ℝ ↦ (c₀ / 2) * r ^ (d + 1) - Cstar * r ^ d - Cstar - Real.log 2)
      atTop atTop := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ (d + 1) *
        (c₀ / 2 - Cstar / r - (Cstar + Real.log 2) / r ^ (d + 1))) atTop atTop := by
      have hlim : Tendsto
          (fun r : ℝ ↦ c₀ / 2 - Cstar / r - (Cstar + Real.log 2) / r ^ (d + 1))
          atTop (𝓝 (c₀ / 2 - 0 - 0)) :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).sub
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))))
      rw [sub_zero, sub_zero] at hlim
      exact (tendsto_pow_atTop (by omega : d + 1 ≠ 0)).atTop_mul_pos
        (by linarith : 0 < c₀ / 2) hlim
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp [hr.ne', (pow_pos hr (d + 1)).ne']
    ring
  obtain ⟨R₂, hR₂⟩ := (hexp_tend.eventually_ge_atTop 0).exists_forall_of_atTop
  let R₀ : ℝ := max R₁ (max R₂ 1)
  have hR₀ : 1 ≤ R₀ := (le_max_right R₂ 1).trans (le_max_right R₁ _)
  let C : ℝ := 2 * ((d + 1 : ℝ) * ‖wstar‖ + η)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, R₀, hR₀, fun r hr ↦ ?_⟩
  obtain ⟨hne, hlow, hlog_u, hlog_l⟩ := hstep r ((le_max_left R₁ _).trans hr)
  have hR₂_r := hR₂ r ((le_max_left R₂ 1).trans ((le_max_right R₁ _).trans hr))
  have hpow_nn : 0 ≤ r ^ d := pow_nonneg (by linarith [hR₀.trans hr]) d
  refine ⟨hne, ?_, ?_, ?_⟩
  · have hlog2 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    calc Real.exp ((c₀ / 2) * r ^ (d + 1))
        ≤ Real.exp (c₀ * r ^ (d + 1) - Cstar * r ^ d - Cstar - Real.log 2) := by
          apply Real.exp_le_exp.mpr
          linarith
      _ = (1 / 2) * Real.exp (c₀ * r ^ (d + 1) - Cstar * r ^ d - Cstar) := by
          rw [hlog2, ← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 2) * Real.exp
            ((wstar * Complex.exp ((θ : ℂ) * Complex.I) ^ (d + 1)).re * r ^ (d + 1) -
              Cstar * r ^ d - Cstar) := by
          gcongr
          exact pow_nonneg (by linarith [hR₀.trans hr]) _
      _ ≤ ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ := hlow
  · have hcoef_ge : c₀ / 3 ≤ ((d + 1 : ℝ) * ‖wstar‖ - η) * (2 / 3) := by
      have hd1 : (1 : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le d)
      have hdw : c₀ ≤ (d + 1 : ℝ) * ‖wstar‖ := by nlinarith
      dsimp only [η]
      linarith
    simpa [Nat.add_sub_cancel] using (mul_le_mul_of_nonneg_right hcoef_ge hpow_nn).trans hlog_l
  · simpa [C, Nat.add_sub_cancel] using hlog_u

/-- Single-ray positive-real-part blowup and logarithmic derivative bounds avoiding a finite set
`V : Finset ℂ` for any function `f ∈ Exp_q` (`1 ≤ q`) whose dominant frequency satisfies
`0 < (w₀ * exp (θ * I) ^ q).re` on an open interval `(a, b)` of length `≤ 2 * π`. -/
theorem exists_ray_blowup_and_logDeriv_of_pos {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (hf_ne : f ≠ 0) {w₀ : ℂ} (hw₀ : w₀ ∈ expFreqSet q f)
    {a b c₀ : ℝ} (hab : a < b) (hlen : b - a ≤ 2 * Real.pi) (hc₀ : 0 < c₀)
    (hre : ∀ θ ∈ Set.Ioo a b, c₀ ≤ (w₀ * Complex.exp ((θ : ℂ) * Complex.I) ^ q).re)
    (V : Finset ℂ) :
    ∃ θ ∈ Set.Ioo a b, Complex.exp ((θ : ℂ) * Complex.I) ∉ V ∧
      ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
        let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        f z ≠ 0 ∧ Real.exp ((c₀ / 2) * r ^ q) ≤ ‖f z‖ ∧
          (c₀ / 3) * r ^ (q - 1) ≤ ‖deriv f z / f z‖ ∧
          ‖deriv f z / f z‖ ≤ C * r ^ (q - 1) := by
  obtain ⟨U, hU⟩ := exists_finite_tieSet_ray_blowup_of_pos hq hf hf_ne
  obtain ⟨θ, hθ_ab, hθ_not⟩ := exists_mem_Ioo_cexp_notMem hab hlen (U ∪ V)
  have hθ_U : Complex.exp ((θ : ℂ) * Complex.I) ∉ U :=
    fun h ↦ hθ_not (Finset.mem_union_left _ h)
  have hθ_V : Complex.exp ((θ : ℂ) * Complex.I) ∉ V :=
    fun h ↦ hθ_not (Finset.mem_union_right _ h)
  obtain ⟨C, hC, R₀, hR₀, hbound⟩ := hU θ hθ_U hc₀ ⟨w₀, hw₀, hre θ hθ_ab⟩
  exact ⟨θ, hθ_ab, hθ_V, C, hC, R₀, hR₀, hbound⟩

/-- **Open blowup sector**: for any exponential polynomial `f` of exact order `q ≥ 1`, there exist
an open sector `(θ₀ - ε, θ₀ + ε)` (`0 < ε ≤ π / (2 * q)`), `δ > 0`, and a finite tie set
`U : Finset ℂ` such that along every non-tie ray in the sector, `f z ≠ 0`,
`Real.exp (δ * r ^ q) ≤ ‖f z‖`, and `δ * r ^ (q - 1) ≤ ‖deriv f z / f z‖` for all `r ≥ R₀`. -/
theorem exists_open_interval_blowup_of_exactExpOrder {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : IsExpPolyOfOrderLe q f) (hfq : exactExpOrder f = q) :
    ∃ θ₀ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ε ≤ Real.pi / (2 * q) ∧ ∃ U : Finset ℂ,
      ∀ θ ∈ Set.Ioo (θ₀ - ε) (θ₀ + ε), Complex.exp ((θ : ℂ) * Complex.I) ∉ U →
        ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
          let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          f z ≠ 0 ∧ Real.exp (δ * r ^ q) ≤ ‖f z‖ ∧
            δ * r ^ (q - 1) ≤ ‖deriv f z / f z‖ := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, exactExpOrder_zero] at hfq
    omega
  have hW_ne : (expFreqSet q f).Nonempty :=
    ((exactExpOrder_eq_iff hf).mp hfq).resolve_left (by omega)
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hw₀_ne : w₀ ≠ 0 := ((mem_expFreqSet_iff hq).mp hw₀).1
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let θ₀ : ℝ := -w₀.arg / (q : ℝ)
  let ε : ℝ := Real.pi / (4 * (q : ℝ))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ Real.pi / (2 * q) := by
    dsimp only [ε]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  let c₀ : ℝ := ‖w₀‖ / 2
  let δ : ℝ := c₀ / 3
  have hc₀_pos : 0 < c₀ := half_pos hw₀_pos
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨U, hU⟩ := exists_finite_tieSet_ray_blowup_of_pos hq hf hf_ne
  refine ⟨θ₀, ε, δ, hε_pos, hδ_pos, hε_le, U, fun θ hθ hθU ↦ ?_⟩
  have hcos_ge : 1 / 2 ≤ Real.cos ((q : ℝ) * θ + w₀.arg) := by
    have hmem_pi4 : |(q : ℝ) * θ + w₀.arg| ≤ Real.pi / 4 := by
      have h1 : (q : ℝ) * θ + w₀.arg = (q : ℝ) * (θ - θ₀) := by
        dsimp only [θ₀]
        field_simp [hq_pos.ne']
        ring
      rw [h1, abs_mul, abs_of_pos hq_pos]
      have hdiff_abs : |θ - θ₀| ≤ ε := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hmul := mul_le_mul_of_nonneg_left hdiff_abs hq_pos.le
      have hqε : (q : ℝ) * ε = Real.pi / 4 := by
        dsimp only [ε]
        field_simp [hq_pos.ne']
      linarith
    have hle_pi3 : |(q : ℝ) * θ + w₀.arg| ≤ Real.pi / 3 :=
      hmem_pi4.trans (by linarith [Real.pi_pos])
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, hle_pi3.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle_pi3
  have hw₀_re : c₀ ≤ (w₀ * Complex.exp ((θ : ℂ) * Complex.I) ^ q).re := by
    rw [re_mul_cexp_pow_eq]
    dsimp only [c₀]
    linarith [mul_le_mul_of_nonneg_left hcos_ge hw₀_pos.le]
  obtain ⟨_, _, R₀, hR₀, hbound⟩ := hU θ hθU hc₀_pos ⟨w₀, hw₀, hw₀_re⟩
  refine ⟨R₀, hR₀, fun r hr ↦ ?_⟩
  obtain ⟨hne, hlow, hlog, -⟩ := hbound r hr
  refine ⟨hne, ?_, hlog⟩
  have hpow_nn : 0 ≤ r ^ q := pow_nonneg (by linarith [hR₀.trans hr]) q
  have hδ_le : δ ≤ c₀ / 2 := by dsimp only [δ]; linarith
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδ_le hpow_nn)).trans hlow

/-- **Distinct-order simultaneous ray blowup**: if `1 ≤ q_A < q_f` with `exactExpOrder A = q_A`
and `exactExpOrder f = q_f`, there exists a ray `θ : ℝ` along which `A` blows up at rate
`exp (δ r^{q_A})`, `‖deriv f z / f z‖ ≥ δ r^{q_f - 1}`, and
`‖deriv (deriv f) z / f z‖ ≤ C r^{2 q_f - 2}`. -/
theorem exists_ray_blowup_and_logDeriv_of_order_lt {q_A q_f : ℕ} (hqA : 1 ≤ q_A)
    (hqAf : q_A < q_f) {A f : ℂ → ℂ} (hA : IsExpPolyOfOrderLe q_A A)
    (hAq : exactExpOrder A = q_A) (hf : IsExpPolyOfOrderLe q_f f)
    (hfq : exactExpOrder f = q_f) :
    ∃ θ : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ r : ℝ, R₀ ≤ r →
        let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        A z ≠ 0 ∧ f z ≠ 0 ∧ deriv f z ≠ 0 ∧
          Real.exp (δ * r ^ q_A) ≤ ‖A z‖ ∧
          δ * r ^ (q_f - 1) ≤ ‖deriv f z / f z‖ ∧
          ‖deriv (deriv f) z / f z‖ ≤ C * r ^ (2 * q_f - 2) := by
  have hA_ne : A ≠ 0 := by intro h0; rw [h0, exactExpOrder_zero] at hAq; omega
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, exactExpOrder_zero] at hfq; omega
  have hqA_pos : (0 : ℝ) < q_A := Nat.cast_pos.mpr (by omega)
  have hqf_pos : (0 : ℝ) < q_f := Nat.cast_pos.mpr (by omega)
  have hqAf_real : (q_A : ℝ) < (q_f : ℝ) := Nat.cast_lt.mpr hqAf
  obtain ⟨w_A, hw_A⟩ := ((exactExpOrder_eq_iff hA).mp hAq).resolve_left (by omega)
  obtain ⟨w_f, hw_f⟩ := ((exactExpOrder_eq_iff hf).mp hfq).resolve_left (by omega)
  have hwA_pos : 0 < ‖w_A‖ := norm_pos_iff.mpr ((mem_expFreqSet_iff hqA).mp hw_A).1
  have hwf_pos : 0 < ‖w_f‖ := norm_pos_iff.mpr ((mem_expFreqSet_iff (by omega)).mp hw_f).1
  let θ_A : ℝ := -w_A.arg / (q_A : ℝ)
  let a_A : ℝ := θ_A - Real.pi / (2 * (q_A : ℝ))
  let b_A : ℝ := θ_A + Real.pi / (2 * (q_A : ℝ))
  let u : ℝ := (q_f : ℝ) * a_A + w_f.arg
  let v : ℝ := (q_f : ℝ) * b_A + w_f.arg
  have huv : Real.pi < v - u := by
    have hdiff : v - u = Real.pi * ((q_f : ℝ) / (q_A : ℝ)) := by
      dsimp only [u, v, a_A, b_A]
      field_simp [hqA_pos.ne']
      ring
    rw [hdiff]
    have hratio : 1 < (q_f : ℝ) / (q_A : ℝ) := (one_lt_div hqA_pos).mpr hqAf_real
    nlinarith [Real.pi_pos]
  obtain ⟨t_star, ht_star, hcos_t⟩ := exists_cos_pos_in_open_interval huv
  let θ_star : ℝ := (t_star - w_f.arg) / (q_f : ℝ)
  have hθ_star_mem : θ_star ∈ Set.Ioo a_A b_A := by
    constructor
    · dsimp only [θ_star]
      rw [lt_div_iff₀ hqf_pos]
      linarith [ht_star.1]
    · dsimp only [θ_star]
      rw [div_lt_iff₀ hqf_pos]
      linarith [ht_star.2]
  have hcosA_star : 0 < Real.cos ((q_A : ℝ) * θ_star + w_A.arg) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have h1 : (q_A : ℝ) * θ_star + w_A.arg = (q_A : ℝ) * (θ_star - θ_A) := by
        dsimp only [θ_A]; field_simp [hqA_pos.ne']; ring
      rw [h1]
      have ha : a_A < θ_star := hθ_star_mem.1
      dsimp only [a_A] at ha
      have hdiff : -(Real.pi / (2 * (q_A : ℝ))) < θ_star - θ_A := by linarith
      have hmul := mul_lt_mul_of_pos_left hdiff hqA_pos
      have heq : (q_A : ℝ) * -(Real.pi / (2 * (q_A : ℝ))) = -(Real.pi / 2) := by
        field_simp [hqA_pos.ne']
      linarith
    · have h1 : (q_A : ℝ) * θ_star + w_A.arg = (q_A : ℝ) * (θ_star - θ_A) := by
        dsimp only [θ_A]; field_simp [hqA_pos.ne']; ring
      rw [h1]
      have hb : θ_star < b_A := hθ_star_mem.2
      dsimp only [b_A] at hb
      have hdiff : θ_star - θ_A < Real.pi / (2 * (q_A : ℝ)) := by linarith
      have hmul := mul_lt_mul_of_pos_left hdiff hqA_pos
      have heq : (q_A : ℝ) * (Real.pi / (2 * (q_A : ℝ))) = Real.pi / 2 := by
        field_simp [hqA_pos.ne']
      linarith
  have hcosf_star : 0 < Real.cos ((q_f : ℝ) * θ_star + w_f.arg) := by
    have heq : (q_f : ℝ) * θ_star + w_f.arg = t_star := by
      dsimp only [θ_star]; field_simp [hqf_pos.ne']; ring
    rwa [heq]
  let O : Set ℝ := Set.Ioo a_A b_A ∩
    ({θ : ℝ | 0 < Real.cos ((q_A : ℝ) * θ + w_A.arg)} ∩
      {θ : ℝ | 0 < Real.cos ((q_f : ℝ) * θ + w_f.arg)})
  have hO_open : IsOpen O := by
    refine isOpen_Ioo.inter (IsOpen.inter ?_ ?_)
    · exact isOpen_lt continuous_const
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))
    · exact isOpen_lt continuous_const
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))
  have hθ_star_O : θ_star ∈ O := ⟨hθ_star_mem, hcosA_star, hcosf_star⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hO_open θ_star hθ_star_O
  let η' : ℝ := min η (Real.pi / 2)
  have hη'_pos : 0 < η' := lt_min hη_pos (by positivity)
  have hIoo_sub : Set.Ioo (θ_star - η') (θ_star + η') ⊆ O := by
    intro θ hθ
    apply hη_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : η' ≤ η := min_le_left _ _
    constructor <;> linarith [hθ.1, hθ.2]
  have hlen : (θ_star + η') - (θ_star - η') ≤ 2 * Real.pi := by
    have hle : η' ≤ Real.pi / 2 := min_le_right _ _
    linarith [Real.pi_pos]
  have hderiv_ep : IsExpPolyOfOrderLe q_f (deriv f) := hf.deriv
  have hderiv_ne : deriv f ≠ 0 := by
    intro h0
    have hord := exactExpOrder_deriv_eq hf.isExpPoly
    rw [h0, exactExpOrder_zero, hfq] at hord
    omega
  obtain ⟨U_A, hU_A⟩ := exists_finite_tieSet_ray_blowup_of_pos hqA hA hA_ne
  obtain ⟨U_f, hU_f⟩ := exists_finite_tieSet_ray_blowup_of_pos (by omega : 1 ≤ q_f) hf hf_ne
  obtain ⟨U_df, hU_df⟩ := exists_finite_tieSet_ray_asymptotic hderiv_ep hderiv_ne
  obtain ⟨θ, hθ_mem, hθ_not⟩ :=
    exists_mem_Ioo_cexp_notMem (by linarith : θ_star - η' < θ_star + η') hlen (U_A ∪ U_f ∪ U_df)
  have hθ_O := hIoo_sub hθ_mem
  have hθ_UA : Complex.exp ((θ : ℂ) * Complex.I) ∉ U_A :=
    fun h ↦ hθ_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hθ_Uf : Complex.exp ((θ : ℂ) * Complex.I) ∉ U_f :=
    fun h ↦ hθ_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hθ_Udf : Complex.exp ((θ : ℂ) * Complex.I) ∉ U_df :=
    fun h ↦ hθ_not (Finset.mem_union_right _ h)
  let cA : ℝ := (w_A * Complex.exp ((θ : ℂ) * Complex.I) ^ q_A).re
  let cf : ℝ := (w_f * Complex.exp ((θ : ℂ) * Complex.I) ^ q_f).re
  have hcA_pos : 0 < cA := by
    dsimp only [cA]; rw [re_mul_cexp_pow_eq]; exact mul_pos hwA_pos hθ_O.2.1
  have hcf_pos : 0 < cf := by
    dsimp only [cf]; rw [re_mul_cexp_pow_eq]; exact mul_pos hwf_pos hθ_O.2.2
  obtain ⟨_, _, R_A, hRA1, hbA⟩ := hU_A θ hθ_UA hcA_pos ⟨w_A, hw_A, le_rfl⟩
  obtain ⟨C_f, hCf_pos, R_f, hRf1, hbf⟩ := hU_f θ hθ_Uf hcf_pos ⟨w_f, hw_f, le_rfl⟩
  obtain ⟨C_df, hCdf_pos, R_df, hRdf1, hbdf⟩ := hU_df θ hθ_Udf
  let δ : ℝ := min (cA / 2) (cf / 3)
  have hδ_pos : 0 < δ := lt_min (half_pos hcA_pos) (by positivity)
  let C : ℝ := C_df * C_f
  have hC_pos : 0 < C := mul_pos hCdf_pos hCf_pos
  let R₀ : ℝ := max R_A (max R_f R_df)
  have hR₀ : 1 ≤ R₀ := le_trans hRA1 (le_max_left _ _)
  refine ⟨θ, δ, hδ_pos, C, hC_pos, R₀, hR₀, fun r hr ↦ ?_⟩
  obtain ⟨hAz, hA_low, -, -⟩ := hbA r ((le_max_left R_A _).trans hr)
  obtain ⟨hfz, -, hf_log_low, hf_log_high⟩ := hbf r ((le_max_left R_f R_df).trans
    ((le_max_right R_A _).trans hr))
  obtain ⟨hdfz, -, hdf_log⟩ := hbdf r ((le_max_right R_f R_df).trans
    ((le_max_right R_A _).trans hr))
  have hr_nn : 0 ≤ r := by linarith [hR₀.trans hr]
  refine ⟨hAz, hfz, hdfz, ?_, ?_, ?_⟩
  · have hle : δ ≤ cA / 2 := min_le_left _ _
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (pow_nonneg hr_nn q_A))).trans
      hA_low
  · have hle : δ ≤ cf / 3 := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hr_nn (q_f - 1))).trans hf_log_low
  · have hlog2_eq : deriv (deriv f) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
        f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (deriv (deriv f) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      field_simp [hdfz, hfz]
    have hzpow : r ^ ((q_f : ℤ) - 1) = r ^ (q_f - 1) := by
      rw [show (q_f : ℤ) - 1 = ((q_f - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [hlog2_eq, norm_mul]
    rw [hzpow] at hdf_log
    calc ‖deriv (deriv f) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
          ‖deriv f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
            f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
        ≤ (C_df * r ^ (q_f - 1)) * (C_f * r ^ (q_f - 1)) :=
          mul_le_mul hdf_log hf_log_high (norm_nonneg _) (mul_nonneg hCdf_pos.le
            (pow_nonneg hr_nn _))
      _ = (C_df * C_f) * (r ^ (q_f - 1) * r ^ (q_f - 1)) := by ring
      _ = C * r ^ (2 * q_f - 2) := by
          rw [← pow_add, show (q_f - 1) + (q_f - 1) = 2 * q_f - 2 by omega]

/-- Any exponential polynomial `g` of exact order `q ≥ 1` admits a blowup ray `θ` whose
unit-circle point `Complex.exp ((θ : ℂ) * Complex.I)` avoids an arbitrary finite set
`V : Finset ℂ`. -/
theorem exists_ray_blowup_avoiding_finset {q : ℕ} (hq : 1 ≤ q) {g : ℂ → ℂ}
    (hg : IsExpPolyOfOrderLe q g) (hgq : exactExpOrder g = q) (V : Finset ℂ) :
    ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∉ V ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
        let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        g z ≠ 0 ∧ Real.exp (δ * r ^ q) ≤ ‖g z‖ ∧
          δ * r ^ (q - 1) ≤ ‖deriv g z / g z‖ := by
  obtain ⟨θ₀, ε, δ, hε_pos, hδ_pos, hε_le, U, hU⟩ :=
    exists_open_interval_blowup_of_exactExpOrder hq hg hgq
  have hlen : (θ₀ + ε) - (θ₀ - ε) ≤ 2 * Real.pi := by
    have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hpi : Real.pi / (2 * (q : ℝ)) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    linarith
  obtain ⟨θ, hθ_mem, hθ_not⟩ :=
    exists_mem_Ioo_cexp_notMem (by linarith : θ₀ - ε < θ₀ + ε) hlen (U ∪ V)
  have hθ_U : Complex.exp ((θ : ℂ) * Complex.I) ∉ U :=
    fun h ↦ hθ_not (Finset.mem_union_left _ h)
  have hθ_V : Complex.exp ((θ : ℂ) * Complex.I) ∉ V :=
    fun h ↦ hθ_not (Finset.mem_union_right _ h)
  obtain ⟨R₀, hR₀, hbound⟩ := hU θ hθ_mem hθ_U
  exact ⟨θ, hθ_V, δ, hδ_pos, R₀, hR₀, hbound⟩

/-- Simultaneous blowup ray for `g` (of exact order `q ≥ 1`) together with non-tie lower and
logarithmic-derivative upper bounds for two nonzero exponential polynomials `h₁, h₂`. -/
theorem exists_ray_blowup_and_pair_asymptotic {q q₁ q₂ : ℕ} (hq : 1 ≤ q) {g h₁ h₂ : ℂ → ℂ}
    (hg : IsExpPolyOfOrderLe q g) (hgq : exactExpOrder g = q)
    (hh₁ : IsExpPolyOfOrderLe q₁ h₁) (hh₁_ne : h₁ ≠ 0)
    (hh₂ : IsExpPolyOfOrderLe q₂ h₂) (hh₂_ne : h₂ ≠ 0) :
    ∃ θ : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ r : ℝ, R₀ ≤ r →
        let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        g z ≠ 0 ∧ Real.exp (δ * r ^ q) ≤ ‖g z‖ ∧
          δ * r ^ (q - 1) ≤ ‖deriv g z / g z‖ ∧
          h₁ z ≠ 0 ∧ Real.exp (-C * r ^ q₁ - C) ≤ ‖h₁ z‖ ∧
          ‖deriv h₁ z / h₁ z‖ ≤ C * r ^ ((q₁ : ℤ) - 1) ∧
          h₂ z ≠ 0 ∧ Real.exp (-C * r ^ q₂ - C) ≤ ‖h₂ z‖ ∧
          ‖deriv h₂ z / h₂ z‖ ≤ C * r ^ ((q₂ : ℤ) - 1) := by
  obtain ⟨U₁, hU₁⟩ := exists_finite_tieSet_ray_asymptotic hh₁ hh₁_ne
  obtain ⟨U₂, hU₂⟩ := exists_finite_tieSet_ray_asymptotic hh₂ hh₂_ne
  obtain ⟨θ, hθ_not, δ, hδ_pos, R_g, hRg1, hbg⟩ :=
    exists_ray_blowup_avoiding_finset hq hg hgq (U₁ ∪ U₂)
  have hθ₁ : Complex.exp ((θ : ℂ) * Complex.I) ∉ U₁ :=
    fun h ↦ hθ_not (Finset.mem_union_left _ h)
  have hθ₂ : Complex.exp ((θ : ℂ) * Complex.I) ∉ U₂ :=
    fun h ↦ hθ_not (Finset.mem_union_right _ h)
  obtain ⟨C₁, hC₁_pos, R₁, hR₁1, hb₁⟩ := hU₁ θ hθ₁
  obtain ⟨C₂, hC₂_pos, R₂, hR₂1, hb₂⟩ := hU₂ θ hθ₂
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  let R₀ : ℝ := max R_g (max R₁ R₂)
  have hR₀ : 1 ≤ R₀ := le_trans hRg1 (le_max_left _ _)
  refine ⟨θ, δ, hδ_pos, C, hC_pos, R₀, hR₀, fun r hr ↦ ?_⟩
  obtain ⟨hgz, hg_low, hg_log⟩ := hbg r ((le_max_left R_g _).trans hr)
  obtain ⟨h1z, h1_low, h1_log⟩ :=
    hb₁ r ((le_max_left R₁ R₂).trans ((le_max_right R_g _).trans hr))
  obtain ⟨h2z, h2_low, h2_log⟩ :=
    hb₂ r ((le_max_right R₁ R₂).trans ((le_max_right R_g _).trans hr))
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR₀.trans hr)
  have hC₁_le : C₁ ≤ C := le_max_left _ _
  have hC₂_le : C₂ ≤ C := le_max_right _ _
  refine ⟨hgz, hg_low, hg_log, h1z, ?_, ?_, h2z, ?_, ?_⟩
  · have hle : -C * r ^ q₁ - C ≤ -C₁ * r ^ q₁ - C₁ := by
      have := mul_le_mul_of_nonneg_right hC₁_le (pow_nonneg hr_pos.le q₁)
      linarith
    exact (Real.exp_le_exp.mpr hle).trans h1_low
  · exact h1_log.trans (mul_le_mul_of_nonneg_right hC₁_le (zpow_nonneg hr_pos.le _))
  · have hle : -C * r ^ q₂ - C ≤ -C₂ * r ^ q₂ - C₂ := by
      have := mul_le_mul_of_nonneg_right hC₂_le (pow_nonneg hr_pos.le q₂)
      linarith
    exact (Real.exp_le_exp.mpr hle).trans h2_low
  · exact h2_log.trans (mul_le_mul_of_nonneg_right hC₂_le (zpow_nonneg hr_pos.le _))

/-- Simultaneous blowup ray for `g` (of exact order `q ≥ 1`) avoiding the tie sets of any finite
list `hs : List (ℂ → ℂ)` of nonzero exponential polynomials. -/
theorem exists_ray_blowup_and_list_asymptotic {q : ℕ} (hq : 1 ≤ q) {g : ℂ → ℂ}
    (hg : IsExpPolyOfOrderLe q g) (hgq : exactExpOrder g = q)
    (hs : List (ℂ → ℂ)) (hhs_ep : ∀ h ∈ hs, IsExpPoly h) (hhs_ne : ∀ h ∈ hs, h ≠ 0) :
    ∃ θ : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ r : ℝ, R₀ ≤ r →
        let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        g z ≠ 0 ∧ Real.exp (δ * r ^ q) ≤ ‖g z‖ ∧
          δ * r ^ (q - 1) ≤ ‖deriv g z / g z‖ ∧
          ∀ h ∈ hs, h z ≠ 0 ∧
            Real.exp (-C * r ^ exactExpOrder h - C) ≤ ‖h z‖ ∧
            ‖deriv h z / h z‖ ≤ C * r ^ ((exactExpOrder h : ℤ) - 1) := by
  classical
  have hU_each : ∀ h : ℂ → ℂ, ∃ U : Finset ℂ, (IsExpPoly h ∧ h ≠ 0) →
      ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∉ U →
        ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
          let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          h z ≠ 0 ∧ Real.exp (-C * r ^ exactExpOrder h - C) ≤ ‖h z‖ ∧
            ‖deriv h z / h z‖ ≤ C * r ^ ((exactExpOrder h : ℤ) - 1) := fun h ↦ by
    by_cases hh : IsExpPoly h ∧ h ≠ 0
    · obtain ⟨U, hU⟩ :=
        exists_finite_tieSet_ray_asymptotic (isExpPolyOfOrderLe_exactExpOrder hh.1) hh.2
      exact ⟨U, fun _ ↦ hU⟩
    · exact ⟨∅, fun hh' ↦ absurd hh' hh⟩
  choose Uh hUh using hU_each
  let V : Finset ℂ := hs.toFinset.biUnion Uh
  obtain ⟨θ, hθ_not, δ, hδ_pos, R_g, hRg1, hbg⟩ :=
    exists_ray_blowup_avoiding_finset hq hg hgq V
  have hC_R_each : ∀ h : ℂ → ℂ, ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      (h ∈ hs → ∀ r : ℝ, R₀ ≤ r →
        let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        h z ≠ 0 ∧ Real.exp (-C * r ^ exactExpOrder h - C) ≤ ‖h z‖ ∧
          ‖deriv h z / h z‖ ≤ C * r ^ ((exactExpOrder h : ℤ) - 1)) := fun h ↦ by
    by_cases hh : h ∈ hs
    · have hnotU : Complex.exp ((θ : ℂ) * Complex.I) ∉ Uh h := fun hmem ↦
        hθ_not (Finset.mem_biUnion.mpr ⟨h, List.mem_toFinset.mpr hh, hmem⟩)
      obtain ⟨C, hC, R₀, hR₀, hbound⟩ := hUh h ⟨hhs_ep h hh, hhs_ne h hh⟩ θ hnotU
      exact ⟨C, hC, R₀, hR₀, fun _ ↦ hbound⟩
    · exact ⟨1, zero_lt_one, 1, le_rfl, fun hh' ↦ absurd hh' hh⟩
  choose Ch _ Rh _ hbh using hC_R_each
  let C : ℝ := hs.foldr (fun h acc ↦ max (Ch h) acc) 1
  have hC_ge1 : 1 ≤ C := le_foldr_max Ch hs 1
  have hC_mem : ∀ h ∈ hs, Ch h ≤ C := fun _ hh ↦ mem_le_foldr_max Ch 1 hh
  let R₀ : ℝ := hs.foldr (fun h acc ↦ max (Rh h) acc) R_g
  have hR₀_ge_g : R_g ≤ R₀ := le_foldr_max Rh hs R_g
  have hR₀_mem : ∀ h ∈ hs, Rh h ≤ R₀ := fun _ hh ↦ mem_le_foldr_max Rh R_g hh
  have hR₀_ge1 : 1 ≤ R₀ := hRg1.trans hR₀_ge_g
  refine ⟨θ, δ, hδ_pos, C, lt_of_lt_of_le zero_lt_one hC_ge1, R₀, hR₀_ge1, fun r hr ↦ ?_⟩
  obtain ⟨hgz, hg_low, hg_log⟩ := hbg r (hR₀_ge_g.trans hr)
  refine ⟨hgz, hg_low, hg_log, fun h hh ↦ ?_⟩
  obtain ⟨hhz, h_low, h_log⟩ := hbh h hh r ((hR₀_mem h hh).trans hr)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR₀_ge1.trans hr)
  have hCh_le : Ch h ≤ C := hC_mem h hh
  refine ⟨hhz, ?_, ?_⟩
  · have hle : -C * r ^ exactExpOrder h - C ≤ -Ch h * r ^ exactExpOrder h - Ch h := by
      have := mul_le_mul_of_nonneg_right hCh_le (pow_nonneg hr_pos.le (exactExpOrder h))
      linarith
    exact (Real.exp_le_exp.mpr hle).trans h_low
  · exact h_log.trans (mul_le_mul_of_nonneg_right hCh_le (zpow_nonneg hr_pos.le _))

end Complex
